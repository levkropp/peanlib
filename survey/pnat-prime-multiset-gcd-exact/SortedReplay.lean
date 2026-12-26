-- Self-contained SortedKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace SortedKernel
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

end SortedKernel



namespace SortedKernel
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

end SortedKernel



namespace SortedKernel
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

end SortedKernel



namespace SortedKernel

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

end SortedKernel



namespace SortedKernel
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

end SortedKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace SortedKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``SortedKernel.Term.var
  | "z" => some ``SortedKernel.Term.zero
  | "s" => some ``SortedKernel.Term.succ
  | "+" => some ``SortedKernel.Term.add
  | "*" => some ``SortedKernel.Term.mul
  | "bot" => some ``SortedKernel.Form.bot
  | "=" => some ``SortedKernel.Form.eq
  | "in" => some ``SortedKernel.Form.mem
  | "imp" => some ``SortedKernel.Form.imp
  | "all" => some ``SortedKernel.Form.allN
  | "allS" => some ``SortedKernel.Form.allS
  | "refl" => some ``SortedKernel.Law.refl
  | "inj" => some ``SortedKernel.Law.injective
  | "nz" => some ``SortedKernel.Law.nonzero
  | "add0" => some ``SortedKernel.Law.addZero
  | "addS" => some ``SortedKernel.Law.addSucc
  | "mul0" => some ``SortedKernel.Law.mulZero
  | "mulS" => some ``SortedKernel.Law.mulSucc
  | "?" => some ``SortedKernel.Proof.hole
  | "hyp" => some ``SortedKernel.Proof.hyp
  | "law" => some ``SortedKernel.Proof.law
  | "intro" => some ``SortedKernel.Proof.intro
  | "mp" => some ``SortedKernel.Proof.app
  | "dne" => some ``SortedKernel.Proof.dne
  | "gen" => some ``SortedKernel.Proof.genN
  | "genS" => some ``SortedKernel.Proof.genS
  | "spec" => some ``SortedKernel.Proof.specN
  | "specS" => some ``SortedKernel.Proof.specS
  | "subst" => some ``SortedKernel.Proof.subst
  | "ind" => some ``SortedKernel.Proof.ind
  | "comp" => some ``SortedKernel.Proof.comp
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

end SortedKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace SortedKernel.ReplayBlock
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

end SortedKernel.ReplayBlock


namespace SortedReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : SortedKernel.Form :=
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
* 84 2
= 85 6
imp 86 10
all 87
imp 88 10
imp 89 10
+ 84 2
= 91 6
imp 92 10
all 93
imp 94 10
s 84
= 32 96
imp 97 10
all 98
imp 99 10
* 6 2
= 101 14
imp 102 10
all 103
imp 104 10
imp 105 10
imp 100 106
imp 95 107
all 108
imp 90 109
all 110
= 91 84
imp 112 10
all 113
imp 114 10
= 32 84
imp 116 10
all 117
imp 118 10
imp 119 106
imp 95 120
all 121
imp 122 10
imp 89 123
imp 124 10
imp 125 10
imp 115 126
imp 127 10
imp 89 128
all 129
* 84 14
+ 131 83
= 32 132
imp 133 10
all 134
imp 135 10
= 101 0
imp 137 10
all 138
imp 139 10
imp 140 10
imp 136 141
imp 95 142
all 143
* 84 6
+ 145 83
* 146 2
= 147 14
imp 148 10
all 149
imp 150 10
imp 151 10
= 85 14
imp 153 10
all 154
imp 155 10
imp 156 10
s 132
s 158
= 32 159
imp 160 10
all 161
imp 162 10
imp 163 141
imp 95 164
all 165
imp 157 166
imp 152 167
imp 144 168
all 169
all 170
= 91 14
imp 172 10
all 173
imp 174 10
* 6 6
= 25 176
imp 177 10
all 178
imp 179 10
= 32 14
imp 181 10
all 182
imp 183 10
imp 184 141
imp 95 185
all 186
* 14 2
= 188 14
imp 189 10
all 190
imp 191 10
= 32 0
imp 193 10
all 194
imp 195 10
imp 196 141
imp 95 197
all 198
imp 199 10
imp 192 200
imp 201 10
imp 202 10
imp 175 203
imp 204 10
imp 187 205
imp 180 206
imp 95 207
imp 175 208
all 209
all 210
= 188 4
imp 212 10
all 213
imp 214 10
v n5
= 101 216
imp 217 10
all 218
imp 219 10
imp 220 10
imp 196 221
imp 95 222
all 223
imp 224 10
imp 215 225
imp 226 10
imp 227 10
imp 175 228
imp 229 10
= 101 4
imp 231 10
all 232
imp 233 10
imp 234 10
imp 184 235
imp 95 236
all 237
imp 238 10
imp 140 239
imp 240 10
imp 241 10
imp 95 242
imp 243 10
= 6 82
= 14 82
imp 245 246
+ 83 2
= 248 14
imp 249 10
all 250
imp 251 10
* 14 0
+ 253 2
= 254 4
imp 255 10
imp 196 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 252 261
imp 262 10
imp 247 263
imp 264 10
+ 14 2
= 266 6
imp 267 10
all 268
imp 269 10
imp 265 270
imp 244 271
imp 230 272
all 273
all 274
all 275
all 276
+ 5 2
= 278 0
imp 279 10
all 280
imp 281 10
= 3 216
imp 283 10
all 284
imp 285 10
* 5 26
s 287
= 25 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 14
= 33 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
* 1 26
s 302
= 32 303
imp 304 10
all 305
imp 306 10
* 2 303
+ 308 6
= 33 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 307 314
imp 315 10
s 1
+ 317 2
= 318 40
imp 319 10
all 320
imp 321 10
v n9
* 1 323
s 324
= 25 325
imp 326 10
all 327
imp 328 10
v n10
* 2 325
+ 331 14
= 330 332
imp 333 10
all 334
imp 335 10
imp 336 10
imp 329 337
imp 338 10
* 317 323
s 340
= 32 341
imp 342 10
all 343
imp 344 10
* 2 341
+ 346 6
= 330 347
imp 348 10
all 349
imp 350 10
imp 351 10
imp 345 352
imp 353 10
imp 354 270
imp 339 355
imp 322 356
all 357
all 358
all 359
imp 360 270
imp 316 361
imp 301 362
imp 286 363
imp 282 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
imp 372 10
imp 277 373
imp 374 10
imp 375 10
imp 211 376
imp 377 10
imp 378 10
imp 171 379
imp 380 10
imp 381 10
imp 130 382
imp 383 10
imp 384 10
imp 111 385
imp 386 10
imp 387 10
imp 81 388
imp 389 10"
noncomputable def certificate : SortedKernel.Proof :=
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
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
s 51
* 722 1
= 723 5
imp 724 89
all 725
imp 726 89
imp 727 89
+ 722 1
= 729 5
imp 730 89
all 731
imp 732 89
s 722
= 7 734
imp 735 89
all 736
imp 737 89
imp 273 89
imp 738 739
imp 733 740
all 741
imp 728 742
all 743
= 729 722
imp 745 89
all 746
imp 747 89
= 7 722
imp 749 89
all 750
imp 751 89
imp 752 739
imp 733 753
all 754
imp 755 89
imp 727 756
imp 757 89
imp 758 89
imp 748 759
imp 760 89
imp 727 761
all 762
= 70 5
imp 764 89
all 765
imp 766 89
= 243 5
imp 768 89
all 769
imp 770 89
imp 767 771
imp 247 772
all 773
all 774
all 775
imp 191 89
imp 777 209
all 778
all 779
* 722 17
+ 781 51
= 7 782
imp 783 89
all 784
imp 785 89
imp 421 89
imp 786 787
imp 733 788
all 789
* 722 5
+ 791 51
* 792 1
= 793 17
imp 794 89
all 795
imp 796 89
imp 797 89
= 723 17
imp 799 89
all 800
imp 801 89
imp 802 89
s 782
s 804
= 7 805
imp 806 89
all 807
imp 808 89
imp 809 787
imp 733 810
all 811
imp 803 812
imp 798 813
imp 790 814
all 815
all 816
= 5 51
imp 818 89
= 1 51
imp 820 89
= 1 5
imp 821 822
imp 273 823
all 824
imp 825 89
imp 733 826
imp 827 89
imp 828 89
imp 192 829
imp 819 830
imp 767 831
all 832
all 833
= 729 17
imp 835 89
all 836
imp 837 89
imp 191 829
imp 838 839
imp 767 840
all 841
all 842
* 0 0
+ 844 1
= 845 0
imp 846 89
all 847
imp 848 89
* 51 51
= 221 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
s 344
+ 858 1
* 6 6
= 859 860
imp 861 89
all 862
imp 863 89
all 864
+ 344 1
= 866 344
imp 867 89
all 868
imp 869 89
imp 864 89
imp 870 871
imp 872 89
all 873
= 866 17
imp 875 89
all 876
imp 877 89
= 174 860
imp 879 89
all 880
imp 881 89
imp 882 89
imp 878 883
imp 884 89
= 866 288
imp 886 89
all 887
imp 888 89
s 288
+ 890 1
= 891 860
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 885 901
all 902
all 903
imp 885 89
all 905
imp 906 89
all 907
= 567 117
imp 909 89
all 910
imp 911 89
s 151
+ 913 1
= 914 153
imp 915 89
all 916
imp 917 89
imp 113 918
imp 230 919
imp 912 920
all 921
all 922
all 923
all 924
= 7 344
imp 926 89
all 927
imp 928 89
imp 733 929
all 930
imp 885 384
imp 838 932
all 933
all 934
all 932
imp 733 936
all 937
imp 822 89
imp 939 89
imp 821 940
imp 941 89
imp 942 89
imp 273 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 829 948
imp 733 949
all 950
= 48 5
imp 952 89
all 953
imp 954 89
imp 955 196
all 956
= 5 0
imp 958 89
imp 197 959
imp 767 960
all 961
all 962
imp 197 113
imp 767 964
all 965
all 966
imp 384 89
imp 733 968
imp 969 89
imp 970 89
imp 273 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 829 976
imp 733 977
all 978
* 17 17
+ 980 1
= 981 117
imp 982 89
all 983
imp 984 89
= 866 117
imp 986 89
all 987
imp 988 89
= 670 860
imp 990 89
all 991
imp 992 89
imp 993 89
imp 989 994
imp 995 89
imp 996 113
imp 985 997
all 998
all 999
all 1000
all 997
imp 1002 739
imp 733 1003
all 1004
imp 1005 89
imp 733 1006
imp 1007 89
imp 828 1008
imp 1008 828
imp 1010 89
imp 1009 1011
imp 1012 89
all 1013
imp 209 787
imp 733 1015
all 1016
= 1 17
imp 821 1018
imp 421 1019
all 1020
imp 1021 89
imp 838 1022
imp 1023 89
imp 1017 1024
imp 882 1025
imp 838 1026
all 1027
all 1028
= 174 344
imp 1030 89
all 1031
imp 1032 89
imp 384 787
imp 733 1034
all 1035
imp 1036 1024
imp 1033 1037
imp 733 1038
imp 838 1039
all 1040
all 1041
= 70 17
imp 1043 89
all 1044
imp 1045 89
imp 428 787
imp 733 1047
all 1048
imp 1049 89
imp 1046 1050
imp 1051 89
imp 1052 89
imp 838 1053
imp 1054 89
imp 1036 1055
imp 1033 1056
imp 733 1057
imp 838 1058
all 1059
all 1060
= 70 117
imp 1062 89
all 1063
imp 1064 89
imp 502 89
imp 428 1066
imp 733 1067
all 1068
imp 1069 89
imp 1065 1070
imp 1071 89
imp 1072 89
imp 838 1073
imp 1074 89
imp 421 113
imp 733 1076
imp 1075 1077
all 1078
all 1079
all 1080
= 670 369
imp 1082 89
all 1083
imp 1084 89
* 132 117
+ 1086 17
= 1087 369
imp 1088 89
imp 1085 1089
imp 1090 89
= 7 369
imp 1092 89
all 1093
imp 1094 89
* 132 5
+ 1096 1
= 1097 369
imp 1098 89
imp 1095 1099
imp 1100 89
= 117 5
= 17 1
imp 1103 89
imp 1102 1104
imp 1105 89
imp 1101 1106
imp 1091 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
= 17 0
imp 1115 958
= 7 132
imp 1117 89
all 1118
imp 1119 89
+ 353 1
= 1121 132
imp 1122 89
imp 1120 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 498 1128
imp 1129 89
imp 1116 1130
imp 1131 89
imp 1115 196
+ 153 1
= 1134 132
imp 1135 89
imp 1120 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 498 1141
imp 1142 89
imp 1133 1143
imp 1144 89
imp 1145 109
imp 1132 1146
all 1147
all 1148
all 1149
all 1150
+ 69 1
= 1152 117
imp 1153 89
imp 428 1154
imp 1155 89
imp 1156 1132
all 1157
all 1158
all 1159
all 1160
= 1134 17
imp 1162 89
imp 1120 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 498 1168
imp 1169 89
imp 1133 1170
imp 1171 89
imp 1172 764
imp 247 1173
all 1174
all 1175
all 1176
= 70 132
imp 1178 89
all 1179
imp 1180 89
imp 373 89
imp 428 1182
imp 733 1183
all 1184
imp 1185 89
imp 1181 1186
imp 1187 89
imp 1188 89
imp 838 1189
imp 1190 89
imp 384 1066
imp 733 1192
all 1193
imp 1194 89
imp 421 1195
imp 1196 89
imp 1197 89
imp 733 1198
imp 1199 89
imp 958 1115
* 17 117
+ 1202 1
= 1203 132
imp 1204 89
imp 428 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 230 1210
imp 1211 89
imp 1201 1212
imp 1213 89
imp 1214 113
imp 1200 1215
imp 1191 1216
all 1217
all 1218
all 1219
all 1220
* 566 517
s 1222
= 174 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 17
= 524 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
* 288 517
s 1237
= 7 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 5
= 524 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
= 891 695
imp 1252 89
all 1253
imp 1254 89
v n9
* 288 1256
s 1257
= 174 1258
imp 1259 89
all 1260
imp 1261 89
v n10
* 1 1258
+ 1264 17
= 1263 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1262 1270
imp 1271 89
* 890 1256
s 1273
= 7 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 5
= 1263 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 113
imp 1272 1288
imp 1255 1289
all 1290
all 1291
all 1292
imp 1293 113
imp 1251 1294
imp 1236 1295
imp 1085 1296
imp 912 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
all 1304
imp 1305 89
imp 1221 1306
imp 1307 89
imp 1308 89
imp 1061 1309
imp 1310 89
imp 1311 89
imp 817 1312
imp 1313 89
imp 1314 89
imp 763 1315
imp 1316 89
imp 1317 89
imp 744 1318
imp 1319 89
hyp
mp 721 1321 1321
mp 744 1321 1321
mp 763 1321 1321
mp 817 1321 1321
mp 1061 1321 1321
mp 1221 1321 1321
mp 1305 1327 1321
intro 1328
mp 1308 1326 1329
intro 1330
mp 1311 1325 1331
intro 1332
mp 1314 1324 1333
intro 1334
mp 1317 1323 1335
intro 1336
mp 1320 1322 1337
intro 1338
intro 1339
= 7 517
imp 1341 89
all 1342
imp 1343 89
= 670 132
imp 1345 89
all 1346
imp 1347 89
* 288 1263
s 1349
= 174 1350
imp 1351 89
all 1352
imp 1353 89
v n11
* 1 1350
+ 1356 17
= 1355 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1354 1362
imp 1363 89
* 566 1263
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 1355 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 113
imp 1364 1380
imp 1348 1381
all 1382
all 1383
all 1384
imp 1344 1385
all 1386
+ 568 1
= 1388 132
imp 1389 89
all 1390
imp 1391 89
* 568 524
s 1393
= 670 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 117
= 695 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
* 566 524
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 5
= 695 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 126
imp 1407 1423
imp 1392 1424
s 517
+ 1426 1
= 1427 369
imp 1428 89
all 1429
imp 1430 89
* 1426 695
s 1432
= 174 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 17
= 1256 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
* 568 695
s 1447
= 7 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 5
= 1256 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
imp 1461 113
imp 1446 1462
imp 1431 1463
all 1464
= 670 517
imp 1466 89
all 1467
imp 1468 89
* 1426 1256
s 1470
= 7 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 5
= 1263 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 113
imp 1272 1485
imp 1469 1486
all 1487
all 1488
spec 1386 17 1321
mp 1085 1490 1321
spec 1489 117 1491
spec 1465 5 1492
spec 1425 1 1493
mp 912 1494 1321
mp 1236 1495 1321
mp 1251 1496 1321
intro 1497
s 6
+ 1499 1
= 1500 517
imp 1501 89
all 1502
imp 1503 89
= 670 566
imp 1505 89
all 1506
imp 1507 89
s 566
* 1509 1263
s 1510
= 7 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 5
= 1355 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 1524 113
imp 1364 1525
imp 1508 1526
all 1527
all 1528
all 1529
imp 1504 1530
imp 1386 1531
all 1532
= 221 369
imp 1534 89
all 1535
imp 1536 89
= 670 0
imp 1538 89
all 1539
imp 1540 89
* 51 1256
s 1542
= 7 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 5
= 1263 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 113
imp 1272 1557
imp 1541 1558
all 1559
all 1560
all 1561
imp 1537 1562
ind 1386
= 670 117
imp 1565 89
all 1566
imp 1567 89
spec 186 17 1321
= 2 117
imp 1570 89
all 1571
imp 1572 89
= 567 0
imp 1574 89
all 1575
imp 1576 89
= 567 5
imp 1578 89
all 1579
imp 1580 89
imp 102 1581
imp 1577 1582
= 1388 17
imp 1584 89
all 1585
imp 1586 89
= 1388 5
imp 1588 89
all 1589
imp 1590 89
imp 113 1591
imp 1587 1592
all 1593
spec 130 173 1321
spec 1594 0 1595
spec 1583 17 1596
mp 1541 1597 1321
spec 102 17 1321
mp 1573 1598 1599
mp 1568 1569 1600
intro 1601
dne 1602
intro 1603
intro 1604
intro 1605
gen 1606
gen 1607
gen 1608
intro 1609
mp 1563 1564 1610
* 568 1355
s 1612
= 7 1613
imp 1614 89
all 1615
imp 1616 89
v n12
* 1 1613
+ 1619 5
= 1618 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1617 1625
imp 1626 89
imp 1627 89
all 1628
* 173 1618
s 1630
= 7 1631
imp 1632 89
all 1633
imp 1634 89
v n13
* 1 1631
+ 1637 5
= 1636 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1635 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
v n14
= 1649 323
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 312 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
all 1659
spec 340 1263 1321
spec 1660 1256 1661
spec 1648 117 1662
= 117 132
imp 1664 89
= 133 17
imp 1666 89
all 1667
imp 1668 89
imp 113 640
imp 1669 1670
+ 369 1
= 1672 17
imp 1673 89
all 1674
imp 1675 89
= 1672 5
imp 1677 89
all 1678
imp 1679 89
imp 113 1680
imp 1676 1681
all 1682
spec 130 17 1321
spec 1683 1 1684
spec 1671 5 1685
* 566 1355
s 1687
= 670 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 117
= 1618 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
= 567 369
imp 1702 89
all 1703
imp 1704 89
= 1388 517
imp 1706 89
all 1707
imp 1708 89
* 568 1618
s 1710
= 567 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 132
= 1636 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
* 1426 1618
s 1725
= 7 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 5
= 1636 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 1739 640
imp 1724 1740
imp 1709 1741
= 1427 524
imp 1743 89
all 1744
imp 1745 89
* 1426 1636
s 1747
= 174 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 17
= 1649 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
s 524
* 1762 1636
s 1763
= 7 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 5
= 1649 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 113
imp 1761 1778
imp 1746 1779
all 1780
= 670 695
imp 1782 89
all 1783
imp 1784 89
* 288 1649
s 1786
= 174 1787
imp 1788 89
all 1789
imp 1790 89
v n15
* 1 1787
+ 1793 17
= 1792 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1791 1799
imp 1800 89
s 695
* 1802 1649
s 1803
= 7 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 5
= 1792 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1817 113
imp 1801 1818
imp 1785 1819
all 1820
all 1821
= 1388 1263
imp 1823 89
all 1824
imp 1825 89
= 1388 568
imp 1827 89
all 1828
imp 1829 89
= 1427 1426
imp 1831 89
all 1832
imp 1833 89
= 1427 5
imp 1835 89
all 1836
imp 1837 89
imp 1838 1838
imp 1834 1839
+ 1762 1
= 1841 17
imp 1842 89
all 1843
imp 1844 89
= 1841 5
imp 1846 89
all 1847
imp 1848 89
imp 113 1849
imp 1845 1850
all 1851
spec 130 566 1321
spec 1852 566 1853
spec 1840 1256 1854
spec 97 566 1321
mp 1830 1855 1856
s 568
+ 1858 1
= 1859 1263
imp 1860 89
all 1861
imp 1862 89
= 1388 1858
imp 1864 89
all 1865
imp 1866 89
s 1426
= 1427 1868
imp 1869 89
all 1870
imp 1871 89
+ 1868 1
= 1873 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 1838
imp 1872 1878
spec 1852 1509 1853
spec 1879 1256 1880
spec 107 566 1321
mp 1867 1881 1882
mp 1863 1883 1321
mp 1826 1857 1884
mp 1826 1321 1885
spec 1822 117 1886
spec 1781 17 1887
spec 1742 1 1888
= 133 369
imp 1890 89
all 1891
imp 1892 89
= 132 1
imp 1894 89
imp 1895 1591
imp 1680 1896
spec 215 117 1321
spec 1897 132 1898
= 1388 6
imp 1900 89
all 1901
imp 1902 89
imp 1903 1680
spec 257 117 1321
spec 1904 132 1905
mp 572 1906 1321
mp 1893 1899 1907
mp 1665 1908 1321
mp 1705 1889 1909
mp 1701 1910 1321
mp 1627 1911 1321
mp 126 1686 1912
* 1858 1355
s 1914
= 174 1915
imp 1916 89
all 1917
imp 1918 89
* 1 1915
+ 1920 17
= 1618 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
= 1873 1355
imp 1929 89
all 1930
imp 1931 89
= 174 1726
imp 1933 89
all 1934
imp 1935 89
+ 1731 17
= 1636 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1943 89
* 1868 1618
s 1945
= 7 1946
imp 1947 89
all 1948
imp 1949 89
* 1 1946
+ 1951 5
= 1636 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1950 1957
imp 1958 89
imp 1959 113
imp 1944 1960
imp 1932 1961
s 1762
+ 1963 1
= 1964 1618
imp 1965 89
all 1966
imp 1967 89
= 174 1764
imp 1969 89
all 1970
imp 1971 89
+ 1769 17
= 1649 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
* 1963 1636
s 1981
= 7 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 5
= 1649 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 113
imp 1980 1996
imp 1968 1997
all 1998
= 891 1636
imp 2000 89
all 2001
imp 2002 89
* 890 1649
s 2004
= 7 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 5
= 1792 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
imp 2018 113
imp 1801 2019
imp 2003 2020
all 2021
all 2022
spec 2023 132 1321
spec 1999 1 2024
spec 1962 5 2025
mp 1863 2026 1321
mp 1627 2027 1321
mp 1928 2028 1321
mp 209 1913 2029
mp 122 1321 2030
intro 2031
= 1 117
= 670 1613
imp 2034 89
all 2035
imp 2036 89
+ 1619 117
= 1618 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
= 567 1726
imp 2046 89
all 2047
imp 2048 89
+ 1731 132
= 1636 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
= 117 1
imp 1739 2058
imp 2057 2059
imp 1777 109
imp 1980 2061
all 2062
= 7 1787
imp 2064 89
all 2065
imp 2066 89
+ 1793 5
= 1792 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 109
imp 1801 2076
all 2077
all 2078
v n16
= 2080 467
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 465 2085
imp 2086 89
= 2080 622
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 621 2092
imp 2093 89
imp 2094 109
imp 2087 2095
all 2096
all 2097
all 2098
spec 635 1355 1321
spec 2099 1263 2100
spec 2079 132 2101
spec 2063 17 2102
spec 2060 1 2103
* 6 1618
s 2105
= 567 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 132
= 1636 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
subst 2119 117 132 1321 1321
mp 2045 2104 2120
mp 1627 2121 1321
refl 17
law 2123
subst 2033 17 1 2122 2124
subst 269 1 17 2125 2029
mp 122 1321 2126
intro 2127
mp 1665 2032 2128
intro 2129
dne 2130
mp 122 1321 2131
intro 2132
gen 2133
mp 1629 1663 2134
intro 2135
dne 2136
intro 2137
intro 2138
intro 2139
gen 2140
gen 2141
gen 2142
intro 2143
intro 2144
gen 2145
mp 1533 1611 2146
mp 1387 1498 2147
intro 2148
intro 2149
intro 2150
intro 2151
intro 2152
gen 2153
gen 2154
gen 2155
gen 2156
gen 2157
gen 2158
gen 2159
mp 1305 1340 2160
intro 2161
= 729 117
imp 2163 89
all 2164
imp 2165 89
= 243 369
imp 2167 89
all 2168
imp 2169 89
= 59 517
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1120 2175
imp 733 2176
all 2177
imp 2178 89
imp 2170 2179
imp 2180 89
imp 2181 89
imp 2166 2182
imp 2183 89
imp 373 126
imp 733 2185
imp 2184 2186
= 70 517
imp 2188 89
all 2189
imp 2190 89
= 59 524
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 428 2196
imp 733 2197
all 2198
imp 2199 89
imp 2191 2200
imp 2201 89
imp 2202 89
imp 838 2203
imp 2204 89
imp 2174 113
imp 733 2206
imp 2205 2207
all 2208
spec 1080 117 1321
spec 2209 5 2210
spec 2187 1 2211
mp 1191 2212 1321
mp 733 2213 1321
= 243 132
imp 2215 89
all 2216
imp 2217 89
* 132 1
= 2219 5
imp 2220 89
all 2221
imp 2222 89
imp 2223 767
imp 1181 2224
spec 775 1 1321
spec 774 17 2226
spec 2225 117 2227
mp 421 2228 1321
= 69 117
spec 2216 5 1321
= 353 1
* 5 17
= 1134 369
imp 2234 89
imp 1120 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 498 2240
imp 2241 89
imp 1133 2242
imp 2243 89
imp 2244 1178
imp 2170 2245
= 2219 17
imp 2247 89
all 2248
imp 2249 89
= 117 0
imp 2251 196
= 1097 17
imp 2253 89
imp 1095 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 364 2259
imp 2260 89
imp 2252 2261
imp 2262 89
imp 2263 768
imp 2250 2264
all 2265
spec 1176 5 1321
spec 2266 117 2267
spec 2246 17 2268
mp 1181 2269 1321
mp 1214 2270 1321
* 1 117
= 243 2272
spec 66 17 1321
spec 2273 5 2274
subst 2232 2233 117 2271 2275
mp 2230 2231 2276
intro 2277
mp 2218 2229 2278
mp 502 2214 2279
intro 2280
mp 1194 1321 1321
intro 2282
intro 2283
mp 1196 1321 2284
intro 2285
dne 2286
mp 1194 2281 2287
intro 2288
mp 421 1321 1321
intro 2290
intro 2291
mp 1196 1321 2292
intro 2293
dne 2294
mp 421 2289 2295
intro 2296
mp 1197 1321 1321
intro 2298
intro 2299
mp 1199 1321 2300
intro 2301
dne 2302
mp 1197 2297 2303
intro 2304
mp 733 1321 1321
intro 2306
intro 2307
mp 1199 1321 2308
intro 2309
dne 2310
mp 733 2305 2311
intro 2312
mp 1200 2313 1321
intro 2314
mp 1185 1321 1321
intro 2316
intro 2317
mp 1187 1321 2318
intro 2319
dne 2320
mp 1185 2315 2321
intro 2322
mp 1181 1321 1321
intro 2324
intro 2325
mp 1187 1321 2326
intro 2327
dne 2328
mp 1181 2323 2329
intro 2330
mp 1188 1321 1321
intro 2332
intro 2333
mp 1190 1321 2334
intro 2335
dne 2336
mp 1188 2331 2337
intro 2338
mp 838 1321 1321
intro 2340
intro 2341
mp 1190 1321 2342
intro 2343
dne 2344
mp 838 2339 2345
intro 2346
mp 1191 2347 1321
intro 2348
intro 2349
intro 2350
gen 2351
gen 2352
gen 2353
gen 2354
mp 1221 2162 2355
intro 2356
= 153 17
imp 2251 89
= 151 1
= 151 2219
= 1097 117
imp 2362 89
imp 1095 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 364 2368
imp 2369 89
imp 2252 2370
imp 2371 89
imp 2251 958
= 152 117
imp 2374 89
imp 1095 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 364 2380
imp 2381 89
imp 2373 2382
imp 2383 89
= 132 0
imp 2385 1115
* 369 117
+ 2387 1
= 2388 132
imp 2389 89
imp 1344 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 1537 2395
imp 2396 89
imp 2386 2397
imp 2398 89
imp 2385 196
* 369 5
+ 2401 1
= 2402 132
imp 2403 89
imp 1344 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 1537 2409
imp 2410 89
imp 2400 2411
imp 2412 89
imp 2413 1103
imp 2399 2414
= 369 0
imp 2416 958
= 221 517
imp 2418 89
all 2419
imp 2420 89
= 7 524
imp 2422 89
all 2423
imp 2424 89
* 517 17
+ 2426 1
= 2427 369
imp 2428 89
imp 2425 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2421 2434
imp 2435 89
imp 2417 2436
imp 2437 89
imp 2416 196
* 517 5
+ 2440 1
= 2441 369
imp 2442 89
imp 2425 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2421 2448
imp 2449 89
imp 2439 2450
imp 2451 89
imp 2452 109
imp 2438 2453
all 2454
= 1121 517
imp 2456 89
imp 1120 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 498 2462
imp 2463 89
imp 1116 2464
imp 2465 89
= 1134 517
imp 2467 89
imp 1120 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 498 2473
imp 2474 89
imp 1133 2475
imp 2476 89
imp 2477 109
imp 2466 2478
all 2479
all 2480
spec 1150 17 1321
spec 2481 117 2482
spec 2455 5 2483
spec 2415 1 2484
mp 2384 2485 1321
+ 243 0
= 2487 17
imp 2488 89
imp 364 2489
imp 2490 89
imp 2385 958
* 369 17
+ 2493 1
= 2494 132
imp 2495 89
imp 1344 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 1537 2501
imp 2502 89
imp 2492 2503
imp 2504 89
imp 2365 2505
imp 2406 2438
all 2507
= 1152 369
imp 2509 89
imp 428 2510
imp 2511 89
imp 2512 2466
all 2513
all 2514
spec 1160 17 1321
spec 2515 117 2516
spec 2508 1 2517
spec 2506 0 2518
= 0 117
imp 2520 89
= 2 132
imp 2522 89
all 2523
imp 2524 89
= 0 1
imp 2526 89
imp 2527 234
imp 102 2528
spec 215 0 1321
spec 2529 117 2530
spec 102 117 1321
mp 2525 2531 2532
refl 0
law 2534
subst 196 0 117 1321 2535
mp 2251 1321 2536
intro 2537
mp 2521 2533 2538
mp 364 1321 2539
+ 1096 0
= 2541 1
= 1 1096
* 1 132
= 2219 2544
spec 66 117 1321
spec 2545 1 2546
refl 243
law 2548
subst 2543 243 2272 2547 2549
+ 2272 0
add0 2272
law 2552
+ 1 0
= 2541 2554
refl 2487
law 2556
subst 2555 243 2272 2547 2557
subst 2542 2551 2272 2553 2558
subst 2542 2272 243 2550 2559
subst 2542 243 17 1321 2560
mp 2488 2540 2561
intro 2562
mp 2491 2519 2563
mp 2372 2486 2564
refl 153
law 2566
subst 2361 5 1 2565 2567
subst 2360 243 17 1321 2568
mp 2358 1321 2569
intro 2570
* 0 5
* 0 17
= 2573 1
= 2572 1
= 2572 64
= 1 132
refl 117
law 2578
subst 2577 117 0 1321 2579
refl 48
law 2581
subst 2576 0 117 2580 2582
subst 2575 243 17 1321 2583
= 1 2572
spec 49 1 1321
subst 2585 48 0 2586 2582
spec 49 5 1321
subst 2574 0 48 2587 2588
subst 2574 48 17 2584 2589
* 1 17
= 151 2591
subst 2592 117 0 1321 2567
subst 2360 2572 17 2590 2593
mp 2358 1321 2594
intro 2595
mp 2359 2571 2596
intro 2597
dne 2598
mp 2358 1321 2599
intro 2600
gen 2601
mp 246 1321 2602
intro 2603
dne 2604
intro 2605
intro 2606
gen 2607
gen 2608
gen 2609
mp 1177 2357 2610
intro 2611
= 0 17
imp 234 2527
spec 194 0 1321
spec 2614 17 2615
= 221 173
imp 2617 89
all 2618
imp 2619 89
imp 191 234
imp 2620 2621
imp 113 234
imp 230 2623
all 2624
spec 130 51 1321
spec 2625 198 2626
spec 2622 17 2627
imp 102 225
spec 180 0 1321
spec 2629 1 2630
spec 102 1 1321
mp 102 2631 2632
mp 225 2628 2633
mp 428 1321 1321
intro 2635
intro 2636
mp 1155 1321 2637
intro 2638
dne 2639
mp 428 2634 2640
mp 498 2616 2641
subst 2033 17 0 1321 2124
mp 2613 2642 2643
intro 2644
dne 2645
intro 2646
mp 1116 1321 2647
spec 1126 1 1321
mp 1156 2649 1321
intro 2650
intro 2651
mp 1129 2648 2652
intro 2653
intro 2654
gen 2655
gen 2656
gen 2657
gen 2658
mp 1161 2612 2659
intro 2660
imp 1115 89
mp 1129 1321 1321
intro 2663
intro 2664
mp 1131 1321 2665
intro 2666
dne 2667
imp 2613 89
spec 2529 17 2530
mp 1573 2670 1599
subst 196 0 17 1321 2535
mp 1115 1321 2672
intro 2673
mp 2669 2671 2674
mp 498 2668 2675
= 152 369
imp 2677 89
imp 1095 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 364 2683
imp 2684 89
imp 2373 2685
mp 2684 1321 1321
intro 2687
intro 2688
mp 2686 1321 2689
intro 2690
dne 2691
mp 364 2692 2539
= 117 17
imp 2694 192
+ 1086 5
= 2696 369
imp 2697 89
imp 516 2698
imp 2699 89
* 369 132
+ 2701 17
= 2702 517
imp 2703 89
imp 1469 2704
imp 2705 89
= 2388 517
imp 2707 89
imp 1344 2708
imp 2709 89
= 132 117
imp 2711 1104
imp 2712 89
imp 2710 2713
imp 2706 2714
= 567 524
imp 2716 89
all 2717
imp 2718 89
* 517 369
+ 2720 117
= 2721 524
imp 2722 89
imp 2719 2723
imp 2724 89
= 2441 524
imp 2726 89
imp 2425 2727
imp 2728 89
= 369 5
imp 2058 89
imp 2730 2731
imp 2732 89
imp 2729 2733
imp 2725 2734
all 2735
* 524 517
+ 2737 17
= 2738 695
imp 2739 89
imp 1785 2740
imp 2741 89
= 7 695
imp 2743 89
all 2744
imp 2745 89
* 524 5
+ 2747 1
= 2748 695
imp 2749 89
imp 2746 2750
imp 2751 89
= 517 5
imp 2753 1104
imp 2754 89
imp 2752 2755
imp 2742 2756
all 2757
all 2758
= 670 1256
imp 2760 89
all 2761
imp 2762 89
* 695 117
+ 2764 17
= 2765 1256
imp 2766 89
imp 2763 2767
imp 2768 89
= 7 1256
imp 2770 89
all 2771
imp 2772 89
* 695 5
+ 2774 1
= 2775 1256
imp 2776 89
imp 2773 2777
imp 2778 89
imp 2779 1106
imp 2769 2780
all 2781
all 2782
all 2783
= 1087 1263
imp 2785 89
imp 1085 2786
imp 2787 89
= 1097 1263
imp 2789 89
imp 1095 2790
imp 2791 89
imp 2792 1106
imp 2788 2793
all 2794
all 2795
all 2796
all 2797
spec 1113 369 1321
spec 2798 132 2799
spec 2784 117 2800
spec 2759 5 2801
spec 2736 17 2802
spec 2715 1 2803
mp 2700 2804 1321
mp 2680 2805 1321
mp 2694 1321 1321
intro 2807
intro 2808
mp 2695 2806 2809
intro 2810
dne 2811
intro 2812
mp 2677 1321 1321
intro 2814
intro 2815
mp 2679 1321 2816
intro 2817
dne 2818
mp 2677 2813 2819
intro 2820
mp 1095 1321 1321
intro 2822
intro 2823
mp 2679 1321 2824
intro 2825
dne 2826
mp 1095 2821 2827
intro 2828
mp 2680 2829 1321
mp 2694 1321 2830
intro 2831
gen 2832
mp 2682 2693 2833
intro 2834
dne 2835
intro 2836
mp 1122 1321 1321
intro 2838
intro 2839
mp 1124 1321 2840
intro 2841
dne 2842
mp 1122 2837 2843
intro 2844
mp 1120 1321 1321
intro 2846
intro 2847
mp 1124 1321 2848
intro 2849
dne 2850
mp 1120 2845 2851
intro 2852
mp 1125 2853 1321
mp 37 1321 2854
intro 2855
gen 2856
mp 1127 2676 2857
intro 2858
dne 2859
mp 109 1321 2860
intro 2861
mp 1133 1321 1321
intro 2863
intro 2864
mp 1144 1321 2865
intro 2866
dne 2867
mp 1115 2868 1321
refl 1
law 2870
subst 822 1 0 2869 2871
mp 1116 1321 1321
intro 2873
intro 2874
mp 1131 1321 2875
intro 2876
dne 2877
mp 1115 2878 1321
subst 1103 0 1 2872 2879
mp 109 1321 2880
intro 2881
mp 2662 2862 2882
intro 2883
dne 2884
intro 2885
intro 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 1151 2661 2891
intro 2892
= 369 198
imp 2894 89
all 2895
spec 342 132 1321
= 221 288
imp 2898 89
all 2899
imp 2900 89
= 221 566
imp 2902 89
all 2903
imp 2904 89
imp 1581 234
imp 2905 2906
spec 2625 173 2626
spec 2907 132 2908
spec 2629 17 2630
mp 1573 2910 1599
mp 2901 2909 2911
mp 1085 1321 1321
intro 2913
intro 2914
mp 1090 1321 2915
intro 2916
dne 2917
mp 1085 2912 2918
mp 1537 2897 2919
= 132 17
imp 1102 89
imp 2921 2922
imp 2923 89
= 567 6
imp 2925 89
all 2926
imp 2927 89
* 198 132
+ 2929 117
= 2930 517
imp 2931 89
imp 2928 2932
imp 2933 89
* 198 17
+ 2935 5
= 2936 517
imp 2937 89
imp 178 2938
imp 2939 89
= 118 369
imp 2941 89
all 2942
imp 2943 89
= 1672 117
imp 2945 89
all 2946
imp 2947 89
+ 517 1
= 2949 5
imp 2950 89
all 2951
imp 2952 89
= 8 517
imp 2954 89
all 2955
imp 2956 89
= 369 1
imp 2957 2958
imp 2953 2959
spec 219 132 1321
spec 2960 17 2961
= 670 173
imp 2963 89
all 2964
imp 2965 89
* 6 117
+ 2967 17
= 2968 524
+ 58 132
= 2970 524
imp 2971 368
imp 2969 2972
imp 2966 2973
= 567 288
imp 2975 89
all 2976
imp 2977 89
* 173 5
+ 2979 117
= 2980 695
* 173 1
+ 2982 369
= 2983 695
imp 2984 209
imp 2981 2985
imp 2978 2986
all 2987
= 1388 566
imp 2989 89
all 2990
imp 2991 89
* 288 5
+ 2993 132
= 2994 1256
= 592 1256
imp 2996 209
imp 2995 2997
imp 2992 2998
all 2999
all 3000
= 574 1263
= 577 1263
imp 3003 209
imp 3002 3004
imp 572 3005
all 3006
all 3007
all 3008
= 574 1355
= 577 1355
imp 3011 209
imp 3010 3012
imp 572 3013
all 3014
all 3015
all 3016
all 3017
spec 586 517 1321
spec 3018 1 3019
spec 3009 5 3020
spec 3001 117 3021
spec 2988 17 3022
spec 2974 132 3023
mp 178 3024 1321
mp 2937 3025 1321
mp 2931 3026 1321
mp 2948 2962 3027
= 1388 173
imp 3029 89
all 3030
imp 3031 89
* 6 369
+ 3033 132
= 3034 524
+ 58 17
= 3036 524
imp 3037 2957
imp 3035 3038
imp 3032 3039
= 1427 288
imp 3041 89
all 3042
imp 3043 89
+ 2979 369
= 3045 695
+ 2982 117
= 3047 695
imp 3048 209
imp 3046 3049
imp 3044 3050
all 3051
= 1841 566
imp 3053 89
all 3054
imp 3055 89
+ 2993 517
= 3057 1256
imp 3058 2997
imp 3056 3059
all 3060
all 3061
spec 3009 117 3020
spec 3062 5 3063
spec 3052 132 3064
spec 3040 17 3065
mp 2928 3066 1321
mp 2931 3067 1321
mp 2937 3068 1321
mp 2944 3028 3069
mp 2921 1321 3070
+ 2929 5
= 2930 3072
+ 1 132
= 3074 42
imp 3075 2921
+ 1 369
= 3077 13
imp 3078 2730
all 3079
spec 46 117 1321
spec 3080 5 3081
spec 3076 2929 3082
= 3034 1
= 524 1
= 2968 3036
= 1 369
refl 132
law 3088
subst 3087 132 17 3070 3089
refl 2936
law 3091
subst 3086 17 132 3090 3092
= 1 2968
subst 3094 2936 517 1321 3092
subst 3085 2936 3072 3093 3095
subst 3084 517 3072 3096 1321
mp 3073 3083 3097
mp 1102 3071 3098
intro 3099
intro 3100
mp 2937 1321 1321
intro 3102
intro 3103
mp 2939 1321 3104
intro 3105
dne 3106
mp 2937 3101 3107
intro 3108
mp 178 1321 1321
intro 3110
intro 3111
mp 2939 1321 3112
intro 3113
dne 3114
mp 178 3109 3115
intro 3116
= 670 5
imp 3118 89
all 3119
imp 3120 89
+ 2272 17
= 3122 524
imp 3123 89
imp 3121 3124
imp 3125 89
subst 3126 369 198 1321 1321
mp 2940 3117 3127
intro 3128
mp 2931 1321 1321
intro 3130
intro 3131
mp 2933 1321 3132
intro 3133
dne 3134
mp 2931 3129 3135
intro 3136
mp 2928 1321 1321
intro 3138
intro 3139
mp 2933 1321 3140
intro 3141
dne 3142
mp 2928 3137 3143
intro 3144
* 1 369
+ 3146 132
= 3147 524
imp 3148 89
imp 1591 3149
imp 3150 89
subst 3151 369 198 1321 1321
mp 2934 3145 3152
mp 2924 1321 3153
intro 3154
gen 3155
mp 2896 2920 3156
intro 3157
dne 3158
intro 3159
intro 3160
gen 3161
gen 3162
gen 3163
gen 3164
gen 3165
gen 3166
mp 1114 2893 3167
intro 3168
spec 779 1 1321
spec 778 5 3170
spec 1068 1 1321
mp 733 3172 1321
mp 384 3173 1321
mp 421 3174 1321
intro 3175
mp 968 3171 3176
intro 3177
mp 1069 1321 1321
intro 3179
intro 3180
mp 1071 1321 3181
intro 3182
dne 3183
mp 1069 3178 3184
intro 3185
mp 1065 1321 1321
intro 3187
intro 3188
mp 1071 1321 3189
intro 3190
dne 3191
mp 1065 3186 3192
intro 3193
mp 1072 1321 1321
intro 3195
intro 3196
mp 1074 1321 3197
intro 3198
dne 3199
mp 1072 3194 3200
intro 3201
mp 1074 1321 2342
intro 3203
dne 3204
mp 838 3202 3205
intro 3206
mp 1075 3207 1321
intro 3208
intro 3209
intro 3210
gen 3211
gen 3212
gen 3213
mp 1081 3169 3214
intro 3215
spec 92 5 1321
mp 1046 1321 3217
imp 821 2033
imp 502 3219
all 3220
imp 3221 89
imp 2166 3222
imp 3223 89
spec 842 1 1321
spec 841 17 3225
mp 421 3226 1321
mp 733 3227 1321
mp 428 3228 1321
= 670 980
imp 3230 89
all 3231
imp 3232 89
= 729 132
imp 3234 89
all 3235
imp 3236 89
= 567 344
imp 3238 89
all 3239
imp 3240 89
imp 384 1182
imp 733 3242
all 3243
imp 821 2577
imp 373 3245
all 3246
imp 3247 89
imp 3237 3248
imp 3249 89
imp 3244 3250
imp 3241 3251
imp 733 3252
imp 3237 3253
spec 1041 17 1321
spec 3254 5 3255
mp 2166 3256 1321
mp 838 3257 1321
mp 3233 3258 1321
mp 1069 3259 1321
mp 3224 3229 3260
intro 3261
intro 3262
intro 3263
gen 3264
mp 1049 3218 3265
intro 3266
mp 1052 2340 3267
intro 3268
intro 3269
intro 3270
intro 3271
intro 3272
gen 3273
gen 3274
mp 1061 3216 3275
intro 3276
spec 342 1 1321
= 221 722
imp 3279 89
all 3280
imp 3281 89
imp 733 234
imp 3282 3283
spec 2625 722 2626
spec 3284 1 3285
spec 107 51 1321
mp 3282 3286 3287
mp 733 3288 1321
mp 234 3278 3289
imp 209 1066
imp 733 3291
all 3292
= 567 860
imp 3294 89
all 3295
imp 3296 89
imp 209 1182
imp 733 3298
all 3299
imp 3300 3250
imp 3297 3301
imp 3237 3302
spec 1028 17 1321
spec 3303 1 3304
mp 2166 3305 1321
subst 3241 5 198 1321 1321
mp 993 3306 3307
imp 1120 1182
imp 733 3309
spec 3310 1 1321
mp 733 3311 1321
subst 2033 17 6 1321 2124
spec 180 1 1321
spec 179 5 3314
mp 209 3315 1321
subst 191 6 17 3313 3316
mp 428 3312 3317
intro 3318
intro 3319
gen 3320
mp 3293 3308 3321
mp 3224 1321 3322
intro 3323
gen 3324
mp 201 3290 3325
intro 3326
dne 3327
intro 3328
intro 3329
intro 3330
intro 3331
gen 3332
gen 3333
mp 1042 3277 3334
intro 3335
= 866 132
imp 3337 89
all 3338
imp 3339 89
imp 3297 89
imp 3340 3341
imp 3342 89
imp 3343 113
all 3344
imp 3345 787
imp 733 3346
all 3347
imp 3348 89
imp 838 3349
imp 3350 89
imp 1024 3351
imp 3351 1024
imp 3353 89
imp 3352 3354
spec 1013 5 1321
mp 3353 1321 1321
intro 3357
intro 3358
mp 3355 3356 3359
intro 3360
dne 3361
imp 269 1066
imp 733 3363
spec 3364 1 1321
mp 733 3365 1321
imp 3121 89
imp 3367 269
spec 779 5 1321
spec 3368 1 3369
imp 3343 89
all 3371
spec 907 17 1321
= 567 132
imp 3374 89
all 3375
imp 3376 89
spec 186 117 1321
* 288 288
+ 3379 1
= 3380 132
imp 3381 89
all 3382
imp 3383 89
= 567 3379
imp 3385 89
all 3386
imp 3387 89
* 566 566
= 1388 3389
imp 3390 89
all 3391
imp 3392 89
+ 3389 1
= 3394 5
imp 3395 89
all 3396
imp 3397 89
imp 3398 1591
imp 3393 3399
= 1427 17
imp 3401 89
all 3402
imp 3403 89
imp 113 1838
imp 3404 3405
all 3406
* 173 173
spec 130 288 1321
spec 3407 3408 3409
spec 3400 117 3410
mp 3388 3411 1321
= 3380 344
imp 3413 89
all 3414
imp 3415 89
= 3394 980
imp 3417 89
all 3418
imp 3419 89
= 981 5
imp 3421 89
all 3422
imp 3423 89
imp 3424 3398
imp 3420 3425
* 568 568
+ 3427 1
= 3428 17
imp 3429 89
all 3430
imp 3431 89
= 3428 5
imp 3433 89
all 3434
imp 3435 89
imp 113 3436
imp 3432 3437
all 3438
* 1 1
spec 130 3408 1321
spec 3439 3440 3441
spec 3426 117 3442
= 567 17
imp 3444 89
all 3445
imp 3446 89
= 3394 69
imp 3448 89
all 3449
imp 3450 89
imp 1581 3451
imp 3447 3452
= 1388 117
imp 3454 89
all 3455
imp 3456 89
* 568 17
+ 3458 1
= 3459 153
imp 3460 89
all 3461
imp 3462 89
imp 113 3463
imp 3457 3464
all 3465
= 1427 117
imp 3467 89
all 3468
imp 3469 89
* 1426 17
+ 3471 1
= 3472 153
imp 3473 89
all 3474
imp 3475 89
imp 113 3476
imp 3470 3477
all 3478
all 3479
spec 162 173 1321
spec 3480 1 3481
spec 3466 173 3482
spec 3453 1 3483
= 670 17
imp 3485 89
all 3486
imp 3487 89
imp 126 1581
imp 912 3489
spec 1594 5 1595
spec 3490 1 3491
mp 3488 3492 1321
= 866 369
imp 3494 89
all 3495
imp 3496 89
= 1388 860
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3497 3502
imp 3503 89
imp 3504 126
spec 3505 1 1321
mp 3343 3506 1321
mp 113 3493 3507
mp 3121 3484 3508
mp 3121 3509 3508
mp 3416 3443 3510
mp 3340 1321 1321
intro 3512
intro 3513
mp 3342 1321 3514
intro 3515
dne 3516
mp 3340 3511 3517
mp 3384 3412 3518
mp 3377 3378 3519
mp 89 1321 3520
intro 3521
gen 3522
mp 3372 3373 3523
intro 3524
dne 3525
intro 3526
mp 777 3370 3527
mp 209 3366 3528
mp 421 3529 1321
intro 3530
intro 3531
intro 3532
gen 3533
mp 3348 2340 3534
intro 3535
mp 3351 3362 3536
intro 3537
intro 3538
intro 3539
gen 3540
gen 3541
mp 1029 3336 3542
intro 3543
mp 827 1321 2308
intro 3545
dne 3546
mp 733 1321 3547
imp 996 89
all 3549
spec 907 5 1321
= 174 117
imp 3552 89
all 3553
imp 3554 89
imp 3121 829
imp 2166 3556
imp 771 3557
spec 842 5 1321
spec 3558 17 3559
mp 1065 3560 1321
mp 838 3561 1321
imp 191 3121
imp 2966 3563
imp 113 1581
imp 3447 3565
all 3566
spec 130 6 1321
spec 3567 198 3568
spec 3564 17 3569
= 670 6
imp 3571 89
all 3572
imp 3573 89
imp 126 3574
spec 180 5 1321
spec 3575 1 3576
imp 3343 126
spec 3578 1 1321
mp 996 3579 1321
mp 113 3577 3580
mp 178 3570 3581
imp 3343 1120
spec 937 17 1321
mp 2166 1321 1321
intro 3585
intro 3586
mp 3223 1321 3587
intro 3588
dne 3589
mp 2166 3584 3590
spec 3583 1 3591
mp 996 3592 1321
mp 428 3582 3593
mp 3555 3562 3594
mp 3224 3595 1321
mp 89 1321 3596
intro 3597
gen 3598
mp 3550 3551 3599
intro 3600
dne 3601
intro 3602
intro 3603
intro 3604
gen 3605
mp 1005 3548 3606
intro 3607
intro 3608
mp 1009 1321 3609
spec 978 1 1321
mp 733 3611 1321
mp 829 3612 1321
imp 3504 113
all 3614
imp 3615 1066
imp 733 3616
spec 3617 1 1321
= 51 1
imp 3619 89
imp 3620 733
imp 234 3621
spec 215 51 1321
spec 3622 1 3623
spec 2529 1 2530
mp 102 3625 2632
spec 962 1 1321
spec 961 17 3627
= 64 17
spec 419 5 1321
= 2233 1
= 1 69
= 70 2591
spec 66 5 1321
spec 3633 1 3634
refl 59
law 3636
subst 3632 59 64 3635 3637
subst 3631 59 17 1321 3638
mp 3629 3630 3639
intro 3640
mp 421 3628 3641
spec 3284 17 3285
mp 3282 3643 3287
mp 2166 3644 1321
mp 498 2616 3645
mp 2613 3646 2643
intro 3647
mp 2662 3642 3648
subst 196 0 1 1321 2535
mp 196 3649 3650
intro 3651
mp 2527 3626 3652
mp 234 3624 3653
= 5 17
imp 3121 1104
spec 194 5 1321
spec 3656 17 3657
mp 3555 3658 1321
subst 822 1 51 1321 2871
spec 53 5 1321
subst 1043 51 1 3660 3661
subst 3632 59 5 3662 3637
subst 1103 59 17 1321 3663
mp 3655 3659 3664
intro 3665
refl 51
law 3667
subst 820 51 1 1321 3668
mp 820 3666 3669
intro 3670
mp 3620 3654 3671
mp 733 3618 3672
= 981 132
imp 3674 89
all 3675
imp 3676 89
* 117 117
+ 3678 1
= 3679 369
imp 3680 89
all 3681
imp 3682 89
imp 3683 3505
= 981 517
imp 3685 89
all 3686
imp 3687 89
= 866 517
imp 3689 89
all 3690
imp 3691 89
= 1427 860
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3692 3697
imp 3698 89
imp 3699 113
imp 3688 3700
all 3701
spec 1000 117 1321
spec 3702 5 3703
spec 3684 1 3704
all 1123
imp 3706 89
= 981 353
imp 3708 89
all 3709
imp 3710 89
= 3679 1086
imp 3712 89
all 3713
imp 3714 89
+ 1086 1
= 3716 5
imp 3717 89
all 3718
imp 3719 89
= 3679 5
imp 3721 89
all 3722
imp 3723 89
imp 3720 3724
imp 3715 3725
* 132 132
+ 3727 1
= 3728 17
imp 3729 89
all 3730
imp 3731 89
= 3728 5
imp 3733 89
all 3734
imp 3735 89
imp 113 3736
imp 3732 3737
all 3738
spec 130 344 1321
spec 3739 69 3740
spec 3726 117 3741
= 25 17
imp 3743 89
all 3744
imp 3745 89
= 118 132
imp 3747 89
all 3748
imp 3749 89
= 3679 1096
imp 3751 89
all 3752
imp 3753 89
imp 126 3754
imp 3750 3755
= 152 2401
imp 3757 89
all 3758
imp 3759 89
imp 113 3760
imp 1893 3761
all 3762
= 2494 153
imp 3764 89
all 3765
imp 3766 89
imp 113 3767
imp 2948 3768
all 3769
all 3770
spec 162 5 1321
spec 3771 17 3772
spec 3763 5 3773
spec 3756 5 3774
imp 122 89
imp 640 89
imp 3777 368
spec 211 17 1321
spec 3778 5 3779
mp 3776 3780 1321
mp 380 3775 3781
spec 97 5 1321
mp 3746 3782 3783
mp 3711 3742 3784
imp 2232 3720
spec 115 69 1321
spec 3786 117 3787
mp 2230 3788 1321
mp 3707 3785 3789
mp 3677 3705 3790
mp 3343 3791 1321
intro 3792
gen 3793
mp 3345 3673 3794
mp 421 3795 3641
mp 89 1321 3796
intro 3797
all 3578
spec 3617 5 1321
mp 838 3800 1321
= 3679 132
imp 3802 89
all 3803
imp 3804 89
= 3728 369
imp 3806 89
all 3807
imp 3808 89
imp 3504 640
imp 3809 3810
spec 3702 17 3703
spec 3811 1 3812
= 3679 353
imp 3814 89
all 3815
imp 3816 89
= 3728 1086
imp 3818 89
all 3819
imp 3820 89
imp 3720 3736
imp 3821 3822
* 369 369
+ 3824 1
= 3825 17
imp 3826 89
all 3827
imp 3828 89
= 3825 5
imp 3830 89
all 3831
imp 3832 89
imp 113 3833
imp 3829 3834
all 3835
spec 130 980 1321
spec 3836 69 3837
spec 3823 117 3838
= 118 117
imp 3840 89
all 3841
imp 3842 89
= 133 132
imp 3844 89
all 3845
imp 3846 89
= 3728 1096
imp 3848 89
all 3849
imp 3850 89
imp 640 3851
imp 3847 3852
= 1672 369
imp 3854 89
all 3855
imp 3856 89
= 2494 2401
imp 3858 89
all 3859
imp 3860 89
imp 113 3861
imp 3857 3862
all 3863
= 2949 117
imp 3865 89
all 3866
imp 3867 89
= 2427 153
imp 3869 89
all 3870
imp 3871 89
imp 113 3872
imp 3868 3873
all 3874
all 3875
spec 162 17 1321
spec 3876 17 3877
spec 3864 17 3878
spec 3853 5 3879
spec 97 17 1321
mp 3843 3880 3881
mp 122 3882 1321
mp 3817 3839 3883
mp 3707 3884 3789
mp 3805 3813 3885
mp 3343 3886 1321
intro 3887
gen 3888
mp 3799 3801 3889
mp 1065 3890 1321
mp 89 1321 3891
intro 3892
mp 205 3798 3893
intro 3894
dne 3895
mp 89 1321 3896
intro 3897
gen 3898
mp 272 1321 3899
intro 3900
dne 3901
intro 3902
mp 384 1321 1321
intro 3904
intro 3905
mp 969 1321 3906
intro 3907
dne 3908
mp 384 3903 3909
intro 3910
mp 969 1321 2308
intro 3912
dne 3913
mp 733 3911 3914
intro 3915
mp 970 1321 1321
intro 3917
intro 3918
mp 972 1321 3919
intro 3920
dne 3921
mp 970 3916 3922
intro 3923
mp 273 1321 1321
intro 3925
intro 3926
mp 972 1321 3927
intro 3928
dne 3929
mp 273 3924 3930
intro 3931
mp 973 3932 1321
mp 89 1321 3933
intro 3934
gen 3935
mp 975 3613 3936
intro 3937
dne 3938
intro 3939
dne 3940
intro 3941
mp 1005 1321 1321
intro 3943
intro 3944
mp 1007 1321 3945
intro 3946
dne 3947
mp 1005 3942 3948
intro 3949
mp 1007 1321 2308
intro 3951
dne 3952
mp 733 3950 3953
intro 3954
mp 1008 3955 1321
intro 3956
mp 1010 3610 3957
intro 3958
gen 3959
mp 1014 3544 3960
intro 3961
+ 860 1
= 3963 117
imp 3964 89
all 3965
imp 3966 89
= 567 3408
imp 3968 89
all 3969
imp 3970 89
+ 3408 1
= 3972 5
imp 3973 89
all 3974
imp 3975 89
imp 3976 1581
imp 3971 3977
* 198 198
spec 1594 3979 1595
spec 3978 17 3980
mp 993 1321 1321
intro 3982
intro 3983
mp 995 1321 3984
intro 3985
dne 3986
mp 993 3981 3987
= 3963 980
imp 3989 89
all 3990
imp 3991 89
= 3972 3678
imp 3993 89
all 3994
imp 3995 89
imp 3724 3976
imp 3996 3997
= 3380 17
imp 3999 89
all 4000
imp 4001 89
= 3380 5
imp 4003 89
all 4004
imp 4005 89
imp 113 4006
imp 4002 4007
all 4008
spec 130 3979 1321
spec 4009 344 4010
spec 3998 17 4011
= 3972 153
imp 4013 89
all 4014
imp 4015 89
imp 191 4016
imp 3555 4017
* 288 17
+ 4019 1
= 4020 1096
imp 4021 89
all 4022
imp 4023 89
imp 113 4024
imp 1348 4025
all 4026
* 566 17
+ 4028 1
= 4029 153
imp 4030 89
all 4031
imp 4032 89
imp 113 4033
imp 912 4034
all 4035
all 4036
spec 162 198 1321
spec 4037 5 4038
spec 4027 198 4039
spec 4018 5 4040
mp 384 4041 1321
mp 384 4042 1321
mp 3992 4012 4043
mp 985 4044 1321
mp 3967 3988 4045
mp 1568 1569 4046
intro 4047
mp 968 3171 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
mp 1001 3962 4054
intro 4055
spec 950 1 1321
mp 733 4057 1321
mp 829 4058 1321
imp 428 89
imp 733 4060
imp 4061 89
imp 4062 89
imp 421 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
spec 4066 1 1321
spec 961 5 3627
mp 273 4070 1321
= 0 5
spec 2614 5 2615
spec 3284 5 3285
mp 3282 4074 3287
mp 838 4075 1321
mp 230 4073 4076
refl 5
law 4078
subst 1018 5 0 1321 4079
mp 4072 4077 4080
intro 4081
mp 959 4071 4082
mp 196 4083 3650
intro 4084
mp 2527 3626 4085
mp 234 3624 4086
mp 820 1321 3669
intro 4088
mp 3620 4087 4089
mp 733 1321 4090
spec 215 1 1321
spec 214 5 4092
spec 966 1 1321
spec 965 5 4094
mp 273 4095 1321
mp 959 4096 4082
mp 209 4093 4097
mp 939 4098 1321
mp 384 4091 4099
intro 4100
mp 970 3925 4101
intro 4102
mp 973 4069 4103
intro 4104
intro 4105
mp 939 1321 1321
intro 4107
intro 4108
mp 941 1321 4109
intro 4110
dne 4111
mp 939 4106 4112
intro 4113
mp 821 1321 1321
intro 4115
intro 4116
mp 941 1321 4117
intro 4118
dne 4119
mp 821 4114 4120
intro 4121
mp 942 1321 1321
intro 4123
intro 4124
mp 944 1321 4125
intro 4126
dne 4127
mp 942 4122 4128
intro 4129
mp 944 1321 3927
intro 4131
dne 4132
mp 273 4130 4133
intro 4134
mp 945 4135 1321
mp 4068 1321 4136
intro 4137
gen 4138
mp 947 4059 4139
intro 4140
dne 4141
intro 4142
intro 4143
gen 4144
mp 979 4056 4145
intro 4146
all 1163
imp 4148 89
= 118 153
imp 4150 89
all 4151
imp 4152 89
= 133 151
imp 4154 89
all 4155
imp 4156 89
= 152 5
imp 4158 89
all 4159
imp 4160 89
imp 4161 640
imp 4157 4162
spec 1683 70 1684
spec 4163 5 4164
= 133 1096
imp 4166 89
all 4167
imp 4168 89
imp 234 4169
spec 264 17 1321
spec 4170 1 4171
mp 196 1321 3650
intro 4173
mp 2527 3626 4174
mp 234 4172 4175
mp 4153 4165 4176
= 153 1
imp 4178 4161
spec 115 70 1321
spec 4179 5 4180
mp 764 4181 1321
mp 4149 4177 4182
intro 4183
* 17 0
mul0 17
law 4186
= 153 243
refl 70
law 4189
subst 4188 1 0 1321 4190
subst 4178 4185 0 4187 4191
= 1 153
subst 4193 70 5 1321 4190
subst 1103 70 0 4192 4194
mp 958 1321 4195
intro 4196
mp 197 4184 4197
mp 122 1321 4198
intro 4199
gen 4200
mp 766 1321 4201
intro 4202
dne 4203
intro 4204
intro 4205
gen 4206
gen 4207
mp 967 4147 4208
intro 4209
spec 956 1 1321
subst 273 5 0 1321 1321
mp 955 4211 4212
mp 196 1321 4213
intro 4214
intro 4215
intro 4216
gen 4217
gen 4218
mp 963 4210 4219
intro 4220
subst 2585 48 5 1321 2582
subst 1103 48 0 2586 4222
mp 958 1321 4223
intro 4224
gen 4225
mp 954 1321 4226
intro 4227
dne 4228
intro 4229
gen 4230
mp 957 4221 4231
intro 4232
imp 1018 89
imp 4234 89
imp 821 4235
imp 4236 89
imp 4237 89
imp 421 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
spec 4241 1 1321
mp 939 4115 1321
intro 4245
mp 942 3925 4246
intro 4247
mp 945 4244 4248
intro 4249
mp 4243 1321 4250
intro 4251
dne 4252
intro 4253
intro 4254
gen 4255
mp 825 2306 4256
intro 4257
mp 828 1321 4258
intro 4259
dne 4260
intro 4261
intro 4262
gen 4263
mp 951 4233 4264
intro 4265
imp 996 428
imp 2166 4267
spec 934 5 1321
spec 4268 1 4269
mp 838 4270 1321
mp 885 4271 1321
intro 4272
gen 4273
intro 4274
gen 4275
mp 938 4266 4276
intro 4277
imp 277 428
spec 564 5 1321
spec 4279 1 4280
= 174 17
imp 4282 89
all 4283
imp 4284 89
spec 186 5 1321
= 981 17
imp 4287 89
all 4288
imp 4289 89
= 174 980
imp 4291 89
all 4292
imp 4293 89
= 670 3678
imp 4295 89
all 4296
imp 4297 89
imp 3724 3121
imp 4298 4299
spec 3567 344 3568
spec 4300 5 4301
spec 930 5 1321
mp 838 4303 1321
mp 4294 4302 4304
= 981 344
imp 4306 89
all 4307
imp 4308 89
= 3679 980
imp 4310 89
all 4311
imp 4312 89
imp 3424 3724
imp 4313 4314
spec 3739 3440 3740
spec 4315 5 4316
= 3679 69
imp 4318 89
all 4319
imp 4320 89
imp 126 4321
imp 122 4322
spec 3771 1 3772
spec 160 5 4324
spec 4323 1 4325
mp 113 4326 1321
mp 113 4327 1321
mp 4309 4317 4328
mp 878 1321 1321
intro 4330
intro 4331
mp 884 1321 4332
intro 4333
dne 4334
mp 878 4329 4335
mp 4290 4305 4336
mp 4285 4286 4337
intro 4338
mp 205 4281 4339
intro 4340
intro 4341
gen 4342
gen 4343
mp 935 4278 4344
intro 4345
* 51 5
s 4347
+ 4348 1
= 4349 344
imp 4350 89
all 4351
imp 4352 89
= 7 4348
imp 4354 89
all 4355
imp 4356 89
* 51 17
s 4358
= 174 4359
imp 4360 89
all 4361
imp 4362 89
+ 4359 1
= 4364 5
imp 4365 89
all 4366
imp 4367 89
imp 4368 191
imp 4363 4369
imp 113 3121
imp 3488 4371
all 4372
s 55
spec 130 198 1321
spec 4373 4374 4375
spec 4370 3440 4376
= 198 4374
= 6 1
imp 4379 191
spec 115 198 1321
spec 4380 4374 4381
= 1 4348
= 4348 1
+ 1 51
spec 15 1 1321
spec 14 51 4386
+ 5 51
= 1 4388
= 4388 1
s 2554
+ 5 0
s 4392
= 4393 198
add0 1
law 4395
refl 4391
law 4397
subst 4394 2554 1 4396 4398
addS 1 0
law 4400
subst 4390 4391 198 4399 4401
refl 4385
law 4403
subst 4389 4385 198 4402 4404
= 4348 198
spec 56 1 1321
refl 4374
law 4408
subst 4406 55 1 4407 4409
subst 4384 198 4385 4405 4410
subst 4384 4385 221 4387 4411
subst 4383 4374 221 4412 4409
subst 4379 4385 221 4387 4405
subst 4379 221 4374 4413 4414
mp 4378 4382 4415
mp 4357 4377 4416
= 4364 980
imp 4418 89
all 4419
imp 4420 89
imp 3424 4368
imp 4421 4422
* 51 117
s 4424
+ 4425 1
= 4426 17
imp 4427 89
all 4428
imp 4429 89
= 4426 5
imp 4431 89
all 4432
imp 4433 89
imp 113 4434
imp 4430 4435
all 4436
spec 130 4374 1321
spec 4437 3440 4438
spec 4423 3440 4439
= 4364 69
imp 4441 89
all 4442
imp 4443 89
imp 113 4444
imp 230 4445
imp 838 4446
= 4364 153
imp 4448 89
all 4449
imp 4450 89
imp 113 4451
imp 230 4452
imp 2166 4453
all 4454
all 4455
spec 924 51 1321
spec 4456 1 4457
spec 4455 1 4458
spec 4447 1 4459
mp 733 4460 1321
mp 234 4461 3289
spec 97 1 1321
mp 97 4462 4463
mp 4353 4440 4464
= 3440 3440
= 344 1
imp 4467 3424
spec 115 3440 1321
spec 4468 3440 4469
refl 3440
law 4471
mp 4466 4470 4472
mp 870 4465 4473
mp 4353 4417 4474
intro 4475
gen 4476
mp 931 4346 4477
intro 4478
= 914 4028
imp 4480 89
all 4481
imp 4482 89
s 2387
+ 4484 1
* 568 117
= 4485 4486
imp 4487 89
all 4488
imp 4489 89
+ 4486 1
= 4491 5
imp 4492 89
all 4493
imp 4494 89
= 4485 5
imp 4496 89
all 4497
imp 4498 89
imp 4495 4499
imp 4490 4500
* 517 132
s 4502
+ 4503 1
= 4504 17
imp 4505 89
all 4506
imp 4507 89
= 4504 5
imp 4509 89
all 4510
imp 4511 89
imp 113 4512
imp 4508 4513
all 4514
s 153
spec 130 4516 1321
spec 4515 2993 4517
spec 4501 70 4518
+ 151 51
+ 4520 1
= 4521 4028
imp 4522 89
all 4523
imp 4524 89
= 914 4520
imp 4526 89
all 4527
imp 4528 89
+ 2387 51
= 4485 4530
imp 4531 89
all 4532
imp 4533 89
+ 4530 1
= 4535 5
imp 4536 89
all 4537
imp 4538 89
imp 4539 4499
imp 4534 4540
+ 153 51
spec 4515 4542 4517
spec 4541 2993 4543
= 4516 4542
= 913 1
imp 4546 4499
spec 115 4516 1321
spec 4547 4542 4548
* 5 117
+ 51 4550
= 1 4520
= 4520 1
+ 4550 51
* 17 132
+ 4555 1
+ 1 4555
= 4556 4557
spec 15 4550 1321
spec 4558 51 4559
= 4520 4385
spec 2545 5 2546
refl 4542
law 4563
subst 4561 153 4550 4562 4564
subst 4553 4554 4551 4560 4565
subst 4552 4542 4551 4566 4564
s 4550
+ 4555 51
= 1 4569
= 4569 1
+ 4550 0
s 4572
+ 4555 0
s 4574
= 4575 198
add0 4550
law 4577
refl 4573
law 4579
subst 4576 4572 4550 4578 4580
addS 4550 0
law 4582
subst 4571 4573 4568 4581 4583
refl 4554
law 4585
subst 4570 4554 4568 4584 4586
= 913 198
refl 4516
law 4589
subst 4588 153 4550 4562 4590
subst 4546 4568 4554 4587 4591
subst 4546 4554 4551 4560 4592
subst 4546 4551 4542 4567 4593
mp 4545 4549 4594
mp 4529 4544 4595
+ 151 17
+ 4597 1
= 4598 4028
imp 4599 89
all 4600
imp 4601 89
= 4521 4597
imp 4603 89
all 4604
imp 4605 89
+ 2387 117
= 4535 4607
imp 4608 89
all 4609
imp 4610 89
+ 4607 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
imp 4616 4539
imp 4611 4617
+ 4502 51
+ 4619 1
= 4620 17
imp 4621 89
all 4622
imp 4623 89
= 4620 5
imp 4625 89
all 4626
imp 4627 89
imp 113 4628
imp 4624 4629
all 4630
+ 153 5
spec 130 4542 1321
spec 4631 4632 4633
spec 4618 2993 4634
= 152 151
imp 4636 89
all 4637
imp 4638 89
= 2388 2387
imp 4640 89
all 4641
imp 4642 89
+ 2387 5
= 4535 4644
imp 4645 89
all 4646
imp 4647 89
imp 234 4648
imp 4643 4649
+ 4502 1
= 4651 4502
imp 4652 89
all 4653
imp 4654 89
+ 4502 17
+ 4656 1
+ 4502 5
= 4657 4658
imp 4659 89
all 4660
imp 4661 89
imp 113 4662
imp 4655 4663
all 4664
* 524 369
+ 4666 1
= 4667 117
imp 4668 89
all 4669
imp 4670 89
+ 4666 17
+ 4672 1
= 4673 140
imp 4674 89
all 4675
imp 4676 89
imp 113 4677
imp 4671 4678
all 4679
all 4680
spec 149 153 1321
spec 4681 153 4682
spec 4665 51 4683
spec 4650 5 4684
spec 97 153 1321
mp 4639 4685 4686
mp 230 4687 1321
mp 4606 4635 4688
= 4632 2993
= 4597 1
imp 4691 4616
spec 115 4632 1321
spec 4692 2993 4693
+ 5 4550
= 1 4028
= 4028 1
+ 51 117
* 4698 5
+ 51 132
* 4700 17
= 4701 1
+ 4347 153
+ 4358 151
= 4704 1
+ 5 153
+ 17 151
= 4707 25
refl 4706
law 4709
subst 4708 153 4550 4562 4710
+ 1 151
= 4704 4712
spec 56 5 1321
refl 4703
law 4715
subst 4713 4347 5 4714 4716
subst 4705 4706 4695 4711 4717
* 4700 1
+ 55 2219
= 4719 4720
+ 51 5
* 4722 1
+ 55 59
= 4723 4724
all 4725
spec 80 51 1321
spec 4726 117 4727
spec 4721 5 4728
subst 4702 4703 4695 4718 4729
= 4028 2591
= 566 1
+ 117 51
= 133 3074
spec 15 117 1321
spec 4734 51 4735
+ 132 51
= 1 4737
= 4737 1
+ 117 0
s 4740
+ 132 0
s 4742
= 4743 198
add0 117
law 4745
refl 4741
law 4747
subst 4744 4740 117 4746 4748
addS 117 0
law 4750
subst 4739 4741 288 4749 4751
refl 4733
law 4753
subst 4738 4733 288 4752 4754
subst 4732 4733 4698 4736 4755
refl 2993
law 4757
subst 4731 288 4698 4756 4758
subst 4697 4699 4695 4730 4759
subst 4696 2993 4695 4760 4758
+ 4550 5
spec 4558 5 4559
= 4597 42
refl 4632
law 4765
subst 4764 153 4550 4562 4766
subst 4691 4762 4695 4763 4767
subst 4691 4695 2993 4761 4768
mp 4690 4694 4769
mp 4602 4689 4770
mp 4525 4596 4771
mp 4483 4519 4772
= 4491 1096
imp 4774 89
all 4775
imp 4776 89
imp 126 4777
imp 1392 4778
= 3472 2401
imp 4780 89
all 4781
imp 4782 89
imp 113 4783
imp 1431 4784
all 4785
= 1841 117
imp 4787 89
all 4788
imp 4789 89
* 1762 17
+ 4791 1
= 4792 153
imp 4793 89
all 4794
imp 4795 89
imp 113 4796
imp 4790 4797
all 4798
all 4799
spec 162 288 1321
spec 4800 17 4801
spec 4786 5 4802
spec 4779 1 4803
mp 912 4804 1321
mp 113 4805 1321
mp 4033 4773 4806
intro 4807
intro 4808
intro 4809
gen 4810
gen 4811
gen 4812
gen 4813
mp 925 4479 4814
intro 4815
= 866 173
imp 4817 89
all 4818
imp 4819 89
s 173
+ 4821 1
= 4822 860
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 907 4832
all 4833
= 866 0
imp 4835 89
all 4836
imp 4837 89
= 221 860
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4838 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
ind 907
spec 4846 0 1321
mp 857 4850 1321
intro 4851
mp 4848 4849 4852
= 866 566
imp 4854 89
all 4855
imp 4856 89
+ 1509 1
= 4858 860
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 996 4868
spec 903 5 1321
spec 4869 1 4870
mp 885 4871 1321
mp 901 1321 4872
intro 4873
gen 4874
mp 906 1321 4875
intro 4876
dne 4877
intro 4878
gen 4879
mp 4834 4853 4880
mp 908 4816 4881
intro 4882
= 3963 173
imp 4884 89
all 4885
imp 4886 89
* 1499 1499
= 4822 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
spec 899 198 1321
* 4821 4821
= 7 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 3976 4902
imp 4903 89
= 8 3408
imp 4905 89
all 4906
imp 4907 89
= 860 1
imp 4908 4909
imp 3976 4910
spec 219 3979 1321
spec 4911 6 4912
= 891 5
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
= 8 288
imp 4919 89
all 4920
imp 4921 89
imp 4918 4922
spec 779 6 1321
spec 4923 3979 4924
mp 4827 4925 1321
mp 4887 4913 4926
mp 882 1321 1321
intro 4928
intro 4929
mp 884 1321 4930
intro 4931
dne 4932
mp 882 4927 4933
spec 873 198 1321
subst 4904 3979 6 4934 4935
mp 4895 4896 4936
intro 4937
mp 901 1321 4938
intro 4939
spec 899 1 1321
= 25 173
imp 4942 89
all 4943
imp 4944 89
imp 126 3424
imp 985 4946
= 3679 17
imp 4948 89
all 4949
imp 4950 89
imp 113 3724
imp 4951 4952
all 4953
spec 130 3440 1321
spec 4954 5 4955
spec 4947 6 4956
mp 878 4957 4335
spec 107 5 1321
mp 4945 4958 4959
mp 4820 1321 4960
mp 4826 4961 1321
intro 4962
mp 4829 4941 4963
intro 4964
mp 901 1321 4965
intro 4966
mp 4827 4940 4967
intro 4968
dne 4969
intro 4970
gen 4971
gen 4972
mp 904 4883 4973
intro 4974
spec 97 3440 1321
mp 870 1321 4976
spec 864 1 1321
mp 864 4977 4978
intro 4979
gen 4980
mp 874 4975 4981
intro 4982
s 3440
+ 1 1
+ 4984 4985
= 4986 3979
spec 862 4985 1321
+ 5 5
+ 858 4989
= 4990 1
+ 1 3440
+ 1 4992
+ 51 4993
= 1 860
* 221 221
* 4722 4722
= 4997 1
+ 221 4992
+ 4722 1
+ 51 8
= 5000 5001
all 5002
spec 23 51 1321
spec 5003 1 5004
spec 5002 4992 5005
* 51 221
* 1 221
+ 5007 5008
* 51 4722
* 5 4722
+ 5010 5011
= 5012 1
+ 221 5008
+ 4722 5011
= 5015 5000
= 5011 1
+ 52 3440
* 5 51
+ 5019 344
+ 1 344
= 5020 5021
spec 53 1 1321
refl 5018
law 5024
subst 5022 52 1 5023 5025
* 5 221
+ 5019 59
= 5027 5028
spec 74 1 1321
spec 73 51 5030
spec 5029 1 5031
subst 5017 5018 4992 5026 5032
refl 5014
law 5034
subst 5016 5008 4992 5033 5035
+ 1 5011
= 5012 5037
= 5010 1
+ 850 55
+ 850 4347
= 5041 1
+ 51 55
+ 51 4347
= 5044 221
refl 5043
law 5046
subst 5045 55 1 4407 5047
+ 1 4347
= 5041 5049
spec 56 51 1321
refl 5040
law 5052
subst 5050 850 51 5051 5053
subst 5042 5043 221 5048 5054
= 5007 5040
* 51 8
+ 4347 55
= 5057 5058
all 5059
spec 74 51 1321
spec 5060 51 5061
spec 5056 1 5062
subst 5039 5040 221 5055 5063
refl 5009
law 5065
subst 5038 5007 221 5064 5066
subst 5013 5014 4999 5036 5067
spec 4726 1 4727
spec 4725 221 5069
subst 4998 5009 4999 5068 5070
subst 4998 4999 4994 5006 5071
* 221 198
* 4722 6
= 5074 4723
refl 5073
law 5076
subst 5075 198 221 4414 5077
* 1 6
= 860 5079
refl 3979
law 5081
subst 5080 198 221 4414 5082
subst 4909 5073 4996 5078 5083
subst 4909 4996 4994 5072 5084
subst 4995 3979 4994 5085 5082
+ 51 3440
+ 5087 4985
+ 51 344
+ 5089 4989
= 5090 1
+ 3440 4985
+ 51 5092
+ 344 4989
+ 51 5094
= 5095 221
= 5094 1
+ 3440 1
+ 1 5098
+ 344 5
+ 5 5100
= 5101 8
= 866 5021
spec 15 3440 1321
spec 5103 1 5104
refl 5099
law 5106
subst 5102 5098 4992 5105 5107
+ 344 8
+ 5 866
= 5109 5110
+ 980 8
+ 5 981
= 5112 5113
all 5114
spec 34 3440 1321
spec 5115 1 5116
spec 5111 1 5117
subst 5097 5099 4993 5108 5118
refl 5093
law 5120
subst 5096 5092 4993 5119 5121
+ 5089 1
+ 51 866
= 5123 5124
spec 5003 3440 5004
spec 5125 4985 5126
subst 5091 5093 4994 5122 5127
+ 1 4989
= 4990 5129
= 858 1
+ 3440 51
spec 5103 51 5104
+ 344 51
= 1 5134
= 5134 1
+ 3440 0
s 5137
+ 344 0
s 5139
= 5140 198
add0 3440
law 5142
refl 5138
law 5144
subst 5141 5137 3440 5143 5145
addS 3440 0
law 5147
subst 5136 5138 4984 5146 5148
refl 5132
law 5150
subst 5135 5132 4984 5149 5151
subst 5131 5132 5087 5133 5152
refl 4986
law 5154
subst 5130 4984 5087 5153 5155
subst 4991 5088 4994 5128 5156
subst 4991 4994 3979 5086 5157
mp 4987 4988 5158
intro 5159
gen 5160
mp 865 4983 5161
intro 5162
+ 844 0
= 5164 0
spec 847 0 1321
= 5164 1
+ 0 0
add0 0
law 5169
= 5164 2554
mul0 0
law 5172
refl 5164
law 5174
subst 5171 844 0 5173 5175
subst 5167 5168 0 5170 5176
mp 5165 5166 5177
intro 5178
mp 849 1321 5179
+ 51 0
= 5181 850
spec 852 0 1321
= 5181 1
= 1 850
refl 850
law 5186
subst 5185 850 51 5051 5187
add0 51
law 5189
subst 5184 51 850 5188 5190
mp 5182 5183 5191
intro 5192
mp 854 5180 5193
intro 5194
mp 857 5163 5195
intro 5196
= 17 51
imp 5198 89
imp 1104 829
imp 5199 5200
imp 771 5201
spec 833 5 1321
spec 5202 1 5203
mp 767 5204 1321
= 51 5
imp 733 3620
spec 194 51 1321
spec 5207 5 5208
mp 838 5209 1321
subst 1018 5 51 1321 4079
mp 5206 5210 5211
intro 5212
mp 819 5205 5213
spec 3656 1 3657
mp 191 5215 1321
mp 192 5214 5216
intro 5217
intro 5218
intro 5219
gen 5220
gen 5221
mp 843 5197 5222
intro 5223
mp 825 1321 1321
intro 5225
intro 5226
mp 827 1321 5227
intro 5228
dne 5229
spec 824 5 5230
mp 767 5231 1321
mp 819 5232 1321
mp 109 1321 5233
intro 5234
intro 5235
intro 5236
intro 5237
gen 5238
gen 5239
mp 834 5224 5240
intro 5241
imp 786 89
= 1 792
imp 5244 89
= 723 117
imp 5246 89
all 5247
imp 5248 89
imp 767 727
imp 802 5250
all 5251
spec 775 722 1321
spec 5252 1 5253
spec 5251 17 5254
* 722 6
= 5256 1
spec 725 6 1321
* 722 173
= 5259 1
s 792
+ 804 1
= 5262 5
imp 5263 89
all 5264
imp 5265 89
= 8 804
imp 5267 89
all 5268
imp 5269 89
spec 219 1 1321
spec 218 5261 5271
spec 257 1 1321
spec 256 5261 5273
mp 809 5274 1321
mp 5270 5272 5275
= 792 1
imp 5277 89
+ 782 1
= 5279 5
imp 5280 89
all 5281
imp 5282 89
* 722 117
+ 5284 51
+ 5285 1
= 5286 5
imp 5287 89
all 5288
imp 5289 89
= 782 1
imp 5291 89
s 5285
+ 5293 1
= 5294 5
imp 5295 89
all 5296
imp 5297 89
imp 5292 5298
imp 5290 5299
spec 215 792 1321
spec 5300 1 5301
spec 778 792 3170
mp 5243 5303 1321
mp 5283 5302 5304
= 1 782
refl 792
law 5307
subst 5306 792 1 1321 5308
mp 5244 1321 5309
intro 5310
mp 5278 5305 5311
mp 5266 5276 5312
subst 822 1 5261 5313 2871
+ 51 4989
+ 51 5315
= 1 804
= 804 1
+ 5315 51
+ 17 17
+ 51 5320
+ 5321 51
= 5322 1
+ 4989 51
+ 51 5324
+ 5320 51
+ 51 5326
= 5327 221
= 5326 1
+ 5 4722
+ 17 221
+ 51 25
= 5331 5332
+ 117 8
+ 5 118
= 5334 5335
all 5336
spec 34 5 1321
spec 5337 51 5338
spec 5333 5 5339
+ 5 4388
+ 17 51
+ 17 5342
= 5343 25
= 25 42
spec 15 5 1321
spec 5345 51 5346
refl 5341
law 5348
subst 5344 4388 4722 5347 5349
+ 5320 1
+ 17 25
= 5351 5352
= 164 5334
all 5354
spec 23 5 1321
spec 5355 5 5356
spec 5353 51 5357
subst 5329 5341 5330 5350 5358
subst 5329 5330 5315 5340 5359
refl 5325
law 5361
subst 5328 5324 5315 5360 5362
+ 5321 1
+ 51 5351
= 5364 5365
spec 5003 4989 5004
spec 5366 51 5367
subst 5323 5325 5316 5363 5368
s 5315
= 1 5322
+ 5315 0
s 5372
+ 5321 0
s 5374
= 5375 198
add0 5315
law 5377
refl 5373
law 5379
subst 5376 5372 5315 5378 5380
addS 5315 0
law 5382
subst 5323 5373 5370 5381 5383
refl 5319
law 5385
subst 5371 5319 5370 5384 5386
= 804 198
= 782 4385
= 781 1
+ 51 51
* 5391 5
* 5391 17
= 5393 1
+ 4347 4347
+ 4358 4358
= 5396 1
+ 5 4347
+ 17 4358
= 5399 25
refl 5398
law 5401
subst 5400 4347 5 4714 5402
+ 1 4358
= 5396 5404
refl 5395
law 5406
subst 5405 4347 5 4714 5407
subst 5397 5398 4989 5403 5408
* 5391 1
+ 55 55
= 5410 5411
spec 4726 51 4727
spec 5412 5 5413
subst 5394 5395 4989 5409 5414
= 781 2591
= 1 5391
= 5391 1
s 5181
= 5419 198
refl 5419
law 5421
subst 5420 5181 51 5190 5422
addS 51 0
law 5424
subst 5418 5419 722 5423 5425
refl 5391
law 5427
subst 5417 5391 722 5426 5428
refl 791
law 5430
subst 5416 722 5391 5429 5431
subst 5390 5392 4989 5415 5432
subst 5389 791 4989 5433 5308
subst 5291 5324 5315 5360 5434
refl 5261
law 5436
subst 5388 792 5315 5435 5437
subst 5318 5370 5319 5387 5438
subst 5318 5319 5316 5369 5439
subst 5317 5261 5316 5440 5437
* 5391 4722
+ 51 17
* 5391 5443
= 5444 1
+ 4722 4722
+ 5443 5443
= 5447 1
+ 51 5330
+ 17 5443
+ 51 5450
= 5451 221
refl 5449
law 5453
subst 5452 5330 5315 5340 5454
+ 5443 1
= 5456 5332
spec 5003 5 5004
spec 5457 4722 5458
subst 5448 5449 5316 5455 5459
+ 5010 5010
* 51 5443
+ 5462 5462
= 5463 1
+ 4722 5010
+ 5443 5462
= 5466 5456
= 5462 1
+ 850 4358
= 5469 1
+ 51 4358
= 5471 221
refl 5044
law 5473
subst 5472 4347 5 4714 5474
= 5469 5404
refl 5041
law 5477
subst 5476 850 51 5051 5478
subst 5470 5044 4722 5475 5479
spec 5056 5 5062
subst 5468 5041 4722 5480 5481
refl 5465
law 5483
subst 5467 5010 4722 5482 5484
+ 1 5462
= 5463 5486
refl 5461
law 5488
subst 5487 5010 4722 5482 5489
subst 5464 5465 5446 5485 5490
spec 5412 4722 5413
subst 5445 5461 5446 5491 5492
subst 5445 5446 5316 5460 5493
* 5391 6
* 5391 173
= 5496 5410
= 173 1
= 1 5342
= 5342 1
+ 17 0
s 5501
= 5502 198
add0 5
law 5504
refl 4393
law 5506
subst 5503 4392 5 5505 5507
addS 5 0
law 5509
subst 5500 4393 6 5508 5510
refl 4388
law 5512
subst 5499 4388 6 5511 5513
subst 5498 4388 4722 5347 5514
refl 5495
law 5516
subst 5497 6 4722 5515 5517
* 1 173
= 5259 5519
refl 5256
law 5521
subst 5520 722 5391 5429 5522
subst 5260 5495 5442 5518 5523
subst 5260 5442 5316 5494 5524
subst 5260 5316 5261 5441 5525
subst 5260 5261 1 5314 5526
mp 5257 5258 5527
intro 5528
mp 727 5255 5529
mp 421 5530 1321
mp 5249 1321 5531
intro 5532
mp 787 1321 5533
intro 5534
subst 822 1 792 1321 2871
subst 1066 792 1 5536 1321
mp 787 1321 5537
intro 5538
mp 5245 5535 5539
intro 5540
dne 5541
mp 787 1321 5542
intro 5543
= 7 5285
imp 5545 89
all 5546
imp 5547 89
imp 5548 1066
imp 733 5549
spec 5550 1 1321
mp 733 5551 1321
mp 786 5552 1321
mp 787 1321 5553
intro 5554
mp 5243 5544 5555
intro 5556
dne 5557
intro 5558
intro 5559
gen 5560
intro 5561
intro 5562
intro 5563
gen 5564
gen 5565
mp 817 5242 5566
intro 5567
imp 209 89
spec 564 1 1321
spec 563 5 5570
mp 5569 5571 1321
mp 191 1321 5572
intro 5573
dne 5574
intro 5575
gen 5576
gen 5577
mp 780 5568 5578
intro 5579
* 369 1
= 5581 117
imp 5582 89
all 5583
imp 5584 89
* 132 59
= 5586 17
spec 5583 59 1321
* 369 69
= 5589 1
* 1096 1
* 2493 5
= 5592 1
= 5592 64
refl 5591
law 5595
subst 5594 1096 117 1321 5596
subst 5593 243 17 1321 5597
= 1 5592
* 2493 1
* 369 70
= 5600 5601
* 2440 1
* 517 59
= 5603 5604
all 5605
spec 86 132 1321
spec 5606 5 5607
spec 5602 1 5608
subst 5599 5591 5586 5609 5596
subst 5590 5591 17 5598 5610
mp 5587 5588 5611
intro 5612
mp 5585 1321 5613
intro 5614
gen 5615
mp 246 1321 5616
intro 5617
dne 5618
mp 2250 1321 5619
intro 5620
gen 5621
mp 246 1321 5622
intro 5623
dne 5624
intro 5625
intro 5626
gen 5627
gen 5628
gen 5629
mp 776 5580 5630
intro 5631
spec 97 722 1321
mp 748 1321 5633
mp 727 1321 1321
spec 186 1 1321
= 174 722
imp 5637 89
all 5638
imp 5639 89
imp 733 191
imp 5640 5641
spec 4373 722 4375
spec 5642 1 5643
mp 752 5644 1321
mp 733 5645 1321
mp 185 5636 5646
intro 5647
dne 5648
intro 5649
intro 5650
gen 5651
mp 755 5635 5652
intro 5653
mp 758 5634 5654
intro 5655
intro 5656
gen 5657
mp 763 5632 5658
intro 5659
= 8 722
imp 5661 89
all 5662
imp 5663 89
spec 218 722 5271
spec 256 722 5273
mp 738 5666 1321
mp 5664 5665 5667
mp 733 5668 1321
subst 822 1 722 5669 2871
subst 787 722 1 5670 1321
intro 5671
intro 5672
gen 5673
intro 5674
gen 5675
mp 744 5660 5676
intro 5677
imp 368 273
imp 234 5679
all 5680
+ 369 17
+ 5682 1
= 5683 5
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 234 5691
imp 5692 89
imp 5693 89
all 5694
+ 517 117
+ 5696 1
= 5697 5
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 276 5702
imp 5703 89
imp 5704 89
imp 234 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
spec 286 118 1321
spec 5710 5 5711
* 568 5
s 5713
= 567 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 132
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
= 174 524
imp 5728 89
all 5729
imp 5730 89
* 173 695
s 5732
= 7 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 5
= 1256 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
imp 5746 330
imp 5731 5747
all 5748
all 5749
imp 5750 89
imp 5727 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 704 655
imp 688 5760
all 5761
all 5762
imp 5763 89
all 5764
= 8 369
imp 5766 89
all 5767
imp 5768 89
imp 5769 273
imp 234 5770
all 5771
imp 5746 655
imp 5731 5773
all 5774
all 5775
imp 5776 89
all 5777
imp 5778 89
imp 2953 5779
imp 5772 5780
imp 234 5781
+ 524 1
= 5783 5
imp 5784 89
all 5785
imp 5786 89
* 173 1256
s 5788
= 7 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 5
= 1263 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
imp 5802 655
imp 516 5803
all 5804
all 5805
imp 5806 89
all 5807
imp 5808 89
imp 5787 5809
imp 276 5810
imp 234 5811
all 5812
+ 695 1
= 5814 5
imp 5815 89
all 5816
imp 5817 89
= 1355 526
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 523 5823
imp 5824 89
imp 5825 655
imp 516 5826
all 5827
all 5828
imp 5829 89
all 5830
imp 5831 89
imp 5818 5832
imp 276 5833
imp 234 5834
all 5835
all 5836
spec 668 132 1321
spec 5837 117 5838
spec 5813 17 5839
spec 5782 1 5840
mp 234 5841 1321
mp 5681 5842 1321
= 1672 5682
imp 5844 89
all 5845
imp 5846 89
= 2949 5696
imp 5848 89
all 5849
imp 5850 89
imp 5701 2953
imp 5851 5852
= 5783 17
imp 5854 89
all 5855
imp 5856 89
imp 113 5787
imp 5857 5858
all 5859
+ 132 5
spec 130 132 1321
spec 5860 5861 5862
spec 5853 1 5863
= 5861 5861
spec 5845 5 1321
refl 5861
law 5867
mp 5865 5866 5868
intro 5869
mp 5847 5864 5870
mp 5687 5871 1321
mp 1680 5843 5872
* 1426 5
s 5874
= 1388 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 369
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
= 174 695
imp 5889 89
all 5890
imp 5891 89
imp 5802 330
imp 5892 5893
all 5894
all 5895
imp 5896 89
imp 5888 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
s 4486
= 567 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 132
= 5 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
= 7 386
imp 5920 89
all 5921
imp 5922 89
* 1 386
+ 5924 5
= 132 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
= 117 5925
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5923 5937
imp 5938 89
imp 5932 5939
imp 5731 5940
all 5941
all 5942
imp 5943 89
imp 5919 5944
imp 5945 89
imp 5946 89
all 5947
imp 5769 421
imp 234 5949
all 5950
imp 2957 502
imp 234 5952
all 5953
* 1426 132
s 5955
= 174 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 17
= 5 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
= 369 526
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 523 5974
imp 5975 89
imp 5976 540
imp 5892 5977
all 5978
all 5979
imp 5980 89
imp 5969 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 269 5986
imp 5954 5987
imp 498 5988
imp 269 373
imp 234 5990
all 5991
= 174 389
imp 5993 89
all 5994
imp 5995 89
* 1 389
+ 5997 17
= 5 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
= 517 697
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 694 6010
imp 6011 89
= 117 697
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 694 6017
imp 6018 89
imp 6012 6019
imp 516 6020
all 6021
all 6022
imp 6023 89
imp 6005 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 368 6029
imp 5992 6030
imp 364 6031
all 6032
spec 556 1 1321
spec 555 5 6034
spec 6033 117 6035
spec 5989 17 6036
mp 230 6037 1321
mp 5951 6038 1321
= 5697 17
imp 6040 89
all 6041
imp 6042 89
= 118 5696
imp 6044 89
all 6045
imp 6046 89
+ 524 132
= 133 6048
imp 6049 89
all 6050
imp 6051 89
+ 6048 1
= 6053 5
imp 6054 89
all 6055
imp 6056 89
imp 6057 640
imp 6052 6058
spec 1683 5682 1684
spec 6059 5 6060
+ 17 369
= 6062 5682
spec 6045 369 1321
+ 1 117
= 118 6065
spec 15 17 1321
spec 6066 369 6067
mp 6063 6064 6068
intro 6069
mp 6047 6061 6070
mp 6043 6071 1321
mp 122 6039 6072
* 1762 5
s 6074
= 1427 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 517
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
= 174 1256
imp 6089 89
all 6090
imp 6091 89
* 173 1263
s 6093
= 7 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 5
= 1355 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
imp 6107 330
imp 6092 6108
all 6109
all 6110
imp 6111 89
imp 6088 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
spec 6118 1 1321
imp 5746 5939
imp 5731 6122
all 6123
all 6124
imp 6125 89
imp 5919 6126
imp 6127 89
spec 5900 17 1321
mp 5919 1321 1321
= 369 1244
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 1242 6135
imp 6136 89
= 132 1244
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 1242 6142
imp 6143 89
imp 6137 6144
imp 1785 6145
= 369 697
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 694 6151
imp 6152 89
imp 6012 6153
imp 6092 6154
all 6155
spec 6156 5 1321
spec 6146 1 6157
mp 5731 6158 1321
= 7 1258
imp 6160 89
all 6161
imp 6162 89
+ 1264 5
= 1263 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 6137
imp 1785 6172
imp 6107 6012
imp 6092 6174
all 6175
spec 6176 5 1321
spec 6173 1 6177
mp 5731 6178 1321
mp 5746 6179 1321
mp 5932 6159 6180
intro 6181
intro 6182
gen 6183
gen 6184
mp 6125 6130 6185
intro 6186
mp 6128 6129 6187
intro 6188
mp 5902 6121 6189
intro 6190
intro 6191
mp 5943 1321 1321
intro 6193
intro 6194
mp 5945 1321 6195
intro 6196
dne 6197
mp 5943 6192 6198
intro 6199
intro 6130
intro 6201
mp 5945 1321 6202
intro 6203
dne 6204
mp 5919 6200 6205
intro 6206
mp 5946 6207 1321
mp 6120 1321 6208
intro 6209
gen 6210
mp 5948 6073 6211
intro 6212
dne 6213
mp 5905 1321 6214
intro 6215
gen 6216
mp 5765 5873 6217
intro 6218
dne 6219
intro 6220
mp 5687 1321 1321
intro 6222
intro 6223
mp 5689 1321 6224
intro 6225
dne 6226
mp 5687 6221 6227
intro 6228
mp 5681 1321 1321
intro 6230
intro 6231
mp 5689 1321 6232
intro 6233
dne 6234
mp 5681 6229 6235
intro 6236
mp 5690 1321 1321
intro 6238
intro 6239
mp 5692 1321 6240
intro 6241
dne 6242
mp 5690 6237 6243
intro 6244
mp 234 1321 1321
intro 6246
intro 6247
mp 5692 1321 6248
intro 6249
dne 6250
mp 234 6245 6251
intro 6252
mp 5693 6253 1321
mp 5759 1321 6254
intro 6255
gen 6256
mp 5695 5712 6257
intro 6258
dne 6259
gen 6260
gen 6261
gen 6262
gen 6263
mp 721 5678 6264
intro 6265
= 174 132
imp 6267 89
all 6268
imp 6269 89
imp 704 5939
imp 6270 6271
all 6272
all 6273
imp 6274 89
all 6275
imp 6276 89
imp 269 6277
all 6278
spec 6278 5 1321
mp 3746 6280 3783
intro 6281
= 174 566
imp 6283 89
all 6284
imp 6285 89
imp 6286 6271
all 6287
all 6288
imp 6289 89
all 6290
imp 6291 89
imp 428 6292
imp 6278 6293
all 6294
= 2 17
imp 6296 89
all 6297
imp 6298 89
= 174 0
imp 6300 89
all 6301
imp 6302 89
imp 6303 656
all 6304
all 6305
imp 6306 89
all 6307
imp 6308 89
imp 6299 6309
ind 6278
= 517 5925
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 5923 6316
imp 6317 89
= 0 323
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 312 6323
imp 6324 89
imp 6318 6325
imp 6303 6326
all 6327
all 6328
spec 6307 0 1321
imp 102 3121
imp 1541 6331
spec 3567 0 3568
spec 6332 5 6333
mp 6303 6334 1321
spec 102 5 1321
mp 6299 6335 6336
mp 4285 4286 6337
intro 6338
dne 6339
intro 6340
intro 6341
gen 6342
gen 6343
mp 6329 6330 6344
intro 6345
intro 6346
mp 6310 6311 6347
mp 269 1321 1321
= 174 568
imp 6350 89
all 6351
imp 6352 89
imp 5746 540
imp 6353 6354
all 6355
all 6356
imp 6357 89
all 6358
imp 6359 89
imp 1251 89
all 6361
imp 704 89
all 6363
imp 6364 89
= 1256 323
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 312 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
all 6375
spec 340 369 1321
spec 6376 132 6377
spec 6365 5 6378
= 174 1426
imp 6380 89
all 6381
imp 6382 89
imp 5802 6019
imp 6383 6384
all 6385
all 6386
imp 6387 89
all 6388
imp 6389 89
* 566 369
s 6391
= 174 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 17
= 5 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
imp 6153 6019
imp 688 6406
all 6407
all 6408
imp 6409 89
imp 6405 6410
imp 6411 89
imp 6412 89
all 6413
imp 5769 2174
imp 234 6415
all 6416
* 568 517
s 6418
= 174 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 17
= 5 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
= 517 5739
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 5737 6437
imp 6438 89
= 117 5739
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 5737 6444
imp 6445 89
imp 6439 6446
imp 5731 6447
all 6448
all 6449
imp 6450 89
imp 6432 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 5769 6456
imp 6417 6457
imp 1537 6458
imp 269 2195
imp 234 6460
all 6461
* 288 524
s 6463
= 174 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 17
= 5 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
= 524 5795
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 5793 6482
imp 6483 89
= 117 5795
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 5793 6489
imp 6490 89
imp 6484 6491
imp 516 6492
all 6493
all 6494
imp 6495 89
imp 6477 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 2957 6501
imp 6462 6502
imp 2421 6503
all 6504
= 695 526
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 523 6510
imp 6511 89
imp 6512 540
imp 516 6513
all 6514
all 6515
imp 6516 89
imp 512 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 269 6522
imp 505 6523
imp 498 6524
all 6525
all 6526
spec 556 5 1321
spec 6527 117 6528
spec 6505 17 6529
spec 6459 1 6530
mp 364 6531 1321
= 8 524
imp 6533 89
all 6534
imp 6535 89
imp 6536 2174
imp 234 6537
spec 6538 1 1321
mp 234 6539 1321
= 133 517
imp 6541 89
all 6542
imp 6543 89
= 25 369
imp 6545 89
all 6546
imp 6547 89
imp 1680 113
imp 6548 6549
spec 130 1 1321
spec 129 117 6551
spec 6550 369 6552
mp 368 6553 1321
mp 6544 6554 1321
mp 2957 6540 6555
intro 6556
intro 6557
gen 6558
mp 376 6532 6559
= 5783 132
imp 6561 89
all 6562
imp 6563 89
= 25 695
imp 6565 89
all 6566
imp 6567 89
imp 5818 113
imp 6568 6569
spec 129 517 6551
spec 6570 117 6571
= 8 695
imp 6573 89
all 6574
imp 6575 89
imp 1422 6576
= 8 1256
imp 6578 89
all 6579
imp 6580 89
imp 5746 6581
all 6582
= 1263 323
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 312 6588
imp 6589 89
= 8 1263
imp 6591 89
all 6592
imp 6593 89
imp 6590 6594
all 6595
all 6596
spec 561 517 1321
spec 6597 369 6598
spec 6583 17 6599
spec 6577 1 6600
mp 1251 6601 1321
mp 6536 6572 6602
mp 6564 6603 1321
mp 368 6560 6604
= 174 1762
imp 6606 89
all 6607
imp 6608 89
imp 6107 6446
imp 6609 6610
all 6611
all 6612
imp 6613 89
all 6614
imp 6615 89
spec 6614 1 1321
= 5 369
imp 6618 89
= 670 524
imp 6620 89
all 6621
imp 6622 89
* 288 695
s 6624
= 7 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 5
= 517 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
= 132 6631
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6629 6643
imp 6644 89
imp 6638 6645
imp 6623 6646
= 369 5795
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 5793 6652
imp 6653 89
imp 6484 6654
imp 5892 6655
all 6656
spec 6657 5 1321
spec 6647 1 6658
mp 688 6659 1321
= 7 1350
imp 6661 89
all 6662
imp 6663 89
+ 1356 5
= 1355 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 6638
imp 6623 6673
* 173 1355
s 6675
= 7 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 5
= 1618 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
imp 6689 6484
imp 5892 6690
all 6691
spec 6692 5 1321
spec 6674 1 6693
mp 688 6694 1321
mp 5802 6695 1321
mp 6153 6660 6696
intro 6697
= 25 517
imp 6699 89
all 6700
imp 6701 89
imp 1104 3121
imp 126 6703
spec 215 5 1321
spec 6704 369 6705
imp 3574 126
spec 257 5 1321
spec 6707 369 6708
mp 6383 6709 1321
mp 6702 6706 6710
mp 6619 6711 1321
mp 688 6698 6712
mp 6019 1321 6713
intro 6714
* 6 695
s 6716
= 174 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 17
= 132 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
subst 1018 5 369 1321 4079
* 1762 695
s 6732
= 7 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 5
= 132 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
= 567 1471
imp 6747 89
all 6748
imp 6749 89
+ 1476 132
= 1263 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
* 1762 1263
s 6759
= 1388 6760
imp 6761 89
all 6762
imp 6763 89
* 1 6760
+ 6765 369
= 1355 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
= 7 6760
imp 6774 89
all 6775
imp 6776 89
+ 6765 5
= 1355 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6785 1894
imp 6773 6786
* 1802 1355
s 6788
= 174 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 17
= 1618 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
= 7 6789
imp 6803 89
all 6804
imp 6805 89
+ 6794 5
= 1618 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 109
imp 6802 6815
all 6816
* 288 1618
s 6818
= 174 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 17
= 1636 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
= 7 6819
imp 6833 89
all 6834
imp 6835 89
+ 6824 5
= 1636 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
imp 6844 109
imp 6832 6845
all 6846
all 6847
= 1649 467
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 465 6853
imp 6854 89
= 1649 622
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 621 6860
imp 6861 89
imp 6862 109
imp 6855 6863
all 6864
all 6865
all 6866
spec 635 1256 1321
spec 6867 695 6868
spec 6848 369 6869
spec 6817 117 6870
spec 6787 1 6871
mp 6758 6872 1321
mp 1484 6873 1321
subst 6746 117 1 6874 1321
intro 6875
* 6 1263
s 6877
= 174 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 17
= 1355 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
= 1 517
refl 369
law 6893
subst 6892 369 5 6731 6894
subst 6891 5 369 6895 1321
mp 1484 6876 6896
subst 6730 369 5 6731 6897
mp 6019 1321 6898
intro 6899
mp 6619 6715 6900
intro 6901
dne 6902
intro 6903
intro 6904
gen 6905
gen 6906
mp 6387 6617 6907
intro 6908
intro 6909
mp 6409 1321 1321
intro 6911
intro 6912
mp 6411 1321 6913
intro 6914
dne 6915
mp 6409 6910 6916
intro 6917
mp 6405 1321 1321
intro 6919
intro 6920
mp 6411 1321 6921
intro 6922
dne 6923
mp 6405 6918 6924
intro 6925
mp 6412 6926 1321
mp 6616 1321 6927
intro 6928
gen 6929
mp 6414 6605 6930
intro 6931
dne 6932
mp 6390 1321 6933
intro 6934
gen 6935
mp 6362 6379 6936
intro 6937
dne 6938
mp 6360 1321 6939
intro 6940
gen 6941
mp 6276 6349 6942
intro 6943
dne 6944
intro 6945
imp 191 113
imp 4945 6947
spec 129 198 6551
spec 6948 17 6949
spec 107 1 1321
mp 107 6950 6951
mp 428 6952 1321
mp 269 6946 6953
intro 6954
intro 6955
gen 6956
mp 6295 6348 6957
mp 6279 6282 6958
intro 6959
intro 6960
intro 6961
gen 6962
gen 6963
gen 6964
gen 6965
mp 669 6266 6966
intro 6967
+ 475 5
= 6969 369
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 621 6974
imp 6975 89
+ 475 17
= 6977 369
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 465 6982
imp 6983 89
= 670 6392
imp 6985 89
all 6986
imp 6987 89
* 6392 1
+ 6989 117
= 6990 517
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
= 7 6392
imp 6998 89
all 6999
imp 7000 89
+ 6989 5
= 7002 517
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7001 7007
imp 7008 89
imp 7009 1103
imp 6997 7010
* 6419 1
+ 7012 17
= 7013 524
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 6423 7018
imp 7019 89
= 7 6419
imp 7021 89
all 7022
imp 7023 89
+ 7012 5
= 7025 524
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 7032 109
imp 7020 7033
all 7034
= 592 695
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 591 7040
imp 7041 89
= 294 695
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 292 7047
imp 7048 89
imp 7049 109
imp 7042 7050
all 7051
all 7052
spec 611 132 1321
spec 7053 307 7054
spec 7035 5 7055
spec 7011 1 7056
+ 6397 5
= 517 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7001 7063
imp 7064 89
imp 7065 7009
* 519 1
+ 7067 5
= 7068 524
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 523 7073
imp 7074 89
imp 533 7075
all 7076
= 695 323
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 312 7082
imp 7083 89
= 314 695
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 312 7089
imp 7090 89
imp 7084 7091
all 7092
all 7093
spec 616 132 1321
spec 7094 117 7095
spec 7077 17 7096
spec 7066 5 7097
mp 474 7098 1321
mp 6984 7057 7099
spec 7066 1 7097
mp 629 7101 1321
mp 6976 7100 7102
intro 7103
intro 7104
gen 7105
gen 7106
gen 7107
gen 7108
gen 7109
mp 636 6968 7110
intro 7111
mp 312 1321 1321
intro 7113
intro 7114
mp 329 1321 7115
intro 7116
dne 7117
mp 312 1321 7118
mp 327 1321 1321
intro 7120
intro 7121
mp 329 1321 7122
intro 7123
dne 7124
spec 6979 1 1321
* 433 5
+ 7127 17
= 7128 1
subst 3087 132 323 1321 3089
= 7128 42
= 475 466
spec 66 308 1321
spec 7132 1 7133
refl 314
law 7135
subst 7131 313 322 7134 7136
subst 7129 323 132 7130 7137
mp 315 7126 7138
intro 7139
mp 6981 1321 7140
intro 7141
gen 7142
mp 326 7125 7143
intro 7144
dne 7145
mp 318 7119 7146
intro 7147
intro 7148
gen 7149
gen 7150
gen 7151
gen 7152
mp 617 7112 7153
intro 7154
imp 578 89
all 7156
+ 573 17
= 574 7158
= 3074 6065
imp 7160 2711
spec 3080 17 3081
spec 7161 573 7162
+ 3458 132
= 7164 1
= 517 1
* 568 1
+ 7167 117
+ 3458 117
= 7168 7169
imp 269 1103
imp 126 7171
spec 219 5 1321
spec 7172 1 7173
= 670 568
imp 7175 89
all 7176
imp 7177 89
= 567 1426
imp 7179 89
all 7180
imp 7181 89
+ 5713 117
= 7183 517
+ 7167 132
= 7185 517
imp 7186 209
imp 7184 7187
imp 7182 7188
= 1388 1762
imp 7190 89
all 7191
imp 7192 89
+ 5874 132
= 7194 524
* 1426 1
+ 7196 369
= 7197 524
imp 7198 209
imp 7195 7199
imp 7193 7200
all 7201
= 1427 1802
imp 7203 89
all 7204
imp 7205 89
+ 6074 369
= 7207 695
* 1762 1
+ 7209 17
= 7210 695
imp 7211 209
imp 7208 7212
imp 7206 7213
all 7214
all 7215
s 1256
= 567 7217
imp 7218 89
all 7219
imp 7220 89
* 1802 5
+ 7222 117
= 7223 1256
* 1802 1
+ 7225 17
= 7226 1256
imp 7227 209
imp 7224 7228
imp 7221 7229
all 7230
all 7231
all 7232
all 3009
spec 586 369 1321
spec 7234 132 7235
spec 7233 17 7236
spec 7216 117 7237
spec 7202 1 7238
spec 7189 5 7239
mp 7178 7240 1321
mp 578 7241 1321
mp 575 7242 1321
mp 113 7174 7243
= 1388 1426
imp 7245 89
all 7246
imp 7247 89
= 7164 517
= 7168 517
imp 7250 269
imp 7249 7251
imp 7248 7252
= 1427 1762
imp 7254 89
all 7255
imp 7256 89
+ 5874 369
= 7258 524
+ 7196 132
= 7260 524
imp 7261 209
imp 7259 7262
imp 7257 7263
all 7264
= 1841 1802
imp 7266 89
all 7267
imp 7268 89
+ 6074 517
= 7270 695
imp 7271 7212
imp 7269 7272
all 7273
all 7274
spec 7233 117 7236
spec 7275 17 7276
spec 7265 5 7277
spec 7253 1 7278
mp 572 7279 1321
mp 575 7280 1321
mp 578 7281 1321
mp 209 7244 7282
subst 1018 5 1 7283 4079
subst 822 1 5 7284 2871
refl 7158
law 7286
subst 7170 5 1 7285 7287
= 1 7183
refl 577
law 7290
subst 7289 577 369 1321 7291
subst 7166 577 7158 7288 7292
subst 7165 369 7158 7293 1321
mp 7159 7163 7294
mp 2694 1321 7295
intro 7296
gen 7297
mp 7157 1321 7298
intro 7299
dne 7300
mp 37 1321 7301
intro 7302
gen 7303
mp 595 1321 7304
intro 7305
dne 7306
intro 7307
mp 603 1321 1321
intro 7309
intro 7310
mp 605 1321 7311
intro 7312
dne 7313
mp 603 7308 7314
intro 7315
mp 292 1321 1321
intro 7317
intro 7318
mp 605 1321 7319
intro 7320
dne 7321
mp 292 7316 7322
intro 7323
mp 606 7324 1321
intro 7325
mp 596 1321 1321
intro 7327
intro 7328
mp 598 1321 7329
intro 7330
dne 7331
mp 596 7326 7332
intro 7333
mp 591 1321 1321
intro 7335
intro 7336
mp 598 1321 7337
intro 7338
dne 7339
mp 591 7334 7340
intro 7341
mp 599 7342 1321
intro 7343
intro 7344
gen 7345
gen 7346
gen 7347
gen 7348
mp 612 7155 7349
intro 7350
s 7164
+ 7352 1
= 7353 7164
imp 7354 89
all 7355
imp 7356 89
spec 186 574 1321
+ 7183 1
= 7359 7164
imp 7360 89
all 7361
imp 7362 89
= 7353 7183
imp 7364 89
all 7365
imp 7366 89
* 1426 117
+ 7368 369
s 7369
+ 7370 1
+ 3471 132
= 7371 7372
imp 7373 89
all 7374
imp 7375 89
+ 7372 1
= 7377 5
imp 7378 89
all 7379
imp 7380 89
= 7371 5
imp 7382 89
all 7383
imp 7384 89
imp 7381 7385
imp 7376 7386
* 1762 132
+ 7388 517
s 7389
+ 7390 1
= 7391 17
imp 7392 89
all 7393
imp 7394 89
= 7391 5
imp 7396 89
all 7397
imp 7398 89
imp 113 7399
imp 7395 7400
all 7401
s 574
spec 130 7403 1321
spec 7402 577 7404
spec 7387 574 7405
+ 3458 568
+ 7407 1
= 7408 7183
imp 7409 89
all 7410
imp 7411 89
= 7353 7407
imp 7413 89
all 7414
imp 7415 89
+ 7368 1426
= 7371 7417
imp 7418 89
all 7419
imp 7420 89
+ 7417 1
= 7422 5
imp 7423 89
all 7424
imp 7425 89
imp 7426 7385
imp 7421 7427
+ 573 566
spec 7402 7429 7404
spec 7428 577 7430
+ 3458 566
+ 7432 1
= 7433 7407
imp 7434 89
all 7435
imp 7436 89
= 7353 7432
imp 7438 89
all 7439
imp 7440 89
+ 7368 568
= 7371 7442
imp 7443 89
all 7444
imp 7445 89
+ 7442 1
= 7447 5
imp 7448 89
all 7449
imp 7450 89
imp 7451 7385
imp 7446 7452
+ 573 288
spec 7402 7454 7404
spec 7453 7429 7455
= 7403 7454
= 7352 1
imp 7458 7385
spec 115 7403 1321
spec 7459 7454 7460
= 1 7432
addS 573 117
law 7463
refl 7454
law 7465
subst 7462 7454 7403 7464 7466
mp 7457 7461 7467
mp 7441 7456 7468
= 3459 3458
imp 7470 89
all 7471
imp 7472 89
+ 7368 1
= 7474 7368
imp 7475 89
all 7476
imp 7477 89
+ 7368 5
= 7447 7479
imp 7480 89
all 7481
imp 7482 89
imp 1591 7483
imp 7478 7484
+ 7388 1
= 7486 7388
imp 7487 89
all 7488
imp 7489 89
+ 7388 17
+ 7491 1
+ 7388 5
= 7492 7493
imp 7494 89
all 7495
imp 7496 89
imp 113 7497
imp 7490 7498
all 7499
* 1802 369
+ 7501 1
= 7502 117
imp 7503 89
all 7504
imp 7505 89
+ 7501 17
+ 7507 1
= 7508 140
imp 7509 89
all 7510
imp 7511 89
imp 113 7512
imp 7506 7513
all 7514
all 7515
spec 149 573 1321
spec 7516 573 7517
spec 7500 288 7518
spec 7485 566 7519
spec 97 573 1321
mp 7473 7520 7521
mp 572 7522 1321
mp 7437 7469 7523
mp 7416 7431 7524
+ 5713 1
= 7526 7183
imp 7527 89
all 7528
imp 7529 89
= 7408 5713
imp 7531 89
all 7532
imp 7533 89
= 7422 3471
imp 7535 89
all 7536
imp 7537 89
= 3472 5
imp 7539 89
all 7540
imp 7541 89
imp 7542 7426
imp 7538 7543
+ 7388 1762
+ 7545 1
= 7546 17
imp 7547 89
all 7548
imp 7549 89
= 7546 5
imp 7551 89
all 7552
imp 7553 89
imp 113 7554
imp 7550 7555
all 7556
spec 130 7429 1321
spec 7557 576 7558
spec 7544 577 7559
* 568 173
+ 7561 1
= 7562 5713
imp 7563 89
all 7564
imp 7565 89
= 7408 7561
imp 7567 89
all 7568
imp 7569 89
* 1426 288
= 7422 7571
imp 7572 89
all 7573
imp 7574 89
+ 7571 1
= 7576 5
imp 7577 89
all 7578
imp 7579 89
imp 7580 7426
imp 7575 7581
* 566 6
spec 7557 7583 7558
spec 7582 576 7584
= 7429 7583
= 7407 1
imp 7587 7426
spec 115 7429 1321
spec 7588 7583 7589
= 1 7561
mulS 566 5
law 7592
refl 7583
law 7594
subst 7591 7583 7429 7593 7595
mp 7586 7590 7596
mp 7570 7585 7597
= 7576 5874
imp 7599 89
all 7600
imp 7601 89
imp 3121 7602
imp 1834 7603
= 1841 1762
imp 7605 89
all 7606
imp 7607 89
= 4792 6074
imp 7609 89
all 7610
imp 7611 89
imp 113 7612
imp 7608 7613
all 7614
+ 1802 1
= 7616 117
imp 7617 89
all 7618
imp 7619 89
* 1802 17
+ 7621 1
= 7622 153
imp 7623 89
all 7624
imp 7625 89
imp 113 7626
imp 7620 7627
all 7628
all 7629
spec 162 566 1321
spec 7630 566 7631
spec 7615 6 7632
spec 7604 1 7633
mp 1830 7634 1856
mp 191 7635 1321
mp 7566 7598 7636
mp 7534 7560 7637
= 577 577
spec 7528 17 1321
mp 7639 7640 7291
intro 7641
mp 7530 7638 7642
mp 7412 7525 7643
mp 7367 7406 7644
= 577 574
= 7183 1
imp 7647 7381
spec 115 577 1321
spec 7648 574 7649
= 1 7164
refl 574
law 7652
subst 7651 574 369 1321 7653
subst 7647 369 574 7654 1321
mp 7646 7650 7655
mp 7363 7645 7656
mp 7357 7358 7657
intro 7658
mp 191 7659 5572
intro 7660
dne 7661
intro 7662
intro 7663
intro 7664
gen 7665
gen 7666
gen 7667
gen 7668
gen 7669
gen 7670
mp 587 7351 7671
intro 7672
imp 277 269
spec 211 5 1321
spec 7674 1 7675
mp 205 7676 1321
mp 209 4093 7677
imp 1103 126
spec 115 5 1321
spec 7679 1 7680
subst 822 1 5 1321 2871
mp 109 7681 7682
mp 113 1321 7683
intro 7684
mp 939 7678 7685
intro 7686
gen 7687
gen 7688
mp 565 7673 7689
intro 7690
+ 5 322
= 7692 132
spec 6546 322 1321
* 5 433
+ 17 7695
= 7696 1
spec 5345 322 5346
subst 7697 323 132 7130 7698
mp 7693 7694 7699
intro 7700
mp 6548 1321 7701
intro 7702
gen 7703
mp 326 7125 7704
intro 7705
dne 7706
intro 7707
gen 7708
gen 7709
gen 7710
gen 7711
mp 562 7691 7712
intro 7713
s 3033
* 7715 1
* 6392 17
s 7717
= 7716 7718
imp 7719 89
all 7720
imp 7721 89
imp 1120 7722
all 7723
imp 7724 89
all 7725
imp 209 373
imp 234 7727
all 7728
* 6 517
s 7730
* 7731 1
* 1238 17
s 7733
= 7732 7734
imp 7735 89
all 7736
imp 7737 89
imp 428 7738
all 7739
imp 7740 89
all 7741
imp 7742 89
imp 7729 7743
imp 364 7744
spec 447 17 1321
spec 7745 5 7746
mp 498 7747 1321
mp 505 7748 1321
+ 6397 117
= 5 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 6988 7755
imp 7756 89
imp 704 6019
imp 688 7758
all 7759
all 7760
imp 7761 89
imp 7757 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
s 7127
* 432 369
+ 7769 17
* 7768 7770
+ 369 7771
= 7772 467
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 465 7777
imp 7778 89
* 6419 117
s 7780
* 6418 524
+ 7782 132
* 7781 7783
+ 524 7784
= 7785 526
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 523 7790
imp 7791 89
imp 533 7792
imp 516 7793
all 7794
all 7795
imp 7796 89
imp 7779 7797
imp 7798 89
s 313
* 307 132
+ 7801 5
* 7800 7802
+ 132 7803
spec 7765 7804 1321
= 25 432
imp 7806 89
all 7807
imp 7808 89
spec 3575 307 3576
= 133 432
imp 7811 89
all 7812
imp 7813 89
= 25 132
imp 7815 89
all 7816
imp 7817 89
imp 1680 126
imp 2944 7819
all 1671
spec 130 5 1321
spec 7821 117 7822
spec 7820 307 7823
mp 7818 7824 1321
* 51 132
+ 7826 1
= 7827 432
imp 7828 89
all 7829
imp 7830 89
= 133 7826
imp 7832 89
all 7833
imp 7834 89
* 51 369
= 1672 7836
imp 7837 89
all 7838
imp 7839 89
+ 7836 1
= 7841 5
imp 7842 89
all 7843
imp 7844 89
imp 7845 1680
imp 7840 7846
= 2949 17
imp 7848 89
all 7849
imp 7850 89
imp 113 2953
imp 7851 7852
all 7853
spec 130 117 1321
spec 7854 4424 7855
spec 7847 307 7856
= 117 4424
imp 1894 1680
spec 115 117 1321
spec 7859 4424 7860
= 1 7826
spec 56 117 1321
refl 4424
law 7864
subst 7862 4424 117 7863 7865
mp 7858 7861 7866
mp 7835 7857 7867
= 7841 573
imp 7869 89
all 7870
imp 7871 89
imp 1680 7872
imp 2905 7873
= 221 568
imp 7875 89
all 7876
imp 7877 89
+ 4358 1
= 7879 5713
imp 7880 89
all 7881
imp 7882 89
imp 113 7883
imp 7878 7884
all 7885
= 7879 153
imp 7887 89
all 7888
imp 7889 89
imp 113 7890
imp 498 7891
all 7892
all 7893
spec 162 51 1321
spec 7894 173 7895
spec 7886 117 7896
spec 7874 117 7897
spec 225 17 1321
mp 2901 7898 7899
spec 97 117 1321
mp 3847 7900 7901
mp 7831 7868 7902
mp 7814 7825 7903
mp 7809 7810 7904
mp 465 1321 7905
* 1 7802
+ 7907 132
* 7908 308
+ 7909 5
= 7804 7910
spec 7774 7908 1321
s 475
* 7913 7770
+ 369 7914
* 1 7770
+ 7916 369
* 7917 433
+ 7918 17
= 7915 7919
s 6989
* 6391 517
+ 7922 5
* 7921 7923
+ 517 7924
* 1 7923
+ 7926 517
* 7927 6392
+ 7928 5
= 7925 7929
all 7930
s 7012
* 6418 17
+ 7933 5
* 7932 7934
+ 17 7935
* 1 7934
+ 7937 17
* 7938 6419
+ 7939 5
= 7936 7940
all 7941
all 7942
spec 460 307 1321
spec 7943 132 7944
spec 7931 5 7945
spec 7920 1 7946
mp 7911 7912 7947
intro 7948
mp 7776 7906 7949
intro 7950
mp 7779 1321 7951
= 7067 7784
imp 7953 89
all 7954
imp 7955 89
= 695 6470
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 6468 7961
imp 7962 89
* 6464 1
= 7964 5
imp 7965 89
all 7966
imp 7967 89
+ 695 5
= 7969 6470
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 6468 7974
imp 7975 89
imp 7968 7976
imp 7963 7977
+ 7922 117
* 7718 7979
* 566 695
s 7981
= 174 7982
imp 7983 89
all 7984
imp 7985 89
* 1 7982
+ 7987 17
= 1256 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7986 7993
imp 7994 89
* 7982 1
= 7996 5
imp 7997 89
all 7998
imp 7999 89
+ 1256 5
= 8001 7988
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7986 8006
imp 8007 89
imp 8000 8008
imp 7995 8009
all 8010
* 1258 1
= 8012 5
imp 8013 89
all 8014
imp 8015 89
+ 1263 5
= 8017 1265
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 1262 8022
imp 8023 89
imp 8016 8024
imp 1272 8025
all 8026
all 8027
= 1355 467
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 465 8033
imp 8034 89
+ 1355 5
= 8036 467
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 465 8041
imp 8042 89
imp 479 8043
imp 8035 8044
all 8045
all 8046
all 8047
spec 493 517 1321
spec 8048 369 8049
spec 8028 5 8050
spec 8011 1 8051
spec 7978 7980 8052
mp 533 8053 1321
= 7067 7781
imp 8055 89
all 8056
imp 8057 89
* 1426 524
s 8059
* 8060 132
s 8061
= 7964 8062
imp 8063 89
all 8064
imp 8065 89
* 8062 5
= 7964 8067
imp 8068 89
all 8069
imp 8070 89
imp 8066 8071
= 7996 17
imp 8073 89
all 8074
imp 8075 89
= 7996 69
imp 8077 89
all 8078
imp 8079 89
imp 8076 8080
all 8081
spec 254 7715 1321
spec 8082 7718 8083
spec 8072 7979 8084
* 6 524
s 8086
* 8087 1
= 8088 8062
imp 8089 89
all 8090
imp 8091 89
imp 1344 8092
spec 8093 5 1321
mp 516 8094 1321
mp 8058 8085 8095
mp 7956 8054 8096
intro 8097
intro 8098
gen 8099
gen 8100
mp 7796 7952 8101
intro 8102
mp 7799 7805 8103
intro 8104
mp 7767 1321 8105
intro 8106
gen 8107
mp 7726 7749 8108
intro 8109
dne 8110
intro 8111
intro 8112
intro 8113
gen 8114
gen 8115
gen 8116
gen 8117
mp 557 7714 8118
intro 8119
mp 465 1321 1321
intro 8121
intro 8122
mp 473 1321 8123
intro 8124
dne 8125
mp 465 1321 8126
mp 471 1321 1321
intro 8128
intro 8129
mp 473 1321 8130
intro 8131
dne 8132
+ 517 17
= 8134 7750
imp 8135 89
all 8136
imp 8137 89
= 6989 17
imp 8139 89
all 8140
+ 524 117
+ 6424 132
= 8142 8143
imp 8144 89
all 8145
imp 8146 89
* 8 6392
+ 8148 117
= 8134 8149
spec 8145 8 1321
* 18 6419
+ 8152 132
= 6065 8153
* 5 6392
+ 8155 117
= 1 524
refl 517
law 8158
subst 8157 517 8156 1321 8159
* 17 6419
+ 8161 132
+ 8162 1
= 8163 8153
* 6419 5
= 1 8165
refl 6989
law 8167
subst 8166 6989 17 1321 8168
subst 2033 17 6989 8169 2124
+ 8162 8165
= 8171 1
* 132 369
* 1 8173
* 5 8173
* 5 369
+ 8176 117
+ 8175 8177
+ 5 8178
+ 3146 8179
+ 8174 8180
+ 1 8181
= 1 8153
= 8153 1
+ 8175 8176
+ 5 8185
+ 3146 8186
+ 8174 8187
+ 1 8188
+ 8189 117
* 369 517
* 5 8191
* 5 517
* 17 8191
* 17 517
+ 8194 8195
+ 17 8196
+ 8193 8197
+ 8192 8198
+ 5 8199
+ 8200 132
= 8201 1
+ 8188 117
+ 1 8203
+ 8199 132
+ 5 8205
= 8206 8
= 8205 1
+ 8187 117
+ 8174 8209
+ 8198 132
+ 8192 8211
+ 8192 1
= 8212 8213
= 8211 1
+ 8186 117
+ 3146 8216
+ 8197 132
+ 8193 8218
+ 8193 1
= 8219 8220
= 8218 1
+ 8185 117
+ 5 8223
+ 8196 132
+ 17 8225
= 8226 25
+ 8196 1
+ 8195 1
+ 8194 8229
= 8228 8230
* 517 524
* 117 8232
+ 8233 5
+ 8234 1
+ 8233 8
= 8235 8236
all 8237
spec 23 8175 1321
spec 8238 8176 8239
spec 8231 117 8240
refl 8224
law 8242
subst 8227 8223 8178 8241 8243
+ 8197 1
+ 17 8228
= 8245 8246
spec 5355 8185 5356
spec 8247 117 8248
subst 8222 8224 8179 8244 8249
refl 8217
law 8251
subst 8221 8216 8179 8250 8252
+ 8198 1
+ 8193 8245
= 8254 8255
* 17 524
+ 8257 5
+ 8258 1
+ 8257 8
= 8259 8260
all 8261
spec 23 3146 1321
spec 8262 8186 8263
spec 8256 117 8264
subst 8215 8217 8180 8253 8265
refl 8210
law 8267
subst 8214 8209 8180 8266 8268
+ 8199 1
+ 8192 8254
= 8270 8271
* 17 8232
+ 8273 5
+ 8274 1
+ 8273 8
= 8275 8276
all 8277
spec 23 8174 1321
spec 8278 8187 8279
spec 8272 117 8280
subst 8208 8210 8181 8269 8281
refl 8204
law 8283
subst 8207 8203 8181 8282 8284
+ 8200 1
+ 5 8270
= 8286 8287
spec 23 1 1321
spec 22 8188 8289
spec 8288 117 8290
subst 8202 8204 8182 8285 8291
= 8153 3074
= 8152 1
+ 8173 369
+ 51 8295
* 13 8296
+ 5 17
+ 8191 517
+ 51 8299
* 8298 8300
= 8301 1
+ 8174 3146
+ 1 8303
+ 8304 8186
+ 8192 8193
+ 5 8306
+ 8307 8197
= 8308 1
+ 8303 8186
+ 1 8310
+ 8306 8197
+ 5 8312
= 8313 8
+ 8306 1
+ 8192 8220
= 8315 8316
spec 8278 3146 8279
spec 8317 8186 8318
refl 8311
law 8320
subst 8314 8310 8188 8319 8321
+ 8307 1
+ 5 8315
= 8323 8324
spec 22 8303 8289
spec 8325 8186 8326
subst 8309 8311 8189 8322 8327
* 1 8296
* 5 8296
+ 8329 8330
* 5 8300
* 17 8300
+ 8332 8333
= 8334 1
+ 8304 8330
+ 8307 8333
= 8337 8323
= 8333 1
* 5 8295
+ 5019 8340
* 17 51
* 17 8299
+ 8342 8343
= 8344 1
+ 5 8340
+ 17 8343
= 8347 25
+ 8191 1
* 17 8349
+ 8194 70
= 8350 8351
* 117 8
+ 153 243
= 8353 8354
all 8355
spec 74 5 1321
spec 8356 8173 8357
spec 8352 369 8358
refl 8346
law 8360
subst 8348 8340 8185 8359 8361
+ 1 8343
= 8344 8363
refl 8341
law 8365
subst 8364 5019 5 3661 8366
subst 8345 8346 8186 8362 8367
* 17 221
+ 8342 70
= 8369 8370
spec 8356 51 8357
spec 8371 8295 8372
subst 8339 8341 8186 8368 8373
refl 8336
law 8375
subst 8338 8330 8186 8374 8376
+ 1 8333
= 8334 8378
= 8332 1
* 1 8295
+ 52 8381
* 5 8299
+ 5019 8383
= 8384 1
+ 1 8381
+ 5 8383
= 8387 8
* 5 8349
+ 8192 59
= 8389 8390
spec 73 8173 5030
spec 8391 369 8392
refl 8386
law 8394
subst 8388 8381 8303 8393 8395
+ 1 8383
= 8384 8397
refl 8382
law 8399
subst 8398 52 1 5023 8400
subst 8385 8386 8304 8396 8401
spec 5029 8295 5031
subst 8380 8382 8304 8402 8403
refl 8331
law 8405
subst 8379 8329 8304 8404 8406
subst 8335 8336 8305 8377 8407
* 8298 1
+ 59 70
= 8409 8410
spec 80 1 1321
spec 79 5 8412
spec 8411 8296 8413
subst 8302 8331 8305 8408 8414
subst 8302 8305 8189 8328 8415
* 13 6392
* 8298 6419
= 8418 8409
= 6419 1
+ 8295 51
+ 8299 51
= 8422 1
+ 51 369
+ 8173 8424
+ 8191 221
+ 51 8349
= 8426 8427
+ 8232 8
+ 8232 1
+ 5 8430
= 8429 8431
all 8432
spec 34 8173 1321
spec 8433 51 8434
spec 8428 369 8435
+ 369 51
+ 8173 8437
+ 517 51
+ 8191 8439
= 8440 8349
+ 1 517
= 2949 8442
spec 15 369 1321
spec 8443 51 8444
refl 8438
law 8446
subst 8441 8437 8424 8445 8447
+ 8299 1
+ 8191 2949
= 8449 8450
+ 8232 5
+ 8452 1
= 8453 8429
all 8454
spec 23 8173 1321
spec 8455 369 8456
spec 8451 51 8457
subst 8423 8438 8425 8448 8458
subst 8423 8425 8296 8436 8459
s 8295
= 1 8422
+ 8295 0
s 8463
+ 8299 0
s 8465
= 8466 198
add0 8295
law 8468
refl 8464
law 8470
subst 8467 8463 8295 8469 8471
addS 8295 0
law 8473
subst 8423 8464 8461 8472 8474
refl 8421
law 8476
subst 8462 8421 8461 8475 8477
= 6419 198
= 6418 1
* 4700 369
* 8424 517
= 8482 1
+ 369 8173
spec 8443 8173 8444
+ 7836 8173
* 51 517
+ 8487 8191
+ 1 8191
= 8488 8489
spec 56 369 1321
refl 8486
law 8492
subst 8490 7836 369 8491 8493
* 8424 1
+ 55 5581
= 8495 8496
spec 4726 132 4727
spec 8497 369 8498
subst 8483 8486 8484 8494 8499
subst 8483 8484 8295 8485 8500
* 1 517
= 6418 8502
= 568 1
= 1672 3077
spec 15 132 1321
spec 8505 51 8506
= 1 8437
= 8437 1
+ 369 0
s 8510
= 8511 198
add0 132
law 8513
refl 4743
law 8515
subst 8512 4742 132 8514 8516
addS 132 0
law 8518
subst 8509 4743 566 8517 8519
refl 4737
law 8521
subst 8508 4737 566 8520 8522
subst 8504 4737 4700 8507 8523
refl 6391
law 8525
subst 8503 566 4700 8524 8526
subst 8480 8481 8295 8501 8527
refl 6392
law 8529
subst 8479 6391 8295 8528 8530
subst 8420 8461 8421 8478 8531
subst 8420 8421 8296 8460 8532
refl 8417
law 8534
subst 8419 6392 8296 8533 8535
= 8152 6424
spec 5345 1 5346
refl 8148
law 8539
subst 8537 8 13 8538 8540
subst 8294 8417 8297 8536 8541
subst 8294 8297 8189 8416 8542
refl 8149
law 8544
subst 8293 8148 8189 8543 8545
subst 8184 8190 8182 8292 8546
subst 8183 8149 8182 8547 8545
+ 8179 8304
+ 8195 132
+ 8194 8550
+ 17 8551
+ 8552 8307
= 8553 1
+ 3146 8178
+ 8174 8555
+ 1 8556
+ 5 8557
+ 8193 8551
+ 8192 8559
+ 5 8560
+ 17 8561
= 8562 1
+ 5 8556
+ 1 8564
+ 17 8560
+ 5 8566
= 8567 8
= 8566 1
+ 5 8555
+ 8174 8570
+ 17 8559
+ 8192 8572
= 8573 8213
+ 17 8220
+ 8193 25
= 8575 8576
spec 5337 3146 5338
spec 8577 8178 8578
refl 8571
law 8580
subst 8574 8570 8180 8579 8581
+ 17 8213
+ 8192 25
= 8583 8584
spec 5337 8174 5338
spec 8585 8555 8586
subst 8569 8571 8181 8582 8587
refl 8565
law 8589
subst 8568 8564 8181 8588 8590
spec 5337 1 5338
spec 32 8556 8592
subst 8563 8565 8182 8591 8593
+ 8178 8304
+ 5 8595
+ 8551 8307
+ 17 8597
= 8598 25
= 8597 1
+ 3146 8177
+ 8174 8601
+ 1 8602
+ 8175 8603
+ 8193 8550
+ 8192 8605
+ 5 8606
+ 8194 8607
= 8608 1
+ 8175 8602
+ 1 8610
+ 8194 8606
+ 5 8612
= 8613 8
= 8612 1
+ 8175 8601
+ 8174 8616
+ 8194 8605
+ 8192 8618
= 8619 8213
+ 8194 8220
+ 8194 1
+ 8193 8622
= 8621 8623
+ 8233 1
+ 5 8625
= 8236 8626
all 8627
spec 34 8175 1321
spec 8628 3146 8629
spec 8624 8177 8630
refl 8617
law 8632
subst 8620 8616 8555 8631 8633
+ 8194 8213
+ 8192 8622
= 8635 8636
spec 8628 8174 8629
spec 8637 8601 8638
subst 8615 8617 8556 8634 8639
refl 8611
law 8641
subst 8614 8610 8556 8640 8642
+ 8194 8
+ 5 8622
= 8644 8645
spec 8628 1 8629
spec 8646 8602 8647
subst 8609 8611 8557 8643 8648
+ 8177 8304
+ 8175 8650
+ 8550 8307
+ 8194 8652
= 8653 8622
= 8652 1
+ 3146 117
+ 8174 8656
+ 1 8657
+ 8176 8658
+ 8193 132
+ 8192 8660
+ 5 8661
+ 8195 8662
= 8663 1
+ 8176 8657
+ 1 8665
+ 8195 8661
+ 5 8667
= 8668 8
= 8667 1
+ 8176 8656
+ 8174 8671
+ 8195 8660
+ 8192 8673
= 8674 8213
+ 8195 8220
+ 8193 8229
= 8676 8677
* 117 524
+ 8679 8
+ 8679 1
+ 5 8681
= 8680 8682
all 8683
spec 34 8176 1321
spec 8684 3146 8685
spec 8678 117 8686
refl 8672
law 8688
subst 8675 8671 8601 8687 8689
+ 8195 8213
+ 8192 8229
= 8691 8692
spec 8684 8174 8685
spec 8693 8656 8694
subst 8670 8672 8602 8690 8695
refl 8666
law 8697
subst 8669 8665 8602 8696 8698
+ 8195 8
+ 5 8229
= 8700 8701
spec 8684 1 8685
spec 8702 8657 8703
subst 8664 8666 8603 8699 8704
+ 117 8304
+ 8176 8706
+ 132 8307
+ 8195 8708
= 8709 8229
= 8708 1
+ 117 8303
+ 1 8712
+ 132 8306
+ 5 8714
= 8715 8
= 8714 1
+ 117 3146
+ 8174 8718
+ 132 8193
+ 8192 8720
= 8721 8213
spec 4734 3146 4735
refl 8719
law 8724
subst 8722 8718 8656 8723 8725
+ 132 8213
+ 8192 133
= 8727 8728
+ 369 8
+ 5 1672
= 8730 8731
all 8732
spec 34 117 1321
spec 8733 8174 8734
spec 8729 3146 8735
subst 8717 8719 8657 8726 8736
refl 8713
law 8738
subst 8716 8712 8657 8737 8739
+ 132 8
+ 5 133
= 8741 8742
spec 8733 1 8734
spec 8743 8303 8744
subst 8711 8713 8658 8740 8745
refl 8707
law 8747
subst 8710 8706 8658 8746 8748
+ 8550 1
+ 8195 133
= 8750 8751
+ 8679 5
+ 8753 1
= 8754 8680
all 8755
spec 23 8176 1321
spec 8756 117 8757
spec 8752 8304 8758
subst 8655 8707 8659 8749 8759
subst 8655 8659 8603 8705 8760
refl 8651
law 8762
subst 8654 8650 8603 8761 8763
+ 8551 1
+ 8194 8750
= 8765 8766
spec 8238 8177 8239
spec 8767 8304 8768
subst 8600 8651 8604 8764 8769
subst 8600 8604 8557 8649 8770
refl 8596
law 8772
subst 8599 8595 8557 8771 8773
+ 8552 1
+ 17 8765
= 8775 8776
spec 5355 8178 5356
spec 8777 8304 8778
subst 8554 8596 8558 8774 8779
subst 8554 8558 8182 8594 8780
+ 8179 6989
+ 8552 8165
= 8783 8775
= 8165 1
* 8296 1
* 8300 5
= 8787 1
* 8295 1
+ 55 8789
* 8299 5
+ 4347 8791
= 8792 1
+ 1 8789
+ 5 8791
= 8795 8
= 8791 1
* 8173 1
+ 8798 5581
* 8191 5
+ 8800 2440
= 8801 1
+ 8174 5581
+ 8192 2440
= 8804 8213
* 517 1
= 8806 8502
spec 66 369 1321
spec 8807 1 8808
refl 8803
law 8810
subst 8805 5581 3146 8809 8811
+ 1 2440
= 8801 8813
= 8800 1
* 132 3146
* 369 8193
= 8817 1
* 2544 369
* 8176 1
* 5 5581
= 8820 8821
spec 86 1 1321
spec 85 132 8823
spec 8822 369 8824
* 2219 369
* 2401 517
= 8827 8502
= 5581 3146
spec 66 132 1321
spec 8829 1 8830
refl 8826
law 8832
subst 8828 2219 2544 8831 8833
= 1 8827
* 2401 1
* 369 59
= 8836 8837
spec 5606 1 5607
spec 8838 369 8839
subst 8835 8826 8816 8840 8833
subst 8818 8826 8819 8834 8841
subst 8818 8819 8174 8825 8842
* 132 5581
* 369 2440
= 8845 5581
refl 8844
law 8847
subst 8846 5581 3146 8809 8848
* 8191 1
* 369 8806
= 8850 8851
spec 5606 369 5607
spec 8852 1 8853
subst 8815 8844 8816 8849 8854
subst 8815 8816 8174 8843 8855
refl 8799
law 8857
subst 8814 8798 8174 8856 8858
subst 8802 8803 8303 8812 8859
* 8299 1
+ 8850 8806
= 8861 8862
* 8452 1
* 8232 1
+ 8865 59
= 8864 8866
all 8867
spec 80 8173 1321
spec 8868 369 8869
spec 8863 1 8870
subst 8797 8799 8303 8860 8871
refl 8794
law 8873
subst 8796 8789 8303 8872 8874
+ 1 8791
= 8792 8876
refl 8790
law 8878
subst 8877 55 1 4407 8879
subst 8793 8794 8304 8875 8880
* 8300 1
+ 55 8861
= 8882 8883
spec 4726 8295 4727
spec 8884 1 8885
subst 8788 8790 8304 8881 8886
= 8165 64
subst 8888 6392 8296 8533 8168
subst 8785 8786 8304 8887 8889
refl 8782
law 8891
subst 8784 6989 8304 8890 8892
+ 1 8165
= 8171 8894
= 8162 1
= 8162 3074
= 8161 1
= 8161 70
refl 8155
law 8900
subst 8899 6392 8296 8533 8901
subst 8898 8330 8186 8374 8902
refl 8156
law 8904
subst 8897 8155 8186 8903 8905
subst 8896 8216 8179 8250 8906
+ 8156 6989
refl 8908
law 8909
subst 8895 8156 8179 8907 8910
subst 8172 8782 8549 8893 8911
subst 8172 8549 8182 8781 8912
subst 8172 8182 8149 8548 8913
subst 8164 6989 17 8170 8914
subst 8154 8156 517 8160 8915
mp 8150 8151 8916
intro 8917
mp 8147 1321 8918
intro 8919
gen 8920
mp 8141 1321 8921
intro 8922
dne 8923
mp 8138 1321 8924
intro 8925
gen 8926
mp 470 8133 8927
intro 8928
dne 8929
mp 484 8127 8930
intro 8931
intro 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
gen 8938
mp 494 8120 8939
intro 8940
* 671 1087
+ 117 8942
= 8943 1
* 1 4550
* 1 1202
* 17 3678
* 1 8947
+ 17 1202
+ 5 8949
+ 8948 8950
+ 8946 8951
+ 8945 8952
+ 64 8953
* 5 1087
+ 8955 117
* 8956 566
+ 8957 17
= 1 8958
= 8958 1
+ 8948 8949
+ 8946 8961
+ 8945 8962
+ 64 8963
+ 8964 5
* 5 4555
* 117 132
* 5 8967
* 117 3727
* 5 8969
+ 117 8967
+ 8970 8971
+ 8968 8972
+ 8966 8973
+ 2233 8974
+ 8975 17
= 8976 1
+ 8963 5
+ 64 8978
+ 8974 17
+ 2233 8980
+ 2233 1
= 8981 8982
= 8980 1
+ 8962 5
+ 8945 8985
+ 8973 17
+ 8966 8987
+ 8966 1
= 8988 8989
= 8987 1
+ 8961 5
+ 8946 8992
+ 8972 17
+ 8968 8994
+ 8968 1
= 8995 8996
= 8994 1
+ 8949 5
+ 8948 8999
+ 8971 17
+ 8970 9001
+ 8970 1
= 9002 9003
= 9001 1
+ 5 1202
+ 17 9006
+ 117 25
+ 17 118
= 9008 9009
all 8743
spec 34 17 1321
spec 9011 5 9012
spec 9010 1202 9013
+ 1202 5
+ 17 9015
+ 8967 17
+ 117 9017
= 9018 118
+ 8967 1
+ 1 8967
= 9020 9021
spec 15 1202 1321
spec 9022 5 9023
refl 9016
law 9025
subst 9019 9015 9006 9024 9026
+ 8971 1
+ 117 9020
= 9028 9029
+ 5861 1
= 9031 8741
all 9032
spec 23 17 1321
spec 9033 1202 9034
spec 9030 5 9035
subst 9005 9016 9007 9027 9036
subst 9005 9007 8950 9014 9037
refl 9000
law 9039
subst 9004 8999 8950 9038 9040
+ 8972 1
+ 8970 9028
= 9042 9043
* 132 3824
* 17 9045
+ 9046 5
+ 9047 1
+ 9046 8
= 9048 9049
all 9050
spec 23 8948 1321
spec 9051 8949 9052
spec 9044 5 9053
subst 8998 9000 8951 9041 9054
refl 8993
law 9056
subst 8997 8992 8951 9055 9057
+ 8973 1
+ 8968 9042
= 9059 9060
* 17 8173
+ 9062 5
+ 9063 1
+ 9062 8
= 9064 9065
all 9066
spec 23 8946 1321
spec 9067 8961 9068
spec 9061 5 9069
subst 8991 8993 8952 9058 9070
refl 8986
law 9072
subst 8990 8985 8952 9071 9073
+ 8974 1
+ 8966 9059
= 9075 9076
* 117 369
* 17 9078
+ 9079 5
+ 9080 1
+ 9079 8
= 9081 9082
all 9083
spec 23 8945 1321
spec 9084 8962 9085
spec 9077 5 9086
subst 8984 8986 8953 9074 9087
refl 8979
law 9089
subst 8983 8978 8953 9088 9090
+ 8975 1
+ 2233 9075
= 9092 9093
+ 9015 1
+ 1202 8
= 9095 9096
all 9097
spec 23 64 1321
spec 9098 8963 9099
spec 9094 5 9100
subst 8977 8979 8954 9091 9101
= 8958 42
= 8957 1
+ 8946 17
+ 64 9105
* 9106 4698
+ 8968 117
+ 2233 9108
* 9109 4700
= 9110 1
+ 64 8945
+ 9112 8962
+ 2233 8966
+ 9114 1
+ 2233 8989
= 9115 9116
spec 9098 8945 9099
spec 9117 8962 9118
* 64 4698
* 9105 4698
+ 9120 9121
* 2233 4700
* 9108 4700
+ 9123 9124
= 9125 1
+ 9112 9121
+ 9114 9124
= 9128 9115
= 9124 1
+ 8946 8948
+ 9131 8949
+ 8968 8970
+ 9133 1
+ 8968 9003
= 9134 9135
spec 9067 8948 9068
spec 9136 8949 9137
* 8946 4698
* 17 4698
+ 9139 9140
* 8968 4700
* 117 4700
+ 9142 9143
= 9144 1
+ 9131 9140
+ 9133 9143
= 9147 9134
= 9143 1
+ 8342 1202
* 117 51
+ 9151 8967
= 9152 9021
spec 53 17 1321
refl 9150
law 9155
subst 9153 8342 17 9154 9156
* 117 221
+ 9151 243
= 9158 9159
* 132 8
+ 1096 2219
= 9161 9162
all 9163
spec 74 17 1321
spec 9164 51 9165
spec 9160 117 9166
subst 9149 9150 8949 9157 9167
refl 9146
law 9169
subst 9148 9140 8949 9168 9170
+ 1 9143
= 9144 9172
= 9142 1
* 8946 51
* 8946 117
+ 9175 9176
* 8968 51
* 8968 132
+ 9178 9179
= 9180 1
+ 8946 9176
+ 8968 9179
= 9183 8996
= 9179 1
* 1202 117
* 1 9186
* 8967 132
* 5 9188
= 9189 59
* 8967 1
* 117 2219
= 9191 9192
= 5591 5586
all 9194
spec 86 17 1321
spec 9195 117 9196
spec 9193 117 9197
refl 9187
law 9199
subst 9190 9186 8947 9198 9200
* 8968 1
* 5 9191
= 9202 9203
spec 85 1202 8823
spec 9204 117 9205
subst 9185 9187 8948 9201 9206
refl 9182
law 9208
subst 9184 9176 8948 9207 9209
+ 1 9179
= 9180 9211
spec 53 8946 1321
refl 9177
law 9214
subst 9212 9175 8946 9213 9215
subst 9181 9182 9131 9210 9216
* 8968 221
+ 9178 9202
= 9218 9219
* 9062 8
* 9062 5
* 9062 1
+ 9222 9223
= 9221 9224
all 9225
spec 74 8946 1321
spec 9226 51 9227
spec 9220 117 9228
subst 9174 9177 9131 9217 9229
refl 9141
law 9231
subst 9173 9139 9131 9230 9232
subst 9145 9146 9132 9171 9233
* 9108 1
+ 9202 243
= 9235 9236
* 9063 1
+ 9223 59
= 9238 9239
all 9240
spec 80 8946 1321
spec 9241 17 9242
spec 9237 4698 9243
subst 9130 9141 9132 9234 9244
subst 9130 9132 8962 9138 9245
refl 9127
law 9247
subst 9129 9121 8962 9246 9248
+ 1 9124
= 9125 9250
= 9123 1
* 64 51
* 64 117
+ 9253 9254
* 2233 51
* 2233 132
+ 9256 9257
= 9258 1
+ 64 9254
+ 2233 9257
= 9261 8982
* 2233 1
* 5 70
= 9263 9264
spec 85 5 8823
spec 9265 117 9266
refl 9260
law 9268
subst 9262 9254 8945 9267 9269
+ 1 9257
= 9258 9271
spec 53 64 1321
refl 9255
law 9274
subst 9272 9253 64 9273 9275
subst 9259 9260 9112 9270 9276
* 2233 221
+ 9256 9263
= 9278 9279
* 1202 8
* 1202 5
* 1202 1
+ 9282 9283
= 9281 9284
all 9285
spec 74 64 1321
spec 9286 51 9287
spec 9280 117 9288
subst 9252 9255 9112 9277 9289
refl 9122
law 9291
subst 9251 9120 9112 9290 9292
subst 9126 9127 9113 9249 9293
* 9109 1
+ 9263 9235
= 9295 9296
* 9015 1
+ 9283 59
= 9298 9299
all 9300
spec 80 64 1321
spec 9301 9105 9302
spec 9297 4698 9303
subst 9111 9122 9113 9294 9304
subst 9111 9113 8964 9119 9305
* 9106 288
* 9109 566
= 9308 9295
refl 9307
law 9310
subst 9309 288 4698 4756 9311
* 1 566
= 8957 9313
= 8956 1
+ 64 8946
+ 9316 17
+ 2233 8968
+ 9318 1
+ 2233 8996
= 9319 9320
spec 9098 8946 9099
spec 9321 17 9322
= 8956 6065
= 8955 1
* 1 9006
* 5 25
+ 2233 59
= 9327 9328
spec 73 5 5030
spec 9329 1202 9330
= 8955 59
= 1087 1
= 1087 42
spec 2545 17 2546
refl 450
law 9336
subst 9334 353 1202 9335 9337
subst 9333 9015 9006 9024 9338
refl 453
law 9340
subst 9332 450 9006 9339 9341
subst 9325 9326 9316 9331 9342
refl 454
law 9344
subst 9324 453 9316 9343 9345
subst 9315 9317 9106 9323 9346
refl 455
law 9348
subst 9314 454 9106 9347 9349
subst 9104 9307 9107 9312 9350
subst 9104 9107 8964 9306 9351
refl 456
law 9353
subst 9103 455 8964 9352 9354
subst 8960 8965 8954 9102 9355
subst 8959 456 8954 9356 9354
+ 8948 9006
+ 8946 9358
+ 8945 9359
+ 64 9360
+ 17 9361
+ 17 8967
+ 8970 9363
+ 8968 9364
+ 8966 9365
+ 2233 9366
+ 117 9367
= 9368 1
+ 17 9360
+ 64 9370
+ 117 9366
+ 2233 9372
= 9373 8982
= 9372 1
+ 17 9359
+ 8945 9376
+ 117 9365
+ 8966 9378
= 9379 8989
= 9378 1
+ 17 9358
+ 8946 9382
+ 117 9364
+ 8968 9384
= 9385 8996
= 9384 1
+ 8948 9007
+ 117 9363
+ 8970 9389
= 9390 9003
refl 9388
law 9392
subst 9391 9007 8950 9014 9393
+ 117 9003
+ 8970 118
= 9395 9396
spec 9011 8948 9012
spec 9397 9006 9398
subst 9387 9388 8951 9394 9399
refl 9383
law 9401
subst 9386 9382 8951 9400 9402
+ 117 8996
+ 8968 118
= 9404 9405
spec 9011 8946 9012
spec 9406 9358 9407
subst 9381 9383 8952 9403 9408
refl 9377
law 9410
subst 9380 9376 8952 9409 9411
+ 117 8989
+ 8966 118
= 9413 9414
spec 9011 8945 9012
spec 9415 9359 9416
subst 9375 9377 8953 9412 9417
refl 9371
law 9419
subst 9374 9370 8953 9418 9420
+ 117 8982
+ 2233 118
= 9422 9423
spec 9011 64 9012
spec 9424 9360 9425
subst 9369 9371 8954 9421 9426
= 8943 118
= 8942 1
+ 1 2272
+ 51 9430
* 9431 9006
* 5 132
+ 5 9433
+ 51 9434
* 9435 9363
= 9436 1
+ 8945 9131
+ 64 9438
+ 9006 9439
+ 8966 9133
+ 2233 9441
+ 9363 9442
= 9443 1
+ 8948 1202
+ 8946 9445
+ 8945 9446
+ 64 9447
+ 5 9448
+ 8970 8967
+ 8968 9450
+ 8966 9451
+ 2233 9452
+ 17 9453
= 9454 1
+ 5 9447
+ 64 9456
+ 17 9452
+ 2233 9458
= 9459 8982
= 9458 1
+ 5 9446
+ 8945 9462
+ 17 9451
+ 8966 9464
= 9465 8989
= 9464 1
+ 5 9445
+ 8946 9468
+ 17 9450
+ 8968 9470
= 9471 8996
+ 17 9003
+ 8970 25
= 9473 9474
spec 5337 8948 5338
spec 9475 1202 9476
refl 9469
law 9478
subst 9472 9468 9358 9477 9479
+ 17 8996
+ 8968 25
= 9481 9482
spec 5337 8946 5338
spec 9483 9445 9484
subst 9467 9469 9359 9480 9485
refl 9463
law 9487
subst 9466 9462 9359 9486 9488
+ 17 8989
+ 8966 25
= 9490 9491
spec 5337 8945 5338
spec 9492 9446 9493
subst 9461 9463 9360 9489 9494
refl 9457
law 9496
subst 9460 9456 9360 9495 9497
+ 17 8982
+ 2233 25
= 9499 9500
spec 5337 64 5338
spec 9501 9447 9502
subst 9455 9457 9361 9498 9503
+ 1202 9439
+ 5 9505
+ 8967 9442
+ 17 9507
= 9508 25
= 9507 1
+ 1202 9438
+ 64 9511
+ 8967 9441
+ 2233 9513
= 9514 8982
= 9513 1
+ 1202 9131
+ 8945 9517
+ 8967 9133
+ 8966 9519
= 9520 8989
= 9519 1
+ 1202 8948
+ 8946 9523
+ 8967 8970
+ 8968 9525
= 9526 8996
spec 9022 8948 9023
refl 9524
law 9529
subst 9527 9523 9445 9528 9530
+ 8967 8996
+ 8968 9020
= 9532 9533
+ 8173 8
+ 8173 1
+ 5 9536
= 9535 9537
all 9538
spec 34 1202 1321
spec 9539 8946 9540
spec 9534 8948 9541
subst 9522 9524 9446 9531 9542
refl 9518
law 9544
subst 9521 9517 9446 9543 9545
+ 8967 8989
+ 8966 9020
= 9547 9548
spec 9539 8945 9540
spec 9549 9131 9550
subst 9516 9518 9447 9546 9551
refl 9512
law 9553
subst 9515 9511 9447 9552 9554
+ 8967 8982
+ 2233 9020
= 9556 9557
spec 9539 64 9540
spec 9558 9438 9559
subst 9510 9512 9448 9555 9560
refl 9506
law 9562
subst 9509 9505 9448 9561 9563
+ 9363 1
+ 17 9020
= 9565 9566
spec 5355 1202 5356
spec 9567 9439 9568
subst 9444 9506 9449 9564 9569
subst 9444 9449 9361 9504 9570
* 51 9006
* 9430 9006
+ 9572 9573
* 51 9363
* 9434 9363
+ 9575 9576
= 9577 1
+ 9006 9573
+ 9363 9576
= 9580 9565
= 9576 1
+ 8945 8948
+ 9316 9583
+ 8966 8970
+ 9318 9585
= 9586 1
+ 8946 9583
+ 64 9588
+ 8968 9585
+ 2233 9590
= 9591 8982
+ 8968 8989
+ 8966 8996
= 9593 9594
+ 9062 1
+ 5 9596
= 9065 9597
all 9598
spec 34 8946 1321
spec 9599 8945 9600
spec 9595 8948 9601
refl 9589
law 9603
subst 9592 9588 9438 9602 9604
spec 9321 9583 9322
subst 9587 9589 9439 9605 9606
* 2272 9006
+ 9326 9608
* 5 9363
* 9433 9363
+ 9610 9611
= 9612 1
+ 9316 9608
+ 9318 9611
= 9615 9319
= 9611 1
* 2272 5
* 2272 1202
+ 9618 9619
* 9433 17
* 9433 8967
+ 9621 9622
= 9623 1
+ 8945 9619
+ 8966 9622
= 9626 8989
= 9622 1
* 117 1202
* 1 9629
* 132 8967
* 5 9631
= 9632 59
= 9631 1
* 353 117
* 1086 132
= 9636 2544
refl 9635
law 9638
subst 9637 353 1202 9335 9639
= 1 9636
* 1086 1
* 132 243
= 9642 9643
all 8838
spec 86 117 1321
spec 9645 17 9646
spec 9644 117 9647
subst 9641 9635 9629 9648 9639
subst 9634 9635 9186 9640 9649
subst 9634 9186 8947 9198 9650
refl 9630
law 9652
subst 9633 9629 8947 9651 9653
* 9433 1
* 5 2219
= 9655 9656
spec 85 117 8823
spec 9657 1202 9658
subst 9628 9630 8948 9654 9659
refl 9625
law 9661
subst 9627 9619 8948 9660 9662
+ 1 9622
= 9623 9664
= 9621 1
* 1 153
* 5 151
= 9668 59
refl 9667
law 9670
subst 9669 153 4550 4562 9671
spec 9657 5 9658
subst 9666 9667 8945 9672 9673
refl 9620
law 9675
subst 9665 9618 8945 9674 9676
subst 9624 9625 9583 9663 9677
* 9433 25
+ 9621 9655
= 9679 9680
* 17 369
* 9682 8
* 9682 5
* 9682 1
+ 9684 9685
= 9683 9686
all 9687
spec 74 2272 1321
spec 9688 5 9689
spec 9681 1202 9690
subst 9617 9620 9583 9678 9691
refl 9614
law 9693
subst 9616 9608 9583 9692 9694
+ 1 9611
= 9612 9696
refl 9609
law 9698
subst 9697 9326 9316 9331 9699
subst 9613 9614 9584 9695 9700
* 9434 1
+ 59 9655
= 9702 9703
spec 79 2272 8412
spec 9704 9006 9705
subst 9582 9609 9584 9701 9706
subst 9582 9584 9439 9607 9707
refl 9579
law 9709
subst 9581 9573 9439 9708 9710
+ 1 9576
= 9577 9712
= 9575 1
* 51 1202
+ 4347 9715
* 51 8967
+ 4358 9717
= 9718 1
+ 5 9715
+ 17 9717
= 9721 25
spec 56 1202 1321
refl 9720
law 9724
subst 9722 9715 1202 9723 9725
+ 1 9717
= 9718 9727
refl 9716
law 9729
subst 9728 4347 5 4714 9730
subst 9719 9720 9006 9726 9731
* 51 25
+ 4358 55
= 9733 9734
spec 5060 5 5061
spec 9735 1202 9736
subst 9714 9716 9006 9732 9737
refl 9574
law 9739
subst 9713 9572 9006 9738 9740
subst 9578 9579 9440 9711 9741
* 9435 1
+ 55 9702
= 9743 9744
spec 4726 9430 4727
spec 9745 9006 9746
subst 9437 9574 9440 9742 9747
subst 9437 9440 9361 9571 9748
* 9431 450
* 9435 1087
= 9751 9743
refl 9750
law 9753
subst 9752 450 9006 9339 9754
* 1 1087
= 8942 9756
= 671 1
+ 9430 51
+ 9434 51
= 9760 1
+ 51 2272
+ 1 9762
+ 5 221
= 9764 5001
spec 34 1 1321
spec 33 51 9766
spec 9765 2272 9767
+ 2272 51
+ 1 9769
+ 9433 51
+ 5 9771
= 9772 8
+ 9433 1
+ 1 9433
= 9774 9775
spec 15 2272 1321
spec 9776 51 9777
refl 9770
law 9779
subst 9773 9769 9762 9778 9780
+ 9434 1
+ 5 9774
= 9782 9783
spec 22 2272 8289
spec 9784 51 9785
subst 9761 9770 9763 9781 9786
subst 9761 9763 9431 9768 9787
s 9430
= 1 9760
+ 9430 0
s 9791
+ 9434 0
s 9793
= 9794 198
add0 9430
law 9796
refl 9792
law 9798
subst 9795 9791 9430 9797 9799
addS 9430 0
law 9801
subst 9761 9792 9789 9800 9802
refl 9759
law 9804
subst 9790 9759 9789 9803 9805
= 671 198
= 573 1
* 4698 1
* 4700 5
= 9810 1
+ 55 243
+ 4347 1096
= 9813 1
+ 1 243
+ 5 1096
= 9816 8
refl 9815
law 9818
subst 9817 243 2272 2547 9819
+ 1 1096
= 9813 9821
refl 9812
law 9823
subst 9822 55 1 4407 9824
subst 9814 9815 9430 9820 9825
spec 4721 1 4728
subst 9811 9812 9430 9826 9827
= 573 64
refl 293
law 9830
subst 9829 288 4698 4756 9831
subst 9808 9809 9430 9828 9832
refl 449
law 9834
subst 9807 293 9430 9833 9835
subst 9758 9789 9759 9806 9836
subst 9758 9759 9431 9788 9837
refl 451
law 9839
subst 9757 449 9431 9838 9840
subst 9429 9750 9432 9755 9841
subst 9429 9432 9361 9749 9842
refl 452
law 9844
subst 9428 451 9361 9843 9845
subst 8944 9362 8954 9427 9846
subst 8944 8954 456 9357 9847
gen 9848
gen 9849
gen 9850
gen 9851
mp 461 8941 9852
intro 9853
imp 428 7722
all 9855
imp 9856 89
all 9857
imp 9858 89
imp 209 9859
all 9860
spec 9860 1 1321
mp 97 9862 4463
intro 9863
imp 292 7722
all 9865
imp 9866 89
all 9867
imp 9868 89
imp 384 9869
imp 9860 9870
all 9871
= 7 0
imp 9873 89
all 9874
imp 9875 89
imp 9876 439
all 9877
imp 9878 89
all 9879
imp 9880 89
imp 102 9881
ind 9860
s 2967
* 9884 1
* 308 0
s 9886
= 9885 9887
imp 9888 89
all 9889
imp 9890 89
imp 9876 9891
all 9892
spec 9879 0 1321
imp 102 191
imp 6303 9895
spec 4373 0 4375
spec 9896 1 9897
mp 9876 9898 1321
mp 102 9899 2632
mp 185 5636 9900
intro 9901
dne 9902
intro 9903
gen 9904
mp 9893 9894 9905
intro 9906
intro 9907
mp 9882 9883 9908
spec 6948 5 6949
mp 107 9910 6951
mp 384 9911 1321
mp 209 1321 9912
= 7 566
imp 9914 89
all 9915
imp 9916 89
* 6419 17
s 9918
= 7732 9919
imp 9920 89
all 9921
imp 9922 89
imp 9917 9923
all 9924
imp 9925 89
all 9926
imp 9927 89
* 389 5
= 9929 7921
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
* 519 5
= 9936 7932
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 1120 9943
imp 3847 9944
imp 6417 9945
imp 1537 9946
imp 2957 2195
imp 234 9948
all 9949
* 690 5
s 7964
= 9951 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 384 9959
imp 6548 9960
imp 9950 9961
imp 2421 9962
all 9963
= 221 524
imp 9965 89
all 9966
imp 9967 89
= 59 695
imp 9969 89
all 9970
imp 9971 89
imp 368 9972
imp 234 9973
all 9974
* 5733 5
* 6625 1
s 9977
= 9976 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 384 9985
imp 380 9986
imp 9975 9987
imp 9968 9988
all 9989
all 9990
spec 405 117 1321
spec 9991 17 9992
spec 9964 17 9993
spec 9947 5 9994
mp 364 9995 1321
mp 376 9996 1321
mp 3843 9997 3881
mp 3555 9998 1321
= 7 568
imp 10000 89
all 10001
imp 10002 89
* 8060 17
s 10004
= 8088 10005
imp 10006 89
all 10007
imp 10008 89
imp 10003 10009
all 10010
imp 10011 89
all 10012
imp 10013 89
= 7 1426
imp 10015 89
all 10016
imp 10017 89
* 6717 1
* 6733 17
s 10020
= 10019 10021
imp 10022 89
all 10023
imp 10024 89
imp 10018 10025
all 10026
imp 10027 89
all 10028
imp 10029 89
* 132 10005
+ 10031 17
* 8060 10032
s 10033
= 8088 10034
imp 10035 89
all 10036
imp 10037 89
imp 10003 10038
all 10039
* 17 7921
+ 10041 1
spec 10028 10042 1321
* 5733 1
= 10044 5
imp 10045 89
all 10046
imp 10047 89
s 8165
* 7781 10049
* 117 10049
+ 10051 5
* 6419 10052
s 10053
= 1 10034
* 8060 1
s 10056
* 132 10057
+ 10058 1
* 8060 10059
s 10060
* 8062 10057
= 10061 10062
* 6733 1
s 10064
* 5 10065
+ 10066 1
* 6733 10067
s 10068
* 6733 5
s 10070
* 10071 10065
= 10069 10072
all 10073
spec 416 6419 1321
spec 10074 117 10075
spec 10063 5 10076
refl 10054
law 10078
subst 10055 10054 10050 10077 10079
imp 2577 89
* 8062 10005
= 8088 10082
imp 10083 89
all 10084
imp 10085 89
* 6733 369
s 10087
= 10044 10088
imp 10089 89
all 10090
imp 10091 89
* 10088 5
= 10044 10093
imp 10094 89
all 10095
imp 10096 89
imp 10092 10097
= 8012 17
imp 10099 89
all 10100
imp 10101 89
= 8012 69
imp 10103 89
all 10104
imp 10105 89
imp 10102 10106
all 10107
* 198 517
s 10109
spec 254 10110 1321
spec 10108 7781 10111
spec 10098 10049 10112
= 10019 10088
imp 10114 89
all 10115
imp 10116 89
imp 1344 10117
spec 10118 1 1321
spec 214 132 4092
spec 256 132 5273
mp 10003 10121 1321
mp 5769 10120 10122
mp 10081 10123 1321
mp 1095 10119 10124
mp 8092 10113 10125
mp 10086 1321 10126
intro 10127
* 6733 117
s 10129
* 10088 10130
= 10019 10131
imp 10132 89
all 10133
imp 10134 89
subst 822 1 132 1321 2871
* 1433 1
= 10137 5
imp 10138 89
all 10139
imp 10140 89
* 10049 7781
= 1 10082
* 8062 1
* 1 8062
= 10144 10145
spec 66 7781 1321
spec 10146 10049 10147
refl 10050
law 10149
subst 10143 10050 10142 10148 10150
* 1394 1
= 10152 10005
imp 10153 89
all 10154
imp 10155 89
= 10137 10130
imp 10157 89
all 10158
imp 10159 89
* 10130 5
= 10137 10161
imp 10162 89
all 10163
imp 10164 89
imp 10160 10165
* 1762 1256
s 10167
* 10168 1
= 10169 17
imp 10170 89
all 10171
imp 10172 89
= 10169 69
imp 10174 89
all 10175
imp 10176 89
imp 10173 10177
all 10178
spec 254 1223 1321
spec 10179 10049 10180
spec 10166 7781 10181
* 1223 17
= 10183 10049
spec 10154 17 1321
mp 10184 10185 1321
intro 10186
mp 10156 10182 10187
subst 10141 10142 10050 10151 10188
subst 10135 132 1 10136 10189
mp 10086 1321 10190
intro 10191
mp 10081 10128 10192
intro 10193
dne 10194
subst 10048 10050 10054 10080 10195
intro 10196
gen 10197
mp 10040 10043 10198
intro 10199
mp 10030 1321 10200
intro 10201
gen 10202
mp 9932 1321 10203
intro 10204
dne 10205
mp 10014 1321 10206
intro 10207
gen 10208
mp 9935 9999 10209
intro 10210
dne 10211
mp 9928 1321 10212
intro 10213
gen 10214
mp 9858 9913 10215
intro 10216
dne 10217
intro 10218
intro 10219
gen 10220
mp 9872 9909 10221
mp 9861 9864 10222
intro 10223
intro 10224
gen 10225
gen 10226
mp 448 9854 10227
intro 10228
* 17 4516
+ 10230 5
* 117 10231
s 10232
= 10233 1
* 5 980
* 1 10235
+ 2591 2233
+ 10236 10237
+ 51 10238
s 353
* 10240 4516
= 1 10241
= 10241 1
+ 51 2233
+ 51 2591
* 10244 10245
+ 51 1202
* 10247 4551
= 10248 1
+ 10236 2233
+ 10245 10250
* 5 8947
+ 10252 1202
+ 4551 10253
= 10254 1
+ 2591 10250
+ 51 10256
+ 4550 10253
+ 51 10258
= 10259 221
+ 10252 1
+ 4550 10261
+ 4550 1
+ 10252 10263
= 10262 10264
+ 4555 8
+ 5 4556
= 10266 10267
all 10268
spec 34 2591 1321
spec 10269 10236 10270
spec 10265 2233 10271
refl 10257
law 10273
subst 10260 10256 10238 10272 10274
+ 4551 1
+ 51 10263
= 10276 10277
spec 5003 2591 5004
spec 10278 10250 10279
subst 10255 10257 10239 10275 10280
* 51 10245
* 2233 10245
+ 10282 10283
* 51 4551
* 1202 4551
+ 10285 10286
= 10287 1
+ 10245 10283
+ 4551 10286
= 10290 10276
= 10286 1
+ 2233 10236
+ 1 1202
= 1203 10294
spec 15 2233 1321
spec 10295 10236 10296
* 2233 2591
+ 9256 10298
* 1202 51
* 1202 4550
+ 10300 10301
= 10302 1
+ 2233 10298
+ 1202 10301
= 10305 1203
= 10301 1
* 1 980
* 5 10308
* 5 3678
* 17 10310
= 10311 1
* 64 980
spec 9265 980 9266
* 59 980
* 69 3678
* 1 3678
= 10316 10317
refl 10315
law 10319
subst 10318 59 64 3635 10320
= 1 10316
* 153 1
* 117 59
= 10323 10324
all 10325
spec 86 5 1321
spec 10326 1 10327
spec 84 980 10328
subst 10322 10315 10309 10329 10320
subst 10312 10315 10313 10321 10330
subst 10312 10313 10236 10314 10331
* 17 2591
* 5 10333
* 117 4550
* 17 10335
= 10336 70
= 10335 1
* 2591 17
* 4550 1
* 5 243
= 10340 10341
spec 85 17 8823
spec 10342 17 10343
* 70 17
* 153 117
= 10346 2272
spec 2273 1 2274
refl 10345
law 10349
subst 10347 70 2591 10348 10350
= 1 10346
spec 9195 1 9196
spec 10325 17 10353
subst 10352 10345 10333 10354 10350
subst 10338 10345 10339 10351 10355
subst 10338 10339 10308 10344 10356
refl 10334
law 10358
subst 10337 10333 10308 10357 10359
* 17 243
= 9283 10361
spec 10326 17 10327
spec 10362 2591 10363
subst 10307 10334 10309 10360 10364
subst 10307 10309 10236 10332 10365
refl 10304
law 10367
subst 10306 10298 10236 10366 10368
+ 1 10301
= 10302 10370
spec 53 2233 1321
refl 10299
law 10373
subst 10371 9256 2233 10372 10374
subst 10303 10304 10293 10369 10375
* 1202 221
+ 10300 9283
= 10377 10378
* 8967 8
* 8967 5
+ 10381 9191
= 10380 10382
all 10383
spec 74 2233 1321
spec 10384 51 10385
spec 10379 2591 10386
subst 10292 10299 10293 10376 10387
subst 10292 10293 10250 10297 10388
refl 10289
law 10390
subst 10291 10283 10250 10389 10391
+ 1 10286
= 10287 10393
= 10285 1
* 51 2591
+ 850 10396
* 51 4550
+ 850 10398
= 10399 1
+ 51 10396
+ 51 10398
= 10402 221
spec 56 2591 1321
refl 10401
law 10405
subst 10403 10396 2591 10404 10406
+ 1 10398
= 10399 10408
refl 10397
law 10410
subst 10409 850 51 5051 10411
subst 10400 10401 10245 10407 10412
spec 5056 2591 5062
subst 10395 10397 10245 10413 10414
refl 10284
law 10416
subst 10394 10282 10245 10415 10417
subst 10288 10289 10251 10392 10418
* 10247 1
+ 55 9283
= 10420 10421
spec 4726 2233 4727
spec 10422 10245 10423
subst 10249 10284 10251 10419 10424
subst 10249 10251 10239 10281 10425
* 10244 407
* 10247 4516
= 10428 10420
= 4516 1
+ 2591 51
+ 1 4550
= 10263 10432
spec 15 2591 1321
spec 10433 51 10434
s 2591
= 1 4554
= 4554 1
+ 2591 0
s 10439
= 4573 198
add0 2591
law 10442
refl 10440
law 10444
subst 10441 10439 2591 10443 10445
addS 2591 0
law 10447
subst 10438 10440 10436 10446 10448
refl 10431
law 10450
subst 10437 10431 10436 10449 10451
= 4516 198
refl 407
law 10454
subst 10453 70 2591 10348 10455
subst 10430 10436 10431 10452 10456
subst 10430 10431 10245 10435 10457
refl 10427
law 10459
subst 10429 407 10245 10458 10460
* 1 4516
= 10241 10462
= 10240 1
+ 2233 51
spec 10295 51 10296
s 2233
+ 1202 51
= 1 10468
= 10468 1
+ 2233 0
s 10471
+ 1202 0
s 10473
= 10474 198
add0 2233
law 10476
refl 10472
law 10478
subst 10475 10471 2233 10477 10479
addS 2233 0
law 10481
subst 10470 10472 10467 10480 10482
refl 10465
law 10484
subst 10469 10465 10467 10483 10485
= 10240 198
refl 412
law 10488
subst 10487 69 2233 2275 10489
subst 10464 10467 10465 10486 10490
subst 10464 10465 10244 10466 10491
refl 413
law 10493
subst 10463 412 10244 10492 10494
subst 10243 10427 10246 10461 10495
subst 10243 10246 10239 10426 10496
subst 10242 413 10239 10497 10494
+ 10238 51
+ 4550 1202
+ 10252 10500
+ 10501 51
= 10502 1
+ 51 10237
+ 10236 10504
+ 10252 221
+ 51 10261
= 10506 10507
* 17 8969
+ 10509 8
+ 10509 1
+ 5 10511
= 10510 10512
all 10513
spec 34 10236 1321
spec 10514 51 10515
spec 10508 10237 10516
+ 10237 51
+ 10236 10518
+ 10500 51
+ 10252 10520
= 10521 10261
= 10520 1
+ 2591 10244
+ 4550 221
= 10525 10277
spec 10269 51 10270
spec 10526 2233 10527
+ 2591 10465
+ 4550 10468
= 10530 10263
refl 10529
law 10532
subst 10531 10465 10244 10466 10533
+ 10500 1
+ 4550 1203
= 10535 10536
+ 4555 5
+ 10538 1
= 10539 10266
all 10540
spec 23 2591 1321
spec 10541 2233 10542
spec 10537 51 10543
subst 10523 10529 10524 10534 10544
subst 10523 10524 10504 10528 10545
refl 10519
law 10547
subst 10522 10518 10504 10546 10548
+ 10501 1
+ 10252 10535
= 10550 10551
+ 10509 5
+ 10553 1
= 10554 10510
all 10555
spec 23 10236 1321
spec 10556 10237 10557
spec 10552 51 10558
subst 10503 10519 10505 10549 10559
subst 10503 10505 10239 10517 10560
s 10238
= 1 10502
+ 10238 0
s 10564
+ 10501 0
s 10566
= 10567 198
add0 10238
law 10569
refl 10565
law 10571
subst 10568 10564 10238 10570 10572
addS 10238 0
law 10574
subst 10503 10565 10562 10573 10575
refl 10499
law 10577
subst 10563 10499 10562 10576 10578
= 10233 198
= 10232 1
* 1 2233
+ 10582 5
+ 1 10583
* 17 10584
* 5 1202
+ 10586 17
+ 5 10587
* 117 10588
= 10589 1
* 17 10583
+ 70 10591
* 117 10587
+ 153 10593
= 10594 1
+ 2591 10591
+ 4550 10593
= 10597 10263
= 10593 1
* 17 10582
+ 10600 69
* 117 10586
+ 10602 353
= 10603 1
+ 10236 69
+ 10252 353
= 10606 10261
refl 10605
law 10608
subst 10607 69 2233 2275 10609
+ 1 353
= 10603 10611
= 10602 1
* 17 2233
* 1 10614
* 5 9629
= 10616 59
= 9629 1
* 2233 17
spec 10362 17 10363
* 69 17
= 9635 2272
refl 10621
law 10623
subst 10622 69 2233 2275 10624
= 1 9635
* 353 1
* 117 70
= 10627 10628
spec 9195 5 9196
spec 10629 17 10630
subst 10626 10621 10614 10631 10624
subst 10618 10621 10619 10625 10632
subst 10618 10619 10235 10620 10633
refl 10615
law 10635
subst 10617 10614 10235 10634 10636
* 2591 2233
spec 10342 2233 10343
* 70 2233
* 153 1202
= 10641 8946
refl 10640
law 10643
subst 10642 70 2591 10348 10644
= 1 10641
spec 10325 2233 10353
subst 10646 10640 10600 10647 10644
subst 10613 10640 10638 10645 10648
subst 10613 10638 10615 10639 10649
subst 10613 10615 10236 10637 10650
refl 10601
law 10652
subst 10612 10600 10236 10651 10653
subst 10604 10605 10250 10610 10654
+ 10586 1
* 117 10656
+ 10602 243
= 10657 10658
spec 9164 10582 9165
spec 10659 5 10660
subst 10599 10601 10250 10655 10661
refl 10596
law 10663
subst 10598 10591 10250 10662 10664
+ 1 10593
= 10594 10666
refl 10592
law 10668
subst 10667 70 2591 10348 10669
subst 10595 10596 10256 10665 10670
spec 9164 1 9165
spec 8355 10583 10672
subst 10590 10592 10256 10671 10673
subst 10590 10256 10238 10272 10674
= 10232 243
= 10231 1
+ 10583 1
+ 10587 5
= 10679 1
+ 10582 13
+ 10586 8
+ 5 10656
= 10682 10683
* 17 8967
+ 10685 8
+ 10685 1
+ 5 10687
= 10686 10688
all 10689
spec 34 10582 1321
spec 10690 1 10691
spec 10684 5 10692
+ 10582 8
+ 10586 18
= 10695 10656
refl 10694
law 10697
subst 10696 8 13 8538 10698
+ 10587 1
+ 10586 25
= 10700 10701
+ 10685 5
+ 10703 1
= 10704 10686
all 10705
spec 23 10582 1321
spec 10706 5 10707
spec 10702 1 10708
subst 10680 10694 10681 10699 10709
subst 10680 10681 10584 10693 10710
= 10231 13
= 10230 1
* 5 10245
* 17 4551
= 10715 1
+ 5 10582
spec 5345 10582 5346
* 5 2591
+ 5019 10719
* 17 4550
+ 8342 10721
= 10722 1
+ 5 10719
+ 17 10721
= 10725 25
= 10721 1
* 64 17
spec 9265 17 9266
* 59 17
* 69 117
= 10731 2272
refl 10730
law 10733
subst 10732 59 64 3635 10734
= 1 10731
spec 84 17 10328
subst 10736 10730 10719 10737 10734
subst 10727 10730 10728 10735 10738
subst 10727 10728 10582 10729 10739
refl 10724
law 10741
subst 10726 10719 10582 10740 10742
+ 1 10721
= 10722 10744
refl 10720
law 10746
subst 10745 5019 5 3661 10747
subst 10723 10724 10717 10743 10748
spec 8371 2591 8372
subst 10716 10720 10717 10749 10750
subst 10716 10717 10583 10718 10751
= 10230 70
refl 408
law 10754
subst 10753 407 10245 10458 10755
subst 10713 10714 10583 10752 10756
refl 409
law 10758
subst 10712 408 10583 10757 10759
subst 10677 10678 10584 10711 10760
refl 410
law 10762
subst 10676 409 10584 10761 10763
subst 10581 10585 10238 10675 10764
refl 411
law 10766
subst 10580 410 10238 10765 10767
subst 10234 10562 10499 10579 10768
subst 10234 10499 10239 10561 10769
subst 10234 10239 413 10498 10770
gen 10771
gen 10772
gen 10773
mp 417 10229 10774
intro 10775
* 1238 5
* 1223 1
s 10778
= 10777 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
= 58 369
imp 10787 89
all 10788
spec 6416 198 1321
spec 225 1 1321
mp 225 10790 10791
imp 640 191
imp 6270 10793
spec 4373 17 4375
spec 10794 117 10795
+ 198 5
= 10797 17
spec 426 5 1321
+ 6 17
= 10800 1
+ 51 13
+ 173 5
= 1 10803
= 10803 1
+ 5443 5
= 10806 1
+ 51 18
= 10808 221
refl 5001
law 10810
subst 10809 8 13 8538 10811
spec 5457 1 5458
subst 10807 5001 10802 10812 10813
= 10803 13
refl 7
law 10816
subst 10815 6 4722 5515 10817
subst 10805 5000 10802 10814 10818
subst 10804 7 10802 10819 10817
+ 221 5
spec 5002 5 5005
= 10800 42
refl 10797
law 10824
subst 10823 198 221 4414 10825
subst 10801 10821 10802 10822 10826
subst 10801 10802 7 10820 10827
subst 10801 7 17 1321 10828
mp 10798 10799 10829
intro 10830
mp 428 10796 10831
mp 3750 10832 1321
mp 1120 10792 10833
* 1409 5
s 10152
= 10835 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
* 1238 1
* 1237 1237
* 1237 10845
s 10846
= 10844 10847
imp 10848 89
all 10849
= 221 1237
imp 10851 89
all 10852
imp 10853 89
spec 351 385 1321
= 221 573
imp 10856 89
all 10857
imp 10858 89
imp 234 10859
imp 2905 10860
spec 241 173 1321
spec 10861 369 10862
mp 2901 10863 7899
mp 2421 10864 1321
mp 10854 10855 10865
* 1448 5
s 10137
= 10867 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
* 566 1408
* 4028 10876
+ 10877 5
* 1409 10878
= 10879 10836
imp 10880 89
all 10881
imp 10882 89
* 288 1237
* 2993 10884
+ 10885 1
spec 10873 10886 1321
* 1238 10886
* 1223 10885
s 10889
= 10888 10890
spec 10881 10885 1321
= 10879 1
* 1238 10885
+ 10894 10844
* 1409 10877
+ 10896 10835
= 10897 1
+ 10894 10847
* 1408 1408
* 1408 10900
s 10901
+ 10896 10902
= 10903 1
* 518 10885
s 10905
+ 10894 10906
* 6463 10877
s 10908
+ 10896 10909
= 10910 1
+ 1238 518
* 10912 10885
s 10913
+ 1409 6463
* 10915 10877
s 10916
* 1 10877
s 10918
= 10917 10919
= 1 1394
= 1394 1
+ 288 173
* 10923 517
s 10924
+ 566 288
* 10926 524
s 10927
= 10928 1
+ 1237 518
s 10930
= 1 10915
+ 1409 1
+ 1408 1
s 10934
= 10933 10935
spec 11 1237 1321
spec 10936 518 10937
refl 10912
law 10939
subst 10932 10912 10931 10938 10940
= 10928 198
* 10926 1
+ 576 293
= 10943 10944
+ 568 5
* 10946 1
+ 7167 59
= 10947 10948
all 10949
spec 80 288 1321
spec 10950 173 10951
spec 10945 517 10952
refl 10925
law 10954
subst 10942 10924 10930 10953 10955
subst 10929 10931 10912 10941 10956
* 1 524
s 10958
= 1394 10959
+ 288 17
s 10961
= 1 10926
addS 288 17
law 10964
refl 10923
law 10966
subst 10963 10923 10962 10965 10967
= 568 198
+ 566 117
= 1 10970
refl 10961
law 10972
subst 10971 10961 132 1321 10973
refl 566
law 10975
subst 10969 132 10961 10974 10976
subst 8504 10962 10923 10968 10977
refl 1223
law 10979
subst 10960 566 10923 10978 10980
subst 10922 10925 10912 10957 10981
subst 10921 1223 10912 10982 10980
refl 10914
law 10984
subst 10920 10912 1223 10983 10985
+ 10894 10905
s 10987
+ 10896 10908
s 10989
= 10990 198
= 1 10916
* 10915 1
* 1409 1
* 6463 1
+ 10994 10995
= 10993 10996
+ 1448 5
* 10998 1
* 1448 1
+ 11000 59
= 10999 11001
all 11002
spec 80 1238 1321
spec 11003 518 11004
spec 10997 10885 11005
refl 10913
law 11007
subst 10992 10913 10987 11006 11008
refl 10988
law 11010
subst 10991 10987 10913 11009 11011
addS 10894 10905
law 11013
subst 10911 10988 10914 11012 11014
subst 10911 10914 10890 10986 11015
+ 10896 198
= 10903 11017
= 1 10908
= 10908 1
* 173 2993
* 517 10884
* 11021 11022
* 524 10876
* 1 11024
= 11025 10901
* 288 4028
= 1 11027
= 11027 1
* 288 2979
* 566 4019
= 11031 576
refl 11030
law 11033
subst 11032 2979 517 1321 11034
+ 10586 4550
+ 2233 11036
+ 5 11037
= 1 11031
= 11031 1
+ 5 2233
* 4698 11041
* 4700 8949
= 11043 1
+ 11041 11036
+ 8949 1
+ 17 1203
= 11046 11047
spec 5355 2233 5356
spec 11048 11036 11049
* 51 11041
* 117 11041
+ 11051 11052
* 51 8949
* 132 8949
+ 11054 11055
= 11056 1
+ 11041 11052
+ 8949 11055
= 11059 11046
= 11055 1
+ 4550 10586
spec 4558 10586 4559
* 117 2233
+ 153 11064
* 132 1202
+ 151 11066
= 11067 1
+ 4550 11064
+ 4555 11066
= 11070 4556
= 11066 1
* 5 353
* 17 1086
= 11074 70
refl 11073
law 11076
subst 11075 353 1202 9335 11077
* 4550 17
* 4555 1
* 17 2219
= 11080 11081
spec 10326 117 10327
spec 11082 17 11083
* 153 17
* 151 117
= 11086 2272
refl 11085
law 11088
subst 11087 153 4550 4562 11089
= 1 11086
* 151 1
* 132 70
= 11092 11093
spec 9645 5 9646
spec 11094 17 11095
subst 11091 11085 11064 11096 11089
subst 11072 11085 11079 11090 11097
subst 11072 11079 11073 11084 11098
subst 11072 11073 10586 11078 11099
refl 11069
law 11101
subst 11071 11064 10586 11100 11102
+ 1 11066
= 11067 11104
refl 11065
law 11106
subst 11105 153 4550 4562 11107
subst 11068 11069 11062 11103 11108
* 132 25
+ 151 2219
= 11110 11111
* 369 8
+ 2401 5581
= 11113 11114
all 11115
spec 74 117 1321
spec 11116 5 11117
spec 11112 2233 11118
subst 11061 11065 11062 11109 11119
subst 11061 11062 11036 11063 11120
refl 11058
law 11122
subst 11060 11052 11036 11121 11123
+ 1 11055
= 11056 11125
= 11054 1
* 51 2233
+ 4347 11128
+ 4358 9715
= 11130 1
+ 5 11128
+ 17 9715
= 11133 25
spec 56 2233 1321
refl 11132
law 11136
subst 11134 11128 2233 11135 11137
+ 1 9715
= 11130 11139
refl 11129
law 11141
subst 11140 4347 5 4714 11142
subst 11131 11132 11041 11138 11143
spec 9735 2233 9736
subst 11127 11129 11041 11144 11145
refl 11053
law 11147
subst 11126 11051 11041 11146 11148
subst 11057 11058 11045 11124 11149
spec 4721 11041 4728
subst 11044 11053 11045 11150 11151
subst 11044 11045 11038 11050 11152
* 4698 2979
* 4700 4019
= 11155 4719
= 4019 1
* 5443 5
* 4698 17
= 11159 1
+ 4347 69
+ 4358 353
= 11162 1
+ 5 69
+ 17 353
= 11165 25
refl 11164
law 11167
subst 11166 69 2233 2275 11168
= 11162 10611
refl 11161
law 11171
subst 11170 4347 5 4714 11172
subst 11163 11164 11041 11169 11173
= 9809 9812
spec 4726 17 4727
spec 11175 5 11176
subst 11160 11161 11041 11174 11177
= 4019 2591
= 288 1
spec 6066 51 6067
= 1 4733
= 4733 1
= 4741 198
add0 17
law 11185
refl 5502
law 11187
subst 11184 5501 17 11186 11188
addS 17 0
law 11190
subst 11183 5502 173 11189 11191
refl 5342
law 11193
subst 11182 5342 173 11192 11194
subst 11180 5342 5443 11181 11195
refl 2979
law 11197
subst 11179 173 5443 11196 11198
subst 11157 11158 11041 11178 11199
refl 11154
law 11201
subst 11156 2979 11041 11200 11202
* 1 4019
= 11031 11204
subst 11205 288 4698 4756 11034
subst 11040 11154 11042 11203 11206
subst 11040 11042 11038 11153 11207
subst 11039 11030 11038 11208 11034
* 5443 4695
+ 17 4555
* 4698 11211
= 11212 1
+ 2233 10586
+ 4695 11214
+ 1202 10685
+ 11211 11216
= 11217 1
+ 4550 11214
+ 5 11219
+ 4555 11216
+ 17 11221
= 11222 25
= 11221 1
+ 2233 11062
+ 4555 10685
+ 1202 11226
= 11227 1203
refl 11225
law 11229
subst 11228 11062 11036 11063 11230
+ 4555 1203
+ 1202 4556
= 11232 11233
+ 9078 8
+ 9078 1
+ 5 11236
= 11235 11237
all 11238
spec 34 4550 1321
spec 11239 2233 11240
spec 11234 10586 11241
subst 11224 11225 11037 11231 11242
refl 11220
law 11244
subst 11223 11219 11037 11243 11245
+ 11211 1
+ 17 4556
= 11247 11248
spec 5355 4550 5356
spec 11249 11214 11250
subst 11218 11220 11038 11246 11251
* 51 4695
* 17 4695
+ 11253 11254
* 51 11211
* 117 11211
+ 11256 11257
= 11258 1
+ 4695 11254
+ 11211 11257
= 11261 11247
= 11257 1
+ 69 10721
* 117 4555
+ 353 11265
= 11266 1
+ 2233 10721
+ 1202 11265
= 11269 1203
= 11265 1
* 2233 117
spec 10362 117 10363
* 353 132
= 11274 2544
refl 10731
law 11276
subst 11275 69 2233 2275 11277
= 1 11274
spec 10629 117 10630
subst 11279 10731 10721 11280 11277
subst 11271 10731 11272 11278 11281
subst 11271 11272 10586 11273 11282
refl 11268
law 11284
subst 11270 10721 10586 11283 11285
+ 1 11265
= 11266 11287
refl 11264
law 11289
subst 11288 69 2233 2275 11290
subst 11267 11268 11214 11286 11291
* 117 25
+ 353 243
= 11293 11294
spec 9164 5 9165
spec 11295 4550 11296
subst 11263 11264 11214 11292 11297
refl 11260
law 11299
subst 11262 11254 11214 11298 11300
+ 1 11257
= 11258 11302
= 11256 1
+ 4347 10398
* 51 4555
+ 4358 11306
= 11307 1
+ 5 10398
+ 17 11306
= 11310 25
spec 56 4550 1321
refl 11309
law 11313
subst 11311 10398 4550 11312 11314
+ 1 11306
= 11307 11316
refl 11305
law 11318
subst 11317 4347 5 4714 11319
subst 11308 11309 4695 11315 11320
spec 9735 4550 9736
subst 11304 11305 4695 11321 11322
refl 11255
law 11324
subst 11303 11253 4695 11323 11325
subst 11259 11260 11215 11301 11326
spec 11175 4695 11176
subst 11213 11255 11215 11327 11328
subst 11213 11215 11038 11252 11329
* 5443 2993
* 4698 4028
= 11332 9809
refl 11331
law 11334
subst 11333 2993 4695 4760 11335
* 1 4028
= 11027 11337
refl 11021
law 11339
subst 11338 173 5443 11196 11340
subst 11029 11331 11210 11336 11341
subst 11029 11210 11038 11330 11342
subst 11029 11038 11030 11209 11343
subst 11029 11030 1237 11035 11344
subst 11028 11021 1237 11345 11340
* 1408 1
= 11347 10901
= 1 11024
= 11024 1
* 517 288
* 11351 1237
* 524 566
* 11353 1408
* 1 1408
= 11354 11355
* 524 1
= 11357 10958
spec 66 517 1321
spec 11358 288 11359
refl 11352
law 11361
subst 11356 11351 1237 11360 11362
= 1 11354
* 11353 1
* 524 576
= 11365 11366
* 2774 1
* 695 59
= 11368 11369
all 11370
spec 86 517 1321
spec 11371 288 11372
spec 11367 1237 11373
subst 11364 11352 11022 11374 11362
subst 11350 11352 10845 11363 11375
refl 11022
law 11377
subst 11349 11022 10845 11376 11378
refl 10846
law 11380
subst 11348 10845 11022 11379 11381
subst 11026 1237 11021 11346 11382
* 4028 1
* 6463 11384
* 11027 11357
= 11385 11386
* 7981 59
* 695 1
* 573 11389
= 11388 11390
all 11391
* 3458 59
* 5713 70
= 11393 11394
all 11395
all 11396
spec 359 173 1321
spec 11397 517 11398
spec 11392 2993 11399
spec 11387 10884 11400
subst 11020 11023 10846 11383 11401
refl 10905
law 11403
subst 11019 10905 10846 11402 11404
refl 10899
law 11406
subst 11018 10846 10905 11405 11407
subst 10904 10907 10890 11016 11408
+ 10896 1
= 10897 11410
refl 10895
law 11412
subst 11411 10844 10847 1321 11413
subst 10898 10899 10890 11409 11414
+ 10877 1
* 1409 11416
+ 10896 10994
= 11417 11418
* 1448 8
+ 10867 11000
= 11420 11421
all 11422
spec 74 1238 1321
spec 11423 10885 11424
spec 11419 1 11425
subst 10893 10895 10890 11415 11426
mp 10891 10892 11427
intro 11428
mp 10883 10887 11429
intro 11430
mp 10875 1321 11431
intro 11432
gen 11433
mp 10850 10866 11434
intro 11435
dne 11436
mp 10843 1321 11437
intro 11438
gen 11439
mp 10789 10834 11440
intro 11441
dne 11442
mp 10786 1321 11443
intro 11444
gen 11445
mp 383 1321 11446
intro 11447
dne 11448
intro 11449
intro 11450
intro 11451
intro 11452
gen 11453
gen 11454
gen 11455
gen 11456
mp 406 10776 11457
intro 11458
* 1086 69
= 11460 1
* 117 83
* 117 69
* 132 11463
= 11464 1
* 117 9264
* 151 153
= 1 11467
spec 11094 70 11095
refl 355
law 11470
subst 11468 355 11466 11469 11471
= 11464 2219
= 11463 1
* 17 153
= 1 11475
= 11475 1
= 11475 70
refl 9264
law 11479
subst 11478 70 2591 10348 11480
subst 11477 10719 10582 10740 11481
subst 11476 9264 10582 11482 11480
* 17 64
= 11064 1
* 1 69
= 11073 59
refl 11486
law 11488
subst 11487 69 2233 2275 11489
* 2591 5
spec 10342 5 10343
* 70 5
= 11085 2591
refl 11493
law 11495
subst 11494 70 2591 10348 11496
= 1 11085
spec 10325 5 10353
subst 11498 11493 11484 11499 11496
subst 11485 11493 11491 11497 11500
subst 11485 11491 11486 11492 11501
subst 11485 11486 10582 11490 11502
= 11463 243
refl 83
law 11505
subst 11504 59 64 3635 11506
subst 11474 11484 10582 11503 11507
subst 11474 10582 9264 11483 11508
refl 11462
law 11510
subst 11473 83 9264 11509 11511
subst 11465 11466 355 11472 11512
spec 9644 59 9647
subst 11461 11462 355 11513 11514
gen 11515
gen 11516
gen 11517
gen 11518
mp 360 11459 11519
intro 11520
mp 234 3278 1321
* 17 980
s 11523
= 2982 11524
imp 11525 89
all 11526
imp 11527 89
s 59
* 6 11529
= 11530 346
spec 11526 11529 1321
s 64
* 198 11533
* 1 3440
s 11535
= 11534 11536
subst 1018 5 198 1321 4079
* 6 5
s 11539
* 1499 11540
= 11541 1
+ 3440 11535
+ 3440 11543
+ 3440 11544
+ 1 11545
+ 1 11546
+ 1 11547
+ 51 11548
+ 51 11549
* 198 3979
s 11551
* 6 860
s 11553
= 1 11554
= 11554 1
+ 11549 51
+ 344 345
+ 344 11558
+ 344 11559
+ 5 11560
+ 5 11561
+ 5 11562
+ 51 11563
+ 11564 51
= 11565 1
+ 11548 51
+ 51 11567
+ 11563 51
+ 51 11569
= 11570 221
= 11569 1
+ 51 11547
+ 1 11573
spec 9765 11547 9767
+ 11547 51
+ 1 11576
+ 11562 51
+ 5 11578
= 11579 8
= 11578 1
+ 51 11546
+ 1 11582
spec 9765 11546 9767
+ 11546 51
+ 1 11585
+ 11561 51
+ 5 11587
= 11588 8
= 11587 1
+ 51 11545
+ 1 11591
spec 9765 11545 9767
+ 11545 51
+ 1 11594
+ 11560 51
+ 5 11596
= 11597 8
= 11596 1
+ 51 11544
+ 3440 11600
+ 344 221
= 11602 5124
spec 5115 51 5116
spec 11603 11544 11604
+ 11544 51
+ 3440 11606
+ 11559 51
+ 344 11608
= 11609 866
= 11608 1
+ 51 11543
+ 3440 11612
spec 11603 11543 11604
+ 11543 51
+ 3440 11615
+ 11558 51
+ 344 11617
= 11618 866
= 11617 1
+ 51 11535
+ 3440 11621
spec 11603 11535 11604
+ 11535 51
+ 3440 11624
+ 345 51
+ 344 11626
= 11627 866
+ 345 1
+ 1 345
= 11629 11630
spec 15 11535 1321
spec 11631 51 11632
refl 11625
law 11634
subst 11628 11624 11621 11633 11635
+ 11558 1
+ 344 11629
= 11637 11638
+ 980 5
+ 11640 1
= 11641 5112
all 11642
spec 23 3440 1321
spec 11643 11535 11644
spec 11639 51 11645
subst 11620 11625 11622 11636 11646
subst 11620 11622 11612 11623 11647
refl 11616
law 11649
subst 11619 11615 11612 11648 11650
+ 11559 1
+ 344 11637
= 11652 11653
spec 11643 11543 11644
spec 11654 51 11655
subst 11611 11616 11613 11651 11656
subst 11611 11613 11600 11614 11657
refl 11607
law 11659
subst 11610 11606 11600 11658 11660
+ 11560 1
+ 344 11652
= 11662 11663
spec 11643 11544 11644
spec 11664 51 11665
subst 11599 11607 11601 11661 11666
subst 11599 11601 11591 11605 11667
refl 11595
law 11669
subst 11598 11594 11591 11668 11670
+ 11561 1
+ 5 11662
= 11672 11673
spec 22 11545 8289
spec 11674 51 11675
subst 11590 11595 11592 11671 11676
subst 11590 11592 11582 11593 11677
refl 11586
law 11679
subst 11589 11585 11582 11678 11680
+ 11562 1
+ 5 11672
= 11682 11683
spec 22 11546 8289
spec 11684 51 11685
subst 11581 11586 11583 11681 11686
subst 11581 11583 11573 11584 11687
refl 11577
law 11689
subst 11580 11576 11573 11688 11690
+ 11563 1
+ 5 11682
= 11692 11693
spec 22 11547 8289
spec 11694 51 11695
subst 11572 11577 11574 11691 11696
subst 11572 11574 11549 11575 11697
refl 11568
law 11699
subst 11571 11567 11549 11698 11700
+ 11564 1
+ 51 11692
= 11702 11703
spec 5003 11548 5004
spec 11704 51 11705
subst 11566 11568 11550 11701 11706
s 11549
= 1 11565
+ 11549 0
s 11710
+ 11564 0
s 11712
= 11713 198
add0 11549
law 11715
refl 11711
law 11717
subst 11714 11710 11549 11716 11718
addS 11549 0
law 11720
subst 11566 11711 11708 11719 11721
refl 11557
law 11723
subst 11709 11557 11708 11722 11724
= 11554 198
= 11553 1
* 221 4994
+ 5 344
+ 5 11729
+ 51 11730
* 4722 11731
= 11732 1
+ 1 11544
+ 4994 11734
+ 5 11559
+ 11731 11736
= 11737 1
+ 4993 11734
+ 51 11739
+ 11730 11736
+ 51 11741
= 11742 221
= 11741 1
+ 4992 11734
+ 1 11745
+ 11729 11736
+ 5 11747
= 11748 8
= 11747 1
+ 3440 11734
+ 1 11751
+ 344 11736
+ 5 11753
= 11754 8
spec 5111 11544 5117
refl 11752
law 11757
subst 11755 11751 11546 11756 11758
+ 11729 1
= 11760 5110
spec 22 3440 8289
spec 11761 11734 11762
subst 11750 11752 11547 11759 11763
refl 11746
law 11765
subst 11749 11745 11547 11764 11766
+ 11730 1
+ 5 11760
= 11768 11769
spec 22 4992 8289
spec 11770 11734 11771
subst 11744 11746 11548 11767 11772
refl 11740
law 11774
subst 11743 11739 11548 11773 11775
+ 11731 1
+ 51 11768
= 11777 11778
spec 5003 4993 5004
spec 11779 11734 11780
subst 11738 11740 11549 11776 11781
* 51 4994
* 1 4994
+ 11783 11784
* 51 11731
* 5 11731
+ 11786 11787
= 11788 1
+ 4994 11784
+ 11731 11787
= 11791 11777
= 11787 1
* 1 4993
+ 52 11794
* 5 11730
+ 5019 11796
= 11797 1
+ 1 11794
+ 5 11796
= 11800 8
= 11796 1
* 1 4992
+ 3440 11803
* 5 11729
+ 344 11805
= 11806 866
* 5 8
+ 344 59
= 11808 11809
spec 73 1 5030
spec 11810 3440 11811
refl 11804
law 11813
subst 11807 11803 11543 11812 11814
spec 11810 4992 11811
subst 11802 11804 11544 11815 11816
refl 11799
law 11818
subst 11801 11794 11544 11817 11819
+ 1 11796
= 11797 11821
refl 11795
law 11823
subst 11822 52 1 5023 11824
subst 11798 11799 11734 11820 11825
spec 5029 4993 5031
subst 11793 11795 11734 11826 11827
refl 11790
law 11829
subst 11792 11784 11734 11828 11830
+ 1 11787
= 11788 11832
= 11786 1
* 51 4993
+ 850 11835
* 51 11730
+ 850 11837
= 11838 1
+ 51 11835
+ 51 11837
= 11841 221
= 11837 1
* 51 4992
+ 55 11844
* 51 11729
+ 4347 11846
= 11847 1
+ 1 11844
+ 5 11846
= 11850 8
= 11846 1
* 51 3440
+ 55 11853
* 51 344
+ 4347 11855
= 11856 1
+ 1 11853
+ 5 11855
= 11859 8
spec 56 3440 1321
refl 11858
law 11862
subst 11860 11853 3440 11861 11863
+ 1 11855
= 11856 11865
refl 11854
law 11867
subst 11866 55 1 4407 11868
subst 11857 11858 4992 11864 11869
spec 5060 1 5061
spec 5059 3440 11871
subst 11852 11854 4992 11870 11872
refl 11849
law 11874
subst 11851 11844 4992 11873 11875
+ 1 11846
= 11847 11877
refl 11845
law 11879
subst 11878 55 1 4407 11880
subst 11848 11849 4993 11876 11881
spec 5059 4992 11871
subst 11843 11845 4993 11882 11883
refl 11840
law 11885
subst 11842 11835 4993 11884 11886
+ 1 11837
= 11838 11888
refl 11836
law 11890
subst 11889 850 51 5051 11891
subst 11839 11840 4994 11887 11892
spec 5056 4993 5062
subst 11834 11836 4994 11893 11894
refl 11785
law 11896
subst 11833 11783 4994 11895 11897
subst 11789 11790 11735 11831 11898
spec 4725 4994 5069
subst 11733 11785 11735 11899 11900
subst 11733 11735 11549 11782 11901
* 221 3979
* 4722 860
= 11904 4723
refl 11903
law 11906
subst 11905 3979 4994 5085 11907
* 1 860
= 11553 11909
refl 11551
law 11911
subst 11910 198 221 4414 11912
subst 11727 11903 11728 11908 11913
subst 11727 11728 11549 11902 11914
refl 11552
law 11916
subst 11726 11551 11549 11915 11917
subst 11556 11708 11557 11725 11918
subst 11556 11557 11550 11707 11919
subst 11555 11552 11550 11920 11917
+ 51 221
+ 51 4992
* 11922 11923
+ 51 4722
+ 51 11729
* 11925 11926
= 11927 1
+ 1 11734
+ 51 11929
+ 11923 11930
+ 5 11736
+ 51 11932
+ 11926 11933
= 11934 1
+ 4992 11930
+ 51 11936
+ 11729 11933
+ 51 11938
= 11939 221
= 11938 1
+ 3440 11930
+ 1 11942
+ 344 11933
+ 5 11944
= 11945 8
= 11944 1
+ 3440 11929
+ 51 11948
+ 344 11932
+ 51 11950
= 11951 221
= 11950 1
spec 5111 11734 5117
subst 11953 11752 11547 11759 11954
refl 11949
law 11956
subst 11952 11948 11547 11955 11957
spec 11603 11929 11604
subst 11947 11949 11573 11958 11959
refl 11943
law 11961
subst 11946 11942 11573 11960 11962
spec 11761 11930 11762
subst 11941 11943 11574 11963 11964
subst 11941 11574 11549 11575 11965
refl 11937
law 11967
subst 11940 11936 11549 11966 11968
+ 11926 1
+ 51 11760
= 11970 11971
spec 5003 4992 5004
spec 11972 11930 11973
subst 11935 11937 11550 11969 11974
* 51 11923
* 221 11923
+ 11976 11977
* 51 11926
* 4722 11926
+ 11979 11980
= 11981 1
+ 11923 11977
+ 11926 11980
= 11984 11970
= 11980 1
+ 1 11543
+ 11923 11987
+ 5 11558
+ 11926 11989
= 11990 1
+ 4992 11987
+ 51 11992
+ 11729 11989
+ 51 11994
= 11995 221
= 11994 1
+ 3440 11987
+ 1 11998
+ 344 11989
+ 5 12000
= 12001 8
spec 5111 11543 5117
refl 11999
law 12004
subst 12002 11998 11734 12003 12005
spec 11761 11987 11762
subst 11997 11999 11929 12006 12007
refl 11993
law 12009
subst 11996 11992 11929 12008 12010
spec 11972 11987 11973
subst 11991 11993 11930 12011 12012
* 1 11923
+ 11976 12014
* 5 11926
+ 11979 12016
= 12017 1
+ 11923 12014
+ 11926 12016
= 12020 11970
= 12016 1
+ 52 11803
+ 5019 11805
= 12024 1
+ 1 11803
+ 5 11805
= 12027 8
refl 12026
law 12029
subst 12028 11803 11543 11812 12030
+ 1 11805
= 12024 12032
refl 12023
law 12034
subst 12033 52 1 5023 12035
subst 12025 12026 11987 12031 12036
spec 5029 4992 5031
subst 12022 12023 11987 12037 12038
refl 12019
law 12040
subst 12021 12014 11987 12039 12041
+ 1 12016
= 12017 12043
= 11979 1
+ 850 11844
+ 850 11846
= 12047 1
+ 51 11844
+ 51 11846
= 12050 221
refl 12049
law 12052
subst 12051 11844 4992 11873 12053
= 12047 11877
refl 12046
law 12056
subst 12055 850 51 5051 12057
subst 12048 12049 11923 12054 12058
spec 5056 4992 5062
subst 12045 12046 11923 12059 12060
refl 12015
law 12062
subst 12044 11976 11923 12061 12063
subst 12018 12019 11988 12042 12064
spec 4725 11923 5069
subst 11986 12015 11988 12065 12066
subst 11986 11988 11930 12013 12067
refl 11983
law 12069
subst 11985 11977 11930 12068 12070
+ 1 11980
= 11981 12072
refl 11978
law 12074
subst 12073 11976 11923 12061 12075
subst 11982 11983 11931 12071 12076
* 11925 1
+ 55 4723
= 12078 12079
spec 4726 221 4727
spec 12080 11923 12081
subst 11928 11978 11931 12077 12082
subst 11928 11931 11550 11975 12083
* 198 1
s 12085
* 11922 12086
* 11925 11540
= 12088 12078
= 11540 1
+ 4992 51
+ 11729 51
= 12092 1
+ 1 5087
spec 9765 3440 9767
+ 1 5132
+ 5 5134
= 12097 8
refl 12096
law 12099
subst 12098 5132 5087 5133 12100
spec 11761 51 11762
subst 12093 12096 12094 12101 12102
subst 12093 12094 11923 12095 12103
s 4992
= 1 12092
+ 4992 0
s 12107
+ 11729 0
s 12109
= 12110 198
add0 4992
law 12112
refl 12108
law 12114
subst 12111 12107 4992 12113 12115
addS 4992 0
law 12117
subst 12093 12108 12105 12116 12118
refl 12091
law 12120
subst 12106 12091 12105 12119 12121
= 11540 198
= 11539 1
* 221 1
* 4722 5
= 12126 1
+ 55 3440
+ 4347 344
= 12129 5021
refl 12128
law 12131
subst 12130 55 1 4407 12132
spec 4725 1 5069
subst 12127 12128 4992 12133 12134
= 11539 64
refl 12085
law 12137
subst 12136 198 221 4414 12138
subst 12124 12125 4992 12135 12139
refl 12086
law 12141
subst 12123 12085 4992 12140 12142
subst 12090 12105 12091 12122 12143
subst 12090 12091 11923 12104 12144
refl 12087
law 12146
subst 12089 12086 11923 12145 12147
* 1 11540
= 11541 12149
s 198
= 1499 1
+ 221 51
+ 4722 51
= 12154 1
+ 51 4385
+ 51 4388
= 12157 221
refl 12156
law 12159
subst 12158 4385 221 4387 12160
spec 5002 51 5005
subst 12155 12156 11922 12161 12162
s 221
= 1 12154
+ 221 0
s 12166
+ 4722 0
s 12168
= 12169 198
add0 221
law 12171
refl 12167
law 12173
subst 12170 12166 221 12172 12174
addS 221 0
law 12176
subst 12155 12167 12164 12175 12177
refl 12153
law 12179
subst 12165 12153 12164 12178 12180
= 1499 198
refl 12151
law 12183
subst 12182 198 221 4414 12184
subst 12152 12164 12153 12181 12185
subst 12152 12153 11922 12163 12186
* 12151 12086
refl 12188
law 12189
subst 12150 12151 11922 12187 12190
subst 11542 12087 11924 12148 12191
subst 11542 11924 11550 12084 12192
subst 11542 11550 11552 11921 12193
subst 11537 198 5 11538 12194
mp 11531 11532 12195
intro 12196
mp 11528 1321 12197
intro 12198
gen 12199
mp 201 11522 12200
intro 12201
dne 12202
intro 12203
gen 12204
mp 352 11521 12205
intro 12206
spec 203 1 1321
spec 2614 1 2615
mp 234 12209 1321
subst 822 1 0 1321 2871
mp 2526 12210 12211
intro 12212
mp 197 12208 12213
intro 12214
gen 12215
mp 343 12207 12216
intro 12217
imp 321 89
all 12219
= 6969 17
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 621 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
* 198 5
spec 305 12231 1321
spec 12230 17 12232
imp 629 89
all 12234
imp 12235 89
spec 12234 1 1321
imp 6976 629
* 386 1
+ 12239 5
= 12240 517
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 5923 12245
imp 12246 89
imp 12247 6318
all 12248
= 314 524
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 312 12254
imp 12255 89
= 524 323
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 312 12261
imp 12262 89
imp 12256 12263
all 12264
all 12265
spec 334 117 1321
spec 12266 17 12267
spec 12249 5 12268
spec 12238 1 12269
mp 321 12270 1321
mp 330 12237 12271
intro 12272
mp 12236 1321 12273
intro 12274
gen 12275
mp 12220 12233 12276
intro 12277
dne 12278
gen 12279
gen 12280
gen 12281
mp 341 12218 12282
intro 12283
mp 320 1321 7115
intro 12285
dne 12286
mp 312 1321 12287
mp 318 1321 1321
intro 12289
intro 12290
mp 320 1321 12291
intro 12292
dne 12293
spec 469 1 1321
= 1 7128
subst 12296 314 132 1321 7136
subst 2958 314 323 7137 12297
mp 324 12295 12298
intro 12299
mp 471 1321 12300
intro 12301
gen 12302
mp 317 12294 12303
intro 12304
dne 12305
mp 327 12288 12306
intro 12307
intro 12308
gen 12309
gen 12310
gen 12311
gen 12312
mp 335 12284 12313
intro 12314
= 294 173
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 292 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 304 12325
all 12326
= 7 173
imp 12328 89
all 12329
imp 12330 89
+ 2982 5
= 12332 0
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12331 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
ind 304
+ 58 0
= 12344 0
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 225 12349
imp 12350 89
spec 12340 0 1321
mp 225 1321 10791
* 198 0
+ 12354 0
= 12355 0
spec 12346 0 1321
* 6 0
+ 12358 0
= 12359 1
mul0 198
law 12361
add0 12354
law 12363
subst 12360 12354 0 12362 12364
mp 12356 12357 12365
intro 12366
mp 12348 12353 12367
intro 12368
mp 12351 12352 12369
intro 12370
mp 12342 12343 12371
+ 576 5
= 12373 288
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 9917 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
mp 298 1321 1321
intro 12384
intro 12385
mp 300 1321 12386
intro 12387
dne 12388
+ 7167 5
= 12390 566
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 10003 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
= 6 288
imp 12401 89
= 4822 566
imp 12403 89
all 12404
imp 12405 89
+ 576 173
= 12407 288
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
spec 12398 6 1321
imp 5498 89
imp 12416 4917
imp 3121 12417
spec 215 6 1321
spec 12418 288 12419
mp 6286 12420 1321
mp 12402 12421 1321
mp 12406 1321 12422
+ 293 6
= 12424 173
spec 12409 1 1321
+ 573 173
= 12427 1
s 294
s 7158
= 12430 198
refl 12429
law 12432
subst 12431 294 17 1321 12433
addS 293 5
law 12435
subst 12428 12429 173 12434 12436
mp 12425 12426 12437
intro 12438
mp 12411 12423 12439
intro 12440
mp 12414 12415 12441
intro 12442
mp 12400 1321 12443
intro 12444
+ 576 0
= 12446 288
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 2905 12451
imp 12452 89
spec 12398 0 1321
spec 225 117 1321
mp 2905 1321 12455
* 288 198
+ 12457 0
= 12458 173
spec 12448 198 1321
+ 7583 0
= 12461 1
+ 293 288
= 7429 1
+ 64 1
+ 64 173
= 12465 12466
= 1 566
= 1 173
refl 6
law 12470
subst 12469 6 288 1321 12471
refl 288
law 12473
subst 12468 288 6 12472 12474
+ 58 6
refl 12476
law 12477
subst 12467 6 288 12475 12478
subst 12464 12424 173 12437 12479
mulS 288 1
law 12481
add0 12457
law 12483
subst 12462 12457 12463 12482 12484
subst 12462 12463 173 12480 12485
mp 12459 12460 12486
intro 12487
mp 12450 12456 12488
intro 12489
mp 12453 12454 12490
intro 12491
mp 12400 1321 12492
intro 12493
mp 12402 12445 12494
intro 12495
dne 12496
mp 12400 1321 12497
intro 12498
gen 12499
mp 297 12389 12500
intro 12501
dne 12502
intro 12503
mp 300 1321 7319
intro 12505
dne 12506
mp 292 12504 12507
mp 12383 1321 12508
intro 12509
gen 12510
mp 303 1321 12511
intro 12512
dne 12513
intro 12514
gen 12515
mp 12327 12372 12516
gen 12517
mp 306 12315 12518
intro 12519
imp 4922 273
imp 234 12521
all 12522
imp 12523 277
imp 12524 89
imp 12525 89
imp 234 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 285 12531
all 12532
= 8 0
imp 12534 89
all 12535
imp 12536 89
imp 12537 273
imp 234 12538
all 12539
imp 12540 205
imp 12541 89
imp 12542 89
imp 234 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
ind 285
= 59 173
imp 12550 89
all 12551
imp 12552 89
imp 12537 12553
imp 234 12554
all 12555
imp 107 89
imp 12556 12557
imp 12558 89
imp 12559 89
imp 225 12560
imp 12561 89
spec 12546 198 1321
= 221 0
imp 12564 89
all 12565
imp 12566 89
spec 186 0 1321
spec 2625 1 2626
spec 2624 0 12569
mp 234 12570 1321
mp 12537 12571 1321
mp 12567 12568 12572
intro 12573
dne 12574
intro 12575
intro 12576
gen 12577
mp 12556 1321 12578
mp 107 12579 6951
intro 12580
mp 12559 12353 12581
intro 12582
mp 12562 12563 12583
intro 12584
mp 12548 12549 12585
= 8 566
imp 12587 89
all 12588
imp 12589 89
imp 12590 273
imp 234 12591
all 12592
imp 12593 3777
imp 12594 89
imp 12595 89
imp 234 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
* 5 173
= 221 12602
imp 12603 89
all 12604
imp 12605 89
* 17 288
= 59 12607
imp 12608 89
all 12609
imp 12610 89
imp 4922 12611
imp 234 12612
all 12613
= 118 12602
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12614 12619
imp 12620 89
imp 12621 89
imp 12606 12622
imp 12623 89
spec 12599 5079 1321
spec 241 1 1321
spec 240 6 12626
mp 234 12627 1321
spec 225 5 1321
mp 2620 12628 12629
mp 12606 1321 12630
imp 12469 89
= 70 153
imp 12633 89
all 12634
imp 12635 89
imp 1065 12636
spec 254 1 1321
spec 253 5 12638
spec 12637 173 12639
imp 368 421
imp 234 12641
spec 12642 1 1321
mp 234 12643 1321
spec 256 17 5273
spec 214 173 4092
mp 4922 12646 1321
mp 12632 12647 1321
mp 292 12645 12648
mp 269 12644 12649
mp 273 12640 12650
mp 12611 1321 12651
intro 12652
= 64 12602
spec 12609 5 1321
= 2591 12607
subst 822 1 173 1321 2871
* 1 288
= 293 12658
spec 66 173 1321
spec 12659 5 12660
subst 12656 173 1 12657 12661
mp 12654 12655 12662
intro 12663
mp 12611 1321 12664
intro 12665
mp 12632 12653 12666
intro 12667
dne 12668
intro 12669
intro 12670
gen 12671
mp 12614 1321 12672
= 8 12602
imp 12674 89
all 12675
imp 12676 89
spec 1671 5079 1685
mp 126 12678 1321
spec 264 1 1321
spec 263 6 12680
mp 2620 12681 12629
mp 12677 12679 12682
mp 12618 12673 12683
intro 12684
mp 12621 12631 12685
intro 12686
mp 12624 12625 12687
intro 12688
intro 12689
mp 126 1321 1321
intro 12691
intro 12692
mp 278 1321 12693
intro 12694
dne 12695
mp 126 12690 12696
intro 12697
mp 276 1321 1321
intro 12699
intro 12700
mp 278 1321 12701
intro 12702
dne 12703
mp 276 12698 12704
intro 12705
mp 279 1321 1321
intro 12707
intro 12708
mp 281 1321 12709
intro 12710
dne 12711
mp 279 12706 12712
intro 12713
mp 281 1321 6248
intro 12715
dne 12716
mp 234 12714 12717
intro 12718
mp 282 12719 1321
mp 12601 1321 12720
intro 12721
gen 12722
mp 284 1321 12723
intro 12724
dne 12725
intro 12726
gen 12727
mp 12533 12586 12728
gen 12729
mp 287 12520 12730
intro 12731
+ 8342 1
= 12733 69
imp 12734 89
all 12735
imp 12736 89
= 25 8342
imp 12738 89
all 12739
imp 12740 89
= 118 9151
imp 12742 89
all 12743
imp 12744 89
+ 9151 1
= 12746 5
imp 12747 89
all 12748
imp 12749 89
imp 12750 126
imp 12745 12751
spec 7821 5019 7822
spec 12752 59 12753
= 5 5019
spec 7679 5019 7680
= 1 8342
refl 5019
law 12758
subst 12757 5019 5 3661 12759
mp 12755 12756 12760
mp 12741 12754 12761
= 12746 153
imp 12763 89
all 12764
imp 12765 89
imp 234 12766
imp 3843 12767
= 152 1096
imp 12769 89
all 12770
imp 12771 89
imp 113 12772
imp 3847 12773
all 12774
spec 3771 5 3772
spec 12775 51 12776
spec 12768 1 12777
mp 3746 12778 3783
mp 234 12779 1321
mp 12737 12762 12780
intro 12781
gen 12782
gen 12783
mp 265 12732 12784
intro 12785
+ 5342 1
= 12787 4388
imp 12788 89
all 12789
imp 12790 89
= 9031 18
imp 12792 89
all 12793
imp 12794 89
imp 12795 1669
all 12796
spec 171 5 1321
spec 12797 1 12798
spec 169 51 12799
= 174 4388
imp 12801 89
all 12802
imp 12803 89
= 12787 173
imp 12805 89
all 12806
imp 12807 89
+ 4733 1
= 12809 288
imp 12810 89
all 12811
imp 12812 89
= 12809 5
imp 12814 89
all 12815
imp 12816 89
imp 3121 12817
imp 12813 12818
+ 4737 1
= 12820 17
imp 12821 89
all 12822
imp 12823 89
= 12820 5
imp 12825 89
all 12826
imp 12827 89
imp 113 12828
imp 12824 12829
all 12830
spec 130 4388 1321
spec 12831 6 12832
spec 12819 4385 12833
= 4388 6
imp 5500 12817
spec 115 4388 1321
spec 12836 6 12837
subst 12469 6 4722 5515 12471
subst 5500 4722 6 12839 5347
mp 12835 12838 12840
mp 12808 12834 12841
= 7 4388
imp 12843 89
all 12844
imp 12845 89
spec 3564 4385 3569
mp 178 12847 1321
= 198 4385
spec 4380 4385 4381
subst 4389 4385 221 4387 4404
subst 4379 221 4385 12851 4414
mp 12849 12850 12852
mp 12846 12848 12853
mp 12804 12842 12854
mp 12791 12800 12855
intro 12856
gen 12857
gen 12858
mp 258 12786 12859
intro 12860
= 2219 353
imp 12862 89
all 12863
imp 12864 89
* 117 64
= 12866 69
spec 12863 64 1321
* 132 2233
= 12869 1
* 243 5
* 1096 17
= 12872 2591
refl 12871
law 12874
subst 12873 243 17 1321 12875
= 1 12872
spec 9645 1 9646
spec 9194 5 12878
subst 12877 12871 12866 12879 12875
subst 12870 12871 69 12876 12880
mp 12867 12868 12881
intro 12882
mp 12865 1321 12883
intro 12884
gen 12885
mp 246 1321 12886
intro 12887
dne 12888
intro 12889
gen 12890
gen 12891
gen 12892
mp 255 12861 12893
intro 12894
+ 850 1
= 12896 69
imp 12897 89
all 12898
imp 12899 89
= 12896 5
imp 12901 89
all 12902
imp 12903 89
imp 12904 234
imp 854 12905
spec 2625 850 2626
spec 12906 59 12907
= 51 850
imp 3619 234
spec 115 51 1321
spec 12910 850 12911
mp 12909 12912 5188
mp 854 12908 12913
= 12896 153
imp 12915 89
all 12916
imp 12917 89
imp 234 12918
imp 498 12919
= 7879 1096
imp 12921 89
all 12922
imp 12923 89
imp 113 12924
imp 364 12925
all 12926
spec 7894 5 7895
spec 12927 51 12928
spec 12920 1 12929
mp 230 12930 1321
mp 234 12931 1321
mp 12900 12914 12932
intro 12933
intro 12934
gen 12935
gen 12936
mp 242 12895 12937
intro 12938
gen 2633
mp 226 12939 12940
intro 12941
spec 3567 1 3568
spec 4372 5 12943
spec 6704 1 6705
mp 113 12945 1321
mp 192 12946 1321
mp 191 12944 12947
mp 209 12948 1321
mp 4285 4286 12949
intro 12950
dne 12951
intro 12952
intro 12953
gen 12954
gen 12955
mp 220 12942 12956
intro 12957
mp 197 12208 1321
spec 910 1 1321
+ 566 5
= 12961 1
= 1 138
refl 140
law 12964
subst 12963 140 17 1321 12965
subst 2033 17 140 12966 2124
= 12961 133
+ 51 6065
+ 117 198
+ 132 6
= 1 12971
= 12971 1
+ 117 221
+ 132 4722
= 12975 1
+ 51 118
+ 51 5861
= 12978 221
spec 4734 1 4735
refl 12977
law 12981
subst 12979 118 6065 12980 12982
+ 132 221
+ 51 133
= 12984 12985
spec 8733 51 8734
spec 12986 1 12987
subst 12976 12977 12969 12983 12988
= 12971 133
refl 12970
law 12991
subst 12990 198 221 4414 12992
subst 12973 12974 12969 12989 12993
subst 12972 12970 12969 12994 12992
+ 4698 1
+ 4700 5
= 12997 1
+ 4700 1
= 12999 12985
spec 5003 117 5004
spec 13000 1 13001
subst 12998 12977 12969 12983 13002
= 12961 13
refl 670
law 13005
subst 13004 288 4698 4756 13006
subst 12962 12996 12969 13003 13007
subst 12962 12969 12970 12995 13008
subst 12968 198 5 11538 13009
subst 12962 140 17 12967 13010
mp 3485 12960 13011
intro 13012
mp 912 1321 13013
intro 13014
gen 13015
mp 201 12959 13016
intro 13017
dne 13018
mp 3488 1321 13019
intro 13020
= 117 118
= 1 4740
refl 5501
law 13024
subst 13023 5501 17 11186 13025
subst 13022 0 1 12211 13026
subst 2058 25 5 1321 13027
mp 37 1321 13028
intro 13029
dne 13030
mp 3488 1321 13031
intro 13032
mp 197 13021 13033
intro 13034
dne 13035
mp 3488 1321 13036
intro 13037
gen 13038
mp 112 1321 13039
intro 13040
dne 13041
intro 13042
intro 13043
gen 13044
gen 13045
mp 216 12958 13046
intro 13047
= 8 173
imp 13049 89
all 13050
imp 13051 89
imp 777 13052
all 13053
imp 211 13054
all 13055
imp 102 89
imp 13057 12537
all 13058
ind 211
mp 102 1321 2632
intro 13061
dne 13062
intro 13063
gen 13064
mp 13059 13060 13065
= 25 288
imp 13067 89
all 13068
imp 13069 89
spec 179 17 3314
spec 3778 1 1321
imp 640 2928
spec 180 17 1321
spec 13073 1 13074
mp 126 13075 1321
subst 1581 198 5 11538 13076
mp 3488 1321 13077
intro 13078
mp 277 13072 13079
mp 269 13071 13080
subst 12590 198 5 11538 13081
mp 13070 1321 13082
intro 13083
gen 13084
mp 201 12959 13085
intro 13086
dne 13087
mp 13052 1321 13088
intro 13089
spec 102 6 1321
subst 4922 0 1 12211 13091
mp 13052 1321 13092
intro 13093
mp 197 13090 13094
intro 13095
dne 13096
intro 13097
gen 13098
intro 13099
gen 13100
mp 13056 13066 13101
mp 212 13048 13102
intro 13103
= 198 0
imp 13105 89
= 6 198
imp 13107 89
all 13108
imp 13109 89
imp 13106 13110
imp 203 13111
all 13112
= 0 0
imp 13114 89
= 0 198
imp 13116 89
all 13117
imp 13118 89
imp 13115 13119
ind 203
mp 13114 1321 2535
intro 13122
dne 13123
intro 13124
mp 13120 13121 13125
= 198 198
spec 13108 1 1321
refl 198
law 13129
mp 13127 13128 13130
intro 13131
intro 13132
intro 13133
gen 13134
mp 13113 13126 13135
mp 204 13104 13136
intro 13137
mp 191 12944 1321
spec 115 1 1321
spec 114 5 13140
subst 1018 5 1 1321 4079
mp 822 13141 13142
mp 209 13139 13143
mp 4285 4286 13144
intro 13145
intro 13146
gen 13147
gen 13148
mp 195 13138 13149
intro 13150
nz 1
law 13152
+ 5 198
= 13154 4392
+ 1 6
= 13156 2554
= 6 0
imp 13157 13158
+ 1 173
= 13160 13
= 173 5
imp 13161 13162
all 13163
spec 46 198 1321
spec 13164 0 13165
spec 13159 5 13166
+ 17 6
= 13168 1
= 1 5501
refl 4392
law 13171
subst 13170 4392 5 5505 13172
subst 10805 5 4392 13173 1321
+ 17 4722
= 13175 1
spec 5333 1 5339
subst 13176 5001 10802 10812 13177
= 13168 25
refl 13154
law 13180
subst 13179 198 221 4414 13181
subst 13169 9764 10802 13178 13182
subst 13169 10802 7 10820 13183
subst 13169 7 4392 13174 13184
mp 13155 13167 13185
mp 13105 13153 13186
mp 89 1321 13187
intro 13188
gen 13189
mp 184 1321 13190
intro 13191
dne 13192
intro 13193
gen 13194
mp 187 13151 13195
intro 13196
spec 2964 1 1321
+ 288 5
= 13199 198
= 1 140
refl 25
law 13202
subst 13201 25 5 1321 13203
subst 1018 5 25 13204 4079
= 13199 1
+ 51 42
s 25
s 140
= 1 13209
= 13209 1
+ 42 51
+ 5 117
+ 13213 51
= 13214 1
+ 1 5443
spec 9765 17 9767
+ 1 5342
+ 5 4733
= 13219 8
refl 13218
law 13221
subst 13220 5342 5443 11181 13222
+ 13213 1
= 13224 5335
spec 22 17 8289
spec 13225 51 13226
subst 13215 13218 13216 13223 13227
subst 13215 13216 13207 13217 13228
s 42
= 1 13214
+ 42 0
s 13232
+ 13213 0
s 13234
= 13235 198
add0 42
law 13237
refl 13233
law 13239
subst 13236 13232 42 13238 13240
addS 42 0
law 13242
subst 13215 13233 13230 13241 13243
refl 13212
law 13245
subst 13231 13212 13230 13244 13246
= 13209 198
spec 6066 1 6067
refl 13208
law 13250
subst 13248 25 42 13249 13251
subst 13211 13230 13212 13247 13252
subst 13211 13212 13207 13229 13253
subst 13210 13208 13207 13254 13251
+ 4698 5
= 13256 1
+ 51 140
= 13258 221
refl 5332
law 13260
subst 13259 25 42 13249 13261
= 12996 12977
spec 5003 17 5004
spec 13263 1 13264
subst 13257 5332 13207 13262 13265
= 13199 13
refl 174
law 13268
subst 13267 173 5443 11196 13269
subst 13206 5456 13207 13266 13270
subst 13206 13207 13208 13255 13271
subst 13200 25 5 13205 13272
mp 175 13198 13273
intro 13274
mp 2966 1321 13275
intro 13276
gen 13277
mp 112 1321 13278
intro 13279
dne 13280
intro 13281
gen 13282
gen 13283
mp 181 13197 13284
intro 13285
spec 135 1 1321
+ 118 5
= 13288 18
= 9031 118
= 5861 117
imp 13290 13291
= 5683 8
= 5682 5
imp 13293 13294
all 13295
spec 40 118 1321
spec 13296 17 13297
spec 13292 5 13298
+ 5861 17
= 13300 1
+ 1 13213
+ 138 5
= 1 13303
= 13303 1
+ 17 132
+ 13306 5
= 13307 1
+ 5 6065
spec 32 117 8592
+ 17 5861
= 13311 25
refl 5335
law 13313
subst 13312 118 6065 12980 13314
+ 13306 1
+ 17 133
= 13316 13317
spec 5355 117 5356
spec 13318 1 13319
subst 13308 5335 13309 13315 13320
subst 13308 13309 13302 13310 13321
= 13303 13
spec 4734 5 4735
refl 164
law 13325
subst 13323 140 13213 13324 13326
subst 13305 13224 13302 13322 13327
subst 13304 164 13302 13328 13326
+ 6065 5
+ 5 132
+ 13331 17
= 13332 1
+ 1 140
+ 5 138
= 13335 8
refl 13334
law 13337
subst 13336 140 13213 13324 13338
+ 13331 1
= 13340 8742
spec 22 117 8289
spec 13341 5 13342
subst 13333 13334 13302 13339 13343
= 13300 42
refl 13288
law 13346
subst 13345 118 6065 12980 13347
subst 13301 13330 13302 13344 13348
subst 13301 13302 164 13329 13349
subst 13301 164 18 1321 13350
mp 13289 13299 13351
mp 119 13287 13352
intro 13353
mp 137 1321 13354
intro 13355
gen 13356
mp 167 1321 13357
intro 13358
dne 13359
intro 13360
gen 13361
gen 13362
gen 13363
mp 172 13286 13364
intro 13365
= 2388 151
imp 13367 89
all 13368
imp 13369 89
= 4651 2387
imp 13371 89
all 13372
imp 13373 89
+ 4550 2219
+ 2387 13375
= 13376 151
spec 13372 13375 1321
+ 4555 64
+ 4502 13379
= 13380 2272
= 1 8134
refl 480
law 13383
subst 13382 480 132 1321 13384
subst 3087 132 480 13385 3089
* 8134 5
+ 4555 13387
+ 4502 13388
* 8134 1
= 13389 13390
= 1 5861
refl 118
law 13393
subst 13392 118 17 1321 13394
subst 2033 17 118 13395 2124
= 13389 1
+ 4550 9078
+ 3146 13398
+ 64 13399
* 480 118
* 8134 5861
= 1 13402
= 13402 1
+ 5 369
* 13405 6065
+ 17 517
* 13407 13331
= 13408 1
+ 64 4550
+ 3146 9078
+ 13410 13411
+ 2233 4555
* 132 517
+ 8193 13414
+ 13413 13415
= 13416 1
+ 4550 13411
+ 64 13418
+ 4555 13415
+ 2233 13420
= 13421 8982
+ 4555 8220
+ 8193 4556
= 13423 13424
spec 11239 3146 11240
spec 13425 9078 13426
refl 13419
law 13428
subst 13422 13418 13399 13427 13429
+ 13413 1
+ 2233 4556
= 13431 13432
spec 9098 4550 9099
spec 13433 13411 13434
subst 13417 13419 13400 13430 13435
* 5 6065
* 369 6065
+ 13437 13438
* 17 13331
* 517 13331
+ 13440 13441
= 13442 1
+ 13410 13438
+ 13413 13441
= 13445 13431
= 13441 1
+ 5581 2387
+ 2440 4502
= 13449 1
+ 3146 2387
+ 8193 4502
= 13452 8220
spec 8807 117 8808
refl 13451
law 13455
subst 13453 2387 9078 13454 13456
+ 1 4502
= 13449 13458
refl 13448
law 13460
subst 13459 5581 3146 8809 13461
subst 13450 13451 13411 13457 13462
* 517 8
+ 2440 8806
= 13464 13465
* 524 8
+ 2747 11357
= 13467 13468
all 13469
spec 74 369 1321
spec 13470 1 13471
spec 13466 117 13472
subst 13447 13448 13411 13463 13473
refl 13444
law 13475
subst 13446 13438 13411 13474 13476
+ 1 13441
= 13442 13478
= 13440 1
+ 59 4550
+ 69 4555
= 13482 4557
refl 13481
law 13484
subst 13483 59 64 3635 13485
spec 8356 1 8357
spec 72 117 13487
subst 13480 13481 13410 13486 13488
refl 13439
law 13490
subst 13479 13437 13410 13489 13491
subst 13443 13444 13412 13477 13492
* 13407 1
+ 70 8806
= 13494 13495
* 140 1
+ 243 59
= 13497 13498
all 13499
spec 80 5 1321
spec 13500 369 13501
spec 13496 6065 13502
subst 13409 13439 13412 13493 13503
subst 13409 13412 13400 13436 13504
* 13405 118
* 13407 5861
= 13507 13494
refl 13506
law 13509
subst 13508 118 6065 12980 13510
* 1 5861
= 13402 13512
spec 8443 5 8444
refl 13401
law 13515
subst 13513 480 13405 13514 13516
subst 13404 13506 13406 13511 13517
subst 13404 13406 13400 13505 13518
subst 13403 13401 13400 13519 13516
+ 3146 4550
+ 64 13521
+ 9078 13522
+ 8193 4555
+ 2233 13524
+ 13414 13525
= 13526 1
+ 9078 13521
+ 64 13528
+ 13414 13524
+ 2233 13530
= 13531 8982
= 13530 1
+ 9078 4550
+ 3146 13534
+ 13414 4555
+ 8193 13536
= 13537 8220
+ 13414 1
+ 1 13414
= 13539 13540
spec 15 9078 1321
spec 13541 4550 13542
refl 13535
law 13544
subst 13538 13534 13398 13543 13545
+ 13414 8220
+ 8193 13539
= 13547 13548
* 369 524
+ 13550 8
+ 13550 1
+ 5 13552
= 13551 13553
all 13554
spec 34 9078 1321
spec 13555 3146 13556
spec 13549 4550 13557
subst 13533 13535 13399 13546 13558
refl 13529
law 13560
subst 13532 13528 13399 13559 13561
+ 13414 8982
+ 2233 13539
= 13563 13564
spec 13555 64 13556
spec 13565 13521 13566
subst 13527 13529 13400 13562 13567
* 480 1
+ 4550 13569
+ 9078 13570
+ 13414 13388
= 13572 13539
= 13388 1
+ 64 3146
+ 4550 13575
+ 2233 8193
+ 4555 13577
= 13578 1
+ 4550 3146
+ 64 13580
+ 4555 8193
+ 2233 13582
= 13583 8982
spec 4558 3146 4559
refl 13581
law 13586
subst 13584 13580 13521 13585 13587
+ 4555 8982
= 13589 13432
spec 11239 64 11240
spec 13590 3146 13591
subst 13579 13581 13522 13588 13592
= 13388 4556
= 13387 1
* 13405 1
* 13407 5
= 13597 1
+ 59 5581
+ 69 2440
= 13600 1
+ 64 5581
+ 2233 2440
= 13603 8982
refl 13602
law 13605
subst 13604 5581 3146 8809 13606
= 13600 8813
refl 13599
law 13609
subst 13608 59 64 3635 13610
subst 13601 13602 13575 13607 13611
spec 13496 1 13502
subst 13598 13599 13575 13612 13613
= 13387 64
refl 13569
law 13616
subst 13615 480 13405 13514 13617
subst 13595 13596 13575 13614 13618
refl 13570
law 13620
subst 13594 13569 13575 13619 13621
subst 13574 13576 13522 13593 13622
refl 13571
law 13624
subst 13573 13570 13522 13623 13625
+ 1 13388
= 13389 13627
+ 2387 13570
refl 13629
law 13630
subst 13628 2387 9078 13454 13631
subst 13397 13571 13523 13626 13632
subst 13397 13523 13400 13568 13633
subst 13397 13400 13401 13520 13634
subst 13391 118 17 13396 13635
subst 13381 480 132 13386 13636
mp 13377 13378 13637
intro 13638
mp 13374 1321 13639
intro 13640
gen 13641
mp 121 1321 13642
intro 13643
dne 13644
mp 13370 1321 13645
intro 13646
gen 13647
mp 136 1321 13648
intro 13649
dne 13650
intro 13651
intro 13652
gen 13653
gen 13654
gen 13655
gen 13656
mp 163 13366 13657
intro 13658
+ 369 117
+ 13660 1
= 13661 138
imp 13662 89
all 13663
imp 13664 89
+ 517 132
+ 13666 1
= 13667 13660
imp 13668 89
all 13669
imp 13670 89
+ 13660 8
= 13672 138
spec 13669 8 1321
+ 13666 18
= 13675 6065
+ 8134 1
= 13675 13677
= 13675 1
+ 117 369
+ 5 13680
+ 1 13681
+ 480 118
+ 8134 5861
= 1 13684
= 13684 1
+ 13405 6065
+ 13407 13331
= 13688 1
+ 1 13680
+ 5 13690
spec 32 13680 8592
+ 369 6065
+ 5 13693
+ 517 13331
+ 17 13695
= 13696 25
= 13695 1
+ 1 13660
+ 5 13666
= 13700 8
spec 8443 117 8444
refl 13699
law 13703
subst 13701 13660 13680 13702 13704
+ 517 8
+ 5 2949
= 13706 13707
+ 524 8
+ 5 5783
= 13709 13710
all 13711
spec 34 369 1321
spec 13712 1 13713
spec 13708 117 13714
subst 13698 13699 13690 13705 13715
refl 13694
law 13717
subst 13697 13693 13690 13716 13718
+ 13407 1
+ 17 2949
= 13720 13721
spec 5355 369 5356
spec 13722 6065 13723
subst 13689 13694 13691 13719 13724
subst 13689 13691 13682 13692 13725
+ 13405 118
+ 13407 5861
= 13728 13720
refl 13727
law 13730
subst 13729 118 6065 12980 13731
+ 1 5861
= 13684 13733
refl 13683
law 13735
subst 13734 480 13405 13514 13736
subst 13686 13727 13687 13732 13737
subst 13686 13687 13682 13726 13738
subst 13685 13683 13682 13739 13736
+ 13680 13
+ 132 517
+ 13742 8298
= 13743 1
+ 1 13405
+ 117 13745
+ 5 13407
+ 132 13747
= 13748 1
+ 117 13405
+ 1 13750
+ 132 13407
+ 5 13752
= 13753 8
+ 132 25
= 13755 13317
spec 8733 5 8734
spec 13756 369 13757
refl 13751
law 13759
subst 13754 13750 13681 13758 13760
spec 8743 13405 8744
subst 13749 13751 13682 13761 13762
+ 369 13
+ 117 13764
+ 517 8298
+ 132 13766
= 13767 133
= 13766 1
+ 1 480
+ 5 8134
= 13771 8
refl 13770
law 13773
subst 13772 480 13405 13514 13774
spec 13708 5 13714
subst 13769 13770 13745 13775 13776
refl 13765
law 13778
subst 13768 13764 13745 13777 13779
+ 13742 1
+ 132 2949
= 13781 13782
+ 480 1
= 13784 8730
all 13785
spec 23 117 1321
spec 13786 369 13787
spec 13783 13 13788
subst 13744 13765 13746 13780 13789
subst 13744 13746 13682 13763 13790
+ 13680 8
+ 13742 18
= 13793 13781
refl 13792
law 13795
subst 13794 8 13 8538 13796
+ 1 18
= 13675 13798
refl 13672
law 13800
subst 13799 13660 13680 13702 13801
subst 13679 13792 13741 13797 13802
subst 13679 13741 13682 13791 13803
subst 13679 13682 13683 13740 13804
subst 13678 118 17 13396 13805
subst 13676 480 132 13386 13806
mp 13673 13674 13807
intro 13808
mp 13671 1321 13809
intro 13810
gen 13811
mp 121 1321 13812
intro 13813
dne 13814
mp 13665 1321 13815
intro 13816
gen 13817
mp 136 1321 13818
intro 13819
dne 13820
intro 13821
intro 13822
gen 13823
gen 13824
gen 13825
gen 13826
mp 150 13659 13827
intro 13828
= 8741 17
spec 2946 8 1321
+ 369 18
= 13832 1
= 13832 13
= 1 5682
subst 13835 5861 117 1321 5868
subst 2577 117 5861 13836 2579
+ 1 13331
+ 5682 5
= 1 13839
= 13839 1
+ 6062 5
= 13842 1
+ 5 3074
spec 32 132 8592
+ 17 480
= 13846 25
spec 8505 1 8506
refl 8742
law 13849
subst 13847 133 3074 13848 13850
+ 6062 1
+ 17 1672
= 13852 13853
spec 5355 132 5356
spec 13854 1 13855
subst 13843 8742 13844 13851 13856
subst 13843 13844 13838 13845 13857
= 13839 13
spec 8505 5 8506
refl 9031
law 13861
subst 13859 5861 13331 13860 13862
subst 13841 13340 13838 13858 13863
subst 13840 9031 13838 13864 13862
+ 132 13
+ 369 8298
= 13867 1
+ 5 5682
= 13869 8
refl 13733
law 13871
subst 13870 5861 13331 13860 13872
all 13708
spec 34 132 1321
spec 13874 1 13875
spec 8732 5 13876
subst 13868 13733 13838 13873 13877
= 13832 1672
refl 8741
law 13880
subst 13879 8 13 8538 13881
subst 13833 13866 13838 13878 13882
subst 13833 13838 9031 13865 13883
subst 13834 5861 117 13837 13884
subst 13833 118 17 13396 13885
mp 13830 13831 13886
intro 13887
mp 2948 1321 13888
intro 13889
gen 13890
mp 121 1321 13891
intro 13892
dne 13893
mp 1669 1321 13894
intro 13895
gen 13896
mp 121 1321 13897
intro 13898
dne 13899
intro 13900
intro 13901
gen 13902
gen 13903
gen 13904
mp 131 13829 13905
intro 13906
= 4392 1
spec 111 0 1321
= 5501 1
subst 13910 5 1 1321 5505
mp 13908 13909 13911
intro 13912
intro 13913
gen 13914
gen 13915
mp 116 13907 13916
intro 13917
= 4385 198
spec 105 51 1321
= 1 6
subst 13921 198 221 4414 13130
subst 4390 221 198 13922 4387
mp 13919 13920 13923
intro 13924
gen 13925
mp 108 13918 13926
intro 13927
spec 100 1 1321
spec 3 1 1321
mp 3 13929 13930
intro 13931
gen 13932
mp 103 13928 13933
intro 13934
= 2554 1
spec 95 0 1321
mp 13936 13937 4396
intro 13938
gen 13939
mp 98 13935 13940
intro 13941
spec 90 51 1321
mp 53 13943 5023
intro 13944
gen 13945
mp 93 13942 13946
intro 13947
* 69 198
* 5 198
* 17 13950
= 13949 13951
imp 84 13952
all 13953
* 59 0
* 1 0
* 5 13956
= 13955 13957
ind 84
* 69 0
= 13960 1
* 5 0
= 4185 70
= 1 13962
mul0 1
law 13965
refl 13956
law 13967
subst 13964 13956 0 13966 13968
refl 13962
law 13970
subst 13963 0 13956 13969 13971
= 1 4185
mul0 5
law 13974
subst 13973 13962 0 13975 13971
subst 2526 13962 13957 13972 13976
mul0 59
law 13978
subst 13961 0 13957 13977 13979
mp 13958 13959 13980
* 353 6
= 13982 1
+ 82 69
* 353 5
+ 13985 353
= 13986 1
+ 83 69
+ 11463 353
= 13989 1
+ 59 5
* 17 13991
+ 69 17
* 117 13993
= 13994 243
* 17 6
= 1 13996
mulS 5 1
law 13998
refl 13950
law 14000
subst 13997 13950 13991 13999 14001
refl 13992
law 14003
subst 13995 13991 13950 14002 14004
= 1 13994
* 117 1152
+ 11463 243
= 14007 14008
spec 9164 59 9165
spec 14009 5 14010
subst 14006 13992 13988 14011 14004
subst 13990 13992 13951 14005 14012
= 13986 10611
refl 13984
law 14015
subst 14014 82 83 1321 14016
subst 13987 13988 13951 14013 14017
mulS 69 1
law 14019
subst 13983 13984 13951 14018 14020
intro 14021
gen 14022
mp 13954 13981 14023
gen 14024
gen 14025
mp 87 13948 14026
intro 14027
+ 117 17
* 14029 5
= 14030 1
* 1 18
* 5 14029
= 14033 1
+ 2591 64
+ 4550 2233
= 14036 1
+ 70 64
+ 153 2233
= 14039 1134
spec 66 1 1321
spec 65 5 14041
refl 14038
law 14043
subst 14040 64 59 14042 14044
+ 1 2233
= 14036 14046
spec 65 17 14041
refl 14035
law 14049
subst 14047 2591 70 14048 14050
subst 14037 14038 77 14045 14051
* 5 118
+ 4550 59
= 14053 14054
spec 73 17 5030
spec 14055 5 14056
subst 14034 14035 77 14052 14057
* 14029 1
* 1 14029
= 14059 14060
spec 66 18 1321
spec 14061 1 14062
subst 14031 14032 77 14058 14063
gen 14064
gen 14065
gen 14066
mp 81 14028 14067
intro 14068
* 17 13154
* 17 198
+ 69 14071
= 14070 14072
imp 72 14073
all 14074
* 5 2554
+ 59 13962
= 14076 14077
ind 72
* 17 4392
= 14080 1
= 69 1
+ 59 0
+ 69 0
= 14084 1152
refl 14083
law 14086
subst 14085 0 13962 13976 14087
= 1 14084
add0 59
law 14090
subst 14089 14083 59 14091 14087
subst 14082 14083 14077 14088 14092
= 14080 70
refl 14076
law 14095
subst 14094 2554 1 4396 14096
subst 14081 59 14077 14093 14097
mp 14078 14079 14098
* 117 13168
= 14100 1
* 17 9
s 18
* 117 14103
= 14104 1
+ 68 17
* 117 18
+ 14107 117
= 14108 1
+ 71 17
+ 353 153
+ 14111 117
= 14112 1
+ 70 17
+ 69 14114
+ 153 117
+ 353 14116
= 14117 1121
* 117 6
= 1 14119
mulS 17 1
law 14121
refl 14071
law 14123
subst 14120 14071 14114 14122 14124
refl 14115
law 14126
subst 14118 14114 14071 14125 14127
+ 14111 1
+ 353 1134
= 14129 14130
+ 2696 1
+ 1086 8
= 14132 14133
all 14134
spec 23 69 1321
spec 14135 70 14136
spec 14131 17 14137
subst 14113 14115 14072 14128 14138
= 14108 6065
refl 14106
law 14141
subst 14140 68 71 1321 14142
subst 14109 14110 14072 14139 14143
mulS 17 8
law 14145
subst 14105 14106 14072 14144 14146
= 14100 243
addS 5 1
law 14149
refl 14070
law 14151
subst 14148 13154 9 14150 14152
subst 14101 14102 14072 14147 14153
intro 14154
gen 14155
mp 14075 14099 14156
gen 14157
gen 14158
mp 75 14069 14159
intro 14160
= 13950 12231
imp 65 14162
all 14163
= 13956 48
ind 65
= 13962 1
subst 14167 0 48 2587 13966
mp 14165 14166 14168
= 13996 1
= 13993 1
+ 64 5
* 6 17
= 1 14173
spec 62 1 1321
spec 61 5 14175
refl 12231
law 14177
subst 14174 12231 14172 14176 14178
= 13993 42
refl 13991
law 14181
subst 14180 59 64 1321 14182
subst 14171 14172 12231 14179 14183
subst 14170 13991 12231 14184 13999
intro 14185
gen 14186
mp 14164 14169 14187
gen 14188
mp 67 14161 14189
intro 14190
* 6 198
+ 13950 198
= 14192 14193
imp 61 14194
all 14195
+ 13956 0
= 12354 14197
ind 61
= 12358 1
+ 13962 0
= 1 14201
add0 13956
law 14203
refl 14197
law 14205
subst 14202 14197 13956 14204 14206
subst 2526 13956 14197 14207 13969
subst 14200 0 14197 14208 12362
mp 14198 14199 14209
* 173 6
= 14211 1
+ 2979 173
= 14213 1
+ 60 6
+ 69 5
+ 14216 173
= 14217 1
+ 60 5
s 14219
+ 14216 17
s 14221
= 14222 1
+ 13991 1
s 14224
+ 13993 5
s 14226
= 14227 1
+ 13991 198
+ 13993 6
= 14230 13156
refl 14229
law 14232
subst 14231 13991 13950 14002 14233
= 1 14230
addS 13991 1
law 14236
subst 14235 14229 14225 14237 14233
subst 14228 14229 14193 14234 14238
= 14222 198
+ 14216 1
+ 1152 5
= 14241 14242
+ 450 1
+ 1121 5
= 14244 14245
all 14246
spec 29 59 1321
spec 14247 1 14248
spec 14243 5 14249
refl 14220
law 14251
subst 14240 14219 14224 14250 14252
subst 14223 14225 14193 14239 14253
addS 60 5
law 14255
subst 14218 14220 14193 14254 14256
= 14213 13160
subst 14258 58 60 1321 12478
subst 14214 14215 14193 14257 14259
mulS 6 1
law 14261
subst 14212 12476 14193 14260 14262
intro 14263
gen 14264
mp 14196 14210 14265
gen 14266
mp 63 14191 14267
intro 14268
* 51 198
= 14270 198
imp 56 14271
all 14272
* 51 0
= 14274 0
ind 56
mul0 51
law 14277
mp 14275 14276 14278
* 51 6
= 14280 1
+ 55 51
+ 4347 51
= 14283 1
+ 55 0
s 14285
+ 4347 0
s 14287
= 14288 1
subst 4406 55 1 1321 4409
= 14288 198
add0 55
law 14292
refl 14286
law 14294
subst 14291 14285 55 14293 14295
subst 14289 4374 198 14290 14296
addS 55 0
law 14298
subst 14284 14286 198 14297 14299
mulS 51 1
law 14301
subst 14281 14282 198 14300 14302
intro 14303
gen 14304
mp 14273 14279 14305
mp 57 14269 14306
intro 14307
= 5019 1
+ 13956 1
+ 13962 5
= 14311 1
= 14311 13
refl 14310
law 14314
subst 14313 13956 0 13966 14315
subst 14312 2 1 13930 14316
mulS 1 0
law 14318
subst 14309 14310 1 14317 14319
gen 14320
mp 54 14308 14321
intro 14322
* 0 198
= 14324 0
imp 49 14325
all 14326
= 844 0
ind 49
mp 14328 14329 5173
* 0 6
= 14331 1
+ 48 0
+ 2572 0
= 14334 1
add0 48
law 14336
subst 14335 48 0 1321 14337
mulS 0 1
law 14339
subst 14332 14333 0 14338 14340
intro 14341
gen 14342
mp 14327 14330 14343
mp 50 14323 14344
intro 14345
= 118 25
imp 14347 2694
= 133 8
= 132 5
imp 14349 14350
all 14351
spec 40 17 1321
spec 14352 5 14353
spec 14348 1 14354
= 140 1
= 13213 1
spec 14 5 4386
subst 14357 13 8 14358 1321
subst 14356 42 8 14359 13249
mp 36 14355 14360
intro 14361
gen 14362
gen 14363
gen 14364
mp 47 14346 14365
intro 14366
+ 17 198
= 14368 13154
imp 14369 37
imp 38 14370
all 14371
= 4392 2554
imp 14373 109
ind 38
subst 13910 2554 1 4396 1321
subst 1103 4392 1 14376 13173
intro 14377
mp 14374 14375 14378
= 13208 9
inj 25 8
law 14381
+ 117 6
= 14383 1
subst 14384 13154 9 14150 1321
= 1 14383
addS 17 1
law 14387
refl 14368
law 14389
subst 14386 14368 13208 14388 14390
subst 13211 14368 9 14385 14391
mp 14380 14382 14392
mp 36 1321 14393
intro 14394
intro 14395
gen 14396
mp 14372 14379 14397
gen 14398
gen 14399
mp 41 14367 14400
intro 14401
+ 117 18
= 14403 1
+ 14029 5
= 14405 1
+ 8298 1
+ 17 117
+ 14408 1
= 14409 9009
spec 5355 17 5356
spec 14410 1 14411
= 14405 13
spec 6066 5 6067
refl 19
law 14415
subst 14413 18 8298 14414 14416
subst 14406 14407 31 14412 14417
= 1 14405
+ 14029 1
= 14420 9008
spec 9033 5 9034
spec 14421 1 14422
subst 14419 19 20 14423 14416
subst 14404 19 31 14418 14424
gen 14425
gen 14426
gen 14427
mp 35 14402 14428
intro 14429
+ 17 13
+ 140 17
= 1 14432
spec 9033 1 9034
spec 5354 5 14434
refl 26
law 14436
subst 14433 26 14431 14435 14437
= 14403 118
refl 20
law 14440
subst 14439 8 13 8538 14441
subst 14404 14431 26 14438 14442
subst 14406 20 26 14443 14423
gen 14444
gen 14445
gen 14446
mp 30 14430 14447
intro 14448
+ 18 198
+ 17 13154
= 14450 14451
imp 21 14452
all 14453
+ 8 0
+ 5 2554
= 14455 14456
ind 21
+ 18 0
= 14459 1
= 18 25
= 1 4392
refl 2554
law 14463
subst 14462 2554 1 4396 14464
refl 8
law 14466
subst 14461 1 2554 14465 14467
add0 8
law 14469
subst 14460 8 14456 14468 14470
mp 14457 14458 14471
+ 14029 6
= 14473 1
s 19
s 14405
= 14476 1
s 20
s 14403
= 14479 1
+ 17 9
+ 117 14103
= 14482 118
= 1 13168
subst 14484 13154 9 14150 13181
refl 14481
law 14486
subst 14483 9 13154 14485 14487
= 1 14482
addS 17 8
law 14490
subst 14489 14481 14478 14491 14487
subst 14480 14481 14451 14488 14492
= 14476 198
refl 14475
law 14495
subst 14494 19 20 1321 14496
subst 14477 14478 14451 14493 14497
addS 18 1
law 14499
subst 14474 14475 14451 14498 14500
intro 14501
gen 14502
mp 14454 14472 14503
gen 14504
gen 14505
mp 24 14449 14506
intro 14507
= 13154 10797
imp 14 14509
all 14510
= 2554 2
ind 14
+ 0 5
= 1 14514
refl 2
law 14516
subst 14515 2 1 13930 14517
subst 13908 1 2 14518 4396
mp 14512 14513 14519
= 14103 1
s 13
= 1 10800
spec 11 1 1321
spec 10 5 14524
subst 14523 10797 14522 14525 10825
= 14103 198
refl 9
law 14528
subst 14527 8 13 1321 14529
subst 14521 14522 10797 14526 14530
subst 13169 9 10797 14531 14150
intro 14532
gen 14533
mp 14511 14520 14534
gen 14535
mp 16 14508 14536
intro 14537
+ 6 198
s 13154
= 14539 14540
imp 10 14541
all 14542
+ 198 0
= 14544 4391
ind 10
+ 6 0
= 14547 1
subst 13107 1 2554 14465 13130
add0 198
law 14550
subst 14548 198 4391 14549 14551
mp 14545 14546 14552
+ 173 6
= 14554 1
s 7
s 10803
= 14557 1
s 9
s 14103
= 14560 198
refl 14559
law 14562
subst 14561 9 13154 14485 14563
= 14557 198
refl 14556
law 14566
subst 14565 7 9 1321 14567
subst 14558 14559 14540 14564 14568
addS 6 1
law 14570
subst 14555 14556 14540 14569 14571
intro 14572
gen 14573
mp 14543 14553 14574
gen 14575
mp 12 14538 14576
intro 14577
+ 0 198
= 14579 198
imp 3 14580
all 14581
= 5168 0
ind 3
mp 14583 14584 5170
+ 0 6
= 14586 1
s 2
s 14514
= 14589 198
refl 14588
law 14591
subst 14590 2 1 1321 14592
addS 0 1
law 14594
subst 14587 14588 198 14593 14595
intro 14596
gen 14597
mp 14582 14585 14598
mp 4 14578 14599"
open SortedKernel.ReplayBlock
theorem goalOk : allowed SortedKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take SortedKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take SortedKernel.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take SortedKernel.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take SortedKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take SortedKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take SortedKernel.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take SortedKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take SortedKernel.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take SortedKernel.Theory.pa part7.rest 13
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take SortedKernel.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take SortedKernel.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take SortedKernel.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done SortedKernel.Theory.pa target part11.rest := by decide +kernel
theorem verified : SortedKernel.accept SortedKernel.Theory.pa target certificate := 
  finish SortedKernel.Theory.pa target certificate goalOk
    (link SortedKernel.Theory.pa target (start certificate) 24 result0
    (link SortedKernel.Theory.pa target part0.rest 14 result1
    (link SortedKernel.Theory.pa target part1.rest 5 result2
    (link SortedKernel.Theory.pa target part2.rest 2 result3
    (link SortedKernel.Theory.pa target part3.rest 2 result4
    (link SortedKernel.Theory.pa target part4.rest 1 result5
    (link SortedKernel.Theory.pa target part5.rest 5 result6
    (link SortedKernel.Theory.pa target part6.rest 9 result7
    (link SortedKernel.Theory.pa target part7.rest 13 result8
    (link SortedKernel.Theory.pa target part8.rest 8 result9
    (link SortedKernel.Theory.pa target part9.rest 7 result10
    (link SortedKernel.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  SortedKernel.export_negative verified SortedKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))))))))) :=
  SortedKernel.export_correct verified SortedKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end SortedReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace SortedReplay
open SortedKernel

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

end SortedReplay
