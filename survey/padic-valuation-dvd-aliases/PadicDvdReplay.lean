-- Self-contained PadicDvdKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PadicDvdKernel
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

end PadicDvdKernel



namespace PadicDvdKernel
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

end PadicDvdKernel



namespace PadicDvdKernel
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

end PadicDvdKernel



namespace PadicDvdKernel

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

end PadicDvdKernel



namespace PadicDvdKernel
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

end PadicDvdKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PadicDvdKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PadicDvdKernel.Term.var
  | "z" => some ``PadicDvdKernel.Term.zero
  | "s" => some ``PadicDvdKernel.Term.succ
  | "+" => some ``PadicDvdKernel.Term.add
  | "*" => some ``PadicDvdKernel.Term.mul
  | "bot" => some ``PadicDvdKernel.Form.bot
  | "=" => some ``PadicDvdKernel.Form.eq
  | "in" => some ``PadicDvdKernel.Form.mem
  | "imp" => some ``PadicDvdKernel.Form.imp
  | "all" => some ``PadicDvdKernel.Form.allN
  | "allS" => some ``PadicDvdKernel.Form.allS
  | "refl" => some ``PadicDvdKernel.Law.refl
  | "inj" => some ``PadicDvdKernel.Law.injective
  | "nz" => some ``PadicDvdKernel.Law.nonzero
  | "add0" => some ``PadicDvdKernel.Law.addZero
  | "addS" => some ``PadicDvdKernel.Law.addSucc
  | "mul0" => some ``PadicDvdKernel.Law.mulZero
  | "mulS" => some ``PadicDvdKernel.Law.mulSucc
  | "?" => some ``PadicDvdKernel.Proof.hole
  | "hyp" => some ``PadicDvdKernel.Proof.hyp
  | "law" => some ``PadicDvdKernel.Proof.law
  | "intro" => some ``PadicDvdKernel.Proof.intro
  | "mp" => some ``PadicDvdKernel.Proof.app
  | "dne" => some ``PadicDvdKernel.Proof.dne
  | "gen" => some ``PadicDvdKernel.Proof.genN
  | "genS" => some ``PadicDvdKernel.Proof.genS
  | "spec" => some ``PadicDvdKernel.Proof.specN
  | "specS" => some ``PadicDvdKernel.Proof.specS
  | "subst" => some ``PadicDvdKernel.Proof.subst
  | "ind" => some ``PadicDvdKernel.Proof.ind
  | "comp" => some ``PadicDvdKernel.Proof.comp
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

end PadicDvdKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace PadicDvdKernel.ReplayBlock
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

end PadicDvdKernel.ReplayBlock


namespace PadicDvdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PadicDvdKernel.Form :=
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
= 11 0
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
v n6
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
s 13
* 95 11
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 5
= 35 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 92 111
imp 112 7
imp 113 7
imp 44 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
= 12 5
imp 123 7
all 124
imp 125 7
imp 122 126
all 127
v n5
+ 129 3
= 130 1
imp 131 7
all 132
imp 133 7
imp 134 27
= 5 0
imp 136 27
v n7
= 46 138
imp 139 7
all 140
imp 141 7
v n10
* 11 143
s 144
+ 145 3
= 146 75
imp 147 7
all 148
imp 149 7
+ 80 144
= 13 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
imp 68 158
imp 142 159
all 160
all 161
s 129
* 163 11
s 164
= 94 165
imp 166 7
all 167
imp 168 7
* 3 165
+ 170 5
= 35 171
imp 172 7
all 173
imp 174 7
imp 175 7
imp 169 176
imp 177 7
imp 178 7
imp 162 179
imp 180 7
imp 181 7
imp 44 182
imp 183 7
imp 184 7
all 185
imp 186 7
imp 187 7
all 188
imp 189 7
* 3 11
= 191 13
imp 192 7
imp 190 193
imp 194 7
imp 195 7
all 196
imp 197 7
= 4 129
imp 199 7
all 200
imp 201 7
imp 136 7
* 129 3
= 204 11
imp 205 7
all 206
imp 207 7
imp 208 7
imp 203 209
imp 202 210
imp 211 7
imp 198 212
imp 213 7
imp 214 7
imp 137 215
imp 216 7
imp 217 7
imp 135 218
imp 219 7
imp 220 7
all 221
imp 222 7
+ 35 3
= 224 11
imp 225 7
all 226
imp 227 7
imp 223 228
all 229
imp 128 230
imp 230 128
imp 232 7
imp 231 233
imp 234 7
imp 28 235
imp 26 236
all 237
all 238
all 239"
noncomputable def certificate : PadicDvdKernel.Proof :=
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
imp 1400 89
imp 1209 356
all 1505
+ 584 1
= 1507 51
imp 1508 89
all 1509
imp 1510 89
imp 1511 1400
v n11
* 5 1513
s 1514
+ 1515 1
= 1516 273
imp 1517 89
all 1518
imp 1519 89
+ 278 1514
= 127 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 266 1528
imp 996 1529
all 1530
all 1531
imp 1532 1031
imp 1533 89
imp 1534 89
imp 247 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 1403
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 232 584
imp 1549 89
all 1550
imp 1551 89
* 584 1
= 1553 5
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1219 1558
imp 1552 1559
imp 1560 89
imp 1548 1561
imp 1562 89
imp 1563 89
imp 1402 1564
imp 1565 89
imp 1566 89
imp 1512 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 121
all 1573
imp 1506 1574
imp 1574 1506
imp 1576 89
imp 1575 1577
imp 1578 89
imp 192 1579
imp 1412 1580
imp 1264 356
all 1582
+ 591 1
= 1584 51
imp 1585 89
all 1586
imp 1587 89
imp 1588 1400
v n12
* 5 1590
s 1591
+ 1592 1
= 1593 273
imp 1594 89
all 1595
imp 1596 89
+ 278 1591
= 127 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
imp 266 1605
imp 996 1606
all 1607
all 1608
imp 1609 1031
imp 1610 89
imp 1611 89
imp 247 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 1403
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
= 232 591
imp 1626 89
all 1627
imp 1628 89
* 591 1
= 1630 5
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1219 1635
imp 1629 1636
imp 1637 89
imp 1625 1638
imp 1639 89
imp 1640 89
imp 1402 1641
imp 1642 89
imp 1643 89
imp 1589 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 121
all 1650
imp 1583 1651
imp 1651 1583
imp 1653 89
imp 1652 1654
imp 1655 89
imp 192 1656
imp 1233 1657
all 1658
hyp
spec 1502 17 1660
spec 1659 1 1661
spec 1581 5 1662
imp 965 89
= 1 112
imp 1664 1665
imp 569 1666
all 1667
imp 1668 89
imp 1469 1669
mp 1469 1660 1660
intro 1671
intro 1672
mp 1670 1660 1673
intro 1674
dne 1675
mp 1469 1663 1676
mp 1504 1677 1660
intro 1678
intro 1679
gen 1680
gen 1681
gen 1682
intro 1683
imp 1165 1529
all 1685
all 1686
imp 1687 1352
imp 1688 89
imp 1689 89
imp 247 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 64 127
imp 1698 1699
all 1700
= 169 1234
imp 1702 89
all 1703
imp 1704 89
imp 1705 1529
all 1706
all 1707
s 762
* 1709 5
s 1710
= 737 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 112
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1708 1725
imp 1726 89
imp 1727 89
imp 247 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 440
all 1737
= 1329 112
imp 1739 89
all 1740
imp 1741 89
imp 1738 1742
imp 1742 1738
imp 1744 89
imp 1743 1745
imp 1746 89
imp 1558 1747
imp 1701 1748
imp 1372 1749
imp 1552 1750
= 127 0
imp 1752 89
= 64 267
imp 1620 1754
all 1755
= 169 1513
imp 1757 89
all 1758
imp 1759 89
imp 1760 1606
all 1761
all 1762
s 795
* 1764 5
s 1765
= 737 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 112
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1763 1780
imp 1781 89
imp 1782 89
imp 247 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 59 584
imp 1792 89
all 1793
imp 1794 89
imp 1791 1795
all 1796
= 1507 17
imp 1798 89
all 1799
imp 1800 89
imp 1797 1801
imp 1801 1797
imp 1803 89
imp 1802 1804
imp 1805 89
imp 1635 1806
imp 1756 1807
imp 1753 1808
imp 1629 1809
all 1810
= 232 762
imp 1812 89
all 1813
imp 1814 89
v n13
* 5 1816
s 1817
+ 1818 1
= 1819 273
imp 1820 89
all 1821
imp 1822 89
+ 278 1817
= 127 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 266 1831
imp 996 1832
all 1833
all 1834
imp 1835 1031
imp 1836 89
imp 1837 89
imp 247 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 1265
all 1847
* 762 1
= 1849 5
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
= 169 1590
imp 1855 89
all 1856
imp 1857 89
imp 1858 1832
all 1859
all 1860
s 1234
* 1862 5
s 1863
= 737 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 112
= 17 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 89
imp 1861 1878
imp 1879 89
imp 1880 89
imp 247 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 569
all 1890
= 1584 17
imp 1892 89
all 1893
imp 1894 89
imp 1891 1895
imp 1895 1891
imp 1897 89
imp 1896 1898
imp 1899 89
imp 1854 1900
imp 1848 1901
imp 1219 1902
imp 1815 1903
all 1904
all 1905
= 232 795
imp 1907 89
all 1908
imp 1909 89
v n14
* 5 1911
s 1912
+ 1913 1
= 1914 273
imp 1915 89
all 1916
imp 1917 89
+ 278 1912
= 127 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 266 1926
imp 996 1927
all 1928
all 1929
imp 1930 1031
imp 1931 89
imp 1932 89
imp 247 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 1265
all 1942
* 795 1
= 1944 5
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1277 1927
all 1950
all 1951
imp 1952 1297
imp 1953 89
imp 1954 89
imp 247 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 569
all 1964
imp 1965 1314
imp 1314 1965
imp 1967 89
imp 1966 1968
imp 1969 89
imp 1949 1970
imp 1943 1971
imp 1219 1972
imp 1910 1973
all 1974
all 1975
all 1976
spec 1327 127 1660
spec 1977 112 1978
spec 1906 17 1979
spec 1811 5 1980
spec 1751 1 1981
mp 1233 1982 1660
mp 1219 1983 1660
imp 1511 1218
imp 1699 89
imp 1698 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1372 1558
imp 1552 1992
imp 1993 89
imp 1991 1994
imp 1995 89
imp 1996 89
imp 1336 1997
imp 1998 89
imp 1999 89
imp 1985 2000
imp 2001 89
imp 2002 1701
imp 1752 1400
imp 1754 89
imp 1620 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 1753 1635
imp 1629 2011
imp 2012 89
imp 2010 2013
imp 2014 89
imp 2015 89
imp 2004 2016
imp 2017 89
imp 2018 89
imp 1589 2019
imp 2020 89
imp 2021 1756
all 2022
+ 762 1
= 2024 51
imp 2025 89
all 2026
imp 2027 89
imp 2028 1400
imp 1846 1403
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1219 1854
imp 1815 2035
imp 2036 89
imp 2034 2037
imp 2038 89
imp 2039 89
imp 1402 2040
imp 2041 89
imp 2042 89
imp 2029 2043
imp 2044 89
imp 2045 1848
all 2046
all 2047
spec 1434 127 1660
spec 2048 17 2049
spec 2023 5 2050
spec 2003 1 2051
mp 1488 2052 1660
mp 1267 1984 2053
imp 2002 1993
imp 2021 2012
all 2056
imp 2045 2036
all 2058
all 2059
spec 1439 127 1660
spec 2060 17 2061
spec 2057 5 2062
spec 2055 1 2063
mp 1488 2064 1660
mp 1233 2065 1660
mp 1219 2066 1660
mp 1273 2054 2067
mp 1315 1660 1660
intro 2069
intro 2070
mp 1318 2068 2071
intro 2072
dne 2073
mp 1310 2074 1660
mp 1314 1660 2075
intro 2076
gen 2077
mp 1490 1660 2078
intro 2079
dne 2080
intro 2081
gen 2082
intro 2083
mp 1494 1660 2084
imp 1491 89
all 2086
imp 1572 89
all 2088
imp 2089 89
spec 1464 17 1660
spec 2090 1 2091
imp 1168 1352
imp 2093 89
imp 2094 89
imp 247 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 488
all 2104
mp 1316 1660 1660
intro 2106
intro 2107
mp 1318 2068 2108
intro 2109
dne 2110
imp 2002 89
all 2112
imp 2113 89
imp 2021 89
all 2115
imp 2116 89
= 1329 5
imp 2118 89
all 2119
imp 2120 89
imp 2117 2121
spec 2122 5 1660
spec 2112 1 1660
mp 1488 2124 1660
intro 2125
mp 2114 2123 2126
mp 1314 2111 2127
mp 1310 1660 2128
intro 2129
gen 2130
mp 1490 1660 2131
intro 2132
dne 2133
mp 2105 1660 2134
intro 2135
gen 2136
mp 2087 2092 2137
intro 2138
dne 2139
intro 2140
mp 1495 2085 2141
intro 2142
intro 2143
intro 2144
gen 2145
gen 2146
gen 2147
mp 1503 1684 2148
intro 2149
imp 2087 89
imp 451 2151
all 2152
all 2153
= 7 6
imp 2155 89
all 2156
imp 2157 89
= 7 168
imp 2159 89
all 2160
imp 2161 89
imp 2162 2151
imp 451 2090
all 2164
spec 2165 193 1660
spec 2163 1 2166
spec 92 193 1660
mp 2158 2167 2168
gen 2169
intro 2170
all 2163
imp 2153 2172
all 2173
= 7 0
imp 2175 89
all 2176
imp 2177 89
imp 2178 1463
all 2179
ind 2153
spec 181 1 1660
imp 97 186
imp 251 2183
= 737 17
imp 2185 89
all 2186
imp 2187 89
= 737 5
imp 2189 89
all 2190
imp 2191 89
imp 108 2192
imp 2188 2193
all 2194
spec 125 193 1660
spec 2195 0 2196
spec 2184 1 2197
mp 2178 2198 1660
spec 97 1 1660
mp 97 2199 2200
mp 180 2182 2201
intro 2202
dne 2203
intro 2204
gen 2205
mp 2180 2181 2206
= 113 51
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 916 89
= 0 0
imp 1399 2214
imp 1400 2214
imp 251 1100
all 2217
all 2218
imp 2219 953
imp 2220 89
imp 2221 89
imp 247 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 64 17
imp 2231 89
imp 2230 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 1504 1418
imp 1412 2238
imp 2239 89
imp 2237 2240
imp 2241 89
imp 2242 89
imp 2216 2243
imp 2244 89
imp 2245 89
imp 2215 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
spec 2086 0 1660
imp 2211 2214
imp 191 2214
imp 251 1012
all 2255
all 2256
imp 2257 953
imp 2258 89
imp 2259 89
imp 247 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
= 64 5
imp 2269 89
imp 2268 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 192 2213
imp 1469 2276
imp 2277 89
imp 2275 2278
imp 2279 89
imp 2280 89
imp 2254 2281
imp 2282 89
imp 2283 89
imp 2253 2284
imp 2285 89
spec 2249 1 1660
refl 0
law 2288
intro 2289
mp 2253 1660 2290
mp 2254 1660 2290
imp 251 845
all 2293
all 2294
imp 2295 291
imp 2296 89
imp 2297 89
imp 247 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 56 89
imp 2306 2307
imp 2308 89
spec 2273 51 1660
spec 302 17 1660
mp 2306 1660 2311
spec 56 1 1660
mp 56 2312 2313
intro 2314
mp 2309 2310 2315
intro 2316
mp 2275 1660 2317
intro 1660
intro 2319
mp 2277 2318 2320
intro 2321
mp 2280 2292 2322
intro 2323
mp 2283 2291 2324
intro 2325
mp 2286 2287 2326
intro 2327
mp 2251 2252 2328
intro 2329
mp 2151 1660 2330
intro 2331
imp 1335 1400
imp 1543 1986
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 1994
imp 2339 89
imp 2340 89
imp 2333 2341
imp 2342 89
imp 2343 89
imp 1512 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 1649 89
all 2353
imp 2354 89
imp 495 2355
spec 2356 1 1660
+ 234 1
= 2358 17
imp 2359 89
all 2360
imp 2361 89
= 7 234
imp 2363 89
all 2364
imp 2365 89
* 51 17
s 2367
= 169 2368
imp 2369 89
all 2370
imp 2371 89
+ 2368 1
= 2373 5
imp 2374 89
all 2375
imp 2376 89
imp 2377 186
imp 2372 2378
s 55
spec 2195 2380 2196
spec 2379 5 2381
= 193 2380
= 6 1
imp 2384 186
spec 110 193 1660
spec 2385 2380 2386
= 1 234
= 234 1
+ 1 51
spec 15 1 1660
spec 14 51 2391
+ 5 51
= 1 2393
= 2393 1
+ 1 0
s 2396
+ 5 0
s 2398
= 2399 193
add0 1
law 2401
refl 2397
law 2403
subst 2400 2396 1 2402 2404
addS 1 0
law 2406
subst 2395 2397 193 2405 2407
refl 2390
law 2409
subst 2394 2390 193 2408 2410
= 234 193
refl 2380
law 2413
subst 2412 55 1 2313 2414
subst 2389 193 2390 2411 2415
subst 2389 2390 304 2392 2416
subst 2388 2380 304 2417 2414
subst 2384 2390 304 2392 2411
subst 2384 304 2380 2418 2419
mp 2383 2387 2420
mp 2366 2382 2421
* 127 5
+ 2423 1
= 2424 17
imp 2425 89
all 2426
imp 2427 89
= 2358 2423
imp 2429 89
all 2430
imp 2431 89
* 267 17
= 2373 2433
imp 2434 89
all 2435
imp 2436 89
+ 2433 1
= 2438 5
imp 2439 89
all 2440
imp 2441 89
imp 2442 2377
imp 2437 2443
* 51 112
s 2445
+ 2446 1
= 2447 17
imp 2448 89
all 2449
imp 2450 89
= 2447 5
imp 2452 89
all 2453
imp 2454 89
imp 108 2455
imp 2451 2456
all 2457
spec 125 2380 1660
spec 2458 326 2459
spec 2444 5 2460
* 267 5
= 2373 2462
imp 2463 89
all 2464
imp 2465 89
imp 108 2466
imp 313 2467
imp 1233 2468
* 584 5
= 2373 2470
imp 2471 89
all 2472
imp 2473 89
imp 108 2474
imp 313 2475
imp 1552 2476
all 2477
= 2373 148
imp 2479 89
all 2480
imp 2481 89
imp 108 2482
imp 313 2483
imp 1469 2484
all 2485
all 2486
spec 1456 51 1660
spec 2487 112 2488
spec 2478 1 2489
spec 2469 1 2490
imp 1399 89
imp 2121 89
= 7 267
imp 2494 89
all 2495
imp 2496 89
imp 2493 2497
spec 631 112 1660
spec 2498 51 2499
mp 2492 2500 1660
mp 1412 2491 2501
= 0 1
imp 2503 89
imp 2504 317
imp 97 2505
spec 210 0 1660
spec 2506 1 2507
mp 97 2508 2200
= 17 1
= 1413 0
= 1 5
refl 1
law 2513
subst 2512 1 0 1660 2514
mul0 112
law 2516
subst 2511 0 1 2515 2517
= 1 2423
refl 326
law 2520
subst 2519 326 5 1660 2521
subst 2510 326 0 2518 2522
mp 1400 1660 2523
intro 2524
subst 191 0 1 1660 2289
mp 191 2525 2526
intro 2527
mp 2504 2509 2528
mp 317 2502 2529
spec 92 1 1660
mp 92 2530 2531
mp 2432 2461 2532
= 2423 1
imp 2534 2442
spec 110 326 1660
spec 2535 5 2536
mp 913 2537 1660
mp 2428 2533 2538
mp 2362 2422 2539
mp 451 2357 2540
imp 2117 89
all 2542
imp 2543 89
= 267 0
imp 2545 1400
= 64 584
imp 2547 89
imp 1846 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2545 89
imp 2554 1854
imp 1815 2555
imp 2556 89
imp 2553 2557
imp 2558 89
imp 2559 89
imp 2546 2560
imp 2561 89
imp 2562 89
imp 2029 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
+ 795 1
= 2572 51
imp 2573 89
all 2574
imp 2575 89
imp 2576 1400
= 584 0
imp 2578 1400
= 64 591
imp 2580 89
imp 1941 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2578 89
imp 2587 1949
imp 1910 2588
imp 2589 89
imp 2586 2590
imp 2591 89
imp 2592 89
imp 2579 2593
imp 2594 89
imp 2595 89
imp 2577 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
= 371 0
imp 2028 2605
imp 2545 2605
= 169 1764
imp 2608 89
all 2609
imp 2610 89
imp 2611 1832
all 2612
all 2613
s 1281
* 2615 5
s 2616
= 737 2617
imp 2618 89
all 2619
imp 2620 89
* 1 2617
+ 2622 112
= 17 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2621 2628
imp 2629 89
imp 2630 89
imp 2614 2631
imp 2632 89
imp 2633 89
imp 247 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 2548
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 2557
imp 2648 89
imp 2649 89
imp 2607 2650
imp 2651 89
imp 2652 89
imp 2606 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
spec 2602 168 1660
= 168 0
imp 1588 2660
imp 1752 2660
= 169 1709
imp 2663 89
all 2664
imp 2665 89
imp 2666 1606
all 2667
all 2668
s 861
* 2670 5
s 2671
= 737 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 112
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
imp 2669 2686
imp 2687 89
imp 2688 89
imp 247 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 1364 267
imp 2698 89
imp 2697 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 1630 17
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 1753 2709
imp 1629 2710
imp 2711 89
imp 2704 2712
imp 2713 89
imp 2714 89
imp 2662 2715
imp 2716 89
imp 2717 89
imp 2661 2718
imp 2719 89
spec 2656 5 1660
mp 1588 1660 1660
intro 2722
dne 2723
intro 2724
mp 2661 1660 2725
mp 1752 1660 1660
intro 2727
dne 2728
intro 2729
mp 2662 1660 2730
= 169 1281
imp 2732 89
all 2733
imp 2734 89
imp 2735 1529
all 2736
all 2737
* 112 795
s 2739
+ 2740 1
s 635
* 2742 5
s 2743
= 2741 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 2739
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 89
imp 2738 2758
imp 2759 89
imp 2760 89
imp 247 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
* 1 584
* 2770 5
= 2771 127
imp 2772 89
imp 2769 2773
imp 2774 89
spec 2702 2770 1660
imp 1165 1606
all 2777
all 2778
imp 2779 1352
imp 2780 89
imp 2781 89
imp 247 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
* 112 1234
s 2791
+ 2792 1
= 2793 2672
imp 2794 89
all 2795
imp 2796 89
+ 2677 2791
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 89
imp 2669 2806
imp 2807 89
imp 2808 89
imp 247 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2790 2817
imp 755 1832
all 2819
all 2820
imp 2821 849
imp 2822 89
imp 2823 89
imp 247 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 865 1832
all 2833
all 2834
* 112 1513
s 2836
+ 2837 1
= 2838 874
imp 2839 89
all 2840
imp 2841 89
+ 879 2836
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 2835 2851
imp 2852 89
imp 2853 89
imp 247 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2832 2862
all 2863
spec 902 584 1660
spec 2864 17 2865
spec 2818 1 2866
mp 1543 2867 1660
mp 2769 1660 2868
* 830 17
= 2870 1
* 584 64
* 5 17
* 591 2873
= 2874 1
* 584 112
= 2874 1630
refl 2872
law 2878
subst 2877 64 112 1660 2879
subst 2875 2876 127 1660 2880
* 1 922
= 1 2874
* 1 2470
* 591 17
* 5 2885
= 2886 59
* 1 591
= 1630 2888
spec 66 584 1660
spec 2889 5 2890
refl 2884
law 2892
subst 2887 2470 922 2891 2893
* 830 1
* 5 1630
= 2895 2896
spec 86 1 1660
spec 85 584 2898
spec 2897 5 2899
* 1553 5
* 591 5
* 2902 17
= 2903 1364
spec 2889 1 2890
refl 2901
law 2906
subst 2904 1553 2770 2905 2907
= 1 2903
* 2902 1
* 591 59
= 2910 2911
* 762 5
* 2913 1
* 762 59
= 2914 2915
all 2916
spec 86 584 1660
spec 2917 1 2918
spec 2912 5 2919
subst 2909 2901 2872 2920 2907
subst 2875 2901 2771 2908 2921
subst 2875 2771 2884 2900 2922
subst 2875 2884 2882 2894 2923
subst 2883 2872 2882 2924 2879
subst 2871 2884 2882 2894 2900
subst 2871 2882 2872 2925 2926
subst 2871 2872 127 2881 2927
mp 2772 2869 2928
intro 2929
mp 2775 2776 2930
intro 2931
mp 2704 1660 2932
mp 1629 1660 1660
= 267 1
= 1630 0
= 1 127
refl 112
law 2938
subst 2937 112 0 1660 2939
mul0 584
law 2941
subst 2936 0 112 2940 2942
* 591 127
= 1 2944
refl 2876
law 2946
subst 2945 2876 127 1660 2947
subst 2935 2876 0 2943 2948
mp 1752 1660 2949
intro 2950
mp 1372 2934 2951
intro 2952
intro 2953
mp 2711 2933 2954
intro 2955
mp 2714 2731 2956
intro 2957
mp 2717 2726 2958
intro 2959
mp 2720 2721 2960
intro 2961
mp 2658 2659 2962
intro 2963
intro 2964
mp 1265 1660 1660
intro 2966
intro 2967
mp 1544 1660 2968
intro 2969
dne 2970
mp 1265 2965 2971
intro 2972
mp 1543 1660 1660
intro 2974
intro 2975
mp 1544 1660 2976
intro 2977
dne 2978
mp 1543 2973 2979
intro 2980
mp 1545 2981 1660
mp 2604 1660 2982
intro 2983
gen 2984
mp 1547 1660 2985
intro 2986
dne 2987
intro 2988
mp 1560 1660 1660
intro 2990
intro 2991
mp 1562 1660 2992
intro 2993
dne 2994
mp 1560 2989 2995
intro 2996
mp 1548 1660 1660
intro 2998
intro 2999
mp 1562 1660 3000
intro 3001
dne 3002
mp 1548 2997 3003
intro 3004
mp 1563 1660 1660
intro 3006
intro 3007
mp 1565 1660 3008
intro 3009
dne 3010
mp 1563 3005 3011
intro 3012
mp 1402 1660 1660
intro 3014
intro 3015
mp 1565 1660 3016
intro 3017
dne 3018
mp 1402 3013 3019
intro 3020
mp 1566 1660 1660
intro 3022
intro 3023
mp 1568 1660 3024
intro 3025
dne 3026
mp 1566 3021 3027
intro 3028
mp 1512 1660 1660
intro 3030
intro 3031
mp 1568 1660 3032
intro 3033
dne 3034
mp 1512 3029 3035
intro 3036
mp 1569 3037 1660
mp 2571 1660 3038
intro 3039
gen 3040
mp 1571 1660 3041
intro 3042
dne 3043
mp 2544 1660 3044
intro 3045
gen 3046
mp 2089 2541 3047
intro 3048
dne 3049
mp 2352 1660 3050
intro 3051
gen 3052
mp 915 1660 3053
intro 3054
dne 3055
mp 2151 1660 3056
intro 3057
mp 2213 2332 3058
intro 3059
dne 3060
mp 2151 1660 3061
intro 3062
mp 191 1660 1660
intro 3064
dne 3065
intro 3066
intro 3067
mp 2277 2318 3068
intro 3069
mp 2280 2292 3070
intro 3071
mp 2283 2291 3072
intro 3073
mp 2286 2287 3074
intro 3075
mp 2251 2252 3076
intro 3077
mp 2151 1660 3078
intro 3079
mp 192 3063 3080
intro 3081
dne 3082
mp 2151 1660 3083
intro 3084
= 232 51
imp 3086 89
all 3087
imp 3088 89
spec 181 51 1660
= 232 5
imp 3091 89
all 3092
imp 3093 89
imp 707 3094
imp 1412 3095
= 232 17
imp 3097 89
all 3098
imp 3099 89
imp 108 3094
imp 3100 3101
all 3102
spec 125 231 1660
spec 3103 17 3104
spec 3096 51 3105
mp 1469 3106 1660
mp 2211 3107 1660
mp 3089 3090 3108
intro 3109
dne 3110
intro 3111
intro 3112
mp 2277 2318 3113
intro 3114
mp 2280 2292 3115
intro 3116
mp 2283 2291 3117
intro 3118
mp 2286 2287 3119
intro 3120
mp 2251 2252 3121
intro 3122
mp 2151 1660 3123
intro 3124
mp 2212 3085 3125
intro 3126
dne 3127
intro 3128
= 7 127
imp 3130 89
all 3131
imp 3132 89
imp 3133 2355
spec 3134 1 1660
imp 121 186
imp 812 3136
spec 2195 5 2196
spec 3137 17 3138
mp 451 3139 1660
= 737 6
imp 3141 89
all 3142
imp 3143 89
imp 3144 121
spec 340 5 1660
spec 3145 17 3146
mp 658 3147 1660
mp 447 3140 3148
mp 495 3135 3149
intro 3150
gen 3151
mp 2165 3129 3152
intro 3153
gen 3154
intro 3155
gen 3156
mp 2174 2207 3157
mp 2154 2171 3158
gen 3159
mp 1465 2150 3160
intro 3161
* 633 17
+ 3163 1
= 3164 148
imp 3165 89
all 3166
imp 3167 89
= 1446 3163
imp 3169 89
all 3170
imp 3171 89
* 635 112
= 1125 3173
imp 3174 89
all 3175
imp 3176 89
+ 3173 1
= 3178 5
imp 3179 89
all 3180
imp 3181 89
= 1125 5
imp 3183 89
all 3184
imp 3185 89
imp 3182 3186
imp 3177 3187
* 584 127
s 3189
+ 3190 1
= 3191 17
imp 3192 89
all 3193
imp 3194 89
= 3191 5
imp 3196 89
all 3197
imp 3198 89
imp 108 3199
imp 3195 3200
all 3201
* 371 5
s 148
spec 125 3204 1660
spec 3202 3203 3205
spec 3188 70 3206
+ 146 51
+ 3208 1
= 3209 3163
imp 3210 89
all 3211
imp 3212 89
= 1446 3208
imp 3214 89
all 3215
imp 3216 89
+ 1123 51
= 1125 3218
imp 3219 89
all 3220
imp 3221 89
+ 3218 1
= 3223 5
imp 3224 89
all 3225
imp 3226 89
imp 3227 3186
imp 3222 3228
+ 148 51
spec 3202 3230 3205
spec 3229 3203 3231
= 3204 3230
= 1445 1
imp 3234 3186
spec 110 3204 1660
spec 3235 3230 3236
* 5 112
+ 51 3238
= 1 3208
= 3208 1
+ 3238 51
* 17 127
+ 3243 1
+ 1 3243
= 3244 3245
spec 15 3238 1660
spec 3246 51 3247
= 3208 2390
* 1 127
= 1413 3250
spec 66 112 1660
spec 3251 5 3252
refl 3230
law 3254
subst 3249 148 3238 3253 3255
subst 3241 3242 3239 3248 3256
subst 3240 3230 3239 3257 3255
s 3238
+ 3243 51
= 1 3260
= 3260 1
+ 3238 0
s 3263
+ 3243 0
s 3265
= 3266 193
add0 3238
law 3268
refl 3264
law 3270
subst 3267 3263 3238 3269 3271
addS 3238 0
law 3273
subst 3262 3264 3259 3272 3274
refl 3242
law 3276
subst 3261 3242 3259 3275 3277
= 1445 193
refl 3204
law 3280
subst 3279 148 3238 3253 3281
subst 3234 3259 3242 3278 3282
subst 3234 3242 3239 3248 3283
subst 3234 3239 3230 3258 3284
mp 3233 3237 3285
mp 3217 3232 3286
+ 146 17
+ 3288 1
= 3289 3163
imp 3290 89
all 3291
imp 3292 89
= 3209 3288
imp 3294 89
all 3295
imp 3296 89
+ 1123 112
= 3223 3298
imp 3299 89
all 3300
imp 3301 89
+ 3298 1
= 3303 5
imp 3304 89
all 3305
imp 3306 89
imp 3307 3227
imp 3302 3308
+ 3189 51
+ 3310 1
= 3311 17
imp 3312 89
all 3313
imp 3314 89
= 3311 5
imp 3316 89
all 3317
imp 3318 89
imp 108 3319
imp 3315 3320
all 3321
+ 148 5
spec 125 3230 1660
spec 3322 3323 3324
spec 3309 3203 3325
= 147 146
imp 3327 89
all 3328
imp 3329 89
+ 1123 1
= 3331 1123
imp 3332 89
all 3333
imp 3334 89
+ 1123 5
= 3223 3336
imp 3337 89
all 3338
imp 3339 89
imp 317 3340
imp 3335 3341
+ 3189 1
= 3343 3189
imp 3344 89
all 3345
imp 3346 89
+ 3189 17
+ 3348 1
+ 3189 5
= 3349 3350
imp 3351 89
all 3352
imp 3353 89
imp 108 3354
imp 3347 3355
all 3356
* 591 267
+ 3358 1
= 3359 112
imp 3360 89
all 3361
imp 3362 89
+ 3358 17
+ 3364 1
= 3365 135
imp 3366 89
all 3367
imp 3368 89
imp 108 3369
imp 3363 3370
all 3371
all 3372
spec 144 148 1660
spec 3373 148 3374
spec 3357 51 3375
spec 3342 5 3376
spec 92 148 1660
mp 3330 3377 3378
mp 313 3379 1660
mp 3297 3326 3380
= 3323 3203
= 3288 1
imp 3383 3307
spec 110 3323 1660
spec 3384 3203 3385
+ 5 3238
= 1 3163
= 3163 1
+ 51 112
* 3390 5
+ 51 127
* 3392 17
= 3393 1
+ 233 148
+ 2367 146
= 3396 1
+ 5 148
+ 17 146
= 3399 25
refl 3398
law 3401
subst 3400 148 3238 3253 3402
+ 1 146
= 3396 3404
spec 56 5 1660
refl 3395
law 3407
subst 3405 233 5 3406 3408
subst 3397 3398 3387 3403 3409
* 3392 1
+ 55 1413
= 3411 3412
+ 51 5
* 3414 1
+ 55 59
= 3415 3416
all 3417
spec 80 51 1660
spec 3418 112 3419
spec 3413 5 3420
subst 3394 3395 3387 3410 3421
= 3163 1364
= 633 1
+ 112 51
+ 1 127
= 128 3426
spec 15 112 1660
spec 3427 51 3428
+ 127 51
= 1 3430
= 3430 1
+ 112 0
s 3433
+ 127 0
s 3435
= 3436 193
add0 112
law 3438
refl 3434
law 3440
subst 3437 3433 112 3439 3441
addS 112 0
law 3443
subst 3432 3434 371 3442 3444
refl 3425
law 3446
subst 3431 3425 371 3445 3447
subst 3424 3425 3390 3429 3448
refl 3203
law 3450
subst 3423 371 3390 3449 3451
subst 3389 3391 3387 3422 3452
subst 3388 3203 3387 3453 3451
+ 3238 5
spec 3246 5 3247
= 3288 42
refl 3323
law 3458
subst 3457 148 3238 3253 3459
subst 3383 3455 3387 3456 3460
subst 3383 3387 3203 3454 3461
mp 3382 3386 3462
mp 3293 3381 3463
mp 3213 3287 3464
mp 3172 3207 3465
+ 635 1
= 3467 127
imp 3468 89
all 3469
imp 3470 89
= 3178 2423
imp 3472 89
all 3473
imp 3474 89
imp 121 3475
imp 3471 3476
+ 861 1
= 3478 267
imp 3479 89
all 3480
imp 3481 89
* 861 17
+ 3483 1
= 3484 2462
imp 3485 89
all 3486
imp 3487 89
imp 108 3488
imp 3482 3489
all 3490
+ 1281 1
= 3492 112
imp 3493 89
all 3494
imp 3495 89
* 1281 17
+ 3497 1
= 3498 148
imp 3499 89
all 3500
imp 3501 89
imp 108 3502
imp 3496 3503
all 3504
all 3505
spec 157 371 1660
spec 3506 17 3507
spec 3491 5 3508
spec 3477 1 3509
mp 1444 3510 1660
mp 108 3511 1660
mp 3168 3466 3512
intro 3513
intro 3514
intro 3515
gen 3516
gen 3517
gen 3518
gen 3519
mp 1457 3162 3520
intro 3521
mp 1412 1660 1660
mp 1219 3523 1660
intro 3524
mp 1420 1660 1660
intro 3526
intro 3527
mp 1422 1660 3528
intro 3529
dne 3530
mp 1420 3525 3531
intro 3532
mp 1408 1660 1660
intro 3534
intro 3535
mp 1422 1660 3536
intro 3537
dne 3538
mp 1408 3533 3539
intro 3540
mp 1423 1660 1660
intro 3542
intro 3543
mp 1425 1660 3544
intro 3545
dne 3546
mp 1423 3541 3547
intro 3548
mp 1425 1660 3016
intro 3550
dne 3551
mp 1402 3549 3552
intro 3553
mp 1426 1660 1660
intro 3555
intro 3556
mp 1428 1660 3557
intro 3558
dne 3559
mp 1426 3554 3560
intro 3561
mp 1401 1660 1660
intro 3563
intro 3564
mp 1428 1660 3565
intro 3566
dne 3567
mp 1401 3562 3568
intro 3569
mp 1429 3570 1660
intro 3571
intro 3572
intro 3573
gen 3574
gen 3575
gen 3576
gen 3577
mp 1440 3522 3578
intro 3579
imp 1511 1335
imp 1752 1335
imp 1277 1529
all 3583
all 3584
imp 3585 1297
imp 3586 89
imp 3587 89
imp 247 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
= 1043 267
imp 3597 89
imp 3596 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
= 1553 112
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 1753 3608
imp 1552 3609
imp 3610 89
imp 3603 3611
imp 3612 89
imp 3613 89
imp 3582 3614
imp 3615 89
imp 3616 89
imp 3581 3617
imp 3618 89
imp 1363 1365
imp 3619 3620
imp 1588 1752
imp 2545 1752
imp 1705 1606
all 3624
all 3625
imp 3626 1725
imp 3627 89
imp 3628 89
imp 247 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
= 1364 584
imp 3638 89
imp 3637 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 2554 2709
imp 1629 3645
imp 3646 89
imp 3644 3647
imp 3648 89
imp 3649 89
imp 3623 3650
imp 3651 89
imp 3652 89
imp 3622 3653
imp 3654 89
imp 3596 1754
imp 3655 3656
all 3657
imp 2028 1218
imp 2578 1218
imp 1165 1832
all 3661
all 3662
imp 3663 1352
imp 3664 89
imp 3665 89
imp 247 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 1364 591
imp 3675 89
imp 3674 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
= 1849 17
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 2587 3686
imp 1815 3687
imp 3688 89
imp 3681 3689
imp 3690 89
imp 3691 89
imp 3660 3692
imp 3693 89
imp 3694 89
imp 3659 3695
imp 3696 89
imp 1620 2547
imp 3697 3698
all 3699
all 3700
imp 2576 1218
imp 1165 1927
all 3703
all 3704
imp 3705 1352
imp 3706 89
imp 3707 89
imp 247 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 1366
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 1944 17
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 1372 3726
imp 1910 3727
imp 3728 89
imp 3721 3729
imp 3730 89
imp 3731 89
imp 1336 3732
imp 3733 89
imp 3734 89
imp 3702 3735
imp 3736 89
imp 3737 1847
all 3738
all 3739
all 3740
spec 1394 127 1660
spec 3741 112 3742
spec 3701 17 3743
spec 3658 5 3744
spec 3621 1 3745
mp 1388 3746 1660
mp 1209 3747 1660
intro 3748
gen 3749
intro 3750
gen 3751
gen 3752
gen 3753
gen 3754
mp 1435 3580 3755
intro 3756
= 2873 127
imp 1339 1184
imp 3759 89
imp 3760 89
imp 247 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 634 1283
imp 3770 89
all 3771
imp 3772 89
+ 1288 127
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3781 89
imp 3585 3782
imp 3783 89
imp 3784 89
imp 247 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3596 104
imp 3793 3794
= 634 1711
imp 3796 89
all 3797
imp 3798 89
+ 1716 127
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 89
imp 3626 3808
imp 3809 89
imp 3810 89
imp 247 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3637 104
imp 3819 3820
all 3821
imp 1835 1067
imp 3823 89
imp 3824 89
imp 247 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 1846 104
imp 3833 3834
all 3835
all 3836
spec 1083 267 1660
spec 3837 112 3838
spec 3822 1 3839
spec 3795 5 3840
mp 1363 3841 1660
mp 3769 3842 1660
subst 3597 1 5 3843 1660
intro 3844
mp 1365 1660 1660
intro 3846
intro 3847
mp 1367 1660 3848
intro 3849
dne 3850
mp 1365 3845 3851
intro 3852
mp 1363 1660 1660
intro 3854
intro 3855
mp 1367 1660 3856
intro 3857
dne 3858
mp 1363 3853 3859
intro 3860
mp 1368 3861 1660
mp 3758 1660 3862
intro 3863
gen 3864
mp 1370 1660 3865
intro 3866
dne 3867
intro 3868
mp 1379 1660 1660
intro 3870
intro 3871
mp 1381 1660 3872
intro 3873
dne 3874
mp 1379 3869 3875
intro 3876
mp 1371 1660 1660
intro 3878
intro 3879
mp 1381 1660 3880
intro 3881
dne 3882
mp 1371 3877 3883
intro 3884
mp 1382 1660 1660
intro 3886
intro 3887
mp 1384 1660 3888
intro 3889
dne 3890
mp 1382 3885 3891
intro 3892
mp 1336 1660 1660
intro 3894
intro 3895
mp 1384 1660 3896
intro 3897
dne 3898
mp 1336 3893 3899
intro 3900
mp 1385 1660 1660
intro 3902
intro 3903
mp 1387 1660 3904
intro 3905
dne 3906
mp 1385 3901 3907
intro 3908
mp 1334 1660 1660
intro 3910
intro 3911
mp 1387 1660 3912
intro 3913
dne 3914
mp 1334 3909 3915
intro 3916
mp 1388 3917 1660
intro 3918
intro 3919
gen 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 1395 3757 3925
intro 3926
imp 1264 89
all 3928
imp 755 1529
all 3930
all 3931
imp 3932 849
imp 3933 89
imp 3934 89
imp 247 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
spec 907 127 1660
spec 3946 5 3947
imp 1736 89
all 3949
imp 755 1606
all 3951
all 3952
imp 3953 849
imp 3954 89
imp 3955 89
imp 247 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
spec 907 267 1660
spec 3967 127 3968
* 17 591
* 3970 1
= 3971 267
imp 3972 89
all 3973
imp 3974 89
= 1630 112
imp 3976 89
all 3977
imp 3978 89
* 17 112
= 3971 3980
imp 3981 89
all 3982
imp 3983 89
* 112 762
* 3985 1
= 3986 148
imp 3987 89
all 3988
imp 3989 89
imp 3990 1853
imp 1219 3991
* 146 1
= 3993 2423
imp 3994 89
all 3995
imp 3996 89
imp 3997 912
imp 1372 3998
all 3999
spec 1228 5 1660
spec 4000 584 4001
spec 3992 17 4002
= 1043 0
= 1 17
refl 5
law 4006
subst 4005 5 0 1660 4007
spec 49 17 1660
subst 4004 0 5 4008 4009
= 1 3980
refl 2873
law 4012
subst 4011 2873 127 1660 4013
subst 2935 2873 0 4010 4014
mp 1752 1660 4015
intro 4016
mp 1504 4003 4017
= 3986 5
imp 4019 89
all 4020
imp 4021 89
subst 4022 127 2873 4014 1660
mp 3984 4018 4023
mp 3979 1660 4024
intro 4025
= 3971 5
imp 4027 89
all 4028
imp 4029 89
= 3986 17
imp 4031 89
all 4032
imp 4033 89
imp 912 4022
imp 4034 4035
* 127 795
* 4037 1
= 4038 17
imp 4039 89
all 4040
imp 4041 89
= 4038 5
imp 4043 89
all 4044
imp 4045 89
imp 912 4046
imp 4042 4047
all 4048
spec 920 922 1660
spec 4049 1 4050
spec 4036 127 4051
imp 2666 1529
all 4053
all 4054
s 4037
+ 4056 1
= 4057 2672
imp 4058 89
all 4059
imp 4060 89
+ 2677 4037
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 89
imp 4055 4070
imp 4071 89
imp 4072 89
imp 247 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 634 584
imp 4082 89
all 4083
imp 4084 89
= 3467 591
imp 4086 89
all 4087
imp 4088 89
imp 2611 1606
all 4090
all 4091
* 267 1234
s 4093
+ 4094 1
= 4095 2617
imp 4096 89
all 4097
imp 4098 89
+ 2622 4093
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
imp 4092 4108
imp 4109 89
imp 4110 89
imp 247 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 1791 4022
imp 4119 4120
imp 4089 4121
= 3478 762
imp 4123 89
all 4124
imp 4125 89
= 169 1862
imp 4127 89
all 4128
imp 4129 89
imp 4130 1832
all 4131
all 4132
s 1709
* 4134 5
s 4135
= 634 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 127
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 89
imp 4133 4150
imp 4151 89
imp 4152 89
imp 247 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 1889 912
imp 4161 4162
imp 4126 4163
all 4164
s 1513
= 169 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 1927
all 4171
all 4172
s 1764
* 4174 5
s 4175
= 634 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 127
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4189 89
imp 4173 4190
imp 4191 89
imp 4192 89
imp 247 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 1941 912
imp 4201 4202
imp 3496 4203
all 4204
all 4205
v n15
* 5 4207
s 4208
+ 4209 1
= 4210 273
imp 4211 89
all 4212
imp 4213 89
+ 278 4208
= 127 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 266 4222
imp 1165 4223
all 4224
all 4225
imp 4226 1184
imp 4227 89
imp 4228 89
imp 247 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 996 4223
all 4238
all 4239
imp 4240 1031
imp 4241 89
imp 4242 89
imp 247 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 912
imp 4237 4252
imp 132 4253
all 4254
all 4255
all 4256
spec 1216 584 1660
spec 4257 371 4258
spec 4206 267 4259
spec 4165 922 4260
spec 4122 1 4261
= 1507 127
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
= 1584 5
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
= 7 591
imp 4273 89
all 4274
imp 4275 89
imp 4272 4276
spec 631 267 1660
spec 4277 112 4278
mp 4267 4279 1660
mp 4085 4262 4280
imp 1687 1184
imp 4282 89
imp 4283 89
imp 247 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 1277 1606
all 4293
all 4294
imp 4295 1297
imp 4296 89
imp 4297 89
imp 247 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
= 2793 2617
imp 4307 89
all 4308
imp 4309 89
+ 2622 2791
= 17 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
imp 4318 89
imp 4092 4319
imp 4320 89
imp 4321 89
imp 247 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4306 4330
spec 2864 112 2865
spec 4331 5 4332
mp 4292 4333 1660
mp 4081 4281 4334
mp 1736 4335 1660
mp 4030 4052 4336
spec 1796 1 1660
mp 1736 4338 1660
mp 440 4337 4339
mp 3975 4026 4340
intro 4341
imp 4306 3597
spec 4343 5 1660
mp 4292 4344 1660
mp 3758 4342 4345
mp 89 1660 4346
intro 4347
gen 4348
mp 3950 3969 4349
intro 4350
dne 4351
mp 89 1660 4352
intro 4353
gen 4354
mp 3929 3948 4355
intro 4356
dne 4357
intro 4358
dne 4359
intro 4360
mp 1315 1660 4361
imp 1698 89
all 4363
spec 3967 17 3968
= 70 267
imp 4366 89
all 4367
imp 4368 89
= 1413 17
imp 4370 89
all 4371
imp 4372 89
imp 912 1417
imp 4373 4374
all 4375
spec 920 5 1660
spec 4376 1 4377
spec 918 127 4378
imp 1708 3808
imp 4380 89
imp 4381 89
imp 247 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
= 1584 267
imp 4391 89
all 4392
imp 4393 89
= 3467 1766
imp 4395 89
all 4396
imp 4397 89
+ 1771 267
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 1763 4407
imp 4408 89
imp 4409 89
imp 247 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4306 916
imp 4418 4419
imp 4394 4420
= 2024 584
imp 4422 89
all 4423
imp 4424 89
= 634 1864
imp 4426 89
all 4427
imp 4428 89
+ 1869 127
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 89
imp 1861 4438
imp 4439 89
imp 4440 89
imp 247 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 1705 1832
all 4450
all 4451
imp 4452 1725
imp 4453 89
imp 4454 89
imp 247 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 912
imp 4449 4464
imp 4425 4465
all 4466
= 2572 112
imp 4468 89
all 4469
imp 4470 89
= 169 1816
imp 4472 89
all 4473
imp 4474 89
imp 4475 1927
all 4476
all 4477
* 4166 5
s 4479
= 634 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 127
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4478 4494
imp 4495 89
imp 4496 89
imp 247 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 4202
imp 4471 4506
all 4507
all 4508
spec 4257 267 4258
spec 4509 112 4510
spec 4467 5 4511
spec 4421 1 4512
mp 4266 4513 1660
mp 4390 4514 1660
mp 1698 4515 1660
mp 912 4379 4516
spec 438 17 1660
spec 4343 1 1660
mp 1698 4519 1660
mp 1365 4518 4520
intro 4521
mp 440 4517 4522
mp 4369 1660 4523
intro 4524
gen 4525
mp 4364 4365 4526
intro 4527
dne 4528
intro 4529
gen 4530
intro 4531
mp 1316 4362 4532
intro 4533
intro 4534
intro 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
gen 4542
mp 1328 3927 4543
intro 4544
spec 328 1 1660
= 127 193
imp 4547 89
all 4548
spec 198 112 1660
mp 1372 4550 1660
= 148 17
* 148 193
= 4553 220
* 146 193
* 112 193
= 4555 4556
= 146 112
imp 4557 4558
* 1123 193
= 4560 221
= 1123 5
imp 4561 4562
all 4563
spec 229 148 1660
spec 4564 17 4565
spec 4559 1 4566
= 3993 326
* 146 267
= 4569 1
* 127 112
* 4571 5
* 267 127
* 4573 17
= 4574 1
* 1 267
= 1268 4576
spec 66 127 1660
spec 4577 17 4578
subst 4575 146 3243 4579 1660
* 112 127
* 5 4581
= 1 4574
* 4581 5
* 127 267
* 4585 17
= 4586 1
* 5 127
* 112 4588
* 17 267
* 127 4590
= 4591 1
* 3238 127
* 3243 1
* 17 1413
= 4594 4595
* 148 1
* 112 59
= 4597 4598
all 4599
spec 86 5 1660
spec 4600 112 4601
spec 4596 127 4602
* 148 127
= 4569 4576
refl 4604
law 4606
subst 4605 148 3238 3253 4607
= 1 4569
* 127 70
= 3993 4610
* 2462 1
* 267 59
= 4612 4613
all 4614
spec 86 112 1660
spec 4615 5 4616
spec 4611 127 4617
subst 4609 4604 4589 4618 4607
subst 4592 4604 4593 4608 4619
subst 4592 4593 4582 4603 4620
* 112 2423
* 127 2433
= 4623 1413
spec 4577 5 4578
refl 4622
law 4626
subst 4624 2423 4588 4625 4627
* 4585 1
* 127 1268
= 4629 4630
spec 4615 127 4616
spec 4631 5 4632
subst 4587 4622 4589 4628 4633
subst 4587 4589 4582 4621 4634
= 4574 1364
spec 4577 112 4578
refl 4572
law 4638
subst 4636 4571 4581 4637 4639
subst 4575 4584 4582 4635 4640
subst 4583 4572 4582 4641 4639
subst 4570 4593 4582 4603 4608
subst 4570 4582 4572 4642 4643
subst 4570 4572 3243 4580 4644
subst 4568 127 193 1660 4645
mp 4554 4567 4646
mp 4552 1660 4647
intro 4648
gen 4649
mp 4549 4551 4650
intro 4651
dne 4652
mp 909 4546 4653
intro 4654
mp 330 1660 4655
intro 4656
gen 4657
mp 1223 1660 4658
intro 4659
dne 4660
intro 4661
intro 4662
gen 4663
gen 4664
gen 4665
mp 1229 4545 4666
intro 4667
spec 3967 1 3968
= 1413 112
imp 4670 89
all 4671
imp 4672 89
= 3467 1283
imp 4674 89
all 4675
imp 4676 89
+ 1288 267
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 3585 4686
imp 4687 89
imp 4688 89
imp 247 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
s 2876
+ 4698 1
= 4699 1283
imp 4700 89
all 4701
imp 4702 89
+ 1288 2876
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4703 4709
imp 4710 89
imp 4711 89
imp 3585 4712
imp 4713 89
imp 4714 89
imp 247 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
s 2944
+ 4724 1
= 4725 1711
imp 4726 89
all 4727
imp 4728 89
+ 1716 2944
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 3626 4738
imp 4739 89
imp 4740 89
imp 247 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 3637 2534
imp 4749 4750
imp 1760 1832
all 4752
all 4753
= 634 1766
imp 4755 89
all 4756
imp 4757 89
+ 1771 127
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4766 89
imp 4754 4767
imp 4768 89
imp 4769 89
imp 247 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4754 1780
imp 4779 89
imp 4780 89
imp 247 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 104
imp 4778 4790
all 4791
imp 1930 1067
imp 4793 89
imp 4794 89
imp 247 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 1941 104
imp 4803 4804
all 4805
all 4806
spec 1083 584 1660
spec 4807 127 4808
spec 4792 326 4809
spec 4751 17 4810
imp 583 1606
all 4812
all 4813
s 3203
= 4725 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 2944
= 17 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
imp 4828 89
imp 4814 4829
imp 4830 89
imp 4831 89
imp 247 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
+ 1513 591
= 169 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 1606
all 4846
all 4847
* 591 112
s 4849
+ 4850 1
+ 795 267
s 4852
* 4853 5
s 4854
= 4851 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 4849
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
imp 4868 89
imp 4848 4869
imp 4870 89
imp 4871 89
imp 247 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 1620 4880
+ 1590 584
= 169 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 1832
all 4887
all 4888
* 762 112
s 4890
+ 4891 1
+ 1234 127
s 4893
* 4894 5
s 4895
= 4892 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 4890
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
imp 4909 89
imp 4889 4910
imp 4911 89
imp 4912 89
imp 247 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 2832 4921
all 4922
= 3478 1711
imp 4924 89
all 4925
imp 4926 89
+ 1716 584
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4935 89
imp 1708 4936
imp 4937 89
imp 4938 89
imp 247 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 755 1927
all 4948
all 4949
imp 4950 849
imp 4951 89
imp 4952 89
imp 247 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
+ 1816 584
= 169 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 1927
all 4967
all 4968
+ 1513 127
s 4970
* 4971 5
s 4972
= 1125 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 1123
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 4986 89
imp 4969 4987
imp 4988 89
imp 4989 89
imp 247 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4961 4998
all 4999
all 5000
imp 1791 5001
imp 755 4223
all 5003
all 5004
imp 5005 849
imp 5006 89
imp 5007 89
imp 247 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 1119 4223
all 5017
all 5018
imp 5019 1143
imp 5020 89
imp 5021 89
imp 247 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5016 5030
all 5031
all 5032
imp 2832 5033
all 5034
spec 1160 584 1660
spec 5035 267 5036
spec 5002 112 5037
mp 4947 5038 1660
spec 4923 5 5039
spec 4881 1 5040
mp 3943 5041 1660
subst 4840 547 127 1660 5042
mp 4723 4811 5043
mp 4697 5044 1660
= 326 326
= 1413 2423
imp 5047 89
spec 5048 1 1660
mp 5046 5049 2521
intro 5050
subst 1272 326 17 5045 5051
mp 4673 1660 5052
intro 5053
gen 5054
mp 3945 4669 5055
intro 5056
dne 5057
mp 330 1660 5058
intro 5059
gen 5060
mp 131 1660 5061
intro 5062
dne 5063
intro 5064
intro 5065
intro 5066
gen 5067
gen 5068
gen 5069
gen 5070
gen 5071
mp 1217 4668 5072
intro 5073
imp 865 1100
all 5075
all 5076
imp 5077 981
imp 5078 89
imp 5079 89
imp 247 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
+ 762 861
= 169 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 1100
all 5094
all 5095
+ 584 633
s 5097
* 5098 5
s 5099
= 1125 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 1123
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
imp 5113 89
imp 5096 5114
imp 5115 89
imp 5116 89
imp 247 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5088 5125
all 5126
imp 1156 5127
all 5128
+ 591 0
= 169 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 1012
all 5135
all 5136
s 4571
+ 5138 1
+ 267 0
s 5140
* 5141 5
s 5142
= 5139 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 4571
= 17 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 5156 89
imp 5137 5157
imp 5158 89
imp 5159 89
imp 247 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 2268 5168
all 5169
ind 1156
+ 762 0
= 169 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 1100
all 5177
all 5178
+ 584 0
s 5180
* 5181 5
s 5182
= 737 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 112
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
imp 5196 89
imp 5179 5197
imp 5198 89
imp 5199 89
imp 247 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
= 1 69
= 70 17
imp 2230 965
spec 967 112 1660
spec 5211 1 5212
mp 2268 5213 1660
subst 2512 1 51 5214 2514
spec 53 5 1660
subst 5210 51 1 5215 5216
refl 59
law 5218
subst 5209 59 5 5217 5219
imp 583 1100
all 5221
all 5222
= 3467 4815
imp 5224 89
all 5225
imp 5226 89
+ 4820 267
= 17 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5235 89
imp 5223 5236
imp 5237 89
imp 5238 89
imp 247 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 17 0
= 1 3433
add0 17
law 5250
refl 5248
law 5252
subst 5249 5248 17 5251 5253
subst 5247 17 5248 5254 1660
subst 5208 5 59 5220 5255
intro 5256
gen 5257
mp 5170 5171 5258
= 5 4576
imp 5260 89
imp 1264 5261
imp 5262 89
imp 5263 89
all 5264
imp 2735 1250
all 5266
all 5267
= 737 2744
imp 5269 89
all 5270
imp 5271 89
+ 2749 112
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 89
imp 5268 5281
imp 5282 89
imp 5283 89
imp 247 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
= 5 2770
imp 5293 89
imp 1698 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5292 5299
imp 865 1529
all 5301
all 5302
imp 5303 981
imp 5304 89
imp 5305 89
imp 247 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
= 5 2888
imp 5315 89
imp 1620 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5314 5321
all 5322
spec 1053 127 1660
spec 5323 5 5324
spec 5300 1 5325
mp 5088 5326 1660
+ 795 1281
= 169 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 1250
all 5333
all 5334
+ 591 635
s 5336
* 5337 5
s 5338
= 3191 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 3189
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5335 5353
imp 5354 89
imp 5355 89
imp 247 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
+ 1234 1709
= 169 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 1529
all 5370
all 5371
s 5089
* 5373 5
s 5374
= 737 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 112
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
imp 5388 89
imp 5372 5389
imp 5390 89
imp 5391 89
imp 247 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
* 326 267
* 2423 584
= 5402 1
* 112 4576
* 127 922
= 5405 1413
subst 4005 5 4576 1660 4007
refl 5404
law 5408
subst 5406 4576 5 5407 5409
* 1 869
= 1 5405
= 5405 1
* 1043 267
* 4588 1
* 5 1413
= 5415 5416
spec 85 112 2898
spec 5417 267 5418
= 5402 2770
spec 3251 1 3252
refl 5401
law 5422
subst 5420 326 1043 5421 5423
= 1 5402
* 2423 1
* 127 59
= 5426 5427
spec 4615 1 4616
spec 5428 267 5429
subst 5425 5401 5404 5430 5423
subst 5413 5401 5414 5424 5431
subst 5413 5414 5411 5419 5432
subst 5412 5404 5411 5433 5409
subst 5403 5414 5411 5419 5424
subst 5403 5411 5404 5434 5435
subst 5403 5404 148 5410 5436
imp 583 1529
all 5438
all 5439
* 2944 795
s 5441
+ 5442 1
= 5443 4815
imp 5444 89
all 5445
imp 5446 89
+ 4820 5441
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 89
imp 5440 5456
imp 5457 89
imp 5458 89
imp 247 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
s 133
+ 127 168
+ 267 112
s 5470
= 5471 1
+ 17 127
+ 51 5473
+ 267 371
= 1 5475
= 5475 1
+ 51 17
+ 127 5478
+ 267 3390
= 5480 1
+ 51 133
+ 51 5470
= 5483 304
+ 1 267
= 1329 5485
spec 15 127 1660
spec 5486 17 5487
refl 5482
law 5489
subst 5484 133 5473 5488 5490
+ 267 304
+ 51 1329
= 5492 5493
+ 584 8
+ 5 1507
= 5495 5496
all 5497
spec 34 127 1660
spec 5498 51 5499
spec 5494 17 5500
subst 5481 5482 5474 5491 5501
= 5475 1329
= 371 1
+ 17 51
+ 1 112
= 113 5506
spec 15 17 1660
spec 5507 51 5508
= 1 3425
= 3425 1
s 5248
= 3434 193
refl 5512
law 5514
subst 5513 5248 17 5251 5515
addS 17 0
law 5517
subst 5511 5512 168 5516 5518
refl 5505
law 5520
subst 5510 5505 168 5519 5521
subst 5504 5505 5478 5509 5522
refl 5469
law 5524
subst 5503 168 5478 5523 5525
subst 5477 5479 5474 5502 5526
subst 5476 5469 5474 5527 5525
+ 5473 51
+ 112 267
+ 5530 51
= 5531 1
+ 17 3392
+ 112 304
+ 51 113
= 5534 5535
+ 127 8
+ 5 128
= 5537 5538
all 5539
spec 34 17 1660
spec 5540 51 5541
spec 5536 127 5542
+ 17 3430
+ 267 51
+ 112 5545
= 5546 113
spec 5486 51 5487
refl 5544
law 5549
subst 5547 3430 3392 5548 5550
+ 5530 1
+ 112 1329
= 5552 5553
+ 127 5
+ 5555 1
= 5556 5537
all 5557
spec 23 17 1660
spec 5558 127 5559
spec 5554 51 5560
subst 5532 5544 5533 5551 5561
subst 5532 5533 5474 5543 5562
s 5473
= 1 5531
+ 5473 0
s 5566
+ 5530 0
s 5568
= 5569 193
add0 5473
law 5571
refl 5567
law 5573
subst 5570 5566 5473 5572 5574
addS 5473 0
law 5576
subst 5532 5567 5564 5575 5577
refl 5529
law 5579
subst 5565 5529 5564 5578 5580
= 5471 193
refl 5468
law 5583
subst 5582 133 5473 5488 5584
subst 5472 5564 5529 5581 5585
subst 5472 5529 5474 5563 5586
subst 5472 5474 5469 5528 5587
+ 795 591
= 169 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 1250
all 5594
all 5595
+ 591 267
s 5597
* 5598 5
s 5599
= 4699 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 2876
= 17 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
imp 5613 89
imp 5596 5614
imp 5615 89
imp 5616 89
imp 247 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
+ 1234 762
= 169 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 1529
all 5631
all 5632
s 1115
* 5634 5
s 5635
= 737 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 112
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5633 5650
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
s 5626
= 169 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 1529
all 5667
all 5668
s 5634
* 5670 5
s 5671
= 2741 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 2739
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
imp 5685 89
imp 5669 5686
imp 5687 89
imp 5688 89
imp 247 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5661 5697
imp 865 1606
all 5699
all 5700
= 2793 874
imp 5702 89
all 5703
imp 5704 89
+ 879 2791
= 17 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5705 5711
imp 5712 89
imp 5713 89
imp 5701 5714
imp 5715 89
imp 5716 89
imp 247 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 3964 5725
all 5726
spec 902 267 1660
spec 5727 133 5728
spec 5698 326 5729
= 4851 5636
imp 5731 89
all 5732
imp 5733 89
+ 5641 4849
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5734 5740
imp 5741 89
imp 5742 89
imp 5633 5743
imp 5744 89
imp 5745 89
imp 247 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 1698 5754
spec 5755 1 1660
mp 1264 5756 1660
mp 5625 5730 5757
subst 5467 5468 5469 5588 5758
subst 5400 5401 148 5437 5759
intro 5760
mp 5260 1660 1660
intro 5762
intro 5763
mp 5262 1660 5764
intro 5765
dne 5766
mp 5260 5761 5767
intro 5768
mp 1264 1660 1660
intro 5770
intro 5771
mp 5262 1660 5772
intro 5773
dne 5774
mp 1264 5769 5775
intro 5776
mp 5263 5777 1660
mp 5364 1660 5778
intro 5779
gen 5780
mp 5265 5327 5781
intro 5782
dne 5783
intro 5784
gen 5785
intro 5786
gen 5787
mp 5129 5259 5788
intro 5789
gen 5790
gen 5791
gen 5792
mp 1161 5074 5793
intro 5794
imp 2735 1012
all 5796
all 5797
= 634 2744
imp 5799 89
all 5800
imp 5801 89
+ 2749 127
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
imp 5798 5811
imp 5812 89
imp 5813 89
imp 247 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5798 5281
imp 5823 89
imp 5824 89
imp 247 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 104
imp 5822 5834
all 5835
all 5836
imp 1082 5837
all 5838
= 634 234
imp 5840 89
all 5841
imp 5842 89
+ 239 127
= 17 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
imp 5851 89
imp 2295 5852
imp 5853 89
imp 5854 89
imp 247 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 2295 953
imp 5864 89
imp 5865 89
imp 247 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 104
imp 5863 5875
all 5876
all 5877
ind 1082
imp 2268 965
spec 967 17 1660
spec 5880 1 5881
mp 5874 5882 1660
subst 2512 1 51 5883 2514
spec 5880 5 5881
mp 5863 5885 1660
subst 2510 51 1 5884 5886
intro 5887
intro 5888
gen 5889
gen 5890
mp 5878 5879 5891
= 17 3250
imp 5893 89
imp 2103 5894
imp 5895 89
imp 5896 89
all 5897
imp 2666 1100
all 5899
all 5900
imp 5901 2686
imp 5902 89
imp 5903 89
imp 247 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 1308 5261
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5912 5917
imp 865 1250
all 5919
all 5920
imp 5921 981
imp 5922 89
imp 5923 89
imp 247 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 1543 5294
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5932 5937
all 5938
spec 1053 112 1660
spec 5939 17 5940
spec 5918 5 5941
mp 5822 5942 1660
= 17 4576
imp 5944 89
imp 1308 5945
imp 5946 89
imp 5947 89
all 5948
= 634 2672
imp 5950 89
all 5951
imp 5952 89
+ 2677 127
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 89
imp 5901 5962
imp 5963 89
imp 5964 89
imp 247 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 2611 1250
all 5974
all 5975
imp 5976 2631
imp 5977 89
imp 5978 89
imp 247 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 1736 5294
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5987 5992
spec 5323 112 5324
spec 5993 5 5994
mp 5973 5995 1660
= 112 17
= 127 1
* 17 584
= 5999 1
mp 5944 1660 1660
intro 6001
intro 6002
mp 5946 1660 6003
intro 6004
dne 6005
refl 17
law 6007
subst 1665 17 4576 6006 6008
= 5999 2770
imp 1280 3782
imp 6011 89
imp 6012 89
imp 247 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
= 3467 1711
imp 6022 89
all 6023
imp 6024 89
+ 1716 267
= 17 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 6033 89
imp 1708 6034
imp 6035 89
imp 6036 89
imp 247 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 1736 2510
imp 6045 6046
imp 1763 4767
imp 6048 89
imp 6049 89
imp 247 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 1791 104
imp 6058 6059
all 6060
spec 6061 5 1660
spec 6047 1 6062
= 112 268
imp 6064 89
imp 6021 6065
mp 6021 1660 1660
intro 6067
intro 6068
mp 6066 1660 6069
intro 6070
dne 6071
mp 6021 6063 6072
mp 1308 1660 1660
intro 6074
intro 6075
mp 5946 1660 6076
intro 6077
dne 6078
mp 1308 6073 6079
refl 268
law 6081
subst 6010 5 1 6080 6082
subst 6000 4576 17 6009 6083
mp 6064 1660 1660
intro 6085
intro 6086
mp 6066 1660 6087
intro 6088
dne 6089
subst 5998 268 17 6084 6090
mp 5997 1660 6091
intro 6092
gen 6093
mp 5949 5996 6094
intro 6095
dne 6096
mp 37 1660 6097
intro 6098
gen 6099
mp 5898 5943 6100
intro 6101
dne 6102
intro 6103
intro 6104
gen 6105
gen 6106
intro 6107
gen 6108
mp 5839 5892 6109
gen 6110
mp 1084 5795 6111
intro 6112
imp 5898 89
= 112 4576
imp 6115 89
imp 1308 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
* 635 17
s 6122
= 7 6123
imp 6124 89
all 6125
imp 6126 89
* 1 6123
+ 6128 5
= 112 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6127 6134
imp 6135 89
imp 6136 89
all 6137
= 267 259
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 257 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
all 6148
spec 408 5 1660
spec 6149 1 6150
spec 406 112 6151
= 127 2770
imp 6153 89
imp 1736 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
spec 6157 1 1660
= 127 240
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 238 6165
imp 6166 89
= 584 259
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 257 6172
imp 6173 89
= 584 1092
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 1091 6179
imp 6180 89
imp 6174 6181
imp 1165 6182
all 6183
all 6184
= 169 1170
imp 6186 89
all 6187
imp 6188 89
+ 1175 17
= 127 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6189 6195
imp 6196 89
imp 6197 89
imp 6185 6198
imp 6199 89
imp 6200 89
imp 6167 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
spec 1306 17 1660
= 232 2368
imp 6208 89
all 6209
imp 6210 89
* 1 2368
+ 6212 51
= 112 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
* 271 127
s 6221
= 999 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 997
= 267 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
imp 819 6235
imp 996 6236
all 6237
all 6238
imp 6239 6137
imp 6240 89
imp 6241 89
imp 6220 6242
imp 6243 89
spec 6204 5 1660
mp 6220 1660 1660
= 737 1709
imp 6247 89
all 6248
imp 6249 89
= 7 456
imp 6251 89
all 6252
imp 6253 89
* 1 456
+ 6255 5
= 584 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
s 371
* 6264 267
s 6265
= 1087 6266
imp 6267 89
all 6268
imp 6269 89
* 1 6266
+ 6271 1085
= 584 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6270 6277
imp 6278 89
imp 6263 6279
imp 6250 6280
* 271 584
s 6282
= 1237 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 1235
= 591 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 600 6296
imp 2611 6297
all 6298
spec 6299 5 1660
spec 6281 1 6300
= 1584 1281
imp 6302 89
all 6303
imp 6304 89
= 737 762
imp 6306 89
all 6307
imp 6308 89
= 2024 5
imp 6310 89
all 6311
imp 6312 89
imp 6313 2192
imp 6309 6314
= 634 17
imp 6316 89
all 6317
imp 6318 89
= 634 5
imp 6320 89
all 6321
imp 6322 89
imp 108 6323
imp 6319 6324
all 6325
spec 125 6 1660
spec 6326 584 6327
spec 6315 861 6328
mp 996 6329 1660
spec 102 584 1660
mp 6305 6330 6331
mp 2735 6301 6332
mp 819 6333 1660
intro 6334
intro 6335
gen 6336
gen 6337
mp 6239 1660 6338
mp 6136 6339 1660
intro 6340
mp 6241 6246 6341
intro 6342
mp 6244 6245 6343
intro 6344
mp 6206 6207 6345
intro 6346
mp 1308 1660 6347
* 2742 17
s 6349
= 924 6350
imp 6351 89
all 6352
imp 6353 89
* 1 6350
+ 6355 922
= 112 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6354 6361
imp 6362 89
= 634 6350
imp 6364 89
all 6365
imp 6366 89
+ 6355 127
= 112 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
* 2670 112
s 6376
= 3467 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 267
= 127 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
= 7 6377
imp 6391 89
all 6392
imp 6393 89
+ 6382 5
= 127 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 5998
imp 6390 6403
* 2615 127
s 6405
= 169 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 17
= 267 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
= 7 6406
imp 6420 89
all 6421
imp 6422 89
+ 6411 5
= 267 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 104
imp 6419 6432
all 6433
= 169 456
imp 6435 89
all 6436
imp 6437 89
+ 6255 17
= 584 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6263 104
imp 6446 6447
all 6448
all 6449
= 591 534
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 532 6455
imp 6456 89
= 591 689
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 688 6462
imp 6463 89
imp 6464 104
imp 6457 6465
all 6466
all 6467
all 6468
spec 702 17 1660
spec 6469 5 6470
spec 6450 633 6471
spec 6434 112 6472
spec 6404 4576 6473
mp 6375 6474 1660
= 3467 635
imp 6476 89
all 6477
imp 6478 89
= 3478 861
imp 6480 89
all 6481
imp 6482 89
* 861 112
s 6484
= 7 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 5
= 127 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
= 832 6377
imp 6499 89
all 6500
imp 6501 89
+ 6382 830
= 127 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6502 6508
imp 6509 89
imp 6498 6510
imp 6483 6511
imp 2735 6236
all 6513
spec 6514 127 1660
spec 6512 1 6515
spec 92 633 1660
mp 6479 6516 6517
mp 6136 6518 1660
mp 6363 6475 6519
mp 6115 6348 6520
intro 6521
mp 6118 6160 6522
intro 6523
mp 6159 1660 6524
intro 6525
gen 6526
mp 6138 6152 6527
intro 6528
dne 6529
intro 6530
mp 980 1660 1660
intro 6532
intro 6533
mp 982 1660 6534
intro 6535
dne 6536
mp 980 6531 6537
intro 6538
mp 868 1660 1660
intro 6540
intro 6541
mp 982 1660 6542
intro 6543
dne 6544
mp 868 6539 6545
intro 6546
mp 983 1660 1660
intro 6548
intro 6549
mp 985 1660 6550
intro 6551
dne 6552
mp 983 6547 6553
intro 6554
mp 247 1660 1660
intro 6556
intro 6557
mp 985 1660 6558
intro 6559
dne 6560
mp 247 6555 6561
intro 6562
mp 986 6563 1660
mp 6121 1660 6564
intro 6565
gen 6566
mp 988 1660 6567
intro 6568
dne 6569
mp 6114 1660 6570
intro 6571
gen 6572
mp 991 1660 6573
intro 6574
dne 6575
intro 6576
gen 6577
gen 6578
gen 6579
mp 1054 6113 6580
intro 6581
= 5 51
= 17 51
= 634 2368
imp 6585 89
all 6586
imp 6587 89
+ 6212 127
= 112 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
= 7 2368
imp 6597 89
all 6598
imp 6599 89
+ 6212 5
= 112 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6600 6606
imp 6607 89
= 112 1
imp 6608 6609
imp 6596 6610
= 169 2446
imp 6612 89
all 6613
imp 6614 89
* 1 2446
+ 6616 17
= 127 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
= 7 2446
imp 6625 89
all 6626
imp 6627 89
+ 6616 5
= 127 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
imp 6636 104
imp 6624 6637
all 6638
= 584 534
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 532 6644
imp 6645 89
= 584 689
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 688 6651
imp 6652 89
imp 6653 104
imp 6646 6654
all 6655
all 6656
all 6657
spec 702 5 1660
spec 6658 1 6659
spec 700 0 6660
spec 6639 17 6661
spec 6611 51 6662
mp 952 6663 1660
mp 247 6664 1660
intro 6665
mp 952 1660 1660
intro 6667
intro 6668
mp 954 1660 6669
intro 6670
dne 6671
mp 952 6666 6672
intro 6673
mp 940 1660 1660
intro 6675
intro 6676
mp 954 1660 6677
intro 6678
dne 6679
mp 940 6674 6680
intro 6681
mp 955 1660 1660
intro 6683
intro 6684
mp 957 1660 6685
intro 6686
dne 6687
mp 955 6682 6688
intro 6689
mp 957 1660 6558
intro 6691
dne 6692
mp 247 6690 6693
intro 6694
mp 958 6695 1660
mp 6584 1660 6696
intro 6697
gen 6698
mp 960 1660 6699
intro 6700
dne 6701
mp 6583 1660 6702
intro 6703
gen 6704
mp 963 1660 6705
intro 6706
dne 6707
intro 6708
gen 6709
gen 6710
mp 968 6582 6711
intro 6712
= 1268 112
imp 6714 89
all 6715
imp 6716 89
= 5427 17
spec 6715 59 1660
* 267 69
= 6720 1
* 2433 5
= 6722 1
= 6722 64
refl 5426
law 6725
subst 6724 2423 112 1660 6726
subst 6723 326 17 1660 6727
= 1 6722
* 2433 1
* 267 70
= 6730 6731
* 2470 1
* 584 59
= 6733 6734
all 6735
spec 86 127 1660
spec 6736 5 6737
spec 6732 1 6738
subst 6729 5426 5427 6739 6726
subst 6721 5426 17 6728 6740
mp 6718 6719 6741
intro 6742
mp 6717 1660 6743
intro 6744
gen 6745
mp 329 1660 6746
intro 6747
dne 6748
mp 4373 1660 6749
intro 6750
gen 6751
mp 329 1660 6752
intro 6753
dne 6754
intro 6755
intro 6756
gen 6757
gen 6758
gen 6759
mp 921 6713 6760
intro 6761
imp 992 89
all 6763
imp 6764 89
imp 906 6765
all 6766
imp 964 89
all 6768
imp 6769 89
ind 906
spec 6768 51 1660
spec 302 1 1660
mp 302 6772 6773
intro 6774
mp 6770 6771 6775
imp 5833 89
all 6777
imp 6778 89
spec 6777 1364 1660
* 112 584
s 6781
+ 6782 1
= 6783 2744
imp 6784 89
all 6785
imp 6786 89
+ 2749 6781
= 17 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 89
imp 5798 6796
imp 6797 89
imp 6798 89
imp 247 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 1042 6807
* 112 591
s 6809
+ 6810 1
= 6811 874
imp 6812 89
all 6813
imp 6814 89
+ 879 6809
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 89
imp 5077 6824
imp 6825 89
imp 6826 89
imp 247 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 1114 6835
all 6836
spec 902 17 1660
spec 6837 5 6838
spec 6808 1 6839
mp 860 6840 1660
mp 899 6780 6841
intro 6842
mp 6779 1660 6843
intro 6844
gen 6845
mp 905 1660 6846
intro 6847
dne 6848
intro 6849
gen 6850
mp 6767 6776 6851
gen 6852
mp 908 6762 6853
intro 6854
* 127 584
s 6856
+ 6857 1
= 6858 2744
imp 6859 89
all 6860
imp 6861 89
+ 2749 6856
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
imp 6870 89
imp 5798 6871
imp 6872 89
imp 6873 89
imp 247 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
* 267 591
s 6883
+ 6884 1
= 6885 2672
imp 6886 89
all 6887
imp 6888 89
+ 2677 6883
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 5901 6898
imp 6899 89
imp 6900 89
imp 247 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
= 7 453
imp 6910 89
all 6911
imp 6912 89
* 1 453
+ 6914 5
= 584 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
imp 6922 266
imp 2666 6923
all 6924
all 6925
imp 6926 89
imp 6897 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 600 266
imp 2611 6935
all 6936
all 6937
imp 6938 89
imp 2630 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
= 795 764
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 761 6952
imp 6953 89
imp 6954 266
imp 755 6955
all 6956
all 6957
imp 6958 89
imp 751 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
all 6967
all 6968
spec 787 5 1660
spec 6969 1 6970
spec 785 371 6971
spec 6947 3243 6972
* 584 762
s 6974
+ 6975 1
= 6976 2617
imp 6977 89
all 6978
imp 6979 89
+ 2622 6974
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 89
imp 5976 6989
imp 6990 89
imp 6991 89
imp 247 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 4130 1529
all 7001
all 7002
* 591 795
s 7004
+ 7005 1
= 7006 4136
imp 7007 89
all 7008
imp 7009 89
+ 4141 7004
= 17 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7018 89
imp 7003 7019
imp 7020 89
imp 7021 89
imp 247 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
= 112 240
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 238 7035
imp 7036 89
= 267 1242
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 1241 7042
imp 7043 89
imp 6145 7044
imp 2611 7045
all 7046
all 7047
= 112 6981
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 6980 7053
imp 7054 89
imp 7055 89
imp 7048 7056
imp 7057 89
imp 7058 89
imp 7037 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
spec 7028 5 1660
spec 7062 1 1660
= 232 2446
imp 7067 89
all 7068
imp 7069 89
+ 6616 51
= 127 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7070 7076
imp 7077 89
= 304 861
imp 7079 89
all 7080
imp 7081 89
= 304 1281
imp 7083 89
all 7084
imp 7085 89
* 51 127
s 7087
= 7 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 5
= 267 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
imp 7101 6608
imp 7086 7102
spec 6925 0 1660
spec 7103 51 7104
spec 308 267 1660
mp 7082 7105 7106
mp 7078 7107 1660
mp 247 1660 7108
= 5 591
imp 7110 89
* 271 267
s 7112
= 1087 7113
imp 7114 89
all 7115
imp 7116 89
* 1 7113
+ 7118 1085
= 584 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7117 7124
imp 7125 89
+ 271 1
= 7127 1709
imp 7128 89
all 7129
imp 7130 89
+ 6264 1
= 7132 1764
imp 7133 89
all 7134
imp 7135 89
* 6264 584
s 7137
= 7 7138
imp 7139 89
all 7140
imp 7141 89
* 1 7138
+ 7143 5
= 591 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7142 7149
imp 7150 89
* 6264 127
s 7152
= 7 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 5
= 267 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
imp 7151 7166
imp 7136 7167
* 1 762
imp 771 6922
imp 4130 7170
all 7171
spec 7172 6 1660
spec 7168 7169 7173
= 7132 6
imp 7175 89
all 7176
imp 7177 89
imp 2192 7178
spec 175 6 1660
spec 7179 591 7180
mp 1165 7181 1660
mp 7131 7174 7182
= 737 795
imp 7184 89
all 7185
imp 7186 89
* 371 584
s 7188
= 7 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 5
= 591 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
= 1237 7138
imp 7203 89
all 7204
imp 7205 89
+ 7143 1235
= 591 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7202 7214
imp 7187 7215
* 271 591
s 7217
= 1516 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 1514
= 762 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 771 7231
imp 1705 7232
all 7233
spec 7234 5 1660
spec 7216 1 7235
mp 1165 7236 1660
all 7172
imp 4170 805
all 7239
all 7240
= 737 1764
imp 7242 89
all 7243
imp 7244 89
imp 696 7202
imp 7245 7246
imp 7241 7247
s 1590
= 169 7249
imp 7250 89
all 7251
imp 7252 89
* 168 795
s 7254
= 7 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 5
= 1234 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 7268 771
imp 7253 7269
all 7270
all 7271
imp 6922 771
imp 4130 7273
imp 7272 7274
all 7275
* 168 1234
s 7277
= 7 7278
imp 7279 89
all 7280
imp 7281 89
* 1 7278
+ 7283 5
= 1513 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7282 7289
imp 7290 89
imp 7291 804
imp 583 7292
all 7293
all 7294
imp 600 804
imp 812 7296
imp 7295 7297
all 7298
all 7299
* 168 1513
s 7301
= 7 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 5
= 1590 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
= 1234 593
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 590 7320
imp 7321 89
imp 7315 7322
imp 583 7323
all 7324
all 7325
= 762 715
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 713 7331
imp 7332 89
imp 7333 7268
imp 812 7334
imp 7326 7335
all 7336
all 7337
all 7338
* 168 1590
s 7340
= 7 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 5
= 1816 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
imp 7354 600
imp 583 7355
all 7356
all 7357
imp 819 7291
imp 812 7359
imp 7358 7360
all 7361
all 7362
all 7363
all 7364
= 1911 797
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 794 7370
imp 7371 89
imp 7372 600
imp 583 7373
all 7374
all 7375
= 1590 593
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 590 7381
imp 7382 89
imp 819 7383
imp 812 7384
imp 7376 7385
all 7386
all 7387
all 7388
all 7389
all 7390
spec 828 267 1660
spec 7391 127 7392
spec 7365 112 7393
spec 7339 17 7394
spec 7300 1281 7395
spec 7276 5 7396
spec 7248 1 7397
mp 7238 7398 1660
mp 2666 7399 1660
mp 266 7400 1660
mp 6922 7237 7401
mp 7126 7183 7402
intro 7403
= 25 762
imp 7405 89
all 7406
imp 7407 89
imp 2510 89
imp 7409 2192
imp 121 7410
spec 210 5 1660
spec 7411 591 7412
spec 3145 591 3146
mp 2666 7414 1660
mp 7408 7413 7415
mp 7111 7416 1660
mp 1165 7404 7417
mp 1099 1660 7418
intro 7419
* 17 1234
s 7421
+ 7422 1
s 6
* 7424 127
s 7425
= 7423 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 7421
= 267 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
subst 4005 5 591 1660 4007
* 4174 127
s 7441
= 1237 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 1235
= 267 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
* 1709 112
s 7456
= 7 7457
imp 7458 89
all 7459
imp 7460 89
* 1 7457
+ 7462 5
= 127 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7461 7468
imp 7469 89
= 3492 7457
imp 7471 89
all 7472
imp 7473 89
+ 7462 591
= 127 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
+ 1709 1
* 1764 127
s 7484
= 7483 7485
imp 7486 89
all 7487
imp 7488 89
* 1 7485
+ 7490 762
= 267 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7489 7496
imp 7497 89
= 7 7485
imp 7499 89
all 7500
imp 7501 89
+ 7490 5
= 267 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
= 591 1
imp 7510 7511
imp 7498 7512
* 1862 267
s 7514
= 169 7515
imp 7516 89
all 7517
imp 7518 89
* 1 7515
+ 7520 17
= 584 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7519 7526
imp 7527 89
= 7 7515
imp 7529 89
all 7530
imp 7531 89
+ 7520 5
= 584 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 104
imp 7528 7541
all 7542
= 169 7189
imp 7544 89
all 7545
imp 7546 89
+ 7194 17
= 591 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7202 104
imp 7555 7556
all 7557
all 7558
= 762 534
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 532 7564
imp 7565 89
= 762 689
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 688 7571
imp 7572 89
imp 7573 104
imp 7566 7574
all 7575
all 7576
all 7577
spec 702 112 1660
spec 7578 17 7579
spec 7559 591 7580
spec 7543 584 7581
spec 7513 1 7582
* 1709 267
s 7584
= 3492 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 591
= 584 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
= 7483 1709
imp 7599 89
all 7600
imp 7601 89
+ 1764 1
= 7603 1764
imp 7604 89
all 7605
imp 7606 89
* 1764 584
s 7608
= 7 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 5
= 591 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
imp 7622 7510
imp 7607 7623
spec 7172 591 1660
spec 7624 584 7625
spec 92 1281 1660
mp 7602 7626 7627
mp 7598 7628 1660
mp 7482 7583 7629
= 169 497
imp 7631 89
all 7632
imp 7633 89
* 1 497
+ 7635 17
= 267 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
subst 7643 5 591 1660 1660
mp 7470 7630 7644
subst 7455 584 1 7645 1660
subst 7439 591 5 7440 7646
mp 1099 1660 7647
intro 7648
mp 7111 7420 7649
intro 7650
dne 7651
intro 7652
intro 7653
gen 7654
gen 7655
mp 5901 1660 7656
mp 6897 7657 1660
intro 7658
mp 6900 7109 7659
intro 7660
mp 6903 7066 7661
intro 7662
mp 7064 7065 7663
intro 7664
intro 7665
mp 6926 1660 1660
intro 7667
intro 7668
mp 6928 1660 7669
intro 7670
dne 7671
mp 6926 7666 7672
intro 7673
mp 6897 1660 1660
intro 7675
intro 7676
mp 6928 1660 7677
intro 7678
dne 7679
mp 6897 7674 7680
intro 7681
mp 6929 7682 1660
mp 7030 1660 7683
intro 7684
gen 7685
mp 6931 1660 7686
intro 7687
dne 7688
mp 7000 1660 7689
intro 7690
gen 7691
mp 6934 6973 7692
intro 7693
dne 7694
intro 7695
mp 751 1660 1660
intro 7697
intro 7698
mp 850 1660 7699
intro 7700
dne 7701
mp 751 7696 7702
intro 7703
mp 848 1660 1660
intro 7705
intro 7706
mp 850 1660 7707
intro 7708
dne 7709
mp 848 7704 7710
intro 7711
mp 851 1660 1660
intro 7713
intro 7714
mp 853 1660 7715
intro 7716
dne 7717
mp 851 7712 7718
intro 7719
mp 853 1660 6558
intro 7721
dne 7722
mp 247 7720 7723
intro 7724
mp 854 7725 1660
mp 6909 1660 7726
intro 7727
gen 7728
mp 856 1660 7729
intro 7730
dne 7731
mp 6882 1660 7732
intro 7733
gen 7734
mp 859 1660 7735
intro 7736
dne 7737
intro 7738
gen 7739
gen 7740
gen 7741
mp 903 6855 7742
intro 7743
* 371 591
s 7745
= 7 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 5
= 762 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 89
all 7760
imp 804 89
all 7762
imp 7763 89
= 1234 259
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 257 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
all 7774
spec 408 584 1660
spec 7775 267 7776
spec 7764 5 7777
= 169 7746
imp 7779 89
all 7780
imp 7781 89
+ 7751 17
= 762 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7782 7788
imp 7789 89
* 633 762
s 7791
= 7 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 5
= 795 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
* 633 584
s 7806
= 169 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 17
= 591 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
= 7 7807
imp 7821 89
all 7822
imp 7823 89
+ 7812 5
= 591 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
imp 7832 104
imp 7820 7833
* 635 591
s 7835
= 169 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 17
= 762 7842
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
= 762 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 104
imp 7849 7862
all 7863
* 371 762
s 7865
= 169 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 17
= 795 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
= 7 7866
imp 7880 89
all 7881
imp 7882 89
+ 7871 5
= 795 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
imp 7891 104
imp 7879 7892
all 7893
all 7894
= 1234 534
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 532 7900
imp 7901 89
= 1234 689
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 688 7907
imp 7908 89
imp 7909 104
imp 7902 7910
all 7911
all 7912
all 7913
spec 702 267 1660
spec 7914 127 7915
spec 7895 17 7916
spec 7864 1 7917
spec 7834 5 7918
= 737 127
imp 7920 89
all 7921
imp 7922 89
= 634 267
imp 7924 89
all 7925
imp 7926 89
imp 7805 7832
imp 7927 7928
imp 755 7269
all 7930
spec 7931 17 1660
spec 7929 1 7932
mp 7923 7933 1660
mp 7759 7934 1660
mp 6263 7919 7935
mp 6446 7936 1660
subst 7805 1 5 7937 1660
mp 7790 1660 7938
intro 7939
gen 7940
mp 7761 7778 7941
intro 7942
dne 7943
intro 7944
intro 7945
intro 7946
gen 7947
gen 7948
gen 7949
gen 7950
gen 7951
gen 7952
gen 7953
mp 829 7744 7954
intro 7955
imp 436 356
imp 317 7957
all 7958
+ 267 17
+ 7960 1
= 7961 5
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
imp 7968 89
imp 317 7969
imp 7970 89
imp 7971 89
all 7972
+ 584 112
+ 7974 1
= 7975 5
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 359 7980
imp 7981 89
imp 7982 89
imp 317 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
spec 369 113 1660
spec 7988 5 7989
imp 804 266
imp 996 7991
all 7992
all 7993
imp 7994 89
imp 1066 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 771 722
imp 755 8004
all 8005
all 8006
imp 8007 89
all 8008
= 8 267
imp 8010 89
all 8011
imp 8012 89
imp 8013 356
imp 317 8014
all 8015
= 1507 5
imp 8017 89
all 8018
imp 8019 89
imp 804 722
imp 996 8021
all 8022
all 8023
imp 8024 89
all 8025
imp 8026 89
imp 8020 8027
imp 8016 8028
imp 317 8029
imp 7268 722
imp 583 8031
all 8032
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 4271 8037
imp 359 8038
imp 317 8039
all 8040
= 1513 593
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 590 8046
imp 8047 89
imp 8048 722
imp 583 8049
all 8050
all 8051
imp 8052 89
all 8053
imp 8054 89
imp 6313 8055
imp 359 8056
imp 317 8057
all 8058
all 8059
spec 735 127 1660
spec 8060 112 8061
spec 8041 17 8062
spec 8030 1 8063
mp 317 8064 1660
mp 7959 8065 1660
= 1329 7960
imp 8067 89
all 8068
imp 8069 89
= 1507 7974
imp 8071 89
all 8072
imp 8073 89
imp 7979 8020
imp 8074 8075
imp 108 4271
imp 1895 8077
all 8078
spec 125 127 1660
spec 8079 5555 8080
spec 8076 1 8081
= 5555 5555
spec 8068 5 1660
refl 5555
law 8085
mp 8083 8084 8086
intro 8087
mp 8070 8082 8088
mp 7965 8089 1660
mp 2121 8066 8090
= 3467 1170
imp 8092 89
all 8093
imp 8094 89
+ 1175 267
= 17 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8095 8101
imp 8102 89
imp 7268 266
imp 1165 8104
all 8105
all 8106
imp 8107 89
imp 8103 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
s 3173
= 634 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 127
= 5 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
= 127 6915
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 6913 8135
imp 8136 89
= 112 6915
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 6913 8142
imp 8143 89
imp 8137 8144
imp 996 8145
all 8146
all 8147
imp 8148 89
imp 8130 8149
imp 8150 89
imp 8151 89
all 8152
imp 8013 488
imp 317 8154
all 8155
= 8 584
imp 8157 89
all 8158
imp 8159 89
imp 8160 569
imp 317 8161
all 8162
* 861 127
s 8164
= 169 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 17
= 5 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
= 267 593
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 590 8183
imp 8184 89
imp 8185 607
imp 1165 8186
all 8187
all 8188
imp 8189 89
imp 8178 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 352 8195
imp 8163 8196
imp 565 8197
imp 352 440
imp 317 8199
all 8200
= 5 6439
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 6438 8206
imp 8207 89
= 584 764
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 761 8213
imp 8214 89
= 112 764
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 761 8220
imp 8221 89
imp 8215 8222
imp 583 8223
all 8224
all 8225
imp 8226 89
imp 8208 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 436 8232
imp 8201 8233
imp 432 8234
all 8235
spec 623 1 1660
spec 622 5 8237
spec 8236 112 8238
spec 8198 17 8239
mp 313 8240 1660
mp 8156 8241 1660
= 7975 17
imp 8243 89
all 8244
imp 8245 89
= 113 7974
imp 8247 89
all 8248
imp 8249 89
+ 591 127
= 128 8251
imp 8252 89
all 8253
imp 8254 89
+ 8251 1
= 8256 5
imp 8257 89
all 8258
imp 8259 89
imp 8260 707
imp 8255 8261
= 1329 17
imp 8263 89
all 8264
imp 8265 89
imp 108 2121
imp 8266 8267
all 8268
spec 125 17 1660
spec 8269 7960 8270
spec 8262 5 8271
+ 17 267
= 8273 7960
spec 8248 267 1660
spec 5507 267 5508
mp 8274 8275 8276
intro 8277
mp 8250 8272 8278
mp 8246 8279 1660
mp 117 8242 8280
= 3478 1283
imp 8282 89
all 8283
imp 8284 89
+ 1288 584
= 17 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 7291 266
imp 1277 8294
all 8295
all 8296
imp 8297 89
imp 8293 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
spec 8304 1 1660
imp 804 8144
imp 996 8308
all 8309
all 8310
imp 8311 89
imp 8130 8312
imp 8313 89
spec 8111 17 1660
mp 8130 1660 1660
= 267 7195
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 7193 8321
imp 8322 89
= 127 7195
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 7193 8328
imp 8329 89
imp 8323 8330
imp 6309 8331
= 267 764
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 761 8337
imp 8338 89
imp 8215 8339
imp 1277 8340
all 8341
spec 8342 5 1660
spec 8332 1 8343
mp 996 8344 1660
* 371 795
s 8346
= 7 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 5
= 1234 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
imp 8360 8323
imp 6309 8361
imp 7291 8215
imp 1277 8363
all 8364
spec 8365 5 1660
spec 8362 1 8366
mp 996 8367 1660
mp 804 8368 1660
mp 8137 8345 8369
intro 8370
intro 8371
gen 8372
gen 8373
mp 8311 8316 8374
intro 8375
mp 8314 8315 8376
intro 8377
mp 8113 8307 8378
intro 8379
intro 8380
mp 8148 1660 1660
intro 8382
intro 8383
mp 8150 1660 8384
intro 8385
dne 8386
mp 8148 8381 8387
intro 8388
intro 8316
intro 8390
mp 8150 1660 8391
intro 8392
dne 8393
mp 8130 8389 8394
intro 8395
mp 8151 8396 1660
mp 8306 1660 8397
intro 8398
gen 8399
mp 8153 8281 8400
intro 8401
dne 8402
mp 8116 1660 8403
intro 8404
gen 8405
mp 8009 8091 8406
intro 8407
dne 8408
intro 8409
mp 7965 1660 1660
intro 8411
intro 8412
mp 7967 1660 8413
intro 8414
dne 8415
mp 7965 8410 8416
intro 8417
mp 7959 1660 1660
intro 8419
intro 8420
mp 7967 1660 8421
intro 8422
dne 8423
mp 7959 8418 8424
intro 8425
mp 7968 1660 1660
intro 8427
intro 8428
mp 7970 1660 8429
intro 8430
dne 8431
mp 7968 8426 8432
intro 8433
mp 317 1660 1660
intro 8435
intro 8436
mp 7970 1660 8437
intro 8438
dne 8439
mp 317 8434 8440
intro 8441
mp 7971 8442 1660
mp 8003 1660 8443
intro 8444
gen 8445
mp 7973 7990 8446
intro 8447
dne 8448
gen 8449
gen 8450
gen 8451
gen 8452
mp 788 7956 8453
intro 8454
= 169 127
imp 8456 89
all 8457
imp 8458 89
imp 771 8144
imp 8459 8460
all 8461
all 8462
imp 8463 89
all 8464
imp 8465 89
imp 352 8466
all 8467
= 25 17
imp 8469 89
all 8470
imp 8471 89
spec 8467 5 1660
spec 92 5 1660
mp 8472 8473 8474
intro 8475
= 169 633
imp 8477 89
all 8478
imp 8479 89
imp 8480 8460
all 8481
all 8482
imp 8483 89
all 8484
imp 8485 89
imp 495 8486
imp 8467 8487
all 8488
= 2 17
imp 8490 89
all 8491
imp 8492 89
imp 251 723
all 8494
all 8495
imp 8496 89
all 8497
imp 8498 89
imp 8493 8499
ind 8467
= 0 259
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 257 8506
imp 8507 89
imp 6922 8508
imp 251 8509
all 8510
all 8511
spec 8497 0 1660
= 169 17
imp 8514 89
all 8515
imp 8516 89
spec 181 5 1660
= 737 0
imp 8519 89
all 8520
imp 8521 89
imp 97 2192
imp 8522 8523
spec 6326 0 6327
spec 8524 5 8525
mp 251 8526 1660
spec 97 5 1660
mp 8493 8527 8528
mp 8517 8518 8529
intro 8530
dne 8531
intro 8532
intro 8533
gen 8534
gen 8535
mp 8512 8513 8536
intro 8537
intro 8538
mp 8500 8501 8539
mp 352 1660 1660
= 169 635
imp 8542 89
all 8543
imp 8544 89
imp 804 607
imp 8545 8546
all 8547
all 8548
imp 8549 89
all 8550
imp 8551 89
imp 7202 89
all 8553
imp 771 89
all 8555
imp 8556 89
= 795 259
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 257 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
all 8567
spec 408 267 1660
spec 8568 127 8569
spec 8557 5 8570
imp 7268 8222
imp 865 8572
all 8573
all 8574
imp 8575 89
all 8576
imp 8577 89
* 633 267
s 8579
= 169 8580
imp 8581 89
all 8582
imp 8583 89
* 1 8580
+ 8585 17
= 5 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8584 8591
imp 8592 89
imp 8339 8222
imp 755 8594
all 8595
all 8596
imp 8597 89
imp 8593 8598
imp 8599 89
imp 8600 89
all 8601
= 304 267
imp 8603 89
all 8604
imp 8605 89
imp 8013 1795
imp 317 8607
all 8608
* 635 584
s 8610
= 169 8611
imp 8612 89
all 8613
imp 8614 89
* 1 8611
+ 8616 17
= 5 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8615 8622
imp 8623 89
= 584 797
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 794 8629
imp 8630 89
= 112 797
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 794 8636
imp 8637 89
imp 8631 8638
imp 996 8639
all 8640
all 8641
imp 8642 89
imp 8624 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8013 8648
imp 8609 8649
imp 8606 8650
= 304 584
imp 8652 89
all 8653
imp 8654 89
= 59 591
imp 8656 89
all 8657
imp 8658 89
imp 352 8659
imp 317 8660
all 8661
= 5 7783
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 7782 8667
imp 8668 89
= 591 7261
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 7259 8674
imp 8675 89
= 112 7261
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 7259 8681
imp 8682 89
imp 8676 8683
imp 583 8684
all 8685
all 8686
imp 8687 89
imp 8669 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8160 8693
imp 8662 8694
imp 8655 8695
all 8696
= 762 593
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 590 8702
imp 8703 89
imp 8704 607
imp 583 8705
all 8706
all 8707
imp 8708 89
imp 579 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 352 8714
imp 572 8715
imp 565 8716
all 8717
all 8718
spec 623 5 1660
spec 8719 112 8720
spec 8697 17 8721
spec 8651 1 8722
mp 432 8723 1660
= 8 591
imp 8725 89
all 8726
imp 8727 89
imp 8728 1795
imp 317 8729
spec 8730 1 1660
mp 317 8731 1660
= 128 584
imp 8733 89
all 8734
imp 8735 89
= 25 267
imp 8737 89
all 8738
imp 8739 89
imp 2121 108
imp 8740 8741
spec 125 1 1660
spec 124 112 8743
spec 8742 267 8744
mp 436 8745 1660
mp 8736 8746 1660
mp 8160 8732 8747
intro 8748
intro 8749
gen 8750
mp 443 8724 8751
= 1584 127
imp 8753 89
all 8754
imp 8755 89
imp 6313 108
imp 7408 8757
spec 124 584 8743
spec 8758 112 8759
* 633 591
s 8761
= 7 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 5
= 762 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
= 8 762
imp 8776 89
all 8777
imp 8778 89
imp 8775 8779
= 8 795
imp 8781 89
all 8782
imp 8783 89
imp 804 8784
all 8785
= 8 1234
imp 8787 89
all 8788
imp 8789 89
imp 7771 8790
all 8791
all 8792
spec 628 584 1660
spec 8793 267 8794
spec 8786 17 8795
spec 8780 1 8796
mp 7202 8797 1660
mp 8728 8760 8798
mp 8756 8799 1660
mp 436 8752 8800
imp 7291 8638
imp 2735 8802
all 8803
all 8804
imp 8805 89
all 8806
imp 8807 89
spec 8806 1 1660
= 5 267
imp 8810 89
= 737 591
imp 8812 89
all 8813
imp 8814 89
= 584 7884
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 7883 8820
imp 8821 89
= 127 7884
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 7883 8827
imp 8828 89
imp 8822 8829
imp 8815 8830
= 267 7261
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 7259 8836
imp 8837 89
imp 8676 8838
imp 1165 8839
all 8840
spec 8841 5 1660
spec 8831 1 8842
mp 755 8843 1660
* 371 1234
s 8845
= 7 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 5
= 1513 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
imp 8859 8822
imp 8815 8860
imp 7315 8676
imp 1165 8862
all 8863
spec 8864 5 1660
spec 8861 1 8865
mp 755 8866 1660
mp 7268 8867 1660
mp 8339 8844 8868
intro 8869
= 25 584
imp 8871 89
all 8872
imp 8873 89
spec 7411 267 7412
spec 3145 267 3146
mp 865 8876 1660
mp 8874 8875 8877
mp 8811 8878 1660
mp 755 8870 8879
mp 8222 1660 8880
intro 8881
* 6 762
s 8883
= 169 8884
imp 8885 89
all 8886
imp 8887 89
* 1 8884
+ 8889 17
= 127 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8888 8895
imp 8896 89
subst 4005 5 267 1660 4007
* 861 795
s 8899
= 7 8900
imp 8901 89
all 8902
imp 8903 89
* 1 8900
+ 8905 5
= 1234 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8904 8911
imp 8912 89
* 1281 762
s 8914
= 7 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 5
= 127 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
= 634 8900
imp 8929 89
all 8930
imp 8931 89
+ 8905 127
= 1234 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
* 1281 1234
s 8941
= 3467 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 267
= 1513 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
= 7 8942
imp 8956 89
all 8957
imp 8958 89
+ 8947 5
= 1513 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 8967 5998
imp 8955 8968
* 1709 1513
s 8970
= 169 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 17
= 1590 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
= 7 8971
imp 8985 89
all 8986
imp 8987 89
+ 8976 5
= 1590 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8988 8994
imp 8995 89
imp 8996 104
imp 8984 8997
all 8998
* 371 1590
s 9000
= 169 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 17
= 1816 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
= 7 9001
imp 9015 89
all 9016
imp 9017 89
+ 9006 5
= 1816 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 9026 104
imp 9014 9027
all 9028
all 9029
= 1911 534
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 532 9035
imp 9036 89
= 1911 689
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 688 9042
imp 9043 89
imp 9044 104
imp 9037 9045
all 9046
all 9047
all 9048
spec 702 795 1660
spec 9049 762 9050
spec 9030 267 9051
spec 8999 112 9052
spec 8969 1 9053
mp 8940 9054 1660
mp 8913 9055 1660
subst 8928 112 1 9056 1660
intro 9057
* 6 1234
s 9059
= 169 9060
imp 9061 89
all 9062
imp 9063 89
* 1 9060
+ 9065 17
= 1513 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
= 1 584
refl 267
law 9075
subst 9074 267 5 8898 9076
subst 9073 5 267 9077 1660
mp 8913 9058 9078
subst 8897 267 5 8898 9079
mp 8222 1660 9080
intro 9081
mp 8811 8882 9082
intro 9083
dne 9084
intro 9085
intro 9086
gen 9087
gen 9088
mp 8575 8809 9089
intro 9090
intro 9091
mp 8597 1660 1660
intro 9093
intro 9094
mp 8599 1660 9095
intro 9096
dne 9097
mp 8597 9092 9098
intro 9099
mp 8593 1660 1660
intro 9101
intro 9102
mp 8599 1660 9103
intro 9104
dne 9105
mp 8593 9100 9106
intro 9107
mp 8600 9108 1660
mp 8808 1660 9109
intro 9110
gen 9111
mp 8602 8801 9112
intro 9113
dne 9114
mp 8578 1660 9115
intro 9116
gen 9117
mp 8554 8571 9118
intro 9119
dne 9120
mp 8552 1660 9121
intro 9122
gen 9123
mp 8465 8541 9124
intro 9125
dne 9126
intro 9127
= 25 168
imp 9129 89
all 9130
imp 9131 89
imp 186 108
imp 9132 9133
spec 124 193 8743
spec 9134 17 9135
spec 102 1 1660
mp 102 9136 9137
mp 495 9138 1660
mp 352 9128 9139
intro 9140
intro 9141
gen 9142
mp 8489 8540 9143
mp 8468 8476 9144
intro 9145
intro 9146
intro 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 736 8455 9152
intro 9153
+ 542 5
= 9155 267
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 688 9160
imp 9161 89
+ 542 17
= 9163 267
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 532 9168
imp 9169 89
= 737 8580
imp 9171 89
all 9172
imp 9173 89
* 8580 1
+ 9175 112
= 9176 584
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
= 7 8580
imp 9184 89
all 9185
imp 9186 89
+ 9175 5
= 9188 584
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
imp 9195 2510
imp 9183 9196
* 8611 1
+ 9198 17
= 9199 591
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 8615 9204
imp 9205 89
= 7 8611
imp 9207 89
all 9208
imp 9209 89
+ 9198 5
= 9211 591
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9210 9216
imp 9217 89
imp 9218 104
imp 9206 9219
all 9220
= 659 762
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 658 9226
imp 9227 89
= 377 762
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 375 9233
imp 9234 89
imp 9235 104
imp 9228 9236
all 9237
all 9238
spec 678 127 1660
spec 9239 252 9240
spec 9221 5 9241
spec 9197 1 9242
+ 8585 5
= 584 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9187 9249
imp 9250 89
imp 9251 9195
* 586 1
+ 9253 5
= 9254 591
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 590 9259
imp 9260 89
imp 600 9261
all 9262
= 762 259
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 257 9268
imp 9269 89
= 391 762
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 257 9275
imp 9276 89
imp 9270 9277
all 9278
all 9279
spec 683 127 1660
spec 9280 112 9281
spec 9263 17 9282
spec 9252 5 9283
mp 541 9284 1660
mp 9170 9243 9285
spec 9252 1 9283
mp 696 9287 1660
mp 9162 9286 9288
intro 9289
intro 9290
gen 9291
gen 9292
gen 9293
gen 9294
gen 9295
mp 703 9154 9296
intro 9297
mp 257 1660 1660
intro 9299
intro 9300
mp 265 1660 9301
intro 9302
dne 9303
mp 257 1660 9304
mp 263 1660 1660
intro 9306
intro 9307
mp 265 1660 9308
intro 9309
dne 9310
spec 9165 1 1660
* 500 5
+ 9313 17
= 9314 1
= 1 267
refl 127
law 9317
subst 9316 127 259 1660 9318
= 9314 42
= 542 533
spec 66 253 1660
spec 9321 1 9322
refl 391
law 9324
subst 9320 390 258 9323 9325
subst 9315 259 127 9319 9326
mp 392 9312 9327
intro 9328
mp 9167 1660 9329
intro 9330
gen 9331
mp 262 9311 9332
intro 9333
dne 9334
mp 395 9305 9335
intro 9336
intro 9337
gen 9338
gen 9339
gen 9340
gen 9341
mp 684 9298 9342
intro 9343
imp 645 89
all 9345
+ 640 17
= 641 9347
= 3426 5506
= 127 112
imp 9349 9350
= 5485 13
= 267 5
imp 9352 9353
all 9354
spec 46 112 1660
spec 9355 17 9356
spec 9351 640 9357
+ 6122 127
= 9359 1
= 584 1
* 635 1
+ 9362 112
+ 6122 112
= 9363 9364
imp 352 2510
imp 121 9366
spec 214 5 1660
spec 9367 1 9368
= 737 635
imp 9370 89
all 9371
imp 9372 89
= 634 861
imp 9374 89
all 9375
imp 9376 89
+ 1016 112
= 9378 584
+ 9362 127
= 9380 584
imp 9381 204
imp 9379 9382
imp 9377 9383
= 3467 1281
imp 9385 89
all 9386
imp 9387 89
+ 1169 127
= 9389 591
* 861 1
+ 9391 267
= 9392 591
imp 9393 204
imp 9390 9394
imp 9388 9395
all 9396
= 3478 1709
imp 9398 89
all 9399
imp 9400 89
+ 1282 267
= 9402 762
* 1281 1
+ 9404 17
= 9405 762
imp 9406 204
imp 9403 9407
imp 9401 9408
all 9409
all 9410
= 634 1764
imp 9412 89
all 9413
imp 9414 89
+ 1710 112
= 9416 795
* 1709 1
+ 9418 17
= 9419 795
imp 9420 204
imp 9417 9421
imp 9415 9422
all 9423
all 9424
all 9425
= 641 1234
= 644 1234
imp 9428 204
imp 9427 9429
imp 639 9430
all 9431
all 9432
all 9433
all 9434
spec 653 267 1660
spec 9435 127 9436
spec 9426 17 9437
spec 9411 112 9438
spec 9397 1 9439
spec 9384 5 9440
mp 9373 9441 1660
mp 645 9442 1660
mp 642 9443 1660
mp 108 9369 9444
= 3467 861
imp 9446 89
all 9447
imp 9448 89
= 9359 584
= 9363 584
imp 9451 352
imp 9450 9452
imp 9449 9453
= 3478 1281
imp 9455 89
all 9456
imp 9457 89
+ 1169 267
= 9459 591
+ 9391 127
= 9461 591
imp 9462 204
imp 9460 9463
imp 9458 9464
all 9465
= 3492 1709
imp 9467 89
all 9468
imp 9469 89
+ 1282 584
= 9471 762
imp 9472 9407
imp 9470 9473
all 9474
all 9475
spec 9426 112 9437
spec 9476 17 9477
spec 9466 5 9478
spec 9454 1 9479
mp 639 9480 1660
mp 642 9481 1660
mp 645 9482 1660
mp 204 9445 9483
subst 4005 5 1 9484 4007
subst 2512 1 5 9485 2514
refl 9347
law 9487
subst 9365 5 1 9486 9488
= 1 9378
refl 644
law 9491
subst 9490 644 267 1660 9492
subst 9361 644 9347 9489 9493
subst 9360 267 9347 9494 1660
mp 9348 9358 9495
mp 5997 1660 9496
intro 9497
gen 9498
mp 9346 1660 9499
intro 9500
dne 9501
mp 37 1660 9502
intro 9503
gen 9504
mp 662 1660 9505
intro 9506
dne 9507
intro 9508
mp 670 1660 1660
intro 9510
intro 9511
mp 672 1660 9512
intro 9513
dne 9514
mp 670 9509 9515
intro 9516
mp 375 1660 1660
intro 9518
intro 9519
mp 672 1660 9520
intro 9521
dne 9522
mp 375 9517 9523
intro 9524
mp 673 9525 1660
intro 9526
mp 663 1660 1660
intro 9528
intro 9529
mp 665 1660 9530
intro 9531
dne 9532
mp 663 9527 9533
intro 9534
mp 658 1660 1660
intro 9536
intro 9537
mp 665 1660 9538
intro 9539
dne 9540
mp 658 9535 9541
intro 9542
mp 666 9543 1660
intro 9544
intro 9545
gen 9546
gen 9547
gen 9548
gen 9549
mp 679 9344 9550
intro 9551
s 9359
+ 9553 1
= 9554 9359
imp 9555 89
all 9556
imp 9557 89
spec 181 641 1660
+ 9378 1
= 9560 9359
imp 9561 89
all 9562
imp 9563 89
= 9554 9378
imp 9565 89
all 9566
imp 9567 89
+ 6484 267
s 9569
+ 9570 1
+ 3483 127
= 9571 9572
imp 9573 89
all 9574
imp 9575 89
+ 9572 1
= 9577 5
imp 9578 89
all 9579
imp 9580 89
= 9571 5
imp 9582 89
all 9583
imp 9584 89
imp 9581 9585
imp 9576 9586
* 1281 127
+ 9588 584
s 9589
+ 9590 1
= 9591 17
imp 9592 89
all 9593
imp 9594 89
= 9591 5
imp 9596 89
all 9597
imp 9598 89
imp 108 9599
imp 9595 9600
all 9601
s 641
spec 125 9603 1660
spec 9602 644 9604
spec 9587 641 9605
+ 6122 635
+ 9607 1
= 9608 9378
imp 9609 89
all 9610
imp 9611 89
= 9554 9607
imp 9613 89
all 9614
imp 9615 89
+ 6484 861
= 9571 9617
imp 9618 89
all 9619
imp 9620 89
+ 9617 1
= 9622 5
imp 9623 89
all 9624
imp 9625 89
imp 9626 9585
imp 9621 9627
+ 640 633
spec 9602 9629 9604
spec 9628 644 9630
+ 6122 633
+ 9632 1
= 9633 9607
imp 9634 89
all 9635
imp 9636 89
= 9554 9632
imp 9638 89
all 9639
imp 9640 89
+ 6484 635
= 9571 9642
imp 9643 89
all 9644
imp 9645 89
+ 9642 1
= 9647 5
imp 9648 89
all 9649
imp 9650 89
imp 9651 9585
imp 9646 9652
+ 640 371
spec 9602 9654 9604
spec 9653 9629 9655
= 9603 9654
= 9553 1
imp 9658 9585
spec 110 9603 1660
spec 9659 9654 9660
= 1 9632
addS 640 112
law 9663
refl 9654
law 9665
subst 9662 9654 9603 9664 9666
mp 9657 9661 9667
mp 9641 9656 9668
+ 6122 1
= 9670 6122
imp 9671 89
all 9672
imp 9673 89
+ 6484 1
= 9675 6484
imp 9676 89
all 9677
imp 9678 89
= 3467 5
imp 9680 89
all 9681
imp 9682 89
+ 6484 5
= 9647 9684
imp 9685 89
all 9686
imp 9687 89
imp 9683 9688
imp 9679 9689
+ 9588 1
= 9691 9588
imp 9692 89
all 9693
imp 9694 89
+ 9588 17
+ 9696 1
+ 9588 5
= 9697 9698
imp 9699 89
all 9700
imp 9701 89
imp 108 9702
imp 9695 9703
all 9704
+ 7584 1
= 9706 112
imp 9707 89
all 9708
imp 9709 89
+ 7584 17
+ 9711 1
= 9712 135
imp 9713 89
all 9714
imp 9715 89
imp 108 9716
imp 9710 9717
all 9718
all 9719
spec 144 640 1660
spec 9720 640 9721
spec 9705 371 9722
spec 9690 633 9723
spec 92 640 1660
mp 9674 9724 9725
mp 639 9726 1660
mp 9637 9669 9727
mp 9616 9631 9728
+ 1016 1
= 9730 9378
imp 9731 89
all 9732
imp 9733 89
= 9608 1016
imp 9735 89
all 9736
imp 9737 89
= 9622 3483
imp 9739 89
all 9740
imp 9741 89
= 3484 5
imp 9743 89
all 9744
imp 9745 89
imp 9746 9626
imp 9742 9747
+ 9588 1281
+ 9749 1
= 9750 17
imp 9751 89
all 9752
imp 9753 89
= 9750 5
imp 9755 89
all 9756
imp 9757 89
imp 108 9758
imp 9754 9759
all 9760
spec 125 9629 1660
spec 9761 643 9762
spec 9748 644 9763
* 635 168
+ 9765 1
= 9766 1016
imp 9767 89
all 9768
imp 9769 89
= 9608 9765
imp 9771 89
all 9772
imp 9773 89
* 861 371
= 9622 9775
imp 9776 89
all 9777
imp 9778 89
+ 9775 1
= 9780 5
imp 9781 89
all 9782
imp 9783 89
imp 9784 9626
imp 9779 9785
* 633 6
spec 9761 9787 9762
spec 9786 643 9788
= 9629 9787
= 9607 1
imp 9791 9626
spec 110 9629 1660
spec 9792 9787 9793
= 1 9765
mulS 633 5
law 9796
refl 9787
law 9798
subst 9795 9787 9629 9797 9799
mp 9790 9794 9800
mp 9774 9789 9801
= 9780 1169
imp 9803 89
all 9804
imp 9805 89
imp 2192 9806
imp 6483 9807
= 3492 1281
imp 9809 89
all 9810
imp 9811 89
= 3498 1282
imp 9813 89
all 9814
imp 9815 89
imp 108 9816
imp 9812 9817
all 9818
= 7483 112
imp 9820 89
all 9821
imp 9822 89
* 1709 17
+ 9824 1
= 9825 148
imp 9826 89
all 9827
imp 9828 89
imp 108 9829
imp 9823 9830
all 9831
all 9832
spec 157 633 1660
spec 9833 633 9834
spec 9819 6 9835
spec 9808 1 9836
mp 6479 9837 6517
mp 186 9838 1660
mp 9770 9802 9839
mp 9738 9764 9840
= 644 644
spec 9732 17 1660
mp 9842 9843 9492
intro 9844
mp 9734 9841 9845
mp 9612 9729 9846
mp 9568 9606 9847
= 644 641
= 9378 1
imp 9850 9581
spec 110 644 1660
spec 9851 641 9852
= 1 9359
refl 641
law 9855
subst 9854 641 267 1660 9856
subst 9850 267 641 9857 1660
mp 9849 9853 9858
mp 9564 9848 9859
mp 9558 9559 9860
intro 9861
imp 204 89
spec 631 1 1660
spec 630 5 9864
mp 9863 9865 1660
mp 186 9862 9866
intro 9867
dne 9868
intro 9869
intro 9870
intro 9871
gen 9872
gen 9873
gen 9874
gen 9875
gen 9876
gen 9877
mp 654 9552 9878
intro 9879
imp 2512 89
spec 210 1 1660
spec 209 5 9882
imp 360 352
spec 206 5 1660
spec 9884 1 9885
mp 200 9886 1660
mp 204 9883 9887
imp 2510 121
spec 110 5 1660
spec 9889 1 9890
subst 2512 1 5 1660 2514
mp 104 9891 9892
mp 108 1660 9893
intro 9894
mp 9881 9888 9895
intro 9896
gen 9897
gen 9898
mp 632 9880 9899
intro 9900
+ 5 258
= 9902 127
spec 8738 258 1660
* 5 500
+ 17 9905
= 9906 1
= 25 42
spec 15 5 1660
spec 9908 258 9909
subst 9907 259 127 9319 9910
mp 9903 9904 9911
intro 9912
mp 8740 1660 9913
intro 9914
gen 9915
mp 262 9311 9916
intro 9917
dne 9918
intro 9919
gen 9920
gen 9921
gen 9922
gen 9923
mp 629 9901 9924
intro 9925
* 6 267
s 9927
* 9928 1
* 8580 17
s 9930
= 9929 9931
imp 9932 89
all 9933
imp 9934 89
imp 3133 9935
all 9936
imp 9937 89
all 9938
imp 204 440
imp 317 9940
all 9941
* 6 584
s 9943
* 9944 1
* 7189 17
s 9946
= 9945 9947
imp 9948 89
all 9949
imp 9950 89
imp 495 9951
all 9952
imp 9953 89
all 9954
imp 9955 89
imp 9942 9956
imp 432 9957
spec 514 17 1660
spec 9958 5 9959
mp 565 9960 1660
mp 572 9961 1660
+ 8585 112
= 5 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9174 9968
imp 9969 89
imp 771 8222
imp 755 9971
all 9972
all 9973
imp 9974 89
imp 9970 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
s 9313
* 499 267
+ 9982 17
* 9981 9983
+ 267 9984
= 9985 534
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 532 9990
imp 9991 89
* 8611 112
s 9993
* 8610 591
+ 9995 127
* 9994 9996
+ 591 9997
= 9998 593
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 590 10003
imp 10004 89
imp 600 10005
imp 583 10006
all 10007
all 10008
imp 10009 89
imp 9992 10010
imp 10011 89
s 390
* 252 127
+ 10014 5
* 10013 10015
+ 127 10016
spec 9978 10017 1660
= 25 499
imp 10019 89
all 10020
imp 10021 89
imp 121 3144
spec 175 5 1660
spec 10023 252 10024
= 128 499
imp 10026 89
all 10027
imp 10028 89
= 25 127
imp 10030 89
all 10031
imp 10032 89
= 113 267
imp 10034 89
all 10035
imp 10036 89
imp 2121 121
imp 10037 10038
imp 108 707
imp 1314 10040
all 10041
spec 125 5 1660
spec 10042 112 10043
spec 10039 252 10044
mp 10033 10045 1660
+ 7087 1
= 10047 499
imp 10048 89
all 10049
imp 10050 89
= 128 7087
imp 10052 89
all 10053
imp 10054 89
* 51 267
= 1329 10056
imp 10057 89
all 10058
imp 10059 89
+ 10056 1
= 10061 5
imp 10062 89
all 10063
imp 10064 89
imp 10065 2121
imp 10060 10066
imp 108 8020
imp 1801 10068
all 10069
spec 125 112 1660
spec 10070 2445 10071
spec 10067 252 10072
= 112 2445
imp 5998 2121
spec 110 112 1660
spec 10075 2445 10076
= 1 7087
spec 56 112 1660
refl 2445
law 10080
subst 10078 2445 112 10079 10081
mp 10074 10077 10082
mp 10055 10073 10083
= 128 127
imp 10085 89
all 10086
imp 10087 89
= 304 371
imp 10089 89
all 10090
imp 10091 89
= 304 633
imp 10093 89
all 10094
imp 10095 89
= 10061 640
imp 10097 89
all 10098
imp 10099 89
imp 2121 10100
imp 10096 10101
= 304 635
imp 10103 89
all 10104
imp 10105 89
+ 2367 1
= 10107 1016
imp 10108 89
all 10109
imp 10110 89
imp 108 10111
imp 10106 10112
all 10113
= 10107 148
imp 10115 89
all 10116
imp 10117 89
imp 108 10118
imp 565 10119
all 10120
all 10121
spec 157 51 1660
spec 10122 168 10123
spec 10114 112 10124
spec 10102 112 10125
spec 308 17 1660
mp 10092 10126 10127
spec 92 112 1660
mp 10088 10128 10129
mp 10051 10084 10130
mp 10029 10046 10131
mp 10022 10025 10132
mp 532 1660 10133
* 1 10015
+ 10135 127
* 10136 253
+ 10137 5
= 10017 10138
spec 9987 10136 1660
s 542
* 10141 9983
+ 267 10142
* 1 9983
+ 10144 267
* 10145 500
+ 10146 17
= 10143 10147
s 9175
* 8579 584
+ 10150 5
* 10149 10151
+ 584 10152
* 1 10151
+ 10154 584
* 10155 8580
+ 10156 5
= 10153 10157
all 10158
s 9198
* 8610 17
+ 10161 5
* 10160 10162
+ 17 10163
* 1 10162
+ 10165 17
* 10166 8611
+ 10167 5
= 10164 10168
all 10169
all 10170
spec 527 252 1660
spec 10171 127 10172
spec 10159 5 10173
spec 10148 1 10174
mp 10139 10140 10175
intro 10176
mp 9989 10134 10177
intro 10178
mp 9992 1660 10179
= 9253 9997
imp 10181 89
all 10182
imp 10183 89
* 7746 1
= 10185 5
imp 10186 89
all 10187
imp 10188 89
+ 762 5
= 10190 7783
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 7782 10195
imp 10196 89
imp 10189 10197
imp 7790 10198
+ 10150 112
* 9931 10200
= 169 7792
imp 10202 89
all 10203
imp 10204 89
+ 7797 17
= 795 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10205 10211
imp 10212 89
* 7792 1
= 10214 5
imp 10215 89
all 10216
imp 10217 89
+ 795 5
= 10219 10206
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10205 10224
imp 10225 89
imp 10218 10226
imp 10213 10227
all 10228
= 169 8347
imp 10230 89
all 10231
imp 10232 89
+ 8352 17
= 1234 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
* 8347 1
= 10242 5
imp 10243 89
all 10244
imp 10245 89
+ 1234 5
= 10247 10234
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10233 10252
imp 10253 89
imp 10246 10254
imp 10241 10255
all 10256
all 10257
= 1513 534
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 532 10263
imp 10264 89
+ 1513 5
= 10266 534
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 532 10271
imp 10272 89
imp 546 10273
imp 10265 10274
all 10275
all 10276
all 10277
spec 560 584 1660
spec 10278 267 10279
spec 10258 5 10280
spec 10229 1 10281
spec 10199 10201 10282
mp 600 10283 1660
= 9253 9994
imp 10285 89
all 10286
imp 10287 89
* 861 591
s 10289
* 10290 127
s 10291
= 10185 10292
imp 10293 89
all 10294
imp 10295 89
* 10292 5
= 10185 10297
imp 10298 89
all 10299
imp 10300 89
imp 10296 10301
= 10214 17
imp 10303 89
all 10304
imp 10305 89
= 10214 69
imp 10307 89
all 10308
imp 10309 89
imp 10306 10310
all 10311
spec 337 9928 1660
spec 10312 9931 10313
spec 10302 10200 10314
= 7 584
imp 10316 89
all 10317
imp 10318 89
* 6 591
s 10320
* 10321 1
= 10322 10292
imp 10323 89
all 10324
imp 10325 89
imp 10319 10326
spec 10327 5 1660
mp 583 10328 1660
mp 10288 10315 10329
mp 10184 10284 10330
intro 10331
intro 10332
gen 10333
gen 10334
mp 10009 10180 10335
intro 10336
mp 10012 10018 10337
intro 10338
mp 9980 1660 10339
intro 10340
gen 10341
mp 9939 9962 10342
intro 10343
dne 10344
intro 10345
intro 10346
intro 10347
gen 10348
gen 10349
gen 10350
gen 10351
mp 624 9926 10352
intro 10353
mp 532 1660 1660
intro 10355
intro 10356
mp 540 1660 10357
intro 10358
dne 10359
mp 532 1660 10360
mp 538 1660 1660
intro 10362
intro 10363
mp 540 1660 10364
intro 10365
dne 10366
+ 584 17
= 10368 9963
imp 10369 89
all 10370
imp 10371 89
= 9175 17
imp 10373 89
all 10374
+ 591 112
+ 8616 127
= 10376 10377
imp 10378 89
all 10379
imp 10380 89
* 8 8580
+ 10382 112
= 10368 10383
spec 10379 8 1660
* 18 8611
+ 10386 127
= 5506 10387
* 5 8580
+ 10389 112
= 1 591
refl 584
law 10392
subst 10391 584 10390 1660 10393
* 17 8611
+ 10395 127
+ 10396 1
= 10397 10387
* 8611 5
= 1 10399
refl 9175
law 10401
subst 10400 9175 17 1660 10402
subst 1665 17 9175 10403 6008
+ 10396 10399
= 10405 1
* 1 4585
* 5 4585
+ 268 112
+ 10408 10409
+ 5 10410
+ 4576 10411
+ 10407 10412
+ 1 10413
= 1 10387
= 10387 1
+ 10408 268
+ 5 10417
+ 4576 10418
+ 10407 10419
+ 1 10420
+ 10421 112
* 267 584
* 5 10423
* 17 10423
+ 10425 5999
+ 17 10426
+ 922 10427
+ 10424 10428
+ 5 10429
+ 10430 127
= 10431 1
+ 10420 112
+ 1 10433
+ 10429 127
+ 5 10435
= 10436 8
= 10435 1
+ 10419 112
+ 10407 10439
+ 10428 127
+ 10424 10441
+ 10424 1
= 10442 10443
= 10441 1
+ 10418 112
+ 4576 10446
+ 10427 127
+ 922 10448
+ 922 1
= 10449 10450
= 10448 1
+ 10417 112
+ 5 10453
+ 10426 127
+ 17 10455
= 10456 25
+ 10426 1
+ 5999 1
+ 10425 10459
= 10458 10460
* 584 591
* 112 10462
+ 10463 5
+ 10464 1
+ 10463 8
= 10465 10466
all 10467
spec 23 10408 1660
spec 10468 268 10469
spec 10461 112 10470
refl 10454
law 10472
subst 10457 10453 10410 10471 10473
+ 10427 1
+ 17 10458
= 10475 10476
+ 112 8
= 159 10478
all 10479
spec 23 5 1660
spec 10480 10417 10481
spec 10477 112 10482
subst 10452 10454 10411 10474 10483
refl 10447
law 10485
subst 10451 10446 10411 10484 10486
+ 10428 1
+ 922 10475
= 10488 10489
+ 3970 5
+ 10491 1
+ 3970 8
= 10492 10493
all 10494
spec 23 4576 1660
spec 10495 10418 10496
spec 10490 112 10497
subst 10445 10447 10412 10487 10498
refl 10440
law 10500
subst 10444 10439 10412 10499 10501
+ 10429 1
+ 10424 10488
= 10503 10504
* 17 10462
+ 10506 5
+ 10507 1
+ 10506 8
= 10508 10509
all 10510
spec 23 10407 1660
spec 10511 10419 10512
spec 10505 112 10513
subst 10438 10440 10413 10502 10514
refl 10434
law 10516
subst 10437 10433 10413 10515 10517
+ 10430 1
+ 5 10503
= 10519 10520
spec 23 1 1660
spec 22 10420 10522
spec 10521 112 10523
subst 10432 10434 10414 10518 10524
= 10387 3426
= 10386 1
+ 4585 267
+ 51 10528
* 13 10529
+ 5 17
+ 10423 584
+ 51 10532
* 10531 10533
= 10534 1
+ 10407 4576
+ 1 10536
+ 10537 10418
+ 10424 922
+ 5 10539
+ 10540 10427
= 10541 1
+ 10536 10418
+ 1 10543
+ 10539 10427
+ 5 10545
= 10546 8
+ 10539 1
+ 10424 10450
= 10548 10549
spec 10511 4576 10512
spec 10550 10418 10551
refl 10544
law 10553
subst 10547 10543 10420 10552 10554
+ 10540 1
+ 5 10548
= 10556 10557
spec 22 10536 10522
spec 10558 10418 10559
subst 10542 10544 10421 10555 10560
* 1 10529
* 5 10529
+ 10562 10563
* 5 10533
* 17 10533
+ 10565 10566
= 10567 1
+ 10537 10563
+ 10540 10566
= 10570 10556
= 10566 1
* 5 51
* 5 10528
+ 10573 10574
* 17 51
* 17 10532
+ 10576 10577
= 10578 1
+ 5 10574
+ 17 10577
= 10581 25
+ 10423 1
* 17 10583
+ 10425 70
= 10584 10585
* 112 8
+ 148 326
= 10587 10588
all 10589
spec 74 5 1660
spec 10590 4585 10591
spec 10586 267 10592
refl 10580
law 10594
subst 10582 10574 10417 10593 10595
+ 1 10577
= 10578 10597
refl 10575
law 10599
subst 10598 10573 5 5216 10600
subst 10579 10580 10418 10596 10601
* 17 304
+ 10576 70
= 10603 10604
spec 10590 51 10591
spec 10605 10528 10606
subst 10572 10575 10418 10602 10607
refl 10569
law 10609
subst 10571 10563 10418 10608 10610
+ 1 10566
= 10567 10612
= 10565 1
* 1 10528
+ 52 10615
* 5 10532
+ 10573 10617
= 10618 1
+ 1 10615
+ 5 10617
= 10621 8
* 5 10583
+ 10424 59
= 10623 10624
spec 74 1 1660
spec 73 4585 10626
spec 10625 267 10627
refl 10620
law 10629
subst 10622 10615 10536 10628 10630
+ 1 10617
= 10618 10632
spec 53 1 1660
refl 10616
law 10635
subst 10633 52 1 10634 10636
subst 10619 10620 10537 10631 10637
* 5 304
+ 10573 59
= 10639 10640
spec 73 51 10626
spec 10641 10528 10642
subst 10614 10616 10537 10638 10643
refl 10564
law 10645
subst 10613 10562 10537 10644 10646
subst 10568 10569 10538 10611 10647
* 10531 1
+ 59 70
= 10649 10650
spec 80 1 1660
spec 79 5 10652
spec 10651 10529 10653
subst 10535 10564 10538 10648 10654
subst 10535 10538 10421 10561 10655
* 13 8580
* 10531 8611
= 10658 10649
= 8611 1
+ 10528 51
+ 10532 51
= 10662 1
+ 51 267
+ 4585 10664
+ 10423 304
+ 51 10583
= 10666 10667
+ 10462 8
+ 10462 1
+ 5 10670
= 10669 10671
all 10672
spec 34 4585 1660
spec 10673 51 10674
spec 10668 267 10675
+ 4585 5545
+ 584 51
+ 10423 10678
= 10679 10583
+ 1 584
= 1507 10681
spec 15 267 1660
spec 10682 51 10683
refl 10677
law 10685
subst 10680 5545 10664 10684 10686
+ 10532 1
+ 10423 1507
= 10688 10689
+ 10462 5
+ 10691 1
= 10692 10669
all 10693
spec 23 4585 1660
spec 10694 267 10695
spec 10690 51 10696
subst 10663 10677 10665 10687 10697
subst 10663 10665 10529 10676 10698
s 10528
= 1 10662
+ 10528 0
s 10702
+ 10532 0
s 10704
= 10705 193
add0 10528
law 10707
refl 10703
law 10709
subst 10706 10702 10528 10708 10710
addS 10528 0
law 10712
subst 10663 10703 10700 10711 10713
refl 10661
law 10715
subst 10701 10661 10700 10714 10716
= 8611 193
= 8610 1
* 3392 267
* 10664 584
= 10721 1
+ 267 4585
spec 10682 4585 10683
+ 10056 4585
* 51 584
+ 10726 10423
+ 1 10423
= 10727 10728
spec 56 267 1660
refl 10725
law 10731
subst 10729 10056 267 10730 10732
* 10664 1
+ 55 1268
= 10734 10735
spec 3418 127 3419
spec 10736 267 10737
subst 10722 10725 10723 10733 10738
subst 10722 10723 10528 10724 10739
= 8610 2770
= 635 1
= 1 5545
= 5545 1
= 5141 193
add0 127
law 10746
refl 3436
law 10748
subst 10745 3435 127 10747 10749
addS 127 0
law 10751
subst 10744 3436 633 10750 10752
refl 3430
law 10754
subst 10743 3430 633 10753 10755
subst 10742 3430 3392 5548 10756
refl 8579
law 10758
subst 10741 633 3392 10757 10759
subst 10719 10720 10528 10740 10760
refl 8580
law 10762
subst 10718 8579 10528 10761 10763
subst 10660 10700 10661 10717 10764
subst 10660 10661 10529 10699 10765
refl 10657
law 10767
subst 10659 8580 10529 10766 10768
= 10386 8616
spec 9908 1 9909
refl 10382
law 10772
subst 10770 8 13 10771 10773
subst 10527 10657 10530 10769 10774
subst 10527 10530 10421 10656 10775
refl 10383
law 10777
subst 10526 10382 10421 10776 10778
subst 10416 10422 10414 10525 10779
subst 10415 10383 10414 10780 10778
+ 10411 10537
+ 5999 127
+ 10425 10783
+ 17 10784
+ 10785 10540
= 10786 1
+ 4576 10410
+ 10407 10788
+ 1 10789
+ 5 10790
+ 922 10784
+ 10424 10792
+ 5 10793
+ 17 10794
= 10795 1
+ 5 10789
+ 1 10797
+ 17 10793
+ 5 10799
= 10800 8
= 10799 1
+ 5 10788
+ 10407 10803
+ 17 10792
+ 10424 10805
= 10806 10443
+ 17 10450
+ 922 25
= 10808 10809
+ 5 113
= 10478 10811
all 10812
spec 34 5 1660
spec 10813 4576 10814
spec 10810 10410 10815
refl 10804
law 10817
subst 10807 10803 10412 10816 10818
+ 17 10443
+ 10424 25
= 10820 10821
spec 10813 10407 10814
spec 10822 10788 10823
subst 10802 10804 10413 10819 10824
refl 10798
law 10826
subst 10801 10797 10413 10825 10827
spec 10813 1 10814
spec 32 10789 10829
subst 10796 10798 10414 10828 10830
+ 10410 10537
+ 5 10832
+ 10784 10540
+ 17 10834
= 10835 25
= 10834 1
+ 4576 10409
+ 10407 10838
+ 1 10839
+ 10408 10840
+ 922 10783
+ 10424 10842
+ 5 10843
+ 10425 10844
= 10845 1
+ 10408 10839
+ 1 10847
+ 10425 10843
+ 5 10849
= 10850 8
= 10849 1
+ 10408 10838
+ 10407 10853
+ 10425 10842
+ 10424 10855
= 10856 10443
+ 10425 10450
+ 10425 1
+ 922 10859
= 10858 10860
+ 10463 1
+ 5 10862
= 10466 10863
all 10864
spec 34 10408 1660
spec 10865 4576 10866
spec 10861 10409 10867
refl 10854
law 10869
subst 10857 10853 10788 10868 10870
+ 10425 10443
+ 10424 10859
= 10872 10873
spec 10865 10407 10866
spec 10874 10838 10875
subst 10852 10854 10789 10871 10876
refl 10848
law 10878
subst 10851 10847 10789 10877 10879
+ 10425 8
+ 5 10859
= 10881 10882
spec 10865 1 10866
spec 10883 10839 10884
subst 10846 10848 10790 10880 10885
+ 10409 10537
+ 10408 10887
+ 10783 10540
+ 10425 10889
= 10890 10859
= 10889 1
+ 4576 112
+ 10407 10893
+ 1 10894
+ 268 10895
+ 922 127
+ 10424 10897
+ 5 10898
+ 5999 10899
= 10900 1
+ 268 10894
+ 1 10902
+ 5999 10898
+ 5 10904
= 10905 8
= 10904 1
+ 268 10893
+ 10407 10908
+ 5999 10897
+ 10424 10910
= 10911 10443
+ 5999 10450
+ 922 10459
= 10913 10914
+ 6809 8
+ 6809 1
+ 5 10917
= 10916 10918
all 10919
spec 34 268 1660
spec 10920 4576 10921
spec 10915 112 10922
refl 10909
law 10924
subst 10912 10908 10838 10923 10925
+ 5999 10443
+ 10424 10459
= 10927 10928
spec 10920 10407 10921
spec 10929 10893 10930
subst 10907 10909 10839 10926 10931
refl 10903
law 10933
subst 10906 10902 10839 10932 10934
+ 5999 8
+ 5 10459
= 10936 10937
spec 10920 1 10921
spec 10938 10894 10939
subst 10901 10903 10840 10935 10940
+ 112 10537
+ 268 10942
+ 127 10540
+ 5999 10944
= 10945 10459
= 10944 1
+ 112 10536
+ 1 10948
+ 127 10539
+ 5 10950
= 10951 8
= 10950 1
+ 112 4576
+ 10407 10954
+ 127 922
+ 10424 10956
= 10957 10443
spec 3427 4576 3428
refl 10955
law 10960
subst 10958 10954 10893 10959 10961
+ 127 10443
+ 10424 128
= 10963 10964
+ 267 8
+ 5 1329
= 10966 10967
all 10968
spec 34 112 1660
spec 10969 10407 10970
spec 10965 4576 10971
subst 10953 10955 10894 10962 10972
refl 10949
law 10974
subst 10952 10948 10894 10973 10975
spec 10969 1 10970
spec 5539 10536 10977
subst 10947 10949 10895 10976 10978
refl 10943
law 10980
subst 10946 10942 10895 10979 10981
+ 10783 1
+ 5999 128
= 10983 10984
+ 6809 5
+ 10986 1
= 10987 10916
all 10988
spec 23 268 1660
spec 10989 112 10990
spec 10985 10537 10991
subst 10892 10943 10896 10982 10992
subst 10892 10896 10840 10941 10993
refl 10888
law 10995
subst 10891 10887 10840 10994 10996
+ 10784 1
+ 10425 10983
= 10998 10999
spec 10468 10409 10469
spec 11000 10537 11001
subst 10837 10888 10841 10997 11002
subst 10837 10841 10790 10886 11003
refl 10833
law 11005
subst 10836 10832 10790 11004 11006
+ 10785 1
+ 17 10998
= 11008 11009
spec 10480 10410 10481
spec 11010 10537 11011
subst 10787 10833 10791 11007 11012
subst 10787 10791 10414 10831 11013
+ 10411 9175
+ 10785 10399
= 11016 11008
= 10399 1
* 10529 1
* 10533 5
= 11020 1
* 10528 1
+ 55 11022
* 10532 5
+ 233 11024
= 11025 1
+ 1 11022
+ 5 11024
= 11028 8
= 11024 1
+ 4629 1268
* 10423 5
+ 11032 2470
= 11033 1
+ 10407 1268
+ 10424 2470
= 11036 10443
= 1553 2770
spec 66 267 1660
spec 11038 1 11039
refl 11035
law 11041
subst 11037 1268 4576 11040 11042
+ 1 2470
= 11033 11044
= 11032 1
* 127 4576
* 267 922
= 11048 1
* 3250 267
* 268 1
* 5 1268
= 11051 11052
spec 85 127 2898
spec 11053 267 11054
* 1413 267
* 2462 584
= 11057 2770
spec 4577 1 4578
refl 11056
law 11060
subst 11058 1413 3250 11059 11061
= 1 11057
spec 6736 1 6737
spec 4614 267 11064
subst 11063 11056 11047 11065 11061
subst 11049 11056 11050 11062 11066
subst 11049 11050 10407 11055 11067
* 267 2470
= 11069 1268
refl 4630
law 11071
subst 11070 1268 4576 11040 11072
* 10423 1
* 267 1553
= 11074 11075
spec 6736 267 6737
spec 11076 1 11077
subst 11046 4630 11047 11073 11078
subst 11046 11047 10407 11068 11079
refl 11031
law 11081
subst 11045 4629 10407 11080 11082
subst 11034 11035 10536 11043 11083
* 10532 1
+ 11074 1553
= 11085 11086
* 10691 1
* 10462 1
+ 11089 59
= 11088 11090
all 11091
spec 80 4585 1660
spec 11092 267 11093
spec 11087 1 11094
subst 11030 11031 10536 11084 11095
refl 11027
law 11097
subst 11029 11022 10536 11096 11098
+ 1 11024
= 11025 11100
refl 11023
law 11102
subst 11101 55 1 2313 11103
subst 11026 11027 10537 11099 11104
* 10533 1
+ 55 11085
= 11106 11107
spec 3418 10528 3419
spec 11108 1 11109
subst 11021 11023 10537 11105 11110
= 10399 64
subst 11112 8580 10529 10766 10402
subst 11018 11019 10537 11111 11113
refl 11015
law 11115
subst 11017 9175 10537 11114 11116
+ 1 10399
= 10405 11118
= 10396 1
= 10396 3426
= 10395 1
= 10395 70
refl 10389
law 11124
subst 11123 8580 10529 10766 11125
subst 11122 10563 10418 10608 11126
refl 10390
law 11128
subst 11121 10389 10418 11127 11129
subst 11120 10446 10411 10484 11130
+ 10390 9175
refl 11132
law 11133
subst 11119 10390 10411 11131 11134
subst 10406 11015 10782 11117 11135
subst 10406 10782 10414 11014 11136
subst 10406 10414 10383 10781 11137
subst 10398 9175 17 10404 11138
subst 10388 10390 584 10394 11139
mp 10384 10385 11140
intro 11141
mp 10381 1660 11142
intro 11143
gen 11144
mp 10375 1660 11145
intro 11146
dne 11147
mp 10372 1660 11148
intro 11149
gen 11150
mp 537 10367 11151
intro 11152
dne 11153
mp 551 10361 11154
intro 11155
intro 11156
intro 11157
gen 11158
gen 11159
gen 11160
gen 11161
gen 11162
mp 561 10354 11163
intro 11164
+ 4571 17
* 738 11166
+ 112 11167
= 11168 1
* 1 3238
* 1 3980
* 112 112
* 17 11172
* 1 11173
+ 17 3980
+ 5 11175
+ 11174 11176
+ 11171 11177
+ 11170 11178
+ 64 11179
* 5 11166
+ 11181 112
* 11182 633
+ 11183 17
= 1 11184
= 11184 1
+ 11174 11175
+ 11171 11187
+ 11170 11188
+ 64 11189
+ 11190 5
* 5 3243
* 127 127
* 112 11193
* 5 11194
+ 112 4581
+ 11195 11196
+ 4582 11197
+ 11192 11198
+ 2873 11199
+ 11200 17
= 11201 1
+ 11189 5
+ 64 11203
+ 11199 17
+ 2873 11205
+ 2873 1
= 11206 11207
= 11205 1
+ 11188 5
+ 11170 11210
+ 11198 17
+ 11192 11212
+ 11192 1
= 11213 11214
= 11212 1
+ 11187 5
+ 11171 11217
+ 11197 17
+ 4582 11219
+ 4582 1
= 11220 11221
= 11219 1
+ 11175 5
+ 11174 11224
+ 11196 17
+ 11195 11226
+ 11195 1
= 11227 11228
= 11226 1
+ 5 3980
+ 17 11231
+ 112 25
+ 17 113
= 11233 11234
spec 5540 5 5541
spec 11235 3980 11236
+ 3980 5
+ 17 11238
+ 4581 17
+ 112 11240
= 11241 113
+ 4581 1
+ 1 4581
= 11243 11244
spec 15 3980 1660
spec 11245 5 11246
refl 11239
law 11248
subst 11242 11238 11231 11247 11249
+ 11196 1
+ 112 11243
= 11251 11252
spec 5558 3980 5559
spec 11253 5 11254
subst 11230 11239 11232 11250 11255
subst 11230 11232 11176 11237 11256
refl 11225
law 11258
subst 11229 11224 11176 11257 11259
+ 11197 1
+ 11195 11251
= 11261 11262
* 267 267
* 127 11264
* 17 11265
+ 11266 5
+ 11267 1
+ 11266 8
= 11268 11269
all 11270
spec 23 11174 1660
spec 11271 11175 11272
spec 11263 5 11273
subst 11223 11225 11177 11260 11274
refl 11218
law 11276
subst 11222 11217 11177 11275 11277
+ 11198 1
+ 4582 11261
= 11279 11280
* 17 4585
+ 11282 5
+ 11283 1
+ 11282 8
= 11284 11285
all 11286
spec 23 11171 1660
spec 11287 11187 11288
spec 11281 5 11289
subst 11216 11218 11178 11278 11290
refl 11211
law 11292
subst 11215 11210 11178 11291 11293
+ 11199 1
+ 11192 11279
= 11295 11296
* 17 869
+ 11298 5
+ 11299 1
+ 11298 8
= 11300 11301
all 11302
spec 23 11170 1660
spec 11303 11188 11304
spec 11297 5 11305
subst 11209 11211 11179 11294 11306
refl 11204
law 11308
subst 11208 11203 11179 11307 11309
+ 11200 1
+ 2873 11295
= 11311 11312
+ 11238 1
+ 3980 8
= 11314 11315
all 11316
spec 23 64 1660
spec 11317 11189 11318
spec 11313 5 11319
subst 11202 11204 11180 11310 11320
= 11184 42
= 11183 1
+ 11171 17
+ 64 11324
* 11325 3390
+ 4582 112
+ 2873 11327
* 11328 3392
= 11329 1
+ 64 11170
+ 11331 11188
+ 2873 11192
+ 11333 1
+ 2873 11214
= 11334 11335
spec 11317 11170 11318
spec 11336 11188 11337
* 64 3390
* 11324 3390
+ 11339 11340
* 2873 3392
* 11327 3392
+ 11342 11343
= 11344 1
+ 11331 11340
+ 11333 11343
= 11347 11334
= 11343 1
+ 11171 11174
+ 11350 11175
+ 4582 11195
+ 11352 1
+ 4582 11228
= 11353 11354
spec 11287 11174 11288
spec 11355 11175 11356
* 11171 3390
* 17 3390
+ 11358 11359
* 4582 3392
* 112 3392
+ 11361 11362
= 11363 1
+ 11350 11359
+ 11352 11362
= 11366 11353
= 11362 1
+ 10576 3980
* 112 51
+ 11370 4581
= 11371 11244
spec 53 17 1660
refl 11369
law 11374
subst 11372 10576 17 11373 11375
* 112 304
+ 11370 326
= 11377 11378
* 127 8
+ 2423 1413
= 11380 11381
all 11382
spec 74 17 1660
spec 11383 51 11384
spec 11379 112 11385
subst 11368 11369 11175 11376 11386
refl 11365
law 11388
subst 11367 11359 11175 11387 11389
+ 1 11362
= 11363 11391
= 11361 1
* 11171 51
* 11171 112
+ 11394 11395
* 4582 51
* 4582 127
+ 11397 11398
= 11399 1
+ 11171 11395
+ 4582 11398
= 11402 11221
= 11398 1
* 3980 112
* 1 11405
* 4581 127
* 5 11407
= 11408 59
* 4581 1
* 112 1413
= 11410 11411
all 5428
spec 86 17 1660
spec 11413 112 11414
spec 11412 112 11415
refl 11406
law 11417
subst 11409 11405 11173 11416 11418
* 4582 1
* 5 11410
= 11420 11421
spec 85 3980 2898
spec 11422 112 11423
subst 11404 11406 11174 11419 11424
refl 11401
law 11426
subst 11403 11395 11174 11425 11427
+ 1 11398
= 11399 11429
spec 53 11171 1660
refl 11396
law 11432
subst 11430 11394 11171 11431 11433
subst 11400 11401 11350 11428 11434
* 4582 304
+ 11397 11420
= 11436 11437
* 11282 8
* 11282 5
* 11282 1
+ 11440 11441
= 11439 11442
all 11443
spec 74 11171 1660
spec 11444 51 11445
spec 11438 112 11446
subst 11393 11396 11350 11435 11447
refl 11360
law 11449
subst 11392 11358 11350 11448 11450
subst 11364 11365 11351 11390 11451
* 11327 1
+ 11420 326
= 11453 11454
* 11283 1
+ 11441 59
= 11456 11457
all 11458
spec 80 11171 1660
spec 11459 17 11460
spec 11455 3390 11461
subst 11349 11360 11351 11452 11462
subst 11349 11351 11188 11357 11463
refl 11346
law 11465
subst 11348 11340 11188 11464 11466
+ 1 11343
= 11344 11468
= 11342 1
* 64 51
* 64 112
+ 11471 11472
* 2873 51
* 2873 127
+ 11474 11475
= 11476 1
+ 64 11472
+ 2873 11475
= 11479 11207
* 2873 1
* 5 70
= 11481 11482
spec 85 5 2898
spec 11483 112 11484
refl 11478
law 11486
subst 11480 11472 11170 11485 11487
+ 1 11475
= 11476 11489
spec 53 64 1660
refl 11473
law 11492
subst 11490 11471 64 11491 11493
subst 11477 11478 11331 11488 11494
* 2873 304
+ 11474 11481
= 11496 11497
* 3980 8
* 3980 5
* 3980 1
+ 11500 11501
= 11499 11502
all 11503
spec 74 64 1660
spec 11504 51 11505
spec 11498 112 11506
subst 11470 11473 11331 11495 11507
refl 11341
law 11509
subst 11469 11339 11331 11508 11510
subst 11345 11346 11332 11467 11511
* 11328 1
+ 11481 11453
= 11513 11514
* 11238 1
+ 11501 59
= 11516 11517
all 11518
spec 80 64 1660
spec 11519 11324 11520
spec 11515 3390 11521
subst 11330 11341 11332 11512 11522
subst 11330 11332 11190 11338 11523
* 11325 371
* 11328 633
= 11526 11513
refl 11525
law 11528
subst 11527 371 3390 3449 11529
* 1 633
= 11183 11531
= 11182 1
+ 64 11171
+ 11534 17
+ 2873 4582
+ 11536 1
+ 2873 11221
= 11537 11538
spec 11317 11171 11318
spec 11539 17 11540
= 11182 5506
= 11181 1
* 1 11231
* 5 25
+ 2873 59
= 11545 11546
spec 73 5 10626
spec 11547 3980 11548
= 11181 59
= 11166 1
= 11166 42
spec 3251 17 3252
refl 517
law 11554
subst 11552 421 3980 11553 11555
subst 11551 11238 11231 11247 11556
refl 520
law 11558
subst 11550 517 11231 11557 11559
subst 11543 11544 11534 11549 11560
refl 521
law 11562
subst 11542 520 11534 11561 11563
subst 11533 11535 11325 11541 11564
refl 522
law 11566
subst 11532 521 11325 11565 11567
subst 11323 11525 11326 11530 11568
subst 11323 11326 11190 11524 11569
refl 523
law 11571
subst 11322 522 11190 11570 11572
subst 11186 11191 11180 11321 11573
subst 11185 523 11180 11574 11572
+ 11174 11231
+ 11171 11576
+ 11170 11577
+ 64 11578
+ 17 11579
+ 17 4581
+ 11195 11581
+ 4582 11582
+ 11192 11583
+ 2873 11584
+ 112 11585
= 11586 1
+ 17 11578
+ 64 11588
+ 112 11584
+ 2873 11590
= 11591 11207
= 11590 1
+ 17 11577
+ 11170 11594
+ 112 11583
+ 11192 11596
= 11597 11214
= 11596 1
+ 17 11576
+ 11171 11600
+ 112 11582
+ 4582 11602
= 11603 11221
= 11602 1
+ 11174 11232
+ 112 11581
+ 11195 11607
= 11608 11228
refl 11606
law 11610
subst 11609 11232 11176 11237 11611
+ 112 11228
+ 11195 113
= 11613 11614
spec 5540 11174 5541
spec 11615 11231 11616
subst 11605 11606 11177 11612 11617
refl 11601
law 11619
subst 11604 11600 11177 11618 11620
+ 112 11221
+ 4582 113
= 11622 11623
spec 5540 11171 5541
spec 11624 11576 11625
subst 11599 11601 11178 11621 11626
refl 11595
law 11628
subst 11598 11594 11178 11627 11629
+ 112 11214
+ 11192 113
= 11631 11632
spec 5540 11170 5541
spec 11633 11577 11634
subst 11593 11595 11179 11630 11635
refl 11589
law 11637
subst 11592 11588 11179 11636 11638
+ 112 11207
+ 2873 113
= 11640 11641
spec 5540 64 5541
spec 11642 11578 11643
subst 11587 11589 11180 11639 11644
= 11168 113
= 11167 1
+ 1 1043
+ 51 11648
* 11649 11231
+ 5 4588
+ 51 11651
* 11652 11581
= 11653 1
+ 11170 11350
+ 64 11655
+ 11231 11656
+ 11192 11352
+ 2873 11658
+ 11581 11659
= 11660 1
+ 11174 3980
+ 11171 11662
+ 11170 11663
+ 64 11664
+ 5 11665
+ 11195 4581
+ 4582 11667
+ 11192 11668
+ 2873 11669
+ 17 11670
= 11671 1
+ 5 11664
+ 64 11673
+ 17 11669
+ 2873 11675
= 11676 11207
= 11675 1
+ 5 11663
+ 11170 11679
+ 17 11668
+ 11192 11681
= 11682 11214
= 11681 1
+ 5 11662
+ 11171 11685
+ 17 11667
+ 4582 11687
= 11688 11221
+ 17 11228
+ 11195 25
= 11690 11691
spec 10813 11174 10814
spec 11692 3980 11693
refl 11686
law 11695
subst 11689 11685 11576 11694 11696
+ 17 11221
+ 4582 25
= 11698 11699
spec 10813 11171 10814
spec 11700 11662 11701
subst 11684 11686 11577 11697 11702
refl 11680
law 11704
subst 11683 11679 11577 11703 11705
+ 17 11214
+ 11192 25
= 11707 11708
spec 10813 11170 10814
spec 11709 11663 11710
subst 11678 11680 11578 11706 11711
refl 11674
law 11713
subst 11677 11673 11578 11712 11714
+ 17 11207
+ 2873 25
= 11716 11717
spec 10813 64 10814
spec 11718 11664 11719
subst 11672 11674 11579 11715 11720
+ 3980 11656
+ 5 11722
+ 4581 11659
+ 17 11724
= 11725 25
= 11724 1
+ 3980 11655
+ 64 11728
+ 4581 11658
+ 2873 11730
= 11731 11207
= 11730 1
+ 3980 11350
+ 11170 11734
+ 4581 11352
+ 11192 11736
= 11737 11214
= 11736 1
+ 3980 11174
+ 11171 11740
+ 4581 11195
+ 4582 11742
= 11743 11221
spec 11245 11174 11246
refl 11741
law 11746
subst 11744 11740 11662 11745 11747
+ 4581 11221
+ 4582 11243
= 11749 11750
+ 4585 8
+ 4585 1
+ 5 11753
= 11752 11754
all 11755
spec 34 3980 1660
spec 11756 11171 11757
spec 11751 11174 11758
subst 11739 11741 11663 11748 11759
refl 11735
law 11761
subst 11738 11734 11663 11760 11762
+ 4581 11214
+ 11192 11243
= 11764 11765
spec 11756 11170 11757
spec 11766 11350 11767
subst 11733 11735 11664 11763 11768
refl 11729
law 11770
subst 11732 11728 11664 11769 11771
+ 4581 11207
+ 2873 11243
= 11773 11774
spec 11756 64 11757
spec 11775 11655 11776
subst 11727 11729 11665 11772 11777
refl 11723
law 11779
subst 11726 11722 11665 11778 11780
+ 11581 1
+ 17 11243
= 11782 11783
spec 10480 3980 10481
spec 11784 11656 11785
subst 11661 11723 11666 11781 11786
subst 11661 11666 11579 11721 11787
* 51 11231
* 11648 11231
+ 11789 11790
* 51 11581
* 11651 11581
+ 11792 11793
= 11794 1
+ 11231 11790
+ 11581 11793
= 11797 11782
= 11793 1
+ 11170 11174
+ 11534 11800
+ 11192 11195
+ 11536 11802
= 11803 1
+ 11171 11800
+ 64 11805
+ 4582 11802
+ 2873 11807
= 11808 11207
+ 4582 11214
+ 11192 11221
= 11810 11811
+ 11282 1
+ 5 11813
= 11285 11814
all 11815
spec 34 11171 1660
spec 11816 11170 11817
spec 11812 11174 11818
refl 11806
law 11820
subst 11809 11805 11655 11819 11821
spec 11539 11800 11540
subst 11804 11806 11656 11822 11823
* 1043 11231
+ 11544 11825
* 5 11581
* 4588 11581
+ 11827 11828
= 11829 1
+ 11534 11825
+ 11536 11828
= 11832 11537
= 11828 1
* 1043 5
* 1043 3980
+ 11835 11836
* 4588 17
* 4588 4581
+ 11838 11839
= 11840 1
+ 11170 11836
+ 11192 11839
= 11843 11214
= 11839 1
* 112 3980
* 1 11846
* 127 4581
* 5 11848
= 11849 59
= 11848 1
* 421 112
* 4571 127
= 11853 3250
refl 11852
law 11855
subst 11854 421 3980 11553 11856
= 1 11853
* 4571 1
* 127 326
= 11859 11860
spec 4615 17 4616
spec 11861 112 11862
subst 11858 11852 11846 11863 11856
subst 11851 11852 11405 11857 11864
subst 11851 11405 11173 11416 11865
refl 11847
law 11867
subst 11850 11846 11173 11866 11868
spec 5417 3980 5418
subst 11845 11847 11174 11869 11870
refl 11842
law 11872
subst 11844 11836 11174 11871 11873
+ 1 11839
= 11840 11875
= 11838 1
* 1 148
* 5 146
= 11879 59
refl 11878
law 11881
subst 11880 148 3238 3253 11882
spec 5417 5 5418
subst 11877 11878 11170 11883 11884
refl 11837
law 11886
subst 11876 11835 11170 11885 11887
subst 11841 11842 11800 11874 11888
* 4588 25
+ 11838 5415
= 11890 11891
* 4590 8
* 4590 5
* 4590 1
+ 11894 11895
= 11893 11896
all 11897
spec 74 1043 1660
spec 11898 5 11899
spec 11892 3980 11900
subst 11834 11837 11800 11889 11901
refl 11831
law 11903
subst 11833 11825 11800 11902 11904
+ 1 11828
= 11829 11906
refl 11826
law 11908
subst 11907 11544 11534 11549 11909
subst 11830 11831 11801 11905 11910
* 11651 1
+ 59 5415
= 11912 11913
spec 79 1043 10652
spec 11914 11231 11915
subst 11799 11826 11801 11911 11916
subst 11799 11801 11656 11824 11917
refl 11796
law 11919
subst 11798 11790 11656 11918 11920
+ 1 11793
= 11794 11922
= 11792 1
* 51 3980
+ 233 11925
* 51 4581
+ 2367 11927
= 11928 1
+ 5 11925
+ 17 11927
= 11931 25
spec 56 3980 1660
refl 11930
law 11934
subst 11932 11925 3980 11933 11935
+ 1 11927
= 11928 11937
refl 11926
law 11939
subst 11938 233 5 3406 11940
subst 11929 11930 11231 11936 11941
* 51 25
+ 2367 55
= 11943 11944
* 51 8
+ 233 55
= 11946 11947
all 11948
spec 74 51 1660
spec 11949 5 11950
spec 11945 3980 11951
subst 11924 11926 11231 11942 11952
refl 11791
law 11954
subst 11923 11789 11231 11953 11955
subst 11795 11796 11657 11921 11956
* 11652 1
+ 55 11912
= 11958 11959
spec 3418 11648 3419
spec 11960 11231 11961
subst 11654 11791 11657 11957 11962
subst 11654 11657 11579 11788 11963
* 11649 517
* 11652 11166
= 11966 11958
refl 11965
law 11968
subst 11967 517 11231 11557 11969
* 1 11166
= 11167 11971
= 738 1
+ 11648 51
+ 11651 51
= 11975 1
+ 51 1043
+ 1 11977
+ 5 304
+ 51 8
= 11979 11980
spec 34 1 1660
spec 33 51 11982
spec 11981 1043 11983
+ 1043 51
+ 1 11985
+ 4588 51
+ 5 11987
= 11988 8
+ 4588 1
+ 1 4588
= 11990 11991
spec 15 1043 1660
spec 11992 51 11993
refl 11986
law 11995
subst 11989 11985 11977 11994 11996
+ 11651 1
+ 5 11990
= 11998 11999
spec 22 1043 10522
spec 12000 51 12001
subst 11976 11986 11978 11997 12002
subst 11976 11978 11649 11984 12003
s 11648
= 1 11975
+ 11648 0
s 12007
+ 11651 0
s 12009
= 12010 193
add0 11648
law 12012
refl 12008
law 12014
subst 12011 12007 11648 12013 12015
addS 11648 0
law 12017
subst 11976 12008 12005 12016 12018
refl 11974
law 12020
subst 12006 11974 12005 12019 12021
= 738 193
= 640 1
* 3390 1
* 3392 5
= 12026 1
+ 55 326
+ 233 2423
= 12029 1
+ 1 326
+ 5 2423
= 12032 8
refl 12031
law 12034
subst 12033 326 1043 5421 12035
+ 1 2423
= 12029 12037
refl 12028
law 12039
subst 12038 55 1 2313 12040
subst 12030 12031 11648 12036 12041
spec 3413 1 3420
subst 12027 12028 11648 12042 12043
= 640 64
refl 376
law 12046
subst 12045 371 3390 3449 12047
subst 12024 12025 11648 12044 12048
refl 516
law 12050
subst 12023 376 11648 12049 12051
subst 11973 12005 11974 12022 12052
subst 11973 11974 11649 12004 12053
refl 518
law 12055
subst 11972 516 11649 12054 12056
subst 11647 11965 11650 11970 12057
subst 11647 11650 11579 11964 12058
refl 519
law 12060
subst 11646 518 11579 12059 12061
subst 11169 11580 11180 11645 12062
subst 11169 11180 523 11575 12063
gen 12064
gen 12065
gen 12066
gen 12067
mp 528 11165 12068
intro 12069
imp 495 9935
all 12071
imp 12072 89
all 12073
imp 12074 89
imp 204 12075
all 12076
spec 12076 1 1660
mp 92 12078 2531
intro 12079
imp 375 9935
all 12081
imp 12082 89
all 12083
imp 12084 89
imp 451 12085
imp 12076 12086
all 12087
imp 2178 506
all 12089
imp 12090 89
all 12091
imp 12092 89
imp 97 12093
ind 12076
* 6 112
s 12096
* 12097 1
* 253 0
s 12099
= 12098 12100
imp 12101 89
all 12102
imp 12103 89
imp 2178 12104
all 12105
spec 12091 0 1660
mp 12106 12107 2206
intro 12108
intro 12109
mp 12094 12095 12110
spec 9134 5 9135
mp 102 12112 9137
mp 451 12113 1660
mp 204 1660 12114
= 7 633
imp 12116 89
all 12117
imp 12118 89
* 8611 17
s 12120
= 9945 12121
imp 12122 89
all 12123
imp 12124 89
imp 12119 12125
all 12126
imp 12127 89
all 12128
imp 12129 89
* 456 5
= 12131 10149
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
= 113 112
imp 12138 89
all 12139
imp 12140 89
* 586 5
= 12142 10160
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 3133 12149
imp 10088 12150
imp 8609 12151
imp 8606 12152
imp 8160 8659
imp 317 12154
all 12155
* 757 5
s 10185
= 12157 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 451 12165
imp 8740 12166
imp 12156 12167
imp 8655 12168
all 12169
= 304 591
imp 12171 89
all 12172
imp 12173 89
= 59 762
imp 12175 89
all 12176
imp 12177 89
imp 436 12178
imp 317 12179
all 12180
* 790 5
* 7866 1
s 12183
= 12182 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 451 12191
imp 447 12192
imp 12181 12193
imp 12174 12194
all 12195
all 12196
spec 472 112 1660
spec 12197 17 12198
spec 12170 17 12199
spec 12153 5 12200
mp 432 12201 1660
mp 443 12202 1660
spec 92 17 1660
mp 12141 12203 12204
mp 812 12205 1660
= 7 635
imp 12207 89
all 12208
imp 12209 89
* 10290 17
s 12211
= 10322 12212
imp 12213 89
all 12214
imp 12215 89
imp 12210 12216
all 12217
imp 12218 89
all 12219
imp 12220 89
= 7 861
imp 12222 89
all 12223
imp 12224 89
* 8884 1
* 8915 17
s 12227
= 12226 12228
imp 12229 89
all 12230
imp 12231 89
imp 12225 12232
all 12233
imp 12234 89
all 12235
imp 12236 89
* 127 12212
+ 12238 17
* 10290 12239
s 12240
= 10322 12241
imp 12242 89
all 12243
imp 12244 89
imp 12210 12245
all 12246
* 17 10149
+ 12248 1
spec 12235 12249 1660
* 790 1
= 12251 5
imp 12252 89
all 12253
imp 12254 89
s 10399
* 9994 12256
* 112 12256
+ 12258 5
* 8611 12259
s 12260
= 1 12241
* 10290 1
s 12263
* 127 12264
+ 12265 1
* 10290 12266
s 12267
* 10292 12264
= 12268 12269
* 8915 1
s 12271
* 5 12272
+ 12273 1
* 8915 12274
s 12275
* 8915 5
s 12277
* 12278 12272
= 12276 12279
all 12280
spec 483 8611 1660
spec 12281 112 12282
spec 12270 5 12283
refl 12261
law 12285
subst 12262 12261 12257 12284 12286
imp 2937 89
* 10292 12212
= 10322 12289
imp 12290 89
all 12291
imp 12292 89
* 8915 267
s 12294
= 12251 12295
imp 12296 89
all 12297
imp 12298 89
* 12295 5
= 12251 12300
imp 12301 89
all 12302
imp 12303 89
imp 12299 12304
= 10242 17
imp 12306 89
all 12307
imp 12308 89
= 10242 69
imp 12310 89
all 12311
imp 12312 89
imp 12309 12313
all 12314
* 193 584
s 12316
spec 337 12317 1660
spec 12315 9994 12318
spec 12305 12256 12319
= 12226 12295
imp 12321 89
all 12322
imp 12323 89
imp 10319 12324
spec 12325 1 1660
spec 209 127 9882
spec 340 1 1660
spec 339 127 12328
mp 12210 12329 1660
mp 8013 12327 12330
mp 12288 12331 1660
mp 2497 12326 12332
mp 10326 12320 12333
mp 12293 1660 12334
intro 12335
* 8915 112
s 12337
* 12295 12338
= 12226 12339
imp 12340 89
all 12341
imp 12342 89
subst 2512 1 127 1660 2514
* 861 762
s 12345
* 12346 1
= 12347 5
imp 12348 89
all 12349
imp 12350 89
* 12256 9994
= 1 12289
* 10292 1
* 1 10292
= 12354 12355
spec 66 9994 1660
spec 12356 12256 12357
refl 12257
law 12359
subst 12353 12257 12352 12358 12360
* 7836 1
= 12362 12212
imp 12363 89
all 12364
imp 12365 89
= 12347 12338
imp 12367 89
all 12368
imp 12369 89
* 12338 5
= 12347 12371
imp 12372 89
all 12373
imp 12374 89
imp 12370 12375
* 1281 795
s 12377
* 12378 1
= 12379 17
imp 12380 89
all 12381
imp 12382 89
= 12379 69
imp 12384 89
all 12385
imp 12386 89
imp 12383 12387
all 12388
spec 337 7807 1660
spec 12389 12256 12390
spec 12376 9994 12391
* 7807 17
= 12393 12256
spec 12364 17 1660
mp 12394 12395 1660
intro 12396
mp 12366 12392 12397
subst 12351 12352 12257 12361 12398
subst 12343 127 1 12344 12399
mp 12293 1660 12400
intro 12401
mp 12288 12336 12402
intro 12403
dne 12404
subst 12255 12257 12261 12287 12405
intro 12406
gen 12407
mp 12247 12250 12408
intro 12409
mp 12237 1660 12410
intro 12411
gen 12412
mp 12134 1660 12413
intro 12414
dne 12415
mp 12221 1660 12416
intro 12417
gen 12418
mp 12137 12206 12419
intro 12420
dne 12421
mp 12130 1660 12422
intro 12423
gen 12424
mp 12074 12115 12425
intro 12426
dne 12427
intro 12428
intro 12429
gen 12430
mp 12088 12111 12431
mp 12077 12080 12432
intro 12433
intro 12434
gen 12435
gen 12436
mp 515 12070 12437
intro 12438
* 17 3204
+ 12440 5
* 112 12441
s 12442
= 12443 1
* 17 17
* 5 12445
* 1 12446
+ 1364 2873
+ 12447 12448
+ 51 12449
s 421
* 12451 3204
= 1 12452
= 12452 1
+ 51 2873
+ 51 1364
* 12455 12456
+ 51 3980
* 12458 3239
= 12459 1
+ 12447 2873
+ 12456 12461
* 5 11173
+ 12463 3980
+ 3239 12464
= 12465 1
+ 1364 12461
+ 51 12467
+ 3238 12464
+ 51 12469
= 12470 304
+ 12463 1
+ 3238 12472
+ 3238 1
+ 12463 12474
= 12473 12475
+ 3243 8
+ 5 3244
= 12477 12478
all 12479
spec 34 1364 1660
spec 12480 12447 12481
spec 12476 2873 12482
refl 12468
law 12484
subst 12471 12467 12449 12483 12485
+ 3239 1
+ 51 12474
= 12487 12488
+ 3414 1
= 12490 11980
all 12491
spec 23 51 1660
spec 12492 1364 12493
spec 12489 12461 12494
subst 12466 12468 12450 12486 12495
* 51 12456
* 2873 12456
+ 12497 12498
* 51 3239
* 3980 3239
+ 12500 12501
= 12502 1
+ 12456 12498
+ 3239 12501
= 12505 12487
= 12501 1
+ 2873 12447
+ 3980 1
+ 1 3980
= 12509 12510
spec 15 2873 1660
spec 12511 12447 12512
* 2873 1364
+ 11474 12514
* 3980 51
* 3980 3238
+ 12516 12517
= 12518 1
+ 2873 12514
+ 3980 12517
= 12521 12509
= 12517 1
* 1 12445
* 5 12524
* 5 11172
* 17 12526
= 12527 1
* 64 12445
spec 11483 12445 11484
* 59 12445
* 69 11172
* 1 11172
= 12532 12533
= 70 1364
spec 66 5 1660
spec 12535 1 12536
refl 12531
law 12538
subst 12534 59 64 12537 12539
= 1 12532
spec 4600 1 4601
spec 84 12445 12542
subst 12541 12531 12525 12543 12539
subst 12528 12531 12529 12540 12544
subst 12528 12529 12447 12530 12545
* 17 1364
* 5 12547
* 112 3238
* 17 12549
= 12550 70
= 12549 1
* 1364 17
* 3238 1
* 5 326
= 12554 12555
spec 85 17 2898
spec 12556 17 12557
* 70 17
* 148 112
= 12560 1043
= 326 1043
spec 66 17 1660
spec 12562 1 12563
refl 12559
law 12565
subst 12561 70 1364 12564 12566
= 1 12560
spec 11413 1 11414
spec 4599 17 12569
subst 12568 12559 12547 12570 12566
subst 12552 12559 12553 12567 12571
subst 12552 12553 12524 12558 12572
refl 12548
law 12574
subst 12551 12547 12524 12573 12575
* 17 326
= 11501 12577
spec 4600 17 4601
spec 12578 1364 12579
subst 12523 12548 12525 12576 12580
subst 12523 12525 12447 12546 12581
refl 12520
law 12583
subst 12522 12514 12447 12582 12584
+ 1 12517
= 12518 12586
spec 53 2873 1660
refl 12515
law 12589
subst 12587 11474 2873 12588 12590
subst 12519 12520 12508 12585 12591
* 3980 304
+ 12516 11501
= 12593 12594
* 4581 8
+ 4584 11410
= 12596 12597
all 12598
spec 74 2873 1660
spec 12599 51 12600
spec 12595 1364 12601
subst 12507 12515 12508 12592 12602
subst 12507 12508 12461 12513 12603
refl 12504
law 12605
subst 12506 12498 12461 12604 12606
+ 1 12501
= 12502 12608
= 12500 1
* 51 51
* 51 1364
+ 12611 12612
* 51 3238
+ 12611 12614
= 12615 1
+ 51 12612
+ 51 12614
= 12618 304
spec 56 1364 1660
refl 12617
law 12621
subst 12619 12612 1364 12620 12622
+ 1 12614
= 12615 12624
spec 56 51 1660
refl 12613
law 12627
subst 12625 12611 51 12626 12628
subst 12616 12617 12456 12623 12629
* 51 304
+ 12611 55
= 12631 12632
spec 11949 51 11950
spec 12633 1364 12634
subst 12610 12613 12456 12630 12635
refl 12499
law 12637
subst 12609 12497 12456 12636 12638
subst 12503 12504 12462 12607 12639
* 12458 1
+ 55 11501
= 12641 12642
spec 3418 2873 3419
spec 12643 12456 12644
subst 12460 12499 12462 12640 12645
subst 12460 12462 12450 12496 12646
* 12455 474
* 12458 3204
= 12649 12641
= 3204 1
+ 1364 51
+ 1 3238
= 12474 12653
spec 15 1364 1660
spec 12654 51 12655
s 1364
= 1 3242
= 3242 1
+ 1364 0
s 12660
= 3264 193
add0 1364
law 12663
refl 12661
law 12665
subst 12662 12660 1364 12664 12666
addS 1364 0
law 12668
subst 12659 12661 12657 12667 12669
refl 12652
law 12671
subst 12658 12652 12657 12670 12672
= 3204 193
refl 474
law 12675
subst 12674 70 1364 12564 12676
subst 12651 12657 12652 12673 12677
subst 12651 12652 12456 12656 12678
refl 12648
law 12680
subst 12650 474 12456 12679 12681
* 1 3204
= 12452 12683
= 12451 1
+ 2873 51
spec 12511 51 12512
s 2873
+ 3980 51
= 1 12689
= 12689 1
+ 2873 0
s 12692
+ 3980 0
s 12694
= 12695 193
add0 2873
law 12697
refl 12693
law 12699
subst 12696 12692 2873 12698 12700
addS 2873 0
law 12702
subst 12691 12693 12688 12701 12703
refl 12686
law 12705
subst 12690 12686 12688 12704 12706
= 12451 193
spec 12562 5 12563
refl 479
law 12710
subst 12708 69 2873 12709 12711
subst 12685 12688 12686 12707 12712
subst 12685 12686 12455 12687 12713
refl 480
law 12715
subst 12684 479 12455 12714 12716
subst 12454 12648 12457 12682 12717
subst 12454 12457 12450 12647 12718
subst 12453 480 12450 12719 12716
+ 12449 51
+ 3238 3980
+ 12463 12722
+ 12723 51
= 12724 1
+ 51 12448
+ 12447 12726
+ 12463 304
+ 51 12472
= 12728 12729
* 17 11194
+ 12731 8
+ 12731 1
+ 5 12733
= 12732 12734
all 12735
spec 34 12447 1660
spec 12736 51 12737
spec 12730 12448 12738
+ 12448 51
+ 12447 12740
+ 12722 51
+ 12463 12742
= 12743 12472
= 12742 1
+ 1364 12455
+ 3238 304
= 12747 12488
spec 12480 51 12481
spec 12748 2873 12749
+ 1364 12686
+ 3238 12689
= 12752 12474
refl 12751
law 12754
subst 12753 12686 12455 12687 12755
+ 12722 1
+ 3238 12509
= 12757 12758
+ 3243 5
+ 12760 1
= 12761 12477
all 12762
spec 23 1364 1660
spec 12763 2873 12764
spec 12759 51 12765
subst 12745 12751 12746 12756 12766
subst 12745 12746 12726 12750 12767
refl 12741
law 12769
subst 12744 12740 12726 12768 12770
+ 12723 1
+ 12463 12757
= 12772 12773
+ 12731 5
+ 12775 1
= 12776 12732
all 12777
spec 23 12447 1660
spec 12778 12448 12779
spec 12774 51 12780
subst 12725 12741 12727 12771 12781
subst 12725 12727 12450 12739 12782
s 12449
= 1 12724
+ 12449 0
s 12786
+ 12723 0
s 12788
= 12789 193
add0 12449
law 12791
refl 12787
law 12793
subst 12790 12786 12449 12792 12794
addS 12449 0
law 12796
subst 12725 12787 12784 12795 12797
refl 12721
law 12799
subst 12785 12721 12784 12798 12800
= 12443 193
= 12442 1
* 1 2873
+ 12804 5
+ 1 12805
* 17 12806
* 5 3980
+ 12808 17
+ 5 12809
* 112 12810
= 12811 1
* 17 12805
+ 70 12813
* 112 12809
+ 148 12815
= 12816 1
+ 1364 12813
+ 3238 12815
= 12819 12474
= 12815 1
* 17 12804
+ 12822 69
* 112 12808
+ 12824 421
= 12825 1
+ 12447 69
+ 12463 421
= 12828 12472
refl 12827
law 12830
subst 12829 69 2873 12709 12831
+ 1 421
= 12825 12833
= 12824 1
* 17 2873
* 1 12836
* 5 11846
= 12838 59
= 11846 1
* 2873 17
spec 12578 17 12579
* 69 17
= 11852 1043
refl 12843
law 12845
subst 12844 69 2873 12709 12846
= 1 11852
* 112 70
= 1220 12849
spec 11413 5 11414
spec 12850 17 12851
subst 12848 12843 12836 12852 12846
subst 12840 12843 12841 12847 12853
subst 12840 12841 12446 12842 12854
refl 12837
law 12856
subst 12839 12836 12446 12855 12857
* 1364 2873
spec 12556 2873 12557
* 70 2873
* 148 3980
= 12862 11171
refl 12861
law 12864
subst 12863 70 1364 12564 12865
= 1 12862
spec 4599 2873 12569
subst 12867 12861 12822 12868 12865
subst 12835 12861 12859 12866 12869
subst 12835 12859 12837 12860 12870
subst 12835 12837 12447 12858 12871
refl 12823
law 12873
subst 12834 12822 12447 12872 12874
subst 12826 12827 12461 12832 12875
+ 12808 1
* 112 12877
+ 12824 326
= 12878 12879
spec 11383 12804 11384
spec 12880 5 12881
subst 12821 12823 12461 12876 12882
refl 12818
law 12884
subst 12820 12813 12461 12883 12885
+ 1 12815
= 12816 12887
refl 12814
law 12889
subst 12888 70 1364 12564 12890
subst 12817 12818 12467 12886 12891
spec 11383 1 11384
spec 10589 12805 12893
subst 12812 12814 12467 12892 12894
subst 12812 12467 12449 12483 12895
= 12442 326
= 12441 1
+ 12805 1
+ 12809 5
= 12900 1
+ 12804 13
+ 12808 8
+ 5 12877
= 12903 12904
* 17 4581
+ 12906 8
+ 12906 1
+ 5 12908
= 12907 12909
all 12910
spec 34 12804 1660
spec 12911 1 12912
spec 12905 5 12913
+ 12804 8
+ 12808 18
= 12916 12877
refl 12915
law 12918
subst 12917 8 13 10771 12919
+ 12809 1
+ 12808 25
= 12921 12922
+ 12906 5
+ 12924 1
= 12925 12907
all 12926
spec 23 12804 1660
spec 12927 5 12928
spec 12923 1 12929
subst 12901 12915 12902 12920 12930
subst 12901 12902 12806 12914 12931
= 12441 13
= 12440 1
* 5 12456
* 17 3239
= 12936 1
+ 5 12804
spec 9908 12804 9909
* 5 1364
+ 10573 12940
* 17 3238
+ 10576 12942
= 12943 1
+ 5 12940
+ 17 12942
= 12946 25
= 12942 1
* 64 17
spec 11483 17 11484
* 59 17
* 69 112
= 12952 1043
refl 12951
law 12954
subst 12953 59 64 12537 12955
= 1 12952
spec 84 17 12542
subst 12957 12951 12940 12958 12955
subst 12948 12951 12949 12956 12959
subst 12948 12949 12804 12950 12960
refl 12945
law 12962
subst 12947 12940 12804 12961 12963
+ 1 12942
= 12943 12965
refl 12941
law 12967
subst 12966 10573 5 5216 12968
subst 12944 12945 12938 12964 12969
spec 10605 1364 10606
subst 12937 12941 12938 12970 12971
subst 12937 12938 12805 12939 12972
= 12440 70
refl 475
law 12975
subst 12974 474 12456 12679 12976
subst 12934 12935 12805 12973 12977
refl 476
law 12979
subst 12933 475 12805 12978 12980
subst 12898 12899 12806 12932 12981
refl 477
law 12983
subst 12897 476 12806 12982 12984
subst 12803 12807 12449 12896 12985
refl 478
law 12987
subst 12802 477 12449 12986 12988
subst 12444 12784 12721 12801 12989
subst 12444 12721 12450 12783 12990
subst 12444 12450 480 12720 12991
gen 12992
gen 12993
gen 12994
mp 484 12439 12995
intro 12996
* 7189 5
* 7807 1
s 12999
= 12998 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
= 58 267
imp 13008 89
all 13009
spec 8608 193 1660
spec 308 1 1660
mp 308 13011 13012
= 113 127
imp 13014 89
all 13015
imp 13016 89
imp 707 186
imp 8459 13018
spec 2195 17 2196
spec 13019 112 13020
+ 193 5
= 13022 17
spec 493 5 1660
+ 6 17
= 13025 1
+ 51 13
+ 168 5
= 1 13028
= 13028 1
+ 5478 5
= 13031 1
+ 51 18
= 13033 304
refl 11980
law 13035
subst 13034 8 13 10771 13036
+ 5478 1
+ 51 25
= 13038 13039
spec 12492 5 12493
spec 13040 1 13041
subst 13032 11980 13027 13037 13042
= 13028 13
= 168 1
spec 9908 51 9909
= 1 5505
= 5505 1
= 5512 193
add0 5
law 13050
refl 2399
law 13052
subst 13049 2398 5 13051 13053
addS 5 0
law 13055
subst 13048 2399 6 13054 13056
refl 2393
law 13058
subst 13047 2393 6 13057 13059
subst 13045 2393 3414 13046 13060
refl 7
law 13062
subst 13044 6 3414 13061 13063
subst 13030 12490 13027 13043 13064
subst 13029 7 13027 13065 13063
+ 304 5
spec 12492 1 12493
spec 12491 5 13068
= 13025 42
refl 13022
law 13071
subst 13070 193 304 2419 13072
subst 13026 13067 13027 13069 13073
subst 13026 13027 7 13066 13074
subst 13026 7 17 1660 13075
mp 13023 13024 13076
intro 13077
mp 495 13021 13078
mp 13017 13079 1660
mp 3133 13013 13080
* 8762 5
s 12362
= 13082 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
* 7189 1
* 7188 7188
* 7188 13092
s 13093
= 13091 13094
imp 13095 89
all 13096
= 304 7188
imp 13098 89
all 13099
imp 13100 89
spec 419 452 1660
= 304 640
imp 13103 89
all 13104
imp 13105 89
imp 317 13106
imp 10096 13107
spec 324 168 1660
spec 13108 267 13109
mp 10092 13110 10127
mp 8655 13111 1660
mp 13101 13102 13112
* 635 762
s 13114
* 13115 5
s 12347
= 13116 13117
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
* 633 8761
* 3163 13125
+ 13126 5
* 8762 13127
= 13128 13083
imp 13129 89
all 13130
imp 13131 89
* 371 7188
* 3203 13133
+ 13134 1
spec 13122 13135 1660
* 7189 13135
* 7807 13134
s 13138
= 13137 13139
spec 13130 13134 1660
= 13128 1
* 7189 13134
+ 13143 13091
* 8762 13126
+ 13145 13082
= 13146 1
+ 13143 13094
* 8761 8761
* 8761 13149
s 13150
+ 13145 13151
= 13152 1
* 585 13134
s 13154
+ 13143 13155
* 7745 13126
s 13157
+ 13145 13158
= 13159 1
+ 7189 585
* 13161 13134
s 13162
+ 8762 7745
* 13164 13126
s 13165
* 1 13126
s 13167
= 13166 13168
= 1 7836
= 7836 1
+ 371 168
* 13172 584
s 13173
+ 633 371
* 13175 591
s 13176
= 13177 1
+ 7188 585
s 13179
= 1 13164
+ 8762 1
+ 8761 1
s 13183
= 13182 13184
spec 11 7188 1660
spec 13185 585 13186
refl 13161
law 13188
subst 13181 13161 13180 13187 13189
= 13177 193
* 13175 1
+ 643 376
= 13192 13193
+ 635 5
* 13195 1
+ 9362 59
= 13196 13197
all 13198
spec 80 371 1660
spec 13199 168 13200
spec 13194 584 13201
refl 13174
law 13203
subst 13191 13173 13179 13202 13204
subst 13178 13180 13161 13190 13205
s 2888
= 7836 13207
+ 371 17
s 13209
= 1 13175
addS 371 17
law 13212
refl 13172
law 13214
subst 13211 13172 13210 13213 13215
= 635 193
+ 633 112
= 1 13218
refl 13209
law 13220
subst 13219 13209 127 1660 13221
refl 633
law 13223
subst 13217 127 13209 13222 13224
subst 10742 13210 13172 13216 13225
refl 7807
law 13227
subst 13208 633 13172 13226 13228
subst 13171 13174 13161 13206 13229
subst 13170 7807 13161 13230 13228
refl 13163
law 13232
subst 13169 13161 7807 13231 13233
+ 13143 13154
s 13235
+ 13145 13157
s 13237
= 13238 193
= 1 13165
* 13164 1
* 8762 1
* 7745 1
+ 13242 13243
= 13241 13244
+ 13115 5
* 13246 1
* 13115 1
+ 13248 59
= 13247 13249
all 13250
spec 80 7189 1660
spec 13251 585 13252
spec 13245 13134 13253
refl 13162
law 13255
subst 13240 13162 13235 13254 13256
refl 13236
law 13258
subst 13239 13235 13162 13257 13259
addS 13143 13154
law 13261
subst 13160 13236 13163 13260 13262
subst 13160 13163 13139 13234 13263
+ 13145 193
= 13152 13265
= 1 13157
= 13157 1
* 168 3203
* 584 13133
* 13269 13270
* 591 13125
* 1 13272
= 13273 13150
* 371 3163
= 1 13275
= 13275 1
* 168 5
* 371 13278
* 371 17
* 633 13280
= 13281 643
refl 13279
law 13283
subst 13282 13278 584 1660 13284
+ 12808 3238
+ 2873 13286
+ 5 13287
= 1 13281
= 13281 1
+ 5 2873
* 3390 13291
* 3392 11175
= 13293 1
+ 13291 13286
+ 11175 1
+ 17 12509
= 13296 13297
spec 10480 2873 10481
spec 13298 13286 13299
* 51 13291
* 112 13291
+ 13301 13302
* 51 11175
* 127 11175
+ 13304 13305
= 13306 1
+ 13291 13302
+ 11175 13305
= 13309 13296
= 13305 1
+ 3238 12808
spec 3246 12808 3247
* 112 2873
+ 148 13314
* 127 3980
+ 146 13316
= 13317 1
+ 3238 13314
+ 3243 13316
= 13320 3244
= 13316 1
* 5 421
* 17 4571
= 13324 70
refl 13323
law 13326
subst 13325 421 3980 11553 13327
* 3238 17
spec 4596 17 4602
* 148 17
* 146 112
= 13332 1043
refl 13331
law 13334
subst 13333 148 3238 3253 13335
= 1 13332
spec 4611 17 4617
subst 13337 13331 13314 13338 13335
subst 13322 13331 13329 13336 13339
subst 13322 13329 13323 13330 13340
subst 13322 13323 12808 13328 13341
refl 13319
law 13343
subst 13321 13314 12808 13342 13344
+ 1 13316
= 13317 13346
refl 13315
law 13348
subst 13347 148 3238 3253 13349
subst 13318 13319 13312 13345 13350
* 127 25
+ 146 1413
= 13352 13353
* 267 8
+ 2462 1268
= 13355 13356
all 13357
spec 74 112 1660
spec 13358 5 13359
spec 13354 2873 13360
subst 13311 13315 13312 13351 13361
subst 13311 13312 13286 13313 13362
refl 13308
law 13364
subst 13310 13302 13286 13363 13365
+ 1 13305
= 13306 13367
= 13304 1
* 51 2873
+ 233 13370
+ 2367 11925
= 13372 1
+ 5 13370
+ 17 11925
= 13375 25
spec 56 2873 1660
refl 13374
law 13378
subst 13376 13370 2873 13377 13379
+ 1 11925
= 13372 13381
refl 13371
law 13383
subst 13382 233 5 3406 13384
subst 13373 13374 13291 13380 13385
spec 11945 2873 11951
subst 13369 13371 13291 13386 13387
refl 13303
law 13389
subst 13368 13301 13291 13388 13390
subst 13307 13308 13295 13366 13391
spec 3413 13291 3420
subst 13294 13303 13295 13392 13393
subst 13294 13295 13288 13300 13394
* 3390 13278
* 3392 13280
= 13397 3411
= 13280 1
* 5478 5
* 3390 17
= 13401 1
+ 233 69
+ 2367 421
= 13404 1
+ 5 69
+ 17 421
= 13407 25
refl 13406
law 13409
subst 13408 69 2873 12709 13410
= 13404 12833
refl 13403
law 13413
subst 13412 233 5 3406 13414
subst 13405 13406 13291 13411 13415
= 12025 12028
spec 3418 17 3419
spec 13417 5 13418
subst 13402 13403 13291 13416 13419
= 13280 1364
refl 13278
law 13422
subst 13421 168 5478 5523 13423
subst 13399 13400 13291 13420 13424
refl 13396
law 13426
subst 13398 13278 13291 13425 13427
* 1 13280
= 13281 13429
subst 13430 371 3390 3449 13284
subst 13290 13396 13292 13428 13431
subst 13290 13292 13288 13395 13432
subst 13289 13279 13288 13433 13284
* 5478 3387
+ 17 3243
* 3390 13436
= 13437 1
+ 2873 12808
+ 3387 13439
+ 3980 12906
+ 13436 13441
= 13442 1
+ 3238 13439
+ 5 13444
+ 3243 13441
+ 17 13446
= 13447 25
= 13446 1
+ 2873 13312
+ 3243 12906
+ 3980 13451
= 13452 12509
refl 13450
law 13454
subst 13453 13312 13286 13313 13455
+ 3243 12509
+ 3980 3244
= 13457 13458
+ 869 8
+ 869 1
+ 5 13461
= 13460 13462
all 13463
spec 34 3238 1660
spec 13464 2873 13465
spec 13459 12808 13466
subst 13449 13450 13287 13456 13467
refl 13445
law 13469
subst 13448 13444 13287 13468 13470
+ 13436 1
+ 17 3244
= 13472 13473
spec 10480 3238 10481
spec 13474 13439 13475
subst 13443 13445 13288 13471 13476
* 51 3387
* 17 3387
+ 13478 13479
* 51 13436
* 112 13436
+ 13481 13482
= 13483 1
+ 3387 13479
+ 13436 13482
= 13486 13472
= 13482 1
+ 69 12942
* 112 3243
+ 421 13490
= 13491 1
+ 2873 12942
+ 3980 13490
= 13494 12509
= 13490 1
* 2873 112
spec 12578 112 12579
* 421 127
= 13499 3250
refl 12952
law 13501
subst 13500 69 2873 12709 13502
= 1 13499
spec 12850 112 12851
subst 13504 12952 12942 13505 13502
subst 13496 12952 13497 13503 13506
subst 13496 13497 12808 13498 13507
refl 13493
law 13509
subst 13495 12942 12808 13508 13510
+ 1 13490
= 13491 13512
refl 13489
law 13514
subst 13513 69 2873 12709 13515
subst 13492 13493 13439 13511 13516
* 112 25
+ 421 326
= 13518 13519
spec 11383 5 11384
spec 13520 3238 13521
subst 13488 13489 13439 13517 13522
refl 13485
law 13524
subst 13487 13479 13439 13523 13525
+ 1 13482
= 13483 13527
= 13481 1
+ 233 12614
* 51 3243
+ 2367 13531
= 13532 1
+ 5 12614
+ 17 13531
= 13535 25
spec 56 3238 1660
refl 13534
law 13538
subst 13536 12614 3238 13537 13539
+ 1 13531
= 13532 13541
refl 13530
law 13543
subst 13542 233 5 3406 13544
subst 13533 13534 3387 13540 13545
spec 11945 3238 11951
subst 13529 13530 3387 13546 13547
refl 13480
law 13549
subst 13528 13478 3387 13548 13550
subst 13484 13485 13440 13526 13551
spec 13417 3387 13418
subst 13438 13480 13440 13552 13553
subst 13438 13440 13288 13477 13554
* 5478 3203
* 3390 3163
= 13557 12025
refl 13556
law 13559
subst 13558 3203 3387 3453 13560
* 1 3163
= 13275 13562
refl 13269
law 13564
subst 13563 168 5478 5523 13565
subst 13277 13556 13435 13561 13566
subst 13277 13435 13288 13555 13567
subst 13277 13288 13279 13434 13568
subst 13277 13279 7188 13285 13569
subst 13276 13269 7188 13570 13565
* 8761 1
= 13572 13150
= 1 13272
= 13272 1
* 584 371
* 13576 7188
* 591 633
* 13578 8761
* 1 8761
= 13579 13580
spec 2889 371 2890
refl 13577
law 13583
subst 13581 13576 7188 13582 13584
= 1 13579
* 13578 1
* 591 643
= 13587 13588
spec 2917 371 2918
spec 13589 7188 13590
subst 13586 13577 13270 13591 13584
subst 13575 13577 13092 13585 13592
refl 13270
law 13594
subst 13574 13270 13092 13593 13595
refl 13093
law 13597
subst 13573 13092 13270 13596 13598
subst 13274 7188 13269 13571 13599
* 3163 1
* 7745 13601
* 13275 1630
= 13602 13603
* 7791 59
* 640 1849
= 13605 13606
all 13607
* 6122 59
* 1016 70
= 13609 13610
all 13611
all 13612
spec 427 168 1660
spec 13613 584 13614
spec 13608 3203 13615
spec 13604 13133 13616
subst 13268 13271 13093 13600 13617
refl 13154
law 13619
subst 13267 13154 13093 13618 13620
refl 13148
law 13622
subst 13266 13093 13154 13621 13623
subst 13153 13156 13139 13264 13624
+ 13145 1
= 13146 13626
refl 13144
law 13628
subst 13627 13091 13094 1660 13629
subst 13147 13148 13139 13625 13630
+ 13126 1
* 8762 13632
+ 13145 13242
= 13633 13634
* 13115 8
+ 13116 13248
= 13636 13637
all 13638
spec 74 7189 1660
spec 13639 13134 13640
spec 13635 1 13641
subst 13142 13144 13139 13631 13642
mp 13140 13141 13643
intro 13644
mp 13132 13136 13645
intro 13646
mp 13124 1660 13647
intro 13648
gen 13649
mp 13097 13113 13650
intro 13651
dne 13652
mp 13090 1660 13653
intro 13654
gen 13655
mp 13010 13081 13656
intro 13657
dne 13658
mp 13007 1660 13659
intro 13660
gen 13661
mp 450 1660 13662
intro 13663
dne 13664
intro 13665
intro 13666
intro 13667
intro 13668
gen 13669
gen 13670
gen 13671
gen 13672
mp 473 12997 13673
intro 13674
* 4571 69
= 13676 1
* 112 83
* 112 69
* 127 13679
= 13680 1
* 112 11482
* 146 148
= 1 13683
spec 4611 70 4617
refl 423
law 13686
subst 13684 423 13682 13685 13687
= 13680 1413
= 13679 1
* 17 148
= 1 13691
= 13691 1
= 13691 70
refl 11482
law 13695
subst 13694 70 1364 12564 13696
subst 13693 12940 12804 12961 13697
subst 13692 11482 12804 13698 13696
* 17 64
= 13314 1
* 1 69
= 13323 59
refl 13702
law 13704
subst 13703 69 2873 12709 13705
* 1364 5
spec 12556 5 12557
* 70 5
= 13331 1364
refl 13709
law 13711
subst 13710 70 1364 12564 13712
= 1 13331
spec 4599 5 12569
subst 13714 13709 13700 13715 13712
subst 13701 13709 13707 13713 13716
subst 13701 13707 13702 13708 13717
subst 13701 13702 12804 13706 13718
= 13679 326
refl 83
law 13721
subst 13720 59 64 12537 13722
subst 13690 13700 12804 13719 13723
subst 13690 12804 11482 13699 13724
refl 13678
law 13726
subst 13689 83 11482 13725 13727
subst 13681 13682 423 13688 13728
spec 11861 59 11862
subst 13677 13678 423 13729 13730
gen 13731
gen 13732
gen 13733
gen 13734
mp 428 13675 13735
intro 13736
spec 410 1 1660
mp 317 13738 1660
* 168 1
* 17 12445
s 13741
= 13740 13742
imp 13743 89
all 13744
imp 13745 89
s 59
* 6 13747
= 13748 414
spec 13744 13747 1660
s 64
* 193 13751
* 1 1
* 1 13753
s 13754
= 13752 13755
subst 4005 5 193 1660 4007
* 6 5
s 13758
* 7424 13759
= 13760 1
+ 13753 13754
+ 13753 13762
+ 13753 13763
+ 1 13764
+ 1 13765
+ 1 13766
+ 51 13767
+ 51 13768
* 193 193
* 193 13770
s 13771
* 6 6
* 6 13773
s 13774
= 1 13775
= 13775 1
+ 13768 51
+ 412 413
+ 412 13779
+ 412 13780
+ 5 13781
+ 5 13782
+ 5 13783
+ 51 13784
+ 13785 51
= 13786 1
+ 13767 51
+ 51 13788
+ 13784 51
+ 51 13790
= 13791 304
= 13790 1
+ 51 13766
+ 1 13794
spec 11981 13766 11983
+ 13766 51
+ 1 13797
+ 13783 51
+ 5 13799
= 13800 8
= 13799 1
+ 51 13765
+ 1 13803
spec 11981 13765 11983
+ 13765 51
+ 1 13806
+ 13782 51
+ 5 13808
= 13809 8
= 13808 1
+ 51 13764
+ 1 13812
spec 11981 13764 11983
+ 13764 51
+ 1 13815
+ 13781 51
+ 5 13817
= 13818 8
= 13817 1
+ 51 13763
+ 13753 13821
+ 412 304
+ 412 1
+ 51 13824
= 13823 13825
+ 12445 8
+ 12445 1
+ 5 13828
= 13827 13829
all 13830
spec 34 13753 1660
spec 13831 51 13832
spec 13826 13763 13833
+ 13763 51
+ 13753 13835
+ 13780 51
+ 412 13837
= 13838 13824
= 13837 1
+ 51 13762
+ 13753 13841
spec 13826 13762 13833
+ 13762 51
+ 13753 13844
+ 13779 51
+ 412 13846
= 13847 13824
= 13846 1
+ 51 13754
+ 13753 13850
spec 13826 13754 13833
+ 13754 51
+ 13753 13853
+ 413 51
+ 412 13855
= 13856 13824
+ 413 1
+ 1 413
= 13858 13859
spec 15 13754 1660
spec 13860 51 13861
refl 13854
law 13863
subst 13857 13853 13850 13862 13864
+ 13779 1
+ 412 13858
= 13866 13867
+ 12445 5
+ 13869 1
= 13870 13827
all 13871
spec 23 13753 1660
spec 13872 13754 13873
spec 13868 51 13874
subst 13849 13854 13851 13865 13875
subst 13849 13851 13841 13852 13876
refl 13845
law 13878
subst 13848 13844 13841 13877 13879
+ 13780 1
+ 412 13866
= 13881 13882
spec 13872 13762 13873
spec 13883 51 13884
subst 13840 13845 13842 13880 13885
subst 13840 13842 13821 13843 13886
refl 13836
law 13888
subst 13839 13835 13821 13887 13889
+ 13781 1
+ 412 13881
= 13891 13892
spec 13872 13763 13873
spec 13893 51 13894
subst 13820 13836 13822 13890 13895
subst 13820 13822 13812 13834 13896
refl 13816
law 13898
subst 13819 13815 13812 13897 13899
+ 13782 1
+ 5 13891
= 13901 13902
spec 22 13764 10522
spec 13903 51 13904
subst 13811 13816 13813 13900 13905
subst 13811 13813 13803 13814 13906
refl 13807
law 13908
subst 13810 13806 13803 13907 13909
+ 13783 1
+ 5 13901
= 13911 13912
spec 22 13765 10522
spec 13913 51 13914
subst 13802 13807 13804 13910 13915
subst 13802 13804 13794 13805 13916
refl 13798
law 13918
subst 13801 13797 13794 13917 13919
+ 13784 1
+ 5 13911
= 13921 13922
spec 22 13766 10522
spec 13923 51 13924
subst 13793 13798 13795 13920 13925
subst 13793 13795 13768 13796 13926
refl 13789
law 13928
subst 13792 13788 13768 13927 13929
+ 13785 1
+ 51 13921
= 13931 13932
spec 12492 13767 12493
spec 13933 51 13934
subst 13787 13789 13769 13930 13935
s 13768
= 1 13786
+ 13768 0
s 13939
+ 13785 0
s 13941
= 13942 193
add0 13768
law 13944
refl 13940
law 13946
subst 13943 13939 13768 13945 13947
addS 13768 0
law 13949
subst 13787 13940 13937 13948 13950
refl 13778
law 13952
subst 13938 13778 13937 13951 13953
= 13775 193
= 13774 1
+ 1 13753
+ 1 13957
+ 51 13958
* 304 13959
+ 5 412
+ 5 13961
+ 51 13962
* 3414 13963
= 13964 1
+ 1 13763
+ 13959 13966
+ 5 13780
+ 13963 13968
= 13969 1
+ 13958 13966
+ 51 13971
+ 13962 13968
+ 51 13973
= 13974 304
= 13973 1
+ 13957 13966
+ 1 13977
+ 13961 13968
+ 5 13979
= 13980 8
= 13979 1
+ 13753 13966
+ 1 13983
+ 412 13968
+ 5 13985
= 13986 8
+ 412 8
+ 5 13824
= 13988 13989
spec 13831 1 13832
spec 13990 13763 13991
refl 13984
law 13993
subst 13987 13983 13765 13992 13994
+ 13961 1
= 13996 13989
spec 22 13753 10522
spec 13997 13966 13998
subst 13982 13984 13766 13995 13999
refl 13978
law 14001
subst 13981 13977 13766 14000 14002
+ 13962 1
+ 5 13996
= 14004 14005
spec 22 13957 10522
spec 14006 13966 14007
subst 13976 13978 13767 14003 14008
refl 13972
law 14010
subst 13975 13971 13767 14009 14011
+ 13963 1
+ 51 14004
= 14013 14014
spec 12492 13958 12493
spec 14015 13966 14016
subst 13970 13972 13768 14012 14017
* 51 13959
* 1 13959
+ 14019 14020
* 51 13963
* 5 13963
+ 14022 14023
= 14024 1
+ 13959 14020
+ 13963 14023
= 14027 14013
= 14023 1
* 1 13958
+ 52 14030
* 5 13962
+ 10573 14032
= 14033 1
+ 1 14030
+ 5 14032
= 14036 8
= 14032 1
* 1 13957
+ 13753 14039
* 5 13961
+ 412 14041
= 14042 13824
* 5 8
+ 412 59
= 14044 14045
spec 73 1 10626
spec 14046 13753 14047
refl 14040
law 14049
subst 14043 14039 13762 14048 14050
spec 14046 13957 14047
subst 14038 14040 13763 14051 14052
refl 14035
law 14054
subst 14037 14030 13763 14053 14055
+ 1 14032
= 14033 14057
refl 14031
law 14059
subst 14058 52 1 10634 14060
subst 14034 14035 13966 14056 14061
spec 10641 13958 10642
subst 14029 14031 13966 14062 14063
refl 14026
law 14065
subst 14028 14020 13966 14064 14066
+ 1 14023
= 14024 14068
= 14022 1
* 51 13958
+ 12611 14071
* 51 13962
+ 12611 14073
= 14074 1
+ 51 14071
+ 51 14073
= 14077 304
= 14073 1
* 51 13957
+ 55 14080
* 51 13961
+ 233 14082
= 14083 1
+ 1 14080
+ 5 14082
= 14086 8
= 14082 1
* 51 13753
+ 55 14089
* 51 412
+ 233 14091
= 14092 1
+ 1 14089
+ 5 14091
= 14095 8
spec 56 13753 1660
refl 14094
law 14098
subst 14096 14089 13753 14097 14099
+ 1 14091
= 14092 14101
refl 14090
law 14103
subst 14102 55 1 2313 14104
subst 14093 14094 13957 14100 14105
spec 11949 1 11950
spec 11948 13753 14107
subst 14088 14090 13957 14106 14108
refl 14085
law 14110
subst 14087 14080 13957 14109 14111
+ 1 14082
= 14083 14113
refl 14081
law 14115
subst 14114 55 1 2313 14116
subst 14084 14085 13958 14112 14117
spec 11948 13957 14107
subst 14079 14081 13958 14118 14119
refl 14076
law 14121
subst 14078 14071 13958 14120 14122
+ 1 14073
= 14074 14124
refl 14072
law 14126
subst 14125 12611 51 12626 14127
subst 14075 14076 13959 14123 14128
spec 12633 13958 12634
subst 14070 14072 13959 14129 14130
refl 14021
law 14132
subst 14069 14019 13959 14131 14133
subst 14025 14026 13967 14067 14134
spec 3418 1 3419
spec 3417 13959 14136
subst 13965 14021 13967 14135 14137
subst 13965 13967 13768 14018 14138
* 304 13770
* 3414 13773
= 14141 3415
= 13773 1
* 304 304
* 3414 3414
= 14145 1
+ 304 13957
spec 12491 13957 13068
* 1 304
+ 12631 14149
* 51 3414
* 5 3414
+ 14151 14152
= 14153 1
+ 304 14149
+ 3414 14152
= 14156 12490
= 14152 1
+ 52 13753
+ 10573 412
+ 1 412
= 14160 14161
refl 14159
law 14163
subst 14162 52 1 10634 14164
spec 10641 1 10642
subst 14158 14159 13957 14165 14166
refl 14155
law 14168
subst 14157 14149 13957 14167 14169
+ 1 14152
= 14153 14171
= 14151 1
+ 12611 233
= 14174 1
+ 51 55
+ 51 233
= 14177 304
refl 14176
law 14179
subst 14178 55 1 2313 14180
+ 1 233
= 14174 14182
refl 12632
law 14184
subst 14183 12611 51 12626 14185
subst 14175 14176 304 14181 14186
spec 12633 1 12634
subst 14173 12632 304 14187 14188
refl 14150
law 14190
subst 14172 12631 304 14189 14191
subst 14154 14155 14147 14170 14192
spec 3417 304 14136
subst 14146 14150 14147 14193 14194
subst 14146 14147 13959 14148 14195
* 304 193
* 3414 6
= 14198 3415
refl 14197
law 14200
subst 14199 193 304 2419 14201
* 1 6
= 13773 14203
refl 13770
law 14205
subst 14204 193 304 2419 14206
subst 14143 14197 14144 14202 14207
subst 14143 14144 13959 14196 14208
refl 14140
law 14210
subst 14142 13770 13959 14209 14211
* 1 13773
= 13774 14213
refl 13771
law 14215
subst 14214 193 304 2419 14216
subst 13956 14140 13960 14212 14217
subst 13956 13960 13768 14139 14218
refl 13772
law 14220
subst 13955 13771 13768 14219 14221
subst 13777 13937 13778 13954 14222
subst 13777 13778 13769 13936 14223
subst 13776 13772 13769 14224 14221
+ 51 304
+ 51 13957
* 14226 14227
+ 51 3414
+ 51 13961
* 14229 14230
= 14231 1
+ 1 13966
+ 51 14233
+ 14227 14234
+ 5 13968
+ 51 14236
+ 14230 14237
= 14238 1
+ 13957 14234
+ 51 14240
+ 13961 14237
+ 51 14242
= 14243 304
= 14242 1
+ 13753 14234
+ 1 14246
+ 412 14237
+ 5 14248
= 14249 8
= 14248 1
+ 13753 14233
+ 51 14252
+ 412 14236
+ 51 14254
= 14255 304
= 14254 1
spec 13990 13966 13991
subst 14257 13984 13766 13995 14258
refl 14253
law 14260
subst 14256 14252 13766 14259 14261
spec 13826 14233 13833
subst 14251 14253 13794 14262 14263
refl 14247
law 14265
subst 14250 14246 13794 14264 14266
spec 13997 14234 13998
subst 14245 14247 13795 14267 14268
subst 14245 13795 13768 13796 14269
refl 14241
law 14271
subst 14244 14240 13768 14270 14272
+ 14230 1
+ 51 13996
= 14274 14275
spec 12492 13957 12493
spec 14276 14234 14277
subst 14239 14241 13769 14273 14278
* 51 14227
* 304 14227
+ 14280 14281
* 51 14230
* 3414 14230
+ 14283 14284
= 14285 1
+ 14227 14281
+ 14230 14284
= 14288 14274
= 14284 1
+ 1 13762
+ 14227 14291
+ 5 13779
+ 14230 14293
= 14294 1
+ 13957 14291
+ 51 14296
+ 13961 14293
+ 51 14298
= 14299 304
= 14298 1
+ 13753 14291
+ 1 14302
+ 412 14293
+ 5 14304
= 14305 8
spec 13990 13762 13991
refl 14303
law 14308
subst 14306 14302 13966 14307 14309
spec 13997 14291 13998
subst 14301 14303 14233 14310 14311
refl 14297
law 14313
subst 14300 14296 14233 14312 14314
spec 14276 14291 14277
subst 14295 14297 14234 14315 14316
* 1 14227
+ 14280 14318
* 5 14230
+ 14283 14320
= 14321 1
+ 14227 14318
+ 14230 14320
= 14324 14274
= 14320 1
+ 52 14039
+ 10573 14041
= 14328 1
+ 1 14039
+ 5 14041
= 14331 8
refl 14330
law 14333
subst 14332 14039 13762 14048 14334
+ 1 14041
= 14328 14336
refl 14327
law 14338
subst 14337 52 1 10634 14339
subst 14329 14330 14291 14335 14340
spec 10641 13957 10642
subst 14326 14327 14291 14341 14342
refl 14323
law 14344
subst 14325 14318 14291 14343 14345
+ 1 14320
= 14321 14347
= 14283 1
+ 12611 14080
+ 12611 14082
= 14351 1
+ 51 14080
+ 51 14082
= 14354 304
refl 14353
law 14356
subst 14355 14080 13957 14109 14357
= 14351 14113
refl 14350
law 14360
subst 14359 12611 51 12626 14361
subst 14352 14353 14227 14358 14362
spec 12633 13957 12634
subst 14349 14350 14227 14363 14364
refl 14319
law 14366
subst 14348 14280 14227 14365 14367
subst 14322 14323 14292 14346 14368
spec 3417 14227 14136
subst 14290 14319 14292 14369 14370
subst 14290 14292 14234 14317 14371
refl 14287
law 14373
subst 14289 14281 14234 14372 14374
+ 1 14284
= 14285 14376
refl 14282
law 14378
subst 14377 14280 14227 14365 14379
subst 14286 14287 14235 14375 14380
* 14229 1
+ 55 3415
= 14382 14383
spec 3418 304 3419
spec 14384 14227 14385
subst 14232 14282 14235 14381 14386
subst 14232 14235 13769 14279 14387
* 193 1
s 14389
* 14226 14390
* 14229 13759
= 14392 14382
= 13759 1
+ 13957 51
+ 13961 51
= 14396 1
+ 51 13753
+ 1 14398
spec 11981 13753 11983
+ 13753 51
+ 1 14401
+ 412 51
+ 5 14403
= 14404 8
= 13824 14161
spec 15 13753 1660
spec 14406 51 14407
refl 14402
law 14409
subst 14405 14401 14398 14408 14410
spec 13997 51 13998
subst 14397 14402 14399 14411 14412
subst 14397 14399 14227 14400 14413
s 13957
= 1 14396
+ 13957 0
s 14417
+ 13961 0
s 14419
= 14420 193
add0 13957
law 14422
refl 14418
law 14424
subst 14421 14417 13957 14423 14425
addS 13957 0
law 14427
subst 14397 14418 14415 14426 14428
refl 14395
law 14430
subst 14416 14395 14415 14429 14431
= 13759 193
= 13758 1
* 304 1
* 3414 5
= 14436 1
+ 55 13753
+ 233 412
= 14439 14161
refl 14438
law 14441
subst 14440 55 1 2313 14442
spec 3417 1 14136
subst 14437 14438 13957 14443 14444
= 13758 64
refl 14389
law 14447
subst 14446 193 304 2419 14448
subst 14434 14435 13957 14445 14449
refl 14390
law 14451
subst 14433 14389 13957 14450 14452
subst 14394 14415 14395 14432 14453
subst 14394 14395 14227 14414 14454
refl 14391
law 14456
subst 14393 14390 14227 14455 14457
* 1 13759
= 13760 14459
s 193
= 7424 1
+ 304 51
+ 3414 51
= 14464 1
+ 51 2390
+ 51 2393
= 14467 304
refl 14466
law 14469
subst 14468 2390 304 2392 14470
spec 12491 51 13068
subst 14465 14466 14226 14471 14472
s 304
= 1 14464
+ 304 0
s 14476
+ 3414 0
s 14478
= 14479 193
add0 304
law 14481
refl 14477
law 14483
subst 14480 14476 304 14482 14484
addS 304 0
law 14486
subst 14465 14477 14474 14485 14487
refl 14463
law 14489
subst 14475 14463 14474 14488 14490
= 7424 193
refl 14461
law 14493
subst 14492 193 304 2419 14494
subst 14462 14474 14463 14491 14495
subst 14462 14463 14226 14473 14496
* 14461 14390
refl 14498
law 14499
subst 14460 14461 14226 14497 14500
subst 13761 14391 14228 14458 14501
subst 13761 14228 13769 14388 14502
subst 13761 13769 13772 14225 14503
subst 13756 193 5 13757 14504
mp 13749 13750 14505
intro 14506
mp 13746 1660 14507
intro 14508
gen 14509
mp 196 13739 14510
intro 14511
dne 14512
intro 14513
gen 14514
mp 420 13737 14515
intro 14516
spec 198 1 1660
imp 317 2504
spec 189 0 1660
spec 14519 1 14520
mp 317 14521 1660
mp 2503 14522 2515
intro 14523
mp 192 14518 14524
intro 14525
gen 14526
mp 411 14517 14527
intro 14528
imp 398 89
all 14530
= 9155 17
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 688 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
* 193 5
spec 388 14542 1660
spec 14541 17 14543
imp 696 89
all 14545
imp 14546 89
spec 14545 1 1660
imp 9162 696
* 453 1
+ 14550 5
= 14551 584
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 6913 14556
imp 14557 89
imp 14558 6922
all 14559
= 391 591
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 257 14565
imp 14566 89
= 591 259
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 257 14572
imp 14573 89
imp 14567 14574
all 14575
all 14576
spec 402 112 1660
spec 14577 17 14578
spec 14560 5 14579
spec 14549 1 14580
mp 398 14581 1660
mp 266 14548 14582
intro 14583
mp 14547 1660 14584
intro 14585
gen 14586
mp 14531 14544 14587
intro 14588
dne 14589
gen 14590
gen 14591
gen 14592
mp 409 14529 14593
intro 14594
mp 397 1660 9301
intro 14596
dne 14597
mp 257 1660 14598
mp 395 1660 1660
intro 14600
intro 14601
mp 397 1660 14602
intro 14603
dne 14604
spec 536 1 1660
= 1 9314
subst 14607 391 127 1660 9325
subst 2935 391 259 9326 14608
mp 260 14606 14609
intro 14610
mp 538 1660 14611
intro 14612
gen 14613
mp 394 14605 14614
intro 14615
dne 14616
mp 263 14599 14617
intro 14618
intro 14619
gen 14620
gen 14621
gen 14622
gen 14623
mp 403 14595 14624
intro 14625
= 377 168
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 375 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 387 14636
all 14637
+ 13740 5
= 14639 0
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 2162 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
ind 387
+ 58 0
= 14651 0
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 308 14656
imp 14657 89
spec 14647 0 1660
mp 308 1660 13012
* 193 0
+ 14661 0
= 14662 0
spec 14653 0 1660
* 6 0
+ 14665 0
= 14666 1
mul0 193
law 14668
add0 14661
law 14670
subst 14667 14661 0 14669 14671
mp 14663 14664 14672
intro 14673
mp 14655 14660 14674
intro 14675
mp 14658 14659 14676
intro 14677
mp 14649 14650 14678
+ 643 5
= 14680 371
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 12119 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
mp 381 1660 1660
intro 14691
intro 14692
mp 383 1660 14693
intro 14694
dne 14695
+ 9362 5
= 14697 633
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 12210 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
= 6 371
imp 14708 89
= 7127 633
imp 14710 89
all 14711
imp 14712 89
+ 643 168
= 14714 371
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
spec 14705 6 1660
imp 13045 89
= 7132 5
imp 14724 89
all 14725
imp 14726 89
imp 14723 14727
imp 2192 14728
spec 210 6 1660
spec 14729 371 14730
mp 8480 14731 1660
mp 14709 14732 1660
mp 14713 1660 14733
+ 376 6
= 14735 168
spec 14716 1 1660
+ 640 168
= 14738 1
s 377
s 9347
= 14741 193
refl 14740
law 14743
subst 14742 377 17 1660 14744
addS 376 5
law 14746
subst 14739 14740 168 14745 14747
mp 14736 14737 14748
intro 14749
mp 14718 14734 14750
intro 14751
mp 14721 14722 14752
intro 14753
mp 14707 1660 14754
intro 14755
+ 643 0
= 14757 371
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 10096 14762
imp 14763 89
spec 14705 0 1660
spec 308 112 1660
mp 10096 1660 14766
* 371 193
+ 14768 0
= 14769 168
spec 14759 193 1660
+ 9787 0
= 14772 1
+ 376 371
= 9629 1
+ 64 1
+ 64 168
= 14776 14777
= 1 633
= 1 168
refl 6
law 14781
subst 14780 6 371 1660 14782
refl 371
law 14784
subst 14779 371 6 14783 14785
+ 58 6
refl 14787
law 14788
subst 14778 6 371 14786 14789
subst 14775 14735 168 14748 14790
mulS 371 1
law 14792
add0 14768
law 14794
subst 14773 14768 14774 14793 14795
subst 14773 14774 168 14791 14796
mp 14770 14771 14797
intro 14798
mp 14761 14767 14799
intro 14800
mp 14764 14765 14801
intro 14802
mp 14707 1660 14803
intro 14804
mp 14709 14756 14805
intro 14806
dne 14807
mp 14707 1660 14808
intro 14809
gen 14810
mp 380 14696 14811
intro 14812
dne 14813
intro 14814
mp 383 1660 9520
intro 14816
dne 14817
mp 375 14815 14818
mp 14690 1660 14819
intro 14820
gen 14821
mp 386 1660 14822
intro 14823
dne 14824
intro 14825
gen 14826
mp 14638 14679 14827
gen 14828
mp 389 14626 14829
intro 14830
= 8 371
imp 14832 89
all 14833
imp 14834 89
imp 14835 356
imp 317 14836
all 14837
imp 14838 360
imp 14839 89
imp 14840 89
imp 317 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 368 14846
all 14847
imp 216 89
all 14849
imp 14850 89
imp 14851 356
imp 317 14852
all 14853
imp 14854 200
imp 14855 89
imp 14856 89
imp 317 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
ind 368
= 59 168
imp 14864 89
all 14865
imp 14866 89
imp 14851 14867
imp 317 14868
all 14869
imp 102 89
imp 14870 14871
imp 14872 89
imp 14873 89
imp 308 14874
imp 14875 89
spec 14860 193 1660
= 304 0
imp 14878 89
all 14879
imp 14880 89
spec 181 0 1660
imp 108 317
imp 313 14883
all 14884
spec 125 51 1660
spec 14885 1 14886
spec 14884 0 14887
mp 317 14888 1660
mp 14851 14889 1660
mp 14881 14882 14890
intro 14891
dne 14892
intro 14893
intro 14894
gen 14895
mp 14870 1660 14896
mp 102 14897 9137
intro 14898
mp 14873 14660 14899
intro 14900
mp 14876 14877 14901
intro 14902
mp 14862 14863 14903
= 8 633
imp 14905 89
all 14906
imp 14907 89
imp 14908 356
imp 317 14909
all 14910
imp 707 89
imp 14911 14912
imp 14913 89
imp 14914 89
imp 317 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
* 5 168
= 304 14921
imp 14922 89
all 14923
imp 14924 89
* 17 371
= 59 14926
imp 14927 89
all 14928
imp 14929 89
imp 14835 14930
imp 317 14931
all 14932
= 113 14921
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14933 14938
imp 14939 89
imp 14940 89
imp 14925 14941
imp 14942 89
spec 14918 14203 1660
= 304 168
imp 14945 89
all 14946
imp 14947 89
spec 324 1 1660
spec 323 6 14949
mp 317 14950 1660
spec 308 5 1660
mp 14948 14951 14952
mp 14925 1660 14953
imp 14780 89
= 70 112
imp 14956 89
all 14957
imp 14958 89
= 70 148
imp 14960 89
all 14961
imp 14962 89
imp 14959 14963
spec 337 1 1660
spec 336 5 14965
spec 14964 168 14966
imp 436 488
imp 317 14968
spec 14969 1 1660
mp 317 14970 1660
spec 339 17 12328
spec 209 168 9882
mp 14835 14973 1660
mp 14955 14974 1660
mp 375 14972 14975
mp 352 14971 14976
mp 356 14967 14977
mp 14930 1660 14978
intro 14979
= 64 14921
spec 14928 5 1660
= 1364 14926
subst 2512 1 168 1660 2514
* 1 371
= 376 14985
spec 66 168 1660
spec 14986 5 14987
subst 14983 168 1 14984 14988
mp 14981 14982 14989
intro 14990
mp 14930 1660 14991
intro 14992
mp 14955 14980 14993
intro 14994
dne 14995
intro 14996
intro 14997
gen 14998
mp 14933 1660 14999
= 8 14921
imp 15001 89
all 15002
imp 15003 89
spec 8269 1 8270
spec 10041 14203 15005
mp 121 15006 1660
spec 347 1 1660
spec 346 6 15008
mp 14948 15009 14952
mp 15004 15007 15010
mp 14937 15000 15011
intro 15012
mp 14940 14954 15013
intro 15014
mp 14943 14944 15015
intro 15016
intro 15017
mp 121 1660 1660
intro 15019
intro 15020
mp 361 1660 15021
intro 15022
dne 15023
mp 121 15018 15024
intro 15025
mp 359 1660 1660
intro 15027
intro 15028
mp 361 1660 15029
intro 15030
dne 15031
mp 359 15026 15032
intro 15033
mp 362 1660 1660
intro 15035
intro 15036
mp 364 1660 15037
intro 15038
dne 15039
mp 362 15034 15040
intro 15041
mp 364 1660 8437
intro 15043
dne 15044
mp 317 15042 15045
intro 15046
mp 365 15047 1660
mp 14920 1660 15048
intro 15049
gen 15050
mp 367 1660 15051
intro 15052
dne 15053
intro 15054
gen 15055
mp 14848 14904 15056
gen 15057
mp 370 14831 15058
intro 15059
+ 10576 1
= 15061 69
imp 15062 89
all 15063
imp 15064 89
= 25 10576
imp 15066 89
all 15067
imp 15068 89
= 113 11370
imp 15070 89
all 15071
imp 15072 89
+ 11370 1
= 15074 5
imp 15075 89
all 15076
imp 15077 89
imp 15078 121
imp 15073 15079
spec 10042 10573 10043
spec 15080 59 15081
= 5 10573
spec 9889 10573 9890
= 1 10576
refl 10573
law 15086
subst 15085 10573 5 5216 15087
mp 15083 15084 15088
mp 15069 15082 15089
= 15074 148
imp 15091 89
all 15092
imp 15093 89
imp 317 15094
imp 12141 15095
= 147 2423
imp 15097 89
all 15098
imp 15099 89
imp 108 15100
imp 10088 15101
all 15102
= 2438 148
imp 15104 89
all 15105
imp 15106 89
imp 108 15107
imp 1742 15108
all 15109
all 15110
spec 157 5 1660
spec 15111 5 15112
spec 15103 51 15113
spec 15096 1 15114
mp 8472 15115 8474
mp 317 15116 1660
mp 15065 15090 15117
intro 15118
gen 15119
gen 15120
mp 348 15060 15121
intro 15122
+ 5505 1
= 15124 2393
imp 15125 89
all 15126
imp 15127 89
= 5556 18
imp 15129 89
all 15130
imp 15131 89
imp 15132 1314
all 15133
spec 166 5 1660
spec 15134 1 15135
spec 164 51 15136
= 169 2393
imp 15138 89
all 15139
imp 15140 89
= 15124 168
imp 15142 89
all 15143
imp 15144 89
+ 3425 1
= 15146 371
imp 15147 89
all 15148
imp 15149 89
= 15146 5
imp 15151 89
all 15152
imp 15153 89
imp 2192 15154
imp 15150 15155
+ 3430 1
= 15157 17
imp 15158 89
all 15159
imp 15160 89
= 15157 5
imp 15162 89
all 15163
imp 15164 89
imp 108 15165
imp 15161 15166
all 15167
spec 125 2393 1660
spec 15168 6 15169
spec 15156 2390 15170
= 2393 6
imp 13048 15154
spec 110 2393 1660
spec 15173 6 15174
subst 14780 6 3414 13061 14782
subst 13048 3414 6 15176 13046
mp 15172 15175 15177
mp 15145 15171 15178
= 7 2393
imp 15180 89
all 15181
imp 15182 89
= 737 168
imp 15184 89
all 15185
imp 15186 89
imp 186 2192
imp 15187 15188
spec 6326 193 6327
spec 15189 2390 15190
mp 173 15191 1660
= 193 2390
spec 2385 2390 2386
subst 2394 2390 304 2392 2410
subst 2384 304 2390 15195 2419
mp 15193 15194 15196
mp 15183 15192 15197
mp 15141 15179 15198
mp 15128 15137 15199
intro 15200
gen 15201
gen 15202
mp 341 15123 15203
intro 15204
= 1413 421
imp 15206 89
all 15207
imp 15208 89
* 112 64
= 15210 69
spec 15207 64 1660
* 127 2873
= 15213 1
* 326 5
* 2423 17
= 15216 1364
refl 15215
law 15218
subst 15217 326 17 1660 15219
= 1 15216
spec 5428 5 5429
subst 15221 15215 15210 15222 15219
subst 15214 15215 69 15220 15223
mp 15211 15212 15224
intro 15225
mp 15209 1660 15226
intro 15227
gen 15228
mp 329 1660 15229
intro 15230
dne 15231
intro 15232
gen 15233
gen 15234
gen 15235
mp 338 15205 15236
intro 15237
+ 12611 1
= 15239 69
imp 15240 89
all 15241
imp 15242 89
= 304 12611
imp 15244 89
all 15245
imp 15246 89
= 15239 5
imp 15248 89
all 15249
imp 15250 89
imp 15251 317
imp 15247 15252
spec 14885 12611 14886
spec 15253 59 15254
= 51 12611
= 51 1
imp 15257 317
spec 110 51 1660
spec 15258 12611 15259
= 1 12611
refl 12611
law 15262
subst 15261 12611 51 12626 15263
mp 15256 15260 15264
mp 15247 15255 15265
= 15239 148
imp 15267 89
all 15268
imp 15269 89
imp 317 15270
imp 565 15271
= 10107 2423
imp 15273 89
all 15274
imp 15275 89
imp 108 15276
imp 432 15277
all 15278
spec 10122 5 10123
spec 15279 51 15280
spec 15272 1 15281
mp 313 15282 1660
mp 317 15283 1660
mp 15243 15266 15284
intro 15285
intro 15286
gen 15287
gen 15288
mp 325 15238 15289
intro 15290
imp 97 308
spec 175 0 1660
spec 15292 1 15293
mp 97 15294 2200
gen 15295
mp 309 15291 15296
intro 15297
= 51 240
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 238 15303
imp 15304 89
= 51 259
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 257 15310
imp 15311 89
s 4588
+ 15313 1
= 15314 273
imp 15315 89
all 15316
imp 15317 89
+ 278 4588
= 51 15319
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 15318 15324
imp 15325 89
imp 15312 15326
imp 251 15327
all 15328
all 15329
imp 15305 89
imp 15330 15331
imp 15332 89
imp 15333 89
imp 15305 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
spec 300 51 1660
s 12611
= 232 15341
imp 15342 89
all 15343
imp 15344 89
* 1 15341
+ 15346 51
= 51 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 15345 15352
imp 15353 89
* 168 51
s 15355
= 7 15356
imp 15357 89
all 15358
imp 15359 89
* 1 15356
+ 15361 5
= 51 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15360 15367
imp 15368 89
+ 3259 1
* 271 51
s 15371
= 15370 15372
imp 15373 89
all 15374
imp 15375 89
* 1 15372
+ 15377 3238
= 51 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 15376 15383
imp 15384 89
imp 15369 15385
imp 251 15386
all 15387
all 15388
imp 15354 89
imp 15389 15390
imp 15391 89
imp 15392 89
imp 15354 15393
imp 15394 89
spec 15337 51 1660
+ 231 0
= 15397 15341
spec 15343 0 1660
= 15397 1
+ 51 51
= 1 15341
= 15341 1
= 1 15401
= 15401 1
+ 51 0
s 15406
= 15407 193
add0 51
law 15409
refl 15407
law 15411
subst 15408 15406 51 15410 15412
addS 51 0
law 15414
subst 15405 15407 231 15413 15415
refl 15401
law 15417
subst 15404 15401 231 15416 15418
= 15341 193
refl 15341
law 15421
subst 15420 12611 51 12626 15422
subst 15403 231 15401 15419 15423
subst 15402 15341 15401 15424 15422
+ 15401 0
add0 15401
law 15427
= 15397 2396
refl 15397
law 15430
subst 15429 231 15401 15419 15431
subst 15400 15426 15401 15428 15432
subst 15400 15401 15341 15425 15433
mp 15398 15399 15434
intro 15435
mp 15345 1660 15436
* 0 15341
+ 15438 51
= 51 15439
spec 15349 0 1660
= 1 15439
= 15439 1
+ 0 51
spec 3 51 1660
= 15439 2390
= 15438 1
* 0 15401
spec 49 15401 1660
= 15438 48
refl 15438
law 15451
subst 15450 15341 15401 15424 15452
subst 15447 15448 0 15449 15453
refl 15439
law 15455
subst 15446 15438 0 15454 15456
subst 15443 15444 51 15445 15457
subst 15442 15439 51 15458 15456
mp 15440 15441 15459
intro 15460
mp 15351 15437 15461
intro 15462
mp 15354 1660 15463
mp 15389 1660 8536
mp 15354 15465 15463
intro 15466
mp 15392 15464 15467
intro 15468
mp 15395 15396 15469
intro 15470
mp 15339 15340 15471
intro 15472
gen 15473
mp 303 15298 15474
intro 15475
imp 117 89
= 221 220
= 220 4556
= 17 112
imp 15479 15480
imp 13017 15481
= 4556 221
= 112 5
imp 15483 15484
imp 1314 15485
all 15486
spec 226 5 1660
spec 15487 17 15488
spec 15482 1 15489
imp 14912 436
spec 206 17 1660
spec 15491 5 15492
mp 15477 15493 1660
mp 447 15490 15494
* 112 6
= 1 15496
refl 220
law 15498
subst 15497 220 221 1660 15499
mp 15478 15495 15500
subst 4005 5 17 15501 4007
mp 37 1660 15502
intro 15503
= 4556 220
imp 15505 5997
imp 132 15506
* 127 193
= 15508 221
= 127 5
imp 15509 15510
imp 8266 15511
all 15512
spec 226 17 1660
spec 15513 5 15514
spec 15507 1 15515
mp 117 15516 1660
mp 222 15517 1660
mp 37 1660 15518
intro 15519
mp 15477 15504 15520
intro 15521
dne 15522
intro 15523
gen 15524
gen 15525
gen 15526
mp 230 15476 15527
intro 15528
= 14203 0
= 127 128
= 1 3435
refl 3433
law 15533
subst 15532 3433 112 3439 15534
subst 15531 0 1 2515 15535
subst 5998 113 17 1660 15536
intro 15537
= 14776 0
= 11207 0
imp 15540 191
spec 218 64 1660
spec 15541 1 15542
+ 2873 5
= 15544 1
= 1 14921
mulS 1 5
law 15547
refl 14203
law 15549
subst 15546 14203 14776 15548 15550
subst 15545 14203 0 1660 15551
mp 15539 15543 15552
mp 191 15538 15553
intro 15554
+ 15496 14203
+ 15496 0
= 15556 15557
+ 1 14921
= 15559 2396
= 14921 0
imp 15560 15561
+ 1 14926
= 15563 13
= 14926 5
imp 15564 15565
all 15566
spec 46 14203 1660
spec 15567 0 15568
spec 15562 15496 15569
* 127 168
+ 15571 14921
= 15572 1
* 113 6
* 5555 168
= 15575 1
* 17 6
* 112 168
= 15578 1
+ 15571 0
= 1 15580
add0 15496
law 15582
refl 15557
law 15584
subst 15581 15557 15496 15583 15585
= 1 15571
refl 15496
law 15588
subst 15587 15496 15577 1660 15589
subst 15579 15496 15557 15586 15590
* 1 168
= 15575 15592
refl 15574
law 15594
subst 15593 113 17 1660 15595
subst 15576 15577 15557 15591 15596
+ 3238 112
+ 64 15598
+ 1 15599
= 1 15575
* 5506 3414
+ 5 127
* 15603 5478
= 15604 1
+ 1 64
+ 15606 15598
+ 13291 1
+ 5 11207
= 15608 15609
spec 22 64 10522
spec 15610 15598 15611
* 1 3414
* 112 3414
+ 15613 15614
* 5 5478
* 127 5478
+ 15616 15617
= 15618 1
+ 15606 15614
+ 13291 15617
= 15621 15608
= 15617 1
+ 112 3238
spec 3427 3238 3428
+ 11370 148
* 127 51
+ 15627 146
= 15628 1
+ 112 148
+ 127 146
= 15631 128
refl 15630
law 15633
subst 15632 148 3238 3253 15634
= 15628 3404
spec 53 112 1660
refl 15626
law 15638
subst 15636 11370 112 15637 15639
subst 15629 15630 15624 15635 15640
* 127 304
+ 15627 1413
= 15642 15643
spec 13358 51 13359
spec 15644 5 15645
subst 15623 15626 15624 15641 15646
subst 15623 15624 15598 15625 15647
refl 15620
law 15649
subst 15622 15614 15598 15648 15650
+ 1 15617
= 15618 15652
= 15616 1
+ 52 64
+ 10573 2873
+ 1 2873
= 15656 15657
refl 15655
law 15659
subst 15658 52 1 10634 15660
spec 10641 5 10642
subst 15654 15655 15606 15661 15662
refl 15615
law 15664
subst 15653 15613 15606 15663 15665
subst 15619 15620 15607 15651 15666
* 15603 1
+ 59 1413
= 15668 15669
spec 79 112 10652
spec 15670 3414 15671
subst 15605 15615 15607 15667 15672
subst 15605 15607 15600 15612 15673
* 5506 6
* 15603 168
= 15676 15668
refl 15675
law 15678
subst 15677 6 3414 13061 15679
spec 3427 1 3428
subst 15593 113 5506 15681 15595
subst 15576 15675 15602 15680 15682
subst 15576 15602 15600 15674 15683
subst 15601 15574 15600 15684 15595
+ 15598 15606
+ 3243 127
+ 15687 13291
= 15688 1
+ 64 112
+ 1 15690
+ 3238 15691
+ 2873 127
+ 5 15693
+ 3243 15694
= 15695 1
+ 3238 15690
+ 1 15697
+ 3243 15693
+ 5 15699
= 15700 8
+ 3243 11207
+ 2873 3244
= 15702 15703
spec 13464 64 13465
spec 15704 112 15705
refl 15698
law 15707
subst 15701 15697 15599 15706 15708
spec 13464 1 13465
spec 12479 15690 15710
subst 15696 15698 15600 15709 15711
+ 112 15606
+ 3238 15713
+ 127 13291
+ 3243 15715
= 15716 3244
= 15715 1
+ 112 64
+ 1 15719
+ 127 2873
+ 5 15721
= 15722 8
spec 3427 64 3428
refl 15720
law 15725
subst 15723 15719 15690 15724 15726
spec 5539 64 10977
subst 15718 15720 15691 15727 15728
refl 15714
law 15730
subst 15717 15713 15691 15729 15731
+ 15687 1
+ 3243 128
= 15733 15734
+ 869 5
+ 15736 1
= 15737 13460
all 15738
spec 23 3238 1660
spec 15739 112 15740
spec 15735 15606 15741
subst 15689 15714 15692 15732 15742
subst 15689 15692 15600 15712 15743
+ 15598 14203
+ 15687 14921
= 15746 15733
= 14921 1
= 14921 59
subst 15749 6 3414 13061 15550
subst 15748 15613 15606 15663 15750
refl 15745
law 15752
subst 15747 14203 15606 15751 15753
= 15572 15559
= 15571 1
= 15571 1413
subst 15757 6 3414 13061 15589
subst 15756 15614 15598 15648 15758
refl 15556
law 15760
subst 15755 15496 15598 15759 15761
subst 15573 15745 15686 15754 15762
subst 15573 15686 15600 15744 15763
subst 15573 15600 15574 15685 15764
subst 15573 15574 15557 15597 15765
mp 15558 15570 15766
mp 15530 15555 15767
mp 5997 1660 15768
intro 15769
gen 15770
mp 116 1660 15771
intro 15772
dne 15773
intro 15774
intro 15775
gen 15776
gen 15777
gen 15778
mp 227 15529 15779
intro 15780
+ 5 193
= 15782 0
= 193 0
imp 15783 15784
imp 217 15785
all 15786
= 2396 0
imp 15788 2214
ind 217
mp 15789 15790 2290
= 9 0
nz 8
law 15793
s 18
= 15795 1
+ 17 6
= 1 15797
addS 5 1
law 15799
refl 15782
law 15801
subst 15798 15782 9 15800 15802
subst 15796 15782 0 1660 15803
mp 15792 15794 15804
intro 15805
dne 15806
intro 15807
intro 15808
gen 15809
mp 15787 15791 15810
gen 15811
mp 219 15781 15812
intro 15813
spec 6326 1 6327
spec 2194 5 15815
spec 7411 1 7412
mp 108 15817 1660
mp 187 15818 1660
mp 186 15816 15819
mp 204 15820 1660
mp 8517 8518 15821
intro 15822
dne 15823
intro 15824
intro 15825
gen 15826
gen 15827
mp 215 15814 15828
intro 15829
mp 192 14518 1660
spec 1442 1 1660
+ 633 5
= 15833 1
= 1 133
refl 135
law 15836
subst 15835 135 17 1660 15837
subst 1665 17 135 15838 6008
= 15833 128
+ 51 5506
+ 112 193
+ 127 6
= 1 15843
= 15843 1
+ 127 3414
= 15846 1
+ 51 5555
= 15848 304
refl 5535
law 15850
subst 15849 113 5506 15681 15851
+ 127 304
+ 51 128
= 15853 15854
spec 10969 51 10970
spec 15855 1 15856
subst 15847 5535 15841 15852 15857
= 15843 128
refl 15842
law 15860
subst 15859 193 304 2419 15861
subst 15845 5534 15841 15858 15862
subst 15844 15842 15841 15863 15861
+ 3390 1
+ 3392 5
= 15866 1
+ 3392 1
= 15868 15854
spec 12492 112 12493
spec 15869 1 15870
subst 15867 5535 15841 15852 15871
= 15833 13
refl 737
law 15874
subst 15873 371 3390 3449 15875
subst 15834 15865 15841 15872 15876
subst 15834 15841 15842 15864 15877
subst 15840 193 5 13757 15878
subst 15834 135 17 15839 15879
mp 2185 15832 15880
intro 15881
mp 1444 1660 15882
intro 15883
gen 15884
mp 196 15831 15885
intro 15886
dne 15887
mp 2188 1660 15888
intro 15889
= 112 113
subst 15891 0 1 2515 5254
subst 6609 25 5 1660 15892
mp 37 1660 15893
intro 15894
dne 15895
mp 2188 1660 15896
intro 15897
mp 192 15890 15898
intro 15899
dne 15900
mp 2188 1660 15901
intro 15902
gen 15903
mp 107 1660 15904
intro 15905
dne 15906
intro 15907
intro 15908
gen 15909
gen 15910
mp 211 15830 15911
intro 15912
imp 186 89
= 8 168
imp 15915 89
all 15916
imp 15917 89
imp 15914 15918
all 15919
imp 206 15920
all 15921
imp 97 89
imp 15923 14851
all 15924
ind 206
mp 97 1660 2200
intro 15927
dne 15928
intro 15929
gen 15930
mp 15925 15926 15931
= 25 371
imp 15933 89
all 15934
imp 15935 89
spec 175 1 1660
spec 174 17 15937
spec 15491 1 1660
= 634 6
imp 15940 89
all 15941
imp 15942 89
imp 707 15943
spec 175 17 1660
spec 15944 1 15945
mp 121 15946 1660
subst 6323 193 5 13757 15947
mp 2188 1660 15948
intro 15949
mp 360 15939 15950
mp 352 15938 15951
subst 14908 193 5 13757 15952
mp 15936 1660 15953
intro 15954
gen 15955
mp 196 15831 15956
intro 15957
dne 15958
mp 15918 1660 15959
intro 15960
spec 97 6 1660
subst 14835 0 1 2515 15962
mp 15918 1660 15963
intro 15964
mp 192 15961 15965
intro 15966
dne 15967
intro 15968
gen 15969
intro 15970
gen 15971
mp 15922 15932 15972
mp 207 15913 15973
intro 15974
imp 15784 89
= 6 193
imp 15977 89
all 15978
imp 15979 89
imp 15976 15980
imp 198 15981
all 15982
imp 2214 89
= 0 193
imp 15985 89
all 15986
imp 15987 89
imp 15984 15988
ind 198
mp 2214 1660 2289
intro 15991
dne 15992
intro 15993
mp 15989 15990 15994
= 193 193
spec 15978 1 1660
refl 193
law 15998
mp 15996 15997 15999
intro 16000
intro 16001
intro 16002
gen 16003
mp 15983 15995 16004
mp 199 15975 16005
intro 16006
mp 186 15816 1660
spec 110 1 1660
spec 109 5 16009
subst 4005 5 1 1660 4007
mp 2512 16010 16011
mp 204 16008 16012
mp 8517 8518 16013
intro 16014
intro 16015
gen 16016
gen 16017
mp 190 16007 16018
intro 16019
nz 1
law 16021
= 15782 2398
+ 1 6
= 16024 2396
= 6 0
imp 16025 16026
+ 1 168
= 16028 13
= 168 5
imp 16029 16030
all 16031
spec 46 193 1660
spec 16032 0 16033
spec 16027 5 16034
= 15797 1
= 1 5248
refl 2398
law 16038
subst 16037 2398 5 13051 16039
subst 13030 5 2398 16040 1660
+ 17 3414
= 16042 1
+ 17 304
= 16044 13039
spec 10813 51 10814
spec 16045 1 16046
subst 16043 11980 13027 13037 16047
= 15797 25
subst 16049 193 304 2419 15802
subst 16036 11979 13027 16048 16050
subst 16036 13027 7 13066 16051
subst 16036 7 2398 16041 16052
mp 16023 16035 16053
mp 15784 16022 16054
mp 89 1660 16055
intro 16056
gen 16057
mp 179 1660 16058
intro 16059
dne 16060
intro 16061
gen 16062
mp 182 16020 16063
intro 16064
spec 15185 1 1660
+ 371 5
= 16067 193
= 1 135
refl 25
law 16070
subst 16069 25 5 1660 16071
subst 4005 5 25 16072 4007
= 16067 1
+ 51 42
s 25
s 135
= 1 16077
= 16077 1
+ 42 51
+ 5 112
+ 16081 51
= 16082 1
+ 1 5478
spec 11981 17 11983
+ 1 5505
+ 5 3425
= 16087 8
refl 16086
law 16089
subst 16088 5505 5478 5509 16090
+ 16081 1
= 16092 10811
spec 22 17 10522
spec 16093 51 16094
subst 16083 16086 16084 16091 16095
subst 16083 16084 16075 16085 16096
s 42
= 1 16082
+ 42 0
s 16100
+ 16081 0
s 16102
= 16103 193
add0 42
law 16105
refl 16101
law 16107
subst 16104 16100 42 16106 16108
addS 42 0
law 16110
subst 16083 16101 16098 16109 16111
refl 16080
law 16113
subst 16099 16080 16098 16112 16114
= 16077 193
spec 5507 1 5508
refl 16076
law 16118
subst 16116 25 42 16117 16119
subst 16079 16098 16080 16115 16120
subst 16079 16080 16075 16097 16121
subst 16078 16076 16075 16122 16119
+ 3390 5
= 16124 1
+ 51 135
= 16126 304
refl 13039
law 16128
subst 16127 25 42 16117 16129
= 15865 5535
spec 12492 17 12493
spec 16131 1 16132
subst 16125 13039 16075 16130 16133
= 16067 13
refl 169
law 16136
subst 16135 168 5478 5523 16137
subst 16074 13038 16075 16134 16138
subst 16074 16075 16076 16123 16139
subst 16068 25 5 16073 16140
mp 170 16066 16141
intro 16142
mp 15187 1660 16143
intro 16144
gen 16145
mp 107 1660 16146
intro 16147
dne 16148
intro 16149
gen 16150
gen 16151
mp 176 16065 16152
intro 16153
spec 130 1 1660
+ 113 5
= 16156 18
= 5556 113
= 5555 112
imp 16158 16159
= 7961 8
= 7960 5
imp 16161 16162
all 16163
spec 40 113 1660
spec 16164 17 16165
spec 16160 5 16166
+ 5555 17
= 16168 1
+ 1 16081
+ 133 5
= 1 16171
= 16171 1
+ 5473 5
= 16174 1
+ 5 5506
spec 32 112 10829
+ 17 5555
= 16178 25
refl 10811
law 16180
subst 16179 113 5506 15681 16181
+ 5473 1
+ 17 128
= 16183 16184
spec 10480 112 10481
spec 16185 1 16186
subst 16175 10811 16176 16182 16187
subst 16175 16176 16170 16177 16188
= 16171 13
spec 3427 5 3428
refl 159
law 16192
subst 16190 135 16081 16191 16193
subst 16173 16092 16170 16189 16194
subst 16172 159 16170 16195 16193
+ 5506 5
+ 15603 17
= 16198 1
+ 1 135
+ 5 133
= 16201 8
refl 16200
law 16203
subst 16202 135 16081 16191 16204
+ 15603 1
= 16206 5538
spec 22 112 10522
spec 16207 5 16208
subst 16199 16200 16170 16205 16209
= 16168 42
refl 16156
law 16212
subst 16211 113 5506 15681 16213
subst 16169 16197 16170 16210 16214
subst 16169 16170 159 16196 16215
subst 16169 159 18 1660 16216
mp 16157 16167 16217
mp 114 16155 16218
intro 16219
mp 132 1660 16220
intro 16221
gen 16222
mp 162 1660 16223
intro 16224
dne 16225
intro 16226
gen 16227
gen 16228
gen 16229
mp 167 16154 16230
intro 16231
= 3331 146
imp 16233 89
all 16234
imp 16235 89
= 3343 1123
imp 16237 89
all 16238
imp 16239 89
+ 3238 1413
+ 1123 16241
= 16242 146
spec 16238 16241 1660
+ 3243 64
+ 3189 16245
= 16246 1043
= 1 10368
refl 547
law 16249
subst 16248 547 127 1660 16250
subst 9316 127 547 16251 9318
* 10368 5
+ 3243 16253
+ 3189 16254
* 10368 1
= 16255 16256
= 1 5555
refl 113
law 16259
subst 16258 113 17 1660 16260
subst 1665 17 113 16261 6008
= 16255 1
+ 3238 869
+ 4576 16264
+ 64 16265
* 547 113
* 10368 5555
= 1 16268
= 16268 1
+ 5 267
* 16271 5506
+ 17 584
* 16273 15603
= 16274 1
+ 64 3238
+ 4576 869
+ 16276 16277
+ 2873 3243
+ 922 6856
+ 16279 16280
= 16281 1
+ 3238 16277
+ 64 16283
+ 3243 16280
+ 2873 16285
= 16286 11207
+ 3243 10450
+ 922 3244
= 16288 16289
spec 13464 4576 13465
spec 16290 869 16291
refl 16284
law 16293
subst 16287 16283 16265 16292 16294
+ 16279 1
= 16296 15703
spec 11317 3238 11318
spec 16297 16277 16298
subst 16282 16284 16266 16295 16299
* 5 5506
* 267 5506
+ 16301 16302
* 17 15603
* 584 15603
+ 16304 16305
= 16306 1
+ 16276 16302
+ 16279 16305
= 16309 16296
= 16305 1
+ 1268 1123
+ 2470 3189
= 16313 1
+ 4576 1123
+ 922 3189
= 16316 10450
spec 11038 112 11039
refl 16315
law 16319
subst 16317 1123 869 16318 16320
+ 1 3189
= 16313 16322
refl 16312
law 16324
subst 16323 1268 4576 11040 16325
subst 16314 16315 16277 16321 16326
* 584 8
+ 2470 1553
= 16328 16329
* 591 8
+ 2902 1630
= 16331 16332
all 16333
spec 74 267 1660
spec 16334 1 16335
spec 16330 112 16336
subst 16311 16312 16277 16327 16337
refl 16308
law 16339
subst 16310 16302 16277 16338 16340
+ 1 16305
= 16306 16342
= 16304 1
+ 59 3238
+ 69 3243
= 16346 3245
refl 16345
law 16348
subst 16347 59 64 12537 16349
spec 10590 1 10591
spec 72 112 16351
subst 16344 16345 16276 16350 16352
refl 16303
law 16354
subst 16343 16301 16276 16353 16355
subst 16307 16308 16278 16341 16356
* 16273 1
+ 70 1553
= 16358 16359
* 135 1
+ 326 59
= 16361 16362
all 16363
spec 80 5 1660
spec 16364 267 16365
spec 16360 5506 16366
subst 16275 16303 16278 16357 16367
subst 16275 16278 16266 16300 16368
* 16271 113
* 16273 5555
= 16371 16358
refl 16370
law 16373
subst 16372 113 5506 15681 16374
* 1 5555
= 16268 16376
spec 10682 5 10683
refl 16267
law 16379
subst 16377 547 16271 16378 16380
subst 16270 16370 16272 16375 16381
subst 16270 16272 16266 16369 16382
subst 16269 16267 16266 16383 16380
+ 4576 3238
+ 64 16385
+ 869 16386
+ 922 3243
+ 2873 16388
+ 6856 16389
= 16390 1
+ 869 16385
+ 64 16392
+ 6856 16388
+ 2873 16394
= 16395 11207
= 16394 1
+ 869 3238
+ 4576 16398
+ 6856 3243
+ 922 16400
= 16401 10450
+ 6856 1
+ 1 6856
= 16403 16404
spec 15 869 1660
spec 16405 3238 16406
refl 16399
law 16408
subst 16402 16398 16264 16407 16409
+ 6856 10450
+ 922 16403
= 16411 16412
+ 6883 8
+ 6883 1
+ 5 16415
= 16414 16416
all 16417
spec 34 869 1660
spec 16418 4576 16419
spec 16413 3238 16420
subst 16397 16399 16265 16410 16421
refl 16393
law 16423
subst 16396 16392 16265 16422 16424
+ 6856 11207
+ 2873 16403
= 16426 16427
spec 16418 64 16419
spec 16428 16385 16429
subst 16391 16393 16266 16425 16430
* 547 1
+ 3238 16432
+ 869 16433
+ 6856 16254
= 16435 16403
= 16254 1
+ 64 4576
+ 3238 16438
+ 2873 922
+ 3243 16440
= 16441 1
+ 3238 4576
+ 64 16443
+ 3243 922
+ 2873 16445
= 16446 11207
spec 3246 4576 3247
refl 16444
law 16449
subst 16447 16443 16385 16448 16450
spec 15704 4576 15705
subst 16442 16444 16386 16451 16452
= 16254 3244
= 16253 1
* 16271 1
* 16273 5
= 16457 1
+ 59 1268
+ 69 2470
= 16460 1
+ 64 1268
+ 2873 2470
= 16463 11207
refl 16462
law 16465
subst 16464 1268 4576 11040 16466
= 16460 11044
refl 16459
law 16469
subst 16468 59 64 12537 16470
subst 16461 16462 16438 16467 16471
spec 16360 1 16366
subst 16458 16459 16438 16472 16473
= 16253 64
refl 16432
law 16476
subst 16475 547 16271 16378 16477
subst 16455 16456 16438 16474 16478
refl 16433
law 16480
subst 16454 16432 16438 16479 16481
subst 16437 16439 16386 16453 16482
refl 16434
law 16484
subst 16436 16433 16386 16483 16485
+ 1 16254
= 16255 16487
+ 1123 16433
refl 16489
law 16490
subst 16488 1123 869 16318 16491
subst 16263 16434 16387 16486 16492
subst 16263 16387 16266 16431 16493
subst 16263 16266 16267 16384 16494
subst 16257 113 17 16262 16495
subst 16247 547 127 16252 16496
mp 16243 16244 16497
intro 16498
mp 16240 1660 16499
intro 16500
gen 16501
mp 116 1660 16502
intro 16503
dne 16504
mp 16236 1660 16505
intro 16506
gen 16507
mp 131 1660 16508
intro 16509
dne 16510
intro 16511
intro 16512
gen 16513
gen 16514
gen 16515
gen 16516
mp 158 16232 16517
intro 16518
+ 5470 1
= 16520 133
imp 16521 89
all 16522
imp 16523 89
+ 1126 1
= 16525 5470
imp 16526 89
all 16527
imp 16528 89
+ 5470 8
= 16530 133
spec 16527 8 1660
+ 1126 18
= 16533 5506
+ 10368 1
= 16533 16535
= 16533 1
+ 5 5530
+ 1 16538
+ 547 113
+ 10368 5555
= 1 16541
= 16541 1
+ 16271 5506
+ 16273 15603
= 16545 1
+ 1 5530
+ 5 16547
spec 32 5530 10829
+ 267 5506
+ 5 16550
+ 584 15603
+ 17 16552
= 16553 25
= 16552 1
+ 1 5470
+ 5 1126
= 16557 8
spec 10682 112 10683
refl 16556
law 16560
subst 16558 5470 5530 16559 16561
+ 591 8
+ 5 1584
= 16563 16564
all 16565
spec 34 267 1660
spec 16566 1 16567
spec 5497 112 16568
subst 16555 16556 16547 16562 16569
refl 16551
law 16571
subst 16554 16550 16547 16570 16572
+ 16273 1
+ 17 1507
= 16574 16575
spec 10480 267 10481
spec 16576 5506 16577
subst 16546 16551 16548 16573 16578
subst 16546 16548 16539 16549 16579
+ 16271 113
+ 16273 5555
= 16582 16574
refl 16581
law 16584
subst 16583 113 5506 15681 16585
+ 1 5555
= 16541 16587
refl 16540
law 16589
subst 16588 547 16271 16378 16590
subst 16543 16581 16544 16586 16591
subst 16543 16544 16539 16580 16592
subst 16542 16540 16539 16593 16590
+ 5530 13
+ 127 584
+ 16596 10531
= 16597 1
+ 1 16271
+ 112 16599
+ 5 16273
+ 127 16601
= 16602 1
+ 112 16271
+ 1 16604
+ 127 16273
+ 5 16606
= 16607 8
+ 127 25
= 16609 16184
spec 10969 5 10970
spec 16610 267 16611
refl 16605
law 16613
subst 16608 16604 16538 16612 16614
spec 5539 16271 10977
subst 16603 16605 16539 16615 16616
+ 267 13
+ 112 16618
+ 584 10531
+ 127 16620
= 16621 128
= 16620 1
+ 1 547
+ 5 10368
= 16625 8
refl 16624
law 16627
subst 16626 547 16271 16378 16628
spec 5497 5 16568
subst 16623 16624 16599 16629 16630
refl 16619
law 16632
subst 16622 16618 16599 16631 16633
+ 16596 1
+ 127 1507
= 16635 16636
+ 547 1
= 16638 10966
all 16639
spec 23 112 1660
spec 16640 267 16641
spec 16637 13 16642
subst 16598 16619 16600 16634 16643
subst 16598 16600 16539 16617 16644
+ 5530 8
+ 16596 18
= 16647 16635
refl 16646
law 16649
subst 16648 8 13 10771 16650
+ 1 18
= 16533 16652
refl 16530
law 16654
subst 16653 5470 5530 16559 16655
subst 16537 16646 16595 16651 16656
subst 16537 16595 16539 16645 16657
subst 16537 16539 16540 16594 16658
subst 16536 113 17 16262 16659
subst 16534 547 127 16252 16660
mp 16531 16532 16661
intro 16662
mp 16529 1660 16663
intro 16664
gen 16665
mp 116 1660 16666
intro 16667
dne 16668
mp 16524 1660 16669
intro 16670
gen 16671
mp 131 1660 16672
intro 16673
dne 16674
intro 16675
intro 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 145 16519 16681
intro 16682
= 5537 17
spec 1740 8 1660
+ 267 18
= 16686 1
= 16686 13
= 1 7960
subst 16689 5555 112 1660 8086
subst 2937 112 5555 16690 2939
+ 1 15603
+ 7960 5
= 1 16693
= 16693 1
+ 8273 5
= 16696 1
+ 5 3426
spec 32 127 10829
+ 17 547
= 16700 25
spec 5486 1 5487
refl 5538
law 16703
subst 16701 128 3426 16702 16704
+ 8273 1
+ 17 1329
= 16706 16707
spec 10480 127 10481
spec 16708 1 16709
subst 16697 5538 16698 16705 16710
subst 16697 16698 16692 16699 16711
= 16693 13
spec 5486 5 5487
refl 5556
law 16715
subst 16713 5555 15603 16714 16716
subst 16695 16206 16692 16712 16717
subst 16694 5556 16692 16718 16716
+ 127 13
+ 267 10531
= 16721 1
+ 5 7960
= 16723 8
refl 16587
law 16725
subst 16724 5555 15603 16714 16726
spec 5498 1 5499
spec 10968 5 16728
subst 16722 16587 16692 16727 16729
= 16686 1329
refl 5537
law 16732
subst 16731 8 13 10771 16733
subst 16687 16720 16692 16730 16734
subst 16687 16692 5556 16719 16735
subst 16688 5555 112 16691 16736
subst 16687 113 17 16262 16737
mp 16684 16685 16738
intro 16739
mp 1742 1660 16740
intro 16741
gen 16742
mp 116 1660 16743
intro 16744
dne 16745
mp 1314 1660 16746
intro 16747
gen 16748
mp 116 1660 16749
intro 16750
dne 16751
intro 16752
intro 16753
gen 16754
gen 16755
gen 16756
mp 126 16683 16757
intro 16758
= 2398 1
spec 106 0 1660
= 5248 1
subst 16762 5 1 1660 13051
mp 16760 16761 16763
intro 16764
intro 16765
gen 16766
gen 16767
mp 111 16759 16768
intro 16769
= 2390 193
spec 100 51 1660
= 1 6
subst 16773 193 304 2419 15999
subst 2395 304 193 16774 2392
mp 16771 16772 16775
intro 16776
gen 16777
mp 103 16770 16778
intro 16779
spec 95 1 1660
spec 3 1 1660
mp 3 16781 16782
intro 16783
gen 16784
mp 98 16780 16785
intro 16786
= 2396 1
spec 90 0 1660
mp 16788 16789 2402
intro 16790
gen 16791
mp 93 16787 16792
intro 16793
* 69 193
* 17 221
= 16795 16796
imp 84 16797
all 16798
* 59 0
* 1 0
* 5 16801
= 16800 16802
ind 84
* 69 0
= 16805 1
* 5 0
* 17 0
= 16808 70
= 1 16807
mul0 1
law 16811
refl 16801
law 16813
subst 16810 16801 0 16812 16814
refl 16807
law 16816
subst 16809 0 16801 16815 16817
= 1 16808
mul0 5
law 16820
subst 16819 16807 0 16821 16817
subst 2503 16807 16802 16818 16822
mul0 59
law 16824
subst 16806 0 16802 16823 16825
mp 16803 16804 16826
* 421 6
= 16828 1
+ 82 69
* 421 5
+ 16831 421
= 16832 1
+ 83 69
+ 13679 421
= 16835 1
+ 59 5
* 17 16837
+ 69 17
* 112 16839
= 16840 326
= 1 15577
mulS 5 1
law 16843
refl 221
law 16845
subst 16842 221 16837 16844 16846
refl 16838
law 16848
subst 16841 16837 221 16847 16849
= 1 16840
+ 69 1
* 112 16852
+ 13679 326
= 16853 16854
spec 11383 59 11384
spec 16855 5 16856
subst 16851 16838 16834 16857 16849
subst 16836 16838 16796 16850 16858
= 16832 12833
refl 16830
law 16861
subst 16860 82 83 1660 16862
subst 16833 16834 16796 16859 16863
mulS 69 1
law 16865
subst 16829 16830 16796 16864 16866
intro 16867
gen 16868
mp 16799 16827 16869
gen 16870
gen 16871
mp 87 16794 16872
intro 16873
+ 112 17
* 16875 5
= 16876 1
* 1 18
* 5 16875
= 16879 1
+ 1364 64
+ 3238 2873
= 16882 1
+ 70 64
+ 148 2873
+ 148 1
= 16885 16886
spec 66 1 1660
spec 65 5 16888
refl 16884
law 16890
subst 16887 64 59 16889 16891
= 16882 15657
spec 65 17 16888
refl 16881
law 16895
subst 16893 1364 70 16894 16896
subst 16883 16884 77 16892 16897
* 5 113
+ 3238 59
= 16899 16900
spec 73 17 10626
spec 16901 5 16902
subst 16880 16881 77 16898 16903
* 16875 1
* 1 16875
= 16905 16906
spec 66 18 1660
spec 16907 1 16908
subst 16877 16878 77 16904 16909
gen 16910
gen 16911
gen 16912
mp 81 16874 16913
intro 16914
* 17 15782
+ 69 220
= 16916 16917
imp 72 16918
all 16919
* 5 2396
+ 59 16807
= 16921 16922
ind 72
* 17 2398
= 16925 1
= 69 1
+ 59 0
+ 69 0
= 16929 16852
refl 16928
law 16931
subst 16930 0 16807 16822 16932
= 1 16929
add0 59
law 16935
subst 16934 16928 59 16936 16932
subst 16927 16928 16922 16933 16937
= 16925 70
refl 16921
law 16940
subst 16939 2396 1 2402 16941
subst 16926 59 16922 16938 16942
mp 16923 16924 16943
* 112 15797
= 16945 1
* 17 9
* 112 15795
= 16948 1
+ 68 17
* 112 18
+ 16951 112
= 16952 1
+ 71 17
+ 421 148
+ 16955 112
= 16956 1
+ 70 17
+ 69 16958
+ 148 112
+ 421 16960
+ 421 1
= 16961 16962
mulS 17 1
law 16964
subst 15497 220 16958 16965 15499
refl 16959
law 16967
subst 16963 16958 220 16966 16968
+ 16955 1
+ 421 16886
= 16970 16971
+ 4571 5
+ 16973 1
+ 4571 8
= 16974 16975
all 16976
spec 23 69 1660
spec 16977 70 16978
spec 16972 17 16979
subst 16957 16959 16917 16969 16980
= 16952 5506
refl 16950
law 16983
subst 16982 68 71 1660 16984
subst 16953 16954 16917 16981 16985
mulS 17 8
law 16987
subst 16949 16950 16917 16986 16988
= 16945 326
refl 16916
law 16991
subst 16990 15782 9 15800 16992
subst 16946 16947 16917 16989 16993
intro 16994
gen 16995
mp 16920 16944 16996
gen 16997
gen 16998
mp 75 16915 16999
intro 17000
= 221 14542
imp 65 17002
all 17003
= 16801 48
ind 65
= 16807 1
* 0 5
= 1 17008
spec 49 1 1660
refl 48
law 17011
subst 17009 48 0 17010 17012
subst 17007 0 48 17013 16812
mp 17005 17006 17014
= 15577 1
= 16839 1
+ 64 5
* 6 17
= 1 17019
spec 62 1 1660
spec 61 5 17021
refl 14542
law 17023
subst 17020 14542 17018 17022 17024
= 16839 42
refl 16837
law 17027
subst 17026 59 64 1660 17028
subst 17017 17018 14542 17025 17029
subst 17016 16837 14542 17030 16844
intro 17031
gen 17032
mp 17004 17015 17033
gen 17034
mp 67 17001 17035
intro 17036
* 6 193
+ 221 193
= 17038 17039
imp 61 17040
all 17041
+ 16801 0
= 14661 17043
ind 61
= 14665 1
+ 16807 0
= 1 17047
add0 16801
law 17049
refl 17043
law 17051
subst 17048 17043 16801 17050 17052
subst 2503 16801 17043 17053 16815
subst 17046 0 17043 17054 14669
mp 17044 17045 17055
* 168 6
= 17057 1
+ 13278 168
= 17059 1
+ 60 6
+ 69 5
+ 17062 168
= 17063 1
+ 60 5
s 17065
+ 17062 17
s 17067
= 17068 1
+ 16837 1
s 17070
+ 16839 5
s 17072
= 17073 1
+ 16837 193
+ 16839 6
= 17076 16024
refl 17075
law 17078
subst 17077 16837 221 16847 17079
= 1 17076
addS 16837 1
law 17082
subst 17081 17075 17071 17083 17079
subst 17074 17075 17039 17080 17084
= 17068 193
+ 17062 1
+ 16852 5
= 17087 17088
+ 517 1
+ 16962 5
= 17090 17091
all 17092
spec 29 59 1660
spec 17093 1 17094
spec 17089 5 17095
refl 17066
law 17097
subst 17086 17065 17070 17096 17098
subst 17069 17071 17039 17085 17099
addS 60 5
law 17101
subst 17064 17066 17039 17100 17102
= 17059 16028
subst 17104 58 60 1660 14789
subst 17060 17061 17039 17103 17105
mulS 6 1
law 17107
subst 17058 14787 17039 17106 17108
intro 17109
gen 17110
mp 17042 17056 17111
gen 17112
mp 63 17037 17113
intro 17114
* 51 193
= 17116 193
imp 56 17117
all 17118
* 51 0
= 17120 0
ind 56
mul0 51
law 17123
mp 17121 17122 17124
* 51 6
= 17126 1
+ 55 51
+ 233 51
= 17129 1
+ 55 0
s 17131
+ 233 0
s 17133
= 17134 1
subst 2412 55 1 1660 2414
= 17134 193
add0 55
law 17138
refl 17132
law 17140
subst 17137 17131 55 17139 17141
subst 17135 2380 193 17136 17142
addS 55 0
law 17144
subst 17130 17132 193 17143 17145
mulS 51 1
law 17147
subst 17127 17128 193 17146 17148
intro 17149
gen 17150
mp 17119 17125 17151
mp 57 17115 17152
intro 17153
= 10573 1
+ 16801 1
+ 16807 5
= 17157 1
= 17157 13
refl 17156
law 17160
subst 17159 16801 0 16812 17161
subst 17158 2 1 16782 17162
mulS 1 0
law 17164
subst 17155 17156 1 17163 17165
gen 17166
mp 54 17154 17167
intro 17168
* 0 193
= 17170 0
imp 49 17171
all 17172
* 0 0
= 17174 0
ind 49
mul0 0
law 17177
mp 17175 17176 17178
* 0 6
= 17180 1
+ 48 0
+ 17008 0
= 17183 1
add0 48
law 17185
subst 17184 48 0 1660 17186
mulS 0 1
law 17188
subst 17181 17182 0 17187 17189
intro 17190
gen 17191
mp 17173 17179 17192
mp 50 17169 17193
intro 17194
= 113 25
imp 17196 5997
= 128 8
imp 17198 15510
all 17199
spec 40 17 1660
spec 17200 5 17201
spec 17197 1 17202
= 135 1
= 16081 1
spec 14 5 2391
subst 17205 13 8 17206 1660
subst 17204 42 8 17207 16117
mp 36 17203 17208
intro 17209
gen 17210
gen 17211
gen 17212
mp 47 17195 17213
intro 17214
+ 17 193
= 17216 15782
imp 17217 37
imp 38 17218
all 17219
= 2398 2396
imp 17221 104
ind 38
subst 16762 2396 1 2402 1660
subst 2510 2398 1 17224 16040
intro 17225
mp 17222 17223 17226
= 16076 9
inj 25 8
law 17229
+ 112 6
= 17231 1
subst 17232 15782 9 15800 1660
= 1 17231
addS 17 1
law 17235
refl 17216
law 17237
subst 17234 17216 16076 17236 17238
subst 16079 17216 9 17233 17239
mp 17228 17230 17240
mp 36 1660 17241
intro 17242
intro 17243
gen 17244
mp 17220 17227 17245
gen 17246
gen 17247
mp 41 17215 17248
intro 17249
+ 112 18
= 17251 1
+ 16875 5
= 17253 1
+ 10531 1
+ 17 112
+ 17256 1
= 17257 11234
spec 10480 17 10481
spec 17258 1 17259
= 17253 13
spec 5507 5 5508
refl 19
law 17263
subst 17261 18 10531 17262 17264
subst 17254 17255 31 17260 17265
= 1 17253
+ 16875 1
= 17268 11233
spec 5558 5 5559
spec 17269 1 17270
subst 17267 19 20 17271 17264
subst 17252 19 31 17266 17272
gen 17273
gen 17274
gen 17275
mp 35 17250 17276
intro 17277
+ 17 13
+ 135 17
= 1 17280
spec 5558 1 5559
spec 10479 5 17282
refl 26
law 17284
subst 17281 26 17279 17283 17285
= 17251 113
refl 20
law 17288
subst 17287 8 13 10771 17289
subst 17252 17279 26 17286 17290
subst 17254 20 26 17291 17271
gen 17292
gen 17293
gen 17294
mp 30 17278 17295
intro 17296
+ 18 193
+ 17 15782
= 17298 17299
imp 21 17300
all 17301
+ 8 0
+ 5 2396
= 17303 17304
ind 21
+ 18 0
= 17307 1
= 18 25
= 1 2398
refl 2396
law 17311
subst 17310 2396 1 2402 17312
refl 8
law 17314
subst 17309 1 2396 17313 17315
add0 8
law 17317
subst 17308 8 17304 17316 17318
mp 17305 17306 17319
+ 16875 6
= 17321 1
s 19
s 17253
= 17324 1
s 20
s 17251
= 17327 1
+ 17 9
+ 112 15795
= 17330 113
refl 17329
law 17332
subst 17331 9 15782 15803 17333
= 1 17330
addS 17 8
law 17336
subst 17335 17329 17326 17337 17333
subst 17328 17329 17299 17334 17338
= 17324 193
refl 17323
law 17341
subst 17340 19 20 1660 17342
subst 17325 17326 17299 17339 17343
addS 18 1
law 17345
subst 17322 17323 17299 17344 17346
intro 17347
gen 17348
mp 17302 17320 17349
gen 17350
gen 17351
mp 24 17297 17352
intro 17353
= 15782 13022
imp 14 17355
all 17356
= 2396 2
ind 14
+ 0 5
= 1 17360
refl 2
law 17362
subst 17361 2 1 16782 17363
subst 16760 1 2 17364 2402
mp 17358 17359 17365
s 13
= 1 13025
spec 11 1 1660
spec 10 5 17369
subst 17368 13022 17367 17370 13072
= 15795 193
refl 9
law 17373
subst 17372 8 13 1660 17374
subst 15796 17367 13022 17371 17375
subst 16036 9 13022 17376 15800
intro 17377
gen 17378
mp 17357 17366 17379
gen 17380
mp 16 17354 17381
intro 17382
+ 6 193
s 15782
= 17384 17385
imp 10 17386
all 17387
+ 193 0
= 17389 2397
ind 10
+ 6 0
= 17392 1
subst 15977 1 2396 17313 15999
add0 193
law 17395
subst 17393 193 2397 17394 17396
mp 17390 17391 17397
+ 168 6
= 17399 1
s 7
s 13028
= 17402 1
s 9
s 15795
= 17405 193
refl 17404
law 17407
subst 17406 9 15782 15803 17408
= 17402 193
refl 17401
law 17411
subst 17410 7 9 1660 17412
subst 17403 17404 17385 17409 17413
addS 6 1
law 17415
subst 17400 17401 17385 17414 17416
intro 17417
gen 17418
mp 17388 17398 17419
gen 17420
mp 12 17383 17421
intro 17422
+ 0 193
= 17424 193
imp 3 17425
all 17426
+ 0 0
= 17428 0
ind 3
add0 0
law 17431
mp 17429 17430 17432
+ 0 6
= 17434 1
s 2
s 17360
= 17437 193
refl 17436
law 17439
subst 17438 2 1 1660 17440
addS 0 1
law 17442
subst 17435 17436 193 17441 17443
intro 17444
gen 17445
mp 17427 17433 17446
mp 4 17423 17447"
open PadicDvdKernel.ReplayBlock
theorem goalOk : allowed PadicDvdKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take PadicDvdKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take PadicDvdKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take PadicDvdKernel.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take PadicDvdKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take PadicDvdKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take PadicDvdKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take PadicDvdKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take PadicDvdKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take PadicDvdKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take PadicDvdKernel.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take PadicDvdKernel.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done PadicDvdKernel.Theory.pa target part10.rest := by decide +kernel
theorem verified : PadicDvdKernel.accept PadicDvdKernel.Theory.pa target certificate := 
  finish PadicDvdKernel.Theory.pa target certificate goalOk
    (link PadicDvdKernel.Theory.pa target (start certificate) 23 result0
    (link PadicDvdKernel.Theory.pa target part0.rest 11 result1
    (link PadicDvdKernel.Theory.pa target part1.rest 11 result2
    (link PadicDvdKernel.Theory.pa target part2.rest 2 result3
    (link PadicDvdKernel.Theory.pa target part3.rest 2 result4
    (link PadicDvdKernel.Theory.pa target part4.rest 2 result5
    (link PadicDvdKernel.Theory.pa target part5.rest 5 result6
    (link PadicDvdKernel.Theory.pa target part6.rest 6 result7
    (link PadicDvdKernel.Theory.pa target part7.rest 7 result8
    (link PadicDvdKernel.Theory.pa target part8.rest 7 result9
    (link PadicDvdKernel.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False)))) → False)) → False)))))) :=
  PadicDvdKernel.export_negative verified PadicDvdKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1))))))))))) :=
  PadicDvdKernel.export_correct verified PadicDvdKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PadicDvdReplay

-- PadicDvd's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace PadicDvdReplay
open PadicDvdKernel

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

end PadicDvdReplay
