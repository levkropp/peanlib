-- Self-contained LLClosedCodesKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLClosedCodesKernel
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

end LLClosedCodesKernel



namespace LLClosedCodesKernel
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

end LLClosedCodesKernel



namespace LLClosedCodesKernel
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

end LLClosedCodesKernel



namespace LLClosedCodesKernel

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

end LLClosedCodesKernel



namespace LLClosedCodesKernel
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

end LLClosedCodesKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLClosedCodesKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLClosedCodesKernel.Term.var
  | "z" => some ``LLClosedCodesKernel.Term.zero
  | "s" => some ``LLClosedCodesKernel.Term.succ
  | "+" => some ``LLClosedCodesKernel.Term.add
  | "*" => some ``LLClosedCodesKernel.Term.mul
  | "bot" => some ``LLClosedCodesKernel.Form.bot
  | "=" => some ``LLClosedCodesKernel.Form.eq
  | "in" => some ``LLClosedCodesKernel.Form.mem
  | "imp" => some ``LLClosedCodesKernel.Form.imp
  | "all" => some ``LLClosedCodesKernel.Form.allN
  | "allS" => some ``LLClosedCodesKernel.Form.allS
  | "refl" => some ``LLClosedCodesKernel.Law.refl
  | "inj" => some ``LLClosedCodesKernel.Law.injective
  | "nz" => some ``LLClosedCodesKernel.Law.nonzero
  | "add0" => some ``LLClosedCodesKernel.Law.addZero
  | "addS" => some ``LLClosedCodesKernel.Law.addSucc
  | "mul0" => some ``LLClosedCodesKernel.Law.mulZero
  | "mulS" => some ``LLClosedCodesKernel.Law.mulSucc
  | "?" => some ``LLClosedCodesKernel.Proof.hole
  | "hyp" => some ``LLClosedCodesKernel.Proof.hyp
  | "law" => some ``LLClosedCodesKernel.Proof.law
  | "intro" => some ``LLClosedCodesKernel.Proof.intro
  | "mp" => some ``LLClosedCodesKernel.Proof.app
  | "dne" => some ``LLClosedCodesKernel.Proof.dne
  | "gen" => some ``LLClosedCodesKernel.Proof.genN
  | "genS" => some ``LLClosedCodesKernel.Proof.genS
  | "spec" => some ``LLClosedCodesKernel.Proof.specN
  | "specS" => some ``LLClosedCodesKernel.Proof.specS
  | "subst" => some ``LLClosedCodesKernel.Proof.subst
  | "ind" => some ``LLClosedCodesKernel.Proof.ind
  | "comp" => some ``LLClosedCodesKernel.Proof.comp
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

end LLClosedCodesKernel.Export


namespace LLClosedCodesReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLClosedCodesKernel.Form :=
  peanis_table% "v n3
v n1
* 0 1
z
* 3 3
+ 2 4
s 3
s 6
s 7
v n2
* 8 9
+ 10 4
v n0
* 11 12
* 3 9
* 8 3
+ 14 15
* 16 3
+ 13 17
+ 5 18
+ 19 3
* 3 1
* 0 3
+ 21 22
* 16 12
* 11 3
+ 24 25
+ 23 26
* 9 12
* 8 28
+ 2 29
+ 27 30
= 20 31
+ 15 14
* 33 3
+ 4 10
* 35 12
+ 34 36
+ 5 37
+ 38 3
* 35 3
* 33 12
+ 40 41
+ 23 42
+ 43 30
= 39 44
* 0 12
+ 46 4
* 9 1
+ 48 4
+ 47 49
+ 50 3
* 3 12
+ 52 22
* 9 3
+ 21 54
+ 53 55
+ 46 48
+ 56 57
= 51 58
+ 22 52
+ 60 55
+ 61 57
+ 4 46
+ 63 49
+ 64 3
= 62 65
* 7 0
+ 3 3
+ 67 68
+ 0 0
+ 3 70
= 69 71
+ 3 9
+ 3 73
+ 9 3
+ 3 75
= 74 76
bot
imp 77 78
imp 72 79
imp 80 78
imp 81 78
imp 66 82
imp 83 78
imp 84 78
imp 59 85
imp 86 78
imp 87 78
imp 45 88
imp 89 78
imp 90 78
imp 32 91
imp 92 78
all 93
all 94
all 95
all 96"
noncomputable def certificate : LLClosedCodesKernel.Proof :=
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
v n3
* 67 5
* 0 0
+ 68 69
s 39
s 71
* 72 0
* 0 17
+ 73 74
* 75 0
* 72 17
+ 69 77
* 78 1
+ 76 79
+ 70 80
+ 81 0
* 0 5
* 67 0
+ 83 84
* 78 0
* 75 1
+ 86 87
+ 85 88
* 72 55
+ 68 90
+ 89 91
= 82 92
* 67 1
+ 94 69
+ 54 69
+ 95 96
+ 97 0
+ 36 84
* 17 0
+ 83 100
+ 99 101
+ 94 54
+ 102 103
= 98 104
+ 84 36
+ 106 101
+ 107 103
+ 69 94
+ 109 96
+ 110 0
= 108 111
* 71 67
+ 0 0
+ 113 114
+ 67 67
+ 0 116
= 115 117
+ 0 17
+ 0 119
+ 17 0
+ 0 121
= 120 122
bot
imp 123 124
imp 118 125
imp 126 124
imp 127 124
imp 112 128
imp 129 124
imp 130 124
imp 105 131
imp 132 124
imp 133 124
imp 93 134
imp 135 124
+ 77 69
* 137 1
+ 74 73
* 139 0
+ 138 140
+ 70 141
+ 142 0
* 139 1
* 137 0
+ 144 145
+ 85 146
+ 147 91
= 143 148
hyp
v n4
* 151 17
+ 152 69
* 72 67
+ 154 69
* 155 5
* 0 67
+ 157 73
* 158 0
+ 156 159
+ 153 160
+ 161 0
= 162 1
* 1 17
* 5 67
+ 164 165
+ 164 166
+ 164 167
* 151 0
+ 74 169
* 158 5
* 155 0
+ 171 172
+ 170 173
* 72 68
+ 152 175
+ 174 176
= 1 177
= 177 1
+ 0 168
spec 3 168 150
+ 0 91
+ 0 176
= 183 2
= 176 1
+ 164 164
+ 164 186
+ 165 187
* 17 151
+ 165 165
+ 165 190
+ 189 191
= 192 1
+ 165 186
+ 164 194
+ 189 190
+ 165 196
+ 165 1
= 197 198
= 196 1
+ 165 164
+ 164 201
+ 189 165
+ 165 203
= 204 198
+ 189 1
+ 1 189
= 206 207
spec 15 165 150
spec 208 164 209
refl 202
law 211
subst 205 201 166 210 212
+ 189 198
+ 165 206
= 214 215
v n5
* 67 217
+ 218 8
+ 218 1
+ 5 220
= 219 221
all 222
spec 34 165 150
spec 223 164 224
spec 216 164 225
subst 200 202 167 213 226
refl 195
law 228
subst 199 194 167 227 229
spec 216 186 225
subst 193 195 168 230 231
+ 165 90
+ 189 175
= 234 206
= 175 1
+ 39 39
+ 39 237
* 238 164
* 238 165
= 240 1
* 39 164
* 237 164
+ 242 243
* 39 165
* 237 165
+ 245 246
= 247 1
+ 164 243
+ 165 246
= 250 198
= 246 1
+ 242 242
+ 245 245
= 254 1
+ 164 242
+ 165 245
= 257 198
spec 41 164 150
refl 256
law 260
subst 258 242 164 259 261
+ 1 245
= 254 263
refl 253
law 265
subst 264 242 164 259 266
subst 255 256 186 262 267
* 237 1
+ 40 40
= 269 270
+ 39 5
* 272 1
+ 40 44
= 273 274
all 275
spec 65 39 150
spec 276 39 277
spec 271 164 278
subst 252 253 186 268 279
refl 249
law 281
subst 251 243 186 280 282
+ 1 246
= 247 284
refl 244
law 286
subst 285 242 164 259 287
subst 248 249 187 283 288
* 238 1
+ 40 269
= 290 291
spec 276 237 277
spec 292 164 293
subst 241 244 187 289 294
* 238 55
* 238 68
= 297 290
* 1 67
= 94 299
spec 51 17 150
spec 300 1 301
refl 296
law 303
subst 298 55 164 302 304
* 1 68
= 175 306
= 72 1
+ 237 39
+ 237 1
+ 39 1
+ 39 311
= 310 312
+ 272 1
+ 39 8
= 314 315
all 316
spec 23 39 150
spec 317 39 318
spec 313 39 319
s 237
= 1 309
= 309 1
+ 237 0
s 324
s 1
= 325 326
add0 237
law 328
refl 325
law 330
subst 327 324 237 329 331
addS 237 0
law 333
subst 323 325 321 332 334
refl 309
law 336
subst 322 309 321 335 337
= 72 326
= 1 237
= 237 1
+ 39 0
s 342
= 343 326
add0 39
law 345
refl 343
law 347
subst 344 342 39 346 348
addS 39 0
law 350
subst 341 343 71 349 351
refl 237
law 353
subst 340 237 71 352 354
refl 72
law 356
subst 339 71 237 355 357
subst 308 321 309 338 358
subst 308 309 238 320 359
refl 90
law 361
subst 307 72 238 360 362
subst 236 296 239 305 363
subst 236 239 187 295 364
refl 233
law 366
subst 235 90 187 365 367
+ 1 175
= 176 369
* 151 1
* 1 151
= 371 372
spec 51 67 150
spec 373 5 374
refl 91
law 376
subst 370 68 165 375 377
subst 185 233 188 368 378
subst 185 188 168 232 379
refl 182
law 381
subst 184 91 168 380 382
+ 1 176
= 177 384
= 174 1
add0 0
law 387
+ 0 146
+ 0 173
= 390 2
= 173 1
+ 0 145
+ 0 172
= 394 2
= 172 1
+ 17 17
+ 17 397
* 398 0
mul0 398
law 400
* 1 0
= 172 402
= 155 1
+ 398 0
add0 398
law 406
+ 398 69
+ 67 116
+ 409 69
+ 409 1
= 410 411
mul0 0
law 413
refl 408
law 415
subst 412 69 0 414 416
+ 1 69
= 155 418
= 154 1
* 238 17
* 238 67
= 422 1
* 39 17
* 237 17
+ 424 425
* 39 67
* 237 67
+ 427 428
= 429 1
+ 17 425
+ 67 428
+ 67 1
= 432 433
= 428 1
+ 424 424
+ 427 427
= 437 1
+ 17 424
+ 67 427
= 440 433
spec 41 17 150
refl 439
law 443
subst 441 424 17 442 444
+ 1 427
= 437 446
refl 436
law 448
subst 447 424 17 442 449
subst 438 439 397 445 450
spec 271 17 278
subst 435 436 397 451 452
refl 431
law 454
subst 434 425 397 453 455
+ 1 428
= 429 457
refl 426
law 459
subst 458 424 17 442 460
subst 430 431 398 456 461
spec 292 17 293
subst 423 426 398 462 463
= 154 299
refl 77
law 466
subst 465 72 238 360 467
subst 420 421 398 464 468
refl 137
law 470
subst 419 77 398 469 471
subst 404 408 405 417 472
subst 404 405 398 407 473
refl 145
law 475
subst 403 137 398 474 476
subst 396 399 0 401 477
refl 393
law 479
subst 395 145 0 478 480
+ 1 172
= 173 482
= 171 1
spec 37 1 150
= 171 49
= 158 1
+ 0 73
= 488 2
= 73 1
* 238 0
mul0 238
law 492
= 73 402
refl 73
law 495
subst 494 72 238 360 496
subst 490 491 0 493 497
refl 488
law 499
subst 489 73 0 498 500
+ 1 73
= 158 502
spec 37 17 150
refl 139
law 505
subst 503 74 0 504 506
subst 487 488 114 501 507
subst 487 114 0 388 508
refl 144
law 510
subst 486 139 0 509 511
subst 484 36 0 485 512
refl 146
law 514
subst 483 144 0 513 515
subst 392 393 114 481 516
subst 392 114 0 388 517
refl 389
law 519
subst 391 146 0 518 520
+ 1 173
= 174 522
= 170 1
+ 0 84
+ 0 169
= 526 2
mul0 67
law 528
refl 525
law 530
subst 527 84 0 529 531
+ 1 169
= 170 533
spec 37 5 150
refl 85
law 536
subst 534 83 0 535 537
subst 524 525 114 532 538
subst 524 114 0 388 539
refl 147
law 541
subst 523 85 0 540 542
subst 386 389 114 521 543
subst 386 114 0 388 544
refl 148
law 546
subst 385 147 0 545 547
subst 179 182 180 383 548
subst 179 180 168 181 549
subst 178 148 168 550 547
+ 168 0
add0 168
law 553
+ 1 0
= 162 555
= 161 1
+ 165 141
+ 189 160
= 559 206
= 160 1
+ 187 0
add0 187
law 563
+ 187 140
+ 191 159
+ 191 1
= 566 567
= 159 1
= 159 402
refl 140
law 571
subst 570 139 0 509 572
subst 569 69 0 414 573
refl 565
law 575
subst 568 140 0 574 576
+ 1 159
= 160 578
= 156 1
* 398 1
* 409 5
= 582 1
* 397 1
+ 55 584
* 116 5
+ 68 586
= 587 1
+ 164 584
+ 165 586
= 590 198
= 586 1
+ 55 55
+ 68 68
= 594 1
+ 164 55
+ 165 68
= 597 198
refl 596
law 599
subst 598 55 164 302 600
+ 1 68
= 594 602
refl 593
law 604
subst 603 55 164 302 605
subst 595 596 186 601 606
* 116 1
+ 94 94
= 608 609
+ 151 5
* 611 1
+ 371 44
= 612 613
all 614
spec 65 17 150
spec 615 17 616
spec 610 1 617
subst 592 593 186 607 618
refl 589
law 620
subst 591 584 186 619 621
+ 1 586
= 587 623
refl 585
law 625
subst 624 55 164 302 626
subst 588 589 187 622 627
* 409 1
+ 94 608
= 629 630
spec 615 397 616
spec 631 1 632
subst 583 585 187 628 633
= 156 49
refl 138
law 636
subst 635 137 398 474 637
subst 580 581 187 634 638
refl 141
law 640
subst 579 138 187 639 641
subst 561 565 562 577 642
subst 561 562 187 564 643
refl 558
law 645
subst 560 141 187 644 646
+ 1 160
= 161 648
= 153 1
+ 165 0
add0 165
law 652
+ 165 69
+ 189 69
= 655 206
refl 654
law 657
subst 656 69 0 414 658
= 153 418
refl 70
law 661
subst 660 68 165 375 662
subst 650 654 651 659 663
subst 650 651 165 653 664
refl 142
law 666
subst 649 70 165 665 667
subst 557 558 188 647 668
subst 557 188 168 232 669
refl 143
law 671
subst 556 142 168 670 672
subst 163 552 168 554 673
subst 163 168 148 551 674
mp 149 150 675
+ 73 157
* 677 0
+ 69 154
* 679 5
+ 678 680
+ 153 681
+ 682 0
= 683 1
* 679 0
* 677 5
+ 685 686
+ 170 687
+ 688 176
= 1 689
= 689 1
= 689 384
= 688 1
+ 0 88
+ 0 687
= 695 2
= 687 1
+ 0 87
+ 0 686
= 699 2
= 686 1
= 686 49
= 677 1
+ 0 74
+ 0 157
= 705 2
refl 704
law 707
subst 706 74 0 504 708
+ 1 157
= 677 710
refl 75
law 712
subst 711 73 0 498 713
subst 703 704 114 709 714
subst 703 114 0 388 715
refl 87
law 717
subst 702 75 0 716 718
subst 701 36 0 485 719
refl 698
law 721
subst 700 87 0 720 722
+ 1 686
= 687 724
= 685 1
= 685 402
= 679 1
+ 0 398
spec 3 398 150
+ 0 77
+ 0 154
= 732 2
refl 731
law 734
subst 733 77 398 469 735
+ 1 154
= 679 737
refl 78
law 739
subst 738 69 0 414 740
subst 728 731 729 736 741
subst 728 729 398 730 742
refl 86
law 744
subst 727 78 398 743 745
subst 726 399 0 401 746
refl 88
law 748
subst 725 86 0 747 749
subst 697 698 114 723 750
subst 697 114 0 388 751
refl 694
law 753
subst 696 88 0 752 754
+ 1 687
= 688 756
refl 89
law 758
subst 757 85 0 540 759
subst 693 694 114 755 760
subst 693 114 0 388 761
refl 92
law 763
subst 692 89 0 762 764
subst 691 182 180 383 765
subst 691 180 168 181 766
subst 690 92 168 767 764
= 683 555
= 682 1
+ 165 80
+ 189 681
= 772 206
= 681 1
+ 0 187
spec 3 187 150
+ 0 79
+ 0 680
= 778 2
= 680 1
= 680 49
refl 79
law 782
subst 781 78 398 743 783
subst 780 581 187 634 784
refl 777
law 786
subst 779 79 187 785 787
+ 1 680
= 681 789
= 678 1
= 678 402
refl 76
law 793
subst 792 75 0 716 794
subst 791 69 0 414 795
refl 80
law 797
subst 790 76 0 796 798
subst 774 777 775 788 799
subst 774 775 187 776 800
refl 771
law 802
subst 773 80 187 801 803
+ 1 681
= 682 805
refl 81
law 807
subst 806 70 165 665 808
subst 770 771 188 804 809
subst 770 188 168 232 810
refl 82
law 812
subst 769 81 168 811 813
subst 684 552 168 554 814
subst 684 168 92 768 815
mp 93 150 816
* 151 5
+ 818 69
* 67 17
+ 820 69
+ 819 821
+ 822 0
= 823 1
* 5 17
+ 299 825
+ 83 169
+ 74 84
+ 827 828
+ 818 820
+ 829 830
= 1 831
= 831 1
+ 0 826
spec 3 826 150
+ 0 103
+ 0 830
= 837 2
= 830 1
+ 299 54
* 5 151
+ 841 820
+ 841 1
= 842 843
spec 300 5 301
refl 840
law 846
subst 844 54 825 845 847
+ 1 820
= 830 849
spec 373 1 374
refl 103
law 852
subst 850 94 299 851 853
subst 839 840 826 848 854
refl 836
law 856
subst 838 103 826 855 857
+ 1 830
= 831 859
= 829 1
+ 0 101
+ 0 828
= 863 2
= 828 1
+ 0 100
= 525 2
mul0 17
law 868
refl 866
law 870
subst 867 100 0 869 871
+ 1 84
= 828 873
refl 101
law 875
subst 874 83 0 535 876
subst 865 866 114 872 877
subst 865 114 0 388 878
refl 862
law 880
subst 864 101 0 879 881
+ 1 828
= 829 883
= 827 1
= 827 533
refl 99
law 887
subst 886 36 0 485 888
subst 885 525 114 532 889
subst 885 114 0 388 890
refl 102
law 892
subst 884 99 0 891 893
subst 861 862 114 882 894
subst 861 114 0 388 895
refl 104
law 897
subst 860 102 0 896 898
subst 833 836 834 858 899
subst 833 834 826 835 900
subst 832 104 826 901 898
+ 826 0
add0 826
law 904
= 823 555
= 822 1
+ 299 96
+ 841 821
= 909 843
= 821 1
+ 825 0
add0 825
law 913
+ 825 69
* 17 67
+ 916 69
+ 916 1
= 917 918
refl 915
law 920
subst 919 69 0 414 921
= 821 418
refl 96
law 924
subst 923 54 825 845 925
subst 911 915 912 922 926
subst 911 912 825 914 927
refl 908
law 929
subst 910 96 825 928 930
+ 1 821
= 822 932
= 819 1
+ 299 0
add0 299
law 936
+ 299 69
+ 841 69
= 939 843
refl 938
law 941
subst 940 69 0 414 942
= 819 418
refl 95
law 945
subst 944 94 299 851 946
subst 934 938 935 943 947
subst 934 935 299 937 948
refl 97
law 950
subst 933 95 299 949 951
subst 907 908 826 931 952
refl 98
law 954
subst 906 97 826 953 955
subst 824 903 826 905 956
subst 824 826 104 902 957
mp 105 150 958
+ 169 83
+ 960 828
+ 961 830
= 962 1
+ 69 818
+ 964 821
+ 965 0
= 1 966
= 966 1
= 966 555
= 965 1
= 965 932
= 964 1
+ 0 299
spec 3 299 150
+ 0 94
+ 0 818
= 976 2
refl 975
law 978
subst 977 94 299 851 979
+ 1 818
= 964 981
refl 109
law 983
subst 982 69 0 414 984
subst 972 975 973 980 985
subst 972 973 299 974 986
refl 110
law 988
subst 971 109 299 987 989
subst 970 908 826 931 990
refl 111
law 992
subst 969 110 826 991 993
subst 968 903 826 905 994
subst 967 111 826 995 993
= 962 859
= 961 1
= 961 883
= 960 1
+ 0 36
+ 0 83
= 1002 2
refl 1001
law 1004
subst 1003 36 0 485 1005
+ 1 83
= 960 1007
refl 106
law 1009
subst 1008 84 0 529 1010
subst 1000 1001 114 1006 1011
subst 1000 114 0 388 1012
refl 107
law 1014
subst 999 106 0 1013 1015
subst 998 862 114 882 1016
subst 998 114 0 388 1017
refl 108
law 1019
subst 997 107 0 1018 1020
subst 963 836 834 858 1021
subst 963 834 826 835 1022
subst 963 826 111 996 1023
mp 112 150 1024
* 71 151
+ 1026 114
= 1027 1
+ 151 151
+ 0 1029
= 1 1030
spec 3 116 150
refl 117
law 1033
subst 1031 117 116 1032 1034
+ 116 0
add0 116
law 1037
+ 116 114
+ 1029 114
+ 1029 1
= 1040 1041
refl 1039
law 1043
subst 1042 114 0 388 1044
+ 1 114
= 1027 1046
= 1026 1
* 237 151
= 1049 1
* 39 151
+ 1051 1051
= 1052 1
+ 151 1051
+ 151 1
= 1054 1055
spec 41 67 150
refl 440
law 1058
subst 1056 427 67 1057 1059
+ 1 1051
= 1052 1061
refl 437
law 1063
subst 1062 427 67 1057 1064
subst 1053 440 116 1060 1065
spec 271 67 278
subst 1050 437 116 1066 1067
= 1026 372
refl 113
law 1070
subst 1069 71 237 355 1071
subst 1048 428 116 1068 1072
refl 115
law 1074
subst 1047 113 116 1073 1075
subst 1028 1039 1036 1045 1076
subst 1028 1036 116 1038 1077
subst 1028 116 117 1035 1078
mp 118 150 1079
+ 0 67
+ 0 1081
= 1082 1
+ 67 0
+ 0 1084
= 1 1085
= 1085 1
spec 3 17 150
= 1085 2
add0 17
law 1090
refl 122
law 1092
subst 1089 121 17 1091 1093
subst 1087 119 17 1088 1094
subst 1086 122 17 1095 1093
= 1082 2
refl 120
law 1098
subst 1097 119 17 1088 1099
subst 1083 119 17 1088 1100
subst 1083 17 122 1096 1101
mp 123 1080 1102
intro 1103
mp 127 1025 1104
intro 1105
mp 130 959 1106
intro 1107
mp 133 817 1108
intro 1109
mp 136 676 1110
intro 1111
gen 1112
gen 1113
gen 1114
gen 1115
intro 1116
+ 67 17
* 1118 5
= 1119 1
* 1 18
* 5 1118
= 1122 1
+ 164 49
+ 165 825
= 1125 1
+ 55 49
+ 68 825
+ 68 1
= 1128 1129
spec 51 1 150
spec 50 5 1131
refl 1127
law 1133
subst 1130 49 44 1132 1134
+ 1 825
= 1125 1136
spec 50 17 1131
refl 1124
law 1139
subst 1137 164 55 1138 1140
subst 1126 1127 62 1135 1141
* 5 433
+ 165 44
= 1143 1144
spec 59 1 150
spec 58 17 1146
spec 1145 5 1147
subst 1123 1124 62 1142 1148
* 1118 1
* 1 1118
= 1150 1151
spec 51 18 150
spec 1152 1 1153
subst 1120 1121 62 1149 1154
gen 1155
gen 1156
gen 1157
mp 66 1117 1158
intro 1159
+ 5 326
* 17 1161
* 17 326
+ 54 1163
= 1162 1164
imp 57 1165
all 1166
* 5 555
* 5 0
+ 44 1169
= 1168 1170
ind 57
+ 5 0
* 17 1173
= 1174 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1178 1179
= 1 100
mul0 5
law 1182
refl 1169
law 1184
subst 1181 1169 0 1183 1185
refl 1177
law 1187
subst 1180 0 1169 1186 1188
= 1 1178
add0 44
law 1191
subst 1190 1177 44 1192 1188
subst 1176 1177 1170 1189 1193
= 1174 55
add0 1
law 1196
refl 1168
law 1198
subst 1195 555 1 1197 1199
subst 1175 44 1170 1194 1200
mp 1171 1172 1201
+ 17 6
* 67 1203
= 1204 1
* 17 9
s 18
* 67 1207
= 1208 1
+ 53 17
* 67 18
+ 1211 67
= 1212 1
+ 56 17
+ 820 68
+ 1215 67
= 1216 1
+ 55 17
+ 54 1218
+ 68 67
+ 820 1220
+ 820 1
= 1221 1222
* 67 6
= 1 1224
mulS 17 1
law 1226
refl 1163
law 1228
subst 1225 1163 1218 1227 1229
refl 1219
law 1231
subst 1223 1218 1163 1230 1232
+ 1215 1
+ 820 1129
= 1234 1235
* 151 67
+ 1237 5
+ 1238 1
+ 1237 8
= 1239 1240
all 1241
spec 23 54 150
spec 1242 55 1243
spec 1236 17 1244
subst 1217 1219 1164 1233 1245
+ 1 67
= 1212 1247
refl 1210
law 1249
subst 1248 53 56 150 1250
subst 1213 1214 1164 1246 1251
mulS 17 8
law 1253
subst 1209 1210 1164 1252 1254
= 1204 94
addS 5 1
law 1257
refl 1162
law 1259
subst 1256 1161 9 1258 1260
subst 1205 1206 1164 1255 1261
intro 1262
gen 1263
mp 1167 1202 1264
gen 1265
gen 1266
mp 60 1160 1267
intro 1268
* 5 326
* 326 5
= 1270 1271
imp 50 1272
all 1273
= 402 36
ind 50
= 1169 1
= 1 83
refl 36
law 1279
subst 1278 36 0 485 1280
mul0 1
law 1282
subst 1277 0 36 1281 1283
mp 1275 1276 1284
* 17 6
= 1286 1
+ 44 5
+ 54 17
= 1289 1
+ 49 5
* 6 17
= 1 1292
spec 47 1 150
spec 46 5 1294
refl 1271
law 1296
subst 1293 1271 1291 1295 1297
+ 1 17
= 1289 1299
refl 1288
law 1301
subst 1300 44 49 150 1302
subst 1290 1291 1271 1298 1303
mulS 5 1
law 1305
subst 1287 1288 1271 1304 1306
intro 1307
gen 1308
mp 1274 1285 1309
gen 1310
mp 52 1269 1311
intro 1312
* 6 326
+ 1270 326
= 1314 1315
imp 46 1316
all 1317
* 326 0
+ 402 0
= 1319 1320
ind 46
* 6 0
= 1323 1
= 0 1
+ 1169 0
= 1 1326
add0 402
law 1328
refl 1320
law 1330
subst 1327 1320 402 1329 1331
= 1 1169
refl 402
law 1334
subst 1333 402 0 1283 1335
subst 1325 402 1320 1332 1336
mul0 326
law 1338
subst 1324 0 1320 1337 1339
mp 1321 1322 1340
s 17
* 1342 6
= 1343 1
+ 43 6
* 1342 5
+ 1346 1342
= 1347 1
+ 45 6
+ 54 5
+ 1350 1342
= 1351 1
+ 45 5
s 1353
+ 1350 17
s 1355
= 1356 1
+ 1288 1
s 1358
+ 1289 5
s 1360
= 1361 1
+ 1288 326
+ 1289 6
+ 1 6
= 1364 1365
= 1 1286
refl 1270
law 1368
subst 1367 1270 1288 1306 1369
refl 1363
law 1371
subst 1366 1288 1270 1370 1372
= 1 1364
addS 1288 1
law 1375
subst 1374 1363 1359 1376 1372
subst 1362 1363 1315 1373 1377
= 1356 326
+ 1350 1
+ 1179 5
= 1380 1381
+ 820 5
+ 1383 1
+ 1222 5
= 1384 1385
all 1386
spec 29 44 150
spec 1387 1 1388
spec 1382 5 1389
refl 1354
law 1391
subst 1379 1353 1358 1390 1392
subst 1357 1359 1315 1378 1393
addS 45 5
law 1395
subst 1352 1354 1315 1394 1396
+ 1 1342
= 1347 1398
refl 1345
law 1400
subst 1399 43 45 150 1401
subst 1348 1349 1315 1397 1402
mulS 6 1
law 1404
subst 1344 1345 1315 1403 1405
intro 1406
gen 1407
mp 1318 1341 1408
gen 1409
mp 48 1313 1410
intro 1411
* 39 326
= 1413 326
imp 41 1414
all 1415
* 39 0
= 1417 0
ind 41
mul0 39
law 1420
mp 1418 1419 1421
* 39 6
= 1423 1
+ 40 39
* 39 5
+ 1426 39
= 1427 1
+ 40 0
s 1429
+ 1426 0
s 1431
= 1432 1
s 40
s 1426
= 1435 326
refl 1434
law 1437
subst 1436 40 1 150 1438
= 1432 326
add0 40
law 1441
refl 1430
law 1443
subst 1440 1429 40 1442 1444
subst 1433 1434 326 1439 1445
addS 40 0
law 1447
subst 1428 1430 326 1446 1448
mulS 39 1
law 1450
subst 1424 1425 326 1449 1451
intro 1452
gen 1453
mp 1416 1422 1454
mp 42 1412 1455
intro 1456
* 0 326
= 1458 0
imp 37 1459
all 1460
= 69 0
ind 37
mp 1462 1463 414
* 0 6
= 1465 1
+ 36 0
+ 83 0
= 1468 1
add0 36
law 1470
subst 1469 36 0 150 1471
mulS 0 1
law 1473
subst 1466 1467 0 1472 1474
intro 1475
gen 1476
mp 1461 1464 1477
mp 38 1457 1478
intro 1479
+ 67 18
= 1481 1
+ 1118 5
= 1483 1
+ 5 17
+ 1485 1
+ 17 67
+ 1487 1
+ 17 433
= 1488 1489
+ 67 5
+ 1491 1
+ 67 8
= 1492 1493
all 1494
spec 23 5 150
spec 1495 17 1496
spec 1490 1 1497
= 1483 13
= 433 1247
spec 15 17 150
spec 1500 5 1501
refl 19
law 1503
subst 1499 18 1485 1502 1504
subst 1484 1486 31 1498 1505
= 1 1483
+ 1118 1
+ 67 25
= 1508 1509
+ 611 1
+ 151 8
= 1511 1512
all 1513
spec 23 17 150
spec 1514 5 1515
spec 1510 1 1516
subst 1507 19 20 1517 1504
subst 1482 19 31 1506 1518
gen 1519
gen 1520
gen 1521
mp 35 1480 1522
intro 1523
+ 17 13
+ 1491 17
= 1 1526
spec 1514 1 1515
spec 1494 5 1528
refl 26
law 1530
subst 1527 26 1525 1529 1531
= 1481 433
= 25 1299
spec 15 5 150
spec 1534 1 1535
refl 20
law 1537
subst 1533 8 13 1536 1538
subst 1482 1525 26 1532 1539
subst 1484 20 26 1540 1517
gen 1541
gen 1542
gen 1543
mp 30 1524 1544
intro 1545
+ 18 326
+ 17 1161
= 1547 1548
imp 21 1549
all 1550
+ 8 0
+ 5 555
= 1552 1553
ind 21
+ 18 0
= 1556 1
= 18 25
= 1 1173
refl 555
law 1560
subst 1559 555 1 1197 1561
refl 8
law 1563
subst 1558 1 555 1562 1564
add0 8
law 1566
subst 1557 8 1553 1565 1567
mp 1554 1555 1568
+ 1118 6
= 1570 1
s 19
s 1483
= 1573 1
s 20
s 1481
= 1576 1
+ 17 9
+ 67 1207
= 1579 433
= 1 1203
refl 1161
law 1582
subst 1581 1161 9 1258 1583
refl 1578
law 1585
subst 1580 9 1161 1584 1586
= 1 1579
addS 17 8
law 1589
subst 1588 1578 1575 1590 1586
subst 1577 1578 1548 1587 1591
= 1573 326
refl 1572
law 1594
subst 1593 19 20 150 1595
subst 1574 1575 1548 1592 1596
addS 18 1
law 1598
subst 1571 1572 1548 1597 1599
intro 1600
gen 1601
mp 1551 1569 1602
gen 1603
gen 1604
mp 24 1546 1605
intro 1606
+ 326 5
= 1161 1608
imp 14 1609
all 1610
= 555 2
ind 14
= 1173 1
+ 0 5
= 1 1615
spec 3 1 150
refl 2
law 1618
subst 1616 2 1 1617 1619
subst 1614 1 2 1620 1197
mp 1612 1613 1621
= 1203 1
= 1207 1
s 13
+ 6 17
= 1 1626
spec 11 1 150
spec 10 5 1628
refl 1608
law 1630
subst 1627 1608 1625 1629 1631
= 1207 326
refl 9
law 1634
subst 1633 8 13 150 1635
subst 1624 1625 1608 1632 1636
subst 1623 9 1608 1637 1258
intro 1638
gen 1639
mp 1611 1622 1640
gen 1641
mp 16 1607 1642
intro 1643
+ 6 326
s 1161
= 1645 1646
imp 10 1647
all 1648
+ 326 0
s 555
= 1650 1651
ind 10
+ 6 0
= 1654 1
= 6 326
refl 326
law 1657
subst 1656 1 555 1562 1658
add0 326
law 1660
subst 1655 326 1651 1659 1661
mp 1652 1653 1662
+ 1342 6
= 1664 1
s 7
+ 1342 5
s 1667
= 1668 1
s 9
s 1207
= 1671 326
refl 1670
law 1673
subst 1672 9 1161 1584 1674
= 1668 326
refl 1666
law 1677
subst 1676 7 9 150 1678
subst 1669 1670 1646 1675 1679
addS 6 1
law 1681
subst 1665 1666 1646 1680 1682
intro 1683
gen 1684
mp 1649 1663 1685
gen 1686
mp 12 1644 1687
intro 1688
+ 0 326
= 1690 326
imp 3 1691
all 1692
= 114 0
ind 3
mp 1694 1695 388
+ 0 6
= 1697 1
s 2
s 1615
= 1700 326
refl 1699
law 1702
subst 1701 2 1 150 1703
addS 0 1
law 1705
subst 1698 1699 326 1704 1706
intro 1707
gen 1708
mp 1693 1696 1709
mp 4 1689 1710"
theorem verified : LLClosedCodesKernel.accept LLClosedCodesKernel.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 * n2) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (0 * 0)) * n3) + (((0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0))) + 0) = ((((0 * n2) + (n0 * 0)) + ((((0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * n3) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (0 * 0)) * 0))) + ((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))))) → ((((((((n0 * n2) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * n1)) * 0) + (((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) * n3))) + 0) = ((((0 * n2) + (n0 * 0)) + ((((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * n1)) * n3))) + ((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))))) → ((((((((n0 * n3) + (0 * 0)) + ((n1 * n2) + (0 * 0))) + 0) = ((((0 * n3) + (n0 * 0)) + ((0 * n2) + (n1 * 0))) + ((n0 * n3) + (n1 * n2)))) → ((((((((n0 * 0) + (0 * n3)) + ((0 * n2) + (n1 * 0))) + ((n0 * n3) + (n1 * n2))) = ((((0 * 0) + (n0 * n3)) + ((n1 * n2) + (0 * 0))) + 0)) → (((((((Nat.succ (Nat.succ 0)) * n0) + (0 + 0)) = (0 + (n0 + n0))) → (((0 + (0 + n1)) = (0 + (n1 + 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  LLClosedCodesKernel.export_negative verified LLClosedCodesKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 * n2) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (0 * 0)) * n3) + (((0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * 0))) + 0) = ((((0 * n2) + (n0 * 0)) + ((((0 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) * n3) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (0 * 0)) * 0))) + ((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))))) ∧ ((((((n0 * n2) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * n1)) * 0) + (((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) * n3))) + 0) = ((((0 * n2) + (n0 * 0)) + ((((0 * 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * n1)) * n3))) + ((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))))) ∧ ((((((n0 * n3) + (0 * 0)) + ((n1 * n2) + (0 * 0))) + 0) = ((((0 * n3) + (n0 * 0)) + ((0 * n2) + (n1 * 0))) + ((n0 * n3) + (n1 * n2)))) ∧ ((((((n0 * 0) + (0 * n3)) + ((0 * n2) + (n1 * 0))) + ((n0 * n3) + (n1 * n2))) = ((((0 * 0) + (n0 * n3)) + ((n1 * n2) + (0 * 0))) + 0)) ∧ (((((Nat.succ (Nat.succ 0)) * n0) + (0 + 0)) = (0 + (n0 + n0))) ∧ ((0 + (0 + n1)) = (0 + (n1 + 0)))))))))))) :=
  LLClosedCodesKernel.export_correct verified LLClosedCodesKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end LLClosedCodesReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace LLClosedCodesReplay
open LLClosedCodesKernel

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

end LLClosedCodesReplay
