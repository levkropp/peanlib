-- Self-contained CentralLowerKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CentralLowerKernel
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

end CentralLowerKernel



namespace CentralLowerKernel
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

end CentralLowerKernel



namespace CentralLowerKernel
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

end CentralLowerKernel



namespace CentralLowerKernel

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

end CentralLowerKernel



namespace CentralLowerKernel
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

end CentralLowerKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CentralLowerKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CentralLowerKernel.Term.var
  | "z" => some ``CentralLowerKernel.Term.zero
  | "s" => some ``CentralLowerKernel.Term.succ
  | "+" => some ``CentralLowerKernel.Term.add
  | "*" => some ``CentralLowerKernel.Term.mul
  | "bot" => some ``CentralLowerKernel.Form.bot
  | "=" => some ``CentralLowerKernel.Form.eq
  | "in" => some ``CentralLowerKernel.Form.mem
  | "imp" => some ``CentralLowerKernel.Form.imp
  | "all" => some ``CentralLowerKernel.Form.allN
  | "allS" => some ``CentralLowerKernel.Form.allS
  | "refl" => some ``CentralLowerKernel.Law.refl
  | "inj" => some ``CentralLowerKernel.Law.injective
  | "nz" => some ``CentralLowerKernel.Law.nonzero
  | "add0" => some ``CentralLowerKernel.Law.addZero
  | "addS" => some ``CentralLowerKernel.Law.addSucc
  | "mul0" => some ``CentralLowerKernel.Law.mulZero
  | "mulS" => some ``CentralLowerKernel.Law.mulSucc
  | "?" => some ``CentralLowerKernel.Proof.hole
  | "hyp" => some ``CentralLowerKernel.Proof.hyp
  | "law" => some ``CentralLowerKernel.Proof.law
  | "intro" => some ``CentralLowerKernel.Proof.intro
  | "mp" => some ``CentralLowerKernel.Proof.app
  | "dne" => some ``CentralLowerKernel.Proof.dne
  | "gen" => some ``CentralLowerKernel.Proof.genN
  | "genS" => some ``CentralLowerKernel.Proof.genS
  | "spec" => some ``CentralLowerKernel.Proof.specN
  | "specS" => some ``CentralLowerKernel.Proof.specS
  | "subst" => some ``CentralLowerKernel.Proof.subst
  | "ind" => some ``CentralLowerKernel.Proof.ind
  | "comp" => some ``CentralLowerKernel.Proof.comp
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

end CentralLowerKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CentralLowerKernel.ReplayBlock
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

end CentralLowerKernel.ReplayBlock


namespace CentralLowerReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CentralLowerKernel.Form :=
  peanis_table% "z
s 0
s 1
s 2
s 3
v n0
+ 4 5
v n3
= 6 7
bot
imp 8 9
all 10
imp 11 9
+ 2 5
v n1
* 1 14
s 15
= 13 16
imp 17 9
all 18
imp 19 9
v n2
* 5 16
+ 22 1
= 21 23
imp 24 9
all 25
imp 26 9
imp 27 9
imp 20 28
imp 29 9
s 21
+ 31 5
v n7
= 32 33
imp 34 9
all 35
imp 36 9
s 14
+ 38 5
* 31 7
s 40
= 39 41
imp 42 9
all 43
imp 44 9
v n4
* 5 41
+ 47 14
= 46 48
imp 49 9
all 50
imp 51 9
imp 52 9
imp 45 53
imp 54 9
* 14 4
s 56
+ 57 5
s 31
* 59 7
s 60
= 58 61
imp 62 9
all 63
imp 64 9
* 5 61
+ 66 56
= 46 67
imp 68 9
all 69
imp 70 9
imp 71 9
imp 65 72
imp 73 9
imp 55 74
imp 37 75
all 76
all 77
s 46
+ 79 5
v n5
s 81
* 82 14
s 83
= 80 84
imp 85 9
all 86
imp 87 9
* 5 84
+ 89 46
= 21 90
imp 91 9
all 92
imp 93 9
imp 94 9
imp 88 95
imp 96 9
imp 97 9
imp 78 98
imp 99 9
imp 100 9
imp 30 101
imp 102 9
imp 103 9
all 104
imp 105 9
imp 106 9
all 107
imp 108 9
* 2 7
s 110
+ 111 5
= 112 7
imp 113 9
all 114
imp 115 9
= 5 0
imp 116 117
+ 7 5
= 119 110
imp 120 9
all 121
imp 122 9
v n6
+ 124 7
* 2 124
= 125 126
v n11
* 2 128
= 32 129
imp 130 9
all 131
imp 132 9
* 31 14
s 134
+ 135 5
= 136 61
imp 137 9
all 138
imp 139 9
+ 66 134
= 46 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 140 146
imp 147 9
imp 55 148
imp 133 149
all 150
all 151
+ 82 5
v n9
* 2 154
s 155
* 156 14
s 157
= 153 158
imp 159 9
all 160
imp 161 9
* 5 158
+ 163 81
= 21 164
imp 165 9
all 166
imp 167 9
imp 168 9
imp 162 169
imp 170 9
imp 171 9
imp 152 172
imp 173 9
imp 174 9
imp 30 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 180 9
all 181
imp 182 9
= 32 128
imp 184 9
all 185
imp 186 9
imp 187 149
all 188
all 189
s 154
* 191 14
s 192
= 80 193
imp 194 9
all 195
imp 196 9
* 5 193
+ 198 46
= 21 199
imp 200 9
all 201
imp 202 9
imp 203 9
imp 197 204
imp 205 9
imp 206 9
imp 190 207
imp 208 9
imp 209 9
imp 30 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
v n8
= 32 219
imp 220 9
all 221
imp 222 9
imp 223 149
all 224
all 225
s 7
+ 227 5
s 124
* 229 14
s 230
= 228 231
imp 232 9
all 233
imp 234 9
* 5 231
+ 236 7
= 21 237
imp 238 9
all 239
imp 240 9
imp 241 9
imp 235 242
imp 243 9
imp 244 9
imp 226 245
imp 246 9
imp 247 9
imp 30 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 253 9
all 254
imp 255 9
* 14 5
* 257 46
= 258 21
imp 259 9
imp 256 260
imp 261 9
imp 262 9
imp 218 263
imp 264 9
imp 265 9
imp 183 266
imp 267 9
imp 268 9
imp 127 269
imp 270 9
imp 271 9
all 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 277 9
all 278
imp 279 9
imp 280 9
all 281
imp 282 9
imp 123 283
imp 284 9
imp 118 285
imp 286 9
* 7 14
= 32 288
imp 289 9
all 290
imp 291 9
imp 287 292
imp 109 293
imp 12 294
all 295
all 296
all 297
+ 1 5
= 299 7
imp 300 9
all 301
imp 302 9
+ 21 5
* 110 14
= 304 305
imp 306 9
all 307
imp 308 9
imp 287 309
imp 109 310
imp 303 311
all 312
all 313
all 314
imp 315 9
imp 298 316
imp 317 9"
noncomputable def certificate : CentralLowerKernel.Proof :=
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
v n6
* 5 377
s 378
+ 379 1
s 168
* 381 112
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 378
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 307 396
imp 376 397
all 398
all 399
+ 261 1
= 401 359
imp 402 89
all 403
imp 404 89
+ 364 112
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 89
imp 400 414
imp 415 89
imp 416 89
imp 372 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 1 51
imp 425 426
all 427
all 428
+ 51 1
= 430 6
imp 431 89
all 432
imp 433 89
all 434
= 279 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 278 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
imp 316 307
all 448
all 449
all 450
all 451
imp 307 89
all 453
imp 454 89
all 455
all 456
all 457
s 377
= 169 459
imp 460 89
all 461
imp 462 89
v n7
* 5 464
s 465
+ 466 1
= 467 383
imp 468 89
all 469
imp 470 89
+ 388 465
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 471 477
imp 478 89
imp 307 479
imp 463 480
all 481
all 482
s 238
* 484 5
s 485
= 401 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 372 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 169 464
imp 512 89
all 513
imp 514 89
v n8
* 5 516
s 517
+ 518 1
= 519 383
imp 520 89
all 521
imp 522 89
+ 388 517
= 127 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 523 529
imp 530 89
imp 307 531
imp 515 532
all 533
all 534
* 241 5
s 536
= 401 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 112
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 535 551
imp 552 89
imp 553 89
imp 372 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
* 1 112
= 5 563
imp 564 89
imp 562 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 511 570
all 571
all 572
all 573
= 239 537
imp 575 89
all 576
imp 577 89
+ 542 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 578 584
imp 585 89
imp 586 89
imp 535 587
imp 588 89
imp 589 89
imp 372 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 562 104
imp 598 599
all 600
all 601
all 602
all 603
= 430 17
imp 605 89
all 606
imp 607 89
= 430 5
imp 609 89
all 610
imp 611 89
= 430 69
imp 613 89
all 614
imp 615 89
imp 612 616
imp 608 617
all 618
all 619
* 112 1
= 621 17
imp 622 89
all 623
imp 624 89
= 621 69
imp 626 89
all 627
imp 628 89
imp 625 629
all 630
all 631
all 632
imp 173 108
all 634
all 635
= 25 69
imp 637 89
all 638
imp 639 89
imp 612 640
all 641
all 642
= 8 112
imp 644 89
all 645
imp 646 89
= 59 17
imp 648 89
all 649
imp 650 89
imp 647 651
imp 612 652
all 653
imp 121 89
imp 654 655
imp 656 89
imp 657 89
imp 612 658
imp 659 89
imp 660 89
all 661
imp 662 89
all 663
all 664
imp 612 197
all 666
* 5 5
* 5 668
s 669
= 58 670
imp 671 89
all 672
imp 673 89
imp 612 674
all 675
* 112 17
* 677 59
* 148 70
= 678 679
all 680
all 681
all 682
all 683
= 430 127
imp 685 89
all 686
imp 687 89
= 8 127
imp 689 89
all 690
imp 691 89
= 59 240
imp 693 89
all 694
imp 695 89
imp 692 696
imp 612 697
all 698
= 25 112
imp 700 89
all 701
imp 702 89
* 168 240
s 704
* 705 5
* 261 240
s 707
* 708 1
s 709
= 706 710
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 234 717
imp 703 718
imp 699 719
imp 688 720
all 721
all 722
all 723
all 724
s 70
* 5 726
+ 727 1
* 17 728
s 729
s 69
* 731 726
= 730 732
all 733
all 734
all 735
= 59 112
imp 737 89
all 738
imp 739 89
imp 204 740
imp 612 741
all 742
= 7 112
imp 744 89
all 745
imp 746 89
* 6 127
s 748
* 749 1
* 323 17
s 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 747 756
all 757
imp 758 89
all 759
imp 760 89
imp 743 761
imp 608 762
all 763
all 764
s 266
+ 677 5
* 766 767
+ 17 768
* 1 767
+ 770 17
* 771 261
+ 772 5
= 769 773
all 774
all 775
all 776
all 777
* 323 1
= 779 5
imp 780 89
all 781
imp 782 89
+ 240 5
= 784 329
imp 785 89
all 786
imp 787 89
imp 788 89
imp 327 789
imp 790 89
imp 783 791
imp 336 792
all 793
all 794
all 795
all 796
all 797
= 430 112
imp 799 89
all 800
imp 801 89
= 59 127
imp 803 89
all 804
imp 805 89
imp 647 806
imp 612 807
all 808
= 5 329
imp 810 89
all 811
imp 812 89
imp 813 89
imp 327 814
imp 815 89
= 169 240
imp 817 89
all 818
imp 819 89
* 168 377
s 821
= 7 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 5
= 464 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
= 112 828
imp 836 89
all 837
imp 838 89
imp 839 89
imp 826 840
imp 841 89
imp 835 842
imp 820 843
all 844
all 845
imp 846 89
imp 816 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 647 852
imp 809 853
imp 802 854
all 855
all 856
all 857
all 858
imp 307 692
all 860
all 861
all 862
all 863
= 128 5
imp 865 89
all 866
imp 867 89
* 168 127
s 869
= 7 870
imp 871 89
all 872
imp 873 89
* 1 870
+ 875 5
= 112 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
imp 835 883
imp 820 884
all 885
all 886
imp 887 89
all 888
imp 889 89
imp 868 890
imp 654 891
imp 612 892
all 893
all 894
all 895
all 896
s 246
= 401 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 112
= 17 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
= 169 377
imp 912 89
all 913
imp 914 89
* 168 464
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 516 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 307
imp 915 931
all 932
all 933
imp 934 89
imp 911 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
all 943
all 944
all 945
all 946
* 168 516
s 948
= 7 949
imp 950 89
all 951
imp 952 89
v n9
* 1 949
+ 955 5
= 954 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 953 961
imp 962 89
imp 963 835
imp 820 964
all 965
all 966
= 169 112
imp 968 89
all 969
imp 970 89
= 240 876
imp 972 89
all 973
imp 974 89
imp 975 89
imp 874 976
imp 977 89
imp 978 835
imp 971 979
imp 967 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
imp 915 480
all 989
all 990
imp 911 89
imp 991 992
imp 993 89
imp 994 89
imp 372 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
* 112 240
s 1004
+ 1005 1
= 1006 486
imp 1007 89
all 1008
imp 1009 89
+ 491 1004
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 483 1019
imp 1020 89
imp 1021 89
imp 372 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1003 1030
all 1031
all 1032
all 1033
* 5 240
s 1035
+ 1036 1
= 1037 383
imp 1038 89
all 1039
imp 1040 89
+ 388 1035
= 127 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 307 1049
imp 376 1050
all 1051
all 1052
imp 372 89
imp 1053 1054
imp 1055 89
imp 1056 89
imp 372 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
all 1065
= 169 51
imp 1067 89
all 1068
imp 1069 89
imp 1070 1050
all 1071
all 1072
* 356 5
s 1074
= 401 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 112
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
imp 1073 1089
imp 1090 89
imp 1091 89
imp 372 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
all 1100
= 0 0
imp 186 1102
+ 127 112
= 1104 240
v n10
= 169 1106
imp 1107 89
all 1108
imp 1109 89
* 168 5
s 1111
+ 1112 1
= 1113 383
imp 1114 89
all 1115
imp 1116 89
+ 388 1111
= 127 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 307 1125
imp 1110 1126
all 1127
all 1128
+ 241 1
s 516
* 1131 5
s 1132
= 1130 1133
imp 1134 89
all 1135
imp 1136 89
* 1 1133
+ 1138 240
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1137 1144
imp 1145 89
imp 1146 89
imp 1129 1147
imp 1148 89
imp 1149 89
imp 372 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 169 954
imp 1159 89
all 1160
imp 1161 89
imp 1162 1126
all 1163
all 1164
s 464
* 1166 5
s 1167
= 239 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 127
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1165 1182
imp 1183 89
imp 1184 89
imp 372 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
= 169 516
imp 1194 89
all 1195
imp 1196 89
imp 1197 1126
all 1198
all 1199
* 459 5
s 1201
= 401 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 112
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 372 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 59 0
= 1228 17
imp 1229 89
imp 1227 1230
imp 1231 89
imp 1232 89
imp 1193 1233
imp 1234 89
imp 1235 89
imp 1158 1236
imp 1237 89
imp 1238 89
imp 1105 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 204 1253
imp 1254 89
imp 1103 1255
imp 1256 89
imp 186 1257
all 1258
all 1259
imp 376 1126
all 1261
all 1262
imp 1263 1054
imp 1264 89
imp 1265 89
imp 372 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 915 1126
all 1275
all 1276
imp 1277 992
imp 1278 89
imp 1279 89
imp 372 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 463 1126
all 1289
all 1290
* 238 112
s 1292
+ 1293 1
= 1294 486
imp 1295 89
all 1296
imp 1297 89
+ 491 1292
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 1306 89
imp 1291 1307
imp 1308 89
imp 1309 89
imp 372 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1288 1318
all 1319
all 1320
imp 1288 89
all 1322
imp 1323 89
all 1324
+ 240 112
= 1326 377
v n11
= 169 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 1126
all 1333
all 1334
s 954
* 1336 5
s 1337
= 1130 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 240
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1335 1352
imp 1353 89
imp 1354 89
imp 372 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 239 1133
imp 1364 89
all 1365
imp 1366 89
+ 1138 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 1375 89
imp 1129 1376
imp 1377 89
imp 1378 89
imp 372 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
* 59 127
= 1388 17
+ 1166 1
= 1390 377
imp 1391 89
all 1392
imp 1393 89
= 127 0
imp 1394 1395
+ 377 1
= 1397 464
imp 1398 89
all 1399
imp 1400 89
+ 954 112
= 1402 1106
v n15
= 169 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 1126
all 1409
all 1410
v n13
s 1412
* 1413 5
s 1414
= 1130 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 240
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 1428 89
imp 1411 1429
imp 1430 89
imp 1431 89
imp 372 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
v n14
= 169 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 1126
all 1446
all 1447
v n12
s 1449
* 1450 5
s 1451
= 239 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 127
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1448 1466
imp 1467 89
imp 1468 89
imp 372 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
* 59 516
= 1478 17
imp 1479 89
imp 1227 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
imp 1485 89
imp 1440 1486
imp 1487 89
imp 1488 89
imp 1403 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1401 1503
imp 1504 89
imp 1396 1505
imp 1506 89
imp 1389 1507
imp 1227 1508
imp 1387 1509
imp 1363 1510
imp 1327 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
= 7 0
imp 1520 89
all 1521
imp 1522 89
= 51 0
imp 1523 1524
+ 0 112
= 1526 127
= 1130 1168
imp 1528 89
all 1529
imp 1530 89
+ 1173 240
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1165 1540
imp 1541 89
imp 1542 89
imp 372 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 239 359
imp 1552 89
all 1553
imp 1554 89
+ 364 127
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1263 1564
imp 1565 89
imp 1566 89
imp 372 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
* 59 51
= 1576 17
imp 1577 89
imp 1227 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 1551 1584
imp 1585 89
imp 1586 89
imp 1527 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 97 1601
imp 1602 89
imp 1525 1603
imp 1604 89
all 1605
imp 186 89
imp 1607 204
all 1608
all 1609
imp 1263 414
imp 1611 89
imp 1612 89
imp 372 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 426
all 1622
imp 1291 500
imp 1624 89
imp 1625 89
imp 372 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 515 1126
all 1635
all 1636
imp 1637 551
imp 1638 89
imp 1639 89
imp 372 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 168 1
= 5 1649
imp 1650 89
imp 1648 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1634 1656
all 1657
all 1658
imp 1637 587
imp 1660 89
imp 1661 89
imp 372 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1648 104
imp 1670 1671
all 1672
all 1673
all 1674
imp 1227 1389
imp 1387 1676
imp 1363 1677
imp 1327 1678
imp 1507 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
+ 261 17
= 1688 127
= 1130 127
imp 1690 89
all 1691
imp 1692 89
= 5 0
imp 1693 1694
= 128 240
imp 1696 89
all 1697
imp 1698 89
+ 464 112
= 1700 516
= 169 1412
imp 1702 89
all 1703
imp 1704 89
imp 1705 1126
all 1706
all 1707
s 1328
* 1709 5
s 1710
= 1130 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 240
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
imp 372 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 169 1449
imp 1737 89
all 1738
imp 1739 89
imp 1740 1126
all 1741
all 1742
s 1106
* 1744 5
s 1745
= 239 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 127
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1762 89
imp 372 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 59 240
= 1772 17
imp 1773 89
imp 1227 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1736 1780
imp 1781 89
imp 1782 89
imp 1701 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1699 1797
imp 1798 89
imp 1695 1799
imp 1800 89
= 1130 238
imp 1802 89
all 1803
imp 1804 89
imp 1805 191
= 239 240
imp 1807 89
all 1808
imp 1809 89
+ 1166 112
= 1811 516
= 169 1450
imp 1813 89
all 1814
imp 1815 89
imp 1816 1126
all 1817
all 1818
s 1744
* 1820 5
s 1821
= 239 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 127
= 17 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 89
imp 1819 1836
imp 1837 89
imp 1838 89
imp 372 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1389 89
imp 1227 1848
imp 1849 89
imp 1850 89
imp 1847 1851
imp 1852 89
imp 1853 89
imp 1736 1854
imp 1855 89
imp 1856 89
imp 1812 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1810 1871
imp 1872 89
imp 1806 1873
imp 1874 89
s 241
+ 1876 1
= 1877 238
imp 1878 89
all 1879
imp 1880 89
imp 1881 216
= 1811 1131
= 169 1413
imp 1884 89
all 1885
imp 1886 89
imp 1887 1126
all 1888
all 1889
s 1709
* 1891 5
s 1892
= 1130 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 240
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
imp 372 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
+ 240 127
* 59 1919
= 1920 17
imp 1921 89
imp 1227 1922
imp 1923 89
imp 1924 89
imp 1847 1925
imp 1926 89
imp 1927 89
imp 1918 1928
imp 1929 89
imp 1930 89
imp 1883 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 245 1945
imp 1946 89
imp 1882 1947
imp 1948 89
imp 1875 1949
imp 1801 1950
imp 1689 1951
all 1952
all 1953
all 1954
all 1955
all 1956
imp 1288 612
all 1958
all 1959
= 401 17
imp 1961 89
all 1962
imp 1963 89
imp 1964 191
imp 1387 1851
imp 1966 89
imp 1967 89
imp 1363 1968
imp 1969 89
imp 1970 89
imp 1327 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 703 1985
imp 1986 89
imp 1965 1987
imp 1988 89
imp 1989 191
imp 1964 1990
all 1991
all 1992
all 1993
= 239 112
imp 1995 89
all 1996
imp 1997 89
imp 1998 1694
= 113 127
imp 2000 89
all 2001
imp 2002 89
+ 377 112
= 2004 464
= 1130 1746
imp 2006 89
all 2007
imp 2008 89
+ 1751 240
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 2017 89
imp 1743 2018
imp 2019 89
imp 2020 89
imp 372 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 239 1338
imp 2030 89
all 2031
imp 2032 89
+ 1343 127
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2040 89
imp 2041 89
imp 1335 2042
imp 2043 89
imp 2044 89
imp 372 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 1777
imp 2054 89
imp 2055 89
imp 2029 2056
imp 2057 89
imp 2058 89
imp 2005 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2003 2073
imp 2074 89
imp 1999 2075
imp 2076 89
imp 1998 191
imp 2053 1851
imp 2079 89
imp 2080 89
imp 2029 2081
imp 2082 89
imp 2083 89
imp 2005 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2003 2098
imp 2099 89
imp 2078 2100
imp 2101 89
imp 2102 104
imp 2077 2103
all 2104
all 2105
all 2106
all 2107
imp 180 1524
= 1104 127
imp 1193 1581
imp 2111 89
imp 2112 89
imp 1551 2113
imp 2114 89
imp 2115 89
imp 2110 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 92 2130
imp 2131 89
imp 2109 2132
imp 2133 89
all 2134
= 239 261
imp 2136 89
all 2137
imp 2138 89
imp 2139 191
= 401 127
imp 2141 89
all 2142
imp 2143 89
+ 459 112
= 2145 464
= 169 1709
imp 2147 89
all 2148
imp 2149 89
imp 2150 1126
all 2151
all 2152
s 1336
* 2154 5
s 2155
= 239 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 127
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
imp 2169 89
imp 2153 2170
imp 2171 89
imp 2172 89
imp 372 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 1851
imp 2182 89
imp 2183 89
imp 2029 2184
imp 2185 89
imp 2186 89
imp 2146 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2144 2201
imp 2202 89
imp 2140 2203
imp 2204 89
+ 484 1
= 2206 261
imp 2207 89
all 2208
imp 2209 89
imp 2210 216
= 401 238
imp 2212 89
all 2213
imp 2214 89
= 2145 1166
= 1130 1822
imp 2217 89
all 2218
imp 2219 89
+ 1827 240
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 1819 2229
imp 2230 89
imp 2231 89
imp 372 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2181 1925
imp 2241 89
imp 2242 89
imp 2240 2243
imp 2244 89
imp 2245 89
imp 2216 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2215 2260
imp 2261 89
imp 2211 2262
imp 2263 89
imp 2205 2264
imp 2077 2265
all 2266
all 2267
all 2268
all 2269
imp 1989 89
all 2271
imp 2272 89
all 2273
all 2274
= 17 0
imp 1881 2276
* 59 377
= 2278 17
imp 2279 89
imp 1227 2280
imp 2281 89
imp 2282 89
imp 1847 2283
imp 2284 89
imp 2285 89
imp 1918 2286
imp 2287 89
imp 2288 89
imp 1883 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 245 2303
imp 2304 89
imp 2277 2305
imp 2306 89
= 17 8
imp 1875 2308
imp 1801 2309
imp 2307 2310
all 2311
all 2312
all 2313
all 2314
all 2315
= 18 112
= 239 17
imp 2318 89
all 2319
imp 2320 89
imp 2321 191
= 25 127
imp 2323 89
all 2324
imp 2325 89
= 1326 464
imp 2029 1968
imp 2328 89
imp 2329 89
imp 2327 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2326 2344
imp 2345 89
imp 2322 2346
imp 2347 89
imp 2102 2348
imp 2317 2349
all 2350
all 2351
all 2352
all 2353
* 356 112
s 2355
s 2356
+ 2357 1
= 2358 261
imp 2359 89
all 2360
imp 2361 89
imp 2362 1694
= 401 2356
imp 2364 89
all 2365
imp 2366 89
* 356 377
s 2368
= 2145 2369
* 356 1328
s 2371
= 169 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 1126
all 2377
all 2378
* 356 954
s 2380
s 2381
* 2382 5
s 2383
= 1130 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 240
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2379 2398
imp 2399 89
imp 2400 89
imp 372 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2181 1777
imp 2410 89
imp 2411 89
imp 2409 2412
imp 2413 89
imp 2414 89
imp 2370 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2367 2429
imp 2430 89
imp 2363 2431
imp 2432 89
+ 112 51
* 356 2434
s 2435
+ 2436 1
= 2437 2434
imp 2438 89
all 2439
imp 2440 89
imp 2441 191
+ 2434 1
= 2443 2435
imp 2444 89
all 2445
imp 2446 89
+ 377 51
+ 2448 112
* 356 2448
= 2449 2450
+ 1328 51
* 356 2452
= 169 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 1126
all 2458
all 2459
+ 954 51
* 356 2461
s 2462
* 2463 5
s 2464
= 1130 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 240
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
imp 2478 89
imp 2460 2479
imp 2480 89
imp 2481 89
imp 372 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
= 169 2452
imp 2491 89
all 2492
imp 2493 89
imp 2494 1126
all 2495
all 2496
s 2461
* 2498 5
s 2499
= 239 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 127
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2497 2514
imp 2515 89
imp 2516 89
imp 372 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 1851
imp 2526 89
imp 2527 89
imp 2490 2528
imp 2529 89
imp 2530 89
imp 2451 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2447 2545
imp 2546 89
imp 2442 2547
imp 2548 89
= 1 1074
imp 2549 2550
imp 2433 2551
all 2552
all 2553
all 2554
imp 2210 191
imp 2240 2184
imp 2557 89
imp 2558 89
imp 2216 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2215 2573
imp 2574 89
imp 2556 2575
imp 2576 89
* 261 5
* 1 168
= 2578 2579
imp 2577 2580
imp 2077 2581
all 2582
all 2583
all 2584
all 2585
imp 2441 1694
imp 2525 1777
imp 2588 89
imp 2589 89
imp 2490 2590
imp 2591 89
imp 2592 89
imp 2451 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2447 2607
imp 2608 89
imp 2587 2609
imp 2610 89
+ 2356 1
= 2612 112
imp 2613 89
all 2614
imp 2615 89
imp 2616 191
= 113 2355
imp 2618 89
all 2619
imp 2620 89
= 2004 2368
= 169 2371
imp 2623 89
all 2624
imp 2625 89
imp 2626 1126
all 2627
all 2628
* 2381 5
s 2630
= 1130 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 240
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2629 2645
imp 2646 89
imp 2647 89
imp 372 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 2081
imp 2657 89
imp 2658 89
imp 2622 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2621 2673
imp 2674 89
imp 2617 2675
imp 2676 89
+ 17 51
* 2678 5
* 356 17
+ 2680 51
* 356 2681
* 2682 1
= 2679 2683
imp 2677 2684
imp 2611 2685
all 2686
all 2687
all 2688
* 356 0
s 2690
+ 2691 1
= 2692 0
imp 2693 89
all 2694
imp 2695 89
imp 2696 191
= 2 2690
imp 2698 89
all 2699
imp 2700 89
= 1526 2690
= 169 2690
imp 2703 89
all 2704
imp 2705 89
imp 2706 1126
all 2707
all 2708
* 2691 5
s 2710
= 1130 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 240
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
imp 2709 2725
imp 2726 89
imp 2727 89
imp 372 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 1575 1851
imp 2737 89
imp 2738 89
imp 2736 2739
imp 2740 89
imp 2741 89
imp 2702 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2701 2756
imp 2757 89
imp 2697 2758
imp 2759 89
imp 2760 426
all 2761
* 356 51
s 2763
+ 2764 1
= 2765 51
imp 2766 89
all 2767
imp 2768 89
imp 2769 191
= 430 2763
imp 2771 89
all 2772
imp 2773 89
+ 51 112
= 2775 2763
= 169 2763
imp 2777 89
all 2778
imp 2779 89
imp 2780 1126
all 2781
all 2782
* 2764 5
s 2784
= 1130 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 240
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2783 2799
imp 2800 89
imp 2801 89
imp 372 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 1070 1126
all 2811
all 2812
= 239 1075
imp 2814 89
all 2815
imp 2816 89
+ 1080 127
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2813 2826
imp 2827 89
imp 2828 89
imp 372 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 1851
imp 2838 89
imp 2839 89
imp 2810 2840
imp 2841 89
imp 2842 89
imp 2776 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2774 2857
imp 2858 89
imp 2770 2859
imp 2860 89
= 1 356
imp 2861 2862
all 2863
* 356 356
s 2865
+ 2866 1
= 2867 356
imp 2868 89
all 2869
imp 2870 89
imp 2871 191
= 357 2865
imp 2873 89
all 2874
imp 2875 89
+ 356 112
= 2877 2865
= 169 2865
imp 2879 89
all 2880
imp 2881 89
imp 2882 1126
all 2883
all 2884
* 2866 5
s 2886
= 1130 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 240
= 17 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2900 89
imp 2885 2901
imp 2902 89
imp 2903 89
imp 372 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
= 169 356
imp 2913 89
all 2914
imp 2915 89
imp 2916 1126
all 2917
all 2918
s 356
* 2920 5
s 2921
= 239 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 127
= 17 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 89
imp 2919 2936
imp 2937 89
imp 2938 89
imp 372 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 1851
imp 2948 89
imp 2949 89
imp 2912 2950
imp 2951 89
imp 2952 89
imp 2878 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2876 2967
imp 2968 89
imp 2872 2969
imp 2970 89
s 2920
s 2972
s 2973
= 1 2974
imp 2971 2975
all 2976
* 356 2920
s 2978
+ 2979 1
= 2980 2920
imp 2981 89
all 2982
imp 2983 89
imp 2984 191
+ 2920 1
= 2986 2978
imp 2987 89
all 2988
imp 2989 89
+ 2920 112
= 2991 2978
= 169 2978
imp 2993 89
all 2994
imp 2995 89
imp 2996 1126
all 2997
all 2998
* 2979 5
s 3000
= 1130 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 240
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
imp 3014 89
imp 2999 3015
imp 3016 89
imp 3017 89
imp 372 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
= 169 2920
imp 3027 89
all 3028
imp 3029 89
imp 3030 1126
all 3031
all 3032
* 2972 5
s 3034
= 239 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 127
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
imp 3048 89
imp 3033 3049
imp 3050 89
imp 3051 89
imp 372 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 1851
imp 3061 89
imp 3062 89
imp 3026 3063
imp 3064 89
imp 3065 89
imp 2992 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 2990 3080
imp 3081 89
imp 2985 3082
imp 3083 89
s 2974
s 3085
s 3086
s 3087
s 3088
s 3089
s 3090
s 3091
s 3092
s 3093
s 3094
s 3095
s 3096
s 3097
= 1 3098
imp 3084 3099
all 3100
* 356 2972
s 3102
+ 3103 1
= 3104 2972
imp 3105 89
all 3106
imp 3107 89
imp 3108 191
+ 2972 1
= 3110 3102
imp 3111 89
all 3112
imp 3113 89
+ 2972 112
= 3115 3102
= 169 3102
imp 3117 89
all 3118
imp 3119 89
imp 3120 1126
all 3121
all 3122
* 3103 5
s 3124
= 1130 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 240
= 17 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
imp 3138 89
imp 3123 3139
imp 3140 89
imp 3141 89
imp 372 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
= 169 2972
imp 3151 89
all 3152
imp 3153 89
imp 3154 1126
all 3155
all 3156
* 2973 5
s 3158
= 239 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 127
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3157 3173
imp 3174 89
imp 3175 89
imp 372 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 1851
imp 3185 89
imp 3186 89
imp 3150 3187
imp 3188 89
imp 3189 89
imp 3116 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3114 3204
imp 3205 89
imp 3109 3206
imp 3207 89
* 3092 2973
= 1 3209
imp 3208 3210
all 3211
s 146
+ 3213 1
= 3214 148
imp 3215 89
all 3216
imp 3217 89
imp 108 3218
imp 608 3219
imp 1998 3220
all 3221
all 3222
all 3223
all 3224
s 133
+ 3226 1
= 3227 135
imp 3228 89
all 3229
imp 3230 89
imp 108 3231
imp 1998 3232
all 3233
all 3234
all 3235
all 3236
* 5 2972
s 3238
+ 3239 1
= 3240 383
imp 3241 89
all 3242
imp 3243 89
+ 388 3238
= 127 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 307 3252
imp 3154 3253
all 3254
all 3255
imp 3256 3173
imp 3257 89
imp 3258 89
imp 372 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
= 169 3034
imp 3268 89
all 3269
imp 3270 89
imp 3208 3271
imp 3267 3272
all 3273
all 3274
imp 1003 89
all 3276
imp 3277 89
all 3278
all 3279
imp 1162 3253
all 3281
all 3282
+ 459 1
= 3284 1168
imp 3285 89
all 3286
imp 3287 89
+ 1173 377
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 3296 89
imp 3283 3297
imp 3298 89
imp 3299 89
imp 372 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
* 356 240
s 3309
+ 3310 1
= 3311 240
imp 3312 89
all 3313
imp 3314 89
imp 3315 2276
+ 240 1
= 3317 3309
imp 3318 89
all 3319
imp 3320 89
+ 516 112
* 356 516
= 3322 3323
* 356 1412
= 169 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 1126
all 3330
all 3331
* 2372 5
s 3333
= 1130 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 240
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 89
imp 3332 3348
imp 3349 89
imp 3350 89
imp 372 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
= 239 1711
imp 3360 89
all 3361
imp 3362 89
+ 1716 127
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 3371 89
imp 1708 3372
imp 3373 89
imp 3374 89
imp 372 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 2283
imp 3384 89
imp 3385 89
imp 3359 3386
imp 3387 89
imp 3388 89
imp 3324 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3321 3403
imp 3404 89
imp 3316 3405
imp 3406 89
= 169 1336
imp 3408 89
all 3409
imp 3410 89
imp 3411 3253
all 3412
all 3413
s 1166
* 3415 5
s 3416
= 239 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 127
= 17 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
imp 3430 89
imp 3414 3431
imp 3432 89
imp 3433 89
imp 372 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
* 356 241
s 3443
+ 3444 1
= 3445 241
imp 3446 89
all 3447
imp 3448 89
imp 3449 191
= 1130 3443
imp 3451 89
all 3452
imp 3453 89
+ 1131 112
* 356 1131
= 3455 3456
* 356 1413
= 169 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 1126
all 3463
all 3464
* 356 1709
s 3466
* 3467 5
s 3468
= 1130 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 240
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 3465 3483
imp 3484 89
imp 3485 89
imp 372 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 239 1893
imp 3495 89
all 3496
imp 3497 89
+ 1898 127
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 3506 89
imp 1890 3507
imp 3508 89
imp 3509 89
imp 372 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 1851
imp 3519 89
imp 3520 89
imp 3494 3521
imp 3522 89
imp 3523 89
imp 3457 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3454 3538
imp 3539 89
imp 3450 3540
imp 3541 89
* 240 112
= 239 3543
imp 3544 89
all 3545
imp 3546 89
= 169 536
imp 3548 89
all 3549
imp 3550 89
imp 3547 3551
imp 3542 3552
imp 3442 3553
imp 3407 3554
imp 3308 3555
all 3556
all 3557
all 3558
all 3559
all 3560
+ 2972 464
= 169 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 3253
all 3567
all 3568
+ 2972 240
s 3570
* 3571 5
s 3572
= 239 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 127
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3569 3587
imp 3588 89
imp 3589 89
imp 372 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
* 356 3115
s 3599
+ 3600 1
= 3601 3115
imp 3602 89
all 3603
imp 3604 89
imp 3605 191
+ 3115 1
= 3607 3599
imp 3608 89
all 3609
imp 3610 89
+ 2972 377
+ 3612 112
* 356 3612
= 3613 3614
+ 2972 1328
* 356 3616
= 169 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 1126
all 3622
all 3623
+ 2972 954
* 356 3625
s 3626
* 3627 5
s 3628
= 1130 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 240
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3642 89
imp 3624 3643
imp 3644 89
imp 3645 89
imp 372 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
= 169 3616
imp 3655 89
all 3656
imp 3657 89
imp 3658 1126
all 3659
all 3660
s 3625
* 3662 5
s 3663
= 239 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 127
= 17 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
imp 3677 89
imp 3661 3678
imp 3679 89
imp 3680 89
imp 372 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 1851
imp 3690 89
imp 3691 89
imp 3654 3692
imp 3693 89
imp 3694 89
imp 3615 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3611 3709
imp 3710 89
imp 3606 3711
imp 3712 89
* 3115 5
= 169 3714
imp 3715 89
all 3716
imp 3717 89
imp 3713 3718
imp 3598 3719
all 3720
all 3721
all 3722
= 3110 112
imp 3724 89
all 3725
imp 3726 89
imp 515 3253
all 3728
all 3729
imp 3730 587
imp 3731 89
imp 3732 89
imp 372 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 169 148
imp 3742 89
all 3743
imp 3744 89
imp 2677 3745
imp 3741 3746
imp 3727 3747
all 3748
all 3749
all 3750
imp 1070 3253
all 3752
all 3753
imp 3754 2826
imp 3755 89
imp 3756 89
imp 372 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
* 2763 5
= 25 3766
imp 3767 89
all 3768
imp 3769 89
imp 2861 3770
imp 3765 3771
all 3772
all 3773
* 3309 112
= 128 3775
imp 3776 89
all 3777
imp 3778 89
* 3443 5
= 25 3780
imp 3781 89
all 3782
imp 3783 89
imp 3779 3784
imp 3542 3785
imp 3442 3786
imp 3407 3787
imp 3308 3788
all 3789
all 3790
all 3791
all 3792
all 3793
+ 51 464
= 169 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 3253
all 3800
all 3801
+ 51 240
s 3803
* 3804 5
s 3805
= 239 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 127
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3802 3820
imp 3821 89
imp 3822 89
imp 372 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 356 2775
s 3832
+ 3833 1
= 3834 2775
imp 3835 89
all 3836
imp 3837 89
imp 3838 191
+ 2775 1
= 3840 3832
imp 3841 89
all 3842
imp 3843 89
+ 51 377
+ 3845 112
* 356 3845
= 3846 3847
+ 51 1328
* 356 3849
= 169 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 1126
all 3855
all 3856
+ 51 954
* 356 3858
s 3859
* 3860 5
s 3861
= 1130 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 240
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
imp 3875 89
imp 3857 3876
imp 3877 89
imp 3878 89
imp 372 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
= 169 3849
imp 3888 89
all 3889
imp 3890 89
imp 3891 1126
all 3892
all 3893
s 3858
* 3895 5
s 3896
= 239 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 127
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
imp 3894 3911
imp 3912 89
imp 3913 89
imp 372 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 1851
imp 3923 89
imp 3924 89
imp 3887 3925
imp 3926 89
imp 3927 89
imp 3848 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3844 3942
imp 3943 89
imp 3839 3944
imp 3945 89
* 3832 5
= 25 3947
imp 3948 89
all 3949
imp 3950 89
imp 3946 3951
imp 3831 3952
all 3953
all 3954
all 3955
* 2355 5
= 25 3957
imp 3958 89
all 3959
imp 3960 89
imp 2677 3961
imp 3741 3962
imp 802 3963
all 3964
all 3965
all 3966
hyp
mp 3751 3968 3968
mp 3967 3969 3968
intro 3970
intro 3971
* 356 127
* 3973 17
= 113 3974
imp 3975 89
all 3976
imp 3977 89
* 1074 112
= 128 3979
imp 3980 89
all 3981
imp 3982 89
+ 51 5
* 356 3984
s 3985
+ 3986 1
= 3987 3984
imp 3988 89
all 3989
imp 3990 89
imp 3991 1694
+ 3984 1
= 3993 3985
imp 3994 89
all 3995
imp 3996 89
+ 51 127
+ 3998 112
* 356 3998
= 3999 4000
= 169 3859
imp 4002 89
all 4003
imp 4004 89
imp 4005 1126
all 4006
all 4007
* 356 3795
s 4009
* 4010 5
s 4011
= 1130 4012
imp 4013 89
all 4014
imp 4015 89
* 1 4012
+ 4017 240
= 17 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4016 4023
imp 4024 89
imp 4025 89
imp 4008 4026
imp 4027 89
imp 4028 89
imp 372 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
= 169 3858
imp 4038 89
all 4039
imp 4040 89
imp 4041 1126
all 4042
all 4043
s 3795
* 4045 5
s 4046
= 239 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 127
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 4060 89
imp 4044 4061
imp 4062 89
imp 4063 89
imp 372 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 1777
imp 4073 89
imp 4074 89
imp 4037 4075
imp 4076 89
imp 4077 89
imp 4001 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 3997 4092
imp 4093 89
imp 3992 4094
imp 4095 89
= 169 3803
imp 4097 89
all 4098
imp 4099 89
imp 4100 3253
all 4101
all 4102
s 2775
* 4104 5
s 4105
= 1130 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 240
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4103 4120
imp 4121 89
imp 4122 89
imp 372 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
= 169 3845
imp 4132 89
all 4133
imp 4134 89
imp 4135 3253
all 4136
all 4137
s 3998
* 4139 5
s 4140
= 3284 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 377
= 17 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
imp 4154 89
imp 4138 4155
imp 4156 89
imp 4157 89
imp 372 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
+ 51 17
* 356 4167
s 4168
+ 4169 1
= 4170 4167
imp 4171 89
all 4172
imp 4173 89
imp 4174 191
+ 4167 1
= 4176 4168
imp 4177 89
all 4178
imp 4179 89
+ 3803 112
* 356 3803
= 4181 4182
+ 51 1106
* 356 4184
= 169 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 1126
all 4190
all 4191
+ 51 516
* 356 4193
s 4194
* 4195 5
s 4196
= 1130 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 240
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
imp 4210 89
imp 4192 4211
imp 4212 89
imp 4213 89
imp 372 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 169 4184
imp 4223 89
all 4224
imp 4225 89
imp 4226 1126
all 4227
all 4228
s 4193
* 4230 5
s 4231
= 239 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 127
= 17 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 89
imp 4229 4246
imp 4247 89
imp 4248 89
imp 372 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 1851
imp 4258 89
imp 4259 89
imp 4222 4260
imp 4261 89
imp 4262 89
imp 4183 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4180 4277
imp 4278 89
imp 4175 4279
imp 4280 89
* 4168 5
= 128 4282
imp 4283 89
all 4284
imp 4285 89
imp 4281 4286
imp 4166 4287
spec 3955 1 3968
spec 3954 17 4289
spec 4288 5 4290
imp 820 3253
all 4292
all 4293
s 2578
= 3284 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 377
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4294 4309
imp 4310 89
imp 4311 89
imp 372 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
= 1 3984
refl 430
law 4322
subst 4321 430 112 3968 4323
subst 4320 112 430 4324 3968
mp 4131 4291 4325
+ 1075 1
= 4327 5
imp 4328 89
all 4329
imp 4330 89
imp 4331 2276
= 8 1074
imp 4333 89
all 4334
imp 4335 89
= 1104 3973
= 169 2380
imp 4338 89
all 4339
imp 4340 89
imp 4341 1126
all 4342
all 4343
* 356 464
s 4345
* 4346 5
s 4347
= 1130 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 240
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
imp 4361 89
imp 4344 4362
imp 4363 89
imp 4364 89
imp 372 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 1193 2283
imp 4374 89
imp 4375 89
imp 4373 4376
imp 4377 89
imp 4378 89
imp 4337 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4336 4393
imp 4394 89
imp 4332 4395
imp 4396 89
subst 4397 112 430 4324 3968
mp 4096 4326 4398
subst 3983 430 112 3968 4399
mp 3978 3968 4400
intro 4401
gen 4402
mp 801 3968 4403
intro 4404
dne 4405
intro 4406
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
mp 3967 3972 4412
intro 4413
+ 51 1166
= 169 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 3253
all 4420
all 4421
+ 51 241
s 4423
* 4424 5
s 4425
= 239 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 127
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
imp 4439 89
imp 4422 4440
imp 4441 89
imp 4442 89
imp 372 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
+ 51 261
* 356 4452
s 4453
+ 4454 1
= 4455 4452
imp 4456 89
all 4457
imp 4458 89
imp 4459 191
+ 4452 1
= 4461 4453
imp 4462 89
all 4463
imp 4464 89
+ 51 459
+ 4466 112
* 356 4466
= 4467 4468
+ 51 1709
* 356 4470
= 169 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 1126
all 4476
all 4477
+ 51 1336
* 356 4479
s 4480
* 4481 5
s 4482
= 1130 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 240
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4478 4497
imp 4498 89
imp 4499 89
imp 372 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 169 4470
imp 4509 89
all 4510
imp 4511 89
imp 4512 1126
all 4513
all 4514
s 4479
* 4516 5
s 4517
= 239 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 127
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4515 4532
imp 4533 89
imp 4534 89
imp 372 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 1851
imp 4544 89
imp 4545 89
imp 4508 4546
imp 4547 89
imp 4548 89
imp 4469 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4465 4563
imp 4564 89
imp 4460 4565
imp 4566 89
* 4453 5
= 25 4568
imp 4569 89
all 4570
imp 4571 89
imp 4567 4572
imp 4451 4573
all 4574
all 4575
imp 3955 4576
all 4577
+ 51 0
= 169 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 3253
all 4584
all 4585
s 4579
* 4587 5
s 4588
= 239 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 127
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4586 4603
imp 4604 89
imp 4605 89
imp 372 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
* 356 4579
s 4615
+ 4616 1
= 4617 4579
imp 4618 89
all 4619
imp 4620 89
imp 4621 191
+ 4579 1
= 4623 4615
imp 4624 89
all 4625
imp 4626 89
+ 4579 112
= 4628 4615
= 169 4615
imp 4630 89
all 4631
imp 4632 89
imp 4633 1126
all 4634
all 4635
* 4616 5
s 4637
= 1130 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 240
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4636 4652
imp 4653 89
imp 4654 89
imp 372 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4583 1126
all 4664
all 4665
imp 4666 4603
imp 4667 89
imp 4668 89
imp 372 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 1851
imp 4678 89
imp 4679 89
imp 4663 4680
imp 4681 89
imp 4682 89
imp 4629 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4627 4697
imp 4698 89
imp 4622 4699
imp 4700 89
* 4615 5
= 25 4702
imp 4703 89
all 4704
imp 4705 89
imp 4701 4706
imp 4614 4707
all 4708
all 4709
ind 3955
* 1074 17
= 113 4712
imp 4713 89
all 4714
imp 4715 89
= 1 4579
add0 51
law 4718
refl 4579
law 4720
subst 4717 4579 51 4719 4721
= 1130 1075
imp 4723 89
all 4724
imp 4725 89
+ 1080 240
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4726 4732
imp 4733 89
imp 4734 89
imp 3754 4735
imp 4736 89
imp 4737 89
imp 372 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
= 113 3766
imp 4747 89
all 4748
imp 4749 89
imp 2861 4750
imp 4746 4751
spec 3773 5 3968
spec 4752 1 4753
= 1130 4295
imp 4755 89
all 4756
imp 4757 89
+ 4300 240
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4766 89
imp 4294 4767
imp 4768 89
imp 4769 89
imp 372 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
subst 4778 4579 51 4719 3968
mp 3765 4754 4779
imp 4331 1694
imp 1193 1777
imp 4782 89
imp 4783 89
imp 4373 4784
imp 4785 89
imp 4786 89
imp 4337 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4336 4801
imp 4802 89
imp 4781 4803
imp 4804 89
subst 4805 4579 51 4719 3968
mp 2861 4780 4806
subst 4716 51 4579 4722 4807
intro 4808
intro 4809
gen 4810
gen 4811
mp 4710 4711 4812
= 169 4193
imp 4814 89
all 4815
imp 4816 89
imp 4817 3253
all 4818
all 4819
s 3845
* 4821 5
s 4822
= 401 4823
imp 4824 89
all 4825
imp 4826 89
* 1 4823
+ 4828 112
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4827 4834
imp 4835 89
imp 4836 89
imp 4820 4837
imp 4838 89
imp 4839 89
imp 372 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 915 3253
all 4851
all 4852
imp 4853 992
imp 4854 89
imp 4855 89
imp 372 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
spec 3279 2972 3968
spec 4867 4167 4868
+ 51 238
* 356 4870
* 4871 17
= 113 4872
imp 4873 89
all 4874
imp 4875 89
s 4182
+ 4877 1
= 4878 3803
imp 4879 89
all 4880
imp 4881 89
imp 4882 191
+ 3803 1
= 4884 4182
imp 4885 89
all 4886
imp 4887 89
+ 4193 112
= 4889 4194
+ 51 1412
* 356 4891
= 169 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 1126
all 4897
all 4898
s 3850
* 4900 5
s 4901
= 1130 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 240
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
imp 4915 89
imp 4899 4916
imp 4917 89
imp 4918 89
imp 372 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 169 4891
imp 4928 89
all 4929
imp 4930 89
imp 4931 1126
all 4932
all 4933
s 3849
* 4935 5
s 4936
= 239 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 127
= 17 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
imp 4950 89
imp 4934 4951
imp 4952 89
imp 4953 89
imp 372 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 1851
imp 4963 89
imp 4964 89
imp 4927 4965
imp 4966 89
imp 4967 89
imp 4890 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4888 4982
imp 4983 89
imp 4883 4984
imp 4985 89
imp 4986 89
all 4987
s 3847
+ 4989 1
= 4990 17
imp 4991 89
all 4992
imp 4993 89
imp 4994 191
= 25 3847
imp 4996 89
all 4997
imp 4998 89
= 1326 3859
+ 51 1441
* 356 5001
= 169 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 1126
all 5007
all 5008
+ 51 1449
* 356 5010
s 5011
* 5012 5
s 5013
= 1130 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 240
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 89
imp 5009 5028
imp 5029 89
imp 5030 89
imp 372 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 1968
imp 5040 89
imp 5041 89
imp 5000 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 4999 5056
imp 5057 89
imp 4995 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
spec 2274 3832 3968
spec 5063 2775 5064
* 356 4423
* 5066 112
= 128 5067
imp 5068 89
all 5069
imp 5070 89
* 1074 127
= 3317 5072
imp 5073 89
all 5074
imp 5075 89
= 3804 1
+ 51 3998
= 1 4423
= 4423 430
= 241 1
+ 127 51
+ 1 240
= 3317 5083
spec 15 127 3968
spec 5084 51 5085
+ 240 51
= 1 5087
= 5087 1
+ 127 0
s 5090
+ 240 0
s 5092
= 5093 193
add0 127
law 5095
refl 5091
law 5097
subst 5094 5090 127 5096 5098
addS 127 0
law 5100
subst 5089 5091 238 5099 5101
refl 5082
law 5103
subst 5088 5082 238 5102 5104
subst 5081 5082 3998 5086 5105
refl 4870
law 5107
subst 5080 238 3998 5106 5108
subst 5079 4870 5078 5109 5108
+ 3998 51
+ 3803 51
= 5112 1
+ 51 5082
+ 51 5087
= 5115 430
refl 5114
law 5117
subst 5116 5082 3998 5086 5118
+ 51 3317
= 4884 5120
+ 51 8
= 3993 5122
all 5123
spec 23 51 3968
spec 5124 127 5125
spec 5121 51 5126
subst 5113 5114 5078 5119 5127
= 1 5112
+ 3998 0
s 5130
+ 3803 0
s 5132
= 5133 193
add0 3998
law 5135
refl 5131
law 5137
subst 5134 5130 3998 5136 5138
addS 3998 0
law 5140
subst 5113 5131 4139 5139 5141
refl 5111
law 5143
subst 5129 5111 4139 5142 5144
subst 5077 5111 5078 5128 5145
subst 5077 5078 4870 5110 5146
* 4182 5
= 25 5148
imp 5149 89
all 5150
imp 5151 89
* 356 3804
s 5153
+ 5154 1
= 5155 3804
imp 5156 89
all 5157
imp 5158 89
imp 5159 2276
+ 3804 1
= 5161 5153
imp 5162 89
all 5163
imp 5164 89
+ 4230 112
* 356 4230
= 5166 5167
s 4891
* 356 5169
= 169 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 1126
all 5175
all 5176
* 356 4935
s 5178
* 5179 5
s 5180
= 1130 5181
imp 5182 89
all 5183
imp 5184 89
* 1 5181
+ 5186 240
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5185 5192
imp 5193 89
imp 5194 89
imp 5177 5195
imp 5196 89
imp 5197 89
imp 372 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
= 169 5169
imp 5207 89
all 5208
imp 5209 89
imp 5210 1126
all 5211
all 5212
s 4935
* 5214 5
s 5215
= 239 5216
imp 5217 89
all 5218
imp 5219 89
* 1 5216
+ 5221 127
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5220 5227
imp 5228 89
imp 5229 89
imp 5213 5230
imp 5231 89
imp 5232 89
imp 372 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 2283
imp 5242 89
imp 5243 89
imp 5206 5244
imp 5245 89
imp 5246 89
imp 5168 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5165 5261
imp 5262 89
imp 5160 5263
imp 5264 89
= 169 3895
imp 5266 89
all 5267
imp 5268 89
imp 5269 3253
all 5270
all 5271
s 4045
* 5273 5
s 5274
= 3284 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 377
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 89
imp 5272 5289
imp 5290 89
imp 5291 89
imp 372 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 4041 3253
all 5301
all 5302
imp 5303 4061
imp 5304 89
imp 5305 89
imp 372 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 4226 3253
all 5315
all 5316
= 1130 4232
imp 5318 89
all 5319
imp 5320 89
+ 4237 240
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 89
imp 5317 5330
imp 5331 89
imp 5332 89
imp 372 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
= 4990 3845
imp 5342 89
all 5343
imp 5344 89
imp 5345 1694
+ 3845 1
= 5347 3847
imp 5348 89
all 5349
imp 5350 89
+ 3858 112
= 5352 3859
= 169 5001
imp 5354 89
all 5355
imp 5356 89
imp 5357 1126
all 5358
all 5359
s 5010
* 5361 5
s 5362
= 239 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 127
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
imp 5376 89
imp 5360 5377
imp 5378 89
imp 5379 89
imp 372 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 1777
imp 5389 89
imp 5390 89
imp 5039 5391
imp 5392 89
imp 5393 89
imp 5353 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5351 5408
imp 5409 89
imp 5346 5410
imp 5411 89
s 4184
= 169 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 3253
all 5418
all 5419
s 4230
* 5421 5
s 5422
= 1390 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 464
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
imp 5420 5437
imp 5438 89
imp 5439 89
imp 372 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
* 356 4821
s 5449
+ 5450 1
= 5451 4821
imp 5452 89
all 5453
imp 5454 89
imp 5455 191
+ 4821 1
= 5457 5449
imp 5458 89
all 5459
imp 5460 89
+ 3895 112
* 356 3895
= 5462 5463
s 5001
* 356 5465
= 169 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 1126
all 5471
all 5472
* 356 5361
s 5474
* 5475 5
s 5476
= 1130 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 240
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5473 5491
imp 5492 89
imp 5493 89
imp 372 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 169 5465
imp 5503 89
all 5504
imp 5505 89
imp 5506 1126
all 5507
all 5508
s 5361
* 5510 5
s 5511
= 239 5512
imp 5513 89
all 5514
imp 5515 89
* 1 5512
+ 5517 127
= 17 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5525 89
imp 5509 5526
imp 5527 89
imp 5528 89
imp 372 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 1851
imp 5538 89
imp 5539 89
imp 5502 5540
imp 5541 89
imp 5542 89
imp 5464 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5461 5557
imp 5558 89
imp 5456 5559
imp 5560 89
* 3847 17
= 113 5562
imp 5563 89
all 5564
imp 5565 89
* 5449 5
= 3317 5567
imp 5568 89
all 5569
imp 5570 89
imp 5566 5571
imp 5561 5572
imp 5448 5573
imp 5412 5574
imp 5341 5575
imp 3891 3253
all 5577
all 5578
= 3284 3897
imp 5580 89
all 5581
imp 5582 89
+ 3902 377
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 89
imp 5579 5592
imp 5593 89
imp 5594 89
imp 372 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
+ 4010 1
= 5604 3795
imp 5605 89
all 5606
imp 5607 89
imp 5608 2276
+ 3795 1
= 5610 4009
imp 5611 89
all 5612
imp 5613 89
+ 4184 112
= 5615 4185
+ 51 1404
* 356 5617
= 169 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 1126
all 5623
all 5624
s 4892
* 5626 5
s 5627
= 1130 5628
imp 5629 89
all 5630
imp 5631 89
* 1 5628
+ 5633 240
= 17 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
imp 5641 89
imp 5625 5642
imp 5643 89
imp 5644 89
imp 372 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 169 5617
imp 5654 89
all 5655
imp 5656 89
imp 5657 1126
all 5658
all 5659
* 5169 5
s 5661
= 239 5662
imp 5663 89
all 5664
imp 5665 89
* 1 5662
+ 5667 127
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5666 5673
imp 5674 89
imp 5675 89
imp 5660 5676
imp 5677 89
imp 5678 89
imp 372 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 2283
imp 5688 89
imp 5689 89
imp 5653 5690
imp 5691 89
imp 5692 89
imp 5616 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5614 5707
imp 5708 89
imp 5609 5709
imp 5710 89
= 169 4935
imp 5712 89
all 5713
imp 5714 89
imp 5715 3253
all 5716
all 5717
s 3895
* 5719 5
s 5720
= 239 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 127
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5718 5735
imp 5736 89
imp 5737 89
imp 372 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
* 356 4045
s 5747
+ 5748 1
= 5749 4045
imp 5750 89
all 5751
imp 5752 89
imp 5753 191
+ 4045 1
= 5755 5747
imp 5756 89
all 5757
imp 5758 89
+ 5413 112
* 356 5413
= 5760 5761
s 5617
* 356 5763
= 169 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 1126
all 5769
all 5770
s 5170
* 5772 5
s 5773
= 1130 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 240
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
imp 5787 89
imp 5771 5788
imp 5789 89
imp 5790 89
imp 372 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 169 5763
imp 5800 89
all 5801
imp 5802 89
imp 5803 1126
all 5804
all 5805
s 5169
* 5807 5
s 5808
= 239 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 127
= 17 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
imp 5822 89
imp 5806 5823
imp 5824 89
imp 5825 89
imp 372 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 1851
imp 5835 89
imp 5836 89
imp 5799 5837
imp 5838 89
imp 5839 89
imp 5762 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5759 5854
imp 5855 89
imp 5754 5856
imp 5857 89
* 4009 112
= 128 5859
imp 5860 89
all 5861
imp 5862 89
* 5747 5
= 25 5864
imp 5865 89
all 5866
imp 5867 89
imp 5863 5868
imp 5858 5869
imp 5746 5870
imp 5711 5871
imp 5603 5872
all 5873
= 169 5010
imp 5875 89
all 5876
imp 5877 89
imp 5878 3253
all 5879
all 5880
* 5413 5
s 5882
= 1390 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 464
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
imp 5896 89
imp 5881 5897
imp 5898 89
imp 5899 89
imp 372 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
+ 4195 1
= 5909 4193
imp 5910 89
all 5911
imp 5912 89
imp 5913 2276
+ 4193 1
= 5915 4194
imp 5916 89
all 5917
imp 5918 89
+ 3849 112
= 5920 3850
v n16
+ 51 5922
* 356 5923
= 169 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 1126
all 5929
all 5930
s 5002
* 5932 5
s 5933
= 1130 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 240
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 89
imp 5931 5948
imp 5949 89
imp 5950 89
imp 372 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
= 169 5923
imp 5960 89
all 5961
imp 5962 89
imp 5963 1126
all 5964
all 5965
* 5465 5
s 5967
= 239 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 127
= 17 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
imp 5981 89
imp 5966 5982
imp 5983 89
imp 5984 89
imp 372 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 2283
imp 5994 89
imp 5995 89
imp 5959 5996
imp 5997 89
imp 5998 89
imp 5921 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5919 6013
imp 6014 89
imp 5914 6015
imp 6016 89
= 169 5361
imp 6018 89
all 6019
imp 6020 89
imp 6021 3253
all 6022
all 6023
s 5413
* 6025 5
s 6026
= 239 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 127
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
imp 6043 89
imp 372 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
s 5167
+ 6053 1
= 6054 4230
imp 6055 89
all 6056
imp 6057 89
imp 6058 191
+ 4230 1
= 6060 5167
imp 6061 89
all 6062
imp 6063 89
+ 4935 112
= 6065 5178
s 5923
* 356 6067
= 169 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 1126
all 6073
all 6074
s 5466
* 6076 5
s 6077
= 1130 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 240
= 17 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
imp 6091 89
imp 6075 6092
imp 6093 89
imp 6094 89
imp 372 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
= 169 6067
imp 6104 89
all 6105
imp 6106 89
imp 6107 1126
all 6108
all 6109
s 5465
* 6111 5
s 6112
= 239 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 127
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
imp 6110 6127
imp 6128 89
imp 6129 89
imp 372 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 1851
imp 6139 89
imp 6140 89
imp 6103 6141
imp 6142 89
imp 6143 89
imp 6066 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6064 6158
imp 6159 89
imp 6059 6160
imp 6161 89
* 4194 112
= 3317 6163
imp 6164 89
all 6165
imp 6166 89
* 5167 5
= 25 6168
imp 6169 89
all 6170
imp 6171 89
imp 6167 6172
imp 6162 6173
imp 6052 6174
imp 6017 6175
imp 5908 6176
all 6177
all 6178
imp 4931 3253
all 6180
all 6181
= 3284 4937
imp 6183 89
all 6184
imp 6185 89
+ 4942 377
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 6182 6195
imp 6196 89
imp 6197 89
imp 372 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
+ 3860 1
= 6207 3858
imp 6208 89
all 6209
imp 6210 89
imp 6211 2276
+ 3858 1
= 6213 3859
imp 6214 89
all 6215
imp 6216 89
+ 5010 112
= 6218 5011
v n17
+ 51 6220
* 356 6221
= 169 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 1126
all 6227
all 6228
s 5618
* 6230 5
s 6231
= 1130 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 240
= 17 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
imp 6245 89
imp 6229 6246
imp 6247 89
imp 6248 89
imp 372 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
= 169 6221
imp 6258 89
all 6259
imp 6260 89
imp 6261 1126
all 6262
all 6263
* 5763 5
s 6265
= 239 6266
imp 6267 89
all 6268
imp 6269 89
* 1 6266
+ 6271 127
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6270 6277
imp 6278 89
imp 6279 89
imp 6264 6280
imp 6281 89
imp 6282 89
imp 372 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 2283
imp 6292 89
imp 6293 89
imp 6257 6294
imp 6295 89
imp 6296 89
imp 6219 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6217 6311
imp 6312 89
imp 6212 6313
imp 6314 89
imp 5210 3253
all 6316
all 6317
imp 6318 5230
imp 6319 89
imp 6320 89
imp 372 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
s 5463
+ 6330 1
= 6331 3895
imp 6332 89
all 6333
imp 6334 89
imp 6335 191
+ 3895 1
= 6337 5463
imp 6338 89
all 6339
imp 6340 89
+ 5361 112
= 6342 5474
s 6221
* 356 6344
= 169 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 1126
all 6350
all 6351
s 5764
* 6353 5
s 6354
= 1130 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 240
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
imp 6368 89
imp 6352 6369
imp 6370 89
imp 6371 89
imp 372 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 169 6344
imp 6381 89
all 6382
imp 6383 89
imp 6384 1126
all 6385
all 6386
s 5763
* 6388 5
s 6389
= 239 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 127
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 6406 89
imp 372 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 1851
imp 6416 89
imp 6417 89
imp 6380 6418
imp 6419 89
imp 6420 89
imp 6343 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6341 6435
imp 6436 89
imp 6336 6437
imp 6438 89
* 3859 112
= 128 6440
imp 6441 89
all 6442
imp 6443 89
* 5463 5
= 25 6445
imp 6446 89
all 6447
imp 6448 89
imp 6444 6449
imp 6439 6450
imp 6329 6451
imp 6315 6452
imp 6206 6453
all 6454
all 6455
all 6456
spec 3793 3998 3968
spec 6457 5 6458
spec 6179 1 6459
spec 5874 112 6460
spec 5576 17 6461
mp 5314 6462 3968
mp 4986 6463 3968
= 1390 4295
imp 6465 89
all 6466
imp 6467 89
+ 4300 464
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 4294 6477
imp 6478 89
imp 6479 89
imp 372 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
= 4423 1
= 1 3804
refl 4139
law 6491
subst 6490 4139 5078 5146 6492
subst 6489 5078 4139 6493 5109
subst 6488 4870 4139 6494 3968
mp 5300 6464 6495
= 112 0
imp 4331 6497
* 59 464
= 6499 17
imp 6500 89
imp 1227 6501
imp 6502 89
imp 6503 89
imp 1193 6504
imp 6505 89
imp 6506 89
imp 4373 6507
imp 6508 89
imp 6509 89
imp 4337 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 4336 6524
imp 6525 89
imp 6498 6526
imp 6527 89
subst 6528 4870 4139 6494 3968
mp 5265 6496 6529
imp 5345 191
imp 5388 1851
imp 6532 89
imp 6533 89
imp 5039 6534
imp 6535 89
imp 6536 89
imp 5353 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 5351 6551
imp 6552 89
imp 6531 6553
imp 6554 89
* 3847 5
= 113 6556
imp 6557 89
all 6558
imp 6559 89
imp 6555 6560
imp 5341 6561
imp 5579 3911
imp 6563 89
imp 6564 89
imp 372 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 5608 191
imp 5687 1851
imp 6575 89
imp 6576 89
imp 5653 6577
imp 6578 89
imp 6579 89
imp 5616 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 5614 6594
imp 6595 89
imp 6574 6596
imp 6597 89
* 4009 5
= 25 6599
imp 6600 89
all 6601
imp 6602 89
imp 6598 6603
imp 6573 6604
all 6605
spec 6606 5 3968
spec 6562 1 6607
mp 5314 6608 3968
mp 4986 6609 3968
mp 5152 6530 6610
subst 5076 4139 4870 5147 6611
mp 5071 3968 6612
intro 6613
gen 6614
mp 4988 5065 6615
intro 6616
dne 6617
mp 4876 3968 6618
intro 6619
gen 6620
mp 4850 4869 6621
intro 6622
dne 6623
intro 6624
intro 6625
gen 6626
gen 6627
intro 6628
gen 6629
mp 4578 4813 6630
mp 3956 4414 6631
intro 6632
* 3775 2972
+ 6634 1
= 6635 3780
imp 6636 89
all 6637
imp 6638 89
= 25 6634
imp 6640 89
all 6641
imp 6642 89
* 2368 127
* 6644 2972
= 113 6645
imp 6646 89
all 6647
imp 6648 89
+ 6645 1
= 6650 5
imp 6651 89
all 6652
imp 6653 89
imp 6654 121
imp 6649 6655
* 356 238
* 6657 1
= 128 17
imp 6659 89
all 6660
imp 6661 89
imp 108 868
imp 6662 6663
all 6664
* 3974 2972
spec 125 5 3968
spec 6665 6666 6667
spec 6656 6658 6668
* 127 2972
+ 6670 1
= 6671 6634
imp 6672 89
all 6673
imp 6674 89
= 25 6670
imp 6676 89
all 6677
imp 6678 89
* 240 2972
= 113 6680
imp 6681 89
all 6682
imp 6683 89
+ 6680 1
= 6685 5
imp 6686 89
all 6687
imp 6688 89
imp 6689 121
imp 6684 6690
* 112 2972
spec 6665 6692 6667
spec 6691 6666 6693
= 5 6692
= 17 1
imp 6696 121
spec 110 5 3968
spec 6697 6692 6698
* 377 2972
s 6700
+ 6701 1
= 6702 3417
imp 6703 89
all 6704
imp 6705 89
+ 3422 6700
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 3414 6715
imp 6716 89
imp 6717 89
imp 372 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
= 169 1744
imp 6727 89
all 6728
imp 6729 89
imp 6730 3253
all 6731
all 6732
s 1131
* 6734 5
s 6735
= 1130 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 240
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
imp 6733 6750
imp 6751 89
imp 6752 89
imp 372 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
= 401 6736
imp 6762 89
all 6763
imp 6764 89
+ 6741 112
= 17 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6773 89
imp 6733 6774
imp 6775 89
imp 6776 89
imp 372 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 6696
imp 6761 6786
imp 2150 3253
all 6788
all 6789
imp 6790 2170
imp 6791 89
imp 6792 89
imp 372 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
= 401 2156
imp 6802 89
all 6803
imp 6804 89
+ 2161 112
= 17 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 89
imp 6790 6814
imp 6815 89
imp 6816 89
imp 372 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 104
imp 6801 6826
all 6827
imp 3730 551
imp 6829 89
imp 6830 89
imp 372 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 104
imp 3741 6840
all 6841
all 6842
spec 603 2972 3968
spec 6843 238 6844
spec 6828 5 6845
spec 6787 6692 6846
mp 3442 6847 3968
imp 1110 3253
all 6849
all 6850
= 401 1133
imp 6852 89
all 6853
imp 6854 89
+ 1138 112
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 6863 89
imp 6851 6864
imp 6865 89
imp 6866 89
imp 372 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
s 6692
+ 6876 1
= 6877 6736
imp 6878 89
all 6879
imp 6880 89
+ 6741 6692
= 17 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 89
imp 6733 6890
imp 6891 89
imp 6892 89
imp 372 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6875 6901
imp 463 3253
all 6903
all 6904
= 6877 486
imp 6906 89
all 6907
imp 6908 89
+ 491 6692
= 17 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6909 6915
imp 6916 89
imp 6917 89
imp 6905 6918
imp 6919 89
imp 6920 89
imp 372 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 4864 6929
all 6930
spec 1033 2972 3968
spec 6931 127 6932
spec 6902 112 6933
mp 3308 6934 3968
mp 6726 6848 6935
mp 6695 6699 6936
mp 6679 6694 6937
= 6635 6634
imp 6939 89
all 6940
imp 6941 89
= 6685 6645
imp 6943 89
all 6944
imp 6945 89
imp 6654 6689
imp 6946 6947
+ 6700 1
= 6949 17
imp 6950 89
all 6951
imp 6952 89
= 6949 5
imp 6954 89
all 6955
imp 6956 89
imp 108 6957
imp 6953 6958
all 6959
spec 125 6692 3968
spec 6960 6666 6961
spec 6948 6666 6962
= 3110 2972
imp 6964 89
all 6965
imp 6966 89
= 3317 6644
imp 6968 89
all 6969
imp 6970 89
= 3110 5
imp 6972 89
all 6973
imp 6974 89
* 6644 5
= 6685 6976
imp 6977 89
all 6978
imp 6979 89
imp 6975 6980
imp 6971 6981
* 4345 240
= 1397 6983
imp 6984 89
all 6985
imp 6986 89
* 377 17
+ 6988 1
* 6983 5
= 6989 6990
imp 6991 89
all 6992
imp 6993 89
imp 108 6994
imp 6987 6995
all 6996
+ 464 1
= 6998 112
imp 6999 89
all 7000
imp 7001 89
* 464 17
+ 7003 1
= 7004 148
imp 7005 89
all 7006
imp 7007 89
imp 108 7008
imp 7002 7009
all 7010
all 7011
spec 157 112 3968
spec 7012 3974 7013
spec 6997 2972 7014
spec 6982 2972 7015
mp 3779 7016 3968
spec 92 2972 3968
mp 6967 7017 7018
mp 6675 6963 7019
= 6666 6666
= 6634 1
imp 7022 6654
spec 110 6666 3968
spec 7023 6666 7024
refl 6666
law 7026
mp 7021 7025 7027
mp 6942 7020 7028
mp 6675 6938 7029
mp 6643 6669 7030
= 6650 6645
imp 7032 89
all 7033
imp 7034 89
imp 6654 6654
imp 7035 7036
* 6983 2972
+ 7038 1
= 7039 17
imp 7040 89
all 7041
imp 7042 89
= 7039 5
imp 7044 89
all 7045
imp 7046 89
imp 108 7047
imp 7043 7048
all 7049
spec 125 6666 3968
spec 7050 6666 7051
spec 7037 6658 7052
mp 6942 7053 7028
+ 3309 51
* 356 7055
* 7056 112
* 356 7057
+ 7058 1
= 7059 3780
imp 7060 89
all 7061
imp 7062 89
= 6635 7058
imp 7064 89
all 7065
imp 7066 89
+ 2368 51
* 356 7068
* 7069 127
* 356 7070
= 6650 7071
imp 7072 89
all 7073
imp 7074 89
+ 7071 1
= 7076 5
imp 7077 89
all 7078
imp 7079 89
imp 7080 6654
imp 7075 7081
+ 3973 51
* 356 7083
* 7084 17
* 356 7085
spec 7050 7086 7051
spec 7082 6658 7087
* 2972 17
+ 6666 7089
= 7090 7086
spec 7065 7089 3968
* 2972 112
+ 6634 7093
= 7094 1
* 17 127
+ 7096 7096
+ 7096 7097
+ 7096 7098
+ 7096 7099
+ 7096 7100
+ 7096 7101
+ 7096 7102
+ 17 7103
+ 17 7104
+ 17 7105
+ 17 7106
= 1 7058
= 7058 1
+ 51 51
+ 17 7099
+ 17 7111
* 7110 7112
+ 1004 1004
+ 1004 7114
+ 1004 7115
+ 112 7116
+ 112 7117
* 7110 7118
= 7119 1
+ 7112 7112
+ 7118 7118
= 7122 1
+ 7111 7112
+ 17 7124
+ 7117 7118
+ 112 7126
= 7127 113
= 7126 1
+ 7099 7112
+ 17 7130
+ 7116 7118
+ 112 7132
= 7133 113
= 7132 1
+ 17 7102
+ 17 7136
+ 7096 7137
+ 1004 7116
+ 1004 7139
+ 1004 7140
+ 112 7141
+ 112 7142
+ 1004 7143
= 7144 1
+ 7096 7136
+ 17 7146
+ 1004 7142
+ 112 7148
= 7149 113
+ 1004 113
+ 1004 1
+ 112 7152
= 7151 7153
* 127 377
+ 7155 8
+ 7155 1
+ 5 7157
= 7156 7158
all 7159
spec 34 7096 3968
spec 7160 17 7161
spec 7154 7102 7162
refl 7147
law 7164
subst 7150 7146 7104 7163 7165
spec 7154 7136 7162
subst 7145 7147 7105 7166 7167
+ 7098 7112
+ 7096 7169
+ 7115 7118
+ 1004 7171
= 7172 7152
= 7171 1
+ 17 7101
+ 17 7175
+ 7096 7176
+ 112 7140
+ 112 7178
+ 1004 7179
= 7180 1
+ 7096 7175
+ 17 7182
+ 1004 7178
+ 112 7184
= 7185 113
spec 7154 7101 7162
refl 7183
law 7188
subst 7186 7182 7136 7187 7189
spec 7154 7175 7162
subst 7181 7183 7137 7190 7191
+ 7097 7112
+ 7096 7193
+ 7114 7118
+ 1004 7195
= 7196 7152
= 7195 1
+ 17 7100
+ 17 7199
+ 7096 7200
+ 112 7139
+ 112 7202
+ 1004 7203
= 7204 1
+ 7096 7199
+ 17 7206
+ 1004 7202
+ 112 7208
= 7209 113
spec 7154 7100 7162
refl 7207
law 7212
subst 7210 7206 7175 7211 7213
spec 7154 7199 7162
subst 7205 7207 7176 7214 7215
+ 7096 7112
+ 7096 7217
+ 1004 7118
+ 1004 7219
= 7220 7152
= 7219 1
+ 7096 7111
+ 17 7223
+ 1004 7117
+ 112 7225
= 7226 113
spec 7154 7099 7162
refl 7224
law 7229
subst 7227 7223 7199 7228 7230
spec 7154 7111 7162
subst 7222 7224 7200 7231 7232
refl 7218
law 7234
subst 7221 7217 7200 7233 7235
+ 7114 1
+ 1004 7152
= 7237 7238
+ 7155 5
+ 7240 1
= 7241 7156
all 7242
spec 23 7096 3968
spec 7243 7096 7244
spec 7239 7112 7245
subst 7198 7218 7201 7236 7246
subst 7198 7201 7176 7216 7247
refl 7194
law 7249
subst 7197 7193 7176 7248 7250
+ 7115 1
+ 1004 7237
= 7252 7253
spec 7243 7097 7244
spec 7254 7112 7255
subst 7174 7194 7177 7251 7256
subst 7174 7177 7137 7192 7257
refl 7170
law 7259
subst 7173 7169 7137 7258 7260
+ 7116 1
+ 1004 7252
= 7262 7263
spec 7243 7098 7244
spec 7264 7112 7265
subst 7135 7170 7138 7261 7266
subst 7135 7138 7105 7168 7267
refl 7131
law 7269
subst 7134 7130 7105 7268 7270
+ 7117 1
+ 112 7262
= 7272 7273
+ 127 5
+ 7275 1
+ 127 8
= 7276 7277
all 7278
spec 23 17 3968
spec 7279 7099 7280
spec 7274 7112 7281
subst 7129 7131 7106 7271 7282
refl 7125
law 7284
subst 7128 7124 7106 7283 7285
+ 7118 1
+ 112 7272
= 7287 7288
spec 7279 7111 7280
spec 7289 7112 7290
subst 7123 7125 7107 7286 7291
* 51 7112
+ 7293 7293
* 51 7118
+ 7295 7295
= 7296 1
+ 7112 7293
+ 7118 7295
= 7299 7287
= 7295 1
* 51 17
* 51 7111
+ 7302 7303
* 51 112
* 51 7117
+ 7305 7306
= 7307 1
+ 17 7303
+ 112 7306
= 7310 113
= 7306 1
* 51 7099
+ 7302 7313
* 51 7116
+ 7305 7315
= 7316 1
+ 17 7313
+ 112 7315
= 7319 113
= 7315 1
* 51 7096
* 51 7098
+ 7322 7323
* 51 1004
* 51 7115
+ 7325 7326
= 7327 1
+ 7096 7323
+ 1004 7326
= 7330 7152
= 7326 1
* 51 7097
+ 7322 7333
* 51 7114
+ 7325 7335
= 7336 1
+ 7096 7333
+ 1004 7335
= 7339 7152
= 7335 1
+ 7322 7322
+ 7325 7325
= 7343 1
+ 7096 7322
+ 1004 7325
= 7346 7152
spec 56 7096 3968
refl 7345
law 7349
subst 7347 7322 7096 7348 7350
+ 1 7325
= 7343 7352
refl 7342
law 7354
subst 7353 7322 7096 7348 7355
subst 7344 7345 7097 7351 7356
* 51 7152
+ 7325 55
= 7358 7359
* 51 8
+ 358 55
= 7361 7362
all 7363
spec 74 51 3968
spec 7364 7096 7365
spec 7360 7096 7366
subst 7341 7342 7097 7357 7367
refl 7338
law 7369
subst 7340 7333 7097 7368 7370
+ 1 7335
= 7336 7372
refl 7334
law 7374
subst 7373 7322 7096 7348 7375
subst 7337 7338 7098 7371 7376
spec 7360 7097 7366
subst 7332 7334 7098 7377 7378
refl 7329
law 7380
subst 7331 7323 7098 7379 7381
+ 1 7326
= 7327 7383
refl 7324
law 7385
subst 7384 7322 7096 7348 7386
subst 7328 7329 7099 7382 7387
spec 7360 7098 7366
subst 7321 7324 7099 7388 7389
refl 7318
law 7391
subst 7320 7313 7099 7390 7392
+ 1 7315
= 7316 7394
spec 56 17 3968
refl 7314
law 7397
subst 7395 7302 17 7396 7398
subst 7317 7318 7111 7393 7399
* 51 113
+ 7305 55
= 7401 7402
spec 7364 17 7365
spec 7403 7099 7404
subst 7312 7314 7111 7400 7405
refl 7309
law 7407
subst 7311 7303 7111 7406 7408
+ 1 7306
= 7307 7410
refl 7304
law 7412
subst 7411 7302 17 7396 7413
subst 7308 7309 7112 7409 7414
spec 7403 7111 7404
subst 7301 7304 7112 7415 7416
refl 7298
law 7418
subst 7300 7293 7112 7417 7419
+ 1 7295
= 7296 7421
refl 7294
law 7423
subst 7422 7293 7112 7417 7424
subst 7297 7298 7121 7420 7425
* 7110 1
+ 55 55
= 7427 7428
* 3984 1
+ 55 59
= 7430 7431
all 7432
spec 80 51 3968
spec 7433 51 7434
spec 7429 7112 7435
subst 7120 7294 7121 7426 7436
subst 7120 7121 7107 7292 7437
* 7110 7085
* 7110 7057
= 7440 7427
= 7057 1
+ 127 127
+ 127 7443
+ 127 7444
+ 51 7445
+ 51 7446
* 7447 17
+ 240 240
+ 240 7449
+ 240 7450
+ 51 7451
+ 51 7452
* 7453 112
= 7454 1
* 7446 17
+ 7302 7456
* 7452 112
+ 7305 7458
= 7459 1
+ 17 7456
+ 112 7458
= 7462 113
= 7458 1
* 7445 17
+ 7302 7465
* 7451 112
+ 7305 7467
= 7468 1
+ 17 7465
+ 112 7467
= 7471 113
= 7467 1
* 7444 17
+ 146 7474
* 7450 112
+ 3543 7476
= 7477 1
+ 7096 7474
+ 1004 7476
= 7480 7152
= 7476 1
* 7443 17
+ 146 7483
* 7449 112
+ 3543 7485
= 7486 1
+ 7096 7483
+ 1004 7485
= 7489 7152
= 7485 1
+ 146 146
+ 3543 3543
= 7493 1
+ 7096 146
+ 1004 3543
= 7496 7152
* 240 1
* 1 240
= 7498 7499
spec 66 127 3968
spec 7500 17 7501
refl 7495
law 7503
subst 7497 146 7096 7502 7504
+ 1 3543
= 7493 7506
refl 7492
law 7508
subst 7507 146 7096 7502 7509
subst 7494 7495 7097 7505 7510
* 7449 1
+ 7498 7498
= 7512 7513
+ 377 5
* 7515 1
* 377 1
+ 7517 59
= 7516 7518
all 7519
spec 80 127 3968
spec 7520 127 7521
spec 7514 17 7522
subst 7491 7492 7097 7511 7523
refl 7488
law 7525
subst 7490 7483 7097 7524 7526
+ 1 7485
= 7486 7528
refl 7484
law 7530
subst 7529 146 7096 7502 7531
subst 7487 7488 7098 7527 7532
* 7450 1
+ 7498 7512
= 7534 7535
spec 7520 7443 7521
spec 7536 17 7537
subst 7482 7484 7098 7533 7538
refl 7479
law 7540
subst 7481 7474 7098 7539 7541
+ 1 7476
= 7477 7543
refl 7475
law 7545
subst 7544 146 7096 7502 7546
subst 7478 7479 7099 7542 7547
* 7451 1
+ 7498 7534
= 7549 7550
spec 7520 7444 7521
spec 7551 17 7552
subst 7473 7475 7099 7548 7553
refl 7470
law 7555
subst 7472 7465 7099 7554 7556
+ 1 7467
= 7468 7558
refl 7466
law 7560
subst 7559 7302 17 7396 7561
subst 7469 7470 7111 7557 7562
* 7452 1
+ 55 7549
= 7564 7565
spec 7433 7445 7434
spec 7566 17 7567
subst 7464 7466 7111 7563 7568
refl 7461
law 7570
subst 7463 7456 7111 7569 7571
+ 1 7458
= 7459 7573
refl 7457
law 7575
subst 7574 7302 17 7396 7576
subst 7460 7461 7112 7572 7577
* 7453 1
+ 55 7564
= 7579 7580
spec 7433 7446 7434
spec 7581 17 7582
subst 7455 7457 7112 7578 7583
= 7057 563
= 7056 1
+ 51 7443
* 7110 7587
+ 51 7449
* 7110 7589
= 7590 1
+ 7587 7587
+ 7589 7589
= 7593 1
+ 7443 7587
+ 51 7595
+ 7449 7589
+ 51 7597
= 7598 430
= 7597 1
+ 51 7444
+ 127 7601
+ 240 430
= 7603 5120
+ 377 8
+ 5 1397
= 7605 7606
all 7607
spec 34 127 3968
spec 7608 51 7609
spec 7604 7444 7610
+ 127 7587
+ 127 7612
+ 240 7589
+ 240 7614
= 7615 3317
spec 7604 7443 7610
refl 7613
law 7618
subst 7616 7612 7601 7617 7619
+ 7449 1
+ 240 3317
= 7621 7622
+ 7515 1
= 7624 7605
all 7625
spec 23 127 3968
spec 7626 127 7627
spec 7623 7587 7628
subst 7600 7613 7602 7620 7629
subst 7600 7602 7446 7611 7630
refl 7596
law 7632
subst 7599 7595 7446 7631 7633
+ 7589 1
+ 51 7621
= 7635 7636
spec 5124 7443 5125
spec 7637 7587 7638
subst 7594 7596 7447 7634 7639
* 51 7587
+ 7641 7641
* 51 7589
+ 7643 7643
= 7644 1
+ 7587 7641
+ 7589 7643
= 7647 7635
= 7643 1
* 51 51
* 51 7443
+ 7650 7651
* 51 7449
+ 7650 7653
= 7654 1
+ 51 7651
+ 51 7653
= 7657 430
= 7653 1
* 51 127
+ 7660 7660
* 51 240
+ 7662 7662
= 7663 1
+ 127 7660
+ 240 7662
= 7666 3317
spec 56 127 3968
refl 7665
law 7669
subst 7667 7660 127 7668 7670
+ 1 7662
= 7663 7672
refl 7661
law 7674
subst 7673 7660 127 7668 7675
subst 7664 7665 7443 7671 7676
* 51 3317
+ 7662 55
= 7678 7679
spec 7364 127 7365
spec 7680 127 7681
subst 7659 7661 7443 7677 7682
refl 7656
law 7684
subst 7658 7651 7443 7683 7685
+ 1 7653
= 7654 7687
spec 56 51 3968
refl 7652
law 7690
subst 7688 7650 51 7689 7691
subst 7655 7656 7587 7686 7692
* 51 430
+ 7650 55
= 7694 7695
spec 7364 51 7365
spec 7696 7443 7697
subst 7649 7652 7587 7693 7698
refl 7646
law 7700
subst 7648 7641 7587 7699 7701
+ 1 7643
= 7644 7703
refl 7642
law 7705
subst 7704 7641 7587 7699 7706
subst 7645 7646 7592 7702 7707
spec 7429 7587 7435
subst 7591 7642 7592 7708 7709
subst 7591 7592 7447 7640 7710
* 7110 7083
* 7110 7055
= 7713 7427
= 7055 1
+ 7443 51
+ 7449 51
= 7717 1
+ 127 3998
spec 7604 127 7610
+ 127 5082
+ 240 5087
= 7722 3317
refl 7721
law 7724
subst 7723 5082 3998 5086 7725
spec 7623 51 7628
subst 7718 7721 7719 7726 7727
subst 7718 7719 7587 7720 7728
+ 1 51
= 7055 7730
= 3309 1
* 7110 127
* 7110 240
= 7734 1
spec 7429 127 7435
subst 7735 7661 7443 7677 7736
= 3309 7499
= 1 7110
= 7110 1
= 4587 193
refl 4587
law 7742
subst 7741 4579 51 4719 7743
addS 51 0
law 7745
subst 7740 4587 356 7744 7746
refl 7110
law 7748
subst 7739 7110 356 7747 7749
refl 3973
law 7751
subst 7738 356 7110 7750 7752
subst 7732 7733 7443 7737 7753
refl 7083
law 7755
subst 7731 3973 7443 7754 7756
subst 7715 7716 7587 7729 7757
refl 7712
law 7759
subst 7714 7083 7587 7758 7760
* 1 7055
= 7056 7762
refl 7084
law 7764
subst 7763 356 7110 7750 7765
subst 7586 7712 7588 7761 7766
subst 7586 7588 7447 7711 7767
refl 7085
law 7769
subst 7585 7084 7447 7768 7770
subst 7442 7448 7112 7584 7771
refl 7439
law 7773
subst 7441 7085 7112 7772 7774
* 1 7057
= 7058 7776
refl 7086
law 7778
subst 7777 356 7110 7750 7779
subst 7109 7439 7113 7775 7780
subst 7109 7113 7107 7438 7781
subst 7108 7086 7107 7782 7779
+ 17 17
+ 17 7784
+ 17 7785
+ 7103 7786
+ 1004 7141
+ 112 112
+ 112 7789
+ 112 7790
+ 7788 7791
= 7792 1
+ 17 7137
+ 17 7794
+ 7096 7795
+ 112 7143
+ 112 7797
+ 1004 7798
= 7799 1
+ 7096 7794
+ 17 7801
+ 1004 7797
+ 112 7803
= 7804 113
= 7803 1
+ 17 7138
+ 112 7144
= 7808 113
refl 7807
law 7810
subst 7809 7138 7105 7168 7811
spec 7154 7137 7162
subst 7806 7807 7106 7812 7813
refl 7802
law 7815
subst 7805 7801 7106 7814 7816
spec 7154 7794 7162
subst 7800 7802 7107 7817 7818
+ 7102 7786
+ 7096 7820
+ 7141 7791
+ 1004 7822
= 7823 7152
= 7822 1
+ 17 7176
+ 17 7826
+ 7096 7827
+ 112 7179
+ 112 7829
+ 1004 7830
= 7831 1
+ 7096 7826
+ 17 7833
+ 1004 7829
+ 112 7835
= 7836 113
= 7835 1
+ 17 7177
+ 112 7180
= 7840 113
refl 7839
law 7842
subst 7841 7177 7137 7192 7843
spec 7154 7176 7162
subst 7838 7839 7794 7844 7845
refl 7834
law 7847
subst 7837 7833 7794 7846 7848
spec 7154 7826 7162
subst 7832 7834 7795 7849 7850
+ 7101 7786
+ 7096 7852
+ 7140 7791
+ 1004 7854
= 7855 7152
= 7854 1
+ 17 7200
+ 17 7858
+ 7096 7859
+ 112 7203
+ 112 7861
+ 1004 7862
= 7863 1
+ 7096 7858
+ 17 7865
+ 1004 7861
+ 112 7867
= 7868 113
= 7867 1
+ 17 7201
+ 112 7204
= 7872 113
refl 7871
law 7874
subst 7873 7201 7176 7216 7875
spec 7154 7200 7162
subst 7870 7871 7826 7876 7877
refl 7866
law 7879
subst 7869 7865 7826 7878 7880
spec 7154 7858 7162
subst 7864 7866 7827 7881 7882
+ 7100 7786
+ 7096 7884
+ 7139 7791
+ 1004 7886
= 7887 7152
= 7886 1
+ 17 7112
+ 17 7890
+ 7096 7891
+ 112 7118
+ 112 7893
+ 1004 7894
= 7895 1
+ 7096 7890
+ 17 7897
+ 1004 7893
+ 112 7899
= 7900 113
= 7899 1
+ 17 7217
+ 112 7219
= 7904 113
refl 7903
law 7906
subst 7905 7217 7200 7233 7907
spec 7154 7112 7162
subst 7902 7903 7858 7908 7909
refl 7898
law 7911
subst 7901 7897 7858 7910 7912
spec 7154 7890 7162
subst 7896 7898 7859 7913 7914
+ 7099 7786
+ 7096 7916
+ 7116 7791
+ 1004 7918
= 7919 7152
= 7918 1
+ 17 7098
+ 17 7922
+ 17 7923
+ 17 7924
+ 7096 7925
+ 112 7115
+ 112 7927
+ 112 7928
+ 112 7929
+ 1004 7930
= 7931 1
+ 7096 7924
+ 17 7933
+ 1004 7929
+ 112 7935
= 7936 113
= 7935 1
+ 7096 7923
+ 17 7939
+ 1004 7928
+ 112 7941
= 7942 113
= 7941 1
+ 7096 7922
+ 17 7945
+ 1004 7927
+ 112 7947
= 7948 113
spec 7154 7098 7162
refl 7946
law 7951
subst 7949 7945 7111 7950 7952
spec 7154 7922 7162
subst 7944 7946 7112 7953 7954
refl 7940
law 7956
subst 7943 7939 7112 7955 7957
spec 7154 7923 7162
subst 7938 7940 7890 7958 7959
refl 7934
law 7961
subst 7937 7933 7890 7960 7962
spec 7154 7924 7162
subst 7932 7934 7891 7963 7964
+ 7098 7786
+ 7096 7966
+ 7115 7791
+ 1004 7968
= 7969 7152
= 7968 1
+ 17 7097
+ 17 7972
+ 17 7973
+ 17 7974
+ 7096 7975
+ 112 7114
+ 112 7977
+ 112 7978
+ 112 7979
+ 1004 7980
= 7981 1
+ 7096 7974
+ 17 7983
+ 1004 7979
+ 112 7985
= 7986 113
= 7985 1
+ 7096 7973
+ 17 7989
+ 1004 7978
+ 112 7991
= 7992 113
= 7991 1
+ 7096 7972
+ 17 7995
+ 1004 7977
+ 112 7997
= 7998 113
spec 7154 7097 7162
refl 7996
law 8001
subst 7999 7995 7922 8000 8002
spec 7154 7972 7162
subst 7994 7996 7923 8003 8004
refl 7990
law 8006
subst 7993 7989 7923 8005 8007
spec 7154 7973 7162
subst 7988 7990 7924 8008 8009
refl 7984
law 8011
subst 7987 7983 7924 8010 8012
spec 7154 7974 7162
subst 7982 7984 7925 8013 8014
+ 7097 7786
+ 7096 8016
+ 7114 7791
+ 1004 8018
= 8019 7152
= 8018 1
+ 17 7096
+ 17 8022
+ 17 8023
+ 17 8024
+ 7096 8025
+ 112 1004
+ 112 8027
+ 112 8028
+ 112 8029
+ 1004 8030
= 8031 1
+ 7096 8024
+ 17 8033
+ 1004 8029
+ 112 8035
= 8036 113
= 8035 1
+ 7096 8023
+ 17 8039
+ 1004 8028
+ 112 8041
= 8042 113
= 8041 1
+ 7096 8022
+ 17 8045
+ 1004 8027
+ 112 8047
= 8048 113
spec 7154 7096 7162
refl 8046
law 8051
subst 8049 8045 7972 8050 8052
spec 7154 8022 7162
subst 8044 8046 7973 8053 8054
refl 8040
law 8056
subst 8043 8039 7973 8055 8057
spec 7154 8023 7162
subst 8038 8040 7974 8058 8059
refl 8034
law 8061
subst 8037 8033 7974 8060 8062
spec 7154 8024 7162
subst 8032 8034 7975 8063 8064
+ 7096 7786
+ 7096 8066
+ 1004 7791
+ 1004 8068
= 8069 7152
= 8068 1
+ 7096 7785
+ 17 8072
+ 1004 7790
+ 112 8074
= 8075 113
= 8074 1
+ 7096 7784
+ 17 8078
+ 1004 7789
+ 112 8080
= 8081 113
= 8080 1
+ 7096 17
+ 17 8084
+ 1004 112
+ 112 8086
= 8087 113
+ 1 1004
= 7152 8089
spec 15 7096 3968
spec 8090 17 8091
refl 8085
law 8093
subst 8088 8084 8022 8092 8094
spec 7154 17 7162
subst 8083 8085 8023 8095 8096
refl 8079
law 8098
subst 8082 8078 8023 8097 8099
spec 7154 7784 7162
subst 8077 8079 8024 8100 8101
refl 8073
law 8103
subst 8076 8072 8024 8102 8104
spec 7154 7785 7162
subst 8071 8073 8025 8105 8106
refl 8067
law 8108
subst 8070 8066 8025 8107 8109
spec 7239 7786 7245
subst 8021 8067 8026 8110 8111
subst 8021 8026 7975 8065 8112
refl 8017
law 8114
subst 8020 8016 7975 8113 8115
spec 7254 7786 7255
subst 7971 8017 7976 8116 8117
subst 7971 7976 7925 8015 8118
refl 7967
law 8120
subst 7970 7966 7925 8119 8121
spec 7264 7786 7265
subst 7921 7967 7926 8122 8123
subst 7921 7926 7891 7965 8124
refl 7917
law 8126
subst 7920 7916 7891 8125 8127
+ 7139 1
+ 1004 7262
= 8129 8130
spec 7243 7099 7244
spec 8131 7786 8132
subst 7889 7917 7892 8128 8133
subst 7889 7892 7859 7915 8134
refl 7885
law 8136
subst 7888 7884 7859 8135 8137
+ 7140 1
+ 1004 8129
= 8139 8140
spec 7243 7100 7244
spec 8141 7786 8142
subst 7857 7885 7860 8138 8143
subst 7857 7860 7827 7883 8144
refl 7853
law 8146
subst 7856 7852 7827 8145 8147
+ 7141 1
+ 1004 8139
= 8149 8150
spec 7243 7101 7244
spec 8151 7786 8152
subst 7825 7853 7828 8148 8153
subst 7825 7828 7795 7851 8154
refl 7821
law 8156
subst 7824 7820 7795 8155 8157
+ 7788 1
+ 1004 8149
= 8159 8160
spec 7243 7102 7244
spec 8161 7786 8162
subst 7793 7821 7796 8158 8163
subst 7793 7796 7107 7819 8164
+ 7103 7089
+ 7788 7093
= 8167 8159
= 7093 1
+ 51 7110
+ 51 8170
* 8171 17
* 8171 112
= 8173 1
* 8170 17
+ 7302 8175
* 8170 112
+ 7305 8177
= 8178 1
+ 17 8175
+ 112 8177
= 8181 113
= 8177 1
* 7110 17
+ 7302 8184
* 7110 112
+ 7305 8186
= 8187 1
+ 17 8184
+ 112 8186
= 8190 113
= 8186 1
+ 7302 7302
+ 7305 7305
= 8194 1
+ 17 7302
+ 112 7305
= 8197 113
refl 8196
law 8199
subst 8198 7302 17 7396 8200
+ 1 7305
= 8194 8202
refl 8193
law 8204
subst 8203 7302 17 7396 8205
subst 8195 8196 7784 8201 8206
spec 7429 17 7435
subst 8192 8193 7784 8207 8208
refl 8189
law 8210
subst 8191 8184 7784 8209 8211
+ 1 8186
= 8187 8213
refl 8185
law 8215
subst 8214 7302 17 7396 8216
subst 8188 8189 7785 8212 8217
* 8170 1
+ 55 7427
= 8219 8220
spec 7433 7110 7434
spec 8221 17 8222
subst 8183 8185 7785 8218 8223
refl 8180
law 8225
subst 8182 8175 7785 8224 8226
+ 1 8177
= 8178 8228
refl 8176
law 8230
subst 8229 7302 17 7396 8231
subst 8179 8180 7786 8227 8232
* 8171 1
+ 55 8219
= 8234 8235
spec 7433 8170 7434
spec 8236 17 8237
subst 8174 8176 7786 8233 8238
= 7093 563
= 2972 1
+ 8170 51
= 8242 1
+ 7110 51
+ 51 8244
= 8245 430
+ 7110 1
+ 51 430
= 8247 8248
spec 5124 51 5125
spec 8249 51 8250
refl 8245
law 8252
subst 8246 8244 8170 8251 8253
+ 8170 1
+ 51 8247
= 8255 8256
spec 5124 7110 5125
spec 8257 51 8258
subst 8243 8245 8171 8254 8259
s 8170
= 1 8242
+ 8170 0
s 8263
= 8264 193
add0 8170
law 8266
refl 8264
law 8268
subst 8265 8263 8170 8267 8269
addS 8170 0
law 8271
subst 8243 8264 8261 8270 8272
refl 8242
law 8274
subst 8262 8242 8261 8273 8275
= 2972 193
= 2920 1
s 7110
= 1 8244
= 8244 1
+ 7110 0
s 8282
= 8283 193
add0 7110
law 8285
refl 8283
law 8287
subst 8284 8282 7110 8286 8288
addS 7110 0
law 8290
subst 8281 8283 8279 8289 8291
refl 8244
law 8293
subst 8280 8244 8279 8292 8294
= 2920 193
refl 2920
law 8297
subst 8296 356 7110 7750 8298
subst 8278 8279 8244 8295 8299
subst 8278 8244 8170 8251 8300
refl 2972
law 8302
subst 8277 2920 8170 8301 8303
subst 8241 8261 8242 8276 8304
subst 8241 8242 8171 8260 8305
refl 7089
law 8307
subst 8240 2972 8171 8306 8308
subst 8169 8172 7786 8239 8309
refl 8166
law 8311
subst 8168 7089 7786 8310 8312
+ 1 7093
= 7094 8314
* 7097 8171
* 7114 8171
= 8317 1
+ 7099 7099
+ 7116 7116
= 8320 1
+ 7098 7099
+ 7096 8322
+ 7115 7116
+ 1004 8324
= 8325 7152
= 8324 1
+ 7097 7099
+ 7096 8328
+ 7114 7116
+ 1004 8330
= 8331 7152
spec 7239 7099 7245
refl 8329
law 8334
subst 8332 8328 7101 8333 8335
spec 7254 7099 7255
subst 8327 8329 7102 8336 8337
refl 8323
law 8339
subst 8326 8322 7102 8338 8340
spec 7264 7099 7265
subst 8321 8323 7103 8341 8342
* 7096 8171
+ 8344 8344
* 1004 8171
+ 8346 8346
= 8347 1
+ 7099 8344
+ 7116 8346
= 8350 7262
= 8346 1
* 7096 51
* 7096 8170
+ 8353 8354
* 1004 51
* 1004 8170
+ 8356 8357
= 8358 1
+ 7096 8354
+ 1004 8357
= 8361 7152
= 8357 1
* 7096 7110
+ 8353 8364
* 1004 7110
+ 8356 8366
= 8367 1
+ 7096 8364
+ 1004 8366
= 8370 7152
= 8366 1
+ 8353 8353
+ 8356 8356
= 8374 1
+ 7096 8353
+ 1004 8356
= 8377 7152
spec 53 7096 3968
refl 8376
law 8380
subst 8378 8353 7096 8379 8381
+ 1 8356
= 8374 8383
refl 8373
law 8385
subst 8384 8353 7096 8379 8386
subst 8375 8376 7097 8382 8387
* 1004 430
* 1004 1
+ 8356 8390
= 8389 8391
* 7155 8
* 7155 5
* 7155 1
+ 8394 8395
= 8393 8396
all 8397
spec 74 7096 3968
spec 8398 51 8399
spec 8392 51 8400
subst 8372 8373 7097 8388 8401
refl 8369
law 8403
subst 8371 8364 7097 8402 8404
+ 1 8366
= 8367 8406
refl 8365
law 8408
subst 8407 8353 7096 8379 8409
subst 8368 8369 7098 8405 8410
spec 8392 7110 8400
subst 8363 8365 7098 8411 8412
refl 8360
law 8414
subst 8362 8354 7098 8413 8415
+ 1 8357
= 8358 8417
refl 8355
law 8419
subst 8418 8353 7096 8379 8420
subst 8359 8360 7099 8416 8421
spec 8392 8170 8400
subst 8352 8355 7099 8422 8423
refl 8349
law 8425
subst 8351 8344 7099 8424 8426
+ 1 8346
= 8347 8428
refl 8345
law 8430
subst 8429 8344 7099 8424 8431
subst 8348 8349 8319 8427 8432
* 7114 1
+ 8390 8390
= 8434 8435
* 7240 1
+ 8395 59
= 8437 8438
all 8439
spec 80 7096 3968
spec 8440 7096 8441
spec 8436 8171 8442
subst 8318 8345 8319 8433 8443
subst 8318 8319 7103 8343 8444
* 7097 2972
* 7114 2972
= 8447 8434
refl 8446
law 8449
subst 8448 2972 8171 8306 8450
* 1 2972
= 6634 8452
= 3775 1
= 3775 563
refl 3974
law 8456
subst 8455 3973 7443 7754 8457
subst 8454 7483 7097 7524 8458
subst 8453 3974 7097 8459 7027
subst 7022 8446 8316 8451 8460
subst 7022 8316 7103 8445 8461
refl 7090
law 8463
subst 8315 6666 7103 8462 8464
subst 7095 8166 7787 8313 8465
subst 7095 7787 7107 8165 8466
subst 7095 7107 7086 7783 8467
mp 7091 7092 8468
intro 8469
mp 7067 7088 8470
= 7086 6658
imp 7109 7080
spec 110 7086 3968
spec 8473 6658 8474
= 1 3780
= 3780 1
* 5082 1
* 356 8478
* 5087 5
* 356 8480
* 356 1
= 8481 8482
* 356 5087
s 8484
+ 8485 1
= 8486 5087
imp 8487 89
all 8488
imp 8489 89
imp 8490 191
+ 5087 1
= 8492 8484
imp 8493 89
all 8494
imp 8495 89
+ 516 51
+ 8497 112
* 356 8497
= 8498 8499
+ 1412 51
* 356 8501
= 169 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 1126
all 8507
all 8508
s 2453
* 8510 5
s 8511
= 1130 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 240
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
imp 8525 89
imp 8509 8526
imp 8527 89
imp 8528 89
imp 372 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
= 169 8501
imp 8538 89
all 8539
imp 8540 89
imp 8541 1126
all 8542
all 8543
s 2452
* 8545 5
s 8546
= 239 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 127
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 89
imp 8544 8561
imp 8562 89
imp 8563 89
imp 372 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 1851
imp 8573 89
imp 8574 89
imp 8537 8575
imp 8576 89
imp 8577 89
imp 8500 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8496 8592
imp 8593 89
imp 8491 8594
imp 8595 89
s 2450
+ 8597 1
= 8598 2448
imp 8599 89
all 8600
imp 8601 89
imp 8602 1694
+ 2448 1
= 8604 2450
imp 8605 89
all 8606
imp 8607 89
+ 2461 112
= 8609 2462
+ 1441 51
* 356 8611
= 169 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 1126
all 8617
all 8618
+ 1449 51
* 356 8620
s 8621
* 8622 5
s 8623
= 1130 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 240
= 17 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
imp 8637 89
imp 8619 8638
imp 8639 89
imp 8640 89
imp 372 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
= 169 8611
imp 8650 89
all 8651
imp 8652 89
imp 8653 1126
all 8654
all 8655
s 8620
* 8657 5
s 8658
= 239 8659
imp 8660 89
all 8661
imp 8662 89
* 1 8659
+ 8664 127
= 17 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8663 8670
imp 8671 89
imp 8672 89
imp 8656 8673
imp 8674 89
imp 8675 89
imp 372 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 1777
imp 8685 89
imp 8686 89
imp 8649 8687
imp 8688 89
imp 8689 89
imp 8610 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8608 8704
imp 8705 89
imp 8603 8706
imp 8707 89
+ 2369 1
= 8709 377
imp 8710 89
all 8711
imp 8712 89
imp 8713 191
= 1397 2368
imp 8715 89
all 8716
imp 8717 89
= 1402 2380
* 356 1441
= 169 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 1126
all 8725
all 8726
* 356 1449
s 8728
* 8729 5
s 8730
= 1130 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 240
= 17 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
imp 8744 89
imp 8727 8745
imp 8746 89
imp 8747 89
imp 372 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 1477 1851
imp 8757 89
imp 8758 89
imp 8756 8759
imp 8760 89
imp 8761 89
imp 8719 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8718 8776
imp 8777 89
imp 8714 8778
imp 8779 89
* 7056 1
= 8480 8781
imp 8780 8782
imp 8708 8783
+ 464 51
* 356 8785
s 8786
+ 8787 1
= 8788 8785
imp 8789 89
all 8790
imp 8791 89
imp 8792 1694
+ 8785 1
= 8794 8786
imp 8795 89
all 8796
imp 8797 89
+ 1106 51
+ 8799 112
* 356 8799
= 8800 8801
+ 1404 51
* 356 8803
= 169 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 1126
all 8809
all 8810
s 8502
* 8812 5
s 8813
= 1130 8814
imp 8815 89
all 8816
imp 8817 89
* 1 8814
+ 8819 240
= 17 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8818 8825
imp 8826 89
imp 8827 89
imp 8811 8828
imp 8829 89
imp 8830 89
imp 372 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
= 169 8803
imp 8840 89
all 8841
imp 8842 89
imp 8843 1126
all 8844
all 8845
s 8501
* 8847 5
s 8848
= 239 8849
imp 8850 89
all 8851
imp 8852 89
* 1 8849
+ 8854 127
= 17 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8853 8860
imp 8861 89
imp 8862 89
imp 8846 8863
imp 8864 89
imp 8865 89
imp 372 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 1777
imp 8875 89
imp 8876 89
imp 8839 8877
imp 8878 89
imp 8879 89
imp 8802 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8798 8894
imp 8895 89
imp 8793 8896
imp 8897 89
+ 4346 1
= 8899 464
imp 8900 89
all 8901
imp 8902 89
imp 8903 191
= 6998 4345
imp 8905 89
all 8906
imp 8907 89
+ 1106 112
* 356 1106
= 8909 8910
* 356 1404
= 169 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 1126
all 8917
all 8918
s 3325
* 8920 5
s 8921
= 1130 8922
imp 8923 89
all 8924
imp 8925 89
* 1 8922
+ 8927 240
= 17 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8926 8933
imp 8934 89
imp 8935 89
imp 8919 8936
imp 8937 89
imp 8938 89
imp 372 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
= 239 1415
imp 8948 89
all 8949
imp 8950 89
+ 1420 127
= 17 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8951 8957
imp 8958 89
imp 8959 89
imp 1411 8960
imp 8961 89
imp 8962 89
imp 372 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 1851
imp 8972 89
imp 8973 89
imp 8947 8974
imp 8975 89
imp 8976 89
imp 8911 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8908 8991
imp 8992 89
imp 8904 8993
imp 8994 89
* 2448 5
* 7069 1
= 8996 8997
imp 8995 8998
imp 8898 8999
all 9000
spec 2688 127 3968
spec 9001 1 9002
spec 8784 17 9003
subst 5088 5082 3998 5086 5104
subst 5081 3998 5082 9005 5106
subst 4805 238 5082 9006 3968
mp 8596 9004 9007
mp 3407 9008 3968
refl 8479
law 9010
subst 8483 8478 7085 9009 9011
* 1 127
+ 9013 9013
+ 1 9014
+ 1 9015
= 1 8481
= 8481 1
+ 1 9013
* 7110 9019
+ 5 1035
* 7110 9021
= 9022 1
+ 9019 9019
+ 9021 9021
= 9025 1
+ 9013 9019
+ 1 9027
+ 1035 9021
+ 5 9029
= 9030 8
+ 1035 8
+ 1035 1
+ 5 9033
= 9032 9034
* 17 377
+ 9036 8
+ 9036 1
+ 5 9038
= 9037 9039
all 9040
spec 34 9013 3968
spec 9041 1 9042
spec 9035 9013 9043
refl 9028
law 9045
subst 9031 9027 9015 9044 9046
+ 9021 1
= 9048 9034
spec 23 1 3968
spec 22 9013 9050
spec 9049 9019 9051
subst 9026 9028 9016 9047 9052
* 51 9019
+ 9054 9054
* 51 9021
+ 9056 9056
= 9057 1
+ 9019 9054
+ 9021 9056
= 9060 9048
= 9056 1
* 51 9013
+ 55 9063
* 51 1035
+ 358 9065
= 9066 1
+ 1 9063
+ 5 9065
= 9069 8
spec 56 9013 3968
refl 9068
law 9072
subst 9070 9063 9013 9071 9073
+ 1 9065
= 9066 9075
spec 56 1 3968
refl 9064
law 9078
subst 9076 55 1 9077 9079
subst 9067 9068 9019 9074 9080
spec 7364 1 7365
spec 7363 9013 9082
subst 9062 9064 9019 9081 9083
refl 9059
law 9085
subst 9061 9054 9019 9084 9086
+ 1 9056
= 9057 9088
refl 9055
law 9090
subst 9089 9054 9019 9084 9091
subst 9058 9059 9024 9087 9092
spec 7429 9019 7435
subst 9023 9055 9024 9093 9094
subst 9023 9024 9016 9053 9095
* 7110 8478
* 7110 8480
= 9098 7427
= 8480 1
* 3998 1
* 3803 5
= 9102 1
* 127 1
+ 55 9104
* 240 5
+ 358 9106
= 9107 1
+ 1 9104
+ 5 9106
= 9110 8
spec 7500 1 7501
refl 9109
law 9113
subst 9111 9104 9013 9112 9114
+ 1 9106
= 9107 9116
refl 9105
law 9118
subst 9117 55 1 9077 9119
subst 9108 9109 9019 9115 9120
* 3803 1
+ 55 7498
= 9122 9123
spec 7433 127 7434
spec 9124 1 9125
subst 9103 9105 9019 9121 9126
= 8480 64
refl 8478
law 9129
subst 9128 5082 3998 5086 9130
subst 9100 9101 9019 9127 9131
refl 9097
law 9133
subst 9099 8478 9019 9132 9134
* 1 8480
= 8481 9136
subst 9137 356 7110 7750 9011
subst 9018 9097 9020 9135 9138
subst 9018 9020 9016 9096 9139
subst 9017 8479 9016 9140 9011
+ 51 7587
* 9142 1
+ 51 7589
* 9144 5
= 9145 1
* 7587 1
+ 55 9147
* 7589 5
+ 358 9149
= 9150 1
+ 1 9147
+ 5 9149
= 9153 8
= 9149 1
* 7443 1
+ 55 9156
* 7449 5
+ 358 9158
= 9159 1
+ 1 9156
+ 5 9158
= 9162 8
= 9158 1
+ 9104 9104
+ 9106 9106
= 9166 1
+ 9013 9104
+ 1035 9106
= 9169 9033
refl 9168
law 9171
subst 9170 9104 9013 9112 9172
= 9166 9116
refl 9165
law 9175
subst 9174 9104 9013 9112 9176
subst 9167 9168 9014 9173 9177
spec 7514 1 7522
subst 9164 9165 9014 9178 9179
refl 9161
law 9181
subst 9163 9156 9014 9180 9182
+ 1 9158
= 9159 9184
refl 9157
law 9186
subst 9185 55 1 9077 9187
subst 9160 9161 9015 9183 9188
* 7589 1
+ 55 7512
= 9190 9191
spec 7433 7443 7434
spec 9192 1 9193
subst 9155 9157 9015 9189 9194
refl 9152
law 9196
subst 9154 9147 9015 9195 9197
+ 1 9149
= 9150 9199
refl 9148
law 9201
subst 9200 55 1 9077 9202
subst 9151 9152 9016 9198 9203
* 9144 1
+ 55 9190
= 9205 9206
spec 7433 7587 7434
spec 9207 1 9208
subst 9146 9148 9016 9204 9209
= 3780 64
= 3443 1
* 7110 3998
* 7110 3803
= 9214 1
+ 3998 3998
+ 3803 3803
= 9217 1
+ 51 7719
+ 240 3803
+ 51 9220
= 9221 430
refl 9219
law 9223
subst 9222 7719 7587 7720 9224
spec 5121 3998 5126
subst 9218 9219 9142 9225 9226
* 51 3998
+ 9228 9228
* 51 3803
+ 9230 9230
= 9231 1
+ 3998 9228
+ 3803 9230
= 9234 4884
= 9230 1
+ 7650 7660
+ 7650 7662
= 9238 1
+ 51 7660
+ 51 7662
= 9241 430
refl 9240
law 9243
subst 9242 7660 127 7668 9244
= 9238 7672
refl 9237
law 9247
subst 9246 7650 51 7689 9248
subst 9239 9240 3998 9245 9249
spec 7696 127 7697
subst 9236 9237 3998 9250 9251
refl 9233
law 9253
subst 9235 9228 3998 9252 9254
+ 1 9230
= 9231 9256
refl 9229
law 9258
subst 9257 9228 3998 9252 9259
subst 9232 9233 9216 9255 9260
spec 7429 3998 7435
subst 9215 9229 9216 9261 9262
subst 9215 9216 9142 9227 9263
* 7110 238
* 7110 241
= 9266 7427
refl 9265
law 9268
subst 9267 238 3998 5106 9269
* 1 241
= 3443 9271
refl 6657
law 9273
subst 9272 356 7110 7750 9274
subst 9212 9265 9213 9270 9275
subst 9212 9213 9142 9264 9276
refl 6658
law 9278
subst 9211 6657 9142 9277 9279
subst 8477 9143 9016 9210 9280
subst 8477 9016 8479 9141 9281
subst 8477 8479 7086 9012 9282
subst 8476 6658 7086 9283 9279
mp 8472 8475 9284
mp 7063 8471 9285
mp 6639 7054 9286
mp 6639 7031 9287
intro 9288
intro 9289
intro 9290
intro 9291
intro 9292
gen 9293
gen 9294
gen 9295
gen 9296
gen 9297
mp 3794 6633 9298
intro 9299
* 2763 17
= 8 9301
imp 9302 89
all 9303
imp 9304 89
= 1 17
+ 2973 1
= 9307 1075
imp 9308 89
all 9309
imp 9310 89
+ 1080 2972
= 17 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
imp 9319 89
imp 3754 9320
imp 9321 89
imp 9322 89
imp 372 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 3754 1089
imp 9332 89
imp 9333 89
imp 372 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 6696
imp 4746 9343
imp 9342 104
imp 3765 9345
all 9346
spec 6843 51 6844
spec 9347 5 9348
spec 9344 2972 9349
mp 3765 9350 3968
spec 1100 2972 3968
mp 9331 9351 9352
refl 5
law 9354
subst 9306 5 2972 9353 9355
= 3110 3766
imp 9357 89
all 9358
imp 9359 89
= 1 5
spec 2863 1 3968
mp 2861 9362 3968
refl 1
law 9364
subst 9361 1 356 9363 9365
+ 2972 0
* 2763 356
= 9367 9368
= 3110 9368
imp 9370 89
spec 9371 0 3968
= 9367 1
= 1 9368
= 9368 1
* 7110 7110
= 9376 1
+ 7110 7110
spec 8249 7110 8250
* 51 7110
+ 9380 9380
= 9381 1
+ 7110 9380
= 9383 8247
= 9380 1
+ 7650 7650
= 9386 1
+ 51 7650
= 9388 430
refl 9388
law 9390
subst 9389 7650 51 7689 9391
+ 1 7650
= 9386 9393
refl 9386
law 9395
subst 9394 7650 51 7689 9396
subst 9387 9388 7110 9392 9397
spec 7696 51 7697
subst 9385 9386 7110 9398 9399
refl 9383
law 9401
subst 9384 9380 7110 9400 9402
+ 1 9380
= 9381 9404
refl 9381
law 9406
subst 9405 9380 7110 9400 9407
subst 9382 9383 9378 9403 9408
spec 7429 7110 7435
subst 9377 9381 9378 9409 9410
subst 9377 9378 8171 9379 9411
* 7110 356
= 9413 7427
refl 9413
law 9415
subst 9414 356 7110 7750 9416
* 1 356
= 9368 9418
= 2763 1
* 7110 51
= 9421 1
spec 7429 51 7435
subst 9422 9386 7110 9398 9423
= 2763 52
refl 2763
law 9426
subst 9425 356 7110 7750 9427
subst 9420 9421 7110 9424 9428
refl 9368
law 9430
subst 9419 2763 7110 9429 9431
subst 9375 9413 9376 9417 9432
subst 9375 9376 8171 9412 9433
subst 9374 9368 8171 9434 9431
+ 8171 0
add0 8171
law 9437
+ 1 0
= 9367 9439
refl 9367
law 9441
subst 9440 2972 8171 8306 9442
subst 9373 9436 8171 9438 9443
subst 9373 8171 9368 9435 9444
mp 9369 9372 9445
intro 9446
subst 9360 356 1 9366 9447
subst 9305 2972 5 9356 9448
intro 9449
intro 9450
gen 9451
gen 9452
mp 3774 9300 9453
intro 9454
= 401 146
imp 9456 89
all 9457
imp 9458 89
* 5 112
= 239 9460
imp 9461 89
all 9462
imp 9463 89
+ 2972 5
* 356 9465
s 9466
+ 9467 1
= 9468 9465
imp 9469 89
all 9470
imp 9471 89
imp 9472 1694
+ 9465 1
= 9474 9466
imp 9475 89
all 9476
imp 9477 89
+ 2972 127
+ 9479 112
* 356 9479
= 9480 9481
= 169 3626
imp 9483 89
all 9484
imp 9485 89
imp 9486 1126
all 9487
all 9488
* 356 3562
s 9490
* 9491 5
s 9492
= 1130 9493
imp 9494 89
all 9495
imp 9496 89
* 1 9493
+ 9498 240
= 17 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9497 9504
imp 9505 89
imp 9506 89
imp 9489 9507
imp 9508 89
imp 9509 89
imp 372 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
= 169 3625
imp 9519 89
all 9520
imp 9521 89
imp 9522 1126
all 9523
all 9524
s 3562
* 9526 5
s 9527
= 239 9528
imp 9529 89
all 9530
imp 9531 89
* 1 9528
+ 9533 127
= 17 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9532 9539
imp 9540 89
imp 9541 89
imp 9525 9542
imp 9543 89
imp 9544 89
imp 372 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 1777
imp 9554 89
imp 9555 89
imp 9518 9556
imp 9557 89
imp 9558 89
imp 9482 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9478 9573
imp 9574 89
imp 9473 9575
imp 9576 89
= 169 3570
imp 9578 89
all 9579
imp 9580 89
imp 9581 3253
all 9582
all 9583
s 3115
* 9585 5
s 9586
= 1130 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 240
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
imp 9600 89
imp 9584 9601
imp 9602 89
imp 9603 89
imp 372 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
= 169 3612
imp 9613 89
all 9614
imp 9615 89
imp 9616 3253
all 9617
all 9618
s 9479
* 9620 5
s 9621
= 3284 9622
imp 9623 89
all 9624
imp 9625 89
* 1 9622
+ 9627 377
= 17 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9626 9633
imp 9634 89
imp 9635 89
imp 9619 9636
imp 9637 89
imp 9638 89
imp 372 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
+ 2972 17
* 356 9648
s 9649
+ 9650 1
= 9651 9648
imp 9652 89
all 9653
imp 9654 89
imp 9655 191
+ 9648 1
= 9657 9649
imp 9658 89
all 9659
imp 9660 89
+ 3570 112
* 356 3570
= 9662 9663
+ 2972 1106
* 356 9665
= 169 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 1126
all 9671
all 9672
+ 2972 516
* 356 9674
s 9675
* 9676 5
s 9677
= 1130 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 240
= 17 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
imp 9691 89
imp 9673 9692
imp 9693 89
imp 9694 89
imp 372 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
= 169 9665
imp 9704 89
all 9705
imp 9706 89
imp 9707 1126
all 9708
all 9709
s 9674
* 9711 5
s 9712
= 239 9713
imp 9714 89
all 9715
imp 9716 89
* 1 9713
+ 9718 127
= 17 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 9717 9724
imp 9725 89
imp 9726 89
imp 9710 9727
imp 9728 89
imp 9729 89
imp 372 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 1851
imp 9739 89
imp 9740 89
imp 9703 9741
imp 9742 89
imp 9743 89
imp 9664 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9661 9758
imp 9759 89
imp 9656 9760
imp 9761 89
* 9648 5
= 239 9763
imp 9764 89
all 9765
imp 9766 89
imp 9762 9767
imp 9647 9768
spec 3722 1 3968
spec 3721 17 9770
spec 9769 5 9771
= 1 9465
refl 3110
law 9774
subst 9773 3110 112 3968 9775
subst 4320 112 3110 9776 3968
mp 9612 9772 9777
subst 4397 112 3110 9776 3968
mp 9577 9778 9779
subst 9464 3110 112 3968 9780
mp 9459 3968 9781
intro 9782
gen 9783
mp 3726 3968 9784
intro 9785
dne 9786
intro 9787
intro 9788
intro 9789
gen 9790
gen 9791
gen 9792
mp 3751 9455 9793
intro 9794
+ 2972 1166
= 169 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 3253
all 9801
all 9802
+ 2972 241
s 9804
* 9805 5
s 9806
= 239 9807
imp 9808 89
all 9809
imp 9810 89
* 1 9807
+ 9812 127
= 17 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9811 9818
imp 9819 89
imp 9820 89
imp 9803 9821
imp 9822 89
imp 9823 89
imp 372 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
+ 2972 261
* 356 9833
s 9834
+ 9835 1
= 9836 9833
imp 9837 89
all 9838
imp 9839 89
imp 9840 191
+ 9833 1
= 9842 9834
imp 9843 89
all 9844
imp 9845 89
+ 2972 459
+ 9847 112
* 356 9847
= 9848 9849
+ 2972 1709
* 356 9851
= 169 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 1126
all 9857
all 9858
+ 2972 1336
* 356 9860
s 9861
* 9862 5
s 9863
= 1130 9864
imp 9865 89
all 9866
imp 9867 89
* 1 9864
+ 9869 240
= 17 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9868 9875
imp 9876 89
imp 9877 89
imp 9859 9878
imp 9879 89
imp 9880 89
imp 372 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
= 169 9851
imp 9890 89
all 9891
imp 9892 89
imp 9893 1126
all 9894
all 9895
s 9860
* 9897 5
s 9898
= 239 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 127
= 17 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 89
imp 9896 9913
imp 9914 89
imp 9915 89
imp 372 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 1851
imp 9925 89
imp 9926 89
imp 9889 9927
imp 9928 89
imp 9929 89
imp 9850 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9846 9944
imp 9945 89
imp 9841 9946
imp 9947 89
* 9833 5
= 169 9949
imp 9950 89
all 9951
imp 9952 89
imp 9948 9953
imp 9832 9954
all 9955
all 9956
imp 3722 9957
all 9958
= 169 9367
imp 9960 89
all 9961
imp 9962 89
imp 9963 3253
all 9964
all 9965
s 9367
* 9967 5
s 9968
= 239 9969
imp 9970 89
all 9971
imp 9972 89
* 1 9969
+ 9974 127
= 17 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9973 9980
imp 9981 89
imp 9982 89
imp 9966 9983
imp 9984 89
imp 9985 89
imp 372 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
* 356 9367
s 9995
+ 9996 1
= 9997 9367
imp 9998 89
all 9999
imp 10000 89
imp 10001 191
+ 9367 1
= 10003 9995
imp 10004 89
all 10005
imp 10006 89
+ 9367 112
= 10008 9995
= 169 9995
imp 10010 89
all 10011
imp 10012 89
imp 10013 1126
all 10014
all 10015
* 9996 5
s 10017
= 1130 10018
imp 10019 89
all 10020
imp 10021 89
* 1 10018
+ 10023 240
= 17 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10022 10029
imp 10030 89
imp 10031 89
imp 10016 10032
imp 10033 89
imp 10034 89
imp 372 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 9963 1126
all 10044
all 10045
imp 10046 9983
imp 10047 89
imp 10048 89
imp 372 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 1851
imp 10058 89
imp 10059 89
imp 10043 10060
imp 10061 89
imp 10062 89
imp 10009 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10007 10077
imp 10078 89
imp 10002 10079
imp 10080 89
* 9367 5
= 169 10082
imp 10083 89
all 10084
imp 10085 89
imp 10081 10086
imp 9994 10087
all 10088
all 10089
ind 3722
* 5 17
= 401 10092
imp 10093 89
all 10094
imp 10095 89
= 1 9367
subst 10097 9367 8171 9444 9442
subst 8241 8171 9367 10098 8306
= 1130 3159
imp 10100 89
all 10101
imp 10102 89
+ 3164 240
= 17 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10103 10109
imp 10110 89
imp 10111 89
imp 3256 10112
imp 10113 89
imp 10114 89
imp 372 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
= 401 3034
imp 10124 89
all 10125
imp 10126 89
imp 3208 10127
imp 10123 10128
spec 3274 5 3968
spec 10129 1 10130
= 1 2972
subst 10132 2972 8171 8306 8303
subst 9373 8171 2972 10133 9444
subst 4778 9367 2972 10134 3968
mp 3267 10131 10135
subst 4805 9367 2972 10134 3968
mp 3208 10136 10137
subst 10096 2972 9367 10099 10138
intro 10139
intro 10140
gen 10141
gen 10142
mp 10090 10091 10143
= 169 9674
imp 10145 89
all 10146
imp 10147 89
imp 10148 3253
all 10149
all 10150
s 3612
* 10152 5
s 10153
= 401 10154
imp 10155 89
all 10156
imp 10157 89
* 1 10154
+ 10159 112
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10158 10165
imp 10166 89
imp 10167 89
imp 10151 10168
imp 10169 89
imp 10170 89
imp 372 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
spec 4867 9648 4868
+ 2972 238
* 10183 17
= 401 10184
imp 10185 89
all 10186
imp 10187 89
s 9663
+ 10189 1
= 10190 3570
imp 10191 89
all 10192
imp 10193 89
imp 10194 191
+ 3570 1
= 10196 9663
imp 10197 89
all 10198
imp 10199 89
+ 9674 112
= 10201 9675
+ 2972 1412
* 356 10203
= 169 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 1126
all 10209
all 10210
s 3617
* 10212 5
s 10213
= 1130 10214
imp 10215 89
all 10216
imp 10217 89
* 1 10214
+ 10219 240
= 17 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10218 10225
imp 10226 89
imp 10227 89
imp 10211 10228
imp 10229 89
imp 10230 89
imp 372 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
= 169 10203
imp 10240 89
all 10241
imp 10242 89
imp 10243 1126
all 10244
all 10245
s 3616
* 10247 5
s 10248
= 239 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 127
= 17 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
imp 10262 89
imp 10246 10263
imp 10264 89
imp 10265 89
imp 372 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 1851
imp 10275 89
imp 10276 89
imp 10239 10277
imp 10278 89
imp 10279 89
imp 10202 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10200 10294
imp 10295 89
imp 10195 10296
imp 10297 89
imp 10298 89
all 10299
s 3614
+ 10301 1
= 10302 17
imp 10303 89
all 10304
imp 10305 89
imp 10306 191
= 25 3614
imp 10308 89
all 10309
imp 10310 89
= 1326 3626
+ 2972 1441
* 356 10313
= 169 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 1126
all 10319
all 10320
+ 2972 1449
* 356 10322
s 10323
* 10324 5
s 10325
= 1130 10326
imp 10327 89
all 10328
imp 10329 89
* 1 10326
+ 10331 240
= 17 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10330 10337
imp 10338 89
imp 10339 89
imp 10321 10340
imp 10341 89
imp 10342 89
imp 372 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 1968
imp 10352 89
imp 10353 89
imp 10312 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10311 10368
imp 10369 89
imp 10307 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
spec 2274 3599 3968
spec 10375 3115 10376
* 9804 112
= 239 10378
imp 10379 89
all 10380
imp 10381 89
* 5 127
= 1130 10383
imp 10384 89
all 10385
imp 10386 89
= 3571 1
+ 51 5078
+ 51 10389
+ 51 10390
= 1 9804
= 9804 1
+ 8171 3998
+ 8171 3803
= 10395 1
+ 8170 3998
+ 51 10397
+ 8170 3803
+ 51 10399
= 10400 430
= 10399 1
+ 7110 3998
+ 51 10403
+ 7110 3803
+ 51 10405
= 10406 430
spec 8249 3998 8250
refl 10404
law 10409
subst 10407 10403 10389 10408 10410
spec 8257 3998 8258
subst 10402 10404 10390 10411 10412
refl 10398
law 10414
subst 10401 10397 10390 10413 10415
+ 8171 1
+ 51 8255
= 10417 10418
spec 5124 8170 5125
spec 10419 3998 10420
subst 10396 10398 10391 10416 10421
+ 8171 238
+ 8171 241
= 10424 10417
refl 10423
law 10426
subst 10425 238 3998 5106 10427
+ 1 241
= 9804 10429
refl 10183
law 10431
subst 10430 2972 8171 8306 10432
subst 10393 10423 10394 10428 10433
subst 10393 10394 10391 10422 10434
subst 10392 10183 10391 10435 10432
+ 10390 51
+ 51 3803
+ 51 10438
+ 51 10439
+ 10440 51
= 10441 1
+ 10389 51
+ 51 10443
+ 10439 51
+ 51 10445
= 10446 430
= 10445 1
+ 5078 51
+ 51 10449
+ 10438 51
+ 51 10451
= 10452 430
= 10451 1
+ 51 5111
+ 51 5112
= 10456 430
refl 10455
law 10458
subst 10457 5111 5078 5128 10459
+ 10438 1
+ 51 4884
= 10461 10462
spec 5124 3998 5125
spec 10463 51 10464
subst 10454 10455 10389 10460 10465
refl 10450
law 10467
subst 10453 10449 10389 10466 10468
+ 10439 1
+ 51 10461
= 10470 10471
spec 5124 5078 5125
spec 10472 51 10473
subst 10448 10450 10390 10469 10474
refl 10444
law 10476
subst 10447 10443 10390 10475 10477
+ 10440 1
+ 51 10470
= 10479 10480
spec 5124 10389 5125
spec 10481 51 10482
subst 10442 10444 10391 10478 10483
s 10390
= 1 10441
+ 10390 0
s 10487
+ 10440 0
s 10489
= 10490 193
add0 10390
law 10492
refl 10488
law 10494
subst 10491 10487 10390 10493 10495
addS 10390 0
law 10497
subst 10442 10488 10485 10496 10498
refl 10437
law 10500
subst 10486 10437 10485 10499 10501
= 3571 193
= 3570 1
+ 8171 127
+ 8171 240
= 10506 1
+ 8170 127
+ 51 10508
+ 8170 240
+ 51 10510
= 10511 430
= 10510 1
+ 7110 127
+ 51 10514
+ 7110 240
+ 51 10516
= 10517 430
spec 8249 127 8250
refl 10515
law 10520
subst 10518 10514 5078 10519 10521
spec 8257 127 8258
subst 10513 10515 10389 10522 10523
refl 10509
law 10525
subst 10512 10508 10389 10524 10526
spec 10419 127 10420
subst 10507 10509 10390 10527 10528
= 3570 5083
refl 9479
law 10531
subst 10530 2972 8171 8306 10532
subst 10504 10505 10390 10529 10533
refl 9620
law 10535
subst 10503 9479 10390 10534 10536
subst 10388 10485 10437 10502 10537
subst 10388 10437 10391 10484 10538
subst 10388 10391 10183 10436 10539
* 3570 5
= 169 10541
imp 10542 89
all 10543
imp 10544 89
* 356 3571
s 10546
+ 10547 1
= 10548 3571
imp 10549 89
all 10550
imp 10551 89
imp 10552 2276
+ 3571 1
= 10554 10546
imp 10555 89
all 10556
imp 10557 89
+ 9711 112
* 356 9711
= 10559 10560
s 10203
* 356 10562
= 169 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 1126
all 10568
all 10569
* 356 10247
s 10571
* 10572 5
s 10573
= 1130 10574
imp 10575 89
all 10576
imp 10577 89
* 1 10574
+ 10579 240
= 17 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10578 10585
imp 10586 89
imp 10587 89
imp 10570 10588
imp 10589 89
imp 10590 89
imp 372 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
= 169 10562
imp 10600 89
all 10601
imp 10602 89
imp 10603 1126
all 10604
all 10605
s 10247
* 10607 5
s 10608
= 239 10609
imp 10610 89
all 10611
imp 10612 89
* 1 10609
+ 10614 127
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10613 10620
imp 10621 89
imp 10622 89
imp 10606 10623
imp 10624 89
imp 10625 89
imp 372 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 2283
imp 10635 89
imp 10636 89
imp 10599 10637
imp 10638 89
imp 10639 89
imp 10561 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10558 10654
imp 10655 89
imp 10553 10656
imp 10657 89
= 169 3662
imp 10659 89
all 10660
imp 10661 89
imp 10662 3253
all 10663
all 10664
s 9526
* 10666 5
s 10667
= 3284 10668
imp 10669 89
all 10670
imp 10671 89
* 1 10668
+ 10673 377
= 17 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10672 10679
imp 10680 89
imp 10681 89
imp 10665 10682
imp 10683 89
imp 10684 89
imp 372 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 9522 3253
all 10694
all 10695
imp 10696 9542
imp 10697 89
imp 10698 89
imp 372 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 9707 3253
all 10708
all 10709
= 1130 9713
imp 10711 89
all 10712
imp 10713 89
+ 9718 240
= 17 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10714 10720
imp 10721 89
imp 10722 89
imp 10710 10723
imp 10724 89
imp 10725 89
imp 372 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
= 10302 3612
imp 10735 89
all 10736
imp 10737 89
imp 10738 1694
+ 3612 1
= 10740 3614
imp 10741 89
all 10742
imp 10743 89
+ 3625 112
= 10745 3626
= 169 10313
imp 10747 89
all 10748
imp 10749 89
imp 10750 1126
all 10751
all 10752
s 10322
* 10754 5
s 10755
= 239 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 127
= 17 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
imp 10769 89
imp 10753 10770
imp 10771 89
imp 10772 89
imp 372 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 1777
imp 10782 89
imp 10783 89
imp 10351 10784
imp 10785 89
imp 10786 89
imp 10746 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10744 10801
imp 10802 89
imp 10739 10803
imp 10804 89
s 9665
= 169 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 3253
all 10811
all 10812
s 9711
* 10814 5
s 10815
= 1390 10816
imp 10817 89
all 10818
imp 10819 89
* 1 10816
+ 10821 464
= 17 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10820 10827
imp 10828 89
imp 10829 89
imp 10813 10830
imp 10831 89
imp 10832 89
imp 372 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
* 356 10152
s 10842
+ 10843 1
= 10844 10152
imp 10845 89
all 10846
imp 10847 89
imp 10848 191
+ 10152 1
= 10850 10842
imp 10851 89
all 10852
imp 10853 89
+ 3662 112
* 356 3662
= 10855 10856
s 10313
* 356 10858
= 169 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 1126
all 10864
all 10865
* 356 10754
s 10867
* 10868 5
s 10869
= 1130 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 240
= 17 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
imp 10883 89
imp 10866 10884
imp 10885 89
imp 10886 89
imp 372 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
= 169 10858
imp 10896 89
all 10897
imp 10898 89
imp 10899 1126
all 10900
all 10901
s 10754
* 10903 5
s 10904
= 239 10905
imp 10906 89
all 10907
imp 10908 89
* 1 10905
+ 10910 127
= 17 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
imp 10918 89
imp 10902 10919
imp 10920 89
imp 10921 89
imp 372 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 1851
imp 10931 89
imp 10932 89
imp 10895 10933
imp 10934 89
imp 10935 89
imp 10857 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10854 10950
imp 10951 89
imp 10849 10952
imp 10953 89
* 3612 17
= 401 10955
imp 10956 89
all 10957
imp 10958 89
= 1130 10153
imp 10960 89
all 10961
imp 10962 89
imp 10959 10963
imp 10954 10964
imp 10841 10965
imp 10805 10966
imp 10734 10967
imp 3658 3253
all 10969
all 10970
= 3284 3664
imp 10972 89
all 10973
imp 10974 89
+ 3669 377
= 17 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 89
imp 10971 10984
imp 10985 89
imp 10986 89
imp 372 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
+ 9491 1
= 10996 3562
imp 10997 89
all 10998
imp 10999 89
imp 11000 2276
+ 3562 1
= 11002 9490
imp 11003 89
all 11004
imp 11005 89
+ 9665 112
= 11007 9666
+ 2972 1404
* 356 11009
= 169 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 1126
all 11015
all 11016
s 10204
* 11018 5
s 11019
= 1130 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 240
= 17 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
imp 11033 89
imp 11017 11034
imp 11035 89
imp 11036 89
imp 372 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
= 169 11009
imp 11046 89
all 11047
imp 11048 89
imp 11049 1126
all 11050
all 11051
* 10562 5
s 11053
= 239 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 127
= 17 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
imp 11067 89
imp 11052 11068
imp 11069 89
imp 11070 89
imp 372 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 2283
imp 11080 89
imp 11081 89
imp 11045 11082
imp 11083 89
imp 11084 89
imp 11008 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11006 11099
imp 11100 89
imp 11001 11101
imp 11102 89
= 169 10247
imp 11104 89
all 11105
imp 11106 89
imp 11107 3253
all 11108
all 11109
s 3662
* 11111 5
s 11112
= 239 11113
imp 11114 89
all 11115
imp 11116 89
* 1 11113
+ 11118 127
= 17 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11117 11124
imp 11125 89
imp 11126 89
imp 11110 11127
imp 11128 89
imp 11129 89
imp 372 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
* 356 9526
s 11139
+ 11140 1
= 11141 9526
imp 11142 89
all 11143
imp 11144 89
imp 11145 191
+ 9526 1
= 11147 11139
imp 11148 89
all 11149
imp 11150 89
+ 10806 112
* 356 10806
= 11152 11153
s 11009
* 356 11155
= 169 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 1126
all 11161
all 11162
s 10563
* 11164 5
s 11165
= 1130 11166
imp 11167 89
all 11168
imp 11169 89
* 1 11166
+ 11171 240
= 17 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11170 11177
imp 11178 89
imp 11179 89
imp 11163 11180
imp 11181 89
imp 11182 89
imp 372 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
= 169 11155
imp 11192 89
all 11193
imp 11194 89
imp 11195 1126
all 11196
all 11197
s 10562
* 11199 5
s 11200
= 239 11201
imp 11202 89
all 11203
imp 11204 89
* 1 11201
+ 11206 127
= 17 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11205 11212
imp 11213 89
imp 11214 89
imp 11198 11215
imp 11216 89
imp 11217 89
imp 372 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 1851
imp 11227 89
imp 11228 89
imp 11191 11229
imp 11230 89
imp 11231 89
imp 11154 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11151 11246
imp 11247 89
imp 11146 11248
imp 11249 89
* 3562 112
= 239 11251
imp 11252 89
all 11253
imp 11254 89
= 169 9527
imp 11256 89
all 11257
imp 11258 89
imp 11255 11259
imp 11250 11260
imp 11138 11261
imp 11103 11262
imp 10995 11263
all 11264
= 169 10322
imp 11266 89
all 11267
imp 11268 89
imp 11269 3253
all 11270
all 11271
* 10806 5
s 11273
= 1390 11274
imp 11275 89
all 11276
imp 11277 89
* 1 11274
+ 11279 464
= 17 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11278 11285
imp 11286 89
imp 11287 89
imp 11272 11288
imp 11289 89
imp 11290 89
imp 372 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
+ 9676 1
= 11300 9674
imp 11301 89
all 11302
imp 11303 89
imp 11304 2276
+ 9674 1
= 11306 9675
imp 11307 89
all 11308
imp 11309 89
+ 3616 112
= 11311 3617
+ 2972 5922
* 356 11313
= 169 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 1126
all 11319
all 11320
s 10314
* 11322 5
s 11323
= 1130 11324
imp 11325 89
all 11326
imp 11327 89
* 1 11324
+ 11329 240
= 17 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11328 11335
imp 11336 89
imp 11337 89
imp 11321 11338
imp 11339 89
imp 11340 89
imp 372 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
= 169 11313
imp 11350 89
all 11351
imp 11352 89
imp 11353 1126
all 11354
all 11355
* 10858 5
s 11357
= 239 11358
imp 11359 89
all 11360
imp 11361 89
* 1 11358
+ 11363 127
= 17 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11362 11369
imp 11370 89
imp 11371 89
imp 11356 11372
imp 11373 89
imp 11374 89
imp 372 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 2283
imp 11384 89
imp 11385 89
imp 11349 11386
imp 11387 89
imp 11388 89
imp 11312 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11310 11403
imp 11404 89
imp 11305 11405
imp 11406 89
= 169 10754
imp 11408 89
all 11409
imp 11410 89
imp 11411 3253
all 11412
all 11413
s 10806
* 11415 5
s 11416
= 239 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 127
= 17 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
imp 11430 89
imp 11414 11431
imp 11432 89
imp 11433 89
imp 372 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
s 10560
+ 11443 1
= 11444 9711
imp 11445 89
all 11446
imp 11447 89
imp 11448 191
+ 9711 1
= 11450 10560
imp 11451 89
all 11452
imp 11453 89
+ 10247 112
= 11455 10571
s 11313
* 356 11457
= 169 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 1126
all 11463
all 11464
s 10859
* 11466 5
s 11467
= 1130 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 240
= 17 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
imp 11481 89
imp 11465 11482
imp 11483 89
imp 11484 89
imp 372 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
= 169 11457
imp 11494 89
all 11495
imp 11496 89
imp 11497 1126
all 11498
all 11499
s 10858
* 11501 5
s 11502
= 239 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 127
= 17 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
imp 11516 89
imp 11500 11517
imp 11518 89
imp 11519 89
imp 372 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 1851
imp 11529 89
imp 11530 89
imp 11493 11531
imp 11532 89
imp 11533 89
imp 11456 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11454 11548
imp 11549 89
imp 11449 11550
imp 11551 89
* 9674 112
= 1130 11553
imp 11554 89
all 11555
imp 11556 89
= 169 9712
imp 11558 89
all 11559
imp 11560 89
imp 11557 11561
imp 11552 11562
imp 11442 11563
imp 11407 11564
imp 11299 11565
all 11566
all 11567
imp 10243 3253
all 11569
all 11570
= 3284 10249
imp 11572 89
all 11573
imp 11574 89
+ 10254 377
= 17 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11575 11581
imp 11582 89
imp 11583 89
imp 11571 11584
imp 11585 89
imp 11586 89
imp 372 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
+ 3627 1
= 11596 3625
imp 11597 89
all 11598
imp 11599 89
imp 11600 2276
+ 3625 1
= 11602 3626
imp 11603 89
all 11604
imp 11605 89
+ 10322 112
= 11607 10323
+ 2972 6220
* 356 11609
= 169 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 1126
all 11615
all 11616
s 11010
* 11618 5
s 11619
= 1130 11620
imp 11621 89
all 11622
imp 11623 89
* 1 11620
+ 11625 240
= 17 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
imp 11633 89
imp 11617 11634
imp 11635 89
imp 11636 89
imp 372 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 169 11609
imp 11646 89
all 11647
imp 11648 89
imp 11649 1126
all 11650
all 11651
* 11155 5
s 11653
= 239 11654
imp 11655 89
all 11656
imp 11657 89
* 1 11654
+ 11659 127
= 17 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11658 11665
imp 11666 89
imp 11667 89
imp 11652 11668
imp 11669 89
imp 11670 89
imp 372 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 2283
imp 11680 89
imp 11681 89
imp 11645 11682
imp 11683 89
imp 11684 89
imp 11608 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11606 11699
imp 11700 89
imp 11601 11701
imp 11702 89
imp 10603 3253
all 11704
all 11705
imp 11706 10623
imp 11707 89
imp 11708 89
imp 372 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
s 10856
+ 11718 1
= 11719 3662
imp 11720 89
all 11721
imp 11722 89
imp 11723 191
+ 3662 1
= 11725 10856
imp 11726 89
all 11727
imp 11728 89
+ 10754 112
= 11730 10867
s 11609
* 356 11732
= 169 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 1126
all 11738
all 11739
s 11156
* 11741 5
s 11742
= 1130 11743
imp 11744 89
all 11745
imp 11746 89
* 1 11743
+ 11748 240
= 17 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11747 11754
imp 11755 89
imp 11756 89
imp 11740 11757
imp 11758 89
imp 11759 89
imp 372 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
= 169 11732
imp 11769 89
all 11770
imp 11771 89
imp 11772 1126
all 11773
all 11774
s 11155
* 11776 5
s 11777
= 239 11778
imp 11779 89
all 11780
imp 11781 89
* 1 11778
+ 11783 127
= 17 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11782 11789
imp 11790 89
imp 11791 89
imp 11775 11792
imp 11793 89
imp 11794 89
imp 372 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 1851
imp 11804 89
imp 11805 89
imp 11768 11806
imp 11807 89
imp 11808 89
imp 11731 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11729 11823
imp 11824 89
imp 11724 11825
imp 11826 89
* 3625 112
= 239 11828
imp 11829 89
all 11830
imp 11831 89
= 169 3663
imp 11833 89
all 11834
imp 11835 89
imp 11832 11836
imp 11827 11837
imp 11717 11838
imp 11703 11839
imp 11595 11840
all 11841
all 11842
all 11843
spec 3560 9479 3968
spec 11844 5 11845
spec 11568 1 11846
spec 11265 112 11847
spec 10968 17 11848
mp 10707 11849 3968
mp 10298 11850 3968
= 1 3571
subst 11852 9620 10391 10539 10536
subst 10393 10391 9620 11853 10435
subst 6488 10183 9620 11854 3968
mp 10693 11851 11855
subst 6528 10183 9620 11854 3968
mp 10658 11856 11857
imp 10738 191
imp 10781 1851
imp 11860 89
imp 11861 89
imp 10351 11862
imp 11863 89
imp 11864 89
imp 10746 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 10744 11879
imp 11880 89
imp 11859 11881
imp 11882 89
* 3612 5
= 401 11884
imp 11885 89
all 11886
imp 11887 89
imp 11883 11888
imp 10734 11889
imp 10971 3678
imp 11891 89
imp 11892 89
imp 372 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11000 191
imp 11079 1851
imp 11903 89
imp 11904 89
imp 11045 11905
imp 11906 89
imp 11907 89
imp 11008 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11006 11922
imp 11923 89
imp 11902 11924
imp 11925 89
* 3562 5
= 169 11927
imp 11928 89
all 11929
imp 11930 89
imp 11926 11931
imp 11901 11932
all 11933
spec 11934 5 3968
spec 11890 1 11935
mp 10707 11936 3968
mp 10298 11937 3968
mp 10545 11858 11938
subst 10387 9620 10183 10540 11939
mp 10382 3968 11940
intro 11941
gen 11942
mp 10300 10377 11943
intro 11944
dne 11945
mp 10188 3968 11946
intro 11947
gen 11948
mp 10181 10182 11949
intro 11950
dne 11951
intro 11952
intro 11953
gen 11954
gen 11955
intro 11956
gen 11957
mp 9959 10144 11958
mp 3723 9795 11959
intro 11960
* 3543 2972
+ 11962 1
= 11963 536
imp 11964 89
all 11965
imp 11966 89
= 169 11962
imp 11968 89
all 11969
imp 11970 89
* 377 127
* 11972 2972
= 401 11973
imp 11974 89
all 11975
imp 11976 89
+ 11973 1
= 11978 5
imp 11979 89
all 11980
imp 11981 89
= 401 5
imp 11983 89
all 11984
imp 11985 89
imp 11982 11986
imp 11977 11987
= 239 5
imp 11989 89
all 11990
imp 11991 89
imp 108 11992
imp 2321 11993
all 11994
* 146 2972
spec 125 6 3968
spec 11995 11996 11997
spec 11988 249 11998
s 6670
+ 12000 1
= 12001 11962
imp 12002 89
all 12003
imp 12004 89
= 169 12000
imp 12006 89
all 12007
imp 12008 89
s 6680
= 401 12010
imp 12011 89
all 12012
imp 12013 89
+ 12010 1
= 12015 5
imp 12016 89
all 12017
imp 12018 89
imp 12019 11986
imp 12014 12020
spec 11995 6876 11997
spec 12021 11996 12022
= 6 6876
= 168 1
imp 12025 11986
spec 110 6 3968
spec 12026 6876 12027
= 168 193
refl 6
law 12030
subst 12029 5 6692 6936 12031
mp 12024 12028 12032
mp 12009 12023 12033
= 11963 11962
imp 12035 89
all 12036
imp 12037 89
= 12015 11973
imp 12039 89
all 12040
imp 12041 89
imp 11982 12019
imp 12042 12043
= 6702 17
imp 12045 89
all 12046
imp 12047 89
= 6702 5
imp 12049 89
all 12050
imp 12051 89
imp 108 12052
imp 12048 12053
all 12054
spec 125 6876 3968
spec 12055 11996 12056
spec 12044 11996 12057
= 430 2972
imp 12059 89
all 12060
imp 12061 89
= 1130 11972
imp 12063 89
all 12064
imp 12065 89
* 11972 5
= 12015 12067
imp 12068 89
all 12069
imp 12070 89
imp 6975 12071
imp 12062 12072
imp 12066 12073
* 464 240
= 3284 12075
imp 12076 89
all 12077
imp 12078 89
s 6988
+ 12080 1
* 12075 5
= 12081 12082
imp 12083 89
all 12084
imp 12085 89
imp 108 12086
imp 608 12087
imp 12079 12088
all 12089
= 1390 112
imp 12091 89
all 12092
imp 12093 89
s 7003
+ 12095 1
= 12096 148
imp 12097 89
all 12098
imp 12099 89
imp 108 12100
imp 608 12101
imp 12094 12102
all 12103
all 12104
spec 3224 112 3968
spec 12105 146 12106
spec 12090 2972 12107
spec 12074 2972 12108
mp 3547 12109 3968
spec 434 2920 3968
mp 12062 12110 12111
mp 6967 12112 7018
mp 12005 12058 12113
= 11996 11996
= 11962 1
imp 12116 11982
spec 110 11996 3968
spec 12117 11996 12118
refl 11996
law 12120
mp 12115 12119 12121
mp 12038 12114 12122
mp 12005 12034 12123
mp 11971 11999 12124
= 11978 11973
imp 12126 89
all 12127
imp 12128 89
imp 11982 11982
imp 12129 12130
* 12075 2972
+ 12132 1
= 12133 17
imp 12134 89
all 12135
imp 12136 89
= 12133 5
imp 12138 89
all 12139
imp 12140 89
imp 108 12141
imp 12137 12142
all 12143
spec 125 11996 3968
spec 12144 11996 12145
spec 12131 249 12146
mp 12038 12147 12122
+ 7057 1
= 12149 536
imp 12150 89
all 12151
imp 12152 89
= 11963 7057
imp 12154 89
all 12155
imp 12156 89
= 11978 7070
imp 12158 89
all 12159
imp 12160 89
+ 7070 1
= 12162 5
imp 12163 89
all 12164
imp 12165 89
imp 12166 11982
imp 12161 12167
spec 12144 7085 12145
spec 12168 249 12169
+ 11996 2680
= 12171 7085
spec 12155 2680 3968
+ 11962 2355
= 12174 1
= 1 7057
subst 12176 7085 7112 7772 7770
+ 7099 7784
+ 7116 7789
= 12179 1
+ 7098 7784
+ 7096 12181
+ 7115 7789
+ 1004 12183
= 12184 7152
= 12183 1
+ 7097 7784
+ 7096 12187
+ 7114 7789
+ 1004 12189
= 12190 7152
= 12189 1
+ 7096 8078
+ 1004 8080
= 12194 7152
refl 12193
law 12196
subst 12195 8078 8023 8097 12197
spec 7239 7784 7245
subst 12192 12193 8039 12198 12199
subst 12192 8039 7973 8055 12200
refl 12188
law 12202
subst 12191 12187 7973 12201 12203
spec 7254 7784 7255
subst 12186 12188 7989 12204 12205
subst 12186 7989 7923 8005 12206
refl 12182
law 12208
subst 12185 12181 7923 12207 12209
spec 7264 7784 7265
subst 12180 12182 7939 12210 12211
subst 12180 7939 7112 7955 12212
+ 7099 2680
+ 7116 2355
= 12215 7262
= 2355 1
= 2355 563
refl 2680
law 12219
subst 12218 356 7110 7750 12220
subst 12217 8184 7784 8209 12221
refl 12214
law 12223
subst 12216 2680 7784 12222 12224
+ 1 2355
= 12174 12226
* 7096 2972
* 1004 2972
= 12229 8390
refl 12228
law 12231
subst 12230 2972 8171 8306 12232
= 11962 8452
subst 12234 146 7096 7502 12121
subst 12116 12228 8344 12233 12235
subst 12116 8344 7099 8424 12236
refl 12171
law 12238
subst 12227 11996 7099 12237 12239
subst 12175 12214 12178 12225 12240
subst 12175 12178 7112 12213 12241
subst 12175 7112 7085 12177 12242
mp 12172 12173 12243
intro 12244
mp 12157 12170 12245
= 7085 249
imp 7442 12166
spec 110 7085 3968
spec 12248 249 12249
= 1 536
= 536 1
= 536 64
refl 249
law 12254
subst 12253 238 3998 5106 12255
subst 12252 9101 9019 9127 12256
subst 12251 249 9019 12257 12255
subst 9100 9019 249 12258 9132
= 1 8480
subst 12260 8478 7085 9009 9130
subst 7442 8478 249 12259 12261
mp 12247 12250 12262
mp 12153 12246 12263
mp 11967 12148 12264
mp 11967 12125 12265
intro 12266
intro 12267
intro 12268
intro 12269
intro 12270
gen 12271
gen 12272
gen 12273
gen 12274
gen 12275
mp 3561 11961 12276
intro 12277
imp 511 89
all 12279
imp 12280 89
imp 3278 12281
all 12282
imp 425 89
all 12284
imp 12285 89
ind 3278
spec 12284 51 3968
spec 1065 1 3968
mp 1065 12288 12289
intro 12290
mp 12286 12287 12291
= 169 1166
imp 12293 89
all 12294
imp 12295 89
imp 12296 532
all 12297
all 12298
* 1876 5
s 12300
= 401 12301
imp 12302 89
all 12303
imp 12304 89
* 1 12301
+ 12306 112
= 17 12307
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 12305 12312
imp 12313 89
imp 12314 89
imp 12299 12315
imp 12316 89
imp 12317 89
imp 372 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
* 1 17
spec 12327 12330 3968
* 112 377
s 12332
+ 12333 1
= 12334 12301
imp 12335 89
all 12336
imp 12337 89
+ 12306 12332
= 17 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
imp 12346 89
imp 12299 12347
imp 12348 89
imp 12349 89
imp 372 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 562 12358
* 5 954
s 12360
+ 12361 1
= 12362 383
imp 12363 89
all 12364
imp 12365 89
+ 388 12360
= 127 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 307 12374
imp 915 12375
all 12376
all 12377
imp 12378 992
imp 12379 89
imp 12380 89
imp 372 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 463 12375
all 12390
all 12391
* 112 464
s 12393
+ 12394 1
= 12395 486
imp 12396 89
all 12397
imp 12398 89
+ 491 12393
= 17 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 12407 89
imp 12392 12408
imp 12409 89
imp 12410 89
imp 372 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12389 12419
all 12420
spec 1033 17 3968
spec 12421 5 12422
spec 12359 1 12423
mp 1003 12424 3968
mp 1030 12331 12425
intro 12426
mp 12329 3968 12427
intro 12428
gen 12429
mp 3277 3968 12430
intro 12431
dne 12432
intro 12433
gen 12434
mp 12283 12292 12435
gen 12436
mp 3280 12278 12437
intro 12438
= 7 7089
imp 12440 89
all 12441
imp 12442 89
* 3094 2972
* 12444 2972
s 12445
+ 12446 1
= 12447 3159
imp 12448 89
all 12449
imp 12450 89
+ 3164 12445
= 17 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12451 12457
imp 12458 89
imp 12459 89
imp 3256 12460
imp 12461 89
imp 12462 89
imp 372 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
= 401 3159
imp 12472 89
all 12473
imp 12474 89
+ 3164 112
= 17 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12475 12481
imp 12482 89
imp 12483 89
imp 3256 12484
imp 12485 89
imp 12486 89
imp 372 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 6696
imp 10123 12496
imp 12495 104
imp 3267 12498
all 12499
spec 6843 2972 6844
spec 12500 5 12501
spec 12497 12445 12502
mp 3267 12503 3968
= 12447 4295
imp 12505 89
all 12506
imp 12507 89
+ 4300 12445
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 89
imp 4294 12517
imp 12518 89
imp 12519 89
imp 372 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 3030 3253
all 12529
all 12530
s 12444
+ 12532 1
= 12533 3035
imp 12534 89
all 12535
imp 12536 89
+ 3040 12444
= 17 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 89
imp 12531 12546
imp 12547 89
imp 12548 89
imp 372 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
= 401 3035
imp 12558 89
all 12559
imp 12560 89
+ 3040 112
= 17 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12561 12567
imp 12568 89
imp 12569 89
imp 12531 12570
imp 12571 89
imp 12572 89
imp 372 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
= 6877 3159
imp 12582 89
all 12583
imp 12584 89
+ 3164 6692
= 17 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
imp 12593 89
imp 3256 12594
imp 12595 89
imp 12596 89
imp 372 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12581 12605
spec 6931 2920 6932
spec 12606 12444 12607
= 12533 4295
imp 12609 89
all 12610
imp 12611 89
+ 4300 12444
= 17 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
imp 12620 89
imp 4294 12621
imp 12622 89
imp 12623 89
imp 372 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 2916 3253
all 12633
all 12634
+ 3095 1
= 12636 2922
imp 12637 89
all 12638
imp 12639 89
+ 2927 3094
= 17 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12640 12646
imp 12647 89
imp 12648 89
imp 12635 12649
imp 12650 89
imp 12651 89
imp 372 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
= 401 2922
imp 12661 89
all 12662
imp 12663 89
+ 2927 112
= 17 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12664 12670
imp 12671 89
imp 12672 89
imp 12635 12673
imp 12674 89
imp 12675 89
imp 372 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
= 6877 3035
imp 12685 89
all 12686
imp 12687 89
+ 3040 6692
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
imp 12531 12697
imp 12698 89
imp 12699 89
imp 372 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12684 12708
spec 6931 356 6932
spec 12709 3094 12710
= 12636 4295
imp 12712 89
all 12713
imp 12714 89
+ 4300 3094
= 17 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12715 12721
imp 12722 89
imp 12723 89
imp 4294 12724
imp 12725 89
imp 12726 89
imp 372 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
refl 356
law 12736
* 2972 2972
= 12738 1
+ 51 8171
+ 51 12740
+ 51 12741
+ 51 12742
+ 51 12743
+ 51 12744
+ 51 12745
+ 51 12746
+ 51 12747
+ 51 12748
+ 51 12749
+ 51 12750
= 1 3094
= 3094 1
+ 12750 51
= 12754 1
+ 12749 51
+ 51 12756
= 12757 430
= 12756 1
+ 12748 51
+ 51 12760
= 12761 430
= 12760 1
+ 12747 51
+ 51 12764
= 12765 430
= 12764 1
+ 12746 51
+ 51 12768
= 12769 430
= 12768 1
+ 12745 51
+ 51 12772
= 12773 430
= 12772 1
+ 12744 51
+ 51 12776
= 12777 430
= 12776 1
+ 12743 51
+ 51 12780
= 12781 430
= 12780 1
+ 12742 51
+ 51 12784
= 12785 430
= 12784 1
+ 12741 51
+ 51 12788
= 12789 430
= 12788 1
+ 12740 51
+ 51 12792
= 12793 430
= 12792 1
+ 8171 51
+ 51 12796
= 12797 430
= 12796 1
+ 51 8242
= 12800 430
refl 12800
law 12802
subst 12801 8242 8171 8260 12803
spec 10419 51 10420
subst 12799 12800 12740 12804 12805
refl 12797
law 12807
subst 12798 12796 12740 12806 12808
+ 12740 1
+ 51 10417
= 12810 12811
spec 5124 8171 5125
spec 12812 51 12813
subst 12795 12797 12741 12809 12814
refl 12793
law 12816
subst 12794 12792 12741 12815 12817
+ 12741 1
+ 51 12810
= 12819 12820
spec 5124 12740 5125
spec 12821 51 12822
subst 12791 12793 12742 12818 12823
refl 12789
law 12825
subst 12790 12788 12742 12824 12826
+ 12742 1
+ 51 12819
= 12828 12829
spec 5124 12741 5125
spec 12830 51 12831
subst 12787 12789 12743 12827 12832
refl 12785
law 12834
subst 12786 12784 12743 12833 12835
+ 12743 1
+ 51 12828
= 12837 12838
spec 5124 12742 5125
spec 12839 51 12840
subst 12783 12785 12744 12836 12841
refl 12781
law 12843
subst 12782 12780 12744 12842 12844
+ 12744 1
+ 51 12837
= 12846 12847
spec 5124 12743 5125
spec 12848 51 12849
subst 12779 12781 12745 12845 12850
refl 12777
law 12852
subst 12778 12776 12745 12851 12853
+ 12745 1
+ 51 12846
= 12855 12856
spec 5124 12744 5125
spec 12857 51 12858
subst 12775 12777 12746 12854 12859
refl 12773
law 12861
subst 12774 12772 12746 12860 12862
+ 12746 1
+ 51 12855
= 12864 12865
spec 5124 12745 5125
spec 12866 51 12867
subst 12771 12773 12747 12863 12868
refl 12769
law 12870
subst 12770 12768 12747 12869 12871
+ 12747 1
+ 51 12864
= 12873 12874
spec 5124 12746 5125
spec 12875 51 12876
subst 12767 12769 12748 12872 12877
refl 12765
law 12879
subst 12766 12764 12748 12878 12880
+ 12748 1
+ 51 12873
= 12882 12883
spec 5124 12747 5125
spec 12884 51 12885
subst 12763 12765 12749 12881 12886
refl 12761
law 12888
subst 12762 12760 12749 12887 12889
+ 12749 1
+ 51 12882
= 12891 12892
spec 5124 12748 5125
spec 12893 51 12894
subst 12759 12761 12750 12890 12895
refl 12757
law 12897
subst 12758 12756 12750 12896 12898
+ 12750 1
+ 51 12891
= 12900 12901
spec 5124 12749 5125
spec 12902 51 12903
subst 12755 12757 12751 12899 12904
s 12750
= 1 12754
+ 12750 0
s 12908
= 12909 193
add0 12750
law 12911
refl 12909
law 12913
subst 12910 12908 12750 12912 12914
addS 12750 0
law 12916
subst 12755 12909 12906 12915 12917
refl 12754
law 12919
subst 12907 12754 12906 12918 12920
= 3094 193
= 3093 1
s 12749
= 1 12756
+ 12749 0
s 12926
= 12927 193
add0 12749
law 12929
refl 12927
law 12931
subst 12928 12926 12749 12930 12932
addS 12749 0
law 12934
subst 12759 12927 12924 12933 12935
refl 12756
law 12937
subst 12925 12756 12924 12936 12938
= 3093 193
= 3092 1
s 12748
= 1 12760
+ 12748 0
s 12944
= 12945 193
add0 12748
law 12947
refl 12945
law 12949
subst 12946 12944 12748 12948 12950
addS 12748 0
law 12952
subst 12763 12945 12942 12951 12953
refl 12760
law 12955
subst 12943 12760 12942 12954 12956
= 3092 193
= 3091 1
s 12747
= 1 12764
+ 12747 0
s 12962
= 12963 193
add0 12747
law 12965
refl 12963
law 12967
subst 12964 12962 12747 12966 12968
addS 12747 0
law 12970
subst 12767 12963 12960 12969 12971
refl 12764
law 12973
subst 12961 12764 12960 12972 12974
= 3091 193
= 3090 1
s 12746
= 1 12768
+ 12746 0
s 12980
= 12981 193
add0 12746
law 12983
refl 12981
law 12985
subst 12982 12980 12746 12984 12986
addS 12746 0
law 12988
subst 12771 12981 12978 12987 12989
refl 12768
law 12991
subst 12979 12768 12978 12990 12992
= 3090 193
= 3089 1
s 12745
= 1 12772
+ 12745 0
s 12998
= 12999 193
add0 12745
law 13001
refl 12999
law 13003
subst 13000 12998 12745 13002 13004
addS 12745 0
law 13006
subst 12775 12999 12996 13005 13007
refl 12772
law 13009
subst 12997 12772 12996 13008 13010
= 3089 193
= 3088 1
s 12744
= 1 12776
+ 12744 0
s 13016
= 13017 193
add0 12744
law 13019
refl 13017
law 13021
subst 13018 13016 12744 13020 13022
addS 12744 0
law 13024
subst 12779 13017 13014 13023 13025
refl 12776
law 13027
subst 13015 12776 13014 13026 13028
= 3088 193
= 3087 1
s 12743
= 1 12780
+ 12743 0
s 13034
= 13035 193
add0 12743
law 13037
refl 13035
law 13039
subst 13036 13034 12743 13038 13040
addS 12743 0
law 13042
subst 12783 13035 13032 13041 13043
refl 12780
law 13045
subst 13033 12780 13032 13044 13046
= 3087 193
= 3086 1
s 12742
= 1 12784
+ 12742 0
s 13052
= 13053 193
add0 12742
law 13055
refl 13053
law 13057
subst 13054 13052 12742 13056 13058
addS 12742 0
law 13060
subst 12787 13053 13050 13059 13061
refl 12784
law 13063
subst 13051 12784 13050 13062 13064
= 3086 193
= 3085 1
s 12741
= 1 12788
+ 12741 0
s 13070
= 13071 193
add0 12741
law 13073
refl 13071
law 13075
subst 13072 13070 12741 13074 13076
addS 12741 0
law 13078
subst 12791 13071 13068 13077 13079
refl 12788
law 13081
subst 13069 12788 13068 13080 13082
= 3085 193
= 2974 1
s 12740
= 1 12792
+ 12740 0
s 13088
= 13089 193
add0 12740
law 13091
refl 13089
law 13093
subst 13090 13088 12740 13092 13094
addS 12740 0
law 13096
subst 12795 13089 13086 13095 13097
refl 12792
law 13099
subst 13087 12792 13086 13098 13100
= 2974 193
= 2973 1
s 8171
= 1 12796
s 9436
= 13106 193
refl 13106
law 13108
subst 13107 9436 8171 9438 13109
addS 8171 0
law 13111
subst 12799 13106 13104 13110 13112
refl 12796
law 13114
subst 13105 12796 13104 13113 13115
= 2973 193
refl 2973
law 13118
subst 13117 2972 8171 8306 13119
subst 13103 13104 12796 13116 13120
subst 13103 12796 12740 12806 13121
refl 2974
law 13123
subst 13102 2973 12740 13122 13124
subst 13085 13086 12792 13101 13125
subst 13085 12792 12741 12815 13126
refl 3085
law 13128
subst 13084 2974 12741 13127 13129
subst 13067 13068 12788 13083 13130
subst 13067 12788 12742 12824 13131
refl 3086
law 13133
subst 13066 3085 12742 13132 13134
subst 13049 13050 12784 13065 13135
subst 13049 12784 12743 12833 13136
refl 3087
law 13138
subst 13048 3086 12743 13137 13139
subst 13031 13032 12780 13047 13140
subst 13031 12780 12744 12842 13141
refl 3088
law 13143
subst 13030 3087 12744 13142 13144
subst 13013 13014 12776 13029 13145
subst 13013 12776 12745 12851 13146
refl 3089
law 13148
subst 13012 3088 12745 13147 13149
subst 12995 12996 12772 13011 13150
subst 12995 12772 12746 12860 13151
refl 3090
law 13153
subst 12994 3089 12746 13152 13154
subst 12977 12978 12768 12993 13155
subst 12977 12768 12747 12869 13156
refl 3091
law 13158
subst 12976 3090 12747 13157 13159
subst 12959 12960 12764 12975 13160
subst 12959 12764 12748 12878 13161
refl 3092
law 13163
subst 12958 3091 12748 13162 13164
subst 12941 12942 12760 12957 13165
subst 12941 12760 12749 12887 13166
refl 3093
law 13168
subst 12940 3092 12749 13167 13169
subst 12923 12924 12756 12939 13170
subst 12923 12756 12750 12896 13171
refl 3094
law 13173
subst 12922 3093 12750 13172 13174
subst 12753 12906 12754 12921 13175
subst 12753 12754 12751 12905 13176
subst 12752 3094 12751 13177 13174
* 8171 8171
= 13179 1
+ 8171 12747
= 13181 1
+ 8170 12747
+ 51 13183
= 13184 430
= 13183 1
+ 7110 12747
+ 51 13187
= 13188 430
spec 8249 12747 8250
refl 13188
law 13191
subst 13189 13187 12749 13190 13192
spec 8257 12747 8258
subst 13186 13188 12750 13193 13194
refl 13184
law 13196
subst 13185 13183 12750 13195 13197
spec 10419 12747 10420
subst 13182 13184 12751 13198 13199
* 51 8171
* 8170 8171
+ 13201 13202
= 13203 1
+ 8171 13202
= 13205 10417
= 13202 1
+ 8171 12743
= 13208 1
+ 8170 12743
+ 51 13210
= 13211 430
= 13210 1
+ 7110 12743
+ 51 13214
= 13215 430
spec 8249 12743 8250
refl 13215
law 13218
subst 13216 13214 12745 13217 13219
spec 8257 12743 8258
subst 13213 13215 12746 13220 13221
refl 13211
law 13223
subst 13212 13210 12746 13222 13224
spec 10419 12743 10420
subst 13209 13211 12747 13225 13226
* 7110 8171
+ 13201 13228
= 13229 1
+ 8171 13228
= 13231 10417
= 13228 1
+ 8171 8171
= 13234 1
+ 8170 8171
+ 51 13236
= 13237 430
= 13236 1
+ 7110 8171
+ 51 13240
= 13241 430
spec 8249 8171 8250
refl 13241
law 13244
subst 13242 13240 12741 13243 13245
spec 8257 8171 8258
subst 13239 13241 12742 13246 13247
refl 13237
law 13249
subst 13238 13236 12742 13248 13250
spec 10419 8171 10420
subst 13235 13237 12743 13251 13252
+ 13201 13201
= 13254 1
+ 8171 13201
= 13256 10417
= 13201 1
* 51 8170
+ 7650 13259
= 13260 1
+ 51 13259
= 13262 430
= 13259 1
+ 7650 9380
= 13265 1
+ 51 9380
= 13267 430
refl 13267
law 13269
subst 13268 9380 7110 9400 13270
= 13265 9404
refl 13265
law 13273
subst 13272 7650 51 7689 13274
subst 13266 13267 8170 13271 13275
spec 7696 7110 7697
subst 13264 13265 8170 13276 13277
refl 13262
law 13279
subst 13263 13259 8170 13278 13280
+ 1 13259
= 13260 13282
refl 13260
law 13284
subst 13283 7650 51 7689 13285
subst 13261 13262 8171 13281 13286
spec 7696 8170 7697
subst 13258 13260 8171 13287 13288
refl 13256
law 13290
subst 13257 13201 8171 13289 13291
+ 1 13201
= 13254 13293
refl 13254
law 13295
subst 13294 13201 8171 13289 13296
subst 13255 13256 13234 13292 13297
spec 7429 8171 7435
subst 13233 13254 13234 13298 13299
subst 13233 13234 12743 13253 13300
refl 13231
law 13302
subst 13232 13228 12743 13301 13303
+ 1 13228
= 13229 13305
refl 13229
law 13307
subst 13306 13201 8171 13289 13308
subst 13230 13231 13208 13304 13309
spec 8221 8171 8222
subst 13207 13229 13208 13310 13311
subst 13207 13208 12747 13227 13312
refl 13205
law 13314
subst 13206 13202 12747 13313 13315
+ 1 13202
= 13203 13317
refl 13203
law 13319
subst 13318 13201 8171 13289 13320
subst 13204 13205 13181 13316 13321
spec 8236 8171 8237
subst 13180 13203 13181 13322 13323
subst 13180 13181 12751 13200 13324
* 8171 2972
= 13326 8234
refl 13326
law 13328
subst 13327 2972 8171 8306 13329
= 12738 8452
refl 12738
law 13332
subst 13331 2972 8171 8306 13333
subst 12739 13326 13179 13330 13334
subst 12739 13179 12751 13325 13335
subst 12739 12751 3094 13178 13336
= 6877 2922
imp 13338 89
all 13339
imp 13340 89
+ 2927 6692
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 13349 89
imp 12635 13350
imp 13351 89
imp 13352 89
imp 372 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 9342 13361
spec 6931 51 6932
spec 13362 2972 13363
mp 9331 13364 9352
subst 12684 12738 3094 13337 13365
subst 12735 356 356 12737 13366
mp 12660 12711 13367
subst 12632 2920 2920 8298 13368
mp 12557 12608 13369
subst 12528 2972 2972 8303 13370
mp 12471 12504 13371
subst 9306 5 12445 13372 9355
= 12447 3034
imp 13374 89
all 13375
imp 13376 89
spec 3211 1 3968
mp 3208 13378 3968
subst 9361 1 3209 13379 9365
* 2972 3209
= 12447 13381
imp 13382 89
all 13383
imp 13384 89
= 12447 12446
imp 13386 89
all 13387
imp 13388 89
= 12447 5
imp 13390 89
all 13391
imp 13392 89
imp 13393 13393
imp 13389 13394
= 12447 17
imp 13396 89
all 13397
imp 13398 89
imp 108 13393
imp 13399 13400
all 13401
spec 125 12446 3968
spec 13402 12446 13403
spec 13395 13381 13404
= 12446 12446
= 12446 1
imp 13407 13393
spec 110 12446 3968
spec 13408 12446 13409
refl 12446
law 13411
mp 13406 13410 13412
mp 13389 13405 13413
* 3209 2972
+ 13415 1
= 13416 13381
imp 13417 89
all 13418
imp 13419 89
= 12447 13415
imp 13421 89
all 13422
imp 13423 89
= 13416 5
imp 13425 89
all 13426
imp 13427 89
imp 13428 13393
imp 13424 13429
spec 13402 13415 13403
spec 13430 13381 13431
= 12533 3209
imp 13433 89
all 13434
imp 13435 89
* 3209 5
= 12447 13437
imp 13438 89
all 13439
imp 13440 89
imp 6975 13441
imp 12062 13442
imp 13436 13443
* 12444 17
s 13445
+ 13446 1
= 13447 13437
imp 13448 89
all 13449
imp 13450 89
imp 108 13451
imp 608 13452
imp 13436 13453
all 13454
= 12533 112
imp 13456 89
all 13457
imp 13458 89
= 13447 148
imp 13460 89
all 13461
imp 13462 89
imp 108 13463
imp 608 13464
imp 13459 13465
all 13466
all 13467
spec 3224 12444 3968
spec 13468 3209 13469
spec 13455 2972 13470
spec 13444 2972 13471
* 3092 2972
+ 3086 13473
s 13474
+ 13475 1
= 13476 3209
imp 13477 89
all 13478
imp 13479 89
= 12533 13475
imp 13481 89
all 13482
imp 13483 89
= 13476 5
imp 13485 89
all 13486
imp 13487 89
= 12533 5
imp 13489 89
all 13490
imp 13491 89
imp 13488 13492
imp 13484 13493
= 12533 17
imp 13495 89
all 13496
imp 13497 89
imp 108 13492
imp 13498 13499
all 13500
spec 125 12532 3968
spec 13501 13475 13502
spec 13494 3209 13503
= 12532 13475
= 12532 1
imp 13506 13492
spec 110 12532 3968
spec 13507 13475 13508
= 12532 193
= 12444 1
+ 356 3092
* 13512 2972
= 13513 1
+ 3102 13473
+ 1 13473
= 13515 13516
= 3102 1
= 1 3086
subst 13519 3086 12743 13137 13134
* 7110 2972
= 13521 7427
refl 13521
law 13523
subst 13522 2972 8171 8306 13524
= 3102 8452
refl 3102
law 13527
subst 13526 356 7110 7750 13528
subst 13518 13521 13228 13525 13529
subst 13518 13228 12743 13301 13530
subst 13518 12743 3086 13520 13531
refl 13515
law 13533
subst 13517 3102 3086 13532 13534
* 13512 1
* 3092 1
+ 8482 13537
= 13536 13538
+ 356 5
* 13540 1
+ 8482 59
= 13541 13542
all 13543
spec 80 356 3968
spec 13544 3092 13545
spec 13539 2972 13546
subst 13514 13515 13474 13535 13547
= 12444 8452
= 1 13512
= 13512 1
+ 7110 12749
spec 8249 12749 8250
+ 7110 3092
= 13554 8247
refl 13554
law 13556
subst 13555 3092 12749 13167 13557
+ 1 3092
= 13512 13559
refl 13512
law 13561
subst 13560 356 7110 7750 13562
subst 13551 13554 13552 13558 13563
subst 13551 13552 12751 13553 13564
subst 13550 13512 12751 13565 13562
subst 12753 12751 13512 13566 13177
refl 12444
law 13568
subst 13549 3094 13512 13567 13569
subst 13511 13513 13474 13548 13570
refl 12532
law 13572
subst 13510 12444 13474 13571 13573
mp 13505 13509 13574
mp 13484 13504 13575
+ 3092 13473
+ 13577 1
= 13578 3209
imp 13579 89
all 13580
imp 13581 89
= 13476 13577
imp 13583 89
all 13584
imp 13585 89
= 13578 5
imp 13587 89
all 13588
imp 13589 89
imp 13590 13488
imp 13586 13591
= 13476 17
imp 13593 89
all 13594
imp 13595 89
imp 108 13488
imp 13596 13597
all 13598
spec 125 13475 3968
spec 13599 13577 13600
spec 13592 3209 13601
+ 13473 1
= 13603 13473
imp 13604 89
all 13605
imp 13606 89
+ 3087 1
= 13608 3092
imp 13609 89
all 13610
imp 13611 89
= 13603 5
imp 13613 89
all 13614
imp 13615 89
+ 3092 5
= 13476 13617
imp 13618 89
all 13619
imp 13620 89
imp 13616 13621
imp 13612 13622
+ 3086 17
s 13624
+ 13625 1
= 13626 13617
imp 13627 89
all 13628
imp 13629 89
imp 108 13630
imp 13612 13631
all 13632
= 13608 112
imp 13634 89
all 13635
imp 13636 89
= 13626 135
imp 13638 89
all 13639
imp 13640 89
imp 108 13641
imp 13637 13642
all 13643
all 13644
spec 3236 3086 3968
spec 13645 3092 13646
spec 13633 13473 13647
spec 13623 13473 13648
+ 3087 2973
= 13650 3092
spec 13610 2973 3968
= 13650 1
= 1 3092
subst 13654 3092 12749 13167 13164
+ 12744 12740
= 13656 1
+ 12743 12740
+ 51 13658
= 13659 430
= 13658 1
+ 12742 12740
+ 51 13662
= 13663 430
= 13662 1
+ 12741 12740
+ 51 13666
= 13667 430
= 13666 1
+ 12740 12740
+ 51 13670
= 13671 430
= 13670 1
+ 8171 12740
+ 51 13674
= 13675 430
= 13674 1
+ 8170 12740
+ 51 13678
= 13679 430
= 13678 1
+ 7110 12740
+ 51 13682
= 13683 430
spec 8249 12740 8250
refl 13683
law 13686
subst 13684 13682 12742 13685 13687
spec 8257 12740 8258
subst 13681 13683 12743 13688 13689
refl 13679
law 13691
subst 13680 13678 12743 13690 13692
spec 10419 12740 10420
subst 13677 13679 12744 13693 13694
refl 13675
law 13696
subst 13676 13674 12744 13695 13697
spec 12812 12740 12813
subst 13673 13675 12745 13698 13699
refl 13671
law 13701
subst 13672 13670 12745 13700 13702
spec 12821 12740 12822
subst 13669 13671 12746 13703 13704
refl 13667
law 13706
subst 13668 13666 12746 13705 13707
spec 12830 12740 12831
subst 13665 13667 12747 13708 13709
refl 13663
law 13711
subst 13664 13662 12747 13710 13712
spec 12839 12740 12840
subst 13661 13663 12748 13713 13714
refl 13659
law 13716
subst 13660 13658 12748 13715 13717
spec 12848 12740 12849
subst 13657 13659 12749 13718 13719
+ 12744 2973
= 13721 12846
refl 13721
law 13723
subst 13722 2973 12740 13122 13724
+ 1 2973
= 13650 13726
refl 13650
law 13728
subst 13727 3087 12744 13142 13729
subst 13653 13721 13656 13725 13730
subst 13653 13656 12749 13720 13731
subst 13653 12749 3092 13655 13732
mp 13651 13652 13733
intro 13734
mp 13612 13649 13735
spec 92 13473 3968
mp 13607 13736 13737
mp 13586 13602 13738
= 13577 3209
= 13577 1
imp 13741 13590
spec 110 13577 3968
spec 13742 3209 13743
* 3092 51
+ 13745 13473
= 13746 1
+ 51 2972
* 3092 13748
= 13749 13537
= 13748 1
= 1 2973
subst 13752 2973 12740 13122 13119
= 13748 430
refl 13748
law 13755
subst 13754 2972 8171 8306 13756
subst 13751 12740 2973 13753 13757
refl 13749
law 13759
subst 13750 13748 2973 13758 13760
= 1 13749
* 3092 430
+ 13745 13537
= 13763 13764
* 3092 8
* 3092 5
+ 13767 13537
= 13766 13768
all 13769
spec 74 3092 3968
spec 13770 51 13771
spec 13765 2972 13772
subst 13762 13749 13746 13773 13760
subst 13747 13749 3209 13761 13774
= 13577 13516
= 1 13745
= 13745 1
* 12749 51
= 13779 1
* 12748 51
+ 7650 13781
= 13782 1
+ 51 13781
= 13784 430
= 13781 1
* 12747 51
+ 7650 13787
= 13788 1
+ 51 13787
= 13790 430
= 13787 1
* 12746 51
+ 7650 13793
= 13794 1
+ 51 13793
= 13796 430
= 13793 1
* 12745 51
+ 7650 13799
= 13800 1
+ 51 13799
= 13802 430
= 13799 1
* 12744 51
+ 7650 13805
= 13806 1
+ 51 13805
= 13808 430
= 13805 1
* 12743 51
+ 7650 13811
= 13812 1
+ 51 13811
= 13814 430
= 13811 1
* 12742 51
+ 7650 13817
= 13818 1
+ 51 13817
= 13820 430
= 13817 1
* 12741 51
+ 7650 13823
= 13824 1
+ 51 13823
= 13826 430
= 13823 1
* 12740 51
+ 7650 13829
= 13830 1
+ 51 13829
= 13832 430
= 13829 1
* 8171 51
+ 7650 13835
= 13836 1
+ 51 13835
= 13838 430
= 13835 1
* 8170 51
+ 7650 13841
= 13842 1
+ 51 13841
= 13844 430
= 13841 1
+ 7650 9421
= 13847 1
+ 51 9421
= 13849 430
refl 13849
law 13851
subst 13850 9421 7110 9424 13852
+ 1 9421
= 13847 13854
refl 13847
law 13856
subst 13855 7650 51 7689 13857
subst 13848 13849 8170 13853 13858
spec 8221 51 8222
subst 13846 13847 8170 13859 13860
refl 13844
law 13862
subst 13845 13841 8170 13861 13863
+ 1 13841
= 13842 13865
refl 13842
law 13867
subst 13866 7650 51 7689 13868
subst 13843 13844 8171 13864 13869
spec 8236 51 8237
subst 13840 13842 8171 13870 13871
refl 13838
law 13873
subst 13839 13835 8171 13872 13874
+ 1 13835
= 13836 13876
refl 13836
law 13878
subst 13877 7650 51 7689 13879
subst 13837 13838 12740 13875 13880
* 12740 1
+ 55 8234
= 13882 13883
spec 7433 8171 7434
spec 13884 51 13885
subst 13834 13836 12740 13881 13886
refl 13832
law 13888
subst 13833 13829 12740 13887 13889
+ 1 13829
= 13830 13891
refl 13830
law 13893
subst 13892 7650 51 7689 13894
subst 13831 13832 12741 13890 13895
* 12741 1
+ 55 13882
= 13897 13898
spec 7433 12740 7434
spec 13899 51 13900
subst 13828 13830 12741 13896 13901
refl 13826
law 13903
subst 13827 13823 12741 13902 13904
+ 1 13823
= 13824 13906
refl 13824
law 13908
subst 13907 7650 51 7689 13909
subst 13825 13826 12742 13905 13910
* 12742 1
+ 55 13897
= 13912 13913
spec 7433 12741 7434
spec 13914 51 13915
subst 13822 13824 12742 13911 13916
refl 13820
law 13918
subst 13821 13817 12742 13917 13919
+ 1 13817
= 13818 13921
refl 13818
law 13923
subst 13922 7650 51 7689 13924
subst 13819 13820 12743 13920 13925
* 12743 1
+ 55 13912
= 13927 13928
spec 7433 12742 7434
spec 13929 51 13930
subst 13816 13818 12743 13926 13931
refl 13814
law 13933
subst 13815 13811 12743 13932 13934
+ 1 13811
= 13812 13936
refl 13812
law 13938
subst 13937 7650 51 7689 13939
subst 13813 13814 12744 13935 13940
* 12744 1
+ 55 13927
= 13942 13943
spec 7433 12743 7434
spec 13944 51 13945
subst 13810 13812 12744 13941 13946
refl 13808
law 13948
subst 13809 13805 12744 13947 13949
+ 1 13805
= 13806 13951
refl 13806
law 13953
subst 13952 7650 51 7689 13954
subst 13807 13808 12745 13950 13955
* 12745 1
+ 55 13942
= 13957 13958
spec 7433 12744 7434
spec 13959 51 13960
subst 13804 13806 12745 13956 13961
refl 13802
law 13963
subst 13803 13799 12745 13962 13964
+ 1 13799
= 13800 13966
refl 13800
law 13968
subst 13967 7650 51 7689 13969
subst 13801 13802 12746 13965 13970
* 12746 1
+ 55 13957
= 13972 13973
spec 7433 12745 7434
spec 13974 51 13975
subst 13798 13800 12746 13971 13976
refl 13796
law 13978
subst 13797 13793 12746 13977 13979
+ 1 13793
= 13794 13981
refl 13794
law 13983
subst 13982 7650 51 7689 13984
subst 13795 13796 12747 13980 13985
* 12747 1
+ 55 13972
= 13987 13988
spec 7433 12746 7434
spec 13989 51 13990
subst 13792 13794 12747 13986 13991
refl 13790
law 13993
subst 13791 13787 12747 13992 13994
+ 1 13787
= 13788 13996
refl 13788
law 13998
subst 13997 7650 51 7689 13999
subst 13789 13790 12748 13995 14000
* 12748 1
+ 55 13987
= 14002 14003
spec 7433 12747 7434
spec 14004 51 14005
subst 13786 13788 12748 14001 14006
refl 13784
law 14008
subst 13785 13781 12748 14007 14009
+ 1 13781
= 13782 14011
refl 13782
law 14013
subst 14012 7650 51 7689 14014
subst 13783 13784 12749 14010 14015
* 12749 1
+ 55 14002
= 14017 14018
spec 7433 12748 7434
spec 14019 51 14020
subst 13780 13782 12749 14016 14021
= 13745 52
refl 13745
law 14024
subst 14023 3092 12749 13167 14025
subst 13778 13779 12749 14022 14026
subst 13777 13745 12749 14027 14025
subst 12941 12749 13745 14028 13167
refl 13577
law 14030
subst 13776 3092 13745 14029 14031
subst 13741 13746 3209 13775 14032
mp 13740 13744 14033
mp 13582 13739 14034
mp 13480 13576 14035
mp 13436 13472 14036
mp 12062 14037 12111
mp 6967 14038 7018
mp 13424 13432 14039
= 13415 13381
= 13415 1
imp 14042 13428
spec 110 13415 3968
spec 14043 13381 14044
* 3209 1
* 1 3209
= 14046 14047
spec 66 3209 3968
spec 14048 2972 14049
mp 14041 14045 14050
mp 13420 14040 14051
mp 13385 13414 14052
subst 13377 3209 1 13380 14053
subst 12443 12445 5 13373 14054
intro 14055
intro 14056
gen 14057
gen 14058
mp 3275 12439 14059
intro 14060
+ 238 17
+ 14062 1
= 14063 135
imp 14064 89
all 14065
imp 14066 89
= 3227 14062
imp 14068 89
all 14069
imp 14070 89
s 1326
+ 14072 1
+ 241 112
= 14073 14074
imp 14075 89
all 14076
imp 14077 89
+ 14074 1
= 14079 5
imp 14080 89
all 14081
imp 14082 89
= 14073 5
imp 14084 89
all 14085
imp 14086 89
imp 14083 14087
imp 14078 14088
+ 377 127
s 14090
+ 14091 1
= 14092 17
imp 14093 89
all 14094
imp 14095 89
= 14092 5
imp 14097 89
all 14098
imp 14099 89
imp 108 14100
imp 14096 14101
all 14102
+ 261 5
s 135
spec 125 14105 3968
spec 14103 14104 14106
spec 14089 25 14107
= 14105 14104
= 3226 1
imp 14110 14087
spec 110 14105 3968
spec 14111 14104 14112
= 1 14062
s 128
= 239 14115
spec 11 112 3968
spec 14116 5 14117
refl 14104
law 14119
subst 14114 14104 14105 14118 14120
mp 14109 14113 14121
mp 14071 14108 14122
= 14079 7275
imp 14124 89
all 14125
imp 14126 89
imp 121 14127
imp 1693 14128
= 3284 240
imp 14130 89
all 14131
imp 14132 89
+ 459 17
+ 14134 1
= 14135 784
imp 14136 89
all 14137
imp 14138 89
imp 108 14139
imp 14133 14140
all 14141
+ 1166 17
+ 14143 1
= 14144 135
imp 14145 89
all 14146
imp 14147 89
imp 108 14148
imp 12094 14149
all 14150
all 14151
spec 144 261 3968
spec 14152 17 14153
spec 14142 5 14154
spec 14129 1 14155
mp 1998 14156 3968
mp 108 14157 3968
mp 14067 14123 14158
intro 14159
intro 14160
gen 14161
gen 14162
gen 14163
gen 14164
mp 3237 14061 14165
intro 14166
* 238 17
+ 14168 1
= 14169 148
imp 14170 89
all 14171
imp 14172 89
= 3214 14168
imp 14174 89
all 14175
imp 14176 89
s 3543
+ 14178 1
* 241 112
= 14179 14180
imp 14181 89
all 14182
imp 14183 89
+ 14180 1
= 14185 5
imp 14186 89
all 14187
imp 14188 89
= 14179 5
imp 14190 89
all 14191
imp 14192 89
imp 14189 14193
imp 14184 14194
s 11972
+ 14196 1
= 14197 17
imp 14198 89
all 14199
imp 14200 89
= 14197 5
imp 14202 89
all 14203
imp 14204 89
imp 108 14205
imp 14201 14206
all 14207
s 148
spec 125 14209 3968
spec 14208 2578 14210
spec 14195 70 14211
+ 146 51
+ 14213 1
= 14214 14168
imp 14215 89
all 14216
imp 14217 89
= 3214 14213
imp 14219 89
all 14220
imp 14221 89
+ 3543 51
= 14179 14223
imp 14224 89
all 14225
imp 14226 89
+ 14223 1
= 14228 5
imp 14229 89
all 14230
imp 14231 89
imp 14232 14193
imp 14227 14233
+ 148 51
spec 14208 14235 14210
spec 14234 2578 14236
= 14209 14235
= 3213 1
imp 14239 14193
spec 110 14209 3968
spec 14240 14235 14241
+ 51 9460
= 1 14213
= 14213 1
+ 9460 51
+ 7096 1
+ 1 7096
= 14247 14248
spec 15 9460 3968
spec 14249 51 14250
= 14213 7730
= 9104 9013
spec 66 112 3968
spec 14253 5 14254
refl 14235
law 14256
subst 14252 148 9460 14255 14257
subst 14245 14246 14243 14251 14258
subst 14244 14235 14243 14259 14257
s 9460
+ 7096 51
= 1 14262
= 14262 1
+ 9460 0
s 14265
+ 7096 0
s 14267
= 14268 193
add0 9460
law 14270
refl 14266
law 14272
subst 14269 14265 9460 14271 14273
addS 9460 0
law 14275
subst 14264 14266 14261 14274 14276
refl 14246
law 14278
subst 14263 14246 14261 14277 14279
= 3213 193
refl 14209
law 14282
subst 14281 148 9460 14255 14283
subst 14239 14261 14246 14280 14284
subst 14239 14246 14243 14251 14285
subst 14239 14243 14235 14260 14286
mp 14238 14242 14287
mp 14222 14237 14288
+ 146 17
+ 14290 1
= 14291 14168
imp 14292 89
all 14293
imp 14294 89
= 14214 14290
imp 14296 89
all 14297
imp 14298 89
+ 3543 112
= 14228 14300
imp 14301 89
all 14302
imp 14303 89
+ 14300 1
= 14305 5
imp 14306 89
all 14307
imp 14308 89
imp 14309 14232
imp 14304 14310
+ 11972 51
+ 14312 1
= 14313 17
imp 14314 89
all 14315
imp 14316 89
= 14313 5
imp 14318 89
all 14319
imp 14320 89
imp 108 14321
imp 14317 14322
all 14323
+ 148 5
spec 125 14235 3968
spec 14324 14325 14326
spec 14311 2578 14327
= 147 146
imp 14329 89
all 14330
imp 14331 89
+ 3543 1
= 14333 3543
imp 14334 89
all 14335
imp 14336 89
+ 3543 5
= 14228 14338
imp 14339 89
all 14340
imp 14341 89
imp 612 14342
imp 14337 14343
+ 11972 1
= 14345 11972
imp 14346 89
all 14347
imp 14348 89
+ 11972 17
+ 14350 1
+ 11972 5
= 14351 14352
imp 14353 89
all 14354
imp 14355 89
imp 108 14356
imp 14349 14357
all 14358
+ 12075 1
= 14360 112
imp 14361 89
all 14362
imp 14363 89
+ 12075 17
+ 14365 1
= 14366 135
imp 14367 89
all 14368
imp 14369 89
imp 108 14370
imp 14364 14371
all 14372
all 14373
spec 144 148 3968
spec 14374 148 14375
spec 14359 51 14376
spec 14344 5 14377
spec 92 148 3968
mp 14332 14378 14379
mp 608 14380 3968
mp 14299 14328 14381
= 14325 2578
= 14290 1
imp 14384 14309
spec 110 14325 3968
spec 14385 2578 14386
+ 5 9460
= 1 14168
= 14168 1
* 2775 5
* 3998 17
= 14392 1
+ 358 148
+ 7302 146
= 14395 1
+ 5 148
+ 17 146
= 14398 25
refl 14397
law 14400
subst 14399 148 9460 14255 14401
+ 1 146
= 14395 14403
spec 56 5 3968
refl 14394
law 14406
subst 14404 358 5 14405 14407
subst 14396 14397 14388 14402 14408
= 9101 9105
spec 7433 112 7434
spec 14410 5 14411
subst 14393 14394 14388 14409 14412
= 14168 12330
= 238 1
+ 1 127
= 128 14416
spec 15 112 3968
spec 14417 51 14418
= 1 5082
= 5082 1
+ 112 0
s 14422
= 5091 193
add0 112
law 14425
refl 14423
law 14427
subst 14424 14422 112 14426 14428
addS 112 0
law 14430
subst 14421 14423 261 14429 14431
refl 2434
law 14433
subst 14420 2434 261 14432 14434
subst 14415 2434 2775 14419 14435
refl 2578
law 14437
subst 14414 261 2775 14436 14438
subst 14390 14391 14388 14413 14439
subst 14389 2578 14388 14440 14438
+ 9460 5
spec 14249 5 14250
= 14290 42
refl 14325
law 14445
subst 14444 148 9460 14255 14446
subst 14384 14442 14388 14443 14447
subst 14384 14388 2578 14441 14448
mp 14383 14387 14449
mp 14295 14382 14450
mp 14218 14289 14451
mp 14177 14212 14452
* 127 5
= 14185 14454
imp 14455 89
all 14456
imp 14457 89
imp 121 14458
imp 1693 14459
* 459 17
+ 14461 1
= 14462 9106
imp 14463 89
all 14464
imp 14465 89
imp 108 14466
imp 14133 14467
all 14468
* 1166 17
+ 14470 1
= 14471 148
imp 14472 89
all 14473
imp 14474 89
imp 108 14475
imp 12094 14476
all 14477
all 14478
spec 157 261 3968
spec 14479 17 14480
spec 14469 5 14481
spec 14460 1 14482
mp 1998 14483 3968
mp 108 14484 3968
mp 14173 14453 14485
intro 14486
intro 14487
intro 14488
gen 14489
gen 14490
gen 14491
gen 14492
mp 3225 14167 14493
intro 14494
imp 3084 89
all 14496
= 2980 17
imp 14498 89
all 14499
imp 14500 89
imp 14501 191
= 25 2978
imp 14503 89
all 14504
imp 14505 89
= 1326 2978
imp 3026 1968
imp 14508 89
imp 14509 89
imp 14507 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14506 14524
imp 14525 89
imp 14502 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
spec 2274 2978 3968
spec 14531 2920 14532
= 5 3209
imp 8277 89
all 14535
= 2972 0
imp 14537 89
spec 198 2972 3968
= 0 2972
= 0 1
imp 14541 89
imp 612 14542
spec 189 0 3968
spec 14543 2972 14544
mp 12062 14545 12111
subst 10132 2972 0 3968 8303
mp 14540 14546 14547
intro 14548
mp 14538 14539 14549
= 17 3209
* 3209 193
= 220 14552
* 112 193
= 14554 14552
= 112 3209
imp 14555 14556
* 127 193
= 14558 221
= 127 5
imp 14559 14560
all 14561
spec 229 17 3968
spec 14562 3209 14563
spec 14557 1 14564
= 621 14046
= 6692 1
+ 2920 51
* 14568 17
* 14568 112
= 14570 1
+ 2978 51
* 356 14572
* 14573 5
* 14573 1
= 14575 13415
imp 2984 1694
imp 3060 1777
imp 14578 89
imp 14579 89
imp 3026 14580
imp 14581 89
imp 14582 89
imp 2992 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 2990 14597
imp 14598 89
imp 14577 14599
imp 14600 89
spec 3100 5 3968
mp 14601 14602 3968
subst 9306 5 3098 14603 9355
* 14573 3098
= 14605 1
* 3092 3098
= 14607 1
* 2973 2972
* 3092 14609
= 1 13415
* 2973 1
* 3092 14612
= 14046 14613
* 13767 1
* 3092 59
= 14615 14616
all 14617
spec 86 3092 3968
spec 14618 2973 14619
spec 14614 2972 14620
refl 13415
law 14622
subst 14611 13415 14610 14621 14623
= 14607 13537
= 3098 1
+ 51 12751
+ 51 14627
+ 51 14628
+ 51 14629
= 1 14609
= 14609 1
* 12740 8171
= 14633 1
+ 8171 12751
= 14635 1
+ 8170 12751
+ 51 14637
= 14638 430
= 14637 1
+ 7110 12751
+ 51 14641
= 14642 430
spec 8249 12751 8250
refl 14642
law 14645
subst 14643 14641 14628 14644 14646
spec 8257 12751 8258
subst 14640 14642 14629 14647 14648
refl 14638
law 14650
subst 14639 14637 14629 14649 14651
spec 10419 12751 10420
subst 14636 14638 14630 14652 14653
+ 13201 13179
= 14655 1
+ 8171 13179
= 14657 10417
refl 14657
law 14659
subst 14658 13179 12751 13325 14660
+ 1 13179
= 14655 14662
refl 14655
law 14664
subst 14663 13201 8171 13289 14665
subst 14656 14657 14635 14661 14666
spec 13884 8171 13885
subst 14634 14655 14635 14667 14668
subst 14634 14635 14630 14654 14669
* 12740 2972
= 14671 13882
refl 14671
law 14673
subst 14672 2972 8171 8306 14674
= 14609 8452
refl 14609
law 14677
subst 14676 2973 12740 13122 14678
subst 14632 14671 14633 14675 14679
subst 14632 14633 14630 14670 14680
subst 14631 14609 14630 14681 14678
+ 14629 51
= 14683 1
+ 14628 51
+ 51 14685
= 14686 430
= 14685 1
+ 14627 51
+ 51 14689
= 14690 430
= 14689 1
+ 12751 51
+ 51 14693
= 14694 430
= 14693 1
+ 51 12754
= 14697 430
refl 14697
law 14699
subst 14698 12754 12751 12905 14700
+ 12751 1
+ 51 12900
= 14702 14703
spec 5124 12750 5125
spec 14704 51 14705
subst 14696 14697 14627 14701 14706
refl 14694
law 14708
subst 14695 14693 14627 14707 14709
+ 14627 1
+ 51 14702
= 14711 14712
spec 5124 12751 5125
spec 14713 51 14714
subst 14692 14694 14628 14710 14715
refl 14690
law 14717
subst 14691 14689 14628 14716 14718
+ 14628 1
+ 51 14711
= 14720 14721
spec 5124 14627 5125
spec 14722 51 14723
subst 14688 14690 14629 14719 14724
refl 14686
law 14726
subst 14687 14685 14629 14725 14727
+ 14629 1
+ 51 14720
= 14729 14730
spec 5124 14628 5125
spec 14731 51 14732
subst 14684 14686 14630 14728 14733
s 14629
= 1 14683
+ 14629 0
s 14737
= 14738 193
add0 14629
law 14740
refl 14738
law 14742
subst 14739 14737 14629 14741 14743
addS 14629 0
law 14745
subst 14684 14738 14735 14744 14746
refl 14683
law 14748
subst 14736 14683 14735 14747 14749
= 3098 193
= 3097 1
s 14628
= 1 14685
+ 14628 0
s 14755
= 14756 193
add0 14628
law 14758
refl 14756
law 14760
subst 14757 14755 14628 14759 14761
addS 14628 0
law 14763
subst 14688 14756 14753 14762 14764
refl 14685
law 14766
subst 14754 14685 14753 14765 14767
= 3097 193
= 3096 1
s 14627
= 1 14689
+ 14627 0
s 14773
= 14774 193
add0 14627
law 14776
refl 14774
law 14778
subst 14775 14773 14627 14777 14779
addS 14627 0
law 14781
subst 14692 14774 14771 14780 14782
refl 14689
law 14784
subst 14772 14689 14771 14783 14785
= 3096 193
= 3095 1
s 12751
= 1 14693
+ 12751 0
s 14791
= 14792 193
add0 12751
law 14794
refl 14792
law 14796
subst 14793 14791 12751 14795 14797
addS 12751 0
law 14799
subst 14696 14792 14789 14798 14800
refl 14693
law 14802
subst 14790 14693 14789 14801 14803
= 3095 193
refl 3095
law 14806
subst 14805 3094 12751 13177 14807
subst 14788 14789 14693 14804 14808
subst 14788 14693 14627 14707 14809
refl 3096
law 14811
subst 14787 3095 14627 14810 14812
subst 14770 14771 14689 14786 14813
subst 14770 14689 14628 14716 14814
refl 3097
law 14816
subst 14769 3096 14628 14815 14817
subst 14752 14753 14685 14768 14818
subst 14752 14685 14629 14725 14819
refl 3098
law 14821
subst 14751 3097 14629 14820 14822
subst 14626 14735 14683 14750 14823
subst 14626 14683 14630 14734 14824
subst 14626 14630 14609 14682 14825
refl 14607
law 14827
subst 14625 3098 14609 14826 14828
subst 14608 14610 13415 14624 14829
* 1 3098
= 14605 14831
= 14573 1
* 7110 12742
= 14834 1
+ 12742 12742
= 14836 1
+ 12741 12742
+ 51 14838
= 14839 430
= 14838 1
+ 12740 12742
+ 51 14842
= 14843 430
= 14842 1
+ 8171 12742
+ 51 14846
= 14847 430
= 14846 1
+ 8170 12742
+ 51 14850
= 14851 430
= 14850 1
+ 7110 12742
+ 51 14854
= 14855 430
spec 8249 12742 8250
refl 14855
law 14858
subst 14856 14854 12744 14857 14859
spec 8257 12742 8258
subst 14853 14855 12745 14860 14861
refl 14851
law 14863
subst 14852 14850 12745 14862 14864
spec 10419 12742 10420
subst 14849 14851 12746 14865 14866
refl 14847
law 14868
subst 14848 14846 12746 14867 14869
spec 12812 12742 12813
subst 14845 14847 12747 14870 14871
refl 14843
law 14873
subst 14844 14842 12747 14872 14874
spec 12821 12742 12822
subst 14841 14843 12748 14875 14876
refl 14839
law 14878
subst 14840 14838 12748 14877 14879
spec 12830 12742 12831
subst 14837 14839 12749 14880 14881
* 51 12742
+ 14883 14883
= 14884 1
+ 12742 14883
= 14886 12828
= 14883 1
* 51 12741
+ 7650 14889
= 14890 1
+ 51 14889
= 14892 430
= 14889 1
* 51 12740
+ 7650 14895
= 14896 1
+ 51 14895
= 14898 430
= 14895 1
+ 7650 13201
= 14901 1
+ 51 13201
= 14903 430
refl 14903
law 14905
subst 14904 13201 8171 13289 14906
= 14901 13293
refl 14901
law 14909
subst 14908 7650 51 7689 14910
subst 14902 14903 12740 14907 14911
spec 7696 8171 7697
subst 14900 14901 12740 14912 14913
refl 14898
law 14915
subst 14899 14895 12740 14914 14916
+ 1 14895
= 14896 14918
refl 14896
law 14920
subst 14919 7650 51 7689 14921
subst 14897 14898 12741 14917 14922
spec 7696 12740 7697
subst 14894 14896 12741 14923 14924
refl 14892
law 14926
subst 14893 14889 12741 14925 14927
+ 1 14889
= 14890 14929
refl 14890
law 14931
subst 14930 7650 51 7689 14932
subst 14891 14892 12742 14928 14933
spec 7696 12741 7697
subst 14888 14890 12742 14934 14935
refl 14886
law 14937
subst 14887 14883 12742 14936 14938
+ 1 14883
= 14884 14940
refl 14884
law 14942
subst 14941 14883 12742 14936 14943
subst 14885 14886 14836 14939 14944
spec 7429 12742 7435
subst 14835 14884 14836 14945 14946
subst 14835 14836 12749 14882 14947
* 7110 14572
= 14949 7427
= 14572 1
= 14572 7730
= 2978 1
* 7110 8170
= 14954 1
+ 8170 8170
= 14956 1
+ 7110 8170
+ 51 14958
= 14959 430
spec 8249 8170 8250
refl 14959
law 14962
subst 14960 14958 12740 14961 14963
spec 8257 8170 8258
subst 14957 14959 12741 14964 14965
+ 13259 13259
= 14967 1
+ 8170 13259
= 14969 8255
refl 14969
law 14971
subst 14970 13259 8170 13278 14972
= 14967 13282
refl 14967
law 14975
subst 14974 13259 8170 13278 14976
subst 14968 14969 14956 14973 14977
spec 7429 8170 7435
subst 14955 14967 14956 14978 14979
subst 14955 14956 12741 14966 14980
* 7110 2920
= 14982 7427
refl 14982
law 14984
subst 14983 2920 8170 8301 14985
* 1 2920
= 2978 14987
refl 2978
law 14989
subst 14988 356 7110 7750 14990
subst 14953 14982 14954 14986 14991
subst 14953 14954 12741 14981 14992
refl 14572
law 14994
subst 14952 2978 12741 14993 14995
subst 14951 12788 12742 12824 14996
refl 14949
law 14998
subst 14950 14572 12742 14997 14999
* 1 14572
= 14573 15001
refl 14573
law 15003
subst 15002 356 7110 7750 15004
subst 14833 14949 14834 15000 15005
subst 14833 14834 12749 14948 15006
subst 14833 12749 3092 13655 15007
refl 14605
law 15009
subst 14832 14573 3092 15008 15010
subst 14606 14607 13415 14830 15011
subst 14576 3098 5 14604 15012
* 356 14568
s 15014
+ 15015 1
= 15016 14568
imp 15017 89
all 15018
imp 15019 89
imp 15020 2276
+ 14568 1
= 15022 15014
imp 15023 89
all 15024
imp 15025 89
+ 14568 112
= 15027 15014
= 169 15014
imp 15029 89
all 15030
imp 15031 89
imp 15032 1126
all 15033
all 15034
* 15015 5
s 15036
= 1130 15037
imp 15038 89
all 15039
imp 15040 89
* 1 15037
+ 15042 240
= 17 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15041 15048
imp 15049 89
imp 15050 89
imp 15035 15051
imp 15052 89
imp 15053 89
imp 372 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
= 169 14568
imp 15063 89
all 15064
imp 15065 89
imp 15066 1126
all 15067
all 15068
s 14568
* 15070 5
s 15071
= 239 15072
imp 15073 89
all 15074
imp 15075 89
* 1 15072
+ 15077 127
= 17 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 15076 15083
imp 15084 89
imp 15085 89
imp 15069 15086
imp 15087 89
imp 15088 89
imp 372 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 2283
imp 15098 89
imp 15099 89
imp 15062 15100
imp 15101 89
imp 15102 89
imp 15028 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15026 15117
imp 15118 89
imp 15021 15119
imp 15120 89
imp 15020 6497
imp 15097 6504
imp 15123 89
imp 15124 89
imp 15062 15125
imp 15126 89
imp 15127 89
imp 15028 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15026 15142
imp 15143 89
imp 15122 15144
imp 15145 89
= 14570 14575
imp 3084 15147
imp 15146 15148
imp 15020 1694
imp 15097 1777
imp 15151 89
imp 15152 89
imp 15062 15153
imp 15154 89
imp 15155 89
imp 15028 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15026 15170
imp 15171 89
imp 15150 15172
imp 15173 89
* 14568 5
= 15175 14575
imp 3084 15176
imp 15174 15177
all 15178
spec 2688 2920 3968
spec 15179 17 15180
spec 15149 5 15181
= 1 14568
= 14568 1
= 14568 7730
refl 14568
law 15186
subst 15185 2920 8170 8301 15187
subst 15184 8242 8171 8260 15188
subst 15183 14568 8171 15189 15187
subst 8241 8171 14568 15190 8306
subst 6528 2972 14568 15191 3968
mp 15121 15182 15192
mp 14601 15193 3968
subst 14571 14574 13415 15013 15194
= 1 14570
= 14570 563
refl 14569
law 15198
subst 15197 14568 8171 15189 15199
subst 14571 8172 7786 8239 15200
subst 15196 14569 7786 15201 15199
* 17 8171
* 112 8171
= 15204 1
* 17 51
* 17 8170
+ 15206 15207
* 112 51
* 112 8170
+ 15209 15210
= 15211 1
+ 17 15207
+ 112 15210
= 15214 113
= 15210 1
* 17 7110
+ 15206 15217
* 112 7110
+ 15209 15219
= 15220 1
+ 17 15217
+ 112 15219
= 15223 113
= 15219 1
+ 15206 15206
+ 15209 15209
= 15227 1
+ 17 15206
+ 112 15209
= 15230 113
spec 53 17 3968
refl 15229
law 15233
subst 15231 15206 17 15232 15234
+ 1 15209
= 15227 15236
refl 15226
law 15238
subst 15237 15206 17 15232 15239
subst 15228 15229 7784 15235 15240
* 112 430
+ 15209 621
= 15242 15243
* 127 8
+ 14454 9104
= 15245 15246
all 15247
spec 74 17 3968
spec 15248 51 15249
spec 15244 51 15250
subst 15225 15226 7784 15241 15251
refl 15222
law 15253
subst 15224 15217 7784 15252 15254
+ 1 15219
= 15220 15256
refl 15218
law 15258
subst 15257 15206 17 15232 15259
subst 15221 15222 7785 15255 15260
spec 15244 7110 15250
subst 15216 15218 7785 15261 15262
refl 15213
law 15264
subst 15215 15207 7785 15263 15265
+ 1 15210
= 15211 15267
refl 15208
law 15269
subst 15268 15206 17 15232 15270
subst 15212 15213 7786 15266 15271
spec 15244 8170 15250
subst 15205 15208 7786 15272 15273
= 6692 621
* 17 2972
refl 15276
law 15277
subst 15275 2972 8171 8306 15278
subst 14567 15203 7786 15274 15279
subst 14567 7786 14569 15202 15280
subst 14567 14569 13415 15195 15281
subst 14566 2972 193 3968 15282
mp 14553 14565 15283
mp 14551 3968 15284
intro 15285
gen 15286
mp 14536 14550 15287
intro 15288
dne 15289
mp 14534 3968 15290
intro 15291
gen 15292
mp 14497 14533 15293
intro 15294
dne 15295
intro 15296
gen 15297
mp 3212 14495 15298
intro 15299
imp 2971 89
all 15301
= 2867 17
imp 15303 89
all 15304
imp 15305 89
imp 15306 191
= 25 2865
imp 15308 89
all 15309
imp 15310 89
= 1326 2865
imp 2912 1968
imp 15313 89
imp 15314 89
imp 15312 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15311 15329
imp 15330 89
imp 15307 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
spec 2274 2865 3968
spec 15336 356 15337
= 5 3098
imp 8296 89
all 15340
= 2920 0
imp 15342 89
spec 198 2920 3968
= 0 2920
= 430 2920
imp 15346 89
all 15347
imp 15348 89
spec 14543 2920 14544
spec 434 356 3968
mp 15349 15350 15351
= 1 2920
subst 15353 2920 0 3968 8298
mp 15345 15352 15354
intro 15355
mp 15343 15344 15356
= 17 3098
* 3098 193
= 220 15359
= 14554 15359
= 112 3098
imp 15361 15362
spec 14562 3098 14563
spec 15363 1 15364
* 3098 1
= 621 15366
* 112 2920
= 15368 1
+ 356 51
* 15370 17
* 3098 2920
* 15370 112
= 15373 1
+ 2865 51
* 356 15375
* 15376 5
* 15376 1
= 15378 15372
imp 2871 1694
imp 2947 1777
imp 15381 89
imp 15382 89
imp 2912 15383
imp 15384 89
imp 15385 89
imp 2878 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 2876 15400
imp 15401 89
imp 15380 15402
imp 15403 89
spec 2976 5 3968
mp 15404 15405 3968
subst 9306 5 2974 15406 9355
* 15376 2974
= 15408 1
+ 51 14630
+ 51 15410
+ 51 15411
+ 51 15412
+ 51 15413
+ 51 15414
+ 51 15415
+ 51 15416
+ 51 15417
+ 51 15418
+ 51 15419
+ 51 15420
+ 51 15421
+ 51 15422
+ 51 15423
+ 51 15424
+ 51 15425
+ 51 15426
+ 51 15427
+ 51 15428
+ 51 15429
+ 51 15430
+ 51 15431
+ 51 15432
+ 51 15433
+ 51 15434
+ 51 15435
+ 51 15436
+ 51 15437
+ 51 15438
+ 51 15439
+ 51 15440
+ 51 15441
+ 51 15442
+ 51 15443
+ 51 15444
+ 51 15445
+ 51 15446
+ 51 15447
+ 51 15448
= 1 15372
= 15372 1
* 14630 8170
= 15452 1
+ 8170 15446
= 15454 1
+ 7110 15446
+ 51 15456
= 15457 430
spec 8249 15446 8250
refl 15457
law 15460
subst 15458 15456 15448 15459 15461
spec 8257 15446 8258
subst 15455 15457 15449 15462 15463
* 14629 8170
+ 13259 15465
= 15466 1
+ 8170 15465
= 15468 8255
= 15465 1
+ 8170 15443
= 15471 1
+ 7110 15443
+ 51 15473
= 15474 430
spec 8249 15443 8250
refl 15474
law 15477
subst 15475 15473 15445 15476 15478
spec 8257 15443 8258
subst 15472 15474 15446 15479 15480
* 14628 8170
+ 13259 15482
= 15483 1
+ 8170 15482
= 15485 8255
= 15482 1
+ 8170 15440
= 15488 1
+ 7110 15440
+ 51 15490
= 15491 430
spec 8249 15440 8250
refl 15491
law 15494
subst 15492 15490 15442 15493 15495
spec 8257 15440 8258
subst 15489 15491 15443 15496 15497
* 14627 8170
+ 13259 15499
= 15500 1
+ 8170 15499
= 15502 8255
= 15499 1
+ 8170 15437
= 15505 1
+ 7110 15437
+ 51 15507
= 15508 430
spec 8249 15437 8250
refl 15508
law 15511
subst 15509 15507 15439 15510 15512
spec 8257 15437 8258
subst 15506 15508 15440 15513 15514
* 12751 8170
+ 13259 15516
= 15517 1
+ 8170 15516
= 15519 8255
= 15516 1
+ 8170 15434
= 15522 1
+ 7110 15434
+ 51 15524
= 15525 430
spec 8249 15434 8250
refl 15525
law 15528
subst 15526 15524 15436 15527 15529
spec 8257 15434 8258
subst 15523 15525 15437 15530 15531
* 12750 8170
+ 13259 15533
= 15534 1
+ 8170 15533
= 15536 8255
= 15533 1
+ 8170 15431
= 15539 1
+ 7110 15431
+ 51 15541
= 15542 430
spec 8249 15431 8250
refl 15542
law 15545
subst 15543 15541 15433 15544 15546
spec 8257 15431 8258
subst 15540 15542 15434 15547 15548
* 12749 8170
+ 13259 15550
= 15551 1
+ 8170 15550
= 15553 8255
= 15550 1
+ 8170 15428
= 15556 1
+ 7110 15428
+ 51 15558
= 15559 430
spec 8249 15428 8250
refl 15559
law 15562
subst 15560 15558 15430 15561 15563
spec 8257 15428 8258
subst 15557 15559 15431 15564 15565
* 12748 8170
+ 13259 15567
= 15568 1
+ 8170 15567
= 15570 8255
= 15567 1
+ 8170 15425
= 15573 1
+ 7110 15425
+ 51 15575
= 15576 430
spec 8249 15425 8250
refl 15576
law 15579
subst 15577 15575 15427 15578 15580
spec 8257 15425 8258
subst 15574 15576 15428 15581 15582
* 12747 8170
+ 13259 15584
= 15585 1
+ 8170 15584
= 15587 8255
= 15584 1
+ 8170 15422
= 15590 1
+ 7110 15422
+ 51 15592
= 15593 430
spec 8249 15422 8250
refl 15593
law 15596
subst 15594 15592 15424 15595 15597
spec 8257 15422 8258
subst 15591 15593 15425 15598 15599
* 12746 8170
+ 13259 15601
= 15602 1
+ 8170 15601
= 15604 8255
= 15601 1
+ 8170 15419
= 15607 1
+ 7110 15419
+ 51 15609
= 15610 430
spec 8249 15419 8250
refl 15610
law 15613
subst 15611 15609 15421 15612 15614
spec 8257 15419 8258
subst 15608 15610 15422 15615 15616
* 12745 8170
+ 13259 15618
= 15619 1
+ 8170 15618
= 15621 8255
= 15618 1
+ 8170 15416
= 15624 1
+ 7110 15416
+ 51 15626
= 15627 430
spec 8249 15416 8250
refl 15627
law 15630
subst 15628 15626 15418 15629 15631
spec 8257 15416 8258
subst 15625 15627 15419 15632 15633
* 12744 8170
+ 13259 15635
= 15636 1
+ 8170 15635
= 15638 8255
= 15635 1
+ 8170 15413
= 15641 1
+ 7110 15413
+ 51 15643
= 15644 430
spec 8249 15413 8250
refl 15644
law 15647
subst 15645 15643 15415 15646 15648
spec 8257 15413 8258
subst 15642 15644 15416 15649 15650
* 12743 8170
+ 13259 15652
= 15653 1
+ 8170 15652
= 15655 8255
= 15652 1
+ 8170 15410
= 15658 1
+ 7110 15410
+ 51 15660
= 15661 430
spec 8249 15410 8250
refl 15661
law 15664
subst 15662 15660 15412 15663 15665
spec 8257 15410 8258
subst 15659 15661 15413 15666 15667
* 12742 8170
+ 13259 15669
= 15670 1
+ 8170 15669
= 15672 8255
= 15669 1
+ 8170 14628
= 15675 1
+ 7110 14628
+ 51 15677
= 15678 430
spec 8249 14628 8250
refl 15678
law 15681
subst 15679 15677 14630 15680 15682
spec 8257 14628 8258
subst 15676 15678 15410 15683 15684
* 12741 8170
+ 13259 15686
= 15687 1
+ 8170 15686
= 15689 8255
= 15686 1
+ 8170 12750
= 15692 1
+ 7110 12750
+ 51 15694
= 15695 430
spec 8249 12750 8250
refl 15695
law 15698
subst 15696 15694 14627 15697 15699
spec 8257 12750 8258
subst 15693 15695 14628 15700 15701
* 12740 8170
+ 13259 15703
= 15704 1
+ 8170 15703
= 15706 8255
= 15703 1
* 8171 8170
+ 13259 15709
= 15710 1
+ 8170 15709
= 15712 8255
= 15709 1
+ 8170 12744
= 15715 1
+ 7110 12744
+ 51 15717
= 15718 430
spec 8249 12744 8250
refl 15718
law 15721
subst 15719 15717 12746 15720 15722
spec 8257 12744 8258
subst 15716 15718 12747 15723 15724
* 8170 8170
+ 13259 15726
= 15727 1
+ 8170 15726
= 15729 8255
= 15726 1
+ 8170 12741
= 15732 1
+ 7110 12741
+ 51 15734
= 15735 430
spec 8249 12741 8250
refl 15735
law 15738
subst 15736 15734 12743 15737 15739
spec 8257 12741 8258
subst 15733 15735 12744 15740 15741
+ 13259 14954
= 15743 1
+ 8170 14954
= 15745 8255
refl 15745
law 15747
subst 15746 14954 12741 14981 15748
+ 1 14954
= 15743 15750
refl 15743
law 15752
subst 15751 13259 8170 13278 15753
subst 15744 15745 15732 15749 15754
spec 8221 8170 8222
subst 15731 15743 15732 15755 15756
subst 15731 15732 12744 15742 15757
refl 15729
law 15759
subst 15730 15726 12744 15758 15760
+ 1 15726
= 15727 15762
refl 15727
law 15764
subst 15763 13259 8170 13278 15765
subst 15728 15729 15715 15761 15766
spec 8236 8170 8237
subst 15714 15727 15715 15767 15768
subst 15714 15715 12747 15725 15769
refl 15712
law 15771
subst 15713 15709 12747 15770 15772
+ 1 15709
= 15710 15774
refl 15710
law 15776
subst 15775 13259 8170 13278 15777
subst 15711 15712 13183 15773 15778
spec 13884 8170 13885
subst 15708 15710 13183 15779 15780
subst 15708 13183 12750 13195 15781
refl 15706
law 15783
subst 15707 15703 12750 15782 15784
+ 1 15703
= 15704 15786
refl 15704
law 15788
subst 15787 13259 8170 13278 15789
subst 15705 15706 15692 15785 15790
spec 13899 8170 13900
subst 15691 15704 15692 15791 15792
subst 15691 15692 14628 15702 15793
refl 15689
law 15795
subst 15690 15686 14628 15794 15796
+ 1 15686
= 15687 15798
refl 15687
law 15800
subst 15799 13259 8170 13278 15801
subst 15688 15689 15675 15797 15802
spec 13914 8170 13915
subst 15674 15687 15675 15803 15804
subst 15674 15675 15410 15685 15805
refl 15672
law 15807
subst 15673 15669 15410 15806 15808
+ 1 15669
= 15670 15810
refl 15670
law 15812
subst 15811 13259 8170 13278 15813
subst 15671 15672 15658 15809 15814
spec 13929 8170 13930
subst 15657 15670 15658 15815 15816
subst 15657 15658 15413 15668 15817
refl 15655
law 15819
subst 15656 15652 15413 15818 15820
+ 1 15652
= 15653 15822
refl 15653
law 15824
subst 15823 13259 8170 13278 15825
subst 15654 15655 15641 15821 15826
spec 13944 8170 13945
subst 15640 15653 15641 15827 15828
subst 15640 15641 15416 15651 15829
refl 15638
law 15831
subst 15639 15635 15416 15830 15832
+ 1 15635
= 15636 15834
refl 15636
law 15836
subst 15835 13259 8170 13278 15837
subst 15637 15638 15624 15833 15838
spec 13959 8170 13960
subst 15623 15636 15624 15839 15840
subst 15623 15624 15419 15634 15841
refl 15621
law 15843
subst 15622 15618 15419 15842 15844
+ 1 15618
= 15619 15846
refl 15619
law 15848
subst 15847 13259 8170 13278 15849
subst 15620 15621 15607 15845 15850
spec 13974 8170 13975
subst 15606 15619 15607 15851 15852
subst 15606 15607 15422 15617 15853
refl 15604
law 15855
subst 15605 15601 15422 15854 15856
+ 1 15601
= 15602 15858
refl 15602
law 15860
subst 15859 13259 8170 13278 15861
subst 15603 15604 15590 15857 15862
spec 13989 8170 13990
subst 15589 15602 15590 15863 15864
subst 15589 15590 15425 15600 15865
refl 15587
law 15867
subst 15588 15584 15425 15866 15868
+ 1 15584
= 15585 15870
refl 15585
law 15872
subst 15871 13259 8170 13278 15873
subst 15586 15587 15573 15869 15874
spec 14004 8170 14005
subst 15572 15585 15573 15875 15876
subst 15572 15573 15428 15583 15877
refl 15570
law 15879
subst 15571 15567 15428 15878 15880
+ 1 15567
= 15568 15882
refl 15568
law 15884
subst 15883 13259 8170 13278 15885
subst 15569 15570 15556 15881 15886
spec 14019 8170 14020
subst 15555 15568 15556 15887 15888
subst 15555 15556 15431 15566 15889
refl 15553
law 15891
subst 15554 15550 15431 15890 15892
+ 1 15550
= 15551 15894
refl 15551
law 15896
subst 15895 13259 8170 13278 15897
subst 15552 15553 15539 15893 15898
* 12750 1
+ 55 14017
= 15900 15901
spec 7433 12749 7434
spec 15902 8170 15903
subst 15538 15551 15539 15899 15904
subst 15538 15539 15434 15549 15905
refl 15536
law 15907
subst 15537 15533 15434 15906 15908
+ 1 15533
= 15534 15910
refl 15534
law 15912
subst 15911 13259 8170 13278 15913
subst 15535 15536 15522 15909 15914
* 12751 1
+ 55 15900
= 15916 15917
spec 7433 12750 7434
spec 15918 8170 15919
subst 15521 15534 15522 15915 15920
subst 15521 15522 15437 15532 15921
refl 15519
law 15923
subst 15520 15516 15437 15922 15924
+ 1 15516
= 15517 15926
refl 15517
law 15928
subst 15927 13259 8170 13278 15929
subst 15518 15519 15505 15925 15930
* 14627 1
+ 55 15916
= 15932 15933
spec 7433 12751 7434
spec 15934 8170 15935
subst 15504 15517 15505 15931 15936
subst 15504 15505 15440 15515 15937
refl 15502
law 15939
subst 15503 15499 15440 15938 15940
+ 1 15499
= 15500 15942
refl 15500
law 15944
subst 15943 13259 8170 13278 15945
subst 15501 15502 15488 15941 15946
* 14628 1
+ 55 15932
= 15948 15949
spec 7433 14627 7434
spec 15950 8170 15951
subst 15487 15500 15488 15947 15952
subst 15487 15488 15443 15498 15953
refl 15485
law 15955
subst 15486 15482 15443 15954 15956
+ 1 15482
= 15483 15958
refl 15483
law 15960
subst 15959 13259 8170 13278 15961
subst 15484 15485 15471 15957 15962
* 14629 1
+ 55 15948
= 15964 15965
spec 7433 14628 7434
spec 15966 8170 15967
subst 15470 15483 15471 15963 15968
subst 15470 15471 15446 15481 15969
refl 15468
law 15971
subst 15469 15465 15446 15970 15972
+ 1 15465
= 15466 15974
refl 15466
law 15976
subst 15975 13259 8170 13278 15977
subst 15467 15468 15454 15973 15978
* 14630 1
+ 55 15964
= 15980 15981
spec 7433 14629 7434
spec 15982 8170 15983
subst 15453 15466 15454 15979 15984
subst 15453 15454 15449 15464 15985
* 14630 2920
= 15987 15980
refl 15987
law 15989
subst 15988 2920 8170 8301 15990
= 15372 14987
refl 15372
law 15993
subst 15992 3098 14630 14825 15994
subst 15451 15987 15452 15991 15995
subst 15451 15452 15449 15986 15996
subst 15450 15372 15449 15997 15994
* 12745 12741
= 15999 1
+ 12741 15443
= 16001 1
+ 12740 15443
+ 51 16003
= 16004 430
= 16003 1
+ 8171 15443
+ 51 16007
= 16008 430
= 16007 1
+ 51 15471
= 16011 430
refl 16011
law 16013
subst 16012 15471 15446 15481 16014
spec 10419 15443 10420
subst 16010 16011 15447 16015 16016
refl 16008
law 16018
subst 16009 16007 15447 16017 16019
spec 12812 15443 12813
subst 16006 16008 15448 16020 16021
refl 16004
law 16023
subst 16005 16003 15448 16022 16024
spec 12821 15443 12822
subst 16002 16004 15449 16025 16026
* 12744 12741
+ 14889 16028
= 16029 1
+ 12741 16028
= 16031 12819
= 16028 1
+ 12741 15437
= 16034 1
+ 12740 15437
+ 51 16036
= 16037 430
= 16036 1
+ 8171 15437
+ 51 16040
= 16041 430
= 16040 1
+ 51 15505
= 16044 430
refl 16044
law 16046
subst 16045 15505 15440 15515 16047
spec 10419 15437 10420
subst 16043 16044 15441 16048 16049
refl 16041
law 16051
subst 16042 16040 15441 16050 16052
spec 12812 15437 12813
subst 16039 16041 15442 16053 16054
refl 16037
law 16056
subst 16038 16036 15442 16055 16057
spec 12821 15437 12822
subst 16035 16037 15443 16058 16059
* 12743 12741
+ 14889 16061
= 16062 1
+ 12741 16061
= 16064 12819
= 16061 1
+ 12741 15431
= 16067 1
+ 12740 15431
+ 51 16069
= 16070 430
= 16069 1
+ 8171 15431
+ 51 16073
= 16074 430
= 16073 1
+ 51 15539
= 16077 430
refl 16077
law 16079
subst 16078 15539 15434 15549 16080
spec 10419 15431 10420
subst 16076 16077 15435 16081 16082
refl 16074
law 16084
subst 16075 16073 15435 16083 16085
spec 12812 15431 12813
subst 16072 16074 15436 16086 16087
refl 16070
law 16089
subst 16071 16069 15436 16088 16090
spec 12821 15431 12822
subst 16068 16070 15437 16091 16092
* 12742 12741
+ 14889 16094
= 16095 1
+ 12741 16094
= 16097 12819
= 16094 1
+ 12741 15425
= 16100 1
+ 12740 15425
+ 51 16102
= 16103 430
= 16102 1
+ 8171 15425
+ 51 16106
= 16107 430
= 16106 1
+ 51 15573
= 16110 430
refl 16110
law 16112
subst 16111 15573 15428 15583 16113
spec 10419 15425 10420
subst 16109 16110 15429 16114 16115
refl 16107
law 16117
subst 16108 16106 15429 16116 16118
spec 12812 15425 12813
subst 16105 16107 15430 16119 16120
refl 16103
law 16122
subst 16104 16102 15430 16121 16123
spec 12821 15425 12822
subst 16101 16103 15431 16124 16125
* 12741 12741
+ 14889 16127
= 16128 1
+ 12741 16127
= 16130 12819
= 16127 1
+ 12741 15419
= 16133 1
+ 12740 15419
+ 51 16135
= 16136 430
= 16135 1
+ 8171 15419
+ 51 16139
= 16140 430
= 16139 1
+ 51 15607
= 16143 430
refl 16143
law 16145
subst 16144 15607 15422 15617 16146
spec 10419 15419 10420
subst 16142 16143 15423 16147 16148
refl 16140
law 16150
subst 16141 16139 15423 16149 16151
spec 12812 15419 12813
subst 16138 16140 15424 16152 16153
refl 16136
law 16155
subst 16137 16135 15424 16154 16156
spec 12821 15419 12822
subst 16134 16136 15425 16157 16158
* 12740 12741
+ 14889 16160
= 16161 1
+ 12741 16160
= 16163 12819
= 16160 1
+ 12741 15413
= 16166 1
+ 12740 15413
+ 51 16168
= 16169 430
= 16168 1
+ 8171 15413
+ 51 16172
= 16173 430
= 16172 1
+ 51 15641
= 16176 430
refl 16176
law 16178
subst 16177 15641 15416 15651 16179
spec 10419 15413 10420
subst 16175 16176 15417 16180 16181
refl 16173
law 16183
subst 16174 16172 15417 16182 16184
spec 12812 15413 12813
subst 16171 16173 15418 16185 16186
refl 16169
law 16188
subst 16170 16168 15418 16187 16189
spec 12821 15413 12822
subst 16167 16169 15419 16190 16191
* 8171 12741
+ 14889 16193
= 16194 1
+ 12741 16193
= 16196 12819
= 16193 1
+ 12741 14628
= 16199 1
+ 12740 14628
+ 51 16201
= 16202 430
= 16201 1
+ 8171 14628
+ 51 16205
= 16206 430
= 16205 1
+ 51 15675
= 16209 430
refl 16209
law 16211
subst 16210 15675 15410 15685 16212
spec 10419 14628 10420
subst 16208 16209 15411 16213 16214
refl 16206
law 16216
subst 16207 16205 15411 16215 16217
spec 12812 14628 12813
subst 16204 16206 15412 16218 16219
refl 16202
law 16221
subst 16203 16201 15412 16220 16222
spec 12821 14628 12822
subst 16200 16202 15413 16223 16224
* 8170 12741
+ 14889 16226
= 16227 1
+ 12741 16226
= 16229 12819
= 16226 1
+ 12741 12747
= 16232 1
+ 12740 12747
+ 51 16234
= 16235 430
= 16234 1
+ 51 13181
= 16238 430
refl 16238
law 16240
subst 16239 13181 12751 13200 16241
spec 12812 12747 12813
subst 16237 16238 14627 16242 16243
refl 16235
law 16245
subst 16236 16234 14627 16244 16246
spec 12821 12747 12822
subst 16233 16235 14628 16247 16248
* 7110 12741
+ 14889 16250
= 16251 1
+ 12741 16250
= 16253 12819
= 16250 1
+ 12741 12741
= 16256 1
+ 12740 12741
+ 51 16258
= 16259 430
= 16258 1
+ 8171 12741
+ 51 16262
= 16263 430
= 16262 1
+ 51 15732
= 16266 430
refl 16266
law 16268
subst 16267 15732 12744 15742 16269
spec 10419 12741 10420
subst 16265 16266 12745 16270 16271
refl 16263
law 16273
subst 16264 16262 12745 16272 16274
spec 12812 12741 12813
subst 16261 16263 12746 16275 16276
refl 16259
law 16278
subst 16260 16258 12746 16277 16279
spec 12821 12741 12822
subst 16257 16259 12747 16280 16281
+ 14889 14889
= 16283 1
+ 12741 14889
= 16285 12819
refl 16285
law 16287
subst 16286 14889 12741 14925 16288
= 16283 14929
refl 16283
law 16291
subst 16290 14889 12741 14925 16292
subst 16284 16285 16256 16289 16293
spec 7429 12741 7435
subst 16255 16283 16256 16294 16295
subst 16255 16256 12747 16282 16296
refl 16253
law 16298
subst 16254 16250 12747 16297 16299
+ 1 16250
= 16251 16301
refl 16251
law 16303
subst 16302 14889 12741 14925 16304
subst 16252 16253 16232 16300 16305
spec 8221 12741 8222
subst 16231 16251 16232 16306 16307
subst 16231 16232 14628 16249 16308
refl 16229
law 16310
subst 16230 16226 14628 16309 16311
+ 1 16226
= 16227 16313
refl 16227
law 16315
subst 16314 14889 12741 14925 16316
subst 16228 16229 16199 16312 16317
spec 8236 12741 8237
subst 16198 16227 16199 16318 16319
subst 16198 16199 15413 16225 16320
refl 16196
law 16322
subst 16197 16193 15413 16321 16323
+ 1 16193
= 16194 16325
refl 16194
law 16327
subst 16326 14889 12741 14925 16328
subst 16195 16196 16166 16324 16329
spec 13884 12741 13885
subst 16165 16194 16166 16330 16331
subst 16165 16166 15419 16192 16332
refl 16163
law 16334
subst 16164 16160 15419 16333 16335
+ 1 16160
= 16161 16337
refl 16161
law 16339
subst 16338 14889 12741 14925 16340
subst 16162 16163 16133 16336 16341
spec 13899 12741 13900
subst 16132 16161 16133 16342 16343
subst 16132 16133 15425 16159 16344
refl 16130
law 16346
subst 16131 16127 15425 16345 16347
+ 1 16127
= 16128 16349
refl 16128
law 16351
subst 16350 14889 12741 14925 16352
subst 16129 16130 16100 16348 16353
spec 13914 12741 13915
subst 16099 16128 16100 16354 16355
subst 16099 16100 15431 16126 16356
refl 16097
law 16358
subst 16098 16094 15431 16357 16359
+ 1 16094
= 16095 16361
refl 16095
law 16363
subst 16362 14889 12741 14925 16364
subst 16096 16097 16067 16360 16365
spec 13929 12741 13930
subst 16066 16095 16067 16366 16367
subst 16066 16067 15437 16093 16368
refl 16064
law 16370
subst 16065 16061 15437 16369 16371
+ 1 16061
= 16062 16373
refl 16062
law 16375
subst 16374 14889 12741 14925 16376
subst 16063 16064 16034 16372 16377
spec 13944 12741 13945
subst 16033 16062 16034 16378 16379
subst 16033 16034 15443 16060 16380
refl 16031
law 16382
subst 16032 16028 15443 16381 16383
+ 1 16028
= 16029 16385
refl 16029
law 16387
subst 16386 14889 12741 14925 16388
subst 16030 16031 16001 16384 16389
spec 13959 12741 13960
subst 16000 16029 16001 16390 16391
subst 16000 16001 15449 16027 16392
* 12745 2974
= 16394 13957
refl 16394
law 16396
subst 16395 2974 12741 13127 16397
* 1 2974
= 15408 16399
= 15376 1
* 7110 12740
= 16402 1
+ 14895 14895
= 16404 1
+ 12740 14895
= 16406 12810
refl 16406
law 16408
subst 16407 14895 12740 14914 16409
= 16404 14918
refl 16404
law 16412
subst 16411 14895 12740 14914 16413
subst 16405 16406 13670 16410 16414
spec 7429 12740 7435
subst 16403 16404 13670 16415 16416
subst 16403 13670 12745 13700 16417
* 7110 15375
= 16419 7427
= 15375 1
= 15375 7730
= 2865 1
= 2865 9418
refl 2865
law 16425
subst 16424 356 7110 7750 16426
subst 16423 9413 9376 9417 16427
subst 16423 9376 8171 9412 16428
refl 15375
law 16430
subst 16422 2865 8171 16429 16431
subst 16421 12796 12740 12806 16432
refl 16419
law 16434
subst 16420 15375 12740 16433 16435
* 1 15375
= 15376 16437
refl 15376
law 16439
subst 16438 356 7110 7750 16440
subst 16401 16419 16402 16436 16441
subst 16401 16402 12745 16418 16442
refl 15408
law 16444
subst 16400 15376 12745 16443 16445
subst 15409 16394 15999 16398 16446
subst 15409 15999 15449 16393 16447
subst 15409 15449 15372 15998 16448
subst 15379 2974 5 15407 16449
* 356 15370
s 16451
+ 16452 1
= 16453 15370
imp 16454 89
all 16455
imp 16456 89
imp 16457 2276
+ 15370 1
= 16459 16451
imp 16460 89
all 16461
imp 16462 89
+ 15370 112
= 16464 16451
= 169 16451
imp 16466 89
all 16467
imp 16468 89
imp 16469 1126
all 16470
all 16471
* 16452 5
s 16473
= 1130 16474
imp 16475 89
all 16476
imp 16477 89
* 1 16474
+ 16479 240
= 17 16480
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 16478 16485
imp 16486 89
imp 16487 89
imp 16472 16488
imp 16489 89
imp 16490 89
imp 372 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
= 169 15370
imp 16500 89
all 16501
imp 16502 89
imp 16503 1126
all 16504
all 16505
s 15370
* 16507 5
s 16508
= 239 16509
imp 16510 89
all 16511
imp 16512 89
* 1 16509
+ 16514 127
= 17 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16513 16520
imp 16521 89
imp 16522 89
imp 16506 16523
imp 16524 89
imp 16525 89
imp 372 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 2283
imp 16535 89
imp 16536 89
imp 16499 16537
imp 16538 89
imp 16539 89
imp 16465 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16463 16554
imp 16555 89
imp 16458 16556
imp 16557 89
imp 16457 6497
imp 16534 6504
imp 16560 89
imp 16561 89
imp 16499 16562
imp 16563 89
imp 16564 89
imp 16465 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16463 16579
imp 16580 89
imp 16559 16581
imp 16582 89
= 15373 15378
imp 2971 16584
imp 16583 16585
imp 16457 1694
imp 16534 1777
imp 16588 89
imp 16589 89
imp 16499 16590
imp 16591 89
imp 16592 89
imp 16465 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16463 16607
imp 16608 89
imp 16587 16609
imp 16610 89
* 15370 5
= 16612 15378
imp 2971 16613
imp 16611 16614
all 16615
spec 2688 356 3968
spec 16616 17 16617
spec 16586 5 16618
= 1 15370
= 15370 1
= 15370 7730
refl 15370
law 16623
subst 16622 356 7110 7750 16624
subst 16621 8244 8170 8251 16625
subst 16620 15370 8170 16626 16624
subst 8278 8170 15370 16627 8301
subst 6528 2920 15370 16628 3968
mp 16558 16619 16629
mp 15404 16630 3968
subst 15374 15377 15372 16450 16631
= 1 15373
= 15373 563
refl 15371
law 16635
subst 16634 15370 8170 16626 16636
subst 15374 8175 7785 8224 16637
subst 16633 15371 7785 16638 16636
= 15368 621
* 17 2920
refl 16641
law 16642
subst 16640 2920 8170 8301 16643
subst 15369 15207 7785 15263 16644
subst 15369 7785 15371 16639 16645
subst 15369 15371 15372 16632 16646
subst 15367 2920 193 3968 16647
mp 15360 15365 16648
mp 15358 3968 16649
intro 16650
gen 16651
mp 15341 15357 16652
intro 16653
dne 16654
mp 15339 3968 16655
intro 16656
gen 16657
mp 15302 15338 16658
intro 16659
dne 16660
intro 16661
gen 16662
mp 3101 15300 16663
intro 16664
imp 2861 89
all 16666
= 2765 17
imp 16668 89
all 16669
imp 16670 89
imp 16671 191
= 25 2763
imp 16673 89
all 16674
imp 16675 89
= 1326 2763
imp 2810 1968
imp 16678 89
imp 16679 89
imp 16677 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16676 16694
imp 16695 89
imp 16672 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
spec 2274 2763 3968
spec 16701 51 16702
= 5 2974
= 356 193
imp 16705 89
all 16706
= 356 0
imp 16708 89
spec 198 356 3968
= 0 356
= 430 356
imp 16712 89
all 16713
imp 16714 89
spec 14543 356 14544
spec 434 51 3968
mp 16715 16716 16717
subst 2862 356 0 3968 12737
mp 16711 16718 16719
intro 16720
mp 16709 16710 16721
= 17 2974
* 2974 193
= 220 16724
= 14554 16724
= 112 2974
imp 16726 16727
spec 14562 2974 14563
spec 16728 1 16729
* 2974 1
= 621 16731
* 112 356
= 16733 1
* 2974 356
+ 2763 51
* 356 16736
* 16737 5
* 16737 1
= 16739 16735
imp 2769 1694
imp 2837 1777
imp 16742 89
imp 16743 89
imp 2810 16744
imp 16745 89
imp 16746 89
imp 2776 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 2774 16761
imp 16762 89
imp 16741 16763
imp 16764 89
spec 2863 5 3968
mp 16765 16766 3968
subst 9306 5 356 16767 9355
* 16737 356
= 16769 1
= 1 16735
= 16735 1
* 12741 7110
= 16773 1
+ 7110 12745
spec 8249 12745 8250
* 12740 7110
+ 9380 16777
= 16778 1
+ 7110 16777
= 16780 8247
= 16777 1
* 8171 7110
+ 9380 16783
= 16784 1
+ 7110 16783
= 16786 8247
= 16783 1
* 8170 7110
+ 9380 16789
= 16790 1
+ 7110 16789
= 16792 8247
= 16789 1
+ 9380 9376
= 16795 1
+ 7110 9376
= 16797 8247
refl 16797
law 16799
subst 16798 9376 8171 9412 16800
+ 1 9376
= 16795 16802
refl 16795
law 16804
subst 16803 9380 7110 9400 16805
subst 16796 16797 13240 16801 16806
spec 8221 7110 8222
subst 16794 16795 13240 16807 16808
subst 16794 13240 12741 13243 16809
refl 16792
law 16811
subst 16793 16789 12741 16810 16812
+ 1 16789
= 16790 16814
refl 16790
law 16816
subst 16815 9380 7110 9400 16817
subst 16791 16792 15734 16813 16818
spec 8236 7110 8237
subst 16788 16790 15734 16819 16820
subst 16788 15734 12743 15737 16821
refl 16786
law 16823
subst 16787 16783 12743 16822 16824
+ 1 16783
= 16784 16826
refl 16784
law 16828
subst 16827 9380 7110 9400 16829
subst 16785 16786 13214 16825 16830
spec 13884 7110 13885
subst 16782 16784 13214 16831 16832
subst 16782 13214 12745 13217 16833
refl 16780
law 16835
subst 16781 16777 12745 16834 16836
+ 1 16777
= 16778 16838
refl 16778
law 16840
subst 16839 9380 7110 9400 16841
subst 16779 16780 16775 16837 16842
spec 13899 7110 13900
subst 16774 16778 16775 16843 16844
subst 16774 16775 12747 16776 16845
* 12741 356
= 16847 13897
refl 16847
law 16849
subst 16848 356 7110 7750 16850
= 16735 9418
refl 16735
law 16853
subst 16852 2974 12741 13127 16854
subst 16772 16847 16773 16851 16855
subst 16772 16773 12747 16846 16856
subst 16771 16735 12747 16857 16854
= 16769 9418
= 16737 1
* 7110 16736
= 16861 7427
= 16736 1
= 16736 7730
refl 16736
law 16865
subst 16864 2763 7110 9429 16866
subst 16863 8244 8170 8251 16867
refl 16861
law 16869
subst 16862 16736 8170 16868 16870
* 1 16736
= 16737 16872
refl 16737
law 16874
subst 16873 356 7110 7750 16875
subst 16860 16861 14954 16871 16876
subst 16860 14954 12741 14981 16877
refl 16769
law 16879
subst 16859 16737 12741 16878 16880
subst 16770 16847 16773 16851 16881
subst 16770 16773 12747 16846 16882
subst 16770 12747 16735 16858 16883
subst 16740 356 5 16768 16884
* 356 7110
s 16886
+ 16887 1
= 16888 7110
imp 16889 89
all 16890
imp 16891 89
imp 16892 2276
= 8247 16886
imp 16894 89
all 16895
imp 16896 89
+ 7110 112
= 16898 16886
= 169 16886
imp 16900 89
all 16901
imp 16902 89
imp 16903 1126
all 16904
all 16905
* 16887 5
s 16907
= 1130 16908
imp 16909 89
all 16910
imp 16911 89
* 1 16908
+ 16913 240
= 17 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16912 16919
imp 16920 89
imp 16921 89
imp 16906 16922
imp 16923 89
imp 16924 89
imp 372 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
= 169 7110
imp 16934 89
all 16935
imp 16936 89
imp 16937 1126
all 16938
all 16939
* 8279 5
s 16941
= 239 16942
imp 16943 89
all 16944
imp 16945 89
* 1 16942
+ 16947 127
= 17 16948
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
imp 16946 16953
imp 16954 89
imp 16955 89
imp 16940 16956
imp 16957 89
imp 16958 89
imp 372 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 2283
imp 16968 89
imp 16969 89
imp 16933 16970
imp 16971 89
imp 16972 89
imp 16899 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16897 16987
imp 16988 89
imp 16893 16989
imp 16990 89
imp 16892 6497
imp 16967 6504
imp 16993 89
imp 16994 89
imp 16933 16995
imp 16996 89
imp 16997 89
imp 16899 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 16897 17012
imp 17013 89
imp 16992 17014
imp 17015 89
= 8186 16739
imp 2861 17017
imp 17016 17018
imp 16892 1694
imp 16967 1777
imp 17021 89
imp 17022 89
imp 16933 17023
imp 17024 89
imp 17025 89
imp 16899 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 16897 17040
imp 17041 89
imp 17020 17042
imp 17043 89
* 7110 5
= 17045 16739
imp 2861 17046
imp 17044 17047
all 17048
spec 2688 51 3968
spec 17049 17 17050
spec 17019 5 17051
subst 6528 356 7110 7750 3968
mp 16991 17052 17053
mp 16765 17054 3968
subst 8192 16738 16735 16885 17055
= 1 8186
refl 8184
law 17058
subst 17057 8184 7784 8209 17059
= 16733 621
* 17 356
refl 17062
law 17063
subst 17061 356 7110 7750 17064
subst 16734 15217 7784 15252 17065
subst 16734 7784 8184 17060 17066
subst 16734 8184 16735 17056 17067
subst 16732 356 193 3968 17068
mp 16725 16730 17069
mp 16723 3968 17070
intro 17071
gen 17072
mp 16707 16722 17073
intro 17074
dne 17075
mp 16704 3968 17076
intro 17077
gen 17078
mp 16667 16703 17079
intro 17080
dne 17081
intro 17082
gen 17083
mp 2977 16665 17084
intro 17085
imp 2760 89
all 17087
= 2692 17
imp 17089 89
all 17090
imp 17091 89
imp 17092 191
= 25 2690
imp 17094 89
all 17095
imp 17096 89
= 1326 2690
imp 2736 1968
imp 17099 89
imp 17100 89
imp 17098 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17097 17115
imp 17116 89
imp 17093 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
spec 2274 2690 3968
spec 17122 0 17123
= 5 356
= 51 193
imp 17126 89
all 17127
imp 1524 89
spec 198 51 3968
= 0 51
= 430 51
imp 17132 89
all 17133
imp 17134 89
spec 14543 51 14544
spec 434 0 3968
mp 17135 17136 17137
refl 51
law 17139
subst 426 51 0 3968 17140
mp 17131 17138 17141
intro 17142
mp 17129 17130 17143
= 17 356
* 356 193
= 220 17146
= 14554 17146
= 112 356
imp 17148 17149
spec 14562 356 14563
spec 17150 1 17151
= 621 8482
= 15209 1
+ 0 51
* 17155 17
* 17155 112
= 17157 1
+ 2690 51
* 356 17159
* 17160 5
* 17160 1
= 17162 2763
imp 2696 1694
imp 1575 1777
imp 17165 89
imp 17166 89
imp 2736 17167
imp 17168 89
imp 17169 89
imp 2702 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 2701 17184
imp 17185 89
imp 17164 17186
imp 17187 89
spec 2761 5 3968
mp 17188 17189 3968
subst 9306 5 51 17190 9355
* 17160 51
= 17192 1
= 1 2763
subst 17194 2763 7110 9429 9427
= 17192 52
= 17160 1
* 7110 17159
= 17198 7427
= 17159 1
spec 3 51 3968
= 17159 7730
= 2690 1
* 7110 0
mul0 7110
law 17205
* 1 0
= 2690 17207
refl 2690
law 17209
subst 17208 356 7110 7750 17210
subst 17203 17204 0 17206 17211
refl 17159
law 17213
subst 17202 2690 0 17212 17214
subst 17200 17155 51 17201 17215
refl 17198
law 17217
subst 17199 17159 51 17216 17218
* 1 17159
= 17160 17220
refl 17160
law 17222
subst 17221 356 7110 7750 17223
subst 17197 17198 9421 17219 17224
subst 17197 9421 7110 9424 17225
refl 17192
law 17227
subst 17196 17160 7110 17226 17228
subst 17193 9421 7110 9424 17229
subst 17193 7110 2763 17195 17230
subst 17163 51 5 17191 17231
* 356 17155
s 17233
+ 17234 1
= 17235 17155
imp 17236 89
all 17237
imp 17238 89
imp 17239 2276
+ 17155 1
= 17241 17233
imp 17242 89
all 17243
imp 17244 89
+ 17155 112
= 17246 17233
= 169 17233
imp 17248 89
all 17249
imp 17250 89
imp 17251 1126
all 17252
all 17253
* 17234 5
s 17255
= 1130 17256
imp 17257 89
all 17258
imp 17259 89
* 1 17256
+ 17261 240
= 17 17262
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 17260 17267
imp 17268 89
imp 17269 89
imp 17254 17270
imp 17271 89
imp 17272 89
imp 372 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
= 169 17155
imp 17282 89
all 17283
imp 17284 89
imp 17285 1126
all 17286
all 17287
s 17155
* 17289 5
s 17290
= 239 17291
imp 17292 89
all 17293
imp 17294 89
* 1 17291
+ 17296 127
= 17 17297
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 17295 17302
imp 17303 89
imp 17304 89
imp 17288 17305
imp 17306 89
imp 17307 89
imp 372 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 2283
imp 17317 89
imp 17318 89
imp 17281 17319
imp 17320 89
imp 17321 89
imp 17247 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17245 17336
imp 17337 89
imp 17240 17338
imp 17339 89
imp 17239 6497
imp 17316 6504
imp 17342 89
imp 17343 89
imp 17281 17344
imp 17345 89
imp 17346 89
imp 17247 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17245 17361
imp 17362 89
imp 17341 17363
imp 17364 89
= 17157 17162
imp 2760 17366
imp 17365 17367
imp 17239 1694
imp 17316 1777
imp 17370 89
imp 17371 89
imp 17281 17372
imp 17373 89
imp 17374 89
imp 17247 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17245 17389
imp 17390 89
imp 17369 17391
imp 17392 89
* 17155 5
= 17394 17162
imp 2760 17395
imp 17393 17396
all 17397
spec 2688 0 3968
spec 17398 17 17399
spec 17368 5 17400
= 1 17155
refl 17155
law 17403
subst 17402 17155 51 17201 17404
subst 6528 51 17155 17405 3968
mp 17340 17401 17406
mp 17188 17407 3968
subst 17158 17161 2763 17232 17408
= 1 17157
= 17157 563
refl 17156
law 17412
subst 17411 17155 51 17201 17413
subst 17158 7302 17 7396 17414
subst 17410 17156 17 17415 17413
subst 17154 17 17156 17416 15232
subst 17154 17156 2763 17409 17417
subst 17153 51 193 3968 17418
mp 17147 17152 17419
mp 17145 3968 17420
intro 17421
gen 17422
mp 17128 17144 17423
intro 17424
dne 17425
mp 17125 3968 17426
intro 17427
gen 17428
mp 17088 17124 17429
intro 17430
dne 17431
intro 17432
gen 17433
mp 2864 17086 17434
intro 17435
spec 2761 1 3968
mp 2760 17437 3968
intro 17438
gen 17439
mp 2762 17436 17440
intro 17441
imp 2696 1524
imp 2736 1584
imp 17444 89
imp 17445 89
imp 2702 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 2701 17460
imp 17461 89
imp 17443 17462
imp 17463 89
imp 2760 104
imp 17188 17465
all 17466
= 2692 112
imp 17468 89
all 17469
imp 17470 89
imp 17471 1694
= 113 2690
imp 17473 89
all 17474
imp 17475 89
= 2004 2690
imp 2736 2056
imp 17478 89
imp 17479 89
imp 17477 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17476 17494
imp 17495 89
imp 17472 17496
imp 17497 89
imp 17471 191
imp 2736 2081
imp 17500 89
imp 17501 89
imp 17477 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17476 17516
imp 17517 89
imp 17499 17518
imp 17519 89
imp 17520 104
imp 17498 17521
all 17522
all 17523
spec 2107 2690 3968
spec 17524 0 17525
spec 17467 1 17526
spec 17466 51 17527
mp 2760 17528 3968
spec 1605 2690 3968
mp 17464 17529 17530
intro 17531
gen 17532
mp 2762 17442 17533
intro 17534
s 3973
s 17536
+ 17537 1
= 17538 238
imp 17539 89
all 17540
imp 17541 89
imp 17542 191
= 239 17536
imp 17544 89
all 17545
imp 17546 89
= 1811 4346
= 169 8729
imp 17549 89
all 17550
imp 17551 89
imp 17552 1126
all 17553
all 17554
s 8910
s 17556
* 17557 5
s 17558
= 1130 17559
imp 17560 89
all 17561
imp 17562 89
* 1 17559
+ 17564 240
= 17 17565
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 17563 17570
imp 17571 89
imp 17572 89
imp 17555 17573
imp 17574 89
imp 17575 89
imp 372 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17584 1854
imp 17585 89
imp 17586 89
imp 17548 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17547 17601
imp 17602 89
imp 17543 17603
imp 17604 89
imp 17605 89
all 17606
s 3310
+ 17608 1
= 17609 17
imp 17610 89
all 17611
imp 17612 89
imp 17613 191
= 25 3310
imp 17615 89
all 17616
imp 17617 89
s 3323
= 1326 17619
= 169 8920
imp 17621 89
all 17622
imp 17623 89
imp 17624 1126
all 17625
all 17626
s 2372
* 17628 5
s 17629
= 1130 17630
imp 17631 89
all 17632
imp 17633 89
* 1 17630
+ 17635 240
= 17 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17634 17641
imp 17642 89
imp 17643 89
imp 17627 17644
imp 17645 89
imp 17646 89
imp 372 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 1968
imp 17656 89
imp 17657 89
imp 17620 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17618 17672
imp 17673 89
imp 17614 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
s 2680
spec 2274 17680 3968
spec 17679 168 17681
* 2434 17
+ 2355 51
* 356 17684
* 17685 5
= 17683 17686
* 5082 112
= 17688 1
* 2434 8482
* 5082 1074
= 17691 1
* 1 261
* 356 17693
* 5 238
* 356 17695
= 17696 1
* 2356 5
* 356 17698
* 17536 17
* 356 17700
= 17701 1
+ 9460 9460
+ 9460 17703
+ 9460 17704
+ 5 17705
+ 5 17706
= 1 7085
= 7085 1
+ 51 7791
+ 51 17710
* 17711 5
= 7448 1
* 17710 5
+ 358 17714
= 7457 1
+ 5 17714
= 7461 25
= 7456 1
* 7791 5
+ 358 17720
= 7466 1
+ 5 17720
= 7470 25
= 7465 1
* 7790 5
+ 148 17726
= 7475 1
+ 9460 17726
= 7479 14247
= 7474 1
* 7789 5
+ 148 17732
= 7484 1
+ 9460 17732
= 7488 14247
= 7483 1
+ 148 148
= 7492 1
+ 9460 148
= 7495 14247
refl 17740
law 17742
subst 17741 148 9460 14255 17743
= 7492 14403
refl 17738
law 17746
subst 17745 148 9460 14255 17747
subst 17739 17740 17703 17744 17748
= 9156 9165
* 784 1
+ 7498 59
= 17751 17752
all 17753
spec 80 112 3968
spec 17754 112 17755
spec 17750 5 17756
subst 17737 17738 17703 17749 17757
refl 17735
law 17759
subst 17736 17732 17703 17758 17760
+ 1 7483
= 7484 17762
refl 17733
law 17764
subst 17763 148 9460 14255 17765
subst 17734 17735 17704 17761 17766
* 7444 1
+ 9104 9156
= 17768 17769
spec 17754 7789 17755
spec 17770 5 17771
subst 17731 17733 17704 17767 17772
refl 17729
law 17774
subst 17730 17726 17704 17773 17775
+ 1 7474
= 7475 17777
refl 17727
law 17779
subst 17778 148 9460 14255 17780
subst 17728 17729 17705 17776 17781
* 7445 1
+ 9104 17768
= 17783 17784
spec 17754 7790 17755
spec 17785 5 17786
subst 17725 17727 17705 17782 17787
refl 17723
law 17789
subst 17724 17720 17705 17788 17790
+ 1 7465
= 7466 17792
refl 17721
law 17794
subst 17793 358 5 14405 17795
subst 17722 17723 17706 17791 17796
* 7446 1
+ 55 17783
= 17798 17799
spec 7433 7791 7434
spec 17800 5 17801
subst 17719 17721 17706 17797 17802
refl 17717
law 17804
subst 17718 17714 17706 17803 17805
+ 1 7456
= 7457 17807
refl 17715
law 17809
subst 17808 358 5 14405 17810
subst 17716 17717 17707 17806 17811
* 7447 1
+ 55 17798
= 17813 17814
spec 7433 17710 7434
spec 17815 5 17816
subst 17713 17715 17707 17812 17817
= 7085 12330
= 7084 1
+ 51 7789
* 7110 17821
= 7588 1
+ 17821 17821
= 7592 1
+ 7789 17821
+ 51 17826
= 7596 430
= 7595 1
+ 51 7790
+ 112 17830
+ 127 430
+ 51 128
= 17832 17833
+ 240 8
+ 5 3317
= 17835 17836
all 17837
spec 34 112 3968
spec 17838 51 17839
spec 17834 7790 17840
+ 112 17821
+ 112 17842
= 7613 128
spec 17834 7789 17840
refl 17843
law 17846
subst 17844 17842 17830 17845 17847
+ 7443 1
+ 127 128
= 17849 17850
+ 784 1
= 17852 17835
all 17853
spec 23 112 3968
spec 17854 112 17855
spec 17851 17821 17856
subst 17829 17843 17831 17848 17857
subst 17829 17831 17710 17841 17858
refl 17827
law 17860
subst 17828 17826 17710 17859 17861
+ 7587 1
+ 51 17849
= 17863 17864
spec 5124 7789 5125
spec 17865 17821 17866
subst 17825 17827 17711 17862 17867
* 51 17821
+ 17869 17869
= 7642 1
+ 17821 17869
= 7646 17863
= 7641 1
* 51 7789
+ 7650 17875
= 7652 1
+ 51 17875
= 7656 430
= 7651 1
= 7661 1
= 7665 128
spec 56 112 3968
refl 8197
law 17884
subst 17882 7305 112 17883 17885
+ 1 7660
= 7661 17887
refl 8194
law 17889
subst 17888 7305 112 17883 17890
subst 17881 8197 7789 17886 17891
* 51 128
+ 7660 55
= 17893 17894
spec 7364 112 7365
spec 17895 112 17896
subst 17880 8194 7789 17892 17897
refl 17878
law 17899
subst 17879 17875 7789 17898 17900
+ 1 7651
= 7652 17902
refl 17876
law 17904
subst 17903 7650 51 7689 17905
subst 17877 17878 17821 17901 17906
spec 7696 7789 7697
subst 17874 17876 17821 17907 17908
refl 17872
law 17910
subst 17873 17869 17821 17909 17911
+ 1 7641
= 7642 17913
refl 17870
law 17915
subst 17914 17869 17821 17909 17916
subst 17871 17872 17824 17912 17917
spec 7429 17821 7435
subst 17823 17870 17824 17918 17919
subst 17823 17824 17711 17868 17920
* 7110 17684
= 7712 7427
= 7083 1
+ 7789 51
= 7716 1
+ 112 2775
spec 17834 112 17840
+ 112 2434
= 7721 128
refl 17929
law 17931
subst 17930 2434 2775 14419 17932
spec 17851 51 17856
subst 17926 17929 17927 17933 17934
subst 17926 17927 17821 17928 17935
= 7083 7730
= 3973 1
= 7733 1
spec 7429 112 7435
subst 17939 8194 7789 17892 17940
= 3973 9013
refl 2355
law 17943
subst 17942 356 7110 7750 17944
subst 17938 8186 7789 17941 17945
refl 17684
law 17947
subst 17937 2355 7789 17946 17948
subst 17924 17925 17821 17936 17949
refl 17922
law 17951
subst 17923 17684 17821 17950 17952
* 1 7083
= 7084 17954
refl 17685
law 17956
subst 17955 356 7110 7750 17957
subst 17820 17922 17822 17953 17958
subst 17820 17822 17711 17921 17959
refl 17686
law 17961
subst 17819 17685 17711 17960 17962
subst 17709 17712 17707 17818 17963
subst 17708 17686 17707 17964 17962
+ 5 17703
* 7110 17966
* 7110 7972
= 17968 1
+ 17966 17966
+ 7972 7972
= 17971 1
+ 17703 17966
+ 5 17973
+ 7097 7972
+ 17 17975
= 17976 25
= 17975 1
+ 5 17704
+ 9460 17979
+ 7096 25
+ 17 14247
= 17981 17982
+ 1004 8
+ 5 7152
= 17984 17985
all 17986
spec 34 9460 3968
spec 17987 5 17988
spec 17983 17704 17989
+ 9460 17966
+ 9460 17991
+ 7096 7995
= 17993 14247
spec 17983 17703 17989
refl 17992
law 17996
subst 17994 17991 17979 17995 17997
+ 7097 1
+ 7096 14247
= 17999 18000
+ 1004 5
+ 18002 1
= 18003 17984
all 18004
spec 23 9460 3968
spec 18005 9460 18006
spec 18001 17966 18007
subst 17978 17992 17980 17998 18008
subst 17978 17980 17706 17990 18009
refl 17974
law 18011
subst 17977 17973 17706 18010 18012
+ 7972 1
+ 17 17999
= 18014 18015
+ 112 8
= 159 18017
all 18018
spec 23 5 3968
spec 18019 17703 18020
spec 18016 17966 18021
subst 17972 17974 17707 18013 18022
* 51 17966
+ 18024 18024
* 51 7972
+ 18026 18026
= 18027 1
+ 17966 18024
+ 7972 18026
= 18030 18014
= 18026 1
* 51 17703
+ 358 18033
+ 7302 7333
= 18035 1
+ 5 18033
+ 17 7333
= 18038 25
= 7333 1
* 51 9460
+ 18041 18041
= 7342 1
+ 9460 18041
= 7345 14247
spec 56 9460 3968
refl 18044
law 18047
subst 18045 18041 9460 18046 18048
+ 1 7322
= 7342 18050
refl 18042
law 18052
subst 18051 18041 9460 18046 18053
subst 18043 18044 17703 18049 18054
* 51 14247
+ 7322 55
= 18056 18057
spec 7364 9460 7365
spec 18058 9460 18059
subst 18040 18042 17703 18055 18060
refl 18037
law 18062
subst 18039 18033 17703 18061 18063
+ 1 7333
= 18035 18065
refl 18034
law 18067
subst 18066 358 5 14405 18068
subst 18036 18037 17966 18064 18069
* 51 25
+ 7302 55
= 18071 18072
spec 7364 5 7365
spec 18073 17703 18074
subst 18032 18034 17966 18070 18075
refl 18029
law 18077
subst 18031 18024 17966 18076 18078
+ 1 18026
= 18027 18080
refl 18025
law 18082
subst 18081 18024 17966 18076 18083
subst 18028 18029 17970 18079 18084
spec 7429 17966 7435
subst 17969 18025 17970 18085 18086
subst 17969 17970 17707 18023 18087
* 7110 17698
* 7110 17700
= 18090 7427
= 17700 1
* 17821 5
* 7587 17
= 18094 1
+ 358 17732
+ 7302 7483
= 18097 1
+ 5 17732
+ 17 7483
= 18100 25
refl 18099
law 18102
subst 18101 17732 17703 17758 18103
= 18097 17762
refl 18096
law 18106
subst 18105 358 5 14405 18107
subst 18098 18099 17966 18104 18108
= 9147 9157
spec 7433 7789 7434
spec 18110 5 18111
subst 18095 18096 17966 18109 18112
= 17700 12330
= 17536 1
s 7789
= 1 7716
+ 7789 0
s 18118
+ 7443 0
s 18120
= 18121 193
add0 7789
law 18123
refl 18119
law 18125
subst 18122 18118 7789 18124 18126
addS 7789 0
law 18128
subst 17926 18119 18116 18127 18129
refl 17925
law 18131
subst 18117 17925 18116 18130 18132
= 17536 193
refl 2356
law 18135
subst 18134 2355 7789 17946 18136
subst 18115 18116 17925 18133 18137
subst 18115 17925 17821 17936 18138
refl 17698
law 18140
subst 18114 2356 17821 18139 18141
subst 18092 18093 17966 18113 18142
refl 18089
law 18144
subst 18091 17698 17966 18143 18145
* 1 17700
= 17701 18147
refl 17699
law 18149
subst 18148 356 7110 7750 18150
subst 17702 18089 17967 18146 18151
subst 17702 17967 17707 18088 18152
subst 17702 17707 17686 17965 18153
= 17696 8482
= 1 17700
+ 17536 1
= 18157 127
imp 18158 89
all 18159
imp 18160 89
imp 18161 1694
= 128 3973
imp 18163 89
all 18164
imp 18165 89
= 1700 4345
= 169 8728
imp 18168 89
all 18169
imp 18170 89
imp 18171 1126
all 18172
all 18173
* 17556 5
s 18175
= 1130 18176
imp 18177 89
all 18178
imp 18179 89
* 1 18176
+ 18181 240
= 17 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18180 18187
imp 18188 89
imp 18189 89
imp 18174 18190
imp 18191 89
imp 18192 89
imp 372 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18201 1780
imp 18202 89
imp 18203 89
imp 18167 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18166 18218
imp 18219 89
imp 18162 18220
imp 18221 89
= 17609 241
imp 18223 89
all 18224
imp 18225 89
imp 18226 191
= 1130 3310
imp 18228 89
all 18229
imp 18230 89
= 3455 17619
imp 17655 3521
imp 18233 89
imp 18234 89
imp 18232 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18231 18249
imp 18250 89
imp 18227 18251
imp 18252 89
* 1 238
= 17700 18254
imp 18253 18255
imp 3407 18256
imp 8713 1694
imp 1477 1777
imp 18259 89
imp 18260 89
imp 8756 18261
imp 18262 89
imp 18263 89
imp 8719 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 8718 18278
imp 18279 89
imp 18258 18280
imp 18281 89
s 2369
+ 18283 1
= 18284 459
imp 18285 89
all 18286
imp 18287 89
imp 18288 191
= 3284 2369
imp 18290 89
all 18291
imp 18292 89
+ 1336 112
= 18294 2381
s 8720
= 169 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 1126
all 18301
all 18302
s 8729
* 18304 5
s 18305
= 1130 18306
imp 18307 89
all 18308
imp 18309 89
* 1 18306
+ 18311 240
= 17 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 18310 18317
imp 18318 89
imp 18319 89
imp 18303 18320
imp 18321 89
imp 18322 89
imp 372 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
s 1441
= 169 18332
imp 18333 89
all 18334
imp 18335 89
imp 18336 1126
all 18337
all 18338
s 1450
* 18340 5
s 18341
= 239 18342
imp 18343 89
all 18344
imp 18345 89
* 1 18342
+ 18347 127
= 17 18348
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 18346 18353
imp 18354 89
imp 18355 89
imp 18339 18356
imp 18357 89
imp 18358 89
imp 372 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 1851
imp 18368 89
imp 18369 89
imp 18331 18370
imp 18371 89
imp 18372 89
imp 18295 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18293 18387
imp 18388 89
imp 18289 18389
imp 18390 89
* 3310 5
= 18392 9271
imp 18391 18393
imp 18282 18394
all 18395
= 8899 112
imp 18397 89
all 18398
imp 18399 89
imp 18400 1694
= 113 4345
imp 18402 89
all 18403
imp 18404 89
= 2004 8910
imp 8947 2056
imp 18407 89
imp 18408 89
imp 18406 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18405 18423
imp 18424 89
imp 18401 18425
imp 18426 89
s 4346
+ 18428 1
= 18429 261
imp 18430 89
all 18431
imp 18432 89
imp 18433 191
= 401 4346
imp 18435 89
all 18436
imp 18437 89
= 2145 17556
s 8912
= 169 18440
imp 18441 89
all 18442
imp 18443 89
imp 18444 1126
all 18445
all 18446
s 8920
* 18448 5
s 18449
= 1130 18450
imp 18451 89
all 18452
imp 18453 89
* 1 18450
+ 18455 240
= 17 18456
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
imp 18454 18461
imp 18462 89
imp 18463 89
imp 18447 18464
imp 18465 89
imp 18466 89
imp 372 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 2184
imp 18476 89
imp 18477 89
imp 18439 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 18438 18492
imp 18493 89
imp 18434 18494
imp 18495 89
* 2369 5
= 18497 2579
imp 18496 18498
imp 18427 18499
all 18500
all 18501
spec 2585 2355 3968
spec 18502 112 18503
spec 18396 5 18504
spec 18257 1 18505
mp 18222 18506 3968
mp 17605 18507 3968
subst 18156 17698 17693 18508 18141
refl 17694
law 18510
subst 18155 17693 17698 18509 18511
subst 17697 17699 17686 18154 18512
+ 563 563
+ 1 18514
+ 1 18515
= 1 17696
+ 1 563
* 7110 18518
+ 5 10383
* 7110 18520
= 18521 1
+ 18518 18518
+ 18520 18520
= 18524 1
+ 563 18518
+ 1 18526
+ 10383 18520
+ 5 18528
= 18529 8
+ 10383 8
+ 10383 1
+ 5 18532
= 18531 18533
* 17 240
+ 18535 8
+ 18535 1
+ 5 18537
= 18536 18538
all 18539
spec 34 563 3968
spec 18540 1 18541
spec 18534 563 18542
refl 18527
law 18544
subst 18530 18526 18515 18543 18545
+ 18520 1
= 18547 18533
spec 22 563 9050
spec 18548 18518 18549
subst 18525 18527 18516 18546 18550
* 51 18518
+ 18552 18552
* 51 18520
+ 18554 18554
= 18555 1
+ 18518 18552
+ 18520 18554
= 18558 18547
= 18554 1
* 51 563
+ 55 18561
* 51 10383
+ 358 18563
= 18564 1
+ 1 18561
+ 5 18563
= 18567 8
spec 56 563 3968
refl 18566
law 18570
subst 18568 18561 563 18569 18571
+ 1 18563
= 18564 18573
refl 18562
law 18575
subst 18574 55 1 9077 18576
subst 18565 18566 18518 18572 18577
spec 7363 563 9082
subst 18560 18562 18518 18578 18579
refl 18557
law 18581
subst 18559 18552 18518 18580 18582
+ 1 18554
= 18555 18584
refl 18553
law 18586
subst 18585 18552 18518 18580 18587
subst 18556 18557 18523 18583 18588
spec 7429 18518 7435
subst 18522 18553 18523 18589 18590
subst 18522 18523 18516 18551 18591
* 7110 17693
* 7110 17695
= 18594 7427
= 17695 1
* 1 2775
* 5 3998
= 18598 1
+ 52 563
* 5 51
+ 18601 10383
+ 1 10383
= 18602 18603
spec 53 1 3968
refl 18600
law 18606
subst 18604 52 1 18605 18607
* 5 430
+ 18601 59
= 18609 18610
spec 74 1 3968
spec 73 51 18612
spec 18611 112 18613
subst 18599 18600 18518 18608 18614
= 17695 59
refl 17693
law 18617
subst 18616 261 2775 14436 18618
subst 18596 18597 18518 18615 18619
refl 18593
law 18621
subst 18595 17693 18518 18620 18622
* 1 17695
= 17696 18624
subst 18625 356 7110 7750 18511
subst 17697 18593 18519 18623 18626
subst 17697 18519 18516 18592 18627
subst 18517 17694 18516 18628 18511
+ 1 1
* 2775 18630
+ 5 5
* 3998 18632
= 18633 1
+ 18630 18514
+ 18632 1
+ 5 8
= 18636 18637
spec 22 1 9050
spec 18638 18514 18639
* 51 18630
* 112 18630
+ 18641 18642
* 51 18632
* 127 18632
+ 18644 18645
= 18646 1
+ 18630 18642
+ 18632 18645
= 18649 18636
= 18645 1
+ 621 621
+ 14454 14454
= 18653 1
+ 563 621
+ 10383 14454
= 18656 18532
spec 14253 1 14254
refl 18655
law 18659
subst 18657 621 563 18658 18660
+ 1 14454
= 18653 18662
refl 18652
law 18664
subst 18663 621 563 18658 18665
subst 18654 18655 18514 18661 18666
* 240 8
+ 9106 7498
= 18668 18669
all 18670
spec 74 112 3968
spec 18671 1 18672
spec 15247 1 18673
subst 18651 18652 18514 18667 18674
refl 18648
law 18676
subst 18650 18642 18514 18675 18677
+ 1 18645
= 18646 18679
= 18644 1
+ 358 358
= 18682 1
+ 1 55
+ 5 358
= 18685 8
refl 18684
law 18687
subst 18686 55 1 9077 18688
+ 1 358
= 18682 18690
refl 7428
law 18692
subst 18691 55 1 9077 18693
subst 18683 18684 18630 18689 18694
spec 7363 1 9082
subst 18681 7428 18630 18695 18696
refl 18643
law 18698
subst 18680 18641 18630 18697 18699
subst 18647 18648 18635 18678 18700
spec 14410 18630 14411
subst 18634 18643 18635 18701 18702
subst 18634 18635 18516 18640 18703
* 2775 8482
* 3998 1074
= 18706 9101
= 1074 1
= 17045 1
spec 7429 1 7435
subst 18709 7428 18630 18695 18710
= 1074 64
refl 8482
law 18713
subst 18712 356 7110 7750 18714
subst 18708 7427 18630 18711 18715
refl 18705
law 18717
subst 18707 8482 18630 18716 18718
* 1 1074
= 17691 18720
refl 17690
law 18722
subst 18721 2434 2775 14419 18723
subst 17692 18705 18631 18719 18724
subst 17692 18631 18516 18704 18725
subst 17692 18516 17694 18629 18726
subst 17692 17694 17686 18513 18727
= 8478 17691
= 1 112
* 356 5082
s 18731
+ 18732 1
= 18733 5082
imp 18734 89
all 18735
imp 18736 89
imp 18737 2276
+ 5082 1
= 18739 18731
imp 18740 89
all 18741
imp 18742 89
+ 8785 112
= 18744 8786
= 169 8621
imp 18746 89
all 18747
imp 18748 89
imp 18749 1126
all 18750
all 18751
s 8801
* 18753 5
s 18754
= 1130 18755
imp 18756 89
all 18757
imp 18758 89
* 1 18755
+ 18760 240
= 17 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 18759 18766
imp 18767 89
imp 18768 89
imp 18752 18769
imp 18770 89
imp 18771 89
imp 372 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
= 169 8620
imp 18781 89
all 18782
imp 18783 89
imp 18784 1126
all 18785
all 18786
s 8799
* 18788 5
s 18789
= 239 18790
imp 18791 89
all 18792
imp 18793 89
* 1 18790
+ 18795 127
= 17 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18794 18801
imp 18802 89
imp 18803 89
imp 18787 18804
imp 18805 89
imp 18806 89
imp 372 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 2283
imp 18816 89
imp 18817 89
imp 18780 18818
imp 18819 89
imp 18820 89
imp 18745 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18743 18835
imp 18836 89
imp 18738 18837
imp 18838 89
imp 18226 1694
imp 3518 1777
imp 18841 89
imp 18842 89
imp 17655 18843
imp 18844 89
imp 18845 89
imp 18232 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18231 18860
imp 18861 89
imp 18840 18862
imp 18863 89
imp 8596 2550
imp 18864 18865
imp 18288 1694
imp 18367 1777
imp 18868 89
imp 18869 89
imp 18331 18870
imp 18871 89
imp 18872 89
imp 18295 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18293 18887
imp 18888 89
imp 18867 18889
imp 18890 89
imp 8602 191
imp 8684 1851
imp 18893 89
imp 18894 89
imp 8649 18895
imp 18896 89
imp 18897 89
imp 8610 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 8608 18912
imp 18913 89
imp 18892 18914
imp 18915 89
imp 18916 2550
imp 18891 18917
all 18918
spec 2554 112 3968
spec 18919 1 18920
spec 18866 17 18921
mp 17605 18922 3968
mp 18839 18923 3968
refl 17
law 18925
subst 18730 17 8482 18924 18926
subst 18729 8482 17 18927 18723
subst 17689 17690 17686 18728 18928
mp 17687 3968 18929
intro 18930
gen 18931
mp 17607 17682 18932
intro 18933
dne 18934
intro 18935
intro 18936
gen 18937
gen 18938
gen 18939
mp 2689 17535 18940
intro 18941
imp 1998 89
= 1130 5
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
= 8 240
imp 18949 89
all 18950
imp 18951 89
imp 18948 18952
spec 1609 112 3968
spec 18953 17 18954
mp 18943 18955 3968
* 5 261
= 14168 18957
imp 1129 6864
imp 18959 89
imp 18960 89
imp 372 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
spec 1324 127 3968
* 17 238
= 14180 18973
* 459 127
* 112 241
= 18975 18976
imp 1227 89
all 18978
spec 1324 17 3968
* 1166 240
* 127 459
= 18981 18982
= 69 193
imp 18984 89
all 18985
= 59 0
imp 18987 89
spec 198 59 3968
= 0 59
spec 14543 59 14544
= 430 148
imp 18992 89
all 18993
imp 18994 89
imp 612 18995
imp 802 18996
spec 619 5 3968
spec 18997 1 18998
= 401 1746
imp 19000 89
all 19001
imp 19002 89
+ 1751 112
= 17 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19003 19009
imp 19010 89
imp 19011 89
imp 1743 19012
imp 19013 89
imp 19014 89
imp 372 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 612
spec 1959 377 3968
spec 19024 5 19025
mp 2053 19026 3968
mp 608 18999 19027
= 401 1168
imp 19029 89
all 19030
imp 19031 89
+ 1173 112
= 17 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19032 19038
imp 19039 89
imp 19040 89
imp 1165 19041
imp 19042 89
imp 19043 89
imp 372 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 612
spec 1959 112 3968
spec 19053 1 19054
mp 1227 19055 3968
mp 612 19028 19056
mp 616 18991 19057
= 1 69
refl 59
law 19060
subst 19059 59 0 3968 19061
mp 18990 19058 19062
intro 19063
mp 18988 18989 19064
* 1131 377
* 240 1166
= 19066 19067
* 19066 193
* 19067 193
= 19069 19070
* 1336 464
* 19072 193
* 377 1131
* 19074 193
= 19073 19075
= 19072 19074
imp 19076 19077
* 1744 516
* 19079 193
= 19080 221
= 19079 5
imp 19081 19082
all 19083
spec 229 19066 3968
spec 19084 19067 19085
spec 19078 1 19086
* 19072 1
* 19074 1
= 19088 19089
* 19072 677
= 19091 1
* 69 377
* 1131 19093
* 19067 69
* 677 464
* 1336 19096
= 19097 1
* 1131 112
* 1336 127
= 19100 1
* 14470 5
* 19102 240
* 19099 17
* 19104 377
= 19105 1
* 5 18535
* 240 464
* 17 19108
* 5 19109
+ 19107 19110
* 19074 677
= 1 19112
= 19112 1
+ 240 19108
* 19115 10092
* 377 516
+ 377 19117
* 17 112
* 19118 19119
= 19120 1
* 240 10092
* 19108 10092
+ 19122 19123
* 377 19119
* 19117 19119
+ 19125 19126
= 19127 1
+ 19107 19123
* 17 12332
+ 19130 19126
+ 19130 1
= 19131 19132
= 19126 1
* 17 464
* 5 19135
* 240 19136
* 112 516
* 17 19138
* 377 19139
= 19140 1
* 240 19135
* 5 19142
* 377 19138
* 17 19144
= 19145 70
= 19144 1
* 18535 464
* 12332 1
* 112 7517
= 19149 19150
* 14454 1
* 127 59
= 19152 19153
all 19154
spec 86 17 3968
spec 19155 240 19156
spec 19151 464 19157
* 240 17
* 19159 464
* 377 112
* 19161 516
* 1 516
= 19162 19163
* 1 377
= 7517 19165
spec 66 240 3968
spec 19166 17 19167
refl 19160
law 19169
subst 19164 19159 18535 19168 19170
= 1 19162
* 19161 1
* 377 621
= 19173 19174
* 464 5
* 19176 1
* 464 59
= 19177 19178
all 19179
spec 86 240 3968
spec 19180 17 19181
spec 19175 464 19182
subst 19172 19160 19142 19183 19170
subst 19147 19160 19148 19171 19184
subst 19147 19148 19109 19158 19185
refl 19143
law 19187
subst 19146 19142 19109 19186 19188
* 1035 19135
* 9036 1
* 17 7517
= 19191 19192
* 148 1
* 112 59
= 19194 19195
all 19196
spec 86 5 3968
spec 19197 240 19198
spec 19193 19135 19199
* 9106 19135
* 6988 19138
* 1 19138
= 19202 19203
spec 19166 5 19167
refl 19201
law 19206
subst 19204 9106 1035 19205 19207
= 1 19202
* 6988 1
* 377 70
= 19210 19211
spec 19180 5 19181
spec 19212 19135 19213
subst 19209 19201 19137 19214 19207
subst 19141 19201 19190 19208 19215
subst 19141 19190 19143 19200 19216
subst 19141 19143 19110 19189 19217
* 464 10092
* 240 19219
* 516 19119
* 377 19221
= 19222 7517
= 19221 1
* 5 7003
* 516 112
* 17 19226
= 19227 70
* 516 1
= 19229 19163
spec 66 464 3968
spec 19230 17 19231
refl 19225
law 19233
subst 19228 7003 19135 19232 19234
* 465 17
* 17 516
* 19237 1
* 17 19229
= 19238 19239
spec 19197 464 19198
spec 19240 17 19241
* 19176 17
* 516 17
* 19244 112
= 19245 563
spec 19230 5 19231
refl 19243
law 19248
subst 19246 19176 465 19247 19249
= 1 19245
* 19244 1
* 516 70
= 19252 19253
* 954 5
* 19255 1
* 954 59
= 19256 19257
all 19258
spec 86 464 3968
spec 19259 5 19260
spec 19254 17 19261
subst 19251 19243 19219 19262 19249
subst 19224 19243 19236 19250 19263
subst 19224 19236 19225 19242 19264
subst 19224 19225 19136 19235 19265
refl 19220
law 19267
subst 19223 19219 19136 19266 19268
* 19117 1
* 377 19229
= 19270 19271
spec 19180 464 19181
spec 19272 10092 19273
subst 19134 19220 19137 19269 19274
subst 19134 19137 19110 19218 19275
refl 19129
law 19277
subst 19133 19123 19110 19276 19278
+ 1 19126
= 19127 19280
= 19125 1
* 5 19159
* 17 19161
= 19284 70
refl 19283
law 19286
subst 19285 19159 18535 19168 19287
* 1035 17
spec 19193 17 19199
* 9106 17
* 6988 112
= 19292 563
refl 19291
law 19294
subst 19293 9106 1035 19205 19295
= 1 19292
spec 19212 17 19213
subst 19297 19291 19122 19298 19295
subst 19282 19291 19289 19296 19299
subst 19282 19289 19283 19290 19300
subst 19282 19283 19107 19288 19301
refl 19124
law 19303
subst 19281 19122 19107 19302 19304
subst 19128 19129 19111 19279 19305
* 19118 1
+ 7517 19270
= 19307 19308
+ 464 5
* 19310 1
* 464 1
+ 19312 59
= 19311 19313
all 19314
spec 80 240 3968
spec 19315 19108 19316
spec 19309 10092 19317
subst 19121 19124 19111 19306 19318
* 19115 69
* 19118 677
= 19321 19307
= 621 563
spec 66 17 3968
spec 19323 5 19324
refl 19320
law 19326
subst 19322 69 10092 19325 19327
* 1 677
= 19112 19329
= 19074 1
* 240 3795
* 377 4193
= 19333 1
* 240 51
+ 19335 19108
* 377 51
+ 19337 19117
+ 1 19117
= 19338 19339
spec 53 240 3968
refl 19336
law 19342
subst 19340 19335 240 19341 19343
* 377 430
+ 19337 7517
= 19345 19346
* 464 8
+ 19176 19312
= 19348 19349
all 19350
spec 74 240 3968
spec 19351 51 19352
spec 19347 464 19353
subst 19334 19336 19115 19344 19354
= 19074 7517
= 1131 1
+ 516 1
+ 1 516
= 19358 19359
spec 15 464 3968
spec 19360 51 19361
= 1 8497
= 8497 1
+ 464 0
s 19365
+ 516 0
s 19367
= 19368 193
add0 464
law 19370
refl 19366
law 19372
subst 19369 19365 464 19371 19373
addS 464 0
law 19375
subst 19364 19366 1166 19374 19376
refl 8785
law 19378
subst 19363 8785 1166 19377 19379
subst 19357 8785 3795 19362 19380
refl 19067
law 19382
subst 19356 1166 3795 19381 19383
subst 19331 19332 19115 19355 19384
refl 19095
law 19386
subst 19330 19067 19115 19385 19387
subst 19114 19320 19116 19328 19388
subst 19114 19116 19111 19319 19389
subst 19113 19095 19111 19390 19387
+ 10092 19136
* 19392 240
+ 19119 19139
* 19394 377
= 19395 1
* 10092 240
* 19136 240
+ 19397 19398
* 19119 377
* 19139 377
+ 19400 19401
= 19402 1
+ 19107 19398
+ 19130 19401
= 19405 19132
= 19401 1
* 19135 240
* 5 19408
* 19138 377
* 17 19410
= 19411 70
= 19410 1
* 17 12075
* 516 377
* 112 19415
= 19416 621
spec 19230 240 19231
refl 19414
law 19419
subst 19417 12075 19108 19418 19420
* 19138 1
* 112 19229
= 19422 19423
spec 19155 464 19156
spec 19424 240 19425
subst 19413 19414 19109 19421 19426
refl 19409
law 19428
subst 19412 19408 19109 19427 19429
* 19139 1
* 17 19422
= 19431 19432
spec 19197 19135 19198
spec 19433 240 19434
subst 19407 19409 19110 19430 19435
refl 19404
law 19437
subst 19406 19398 19110 19436 19438
+ 1 19401
= 19402 19440
* 19119 1
* 17 621
= 19442 19443
spec 19197 17 19198
spec 19444 240 19445
refl 19399
law 19447
subst 19441 19397 19107 19446 19448
subst 19403 19404 19111 19439 19449
* 19394 1
+ 19442 19431
= 19451 19452
* 112 127
+ 19454 5
* 19455 1
* 19454 1
+ 19457 59
= 19456 19458
all 19459
spec 80 10092 3968
spec 19460 19136 19461
spec 19453 240 19462
subst 19396 19399 19111 19450 19463
= 19105 19165
= 19104 1
+ 17 19135
* 19467 5
+ 112 19138
* 19469 17
= 19470 1
* 19135 5
+ 69 19472
* 19138 17
+ 677 19474
= 19475 1
+ 10092 19472
+ 19119 19474
+ 19119 1
= 19478 19479
= 19474 1
* 17 465
* 112 19237
= 19483 1
* 10092 464
spec 19444 464 19445
* 69 464
* 677 516
= 19488 19163
refl 19487
law 19490
subst 19489 69 10092 19325 19491
= 1 19488
* 677 1
* 112 70
= 19494 19495
spec 19155 5 19156
spec 19496 464 19497
subst 19493 19487 19482 19498 19491
subst 19484 19487 19485 19492 19499
subst 19484 19485 19136 19486 19500
* 17 19176
* 112 19244
= 19503 621
refl 19502
law 19505
subst 19504 19176 465 19247 19506
spec 19424 5 19425
subst 19481 19502 19482 19507 19508
subst 19481 19482 19136 19501 19509
refl 19477
law 19511
subst 19480 19472 19136 19510 19512
+ 1 19474
= 19475 19514
refl 19473
law 19516
subst 19515 69 10092 19325 19517
subst 19476 19477 19392 19513 19518
* 19469 1
+ 621 19422
= 19520 19521
* 7275 1
+ 9104 59
= 19523 19524
all 19525
spec 80 17 3968
spec 19526 19135 19527
spec 19522 5 19528
subst 19471 19473 19392 19519 19529
= 19104 12330
= 19099 1
* 3795 17
* 4193 112
= 19534 1
+ 7302 7003
+ 7305 19226
= 19537 1
+ 17 7003
+ 112 19226
= 19540 113
refl 19539
law 19542
subst 19541 7003 19135 19232 19543
+ 1 19226
= 19537 19545
refl 19536
law 19547
subst 19546 7302 17 7396 19548
subst 19538 19539 19467 19544 19549
* 4193 1
+ 55 19229
= 19551 19552
spec 7433 464 7434
spec 19553 17 19554
subst 19535 19536 19467 19550 19555
= 19099 563
refl 14470
law 19558
subst 19557 1166 3795 19381 19559
subst 19532 19533 19467 19556 19560
refl 19102
law 19562
subst 19531 14470 19467 19561 19563
subst 19466 19468 19392 19530 19564
refl 19103
law 19566
subst 19465 19102 19392 19565 19567
subst 19106 19393 19111 19464 19568
subst 19106 19111 19095 19391 19569
= 1 19105
* 1744 240
s 19572
+ 19573 1
= 19574 1822
imp 19575 89
all 19576
imp 19577 89
+ 1827 19572
= 17 19579
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
imp 19578 19584
imp 19585 89
imp 19586 89
imp 1819 19587
imp 19588 89
imp 19589 89
imp 372 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
* 1709 377
s 19599
+ 19600 1
= 19601 1893
imp 19602 89
all 19603
imp 19604 89
+ 1898 19599
= 17 19606
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 19605 19611
imp 19612 89
imp 19613 89
imp 1890 19614
imp 19615 89
imp 19616 89
imp 372 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
+ 1166 127
= 19626 1131
+ 2154 1
= 19628 1131
imp 19629 89
all 19630
imp 19631 89
= 240 0
imp 19632 19633
+ 1131 1
= 19635 1336
imp 19636 89
all 19637
imp 19638 89
+ 1709 112
= 19640 1450
s 6220
= 169 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 1126
all 19647
all 19648
s 1404
s 19650
* 19651 5
s 19652
= 1130 19653
imp 19654 89
all 19655
imp 19656 89
* 1 19653
+ 19658 240
= 17 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19657 19664
imp 19665 89
imp 19666 89
imp 19649 19667
imp 19668 89
imp 19669 89
imp 372 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
s 5922
= 169 19679
imp 19680 89
all 19681
imp 19682 89
imp 19683 1126
all 19684
all 19685
s 18332
* 19687 5
s 19688
= 239 19689
imp 19690 89
all 19691
imp 19692 89
* 1 19689
+ 19694 127
= 17 19695
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 19693 19700
imp 19701 89
imp 19702 89
imp 19686 19703
imp 19704 89
imp 19705 89
imp 372 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
* 59 954
= 19715 17
imp 19716 89
imp 1227 19717
imp 19718 89
imp 19719 89
imp 19714 19720
imp 19721 89
imp 19722 89
imp 19678 19723
imp 19724 89
imp 19725 89
imp 19641 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
all 19738
imp 19739 89
imp 19639 19740
imp 19741 89
imp 19634 19742
imp 19743 89
+ 1820 1
= 19745 1336
imp 19746 89
all 19747
imp 19748 89
= 377 0
imp 19749 19750
+ 1336 1
= 19752 1744
imp 19753 89
all 19754
imp 19755 89
+ 1450 112
= 19757 1413
v n18
s 19759
= 169 19760
imp 19761 89
all 19762
imp 19763 89
imp 19764 1126
all 19765
all 19766
s 19679
* 19768 5
s 19769
= 1130 19770
imp 19771 89
all 19772
imp 19773 89
* 1 19770
+ 19775 240
= 17 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19774 19781
imp 19782 89
imp 19783 89
imp 19767 19784
imp 19785 89
imp 19786 89
imp 372 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
= 239 19653
imp 19796 89
all 19797
imp 19798 89
+ 19658 127
= 17 19800
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 19799 19805
imp 19806 89
imp 19807 89
imp 19649 19808
imp 19809 89
imp 19810 89
imp 372 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
* 59 1106
= 19820 17
imp 19821 89
imp 1227 19822
imp 19823 89
imp 19824 89
imp 19819 19825
imp 19826 89
imp 19827 89
imp 19795 19828
imp 19829 89
imp 19830 89
imp 19758 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 19756 19845
imp 19846 89
imp 19751 19847
imp 19848 89
+ 1131 240
= 19850 1336
* 1450 464
s 19852
+ 19853 1
= 19854 18342
imp 19855 89
all 19856
imp 19857 89
+ 18347 19852
= 17 19859
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
imp 19858 19864
imp 19865 89
imp 19866 89
imp 18339 19867
imp 19868 89
imp 19869 89
imp 372 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
* 19099 1
* 19879 377
= 19880 19100
imp 18969 19881
imp 19625 19882
imp 19878 19883
imp 19851 19884
imp 19849 19885
+ 1891 1
= 19887 1744
imp 19888 89
all 19889
imp 19890 89
= 464 0
imp 19891 19892
+ 1744 1
= 19894 1709
imp 19895 89
all 19896
imp 19897 89
+ 1413 112
= 19899 18332
v n19
s 19901
= 169 19902
imp 19903 89
all 19904
imp 19905 89
imp 19906 1126
all 19907
all 19908
s 19642
* 19910 5
s 19911
= 1130 19912
imp 19913 89
all 19914
imp 19915 89
* 1 19912
+ 19917 240
= 17 19918
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
imp 19916 19923
imp 19924 89
imp 19925 89
imp 19909 19926
imp 19927 89
imp 19928 89
imp 372 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
= 239 19770
imp 19938 89
all 19939
imp 19940 89
+ 19775 127
= 17 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19941 19947
imp 19948 89
imp 19949 89
imp 19767 19950
imp 19951 89
imp 19952 89
imp 372 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
* 59 1328
= 19962 17
imp 19963 89
imp 1227 19964
imp 19965 89
imp 19966 89
imp 19961 19967
imp 19968 89
imp 19969 89
imp 19937 19970
imp 19971 89
imp 19972 89
imp 19900 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19898 19987
imp 19988 89
imp 19893 19989
imp 19990 89
+ 1336 377
= 19992 1744
= 169 19650
imp 19994 89
all 19995
imp 19996 89
imp 19997 1126
all 19998
all 19999
* 1413 516
s 20001
+ 20002 1
s 1413
* 20004 5
s 20005
= 20003 20006
imp 20007 89
all 20008
imp 20009 89
* 1 20006
+ 20011 20001
= 17 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
imp 20019 89
imp 20000 20020
imp 20021 89
imp 20022 89
imp 372 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
= 401 1338
imp 20032 89
all 20033
imp 20034 89
+ 1343 112
= 17 20036
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
imp 20035 20041
imp 20042 89
imp 20043 89
imp 1335 20044
imp 20045 89
imp 20046 89
imp 372 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
= 6499 19572
imp 20055 20056
imp 18367 20057
imp 20031 20058
imp 19993 20059
imp 19991 20060
all 20061
+ 18340 1
= 20063 1709
imp 20064 89
all 20065
imp 20066 89
= 516 0
imp 20067 20068
+ 1709 1
= 20070 1450
imp 20071 89
all 20072
imp 20073 89
+ 18332 112
= 20075 19650
v n20
s 20077
= 169 20078
imp 20079 89
all 20080
imp 20081 89
imp 20082 1126
all 20083
all 20084
s 19760
* 20086 5
s 20087
= 1130 20088
imp 20089 89
all 20090
imp 20091 89
* 1 20088
+ 20093 240
= 17 20094
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20092 20099
imp 20100 89
imp 20101 89
imp 20085 20102
imp 20103 89
imp 20104 89
imp 372 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
= 239 19912
imp 20114 89
all 20115
imp 20116 89
+ 19917 127
= 17 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 20117 20123
imp 20124 89
imp 20125 89
imp 19909 20126
imp 20127 89
imp 20128 89
imp 372 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
* 59 1449
= 20138 17
imp 20139 89
imp 1227 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
imp 20145 89
imp 20113 20146
imp 20147 89
imp 20148 89
imp 20076 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20074 20163
imp 20164 89
imp 20069 20165
imp 20166 89
+ 1744 464
= 20168 1709
= 1130 19689
imp 20170 89
all 20171
imp 20172 89
+ 19694 240
= 17 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20173 20179
imp 20180 89
imp 20181 89
imp 19686 20182
imp 20183 89
imp 20184 89
imp 372 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
= 239 20006
imp 20194 89
all 20195
imp 20196 89
+ 20011 127
= 17 20198
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
imp 20197 20203
imp 20204 89
imp 20205 89
imp 20000 20206
imp 20207 89
imp 20208 89
imp 372 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 19023 1479
imp 20217 20218
imp 20193 20219
imp 20169 20220
imp 20167 20221
all 20222
all 20223
+ 20004 1
= 20225 1450
imp 20226 89
all 20227
imp 20228 89
= 954 0
imp 20229 20230
+ 1450 1
= 20232 1413
imp 20233 89
all 20234
imp 20235 89
+ 19650 112
= 20237 19679
v n21
s 20239
= 169 20240
imp 20241 89
all 20242
imp 20243 89
imp 20244 1126
all 20245
all 20246
s 19902
* 20248 5
s 20249
= 1130 20250
imp 20251 89
all 20252
imp 20253 89
* 1 20250
+ 20255 240
= 17 20256
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 20254 20261
imp 20262 89
imp 20263 89
imp 20247 20264
imp 20265 89
imp 20266 89
imp 372 20267
imp 20268 89
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
= 239 20088
imp 20276 89
all 20277
imp 20278 89
+ 20093 127
= 17 20280
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 20279 20285
imp 20286 89
imp 20287 89
imp 20085 20288
imp 20289 89
imp 20290 89
imp 372 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
all 20297
imp 20298 89
* 59 1412
= 20300 17
imp 20301 89
imp 1227 20302
imp 20303 89
imp 20304 89
imp 20299 20305
imp 20306 89
imp 20307 89
imp 20275 20308
imp 20309 89
imp 20310 89
imp 20238 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20236 20325
imp 20326 89
imp 20231 20327
imp 20328 89
imp 1227 19716
imp 19714 20330
imp 19678 20331
imp 19641 20332
imp 20329 20333
all 20334
all 20335
all 20336
+ 19687 1
= 20338 1413
imp 20339 89
all 20340
imp 20341 89
imp 20342 1395
+ 1413 1
= 20344 18332
imp 20345 89
all 20346
imp 20347 89
+ 19679 112
= 20349 19642
v n22
s 20351
= 169 20352
imp 20353 89
all 20354
imp 20355 89
imp 20356 1126
all 20357
all 20358
s 20078
* 20360 5
s 20361
= 1130 20362
imp 20363 89
all 20364
imp 20365 89
* 1 20362
+ 20367 240
= 17 20368
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
imp 20366 20373
imp 20374 89
imp 20375 89
imp 20359 20376
imp 20377 89
imp 20378 89
imp 372 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
= 239 20250
imp 20388 89
all 20389
imp 20390 89
+ 20255 127
= 17 20392
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 20391 20397
imp 20398 89
imp 20399 89
imp 20247 20400
imp 20401 89
imp 20402 89
imp 372 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 1483
imp 20412 89
imp 20413 89
imp 20387 20414
imp 20415 89
imp 20416 89
imp 20350 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 20348 20431
imp 20432 89
imp 20343 20433
imp 20434 89
imp 19819 1676
imp 19795 20436
imp 19758 20437
imp 20435 20438
all 20439
all 20440
all 20441
all 20442
+ 19651 1
= 20444 377
imp 20445 89
all 20446
imp 20447 89
imp 20448 1395
= 1397 19650
imp 20450 89
all 20451
imp 20452 89
= 1402 19760
v n23
s 20455
= 169 20456
imp 20457 89
all 20458
imp 20459 89
imp 20460 1126
all 20461
all 20462
s 20240
* 20464 5
s 20465
= 1130 20466
imp 20467 89
all 20468
imp 20469 89
* 1 20466
+ 20471 240
= 17 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20470 20477
imp 20478 89
imp 20479 89
imp 20463 20480
imp 20481 89
imp 20482 89
imp 372 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 1486
imp 20492 89
imp 20493 89
imp 20454 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 20453 20508
imp 20509 89
imp 20449 20510
imp 20511 89
= 1326 18332
imp 19937 1677
imp 20513 20514
imp 20512 20515
all 20516
all 20517
all 20518
all 20519
all 20520
spec 1686 1131 3968
spec 20521 1166 20522
spec 20443 240 20523
spec 20337 127 20524
spec 20224 19099 20525
spec 20062 14470 20526
spec 19886 5 20527
mp 19744 20528 3968
= 19850 1
+ 464 127
s 20531
+ 516 240
s 20533
= 20534 193
refl 20532
law 20536
subst 20535 20531 516 3968 20537
+ 127 464
+ 51 20539
= 1 20534
= 20534 1
+ 20539 51
+ 240 516
+ 20544 51
= 20545 1
+ 127 3795
spec 7604 464 7610
+ 127 8785
+ 240 8497
= 20550 3317
refl 20549
law 20552
subst 20551 8785 3795 19362 20553
+ 20544 1
+ 240 19358
= 20555 20556
spec 7626 464 7627
spec 20557 51 20558
subst 20546 20549 20547 20554 20559
subst 20546 20547 20540 20548 20560
s 20539
= 1 20545
+ 20539 0
s 20564
+ 20544 0
s 20566
= 20567 193
add0 20539
law 20569
refl 20565
law 20571
subst 20568 20564 20539 20570 20572
addS 20539 0
law 20574
subst 20546 20565 20562 20573 20575
refl 20543
law 20577
subst 20563 20543 20562 20576 20578
spec 19360 127 19361
subst 20535 20531 20539 20580 20537
subst 20542 20562 20543 20579 20581
subst 20542 20543 20540 20561 20582
subst 20541 20532 20540 20583 20537
+ 3795 127
+ 4193 240
= 20586 1
+ 51 20531
+ 51 20533
= 20589 430
refl 20588
law 20591
subst 20590 20531 20539 20580 20592
+ 51 19358
= 5915 20594
spec 5124 464 5125
spec 20595 127 20596
subst 20587 20588 20540 20593 20597
= 19850 5083
refl 19626
law 20600
subst 20599 1166 3795 19381 20601
subst 20530 20585 20540 20598 20602
subst 20530 20540 20532 20584 20603
subst 20530 20532 1131 20538 20604
mp 19627 20529 20605
= 3284 1711
imp 20607 89
all 20608
imp 20609 89
+ 1716 377
= 17 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
imp 20618 89
imp 1708 20619
imp 20620 89
imp 20621 89
imp 372 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
= 401 1452
imp 20631 89
all 20632
imp 20633 89
+ 1457 112
= 17 20635
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
imp 20634 20640
imp 20641 89
imp 20642 89
imp 1448 20643
imp 20644 89
imp 20645 89
imp 372 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
* 1450 112
s 20655
+ 20656 1
= 20657 18342
imp 20658 89
all 20659
imp 20660 89
+ 18347 20655
= 17 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20661 20667
imp 20668 89
imp 20669 89
imp 18339 20670
imp 20671 89
imp 20672 89
imp 372 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20654 20681
spec 1320 516 3968
spec 20682 112 20683
mp 20630 20684 3968
mp 19625 20606 20685
= 401 1711
imp 20687 89
all 20688
imp 20689 89
+ 1716 112
= 17 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
imp 20690 20696
imp 20697 89
imp 20698 89
imp 1708 20699
imp 20700 89
imp 20701 89
imp 372 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
* 1709 112
s 20711
+ 20712 1
= 20713 1893
imp 20714 89
all 20715
imp 20716 89
+ 1898 20711
= 17 20718
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20717 20723
imp 20724 89
imp 20725 89
imp 1890 20726
imp 20727 89
imp 20728 89
imp 372 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 20710 20737
spec 1320 464 3968
spec 20738 17 20739
mp 2029 20740 3968
mp 19598 20686 20741
mp 1193 20742 3968
subst 19571 19103 19099 20743 19567
subst 19101 19103 19095 19570 20744
* 1336 1
= 19097 20746
= 20531 516
= 19752 516
imp 20749 89
all 20750
imp 20751 89
imp 20752 19750
= 19358 954
imp 20754 89
all 20755
imp 20756 89
+ 1328 112
= 20758 1449
= 169 6220
imp 20760 89
all 20761
imp 20762 89
imp 20763 1126
all 20764
all 20765
* 19650 5
s 20767
= 1130 20768
imp 20769 89
all 20770
imp 20771 89
* 1 20768
+ 20773 240
= 17 20774
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
imp 20772 20779
imp 20780 89
imp 20781 89
imp 20766 20782
imp 20783 89
imp 20784 89
imp 372 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
= 169 5922
imp 20794 89
all 20795
imp 20796 89
imp 20797 1126
all 20798
all 20799
* 18332 5
s 20801
= 239 20802
imp 20803 89
all 20804
imp 20805 89
* 1 20802
+ 20807 127
= 17 20808
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
imp 20806 20813
imp 20814 89
imp 20815 89
imp 20800 20816
imp 20817 89
imp 20818 89
imp 372 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 19825
imp 20828 89
imp 20829 89
imp 20793 20830
imp 20831 89
imp 20832 89
imp 20759 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20757 20847
imp 20848 89
imp 20753 20849
imp 20850 89
= 19894 954
imp 20852 89
all 20853
imp 20854 89
imp 20855 19892
+ 954 1
= 20857 1106
imp 20858 89
all 20859
imp 20860 89
+ 1449 112
= 20862 1412
= 169 19759
imp 20864 89
all 20865
imp 20866 89
imp 20867 1126
all 20868
all 20869
* 19679 5
s 20871
= 1130 20872
imp 20873 89
all 20874
imp 20875 89
* 1 20872
+ 20877 240
= 17 20878
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
imp 20876 20883
imp 20884 89
imp 20885 89
imp 20870 20886
imp 20887 89
imp 20888 89
imp 372 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
= 239 20768
imp 20898 89
all 20899
imp 20900 89
+ 20773 127
= 17 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
imp 20901 20907
imp 20908 89
imp 20909 89
imp 20766 20910
imp 20911 89
imp 20912 89
imp 372 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20921 19967
imp 20922 89
imp 20923 89
imp 20897 20924
imp 20925 89
imp 20926 89
imp 20863 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 20861 20941
imp 20942 89
imp 20856 20943
imp 20944 89
= 20533 954
= 1390 1452
imp 20947 89
all 20948
imp 20949 89
+ 1457 464
= 17 20951
imp 20952 89
all 20953
imp 20954 89
imp 20955 89
imp 20950 20956
imp 20957 89
imp 20958 89
imp 1448 20959
imp 20960 89
imp 20961 89
imp 372 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
* 621 464
= 20971 127
imp 18969 20972
imp 20630 20973
imp 20970 20974
imp 20946 20975
imp 20945 20976
= 20070 1106
imp 20978 89
all 20979
imp 20980 89
imp 20981 20068
+ 1106 1
= 20983 1328
imp 20984 89
all 20985
imp 20986 89
+ 1412 112
= 20988 1441
= 169 19901
imp 20990 89
all 20991
imp 20992 89
imp 20993 1126
all 20994
all 20995
* 19642 5
s 20997
= 1130 20998
imp 20999 89
all 21000
imp 21001 89
* 1 20998
+ 21003 240
= 17 21004
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 21002 21009
imp 21010 89
imp 21011 89
imp 20996 21012
imp 21013 89
imp 21014 89
imp 372 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
= 239 20872
imp 21024 89
all 21025
imp 21026 89
+ 20877 127
= 17 21028
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 21027 21033
imp 21034 89
imp 21035 89
imp 20870 21036
imp 21037 89
imp 21038 89
imp 372 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
imp 21047 20143
imp 21048 89
imp 21049 89
imp 21023 21050
imp 21051 89
imp 21052 89
imp 20989 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 20987 21067
imp 21068 89
imp 20982 21069
imp 21070 89
+ 954 377
= 21072 1106
= 19635 1415
imp 21074 89
all 21075
imp 21076 89
+ 1420 516
= 17 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
imp 21077 21083
imp 21084 89
imp 21085 89
imp 1411 21086
imp 21087 89
imp 21088 89
imp 372 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
= 1478 240
imp 20055 21098
imp 1477 21099
imp 21097 21100
imp 21073 21101
imp 21071 21102
all 21103
= 20232 1328
imp 21105 89
all 21106
imp 21107 89
imp 21108 20230
+ 1328 1
= 21110 1449
imp 21111 89
all 21112
imp 21113 89
+ 1441 112
= 21115 1404
= 169 20077
imp 21117 89
all 21118
imp 21119 89
imp 21120 1126
all 21121
all 21122
* 19760 5
s 21124
= 1130 21125
imp 21126 89
all 21127
imp 21128 89
* 1 21125
+ 21130 240
= 17 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21129 21136
imp 21137 89
imp 21138 89
imp 21123 21139
imp 21140 89
imp 21141 89
imp 372 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
= 239 20998
imp 21151 89
all 21152
imp 21153 89
+ 21003 127
= 17 21155
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 21154 21160
imp 21161 89
imp 21162 89
imp 20996 21163
imp 21164 89
imp 21165 89
imp 372 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 21174 20305
imp 21175 89
imp 21176 89
imp 21150 21177
imp 21178 89
imp 21179 89
imp 21116 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21114 21194
imp 21195 89
imp 21109 21196
imp 21197 89
+ 1106 464
= 21199 1328
= 1130 20802
imp 21201 89
all 21202
imp 21203 89
+ 20807 240
= 17 21205
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 21204 21210
imp 21211 89
imp 21212 89
imp 20800 21213
imp 21214 89
imp 21215 89
imp 372 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 19023 19716
imp 8971 21225
imp 21224 21226
imp 21200 21227
imp 21198 21228
all 21229
all 21230
= 20344 1449
imp 21232 89
all 21233
imp 21234 89
= 1106 0
imp 21235 21236
+ 1449 1
= 21238 1412
imp 21239 89
all 21240
imp 21241 89
+ 1404 112
= 21243 5922
= 169 20239
imp 21245 89
all 21246
imp 21247 89
imp 21248 1126
all 21249
all 21250
* 19902 5
s 21252
= 1130 21253
imp 21254 89
all 21255
imp 21256 89
* 1 21253
+ 21258 240
= 17 21259
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
imp 21257 21264
imp 21265 89
imp 21266 89
imp 21251 21267
imp 21268 89
imp 21269 89
imp 372 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
= 239 21125
imp 21279 89
all 21280
imp 21281 89
+ 21130 127
= 17 21283
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 21282 21288
imp 21289 89
imp 21290 89
imp 21123 21291
imp 21292 89
imp 21293 89
imp 372 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
* 59 1441
= 21303 17
imp 21304 89
imp 1227 21305
imp 21306 89
imp 21307 89
imp 21302 21308
imp 21309 89
imp 21310 89
imp 21278 21311
imp 21312 89
imp 21313 89
imp 21244 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 21242 21328
imp 21329 89
imp 21237 21330
imp 21331 89
imp 1227 19821
imp 20827 21333
imp 20793 21334
imp 20759 21335
imp 21332 21336
all 21337
all 21338
all 21339
+ 18332 1
= 21341 1412
imp 21342 89
all 21343
imp 21344 89
imp 21345 1395
+ 1412 1
= 21347 1441
imp 21348 89
all 21349
imp 21350 89
+ 5922 112
= 21352 6220
= 169 20351
imp 21354 89
all 21355
imp 21356 89
imp 21357 1126
all 21358
all 21359
* 20078 5
s 21361
= 1130 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 240
= 17 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
imp 21375 89
imp 21360 21376
imp 21377 89
imp 21378 89
imp 372 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
= 239 21253
imp 21388 89
all 21389
imp 21390 89
+ 21258 127
= 17 21392
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 21391 21397
imp 21398 89
imp 21399 89
imp 21251 21400
imp 21401 89
imp 21402 89
imp 372 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 1483
imp 21412 89
imp 21413 89
imp 21387 21414
imp 21415 89
imp 21416 89
imp 21353 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 21351 21431
imp 21432 89
imp 21346 21433
imp 21434 89
imp 20921 1676
imp 20897 21436
imp 20863 21437
imp 21435 21438
all 21439
all 21440
all 21441
all 21442
+ 19650 1
= 21444 377
imp 21445 89
all 21446
imp 21447 89
imp 21448 1395
= 1397 1404
imp 21450 89
all 21451
imp 21452 89
= 1402 19759
= 169 20455
imp 21455 89
all 21456
imp 21457 89
imp 21458 1126
all 21459
all 21460
* 20240 5
s 21462
= 1130 21463
imp 21464 89
all 21465
imp 21466 89
* 1 21463
+ 21468 240
= 17 21469
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
imp 21467 21474
imp 21475 89
imp 21476 89
imp 21461 21477
imp 21478 89
imp 21479 89
imp 372 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 1486
imp 21489 89
imp 21490 89
imp 21454 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
imp 21453 21505
imp 21506 89
imp 21449 21507
imp 21508 89
= 1326 1441
imp 21023 1677
imp 21510 21511
imp 21509 21512
all 21513
all 21514
all 21515
all 21516
all 21517
spec 1686 516 3968
spec 21518 464 21519
spec 21443 377 21520
spec 21340 127 21521
spec 21231 112 21522
spec 21104 17 21523
spec 20977 5 21524
mp 20851 21525 3968
mp 20748 21526 3968
mp 20630 21527 3968
mp 2029 21528 3968
mp 1193 21529 3968
refl 19094
law 21531
subst 20747 19093 112 21530 21532
subst 19098 19099 19095 20745 21533
* 5 9036
* 17 19117
* 5 21536
+ 21535 21537
= 1 19097
* 4193 21535
* 17 12393
* 3858 21541
= 21542 1
* 51 21535
* 516 21535
+ 21544 21545
* 51 21541
* 954 21541
+ 21547 21548
= 21549 1
+ 21535 21545
+ 21541 21548
+ 21541 1
= 21552 21553
= 21548 1
* 516 9036
* 5 21556
* 954 12393
* 17 21558
= 21559 70
= 21558 1
* 17 19415
* 954 464
* 112 21563
= 21564 621
* 954 1
* 1 954
= 21566 21567
spec 66 516 3968
spec 21568 377 21569
refl 21562
law 21571
subst 21565 19415 19117 21570 21572
* 19237 377
* 112 954
* 21575 1
* 112 21566
= 21576 21577
spec 19155 516 19156
spec 21578 377 21579
* 19244 377
* 954 112
* 21582 464
* 1 464
= 21583 21584
spec 21568 17 21569
refl 21581
law 21587
subst 21585 19244 19237 21586 21588
= 1 21583
* 21582 1
* 954 621
= 21591 21592
* 1106 5
* 21594 1
* 1106 59
= 21595 21596
all 21597
spec 86 516 3968
spec 21598 17 21599
spec 21593 377 21600
subst 21590 21581 21556 21601 21588
subst 21561 21581 21574 21589 21602
subst 21561 21574 21562 21580 21603
subst 21561 21562 21536 21573 21604
refl 21557
law 21606
subst 21560 21556 21536 21605 21607
* 517 9036
* 17 954
* 21610 1
* 17 21566
= 21611 21612
spec 19197 516 19198
spec 21613 9036 21614
* 516 5
* 21616 9036
* 954 17
* 21618 12393
* 1 12393
= 21619 21620
spec 21568 5 21569
refl 21617
law 21623
subst 21621 21616 517 21622 21624
= 1 21619
* 21618 1
* 954 70
= 21627 21628
spec 21598 5 21599
spec 21629 9036 21630
subst 21626 21617 21545 21631 21624
subst 21555 21617 21609 21625 21632
subst 21555 21609 21557 21615 21633
subst 21555 21557 21537 21608 21634
refl 21551
law 21636
subst 21554 21545 21537 21635 21637
+ 1 21548
= 21549 21639
spec 56 21535 3968
refl 21546
law 21642
subst 21640 21544 21535 21641 21643
subst 21550 21551 21538 21638 21644
* 3858 1
+ 55 21566
= 21646 21647
spec 7433 516 7434
spec 21648 21535 21649
subst 21543 21546 21538 21645 21650
* 4193 19093
* 3858 19096
= 21653 21646
= 19096 1
* 10092 377
spec 19444 377 19445
= 19096 21584
refl 19093
law 21659
subst 21658 69 10092 19325 21660
subst 21655 21656 21535 21657 21661
refl 21652
law 21663
subst 21654 19093 21535 21662 21664
* 1 19096
= 19097 21666
= 1336 1
+ 1 954
= 20857 21669
spec 15 516 3968
spec 21670 51 21671
= 1 2461
= 2461 1
+ 954 0
s 21675
= 21676 193
add0 516
law 21678
refl 19368
law 21680
subst 21677 19367 516 21679 21681
addS 516 0
law 21683
subst 21674 19368 1131 21682 21684
refl 8497
law 21686
subst 21673 8497 1131 21685 21687
subst 21668 8497 4193 21672 21688
subst 21667 1131 4193 21689 21532
subst 19098 21652 21540 21665 21690
subst 19098 21540 21538 21651 21691
subst 21539 19094 21538 21692 21532
* 19118 10092
* 464 954
+ 464 21695
* 21696 19119
= 21697 1
* 377 10092
* 19117 10092
+ 21699 21700
* 464 19119
* 21695 19119
+ 21702 21703
= 21704 1
+ 21535 21700
+ 21541 21703
= 21707 21553
= 21703 1
* 5 19237
* 377 21710
* 17 21575
* 464 21712
= 21713 1
* 377 19237
* 5 21715
* 464 21575
* 17 21717
= 21718 70
= 21717 1
* 9036 516
* 12393 1
* 112 19312
= 21722 21723
spec 19155 377 19156
spec 21724 516 21725
* 6988 516
* 464 112
* 21728 954
= 21729 21567
= 19312 21584
spec 66 377 3968
spec 21731 17 21732
refl 21727
law 21734
subst 21730 6988 9036 21733 21735
= 1 21729
* 21728 1
* 464 621
= 21738 21739
* 21616 1
* 516 59
= 21741 21742
all 21743
spec 86 377 3968
spec 21744 17 21745
spec 21740 516 21746
subst 21737 21727 21715 21747 21735
subst 21720 21727 21721 21736 21748
subst 21720 21721 21536 21726 21749
refl 21716
law 21751
subst 21719 21715 21536 21750 21752
* 378 19237
* 19135 1
* 17 19312
= 21755 21756
spec 19197 377 19198
spec 21757 19237 21758
* 377 5
* 21760 19237
* 7003 21575
* 1 21575
= 21762 21763
spec 21731 5 21732
refl 21761
law 21766
subst 21764 21760 378 21765 21767
= 1 21762
* 7003 1
* 464 70
= 21770 21771
spec 21744 5 21745
spec 21772 19237 21773
subst 21769 21761 21711 21774 21767
subst 21714 21761 21754 21768 21775
subst 21714 21754 21716 21759 21776
subst 21714 21716 21537 21753 21777
* 516 10092
* 377 21779
* 954 19119
* 464 21781
= 21782 19312
= 21781 1
* 5 19244
* 17 21582
= 21786 70
refl 21785
law 21788
subst 21787 19244 19237 21586 21789
* 517 17
spec 21613 17 21614
* 21616 17
* 21618 112
= 21794 563
refl 21793
law 21796
subst 21795 21616 517 21622 21797
= 1 21794
spec 21629 17 21630
subst 21799 21793 21779 21800 21797
subst 21784 21793 21791 21798 21801
subst 21784 21791 21785 21792 21802
subst 21784 21785 21710 21790 21803
refl 21780
law 21805
subst 21783 21779 21710 21804 21806
* 21695 1
* 464 21566
= 21808 21809
spec 21744 516 21745
spec 21810 10092 21811
subst 21709 21780 21711 21807 21812
subst 21709 21711 21537 21778 21813
refl 21706
law 21815
subst 21708 21700 21537 21814 21816
+ 1 21703
= 21704 21818
= 21702 1
* 5 6988
* 17 21728
= 21822 70
refl 21821
law 21824
subst 21823 6988 9036 21733 21825
* 378 17
spec 21757 17 21758
* 21760 17
* 7003 112
= 21830 563
refl 21829
law 21832
subst 21831 21760 378 21765 21833
= 1 21830
spec 21772 17 21773
subst 21835 21829 21699 21836 21833
subst 21820 21829 21827 21834 21837
subst 21820 21827 21821 21828 21838
subst 21820 21821 21535 21826 21839
refl 21701
law 21841
subst 21819 21699 21535 21840 21842
subst 21705 21706 21538 21817 21843
* 21696 1
+ 19312 21808
= 21845 21846
+ 516 5
* 21848 1
+ 19229 59
= 21849 21850
all 21851
spec 80 377 3968
spec 21852 19117 21853
spec 21847 10092 21854
subst 21698 21701 21538 21844 21855
* 19118 69
* 21696 677
= 21858 21845
refl 21857
law 21860
subst 21859 69 10092 19325 21861
= 19091 19329
= 19072 1
* 4193 377
* 3858 464
= 21866 1
* 51 377
+ 21868 19415
* 51 464
+ 21870 21563
= 21871 1
+ 377 19415
+ 464 21563
= 21874 6998
refl 21873
law 21876
subst 21875 19415 19117 21570 21877
+ 1 21563
= 21871 21879
spec 56 377 3968
refl 21869
law 21882
subst 21880 21868 377 21881 21883
subst 21872 21873 19118 21878 21884
spec 21648 377 21649
subst 21867 21869 19118 21885 21886
= 19072 21584
refl 19066
law 21889
subst 21888 1131 4193 21689 21890
subst 21864 21865 19118 21887 21891
* 19066 69
refl 21893
law 21894
subst 21863 19066 19118 21892 21895
subst 19092 21857 21694 21862 21896
subst 19092 21694 21538 21856 21897
subst 19092 21538 19094 21693 21898
subst 19092 19094 19095 21534 21899
subst 19090 69 193 3968 21900
mp 19071 19087 21901
mp 19068 3968 21902
intro 21903
gen 21904
mp 18986 19065 21905
intro 21906
dne 21907
mp 18983 3968 21908
intro 21909
gen 21910
mp 18979 18980 21911
intro 21912
dne 21913
mp 18977 3968 21914
intro 21915
gen 21916
mp 18971 18972 21917
intro 21918
dne 21919
mp 18974 3968 21920
intro 21921
gen 21922
mp 18971 18972 21923
intro 21924
dne 21925
mp 18958 3968 21926
intro 21927
gen 21928
mp 2002 18956 21929
intro 21930
dne 21931
mp 2580 3968 21932
intro 21933
= 249 18957
imp 1693 191
imp 1771 1851
imp 21937 89
imp 21938 89
imp 1736 21939
imp 21940 89
imp 21941 89
imp 1701 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 1699 21956
imp 21957 89
imp 21936 21958
imp 21959 89
imp 21960 191
imp 1693 21961
= 3284 17
imp 21963 89
all 21964
imp 21965 89
imp 21966 191
= 25 377
imp 21968 89
all 21969
imp 21970 89
= 1326 954
= 1130 1452
imp 21973 89
all 21974
imp 21975 89
+ 1457 240
= 17 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21976 21982
imp 21983 89
imp 21984 89
imp 1448 21985
imp 21986 89
imp 21987 89
imp 372 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 1968
imp 21997 89
imp 21998 89
imp 21972 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 21971 22013
imp 22014 89
imp 21967 22015
imp 22016 89
imp 22017 191
imp 21966 22018
all 22019
spec 1993 112 3968
spec 22020 17 22021
spec 21962 5 22022
mp 1998 22023 3968
mp 2077 22024 3968
subst 9306 5 0 22025 9355
* 238 0
= 22027 17693
imp 1881 191
imp 1918 1854
imp 22030 89
imp 22031 89
imp 1883 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
imp 245 22046
imp 22047 89
imp 22029 22048
imp 22049 89
imp 22050 191
imp 1881 22051
s 459
+ 22053 1
= 22054 17
imp 22055 89
all 22056
imp 22057 89
imp 22058 191
= 25 459
imp 22060 89
all 22061
imp 22062 89
= 1326 1336
= 1130 18342
imp 22065 89
all 22066
imp 22067 89
+ 18347 240
= 17 22069
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
imp 22068 22074
imp 22075 89
imp 22076 89
imp 18339 22077
imp 22078 89
imp 22079 89
imp 372 22080
imp 22081 89
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 22088 1968
imp 22089 89
imp 22090 89
imp 22064 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
imp 22063 22105
imp 22106 89
imp 22059 22107
imp 22108 89
imp 22109 191
imp 22058 22110
all 22111
spec 1993 261 3968
spec 22112 168 22113
spec 22052 1 22114
= 1877 6
imp 22116 89
all 22117
imp 22118 89
imp 18947 22119
spec 175 261 3968
spec 22120 17 22121
mp 1998 22122 3968
mp 2210 22115 22123
mp 2577 22124 3968
subst 9361 1 0 22125 9365
= 22027 1
* 0 168
* 0 261
= 1 22129
= 22129 1
* 0 4167
spec 49 4167 3968
= 22129 48
= 261 1
+ 1 112
= 113 22136
spec 15 17 3968
spec 22137 51 22138
= 1 2434
= 2434 1
+ 17 0
s 22142
= 14423 193
add0 17
law 22145
refl 22143
law 22147
subst 22144 22142 17 22146 22148
addS 17 0
law 22150
subst 22141 22143 168 22149 22151
refl 2678
law 22153
subst 22140 2678 168 22152 22154
subst 22135 2678 4167 22139 22155
refl 22128
law 22157
subst 22134 168 4167 22156 22158
subst 22131 22132 0 22133 22159
subst 22130 22128 0 22160 22158
* 2775 0
mul0 2775
law 22163
= 22027 17207
* 261 0
refl 22166
law 22167
subst 22165 261 2775 14436 22168
subst 22127 22162 0 22164 22169
subst 22127 0 22128 22161 22170
subst 22028 0 1 22126 22171
subst 21935 0 5 22026 22172
mp 2580 3968 22173
intro 22174
mp 18943 21934 22175
intro 22176
dne 22177
intro 22178
intro 22179
gen 22180
gen 22181
gen 22182
gen 22183
mp 2586 18942 22184
intro 22185
= 1 2680
= 2680 1
= 8184 1
= 8193 1
= 8196 25
refl 18685
law 22192
subst 22191 358 5 14405 22193
+ 1 7302
= 8193 22195
refl 18682
law 22197
subst 22196 358 5 14405 22198
subst 22190 18685 18632 22194 22199
spec 7429 5 7435
subst 22189 18682 18632 22200 22201
= 2680 12330
refl 1074
law 22204
subst 22203 356 7110 7750 22205
subst 22188 17045 18632 22202 22206
subst 22187 1074 18632 22207 22205
= 2358 112
imp 22209 89
all 22210
imp 22211 89
imp 22212 1694
= 113 2356
imp 22214 89
all 22215
imp 22216 89
= 2004 2369
imp 2409 2056
imp 22219 89
imp 22220 89
imp 22218 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22217 22235
imp 22236 89
imp 22213 22237
imp 22238 89
s 2357
+ 22240 1
= 22241 261
imp 22242 89
all 22243
imp 22244 89
imp 22245 191
= 401 2357
imp 22247 89
all 22248
imp 22249 89
= 2145 18283
= 169 17628
imp 22252 89
all 22253
imp 22254 89
imp 22255 1126
all 22256
all 22257
s 2382
* 22259 5
s 22260
= 1130 22261
imp 22262 89
all 22263
imp 22264 89
* 1 22261
+ 22266 240
= 17 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 22265 22272
imp 22273 89
imp 22274 89
imp 22258 22275
imp 22276 89
imp 22277 89
imp 372 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 2184
imp 22287 89
imp 22288 89
imp 22251 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
imp 22250 22303
imp 22304 89
imp 22246 22305
imp 22306 89
s 17537
+ 22308 1
= 22309 238
imp 22310 89
all 22311
imp 22312 89
imp 22313 1694
= 239 17537
imp 22315 89
all 22316
imp 22317 89
= 1811 18428
= 169 18304
imp 22320 89
all 22321
imp 22322 89
imp 22323 1126
all 22324
all 22325
s 17557
* 22327 5
s 22328
= 1130 22329
imp 22330 89
all 22331
imp 22332 89
* 1 22329
+ 22334 240
= 17 22335
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 22333 22340
imp 22341 89
imp 22342 89
imp 22326 22343
imp 22344 89
imp 22345 89
imp 372 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 1847 1777
imp 22355 89
imp 22356 89
imp 22354 22357
imp 22358 89
imp 22359 89
imp 22319 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22318 22374
imp 22375 89
imp 22314 22376
imp 22377 89
= 17538 127
imp 22379 89
all 22380
imp 22381 89
imp 22382 2276
= 128 17536
imp 22384 89
all 22385
imp 22386 89
= 1700 4346
imp 1771 2283
imp 22389 89
imp 22390 89
imp 17584 22391
imp 22392 89
imp 22393 89
imp 22388 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
imp 22387 22408
imp 22409 89
imp 22383 22410
imp 22411 89
= 5 25
imp 17605 22413
imp 22412 22414
imp 22378 22415
s 17608
+ 22417 1
= 22418 241
imp 22419 89
all 22420
imp 22421 89
imp 22422 2276
= 1130 17608
imp 22424 89
all 22425
imp 22426 89
s 17619
= 3455 22428
= 169 18448
imp 22430 89
all 22431
imp 22432 89
imp 22433 1126
all 22434
all 22435
s 17628
* 22437 5
s 22438
= 1130 22439
imp 22440 89
all 22441
imp 22442 89
* 1 22439
+ 22444 240
= 17 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22443 22450
imp 22451 89
imp 22452 89
imp 22436 22453
imp 22454 89
imp 22455 89
imp 372 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 3518 2283
imp 22465 89
imp 22466 89
imp 22464 22467
imp 22468 89
imp 22469 89
imp 22429 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
imp 22427 22484
imp 22485 89
imp 22423 22486
imp 22487 89
= 17609 240
imp 22489 89
all 22490
imp 22491 89
imp 22492 1694
= 3317 3310
imp 22494 89
all 22495
imp 22496 89
= 3322 17619
imp 3383 1777
imp 22499 89
imp 22500 89
imp 17655 22501
imp 22502 89
imp 22503 89
imp 22498 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22497 22518
imp 22519 89
imp 22493 22520
imp 22521 89
imp 18253 2308
imp 22522 22523
imp 22488 22524
all 22525
s 18283
+ 22527 1
= 22528 459
imp 22529 89
all 22530
imp 22531 89
imp 22532 2276
= 3284 18283
imp 22534 89
all 22535
imp 22536 89
= 18294 2382
s 18296
= 169 22539
imp 22540 89
all 22541
imp 22542 89
imp 22543 1126
all 22544
all 22545
s 18304
* 22547 5
s 22548
= 1130 22549
imp 22550 89
all 22551
imp 22552 89
* 1 22549
+ 22554 240
= 17 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 22553 22560
imp 22561 89
imp 22562 89
imp 22546 22563
imp 22564 89
imp 22565 89
imp 372 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 18367 2283
imp 22575 89
imp 22576 89
imp 22574 22577
imp 22578 89
imp 22579 89
imp 22538 22580
imp 22581 89
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
imp 22537 22594
imp 22595 89
imp 22533 22596
imp 22597 89
= 18284 377
imp 22599 89
all 22600
imp 22601 89
imp 22602 1694
= 1397 2369
imp 22604 89
all 22605
imp 22606 89
= 1402 2381
imp 18331 18261
imp 22609 89
imp 22610 89
imp 22608 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22607 22625
imp 22626 89
imp 22603 22627
imp 22628 89
imp 18391 2308
imp 22629 22630
imp 22598 22631
all 22632
all 22633
s 18428
+ 22635 1
= 22636 238
imp 22637 89
all 22638
imp 22639 89
imp 22640 2276
= 239 18428
imp 22642 89
all 22643
imp 22644 89
= 1811 17557
s 18440
= 169 22647
imp 22648 89
all 22649
imp 22650 89
imp 22651 1126
all 22652
all 22653
s 18448
* 22655 5
s 22656
= 1130 22657
imp 22658 89
all 22659
imp 22660 89
* 1 22657
+ 22662 240
= 17 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 22661 22668
imp 22669 89
imp 22670 89
imp 22654 22671
imp 22672 89
imp 22673 89
imp 372 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 2286
imp 22683 89
imp 22684 89
imp 22646 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
imp 22645 22699
imp 22700 89
imp 22641 22701
imp 22702 89
= 18429 127
imp 22704 89
all 22705
imp 22706 89
imp 22707 1694
= 128 4346
imp 22709 89
all 22710
imp 22711 89
= 1700 17556
imp 18475 1780
imp 22714 89
imp 22715 89
imp 22713 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22712 22730
imp 22731 89
imp 22708 22732
imp 22733 89
= 18429 238
imp 22735 89
all 22736
imp 22737 89
imp 22738 191
= 239 4346
imp 22740 89
all 22741
imp 22742 89
= 1811 17556
imp 18475 1854
imp 22745 89
imp 22746 89
imp 22744 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
all 22759
imp 22760 89
imp 22743 22761
imp 22762 89
imp 22739 22763
imp 22764 89
imp 22765 2308
imp 22734 22766
imp 22703 22767
all 22768
all 22769
all 22770
spec 2315 17680 3968
spec 22771 17 22772
spec 22634 1 22773
spec 22526 5 22774
spec 22416 5 22775
= 22309 5
imp 22777 89
all 22778
imp 22779 89
imp 22780 1694
= 8 17537
imp 22782 89
all 22783
imp 22784 89
= 1104 18428
imp 22354 4784
imp 22787 89
imp 22788 89
imp 22786 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22785 22803
imp 22804 89
imp 22781 22805
imp 22806 89
= 1 261
refl 168
law 22809
subst 22808 168 4167 22156 22810
subst 22141 4167 168 22811 22139
= 7 5082
imp 22813 89
all 22814
imp 22815 89
imp 22816 1694
= 18739 5
imp 22818 89
all 22819
imp 22820 89
= 18744 127
imp 18815 1777
imp 22823 89
imp 22824 89
imp 1551 22825
imp 22826 89
imp 22827 89
imp 22822 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
imp 22821 22842
imp 22843 89
imp 22817 22844
imp 22845 89
* 356 2678
s 17680
= 2435 1
+ 51 7784
+ 51 22850
= 1 2357
= 2357 1
+ 22850 51
+ 17821 51
= 22855 1
+ 7784 51
+ 51 22857
+ 51 17925
= 22859 430
= 17925 1
+ 17 4167
+ 112 430
+ 51 113
= 22863 22864
+ 5 128
= 7277 22866
all 22867
spec 34 17 3968
spec 22868 51 22869
spec 22865 17 22870
+ 17 2678
= 17929 113
refl 22872
law 22874
subst 22873 2678 4167 22139 22875
+ 7789 1
+ 112 113
= 22877 22878
spec 7279 17 7280
spec 22879 51 22880
subst 22861 22872 22862 22876 22881
subst 22861 22862 22850 22871 22882
refl 22858
law 22884
subst 22860 22857 22850 22883 22885
+ 17821 1
+ 51 22877
= 22887 22888
spec 5124 7784 5125
spec 22889 51 22890
subst 22856 22858 22851 22886 22891
s 22850
= 1 22855
+ 22850 0
s 22895
+ 17821 0
s 22897
= 22898 193
add0 22850
law 22900
refl 22896
law 22902
subst 22899 22895 22850 22901 22903
addS 22850 0
law 22905
subst 22856 22896 22893 22904 22906
refl 22854
law 22908
subst 22894 22854 22893 22907 22909
= 2357 193
= 2356 1
s 7784
= 1 17925
+ 7784 0
s 22915
= 18119 193
add0 7784
law 22918
refl 22916
law 22920
subst 22917 22915 7784 22919 22921
addS 7784 0
law 22923
subst 22861 22916 22913 22922 22924
refl 22857
law 22926
subst 22914 22857 22913 22925 22927
= 2356 193
refl 17680
law 22930
subst 22929 2680 7784 12222 22931
subst 22912 22913 22857 22928 22932
subst 22912 22857 22850 22883 22933
refl 22848
law 22935
subst 22911 17680 22850 22934 22936
subst 22853 22893 22854 22910 22937
subst 22853 22854 22851 22892 22938
subst 22852 22848 22851 22939 22936
* 7110 4167
* 7110 2775
= 22942 1
+ 4167 4167
+ 2775 2775
= 22945 1
+ 51 22862
+ 51 17927
= 22948 430
refl 22947
law 22950
subst 22949 22862 22850 22871 22951
= 3840 22864
spec 5124 17 5125
spec 22953 4167 22954
subst 22946 22947 22851 22952 22955
* 51 4167
+ 22957 22957
* 51 2775
+ 22959 22959
= 22960 1
+ 4167 22957
+ 2775 22959
= 22963 3840
= 22959 1
+ 7650 7302
+ 7650 7305
= 22967 1
+ 51 7302
+ 51 7305
= 22970 430
refl 22969
law 22972
subst 22971 7302 17 7396 22973
= 22967 8202
refl 22966
law 22976
subst 22975 7650 51 7689 22977
subst 22968 22969 4167 22974 22978
spec 7696 17 7697
subst 22965 22966 4167 22979 22980
refl 22962
law 22982
subst 22964 22957 4167 22981 22983
+ 1 22959
= 22960 22985
refl 22958
law 22987
subst 22986 22957 4167 22981 22988
subst 22961 22962 22944 22984 22989
spec 7429 4167 7435
subst 22943 22958 22944 22990 22991
subst 22943 22944 22851 22956 22992
* 7110 2678
* 7110 2434
= 22995 7427
refl 22994
law 22997
subst 22996 2678 4167 22139 22998
* 1 2434
= 2435 23000
refl 22847
law 23002
subst 23001 356 7110 7750 23003
subst 22849 22994 22941 22999 23004
subst 22849 22941 22851 22993 23005
subst 22849 22851 22848 22940 23006
subst 22846 22847 22848 23007 3968
subst 22807 2678 168 22812 23008
mp 22307 22776 23009
+ 168 17
= 23011 17680
+ 261 112
= 23013 2356
imp 22382 191
imp 17584 21939
imp 23016 89
imp 23017 89
imp 22388 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
imp 22387 23032
imp 23033 89
imp 23015 23034
imp 23035 89
imp 17605 23036
imp 23014 23037
+ 238 5
= 23039 17536
imp 18253 17676
imp 23040 23041
all 23042
= 18 3310
= 18284 112
imp 23045 89
all 23046
imp 23047 89
imp 23048 191
= 113 2369
imp 23050 89
all 23051
imp 23052 89
= 2004 2381
imp 18331 2081
imp 23055 89
imp 23056 89
imp 23054 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23053 23071
imp 23072 89
imp 23049 23073
imp 23074 89
= 18284 17
imp 23076 89
all 23077
imp 23078 89
imp 23079 191
= 25 2369
imp 23081 89
all 23082
imp 23083 89
= 1326 2381
imp 18331 1968
imp 23086 89
imp 23087 89
imp 23085 23088
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
imp 23084 23102
imp 23103 89
imp 23080 23104
imp 23105 89
imp 23075 23106
imp 23044 23107
all 23108
all 23109
spec 2353 17680 3968
spec 23110 168 23111
spec 23043 17 23112
spec 23038 5 23113
= 23013 1
= 1 2356
subst 23116 17680 22850 22934 22931
+ 4167 17
spec 22953 17 22954
= 23013 22136
refl 23011
law 23121
subst 23120 168 4167 22156 23122
subst 23115 23118 22850 23119 23123
subst 23115 22850 17680 23117 23124
mp 23012 23114 23125
mp 2433 23126 3968
mp 22239 23010 23127
mp 2433 23128 3968
subst 104 18632 1074 22208 23129
intro 23130
intro 23131
gen 23132
gen 23133
gen 23134
mp 2555 22186 23135
intro 23136
imp 19052 89
all 23138
spec 1324 112 3968
= 1130 112
imp 23141 89
all 23142
imp 23143 89
imp 23144 1694
= 113 240
imp 23146 89
all 23147
imp 23148 89
= 2004 516
imp 1736 2056
imp 23151 89
imp 23152 89
imp 23150 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
imp 23149 23167
imp 23168 89
imp 23145 23169
imp 23170 89
= 3284 127
imp 23172 89
all 23173
imp 23174 89
imp 23175 2276
= 128 377
imp 23177 89
all 23178
imp 23179 89
= 1700 954
imp 21996 22391
imp 23182 89
imp 23183 89
imp 23181 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 23180 23198
imp 23199 89
imp 23176 23200
imp 23201 89
= 1390 240
imp 23203 89
all 23204
imp 23205 89
imp 23206 6497
= 3317 464
imp 23208 89
all 23209
imp 23210 89
= 3322 1106
imp 3383 6504
imp 23213 89
imp 23214 89
imp 1440 23215
imp 23216 89
imp 23217 89
imp 23212 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23211 23232
imp 23233 89
imp 23207 23234
imp 23235 89
* 64 112
= 23237 17
+ 127 240
= 23239 377
+ 240 377
= 23241 464
= 3284 1746
imp 23243 89
all 23244
imp 23245 89
+ 1751 377
= 17 23247
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 23246 23252
imp 23253 89
imp 23254 89
imp 1743 23255
imp 23256 89
imp 23257 89
imp 372 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
= 1388 112
= 19635 377
imp 23268 89
all 23269
imp 23270 89
imp 23271 1395
= 1397 516
imp 23273 89
all 23274
imp 23275 89
= 1402 1328
imp 21224 1486
imp 23278 89
imp 23279 89
imp 23277 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23276 23294
imp 23295 89
imp 23272 23296
imp 23297 89
imp 23267 23298
imp 20055 23299
imp 1387 23300
imp 23266 23301
imp 23242 23302
+ 377 464
= 23304 516
= 1390 1711
imp 23306 89
all 23307
imp 23308 89
+ 1716 464
= 17 23310
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
imp 23309 23315
imp 23316 89
imp 23317 89
imp 1708 23318
imp 23319 89
imp 23320 89
imp 372 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
= 1772 127
= 19752 464
imp 23331 89
all 23332
imp 23333 89
imp 23334 19633
= 6998 954
imp 23336 89
all 23337
imp 23338 89
= 8909 1449
imp 8971 19720
imp 23341 89
imp 23342 89
imp 20793 23343
imp 23344 89
imp 23345 89
imp 23340 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 23339 23360
imp 23361 89
imp 23335 23362
imp 23363 89
imp 23330 23364
imp 19023 23365
imp 2053 23366
imp 23329 23367
imp 23305 23368
all 23369
+ 464 516
= 23371 954
= 19894 516
imp 23373 89
all 23374
imp 23375 89
imp 23376 19750
= 19358 1106
imp 23378 89
all 23379
imp 23380 89
= 20758 1412
imp 20897 20830
imp 23383 89
imp 23384 89
imp 23382 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23381 23399
imp 23400 89
imp 23377 23401
imp 23402 89
imp 2279 23403
imp 20710 23404
imp 1771 23405
imp 21996 23406
imp 23372 23407
all 23408
all 23409
= 20070 954
imp 23411 89
all 23412
imp 23413 89
imp 23414 19892
= 20857 1328
imp 23416 89
all 23417
imp 23418 89
= 20862 1441
imp 21023 20924
imp 23421 89
imp 23422 89
imp 23420 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 23419 23437
imp 23438 89
imp 23415 23439
imp 23440 89
imp 6500 23441
imp 1227 23442
imp 3383 23443
imp 1440 23444
imp 23212 23445
all 23446
all 23447
all 23448
= 20232 1106
imp 23450 89
all 23451
imp 23452 89
imp 23453 1395
= 20983 1449
imp 23455 89
all 23456
imp 23457 89
= 20988 1404
imp 21047 1483
imp 23460 89
imp 23461 89
imp 21150 23462
imp 23463 89
imp 23464 89
imp 23459 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23458 23479
imp 23480 89
imp 23454 23481
imp 23482 89
imp 1389 23483
imp 1227 23484
imp 1477 23485
imp 21224 23486
imp 23277 23487
all 23488
all 23489
all 23490
all 23491
= 1326 1449
= 20344 377
imp 23494 89
all 23495
imp 23496 89
imp 23497 1395
= 1397 1412
imp 23499 89
all 23500
imp 23501 89
= 1402 5922
imp 21278 1486
imp 23504 89
imp 23505 89
imp 23503 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 23502 23520
imp 23521 89
imp 23498 23522
imp 23523 89
imp 1389 23524
imp 1227 23525
imp 1387 23526
imp 20793 23527
imp 23493 23528
all 23529
all 23530
all 23531
all 23532
all 23533
spec 1518 377 3968
spec 23534 127 23535
spec 23492 112 23536
spec 23449 240 23537
spec 23410 17 23538
spec 23370 1 23539
spec 23303 5 23540
= 23241 1
+ 377 240
= 1 23543
+ 1 377
= 1397 23545
spec 15 240 3968
spec 23546 127 23547
refl 1919
law 23549
subst 23544 1919 23239 23548 23550
subst 23542 1919 377 3968 23551
mp 23240 23541 23552
mp 1363 23553 3968
mp 19052 23554 3968
mp 1387 23555 3968
* 10092 127
= 23557 1
* 59 112
= 1919 377
imp 1394 6497
imp 1477 6504
imp 23562 89
imp 23563 89
imp 1440 23564
imp 23565 89
imp 23566 89
imp 1403 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 1401 23581
imp 23582 89
imp 23561 23583
imp 23584 89
= 19635 464
imp 23586 89
all 23587
imp 23588 89
imp 23589 1395
= 6998 516
imp 23591 89
all 23592
imp 23593 89
= 8909 1328
imp 8971 1483
imp 23596 89
imp 23597 89
imp 21224 23598
imp 23599 89
imp 23600 89
imp 23595 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
imp 23594 23615
imp 23616 89
imp 23590 23617
imp 23618 89
= 23543 464
* 70 127
= 23621 112
imp 18969 23622
imp 1363 23623
imp 23266 23624
imp 23620 23625
imp 23619 23626
imp 20752 19633
imp 20827 19720
imp 23629 89
imp 23630 89
imp 20793 23631
imp 23632 89
imp 23633 89
imp 20759 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 20757 23648
imp 23649 89
imp 23628 23650
imp 23651 89
+ 464 377
= 23653 516
imp 20055 23330
imp 1771 23655
imp 23329 23656
imp 23654 23657
imp 23652 23658
all 23659
imp 20855 19750
imp 20921 19825
imp 23662 89
imp 23663 89
imp 20897 23664
imp 23665 89
imp 23666 89
imp 20863 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 20861 23681
imp 23682 89
imp 23661 23683
imp 23684 89
+ 516 464
= 23686 954
imp 19023 2279
imp 3383 23688
imp 21996 23689
imp 23687 23690
imp 23685 23691
all 23692
all 23693
imp 20981 19892
imp 21047 19967
imp 23696 89
imp 23697 89
imp 21023 23698
imp 23699 89
imp 23700 89
imp 20989 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
all 23713
imp 23714 89
imp 20987 23715
imp 23716 89
imp 23695 23717
imp 23718 89
imp 1227 6500
imp 1477 23720
imp 1440 23721
imp 1403 23722
imp 23719 23723
all 23724
all 23725
all 23726
imp 21108 1395
imp 21174 1483
imp 23729 89
imp 23730 89
imp 21150 23731
imp 23732 89
imp 23733 89
imp 21116 23734
imp 23735 89
imp 23736 89
all 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
imp 21114 23748
imp 23749 89
imp 23728 23750
imp 23751 89
imp 8971 1676
imp 21224 23753
imp 23595 23754
imp 23752 23755
all 23756
all 23757
all 23758
all 23759
imp 20793 1677
imp 23493 23761
imp 23524 23762
all 23763
all 23764
all 23765
all 23766
all 23767
spec 1686 377 3968
spec 23768 240 23769
spec 23760 112 23770
spec 23727 127 23771
spec 23694 17 23772
spec 23660 5 23773
spec 23627 1 23774
mp 23585 23775 3968
mp 23560 23776 3968
mp 1363 23777 3968
mp 1387 23778 3968
mp 19052 23779 3968
* 1 9460
* 69 127
= 1 23782
= 23782 1
* 10092 1
* 5 70
= 23785 23786
spec 86 1 3968
spec 85 5 23788
spec 23787 112 23789
= 23782 9013
= 70 12330
spec 66 5 3968
spec 23792 1 23793
refl 23559
law 23795
subst 23791 59 64 23794 23796
subst 23784 23237 23781 23790 23797
subst 23783 23559 23781 23798 23796
subst 23558 23781 23559 23799 23790
subst 23558 23559 17 23780 23800
mp 23238 23556 23801
mp 23236 3968 23802
intro 23803
gen 23804
mp 23139 23140 23805
intro 23806
dne 23807
mp 23202 3968 23808
intro 23809
gen 23810
mp 23139 23140 23811
intro 23812
dne 23813
mp 23171 3968 23814
intro 23815
gen 23816
mp 23139 23140 23817
intro 23818
dne 23819
intro 23820
intro 23821
gen 23822
gen 23823
gen 23824
gen 23825
mp 2354 23137 23826
intro 23827
= 22054 241
imp 23829 89
all 23830
imp 23831 89
imp 23832 6497
= 1130 459
imp 23834 89
all 23835
imp 23836 89
= 3455 1336
imp 3518 6504
imp 23839 89
imp 23840 89
imp 22088 23841
imp 23842 89
imp 23843 89
imp 23838 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 23837 23858
imp 23859 89
imp 23833 23860
imp 23861 89
imp 23832 191
imp 22088 3521
imp 23864 89
imp 23865 89
imp 23838 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23837 23880
imp 23881 89
imp 23863 23882
imp 23883 89
= 112 1
imp 23884 23885
imp 23862 23886
+ 3415 1
= 23888 459
imp 23889 89
all 23890
imp 23891 89
imp 23892 1694
= 3284 1166
imp 23894 89
all 23895
imp 23896 89
= 18294 1744
= 1130 20006
imp 23899 89
all 23900
imp 23901 89
+ 20011 240
= 17 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 23902 23908
imp 23909 89
imp 23910 89
imp 20000 23911
imp 23912 89
imp 23913 89
imp 372 23914
imp 23915 89
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23922 18870
imp 23923 89
imp 23924 89
imp 23898 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23897 23939
imp 23940 89
imp 23893 23941
imp 23942 89
imp 23892 191
imp 23922 18370
imp 23945 89
imp 23946 89
imp 23898 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
all 23959
imp 23960 89
imp 23897 23961
imp 23962 89
imp 23944 23963
imp 23964 89
imp 23965 104
imp 23943 23966
all 23967
+ 6734 1
= 23969 112
imp 23970 89
all 23971
imp 23972 89
imp 23973 1694
= 113 1131
imp 23975 89
all 23976
imp 23977 89
= 2004 1709
imp 20193 2056
imp 23980 89
imp 23981 89
imp 23979 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 23978 23996
imp 23997 89
imp 23974 23998
imp 23999 89
imp 23973 191
imp 20193 2081
imp 24002 89
imp 24003 89
imp 23979 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 23978 24018
imp 24019 89
imp 24001 24020
imp 24021 89
imp 24022 104
imp 24000 24023
all 24024
all 24025
spec 2107 238 3968
spec 24026 261 24027
spec 23968 17 24028
spec 23887 8 24029
mp 2307 24030 3968
imp 14133 2276
= 3317 377
imp 24033 89
all 24034
imp 24035 89
= 3322 954
imp 21996 3386
imp 24038 89
imp 24039 89
imp 24037 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
imp 24036 24054
imp 24055 89
imp 24032 24056
imp 24057 89
= 3284 241
imp 24059 89
all 24060
imp 24061 89
imp 24062 191
= 1130 377
imp 24064 89
all 24065
imp 24066 89
= 3455 954
imp 21996 3521
imp 24069 89
imp 24070 89
imp 24068 24071
imp 24072 89
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 24067 24085
imp 24086 89
imp 24063 24087
imp 24088 89
= 25 0
imp 23832 24090
* 59 14090
= 24092 17
imp 24093 89
imp 1227 24094
imp 24095 89
imp 24096 89
imp 3518 24097
imp 24098 89
imp 24099 89
imp 22088 24100
imp 24101 89
imp 24102 89
imp 23838 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 23837 24117
imp 24118 89
imp 24091 24119
imp 24120 89
imp 24089 24121
imp 24058 24122
imp 1394 1694
imp 1440 18261
imp 24125 89
imp 24126 89
imp 1403 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 1401 24141
imp 24142 89
imp 24124 24143
imp 24144 89
= 1390 459
imp 24146 89
all 24147
imp 24148 89
imp 24149 191
= 3284 464
imp 24151 89
all 24152
imp 24153 89
= 18294 1106
imp 1440 18370
imp 24156 89
imp 24157 89
imp 24155 24158
imp 24159 89
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24154 24172
imp 24173 89
imp 24150 24174
imp 24175 89
imp 23892 216
imp 18367 1925
imp 24178 89
imp 24179 89
imp 23922 24180
imp 24181 89
imp 24182 89
imp 23898 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 23897 24197
imp 24198 89
imp 24177 24199
imp 24200 89
imp 24176 24201
imp 24145 24202
all 24203
= 19635 112
imp 24205 89
all 24206
imp 24207 89
imp 24208 1694
= 113 516
imp 24210 89
all 24211
imp 24212 89
= 2004 1328
imp 21224 2056
imp 24215 89
imp 24216 89
imp 24214 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 24213 24231
imp 24232 89
imp 24209 24233
imp 24234 89
= 19635 261
imp 24236 89
all 24237
imp 24238 89
imp 24239 191
= 401 516
imp 24241 89
all 24242
imp 24243 89
= 2145 1328
imp 21224 2184
imp 24246 89
imp 24247 89
imp 24245 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24244 24262
imp 24263 89
imp 24240 24264
imp 24265 89
= 23969 261
imp 24267 89
all 24268
imp 24269 89
imp 24270 216
= 401 1131
imp 24272 89
all 24273
imp 24274 89
= 2145 1709
imp 20193 2243
imp 24277 89
imp 24278 89
imp 24276 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24275 24293
imp 24294 89
imp 24271 24295
imp 24296 89
imp 24266 24297
imp 24235 24298
all 24299
all 24300
spec 2269 127 3968
spec 24301 112 24302
spec 24204 5 24303
spec 24123 1 24304
mp 1801 24305 3968
mp 1875 24306 3968
mp 1949 24031 24307
intro 24308
intro 24309
intro 24310
gen 24311
gen 24312
gen 24313
gen 24314
gen 24315
mp 2316 23828 24316
intro 24317
s 261
+ 24319 1
= 24320 17
imp 24321 89
all 24322
imp 24323 89
imp 24324 191
= 25 261
imp 24326 89
all 24327
imp 24328 89
= 1326 459
= 1130 2156
imp 24331 89
all 24332
imp 24333 89
+ 2161 240
= 17 24335
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
imp 24334 24340
imp 24341 89
imp 24342 89
imp 2153 24343
imp 24344 89
imp 24345 89
imp 372 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
imp 24354 1968
imp 24355 89
imp 24356 89
imp 24330 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 24329 24371
imp 24372 89
imp 24325 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
all 24378
imp 2274 24379
all 24380
imp 608 191
imp 24090 89
all 24383
imp 24384 89
= 1326 0
= 1130 359
imp 24387 89
all 24388
imp 24389 89
+ 364 240
= 17 24391
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
imp 24390 24396
imp 24397 89
imp 24398 89
imp 1263 24399
imp 24400 89
imp 24401 89
imp 372 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
imp 24410 1968
imp 24411 89
imp 24412 89
imp 24386 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24385 24427
imp 24428 89
imp 24382 24429
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
all 24434
ind 2274
imp 612 1102
imp 216 89
all 24438
imp 24439 89
= 1104 0
imp 24410 1236
imp 24442 89
imp 24443 89
imp 24441 24444
imp 24445 89
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 24455 89
all 24456
imp 24457 89
imp 24440 24458
imp 24459 89
imp 24437 24460
imp 24461 89
spec 24432 0 3968
imp 612 24462
spec 1259 0 3968
spec 24464 1 24465
imp 14542 612
imp 97 24467
spec 210 0 3968
spec 24468 1 24469
spec 97 1 3968
mp 97 24470 24471
refl 0
law 24473
subst 191 0 1 3968 24474
mp 191 3968 24475
intro 24476
mp 14542 24472 24477
mp 612 24466 24478
mp 24462 24463 24479
intro 24480
mp 24434 3968 24481
intro 24482
imp 612 1524
imp 24410 2113
imp 24485 89
imp 24486 89
imp 24441 24487
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 24440 24501
imp 24502 89
imp 24484 24503
imp 24504 89
spec 24432 51 3968
subst 9361 1 0 3968 9365
spec 1605 0 3968
subst 24505 0 1 24507 24508
mp 24505 24506 24509
intro 24510
mp 24434 3968 24511
intro 24512
mp 192 24483 24513
intro 24514
dne 24515
gen 24516
mp 24435 24436 24517
spec 198 1 3968
mp 192 24519 3968
= 2206 112
imp 24521 89
all 24522
imp 24523 89
imp 24524 191
= 113 238
imp 24526 89
all 24527
imp 24528 89
= 2004 1166
imp 2240 2081
imp 24531 89
imp 24532 89
imp 24530 24533
imp 24534 89
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
imp 24529 24547
imp 24548 89
imp 24525 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
imp 2348 89
all 24555
= 1130 17
imp 24557 89
all 24558
imp 24559 89
imp 24560 191
= 25 240
imp 24562 89
all 24563
imp 24564 89
= 1326 516
imp 1736 1968
imp 24567 89
imp 24568 89
imp 24566 24569
imp 24570 89
imp 24571 89
all 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 24565 24583
imp 24584 89
imp 24561 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
spec 24590 1 3968
= 1877 127
imp 24592 89
all 24593
imp 24594 89
imp 24595 191
= 128 241
imp 24597 89
all 24598
imp 24599 89
= 1700 1131
imp 1918 21939
imp 24602 89
imp 24603 89
imp 24601 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
imp 24600 24618
imp 24619 89
imp 24596 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
= 1130 261
imp 24626 89
all 24627
imp 24628 89
imp 24629 191
= 401 240
imp 24631 89
all 24632
imp 24633 89
= 2145 516
imp 1736 2184
imp 24636 89
imp 24637 89
imp 24635 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24634 24652
imp 24653 89
imp 24630 24654
imp 24655 89
imp 24656 89
all 24657
imp 22017 89
all 24659
imp 24660 89
spec 24661 6 3968
= 22054 240
imp 24663 89
all 24664
imp 24665 89
imp 24666 191
= 3317 459
imp 24668 89
all 24669
imp 24670 89
= 3322 1336
imp 3383 1851
imp 24673 89
imp 24674 89
imp 22088 24675
imp 24676 89
imp 24677 89
imp 24672 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24671 24692
imp 24693 89
imp 24667 24694
imp 24695 89
imp 24696 89
all 24697
imp 24698 89
imp 24595 216
imp 1771 1925
imp 24701 89
imp 24702 89
imp 1918 24703
imp 24704 89
imp 24705 89
imp 24601 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24600 24720
imp 24721 89
imp 24700 24722
imp 24723 89
spec 24697 8 3968
= 22054 5
imp 24726 89
all 24727
imp 24728 89
= 18 0
imp 24729 24730
= 8 459
imp 24732 89
all 24733
imp 24734 89
= 1104 1336
* 59 23543
= 24737 17
imp 24738 89
imp 1227 24739
imp 24740 89
imp 24741 89
imp 1193 24742
imp 24743 89
imp 24744 89
imp 22088 24745
imp 24746 89
imp 24747 89
imp 24736 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 24735 24762
imp 24763 89
imp 24731 24764
imp 24765 89
= 1 127
refl 112
law 24768
subst 24767 112 168 3968 24769
= 3284 238
imp 24771 89
all 24772
imp 24773 89
imp 24774 191
= 239 377
imp 24776 89
all 24777
imp 24778 89
= 1811 954
imp 21996 1854
imp 24781 89
imp 24782 89
imp 24780 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
all 24795
imp 24796 89
imp 24779 24797
imp 24798 89
imp 24775 24799
imp 24800 89
= 22054 238
imp 24802 89
all 24803
imp 24804 89
imp 24805 24090
= 239 459
imp 24807 89
all 24808
imp 24809 89
= 1811 1336
imp 1847 24097
imp 24812 89
imp 24813 89
imp 22088 24814
imp 24815 89
imp 24816 89
imp 24811 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
imp 24828 89
all 24829
imp 24830 89
imp 24810 24831
imp 24832 89
imp 24806 24833
imp 24834 89
imp 24801 24835
imp 23202 24836
imp 23206 1694
imp 1440 22501
imp 24839 89
imp 24840 89
imp 23212 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 23211 24855
imp 24856 89
imp 24838 24857
imp 24858 89
= 1390 241
imp 24860 89
all 24861
imp 24862 89
imp 24863 191
= 1130 464
imp 24865 89
all 24866
imp 24867 89
= 3455 1106
imp 1440 3521
imp 24870 89
imp 24871 89
imp 24869 24872
imp 24873 89
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
imp 24868 24886
imp 24887 89
imp 24864 24888
imp 24889 89
= 23888 241
imp 24891 89
all 24892
imp 24893 89
imp 24894 216
= 1130 1166
imp 24896 89
all 24897
imp 24898 89
= 3455 1744
imp 3518 1925
imp 24901 89
imp 24902 89
imp 23922 24903
imp 24904 89
imp 24905 89
imp 24900 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
imp 24899 24920
imp 24921 89
imp 24895 24922
imp 24923 89
imp 24890 24924
imp 24859 24925
all 24926
spec 24301 17 24302
spec 24927 5 24928
spec 24837 1 24929
mp 23171 24930 3968
mp 24656 24931 3968
subst 24766 168 112 24770 24932
mp 24724 24725 24933
intro 24934
mp 24699 3968 24935
intro 24936
gen 24937
mp 24658 24662 24938
intro 24939
dne 24940
mp 24625 3968 24941
intro 24942
gen 24943
mp 24556 24591 24944
intro 24945
dne 24946
mp 24554 3968 24947
intro 24948
gen 24949
mp 196 24520 24950
intro 24951
dne 24952
mp 24378 3968 24953
intro 24954
+ 381 1
= 24956 5
imp 24957 89
all 24958
imp 24959 89
imp 24960 1524
= 8 168
imp 24962 89
all 24963
imp 24964 89
= 1104 241
imp 6730 1126
all 24967
all 24968
imp 24969 6750
imp 24970 89
imp 24971 89
imp 372 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
all 24978
imp 24979 89
imp 24980 2113
imp 24981 89
imp 24982 89
imp 24966 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
imp 24965 24997
imp 24998 89
imp 24961 24999
imp 25000 89
spec 24376 51 3968
= 24320 5
imp 25003 89
all 25004
imp 25005 89
imp 25006 1524
= 8 261
imp 25008 89
all 25009
imp 25010 89
= 1104 459
imp 24354 2113
imp 25013 89
imp 25014 89
imp 25012 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25011 25029
imp 25030 89
imp 25007 25031
imp 25032 89
spec 1605 6 3968
subst 25033 0 1 24507 25034
mp 25001 25002 25035
intro 25036
mp 24378 3968 25037
intro 25038
mp 192 24955 25039
intro 25040
dne 25041
gen 25042
intro 25043
gen 25044
mp 24381 24518 25045
mp 2275 24318 25046
intro 25047
= 112 17
imp 25049 89
= 17 112
imp 25051 89
imp 23885 89
imp 25053 11992
imp 868 25054
spec 210 17 3968
spec 25055 112 25056
mp 2003 25057 18956
subst 18730 17 112 3968 18926
mp 25049 3968 25059
intro 25060
mp 25052 25058 25061
imp 1881 24730
imp 1847 24742
imp 25064 89
imp 25065 89
imp 1918 25066
imp 25067 89
imp 25068 89
imp 1883 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
all 25078
imp 25079 89
imp 25080 89
all 25081
imp 25082 89
imp 245 25083
imp 25084 89
imp 25063 25085
imp 25086 89
imp 1805 1694
imp 1736 22357
imp 25089 89
imp 25090 89
imp 1812 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 1810 25105
imp 25106 89
imp 25088 25107
imp 25108 89
imp 1693 2276
imp 1736 22391
imp 25111 89
imp 25112 89
imp 1701 25113
imp 25114 89
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
imp 1699 25127
imp 25128 89
imp 25110 25129
imp 25130 89
= 23039 240
imp 14133 6497
imp 21996 23215
imp 25134 89
imp 25135 89
imp 24037 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
all 25148
imp 25149 89
imp 24036 25150
imp 25151 89
imp 25133 25152
imp 25153 89
= 113 0
imp 23832 25155
* 59 20531
= 25157 17
imp 25158 89
imp 1227 25159
imp 25160 89
imp 25161 89
imp 3518 25162
imp 25163 89
imp 25164 89
imp 22088 25165
imp 25166 89
imp 25167 89
imp 23838 25168
imp 25169 89
imp 25170 89
all 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 23837 25182
imp 25183 89
imp 25156 25184
imp 25185 89
imp 24089 25186
imp 25154 25187
imp 25132 25188
+ 241 17
= 25190 377
imp 25191 24203
all 25192
= 14134 464
imp 23589 1694
imp 8971 1777
imp 25196 89
imp 25197 89
imp 21224 25198
imp 25199 89
imp 25200 89
imp 23595 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 23594 25215
imp 25216 89
imp 25195 25217
imp 25218 89
= 19635 1166
imp 25220 89
all 25221
imp 25222 89
imp 25223 191
= 1390 516
imp 25225 89
all 25226
imp 25227 89
+ 1744 112
= 25229 1328
imp 20217 1851
imp 25231 89
imp 25232 89
imp 21224 25233
imp 25234 89
imp 25235 89
imp 25230 25236
imp 25237 89
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
all 25242
imp 25243 89
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
all 25248
imp 25249 89
imp 25228 25250
imp 25251 89
imp 25224 25252
imp 25253 89
= 23969 1166
imp 25255 89
all 25256
imp 25257 89
imp 25258 216
= 1390 1131
imp 25260 89
all 25261
imp 25262 89
= 25229 1709
imp 20217 1925
imp 25265 89
imp 25266 89
imp 20193 25267
imp 25268 89
imp 25269 89
imp 25264 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
all 25279
imp 25280 89
imp 25281 89
all 25282
imp 25283 89
imp 25263 25284
imp 25285 89
imp 25259 25286
imp 25287 89
imp 25254 25288
imp 25219 25289
imp 25194 25290
all 25291
all 25292
= 1688 516
= 19752 127
imp 25295 89
all 25296
imp 25297 89
imp 25298 1694
= 128 954
imp 25300 89
all 25301
imp 25302 89
= 1700 1449
imp 20793 1780
imp 25305 89
imp 25306 89
imp 25304 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
imp 25303 25321
imp 25322 89
imp 25299 25323
imp 25324 89
= 19752 238
imp 25326 89
all 25327
imp 25328 89
imp 25329 191
= 239 954
imp 25331 89
all 25332
imp 25333 89
= 1811 1449
imp 20793 1854
imp 25336 89
imp 25337 89
imp 25335 25338
imp 25339 89
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 25334 25352
imp 25353 89
imp 25330 25354
imp 25355 89
= 19628 238
imp 25357 89
all 25358
imp 25359 89
imp 25360 216
= 239 1336
imp 25362 89
all 25363
imp 25364 89
= 1811 1450
imp 19678 1928
imp 25367 89
imp 25368 89
imp 25366 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25365 25383
imp 25384 89
imp 25361 25385
imp 25386 89
imp 25356 25387
imp 25325 25388
imp 25294 25389
all 25390
all 25391
all 25392
spec 1956 127 3968
spec 25393 112 25394
spec 25293 1 25395
spec 25193 17 25396
spec 25189 5 25397
mp 2141 25398 3968
mp 25131 25399 3968
mp 25109 25400 3968
mp 25087 3968 25401
intro 25402
gen 25403
mp 2143 25062 25404
intro 25405
dne 25406
mp 2264 3968 25407
intro 25408
= 1 18
= 13 51
= 401 112
imp 25412 89
all 25413
imp 25414 89
imp 25415 1524
= 113 112
imp 25417 89
all 25418
imp 25419 89
= 2004 377
imp 2053 1581
imp 25422 89
imp 25423 89
imp 1363 25424
imp 25425 89
imp 25426 89
imp 25421 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25420 25441
imp 25442 89
imp 25416 25443
imp 25444 89
imp 25415 1694
imp 1363 2056
imp 25447 89
imp 25448 89
imp 25421 25449
imp 25450 89
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 25420 25463
imp 25464 89
imp 25446 25465
imp 25466 89
= 239 127
imp 25468 89
all 25469
imp 25470 89
imp 25471 2276
= 128 127
imp 25473 89
all 25474
imp 25475 89
= 1700 464
imp 2029 22391
imp 25478 89
imp 25479 89
imp 25477 25480
imp 25481 89
imp 25482 89
all 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
imp 25476 25494
imp 25495 89
imp 25472 25496
imp 25497 89
imp 25471 191
imp 2029 21939
imp 25500 89
imp 25501 89
imp 25477 25502
imp 25503 89
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
all 25508
imp 25509 89
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 25476 25516
imp 25517 89
imp 25499 25518
imp 25519 89
imp 25520 6696
imp 25498 25521
= 1130 240
imp 25523 89
all 25524
imp 25525 89
imp 25526 1694
= 3317 240
imp 25528 89
all 25529
imp 25530 89
= 3322 516
imp 1736 22501
imp 25533 89
imp 25534 89
imp 25532 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
imp 25546 89
all 25547
imp 25548 89
imp 25531 25549
imp 25550 89
imp 25527 25551
imp 25552 89
imp 25526 191
imp 1736 24675
imp 25555 89
imp 25556 89
imp 25532 25557
imp 25558 89
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 25531 25571
imp 25572 89
imp 25554 25573
imp 25574 89
imp 25575 104
imp 25553 25576
all 25577
= 3284 112
imp 25579 89
all 25580
imp 25581 89
imp 25582 1694
= 113 377
imp 25584 89
all 25585
imp 25586 89
= 2004 954
imp 21996 2056
imp 25589 89
imp 25590 89
imp 25588 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25587 25605
imp 25606 89
imp 25583 25607
imp 25608 89
imp 25582 191
imp 21996 2081
imp 25611 89
imp 25612 89
imp 25588 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25587 25627
imp 25628 89
imp 25610 25629
imp 25630 89
imp 25631 104
imp 25609 25632
all 25633
all 25634
spec 2107 17 3968
spec 25635 17 25636
spec 25578 5 25637
spec 25522 51 25638
= 7 127
imp 25640 89
all 25641
imp 25642 89
imp 25643 2276
= 1700 127
imp 1551 22391
imp 25646 89
imp 25647 89
imp 25645 25648
imp 25649 89
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 868 25662
imp 25663 89
imp 25644 25664
imp 25665 89
subst 25666 112 17 3968 3968
mp 25467 25639 25667
spec 2134 17 3968
mp 25445 25668 25669
subst 9306 5 51 25670 9355
imp 1875 191
imp 1805 25672
spec 22020 168 22021
spec 25673 1 25674
= 7 238
imp 25676 89
all 25677
imp 25678 89
subst 24767 112 17 3968 24769
spec 92 168 3968
subst 25679 17 112 25680 25681
mp 2139 25675 25682
mp 2205 25683 3968
subst 9361 1 0 25684 9365
subst 17132 0 1 25685 4719
subst 25411 51 5 25671 25686
refl 8
law 25688
subst 25410 8 51 25687 25689
imp 25679 1524
= 1811 127
imp 1847 1581
imp 25693 89
imp 25694 89
imp 1551 25695
imp 25696 89
imp 25697 89
imp 25692 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
imp 25703 89
all 25704
imp 25705 89
imp 25706 89
all 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 11992 25712
imp 25713 89
imp 25691 25714
imp 25715 89
= 261 193
subst 25717 17 112 25680 22810
spec 2134 168 3968
subst 25716 168 261 25718 25719
subst 22050 51 8 25690 25720
mp 2264 3968 25721
intro 25722
mp 25050 25409 25723
intro 25724
dne 25725
mp 2264 3968 25726
intro 25727
= 13 0
= 2 0
= 113 261
imp 25731 89
all 25732
imp 25733 89
imp 868 18947
imp 1693 25735
= 3284 5
imp 25737 89
all 25738
imp 25739 89
imp 108 25740
imp 21966 25741
all 25742
spec 125 261 3968
spec 25743 17 25744
spec 25736 168 25745
mp 1998 25746 3968
spec 102 17 3968
mp 25734 25747 25748
mp 2139 25675 25749
mp 2205 25750 3968
subst 9361 1 0 25751 9365
add0 0
law 25753
subst 25730 0 1 25752 25754
subst 25729 0 5 22026 25755
subst 25410 8 0 25756 25689
= 1877 5
imp 25758 89
all 25759
imp 25760 89
imp 25761 1102
= 8 241
imp 25763 89
all 25764
imp 25765 89
= 1104 1131
imp 1918 1236
imp 25768 89
imp 25769 89
imp 25767 25770
imp 25771 89
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
all 25782
imp 25783 89
imp 25766 25784
imp 25785 89
imp 25762 25786
imp 25787 89
imp 25761 25788
spec 1259 261 3968
spec 25789 168 25790
mp 2210 25791 22123
subst 22050 0 8 25757 25792
mp 2264 3968 25793
intro 25794
mp 18943 25728 25795
intro 25796
dne 25797
intro 25798
intro 25799
gen 25800
gen 25801
gen 25802
gen 25803
mp 2270 25048 25804
intro 25805
spec 1324 1 3968
= 169 17
imp 25808 89
all 25809
imp 25810 89
imp 25811 1524
= 25 17
imp 25813 89
all 25814
imp 25815 89
= 1326 240
imp 1387 1581
imp 25818 89
imp 25819 89
imp 1158 25820
imp 25821 89
imp 25822 89
imp 25817 25823
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 25816 25837
imp 25838 89
imp 25812 25839
imp 25840 89
* 52 51
= 25842 1
+ 5 0
= 25844 5
= 22142 17
= 1576 5
imp 25847 25445
imp 1621 25848
imp 1670 25849
imp 1670 25850
imp 25846 25851
= 14422 112
= 1130 1202
imp 25854 89
all 25855
imp 25856 89
+ 1207 240
= 17 25858
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
imp 25857 25863
imp 25864 89
imp 25865 89
imp 1200 25866
imp 25867 89
imp 25868 89
imp 372 25869
imp 25870 89
imp 25871 89
all 25872
imp 25873 89
imp 25874 89
all 25875
imp 25876 89
= 239 1202
imp 25878 89
all 25879
imp 25880 89
+ 1207 127
= 17 25882
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
imp 25881 25887
imp 25888 89
imp 25889 89
imp 1200 25890
imp 25891 89
imp 25892 89
imp 372 25893
imp 25894 89
imp 25895 89
all 25896
imp 25897 89
imp 25898 89
all 25899
imp 25900 89
imp 25471 1524
imp 1771 1581
imp 25903 89
imp 25904 89
imp 2029 25905
imp 25906 89
imp 25907 89
imp 25477 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
imp 25916 89
all 25917
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
imp 25476 25922
imp 25923 89
imp 25902 25924
imp 25925 89
imp 1577 25926
imp 1621 25927
imp 25901 25928
imp 25877 25929
imp 25853 25930
all 25931
= 5090 127
imp 25526 1524
imp 3383 1581
imp 25935 89
imp 25936 89
imp 1736 25937
imp 25938 89
imp 25939 89
imp 25532 25940
imp 25941 89
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
all 25949
imp 25950 89
imp 25951 89
all 25952
imp 25953 89
imp 25531 25954
imp 25955 89
imp 25934 25956
imp 25957 89
imp 1577 25958
imp 1621 25959
imp 1193 25960
imp 1551 25961
imp 25933 25962
all 25963
all 25964
= 3284 377
imp 25966 89
all 25967
imp 25968 89
imp 25969 1524
= 1397 377
imp 25971 89
all 25972
imp 25973 89
= 1402 954
imp 1477 1581
imp 25976 89
imp 25977 89
imp 21996 25978
imp 25979 89
imp 25980 89
imp 25975 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
all 25990
imp 25991 89
imp 25992 89
all 25993
imp 25994 89
imp 25974 25995
imp 25996 89
imp 25970 25997
imp 25998 89
imp 1577 25999
imp 1227 26000
imp 1387 26001
imp 1158 26002
imp 25817 26003
all 26004
all 26005
all 26006
= 1390 464
imp 26008 89
all 26009
imp 26010 89
imp 26011 1395
= 6998 464
imp 26013 89
all 26014
imp 26015 89
= 8909 1106
imp 1440 23598
imp 26018 89
imp 26019 89
imp 26017 26020
imp 26021 89
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
all 26026
imp 26027 89
imp 26028 89
all 26029
imp 26030 89
imp 26031 89
all 26032
imp 26033 89
imp 26016 26034
imp 26035 89
imp 26012 26036
imp 26037 89
imp 1389 26038
imp 1227 26039
imp 2053 26040
imp 1363 26041
imp 25421 26042
all 26043
all 26044
all 26045
all 26046
imp 1389 23298
imp 1227 26048
imp 1387 26049
imp 2029 26050
imp 2327 26051
all 26052
all 26053
all 26054
all 26055
all 26056
spec 1518 5 3968
spec 26057 5 26058
spec 26047 51 26059
spec 26007 0 26060
spec 25965 1 26061
spec 25932 1 26062
spec 25852 51 26063
add0 5
law 26065
mp 25845 26064 26066
mp 1288 26067 3968
mp 1288 26068 3968
mp 1274 26069 3968
* 18601 51
= 26071 1
= 26071 52
refl 25842
law 26074
subst 26073 52 1 18605 26075
subst 26072 52 1 18605 26076
mp 25843 26070 26077
mp 25841 3968 26078
intro 26079
gen 26080
mp 1323 25807 26081
intro 26082
dne 26083
gen 26084
mp 2135 25806 26085
intro 26086
= 127 112
= 240 127
= 377 240
* 377 193
* 240 193
= 26091 26092
* 464 193
= 26094 26091
= 464 377
imp 26095 26096
* 516 193
= 26098 221
= 516 5
imp 26099 26100
all 26101
spec 229 377 3968
spec 26102 240 26103
spec 26097 1 26104
= 19312 7517
* 464 677
= 26107 1
* 240 69
= 127 1
* 69 240
* 677 377
= 26112 1
* 377 677
= 1 26114
= 26114 1
= 26114 7517
refl 26109
law 26118
subst 26117 69 10092 19325 26119
subst 26116 19122 19107 19302 26120
subst 26115 26109 19107 26121 26119
= 26112 19165
refl 26111
law 26124
subst 26123 69 10092 19325 26125
subst 26113 19397 19107 19446 26126
subst 26113 19107 26109 26122 26127
= 1 26112
* 621 377
= 26130 127
imp 18969 26131
imp 20630 26132
imp 20970 26133
imp 20946 26134
imp 23685 26135
= 6499 240
imp 20055 26137
imp 1477 26138
imp 21097 26139
imp 21073 26140
imp 23719 26141
all 26142
imp 21108 20068
imp 21174 20143
imp 26145 89
imp 26146 89
imp 21150 26147
imp 26148 89
imp 26149 89
imp 21116 26150
imp 26151 89
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 21114 26164
imp 26165 89
imp 26144 26166
imp 26167 89
imp 8971 20218
imp 21224 26169
imp 21200 26170
imp 26168 26171
all 26172
all 26173
imp 21235 20230
imp 21302 20305
imp 26176 89
imp 26177 89
imp 21278 26178
imp 26179 89
imp 26180 89
imp 21244 26181
imp 26182 89
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
all 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 21242 26195
imp 26196 89
imp 26175 26197
imp 26198 89
imp 20827 20330
imp 20793 26200
imp 20759 26201
imp 26199 26202
all 26203
all 26204
all 26205
spec 21443 240 21520
spec 26206 127 26207
spec 26174 112 26208
spec 26143 17 26209
spec 26136 5 26210
mp 23652 26211 3968
mp 20748 26212 3968
mp 20630 26213 3968
mp 2029 26214 3968
mp 1193 26215 3968
subst 26129 26111 112 26216 26125
subst 26110 26111 26109 26128 26217
subst 21655 112 26109 26218 21530
= 1 19096
subst 26220 19093 21535 21662 21660
= 26107 19312
* 377 69
refl 26223
law 26224
subst 26222 69 10092 19325 26225
subst 26108 21699 21535 21840 26226
subst 26108 21535 19093 26221 26227
subst 26108 19093 26109 26219 26228
subst 26106 69 193 3968 26229
mp 26093 26105 26230
mp 26090 3968 26231
intro 26232
gen 26233
mp 18986 19065 26234
intro 26235
dne 26236
mp 26089 3968 26237
intro 26238
gen 26239
mp 18979 18980 26240
intro 26241
dne 26242
mp 26088 3968 26243
intro 26244
gen 26245
mp 18971 18972 26246
intro 26247
dne 26248
mp 25049 3968 26249
intro 26250
gen 26251
mp 18971 18972 26252
intro 26253
dne 26254
mp 37 3968 26255
intro 26256
gen 26257
mp 2002 18956 26258
intro 26259
dne 26260
mp 104 3968 26261
intro 26262
spec 21962 1 22022
mp 1998 26264 3968
mp 2102 26265 3968
subst 9361 1 0 26266 9365
subst 6696 0 1 26267 22025
mp 104 3968 26268
intro 26269
mp 18943 26263 26270
intro 26271
dne 26272
intro 26273
intro 26274
gen 26275
gen 26276
gen 26277
gen 26278
mp 2108 26087 26279
intro 26280
mp 1965 3968 3968
intro 26282
intro 26283
mp 1988 3968 26284
intro 26285
dne 26286
mp 1964 26287 3968
intro 26288
intro 26289
gen 26290
gen 26291
gen 26292
mp 1994 26281 26293
intro 26294
imp 1634 612
all 26296
imp 1959 26297
all 26298
imp 1621 612
all 26300
ind 1959
spec 1622 1 3968
mp 1621 26303 3968
subst 9361 1 51 26304 9365
subst 612 51 1 26305 17137
intro 26306
gen 26307
mp 26301 26302 26308
imp 12296 1126
all 26310
all 26311
imp 26312 12315
imp 26313 89
imp 26314 89
imp 372 26315
imp 26316 89
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
all 26321
imp 26322 89
= 5 266
imp 26324 89
imp 1227 26325
imp 26326 89
imp 26327 89
all 26328
imp 26329 89
imp 26323 26330
spec 1658 5 3968
spec 26331 1 26332
mp 1634 26333 3968
subst 9306 5 1649 3968 9355
= 430 261
imp 26336 89
all 26337
imp 26338 89
= 430 238
imp 26340 89
all 26341
imp 26342 89
= 430 246
imp 26344 89
all 26345
imp 26346 89
imp 612 26347
imp 26343 26348
spec 619 168 3968
spec 26349 1 26350
spec 434 17 3968
mp 26339 26351 26352
imp 1227 612
spec 26354 1 3968
mp 1648 26355 3968
mp 612 26353 26356
subst 612 1649 5 26335 26357
intro 26358
mp 1650 3968 3968
intro 26360
intro 26361
mp 1652 3968 26362
intro 26363
dne 26364
mp 1650 26359 26365
intro 26366
mp 1648 3968 3968
intro 26368
intro 26369
mp 1652 3968 26370
intro 26371
dne 26372
mp 1648 26367 26373
intro 26374
mp 1653 26375 3968
mp 608 3968 26376
intro 26377
gen 26378
mp 1655 26334 26379
intro 26380
dne 26381
intro 26382
gen 26383
intro 26384
gen 26385
mp 26299 26309 26386
mp 1960 26295 26387
intro 26388
imp 23832 24730
imp 3518 24742
imp 26391 89
imp 26392 89
imp 22088 26393
imp 26394 89
imp 26395 89
imp 23838 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
imp 23837 26410
imp 26411 89
imp 26390 26412
imp 26413 89
+ 112 17
= 26415 0
imp 23892 26416
* 59 23653
= 26418 17
imp 26419 89
imp 1227 26420
imp 26421 89
imp 26422 89
imp 18367 26423
imp 26424 89
imp 26425 89
imp 23922 26426
imp 26427 89
imp 26428 89
imp 23898 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
imp 23897 26443
imp 26444 89
imp 26417 26445
imp 26446 89
imp 25258 24441
* 59 23686
= 26449 17
imp 26450 89
imp 1227 26451
imp 26452 89
imp 26453 89
imp 20217 26454
imp 26455 89
imp 26456 89
imp 20193 26457
imp 26458 89
imp 26459 89
imp 25264 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 26471 89
all 26472
imp 26473 89
imp 25263 26474
imp 26475 89
imp 26448 26476
imp 26477 89
* 241 1
* 1201 26479
* 26480 1104
= 26481 14470
s 19099
+ 26483 1
= 26484 6736
imp 26485 89
all 26486
imp 26487 89
+ 6741 19099
= 17 26489
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
imp 26488 26494
imp 26495 89
imp 26496 89
imp 24969 26497
imp 26498 89
imp 26499 89
imp 372 26500
imp 26501 89
imp 26502 89
all 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
s 19100
+ 26509 1
= 26510 2156
imp 26511 89
all 26512
imp 26513 89
+ 2161 19100
= 17 26515
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
imp 26514 26520
imp 26521 89
imp 26522 89
imp 2153 26523
imp 26524 89
imp 26525 89
imp 372 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
+ 459 241
= 26535 1166
+ 1166 459
= 26537 1131
imp 2153 6814
imp 26539 89
imp 26540 89
imp 372 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
* 14470 1
* 26550 1919
= 26551 19099
= 1919 0
imp 19632 26553
+ 954 516
* 59 26555
= 26556 17
imp 26557 89
imp 1227 26558
imp 26559 89
imp 26560 89
imp 19714 26561
imp 26562 89
imp 26563 89
imp 19678 26564
imp 26565 89
imp 26566 89
imp 19641 26567
imp 26568 89
imp 26569 89
all 26570
imp 26571 89
imp 26572 89
all 26573
imp 26574 89
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
imp 19639 26581
imp 26582 89
imp 26554 26583
imp 26584 89
imp 26552 26585
imp 26549 26586
imp 19598 26587
imp 19625 26588
imp 26538 26589
+ 1131 1166
= 26591 1336
= 401 1822
imp 26593 89
all 26594
imp 26595 89
+ 1827 112
= 17 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26596 26602
imp 26603 89
imp 26604 89
imp 1819 26605
imp 26606 89
imp 26607 89
imp 372 26608
imp 26609 89
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
= 24737 19100
= 23543 0
imp 19749 26618
+ 1106 954
* 59 26620
= 26621 17
imp 26622 89
imp 1227 26623
imp 26624 89
imp 26625 89
imp 19819 26626
imp 26627 89
imp 26628 89
imp 19795 26629
imp 26630 89
imp 26631 89
imp 19758 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 26643 89
all 26644
imp 26645 89
imp 19756 26646
imp 26647 89
imp 26619 26648
imp 26649 89
imp 26617 26650
imp 26616 26651
imp 3518 26652
imp 19878 26653
imp 26592 26654
all 26655
+ 1336 1131
= 26657 1744
= 401 1893
imp 26659 89
all 26660
imp 26661 89
+ 1898 112
= 17 26663
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
imp 26662 26668
imp 26669 89
imp 26670 89
imp 1890 26671
imp 26672 89
imp 26673 89
imp 372 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
= 23653 0
imp 19891 26683
+ 1328 1106
* 59 26685
= 26686 17
imp 26687 89
imp 1227 26688
imp 26689 89
imp 26690 89
imp 19961 26691
imp 26692 89
imp 26693 89
imp 19937 26694
imp 26695 89
imp 26696 89
imp 19900 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
imp 19898 26711
imp 26712 89
imp 26684 26713
imp 26714 89
imp 26419 26715
imp 26682 26716
imp 18367 26717
imp 23922 26718
imp 26658 26719
all 26720
all 26721
= 23686 0
imp 20067 26723
+ 1449 1328
* 59 26725
= 26726 17
imp 26727 89
imp 1227 26728
imp 26729 89
imp 26730 89
imp 20137 26731
imp 26732 89
imp 26733 89
imp 20113 26734
imp 26735 89
imp 26736 89
imp 20076 26737
imp 26738 89
imp 26739 89
all 26740
imp 26741 89
imp 26742 89
all 26743
imp 26744 89
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
all 26749
imp 26750 89
imp 20074 26751
imp 26752 89
imp 26724 26753
imp 26754 89
imp 26450 26755
imp 1227 26756
imp 20217 26757
imp 20193 26758
imp 25264 26759
all 26760
all 26761
all 26762
imp 20229 1395
imp 20299 1483
imp 26765 89
imp 26766 89
imp 20275 26767
imp 26768 89
imp 26769 89
imp 20238 26770
imp 26771 89
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 20236 26784
imp 26785 89
imp 26764 26786
imp 26787 89
imp 1389 26788
imp 1227 26789
imp 19714 26790
imp 19678 26791
imp 19641 26792
all 26793
all 26794
all 26795
all 26796
= 1326 1413
= 20338 377
imp 26799 89
all 26800
imp 26801 89
imp 26802 1395
= 1397 18332
imp 26804 89
all 26805
imp 26806 89
= 1402 19642
imp 20387 1486
imp 26809 89
imp 26810 89
imp 26808 26811
imp 26812 89
imp 26813 89
all 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26807 26825
imp 26826 89
imp 26803 26827
imp 26828 89
imp 1389 26829
imp 1227 26830
imp 1387 26831
imp 19795 26832
imp 26798 26833
all 26834
all 26835
all 26836
all 26837
all 26838
spec 1518 1166 3968
spec 26839 459 26840
spec 26797 1104 26841
spec 26763 241 26842
spec 26722 14470 26843
spec 26656 1201 26844
spec 26590 26479 26845
= 26537 1
+ 459 240
s 26848
+ 1166 377
s 26850
= 26851 193
refl 26849
law 26853
subst 26852 26848 464 3968 26854
+ 51 23241
+ 51 26856
= 1 26851
= 26851 1
+ 26856 51
+ 51 23304
+ 26861 51
= 26862 1
+ 23241 51
+ 51 26864
+ 23304 51
+ 51 26866
= 26867 430
= 26866 1
+ 240 3845
+ 377 430
+ 51 1397
= 26871 26872
+ 464 8
+ 5 6998
= 26874 26875
all 26876
spec 34 240 3968
spec 26877 51 26878
spec 26873 377 26879
+ 240 2448
+ 377 8785
= 26882 1397
+ 1 464
= 6998 26884
spec 15 377 3968
spec 26885 51 26886
refl 26881
law 26888
subst 26883 2448 3845 26887 26889
+ 23304 1
+ 377 6998
= 26891 26892
+ 19310 1
= 26894 26874
all 26895
spec 23 240 3968
spec 26896 377 26897
spec 26893 51 26898
subst 26869 26881 26870 26890 26899
subst 26869 26870 26856 26880 26900
refl 26865
law 26902
subst 26868 26864 26856 26901 26903
+ 26861 1
+ 51 26891
= 26905 26906
spec 5124 23241 5125
spec 26907 51 26908
subst 26863 26865 26857 26904 26909
s 26856
= 1 26862
+ 26856 0
s 26913
+ 26861 0
s 26915
= 26916 193
add0 26856
law 26918
refl 26914
law 26920
subst 26917 26913 26856 26919 26921
addS 26856 0
law 26923
subst 26863 26914 26911 26922 26924
refl 26860
law 26926
subst 26912 26860 26911 26925 26927
= 26850 1
+ 3845 240
+ 3795 377
= 26931 1
+ 51 23543
+ 51 23653
= 26934 430
spec 26885 240 26886
refl 26933
law 26937
subst 26935 23543 23241 26936 26938
+ 51 6998
= 5610 26940
spec 5124 377 5125
spec 26941 240 26942
subst 26932 26933 26856 26939 26943
= 26850 23545
= 1166 1
= 1 8785
= 8785 1
+ 377 0
s 26949
= 19366 193
add0 377
law 26952
refl 26950
law 26954
subst 26951 26949 377 26953 26955
addS 377 0
law 26957
subst 26948 26950 459 26956 26958
refl 2448
law 26960
subst 26947 2448 459 26959 26961
subst 26946 2448 3845 26887 26962
refl 26848
law 26964
subst 26945 459 3845 26963 26965
subst 26929 26930 26856 26944 26966
subst 26852 26848 26856 26967 26854
subst 26859 26911 26860 26928 26968
subst 26859 26860 26857 26910 26969
subst 26858 26849 26857 26970 26854
+ 3845 3803
+ 3795 3845
= 26973 1
+ 377 3803
+ 51 26975
+ 464 3845
+ 51 26977
= 26978 430
= 26977 1
+ 464 430
= 26981 26940
+ 516 8
+ 5 19358
= 26983 26984
all 26985
spec 34 377 3968
spec 26986 51 26987
spec 26982 240 26988
subst 26980 26933 26856 26939 26989
refl 26976
law 26991
subst 26979 26975 26856 26990 26992
spec 26941 3803 26942
subst 26974 26976 26857 26993 26994
+ 3845 241
+ 3795 459
= 26997 5610
= 459 1
spec 23546 51 23547
= 1 2448
= 2448 1
= 26950 193
add0 240
law 27004
refl 5093
law 27006
subst 27003 5092 240 27005 27007
addS 240 0
law 27009
subst 27002 5093 241 27008 27010
refl 5087
law 27012
subst 27001 5087 241 27011 27013
subst 26999 5087 3803 27000 27014
refl 26996
law 27016
subst 26998 241 3803 27015 27017
+ 1 459
= 26537 27019
refl 26535
law 27021
subst 27020 459 3845 26963 27022
subst 26847 26996 26972 27018 27023
subst 26847 26972 26857 26995 27024
subst 26847 26857 26849 26971 27025
subst 26847 26849 1166 26855 27026
mp 26536 26846 27027
mp 19598 27028 20741
* 1744 112
s 27030
+ 27031 1
= 27032 1822
imp 27033 89
all 27034
imp 27035 89
+ 1827 27030
= 17 27037
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
imp 27036 27042
imp 27043 89
imp 27044 89
imp 1819 27045
imp 27046 89
imp 27047 89
imp 372 27048
imp 27049 89
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
all 27054
imp 27055 89
imp 19023 27056
spec 1320 377 3968
spec 27057 5 27058
mp 2053 27059 3968
mp 26534 27029 27060
* 1336 112
s 27062
+ 27063 1
= 27064 2156
imp 27065 89
all 27066
imp 27067 89
+ 2161 27062
= 17 27069
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 27068 27074
imp 27075 89
imp 27076 89
imp 2153 27077
imp 27078 89
imp 27079 89
imp 372 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 20055 27088
spec 1320 240 3968
spec 27089 1 27090
mp 18969 27091 3968
mp 26508 27061 27092
* 14470 1201
* 27094 1919
= 27095 1
* 5 26479
* 27097 127
* 459 27098
* 1201 1
* 27100 112
* 241 27101
+ 27099 27102
* 17 1201
* 27104 240
* 1166 27105
* 19102 127
* 459 27107
+ 27106 27108
= 27109 1
* 241 17
+ 14461 27111
* 1166 112
* 459 112
+ 27113 27114
* 193 112
= 27115 27116
= 1 516
= 1 26850
subst 27119 26848 464 3968 26965
refl 464
law 27121
subst 27118 464 26848 27120 27122
= 27115 1
+ 18535 9036
+ 17 27125
+ 17 27126
* 26849 17
* 26851 112
= 1 27129
= 27129 1
* 26857 17
+ 51 26861
* 27133 112
= 27134 1
* 26856 17
+ 7302 27136
* 26861 112
+ 7305 27138
= 27139 1
+ 17 27136
+ 112 27138
= 27142 113
= 27138 1
* 23241 17
+ 7302 27145
* 23304 112
+ 7305 27147
= 27148 1
+ 17 27145
+ 112 27147
= 27151 113
= 27147 1
+ 19159 6988
+ 19161 21728
= 27155 1
+ 18535 6988
+ 12332 21728
+ 12332 1
= 27158 27159
refl 27157
law 27161
subst 27160 6988 9036 21733 27162
+ 1 21728
= 27155 27164
refl 27154
law 27166
subst 27165 19159 18535 19168 27167
subst 27156 27157 27125 27163 27168
* 23304 1
+ 7517 19312
= 27170 27171
spec 19315 377 19316
spec 27172 17 27173
subst 27153 27154 27125 27169 27174
refl 27150
law 27176
subst 27152 27145 27125 27175 27177
+ 1 27147
= 27148 27179
refl 27146
law 27181
subst 27180 7302 17 7396 27182
subst 27149 27150 27126 27178 27183
* 26861 1
+ 55 27170
= 27185 27186
spec 7433 23241 7434
spec 27187 17 27188
subst 27144 27146 27126 27184 27189
refl 27141
law 27191
subst 27143 27136 27126 27190 27192
+ 1 27138
= 27139 27194
refl 27137
law 27196
subst 27195 7302 17 7396 27197
subst 27140 27141 27127 27193 27198
* 27133 1
+ 55 27185
= 27200 27201
spec 7433 26856 7434
spec 27202 17 27203
subst 27135 27137 27127 27199 27204
= 27129 563
refl 27128
law 27207
subst 27206 26849 26857 26970 27208
subst 27131 27132 27127 27205 27209
subst 27130 27128 27127 27210 27208
+ 17 9036
+ 17 18535
+ 27212 27213
+ 112 12393
+ 112 12332
+ 27215 27216
= 27217 1
+ 9036 27213
+ 17 27219
+ 12393 27216
+ 112 27221
= 27222 113
= 27221 1
+ 9036 18535
+ 17 27225
+ 12393 12332
+ 112 27227
= 27228 113
+ 12393 1
+ 1 12393
= 27230 27231
spec 15 9036 3968
spec 27232 18535 27233
refl 27226
law 27235
subst 27229 27225 27125 27234 27236
+ 12393 113
+ 112 27230
= 27238 27239
* 127 516
+ 27241 8
+ 27241 1
+ 5 27243
= 27242 27244
all 27245
spec 34 9036 3968
spec 27246 17 27247
spec 27240 18535 27248
subst 27224 27226 27126 27237 27249
refl 27220
law 27251
subst 27223 27219 27126 27250 27252
+ 27215 1
= 27254 27239
spec 7279 9036 7280
spec 27255 27213 27256
subst 27218 27220 27127 27253 27257
+ 27212 27111
+ 27215 27114
= 27260 27254
= 27114 1
* 3803 17
* 3845 112
= 27264 1
+ 7302 19159
+ 7305 19161
= 27267 1
+ 17 19159
+ 112 19161
= 27270 113
refl 27269
law 27272
subst 27271 19159 18535 19168 27273
+ 1 19161
= 27267 27275
refl 27266
law 27277
subst 27276 7302 17 7396 27278
subst 27268 27269 27213 27274 27279
* 3845 1
+ 55 7517
= 27281 27282
spec 7433 240 7434
spec 27283 17 27284
subst 27265 27266 27213 27280 27285
= 27114 563
refl 27111
law 27288
subst 27287 241 3803 27015 27289
subst 27262 27263 27213 27286 27290
refl 27259
law 27292
subst 27261 27111 27213 27291 27293
+ 1 27114
= 27115 27295
= 27113 1
* 3845 17
* 3795 112
= 27299 1
+ 7302 6988
+ 7305 21728
= 27302 1
+ 17 6988
+ 112 21728
= 27305 113
refl 27304
law 27307
subst 27306 6988 9036 21733 27308
= 27302 27164
refl 27301
law 27311
subst 27310 7302 17 7396 27312
subst 27303 27304 27212 27309 27313
* 3795 1
+ 55 19312
= 27315 27316
spec 7433 377 7434
spec 27317 17 27318
subst 27300 27301 27212 27314 27319
= 27113 563
refl 14461
law 27322
subst 27321 459 3845 26963 27323
subst 27297 27298 27212 27320 27324
refl 27112
law 27326
subst 27296 14461 27212 27325 27327
subst 27124 27259 27214 27294 27328
subst 27124 27214 27127 27258 27329
subst 27124 27127 27128 27211 27330
subst 27117 26848 464 27123 27331
* 1166 1
+ 27333 27108
= 27334 27115
= 1 27105
+ 377 241
= 27337 464
+ 464 459
= 27339 516
* 70 240
= 27341 112
imp 26549 27342
imp 2029 27343
imp 20630 27344
imp 27340 27345
imp 23652 27346
+ 516 1166
= 27348 954
= 2278 127
imp 26616 27350
imp 3383 27351
imp 20970 27352
imp 27349 27353
imp 23685 27354
all 27355
+ 954 1131
= 27357 1106
imp 26682 6500
imp 1477 27359
imp 1440 27360
imp 27358 27361
imp 23719 27362
all 27363
all 27364
imp 1227 1479
imp 8971 27366
imp 21224 27367
imp 23595 27368
imp 26168 27369
all 27370
all 27371
all 27372
imp 21235 1395
imp 21302 1483
imp 27375 89
imp 27376 89
imp 21278 27377
imp 27378 89
imp 27379 89
imp 21244 27380
imp 27381 89
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
all 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
imp 21242 27394
imp 27395 89
imp 27374 27396
imp 27397 89
imp 20827 1676
imp 20793 27399
imp 20759 27400
imp 27398 27401
all 27402
all 27403
all 27404
all 27405
= 21341 377
imp 27407 89
all 27408
imp 27409 89
imp 27410 1395
= 1397 1441
imp 27412 89
all 27413
imp 27414 89
= 1402 6220
imp 21387 1486
imp 27417 89
imp 27418 89
imp 27416 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
all 27425
imp 27426 89
imp 27427 89
all 27428
imp 27429 89
imp 27430 89
all 27431
imp 27432 89
imp 27415 27433
imp 27434 89
imp 27411 27435
imp 27436 89
= 1326 1412
imp 20897 1677
imp 27438 27439
imp 27437 27440
all 27441
all 27442
all 27443
all 27444
all 27445
spec 1686 464 3968
spec 27446 377 27447
spec 27406 127 27448
spec 27373 241 27449
spec 27365 17 27450
spec 27356 5 27451
spec 27347 26479 27452
mp 23619 27453 3968
= 27339 1
subst 27119 26848 26856 26967 26965
= 27339 6998
refl 27337
law 27458
subst 27457 241 3803 27015 27459
subst 27455 26975 26856 26990 27460
subst 27455 26856 26848 27456 27461
subst 27455 26848 464 3968 27462
mp 27338 27454 27463
mp 2029 27464 3968
mp 2053 27465 3968
mp 26508 27466 27092
refl 27098
law 27468
subst 27336 27098 17 27467 27469
* 459 1
+ 27113 27471
= 27472 27115
= 1 27107
= 26848 464
imp 25223 6497
imp 20217 6504
imp 27477 89
imp 27478 89
imp 21224 27479
imp 27480 89
imp 27481 89
imp 25230 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
all 27488
imp 27489 89
imp 27490 89
all 27491
imp 27492 89
imp 27493 89
all 27494
imp 27495 89
imp 25228 27496
imp 27497 89
imp 27476 27498
imp 27499 89
= 19752 1131
imp 27501 89
all 27502
imp 27503 89
imp 27504 1395
= 19635 954
imp 27506 89
all 27507
imp 27508 89
= 19640 1449
imp 19714 1483
imp 27511 89
imp 27512 89
imp 20793 27513
imp 27514 89
imp 27515 89
imp 27510 27516
imp 27517 89
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
all 27525
imp 27526 89
imp 27527 89
all 27528
imp 27529 89
imp 27509 27530
imp 27531 89
imp 27505 27532
imp 27533 89
= 26850 516
* 26550 127
= 27536 112
imp 20055 27537
imp 19598 27538
imp 20630 27539
imp 27535 27540
imp 27534 27541
= 19894 1336
imp 27543 89
all 27544
imp 27545 89
imp 27546 19633
= 19752 1106
imp 27548 89
all 27549
imp 27550 89
= 19757 1412
imp 19819 19720
imp 27553 89
imp 27554 89
imp 20897 27555
imp 27556 89
imp 27557 89
imp 27552 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
all 27570
imp 27571 89
imp 27551 27572
imp 27573 89
imp 27547 27574
imp 27575 89
+ 1131 464
= 27577 954
imp 19023 23330
imp 3518 27579
imp 20970 27580
imp 27578 27581
imp 27576 27582
all 27583
= 20070 1744
imp 27585 89
all 27586
imp 27587 89
imp 27588 19750
= 19894 1328
imp 27590 89
all 27591
imp 27592 89
= 19899 1441
imp 19961 19825
imp 27595 89
imp 27596 89
imp 21023 27597
imp 27598 89
imp 27599 89
imp 27594 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
imp 27593 27614
imp 27615 89
imp 27589 27616
imp 27617 89
+ 1336 516
= 27619 1106
imp 20710 2279
imp 18367 27621
imp 1440 27622
imp 27620 27623
imp 27618 27624
all 27625
all 27626
= 20232 1709
imp 27628 89
all 27629
imp 27630 89
imp 27631 19892
= 20070 1449
imp 27633 89
all 27634
imp 27635 89
= 20075 1404
imp 20137 19967
imp 27638 89
imp 27639 89
imp 21150 27640
imp 27641 89
imp 27642 89
imp 27637 27643
imp 27644 89
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27636 27657
imp 27658 89
imp 27632 27659
imp 27660 89
imp 20217 23720
imp 21224 27662
imp 25230 27663
imp 27661 27664
all 27665
all 27666
all 27667
= 20344 1450
imp 27669 89
all 27670
imp 27671 89
imp 27672 1395
= 20232 1412
imp 27674 89
all 27675
imp 27676 89
= 20237 5922
imp 21278 26767
imp 27679 89
imp 27680 89
imp 27678 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
all 27690
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
imp 27677 27695
imp 27696 89
imp 27673 27697
imp 27698 89
imp 19714 1676
imp 20793 27700
imp 27510 27701
imp 27699 27702
all 27703
all 27704
all 27705
all 27706
spec 27446 459 27447
spec 27707 112 27708
spec 27668 240 27709
spec 27627 17 27710
spec 27584 1201 27711
spec 27542 1 27712
mp 27500 27713 3968
mp 27475 27714 3968
mp 2029 27715 3968
mp 26534 27716 27060
mp 18969 27717 3968
refl 27101
law 27719
subst 27474 27101 17 27718 27720
subst 27473 17 27101 27721 27327
subst 27335 17 27098 27470 27722
subst 27110 27112 14470 27332 27723
* 5 1004
* 1 27725
* 240 377
* 112 27727
* 5 27728
* 1 27729
* 5 12332
* 1 27731
* 1 10383
* 127 240
* 5 27734
* 1 27735
* 127 27727
* 5 27737
* 1 27738
* 5 7155
* 1 27740
+ 27739 27741
+ 27736 27742
+ 27733 27743
+ 27732 27744
+ 27730 27745
+ 27726 27746
+ 23781 27747
= 1 27109
+ 27730 27732
+ 27726 27750
+ 23781 27751
+ 27744 27752
* 17 27727
* 5 27754
* 377 464
* 240 27756
* 17 27757
* 5 27758
+ 27759 19110
+ 27755 27760
+ 19107 27761
* 5 7096
* 17 7155
* 5 27764
* 127 27756
* 17 27766
* 5 27767
* 127 464
* 17 27769
* 5 27770
+ 27768 27771
+ 27765 27772
+ 27763 27773
+ 27762 27774
= 27775 1
+ 27732 27743
+ 27730 27777
+ 27726 27778
+ 23781 27779
+ 27733 27780
+ 27771 27761
+ 27768 27782
+ 27765 27783
+ 27763 27784
+ 19107 27785
= 27786 1
+ 27733 27779
+ 23781 27788
+ 19107 27784
+ 27763 27790
+ 27763 1
= 27791 27792
= 27790 1
+ 27733 27778
+ 27726 27795
+ 19107 27783
+ 27765 27797
+ 27765 1
= 27798 27799
= 27797 1
+ 27733 27777
+ 27730 27802
+ 19107 27782
+ 27768 27804
+ 27768 1
= 27805 27806
+ 27771 1
+ 19107 27808
+ 19107 1
+ 27771 27810
= 27809 27811
+ 19130 8
+ 5 19132
= 27813 27814
all 27815
spec 34 27733 3968
spec 27816 27732 27817
spec 27812 27743 27818
refl 27803
law 27820
subst 27807 27802 27745 27819 27821
+ 19107 27806
+ 27768 27810
= 27823 27824
spec 27816 27730 27817
spec 27825 27777 27826
subst 27801 27803 27746 27822 27827
refl 27796
law 27829
subst 27800 27795 27746 27828 27830
+ 19107 27799
+ 27765 27810
= 27832 27833
spec 27816 27726 27817
spec 27834 27778 27835
subst 27794 27796 27747 27831 27836
refl 27789
law 27838
subst 27793 27788 27747 27837 27839
+ 19107 27792
+ 27763 27810
= 27841 27842
spec 27816 23781 27817
spec 27843 27779 27844
subst 27787 27789 27748 27840 27845
+ 27743 27752
+ 27733 27847
+ 27761 27774
+ 19107 27849
= 27850 27810
= 27849 1
+ 27732 27742
+ 27730 27853
+ 27726 27854
+ 23781 27855
+ 27736 27856
+ 27771 27760
+ 27768 27858
+ 27765 27859
+ 27763 27860
+ 27755 27861
= 27862 1
+ 27736 27855
+ 23781 27864
+ 27755 27860
+ 27763 27866
= 27867 27792
= 27866 1
+ 27736 27854
+ 27726 27870
+ 27755 27859
+ 27765 27872
= 27873 27799
= 27872 1
+ 27736 27853
+ 27730 27876
+ 27755 27858
+ 27768 27878
= 27879 27806
+ 27755 27808
+ 27755 1
+ 27771 27882
= 27881 27883
* 112 27756
* 17 27885
+ 27886 8
+ 27886 1
+ 5 27888
= 27887 27889
all 27890
spec 34 27736 3968
spec 27891 27732 27892
spec 27884 27742 27893
refl 27877
law 27895
subst 27880 27876 27777 27894 27896
+ 27755 27806
+ 27768 27882
= 27898 27899
spec 27891 27730 27892
spec 27900 27853 27901
subst 27875 27877 27778 27897 27902
refl 27871
law 27904
subst 27874 27870 27778 27903 27905
+ 27755 27799
+ 27765 27882
= 27907 27908
spec 27891 27726 27892
spec 27909 27854 27910
subst 27869 27871 27779 27906 27911
refl 27865
law 27913
subst 27868 27864 27779 27912 27914
+ 27755 27792
+ 27763 27882
= 27916 27917
spec 27891 23781 27892
spec 27918 27855 27919
subst 27863 27865 27780 27915 27920
+ 27742 27752
+ 27736 27922
+ 27760 27774
+ 27755 27924
= 27925 27882
= 27924 1
+ 27732 27741
+ 27730 27928
+ 27726 27929
+ 23781 27930
+ 27739 27931
+ 27771 19110
+ 27768 27933
+ 27765 27934
+ 27763 27935
+ 27759 27936
= 27937 1
+ 27739 27930
+ 23781 27939
+ 27759 27935
+ 27763 27941
= 27942 27792
= 27941 1
+ 27739 27929
+ 27726 27945
+ 27759 27934
+ 27765 27947
= 27948 27799
= 27947 1
+ 27739 27928
+ 27730 27951
+ 27759 27933
+ 27768 27953
= 27954 27806
+ 27759 27808
+ 27759 1
+ 27771 27957
= 27956 27958
* 464 516
* 377 27960
* 112 27961
* 17 27962
+ 27963 8
+ 27963 1
+ 5 27965
= 27964 27966
all 27967
spec 34 27739 3968
spec 27968 27732 27969
spec 27959 27741 27970
refl 27952
law 27972
subst 27955 27951 27853 27971 27973
+ 27759 27806
+ 27768 27957
= 27975 27976
spec 27968 27730 27969
spec 27977 27928 27978
subst 27950 27952 27854 27974 27979
refl 27946
law 27981
subst 27949 27945 27854 27980 27982
+ 27759 27799
+ 27765 27957
= 27984 27985
spec 27968 27726 27969
spec 27986 27929 27987
subst 27944 27946 27855 27983 27988
refl 27940
law 27990
subst 27943 27939 27855 27989 27991
+ 27759 27792
+ 27763 27957
= 27993 27994
spec 27968 23781 27969
spec 27995 27930 27996
subst 27938 27940 27856 27992 27997
+ 27741 27752
+ 27739 27999
+ 19110 27774
+ 27759 28001
= 28002 27957
= 28001 1
+ 27741 27751
+ 23781 28005
+ 19110 27773
+ 27763 28007
= 28008 27792
= 28007 1
+ 27741 27750
+ 27726 28011
+ 19110 27772
+ 27765 28013
= 28014 27799
= 28013 1
+ 27741 27732
+ 27730 28017
+ 19110 27771
+ 27768 28019
= 28020 27806
+ 19110 1
+ 1 19110
= 28022 28023
spec 15 27741 3968
spec 28024 27732 28025
refl 28018
law 28027
subst 28021 28017 27928 28026 28028
+ 19110 27806
+ 27768 28022
= 28030 28031
* 112 19117
* 17 28033
+ 28034 8
+ 28034 1
+ 5 28036
= 28035 28037
all 28038
spec 34 27741 3968
spec 28039 27730 28040
spec 28032 27732 28041
subst 28016 28018 27929 28029 28042
refl 28012
law 28044
subst 28015 28011 27929 28043 28045
+ 19110 27799
+ 27765 28022
= 28047 28048
spec 28039 27726 28040
spec 28049 27750 28050
subst 28010 28012 27930 28046 28051
refl 28006
law 28053
subst 28009 28005 27930 28052 28054
+ 19110 27792
+ 27763 28022
= 28056 28057
spec 28039 23781 28040
spec 28058 27751 28059
subst 28004 28006 27931 28055 28060
refl 28000
law 28062
subst 28003 27999 27931 28061 28063
+ 27760 1
+ 27759 28022
= 28065 28066
+ 27963 5
+ 28068 1
= 28069 27964
all 28070
spec 23 27739 3968
spec 28071 27741 28072
spec 28067 27752 28073
subst 27927 28000 27932 28064 28074
subst 27927 27932 27856 27998 28075
refl 27923
law 28077
subst 27926 27922 27856 28076 28078
+ 27761 1
+ 27755 28065
= 28080 28081
+ 27886 5
+ 28083 1
= 28084 27887
all 28085
spec 23 27736 3968
spec 28086 27742 28087
spec 28082 27752 28088
subst 27852 27923 27857 28079 28089
subst 27852 27857 27780 27921 28090
refl 27848
law 28092
subst 27851 27847 27780 28091 28093
+ 27762 1
+ 19107 28080
= 28095 28096
+ 19130 5
+ 28098 1
= 28099 27813
all 28100
spec 23 27733 3968
spec 28101 27743 28102
spec 28097 27752 28103
subst 27776 27848 27781 28094 28104
subst 27776 27781 27748 27846 28105
+ 27744 27102
+ 27762 27108
= 28108 28095
= 27108 1
+ 23781 27732
* 3803 28111
+ 27763 27771
* 3845 28113
= 28114 1
+ 27726 27730
+ 28111 28116
+ 27765 27768
+ 28113 28118
= 28119 1
+ 27732 28116
+ 23781 28121
+ 27771 28118
+ 27763 28123
= 28124 27792
= 28123 1
+ 27732 27730
+ 27726 28127
+ 27771 27768
+ 27765 28129
= 28130 27799
+ 1 27771
= 27808 28132
spec 15 27732 3968
spec 28133 27730 28134
refl 28128
law 28136
subst 28131 28127 27750 28135 28137
+ 27771 27799
+ 27765 27808
= 28139 28140
* 240 516
* 112 28142
* 17 28143
+ 28144 8
+ 28144 1
+ 5 28146
= 28145 28147
all 28148
spec 34 27732 3968
spec 28149 27726 28150
spec 28141 27730 28151
subst 28126 28128 27751 28138 28152
refl 28122
law 28154
subst 28125 28121 27751 28153 28155
+ 28113 1
+ 27763 27808
= 28157 28158
* 17 1004
+ 28160 5
+ 28161 1
+ 28160 8
= 28162 28163
all 28164
spec 23 23781 3968
spec 28165 27732 28166
spec 28159 28116 28167
subst 28120 28122 27752 28156 28168
* 51 28111
* 240 28111
+ 28170 28171
* 51 28113
* 377 28113
+ 28173 28174
= 28175 1
+ 28111 28171
+ 28113 28174
= 28178 28157
= 28174 1
* 240 23781
* 240 27732
+ 28181 28182
* 377 27763
* 377 27771
+ 28184 28185
= 28186 1
+ 27726 28182
+ 27765 28185
= 28189 27799
= 28185 1
* 240 27731
* 1 28192
* 377 27770
* 5 28194
= 28195 59
= 28194 1
* 240 12332
* 5 28198
* 377 27769
* 17 28200
= 28201 70
= 28200 1
* 1004 377
* 127 7517
= 8395 28205
* 9106 1
* 240 59
= 28207 28208
all 28209
spec 86 112 3968
spec 28210 240 28211
spec 28206 377 28212
* 3543 377
* 11972 464
= 28215 21584
spec 19166 112 19167
refl 28214
law 28218
subst 28216 3543 1004 28217 28219
= 1 28215
* 11972 1
* 377 9104
= 28222 28223
spec 19180 112 19181
spec 28224 377 28225
subst 28221 28214 28198 28226 28219
subst 28203 28214 28204 28220 28227
subst 28203 28204 27728 28213 28228
refl 28199
law 28230
subst 28202 28198 27728 28229 28231
* 1035 12332
spec 19193 12332 19199
* 9106 12332
* 6988 27769
* 1 27769
= 28236 28237
refl 28235
law 28239
subst 28238 9106 1035 19205 28240
= 1 28236
spec 19212 12332 19213
subst 28242 28235 28192 28243 28240
subst 28197 28235 28233 28241 28244
subst 28197 28233 28199 28234 28245
subst 28197 28199 27729 28232 28246
refl 28193
law 28248
subst 28196 28192 27729 28247 28249
* 7499 27731
* 378 1
* 5 7517
= 28252 28253
spec 85 240 23788
spec 28254 27731 28255
* 7498 27731
* 21760 27770
* 1 27770
= 28258 28259
spec 19166 1 19167
refl 28257
law 28262
subst 28260 7498 7499 28261 28263
= 1 28258
* 21760 1
* 377 59
= 28266 28267
spec 19180 1 19181
spec 28268 27731 28269
subst 28265 28257 28182 28270 28263
subst 28191 28257 28251 28264 28271
subst 28191 28251 28193 28256 28272
subst 28191 28193 27730 28250 28273
refl 28188
law 28275
subst 28190 28182 27730 28274 28276
+ 1 28185
= 28186 28278
= 28184 1
* 240 9460
* 1 28281
* 377 7096
* 5 28283
= 28284 59
= 28283 1
* 5 3543
* 17 11972
= 28288 70
refl 28287
law 28290
subst 28289 3543 1004 28217 28291
* 1035 112
spec 19193 112 19199
* 9106 112
* 6988 127
= 28296 9013
refl 28295
law 28298
subst 28297 9106 1035 19205 28299
= 1 28296
spec 19212 112 19213
subst 28301 28295 28281 28302 28299
subst 28286 28295 28293 28300 28303
subst 28286 28293 28287 28294 28304
subst 28286 28287 27725 28292 28305
refl 28282
law 28307
subst 28285 28281 27725 28306 28308
* 7499 9460
spec 28254 9460 28255
* 7498 9460
* 21760 7096
* 1 7096
= 28313 28314
refl 28312
law 28316
subst 28315 7498 7499 28261 28317
= 1 28313
spec 28268 9460 28269
subst 28319 28312 28181 28320 28317
subst 28280 28312 28310 28318 28321
subst 28280 28310 28282 28311 28322
subst 28280 28282 27726 28309 28323
refl 28183
law 28325
subst 28279 28181 27726 28324 28326
subst 28187 28188 28116 28277 28327
* 377 27792
+ 28184 7517
= 28329 28330
spec 19351 23781 19352
spec 28331 27732 28332
subst 28180 28183 28116 28328 28333
refl 28177
law 28335
subst 28179 28171 28116 28334 28336
+ 1 28174
= 28175 28338
= 28173 1
* 51 23781
* 51 27732
+ 28341 28342
* 51 27763
* 51 27771
+ 28344 28345
= 28346 1
+ 23781 28342
+ 27763 28345
= 28349 27792
spec 56 27732 3968
refl 28348
law 28352
subst 28350 28342 27732 28351 28353
+ 1 28345
= 28346 28355
spec 56 23781 3968
refl 28343
law 28358
subst 28356 28341 23781 28357 28359
subst 28347 28348 28111 28354 28360
* 51 27792
+ 28344 55
= 28362 28363
spec 7364 23781 7365
spec 28364 27732 28365
subst 28340 28343 28111 28361 28366
refl 28172
law 28368
subst 28339 28170 28111 28367 28369
subst 28176 28177 28117 28337 28370
spec 27283 28111 27284
subst 28115 28172 28117 28371 28372
subst 28115 28117 27752 28169 28373
* 3803 27101
* 3845 27107
= 28376 27281
= 27107 1
* 1 378
+ 64 28379
* 28380 112
* 19392 127
= 28382 1
* 28379 112
+ 23237 28384
* 19136 127
+ 23557 28386
= 28387 1
+ 23781 28384
+ 27763 28386
= 28390 27792
= 28386 1
* 378 112
* 1 28393
* 19135 127
* 5 28395
= 28396 59
= 28395 1
* 5 19161
* 464 127
* 17 28400
= 28401 70
spec 21731 112 21732
refl 28399
law 28404
subst 28402 19161 12332 28403 28405
spec 21757 112 21758
subst 28398 28399 27731 28406 28407
refl 28394
law 28409
subst 28397 28393 27731 28408 28410
* 19136 1
* 5 21755
= 28412 28413
spec 85 378 23788
spec 28414 112 28415
subst 28392 28394 27732 28411 28416
refl 28389
law 28418
subst 28391 28384 27732 28417 28419
+ 1 28386
= 28387 28421
refl 28385
law 28423
subst 28422 23237 23781 23790 28424
subst 28388 28389 28111 28420 28425
* 19392 1
+ 23785 28412
= 28427 28428
+ 19119 5
* 28430 1
+ 19442 59
= 28431 28432
all 28433
spec 80 64 3968
spec 28434 28379 28435
spec 28429 112 28436
subst 28383 28385 28111 28426 28437
= 27107 9013
= 19102 1
+ 5 378
* 28441 1
= 19468 1
+ 59 28252
= 19473 1
+ 64 28252
+ 10092 1
= 19477 28447
= 19472 1
* 5 19165
= 19482 1
* 64 377
spec 23787 377 23789
= 19487 21584
refl 2278
law 28455
subst 28454 59 64 23794 28456
= 1 19487
spec 19197 1 19198
spec 84 377 28459
subst 28458 2278 28450 28460 28456
subst 28451 2278 28452 28457 28461
subst 28451 28452 28379 28453 28462
= 19502 70
spec 21731 1 21732
refl 28253
law 28466
subst 28464 7517 19165 28465 28467
spec 21757 1 21758
subst 28449 28253 28450 28468 28469
subst 28449 28450 28379 28463 28470
refl 28446
law 28472
subst 28448 28252 28379 28471 28473
+ 1 19472
= 19473 28475
refl 28444
law 28477
subst 28476 59 64 23794 28478
subst 28445 28446 28380 28474 28479
* 19467 1
+ 70 21755
= 28481 28482
* 135 1
+ 621 59
= 28484 28485
all 28486
spec 80 5 3968
spec 28487 378 28488
spec 28483 1 28489
subst 28443 28444 28380 28480 28490
= 19102 64
= 14470 1
* 3845 5
= 19533 1
+ 358 21760
= 19536 1
+ 5 21760
= 19539 25
refl 28498
law 28500
subst 28499 21760 378 21765 28501
+ 1 7003
= 19536 28503
refl 28496
law 28505
subst 28504 358 5 14405 28506
subst 28497 28498 28441 28502 28507
spec 27317 5 27318
subst 28495 28496 28441 28508 28509
= 14470 12330
refl 1201
law 28512
subst 28511 459 3845 26963 28513
subst 28493 28494 28441 28510 28514
refl 27100
law 28516
subst 28492 1201 28441 28515 28517
subst 28440 28442 28380 28491 28518
subst 28439 27100 28380 28519 27720
subst 28378 28381 28111 28438 28520
refl 28375
law 28522
subst 28377 27101 28111 28521 28523
* 1 27107
= 27108 28525
refl 27102
law 28527
subst 28526 241 3803 27015 28528
subst 28110 28375 28112 28524 28529
subst 28110 28112 27752 28374 28530
refl 28107
law 28532
subst 28109 27102 27752 28531 28533
+ 1 27108
= 27109 28535
= 27106 1
+ 27733 27736
* 3845 28538
+ 19107 27755
* 3795 28540
= 28541 1
+ 28538 27742
+ 28540 1
+ 19107 27882
= 28544 28545
spec 28101 27736 28102
spec 28546 27742 28547
* 51 28538
* 377 28538
+ 28549 28550
* 51 28540
* 464 28540
+ 28552 28553
= 28554 1
+ 28538 28550
+ 28540 28553
= 28557 28544
= 28553 1
+ 27741 27739
spec 28024 27739 28025
* 377 27733
* 377 27736
+ 28562 28563
* 464 19107
* 464 27755
+ 28565 28566
= 28567 1
+ 27741 28563
+ 19110 28566
= 28570 28022
= 28566 1
* 377 27735
* 1 28573
* 464 27754
* 5 28575
= 28576 59
= 28575 1
* 377 27734
* 5 28579
* 464 27727
* 17 28581
= 28582 70
= 28581 1
* 377 240
* 127 28585
* 464 377
* 240 28587
= 28588 7498
spec 21731 240 21732
refl 28586
law 28591
subst 28589 28585 27727 28590 28592
* 7155 240
* 19108 1
* 240 19312
= 28595 28596
all 28268
spec 86 127 3968
spec 28598 377 28599
spec 28597 240 28600
* 11972 240
* 12075 377
= 28603 19165
spec 21731 127 21732
refl 28602
law 28606
subst 28604 11972 7155 28605 28607
= 1 28603
* 12075 1
* 464 7498
= 28610 28611
spec 21744 127 21745
spec 28612 240 28613
subst 28609 28602 28579 28614 28607
subst 28584 28602 28594 28608 28615
subst 28584 28594 28586 28601 28616
subst 28584 28586 27737 28593 28617
refl 28580
law 28619
subst 28583 28579 27737 28618 28620
* 378 27734
spec 21757 27734 21758
* 21760 27734
* 7003 27727
* 1 27727
= 28625 28626
refl 28624
law 28628
subst 28627 21760 378 21765 28629
= 1 28625
spec 21772 27734 21773
subst 28631 28624 28573 28632 28629
subst 28578 28624 28622 28630 28633
subst 28578 28622 28580 28623 28634
subst 28578 28580 27738 28621 28635
refl 28574
law 28637
subst 28577 28573 27738 28636 28638
* 19165 27735
* 465 1
* 5 19312
= 28641 28642
spec 85 377 23788
spec 28643 27735 28644
* 7517 27735
* 19176 27754
* 1 27754
= 28647 28648
refl 28646
law 28650
subst 28649 7517 19165 28465 28651
= 1 28647
spec 21744 1 21745
spec 19179 27735 28654
subst 28653 28646 28563 28655 28651
subst 28572 28646 28640 28652 28656
subst 28572 28640 28574 28645 28657
subst 28572 28574 27739 28639 28658
refl 28569
law 28660
subst 28571 28563 27739 28659 28661
+ 1 28566
= 28567 28663
= 28565 1
* 377 10383
* 1 28666
* 464 18535
* 5 28668
= 28669 59
= 28668 1
* 5 11972
= 19414 70
refl 28672
law 28674
subst 28673 11972 7155 28605 28675
* 378 127
spec 21757 127 21758
* 21760 127
* 7003 240
= 28680 7499
refl 28679
law 28682
subst 28681 21760 378 21765 28683
= 1 28680
spec 21772 127 21773
subst 28685 28679 28666 28686 28683
subst 28671 28679 28677 28684 28687
subst 28671 28677 28672 28678 28688
subst 28671 28672 27740 28676 28689
refl 28667
law 28691
subst 28670 28666 27740 28690 28692
* 19165 10383
spec 28643 10383 28644
* 7517 10383
* 19176 18535
* 1 18535
= 28697 28698
refl 28696
law 28700
subst 28699 7517 19165 28465 28701
= 1 28697
spec 19179 10383 28654
subst 28703 28696 28562 28704 28701
subst 28665 28696 28694 28702 28705
subst 28665 28694 28667 28695 28706
subst 28665 28667 27741 28693 28707
refl 28564
law 28709
subst 28664 28562 27741 28708 28710
subst 28568 28569 28560 28662 28711
* 464 27810
+ 28565 19312
= 28713 28714
* 516 8
+ 21616 19229
= 28716 28717
all 28718
spec 74 377 3968
spec 28719 27733 28720
spec 28715 27736 28721
subst 28559 28564 28560 28712 28722
subst 28559 28560 27742 28561 28723
refl 28556
law 28725
subst 28558 28550 27742 28724 28726
+ 1 28553
= 28554 28728
= 28552 1
* 51 27733
* 51 27736
+ 28731 28732
* 51 19107
* 51 27755
+ 28734 28735
= 28736 1
+ 27733 28732
+ 19107 28735
= 28739 27810
spec 56 27736 3968
refl 28738
law 28742
subst 28740 28732 27736 28741 28743
+ 1 28735
= 28736 28745
spec 56 27733 3968
refl 28733
law 28748
subst 28746 28731 27733 28747 28749
subst 28737 28738 28538 28744 28750
* 51 27810
+ 28734 55
= 28752 28753
spec 7364 27733 7365
spec 28754 27736 28755
subst 28730 28733 28538 28751 28756
refl 28551
law 28758
subst 28729 28549 28538 28757 28759
subst 28555 28556 28543 28727 28760
spec 27317 28538 27318
subst 28542 28551 28543 28761 28762
subst 28542 28543 27744 28548 28763
* 3845 27098
* 3795 27105
= 28766 27315
= 27105 1
* 1 1035
+ 64 28769
* 28770 127
+ 10092 21535
* 28772 240
= 28773 1
* 64 127
* 28769 127
+ 28775 28776
* 21535 240
+ 19397 28778
= 28779 1
+ 27733 28776
+ 19107 28778
= 28782 27810
= 28778 1
* 1035 127
* 1 28785
* 9036 240
* 5 28787
= 28788 59
= 28787 1
* 240 127
* 5 28791
* 17 28585
= 28793 70
spec 19166 127 19167
refl 28792
law 28796
subst 28794 28791 27734 28795 28797
spec 19193 127 19199
subst 28790 28792 27735 28798 28799
refl 28786
law 28801
subst 28789 28785 27735 28800 28802
* 21535 1
* 5 19191
= 28804 28805
spec 85 1035 23788
spec 28806 127 28807
subst 28784 28786 27736 28803 28808
refl 28781
law 28810
subst 28783 28776 27736 28809 28811
+ 1 28778
= 28779 28813
spec 23787 127 23789
refl 28777
law 28816
subst 28814 28775 27733 28815 28817
subst 28780 28781 28538 28812 28818
* 28772 1
+ 23785 28804
= 28820 28821
spec 28434 28769 28435
spec 28822 127 28823
subst 28774 28777 28538 28819 28824
= 27105 7499
= 27104 1
+ 1 7499
* 5 28828
* 17 28441
= 28830 1
* 5 7499
+ 59 28832
* 17 378
+ 69 28834
= 28835 1
+ 64 28832
+ 10092 28834
= 28838 28447
= 28834 1
* 64 240
spec 23787 240 23789
= 19093 19165
refl 1772
law 28844
subst 28843 59 64 23794 28845
= 1 19093
spec 84 240 28459
subst 28847 1772 28832 28848 28845
subst 28840 1772 28841 28846 28849
subst 28840 28841 28769 28842 28850
refl 28837
law 28852
subst 28839 28832 28769 28851 28853
+ 1 28834
= 28835 28855
refl 28833
law 28857
subst 28856 59 64 23794 28858
subst 28836 28837 28770 28854 28859
* 112 8
+ 148 621
= 28861 28862
all 28863
spec 74 5 3968
spec 28864 1 28865
spec 72 7499 28866
subst 28831 28833 28770 28860 28867
= 27104 70
= 1201 1
= 28494 1
= 28496 1
+ 1 7498
= 28498 8
refl 28873
law 28875
subst 28874 7498 7499 28261 28876
+ 1 21760
= 28496 28878
refl 9123
law 28880
subst 28879 55 1 9077 28881
subst 28872 28873 28828 28877 28882
spec 27283 1 27284
subst 28871 9123 28828 28883 28884
= 1201 64
refl 26479
law 28887
subst 28886 241 3803 27015 28888
subst 28870 9122 28828 28885 28889
refl 27097
law 28891
subst 28869 26479 28828 28890 28892
subst 28827 28829 28770 28868 28893
subst 28826 27097 28770 28894 27469
subst 28768 28771 28538 28825 28895
refl 28765
law 28897
subst 28767 27098 28538 28896 28898
* 1 27105
= 27106 28900
refl 27099
law 28902
subst 28901 459 3845 26963 28903
subst 28537 28765 28539 28899 28904
subst 28537 28539 27744 28764 28905
refl 27103
law 28907
subst 28536 27099 27744 28906 28908
subst 27110 28107 27753 28534 28909
subst 27110 27753 27748 28106 28910
subst 27749 27103 27748 28911 28908
* 5 27727
* 1 28913
+ 28914 28379
+ 28769 28915
+ 64 28916
+ 112 127
* 28917 28918
* 17 27756
* 5 28920
+ 28921 19136
+ 21535 28922
+ 10092 28923
* 28924 23239
= 28925 1
+ 23781 27733
+ 28927 27779
+ 27763 19107
+ 28929 27784
= 28930 1
+ 28929 1
= 28932 27842
spec 28165 27733 28166
spec 28933 27779 28934
subst 28931 27789 27748 27840 28935
* 64 28918
* 28916 28918
+ 28937 28938
* 10092 23239
* 28923 23239
+ 28940 28941
= 28942 1
+ 28927 28938
+ 28929 28941
= 28945 28932
= 28941 1
+ 27726 27736
+ 28948 27854
+ 27765 27755
+ 28950 27859
= 28951 1
+ 28950 1
= 28953 27908
* 112 19108
* 17 28955
+ 28956 5
+ 28957 1
+ 28956 8
= 28958 28959
all 28960
spec 23 27726 3968
spec 28961 27736 28962
spec 28954 27854 28963
subst 28952 27871 27779 27906 28964
* 28769 28918
* 28915 28918
+ 28966 28967
* 21535 23239
* 28922 23239
+ 28969 28970
= 28971 1
+ 28948 28967
+ 28950 28970
= 28974 28953
= 28970 1
+ 27730 27739
+ 28977 27928
+ 27768 27759
+ 28979 27933
= 28980 1
+ 28979 1
= 28982 27976
* 240 27960
* 112 28984
* 17 28985
+ 28986 5
+ 28987 1
+ 28986 8
= 28988 28989
all 28990
spec 23 27730 3968
spec 28991 27739 28992
spec 28983 27928 28993
subst 28981 27952 27854 27974 28994
* 28914 28918
* 28379 28918
+ 28996 28997
* 28921 23239
* 19136 23239
+ 28999 29000
= 29001 1
+ 28977 28997
+ 28979 29000
= 29004 28982
= 29000 1
* 28379 127
+ 28384 29007
+ 28386 19398
= 29009 1
+ 27732 29007
+ 27771 19398
= 29012 27808
= 19398 1
* 1 28677
= 19409 59
= 19408 1
subst 29017 28672 27740 28676 28678
refl 29015
law 29019
subst 29016 28677 27740 29018 29020
spec 28414 127 28415
subst 29014 29015 27741 29021 29022
refl 29011
law 29024
subst 29013 29007 27741 29023 29025
+ 1 19398
= 29009 29027
refl 29008
law 29029
subst 29028 28384 27732 28417 29030
subst 29010 29011 27928 29026 29031
* 19136 128
+ 28386 28412
= 29033 29034
* 19139 8
* 19139 5
+ 29037 19431
= 29036 29038
all 29039
spec 74 28379 3968
spec 29040 112 29041
spec 29035 127 29042
subst 29006 29008 27928 29032 29043
refl 29003
law 29045
subst 29005 28997 27928 29044 29046
+ 1 29000
= 29001 29048
= 28999 1
* 28914 112
* 28914 127
+ 29051 29052
* 28921 127
* 28921 240
+ 29054 29055
= 29056 1
+ 27730 29052
+ 27768 29055
= 29059 27806
= 29055 1
* 28913 127
* 1 29062
* 28920 240
* 5 29064
= 29065 59
= 29064 1
* 27727 127
* 5 29068
* 27756 240
* 17 29070
= 29071 70
= 29070 1
* 240 7155
* 377 19108
= 29075 1
* 27734 377
* 27727 1
* 240 7517
= 29078 29079
spec 28598 240 28599
spec 29080 377 29081
* 28791 377
* 28585 464
= 29084 21584
refl 29083
law 29086
subst 29085 28791 27734 28795 29087
= 1 29084
* 28585 1
* 377 7498
= 29090 29091
spec 19180 127 19181
spec 29092 377 29093
subst 29089 29083 29074 29094 29087
subst 29076 29083 29077 29088 29095
subst 29076 29077 27737 29082 29096
* 240 11972
* 377 12075
= 29099 7517
refl 29098
law 29101
subst 29100 11972 7155 28605 29102
* 27756 1
* 377 19312
= 29104 29105
spec 19180 377 19181
spec 29106 127 29107
subst 29073 29098 29074 29103 29108
subst 29073 29074 27737 29097 29109
refl 29069
law 29111
subst 29072 29068 27737 29110 29112
* 28920 1
* 17 29104
= 29114 29115
spec 19197 27727 19198
spec 29116 127 29117
subst 29067 29069 27738 29113 29118
refl 29063
law 29120
subst 29066 29062 27738 29119 29121
* 28921 1
* 5 29114
= 29123 29124
spec 85 28913 23788
spec 29125 127 29126
subst 29061 29063 27739 29122 29127
refl 29058
law 29129
subst 29060 29052 27739 29128 29130
+ 1 29055
= 29056 29132
= 29054 1
* 28913 112
* 1 29135
* 28920 127
* 5 29137
= 29138 59
= 29137 1
* 27727 112
* 5 29141
* 27756 127
* 17 29143
= 29144 70
= 29143 1
* 240 19161
* 377 28400
= 29148 7517
refl 29147
law 29150
subst 29149 19161 12332 28403 29151
spec 29106 112 29107
subst 29146 29147 28198 29152 29153
subst 29146 28198 27728 28229 29154
refl 29142
law 29156
subst 29145 29141 27728 29155 29157
spec 29116 112 29117
subst 29140 29142 27729 29158 29159
refl 29136
law 29161
subst 29139 29135 27729 29160 29162
spec 29125 112 29126
subst 29134 29136 27730 29163 29164
refl 29053
law 29166
subst 29133 29051 27730 29165 29167
subst 29057 29058 28977 29131 29168
* 28921 128
+ 29054 29123
= 29170 29171
* 112 27960
* 17 29173
* 29174 8
* 29174 5
* 29174 1
+ 29176 29177
= 29175 29178
all 29179
spec 74 28914 3968
spec 29180 112 29181
spec 29172 127 29182
subst 29050 29053 28977 29169 29183
refl 28998
law 29185
subst 29049 28996 28977 29184 29186
subst 29002 29003 28978 29047 29187
* 28922 1
+ 29123 28412
= 29189 29190
+ 29174 5
* 29192 1
+ 29177 59
= 29193 29194
all 29195
spec 80 28914 3968
spec 29196 28379 29197
spec 29191 28918 29198
subst 28976 28998 28978 29188 29199
subst 28976 28978 27854 28995 29200
refl 28973
law 29202
subst 28975 28967 27854 29201 29203
+ 1 28970
= 28971 29205
= 28969 1
* 28769 112
+ 29208 28776
* 21535 127
+ 29210 28778
= 29211 1
+ 27726 28776
+ 27765 28778
= 29214 27799
refl 29213
law 29216
subst 29215 28776 27736 28809 29217
= 29211 28813
= 29210 1
* 1 28293
* 9036 127
* 5 29222
= 29223 59
= 29222 1
subst 29225 28287 27725 28292 28294
refl 29221
law 29227
subst 29224 28293 27725 29226 29228
spec 28806 112 28807
subst 29220 29221 27726 29229 29230
refl 29209
law 29232
subst 29219 29208 27726 29231 29233
subst 29212 29213 28948 29218 29234
* 21535 128
+ 29210 28804
= 29236 29237
* 21541 8
* 21541 5
* 21541 1
+ 29240 29241
= 29239 29242
all 29243
spec 74 28769 3968
spec 29244 112 29245
spec 29238 127 29246
subst 29207 29209 28948 29235 29247
refl 28968
law 29249
subst 29206 28966 28948 29248 29250
subst 28972 28973 28949 29204 29251
* 28923 1
+ 28804 29189
= 29253 29254
+ 21541 5
* 29256 1
+ 29241 59
= 29257 29258
all 29259
spec 80 28769 3968
spec 29260 28915 29261
spec 29255 28918 29262
subst 28947 28968 28949 29252 29263
subst 28947 28949 27779 28965 29264
refl 28944
law 29266
subst 28946 28938 27779 29265 29267
+ 1 28941
= 28942 29269
= 28940 1
+ 23237 28775
+ 23557 19397
= 29273 1
+ 23781 28775
+ 27763 19397
= 29276 27792
refl 29275
law 29278
subst 29277 28775 27733 28815 29279
+ 1 19397
= 29273 29281
refl 29272
law 29283
subst 29282 23237 23781 23790 29284
subst 29274 29275 28927 29280 29285
* 10092 128
+ 23557 23785
= 29287 29288
* 19119 8
* 19119 5
+ 29291 19442
= 29290 29292
all 29293
spec 74 64 3968
spec 29294 112 29295
spec 29289 127 29296
subst 29271 29272 28927 29286 29297
refl 28939
law 29299
subst 29270 28937 28927 29298 29300
subst 28943 28944 28928 29268 29301
* 28924 1
+ 23785 29253
= 29303 29304
spec 28434 28916 28435
spec 29305 28918 29306
subst 28926 28939 28928 29302 29307
subst 28926 28928 27748 28936 29308
* 28917 1104
* 28924 1919
= 29311 29303
spec 5084 112 5085
refl 29310
law 29314
subst 29312 1104 28918 29313 29315
* 1 1919
= 27095 29317
= 27094 1
* 28441 28828
* 19467 28441
= 29321 1
+ 28770 28915
+ 28772 1
+ 21535 1
+ 10092 29325
= 29324 29326
+ 28430 1
+ 19119 8
= 29328 29329
all 29330
spec 23 64 3968
spec 29331 28769 29332
spec 29327 28915 29333
* 378 28828
+ 28829 29335
* 19135 28441
+ 28830 29337
= 29338 1
+ 28770 29335
+ 28772 29337
= 29341 29324
= 29337 1
+ 28379 28914
+ 19136 1
+ 1 19136
= 29345 29346
spec 15 28379 3968
spec 29347 28914 29348
* 378 7499
+ 28252 29350
* 19135 378
+ 19472 29352
= 29353 1
+ 28379 29350
+ 19136 29352
= 29356 29345
= 29352 1
* 5 28626
* 5 27756
* 17 29360
= 29361 1
* 64 27727
spec 23787 27727 23789
* 59 27727
* 69 27756
* 1 27756
= 29366 29367
refl 29365
law 29369
subst 29368 59 64 23794 29370
= 1 29366
spec 84 27727 28459
subst 29372 29365 29359 29373 29370
subst 29362 29365 29363 29371 29374
subst 29362 29363 28914 29364 29375
* 377 7499
* 5 29377
* 464 378
* 17 29379
= 29380 70
= 29379 1
* 1 28585
* 5 28587
= 29384 59
refl 29383
law 29386
subst 29385 28585 27727 28590 29387
* 19165 240
spec 28643 240 28644
* 7517 240
* 19176 377
= 29392 19165
refl 29391
law 29394
subst 29393 7517 19165 28465 29395
= 1 29392
spec 19179 240 28654
subst 29397 29391 29377 29398 29395
subst 29382 29391 29389 29396 29399
subst 29382 29389 29383 29390 29400
subst 29382 29383 28626 29388 29401
refl 29378
law 29403
subst 29381 29377 28626 29402 29404
spec 21757 7499 21758
subst 29358 29378 29359 29405 29406
subst 29358 29359 28914 29376 29407
refl 29355
law 29409
subst 29357 29350 28914 29408 29410
+ 1 29352
= 29353 29412
refl 29351
law 29414
subst 29413 28252 28379 28471 29415
subst 29354 29355 29344 29411 29416
* 19135 8
+ 19472 21755
= 29418 29419
* 19138 8
* 19138 5
+ 29422 19422
= 29421 29423
all 29424
spec 74 378 3968
spec 29425 1 29426
spec 29420 7499 29427
subst 29343 29351 29344 29417 29428
subst 29343 29344 28915 29349 29429
refl 29340
law 29431
subst 29342 29335 28915 29430 29432
+ 1 29337
= 29338 29434
refl 29336
law 29436
subst 29435 28829 28770 28868 29437
subst 29339 29340 29323 29433 29438
spec 28483 28828 28489
subst 29322 29336 29323 29439 29440
subst 29322 29323 28917 29334 29441
* 28441 26479
* 19467 1201
= 29444 28481
refl 29443
law 29446
subst 29445 26479 28828 28890 29447
* 1 1201
= 27094 29449
refl 26480
law 29451
subst 29450 1201 28441 28515 29452
subst 29319 29443 29320 29448 29453
subst 29319 29320 28917 29442 29454
refl 26481
law 29456
subst 29318 26480 28917 29455 29457
subst 27096 29310 28919 29316 29458
subst 27096 28919 27748 29309 29459
subst 27096 27748 27103 28912 29460
subst 27096 27103 14470 27724 29461
mp 26482 27093 29462
mp 26478 3968 29463
intro 29464
gen 29465
mp 18971 18972 29466
intro 29467
dne 29468
mp 26447 3968 29469
intro 29470
gen 29471
mp 18971 18972 29472
intro 29473
dne 29474
mp 26414 3968 29475
intro 29476
gen 29477
mp 18971 18972 29478
intro 29479
dne 29480
intro 29481
intro 29482
intro 29483
gen 29484
gen 29485
gen 29486
gen 29487
gen 29488
mp 1957 26389 29489
intro 29490
mp 1504 3968 3968
intro 29492
intro 29493
mp 1506 3968 29494
intro 29495
dne 29496
spec 1399 112 3968
mp 1327 29498 3968
intro 29499
mp 1401 29497 29500
= 26111 112
= 26112 127
* 127 112
* 29504 464
= 29505 240
* 28791 516
= 29507 377
* 28585 954
= 29509 1
= 1 464
= 19752 1415
imp 29512 89
all 29513
imp 29514 89
+ 1420 954
= 17 29516
imp 29517 89
all 29518
imp 29519 89
imp 29520 89
imp 29515 29521
imp 29522 89
imp 29523 89
imp 1411 29524
imp 29525 89
imp 29526 89
imp 372 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
= 19894 20802
imp 29536 89
all 29537
imp 29538 89
+ 20807 1106
= 17 29540
imp 29541 89
all 29542
imp 29543 89
imp 29544 89
imp 29539 29545
imp 29546 89
imp 29547 89
imp 20800 29548
imp 29549 89
imp 29550 89
imp 372 29551
imp 29552 89
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
= 401 20802
imp 29560 89
all 29561
imp 29562 89
+ 20807 112
= 17 29564
imp 29565 89
all 29566
imp 29567 89
imp 29568 89
imp 29563 29569
imp 29570 89
imp 29571 89
imp 20800 29572
imp 29573 89
imp 29574 89
imp 372 29575
imp 29576 89
imp 29577 89
all 29578
imp 29579 89
imp 29580 89
all 29581
imp 29582 89
= 464 1
imp 29583 29584
imp 29559 29585
= 401 20768
imp 29587 89
all 29588
imp 29589 89
+ 20773 112
= 17 29591
imp 29592 89
all 29593
imp 29594 89
imp 29595 89
imp 29590 29596
imp 29597 89
imp 29598 89
imp 20766 29599
imp 29600 89
imp 29601 89
imp 372 29602
imp 29603 89
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 29610 104
imp 20921 29611
all 29612
spec 1674 1106 3968
spec 29613 377 29614
spec 29586 17 29615
mp 29535 29616 3968
mp 1440 29617 3968
refl 377
law 29619
subst 29511 377 17 29618 29620
* 7499 954
= 29622 112
= 1 377
= 19635 1452
imp 29625 89
all 29626
imp 29627 89
+ 1457 516
= 17 29629
imp 29630 89
all 29631
imp 29632 89
imp 29633 89
imp 29628 29634
imp 29635 89
imp 29636 89
imp 1448 29637
imp 29638 89
imp 29639 89
imp 372 29640
imp 29641 89
imp 29642 89
all 29643
imp 29644 89
imp 29645 89
all 29646
imp 29647 89
= 401 1415
imp 29649 89
all 29650
imp 29651 89
+ 1420 112
= 17 29653
imp 29654 89
all 29655
imp 29656 89
imp 29657 89
imp 29652 29658
imp 29659 89
imp 29660 89
imp 1411 29661
imp 29662 89
imp 29663 89
imp 372 29664
imp 29665 89
imp 29666 89
all 29667
imp 29668 89
imp 29669 89
all 29670
imp 29671 89
= 377 1
imp 29672 29673
imp 29535 29674
imp 29583 104
imp 20827 29676
all 29677
spec 1674 954 3968
spec 29678 240 29679
spec 29675 5 29680
mp 29648 29681 3968
mp 1477 29682 3968
refl 240
law 29684
subst 29624 240 5 29683 29685
* 70 954
= 29687 112
= 1 240
= 1390 1746
imp 29690 89
all 29691
imp 29692 89
+ 1751 464
= 17 29694
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
imp 29693 29699
imp 29700 89
imp 29701 89
imp 1743 29702
imp 29703 89
imp 29704 89
imp 372 29705
imp 29706 89
imp 29707 89
all 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
= 19635 1711
imp 29714 89
all 29715
imp 29716 89
+ 1716 516
= 17 29718
imp 29719 89
all 29720
imp 29721 89
imp 29722 89
imp 29717 29723
imp 29724 89
imp 29725 89
imp 1708 29726
imp 29727 89
imp 29728 89
imp 372 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 29734 89
all 29735
imp 29736 89
= 240 1
imp 20710 29738
imp 29737 29739
imp 20654 104
imp 1477 29741
all 29742
spec 1674 464 3968
spec 29743 127 29744
spec 29740 1 29745
mp 29713 29746 3968
imp 820 1126
all 29748
all 29749
= 239 4295
imp 29751 89
all 29752
imp 29753 89
+ 4300 127
= 17 29755
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
imp 29754 29760
imp 29761 89
imp 29762 89
imp 29750 29763
imp 29764 89
imp 29765 89
imp 372 29766
imp 29767 89
imp 29768 89
all 29769
imp 29770 89
imp 29771 89
all 29772
imp 29773 89
+ 954 464
= 1402 29775
= 14416 19359
= 127 516
imp 29777 29778
= 5083 13
= 240 5
imp 29780 29781
all 29782
spec 46 112 3968
spec 29783 464 29784
spec 29779 954 29785
+ 1106 127
= 29787 1
+ 1106 516
= 1 29789
refl 29775
law 29791
subst 29790 29775 1106 3968 29792
subst 29788 1106 29775 29793 3968
mp 29776 29786 29794
subst 29774 112 464 29795 3968
mp 19023 29747 29796
refl 127
law 29798
subst 29689 127 1 29797 29799
subst 29688 1 127 29800 3968
subst 29623 5 240 29686 29801
subst 29510 17 377 29621 29802
intro 29803
mp 1479 3968 3968
intro 29805
intro 29806
mp 1481 3968 29807
intro 29808
dne 29809
mp 1479 29804 29810
intro 29811
mp 1227 3968 3968
intro 29813
intro 29814
mp 1481 3968 29815
intro 29816
dne 29817
mp 1227 29812 29818
intro 29819
mp 1482 3968 3968
intro 29821
intro 29822
mp 1484 3968 29823
intro 29824
dne 29825
mp 1482 29820 29826
intro 29827
mp 1477 3968 3968
intro 29829
intro 29830
mp 1484 3968 29831
intro 29832
dne 29833
mp 1477 29828 29834
intro 29835
mp 1485 3968 3968
intro 29837
intro 29838
mp 1487 3968 29839
intro 29840
dne 29841
mp 1485 29836 29842
intro 29843
mp 1440 3968 3968
intro 29845
intro 29846
mp 1487 3968 29847
intro 29848
dne 29849
mp 1440 29844 29850
intro 29851
mp 1488 3968 3968
intro 29853
intro 29854
mp 1490 3968 29855
intro 29856
dne 29857
mp 1488 29852 29858
intro 29859
mp 1403 3968 3968
intro 29861
intro 29862
mp 1490 3968 29863
intro 29864
dne 29865
mp 1403 29860 29866
intro 29867
mp 1491 29868 3968
mp 29508 3968 29869
intro 29870
gen 29871
mp 1493 3968 29872
intro 29873
dne 29874
mp 29506 3968 29875
intro 29876
gen 29877
mp 1496 3968 29878
intro 29879
dne 29880
mp 29503 3968 29881
intro 29882
gen 29883
mp 1499 3968 29884
intro 29885
dne 29886
mp 29502 3968 29887
intro 29888
gen 29889
mp 1502 29501 29890
intro 29891
dne 29892
intro 29893
intro 29894
intro 29895
intro 29896
intro 29897
gen 29898
gen 29899
gen 29900
gen 29901
gen 29902
gen 29903
gen 29904
mp 1687 29491 29905
intro 29906
= 239 12301
imp 29908 89
all 29909
imp 29910 89
+ 12306 127
= 17 29912
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
imp 29911 29917
imp 29918 89
imp 29919 89
imp 26312 29920
imp 29921 89
imp 29922 89
imp 372 29923
imp 29924 89
imp 29925 89
all 29926
imp 29927 89
imp 29928 89
all 29929
imp 29930 89
imp 26323 104
imp 29931 29932
all 29933
all 29934
imp 1674 29935
all 29936
imp 1621 104
imp 1575 29938
all 29939
all 29940
ind 1674
spec 1622 5 3968
mp 1575 29943 3968
subst 6696 51 1 26305 29944
intro 29945
intro 29946
gen 29947
gen 29948
mp 29941 29942 29949
= 17 266
imp 29951 89
imp 1227 29952
imp 29953 89
imp 29954 89
all 29955
= 169 1131
imp 29957 89
all 29958
imp 29959 89
imp 29960 1126
all 29961
all 29962
* 22053 5
s 29964
= 401 29965
imp 29966 89
all 29967
imp 29968 89
* 1 29965
+ 29970 112
= 17 29971
imp 29972 89
all 29973
imp 29974 89
imp 29975 89
imp 29969 29976
imp 29977 89
imp 29978 89
imp 29963 29979
imp 29980 89
imp 29981 89
imp 372 29982
imp 29983 89
imp 29984 89
all 29985
imp 29986 89
imp 29987 89
all 29988
imp 29989 89
= 5 249
imp 29991 89
imp 19052 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 29990 29997
spec 1658 17 3968
spec 29998 5 29999
mp 29931 30000 3968
= 17 249
imp 30002 89
imp 19052 30003
imp 30004 89
imp 30005 89
all 30006
= 239 29965
imp 30008 89
all 30009
imp 30010 89
+ 29970 127
= 17 30012
imp 30013 89
all 30014
imp 30015 89
imp 30016 89
imp 30011 30017
imp 30018 89
imp 30019 89
imp 29963 30020
imp 30021 89
imp 30022 89
imp 372 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
imp 30028 89
all 30029
imp 30030 89
imp 3411 1126
all 30032
all 30033
= 401 3417
imp 30035 89
all 30036
imp 30037 89
+ 3422 112
= 17 30039
imp 30040 89
all 30041
imp 30042 89
imp 30043 89
imp 30038 30044
imp 30045 89
imp 30046 89
imp 30034 30047
imp 30048 89
imp 30049 89
imp 372 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
imp 30055 89
all 30056
imp 30057 89
= 5 26479
imp 30059 89
imp 18969 30060
imp 30061 89
imp 30062 89
all 30063
imp 30064 89
imp 30058 30065
spec 1658 112 3968
spec 30066 5 30067
mp 30031 30068 3968
= 27111 1
mp 30002 3968 3968
intro 30071
intro 30072
mp 30004 3968 30073
intro 30074
dne 30075
subst 18730 17 249 30076 18926
= 27111 26479
imp 18969 6696
imp 1158 30079
imp 20055 104
imp 2053 30081
all 30082
spec 30083 5 3968
spec 30080 1 30084
= 112 246
imp 30086 89
imp 1193 30087
mp 1193 3968 3968
intro 30089
intro 30090
mp 30088 3968 30091
intro 30092
dne 30093
mp 1193 30085 30094
mp 19052 3968 3968
intro 30096
intro 30097
mp 30004 3968 30098
intro 30099
dne 30100
mp 19052 30095 30101
refl 246
law 30103
subst 30078 5 1 30102 30104
subst 30070 249 17 30077 30105
mp 30086 3968 3968
intro 30107
intro 30108
mp 30088 3968 30109
intro 30110
dne 30111
subst 26110 246 17 30106 30112
mp 25049 3968 30113
intro 30114
gen 30115
mp 30007 30069 30116
intro 30117
dne 30118
mp 37 3968 30119
intro 30120
gen 30121
mp 29956 30001 30122
intro 30123
dne 30124
intro 30125
intro 30126
gen 30127
gen 30128
intro 30129
gen 30130
mp 29937 29950 30131
mp 1675 29907 30132
intro 30133
imp 29956 89
= 112 249
imp 30136 89
imp 19052 30137
imp 30138 89
imp 30139 89
all 30140
imp 30141 89
s 27111
= 7 30143
imp 30144 89
all 30145
imp 30146 89
* 1 30143
+ 30148 5
= 112 30149
imp 30150 89
all 30151
imp 30152 89
imp 30153 89
imp 30147 30154
imp 30155 89
imp 30156 89
all 30157
= 240 300
imp 30159 89
all 30160
imp 30161 89
imp 30162 89
imp 298 30163
imp 30164 89
imp 30165 89
all 30166
imp 30167 89
all 30168
spec 457 5 3968
spec 30169 1 30170
spec 455 112 30171
= 127 26479
imp 30173 89
imp 18969 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
spec 30177 1 3968
= 127 365
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
imp 363 30185
imp 30186 89
= 377 300
imp 30188 89
all 30189
imp 30190 89
imp 30191 89
imp 298 30192
imp 30193 89
= 377 1118
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
imp 1117 30199
imp 30200 89
imp 30194 30201
imp 1197 30202
all 30203
all 30204
= 169 1202
imp 30206 89
all 30207
imp 30208 89
+ 1207 17
= 127 30210
imp 30211 89
all 30212
imp 30213 89
imp 30214 89
imp 30209 30215
imp 30216 89
imp 30217 89
imp 30205 30218
imp 30219 89
imp 30220 89
imp 30187 30221
imp 30222 89
imp 30223 89
all 30224
imp 30225 89
spec 19050 17 3968
s 7302
= 357 30228
imp 30229 89
all 30230
imp 30231 89
* 1 30228
+ 30233 51
= 112 30234
imp 30235 89
all 30236
imp 30237 89
imp 30238 89
imp 30232 30239
imp 30240 89
* 381 127
s 30242
= 1113 30243
imp 30244 89
all 30245
imp 30246 89
* 1 30243
+ 30248 1111
= 240 30249
imp 30250 89
all 30251
imp 30252 89
imp 30253 89
imp 30247 30254
imp 30255 89
imp 978 30256
imp 515 30257
all 30258
all 30259
imp 30260 30157
imp 30261 89
imp 30262 89
imp 30241 30263
imp 30264 89
spec 30224 5 3968
mp 30241 3968 3968
= 7 708
imp 30268 89
all 30269
imp 30270 89
* 1 708
+ 30272 5
= 377 30273
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
imp 30271 30278
imp 30279 89
+ 4295 1
* 24319 240
s 30282
= 30281 30283
imp 30284 89
all 30285
imp 30286 89
* 1 30283
+ 30288 2578
= 377 30289
imp 30290 89
all 30291
imp 30292 89
imp 30293 89
imp 30287 30294
imp 30295 89
imp 30280 30296
imp 24275 30297
* 381 377
s 30299
= 1113 30300
imp 30301 89
all 30302
imp 30303 89
* 1 30300
+ 30305 1111
= 464 30306
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
imp 30304 30311
imp 30312 89
imp 835 30313
imp 3411 30314
all 30315
spec 30316 5 3968
spec 30298 1 30317
= 6998 1166
imp 30319 89
all 30320
imp 30321 89
= 19358 5
imp 30323 89
all 30324
imp 30325 89
imp 30326 11986
imp 24244 30327
spec 11995 377 11997
spec 30328 459 30329
mp 515 30330 3968
spec 102 377 3968
mp 30322 30331 30332
mp 12296 30318 30333
mp 978 30334 3968
intro 30335
intro 30336
gen 30337
gen 30338
mp 30260 3968 30339
mp 30156 30340 3968
intro 30341
mp 30262 30267 30342
intro 30343
mp 30265 30266 30344
intro 30345
mp 30226 30227 30346
intro 30347
mp 19052 3968 30348
+ 537 1
* 1876 17
s 30351
= 30350 30352
imp 30353 89
all 30354
imp 30355 89
* 1 30352
+ 30357 536
= 112 30358
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 30356 30363
imp 30364 89
= 239 30352
imp 30366 89
all 30367
imp 30368 89
+ 30357 127
= 112 30370
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
imp 30369 30375
imp 30376 89
* 22053 112
s 30378
= 1130 30379
imp 30380 89
all 30381
imp 30382 89
* 1 30379
+ 30384 240
= 127 30385
imp 30386 89
all 30387
imp 30388 89
imp 30389 89
imp 30383 30390
imp 30391 89
= 7 30379
imp 30393 89
all 30394
imp 30395 89
+ 30384 5
= 127 30397
imp 30398 89
all 30399
imp 30400 89
imp 30401 89
imp 30396 30402
imp 30403 89
imp 30404 26110
imp 30392 30405
* 3415 127
s 30407
= 169 30408
imp 30409 89
all 30410
imp 30411 89
* 1 30408
+ 30413 17
= 240 30414
imp 30415 89
all 30416
imp 30417 89
imp 30418 89
imp 30412 30419
imp 30420 89
= 7 30408
imp 30422 89
all 30423
imp 30424 89
+ 30413 5
= 240 30426
imp 30427 89
all 30428
imp 30429 89
imp 30430 89
imp 30425 30431
imp 30432 89
imp 30433 104
imp 30421 30434
all 30435
= 169 708
imp 30437 89
all 30438
imp 30439 89
+ 30272 17
= 377 30441
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
imp 30440 30446
imp 30447 89
imp 30280 104
imp 30448 30449
all 30450
all 30451
= 464 329
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
imp 327 30457
imp 30458 89
= 464 341
imp 30460 89
all 30461
imp 30462 89
imp 30463 89
imp 340 30464
imp 30465 89
imp 30466 104
imp 30459 30467
all 30468
all 30469
all 30470
spec 354 17 3968
spec 30471 5 30472
spec 30452 238 30473
spec 30436 112 30474
spec 30406 249 30475
mp 30377 30476 3968
= 1130 241
imp 30478 89
all 30479
imp 30480 89
= 3284 459
imp 30482 89
all 30483
imp 30484 89
s 27114
= 7 30486
imp 30487 89
all 30488
imp 30489 89
* 1 30486
+ 30491 5
= 127 30492
imp 30493 89
all 30494
imp 30495 89
imp 30496 89
imp 30490 30497
imp 30498 89
+ 1202 1
= 30500 30379
imp 30501 89
all 30502
imp 30503 89
+ 30384 1201
= 127 30505
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
imp 30504 30510
imp 30511 89
imp 30499 30512
imp 30485 30513
imp 12296 30257
all 30515
spec 30516 127 3968
spec 30514 1 30517
spec 92 238 3968
mp 30481 30518 30519
mp 30156 30520 3968
mp 30365 30477 30521
mp 30136 30349 30522
intro 30523
mp 30139 30180 30524
intro 30525
mp 30179 3968 30526
intro 30527
gen 30528
mp 30158 30172 30529
intro 30530
dne 30531
intro 30532
mp 499 3968 3968
intro 30534
intro 30535
mp 1624 3968 30536
intro 30537
dne 30538
mp 499 30533 30539
intro 30540
mp 1291 3968 3968
intro 30542
intro 30543
mp 1624 3968 30544
intro 30545
dne 30546
mp 1291 30541 30547
intro 30548
mp 1625 3968 3968
intro 30550
intro 30551
mp 1627 3968 30552
intro 30553
dne 30554
mp 1625 30549 30555
intro 30556
mp 372 3968 3968
intro 30558
intro 30559
mp 1627 3968 30560
intro 30561
dne 30562
mp 372 30557 30563
intro 30564
mp 1628 30565 3968
mp 30142 3968 30566
intro 30567
gen 30568
mp 1630 3968 30569
intro 30570
dne 30571
mp 30135 3968 30572
intro 30573
gen 30574
mp 1633 3968 30575
intro 30576
dne 30577
intro 30578
gen 30579
gen 30580
mp 1659 30134 30581
intro 30582
= 5 51
= 17 51
= 239 30228
imp 30586 89
all 30587
imp 30588 89
+ 30233 127
= 112 30590
imp 30591 89
all 30592
imp 30593 89
imp 30594 89
imp 30589 30595
imp 30596 89
= 7 30228
imp 30598 89
all 30599
imp 30600 89
+ 30233 5
= 112 30602
imp 30603 89
all 30604
imp 30605 89
imp 30606 89
imp 30601 30607
imp 30608 89
imp 30609 23885
imp 30597 30610
s 7305
= 169 30612
imp 30613 89
all 30614
imp 30615 89
* 1 30612
+ 30617 17
= 127 30618
imp 30619 89
all 30620
imp 30621 89
imp 30622 89
imp 30616 30623
imp 30624 89
= 7 30612
imp 30626 89
all 30627
imp 30628 89
+ 30617 5
= 127 30630
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
imp 30629 30635
imp 30636 89
imp 30637 104
imp 30625 30638
all 30639
= 377 329
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
imp 327 30645
imp 30646 89
= 377 341
imp 30648 89
all 30649
imp 30650 89
imp 30651 89
imp 340 30652
imp 30653 89
imp 30654 104
imp 30647 30655
all 30656
all 30657
all 30658
spec 354 5 3968
spec 30659 1 30660
spec 352 0 30661
spec 30640 17 30662
spec 30611 51 30663
mp 413 30664 3968
mp 372 30665 3968
intro 30666
mp 413 3968 3968
intro 30668
intro 30669
mp 1611 3968 30670
intro 30671
dne 30672
mp 413 30667 30673
intro 30674
mp 1263 3968 3968
intro 30676
intro 30677
mp 1611 3968 30678
intro 30679
dne 30680
mp 1263 30675 30681
intro 30682
mp 1612 3968 3968
intro 30684
intro 30685
mp 1614 3968 30686
intro 30687
dne 30688
mp 1612 30683 30689
intro 30690
mp 1614 3968 30560
intro 30692
dne 30693
mp 372 30691 30694
intro 30695
mp 1615 30696 3968
mp 30585 3968 30697
intro 30698
gen 30699
mp 1617 3968 30700
intro 30701
dne 30702
mp 30584 3968 30703
intro 30704
gen 30705
mp 1620 3968 30706
intro 30707
dne 30708
intro 30709
gen 30710
mp 1623 30583 30711
intro 30712
imp 204 89
spec 236 1 3968
spec 235 5 30715
mp 30714 30716 3968
mp 186 3968 30717
intro 30718
dne 30719
intro 30720
gen 30721
gen 30722
mp 1610 30713 30723
intro 30724
imp 376 1524
= 2 17
imp 30727 89
all 30728
imp 30729 89
= 1526 240
imp 1158 1584
imp 30732 89
imp 30733 89
imp 30731 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
imp 30739 89
all 30740
imp 30741 89
imp 30742 89
all 30743
imp 30744 89
imp 30745 89
all 30746
imp 30747 89
imp 30730 30748
imp 30749 89
imp 30726 30750
imp 30751 89
* 55 51
= 30753 1
+ 0 5
= 30755 5
+ 0 17
= 30757 17
= 30753 5
= 401 0
imp 30760 89
all 30761
imp 30762 89
imp 30763 1524
= 2 112
imp 30765 89
all 30766
imp 30767 89
= 1526 377
imp 1363 1584
imp 30770 89
imp 30771 89
imp 30769 30772
imp 30773 89
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
all 30778
imp 30779 89
imp 30780 89
all 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 30768 30786
imp 30787 89
imp 30764 30788
imp 30789 89
imp 30759 30790
imp 1648 30791
imp 1274 30792
imp 1670 30793
imp 30758 30794
= 1526 112
= 239 0
imp 30797 89
all 30798
imp 30799 89
imp 30800 1524
= 2 127
imp 30802 89
all 30803
imp 30804 89
= 1526 464
imp 2029 1584
imp 30807 89
imp 30808 89
imp 30806 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
imp 30820 89
all 30821
imp 30822 89
imp 30805 30823
imp 30824 89
imp 30801 30825
imp 30826 89
imp 1577 30827
imp 1227 30828
imp 1575 30829
imp 25877 30830
imp 30796 30831
all 30832
+ 0 127
= 30834 127
= 1130 0
imp 30836 89
all 30837
imp 30838 89
imp 30839 1524
= 2 240
imp 30841 89
all 30842
imp 30843 89
= 1526 516
imp 1736 1584
imp 30846 89
imp 30847 89
imp 30845 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
imp 30859 89
all 30860
imp 30861 89
imp 30844 30862
imp 30863 89
imp 30840 30864
imp 30865 89
imp 1577 30866
imp 19052 30867
imp 1575 30868
imp 1551 30869
imp 30835 30870
all 30871
all 30872
= 3284 0
imp 30874 89
all 30875
imp 30876 89
imp 30877 1524
= 2 377
imp 30879 89
all 30880
imp 30881 89
= 1526 954
imp 21996 1584
imp 30884 89
imp 30885 89
imp 30883 30886
imp 30887 89
imp 30888 89
all 30889
imp 30890 89
imp 30891 89
all 30892
imp 30893 89
imp 30894 89
all 30895
imp 30896 89
imp 30897 89
all 30898
imp 30899 89
imp 30882 30900
imp 30901 89
imp 30878 30902
imp 30903 89
imp 1577 30904
imp 1227 30905
imp 1575 30906
imp 1158 30907
imp 30731 30908
all 30909
all 30910
all 30911
= 1390 0
imp 30913 89
all 30914
imp 30915 89
imp 30916 1395
= 2 464
imp 30918 89
all 30919
imp 30920 89
= 1526 1106
imp 1575 1483
imp 30923 89
imp 30924 89
imp 1440 30925
imp 30926 89
imp 30927 89
imp 30922 30928
imp 30929 89
imp 30930 89
all 30931
imp 30932 89
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
imp 30939 89
all 30940
imp 30941 89
imp 30921 30942
imp 30943 89
imp 30917 30944
imp 30945 89
imp 1389 30946
imp 1227 30947
imp 1575 30948
imp 1363 30949
imp 30769 30950
all 30951
all 30952
all 30953
all 30954
spec 26057 0 26058
spec 30955 51 30956
spec 30912 5 30957
spec 30873 1 30958
spec 30833 51 30959
spec 30795 1 30960
spec 3 5 3968
mp 30756 30961 30962
mp 1288 30963 3968
mp 1274 30964 3968
mp 1288 30965 3968
* 358 51
= 30967 1
= 30967 52
refl 30753
law 30970
subst 30969 55 1 9077 30971
subst 30968 52 1 18605 30972
mp 30754 30966 30973
mp 30752 3968 30974
intro 30975
gen 30976
mp 1323 25807 30977
intro 30978
dne 30979
gen 30980
mp 1606 30725 30981
intro 30982
spec 181 377 3968
= 6998 5
imp 30985 89
all 30986
imp 30987 89
= 19635 5
imp 30989 89
all 30990
imp 30991 89
imp 30988 30992
imp 23589 30993
= 19752 17
imp 30995 89
all 30996
imp 30997 89
= 19752 5
imp 30999 89
all 31000
imp 31001 89
imp 108 31002
imp 30998 31003
all 31004
spec 125 459 3968
spec 31005 240 31006
spec 30994 377 31007
mp 1394 31008 3968
mp 1401 31009 29500
mp 26011 30984 31010
intro 31011
dne 31012
intro 31013
mp 1396 3968 31014
+ 516 377
= 31016 954
imp 20055 6501
imp 31018 89
imp 31019 89
imp 3383 31020
imp 31021 89
imp 31022 89
imp 21996 31023
imp 31024 89
imp 31025 89
imp 31017 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
all 31032
imp 31033 89
imp 31034 89
all 31035
imp 31036 89
spec 1501 112 3968
+ 464 240
= 31039 516
imp 27350 89
imp 18969 31041
imp 31042 89
imp 31043 89
imp 1771 31044
imp 31045 89
imp 31046 89
imp 23329 31047
imp 31048 89
imp 31049 89
imp 31040 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
imp 31055 89
all 31056
imp 31057 89
spec 31035 17 3968
= 14090 464
imp 27342 89
imp 19052 31061
imp 31062 89
imp 31063 89
imp 1363 31064
imp 31065 89
imp 31066 89
imp 23266 31067
imp 31068 89
imp 31069 89
imp 31060 31070
imp 31071 89
imp 31072 89
all 31073
imp 31074 89
spec 31056 5 3968
spec 31073 1 3968
mp 1327 3968 3968
mp 1363 3968 3968
mp 1387 3968 3968
mp 1389 29813 3968
intro 31081
mp 1850 31080 31082
intro 31083
mp 1967 31079 31084
intro 31085
mp 1970 31078 31086
intro 31087
mp 1973 31077 31088
intro 31089
mp 31075 31076 31090
intro 31091
mp 31058 31059 31092
intro 31093
mp 31037 31038 31094
intro 31095
intro 31096
mp 1504 31015 31097
intro 31098
intro 31099
intro 31100
intro 31101
intro 31102
intro 31103
gen 31104
gen 31105
gen 31106
gen 31107
gen 31108
gen 31109
gen 31110
mp 1519 30983 31111
intro 31112
imp 1634 89
all 31114
imp 31115 89
imp 1324 31116
all 31117
imp 1621 89
all 31119
imp 31120 89
ind 1324
spec 31119 51 3968
mp 1274 31123 3968
intro 31124
mp 31121 31122 31125
imp 26323 89
all 31127
imp 31128 89
spec 31127 58 3968
s 14180
+ 31131 1
= 31132 12301
imp 31133 89
all 31134
imp 31135 89
+ 12306 14180
= 17 31137
imp 31138 89
all 31139
imp 31140 89
imp 31141 89
imp 31136 31142
imp 31143 89
imp 31144 89
imp 26312 31145
imp 31146 89
imp 31147 89
imp 372 31148
imp 31149 89
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
all 31154
imp 31155 89
imp 1648 31156
spec 1320 5 3968
spec 31157 1 31158
mp 1288 31159 3968
mp 1318 31130 31160
intro 31161
mp 31129 3968 31162
intro 31163
gen 31164
mp 1323 3968 31165
intro 31166
dne 31167
intro 31168
gen 31169
mp 31118 31126 31170
mp 1325 31113 31171
intro 31172
* 241 127
s 31174
+ 31175 1
= 31176 12301
imp 31177 89
all 31178
imp 31179 89
+ 12306 31174
= 17 31181
imp 31182 89
all 31183
imp 31184 89
imp 31185 89
imp 31180 31186
imp 31187 89
imp 31188 89
imp 26312 31189
imp 31190 89
imp 31191 89
imp 372 31192
imp 31193 89
imp 31194 89
all 31195
imp 31196 89
imp 31197 89
all 31198
imp 31199 89
* 459 240
s 31201
+ 31202 1
= 31203 29965
imp 31204 89
all 31205
imp 31206 89
+ 29970 31201
= 17 31208
imp 31209 89
all 31210
imp 31211 89
imp 31212 89
imp 31207 31213
imp 31214 89
imp 31215 89
imp 29963 31216
imp 31217 89
imp 31218 89
imp 372 31219
imp 31220 89
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
all 31225
imp 31226 89
= 7 705
imp 31228 89
all 31229
imp 31230 89
* 1 705
+ 31232 5
= 377 31233
imp 31234 89
all 31235
imp 31236 89
imp 31237 89
imp 31231 31238
imp 31239 89
imp 31240 307
imp 29960 31241
all 31242
all 31243
imp 31244 89
imp 31215 31245
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 31250 89
all 31251
imp 835 307
imp 3411 31253
all 31254
all 31255
imp 31256 89
imp 30046 31257
imp 31258 89
imp 31259 89
all 31260
imp 31261 89
imp 31262 89
all 31263
imp 31264 89
* 261 17
= 954 923
imp 31267 89
all 31268
imp 31269 89
imp 31270 89
imp 921 31271
imp 31272 89
imp 31273 307
imp 915 31274
all 31275
all 31276
imp 31277 89
imp 911 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
imp 31283 89
all 31284
imp 31285 89
all 31286
all 31287
spec 946 5 3968
spec 31288 1 31289
spec 944 261 31290
spec 31265 31266 31291
* 1166 377
s 31293
+ 31294 1
= 31295 3417
imp 31296 89
all 31297
imp 31298 89
+ 3422 31293
= 17 31300
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
imp 31299 31305
imp 31306 89
imp 31307 89
imp 30034 31308
imp 31309 89
imp 31310 89
imp 372 31311
imp 31312 89
imp 31313 89
all 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
* 1131 464
s 31320
+ 31321 1
= 31322 6736
imp 31323 89
all 31324
imp 31325 89
+ 6741 31320
= 17 31327
imp 31328 89
all 31329
imp 31330 89
imp 31331 89
imp 31326 31332
imp 31333 89
imp 31334 89
imp 24969 31335
imp 31336 89
imp 31337 89
imp 372 31338
imp 31339 89
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
all 31344
imp 31345 89
= 112 365
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
imp 363 31351
imp 31352 89
= 240 1118
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
imp 1117 31358
imp 31359 89
imp 30165 31360
imp 3411 31361
all 31362
all 31363
= 112 31300
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
imp 31299 31369
imp 31370 89
imp 31371 89
imp 31364 31372
imp 31373 89
imp 31374 89
imp 31353 31375
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
spec 31344 5 3968
spec 31378 1 3968
= 357 30612
imp 31383 89
all 31384
imp 31385 89
+ 30617 51
= 127 31387
imp 31388 89
all 31389
imp 31390 89
imp 31391 89
imp 31386 31392
imp 31393 89
= 430 459
imp 31395 89
all 31396
imp 31397 89
= 430 1166
imp 31399 89
all 31400
imp 31401 89
s 7660
= 7 31403
imp 31404 89
all 31405
imp 31406 89
* 1 31403
+ 31408 5
= 240 31409
imp 31410 89
all 31411
imp 31412 89
imp 31413 89
imp 31407 31414
imp 31415 89
imp 31416 30609
imp 31402 31417
spec 31243 0 3968
spec 31418 51 31419
spec 434 240 3968
mp 31398 31420 31421
mp 31394 31422 3968
mp 372 3968 31423
= 5 464
imp 31425 89
* 381 240
s 31427
= 1113 31428
imp 31429 89
all 31430
imp 31431 89
* 1 31428
+ 31433 1111
= 377 31434
imp 31435 89
all 31436
imp 31437 89
imp 31438 89
imp 31432 31439
imp 31440 89
= 24956 1131
imp 31442 89
all 31443
imp 31444 89
= 24320 1336
imp 31446 89
all 31447
imp 31448 89
* 24319 377
s 31450
= 7 31451
imp 31452 89
all 31453
imp 31454 89
* 1 31451
+ 31456 5
= 464 31457
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
imp 31455 31462
imp 31463 89
* 24319 127
s 31465
= 7 31466
imp 31467 89
all 31468
imp 31469 89
* 1 31466
+ 31471 5
= 240 31472
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
imp 31470 31477
imp 31478 89
imp 31464 31479
imp 31449 31480
imp 930 31240
imp 6730 31482
all 31483
spec 31484 6 3968
spec 31481 58 31485
= 24320 6
imp 31487 89
all 31488
imp 31489 89
imp 11986 31490
spec 175 6 3968
spec 31491 464 31492
mp 1197 31493 3968
mp 31445 31486 31494
= 401 954
imp 31496 89
all 31497
imp 31498 89
* 261 377
s 31500
= 7 31501
imp 31502 89
all 31503
imp 31504 89
* 1 31501
+ 31506 5
= 464 31507
imp 31508 89
all 31509
imp 31510 89
imp 31511 89
imp 31505 31512
imp 31513 89
= 30281 31451
imp 31515 89
all 31516
imp 31517 89
+ 31456 2578
= 464 31519
imp 31520 89
all 31521
imp 31522 89
imp 31523 89
imp 31518 31524
imp 31525 89
imp 31514 31526
imp 31499 31527
* 381 464
s 31529
= 1113 31530
imp 31531 89
all 31532
imp 31533 89
* 1 31530
+ 31535 1111
= 516 31536
imp 31537 89
all 31538
imp 31539 89
imp 31540 89
imp 31534 31541
imp 31542 89
imp 930 31543
imp 1110 31544
all 31545
spec 31546 5 3968
spec 31528 1 31547
mp 1197 31548 3968
all 31484
imp 2150 964
all 31551
all 31552
= 401 1336
imp 31554 89
all 31555
imp 31556 89
imp 348 31514
imp 31557 31558
imp 31553 31559
* 168 954
s 31561
= 7 31562
imp 31563 89
all 31564
imp 31565 89
* 1 31562
+ 31567 5
= 1106 31568
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
imp 31566 31573
imp 31574 89
imp 31575 930
imp 1816 31576
all 31577
all 31578
imp 31240 930
imp 6730 31580
imp 31579 31581
all 31582
* 168 1106
s 31584
= 7 31585
imp 31586 89
all 31587
imp 31588 89
* 1 31585
+ 31590 5
= 1328 31591
imp 31592 89
all 31593
imp 31594 89
imp 31595 89
imp 31589 31596
imp 31597 89
imp 31598 963
imp 820 31599
all 31600
all 31601
imp 835 963
imp 971 31603
imp 31602 31604
all 31605
all 31606
* 168 1328
s 31608
= 7 31609
imp 31610 89
all 31611
imp 31612 89
* 1 31609
+ 31614 5
= 1449 31615
imp 31616 89
all 31617
imp 31618 89
imp 31619 89
imp 31613 31620
imp 31621 89
= 1106 828
imp 31623 89
all 31624
imp 31625 89
imp 31626 89
imp 826 31627
imp 31628 89
imp 31622 31629
imp 820 31630
all 31631
all 31632
= 516 876
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
imp 874 31638
imp 31639 89
imp 31640 31575
imp 971 31641
imp 31633 31642
all 31643
all 31644
all 31645
* 168 1449
s 31647
= 7 31648
imp 31649 89
all 31650
imp 31651 89
* 1 31648
+ 31653 5
= 1412 31654
imp 31655 89
all 31656
imp 31657 89
imp 31658 89
imp 31652 31659
imp 31660 89
imp 31661 835
imp 820 31662
all 31663
all 31664
imp 978 31598
imp 971 31666
imp 31665 31667
all 31668
all 31669
all 31670
all 31671
= 1441 956
imp 31673 89
all 31674
imp 31675 89
imp 31676 89
imp 953 31677
imp 31678 89
imp 31679 835
imp 820 31680
all 31681
all 31682
= 1449 828
imp 31684 89
all 31685
imp 31686 89
imp 31687 89
imp 826 31688
imp 31689 89
imp 978 31690
imp 971 31691
imp 31683 31692
all 31693
all 31694
all 31695
all 31696
all 31697
spec 987 240 3968
spec 31698 127 31699
spec 31672 112 31700
spec 31646 17 31701
spec 31607 1166 31702
spec 31583 5 31703
spec 31560 1 31704
mp 31550 31705 3968
mp 29960 31706 3968
mp 307 31707 3968
mp 31240 31549 31708
mp 31441 31495 31709
intro 31710
= 25 516
imp 31712 89
all 31713
imp 31714 89
imp 6696 89
imp 31716 11986
imp 121 31717
spec 210 5 3968
spec 31718 464 31719
= 401 6
imp 31721 89
all 31722
imp 31723 89
imp 31724 121
spec 635 5 3968
spec 31725 464 31726
mp 29960 31727 3968
mp 31715 31720 31728
mp 31426 31729 3968
mp 1197 31711 31730
mp 1125 3968 31731
intro 31732
* 6 17
s 31734
+ 31735 1
s 6
* 31737 127
s 31738
= 31736 31739
imp 31740 89
all 31741
imp 31742 89
* 1 31739
+ 31744 31734
= 240 31745
imp 31746 89
all 31747
imp 31748 89
imp 31749 89
imp 31743 31750
imp 31751 89
subst 9306 5 464 3968 9355
+ 1338 1
* 2154 127
s 31755
= 31754 31756
imp 31757 89
all 31758
imp 31759 89
* 1 31756
+ 31761 1337
= 240 31762
imp 31763 89
all 31764
imp 31765 89
imp 31766 89
imp 31760 31767
imp 31768 89
= 7 26483
imp 31770 89
all 31771
imp 31772 89
* 1 26483
+ 31774 5
= 127 31775
imp 31776 89
all 31777
imp 31778 89
imp 31779 89
imp 31773 31780
imp 31781 89
= 1390 26483
imp 31783 89
all 31784
imp 31785 89
+ 31774 464
= 127 31787
imp 31788 89
all 31789
imp 31790 89
imp 31791 89
imp 31786 31792
imp 31793 89
= 19635 26509
imp 31795 89
all 31796
imp 31797 89
* 1 26509
+ 31799 516
= 240 31800
imp 31801 89
all 31802
imp 31803 89
imp 31804 89
imp 31798 31805
imp 31806 89
= 7 26509
imp 31808 89
all 31809
imp 31810 89
+ 31799 5
= 240 31812
imp 31813 89
all 31814
imp 31815 89
imp 31816 89
imp 31811 31817
imp 31818 89
imp 31819 29584
imp 31807 31820
= 169 19573
imp 31822 89
all 31823
imp 31824 89
* 1 19573
+ 31826 17
= 377 31827
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
imp 31825 31832
imp 31833 89
= 7 19573
imp 31835 89
all 31836
imp 31837 89
+ 31826 5
= 377 31839
imp 31840 89
all 31841
imp 31842 89
imp 31843 89
imp 31838 31844
imp 31845 89
imp 31846 104
imp 31834 31847
all 31848
= 169 31501
imp 31850 89
all 31851
imp 31852 89
+ 31506 17
= 464 31854
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
imp 31853 31859
imp 31860 89
imp 31514 104
imp 31861 31862
all 31863
all 31864
= 516 329
imp 31866 89
all 31867
imp 31868 89
imp 31869 89
imp 327 31870
imp 31871 89
= 516 341
imp 31873 89
all 31874
imp 31875 89
imp 31876 89
imp 340 31877
imp 31878 89
imp 31879 104
imp 31872 31880
all 31881
all 31882
all 31883
spec 354 112 3968
spec 31884 17 31885
spec 31865 464 31886
spec 31849 377 31887
spec 31821 1 31888
* 1131 240
s 31890
= 1390 31891
imp 31892 89
all 31893
imp 31894 89
* 1 31891
+ 31896 464
= 377 31897
imp 31898 89
all 31899
imp 31900 89
imp 31901 89
imp 31895 31902
imp 31903 89
= 19635 1131
imp 31905 89
all 31906
imp 31907 89
= 19752 1336
imp 31909 89
all 31910
imp 31911 89
* 1336 377
s 31913
= 7 31914
imp 31915 89
all 31916
imp 31917 89
* 1 31914
+ 31919 5
= 464 31920
imp 31921 89
all 31922
imp 31923 89
imp 31924 89
imp 31918 31925
imp 31926 89
imp 31927 31819
imp 31912 31928
spec 31484 464 3968
spec 31929 377 31930
spec 92 1166 3968
mp 31908 31931 31932
mp 31904 31933 3968
mp 31794 31889 31934
= 169 749
imp 31936 89
all 31937
imp 31938 89
* 1 749
+ 31940 17
= 240 31941
imp 31942 89
all 31943
imp 31944 89
imp 31945 89
imp 31939 31946
imp 31947 89
subst 31948 5 464 3968 3968
mp 31782 31935 31949
subst 31769 377 1 31950 3968
subst 31752 464 5 31753 31951
mp 1125 3968 31952
intro 31953
mp 31426 31733 31954
intro 31955
dne 31956
intro 31957
intro 31958
gen 31959
gen 31960
mp 29963 3968 31961
mp 31215 31962 3968
intro 31963
mp 31218 31424 31964
intro 31965
mp 31221 31382 31966
intro 31967
mp 31380 31381 31968
intro 31969
intro 31970
mp 31244 3968 3968
intro 31972
intro 31973
mp 31246 3968 31974
intro 31975
dne 31976
mp 31244 31971 31977
intro 31978
mp 31215 3968 3968
intro 31980
intro 31981
mp 31246 3968 31982
intro 31983
dne 31984
mp 31215 31979 31985
intro 31986
mp 31247 31987 3968
mp 31346 3968 31988
intro 31989
gen 31990
mp 31249 3968 31991
intro 31992
dne 31993
mp 31319 3968 31994
intro 31995
gen 31996
mp 31252 31292 31997
intro 31998
dne 31999
intro 32000
mp 911 3968 3968
intro 32002
intro 32003
mp 1278 3968 32004
intro 32005
dne 32006
mp 911 32001 32007
intro 32008
mp 1277 3968 3968
intro 32010
intro 32011
mp 1278 3968 32012
intro 32013
dne 32014
mp 1277 32009 32015
intro 32016
mp 1279 3968 3968
intro 32018
intro 32019
mp 1281 3968 32020
intro 32021
dne 32022
mp 1279 32017 32023
intro 32024
mp 1281 3968 30560
intro 32026
dne 32027
mp 372 32025 32028
intro 32029
mp 1282 32030 3968
mp 31227 3968 32031
intro 32032
gen 32033
mp 1284 3968 32034
intro 32035
dne 32036
mp 31200 3968 32037
intro 32038
gen 32039
mp 1287 3968 32040
intro 32041
dne 32042
intro 32043
gen 32044
gen 32045
mp 1321 31173 32046
intro 32047
= 51 365
imp 32049 89
all 32050
imp 32051 89
imp 32052 89
imp 363 32053
imp 32054 89
= 51 300
imp 32056 89
all 32057
imp 32058 89
imp 32059 89
imp 298 32060
imp 32061 89
= 51 1118
imp 32063 89
all 32064
imp 32065 89
imp 32066 89
imp 1117 32067
imp 32068 89
imp 32062 32069
imp 376 32070
all 32071
all 32072
imp 32055 89
imp 32073 32074
imp 32075 89
imp 32076 89
imp 32055 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
spec 1272 51 3968
s 7650
= 357 32084
imp 32085 89
all 32086
imp 32087 89
* 1 32084
+ 32089 51
= 51 32090
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
imp 32088 32095
imp 32096 89
* 168 51
s 32098
= 7 32099
imp 32100 89
all 32101
imp 32102 89
* 1 32099
+ 32104 5
= 51 32105
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
imp 32103 32110
imp 32111 89
* 381 51
s 32113
= 1113 32114
imp 32115 89
all 32116
imp 32117 89
* 1 32114
+ 32119 1111
= 51 32120
imp 32121 89
all 32122
imp 32123 89
imp 32124 89
imp 32118 32125
imp 32126 89
imp 32112 32127
imp 376 32128
all 32129
all 32130
imp 32097 89
imp 32131 32132
imp 32133 89
imp 32134 89
imp 32097 32135
imp 32136 89
spec 32080 51 3968
+ 356 0
= 32139 32084
spec 32086 0 3968
= 32139 1
= 1 32084
= 32084 1
= 32084 193
refl 32084
law 32146
subst 32145 7650 51 7689 32147
subst 32144 356 7110 7750 32148
subst 32143 32084 7110 32149 32147
= 32139 9439
refl 32139
law 32152
subst 32151 356 7110 7750 32153
subst 32142 8282 7110 8286 32154
subst 32142 7110 32084 32150 32155
mp 32140 32141 32156
intro 32157
mp 32088 3968 32158
* 0 32084
+ 32160 51
= 51 32161
spec 32092 0 3968
= 1 32161
= 32161 1
= 32161 7730
= 32160 1
* 0 7110
spec 49 7110 3968
= 32160 48
refl 32160
law 32171
subst 32170 32084 7110 32149 32172
subst 32167 32168 0 32169 32173
refl 32161
law 32175
subst 32166 32160 0 32174 32176
subst 32165 17155 51 17201 32177
subst 32164 32161 51 32178 32176
mp 32162 32163 32179
intro 32180
mp 32094 32159 32181
intro 32182
mp 32097 3968 32183
spec 181 5 3968
imp 97 11986
imp 30763 32186
spec 11995 0 11997
spec 32187 5 32188
mp 376 32189 3968
spec 97 5 3968
mp 30730 32190 32191
mp 25811 32185 32192
intro 32193
dne 32194
intro 32195
intro 32196
gen 32197
gen 32198
mp 32131 3968 32199
mp 32097 32200 32183
intro 32201
mp 32134 32184 32202
intro 32203
mp 32137 32138 32204
intro 32205
mp 32082 32083 32206
intro 32207
mp 1274 32048 32208
intro 32209
intro 24474
mp 1103 3968 32211
imp 108 11986
imp 1964 32213
spec 11995 1 11997
spec 32214 5 32215
mp 186 32216 3968
mp 204 32217 3968
mp 25811 32185 32218
intro 32219
dne 32220
intro 32221
mp 1254 32212 32222
intro 32223
intro 32224
gen 32225
gen 32226
mp 1260 32210 32227
intro 32228
imp 1070 397
all 32230
all 32231
imp 32232 1089
imp 32233 89
imp 32234 89
imp 372 32235
imp 32236 89
imp 32237 89
all 32238
imp 32239 89
imp 32240 89
all 32241
imp 32242 89
s 19454
+ 32244 1
= 32245 1075
imp 32246 89
all 32247
imp 32248 89
+ 1080 19454
= 17 32250
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 32249 32255
imp 32256 89
imp 32257 89
imp 32232 32258
imp 32259 89
imp 32260 89
imp 372 32261
imp 32262 89
imp 32263 89
all 32264
imp 32265 89
imp 32266 89
all 32267
imp 32268 89
imp 425 32269
spec 1033 1 3968
spec 1032 0 32271
spec 32270 51 32272
mp 1065 32273 12289
subst 32243 55 1 9077 32274
gen 32275
mp 1101 32229 32276
intro 32277
s 10383
+ 32279 1
= 32280 383
imp 32281 89
all 32282
imp 32283 89
+ 388 10383
= 51 32285
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
imp 32284 32290
imp 32291 89
imp 32062 32292
imp 376 32293
all 32294
all 32295
imp 32296 32074
imp 32297 89
imp 32298 89
imp 32055 32299
imp 32300 89
imp 32301 89
all 32302
imp 32303 89
spec 1063 51 3968
+ 14261 1
= 32306 32114
imp 32307 89
all 32308
imp 32309 89
+ 32119 9460
= 51 32311
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
imp 32310 32316
imp 32317 89
imp 32112 32318
imp 376 32319
all 32320
all 32321
imp 32322 32132
imp 32323 89
imp 32324 89
imp 32097 32325
imp 32326 89
spec 32302 51 3968
mp 32322 3968 32199
mp 32097 32329 32183
intro 32330
mp 32324 32184 32331
intro 32332
mp 32327 32328 32333
intro 32334
mp 32304 32305 32335
intro 32336
gen 32337
mp 1066 32278 32338
intro 32339
s 7155
+ 32341 1
= 32342 12301
imp 32343 89
all 32344
imp 32345 89
+ 12306 7155
= 17 32347
imp 32348 89
all 32349
imp 32350 89
imp 32351 89
imp 32346 32352
imp 32353 89
imp 32354 89
imp 12299 32355
imp 32356 89
imp 32357 89
imp 372 32358
imp 32359 89
imp 32360 89
all 32361
imp 32362 89
imp 32363 89
all 32364
imp 32365 89
imp 29960 12375
all 32367
all 32368
s 19108
+ 32370 1
= 32371 29965
imp 32372 89
all 32373
imp 32374 89
+ 29970 19108
= 17 32376
imp 32377 89
all 32378
imp 32379 89
imp 32380 89
imp 32375 32381
imp 32382 89
imp 32383 89
imp 32369 32384
imp 32385 89
imp 32386 89
imp 372 32387
imp 32388 89
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
all 32393
imp 32394 89
imp 32383 31245
imp 32396 89
imp 32397 89
all 32398
imp 32399 89
imp 32400 89
all 32401
spec 31265 7096 31291
* 5 1106
s 32404
+ 32405 1
= 32406 383
imp 32407 89
all 32408
imp 32409 89
+ 388 32404
= 127 32411
imp 32412 89
all 32413
imp 32414 89
imp 32415 89
imp 32410 32416
imp 32417 89
imp 307 32418
imp 3411 32419
all 32420
all 32421
s 19117
+ 32423 1
= 32424 3417
imp 32425 89
all 32426
imp 32427 89
+ 3422 19117
= 17 32429
imp 32430 89
all 32431
imp 32432 89
imp 32433 89
imp 32428 32434
imp 32435 89
imp 32436 89
imp 32422 32437
imp 32438 89
imp 32439 89
imp 372 32440
imp 32441 89
imp 32442 89
all 32443
imp 32444 89
imp 32445 89
all 32446
imp 32447 89
* 5 1328
s 32449
+ 32450 1
= 32451 383
imp 32452 89
all 32453
imp 32454 89
+ 388 32449
= 127 32456
imp 32457 89
all 32458
imp 32459 89
imp 32460 89
imp 32455 32461
imp 32462 89
imp 307 32463
imp 6730 32464
all 32465
all 32466
s 21695
+ 32468 1
= 32469 6736
imp 32470 89
all 32471
imp 32472 89
+ 6741 21695
= 17 32474
imp 32475 89
all 32476
imp 32477 89
imp 32478 89
imp 32473 32479
imp 32480 89
imp 32481 89
imp 32467 32482
imp 32483 89
imp 32484 89
imp 372 32485
imp 32486 89
imp 32487 89
all 32488
imp 32489 89
imp 32490 89
all 32491
imp 32492 89
= 240 32411
imp 32494 89
all 32495
imp 32496 89
imp 32497 89
imp 32410 32498
imp 32499 89
imp 30165 32500
imp 3411 32501
all 32502
all 32503
= 112 32429
imp 32505 89
all 32506
imp 32507 89
imp 32508 89
imp 32428 32509
imp 32510 89
imp 32511 89
imp 32504 32512
imp 32513 89
imp 32514 89
imp 31353 32515
imp 32516 89
imp 32517 89
all 32518
imp 32519 89
spec 32491 5 3968
spec 32518 1 3968
= 12362 31428
imp 32523 89
all 32524
imp 32525 89
+ 31433 12360
= 377 32527
imp 32528 89
all 32529
imp 32530 89
imp 32531 89
imp 32526 32532
imp 32533 89
spec 31481 19163 31485
mp 31445 32535 31494
= 32406 31451
imp 32537 89
all 32538
imp 32539 89
+ 31456 32404
= 464 32541
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
imp 32540 32546
imp 32547 89
imp 31514 32548
imp 31499 32549
= 32451 31530
imp 32551 89
all 32552
imp 32553 89
+ 31535 32449
= 516 32555
imp 32556 89
all 32557
imp 32558 89
imp 32559 89
imp 32554 32560
imp 32561 89
imp 930 32562
imp 1110 32563
all 32564
spec 32565 5 3968
spec 32550 1 32566
mp 1197 32567 3968
mp 31240 32568 31708
mp 32534 32536 32569
intro 32570
mp 1197 32571 31730
mp 12374 3968 32572
intro 32573
* 17 1106
s 32575
+ 32576 1
= 32577 31739
imp 32578 89
all 32579
imp 32580 89
+ 31744 32575
= 240 32582
imp 32583 89
all 32584
imp 32585 89
imp 32586 89
imp 32581 32587
imp 32588 89
= 32406 31756
imp 32590 89
all 32591
imp 32592 89
+ 31761 32404
= 240 32594
imp 32595 89
all 32596
imp 32597 89
imp 32598 89
imp 32593 32599
imp 32600 89
subst 32601 377 1 31950 3968
subst 32589 464 5 31753 32602
mp 12374 3968 32603
intro 32604
mp 31426 32574 32605
intro 32606
dne 32607
intro 32608
intro 32609
gen 32610
gen 32611
mp 32369 3968 32612
mp 32383 32613 3968
intro 32614
mp 32386 31424 32615
intro 32616
mp 32389 32522 32617
intro 32618
mp 32520 32521 32619
intro 32620
intro 32621
mp 32396 3968 31974
intro 32623
dne 32624
mp 31244 32622 32625
intro 32626
mp 32383 3968 3968
intro 32628
intro 32629
mp 32396 3968 32630
intro 32631
dne 32632
mp 32383 32627 32633
intro 32634
mp 32397 32635 3968
mp 32493 3968 32636
intro 32637
gen 32638
mp 32399 3968 32639
intro 32640
dne 32641
mp 32448 3968 32642
intro 32643
gen 32644
mp 32402 32403 32645
intro 32646
dne 32647
intro 32648
mp 993 3968 32004
intro 32650
dne 32651
mp 911 32649 32652
intro 32653
mp 991 3968 3968
intro 32655
intro 32656
mp 993 3968 32657
intro 32658
dne 32659
mp 991 32654 32660
intro 32661
mp 994 3968 3968
intro 32663
intro 32664
mp 996 3968 32665
intro 32666
dne 32667
mp 994 32662 32668
intro 32669
mp 996 3968 30560
intro 32671
dne 32672
mp 372 32670 32673
intro 32674
mp 997 32675 3968
mp 32395 3968 32676
intro 32677
gen 32678
mp 999 3968 32679
intro 32680
dne 32681
mp 32366 3968 32682
intro 32683
gen 32684
mp 1002 3968 32685
intro 32686
dne 32687
intro 32688
gen 32689
gen 32690
gen 32691
mp 1034 32340 32692
intro 32693
* 261 464
s 32695
= 7 32696
imp 32697 89
all 32698
imp 32699 89
* 1 32696
+ 32701 5
= 516 32702
imp 32703 89
all 32704
imp 32705 89
imp 32706 89
imp 32700 32707
imp 32708 89
imp 32709 89
all 32710
imp 963 89
all 32712
imp 32713 89
= 1106 300
imp 32715 89
all 32716
imp 32717 89
imp 32718 89
imp 298 32719
imp 32720 89
imp 32721 89
all 32722
imp 32723 89
all 32724
spec 457 377 3968
spec 32725 240 32726
spec 32714 5 32727
= 169 32696
imp 32729 89
all 32730
imp 32731 89
+ 32701 17
= 516 32733
imp 32734 89
all 32735
imp 32736 89
imp 32737 89
imp 32732 32738
imp 32739 89
* 238 516
s 32741
= 7 32742
imp 32743 89
all 32744
imp 32745 89
* 1 32742
+ 32747 5
= 954 32748
imp 32749 89
all 32750
imp 32751 89
imp 32752 89
imp 32746 32753
imp 32754 89
* 238 377
s 32756
= 169 32757
imp 32758 89
all 32759
imp 32760 89
* 1 32757
+ 32762 17
= 464 32763
imp 32764 89
all 32765
imp 32766 89
imp 32767 89
imp 32761 32768
imp 32769 89
= 7 32757
imp 32771 89
all 32772
imp 32773 89
+ 32762 5
= 464 32775
imp 32776 89
all 32777
imp 32778 89
imp 32779 89
imp 32774 32780
imp 32781 89
imp 32782 104
imp 32770 32783
* 241 464
s 32785
= 169 32786
imp 32787 89
all 32788
imp 32789 89
* 1 32786
+ 32791 17
= 516 32792
imp 32793 89
all 32794
imp 32795 89
imp 32796 89
imp 32790 32797
imp 32798 89
= 7 32786
imp 32800 89
all 32801
imp 32802 89
+ 32791 5
= 516 32804
imp 32805 89
all 32806
imp 32807 89
imp 32808 89
imp 32803 32809
imp 32810 89
imp 32811 104
imp 32799 32812
all 32813
* 261 516
s 32815
= 169 32816
imp 32817 89
all 32818
imp 32819 89
* 1 32816
+ 32821 17
= 954 32822
imp 32823 89
all 32824
imp 32825 89
imp 32826 89
imp 32820 32827
imp 32828 89
= 7 32816
imp 32830 89
all 32831
imp 32832 89
+ 32821 5
= 954 32834
imp 32835 89
all 32836
imp 32837 89
imp 32838 89
imp 32833 32839
imp 32840 89
imp 32841 104
imp 32829 32842
all 32843
all 32844
= 1106 329
imp 32846 89
all 32847
imp 32848 89
imp 32849 89
imp 327 32850
imp 32851 89
= 1106 341
imp 32853 89
all 32854
imp 32855 89
imp 32856 89
imp 340 32857
imp 32858 89
imp 32859 104
imp 32852 32860
all 32861
all 32862
all 32863
spec 354 240 3968
spec 32864 127 32865
spec 32845 17 32866
spec 32814 1 32867
spec 32784 5 32868
imp 32755 32782
imp 1810 32870
imp 915 31576
all 32872
spec 32873 17 3968
spec 32871 1 32874
mp 2144 32875 3968
mp 32709 32876 3968
mp 30280 32869 32877
mp 30448 32878 3968
subst 32755 1 5 32879 3968
mp 32740 3968 32880
intro 32881
gen 32882
mp 32711 32728 32883
intro 32884
dne 32885
intro 32886
intro 32887
intro 32888
gen 32889
gen 32890
gen 32891
gen 32892
gen 32893
gen 32894
gen 32895
mp 988 32694 32896
intro 32897
imp 692 651
imp 612 32899
all 32900
+ 240 17
+ 32902 1
= 32903 5
imp 32904 89
all 32905
imp 32906 89
imp 32907 89
imp 32901 32908
imp 32909 89
imp 32910 89
imp 612 32911
imp 32912 89
imp 32913 89
all 32914
+ 2004 1
= 32916 5
imp 32917 89
all 32918
imp 32919 89
imp 32920 89
imp 654 32921
imp 32922 89
imp 32923 89
imp 612 32924
imp 32925 89
imp 32926 89
all 32927
imp 32928 89
spec 664 113 3968
spec 32929 5 32930
imp 963 307
imp 515 32932
all 32933
all 32934
imp 32935 89
imp 586 32936
imp 32937 89
imp 32938 89
all 32939
imp 32940 89
imp 32941 89
all 32942
imp 32943 89
imp 930 883
imp 915 32945
all 32946
all 32947
imp 32948 89
all 32949
= 3317 5
imp 32951 89
all 32952
imp 32953 89
imp 18952 651
imp 612 32955
all 32956
= 1397 5
imp 32958 89
all 32959
imp 32960 89
imp 963 883
imp 515 32962
all 32963
all 32964
imp 32965 89
all 32966
imp 32967 89
imp 32961 32968
imp 32957 32969
imp 612 32970
imp 31575 883
imp 820 32972
all 32973
all 32974
imp 32975 89
all 32976
imp 32977 89
imp 30988 32978
imp 654 32979
imp 612 32980
all 32981
= 1328 828
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 826 32987
imp 32988 89
imp 32989 883
imp 820 32990
all 32991
all 32992
imp 32993 89
all 32994
imp 32995 89
imp 30326 32996
imp 654 32997
imp 612 32998
all 32999
all 33000
spec 896 127 3968
spec 33001 112 33002
spec 32982 17 33003
spec 32971 1 33004
mp 612 33005 3968
mp 32901 33006 3968
= 3317 32902
imp 33008 89
all 33009
imp 33010 89
= 1397 2004
imp 33012 89
all 33013
imp 33014 89
imp 32920 32961
imp 33015 33016
= 6998 17
imp 33018 89
all 33019
imp 33020 89
imp 108 30988
imp 33021 33022
all 33023
spec 125 127 3968
spec 33024 7275 33025
spec 33017 1 33026
= 7275 7275
spec 33009 5 3968
refl 7275
law 33030
mp 33028 33029 33031
intro 33032
mp 33011 33027 33033
mp 32907 33034 3968
mp 32954 33007 33035
imp 31575 307
imp 1197 33037
all 33038
all 33039
imp 33040 89
imp 25865 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
imp 33046 89
all 33047
imp 33048 89
= 239 31131
imp 33050 89
all 33051
imp 33052 89
* 1 31131
+ 33054 127
= 5 33055
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
imp 33053 33060
imp 33061 89
= 127 31233
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
imp 31231 33067
imp 33068 89
= 112 31233
imp 33070 89
all 33071
imp 33072 89
imp 33073 89
imp 31231 33074
imp 33075 89
imp 33069 33076
imp 515 33077
all 33078
all 33079
imp 33080 89
imp 33062 33081
imp 33082 89
imp 33083 89
all 33084
imp 18952 740
imp 612 33086
all 33087
= 8 377
imp 33089 89
all 33090
imp 33091 89
imp 33092 806
imp 612 33093
all 33094
s 18975
= 169 33096
imp 33097 89
all 33098
imp 33099 89
* 1 33096
+ 33101 17
= 5 33102
imp 33103 89
all 33104
imp 33105 89
imp 33106 89
imp 33100 33107
imp 33108 89
= 240 828
imp 33110 89
all 33111
imp 33112 89
imp 33113 89
imp 826 33114
imp 33115 89
imp 33116 842
imp 1197 33117
all 33118
all 33119
imp 33120 89
imp 33109 33121
imp 33122 89
imp 33123 89
all 33124
imp 33125 89
imp 647 33126
imp 33095 33127
imp 802 33128
imp 647 696
imp 612 33130
all 33131
= 5 30441
imp 33133 89
all 33134
imp 33135 89
imp 33136 89
imp 30440 33137
imp 33138 89
= 377 923
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
imp 921 33144
imp 33145 89
= 112 923
imp 33147 89
all 33148
imp 33149 89
imp 33150 89
imp 921 33151
imp 33152 89
imp 33146 33153
imp 820 33154
all 33155
all 33156
imp 33157 89
imp 33139 33158
imp 33159 89
imp 33160 89
all 33161
imp 33162 89
imp 692 33163
imp 33132 33164
imp 688 33165
all 33166
spec 858 1 3968
spec 857 5 33168
spec 33167 112 33169
spec 33129 17 33170
mp 608 33171 3968
mp 33088 33172 3968
= 32916 17
imp 33174 89
all 33175
imp 33176 89
= 113 2004
imp 33178 89
all 33179
imp 33180 89
= 128 20531
imp 33182 89
all 33183
imp 33184 89
+ 20531 1
= 33186 5
imp 33187 89
all 33188
imp 33189 89
imp 33190 868
imp 33185 33191
= 3317 17
imp 33193 89
all 33194
imp 33195 89
imp 108 32954
imp 33196 33197
all 33198
spec 125 17 3968
spec 33199 32902 33200
spec 33192 5 33201
+ 17 240
= 33203 32902
spec 33179 240 3968
spec 22137 240 22138
mp 33204 33205 33206
intro 33207
mp 33181 33202 33208
mp 33177 33209 3968
mp 117 33173 33210
imp 31598 307
imp 1162 33212
all 33213
all 33214
imp 33215 89
imp 3296 33216
imp 33217 89
imp 33218 89
all 33219
imp 33220 89
imp 33221 89
all 33222
imp 33223 89
spec 33222 1 3968
imp 963 33076
imp 515 33226
all 33227
all 33228
imp 33229 89
imp 33062 33230
imp 33231 89
spec 33044 17 3968
mp 33062 3968 3968
= 240 31507
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
imp 31505 33239
imp 33240 89
= 127 31507
imp 33242 89
all 33243
imp 33244 89
imp 33245 89
imp 31505 33246
imp 33247 89
imp 33241 33248
imp 24244 33249
= 240 923
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
imp 921 33255
imp 33256 89
imp 33146 33257
imp 1162 33258
all 33259
spec 33260 5 3968
spec 33250 1 33261
mp 515 33262 3968
* 261 954
s 33264
= 7 33265
imp 33266 89
all 33267
imp 33268 89
* 1 33265
+ 33270 5
= 1106 33271
imp 33272 89
all 33273
imp 33274 89
imp 33275 89
imp 33269 33276
imp 33277 89
imp 33278 33241
imp 24244 33279
imp 31598 33146
imp 1162 33281
all 33282
spec 33283 5 3968
spec 33280 1 33284
mp 515 33285 3968
mp 963 33286 3968
mp 33069 33263 33287
intro 33288
intro 33289
gen 33290
gen 33291
mp 33229 33234 33292
intro 33293
mp 33232 33233 33294
intro 33295
mp 33046 33225 33296
intro 33297
intro 33298
mp 33080 3968 3968
intro 33300
intro 33301
mp 33082 3968 33302
intro 33303
dne 33304
mp 33080 33299 33305
intro 33306
intro 33234
intro 33308
mp 33082 3968 33309
intro 33310
dne 33311
mp 33062 33307 33312
intro 33313
mp 33083 33314 3968
mp 33224 3968 33315
intro 33316
gen 33317
mp 33085 33211 33318
intro 33319
dne 33320
mp 33049 3968 33321
intro 33322
gen 33323
mp 32950 33036 33324
intro 33325
dne 33326
intro 33327
mp 32907 3968 3968
intro 33329
intro 33330
mp 32909 3968 33331
intro 33332
dne 33333
mp 32907 33328 33334
intro 33335
mp 32901 3968 3968
intro 33337
intro 33338
mp 32909 3968 33339
intro 33340
dne 33341
mp 32901 33336 33342
intro 33343
mp 32910 3968 3968
intro 33345
intro 33346
mp 32912 3968 33347
intro 33348
dne 33349
mp 32910 33344 33350
intro 33351
mp 612 3968 3968
intro 33353
intro 33354
mp 32912 3968 33355
intro 33356
dne 33357
mp 612 33352 33358
intro 33359
mp 32913 33360 3968
mp 32944 3968 33361
intro 33362
gen 33363
mp 32915 32931 33364
intro 33365
dne 33366
gen 33367
gen 33368
gen 33369
gen 33370
mp 947 32898 33371
intro 33372
= 169 127
imp 33374 89
all 33375
imp 33376 89
imp 930 33076
imp 33377 33378
all 33379
all 33380
imp 33381 89
all 33382
imp 33383 89
imp 647 33384
all 33385
spec 33385 5 3968
spec 92 5 3968
mp 25816 33387 33388
intro 33389
= 169 238
imp 33391 89
all 33392
imp 33393 89
imp 33394 33378
all 33395
all 33396
imp 33397 89
all 33398
imp 33399 89
imp 747 33400
imp 33385 33401
all 33402
imp 376 884
all 33404
all 33405
imp 33406 89
all 33407
imp 33408 89
imp 30730 33409
ind 33385
= 0 300
imp 33412 89
all 33413
imp 33414 89
imp 33415 89
imp 298 33416
imp 33417 89
imp 31240 33418
imp 376 33419
all 33420
all 33421
spec 33407 0 3968
mp 33422 33423 32199
intro 33424
intro 33425
mp 33410 33411 33426
mp 647 3968 3968
= 169 241
imp 33429 89
all 33430
imp 33431 89
imp 963 842
imp 33432 33433
all 33434
all 33435
imp 33436 89
all 33437
imp 33438 89
imp 31514 89
all 33440
imp 930 89
all 33442
imp 33443 89
= 954 300
imp 33445 89
all 33446
imp 33447 89
imp 33448 89
imp 298 33449
imp 33450 89
imp 33451 89
all 33452
imp 33453 89
all 33454
spec 457 240 3968
spec 33455 127 33456
spec 33444 5 33457
imp 31575 33153
imp 463 33459
all 33460
all 33461
imp 33462 89
all 33463
imp 33464 89
* 238 240
s 33466
= 169 33467
imp 33468 89
all 33469
imp 33470 89
* 1 33467
+ 33472 17
= 5 33473
imp 33474 89
all 33475
imp 33476 89
imp 33477 89
imp 33471 33478
imp 33479 89
imp 33257 33153
imp 915 33481
all 33482
all 33483
imp 33484 89
imp 33480 33485
imp 33486 89
imp 33487 89
all 33488
= 430 240
imp 33490 89
all 33491
imp 33492 89
= 59 377
imp 33494 89
all 33495
imp 33496 89
imp 18952 33497
imp 612 33498
all 33499
* 241 377
s 33501
= 169 33502
imp 33503 89
all 33504
imp 33505 89
* 1 33502
+ 33507 17
= 5 33508
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
imp 33506 33513
imp 33514 89
= 377 956
imp 33516 89
all 33517
imp 33518 89
imp 33519 89
imp 953 33520
imp 33521 89
= 112 956
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
imp 953 33527
imp 33528 89
imp 33522 33529
imp 515 33530
all 33531
all 33532
imp 33533 89
imp 33515 33534
imp 33535 89
imp 33536 89
all 33537
imp 33538 89
imp 18952 33539
imp 33500 33540
imp 33493 33541
= 430 377
imp 33543 89
all 33544
imp 33545 89
= 59 464
imp 33547 89
all 33548
imp 33549 89
imp 647 33550
imp 612 33551
all 33552
= 5 32733
imp 33554 89
all 33555
imp 33556 89
imp 33557 89
imp 32732 33558
imp 33559 89
= 464 31568
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
imp 31566 33565
imp 33566 89
= 112 31568
imp 33568 89
all 33569
imp 33570 89
imp 33571 89
imp 31566 33572
imp 33573 89
imp 33567 33574
imp 820 33575
all 33576
all 33577
imp 33578 89
imp 33560 33579
imp 33580 89
imp 33581 89
all 33582
imp 33583 89
imp 33092 33584
imp 33553 33585
imp 33546 33586
all 33587
= 516 828
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
imp 826 33593
imp 33594 89
imp 33595 842
imp 820 33596
all 33597
all 33598
imp 33599 89
imp 816 33600
imp 33601 89
imp 33602 89
all 33603
imp 33604 89
imp 647 33605
imp 809 33606
imp 802 33607
all 33608
all 33609
spec 858 5 3968
spec 33610 112 33611
spec 33588 17 33612
spec 33542 1 33613
mp 688 33614 3968
= 8 464
imp 33616 89
all 33617
imp 33618 89
imp 33619 33497
imp 612 33620
spec 33621 1 3968
mp 612 33622 3968
imp 32954 108
imp 24565 33624
spec 125 1 3968
spec 124 112 33626
spec 33625 240 33627
mp 692 33628 3968
mp 23180 33629 3968
mp 33092 33623 33630
intro 33631
intro 33632
gen 33633
mp 699 33615 33634
= 6998 127
imp 33636 89
all 33637
imp 33638 89
imp 30326 108
imp 31715 33640
spec 124 377 33626
spec 33641 112 33642
* 238 464
s 33644
= 7 33645
imp 33646 89
all 33647
imp 33648 89
* 1 33645
+ 33650 5
= 516 33651
imp 33652 89
all 33653
imp 33654 89
imp 33655 89
imp 33649 33656
imp 33657 89
= 8 516
imp 33659 89
all 33660
imp 33661 89
imp 33658 33662
= 8 954
imp 33664 89
all 33665
imp 33666 89
imp 963 33667
all 33668
= 8 1106
imp 33670 89
all 33671
imp 33672 89
imp 32721 33673
all 33674
all 33675
spec 863 377 3968
spec 33676 240 33677
spec 33669 17 33678
spec 33663 1 33679
mp 31514 33680 3968
mp 33619 33643 33681
mp 33639 33682 3968
mp 692 33635 33683
imp 31598 33529
imp 12296 33685
all 33686
all 33687
imp 33688 89
all 33689
imp 33690 89
spec 33689 1 3968
= 5 240
imp 33693 89
= 401 464
imp 33695 89
all 33696
imp 33697 89
= 377 32834
imp 33699 89
all 33700
imp 33701 89
imp 33702 89
imp 32833 33703
imp 33704 89
= 127 32834
imp 33706 89
all 33707
imp 33708 89
imp 33709 89
imp 32833 33710
imp 33711 89
imp 33705 33712
imp 33698 33713
= 240 31568
imp 33715 89
all 33716
imp 33717 89
imp 33718 89
imp 31566 33719
imp 33720 89
imp 33567 33721
imp 1197 33722
all 33723
spec 33724 5 3968
spec 33714 1 33725
mp 915 33726 3968
* 261 1106
s 33728
= 7 33729
imp 33730 89
all 33731
imp 33732 89
* 1 33729
+ 33734 5
= 1328 33735
imp 33736 89
all 33737
imp 33738 89
imp 33739 89
imp 33733 33740
imp 33741 89
imp 33742 33705
imp 33698 33743
imp 31622 33567
imp 1197 33745
all 33746
spec 33747 5 3968
spec 33744 1 33748
mp 915 33749 3968
mp 31575 33750 3968
mp 33257 33727 33751
intro 33752
spec 31718 240 31719
spec 31725 240 31726
mp 463 33755 3968
mp 21971 33754 33756
mp 33694 33757 3968
mp 915 33753 33758
mp 33153 3968 33759
intro 33760
* 6 516
s 33762
= 169 33763
imp 33764 89
all 33765
imp 33766 89
* 1 33763
+ 33768 17
= 127 33769
imp 33770 89
all 33771
imp 33772 89
imp 33773 89
imp 33767 33774
imp 33775 89
subst 9306 5 240 3968 9355
* 459 954
s 33778
= 7 33779
imp 33780 89
all 33781
imp 33782 89
* 1 33779
+ 33784 5
= 1106 33785
imp 33786 89
all 33787
imp 33788 89
imp 33789 89
imp 33783 33790
imp 33791 89
* 1166 516
s 33793
= 7 33794
imp 33795 89
all 33796
imp 33797 89
* 1 33794
+ 33799 5
= 127 33800
imp 33801 89
all 33802
imp 33803 89
imp 33804 89
imp 33798 33805
imp 33806 89
= 239 33779
imp 33808 89
all 33809
imp 33810 89
+ 33784 127
= 1106 33812
imp 33813 89
all 33814
imp 33815 89
imp 33816 89
imp 33811 33817
imp 33818 89
* 1166 1106
s 33820
= 1130 33821
imp 33822 89
all 33823
imp 33824 89
* 1 33821
+ 33826 240
= 1328 33827
imp 33828 89
all 33829
imp 33830 89
imp 33831 89
imp 33825 33832
imp 33833 89
= 7 33821
imp 33835 89
all 33836
imp 33837 89
+ 33826 5
= 1328 33839
imp 33840 89
all 33841
imp 33842 89
imp 33843 89
imp 33838 33844
imp 33845 89
imp 33846 26110
imp 33834 33847
* 1131 1328
s 33849
= 169 33850
imp 33851 89
all 33852
imp 33853 89
* 1 33850
+ 33855 17
= 1449 33856
imp 33857 89
all 33858
imp 33859 89
imp 33860 89
imp 33854 33861
imp 33862 89
= 7 33850
imp 33864 89
all 33865
imp 33866 89
+ 33855 5
= 1449 33868
imp 33869 89
all 33870
imp 33871 89
imp 33872 89
imp 33867 33873
imp 33874 89
imp 33875 104
imp 33863 33876
all 33877
* 261 1449
s 33879
= 169 33880
imp 33881 89
all 33882
imp 33883 89
* 1 33880
+ 33885 17
= 1412 33886
imp 33887 89
all 33888
imp 33889 89
imp 33890 89
imp 33884 33891
imp 33892 89
= 7 33880
imp 33894 89
all 33895
imp 33896 89
+ 33885 5
= 1412 33898
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 33897 33903
imp 33904 89
imp 33905 104
imp 33893 33906
all 33907
all 33908
= 1441 329
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
imp 327 33914
imp 33915 89
= 1441 341
imp 33917 89
all 33918
imp 33919 89
imp 33920 89
imp 340 33921
imp 33922 89
imp 33923 104
imp 33916 33924
all 33925
all 33926
all 33927
spec 354 954 3968
spec 33928 516 33929
spec 33909 240 33930
spec 33878 112 33931
spec 33848 1 33932
mp 33819 33933 3968
mp 33792 33934 3968
subst 33807 112 1 33935 3968
intro 33936
* 6 1106
s 33938
= 169 33939
imp 33940 89
all 33941
imp 33942 89
* 1 33939
+ 33944 17
= 1328 33945
imp 33946 89
all 33947
imp 33948 89
imp 33949 89
imp 33943 33950
imp 33951 89
subst 29624 240 5 33777 29685
subst 33952 5 240 33953 3968
mp 33792 33937 33954
subst 33776 240 5 33777 33955
mp 33153 3968 33956
intro 33957
mp 33694 33761 33958
intro 33959
dne 33960
intro 33961
intro 33962
gen 33963
gen 33964
mp 33462 33692 33965
intro 33966
intro 33967
mp 33484 3968 3968
intro 33969
intro 33970
mp 33486 3968 33971
intro 33972
dne 33973
mp 33484 33968 33974
intro 33975
mp 33480 3968 3968
intro 33977
intro 33978
mp 33486 3968 33979
intro 33980
dne 33981
mp 33480 33976 33982
intro 33983
mp 33487 33984 3968
mp 33691 3968 33985
intro 33986
gen 33987
mp 33489 33684 33988
intro 33989
dne 33990
mp 33465 3968 33991
intro 33992
gen 33993
mp 33441 33458 33994
intro 33995
dne 33996
mp 33439 3968 33997
intro 33998
gen 33999
mp 33383 33428 34000
intro 34001
dne 34002
intro 34003
= 25 168
imp 34005 89
all 34006
imp 34007 89
imp 186 108
imp 34008 34009
spec 124 193 33626
spec 34010 17 34011
spec 102 1 3968
mp 102 34012 34013
mp 747 34014 3968
mp 647 34004 34015
intro 34016
intro 34017
gen 34018
mp 33403 33427 34019
mp 33386 33390 34020
intro 34021
intro 34022
intro 34023
gen 34024
gen 34025
gen 34026
gen 34027
mp 897 33373 34028
intro 34029
mp 304 3968 3968
intro 34031
intro 34032
mp 306 3968 34033
intro 34034
dne 34035
+ 5 299
= 34037 127
spec 24563 299 3968
* 5 323
+ 17 34040
= 34041 1
subst 29689 127 300 3968 29799
= 25 42
spec 15 5 3968
spec 34044 299 34045
subst 34042 300 127 34043 34046
mp 34038 34039 34047
intro 34048
mp 24565 3968 34049
intro 34050
gen 34051
mp 303 34036 34052
intro 34053
dne 34054
intro 34055
gen 34056
gen 34057
gen 34058
gen 34059
mp 864 34030 34060
intro 34061
* 6 240
s 34063
* 34064 1
* 33467 17
s 34066
= 34065 34067
imp 34068 89
all 34069
imp 34070 89
imp 25643 34071
all 34072
imp 34073 89
all 34074
imp 204 696
imp 612 34076
all 34077
* 6 377
s 34079
* 34080 1
* 31501 17
s 34082
= 34081 34083
imp 34084 89
all 34085
imp 34086 89
imp 747 34087
all 34088
imp 34089 89
all 34090
imp 34091 89
imp 34078 34092
imp 688 34093
spec 764 17 3968
spec 34094 5 34095
mp 802 34096 3968
mp 809 34097 3968
= 401 33467
imp 34099 89
all 34100
imp 34101 89
+ 33472 112
= 5 34103
imp 34104 89
all 34105
imp 34106 89
imp 34107 89
imp 34102 34108
imp 34109 89
imp 930 33153
imp 915 34111
all 34112
all 34113
imp 34114 89
imp 34110 34115
imp 34116 89
imp 34117 89
all 34118
imp 34119 89
* 323 5
s 34121
* 322 240
+ 34123 17
* 34122 34124
+ 240 34125
= 34126 329
imp 34127 89
all 34128
imp 34129 89
imp 34130 89
imp 327 34131
imp 34132 89
* 33502 112
s 34134
* 33501 464
+ 34136 127
* 34135 34137
+ 464 34138
= 34139 828
imp 34140 89
all 34141
imp 34142 89
imp 34143 89
imp 826 34144
imp 34145 89
imp 835 34146
imp 820 34147
all 34148
all 34149
imp 34150 89
imp 34133 34151
imp 34152 89
s 308
* 293 127
+ 34155 5
* 34154 34156
+ 127 34157
spec 34118 34158 3968
= 25 322
imp 34160 89
all 34161
imp 34162 89
imp 121 31724
spec 175 5 3968
spec 34164 293 34165
= 128 322
imp 34167 89
all 34168
imp 34169 89
imp 32954 121
imp 23149 34171
spec 6665 112 6667
spec 34172 293 34173
mp 2326 34174 3968
+ 7660 1
= 34176 322
imp 34177 89
all 34178
imp 34179 89
= 128 7660
imp 34181 89
all 34182
imp 34183 89
= 3317 7662
imp 34185 89
all 34186
imp 34187 89
+ 7662 1
= 34189 5
imp 34190 89
all 34191
imp 34192 89
imp 34193 32954
imp 34188 34194
= 1397 17
imp 34196 89
all 34197
imp 34198 89
imp 108 32961
imp 34199 34200
all 34201
spec 125 112 3968
spec 34202 7305 34203
spec 34195 293 34204
= 112 7305
imp 26110 32954
spec 110 112 3968
spec 34207 7305 34208
= 1 7660
refl 7305
law 34211
subst 34210 7305 112 17883 34212
mp 34206 34209 34213
mp 34184 34205 34214
= 34189 246
imp 34216 89
all 34217
imp 34218 89
imp 32954 34219
imp 26343 34220
= 430 241
imp 34222 89
all 34223
imp 34224 89
+ 7302 1
= 34226 536
imp 34227 89
all 34228
imp 34229 89
imp 108 34230
imp 34225 34231
all 34232
= 34226 148
imp 34234 89
all 34235
imp 34236 89
imp 108 34237
imp 802 34238
all 34239
all 34240
spec 157 51 3968
spec 34241 168 34242
spec 34233 112 34243
spec 34221 112 34244
mp 26339 34245 26352
spec 92 112 3968
mp 25476 34246 34247
mp 34180 34215 34248
mp 34170 34175 34249
mp 34163 34166 34250
mp 327 3968 34251
* 1 34156
+ 34253 127
* 34254 294
+ 34255 5
= 34158 34256
spec 34128 34254 3968
s 779
* 34259 34124
+ 240 34260
* 1 34124
+ 34262 240
* 34263 323
+ 34264 17
= 34261 34265
* 33467 1
s 34267
* 33466 377
+ 34269 5
* 34268 34270
+ 377 34271
* 1 34270
+ 34273 377
* 34274 33467
+ 34275 5
= 34272 34276
all 34277
* 33502 1
s 34279
* 33501 17
+ 34281 5
* 34280 34282
+ 17 34283
* 1 34282
+ 34285 17
* 34286 33502
+ 34287 5
= 34284 34288
all 34289
all 34290
spec 777 293 3968
spec 34291 127 34292
spec 34278 5 34293
spec 34266 1 34294
mp 34257 34258 34295
intro 34296
mp 34130 34252 34297
intro 34298
mp 34133 3968 34299
* 822 1
= 34301 34138
imp 34302 89
all 34303
imp 34304 89
* 32696 1
= 34306 5
imp 34307 89
all 34308
imp 34309 89
= 21848 32733
imp 34311 89
all 34312
imp 34313 89
imp 34314 89
imp 32732 34315
imp 34316 89
imp 34310 34317
imp 32740 34318
+ 34269 112
* 34067 34320
= 169 32742
imp 34322 89
all 34323
imp 34324 89
+ 32747 17
= 954 34326
imp 34327 89
all 34328
imp 34329 89
imp 34330 89
imp 34325 34331
imp 34332 89
* 32742 1
= 34334 5
imp 34335 89
all 34336
imp 34337 89
+ 954 5
= 34339 34326
imp 34340 89
all 34341
imp 34342 89
imp 34343 89
imp 34325 34344
imp 34345 89
imp 34338 34346
imp 34333 34347
all 34348
= 169 33265
imp 34350 89
all 34351
imp 34352 89
+ 33270 17
= 1106 34354
imp 34355 89
all 34356
imp 34357 89
imp 34358 89
imp 34353 34359
imp 34360 89
* 33265 1
= 34362 5
imp 34363 89
all 34364
imp 34365 89
+ 1106 5
= 34367 34354
imp 34368 89
all 34369
imp 34370 89
imp 34371 89
imp 34353 34372
imp 34373 89
imp 34366 34374
imp 34361 34375
all 34376
all 34377
= 1328 329
imp 34379 89
all 34380
imp 34381 89
imp 34382 89
imp 327 34383
imp 34384 89
+ 1328 5
= 34386 329
imp 34387 89
all 34388
imp 34389 89
imp 34390 89
imp 327 34391
imp 34392 89
imp 783 34393
imp 34385 34394
all 34395
all 34396
all 34397
spec 797 377 3968
spec 34398 240 34399
spec 34378 5 34400
spec 34349 1 34401
spec 34319 34321 34402
mp 835 34403 3968
= 34301 34135
imp 34405 89
all 34406
imp 34407 89
* 459 464
s 34409
* 34410 127
s 34411
= 34306 34412
imp 34413 89
all 34414
imp 34415 89
* 34412 5
= 34306 34417
imp 34418 89
all 34419
imp 34420 89
imp 34416 34421
= 34334 17
imp 34423 89
all 34424
imp 34425 89
= 34334 69
imp 34427 89
all 34428
imp 34429 89
imp 34426 34430
all 34431
spec 632 34064 3968
spec 34432 34067 34433
spec 34422 34320 34434
= 7 377
imp 34436 89
all 34437
imp 34438 89
* 6 464
s 34440
* 34441 1
= 34442 34412
imp 34443 89
all 34444
imp 34445 89
imp 34439 34446
spec 34447 5 3968
mp 820 34448 3968
mp 34408 34435 34449
mp 34305 34404 34450
intro 34451
intro 34452
gen 34453
gen 34454
mp 34150 34300 34455
intro 34456
mp 34153 34159 34457
intro 34458
mp 34120 3968 34459
intro 34460
gen 34461
mp 34075 34098 34462
intro 34463
dne 34464
intro 34465
intro 34466
intro 34467
gen 34468
gen 34469
gen 34470
gen 34471
mp 859 34062 34472
intro 34473
mp 327 3968 3968
intro 34475
intro 34476
mp 335 3968 34477
intro 34478
dne 34479
mp 327 3968 34480
mp 333 3968 3968
intro 34482
intro 34483
mp 335 3968 34484
intro 34485
dne 34486
+ 377 17
= 34488 34103
imp 34489 89
all 34490
imp 34491 89
= 34267 17
imp 34493 89
all 34494
+ 33507 127
= 1700 34496
imp 34497 89
all 34498
imp 34499 89
* 8 33467
+ 34501 112
= 34488 34502
spec 34498 8 3968
* 18 33502
+ 34505 127
= 22136 34506
* 5 33467
+ 34508 112
subst 29511 377 34509 3968 29620
* 17 33502
+ 34511 127
+ 34512 1
= 34513 34506
* 33502 5
= 1 34515
refl 34267
law 34517
subst 34516 34267 17 3968 34518
subst 18730 17 34267 34519 18926
+ 34512 34515
= 34521 1
* 1 27734
+ 1035 112
+ 27735 34524
+ 5 34525
+ 7499 34526
+ 34523 34527
+ 1 34528
= 1 34506
= 34506 1
+ 27735 1035
+ 5 34532
+ 7499 34533
+ 34523 34534
+ 1 34535
+ 34536 112
+ 27754 9036
+ 17 34538
+ 378 34539
+ 28913 34540
+ 5 34541
+ 34542 127
= 34543 1
+ 34535 112
+ 1 34545
+ 34541 127
+ 5 34547
= 34548 8
= 34547 1
+ 34534 112
+ 34523 34551
+ 34540 127
+ 28913 34553
+ 28913 1
= 34554 34555
= 34553 1
+ 34533 112
+ 7499 34558
+ 34539 127
+ 378 34560
+ 378 1
= 34561 34562
= 34560 1
+ 34532 112
+ 5 34565
+ 34538 127
+ 17 34567
= 34568 25
+ 34538 1
+ 27754 9038
= 34570 34571
+ 27885 5
+ 34573 1
+ 27885 8
= 34574 34575
all 34576
spec 23 27735 3968
spec 34577 1035 34578
spec 34572 112 34579
refl 34566
law 34581
subst 34569 34565 34525 34580 34582
+ 34539 1
+ 17 34570
= 34584 34585
spec 18019 34532 18020
spec 34586 112 34587
subst 34564 34566 34526 34583 34588
refl 34559
law 34590
subst 34563 34558 34526 34589 34591
+ 34540 1
+ 378 34584
= 34593 34594
+ 19135 5
+ 34596 1
+ 19135 8
= 34597 34598
all 34599
spec 23 7499 3968
spec 34600 34533 34601
spec 34595 112 34602
subst 34557 34559 34527 34592 34603
refl 34552
law 34605
subst 34556 34551 34527 34604 34606
+ 34541 1
+ 28913 34593
= 34608 34609
+ 28920 5
+ 34611 1
+ 28920 8
= 34612 34613
all 34614
spec 23 34523 3968
spec 34615 34534 34616
spec 34610 112 34617
subst 34550 34552 34528 34607 34618
refl 34546
law 34620
subst 34549 34545 34528 34619 34621
+ 34542 1
+ 5 34608
= 34623 34624
spec 22 34535 9050
spec 34625 112 34626
subst 34544 34546 34529 34622 34627
= 34506 14416
= 34505 1
+ 27734 240
+ 51 34631
* 13 34632
+ 5 17
+ 27727 377
+ 51 34635
* 34634 34636
= 34637 1
+ 34523 7499
+ 1 34639
+ 34640 34533
+ 28913 378
+ 5 34642
+ 34643 34539
= 34644 1
+ 34639 34533
+ 1 34646
+ 34642 34539
+ 5 34648
= 34649 8
+ 34642 1
+ 28913 34562
= 34651 34652
spec 34615 7499 34616
spec 34653 34533 34654
refl 34647
law 34656
subst 34650 34646 34535 34655 34657
+ 34643 1
+ 5 34651
= 34659 34660
spec 22 34639 9050
spec 34661 34533 34662
subst 34645 34647 34536 34658 34663
* 1 34632
* 5 34632
+ 34665 34666
* 5 34636
* 17 34636
+ 34668 34669
= 34670 1
+ 34640 34666
+ 34643 34669
= 34673 34659
= 34669 1
* 5 34631
+ 18601 34676
* 17 34635
+ 15206 34678
= 34679 1
+ 5 34676
+ 17 34678
= 34682 25
+ 27727 1
* 17 34684
+ 27754 70
= 34685 34686
spec 28864 27734 28865
spec 34687 240 34688
refl 34681
law 34690
subst 34683 34676 34532 34689 34691
+ 1 34678
= 34679 34693
spec 53 5 3968
refl 34677
law 34696
subst 34694 18601 5 34695 34697
subst 34680 34681 34533 34692 34698
* 17 430
+ 15206 70
= 34700 34701
spec 28864 51 28865
spec 34702 34631 34703
subst 34675 34677 34533 34699 34704
refl 34672
law 34706
subst 34674 34666 34533 34705 34707
+ 1 34669
= 34670 34709
= 34668 1
* 1 34631
+ 52 34712
* 5 34635
+ 18601 34714
= 34715 1
+ 1 34712
+ 5 34714
= 34718 8
* 5 34684
+ 28913 59
= 34720 34721
spec 73 27734 18612
spec 34722 240 34723
refl 34717
law 34725
subst 34719 34712 34639 34724 34726
+ 1 34714
= 34715 34728
refl 34713
law 34730
subst 34729 52 1 18605 34731
subst 34716 34717 34640 34727 34732
spec 18611 34631 18613
subst 34711 34713 34640 34733 34734
refl 34667
law 34736
subst 34710 34665 34640 34735 34737
subst 34671 34672 34641 34708 34738
* 34634 1
+ 59 70
= 34740 34741
spec 80 1 3968
spec 79 5 34743
spec 34742 34632 34744
subst 34638 34667 34641 34739 34745
subst 34638 34641 34536 34664 34746
* 13 33467
* 34634 33502
= 34749 34740
= 33502 1
+ 34631 51
+ 34635 51
= 34753 1
+ 27734 3803
+ 27727 430
+ 51 34684
= 34756 34757
+ 27756 8
+ 27756 1
+ 5 34760
= 34759 34761
all 34762
spec 34 27734 3968
spec 34763 51 34764
spec 34758 240 34765
+ 27734 5087
+ 27727 2448
= 34768 34684
refl 34767
law 34770
subst 34769 5087 3803 27000 34771
+ 34635 1
+ 27727 1397
= 34773 34774
+ 27756 5
+ 34776 1
= 34777 34759
all 34778
spec 23 27734 3968
spec 34779 240 34780
spec 34775 51 34781
subst 34754 34767 34755 34772 34782
subst 34754 34755 34632 34766 34783
s 34631
= 1 34753
+ 34631 0
s 34787
+ 34635 0
s 34789
= 34790 193
add0 34631
law 34792
refl 34788
law 34794
subst 34791 34787 34631 34793 34795
addS 34631 0
law 34797
subst 34754 34788 34785 34796 34798
refl 34752
law 34800
subst 34786 34752 34785 34799 34801
= 33502 193
= 33501 1
* 3998 240
* 3803 377
= 34806 1
+ 240 27734
spec 23546 27734 23547
+ 7662 27734
+ 21868 27727
+ 1 27727
= 34811 34812
spec 56 240 3968
refl 34810
law 34815
subst 34813 7662 240 34814 34816
spec 9124 240 9125
subst 34807 34810 34808 34817 34818
subst 34807 34808 34631 34809 34819
= 33501 19165
refl 33466
law 34822
subst 34821 238 3998 5106 34823
subst 34804 34805 34631 34820 34824
refl 33467
law 34826
subst 34803 33466 34631 34825 34827
subst 34751 34785 34752 34802 34828
subst 34751 34752 34632 34784 34829
refl 34748
law 34831
subst 34750 33467 34632 34830 34832
= 34505 33507
spec 34044 1 34045
refl 34501
law 34836
subst 34834 8 13 34835 34837
subst 34630 34748 34633 34833 34838
subst 34630 34633 34536 34747 34839
refl 34502
law 34841
subst 34629 34501 34536 34840 34842
subst 34531 34537 34529 34628 34843
subst 34530 34502 34529 34844 34842
+ 34526 34640
+ 9036 127
+ 27754 34847
+ 17 34848
+ 34849 34643
= 34850 1
+ 7499 34525
+ 34523 34852
+ 1 34853
+ 5 34854
+ 378 34848
+ 28913 34856
+ 5 34857
+ 17 34858
= 34859 1
+ 5 34853
+ 1 34861
+ 17 34857
+ 5 34863
= 34864 8
= 34863 1
+ 5 34852
+ 34523 34867
+ 17 34856
+ 28913 34869
= 34870 34555
+ 17 34562
+ 378 25
= 34872 34873
+ 5 113
= 18017 34875
all 34876
spec 34 5 3968
spec 34877 7499 34878
spec 34874 34525 34879
refl 34868
law 34881
subst 34871 34867 34527 34880 34882
+ 17 34555
+ 28913 25
= 34884 34885
spec 34877 34523 34878
spec 34886 34852 34887
subst 34866 34868 34528 34883 34888
refl 34862
law 34890
subst 34865 34861 34528 34889 34891
spec 34877 1 34878
spec 32 34853 34893
subst 34860 34862 34529 34892 34894
+ 34525 34640
+ 5 34896
+ 34848 34643
+ 17 34898
= 34899 25
= 34898 1
+ 7499 34524
+ 34523 34902
+ 1 34903
+ 27735 34904
+ 378 34847
+ 28913 34906
+ 5 34907
+ 27754 34908
= 34909 1
+ 27735 34903
+ 1 34911
+ 27754 34907
+ 5 34913
= 34914 8
= 34913 1
+ 27735 34902
+ 34523 34917
+ 27754 34906
+ 28913 34919
= 34920 34555
+ 27754 34562
+ 27754 1
+ 378 34923
= 34922 34924
+ 27885 1
+ 5 34926
= 34575 34927
all 34928
spec 34 27735 3968
spec 34929 7499 34930
spec 34925 34524 34931
refl 34918
law 34933
subst 34921 34917 34852 34932 34934
+ 27754 34555
+ 28913 34923
= 34936 34937
spec 34929 34523 34930
spec 34938 34902 34939
subst 34916 34918 34853 34935 34940
refl 34912
law 34942
subst 34915 34911 34853 34941 34943
+ 27754 8
+ 5 34923
= 34945 34946
spec 34929 1 34930
spec 34947 34903 34948
subst 34910 34912 34854 34944 34949
+ 34524 34640
+ 27735 34951
+ 34847 34643
+ 27754 34953
= 34954 34923
= 34953 1
+ 7499 112
+ 34523 34957
+ 1 34958
+ 1035 34959
+ 378 127
+ 28913 34961
+ 5 34962
+ 9036 34963
= 34964 1
+ 1035 34958
+ 1 34966
+ 9036 34962
+ 5 34968
= 34969 8
= 34968 1
+ 1035 34957
+ 34523 34972
+ 9036 34961
+ 28913 34974
= 34975 34555
+ 9036 34562
+ 378 9038
= 34977 34978
+ 12393 8
+ 5 27230
= 34980 34981
all 34982
spec 34 1035 3968
spec 34983 7499 34984
spec 34979 112 34985
refl 34973
law 34987
subst 34976 34972 34902 34986 34988
+ 9036 34555
+ 28913 9038
= 34990 34991
spec 34983 34523 34984
spec 34992 34957 34993
subst 34971 34973 34903 34989 34994
refl 34967
law 34996
subst 34970 34966 34903 34995 34997
spec 34983 1 34984
spec 9040 34958 34999
subst 34965 34967 34904 34998 35000
+ 112 34640
+ 1035 35002
+ 127 34643
+ 9036 35004
= 35005 9038
= 35004 1
+ 112 34639
+ 1 35008
+ 127 34642
+ 5 35010
= 35011 8
= 35010 1
+ 112 7499
+ 34523 35014
+ 127 378
+ 28913 35016
= 35017 34555
spec 14417 7499 14418
refl 35015
law 35020
subst 35018 35014 34957 35019 35021
+ 127 34555
+ 28913 128
= 35023 35024
spec 17838 34523 17839
spec 35025 7499 35026
subst 35013 35015 34958 35022 35027
refl 35009
law 35029
subst 35012 35008 34958 35028 35030
spec 17838 1 17839
spec 22867 34639 35032
subst 35007 35009 34959 35031 35033
refl 35003
law 35035
subst 35006 35002 34959 35034 35036
+ 34847 1
+ 9036 128
= 35038 35039
+ 12393 5
+ 35041 1
= 35042 34980
all 35043
spec 23 1035 3968
spec 35044 112 35045
spec 35040 34640 35046
subst 34956 35003 34960 35037 35047
subst 34956 34960 34904 35001 35048
refl 34952
law 35050
subst 34955 34951 34904 35049 35051
+ 34848 1
+ 27754 35038
= 35053 35054
spec 34577 34524 34578
spec 35055 34640 35056
subst 34901 34952 34905 35052 35057
subst 34901 34905 34854 34950 35058
refl 34897
law 35060
subst 34900 34896 34854 35059 35061
+ 34849 1
+ 17 35053
= 35063 35064
spec 18019 34525 18020
spec 35065 34640 35066
subst 34851 34897 34855 35062 35067
subst 34851 34855 34529 34895 35068
+ 34526 34267
+ 34849 34515
= 35071 35063
= 34515 1
* 34632 1
* 34636 5
= 35075 1
* 34631 1
+ 55 35077
* 34635 5
+ 358 35079
= 35080 1
+ 1 35077
+ 5 35079
= 35083 8
= 35079 1
* 27734 1
+ 35086 7498
* 27727 5
+ 35088 21760
= 35089 1
+ 34523 7498
+ 28913 21760
= 35092 34555
refl 35091
law 35094
subst 35093 7498 7499 28261 35095
= 35089 28878
= 35088 1
* 127 7499
* 240 378
= 35100 1
* 9013 240
* 1035 1
* 5 7498
= 35103 35104
spec 85 127 23788
spec 35105 240 35106
* 9104 240
* 9106 377
= 35109 19165
refl 35108
law 35111
subst 35110 9104 9013 9112 35112
= 1 35109
spec 28598 1 28599
spec 28209 240 35115
subst 35114 35108 35099 35116 35112
subst 35101 35108 35102 35113 35117
subst 35101 35102 34523 35107 35118
* 127 7498
* 240 21760
= 35121 7498
refl 35120
law 35123
subst 35122 7498 7499 28261 35124
spec 29080 1 29081
subst 35098 35120 35099 35125 35126
subst 35098 35099 34523 35119 35127
refl 35087
law 35129
subst 35097 35086 34523 35128 35130
subst 35090 35091 34639 35096 35131
* 34635 1
+ 29078 7517
= 35133 35134
* 34776 1
+ 29104 59
= 35136 35137
all 35138
spec 80 27734 3968
spec 35139 240 35140
spec 35135 1 35141
subst 35085 35087 34639 35132 35142
refl 35082
law 35144
subst 35084 35077 34639 35143 35145
+ 1 35079
= 35080 35147
refl 35078
law 35149
subst 35148 55 1 9077 35150
subst 35081 35082 34640 35146 35151
* 34636 1
+ 55 35133
= 35153 35154
spec 7433 34631 7434
spec 35155 1 35156
subst 35076 35078 34640 35152 35157
= 34515 64
subst 35159 33467 34632 34830 34518
subst 35073 35074 34640 35158 35160
refl 35070
law 35162
subst 35072 34267 34640 35161 35163
+ 1 34515
= 34521 35165
= 34512 1
= 34512 14416
= 34511 1
= 34511 70
refl 34508
law 35171
subst 35170 33467 34632 34830 35172
subst 35169 34666 34533 34705 35173
refl 34509
law 35175
subst 35168 34508 34533 35174 35176
subst 35167 34558 34526 34589 35177
+ 34509 34267
refl 35179
law 35180
subst 35166 34509 34526 35178 35181
subst 34522 35070 34846 35164 35182
subst 34522 34846 34529 35069 35183
subst 34522 34529 34502 34845 35184
subst 34514 34267 17 34520 35185
subst 34507 34509 377 34510 35186
mp 34503 34504 35187
intro 35188
mp 34500 3968 35189
intro 35190
gen 35191
mp 34495 3968 35192
intro 35193
dne 35194
mp 34492 3968 35195
intro 35196
gen 35197
mp 332 34487 35198
intro 35199
dne 35200
mp 788 34481 35201
intro 35202
intro 35203
intro 35204
gen 35205
gen 35206
gen 35207
gen 35208
gen 35209
mp 798 34474 35210
intro 35211
+ 29504 17
* 898 35213
+ 112 35214
= 35215 1
* 1 19119
* 112 112
* 17 35218
* 1 35219
+ 17 19119
+ 5 35221
+ 35220 35222
+ 35217 35223
+ 23781 35224
+ 64 35225
* 5 35213
+ 35227 112
* 35228 238
+ 35229 17
= 1 35230
= 35230 1
+ 35220 35221
+ 35217 35233
+ 23781 35234
+ 64 35235
+ 35236 5
* 5 19454
* 127 127
* 112 35239
* 5 35240
+ 112 19454
+ 35241 35242
+ 35238 35243
+ 27763 35244
+ 10092 35245
+ 35246 17
= 35247 1
+ 35235 5
+ 64 35249
+ 35245 17
+ 10092 35251
= 35252 28447
= 35251 1
+ 35234 5
+ 23781 35255
+ 35244 17
+ 27763 35257
= 35258 27792
= 35257 1
+ 35233 5
+ 35217 35261
+ 35243 17
+ 35238 35263
+ 35238 1
= 35264 35265
= 35263 1
+ 35221 5
+ 35220 35268
+ 35242 17
+ 35241 35270
+ 35241 1
= 35271 35272
= 35270 1
+ 5 19119
+ 17 35275
+ 112 25
+ 17 113
= 35277 35278
spec 22868 5 22869
spec 35279 19119 35280
+ 17 28430
+ 19454 17
+ 112 35283
= 35284 113
+ 19454 1
+ 1 19454
= 35286 35287
spec 15 19119 3968
spec 35288 5 35289
refl 35282
law 35291
subst 35285 28430 35275 35290 35292
+ 35242 1
+ 112 35286
= 35294 35295
spec 7279 19119 7280
spec 35296 5 35297
subst 35274 35282 35276 35293 35298
subst 35274 35276 35222 35281 35299
refl 35269
law 35301
subst 35273 35268 35222 35300 35302
+ 35243 1
+ 35241 35294
= 35304 35305
* 240 240
* 127 35307
* 17 35308
+ 35309 5
+ 35310 1
+ 35309 8
= 35311 35312
all 35313
spec 23 35220 3968
spec 35314 35221 35315
spec 35306 5 35316
subst 35267 35269 35223 35303 35317
refl 35262
law 35319
subst 35266 35261 35223 35318 35320
+ 35244 1
+ 35238 35304
= 35322 35323
* 17 27734
+ 35325 5
+ 35326 1
+ 35325 8
= 35327 35328
all 35329
spec 23 35217 3968
spec 35330 35233 35331
spec 35324 5 35332
subst 35260 35262 35224 35321 35333
refl 35256
law 35335
subst 35259 35255 35224 35334 35336
+ 35245 1
+ 27763 35322
= 35338 35339
spec 28165 35234 28166
spec 35340 5 35341
subst 35254 35256 35225 35337 35342
refl 35250
law 35344
subst 35253 35249 35225 35343 35345
+ 35246 1
+ 10092 35338
= 35347 35348
spec 29331 35235 29332
spec 35349 5 35350
subst 35248 35250 35226 35346 35351
= 35230 42
= 35229 1
+ 35217 17
+ 64 35355
* 35356 2775
+ 35238 112
+ 10092 35358
* 35359 3998
= 35360 1
+ 64 23781
+ 35362 35234
+ 10092 27763
+ 35364 1
+ 10092 27792
= 35365 35366
spec 29331 23781 29332
spec 35367 35234 35368
* 64 2775
* 35355 2775
+ 35370 35371
* 10092 3998
* 35358 3998
+ 35373 35374
= 35375 1
+ 35362 35371
+ 35364 35374
= 35378 35365
= 35374 1
+ 35217 35220
+ 35381 35221
+ 35238 35241
+ 35383 1
+ 35238 35272
= 35384 35385
spec 35330 35220 35331
spec 35386 35221 35387
* 35217 2775
* 17 2775
+ 35389 35390
* 35238 3998
* 112 3998
+ 35392 35393
= 35394 1
+ 35381 35390
+ 35383 35393
= 35397 35384
= 35393 1
+ 15206 19119
+ 15209 19454
= 35401 35287
refl 35400
law 35403
subst 35402 15206 17 15232 35404
spec 15244 112 15250
subst 35399 35400 35221 35405 35406
refl 35396
law 35408
subst 35398 35390 35221 35407 35409
+ 1 35393
= 35394 35411
= 35392 1
* 35217 51
* 35217 112
+ 35414 35415
* 35238 51
* 35238 127
+ 35417 35418
= 35419 1
+ 35217 35415
+ 35238 35418
= 35422 35265
= 35418 1
* 19119 112
* 1 35425
* 19454 127
* 5 35427
= 35428 59
* 112 9104
= 19457 35430
spec 19155 112 19156
spec 35431 112 35432
refl 35426
law 35434
subst 35429 35425 35219 35433 35435
* 35238 1
* 5 19457
= 35437 35438
spec 85 19119 23788
spec 35439 112 35440
subst 35424 35426 35220 35436 35441
refl 35421
law 35443
subst 35423 35415 35220 35442 35444
+ 1 35418
= 35419 35446
spec 53 35217 3968
refl 35416
law 35449
subst 35447 35414 35217 35448 35450
subst 35420 35421 35381 35445 35451
* 35238 430
+ 35417 35437
= 35453 35454
* 35325 8
* 35325 5
* 35325 1
+ 35457 35458
= 35456 35459
all 35460
spec 74 35217 3968
spec 35461 51 35462
spec 35455 112 35463
subst 35413 35416 35381 35452 35464
refl 35391
law 35466
subst 35412 35389 35381 35465 35467
subst 35395 35396 35382 35410 35468
* 35358 1
+ 35437 621
= 35470 35471
* 35326 1
+ 35458 59
= 35473 35474
all 35475
spec 80 35217 3968
spec 35476 17 35477
spec 35472 2775 35478
subst 35380 35391 35382 35469 35479
subst 35380 35382 35234 35388 35480
refl 35377
law 35482
subst 35379 35371 35234 35481 35483
+ 1 35374
= 35375 35485
= 35373 1
* 64 51
+ 35488 23237
* 10092 51
+ 35490 23557
= 35491 1
+ 64 23237
+ 10092 23557
= 35494 28447
refl 35493
law 35496
subst 35495 23237 23781 23790 35497
+ 1 23557
= 35491 35499
spec 53 64 3968
refl 35489
law 35502
subst 35500 35488 64 35501 35503
subst 35492 35493 35362 35498 35504
* 10092 430
+ 35490 23785
= 35506 35507
spec 29294 51 29295
spec 35508 112 35509
subst 35487 35489 35362 35505 35510
refl 35372
law 35512
subst 35486 35370 35362 35511 35513
subst 35376 35377 35363 35484 35514
* 35359 1
+ 23785 35470
= 35516 35517
spec 28434 35355 28435
spec 35518 2775 35519
subst 35361 35372 35363 35515 35520
subst 35361 35363 35236 35369 35521
* 35356 261
* 35359 238
= 35524 35516
refl 35523
law 35526
subst 35525 261 2775 14436 35527
= 35229 18254
= 35228 1
+ 64 35217
+ 35531 17
+ 10092 35238
+ 35533 1
+ 10092 35265
= 35534 35535
spec 29331 35217 29332
spec 35536 17 35537
= 35228 22136
= 35227 1
* 1 35275
* 5 25
+ 10092 59
= 35542 35543
spec 73 5 18612
spec 35544 19119 35545
= 35227 59
= 35213 1
= 35213 42
spec 14253 17 14254
refl 767
law 35551
subst 35549 677 19119 35550 35552
subst 35548 28430 35275 35290 35553
refl 770
law 35555
subst 35547 767 35275 35554 35556
subst 35540 35541 35531 35546 35557
refl 771
law 35559
subst 35539 770 35531 35558 35560
subst 35530 35532 35356 35538 35561
refl 772
law 35563
subst 35529 771 35356 35562 35564
subst 35354 35523 35357 35528 35565
subst 35354 35357 35236 35522 35566
refl 773
law 35568
subst 35353 772 35236 35567 35569
subst 35232 35237 35226 35352 35570
subst 35231 773 35226 35571 35569
+ 35220 35275
+ 35217 35573
+ 23781 35574
+ 64 35575
+ 17 35576
+ 17 19454
+ 35241 35578
+ 35238 35579
+ 27763 35580
+ 10092 35581
+ 112 35582
= 35583 1
+ 17 35575
+ 64 35585
+ 112 35581
+ 10092 35587
= 35588 28447
= 35587 1
+ 17 35574
+ 23781 35591
+ 112 35580
+ 27763 35593
= 35594 27792
= 35593 1
+ 17 35573
+ 35217 35597
+ 112 35579
+ 35238 35599
= 35600 35265
= 35599 1
+ 35220 35276
+ 112 35578
+ 35241 35604
= 35605 35272
refl 35603
law 35607
subst 35606 35276 35222 35281 35608
+ 112 35272
+ 35241 113
= 35610 35611
spec 22868 35220 22869
spec 35612 35275 35613
subst 35602 35603 35223 35609 35614
refl 35598
law 35616
subst 35601 35597 35223 35615 35617
+ 112 35265
+ 35238 113
= 35619 35620
spec 22868 35217 22869
spec 35621 35573 35622
subst 35596 35598 35224 35618 35623
refl 35592
law 35625
subst 35595 35591 35224 35624 35626
+ 112 27792
+ 27763 113
= 35628 35629
spec 22868 23781 22869
spec 35630 35574 35631
subst 35590 35592 35225 35627 35632
refl 35586
law 35634
subst 35589 35585 35225 35633 35635
+ 112 28447
+ 10092 113
= 35637 35638
spec 22868 64 22869
spec 35639 35575 35640
subst 35584 35586 35226 35636 35641
= 35215 113
= 35214 1
+ 51 18518
* 35645 35275
+ 51 18520
* 35647 35578
= 35648 1
+ 23781 35381
+ 64 35650
+ 35275 35651
+ 27763 35383
+ 10092 35653
+ 35578 35654
= 35655 1
+ 35220 19119
+ 35217 35657
+ 23781 35658
+ 64 35659
+ 5 35660
+ 35241 19454
+ 35238 35662
+ 27763 35663
+ 10092 35664
+ 17 35665
= 35666 1
+ 5 35659
+ 64 35668
+ 17 35664
+ 10092 35670
= 35671 28447
= 35670 1
+ 5 35658
+ 23781 35674
+ 17 35663
+ 27763 35676
= 35677 27792
= 35676 1
+ 5 35657
+ 35217 35680
+ 17 35662
+ 35238 35682
= 35683 35265
+ 17 35272
+ 35241 25
= 35685 35686
spec 34877 35220 34878
spec 35687 19119 35688
refl 35681
law 35690
subst 35684 35680 35573 35689 35691
+ 17 35265
+ 35238 25
= 35693 35694
spec 34877 35217 34878
spec 35695 35657 35696
subst 35679 35681 35574 35692 35697
refl 35675
law 35699
subst 35678 35674 35574 35698 35700
+ 17 27792
+ 27763 25
= 35702 35703
spec 34877 23781 34878
spec 35704 35658 35705
subst 35673 35675 35575 35701 35706
refl 35669
law 35708
subst 35672 35668 35575 35707 35709
+ 17 28447
+ 10092 25
= 35711 35712
spec 34877 64 34878
spec 35713 35659 35714
subst 35667 35669 35576 35710 35715
+ 19119 35651
+ 5 35717
+ 19454 35654
+ 17 35719
= 35720 25
= 35719 1
+ 19119 35650
+ 64 35723
+ 19454 35653
+ 10092 35725
= 35726 28447
= 35725 1
+ 19119 35381
+ 23781 35729
+ 19454 35383
+ 27763 35731
= 35732 27792
= 35731 1
+ 19119 35220
+ 35217 35735
+ 19454 35241
+ 35238 35737
= 35738 35265
spec 35288 35220 35289
refl 35736
law 35741
subst 35739 35735 35657 35740 35742
+ 19454 35265
+ 35238 35286
= 35744 35745
+ 27734 8
+ 27734 1
+ 5 35748
= 35747 35749
all 35750
spec 34 19119 3968
spec 35751 35217 35752
spec 35746 35220 35753
subst 35734 35736 35658 35743 35754
refl 35730
law 35756
subst 35733 35729 35658 35755 35757
+ 19454 27792
+ 27763 35286
= 35759 35760
spec 35751 23781 35752
spec 35761 35381 35762
subst 35728 35730 35659 35758 35763
refl 35724
law 35765
subst 35727 35723 35659 35764 35766
+ 19454 28447
+ 10092 35286
= 35768 35769
spec 35751 64 35752
spec 35770 35650 35771
subst 35722 35724 35660 35767 35772
refl 35718
law 35774
subst 35721 35717 35660 35773 35775
+ 35578 1
+ 17 35286
= 35777 35778
spec 18019 19119 18020
spec 35779 35651 35780
subst 35656 35718 35661 35776 35781
subst 35656 35661 35576 35716 35782
* 51 35275
* 18518 35275
+ 35784 35785
* 51 35578
* 18520 35578
+ 35787 35788
= 35789 1
+ 35275 35785
+ 35578 35788
= 35792 35777
= 35788 1
+ 23781 35220
+ 35531 35795
+ 27763 35241
+ 35533 35797
= 35798 1
+ 35217 35795
+ 64 35800
+ 35238 35797
+ 10092 35802
= 35803 28447
+ 35238 27792
+ 27763 35265
= 35805 35806
+ 35325 1
+ 5 35808
= 35328 35809
all 35810
spec 34 35217 3968
spec 35811 23781 35812
spec 35807 35220 35813
refl 35801
law 35815
subst 35804 35800 35650 35814 35816
spec 35536 35795 35537
subst 35799 35801 35651 35817 35818
* 563 35275
+ 35541 35820
* 5 35578
* 10383 35578
+ 35822 35823
= 35824 1
+ 35531 35820
+ 35533 35823
= 35827 35534
= 35823 1
* 563 5
* 563 19119
+ 35830 35831
* 10383 17
* 10383 19454
+ 35833 35834
= 35835 1
+ 23781 35831
+ 27763 35834
= 35838 27792
= 35834 1
* 112 19119
* 1 35841
* 127 19454
* 5 35843
= 35844 59
= 35843 1
* 677 112
* 29504 127
= 35848 9013
refl 35847
law 35850
subst 35849 677 19119 35550 35851
= 1 35848
* 29504 1
* 127 621
= 35854 35855
spec 28210 17 28211
spec 35856 112 35857
subst 35853 35847 35841 35858 35851
subst 35846 35847 35425 35852 35859
subst 35846 35425 35219 35433 35860
refl 35842
law 35862
subst 35845 35841 35219 35861 35863
* 10383 1
* 5 9104
= 35865 35866
spec 85 112 23788
spec 35867 19119 35868
subst 35840 35842 35220 35864 35869
refl 35837
law 35871
subst 35839 35831 35220 35870 35872
+ 1 35834
= 35835 35874
= 35833 1
* 1 148
* 5 146
= 35878 59
refl 35877
law 35880
subst 35879 148 9460 14255 35881
spec 35867 5 35868
subst 35876 35877 23781 35882 35883
refl 35832
law 35885
subst 35875 35830 23781 35884 35886
subst 35836 35837 35795 35873 35887
* 10383 25
+ 35833 35865
= 35889 35890
* 18535 8
* 18535 5
* 18535 1
+ 35893 35894
= 35892 35895
all 35896
spec 74 563 3968
spec 35897 5 35898
spec 35891 19119 35899
subst 35829 35832 35795 35888 35900
refl 35826
law 35902
subst 35828 35820 35795 35901 35903
+ 1 35823
= 35824 35905
refl 35821
law 35907
subst 35906 35541 35531 35546 35908
subst 35825 35826 35796 35904 35909
* 18520 1
+ 59 35865
= 35911 35912
spec 79 563 34743
spec 35913 35275 35914
subst 35794 35821 35796 35910 35915
subst 35794 35796 35651 35819 35916
refl 35791
law 35918
subst 35793 35785 35651 35917 35919
+ 1 35788
= 35789 35921
= 35787 1
* 51 19119
+ 358 35924
* 51 19454
+ 7302 35926
= 35927 1
+ 5 35924
+ 17 35926
= 35930 25
spec 56 19119 3968
refl 35929
law 35933
subst 35931 35924 19119 35932 35934
+ 1 35926
= 35927 35936
refl 35925
law 35938
subst 35937 358 5 14405 35939
subst 35928 35929 35275 35935 35940
spec 18073 19119 18074
subst 35923 35925 35275 35941 35942
refl 35786
law 35944
subst 35922 35784 35275 35943 35945
subst 35790 35791 35652 35920 35946
* 35647 1
+ 55 35911
= 35948 35949
spec 7433 18518 7434
spec 35950 35275 35951
subst 35649 35786 35652 35947 35952
subst 35649 35652 35576 35783 35953
* 35645 767
* 35647 35213
= 35956 35948
refl 35955
law 35958
subst 35957 767 35275 35554 35959
* 1 35213
= 35214 35961
= 898 1
+ 18518 51
+ 18520 51
= 35965 1
+ 51 563
+ 1 35967
+ 5 430
= 35969 5122
spec 34 1 3968
spec 33 51 35971
spec 35970 563 35972
+ 563 51
+ 1 35974
+ 10383 51
+ 5 35976
= 35977 8
= 18532 18603
spec 15 563 3968
spec 35979 51 35980
refl 35975
law 35982
subst 35978 35974 35967 35981 35983
spec 18548 51 18549
subst 35966 35975 35968 35984 35985
subst 35966 35968 35645 35973 35986
s 18518
= 1 35965
+ 18518 0
s 35990
+ 18520 0
s 35992
= 35993 193
add0 18518
law 35995
refl 35991
law 35997
subst 35994 35990 18518 35996 35998
addS 18518 0
law 36000
subst 35966 35991 35988 35999 36001
refl 35964
law 36003
subst 35989 35964 35988 36002 36004
= 898 193
= 246 1
* 2775 1
* 3998 5
= 36009 1
+ 55 621
+ 358 14454
= 36012 1
+ 1 621
+ 5 14454
= 36015 8
refl 36014
law 36017
subst 36016 621 563 18658 36018
= 36012 18662
refl 36011
law 36021
subst 36020 55 1 9077 36022
subst 36013 36014 18518 36019 36023
spec 14410 1 14411
subst 36010 36011 18518 36024 36025
= 246 64
refl 266
law 36028
subst 36027 261 2775 14436 36029
subst 36007 36008 18518 36026 36030
refl 766
law 36032
subst 36006 266 18518 36031 36033
subst 35963 35988 35964 36005 36034
subst 35963 35964 35645 35987 36035
refl 768
law 36037
subst 35962 766 35645 36036 36038
subst 35644 35955 35646 35960 36039
subst 35644 35646 35576 35954 36040
refl 769
law 36042
subst 35643 768 35576 36041 36043
subst 35216 35577 35226 35642 36044
subst 35216 35226 773 35572 36045
gen 36046
gen 36047
gen 36048
gen 36049
mp 778 35212 36050
intro 36051
imp 747 34071
all 36053
imp 36054 89
all 36055
imp 36056 89
imp 204 36057
all 36058
spec 36058 1 3968
spec 92 1 3968
mp 92 36060 36061
intro 36062
imp 278 34071
all 36064
imp 36065 89
all 36066
imp 36067 89
imp 234 36068
imp 36058 36069
all 36070
imp 1523 756
all 36072
imp 36073 89
all 36074
imp 36075 89
imp 97 36076
ind 36058
* 6 112
s 36079
* 36080 1
* 294 0
s 36082
= 36081 36083
imp 36084 89
all 36085
imp 36086 89
imp 1523 36087
all 36088
spec 36074 0 3968
spec 181 1 3968
imp 97 186
imp 376 36092
all 32214
spec 125 193 3968
spec 36094 0 36095
spec 36093 1 36096
mp 1523 36097 3968
mp 97 36098 24471
mp 180 36091 36099
intro 36100
dne 36101
intro 36102
gen 36103
mp 36089 36090 36104
intro 36105
intro 36106
mp 36077 36078 36107
spec 34010 5 34011
mp 102 36109 34013
mp 234 36110 3968
mp 204 3968 36111
* 33502 17
s 36113
= 34081 36114
imp 36115 89
all 36116
imp 36117 89
imp 25679 36118
all 36119
imp 36120 89
all 36121
imp 36122 89
* 708 5
= 36124 34268
imp 36125 89
all 36126
imp 36127 89
imp 36128 89
all 36129
* 822 5
= 36131 34280
imp 36132 89
all 36133
imp 36134 89
imp 36135 89
all 36136
imp 36137 89
imp 25643 36138
imp 25476 36139
imp 33500 36140
imp 33493 36141
imp 33092 33550
imp 612 36143
all 36144
* 917 5
s 34306
= 36146 36147
imp 36148 89
all 36149
imp 36150 89
imp 36151 89
all 36152
imp 36153 89
imp 234 36154
imp 24565 36155
imp 36145 36156
imp 33546 36157
all 36158
= 430 464
imp 36160 89
all 36161
imp 36162 89
= 59 516
imp 36164 89
all 36165
imp 36166 89
imp 692 36167
imp 612 36168
all 36169
* 949 5
* 32816 1
s 36172
= 36171 36173
imp 36174 89
all 36175
imp 36176 89
imp 36177 89
all 36178
imp 36179 89
imp 234 36180
imp 703 36181
imp 36170 36182
imp 36163 36183
all 36184
all 36185
spec 724 112 3968
spec 36186 17 36187
spec 36159 17 36188
spec 36142 5 36189
mp 688 36190 3968
mp 699 36191 3968
spec 92 17 3968
mp 25420 36192 36193
mp 971 36194 3968
= 7 241
imp 36196 89
all 36197
imp 36198 89
* 34410 17
s 36200
= 34442 36201
imp 36202 89
all 36203
imp 36204 89
imp 36199 36205
all 36206
imp 36207 89
all 36208
imp 36209 89
= 7 459
imp 36211 89
all 36212
imp 36213 89
* 33763 1
* 33794 17
s 36216
= 36215 36217
imp 36218 89
all 36219
imp 36220 89
imp 36214 36221
all 36222
imp 36223 89
all 36224
imp 36225 89
* 127 36201
+ 36227 17
* 34410 36228
s 36229
= 34442 36230
imp 36231 89
all 36232
imp 36233 89
imp 36199 36234
all 36235
* 17 34268
+ 36237 1
spec 36224 36238 3968
* 949 1
= 36240 5
imp 36241 89
all 36242
imp 36243 89
s 34515
* 34135 36245
* 112 36245
+ 36247 5
* 33502 36248
s 36249
= 1 36230
* 34410 1
s 36252
* 127 36253
+ 36254 1
* 34410 36255
s 36256
* 34412 36253
= 36257 36258
* 33794 1
s 36260
* 5 36261
+ 36262 1
* 33794 36263
s 36264
* 33794 5
s 36266
* 36267 36261
= 36265 36268
all 36269
spec 735 33502 3968
spec 36270 112 36271
spec 36259 5 36272
refl 36250
law 36274
subst 36251 36250 36246 36273 36275
imp 24767 89
* 34412 36201
= 34442 36278
imp 36279 89
all 36280
imp 36281 89
* 33794 240
s 36283
= 36240 36284
imp 36285 89
all 36286
imp 36287 89
* 36284 5
= 36240 36289
imp 36290 89
all 36291
imp 36292 89
imp 36288 36293
= 34362 17
imp 36295 89
all 36296
imp 36297 89
= 34362 69
imp 36299 89
all 36300
imp 36301 89
imp 36298 36302
all 36303
* 193 377
s 36305
spec 632 36306 3968
spec 36304 34135 36307
spec 36294 36245 36308
= 7 240
imp 36310 89
all 36311
imp 36312 89
= 36215 36284
imp 36314 89
all 36315
imp 36316 89
imp 34439 36317
spec 36318 1 3968
spec 210 1 3968
spec 209 127 36320
spec 635 1 3968
spec 634 127 36322
mp 36199 36323 3968
mp 18952 36321 36324
mp 36277 36325 3968
mp 36313 36319 36326
mp 34446 36309 36327
mp 36282 3968 36328
intro 36329
* 33794 112
s 36331
* 36284 36332
= 36215 36333
imp 36334 89
all 36335
imp 36336 89
subst 9361 1 127 3968 9365
* 459 516
s 36339
* 36340 1
= 36341 5
imp 36342 89
all 36343
imp 36344 89
* 36245 34135
= 1 36278
* 34412 1
* 1 34412
= 36348 36349
spec 66 34135 3968
spec 36350 36245 36351
refl 36246
law 36353
subst 36347 36246 36346 36352 36354
* 32786 1
= 36356 36201
imp 36357 89
all 36358
imp 36359 89
= 36341 36332
imp 36361 89
all 36362
imp 36363 89
* 36332 5
= 36341 36365
imp 36366 89
all 36367
imp 36368 89
imp 36364 36369
* 1166 954
s 36371
* 36372 1
= 36373 17
imp 36374 89
all 36375
imp 36376 89
= 36373 69
imp 36378 89
all 36379
imp 36380 89
imp 36377 36381
all 36382
spec 632 32757 3968
spec 36383 36245 36384
spec 36370 34135 36385
* 32757 17
= 36387 36245
spec 36358 17 3968
mp 36388 36389 3968
intro 36390
mp 36360 36386 36391
subst 36345 36346 36246 36355 36392
subst 36337 127 1 36338 36393
mp 36282 3968 36394
intro 36395
mp 36277 36330 36396
intro 36397
dne 36398
subst 36244 36246 36250 36276 36399
intro 36400
gen 36401
mp 36236 36239 36402
intro 36403
mp 36226 3968 36404
intro 36405
gen 36406
mp 36127 3968 36407
intro 36408
dne 36409
mp 36210 3968 36410
intro 36411
gen 36412
mp 36130 36195 36413
intro 36414
dne 36415
mp 36123 3968 36416
intro 36417
gen 36418
mp 36056 36112 36419
intro 36420
dne 36421
intro 36422
intro 36423
gen 36424
mp 36071 36108 36425
mp 36059 36063 36426
intro 36427
intro 36428
gen 36429
gen 36430
mp 765 36052 36431
intro 36432
* 17 14209
+ 36434 5
* 112 36435
s 36436
= 36437 1
* 17 17
* 5 36439
* 1 36440
+ 12330 10092
+ 36441 36442
+ 51 36443
s 677
* 36445 14209
= 1 36446
= 36446 1
+ 51 10092
+ 51 12330
* 36449 36450
+ 51 19119
* 36452 14243
= 36453 1
+ 36441 10092
+ 36450 36455
* 5 35219
+ 36457 19119
+ 14243 36458
= 36459 1
+ 12330 36455
+ 51 36461
+ 9460 36458
+ 51 36463
= 36464 430
+ 36457 1
+ 9460 36466
+ 9460 1
+ 36457 36468
= 36467 36469
+ 7096 8
+ 5 14247
= 36471 36472
all 36473
spec 34 12330 3968
spec 36474 36441 36475
spec 36470 10092 36476
refl 36462
law 36478
subst 36465 36461 36443 36477 36479
+ 14243 1
+ 51 36468
= 36481 36482
spec 5124 12330 5125
spec 36483 36455 36484
subst 36460 36462 36444 36480 36485
* 51 36450
* 10092 36450
+ 36487 36488
* 51 14243
* 19119 14243
+ 36490 36491
= 36492 1
+ 36450 36488
+ 14243 36491
= 36495 36481
= 36491 1
+ 10092 36441
+ 1 19119
= 19479 36499
spec 15 10092 3968
spec 36500 36441 36501
* 10092 12330
+ 35490 36503
* 19119 51
* 19119 9460
+ 36505 36506
= 36507 1
+ 10092 36503
+ 19119 36506
= 36510 19479
= 36506 1
* 1 36439
* 5 36513
* 5 35218
* 17 36515
= 36516 1
* 64 36439
spec 23787 36439 23789
* 59 36439
* 69 35218
* 1 35218
= 36521 36522
refl 36520
law 36524
subst 36523 59 64 23794 36525
= 1 36521
spec 84 36439 28459
subst 36527 36520 36514 36528 36525
subst 36517 36520 36518 36526 36529
subst 36517 36518 36441 36519 36530
* 17 12330
* 5 36532
* 112 9460
* 17 36534
= 36535 70
= 36534 1
* 12330 17
* 9460 1
* 5 621
= 36539 36540
spec 85 17 23788
spec 36541 17 36542
* 70 17
* 148 112
= 36545 563
spec 19323 1 19324
refl 36544
law 36548
subst 36546 70 12330 36547 36549
= 1 36545
spec 19155 1 19156
spec 19196 17 36552
subst 36551 36544 36532 36553 36549
subst 36537 36544 36538 36550 36554
subst 36537 36538 36513 36543 36555
refl 36533
law 36557
subst 36536 36532 36513 36556 36558
spec 19444 12330 19445
subst 36512 36533 36514 36559 36560
subst 36512 36514 36441 36531 36561
refl 36509
law 36563
subst 36511 36503 36441 36562 36564
+ 1 36506
= 36507 36566
spec 53 10092 3968
refl 36504
law 36569
subst 36567 35490 10092 36568 36570
subst 36508 36509 36498 36565 36571
* 19119 430
+ 36505 19442
= 36573 36574
* 19454 8
* 19454 5
+ 36577 19457
= 36576 36578
all 36579
spec 74 10092 3968
spec 36580 51 36581
spec 36575 12330 36582
subst 36497 36504 36498 36572 36583
subst 36497 36498 36455 36502 36584
refl 36494
law 36586
subst 36496 36488 36455 36585 36587
+ 1 36491
= 36492 36589
= 36490 1
* 51 12330
+ 7650 36592
+ 7650 18041
= 36594 1
+ 51 36592
+ 51 18041
= 36597 430
spec 56 12330 3968
refl 36596
law 36600
subst 36598 36592 12330 36599 36601
+ 1 18041
= 36594 36603
refl 36593
law 36605
subst 36604 7650 51 7689 36606
subst 36595 36596 36450 36602 36607
spec 7696 12330 7697
subst 36591 36593 36450 36608 36609
refl 36489
law 36611
subst 36590 36487 36450 36610 36612
subst 36493 36494 36456 36588 36613
* 36452 1
+ 55 19442
= 36615 36616
spec 7433 10092 7434
spec 36617 36450 36618
subst 36454 36489 36456 36614 36619
subst 36454 36456 36444 36486 36620
* 36449 726
* 36452 14209
= 36623 36615
= 14209 1
+ 12330 51
+ 1 9460
= 36468 36627
spec 15 12330 3968
spec 36628 51 36629
s 12330
= 1 14246
= 14246 1
+ 12330 0
s 36634
= 14266 193
add0 12330
law 36637
refl 36635
law 36639
subst 36636 36634 12330 36638 36640
addS 12330 0
law 36642
subst 36633 36635 36631 36641 36643
refl 36626
law 36645
subst 36632 36626 36631 36644 36646
= 14209 193
refl 726
law 36649
subst 36648 70 12330 36547 36650
subst 36625 36631 36626 36647 36651
subst 36625 36626 36450 36630 36652
refl 36622
law 36654
subst 36624 726 36450 36653 36655
* 1 14209
= 36446 36657
= 36445 1
+ 10092 51
spec 36500 51 36501
s 10092
+ 19119 51
= 1 36663
= 36663 1
+ 10092 0
s 36666
+ 19119 0
s 36668
= 36669 193
add0 10092
law 36671
refl 36667
law 36673
subst 36670 36666 10092 36672 36674
addS 10092 0
law 36676
subst 36665 36667 36662 36675 36677
refl 36660
law 36679
subst 36664 36660 36662 36678 36680
= 36445 193
refl 731
law 36683
subst 36682 69 10092 19325 36684
subst 36659 36662 36660 36681 36685
subst 36659 36660 36449 36661 36686
refl 732
law 36688
subst 36658 731 36449 36687 36689
subst 36448 36622 36451 36656 36690
subst 36448 36451 36444 36621 36691
subst 36447 732 36444 36692 36689
+ 36443 51
+ 9460 19119
+ 36457 36695
+ 36696 51
= 36697 1
+ 51 36442
+ 36441 36699
+ 36457 430
+ 51 36466
= 36701 36702
* 17 35240
+ 36704 8
+ 36704 1
+ 5 36706
= 36705 36707
all 36708
spec 34 36441 3968
spec 36709 51 36710
spec 36703 36442 36711
+ 36442 51
+ 36441 36713
+ 36695 51
+ 36457 36715
= 36716 36466
= 36715 1
+ 12330 36449
+ 9460 430
= 36720 36482
spec 36474 51 36475
spec 36721 10092 36722
+ 12330 36660
+ 9460 36663
= 36725 36468
refl 36724
law 36727
subst 36726 36660 36449 36661 36728
+ 36695 1
+ 9460 19479
= 36730 36731
+ 7096 5
+ 36733 1
= 36734 36471
all 36735
spec 23 12330 3968
spec 36736 10092 36737
spec 36732 51 36738
subst 36718 36724 36719 36729 36739
subst 36718 36719 36699 36723 36740
refl 36714
law 36742
subst 36717 36713 36699 36741 36743
+ 36696 1
+ 36457 36730
= 36745 36746
+ 36704 5
+ 36748 1
= 36749 36705
all 36750
spec 23 36441 3968
spec 36751 36442 36752
spec 36747 51 36753
subst 36698 36714 36700 36744 36754
subst 36698 36700 36444 36712 36755
s 36443
= 1 36697
+ 36443 0
s 36759
+ 36696 0
s 36761
= 36762 193
add0 36443
law 36764
refl 36760
law 36766
subst 36763 36759 36443 36765 36767
addS 36443 0
law 36769
subst 36698 36760 36757 36768 36770
refl 36694
law 36772
subst 36758 36694 36757 36771 36773
= 36437 193
= 36436 1
* 1 10092
+ 36777 5
+ 1 36778
* 17 36779
* 5 19119
+ 36781 17
+ 5 36782
* 112 36783
= 36784 1
* 17 36778
+ 70 36786
* 112 36782
+ 148 36788
= 36789 1
+ 12330 36786
+ 9460 36788
= 36792 36468
= 36788 1
* 17 36777
+ 36795 69
* 112 36781
+ 36797 677
= 36798 1
+ 36441 69
+ 36457 677
= 36801 36466
refl 36800
law 36803
subst 36802 69 10092 19325 36804
+ 1 677
= 36798 36806
= 36797 1
* 17 10092
* 1 36809
* 5 35841
= 36811 59
= 35841 1
* 10092 17
spec 19444 17 19445
* 69 17
= 35847 563
refl 36816
law 36818
subst 36817 69 10092 19325 36819
= 1 35847
spec 19496 17 19497
subst 36821 36816 36809 36822 36819
subst 36813 36816 36814 36820 36823
subst 36813 36814 36440 36815 36824
refl 36810
law 36826
subst 36812 36809 36440 36825 36827
* 12330 10092
spec 36541 10092 36542
* 70 10092
* 148 19119
= 36832 35217
refl 36831
law 36834
subst 36833 70 12330 36547 36835
= 1 36832
spec 19196 10092 36552
subst 36837 36831 36795 36838 36835
subst 36808 36831 36829 36836 36839
subst 36808 36829 36810 36830 36840
subst 36808 36810 36441 36828 36841
refl 36796
law 36843
subst 36807 36795 36441 36842 36844
subst 36799 36800 36455 36805 36845
+ 36781 1
* 112 36847
+ 36797 621
= 36848 36849
spec 15248 36777 15249
spec 36850 5 36851
subst 36794 36796 36455 36846 36852
refl 36791
law 36854
subst 36793 36786 36455 36853 36855
+ 1 36788
= 36789 36857
refl 36787
law 36859
subst 36858 70 12330 36547 36860
subst 36790 36791 36461 36856 36861
spec 15248 1 15249
spec 28863 36778 36863
subst 36785 36787 36461 36862 36864
subst 36785 36461 36443 36477 36865
= 36436 621
= 36435 1
+ 36778 1
+ 36782 5
= 36870 1
+ 36777 13
+ 36781 8
+ 5 36847
= 36873 36874
* 17 19454
+ 36876 8
+ 36876 1
+ 5 36878
= 36877 36879
all 36880
spec 34 36777 3968
spec 36881 1 36882
spec 36875 5 36883
+ 36777 8
+ 36781 18
= 36886 36847
refl 36885
law 36888
subst 36887 8 13 34835 36889
+ 36782 1
+ 36781 25
= 36891 36892
+ 36876 5
+ 36894 1
= 36895 36877
all 36896
spec 23 36777 3968
spec 36897 5 36898
spec 36893 1 36899
subst 36871 36885 36872 36890 36900
subst 36871 36872 36779 36884 36901
= 36435 13
= 36434 1
* 5 36450
* 17 14243
= 36906 1
+ 5 36777
spec 34044 36777 34045
* 5 12330
+ 18601 36910
* 17 9460
+ 15206 36912
= 36913 1
+ 5 36910
+ 17 36912
= 36916 25
= 36912 1
* 64 17
spec 23787 17 23789
* 59 17
* 69 112
= 36922 563
refl 36921
law 36924
subst 36923 59 64 23794 36925
= 1 36922
spec 84 17 28459
subst 36927 36921 36910 36928 36925
subst 36918 36921 36919 36926 36929
subst 36918 36919 36777 36920 36930
refl 36915
law 36932
subst 36917 36910 36777 36931 36933
+ 1 36912
= 36913 36935
refl 36911
law 36937
subst 36936 18601 5 34695 36938
subst 36914 36915 36908 36934 36939
spec 34702 12330 34703
subst 36907 36911 36908 36940 36941
subst 36907 36908 36778 36909 36942
= 36434 70
refl 727
law 36945
subst 36944 726 36450 36653 36946
subst 36904 36905 36778 36943 36947
refl 728
law 36949
subst 36903 727 36778 36948 36950
subst 36868 36869 36779 36902 36951
refl 729
law 36953
subst 36867 728 36779 36952 36954
subst 36776 36780 36443 36866 36955
refl 730
law 36957
subst 36775 729 36443 36956 36958
subst 36438 36757 36694 36774 36959
subst 36438 36694 36444 36756 36960
subst 36438 36444 732 36693 36961
gen 36962
gen 36963
gen 36964
mp 736 36433 36965
intro 36966
* 31501 5
* 32757 1
s 36969
= 36968 36970
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
all 36975
imp 36976 89
= 58 240
imp 36978 89
all 36979
spec 33499 193 3968
spec 434 1 3968
mp 434 36981 36982
imp 868 186
imp 33377 36984
spec 36094 17 36095
spec 36985 112 36986
+ 193 5
= 36988 17
spec 745 5 3968
+ 6 17
= 36991 1
+ 51 13
+ 168 5
= 1 36994
= 36994 1
+ 4167 5
= 36997 1
+ 51 18
= 36999 430
refl 5122
law 37001
subst 37000 8 13 34835 37002
+ 51 25
= 4176 37004
spec 5124 5 5125
spec 37005 1 37006
subst 36998 5122 36993 37003 37007
= 36994 13
+ 5 51
spec 34044 51 34045
= 1 2678
= 2678 1
s 25844
= 22143 193
refl 37014
law 37016
subst 37015 25844 5 26066 37017
addS 5 0
law 37019
subst 37013 37014 6 37018 37020
refl 37010
law 37022
subst 37012 37010 6 37021 37023
subst 12025 37010 3984 37011 37024
refl 7
law 37026
subst 37009 6 3984 37025 37027
subst 36996 3993 36993 37008 37028
subst 36995 7 36993 37029 37027
+ 430 5
spec 5124 1 5125
spec 5123 5 37032
= 36991 42
= 6 1
spec 15 1 3968
spec 14 51 37036
= 1 37010
= 37010 1
s 9439
= 37014 193
add0 1
law 37042
refl 37040
law 37044
subst 37041 9439 1 37043 37045
addS 1 0
law 37047
subst 37039 37040 193 37046 37048
refl 7730
law 37050
subst 37038 7730 193 37049 37051
subst 37035 7730 430 37037 37052
refl 36988
law 37054
subst 37034 193 430 37053 37055
subst 36992 37031 36993 37033 37056
subst 36992 36993 7 37030 37057
subst 36992 7 17 3968 37058
mp 36989 36990 37059
intro 37060
mp 747 36987 37061
mp 2003 37062 3968
mp 25643 36983 37063
* 33645 5
s 36356
= 37065 37066
imp 37067 89
all 37068
imp 37069 89
imp 37070 89
all 37071
imp 37072 89
* 31501 1
* 31500 31500
* 31500 37075
s 37076
= 37074 37077
imp 37078 89
all 37079
= 430 31500
imp 37081 89
all 37082
imp 37083 89
spec 675 704 3968
spec 26349 240 26350
mp 26339 37086 26352
mp 33546 37087 3968
mp 37084 37085 37088
* 241 516
s 37090
* 37091 5
s 36341
= 37092 37093
imp 37094 89
all 37095
imp 37096 89
imp 37097 89
all 37098
imp 37099 89
* 238 33644
* 14168 37101
+ 37102 5
* 33645 37103
= 37104 37066
imp 37105 89
all 37106
imp 37107 89
* 261 31500
* 2578 37109
+ 37110 1
spec 37098 37111 3968
* 31501 37111
* 32757 37110
s 37114
= 37113 37115
spec 37106 37110 3968
= 37104 1
* 31501 37110
+ 37119 37074
* 33645 37102
+ 37121 37065
= 37122 1
+ 37119 37077
* 33644 33644
* 33644 37125
s 37126
+ 37121 37127
= 37128 1
* 821 37110
s 37130
+ 37119 37131
* 32695 37102
s 37133
+ 37121 37134
= 37135 1
+ 31501 821
* 37137 37110
s 37138
+ 33645 32695
* 37140 37102
s 37141
* 1 37102
s 37143
= 37142 37144
= 1 32786
= 32786 1
+ 261 168
* 37148 377
s 37149
+ 238 261
* 37151 464
s 37152
= 37153 1
+ 31500 821
s 37155
= 1 37140
+ 33645 1
+ 33644 1
s 37159
= 37158 37160
spec 11 31500 3968
spec 37161 821 37162
refl 37137
law 37164
subst 37157 37137 37156 37163 37165
= 37153 193
* 37151 1
+ 249 266
= 37168 37169
+ 241 5
* 37171 1
+ 26479 59
= 37172 37173
all 37174
spec 80 261 3968
spec 37175 168 37176
spec 37170 377 37177
refl 37150
law 37179
subst 37167 37149 37155 37178 37180
subst 37154 37156 37137 37166 37181
s 21584
= 32786 37183
s 1688
= 1 37151
addS 261 17
law 37187
refl 37148
law 37189
subst 37186 37148 37185 37188 37190
= 241 193
+ 238 112
= 1 37193
refl 1688
law 37195
subst 37194 1688 127 3968 37196
refl 238
law 37198
subst 37192 127 1688 37197 37199
subst 5081 37185 37148 37191 37200
refl 32757
law 37202
subst 37184 238 37148 37201 37203
subst 37147 37150 37137 37182 37204
subst 37146 32757 37137 37205 37203
refl 37139
law 37207
subst 37145 37137 32757 37206 37208
+ 37119 37130
s 37210
+ 37121 37133
s 37212
= 37213 193
= 1 37141
* 37140 1
* 33645 1
* 32695 1
+ 37217 37218
= 37216 37219
+ 37091 5
* 37221 1
* 37091 1
+ 37223 59
= 37222 37224
all 37225
spec 80 31501 3968
spec 37226 821 37227
spec 37220 37110 37228
refl 37138
law 37230
subst 37215 37138 37210 37229 37231
refl 37211
law 37233
subst 37214 37210 37138 37232 37234
addS 37119 37130
law 37236
subst 37136 37211 37139 37235 37237
subst 37136 37139 37115 37209 37238
+ 37121 193
= 37128 37240
= 1 37133
= 37133 1
* 168 2578
* 377 37109
* 37244 37245
* 464 37101
* 1 37247
= 37248 37126
* 261 14168
= 1 37250
= 37250 1
* 261 1111
* 238 31266
= 37254 249
refl 37253
law 37256
subst 37255 1111 377 3968 37257
+ 36781 9460
+ 10092 37259
+ 5 37260
= 1 37254
= 37254 1
+ 5 10092
* 2775 37264
* 3998 35221
= 37266 1
+ 37264 37259
+ 35221 1
+ 17 19479
= 37269 37270
spec 18019 10092 18020
spec 37271 37259 37272
* 51 37264
* 112 37264
+ 37274 37275
* 51 35221
* 127 35221
+ 37277 37278
= 37279 1
+ 37264 37275
+ 35221 37278
= 37282 37269
= 37278 1
+ 9460 36781
spec 14249 36781 14250
* 112 10092
+ 148 37287
* 127 19119
+ 146 37289
= 37290 1
+ 9460 37287
+ 7096 37289
= 37293 14247
= 37289 1
* 5 677
* 17 29504
= 37297 70
refl 37296
law 37299
subst 37298 677 19119 35550 37300
* 9460 17
* 7096 1
* 17 9104
= 37303 37304
spec 19197 112 19198
spec 37305 17 37306
* 148 17
* 146 112
= 37309 563
refl 37308
law 37311
subst 37310 148 9460 14255 37312
= 1 37309
* 146 1
* 127 70
= 37315 37316
spec 28210 5 28211
spec 37317 17 37318
subst 37314 37308 37287 37319 37312
subst 37295 37308 37302 37313 37320
subst 37295 37302 37296 37307 37321
subst 37295 37296 36781 37301 37322
refl 37292
law 37324
subst 37294 37287 36781 37323 37325
+ 1 37289
= 37290 37327
refl 37288
law 37329
subst 37328 148 9460 14255 37330
subst 37291 37292 37285 37326 37331
* 127 25
+ 146 9104
= 37333 37334
spec 18671 5 18672
spec 37335 10092 37336
subst 37284 37288 37285 37332 37337
subst 37284 37285 37259 37286 37338
refl 37281
law 37340
subst 37283 37275 37259 37339 37341
+ 1 37278
= 37279 37343
= 37277 1
* 51 10092
+ 358 37346
+ 7302 35924
= 37348 1
+ 5 37346
+ 17 35924
= 37351 25
spec 56 10092 3968
refl 37350
law 37354
subst 37352 37346 10092 37353 37355
+ 1 35924
= 37348 37357
refl 37347
law 37359
subst 37358 358 5 14405 37360
subst 37349 37350 37264 37356 37361
spec 18073 10092 18074
subst 37345 37347 37264 37362 37363
refl 37276
law 37365
subst 37344 37274 37264 37364 37366
subst 37280 37281 37268 37342 37367
spec 14410 37264 14411
subst 37267 37276 37268 37368 37369
subst 37267 37268 37261 37273 37370
* 2775 1111
* 3998 31266
= 37373 9101
= 31266 1
* 4167 5
* 2775 17
= 37377 1
+ 358 69
+ 7302 677
= 37380 1
+ 5 69
+ 17 677
= 37383 25
refl 37382
law 37385
subst 37384 69 10092 19325 37386
= 37380 36806
refl 37379
law 37389
subst 37388 358 5 14405 37390
subst 37381 37382 37264 37387 37391
= 36008 36011
spec 7433 17 7434
spec 37393 5 37394
subst 37378 37379 37264 37392 37395
= 31266 12330
refl 1111
law 37398
subst 37397 168 4167 22156 37399
subst 37375 37376 37264 37396 37400
refl 37372
law 37402
subst 37374 1111 37264 37401 37403
* 1 31266
= 37254 37405
subst 37406 261 2775 14436 37257
subst 37263 37372 37265 37404 37407
subst 37263 37265 37261 37371 37408
subst 37262 37253 37261 37409 37257
* 4167 14388
* 2775 8022
= 37412 1
+ 10092 36781
+ 14388 37414
+ 19119 36876
+ 8022 37416
= 37417 1
+ 9460 37414
+ 5 37419
+ 7096 37416
+ 17 37421
= 37422 25
= 37421 1
+ 10092 37285
+ 7096 36876
+ 19119 37426
= 37427 19479
refl 37425
law 37429
subst 37428 37285 37259 37286 37430
+ 7096 19479
+ 19119 14247
= 37432 37433
spec 17987 10092 17988
spec 37434 36781 37435
subst 37424 37425 37260 37431 37436
refl 37420
law 37438
subst 37423 37419 37260 37437 37439
+ 8022 1
= 37441 17982
spec 18019 9460 18020
spec 37442 37414 37443
subst 37418 37420 37261 37440 37444
* 51 14388
* 17 14388
+ 37446 37447
* 51 8022
* 112 8022
+ 37449 37450
= 37451 1
+ 14388 37447
+ 8022 37450
= 37454 37441
= 37450 1
+ 69 36912
* 112 7096
+ 677 37458
= 37459 1
+ 10092 36912
+ 19119 37458
= 37462 19479
= 37458 1
* 10092 112
spec 19444 112 19445
* 677 127
= 37467 9013
refl 36922
law 37469
subst 37468 69 10092 19325 37470
= 1 37467
spec 19496 112 19497
subst 37472 36922 36912 37473 37470
subst 37464 36922 37465 37471 37474
subst 37464 37465 36781 37466 37475
refl 37461
law 37477
subst 37463 36912 36781 37476 37478
+ 1 37458
= 37459 37480
refl 37457
law 37482
subst 37481 69 10092 19325 37483
subst 37460 37461 37414 37479 37484
* 112 25
+ 677 621
= 37486 37487
spec 15248 5 15249
spec 37488 9460 37489
subst 37456 37457 37414 37485 37490
refl 37453
law 37492
subst 37455 37447 37414 37491 37493
+ 1 37450
= 37451 37495
= 37449 1
+ 358 18041
+ 7302 7322
= 37499 1
+ 5 18041
+ 17 7322
= 37502 25
refl 37501
law 37504
subst 37503 18041 9460 18046 37505
= 37499 18050
refl 37498
law 37508
subst 37507 358 5 14405 37509
subst 37500 37501 14388 37506 37510
spec 18073 9460 18074
subst 37497 37498 14388 37511 37512
refl 37448
law 37514
subst 37496 37446 14388 37513 37515
subst 37452 37453 37415 37494 37516
spec 37393 14388 37394
subst 37413 37448 37415 37517 37518
subst 37413 37415 37261 37445 37519
* 4167 2578
* 2775 14168
= 37522 36008
refl 37521
law 37524
subst 37523 2578 14388 14440 37525
* 1 14168
= 37250 37527
refl 37244
law 37529
subst 37528 168 4167 22156 37530
subst 37252 37521 37411 37526 37531
subst 37252 37411 37261 37520 37532
subst 37252 37261 37253 37410 37533
subst 37252 37253 31500 37258 37534
subst 37251 37244 31500 37535 37530
* 33644 1
= 37537 37126
= 1 37247
= 37247 1
* 377 261
* 37541 31500
* 464 238
* 37543 33644
* 1 33644
= 37544 37545
spec 21731 261 21732
refl 37542
law 37548
subst 37546 37541 31500 37547 37549
= 1 37544
* 37543 1
* 464 249
= 37552 37553
spec 21744 261 21745
spec 37554 31500 37555
subst 37551 37542 37245 37556 37549
subst 37540 37542 37075 37550 37557
refl 37245
law 37559
subst 37539 37245 37075 37558 37560
refl 37076
law 37562
subst 37538 37075 37245 37561 37563
subst 37249 31500 37244 37536 37564
* 14168 1
* 32695 37566
* 37250 19312
= 37567 37568
* 32741 59
* 246 19229
= 37570 37571
all 37572
* 27111 59
* 536 70
= 37574 37575
all 37576
all 37577
spec 683 168 3968
spec 37578 377 37579
spec 37573 2578 37580
spec 37569 37109 37581
subst 37243 37246 37076 37565 37582
refl 37130
law 37584
subst 37242 37130 37076 37583 37585
refl 37124
law 37587
subst 37241 37076 37130 37586 37588
subst 37129 37132 37115 37239 37589
+ 37121 1
= 37122 37591
refl 37120
law 37593
subst 37592 37074 37077 3968 37594
subst 37123 37124 37115 37590 37595
+ 37102 1
* 33645 37597
+ 37121 37217
= 37598 37599
* 37091 8
+ 37092 37223
= 37601 37602
all 37603
spec 74 31501 3968
spec 37604 37110 37605
spec 37600 1 37606
subst 37118 37120 37115 37596 37607
mp 37116 37117 37608
intro 37609
mp 37108 37112 37610
intro 37611
mp 37100 3968 37612
intro 37613
gen 37614
mp 37080 37089 37615
intro 37616
dne 37617
mp 37073 3968 37618
intro 37619
gen 37620
mp 36980 37064 37621
intro 37622
dne 37623
mp 36977 3968 37624
intro 37625
gen 37626
mp 233 3968 37627
intro 37628
dne 37629
intro 37630
intro 37631
intro 37632
intro 37633
gen 37634
gen 37635
gen 37636
gen 37637
mp 725 36967 37638
intro 37639
* 29504 69
= 37641 1
* 112 83
* 112 69
* 127 37644
= 37645 1
* 112 23786
* 146 148
= 1 37648
spec 37317 70 37318
refl 679
law 37651
subst 37649 679 37647 37650 37652
= 37645 9104
= 37644 1
* 17 148
= 1 37656
= 37656 1
= 37656 70
refl 23786
law 37660
subst 37659 70 12330 36547 37661
subst 37658 36910 36777 36931 37662
subst 37657 23786 36777 37663 37661
* 17 64
= 37287 1
* 1 69
= 37296 59
refl 37667
law 37669
subst 37668 69 10092 19325 37670
* 12330 5
spec 36541 5 36542
* 70 5
= 37308 12330
refl 37674
law 37676
subst 37675 70 12330 36547 37677
= 1 37308
spec 19196 5 36552
subst 37679 37674 37665 37680 37677
subst 37666 37674 37672 37678 37681
subst 37666 37672 37667 37673 37682
subst 37666 37667 36777 37671 37683
= 37644 621
refl 83
law 37686
subst 37685 59 64 23794 37687
subst 37655 37665 36777 37684 37688
subst 37655 36777 23786 37664 37689
refl 37643
law 37691
subst 37654 83 23786 37690 37692
subst 37646 37647 679 37653 37693
spec 35856 59 35857
subst 37642 37643 679 37694 37695
gen 37696
gen 37697
gen 37698
gen 37699
mp 684 37640 37700
intro 37701
spec 666 1 3968
mp 612 37703 3968
* 17 36439
s 37705
= 1649 37706
imp 37707 89
all 37708
imp 37709 89
s 59
* 6 37711
= 37712 670
spec 37708 37711 3968
s 64
* 193 37715
* 1 1
* 1 37717
s 37718
= 37716 37719
subst 9306 5 193 3968 9355
* 6 5
s 37722
* 31737 37723
= 37724 1
+ 37717 37718
+ 37717 37726
+ 37717 37727
+ 1 37728
+ 1 37729
+ 1 37730
+ 51 37731
+ 51 37732
* 193 193
* 193 37734
s 37735
* 6 6
* 6 37737
s 37738
= 1 37739
= 37739 1
+ 37732 51
+ 668 669
+ 668 37743
+ 668 37744
+ 5 37745
+ 5 37746
+ 5 37747
+ 51 37748
+ 37749 51
= 37750 1
+ 37731 51
+ 51 37752
+ 37748 51
+ 51 37754
= 37755 430
= 37754 1
+ 51 37730
+ 1 37758
spec 35970 37730 35972
+ 37730 51
+ 1 37761
+ 37747 51
+ 5 37763
= 37764 8
= 37763 1
+ 51 37729
+ 1 37767
spec 35970 37729 35972
+ 37729 51
+ 1 37770
+ 37746 51
+ 5 37772
= 37773 8
= 37772 1
+ 51 37728
+ 1 37776
spec 35970 37728 35972
+ 37728 51
+ 1 37779
+ 37745 51
+ 5 37781
= 37782 8
= 37781 1
+ 51 37727
+ 37717 37785
+ 668 430
+ 668 1
+ 51 37788
= 37787 37789
+ 36439 8
+ 36439 1
+ 5 37792
= 37791 37793
all 37794
spec 34 37717 3968
spec 37795 51 37796
spec 37790 37727 37797
+ 37727 51
+ 37717 37799
+ 37744 51
+ 668 37801
= 37802 37788
= 37801 1
+ 51 37726
+ 37717 37805
spec 37790 37726 37797
+ 37726 51
+ 37717 37808
+ 37743 51
+ 668 37810
= 37811 37788
= 37810 1
+ 51 37718
+ 37717 37814
spec 37790 37718 37797
+ 37718 51
+ 37717 37817
+ 669 51
+ 668 37819
= 37820 37788
+ 669 1
+ 1 669
= 37822 37823
spec 15 37718 3968
spec 37824 51 37825
refl 37818
law 37827
subst 37821 37817 37814 37826 37828
+ 37743 1
+ 668 37822
= 37830 37831
+ 36439 5
+ 37833 1
= 37834 37791
all 37835
spec 23 37717 3968
spec 37836 37718 37837
spec 37832 51 37838
subst 37813 37818 37815 37829 37839
subst 37813 37815 37805 37816 37840
refl 37809
law 37842
subst 37812 37808 37805 37841 37843
+ 37744 1
+ 668 37830
= 37845 37846
spec 37836 37726 37837
spec 37847 51 37848
subst 37804 37809 37806 37844 37849
subst 37804 37806 37785 37807 37850
refl 37800
law 37852
subst 37803 37799 37785 37851 37853
+ 37745 1
+ 668 37845
= 37855 37856
spec 37836 37727 37837
spec 37857 51 37858
subst 37784 37800 37786 37854 37859
subst 37784 37786 37776 37798 37860
refl 37780
law 37862
subst 37783 37779 37776 37861 37863
+ 37746 1
+ 5 37855
= 37865 37866
spec 22 37728 9050
spec 37867 51 37868
subst 37775 37780 37777 37864 37869
subst 37775 37777 37767 37778 37870
refl 37771
law 37872
subst 37774 37770 37767 37871 37873
+ 37747 1
+ 5 37865
= 37875 37876
spec 22 37729 9050
spec 37877 51 37878
subst 37766 37771 37768 37874 37879
subst 37766 37768 37758 37769 37880
refl 37762
law 37882
subst 37765 37761 37758 37881 37883
+ 37748 1
+ 5 37875
= 37885 37886
spec 22 37730 9050
spec 37887 51 37888
subst 37757 37762 37759 37884 37889
subst 37757 37759 37732 37760 37890
refl 37753
law 37892
subst 37756 37752 37732 37891 37893
+ 37749 1
+ 51 37885
= 37895 37896
spec 5124 37731 5125
spec 37897 51 37898
subst 37751 37753 37733 37894 37899
s 37732
= 1 37750
+ 37732 0
s 37903
+ 37749 0
s 37905
= 37906 193
add0 37732
law 37908
refl 37904
law 37910
subst 37907 37903 37732 37909 37911
addS 37732 0
law 37913
subst 37751 37904 37901 37912 37914
refl 37742
law 37916
subst 37902 37742 37901 37915 37917
= 37739 193
= 37738 1
+ 1 37717
+ 1 37921
+ 51 37922
* 430 37923
+ 5 668
+ 5 37925
+ 51 37926
* 3984 37927
= 37928 1
+ 1 37727
+ 37923 37930
+ 5 37744
+ 37927 37932
= 37933 1
+ 37922 37930
+ 51 37935
+ 37926 37932
+ 51 37937
= 37938 430
= 37937 1
+ 37921 37930
+ 1 37941
+ 37925 37932
+ 5 37943
= 37944 8
= 37943 1
+ 37717 37930
+ 1 37947
+ 668 37932
+ 5 37949
= 37950 8
+ 668 8
+ 5 37788
= 37952 37953
spec 37795 1 37796
spec 37954 37727 37955
refl 37948
law 37957
subst 37951 37947 37729 37956 37958
+ 37925 1
= 37960 37953
spec 22 37717 9050
spec 37961 37930 37962
subst 37946 37948 37730 37959 37963
refl 37942
law 37965
subst 37945 37941 37730 37964 37966
+ 37926 1
+ 5 37960
= 37968 37969
spec 22 37921 9050
spec 37970 37930 37971
subst 37940 37942 37731 37967 37972
refl 37936
law 37974
subst 37939 37935 37731 37973 37975
+ 37927 1
+ 51 37968
= 37977 37978
spec 5124 37922 5125
spec 37979 37930 37980
subst 37934 37936 37732 37976 37981
* 51 37923
* 1 37923
+ 37983 37984
* 51 37927
* 5 37927
+ 37986 37987
= 37988 1
+ 37923 37984
+ 37927 37987
= 37991 37977
= 37987 1
* 1 37922
+ 52 37994
* 5 37926
+ 18601 37996
= 37997 1
+ 1 37994
+ 5 37996
= 38000 8
= 37996 1
* 1 37921
+ 37717 38003
* 5 37925
+ 668 38005
= 38006 37788
* 5 8
+ 668 59
= 38008 38009
spec 73 1 18612
spec 38010 37717 38011
refl 38004
law 38013
subst 38007 38003 37726 38012 38014
spec 38010 37921 38011
subst 38002 38004 37727 38015 38016
refl 37999
law 38018
subst 38001 37994 37727 38017 38019
+ 1 37996
= 37997 38021
refl 37995
law 38023
subst 38022 52 1 18605 38024
subst 37998 37999 37930 38020 38025
spec 18611 37922 18613
subst 37993 37995 37930 38026 38027
refl 37990
law 38029
subst 37992 37984 37930 38028 38030
+ 1 37987
= 37988 38032
= 37986 1
* 51 37922
+ 7650 38035
* 51 37926
+ 7650 38037
= 38038 1
+ 51 38035
+ 51 38037
= 38041 430
= 38037 1
* 51 37921
+ 55 38044
* 51 37925
+ 358 38046
= 38047 1
+ 1 38044
+ 5 38046
= 38050 8
= 38046 1
* 51 37717
+ 55 38053
* 51 668
+ 358 38055
= 38056 1
+ 1 38053
+ 5 38055
= 38059 8
spec 56 37717 3968
refl 38058
law 38062
subst 38060 38053 37717 38061 38063
+ 1 38055
= 38056 38065
refl 38054
law 38067
subst 38066 55 1 9077 38068
subst 38057 38058 37921 38064 38069
spec 7363 37717 9082
subst 38052 38054 37921 38070 38071
refl 38049
law 38073
subst 38051 38044 37921 38072 38074
+ 1 38046
= 38047 38076
refl 38045
law 38078
subst 38077 55 1 9077 38079
subst 38048 38049 37922 38075 38080
spec 7363 37921 9082
subst 38043 38045 37922 38081 38082
refl 38040
law 38084
subst 38042 38035 37922 38083 38085
+ 1 38037
= 38038 38087
refl 38036
law 38089
subst 38088 7650 51 7689 38090
subst 38039 38040 37923 38086 38091
spec 7696 37922 7697
subst 38034 38036 37923 38092 38093
refl 37985
law 38095
subst 38033 37983 37923 38094 38096
subst 37989 37990 37931 38031 38097
spec 7433 1 7434
spec 7432 37923 38099
subst 37929 37985 37931 38098 38100
subst 37929 37931 37732 37982 38101
* 430 37734
* 3984 37737
= 38104 7430
= 37737 1
* 430 430
* 3984 3984
= 38108 1
+ 430 37921
spec 5123 37921 37032
* 1 430
+ 7694 38112
* 51 3984
* 5 3984
+ 38114 38115
= 38116 1
+ 430 38112
+ 3984 38115
= 38119 3993
= 38115 1
+ 52 37717
+ 18601 668
+ 1 668
= 38123 38124
refl 38122
law 38126
subst 38125 52 1 18605 38127
spec 18611 1 18613
subst 38121 38122 37921 38128 38129
refl 38118
law 38131
subst 38120 38112 37921 38130 38132
+ 1 38115
= 38116 38134
= 38114 1
+ 7650 358
= 38137 1
+ 51 55
+ 51 358
= 38140 430
refl 38139
law 38142
subst 38141 55 1 9077 38143
= 38137 18690
refl 7695
law 38146
subst 38145 7650 51 7689 38147
subst 38138 38139 430 38144 38148
spec 7696 1 7697
subst 38136 7695 430 38149 38150
refl 38113
law 38152
subst 38135 7694 430 38151 38153
subst 38117 38118 38110 38133 38154
spec 7432 430 38099
subst 38109 38113 38110 38155 38156
subst 38109 38110 37923 38111 38157
* 430 193
* 3984 6
= 38160 7430
refl 38159
law 38162
subst 38161 193 430 37053 38163
* 1 6
= 37737 38165
refl 37734
law 38167
subst 38166 193 430 37053 38168
subst 38106 38159 38107 38164 38169
subst 38106 38107 37923 38158 38170
refl 38103
law 38172
subst 38105 37734 37923 38171 38173
* 1 37737
= 37738 38175
refl 37735
law 38177
subst 38176 193 430 37053 38178
subst 37920 38103 37924 38174 38179
subst 37920 37924 37732 38102 38180
refl 37736
law 38182
subst 37919 37735 37732 38181 38183
subst 37741 37901 37742 37918 38184
subst 37741 37742 37733 37900 38185
subst 37740 37736 37733 38186 38183
+ 51 37921
* 8248 38188
+ 51 3984
+ 51 37925
* 38190 38191
= 38192 1
+ 1 37930
+ 51 38194
+ 38188 38195
+ 5 37932
+ 51 38197
+ 38191 38198
= 38199 1
+ 37921 38195
+ 51 38201
+ 37925 38198
+ 51 38203
= 38204 430
= 38203 1
+ 37717 38195
+ 1 38207
+ 668 38198
+ 5 38209
= 38210 8
= 38209 1
+ 37717 38194
+ 51 38213
+ 668 38197
+ 51 38215
= 38216 430
= 38215 1
spec 37954 37930 37955
subst 38218 37948 37730 37959 38219
refl 38214
law 38221
subst 38217 38213 37730 38220 38222
spec 37790 38194 37797
subst 38212 38214 37758 38223 38224
refl 38208
law 38226
subst 38211 38207 37758 38225 38227
spec 37961 38195 37962
subst 38206 38208 37759 38228 38229
subst 38206 37759 37732 37760 38230
refl 38202
law 38232
subst 38205 38201 37732 38231 38233
+ 38191 1
+ 51 37960
= 38235 38236
spec 5124 37921 5125
spec 38237 38195 38238
subst 38200 38202 37733 38234 38239
* 51 38188
* 430 38188
+ 38241 38242
* 51 38191
* 3984 38191
+ 38244 38245
= 38246 1
+ 38188 38242
+ 38191 38245
= 38249 38235
= 38245 1
+ 1 37726
+ 38188 38252
+ 5 37743
+ 38191 38254
= 38255 1
+ 37921 38252
+ 51 38257
+ 37925 38254
+ 51 38259
= 38260 430
= 38259 1
+ 37717 38252
+ 1 38263
+ 668 38254
+ 5 38265
= 38266 8
spec 37954 37726 37955
refl 38264
law 38269
subst 38267 38263 37930 38268 38270
spec 37961 38252 37962
subst 38262 38264 38194 38271 38272
refl 38258
law 38274
subst 38261 38257 38194 38273 38275
spec 38237 38252 38238
subst 38256 38258 38195 38276 38277
* 1 38188
+ 38241 38279
* 5 38191
+ 38244 38281
= 38282 1
+ 38188 38279
+ 38191 38281
= 38285 38235
= 38281 1
+ 52 38003
+ 18601 38005
= 38289 1
+ 1 38003
+ 5 38005
= 38292 8
refl 38291
law 38294
subst 38293 38003 37726 38012 38295
+ 1 38005
= 38289 38297
refl 38288
law 38299
subst 38298 52 1 18605 38300
subst 38290 38291 38252 38296 38301
spec 18611 37921 18613
subst 38287 38288 38252 38302 38303
refl 38284
law 38305
subst 38286 38279 38252 38304 38306
+ 1 38281
= 38282 38308
= 38244 1
+ 7650 38044
+ 7650 38046
= 38312 1
+ 51 38044
+ 51 38046
= 38315 430
refl 38314
law 38317
subst 38316 38044 37921 38072 38318
= 38312 38076
refl 38311
law 38321
subst 38320 7650 51 7689 38322
subst 38313 38314 38188 38319 38323
spec 7696 37921 7697
subst 38310 38311 38188 38324 38325
refl 38280
law 38327
subst 38309 38241 38188 38326 38328
subst 38283 38284 38253 38307 38329
spec 7432 38188 38099
subst 38251 38280 38253 38330 38331
subst 38251 38253 38195 38278 38332
refl 38248
law 38334
subst 38250 38242 38195 38333 38335
+ 1 38245
= 38246 38337
refl 38243
law 38339
subst 38338 38241 38188 38326 38340
subst 38247 38248 38196 38336 38341
* 38190 1
+ 55 7430
= 38343 38344
spec 7433 430 7434
spec 38345 38188 38346
subst 38193 38243 38196 38342 38347
subst 38193 38196 37733 38240 38348
* 193 1
s 38350
* 8248 38351
* 38190 37723
= 38353 38343
= 37723 1
+ 37921 51
+ 37925 51
= 38357 1
+ 51 37717
+ 1 38359
spec 35970 37717 35972
+ 37717 51
+ 1 38362
+ 668 51
+ 5 38364
= 38365 8
= 37788 38124
spec 15 37717 3968
spec 38367 51 38368
refl 38363
law 38370
subst 38366 38362 38359 38369 38371
spec 37961 51 37962
subst 38358 38363 38360 38372 38373
subst 38358 38360 38188 38361 38374
s 37921
= 1 38357
+ 37921 0
s 38378
+ 37925 0
s 38380
= 38381 193
add0 37921
law 38383
refl 38379
law 38385
subst 38382 38378 37921 38384 38386
addS 37921 0
law 38388
subst 38358 38379 38376 38387 38389
refl 38356
law 38391
subst 38377 38356 38376 38390 38392
= 37723 193
= 37722 1
* 430 1
* 3984 5
= 38397 1
+ 55 37717
+ 358 668
= 38400 38124
refl 38399
law 38402
subst 38401 55 1 9077 38403
spec 7432 1 38099
subst 38398 38399 37921 38404 38405
= 37722 64
refl 38350
law 38408
subst 38407 193 430 37053 38409
subst 38395 38396 37921 38406 38410
refl 38351
law 38412
subst 38394 38350 37921 38411 38413
subst 38355 38376 38356 38393 38414
subst 38355 38356 38188 38375 38415
refl 38352
law 38417
subst 38354 38351 38188 38416 38418
* 1 37723
= 37724 38420
s 193
= 31737 1
+ 430 51
+ 3984 51
= 38425 1
+ 51 7730
+ 51 37010
= 38428 430
refl 38427
law 38430
subst 38429 7730 430 37037 38431
spec 5123 51 37032
subst 38426 38427 8248 38432 38433
s 430
= 1 38425
+ 430 0
s 38437
+ 3984 0
s 38439
= 38440 193
add0 430
law 38442
refl 38438
law 38444
subst 38441 38437 430 38443 38445
addS 430 0
law 38447
subst 38426 38438 38435 38446 38448
refl 38424
law 38450
subst 38436 38424 38435 38449 38451
= 31737 193
refl 38422
law 38454
subst 38453 193 430 37053 38455
subst 38423 38435 38424 38452 38456
subst 38423 38424 8248 38434 38457
* 38422 38351
refl 38459
law 38460
subst 38421 38422 8248 38458 38461
subst 37725 38352 38189 38419 38462
subst 37725 38189 37733 38349 38463
subst 37725 37733 37736 38187 38464
subst 37720 193 5 37721 38465
mp 37713 37714 38466
intro 38467
mp 37710 3968 38468
intro 38469
gen 38470
mp 196 37704 38471
intro 38472
dne 38473
intro 38474
gen 38475
mp 676 37702 38476
intro 38477
spec 14543 1 14544
mp 612 38479 3968
mp 14541 38480 24507
intro 38481
mp 192 24519 38482
intro 38483
gen 38484
mp 667 38478 38485
intro 38486
imp 25011 651
imp 612 38488
all 38489
imp 38490 655
imp 38491 89
imp 38492 89
imp 612 38493
imp 38494 89
imp 38495 89
all 38496
imp 38497 89
imp 663 38498
all 38499
imp 24440 651
imp 612 38501
all 38502
imp 38503 200
imp 38504 89
imp 38505 89
imp 612 38506
imp 38507 89
imp 38508 89
all 38509
imp 38510 89
ind 663
= 59 168
imp 38513 89
all 38514
imp 38515 89
imp 24440 38516
imp 612 38517
all 38518
imp 102 89
imp 38519 38520
imp 38521 89
imp 38522 89
imp 434 38523
imp 38524 89
spec 38509 193 3968
mp 434 3968 36982
= 430 0
imp 38528 89
all 38529
imp 38530 89
spec 181 0 3968
imp 108 612
imp 608 38533
all 38534
spec 125 51 3968
spec 38535 1 38536
spec 38534 0 38537
mp 612 38538 3968
mp 24440 38539 3968
mp 38531 38532 38540
intro 38541
dne 38542
intro 38543
intro 38544
gen 38545
mp 38519 3968 38546
mp 102 38547 34013
intro 38548
mp 38522 38527 38549
intro 38550
mp 38525 38526 38551
intro 38552
mp 38511 38512 38553
= 8 238
imp 38555 89
all 38556
imp 38557 89
imp 38558 651
imp 612 38559
all 38560
imp 868 89
imp 38561 38562
imp 38563 89
imp 38564 89
imp 612 38565
imp 38566 89
imp 38567 89
all 38568
imp 38569 89
* 5 168
= 430 38571
imp 38572 89
all 38573
imp 38574 89
* 17 261
= 59 38576
imp 38577 89
all 38578
imp 38579 89
imp 25011 38580
imp 612 38581
all 38582
= 113 38571
imp 38584 89
all 38585
imp 38586 89
imp 38587 89
imp 38583 38588
imp 38589 89
imp 38590 89
imp 38575 38591
imp 38592 89
spec 38568 38165 3968
= 430 168
imp 38595 89
all 38596
imp 38597 89
spec 619 1 3968
spec 618 6 38599
mp 612 38600 3968
spec 434 5 3968
mp 38598 38601 38602
mp 38575 3968 38603
= 1 168
imp 38605 89
= 70 112
imp 38607 89
all 38608
imp 38609 89
= 70 148
imp 38611 89
all 38612
imp 38613 89
imp 38610 38614
spec 632 1 3968
spec 631 5 38616
spec 38615 168 38617
imp 692 740
imp 612 38619
spec 38620 1 3968
mp 612 38621 3968
spec 634 17 36322
spec 209 168 36320
mp 25011 38624 3968
mp 38606 38625 3968
mp 278 38623 38626
mp 647 38622 38627
mp 651 38618 38628
mp 38580 3968 38629
intro 38630
= 64 38571
spec 38578 5 3968
= 12330 38576
subst 9361 1 168 3968 9365
= 266 17693
spec 66 168 3968
spec 38636 5 38637
subst 38634 168 1 38635 38638
mp 38632 38633 38639
intro 38640
mp 38580 3968 38641
intro 38642
mp 38606 38631 38643
intro 38644
dne 38645
intro 38646
intro 38647
gen 38648
mp 38583 3968 38649
= 8 38571
imp 38651 89
all 38652
imp 38653 89
spec 33199 1 33200
spec 6664 38165 38655
mp 121 38656 3968
spec 642 1 3968
spec 641 6 38658
mp 38598 38659 38602
mp 38654 38657 38660
mp 38587 38650 38661
intro 38662
mp 38590 38604 38663
intro 38664
mp 38593 38594 38665
intro 38666
intro 38667
mp 121 3968 3968
intro 38669
intro 38670
mp 656 3968 38671
intro 38672
dne 38673
mp 121 38668 38674
intro 38675
mp 654 3968 3968
intro 38677
intro 38678
mp 656 3968 38679
intro 38680
dne 38681
mp 654 38676 38682
intro 38683
mp 657 3968 3968
intro 38685
intro 38686
mp 659 3968 38687
intro 38688
dne 38689
mp 657 38684 38690
intro 38691
mp 659 3968 33355
intro 38693
dne 38694
mp 612 38692 38695
intro 38696
mp 660 38697 3968
mp 38570 3968 38698
intro 38699
gen 38700
mp 662 3968 38701
intro 38702
dne 38703
intro 38704
gen 38705
mp 38500 38554 38706
gen 38707
mp 665 38487 38708
intro 38709
+ 15206 1
= 38711 69
imp 38712 89
all 38713
imp 38714 89
= 25 15206
imp 38716 89
all 38717
imp 38718 89
= 113 15209
imp 38720 89
all 38721
imp 38722 89
+ 15209 1
= 38724 5
imp 38725 89
all 38726
imp 38727 89
imp 38728 121
imp 38723 38729
spec 6665 18601 6667
spec 38730 59 38731
= 5 18601
spec 6697 18601 6698
= 1 15206
refl 18601
law 38736
subst 38735 18601 5 34695 38737
mp 38733 38734 38738
mp 38719 38732 38739
= 38724 148
imp 38741 89
all 38742
imp 38743 89
imp 612 38744
imp 25420 38745
= 147 14454
imp 38747 89
all 38748
imp 38749 89
imp 108 38750
imp 25476 38751
all 38752
= 3317 112
imp 38754 89
all 38755
imp 38756 89
+ 19159 1
= 38758 148
imp 38759 89
all 38760
imp 38761 89
imp 108 38762
imp 38757 38763
all 38764
all 38765
spec 157 5 3968
spec 38766 5 38767
spec 38753 51 38768
spec 38746 1 38769
mp 25816 38770 33388
mp 612 38771 3968
mp 38715 38740 38772
intro 38773
gen 38774
gen 38775
mp 643 38710 38776
intro 38777
+ 2678 1
= 38779 37010
imp 38780 89
all 38781
imp 38782 89
= 7276 18
imp 38784 89
all 38785
imp 38786 89
imp 38787 6662
all 38788
spec 166 5 3968
spec 38789 1 38790
spec 164 51 38791
= 169 37010
imp 38793 89
all 38794
imp 38795 89
= 38779 168
imp 38797 89
all 38798
imp 38799 89
= 2443 261
imp 38801 89
all 38802
imp 38803 89
= 2443 5
imp 38805 89
all 38806
imp 38807 89
imp 11986 38808
imp 38804 38809
= 18739 17
imp 38811 89
all 38812
imp 38813 89
imp 108 22821
imp 38814 38815
all 38816
spec 125 37010 3968
spec 38817 6 38818
spec 38810 7730 38819
= 37010 6
imp 37013 38808
spec 110 37010 3968
spec 38822 6 38823
subst 38605 6 3984 37025 12031
subst 37013 3984 6 38825 37011
mp 38821 38824 38826
mp 38800 38820 38827
= 7 37010
imp 38829 89
all 38830
imp 38831 89
= 401 168
imp 38833 89
all 38834
imp 38835 89
imp 186 11986
imp 38836 38837
spec 11995 193 11997
spec 38838 7730 38839
mp 173 38840 3968
= 193 7730
imp 37035 186
spec 110 193 3968
spec 38843 7730 38844
subst 37038 7730 430 37037 37051
subst 37035 430 7730 38846 37053
mp 38842 38845 38847
mp 38832 38841 38848
mp 38796 38828 38849
mp 38783 38792 38850
intro 38851
gen 38852
gen 38853
mp 636 38778 38854
intro 38855
= 9104 677
imp 38857 89
all 38858
imp 38859 89
* 112 64
= 38861 69
spec 38858 64 3968
* 127 10092
= 38864 1
* 621 5
* 14454 17
= 38867 12330
refl 38866
law 38869
subst 38868 621 17 3968 38870
= 1 38867
spec 28210 1 28211
spec 19154 5 38873
subst 38872 38866 38861 38874 38870
subst 38865 38866 69 38871 38875
mp 38862 38863 38876
intro 38877
mp 38860 3968 38878
intro 38879
gen 38880
mp 624 3968 38881
intro 38882
dne 38883
intro 38884
gen 38885
gen 38886
gen 38887
mp 633 38856 38888
intro 38889
+ 7650 1
= 38891 69
imp 38892 89
all 38893
imp 38894 89
= 430 7650
imp 38896 89
all 38897
imp 38898 89
= 38891 5
imp 38900 89
all 38901
imp 38902 89
imp 38903 612
imp 38899 38904
spec 38535 7650 38536
spec 38905 59 38906
= 51 7650
= 51 1
imp 38909 612
spec 110 51 3968
spec 38910 7650 38911
= 1 7650
refl 7650
law 38914
subst 38913 7650 51 7689 38915
mp 38908 38912 38916
mp 38899 38907 38917
= 38891 148
imp 38919 89
all 38920
imp 38921 89
imp 612 38922
imp 802 38923
= 34226 14454
imp 38925 89
all 38926
imp 38927 89
imp 108 38928
imp 688 38929
all 38930
spec 34241 5 34242
spec 38931 51 38932
spec 38924 1 38933
mp 608 38934 3968
mp 612 38935 3968
mp 38895 38918 38936
intro 38937
intro 38938
gen 38939
gen 38940
mp 620 38890 38941
intro 38942
imp 12299 29920
imp 38944 89
imp 38945 89
imp 372 38946
imp 38947 89
imp 38948 89
all 38949
imp 38950 89
imp 38951 89
all 38952
imp 38953 89
imp 12326 104
imp 38954 38955
all 38956
all 38957
imp 602 38958
all 38959
imp 376 480
all 38961
all 38962
imp 38963 1564
imp 38964 89
imp 38965 89
imp 372 38966
imp 38967 89
imp 38968 89
all 38969
imp 38970 89
imp 38971 89
all 38972
imp 38973 89
imp 38963 414
imp 38975 89
imp 38976 89
imp 372 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
imp 38982 89
all 38983
imp 38984 89
imp 38985 104
imp 38974 38986
all 38987
all 38988
ind 602
imp 376 532
all 38991
all 38992
imp 38993 414
imp 38994 89
imp 38995 89
imp 372 38996
imp 38997 89
imp 38998 89
all 38999
imp 39000 89
imp 39001 89
all 39002
imp 39003 89
imp 39004 426
spec 428 17 3968
spec 39005 1 39006
mp 38985 39007 3968
subst 9361 1 51 39008 9365
spec 39005 5 39006
mp 38974 39010 3968
subst 6696 51 1 39009 39011
intro 39012
intro 39013
gen 39014
gen 39015
mp 38989 38990 39016
imp 1197 12375
all 39018
all 39019
imp 39020 1216
imp 39021 89
imp 39022 89
imp 372 39023
imp 39024 89
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
all 39029
imp 39030 89
= 17 9013
imp 39032 89
imp 39031 39033
imp 39034 89
imp 39035 89
all 39036
imp 32369 29979
imp 39038 89
imp 39039 89
imp 372 39040
imp 39041 89
imp 39042 89
all 39043
imp 39044 89
imp 39045 89
all 39046
imp 39047 89
imp 1162 32419
all 39049
all 39050
imp 39051 19041
imp 39052 89
imp 39053 89
imp 372 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
imp 39059 89
all 39060
imp 39061 89
= 5 7499
imp 39063 89
imp 39062 39064
imp 39065 89
imp 39066 89
all 39067
imp 39068 89
imp 39048 39069
imp 463 32419
all 39071
all 39072
imp 39073 500
imp 39074 89
imp 39075 89
imp 372 39076
imp 39077 89
imp 39078 89
all 39079
imp 39080 89
imp 39081 89
all 39082
imp 39083 89
imp 515 32464
all 39085
all 39086
imp 39087 551
imp 39088 89
imp 39089 89
imp 372 39090
imp 39091 89
imp 39092 89
all 39093
imp 39094 89
imp 39095 89
all 39096
imp 39097 89
= 5 19165
imp 39099 89
imp 39098 39100
imp 39101 89
imp 39102 89
all 39103
imp 39104 89
imp 39084 39105
all 39106
spec 573 112 3968
spec 39107 17 39108
spec 39070 5 39109
mp 38954 39110 3968
= 17 7499
imp 39112 89
imp 39062 39113
imp 39114 89
imp 39115 89
all 39116
imp 32369 30020
imp 39118 89
imp 39119 89
imp 372 39120
imp 39121 89
imp 39122 89
all 39123
imp 39124 89
imp 39125 89
all 39126
imp 39127 89
imp 32422 30047
imp 39129 89
imp 39130 89
imp 372 39131
imp 39132 89
imp 39133 89
all 39134
imp 39135 89
imp 39136 89
all 39137
imp 39138 89
imp 1110 32464
all 39140
all 39141
imp 39142 6864
imp 39143 89
imp 39144 89
imp 372 39145
imp 39146 89
imp 39147 89
all 39148
imp 39149 89
imp 39150 89
all 39151
imp 39152 89
imp 39153 39100
imp 39154 89
imp 39155 89
all 39156
imp 39157 89
imp 39139 39158
imp 463 32464
all 39160
all 39161
imp 39162 500
imp 39163 89
imp 39164 89
imp 372 39165
imp 39166 89
imp 39167 89
all 39168
imp 39169 89
imp 39170 89
all 39171
imp 39172 89
* 5 1449
s 39174
+ 39175 1
= 39176 383
imp 39177 89
all 39178
imp 39179 89
+ 388 39174
= 127 39181
imp 39182 89
all 39183
imp 39184 89
imp 39185 89
imp 39180 39186
imp 39187 89
imp 307 39188
imp 515 39189
all 39190
all 39191
imp 39192 551
imp 39193 89
imp 39194 89
imp 372 39195
imp 39196 89
imp 39197 89
all 39198
imp 39199 89
imp 39200 89
all 39201
imp 39202 89
= 5 21584
imp 39204 89
imp 39203 39205
imp 39206 89
imp 39207 89
all 39208
imp 39209 89
imp 39173 39210
all 39211
spec 573 127 3968
spec 39212 112 39213
spec 39159 5 39214
mp 39128 39215 3968
= 9036 1
mp 39112 3968 3968
intro 39218
intro 39219
mp 39114 3968 39220
intro 39221
dne 39222
subst 18730 17 7499 39223 18926
= 9036 19165
imp 39051 1182
imp 39226 89
imp 39227 89
imp 372 39228
imp 39229 89
imp 39230 89
all 39231
imp 39232 89
imp 39233 89
all 39234
imp 39235 89
imp 39142 1147
imp 39237 89
imp 39238 89
imp 372 39239
imp 39240 89
imp 39241 89
all 39242
imp 39243 89
imp 39244 89
all 39245
imp 39246 89
imp 39153 6696
imp 39247 39248
imp 1332 39189
all 39250
all 39251
imp 39252 2042
imp 39253 89
imp 39254 89
imp 372 39255
imp 39256 89
imp 39257 89
all 39258
imp 39259 89
imp 39260 89
all 39261
imp 39262 89
imp 39252 20044
imp 39264 89
imp 39265 89
imp 372 39266
imp 39267 89
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
all 39272
imp 39273 89
imp 39274 104
imp 39263 39275
all 39276
spec 39277 5 3968
spec 39249 1 39278
= 112 1035
imp 39280 89
imp 39236 39281
mp 39236 3968 3968
intro 39283
intro 39284
mp 39282 3968 39285
intro 39286
dne 39287
mp 39236 39279 39288
mp 39062 3968 3968
intro 39290
intro 39291
mp 39114 3968 39292
intro 39293
dne 39294
mp 39062 39289 39295
refl 1035
law 39297
subst 39225 5 1 39296 39298
subst 39217 7499 17 39224 39299
mp 39280 3968 3968
intro 39301
intro 39302
mp 39282 3968 39303
intro 39304
dne 39305
subst 26110 1035 17 39300 39306
mp 25049 3968 39307
intro 39308
gen 39309
mp 39117 39216 39310
intro 39311
dne 39312
mp 37 3968 39313
intro 39314
gen 39315
mp 39037 39111 39316
intro 39317
dne 39318
intro 39319
intro 39320
gen 39321
gen 39322
intro 39323
gen 39324
mp 38960 39017 39325
gen 39326
mp 604 38943 39327
intro 39328
imp 39037 89
= 112 7499
imp 39331 89
imp 39062 39332
imp 39333 89
imp 39334 89
all 39335
imp 39336 89
= 127 19165
imp 39338 89
imp 39153 39339
imp 39340 89
imp 39341 89
all 39342
imp 39343 89
spec 39342 1 3968
= 377 12367
imp 39346 89
all 39347
imp 39348 89
imp 39349 89
imp 12366 39350
imp 39351 89
imp 30194 39352
imp 1197 39353
all 39354
all 39355
imp 39356 30218
imp 39357 89
imp 39358 89
imp 30187 39359
imp 39360 89
imp 39361 89
all 39362
imp 39363 89
spec 39060 17 3968
= 519 30243
imp 39366 89
all 39367
imp 39368 89
+ 30248 517
= 240 39370
imp 39371 89
all 39372
imp 39373 89
imp 39374 89
imp 39369 39375
imp 39376 89
imp 978 39377
imp 515 39378
all 39379
all 39380
imp 39381 30157
imp 39382 89
imp 39383 89
imp 30241 39384
imp 39385 89
spec 39362 5 3968
= 12362 30283
imp 39388 89
all 39389
imp 39390 89
+ 30288 12360
= 377 39392
imp 39393 89
all 39394
imp 39395 89
imp 39396 89
imp 39391 39397
imp 39398 89
imp 30280 39399
imp 24275 39400
= 32406 30300
imp 39402 89
all 39403
imp 39404 89
+ 30305 32404
= 464 39406
imp 39407 89
all 39408
imp 39409 89
imp 39410 89
imp 39405 39411
imp 39412 89
imp 835 39413
imp 3411 39414
all 39415
spec 39416 5 3968
spec 39401 1 39417
mp 12296 39418 30333
mp 978 39419 3968
intro 39420
intro 39421
gen 39422
gen 39423
mp 39381 3968 39424
mp 30156 39425 3968
intro 39426
mp 39383 30267 39427
intro 39428
mp 39386 39387 39429
intro 39430
mp 39364 39365 39431
intro 39432
mp 39062 3968 39433
= 380 30352
imp 39435 89
all 39436
imp 39437 89
+ 30357 378
= 112 39439
imp 39440 89
all 39441
imp 39442 89
imp 39443 89
imp 39438 39444
imp 39445 89
spec 30406 7499 30475
mp 30377 39447 3968
= 467 30379
imp 39449 89
all 39450
imp 39451 89
+ 30384 465
= 127 39453
imp 39454 89
all 39455
imp 39456 89
imp 39457 89
imp 39452 39458
imp 39459 89
imp 30499 39460
imp 30485 39461
imp 12296 39378
all 39463
spec 39464 127 3968
spec 39462 1 39465
mp 30481 39466 30519
mp 30156 39467 3968
mp 39446 39448 39468
mp 39331 39434 39469
intro 39470
mp 39334 39345 39471
intro 39472
mp 39344 3968 39473
intro 39474
gen 39475
mp 30158 30172 39476
intro 39477
dne 39478
intro 39479
mp 501 3968 30536
intro 39481
dne 39482
mp 499 39480 39483
intro 39484
mp 483 3968 3968
intro 39486
intro 39487
mp 501 3968 39488
intro 39489
dne 39490
mp 483 39485 39491
intro 39492
mp 502 3968 3968
intro 39494
intro 39495
mp 504 3968 39496
intro 39497
dne 39498
mp 502 39493 39499
intro 39500
mp 504 3968 30560
intro 39502
dne 39503
mp 372 39501 39504
intro 39505
mp 505 39506 3968
mp 39337 3968 39507
intro 39508
gen 39509
mp 507 3968 39510
intro 39511
dne 39512
mp 39330 3968 39513
intro 39514
gen 39515
mp 510 3968 39516
intro 39517
dne 39518
intro 39519
gen 39520
gen 39521
gen 39522
mp 574 39329 39523
intro 39524
imp 316 89
all 39526
+ 779 5
= 39528 17
imp 39529 89
all 39530
imp 39531 89
imp 39532 89
imp 340 39533
imp 39534 89
imp 39535 89
all 39536
imp 39537 89
* 193 5
spec 446 39539 3968
spec 39538 17 39540
imp 348 89
all 39542
imp 39543 89
spec 39542 1 3968
= 39528 240
imp 39546 89
all 39547
imp 39548 89
imp 39549 89
imp 340 39550
imp 39551 89
imp 39552 348
* 705 1
+ 39554 5
= 39555 377
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
imp 31231 39560
imp 39561 89
imp 39562 31240
all 39563
= 309 464
imp 39565 89
all 39566
imp 39567 89
imp 39568 89
imp 298 39569
imp 39570 89
= 464 300
imp 39572 89
all 39573
imp 39574 89
imp 39575 89
imp 298 39576
imp 39577 89
imp 39571 39578
all 39579
all 39580
spec 451 112 3968
spec 39581 17 39582
spec 39564 5 39583
spec 39553 1 39584
mp 316 39585 3968
mp 307 39545 39586
intro 39587
mp 39544 3968 39588
intro 39589
gen 39590
mp 39527 39541 39591
intro 39592
dne 39593
gen 39594
gen 39595
gen 39596
mp 458 39525 39597
intro 39598
mp 298 3968 3968
intro 39600
intro 39601
mp 315 3968 39602
intro 39603
dne 39604
mp 298 3968 39605
mp 313 3968 3968
intro 39607
intro 39608
mp 315 3968 39609
intro 39610
dne 39611
spec 331 1 3968
+ 34121 17
= 39614 42
= 779 328
spec 66 294 3968
spec 39616 1 39617
refl 309
law 39619
subst 39615 308 299 39618 39620
= 1 39614
subst 39622 309 127 3968 39620
subst 29738 309 300 39621 39623
mp 301 39613 39624
intro 39625
mp 333 3968 39626
intro 39627
gen 39628
mp 312 39612 39629
intro 39630
dne 39631
mp 304 39606 39632
intro 39633
intro 39634
gen 39635
gen 39636
gen 39637
gen 39638
mp 452 39599 39639
intro 39640
= 279 168
imp 39642 89
all 39643
imp 39644 89
imp 39645 89
imp 278 39646
imp 39647 89
imp 39648 89
all 39649
imp 39650 89
imp 445 39651
all 39652
= 7 168
imp 39654 89
all 39655
imp 39656 89
+ 1649 5
= 39658 0
imp 39659 89
all 39660
imp 39661 89
imp 39662 89
imp 39657 39663
imp 39664 89
imp 39665 89
all 39666
imp 39667 89
ind 445
+ 58 0
= 39670 0
imp 39671 89
all 39672
imp 39673 89
imp 39674 89
imp 434 39675
imp 39676 89
spec 39666 0 3968
* 193 0
+ 39679 0
= 39680 0
spec 39672 0 3968
* 6 0
+ 39683 0
= 39684 1
mul0 193
law 39686
add0 39679
law 39688
subst 39685 39679 0 39687 39689
mp 39681 39682 39690
intro 39691
mp 39674 38527 39692
intro 39693
mp 39677 39678 39694
intro 39695
mp 39668 39669 39696
+ 249 5
= 39698 261
imp 39699 89
all 39700
imp 39701 89
imp 39702 89
imp 25679 39703
imp 39704 89
imp 39705 89
all 39706
imp 39707 89
mp 439 3968 3968
intro 39709
intro 39710
mp 441 3968 39711
intro 39712
dne 39713
+ 26479 5
= 39715 238
imp 39716 89
all 39717
imp 39718 89
imp 39719 89
imp 36199 39720
imp 39721 89
imp 39722 89
all 39723
imp 39724 89
= 6 261
imp 39726 89
= 24956 238
imp 39728 89
all 39729
imp 39730 89
+ 249 168
= 39732 261
imp 39733 89
all 39734
imp 39735 89
imp 39736 89
imp 39731 39737
imp 39738 89
spec 39723 6 3968
imp 12025 89
imp 39741 25006
imp 11986 39742
spec 210 6 3968
spec 39743 261 39744
mp 33394 39745 3968
mp 39727 39746 3968
mp 39731 3968 39747
+ 266 6
= 39749 168
spec 39734 1 3968
+ 246 168
= 39752 1
s 279
+ 246 17
s 39755
= 39756 193
refl 39754
law 39758
subst 39757 279 17 3968 39759
addS 266 5
law 39761
subst 39753 39754 168 39760 39762
mp 39750 39751 39763
intro 39764
mp 39736 39748 39765
intro 39766
mp 39739 39740 39767
intro 39768
mp 39725 3968 39769
intro 39770
+ 249 0
= 39772 261
imp 39773 89
all 39774
imp 39775 89
imp 39776 89
imp 26343 39777
imp 39778 89
spec 39723 0 3968
spec 434 112 3968
mp 26343 3968 39781
* 261 193
+ 39783 0
= 39784 168
spec 39774 193 3968
* 238 6
+ 39787 0
= 39788 1
+ 266 261
+ 246 238
= 39791 1
+ 64 1
+ 64 168
= 39793 39794
= 1 238
subst 38605 6 261 3968 12031
refl 261
law 39798
subst 39796 261 6 39797 39799
+ 58 6
refl 39801
law 39802
subst 39795 6 261 39800 39803
subst 39792 39749 168 39763 39804
mulS 261 1
law 39806
add0 39783
law 39808
subst 39789 39783 39790 39807 39809
subst 39789 39790 168 39805 39810
mp 39785 39786 39811
intro 39812
mp 39776 39782 39813
intro 39814
mp 39779 39780 39815
intro 39816
mp 39725 3968 39817
intro 39818
mp 39727 39771 39819
intro 39820
dne 39821
mp 39725 3968 39822
intro 39823
gen 39824
mp 438 39714 39825
intro 39826
dne 39827
intro 39828
mp 278 3968 3968
intro 39830
intro 39831
mp 441 3968 39832
intro 39833
dne 39834
mp 278 39829 39835
mp 39708 3968 39836
intro 39837
gen 39838
mp 444 3968 39839
intro 39840
dne 39841
intro 39842
gen 39843
mp 39653 39697 39844
gen 39845
mp 447 39641 39846
intro 39847
imp 97 434
spec 175 0 3968
spec 39849 1 39850
mp 97 39851 24471
gen 39852
mp 435 39848 39853
intro 39854
mp 415 3968 30670
intro 39856
dne 39857
mp 413 30667 39858
intro 39859
mp 400 3968 3968
intro 39861
intro 39862
mp 415 3968 39863
intro 39864
dne 39865
mp 400 39860 39866
intro 39867
mp 416 3968 3968
intro 39869
intro 39870
mp 418 3968 39871
intro 39872
dne 39873
mp 416 39868 39874
intro 39875
mp 418 3968 30560
intro 39877
dne 39878
mp 372 39876 39879
intro 39880
mp 419 39881 3968
mp 30585 3968 39882
intro 39883
gen 39884
mp 421 3968 39885
intro 39886
dne 39887
mp 30584 3968 39888
intro 39889
gen 39890
mp 424 3968 39891
intro 39892
dne 39893
intro 39894
gen 39895
gen 39896
mp 429 39855 39897
intro 39898
+ 779 17
= 39900 240
imp 39901 89
all 39902
imp 39903 89
imp 39904 89
imp 327 39905
imp 39906 89
+ 34267 112
= 39908 377
imp 39909 89
all 39910
imp 39911 89
imp 39912 89
imp 34102 39913
imp 39914 89
= 7 33467
imp 39916 89
all 39917
imp 39918 89
+ 34267 5
= 39920 377
imp 39921 89
all 39922
imp 39923 89
imp 39924 89
imp 39919 39925
imp 39926 89
imp 39927 6696
imp 39915 39928
+ 34279 17
= 39930 464
imp 39931 89
all 39932
imp 39933 89
imp 39934 89
imp 33506 39935
imp 39936 89
= 7 33502
imp 39938 89
all 39939
imp 39940 89
+ 34279 5
= 39942 464
imp 39943 89
all 39944
imp 39945 89
imp 39946 89
imp 39941 39947
imp 39948 89
imp 39949 104
imp 39937 39950
all 39951
= 267 516
imp 39953 89
all 39954
imp 39955 89
imp 39956 89
imp 265 39957
imp 39958 89
= 279 516
imp 39960 89
all 39961
imp 39962 89
imp 39963 89
imp 278 39964
imp 39965 89
imp 39966 104
imp 39959 39967
all 39968
all 39969
spec 291 127 3968
spec 39970 293 39971
spec 39952 5 39972
spec 39929 1 39973
+ 33472 5
= 377 39975
imp 39976 89
all 39977
imp 39978 89
imp 39979 89
imp 39919 39980
imp 39981 89
imp 39982 39927
+ 34301 5
= 39984 464
imp 39985 89
all 39986
imp 39987 89
imp 39988 89
imp 826 39989
imp 39990 89
imp 835 39991
all 39992
= 516 300
imp 39994 89
all 39995
imp 39996 89
imp 39997 89
imp 298 39998
imp 39999 89
= 309 516
imp 40001 89
all 40002
imp 40003 89
imp 40004 89
imp 298 40005
imp 40006 89
imp 40000 40007
all 40008
all 40009
spec 320 127 3968
spec 40010 112 40011
spec 39993 17 40012
spec 39983 5 40013
mp 336 40014 3968
mp 39907 39974 40015
spec 39983 1 40013
mp 348 40017 3968
mp 39552 40016 40018
intro 40019
intro 40020
gen 40021
gen 40022
gen 40023
gen 40024
gen 40025
mp 355 39899 40026
intro 40027
mp 306 3968 39602
intro 40029
dne 40030
mp 298 3968 40031
spec 39902 1 3968
= 39614 1
subst 40034 300 127 34043 39621
mp 310 40033 40035
intro 40036
mp 39904 3968 40037
intro 40038
gen 40039
mp 303 34036 40040
intro 40041
dne 40042
mp 313 40032 40043
intro 40044
intro 40045
gen 40046
gen 40047
gen 40048
gen 40049
mp 321 40028 40050
intro 40051
imp 251 89
all 40053
= 247 39755
= 14416 22136
imp 40056 26088
spec 29783 17 29784
spec 40057 246 40058
+ 27111 127
= 40060 1
+ 26479 112
+ 27111 112
= 40062 40063
imp 647 6696
imp 121 40065
spec 214 5 3968
spec 40066 1 40067
= 401 241
imp 40069 89
all 40070
imp 40071 89
+ 536 112
= 40073 377
+ 26479 127
= 40075 377
imp 40076 204
imp 40074 40077
imp 24810 40078
+ 1201 127
= 40080 464
+ 27471 240
= 40082 464
imp 40083 204
imp 40081 40084
imp 24899 40085
all 40086
= 3284 1131
imp 40088 89
all 40089
imp 40090 89
+ 1167 240
= 40092 516
+ 27333 17
= 40094 516
imp 40095 204
imp 40093 40096
imp 40091 40097
all 40098
all 40099
+ 1132 112
= 40101 954
* 1131 1
+ 40103 17
= 40104 954
imp 40105 204
imp 40102 40106
imp 25365 40107
all 40108
all 40109
all 40110
= 247 1106
= 250 1106
imp 40113 204
imp 40112 40114
imp 245 40115
all 40116
all 40117
all 40118
all 40119
spec 259 240 3968
spec 40120 127 40121
spec 40111 17 40122
spec 40100 112 40123
spec 40087 1 40124
spec 40079 5 40125
mp 40072 40126 3968
mp 251 40127 3968
mp 248 40128 3968
mp 108 40068 40129
= 40060 377
= 40062 377
imp 40132 647
imp 40131 40133
imp 23837 40134
+ 1201 240
= 40136 464
+ 27471 127
= 40138 464
imp 40139 204
imp 40137 40140
imp 23897 40141
all 40142
+ 1167 377
= 40144 516
imp 40145 40096
imp 25263 40146
all 40147
all 40148
spec 40111 112 40122
spec 40149 17 40150
spec 40143 5 40151
spec 40135 1 40152
mp 245 40153 3968
mp 248 40154 3968
mp 251 40155 3968
mp 204 40130 40156
subst 9306 5 1 40157 9355
subst 9361 1 5 40158 9365
refl 39755
law 40160
subst 40064 5 1 40159 40161
= 1 40073
refl 250
law 40164
subst 40163 250 240 3968 40165
subst 29673 250 39755 40162 40166
subst 40061 240 39755 40167 3968
mp 40055 40059 40168
mp 25049 3968 40169
intro 40170
gen 40171
mp 40054 3968 40172
intro 40173
dne 40174
mp 37 3968 40175
intro 40176
gen 40177
mp 270 3968 40178
intro 40179
dne 40180
intro 40181
mp 283 3968 3968
intro 40183
intro 40184
mp 285 3968 40185
intro 40186
dne 40187
mp 283 40182 40188
intro 40189
mp 285 3968 39832
intro 40191
dne 40192
mp 278 40190 40193
intro 40194
mp 286 40195 3968
intro 40196
mp 271 3968 3968
intro 40198
intro 40199
mp 273 3968 40200
intro 40201
dne 40202
mp 271 40197 40203
intro 40204
mp 265 3968 3968
intro 40206
intro 40207
mp 273 3968 40208
intro 40209
dne 40210
mp 265 40205 40211
intro 40212
mp 274 40213 3968
intro 40214
intro 40215
gen 40216
gen 40217
gen 40218
gen 40219
mp 292 40052 40220
intro 40221
s 40060
+ 40223 1
= 40224 40060
imp 40225 89
all 40226
imp 40227 89
spec 181 247 3968
+ 40073 1
= 40230 40060
imp 40231 89
all 40232
imp 40233 89
= 40224 40073
imp 40235 89
all 40236
imp 40237 89
+ 27114 240
s 40239
+ 40240 1
+ 14461 127
= 40241 40242
imp 40243 89
all 40244
imp 40245 89
+ 40242 1
= 40247 5
imp 40248 89
all 40249
imp 40250 89
= 40241 5
imp 40252 89
all 40253
imp 40254 89
imp 40251 40255
imp 40246 40256
* 1166 127
+ 40258 377
s 40259
+ 40260 1
= 40261 17
imp 40262 89
all 40263
imp 40264 89
= 40261 5
imp 40266 89
all 40267
imp 40268 89
imp 108 40269
imp 40265 40270
all 40271
s 247
spec 125 40273 3968
spec 40272 250 40274
spec 40257 247 40275
+ 27111 241
+ 40277 1
= 40278 40073
imp 40279 89
all 40280
imp 40281 89
= 40224 40277
imp 40283 89
all 40284
imp 40285 89
+ 27114 459
= 40241 40287
imp 40288 89
all 40289
imp 40290 89
+ 40287 1
= 40292 5
imp 40293 89
all 40294
imp 40295 89
imp 40296 40255
imp 40291 40297
spec 40272 39791 40274
spec 40298 250 40299
+ 27111 238
+ 40301 1
= 40302 40277
imp 40303 89
all 40304
imp 40305 89
= 40224 40301
imp 40307 89
all 40308
imp 40309 89
+ 27114 241
= 40241 40311
imp 40312 89
all 40313
imp 40314 89
+ 40311 1
= 40316 5
imp 40317 89
all 40318
imp 40319 89
imp 40320 40255
imp 40315 40321
+ 246 261
spec 40272 40323 40274
spec 40322 39791 40324
= 40273 40323
= 40223 1
imp 40327 40255
spec 110 40273 3968
spec 40328 40323 40329
= 1 40301
addS 246 112
law 40332
refl 40323
law 40334
subst 40331 40323 40273 40333 40335
mp 40326 40330 40336
mp 40310 40325 40337
+ 27111 1
= 40339 27111
imp 40340 89
all 40341
imp 40342 89
+ 27114 1
= 40344 27114
imp 40345 89
all 40346
imp 40347 89
+ 27114 5
= 40316 40349
imp 40350 89
all 40351
imp 40352 89
imp 18947 40353
imp 40348 40354
+ 40258 1
= 40356 40258
imp 40357 89
all 40358
imp 40359 89
+ 40258 17
+ 40361 1
+ 40258 5
= 40362 40363
imp 40364 89
all 40365
imp 40366 89
imp 108 40367
imp 40360 40368
all 40369
+ 31890 1
= 40371 112
imp 40372 89
all 40373
imp 40374 89
+ 31890 17
+ 40376 1
= 40377 135
imp 40378 89
all 40379
imp 40380 89
imp 108 40381
imp 40375 40382
all 40383
all 40384
spec 144 246 3968
spec 40385 246 40386
spec 40370 261 40387
spec 40355 238 40388
spec 92 246 3968
mp 40343 40389 40390
mp 245 40391 3968
mp 40306 40338 40392
mp 40286 40300 40393
+ 536 1
= 40395 40073
imp 40396 89
all 40397
imp 40398 89
= 40278 536
imp 40400 89
all 40401
imp 40402 89
= 40292 14461
imp 40404 89
all 40405
imp 40406 89
= 14462 5
imp 40408 89
all 40409
imp 40410 89
imp 40411 40296
imp 40407 40412
+ 40258 1166
+ 40414 1
= 40415 17
imp 40416 89
all 40417
imp 40418 89
= 40415 5
imp 40420 89
all 40421
imp 40422 89
imp 108 40423
imp 40419 40424
all 40425
spec 125 39791 3968
spec 40426 249 40427
spec 40413 250 40428
* 241 168
+ 40430 1
= 40431 536
imp 40432 89
all 40433
imp 40434 89
= 40278 40430
imp 40436 89
all 40437
imp 40438 89
* 459 261
= 40292 40440
imp 40441 89
all 40442
imp 40443 89
+ 40440 1
= 40445 5
imp 40446 89
all 40447
imp 40448 89
imp 40449 40296
imp 40444 40450
spec 40426 39787 40427
spec 40451 249 40452
= 39791 39787
= 40277 1
imp 40455 40296
spec 110 39791 3968
spec 40456 39787 40457
= 1 40430
mulS 238 5
law 40460
refl 39787
law 40462
subst 40459 39787 39791 40461 40463
mp 40454 40458 40464
mp 40439 40453 40465
= 40445 1201
imp 40467 89
all 40468
imp 40469 89
imp 11986 40470
imp 30485 40471
= 1390 1166
imp 40473 89
all 40474
imp 40475 89
= 14471 1167
imp 40477 89
all 40478
imp 40479 89
imp 108 40480
imp 40476 40481
all 40482
* 1131 17
+ 40484 1
= 40485 148
imp 40486 89
all 40487
imp 40488 89
imp 108 40489
imp 24208 40490
all 40491
all 40492
spec 157 238 3968
spec 40493 238 40494
spec 40483 6 40495
spec 40472 1 40496
mp 30481 40497 30519
mp 186 40498 3968
mp 40435 40466 40499
mp 40403 40429 40500
= 250 250
spec 40397 17 3968
mp 40502 40503 40165
intro 40504
mp 40399 40501 40505
mp 40282 40394 40506
mp 40238 40276 40507
= 250 247
= 40073 1
imp 40510 40251
spec 110 250 3968
spec 40511 247 40512
= 1 40060
refl 247
law 40515
subst 40514 247 240 3968 40516
subst 40510 240 247 40517 3968
mp 40509 40513 40518
mp 40234 40508 40519
mp 40228 40229 40520
intro 40521
mp 186 40522 30717
intro 40523
dne 40524
intro 40525
intro 40526
intro 40527
gen 40528
gen 40529
gen 40530
gen 40531
gen 40532
gen 40533
mp 260 40222 40534
intro 40535
imp 9361 89
spec 209 5 36320
imp 655 647
spec 206 5 3968
spec 40539 1 40540
mp 200 40541 3968
mp 204 40538 40542
spec 6697 1 6698
subst 9361 1 5 3968 9365
mp 104 40544 40545
mp 108 3968 40546
intro 40547
mp 40537 40543 40548
intro 40549
gen 40550
gen 40551
mp 237 40536 40552
intro 40553
imp 117 89
= 221 220
= 220 14554
imp 40557 25051
imp 2003 40558
= 14554 221
= 112 5
imp 40560 40561
imp 6662 40562
all 40563
spec 226 5 3968
spec 40564 17 40565
spec 40559 1 40566
imp 38562 692
spec 206 17 3968
spec 40568 5 40569
mp 40555 40570 3968
mp 703 40567 40571
* 112 6
= 1 40573
refl 220
law 40575
subst 40574 220 221 3968 40576
mp 40556 40572 40577
subst 9306 5 17 40578 9355
mp 37 3968 40579
intro 40580
= 14554 220
imp 40582 25049
imp 132 40583
imp 33196 14561
all 40585
spec 226 17 3968
spec 40586 5 40587
spec 40584 1 40588
mp 117 40589 3968
mp 222 40590 3968
mp 37 3968 40591
intro 40592
mp 40555 40581 40593
intro 40594
dne 40595
intro 40596
gen 40597
gen 40598
gen 40599
mp 230 40554 40600
intro 40601
= 38165 0
= 127 128
= 1 5090
refl 14422
law 40606
subst 40605 14422 112 14426 40607
subst 40604 0 1 24507 40608
subst 26110 113 17 3968 40609
intro 40610
= 39793 0
= 28447 0
imp 40613 191
spec 218 64 3968
spec 40614 1 40615
+ 10092 5
= 40617 1
= 1 38571
mulS 1 5
law 40620
refl 38165
law 40622
subst 40619 38165 39793 40621 40623
subst 40618 38165 0 3968 40624
mp 40612 40616 40625
mp 191 40611 40626
intro 40627
+ 40573 38165
+ 40573 0
= 40629 40630
+ 1 38571
= 40632 9439
= 38571 0
imp 40633 40634
+ 1 38576
= 40636 13
= 38576 5
imp 40637 40638
all 40639
spec 46 38165 3968
spec 40640 0 40641
spec 40635 40573 40642
* 127 168
+ 40644 38571
= 40645 1
* 113 6
* 7275 168
= 40648 1
* 17 6
* 112 168
= 40651 1
+ 40644 0
= 1 40653
add0 40573
law 40655
refl 40630
law 40657
subst 40654 40630 40573 40656 40658
= 1 40644
refl 40573
law 40661
subst 40660 40573 40650 3968 40662
subst 40652 40573 40630 40659 40663
= 40648 2579
refl 40647
law 40666
subst 40665 113 17 3968 40667
subst 40649 40650 40630 40664 40668
+ 9460 112
+ 64 40670
+ 1 40671
= 1 40648
* 22136 3984
+ 5 127
* 40675 4167
= 40676 1
+ 1 64
+ 40678 40670
+ 37264 1
+ 5 28447
= 40680 40681
spec 22 64 9050
spec 40682 40670 40683
* 1 3984
* 112 3984
+ 40685 40686
* 5 4167
* 127 4167
+ 40688 40689
= 40690 1
+ 40678 40686
+ 37264 40689
= 40693 40680
= 40689 1
+ 112 9460
spec 14417 9460 14418
+ 15209 148
* 127 51
+ 40699 146
= 40700 1
+ 112 148
+ 127 146
= 40703 128
refl 40702
law 40705
subst 40704 148 9460 14255 40706
= 40700 14403
spec 53 112 3968
refl 40698
law 40710
subst 40708 15209 112 40709 40711
subst 40701 40702 40696 40707 40712
* 127 430
+ 40699 9104
= 40714 40715
spec 18671 51 18672
spec 40716 5 40717
subst 40695 40698 40696 40713 40718
subst 40695 40696 40670 40697 40719
refl 40692
law 40721
subst 40694 40686 40670 40720 40722
+ 1 40689
= 40690 40724
= 40688 1
+ 52 64
+ 18601 10092
+ 1 10092
= 40728 40729
refl 40727
law 40731
subst 40730 52 1 18605 40732
spec 18611 5 18613
subst 40726 40727 40678 40733 40734
refl 40687
law 40736
subst 40725 40685 40678 40735 40737
subst 40691 40692 40679 40723 40738
* 40675 1
+ 59 9104
= 40740 40741
spec 79 112 34743
spec 40742 3984 40743
subst 40677 40687 40679 40739 40744
subst 40677 40679 40672 40684 40745
* 22136 6
* 40675 168
= 40748 40740
refl 40747
law 40750
subst 40749 6 3984 37025 40751
spec 14417 1 14418
subst 40665 113 22136 40753 40667
subst 40649 40747 40674 40752 40754
subst 40649 40674 40672 40746 40755
subst 40673 40647 40672 40756 40667
+ 40670 40678
+ 7096 127
+ 40759 37264
= 40760 1
+ 64 112
+ 1 40762
+ 9460 40763
+ 10092 127
+ 5 40765
+ 7096 40766
= 40767 1
+ 9460 40762
+ 1 40769
+ 7096 40765
+ 5 40771
= 40772 8
+ 7096 28447
+ 10092 14247
= 40774 40775
spec 17987 64 17988
spec 40776 112 40777
refl 40770
law 40779
subst 40773 40769 40671 40778 40780
spec 17987 1 17988
spec 36473 40762 40782
subst 40768 40770 40672 40781 40783
+ 112 40678
+ 9460 40785
+ 127 37264
+ 7096 40787
= 40788 14247
= 40787 1
+ 112 64
+ 1 40791
+ 127 10092
+ 5 40793
= 40794 8
spec 14417 64 14418
refl 40792
law 40797
subst 40795 40791 40762 40796 40798
spec 22867 64 35032
subst 40790 40792 40763 40799 40800
refl 40786
law 40802
subst 40789 40785 40763 40801 40803
+ 40759 1
+ 7096 128
= 40805 40806
spec 18005 112 18006
spec 40807 40678 40808
subst 40761 40786 40764 40804 40809
subst 40761 40764 40672 40784 40810
+ 40670 38165
+ 40759 38571
= 40813 40805
= 38571 1
= 38571 59
subst 40816 6 3984 37025 40623
subst 40815 40685 40678 40735 40817
refl 40812
law 40819
subst 40814 38165 40678 40818 40820
= 40645 40632
= 40644 1
= 40644 9104
subst 40824 6 3984 37025 40662
subst 40823 40686 40670 40720 40825
refl 40629
law 40827
subst 40822 40573 40670 40826 40828
subst 40646 40812 40758 40821 40829
subst 40646 40758 40672 40811 40830
subst 40646 40672 40647 40757 40831
subst 40646 40647 40630 40669 40832
mp 40631 40643 40833
mp 40603 40628 40834
mp 25049 3968 40835
intro 40836
gen 40837
mp 116 3968 40838
intro 40839
dne 40840
intro 40841
intro 40842
gen 40843
gen 40844
gen 40845
mp 227 40602 40846
intro 40847
+ 5 193
= 40849 0
= 193 0
imp 40850 40851
imp 217 40852
all 40853
= 9439 0
imp 40855 1102
ind 217
mp 40856 40857 32211
= 9 0
nz 8
law 40860
s 18
= 40862 1
+ 17 6
= 1 40864
addS 5 1
law 40866
refl 40849
law 40868
subst 40865 40849 9 40867 40869
subst 40863 40849 0 3968 40870
mp 40859 40861 40871
intro 40872
dne 40873
intro 40874
intro 40875
gen 40876
mp 40854 40858 40877
gen 40878
mp 219 40848 40879
intro 40880
spec 31718 1 31719
mp 108 40882 3968
mp 187 40883 3968
mp 186 32216 40884
mp 204 40885 3968
mp 25811 32185 40886
intro 40887
dne 40888
intro 40889
intro 40890
gen 40891
gen 40892
mp 215 40881 40893
intro 40894
spec 1996 1 3968
= 23039 1
= 1 133
refl 135
law 40899
subst 40898 135 17 3968 40900
subst 18730 17 135 40901 18926
= 23039 128
+ 51 22136
+ 112 193
+ 127 6
= 1 40906
= 40906 1
+ 127 3984
= 40909 1
+ 51 7275
= 40911 430
refl 22864
law 40913
subst 40912 113 22136 40753 40914
spec 17834 1 17840
subst 40910 22864 40904 40915 40916
= 40906 128
refl 40905
law 40919
subst 40918 193 430 37053 40920
subst 40908 22863 40904 40917 40921
subst 40907 40905 40904 40922 40920
+ 3998 5
= 40924 1
+ 3998 1
= 40926 17833
spec 5124 112 5125
spec 40927 1 40928
subst 40925 22864 40904 40915 40929
= 23039 13
refl 401
law 40932
subst 40931 261 2775 14436 40933
subst 40897 3840 40904 40930 40934
subst 40897 40904 40905 40923 40935
subst 40903 193 5 37721 40936
subst 40897 135 17 40902 40937
mp 1961 40896 40938
intro 40939
mp 1998 3968 40940
intro 40941
gen 40942
mp 196 24520 40943
intro 40944
dne 40945
mp 1964 3968 40946
intro 40947
= 112 113
= 1 14422
refl 22142
law 40951
subst 40950 22142 17 22146 40952
subst 40949 0 1 24507 40953
subst 23885 25 5 3968 40954
mp 37 3968 40955
intro 40956
dne 40957
mp 1964 3968 40958
intro 40959
mp 192 40948 40960
intro 40961
dne 40962
mp 1964 3968 40963
intro 40964
gen 40965
mp 107 3968 40966
intro 40967
dne 40968
intro 40969
intro 40970
gen 40971
gen 40972
mp 211 40895 40973
intro 40974
imp 1607 24965
all 40976
imp 206 40977
all 40978
imp 97 89
imp 40980 24440
all 40981
ind 206
mp 97 3968 24471
intro 40984
dne 40985
intro 40986
gen 40987
mp 40982 40983 40988
spec 175 1 3968
spec 174 17 40990
spec 40568 1 3968
= 239 6
imp 40993 89
all 40994
imp 40995 89
imp 868 40996
spec 175 17 3968
spec 40997 1 40998
mp 121 40999 3968
subst 11992 193 5 37721 41000
mp 1964 3968 41001
intro 41002
mp 655 40992 41003
mp 647 40991 41004
subst 38558 193 5 37721 41005
mp 24329 3968 41006
intro 41007
gen 41008
mp 196 24520 41009
intro 41010
dne 41011
mp 24965 3968 41012
intro 41013
spec 97 6 3968
subst 25011 0 1 24507 41015
mp 24965 3968 41016
intro 41017
mp 192 41014 41018
intro 41019
dne 41020
intro 41021
gen 41022
intro 41023
gen 41024
mp 40979 40989 41025
mp 207 40975 41026
intro 41027
imp 40851 89
= 6 193
imp 41030 89
all 41031
imp 41032 89
imp 41029 41033
imp 198 41034
all 41035
imp 1102 89
= 0 193
imp 41038 89
all 41039
imp 41040 89
imp 41037 41041
ind 198
mp 1102 3968 24474
intro 41044
dne 41045
intro 41046
mp 41042 41043 41047
= 193 193
spec 41031 1 3968
refl 193
law 41051
mp 41049 41050 41052
intro 41053
intro 41054
intro 41055
gen 41056
mp 41036 41048 41057
mp 199 41028 41058
intro 41059
spec 110 1 3968
spec 109 5 41061
subst 9306 5 1 3968 9355
mp 9361 41062 41063
mp 204 32217 41064
mp 25811 32185 41065
intro 41066
intro 41067
gen 41068
gen 41069
mp 190 41060 41070
intro 41071
nz 1
law 41073
= 40849 25844
+ 1 6
= 41076 9439
= 6 0
imp 41077 41078
+ 1 168
= 41080 13
= 168 5
imp 41081 41082
all 41083
spec 46 193 3968
spec 41084 0 41085
spec 41079 5 41086
= 40864 1
= 1 22142
refl 25844
law 41090
subst 41089 25844 5 26066 41091
subst 36996 5 25844 41092 3968
+ 17 3984
= 41094 1
+ 17 430
= 41096 37004
spec 34877 51 34878
spec 41097 1 41098
subst 41095 5122 36993 37003 41099
= 40864 25
subst 41101 193 430 37053 40869
subst 41088 35969 36993 41100 41102
subst 41088 36993 7 37030 41103
subst 41088 7 25844 41093 41104
mp 41075 41087 41105
mp 40851 41074 41106
mp 89 3968 41107
intro 41108
gen 41109
mp 179 3968 41110
intro 41111
dne 41112
intro 41113
gen 41114
mp 182 41072 41115
intro 41116
spec 38834 1 3968
= 14104 193
= 1 135
refl 25
law 41121
subst 41120 25 5 3968 41122
subst 9306 5 25 41123 9355
= 14104 1
+ 51 42
s 25
= 1 14105
= 14105 1
+ 42 51
+ 5 112
+ 41131 51
= 41132 1
+ 1 4167
spec 35970 17 35972
+ 1 2678
+ 5 2434
= 41137 8
refl 41136
law 41139
subst 41138 2678 4167 22139 41140
+ 41131 1
= 41142 34875
spec 22 17 9050
spec 41143 51 41144
subst 41133 41136 41134 41141 41145
subst 41133 41134 41126 41135 41146
s 42
= 1 41132
+ 42 0
s 41150
+ 41131 0
s 41152
= 41153 193
add0 42
law 41155
refl 41151
law 41157
subst 41154 41150 42 41156 41158
addS 42 0
law 41160
subst 41133 41151 41148 41159 41161
refl 41130
law 41163
subst 41149 41130 41148 41162 41164
= 14105 193
spec 22137 1 22138
refl 41127
law 41168
subst 41166 25 42 41167 41169
subst 41129 41148 41130 41165 41170
subst 41129 41130 41126 41147 41171
subst 41128 41127 41126 41172 41169
+ 2775 5
= 41174 1
+ 51 135
= 41176 430
refl 37004
law 41178
subst 41177 25 42 41167 41179
spec 22953 1 22954
subst 41175 37004 41126 41180 41181
= 14104 13
refl 169
law 41184
subst 41183 168 4167 22156 41185
subst 41125 4176 41126 41182 41186
subst 41125 41126 41127 41173 41187
subst 41119 25 5 41124 41188
mp 170 41118 41189
intro 41190
mp 38836 3968 41191
intro 41192
gen 41193
mp 107 3968 41194
intro 41195
dne 41196
intro 41197
gen 41198
gen 41199
mp 176 41117 41200
intro 41201
spec 130 1 3968
+ 113 5
= 41204 18
= 7276 113
= 7275 112
imp 41206 41207
= 32903 8
= 32902 5
imp 41209 41210
all 41211
spec 40 113 3968
spec 41212 17 41213
spec 41208 5 41214
+ 7275 17
= 41216 1
+ 1 41131
+ 133 5
= 1 41219
= 41219 1
+ 17 127
+ 41222 5
= 41223 1
+ 5 22136
spec 32 112 34893
+ 17 7275
= 41227 25
refl 34875
law 41229
subst 41228 113 22136 40753 41230
+ 41222 1
+ 17 128
= 41232 41233
spec 18019 112 18020
spec 41234 1 41235
subst 41224 34875 41225 41231 41236
subst 41224 41225 41218 41226 41237
= 41219 13
spec 14417 5 14418
refl 159
law 41241
subst 41239 135 41131 41240 41242
subst 41221 41142 41218 41238 41243
subst 41220 159 41218 41244 41242
+ 22136 5
+ 40675 17
= 41247 1
+ 1 135
+ 5 133
= 41250 8
refl 41249
law 41252
subst 41251 135 41131 41240 41253
+ 40675 1
= 41255 22866
spec 22 112 9050
spec 41256 5 41257
subst 41248 41249 41218 41254 41258
= 41216 42
refl 41204
law 41261
subst 41260 113 22136 40753 41262
subst 41217 41246 41218 41259 41263
subst 41217 41218 159 41245 41264
subst 41217 159 18 3968 41265
mp 41205 41215 41266
mp 114 41203 41267
intro 41268
mp 132 3968 41269
intro 41270
gen 41271
mp 162 3968 41272
intro 41273
dne 41274
intro 41275
gen 41276
gen 41277
gen 41278
mp 167 41202 41279
intro 41280
= 14333 146
imp 41282 89
all 41283
imp 41284 89
= 14345 3543
imp 41286 89
all 41287
imp 41288 89
+ 9460 9104
+ 3543 41290
= 41291 146
spec 41287 41290 3968
+ 7096 64
+ 11972 41294
= 41295 563
= 1 34488
refl 784
law 41298
subst 41297 784 127 3968 41299
subst 29689 127 784 41300 29799
* 34488 5
+ 7096 41302
+ 11972 41303
* 34488 1
= 41304 41305
= 1 7275
refl 113
law 41308
subst 41307 113 17 3968 41309
subst 18730 17 113 41310 18926
= 41304 1
+ 9460 1004
+ 7499 41313
+ 64 41314
* 784 113
* 34488 7275
= 1 41317
= 41317 1
+ 5 240
* 41320 22136
+ 17 377
* 41322 40675
= 41323 1
+ 64 9460
+ 7499 1004
+ 41325 41326
+ 10092 7096
+ 378 7155
+ 41328 41329
= 41330 1
+ 9460 41326
+ 64 41332
+ 7096 41329
+ 10092 41334
= 41335 28447
+ 7096 34562
+ 378 14247
= 41337 41338
spec 17987 7499 17988
spec 41339 1004 41340
refl 41333
law 41342
subst 41336 41332 41314 41341 41343
+ 41328 1
= 41345 40775
spec 29331 9460 29332
spec 41346 41326 41347
subst 41331 41333 41315 41344 41348
* 5 22136
* 240 22136
+ 41350 41351
* 17 40675
* 377 40675
+ 41353 41354
= 41355 1
+ 41325 41351
+ 41328 41354
= 41358 41345
= 41354 1
+ 7498 3543
+ 21760 11972
= 41362 1
+ 7499 3543
+ 378 11972
= 41365 34562
refl 41364
law 41367
subst 41366 3543 1004 28217 41368
+ 1 11972
= 41362 41370
refl 41361
law 41372
subst 41371 7498 7499 28261 41373
subst 41363 41364 41326 41369 41374
* 377 8
+ 21760 7517
= 41376 41377
spec 19351 1 19352
spec 41378 112 41379
subst 41360 41361 41326 41375 41380
refl 41357
law 41382
subst 41359 41351 41326 41381 41383
+ 1 41354
= 41355 41385
= 41353 1
+ 59 9460
+ 69 7096
= 41389 14248
refl 41388
law 41391
subst 41390 59 64 23794 41392
spec 72 112 28866
subst 41387 41388 41325 41393 41394
refl 41352
law 41396
subst 41386 41350 41325 41395 41397
subst 41356 41357 41327 41384 41398
* 41322 1
+ 70 7517
= 41400 41401
spec 28487 240 28488
spec 41402 22136 41403
subst 41324 41352 41327 41399 41404
subst 41324 41327 41315 41349 41405
* 41320 113
* 41322 7275
= 41408 41400
refl 41407
law 41410
subst 41409 113 22136 40753 41411
* 1 7275
= 41317 41413
spec 23546 5 23547
refl 41316
law 41416
subst 41414 784 41320 41415 41417
subst 41319 41407 41321 41412 41418
subst 41319 41321 41315 41406 41419
subst 41318 41316 41315 41420 41417
+ 7499 9460
+ 64 41422
+ 1004 41423
+ 378 7096
+ 10092 41425
+ 7155 41426
= 41427 1
+ 1004 41422
+ 64 41429
+ 7155 41425
+ 10092 41431
= 41432 28447
= 41431 1
+ 1004 9460
+ 7499 41435
+ 7155 7096
+ 378 41437
= 41438 34562
+ 1 7155
= 7157 41440
spec 15 1004 3968
spec 41441 9460 41442
refl 41436
law 41444
subst 41439 41435 41313 41443 41445
+ 7155 34562
+ 378 7157
= 41447 41448
+ 19108 8
+ 19108 1
+ 5 41451
= 41450 41452
all 41453
spec 34 1004 3968
spec 41454 7499 41455
spec 41449 9460 41456
subst 41434 41436 41314 41446 41457
refl 41430
law 41459
subst 41433 41429 41314 41458 41460
+ 7155 28447
+ 10092 7157
= 41462 41463
spec 41454 64 41455
spec 41464 41422 41465
subst 41428 41430 41315 41461 41466
+ 9460 17751
+ 1004 41468
+ 7155 41303
= 41470 7157
= 41303 1
+ 64 7499
+ 9460 41473
+ 10092 378
+ 7096 41475
= 41476 1
+ 9460 7499
+ 64 41478
+ 7096 378
+ 10092 41480
= 41481 28447
spec 14249 7499 14250
refl 41479
law 41484
subst 41482 41478 41422 41483 41485
spec 40776 7499 40777
subst 41477 41479 41423 41486 41487
= 41303 14247
= 41302 1
* 41320 1
* 41322 5
= 41492 1
+ 59 7498
+ 69 21760
= 41495 1
+ 64 7498
+ 10092 21760
= 41498 28447
refl 41497
law 41500
subst 41499 7498 7499 28261 41501
= 41495 28878
refl 41494
law 41504
subst 41503 59 64 23794 41505
subst 41496 41497 41473 41502 41506
spec 41402 1 41403
subst 41493 41494 41473 41507 41508
= 41302 64
refl 17751
law 41511
subst 41510 784 41320 41415 41512
subst 41490 41491 41473 41509 41513
refl 41468
law 41515
subst 41489 17751 41473 41514 41516
subst 41472 41474 41423 41488 41517
refl 41469
law 41519
subst 41471 41468 41423 41518 41520
+ 1 41303
= 41304 41522
+ 3543 41468
refl 41524
law 41525
subst 41523 3543 1004 28217 41526
subst 41312 41469 41424 41521 41527
subst 41312 41424 41315 41467 41528
subst 41312 41315 41316 41421 41529
subst 41306 113 17 41311 41530
subst 41296 784 127 41301 41531
mp 41292 41293 41532
intro 41533
mp 41289 3968 41534
intro 41535
gen 41536
mp 116 3968 41537
intro 41538
dne 41539
mp 41285 3968 41540
intro 41541
gen 41542
mp 131 3968 41543
intro 41544
dne 41545
intro 41546
intro 41547
gen 41548
gen 41549
gen 41550
gen 41551
mp 158 41281 41552
intro 41553
+ 1326 1
= 41555 133
imp 41556 89
all 41557
imp 41558 89
+ 14090 1
= 41560 1326
imp 41561 89
all 41562
imp 41563 89
+ 1326 8
= 41565 133
spec 41562 8 3968
+ 14090 18
= 41568 22136
+ 34488 1
= 41568 41570
= 41568 1
+ 112 240
+ 5 41573
+ 1 41574
+ 784 113
+ 34488 7275
= 1 41577
= 41577 1
+ 41320 22136
+ 41322 40675
= 41581 1
+ 1 41573
+ 5 41583
spec 32 41573 34893
+ 240 22136
+ 5 41586
+ 377 40675
+ 17 41588
= 41589 25
= 41588 1
+ 1 1326
+ 5 14090
= 41593 8
spec 23546 112 23547
refl 41592
law 41596
subst 41594 1326 41573 41595 41597
spec 26877 1 26878
spec 7607 112 41599
subst 41591 41592 41583 41598 41600
refl 41587
law 41602
subst 41590 41586 41583 41601 41603
+ 41322 1
+ 17 1397
= 41605 41606
spec 18019 240 18020
spec 41607 22136 41608
subst 41582 41587 41584 41604 41609
subst 41582 41584 41575 41585 41610
+ 41320 113
+ 41322 7275
= 41613 41605
refl 41612
law 41615
subst 41614 113 22136 40753 41616
+ 1 7275
= 41577 41618
refl 41576
law 41620
subst 41619 784 41320 41415 41621
subst 41579 41612 41580 41617 41622
subst 41579 41580 41575 41611 41623
subst 41578 41576 41575 41624 41621
+ 41573 13
+ 127 377
+ 41627 34634
= 41628 1
+ 1 41320
+ 112 41630
+ 5 41322
+ 127 41632
= 41633 1
+ 112 41320
+ 1 41635
+ 127 41322
+ 5 41637
= 41638 8
+ 127 25
= 41640 41233
spec 17838 5 17839
spec 41641 240 41642
refl 41636
law 41644
subst 41639 41635 41574 41643 41645
spec 22867 41320 35032
subst 41634 41636 41575 41646 41647
+ 240 13
+ 112 41649
+ 377 34634
+ 127 41651
= 41652 128
= 41651 1
+ 1 784
+ 5 34488
= 41656 8
refl 41655
law 41658
subst 41657 784 41320 41415 41659
spec 7607 5 41599
subst 41654 41655 41630 41660 41661
refl 41650
law 41663
subst 41653 41649 41630 41662 41664
+ 41627 1
+ 127 1397
= 41666 41667
spec 17854 240 17855
spec 41668 13 41669
subst 41629 41650 41631 41665 41670
subst 41629 41631 41575 41648 41671
+ 41573 8
+ 41627 18
= 41674 41666
refl 41673
law 41676
subst 41675 8 13 34835 41677
+ 1 18
= 41568 41679
refl 41565
law 41681
subst 41680 1326 41573 41595 41682
subst 41572 41673 41626 41678 41683
subst 41572 41626 41575 41672 41684
subst 41572 41575 41576 41625 41685
subst 41571 113 17 41311 41686
subst 41569 784 127 41301 41687
mp 41566 41567 41688
intro 41689
mp 41564 3968 41690
intro 41691
gen 41692
mp 116 3968 41693
intro 41694
dne 41695
mp 41559 3968 41696
intro 41697
gen 41698
mp 131 3968 41699
intro 41700
dne 41701
intro 41702
intro 41703
gen 41704
gen 41705
gen 41706
gen 41707
mp 145 41554 41708
intro 41709
= 7277 17
spec 38755 8 3968
+ 240 18
= 41713 1
= 41713 13
= 1 32902
subst 41716 7275 112 3968 33031
subst 24767 112 7275 41717 24769
+ 1 40675
+ 32902 5
= 1 41720
= 41720 1
+ 33203 5
= 41723 1
+ 5 14416
spec 32 127 34893
+ 17 784
= 41727 25
spec 5084 1 5085
refl 22866
law 41730
subst 41728 128 14416 41729 41731
+ 33203 1
+ 17 3317
= 41733 41734
spec 18019 127 18020
spec 41735 1 41736
subst 41724 22866 41725 41732 41737
subst 41724 41725 41719 41726 41738
= 41720 13
spec 5084 5 5085
refl 7276
law 41742
subst 41740 7275 40675 41741 41743
subst 41722 41255 41719 41739 41744
subst 41721 7276 41719 41745 41743
+ 127 13
+ 240 34634
= 41748 1
+ 5 32902
= 41750 8
refl 41618
law 41752
subst 41751 7275 40675 41741 41753
spec 7608 1 7609
spec 17837 5 41755
subst 41749 41618 41719 41754 41756
= 41713 3317
refl 7277
law 41759
subst 41758 8 13 34835 41760
subst 41714 41747 41719 41757 41761
subst 41714 41719 7276 41746 41762
subst 41715 7275 112 41718 41763
subst 41714 113 17 41311 41764
mp 41711 41712 41765
intro 41766
mp 38757 3968 41767
intro 41768
gen 41769
mp 116 3968 41770
intro 41771
dne 41772
mp 6662 3968 41773
intro 41774
gen 41775
mp 116 3968 41776
intro 41777
dne 41778
intro 41779
intro 41780
gen 41781
gen 41782
gen 41783
mp 126 41710 41784
intro 41785
= 25844 1
spec 106 0 3968
= 22142 1
subst 41789 5 1 3968 26066
mp 41787 41788 41790
intro 41791
intro 41792
gen 41793
gen 41794
mp 111 41786 41795
intro 41796
= 7730 193
spec 100 51 3968
= 1 6
subst 41800 193 430 37053 41052
subst 37039 430 193 41801 37037
mp 41798 41799 41802
intro 41803
gen 41804
mp 103 41797 41805
intro 41806
spec 95 1 3968
spec 3 1 3968
mp 3 41808 41809
intro 41810
gen 41811
mp 98 41807 41812
intro 41813
= 9439 1
spec 90 0 3968
mp 41815 41816 37043
intro 41817
gen 41818
mp 93 41814 41819
intro 41820
* 69 193
* 17 221
= 41822 41823
imp 84 41824
all 41825
* 5 17207
= 1228 41827
ind 84
* 69 0
= 41830 1
* 5 0
* 17 0
= 41833 70
= 1 41832
mul0 1
law 41836
refl 17207
law 41838
subst 41835 17207 0 41837 41839
refl 41832
law 41841
subst 41834 0 17207 41840 41842
= 1 41833
mul0 5
law 41845
subst 41844 41832 0 41846 41842
subst 14541 41832 41827 41843 41847
mul0 59
law 41849
subst 41831 0 41827 41848 41850
mp 41828 41829 41851
* 677 6
= 41853 1
+ 82 69
* 677 5
+ 41856 677
= 41857 1
+ 83 69
+ 37644 677
= 41860 1
+ 59 5
* 17 41862
+ 69 17
* 112 41864
= 41865 621
= 1 40650
mulS 5 1
law 41868
refl 221
law 41870
subst 41867 221 41862 41869 41871
refl 41863
law 41873
subst 41866 41862 221 41872 41874
= 1 41865
+ 69 1
* 112 41877
+ 37644 621
= 41878 41879
spec 15248 59 15249
spec 41880 5 41881
subst 41876 41863 41859 41882 41874
subst 41861 41863 41823 41875 41883
= 41857 36806
refl 41855
law 41886
subst 41885 82 83 3968 41887
subst 41858 41859 41823 41884 41888
mulS 69 1
law 41890
subst 41854 41855 41823 41889 41891
intro 41892
gen 41893
mp 41826 41852 41894
gen 41895
gen 41896
mp 87 41821 41897
intro 41898
* 26415 5
= 41900 1
* 1 18
* 5 26415
= 41903 1
+ 12330 64
+ 9460 10092
= 41906 1
+ 70 64
+ 148 10092
+ 148 1
= 41909 41910
spec 66 1 3968
spec 65 5 41912
refl 41908
law 41914
subst 41911 64 59 41913 41915
= 41906 40729
spec 65 17 41912
refl 41905
law 41919
subst 41917 12330 70 41918 41920
subst 41907 41908 77 41916 41921
* 5 113
+ 9460 59
= 41923 41924
spec 73 17 18612
spec 41925 5 41926
subst 41904 41905 77 41922 41927
* 26415 1
* 1 26415
= 41929 41930
spec 66 18 3968
spec 41931 1 41932
subst 41901 41902 77 41928 41933
gen 41934
gen 41935
gen 41936
mp 81 41899 41937
intro 41938
* 17 40849
+ 69 220
= 41940 41941
imp 72 41942
all 41943
* 5 9439
+ 59 41832
= 41945 41946
ind 72
* 17 25844
= 41949 1
= 69 1
+ 59 0
+ 69 0
= 41953 41877
refl 41952
law 41955
subst 41954 0 41832 41847 41956
= 1 41953
add0 59
law 41959
subst 41958 41952 59 41960 41956
subst 41951 41952 41946 41957 41961
= 41949 70
refl 41945
law 41964
subst 41963 9439 1 37043 41965
subst 41950 59 41946 41962 41966
mp 41947 41948 41967
* 112 40864
= 41969 1
* 17 9
* 112 40862
= 41972 1
+ 68 17
* 112 18
+ 41975 112
= 41976 1
+ 71 17
+ 677 148
+ 41979 112
= 41980 1
+ 70 17
+ 69 41982
+ 148 112
+ 677 41984
+ 677 1
= 41985 41986
mulS 17 1
law 41988
subst 40574 220 41982 41989 40576
refl 41983
law 41991
subst 41987 41982 220 41990 41992
+ 41979 1
+ 677 41910
= 41994 41995
+ 29504 5
+ 41997 1
+ 29504 8
= 41998 41999
all 42000
spec 23 69 3968
spec 42001 70 42002
spec 41996 17 42003
subst 41981 41983 41941 41993 42004
= 41976 22136
refl 41974
law 42007
subst 42006 68 71 3968 42008
subst 41977 41978 41941 42005 42009
mulS 17 8
law 42011
subst 41973 41974 41941 42010 42012
= 41969 621
refl 41940
law 42015
subst 42014 40849 9 40867 42016
subst 41970 41971 41941 42013 42017
intro 42018
gen 42019
mp 41944 41968 42020
gen 42021
gen 42022
mp 75 41939 42023
intro 42024
= 221 39539
imp 65 42026
all 42027
= 17207 48
ind 65
= 41832 1
* 0 5
= 1 42032
spec 49 1 3968
refl 48
law 42035
subst 42033 48 0 42034 42036
subst 42031 0 48 42037 41837
mp 42029 42030 42038
= 40650 1
= 41864 1
+ 64 5
= 1 31734
spec 62 1 3968
spec 61 5 42044
refl 39539
law 42046
subst 42043 39539 42042 42045 42047
= 41864 42
refl 41862
law 42050
subst 42049 59 64 3968 42051
subst 42041 42042 39539 42048 42052
subst 42040 41862 39539 42053 41869
intro 42054
gen 42055
mp 42028 42039 42056
gen 42057
mp 67 42025 42058
intro 42059
* 6 193
+ 221 193
= 42061 42062
imp 61 42063
all 42064
+ 17207 0
= 39679 42066
ind 61
= 39683 1
+ 41832 0
= 1 42070
add0 17207
law 42072
refl 42066
law 42074
subst 42071 42066 17207 42073 42075
subst 14541 17207 42066 42076 41840
subst 42069 0 42066 42077 39687
mp 42067 42068 42078
* 168 6
= 42080 1
+ 1111 168
= 42082 1
+ 60 6
+ 69 5
+ 42085 168
= 42086 1
+ 60 5
s 42088
+ 42085 17
s 42090
= 42091 1
+ 41862 1
s 42093
+ 41864 5
s 42095
= 42096 1
+ 41862 193
+ 41864 6
= 42099 41076
refl 42098
law 42101
subst 42100 41862 221 41872 42102
= 1 42099
addS 41862 1
law 42105
subst 42104 42098 42094 42106 42102
subst 42097 42098 42062 42103 42107
= 42091 193
+ 42085 1
+ 41877 5
= 42110 42111
+ 767 1
+ 41986 5
= 42113 42114
all 42115
spec 29 59 3968
spec 42116 1 42117
spec 42112 5 42118
refl 42089
law 42120
subst 42109 42088 42093 42119 42121
subst 42092 42094 42062 42108 42122
addS 60 5
law 42124
subst 42087 42089 42062 42123 42125
= 42082 41080
subst 42127 58 60 3968 39803
subst 42083 42084 42062 42126 42128
mulS 6 1
law 42130
subst 42081 39801 42062 42129 42131
intro 42132
gen 42133
mp 42065 42079 42134
gen 42135
mp 63 42060 42136
intro 42137
* 51 193
= 42139 193
imp 56 42140
all 42141
* 51 0
= 42143 0
ind 56
mul0 51
law 42146
mp 42144 42145 42147
* 51 6
= 42149 1
+ 55 51
+ 358 51
= 42152 1
+ 55 0
s 42154
+ 358 0
s 42156
= 42157 1
s 55
= 359 193
refl 42159
law 42161
subst 42160 55 1 3968 42162
= 42157 193
add0 55
law 42165
refl 42155
law 42167
subst 42164 42154 55 42166 42168
subst 42158 42159 193 42163 42169
addS 55 0
law 42171
subst 42153 42155 193 42170 42172
mulS 51 1
law 42174
subst 42150 42151 193 42173 42175
intro 42176
gen 42177
mp 42142 42148 42178
mp 57 42138 42179
intro 42180
= 18601 1
+ 17207 1
+ 41832 5
= 42184 1
= 42184 13
refl 42183
law 42187
subst 42186 17207 0 41837 42188
subst 42185 2 1 41809 42189
mulS 1 0
law 42191
subst 42182 42183 1 42190 42192
gen 42193
mp 54 42181 42194
intro 42195
* 0 193
= 42197 0
imp 49 42198
all 42199
* 0 0
= 42201 0
ind 49
mul0 0
law 42204
mp 42202 42203 42205
* 0 6
= 42207 1
+ 48 0
+ 42032 0
= 42210 1
add0 48
law 42212
subst 42211 48 0 3968 42213
mulS 0 1
law 42215
subst 42208 42209 0 42214 42216
intro 42217
gen 42218
mp 42200 42206 42219
mp 50 42196 42220
intro 42221
= 113 25
imp 42223 25049
= 128 8
imp 42225 14560
all 42226
spec 40 17 3968
spec 42227 5 42228
spec 42224 1 42229
= 135 1
= 41131 1
spec 14 5 37036
subst 42232 13 8 42233 3968
subst 42231 42 8 42234 41167
mp 36 42230 42235
intro 42236
gen 42237
gen 42238
gen 42239
mp 47 42222 42240
intro 42241
+ 17 193
= 42243 40849
imp 42244 37
imp 38 42245
all 42246
= 25844 9439
imp 42248 104
ind 38
subst 41789 9439 1 37043 3968
subst 6696 25844 1 42251 41092
intro 42252
mp 42249 42250 42253
= 41127 9
inj 25 8
law 42256
+ 112 6
= 42258 1
subst 42259 40849 9 40867 3968
= 1 42258
addS 17 1
law 42262
refl 42243
law 42264
subst 42261 42243 41127 42263 42265
subst 41129 42243 9 42260 42266
mp 42255 42257 42267
mp 36 3968 42268
intro 42269
intro 42270
gen 42271
mp 42247 42254 42272
gen 42273
gen 42274
mp 41 42242 42275
intro 42276
+ 112 18
= 42278 1
+ 26415 5
= 42280 1
+ 34634 1
+ 17 112
+ 42283 1
= 42284 35278
spec 18019 17 18020
spec 42285 1 42286
= 42280 13
spec 22137 5 22138
refl 19
law 42290
subst 42288 18 34634 42289 42291
subst 42281 42282 31 42287 42292
= 1 42280
+ 26415 1
= 42295 35277
spec 7279 5 7280
spec 42296 1 42297
subst 42294 19 20 42298 42291
subst 42279 19 31 42293 42299
gen 42300
gen 42301
gen 42302
mp 35 42277 42303
intro 42304
+ 17 13
+ 135 17
= 1 42307
spec 7279 1 7280
spec 18018 5 42309
refl 26
law 42311
subst 42308 26 42306 42310 42312
= 42278 113
refl 20
law 42315
subst 42314 8 13 34835 42316
subst 42279 42306 26 42313 42317
subst 42281 20 26 42318 42298
gen 42319
gen 42320
gen 42321
mp 30 42305 42322
intro 42323
+ 18 193
+ 17 40849
= 42325 42326
imp 21 42327
all 42328
+ 8 0
+ 5 9439
= 42330 42331
ind 21
+ 18 0
= 42334 1
= 18 25
= 1 25844
refl 9439
law 42338
subst 42337 9439 1 37043 42339
subst 42336 1 9439 42340 25689
add0 8
law 42342
subst 42335 8 42331 42341 42343
mp 42332 42333 42344
+ 26415 6
= 42346 1
s 19
s 42280
= 42349 1
s 20
s 42278
= 42352 1
+ 17 9
+ 112 40862
= 42355 113
refl 42354
law 42357
subst 42356 9 40849 40870 42358
= 1 42355
addS 17 8
law 42361
subst 42360 42354 42351 42362 42358
subst 42353 42354 42326 42359 42363
= 42349 193
refl 42348
law 42366
subst 42365 19 20 3968 42367
subst 42350 42351 42326 42364 42368
addS 18 1
law 42370
subst 42347 42348 42326 42369 42371
intro 42372
gen 42373
mp 42329 42345 42374
gen 42375
gen 42376
mp 24 42324 42377
intro 42378
= 40849 36988
imp 14 42380
all 42381
= 9439 2
ind 14
= 1 30755
refl 2
law 42386
subst 42385 2 1 41809 42387
subst 41787 1 2 42388 37043
mp 42383 42384 42389
s 13
= 1 36991
spec 11 1 3968
spec 10 5 42393
subst 42392 36988 42391 42394 37055
= 40862 193
refl 9
law 42397
subst 42396 8 13 3968 42398
subst 40863 42391 36988 42395 42399
subst 41088 9 36988 42400 40867
intro 42401
gen 42402
mp 42382 42390 42403
gen 42404
mp 16 42379 42405
intro 42406
+ 6 193
s 40849
= 42408 42409
imp 10 42410
all 42411
+ 193 0
= 42413 37040
ind 10
+ 6 0
= 42416 1
subst 41030 1 9439 42340 41052
add0 193
law 42419
subst 42417 193 37040 42418 42420
mp 42414 42415 42421
+ 168 6
= 42423 1
s 7
s 36994
= 42426 1
s 9
s 40862
= 42429 193
refl 42428
law 42431
subst 42430 9 40849 40870 42432
= 42426 193
refl 42425
law 42435
subst 42434 7 9 3968 42436
subst 42427 42428 42409 42433 42437
addS 6 1
law 42439
subst 42424 42425 42409 42438 42440
intro 42441
gen 42442
mp 42412 42422 42443
gen 42444
mp 12 42407 42445
intro 42446
+ 0 193
= 42448 193
imp 3 42449
all 42450
+ 0 0
= 42452 0
ind 3
mp 42453 42454 25754
+ 0 6
= 42456 1
s 2
s 30755
= 42459 193
refl 42458
law 42461
subst 42460 2 1 3968 42462
addS 0 1
law 42464
subst 42457 42458 193 42463 42465
intro 42466
gen 42467
mp 42451 42455 42468
mp 4 42447 42469"
open CentralLowerKernel.ReplayBlock
theorem goalOk : allowed CentralLowerKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CentralLowerKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CentralLowerKernel.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CentralLowerKernel.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CentralLowerKernel.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CentralLowerKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CentralLowerKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CentralLowerKernel.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take CentralLowerKernel.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take CentralLowerKernel.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take CentralLowerKernel.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take CentralLowerKernel.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take CentralLowerKernel.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take CentralLowerKernel.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take CentralLowerKernel.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take CentralLowerKernel.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take CentralLowerKernel.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take CentralLowerKernel.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take CentralLowerKernel.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take CentralLowerKernel.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take CentralLowerKernel.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take CentralLowerKernel.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take CentralLowerKernel.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take CentralLowerKernel.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take CentralLowerKernel.Theory.pa part22.rest 2
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take CentralLowerKernel.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take CentralLowerKernel.Theory.pa part24.rest 2
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done CentralLowerKernel.Theory.pa target part25.rest := by decide +kernel
theorem verified : CentralLowerKernel.accept CentralLowerKernel.Theory.pa target certificate := 
  finish CentralLowerKernel.Theory.pa target certificate goalOk
    (link CentralLowerKernel.Theory.pa target (start certificate) 23 result0
    (link CentralLowerKernel.Theory.pa target part0.rest 12 result1
    (link CentralLowerKernel.Theory.pa target part1.rest 10 result2
    (link CentralLowerKernel.Theory.pa target part2.rest 7 result3
    (link CentralLowerKernel.Theory.pa target part3.rest 2 result4
    (link CentralLowerKernel.Theory.pa target part4.rest 2 result5
    (link CentralLowerKernel.Theory.pa target part5.rest 2 result6
    (link CentralLowerKernel.Theory.pa target part6.rest 3 result7
    (link CentralLowerKernel.Theory.pa target part7.rest 4 result8
    (link CentralLowerKernel.Theory.pa target part8.rest 10 result9
    (link CentralLowerKernel.Theory.pa target part9.rest 3 result10
    (link CentralLowerKernel.Theory.pa target part10.rest 1 result11
    (link CentralLowerKernel.Theory.pa target part11.rest 8 result12
    (link CentralLowerKernel.Theory.pa target part12.rest 1 result13
    (link CentralLowerKernel.Theory.pa target part13.rest 1 result14
    (link CentralLowerKernel.Theory.pa target part14.rest 4 result15
    (link CentralLowerKernel.Theory.pa target part15.rest 1 result16
    (link CentralLowerKernel.Theory.pa target part16.rest 1 result17
    (link CentralLowerKernel.Theory.pa target part17.rest 1 result18
    (link CentralLowerKernel.Theory.pa target part18.rest 2 result19
    (link CentralLowerKernel.Theory.pa target part19.rest 1 result20
    (link CentralLowerKernel.Theory.pa target part20.rest 2 result21
    (link CentralLowerKernel.Theory.pa target part21.rest 1 result22
    (link CentralLowerKernel.Theory.pa target part22.rest 2 result23
    (link CentralLowerKernel.Theory.pa target part23.rest 1 result24
    (link CentralLowerKernel.Theory.pa target part24.rest 2 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 * n2)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n2)) → False)) → False))))))) → False)) → False) :=
  CentralLowerKernel.export_negative verified CentralLowerKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 * n2))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, ((n1 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n2)))))))))) :=
  CentralLowerKernel.export_correct verified CentralLowerKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CentralLowerReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CentralLowerReplay
open CentralLowerKernel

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

end CentralLowerReplay
