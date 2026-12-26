-- Self-contained FactorMemKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorMemKernel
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

end FactorMemKernel



namespace FactorMemKernel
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

end FactorMemKernel



namespace FactorMemKernel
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

end FactorMemKernel



namespace FactorMemKernel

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

end FactorMemKernel



namespace FactorMemKernel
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

end FactorMemKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorMemKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorMemKernel.Term.var
  | "z" => some ``FactorMemKernel.Term.zero
  | "s" => some ``FactorMemKernel.Term.succ
  | "+" => some ``FactorMemKernel.Term.add
  | "*" => some ``FactorMemKernel.Term.mul
  | "bot" => some ``FactorMemKernel.Form.bot
  | "=" => some ``FactorMemKernel.Form.eq
  | "in" => some ``FactorMemKernel.Form.mem
  | "imp" => some ``FactorMemKernel.Form.imp
  | "all" => some ``FactorMemKernel.Form.allN
  | "allS" => some ``FactorMemKernel.Form.allS
  | "refl" => some ``FactorMemKernel.Law.refl
  | "inj" => some ``FactorMemKernel.Law.injective
  | "nz" => some ``FactorMemKernel.Law.nonzero
  | "add0" => some ``FactorMemKernel.Law.addZero
  | "addS" => some ``FactorMemKernel.Law.addSucc
  | "mul0" => some ``FactorMemKernel.Law.mulZero
  | "mulS" => some ``FactorMemKernel.Law.mulSucc
  | "?" => some ``FactorMemKernel.Proof.hole
  | "hyp" => some ``FactorMemKernel.Proof.hyp
  | "law" => some ``FactorMemKernel.Proof.law
  | "intro" => some ``FactorMemKernel.Proof.intro
  | "mp" => some ``FactorMemKernel.Proof.app
  | "dne" => some ``FactorMemKernel.Proof.dne
  | "gen" => some ``FactorMemKernel.Proof.genN
  | "genS" => some ``FactorMemKernel.Proof.genS
  | "spec" => some ``FactorMemKernel.Proof.specN
  | "specS" => some ``FactorMemKernel.Proof.specS
  | "subst" => some ``FactorMemKernel.Proof.subst
  | "ind" => some ``FactorMemKernel.Proof.ind
  | "comp" => some ``FactorMemKernel.Proof.comp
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

end FactorMemKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorMemKernel.ReplayBlock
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

end FactorMemKernel.ReplayBlock


namespace FactorMemReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorMemKernel.Form :=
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
imp 614 10
imp 525 615
imp 616 10
imp 617 10
imp 507 618
imp 619 10
imp 620 10
imp 472 621
imp 622 10
imp 623 10
imp 435 624
imp 625 10
imp 626 10
imp 416 627
imp 628 10
imp 629 10
imp 391 630
imp 631 10
imp 632 10
imp 283 633
imp 634 10
imp 635 10
imp 81 636
imp 637 10"
noncomputable def certificate : FactorMemKernel.Proof :=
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
imp 1945 89
imp 1463 1946
imp 1947 89
imp 1948 89
imp 1442 1949
imp 1950 89
imp 1951 89
imp 1200 1952
imp 1953 89
imp 1954 89
imp 1150 1955
imp 1956 89
imp 1957 89
imp 1131 1958
imp 1959 89
imp 1960 89
imp 1110 1961
imp 1962 89
imp 1963 89
imp 1013 1964
imp 1965 89
hyp
mp 746 1967 1967
mp 1013 1967 1967
mp 1110 1967 1967
mp 1131 1967 1967
mp 1150 1967 1967
mp 1200 1967 1967
mp 1442 1967 1967
mp 1463 1967 1967
mp 1945 1975 1967
intro 1976
mp 1948 1974 1977
intro 1978
mp 1951 1973 1979
intro 1980
mp 1954 1972 1981
intro 1982
mp 1957 1971 1983
intro 1984
mp 1960 1970 1985
intro 1986
mp 1963 1969 1987
intro 1988
mp 1966 1968 1989
intro 1990
intro 1991
* 183 720
s 1993
= 7 1994
imp 1995 89
all 1996
imp 1997 89
* 1 1994
+ 1999 5
= 896 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1998 2005
imp 2006 89
= 1620 5
imp 2008 89
all 2009
imp 2010 89
+ 593 1
* 6 549
s 2013
= 2012 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 394
= 720 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
imp 2027 89
imp 453 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2011 2033
imp 2007 2034
all 2035
imp 393 2036
all 2037
* 591 549
s 2039
= 7 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 5
= 720 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
* 6 542
s 2054
= 592 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 142
= 549 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
imp 2068 89
imp 760 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 1154 2074
imp 2053 2075
= 128 127
imp 2077 89
all 2078
imp 2079 89
spec 2037 17 1967
spec 107 17 1967
mp 2080 2081 2082
spec 2076 1 2083
mp 1068 2084 1967
mp 944 2085 1967
intro 2086
s 183
* 2088 720
s 2089
= 7 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 5
= 896 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 317 2028
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2011 2108
imp 2103 2109
all 2110
imp 786 2111
imp 2037 2112
all 2113
= 2 127
imp 2115 89
all 2116
imp 2117 89
* 51 549
s 2119
= 7 2120
imp 2121 89
all 2122
imp 2123 89
* 1 2120
+ 2125 5
= 720 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2124 2131
imp 2132 89
= 7 0
imp 2134 89
all 2135
imp 2136 89
imp 2137 2069
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 1154 2142
imp 2133 2143
all 2144
imp 2118 2145
ind 2037
= 268 51
imp 2148 89
all 2149
imp 2150 89
spec 1475 17 1967
mp 1867 2152 1967
= 846 2120
imp 2154 89
all 2155
imp 2156 89
+ 2125 51
= 720 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
* 51 720
s 2166
= 184 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 17
= 896 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
= 7 2167
imp 2181 89
all 2182
imp 2183 89
+ 2172 5
= 896 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 119
imp 2180 2193
* 51 896
s 2195
= 184 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 17
= 903 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
= 7 2196
imp 2210 89
all 2211
imp 2212 89
+ 2201 5
= 903 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2221 119
imp 2209 2222
all 2223
* 313 903
s 2225
= 184 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 17
= 949 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
= 7 2226
imp 2240 89
all 2241
imp 2242 89
+ 2231 5
= 949 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 119
imp 2239 2252
all 2253
all 2254
= 956 492
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 490 2260
imp 2261 89
= 956 647
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 646 2267
imp 2268 89
imp 2269 119
imp 2262 2270
all 2271
all 2272
all 2273
spec 660 549 1967
spec 2274 542 2275
spec 2255 0 2276
spec 2224 1 2277
spec 2194 51 2278
mp 2133 2279 1967
mp 2165 2280 1967
subst 2011 1 51 2281 1967
mp 2151 2153 2282
intro 2283
dne 2284
intro 2285
intro 2286
gen 2287
intro 2288
mp 2146 2147 2289
= 7 898
imp 2291 89
all 2292
imp 2293 89
+ 904 5
= 903 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
all 2303
* 183 903
s 2305
= 7 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 5
= 949 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
= 956 348
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 337 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
all 2332
spec 365 720 1967
spec 2333 549 2334
spec 2322 5 2335
= 7 591
imp 2337 89
all 2338
imp 2339 89
s 542
+ 2341 1
* 6 720
s 2343
= 2342 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 542
= 896 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2340 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
* 591 720
s 2364
= 7 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 5
= 896 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
all 2379
* 183 896
s 2381
= 7 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 5
= 903 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 949 348
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 337 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
all 2408
spec 365 549 1967
spec 2409 542 2410
spec 2398 17 2411
= 7 593
imp 2413 89
all 2414
imp 2415 89
s 549
+ 2417 1
* 6 896
s 2419
= 2418 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 549
= 903 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
imp 2433 89
imp 2416 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
* 542 1
= 2440 5
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 760 2434
imp 2446 89
imp 2447 89
all 2448
= 2440 17
imp 2450 89
all 2451
imp 2452 89
* 591 903
s 2454
= 184 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 17
= 949 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
* 593 949
s 2469
= 7 2470
imp 2471 89
all 2472
imp 2473 89
* 1 2470
+ 2475 5
= 956 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2474 2481
imp 2482 89
* 549 1
= 2484 5
imp 2485 89
all 2486
imp 2487 89
= 7 542
imp 2489 89
all 2490
imp 2491 89
s 720
+ 2493 1
* 6 903
s 2495
= 2494 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 720
= 949 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2492 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2488 2515
imp 2483 2516
= 143 549
imp 2518 89
all 2519
imp 2520 89
= 592 549
imp 2522 89
all 2523
imp 2524 89
= 143 591
imp 2526 89
all 2527
imp 2528 89
+ 394 1
= 2530 593
imp 2531 89
all 2532
imp 2533 89
= 2012 5
imp 2535 89
all 2536
imp 2537 89
= 2530 5
imp 2539 89
all 2540
imp 2541 89
imp 2538 2542
imp 2534 2543
+ 542 1
= 2545 17
imp 2546 89
all 2547
imp 2548 89
= 2545 5
imp 2550 89
all 2551
imp 2552 89
imp 123 2553
imp 2549 2554
all 2555
spec 140 127 1967
spec 2556 313 2557
spec 2544 542 2558
spec 117 127 1967
mp 2529 2559 2560
mp 2525 2561 1967
mp 2521 1967 2562
spec 2517 5 2563
mp 2468 2564 1967
= 2440 1069
imp 2566 89
all 2567
imp 2568 89
imp 2445 2453
imp 2569 2570
imp 2570 2569
imp 2572 89
imp 2571 2573
= 846 542
imp 2575 89
all 2576
imp 2577 89
= 59 549
imp 2579 89
all 2580
imp 2581 89
= 1 542
imp 1204 2583
imp 2582 2584
all 2585
imp 2586 89
imp 2578 2587
imp 2588 89
= 846 549
imp 2590 89
all 2591
imp 2592 89
= 59 720
imp 2594 89
all 2595
imp 2596 89
= 1 549
imp 1204 2598
imp 2597 2599
all 2600
imp 2601 89
imp 2593 2602
imp 2603 89
= 2484 69
imp 2605 89
all 2606
imp 2607 89
= 2484 17
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2613 2488
imp 2608 2614
imp 2614 2608
imp 2616 89
imp 2615 2617
imp 2618 89
imp 2604 2619
= 846 720
imp 2621 89
all 2622
imp 2623 89
= 59 896
imp 2625 89
all 2626
imp 2627 89
= 1 720
imp 1204 2629
imp 2628 2630
all 2631
imp 2632 89
imp 2624 2633
imp 2634 89
* 720 1
= 2636 69
imp 2637 89
all 2638
imp 2639 89
= 2636 17
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
= 2636 5
imp 2646 89
all 2647
imp 2648 89
imp 2645 2649
imp 2640 2650
imp 2650 2640
imp 2652 89
imp 2651 2653
imp 2654 89
imp 2635 2655
all 2656
spec 1877 394 1967
spec 2657 1 2658
spec 2620 5 2659
mp 2589 2660 1967
mp 2571 1967 1967
intro 2662
intro 2663
mp 2574 2661 2664
intro 2665
dne 2666
= 1 1069
s 591
* 2669 903
s 2670
= 695 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 949 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
= 1071 2671
imp 2685 89
all 2686
imp 2687 89
+ 2676 1069
= 949 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
s 929
+ 2697 1
= 2698 951
imp 2699 89
all 2700
imp 2701 89
+ 957 929
= 956 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
= 7 951
imp 2711 89
all 2712
imp 2713 89
+ 957 5
= 956 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
= 1069 1
imp 2722 2723
imp 2710 2724
s 2341
* 2726 956
s 2727
= 184 2728
imp 2729 89
all 2730
imp 2731 89
v n13
* 1 2728
+ 2734 17
= 2733 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2732 2740
imp 2741 89
= 7 2728
imp 2743 89
all 2744
imp 2745 89
+ 2734 5
= 2733 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 119
imp 2742 2755
all 2756
* 313 2733
s 2758
= 184 2759
imp 2760 89
all 2761
imp 2762 89
v n14
* 1 2759
+ 2765 17
= 2764 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2763 2771
imp 2772 89
= 7 2759
imp 2774 89
all 2775
imp 2776 89
+ 2765 5
= 2764 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 119
imp 2773 2786
all 2787
all 2788
v n15
= 2790 492
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 490 2795
imp 2796 89
= 2790 647
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 646 2802
imp 2803 89
imp 2804 119
imp 2797 2805
all 2806
all 2807
all 2808
spec 660 903 1967
spec 2809 896 2810
spec 2789 313 2811
spec 2757 64 2812
spec 2725 17 2813
= 2012 720
imp 2815 89
all 2816
imp 2817 89
= 695 2470
imp 2819 89
all 2820
imp 2821 89
+ 2475 127
= 956 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
* 593 896
s 2831
= 7 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 5
= 903 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
* 5 127
s 2846
+ 2847 1
= 2848 951
imp 2849 89
all 2850
imp 2851 89
+ 957 2846
= 956 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 2845 2860
imp 2830 2861
imp 2818 2862
= 2342 896
imp 2864 89
all 2865
imp 2866 89
* 2341 956
s 2868
= 184 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 17
= 2733 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
* 2341 903
s 2883
= 7 2884
imp 2885 89
all 2886
imp 2887 89
* 1 2884
+ 2889 5
= 949 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
= 1071 2728
imp 2898 89
all 2899
imp 2900 89
+ 2734 1069
= 2733 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2897 2909
imp 2882 2910
imp 2867 2911
all 2912
= 695 903
imp 2914 89
all 2915
imp 2916 89
* 313 949
s 2918
= 7 2919
imp 2920 89
all 2921
imp 2922 89
* 1 2919
+ 2924 5
= 956 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
* 1072 2733
s 2933
= 1071 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 1069
= 2764 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
imp 2932 2947
imp 2773 2948
imp 2917 2949
all 2950
all 2951
spec 2952 127 1967
spec 2913 5 2953
spec 2863 1 2954
mp 2525 2955 1967
mp 2468 2956 1967
mp 2378 2957 1967
mp 2696 2814 2958
mp 2684 2959 1967
refl 64
law 2961
subst 2668 64 17 2960 2962
subst 2488 17 64 2963 1967
mp 2569 2667 2964
mp 2445 2965 1967
mp 2453 2565 2966
= 7 2341
imp 2968 89
all 2969
imp 2970 89
imp 2971 2510
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
spec 2974 1 1967
imp 2553 201
imp 713 2978
= 695 17
imp 2980 89
all 2981
imp 2982 89
= 695 5
imp 2984 89
all 2985
imp 2986 89
imp 123 2987
imp 2983 2988
all 2989
spec 140 208 1967
spec 2990 142 2991
spec 2979 591 2992
mp 760 2993 1967
spec 117 142 1967
mp 2534 2994 2995
mp 2416 1967 2996
mp 2433 2997 1967
intro 2998
mp 2436 2977 2999
intro 3000
intro 3001
mp 2433 1967 1967
intro 3003
intro 3004
mp 2446 1967 3005
intro 3006
dne 3007
mp 2433 3002 3008
intro 3009
mp 760 1967 1967
intro 3011
intro 3012
mp 2446 1967 3013
intro 3014
dne 3015
mp 760 3010 3016
intro 3017
mp 2447 3018 1967
mp 2976 1967 3019
intro 3020
gen 3021
mp 2449 2967 3022
intro 3023
dne 3024
mp 2439 1967 3025
intro 3026
= 592 591
imp 3028 89
all 3029
imp 3030 89
= 2342 2365
imp 3032 89
all 3033
imp 3034 89
+ 2370 542
= 896 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 3031 3044
imp 3045 89
spec 2437 127 1967
spec 107 313 1967
mp 3031 1967 3048
= 394 1
imp 2444 3050
imp 3050 2444
imp 3052 89
imp 3051 3053
= 542 1
imp 2488 3055
imp 3055 2488
imp 3057 89
imp 3056 3058
imp 3059 89
imp 1211 3060
imp 2604 3061
spec 1885 394 1967
spec 3062 1 3063
mp 2589 3064 1967
imp 2845 1211
imp 2818 3066
= 184 896
imp 3068 89
all 3069
imp 3070 89
imp 2319 1211
imp 3071 3072
all 3073
spec 3074 127 1967
spec 3067 1 3075
mp 2525 3076 1967
mp 2378 3077 1967
mp 1211 3065 3078
mp 3051 1967 1967
intro 3080
intro 3081
mp 3054 3079 3082
intro 3083
dne 3084
mp 2444 3085 1967
refl 394
law 3087
subst 2583 394 1 3086 3088
subst 2845 1 394 3089 1967
mp 3043 3049 3090
intro 3091
mp 3046 3047 3092
intro 3093
mp 2439 1967 3094
intro 3095
mp 2445 3027 3096
intro 3097
dne 3098
mp 2439 1967 3099
intro 3100
gen 3101
mp 2380 2412 3102
intro 3103
dne 3104
mp 2363 1967 3105
intro 3106
gen 3107
mp 2304 2336 3108
intro 3109
dne 3110
intro 3111
intro 3112
gen 3113
intro 3114
intro 3115
gen 3116
mp 2114 2290 3117
mp 2038 2087 3118
intro 3119
intro 3120
intro 3121
intro 3122
intro 3123
intro 3124
gen 3125
gen 3126
gen 3127
gen 3128
gen 3129
gen 3130
gen 3131
mp 1945 1992 3132
intro 3133
mp 1208 1967 1967
intro 3135
intro 3136
mp 1210 1967 3137
intro 3138
dne 3139
spec 1207 5 3140
mp 944 3141 1967
= 51 5
= 51 1
imp 3144 89
imp 1120 3145
spec 204 51 1967
spec 3146 5 3147
mp 1221 1967 1967
intro 3149
intro 3150
mp 1404 1967 3151
intro 3152
dne 3153
mp 1221 3148 3154
refl 5
law 3156
subst 1399 5 51 1967 3157
mp 3143 3155 3158
intro 3159
mp 1202 3142 3160
intro 3161
mp 1879 1967 3162
spec 92 5 1967
subst 1154 5 1 1967 3164
intro 3165
mp 1808 3163 3166
intro 3167
intro 3168
intro 3169
gen 3170
gen 3171
mp 1886 3134 3172
intro 3173
imp 276 1154
imp 1154 276
imp 3176 89
imp 3175 3177
imp 527 1830
all 3179
imp 398 1203
imp 298 3181
all 3182
= 59 161
imp 3184 89
all 3185
imp 3186 89
imp 3187 298
imp 298 3187
imp 3189 89
imp 3188 3190
imp 3191 89
imp 3183 3192
all 3193
spec 1856 5 1967
spec 3194 1 3195
spec 1854 17 3196
= 1 142
imp 1204 3198
imp 398 3199
= 846 142
imp 3201 89
all 3202
imp 3203 89
all 3200
imp 3205 89
imp 3204 3206
mp 3205 1967 1967
intro 3208
intro 3209
mp 3207 1967 3210
intro 3211
dne 3212
spec 3200 1 3213
mp 527 3214 1967
mp 1204 3215 1967
subst 527 1 127 3216 1967
mp 1645 1967 3217
intro 3218
dne 3219
intro 3220
intro 3221
gen 3222
mp 3180 3197 3223
mp 3175 1967 1967
intro 3225
intro 3226
mp 3178 3224 3227
intro 3228
dne 3229
mp 276 3230 1967
intro 3231
intro 3232
mp 1870 1967 3233
= 1 69
* 1 17
= 70 3236
spec 66 5 1967
spec 3237 1 3238
refl 59
law 3240
subst 3235 59 64 3239 3241
= 1620 17
imp 3243 89
all 3244
imp 3245 89
= 1620 69
imp 3247 89
all 3248
imp 3249 89
imp 3246 3250
= 1588 17
imp 3252 89
all 3253
imp 3254 89
= 1588 69
imp 3256 89
all 3257
imp 3258 89
imp 3255 3259
all 3260
spec 279 17 1967
spec 3261 1 3262
spec 3251 5 3263
mp 1868 1967 1967
mp 1154 3264 3265
subst 2011 64 59 3242 3266
mp 276 1967 3267
intro 3268
= 1620 163
imp 3270 89
all 3271
imp 3272 89
imp 1645 3273
spec 3261 5 3262
spec 3274 1 3275
mp 272 3276 1967
mp 276 1967 3277
intro 3278
mp 1868 3269 3279
intro 3280
dne 3281
intro 3282
mp 1871 3234 3283
intro 3284
intro 3285
gen 3286
gen 3287
gen 3288
mp 1878 3174 3289
intro 3290
imp 1799 298
imp 298 1799
imp 3293 89
imp 3292 3294
* 127 142
= 59 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 446
imp 446 3300
imp 3302 89
imp 3301 3303
imp 3304 89
imp 3183 3305
imp 3187 527
imp 527 3187
imp 3308 89
imp 3307 3309
imp 3310 89
imp 1832 3311
all 3312
spec 1844 5 1967
spec 3313 17 3314
spec 3306 1 3315
mp 1848 3316 1967
mp 3292 1967 1967
intro 3318
intro 3319
mp 3295 3317 3320
intro 3321
dne 3322
* 1 127
= 268 3324
spec 66 17 1967
spec 3325 5 3326
subst 944 69 1069 3327 1967
mp 1799 3323 3328
intro 3329
mp 1849 1967 3330
= 1 378
refl 69
law 3333
subst 3332 69 1069 3327 3334
= 70 127
imp 3336 89
all 3337
imp 3338 89
= 70 163
imp 3340 89
all 3341
imp 3342 89
imp 3339 3343
spec 279 1 1967
spec 278 5 3345
spec 3344 17 3346
mp 298 3347 1967
subst 944 1069 69 3335 3348
intro 3349
mp 1850 3331 3350
intro 3351
intro 3352
gen 3353
gen 3354
gen 3355
mp 1857 3291 3356
intro 3357
* 17 51
spec 53 17 1967
= 59 163
imp 3361 89
all 3362
imp 3363 89
imp 446 1471
imp 298 3365
all 3366
imp 3367 89
imp 1817 3368
imp 3369 89
imp 3370 89
imp 97 3371
imp 3372 89
= 55 127
imp 3374 89
all 3375
imp 3376 89
imp 527 1471
imp 446 3378
all 3379
imp 3380 89
imp 3377 3381
imp 3382 89
imp 3383 89
imp 1817 3384
imp 3385 89
= 59 751
imp 3387 89
all 3388
imp 3389 89
* 142 51
= 59 3391
imp 3392 89
all 3393
imp 3394 89
imp 3390 3395
imp 3187 3396
imp 3386 3397
= 55 142
imp 3399 89
all 3400
imp 3401 89
imp 398 1471
imp 527 3403
all 3404
imp 3405 89
imp 3402 3406
imp 3407 89
imp 3408 89
imp 3377 3409
imp 3410 89
= 59 3359
imp 3412 89
all 3413
imp 3414 89
imp 1795 3415
imp 1799 3416
imp 3411 3417
all 3418
imp 1777 527
imp 398 3420
all 3421
imp 3422 89
imp 1769 3423
imp 3424 89
imp 3425 89
imp 1773 3426
imp 3427 89
imp 1791 1799
imp 1795 3429
imp 3428 3430
all 3431
all 3432
spec 1806 1 1967
spec 1805 5 3434
spec 3433 51 3435
spec 3419 17 3436
spec 3398 1 3437
spec 1828 1 1967
spec 1827 5 3439
mp 1832 3440 1967
mp 3373 3438 3441
= 3236 70
spec 3362 17 1967
= 1 163
spec 3325 1 3326
refl 70
law 3447
subst 3445 70 3236 3446 3448
mp 3443 3444 3449
intro 3450
mp 3364 3442 3451
mp 1836 3452 1967
subst 944 3359 17 3360 3453
intro 3454
mp 1837 1967 3455
= 70 142
imp 3457 89
all 3458
imp 3459 89
= 70 761
imp 3461 89
all 3462
imp 3463 89
imp 3460 3464
spec 278 17 3345
spec 3465 5 3466
mp 446 3467 1967
intro 3468
mp 1838 3456 3469
intro 3470
intro 3471
gen 3472
gen 3473
gen 3474
mp 1845 3358 3475
intro 3476
spec 97 5 1967
mp 1817 1967 3478
spec 97 1 1967
mp 97 1967 3480
spec 1809 1 1967
spec 1808 51 3482
spec 3179 1 1967
mp 446 3484 1967
mp 298 3485 1967
mp 1203 3483 3486
intro 3487
intro 3488
gen 3489
mp 1820 3481 3490
intro 3491
mp 1823 3479 3492
intro 3493
intro 3494
gen 3495
gen 3496
mp 1829 3477 3497
intro 3498
gen 3166
gen 3500
mp 1810 3499 3501
intro 3502
* 127 542
= 59 3504
imp 3505 89
all 3506
imp 3507 89
* 127 394
= 59 3509
imp 3510 89
all 3511
imp 3512 89
* 142 549
= 59 3514
imp 3515 89
all 3516
imp 3517 89
* 142 542
= 59 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 298
imp 3518 3524
all 3525
imp 3526 89
imp 3513 3527
imp 3528 89
imp 3529 89
imp 3508 3530
imp 3531 89
imp 3532 89
all 3533
* 394 720
= 59 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 1538
all 3540
imp 3541 89
imp 298 3542
imp 3543 89
imp 3544 89
imp 3518 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
* 5 142
spec 1749 3551 1967
spec 3550 2846 3552
= 70 3296
imp 3554 89
all 3555
imp 3556 89
= 268 3509
imp 3558 89
all 3559
imp 3560 89
= 268 3504
imp 3562 89
all 3563
imp 3564 89
mp 3529 1967 1967
intro 3566
intro 3567
mp 3531 1967 3568
intro 3569
dne 3570
mp 3526 1967 1967
intro 3572
intro 3573
mp 3528 3571 3574
intro 3575
dne 3576
spec 3525 17 3577
= 1787 1787
spec 3563 394 1967
refl 1787
law 3581
mp 3579 3580 3582
intro 3583
mp 3565 3578 3584
= 945 945
spec 3559 142 1967
refl 945
law 3588
mp 3586 3587 3589
intro 3590
mp 3561 3585 3591
* 142 394
= 268 3593
imp 3594 89
all 3595
imp 3596 89
= 70 3593
imp 3598 89
all 3599
imp 3600 89
imp 1154 2011
imp 1645 3602
= 1588 5
imp 3604 89
all 3605
imp 3606 89
imp 944 3607
imp 3255 3608
all 3609
spec 1158 17 1967
spec 3610 5 3611
spec 3603 3296 3612
= 268 3519
imp 3614 89
all 3615
imp 3616 89
= 268 3514
imp 3618 89
all 3619
imp 3620 89
* 394 549
= 59 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 446
imp 3539 3627
= 70 3519
imp 3629 89
all 3630
imp 3631 89
all 3628
imp 3633 89
imp 3632 3634
= 70 3514
imp 3636 89
all 3637
imp 3638 89
imp 3635 89
imp 3640 89
imp 3639 3641
mp 3640 1967 1967
intro 3643
intro 3644
mp 3642 1967 3645
intro 3646
dne 3647
mp 3633 1967 1967
intro 3649
intro 3650
mp 3635 3648 3651
intro 3652
dne 3653
spec 3628 17 3654
mp 3621 3655 1967
mp 3617 3656 1967
mp 272 3613 3657
* 394 542
= 59 3659
imp 3660 89
all 3661
imp 3662 89
* 394 17
* 3664 1
= 3665 1586
imp 3666 89
all 3667
imp 3668 89
imp 944 3669
* 542 17
* 3671 1
* 542 5
= 3672 3673
imp 3674 89
all 3675
imp 3676 89
imp 944 3677
all 3678
spec 1758 127 1967
spec 3679 1 3680
spec 3670 142 3681
imp 2582 1777
imp 2597 3683
= 1588 542
imp 3685 89
all 3686
imp 3687 89
all 3684
imp 3689 89
imp 3688 3690
= 1588 549
imp 3692 89
all 3693
imp 3694 89
imp 3691 89
imp 3696 89
imp 3695 3697
mp 3696 1967 1967
intro 3699
intro 3700
mp 3698 1967 3701
intro 3702
dne 3703
mp 3689 1967 1967
intro 3705
intro 3706
mp 3691 3704 3707
intro 3708
dne 3709
spec 3684 1 3710
* 761 1
= 3712 3514
imp 3713 89
all 3714
imp 3715 89
imp 1713 89
= 142 0
imp 3718 89
imp 3669 944
imp 3719 3720
= 394 0
imp 3722 89
imp 3677 944
imp 3723 3724
all 3725
spec 1764 127 1967
spec 3726 1 3727
spec 3721 542 3728
mp 3717 3729 1967
= 1 761
refl 268
law 3732
subst 3731 268 5 1967 3733
mp 3639 1967 1967
intro 3735
intro 3736
mp 3642 1967 3737
intro 3738
dne 3739
subst 3539 5 268 3734 3740
mp 3716 3730 3741
mp 2582 3711 3742
= 3712 3519
imp 3744 89
all 3745
imp 3746 89
spec 3721 394 3728
mp 3717 3748 1967
mp 3632 1967 1967
intro 3750
intro 3751
mp 3635 3648 3752
intro 3753
dne 3754
subst 3626 5 268 3734 3755
mp 3747 3749 3756
mp 1777 3743 3757
mp 398 3682 3758
subst 3663 268 5 1967 3759
mp 3601 3658 3760
mp 3597 1967 3761
intro 3762
gen 3763
mp 1153 3592 3764
intro 3765
dne 3766
mp 3557 1967 3767
intro 3768
gen 3769
mp 3534 3553 3770
intro 3771
dne 3772
mp 1799 1967 3773
intro 3774
= 1 929
= 3324 0
subst 1399 5 0 1967 3157
spec 49 17 1967
subst 3777 0 5 3778 3779
refl 1069
law 3781
subst 3776 1069 0 3780 3782
spec 102 1 1967
subst 944 0 1069 3783 3784
mp 1799 1967 3785
intro 3786
mp 1340 3775 3787
intro 3788
dne 3789
intro 3790
intro 3791
intro 3792
gen 3793
gen 3794
gen 3795
gen 3796
gen 3797
mp 1807 3503 3798
intro 3799
spec 270 1 1967
= 142 208
imp 3802 89
all 3803
spec 213 127 1967
mp 3717 3805 1967
= 163 17
* 163 208
= 3808 235
* 161 208
* 127 208
= 3810 3811
= 161 127
imp 3812 3813
* 394 127
* 3815 208
= 3816 236
= 3815 5
imp 3817 3818
all 3819
spec 244 163 1967
spec 3820 17 3821
spec 3814 1 3822
* 161 1
= 3824 268
* 161 394
= 3826 1
* 751 5
* 394 142
* 3829 17
= 3830 1
* 1 394
= 1588 3832
spec 66 142 1967
spec 3833 17 3834
subst 3831 161 945 3835 1967
* 5 3296
= 1 3830
* 3296 5
* 3593 17
= 3840 1
* 127 3551
* 142 1787
= 3843 1
* 2846 142
* 945 1
* 17 1620
= 3846 3847
* 163 1
* 127 59
= 3849 3850
all 3851
spec 86 5 1967
spec 3852 127 3853
spec 3848 142 3854
* 163 142
= 3826 3832
* 1 142
= 1620 3858
spec 66 127 1967
spec 3859 5 3860
refl 3856
law 3862
subst 3857 163 2846 3861 3863
= 1 3826
* 142 70
= 3824 3866
* 1586 1
* 394 59
= 3868 3869
all 3870
spec 86 127 1967
spec 3871 5 3872
spec 3867 142 3873
subst 3865 3856 3842 3874 3863
subst 3844 3856 3845 3864 3875
subst 3844 3845 3837 3855 3876
* 127 761
* 142 3664
= 3879 1620
spec 3833 5 3834
refl 3878
law 3882
subst 3880 761 3551 3881 3883
* 3593 1
* 142 1588
= 3885 3886
spec 3871 142 3872
spec 3887 5 3888
subst 3841 3878 3842 3884 3889
subst 3841 3842 3837 3877 3890
= 3830 3236
spec 3833 127 3834
refl 3828
law 3894
subst 3892 751 3296 3893 3895
subst 3831 3839 3837 3891 3896
subst 3838 3828 3837 3897 3895
subst 3827 3845 3837 3855 3864
subst 3827 3837 3828 3898 3899
subst 3827 3828 945 3836 3900
subst 3825 142 208 1967 3901
mp 3809 3823 3902
mp 3807 1967 3903
intro 3904
gen 3905
mp 3804 3806 3906
intro 3907
dne 3908
mp 839 3801 3909
intro 3910
mp 272 1967 3911
intro 3912
gen 3913
mp 1754 1967 3914
intro 3915
dne 3916
intro 3917
intro 3918
gen 3919
gen 3920
gen 3921
mp 1765 3800 3922
intro 3923
* 751 1
= 3925 161
imp 3926 89
all 3927
imp 3928 89
spec 3927 1 1967
= 3828 1
* 127 70
* 142 163
= 3933 1620
refl 3932
law 3935
subst 3934 70 5 1967 3936
* 1 929
= 1 3933
= 3933 1
* 127 3236
* 142 2846
= 3942 1
* 1 378
* 5 751
= 3945 59
spec 3859 17 3860
refl 3944
law 3948
subst 3946 378 929 3947 3949
* 3324 17
* 3551 1
* 5 1620
= 3952 3953
spec 86 1 1967
spec 85 127 3955
spec 3954 17 3956
* 268 17
* 761 127
= 3959 3324
spec 3859 1 3860
refl 3958
law 3962
subst 3960 268 3324 3961 3963
= 1 3959
* 142 59
= 3712 3966
spec 3871 1 3872
spec 3967 17 3968
subst 3965 3958 3941 3969 3963
subst 3943 3958 3951 3964 3970
subst 3943 3951 3944 3957 3971
subst 3943 3944 3938 3950 3972
subst 3934 70 3236 3446 3936
subst 3940 3941 3938 3973 3974
subst 3939 3932 3938 3975 3936
* 929 1
= 3839 1
* 17 3324
= 3842 1
* 3236 127
* 2846 1
* 5 268
= 3982 3983
spec 85 17 3955
spec 3984 127 3985
* 70 127
= 3856 3858
refl 3987
law 3989
subst 3988 70 3236 3446 3990
= 1 3856
all 3967
spec 86 17 1967
spec 3993 1 3994
spec 3851 127 3995
subst 3992 3987 3979 3996 3990
subst 3980 3987 3981 3991 3997
subst 3980 3981 3938 3986 3998
* 17 268
= 3878 268
refl 4000
law 4002
subst 4001 268 3324 3961 4003
* 3296 1
* 127 1620
= 4005 4006
spec 3993 127 3994
spec 4007 1 4008
subst 3978 4000 3979 4004 4009
subst 3978 3979 3938 3999 4010
= 3828 64
refl 1751
law 4013
subst 4012 378 929 3947 4014
subst 3931 3977 3938 4011 4015
subst 3931 3938 3932 3976 4016
subst 3931 3932 163 3937 4017
mp 1752 3930 4018
intro 4019
mp 3929 1967 4020
intro 4021
gen 4022
mp 943 1967 4023
intro 4024
dne 4025
intro 4026
gen 4027
gen 4028
gen 4029
mp 1759 3924 4030
intro 4031
= 25 17
imp 4033 89
all 4034
imp 4035 89
imp 398 1538
all 4037
imp 4038 89
imp 298 4039
imp 4040 89
imp 4041 89
imp 527 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 2080 4047
= 25 142
imp 4049 89
all 4050
imp 4051 89
imp 4052 1744
all 4053
spec 1747 5 1967
spec 4054 5 4055
spec 4048 1 4056
spec 107 5 1967
mp 4036 4057 4058
gen 4059
gen 4060
mp 1750 4032 4061
intro 4062
= 25 313
imp 4064 89
all 4065
imp 4066 89
imp 4067 1744
all 4068
all 4069
imp 1747 4070
all 4071
= 25 0
imp 4073 89
all 4074
imp 4075 89
imp 4076 1744
all 4077
all 4078
ind 1747
imp 446 1482
all 4081
imp 4082 89
imp 92 4083
imp 4084 89
imp 4085 89
imp 298 4086
imp 4087 89
spec 1742 1 1967
imp 446 446
imp 298 4090
all 4091
imp 4092 89
imp 1427 4093
imp 4094 89
imp 4095 89
imp 944 4096
imp 4097 89
spec 1480 5 1967
mp 4076 4099 1967
subst 1399 5 0 4100 3157
spec 1490 1 1967
subst 4098 0 5 4101 4102
mp 4088 4089 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 4079 4080 4108
imp 780 1205
= 1503 17
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 453 4115
imp 4116 89
imp 523 4117
imp 4118 89
imp 4110 4119
imp 4120 89
imp 4121 89
all 4122
spec 1536 1 1967
spec 1535 5 4124
imp 1735 89
all 4126
imp 4127 89
imp 1671 89
all 4129
= 25 394
imp 4131 89
all 4132
imp 4133 89
imp 4134 1744
= 25 542
imp 4136 89
all 4137
imp 4138 89
imp 4139 1744
all 4140
spec 4141 1 1967
spec 4135 17 4142
spec 282 1 1967
spec 281 127 4144
= 128 591
imp 4146 89
all 4147
imp 4148 89
imp 665 201
imp 1097 4150
spec 2990 17 2991
spec 4151 313 4152
mp 4118 1967 1967
intro 4154
intro 4155
mp 4120 1967 4156
intro 4157
dne 4158
= 0 17
imp 4160 89
= 0 1
imp 4162 89
imp 4163 259
imp 112 4164
spec 225 0 1967
spec 4165 17 4166
spec 112 17 1967
mp 2118 4167 4168
refl 0
law 4170
subst 206 0 17 1967 4171
mp 780 1967 4172
intro 4173
mp 4161 4169 4174
mp 523 4159 4175
mp 453 1967 1967
intro 4177
intro 4178
mp 4116 4176 4179
intro 4180
dne 4181
mp 453 4153 4182
mp 4149 4183 1967
mp 2340 4145 4184
mp 393 4143 4185
imp 1777 1655
all 4187
imp 4188 89
imp 527 4189
imp 4190 89
imp 4191 89
imp 398 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
spec 4195 1 1967
= 17 127
imp 3718 4199
= 246 394
imp 4201 89
all 4202
imp 4203 89
+ 1588 127
= 4205 142
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 750 4210
imp 4211 89
imp 4204 4212
imp 4213 89
imp 4200 4214
imp 4215 89
imp 1777 298
imp 527 4217
all 4218
imp 4219 89
imp 398 4220
imp 4221 89
imp 4222 89
imp 446 4223
imp 4224 89
imp 4225 4194
imp 4216 4226
= 5 142
imp 3722 4228
= 246 542
imp 4230 89
all 4231
imp 4232 89
+ 2440 17
= 4234 394
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 713 4239
imp 4240 89
imp 4233 4241
imp 4242 89
imp 4229 4243
imp 4244 89
imp 2582 298
imp 446 4246
all 4247
imp 4248 89
imp 1777 4249
imp 4250 89
imp 4251 89
imp 298 4252
imp 4253 89
imp 2582 4217
all 4255
imp 4256 89
imp 398 4257
imp 4258 89
imp 4259 89
imp 1777 4260
imp 4261 89
imp 4254 4262
imp 4245 4263
all 4264
= 542 0
imp 4266 1714
= 246 549
imp 4268 89
all 4269
imp 4270 89
= 184 549
imp 4272 89
all 4273
imp 4274 89
+ 2484 17
= 4276 127
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 4271 4283
imp 4284 89
imp 4267 4285
imp 4286 89
imp 2597 298
imp 446 4288
all 4289
imp 4290 89
imp 2582 4291
imp 4292 89
imp 4293 89
imp 298 4294
imp 4295 89
imp 2597 1547
all 4297
imp 4298 89
imp 446 4299
imp 4300 89
imp 4301 89
imp 2582 4302
imp 4303 89
imp 4296 4304
imp 4287 4305
all 4306
all 4307
spec 1740 127 1967
spec 4308 17 4309
spec 4265 5 4310
spec 4227 1 4311
mp 1727 4312 1967
mp 1671 4313 1967
mp 1735 4198 4314
intro 4315
mp 4197 1967 4316
intro 4317
gen 4318
mp 4130 4186 4319
intro 4320
dne 4321
mp 4128 1967 4322
intro 4323
gen 4324
mp 4123 4125 4325
intro 4326
dne 4327
mp 1744 1967 4328
intro 4329
subst 4098 0 5 3778 4102
mp 4088 4089 4331
intro 4332
mp 1744 1967 4333
intro 4334
mp 1340 4330 4335
intro 4336
dne 4337
intro 4338
gen 4339
gen 4340
intro 4341
gen 4342
mp 4072 4109 4343
mp 1748 4063 4344
intro 4345
imp 398 4217
all 4347
imp 4348 89
imp 398 4349
imp 4350 89
imp 4351 89
imp 527 4352
imp 4353 89
imp 4354 4194
imp 1777 1538
all 4356
imp 4357 89
imp 298 4358
imp 4359 89
imp 4360 89
imp 398 4361
imp 4362 89
imp 446 4217
all 4364
imp 4365 89
imp 398 4366
imp 4367 89
imp 4368 89
imp 298 4369
imp 4370 89
imp 4363 4371
all 4372
spec 1558 17 1967
spec 4373 127 4374
spec 4355 1 4375
+ 142 1588
= 1597 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
+ 142 3673
+ 394 2440
= 4385 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4225 4354
imp 4393 4394
* 549 5
+ 394 4396
+ 127 2484
= 4397 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 398 4246
all 4406
imp 4407 89
imp 1777 4408
imp 4409 89
imp 4410 89
imp 527 4411
imp 4412 89
imp 4413 4254
imp 4405 4414
all 4415
* 720 5
+ 142 4417
+ 127 2636
= 4418 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 527 4288
all 4427
imp 4428 89
imp 2582 4429
imp 4430 89
imp 4431 89
imp 446 4432
imp 4433 89
imp 4434 4296
imp 4426 4435
all 4436
all 4437
spec 1676 127 1967
spec 4438 5 4439
spec 4416 17 4440
spec 4395 1 4441
imp 3718 1501
+ 1588 5
= 4444 142
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 760 4449
imp 4450 89
imp 4204 4451
imp 4452 89
imp 4443 4453
imp 4454 89
+ 17 3673
= 4456 4386
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4455 4463
imp 781 3198
= 1521 394
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 409 4470
imp 4471 89
imp 255 4472
imp 4473 89
imp 4465 4474
imp 4475 89
+ 542 268
= 1574 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4476 4484
all 4485
spec 1711 17 1967
spec 4486 127 4487
spec 4464 5 4488
mp 1727 4489 1967
mp 4384 4442 4490
mp 1671 4491 1967
mp 1663 4376 4492
intro 4493
intro 4494
gen 4495
gen 4496
gen 4497
gen 4498
mp 1741 4346 4499
intro 4500
imp 811 89
all 4502
= 818 394
imp 4504 89
imp 453 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 255 4510
imp 4511 89
imp 1678 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
spec 1686 17 1967
spec 4517 5 4518
+ 394 1620
= 1619 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
spec 4525 1 1967
+ 5 70
* 17 0
+ 127 4530
= 4529 4531
spec 1703 0 1967
= 1574 1
+ 163 17
= 4535 1
* 127 0
+ 142 4537
= 1 4538
= 4538 1
+ 127 0
add0 127
law 4542
= 4538 143
mul0 17
law 4545
refl 4531
law 4547
subst 4544 4530 0 4546 4548
subst 4540 4541 127 4543 4549
subst 4539 4531 127 4550 4548
= 5 127
imp 780 4552
= 184 127
imp 4554 89
all 4555
imp 4556 89
+ 268 17
= 4558 142
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 523 4565
imp 4566 89
imp 4553 4567
imp 4568 89
imp 1713 781
= 162 394
imp 4571 89
imp 760 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 389 4577
imp 4578 89
imp 4570 4579
imp 4580 89
imp 1713 3198
+ 1620 5
= 4583 394
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 786 4588
imp 4589 89
imp 389 4590
imp 4591 89
imp 4582 4592
imp 4593 89
imp 4594 801
imp 4581 4595
imp 3718 781
+ 3664 1
= 4598 542
imp 4599 89
imp 2492 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4204 4605
imp 4606 89
imp 4597 4607
imp 4608 89
= 1 394
imp 3718 4610
= 4444 542
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 760 4616
imp 4617 89
imp 4204 4618
imp 4619 89
imp 4611 4620
imp 4621 89
imp 4622 763
imp 4609 4623
all 4624
= 787 549
imp 4626 89
imp 786 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 523 4632
imp 4633 89
imp 782 4634
imp 4635 89
imp 780 2583
= 1503 549
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 453 4642
imp 4643 89
imp 523 4644
imp 4645 89
imp 4637 4646
imp 4647 89
= 818 542
imp 4648 4649
imp 4636 4650
all 4651
all 4652
spec 1699 127 1967
spec 4653 17 4654
spec 4625 1 4655
spec 4596 5 4656
mp 811 4657 1967
mp 4569 4658 1967
subst 4536 127 4531 4551 4659
+ 3236 5
= 1 4535
= 4535 42
refl 1521
law 4664
subst 4663 70 3236 3446 4665
subst 4662 1521 4661 4666 4665
+ 5 3236
= 25 42
spec 15 5 1967
spec 4669 3236 4670
= 1574 25
refl 4529
law 4673
subst 4672 70 3236 3446 4674
subst 4534 4668 4661 4671 4675
subst 4534 4661 1521 4667 4676
subst 4534 1521 4531 4660 4677
mp 4532 4533 4678
intro 4679
mp 1705 4528 4680
intro 4681
mp 4527 1967 4682
intro 4683
gen 4684
mp 4503 4519 4685
intro 4686
dne 4687
intro 4688
gen 4689
gen 4690
gen 4691
mp 1712 4501 4692
intro 4693
imp 1713 780
+ 751 1
= 4696 394
imp 4697 89
imp 760 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 389 4703
imp 4704 89
imp 4695 4705
imp 4706 89
imp 4594 791
imp 4707 4708
imp 389 4709
imp 4622 766
imp 4609 4711
imp 4204 4712
all 4713
imp 4649 89
imp 453 4715
imp 4716 89
imp 4648 4717
imp 4636 4718
imp 523 4719
all 4720
all 4721
spec 1693 127 1967
spec 4722 17 4723
spec 4714 5 4724
spec 4710 1 4725
mp 523 4726 4175
mp 798 4727 1967
mp 1514 4728 1967
mp 819 1967 1967
intro 4730
intro 4731
mp 821 4729 4732
intro 4733
dne 4734
mp 819 1967 4735
intro 4736
= 475 1
mp 1502 1967 1967
intro 4739
intro 4740
mp 1513 1967 4741
intro 4742
dne 4743
mp 780 4744 1967
spec 3 1 1967
= 475 13
= 378 1
* 0 5
spec 49 5 1967
= 378 3236
subst 4751 17 0 1967 3334
subst 4748 4749 0 4750 4752
refl 818
law 4754
subst 4747 69 0 4753 4755
subst 4738 2 1 4746 4756
subst 4738 1 127 4745 4757
mp 819 1967 4758
intro 4759
mp 1760 4737 4760
intro 4761
dne 4762
intro 4763
intro 4764
gen 4765
gen 4766
gen 4767
gen 4768
mp 1700 4694 4769
intro 4770
mp 795 1967 1967
intro 4772
intro 4773
mp 797 1967 4774
intro 4775
dne 4776
mp 523 4777 1967
= 475 142
imp 4779 89
imp 1097 4780
imp 4781 89
= 1716 394
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 1097 4787
imp 4788 89
imp 750 4784
imp 4790 89
+ 3829 1
= 4792 542
imp 4793 89
imp 2492 4794
imp 4795 89
= 127 1
imp 1714 89
imp 4797 4798
+ 751 5
= 4800 394
imp 4801 89
imp 541 4802
imp 4803 89
+ 3829 17
= 4805 542
imp 4806 89
imp 895 4807
imp 4808 89
+ 1586 1
= 4810 542
imp 4811 89
imp 2492 4812
imp 4813 89
= 142 5
imp 4815 769
imp 4816 89
imp 4814 4817
imp 4809 4818
* 542 394
+ 4820 127
= 4821 549
imp 4822 89
imp 2525 4823
imp 4824 89
= 7 549
imp 4826 89
all 4827
imp 4828 89
+ 3673 1
= 4830 549
imp 4831 89
imp 4829 4832
imp 4833 89
= 394 5
imp 4797 89
imp 4835 4836
imp 4837 89
imp 4834 4838
imp 4825 4839
all 4840
= 695 720
imp 4842 89
all 4843
imp 4844 89
* 549 542
+ 4846 17
= 4847 720
imp 4848 89
imp 4845 4849
imp 4850 89
= 7 720
imp 4852 89
all 4853
imp 4854 89
+ 4396 1
= 4856 720
imp 4857 89
imp 4855 4858
imp 4859 89
= 542 5
imp 4861 769
imp 4862 89
imp 4860 4863
imp 4851 4864
all 4865
all 4866
= 695 896
imp 4868 89
all 4869
imp 4870 89
* 720 127
+ 4872 17
= 4873 896
imp 4874 89
imp 4871 4875
imp 4876 89
= 7 896
imp 4878 89
all 4879
imp 4880 89
+ 4417 1
= 4882 896
imp 4883 89
imp 4881 4884
imp 4885 89
imp 4886 771
imp 4877 4887
all 4888
all 4889
all 4890
= 752 903
imp 4892 89
imp 750 4893
imp 4894 89
= 762 903
imp 4896 89
imp 760 4897
imp 4898 89
imp 4899 771
imp 4895 4900
all 4901
all 4902
all 4903
all 4904
spec 778 394 1967
spec 4905 142 4906
spec 4891 127 4907
spec 4867 5 4908
spec 4841 1 4909
spec 4819 17 4910
mp 4804 4911 1967
mp 4791 4912 1967
mp 1714 1967 1967
intro 4914
intro 4915
mp 4799 4913 4916
intro 4917
dne 4918
subst 4796 5 17 4919 1967
intro 4920
mp 750 1967 1967
mp 4783 4922 1967
intro 4923
mp 4791 4921 4924
mp 756 1967 4925
intro 4926
gen 4927
mp 4785 1967 4928
intro 4929
dne 4930
intro 4931
mp 4786 1967 1967
intro 4933
intro 4934
mp 4788 1967 4935
intro 4936
dne 4937
mp 4786 4932 4938
intro 4939
mp 1097 1967 1967
intro 4941
intro 4942
mp 4788 1967 4943
intro 4944
dne 4945
mp 1097 4940 4946
intro 4947
imp 1713 4228
imp 389 4789
imp 4950 89
imp 4949 4951
mp 4950 1967 1967
intro 4953
intro 4954
mp 4952 1967 4955
intro 4956
dne 4957
mp 389 4958 1967
mp 4789 4948 4959
intro 4960
mp 788 1967 1967
intro 4962
intro 4963
mp 790 1967 4964
intro 4965
dne 4966
mp 788 4961 4967
intro 4968
mp 786 1967 1967
intro 4970
intro 4971
mp 790 1967 4972
intro 4973
dne 4974
mp 786 4969 4975
intro 4976
mp 791 4977 1967
mp 4782 1967 4978
intro 4979
gen 4980
mp 793 4778 4981
intro 4982
dne 4983
intro 4984
intro 4985
intro 4986
gen 4987
gen 4988
gen 4989
gen 4990
mp 1694 4771 4991
intro 4992
= 818 142
imp 4994 89
imp 453 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 259 5003
spec 1499 5 1967
spec 5004 1 5005
spec 4165 1 4166
spec 112 1 1967
mp 112 5007 5008
subst 206 0 1 1967 4171
mp 206 1967 5010
intro 5011
mp 4163 5009 5012
mp 259 5006 5013
imp 4503 89
imp 1713 206
imp 766 89
all 5017
imp 5018 89
imp 389 5019
imp 5020 89
imp 5016 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
spec 5024 5 1967
imp 791 4707
imp 766 4609
all 5029
imp 4717 4636
all 5031
all 5032
spec 826 127 1967
spec 5033 17 5034
spec 5030 5 5035
spec 5028 1 5036
mp 822 5037 1967
mp 798 5027 5038
intro 5039
mp 5026 1967 5040
intro 5041
gen 5042
mp 1493 1967 5043
intro 5044
dne 5045
mp 5015 1967 5046
intro 5047
gen 5048
mp 1496 5014 5049
intro 5050
dne 5051
mp 1685 1967 5052
intro 5053
= 0 0
imp 206 5055
* 5 0
+ 5057 1
= 5058 17
imp 5059 89
imp 409 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 259 5065
imp 5066 89
imp 5056 5067
imp 5068 89
spec 1683 0 1967
intro 4171
mp 5056 1967 5071
imp 259 4163
spec 204 0 1967
spec 5073 1 5074
mp 259 5075 1967
refl 1
law 5077
subst 1205 1 0 1967 5078
mp 4162 5076 5079
intro 5080
dne 5081
intro 5082
mp 5066 5072 5083
intro 5084
mp 5069 5070 5085
intro 5086
mp 1685 1967 5087
intro 5088
mp 207 5054 5089
intro 5090
dne 5091
gen 5092
gen 5093
mp 1687 4993 5094
intro 5095
+ 127 69
+ 0 70
= 5097 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
spec 1584 1 1967
spec 1583 5 5106
+ 142 69
= 5108 5098
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
+ 142 70
= 5097 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
+ 142 163
+ 394 268
= 5124 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
+ 394 163
+ 17 268
= 5133 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
= 5124 5134
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5141 5148
imp 5132 5149
+ 394 761
= 5151 1630
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
= 5151 1621
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 1628 5165
imp 5158 5166
all 5167
spec 1617 1 1967
spec 1616 5 5169
spec 5168 17 5170
spec 5150 0 5171
+ 127 70
= 5108 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
= 1574 5125
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5141 5187
spec 1640 1 1967
spec 1639 17 5189
spec 5188 5 5190
= 70 394
imp 5192 89
all 5193
imp 5194 89
+ 394 3673
+ 17 2440
= 5196 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 5141
imp 5195 5205
= 268 542
imp 5207 89
all 5208
imp 5209 89
+ 127 4396
+ 17 2484
= 5211 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 1628
imp 5210 5220
all 5221
spec 1650 1 1967
spec 1649 127 5223
spec 5222 17 5224
spec 5206 5 5225
mp 1660 1967 1967
intro 5227
intro 5228
mp 1662 1967 5229
intro 5230
dne 5231
mp 527 1967 1967
intro 5233
intro 5234
mp 1659 5232 5235
intro 5236
dne 5237
mp 527 5226 5238
mp 1596 5239 1967
mp 5180 5191 5240
mp 5123 5172 5241
spec 1653 1 1967
spec 1652 17 5243
mp 446 1967 1967
intro 5245
intro 5246
mp 1662 1967 5247
intro 5248
dne 5249
mp 446 5244 5250
mp 5115 5242 5251
mp 5105 5107 5252
mp 298 1967 5253
mp 527 1967 5238
imp 1777 446
imp 398 5256
all 5257
imp 5258 89
imp 5195 5259
imp 5260 89
imp 5261 89
imp 3460 5262
mp 5261 1967 1967
intro 5264
intro 5265
mp 5263 1967 5266
intro 5267
dne 5268
mp 5258 1967 1967
intro 5270
intro 5271
mp 5260 5269 5272
intro 5273
dne 5274
spec 5257 1 5275
+ 394 69
= 5277 5098
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
spec 1583 127 5106
= 5277 5116
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
+ 542 163
= 5293 5125
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 5293 5134
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5141 5307
imp 5300 5308
+ 549 761
= 5310 1630
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 5310 1621
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 1628 5324
imp 5317 5325
all 5326
spec 1616 127 5169
spec 5327 17 5328
spec 5309 0 5329
+ 394 70
= 5108 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
spec 5188 127 5190
= 70 542
imp 5340 89
all 5341
imp 5342 89
= 4397 5212
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 5141
imp 5343 5351
= 268 549
imp 5353 89
all 5354
imp 5355 89
+ 127 4417
+ 17 2636
= 5357 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 1628
imp 5356 5366
all 5367
spec 1649 142 5223
spec 5368 17 5369
spec 5352 127 5370
mp 398 5371 1967
+ 142 2440
= 5196 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
+ 542 4396
= 5381 5212
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
+ 17 4396
+ 542 2484
= 5389 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5388 5397
+ 17 4417
= 5399 4419
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5365 5406
all 5407
spec 1640 142 1967
spec 5408 127 5409
spec 5398 17 5410
mp 5380 5411 1967
mp 4393 5372 5412
mp 5338 5339 5413
mp 5292 5330 5414
mp 446 5244 1967
mp 5115 5415 5416
mp 5284 5285 5417
mp 527 5276 5418
mp 398 5419 1967
intro 5420
intro 5421
gen 5422
mp 1665 5255 5423
intro 5424
mp 1668 5254 5425
intro 5426
intro 5427
intro 5428
gen 5429
gen 5430
gen 5431
gen 5432
mp 1677 5096 5433
intro 5434
+ 0 1620
= 1619 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
+ 17 4537
= 5444 1575
imp 5445 89
all 5446
imp 5447 89
spec 5441 0 1967
+ 5 4530
= 5450 5098
spec 5446 1 1967
= 5444 1
= 163 1
+ 0 163
= 1 5455
= 5455 1
+ 0 3236
spec 3 3236 1967
= 5455 2
refl 5098
law 5461
subst 5460 70 3236 3446 5462
subst 5457 5458 3236 5459 5463
subst 5456 5098 3236 5464 5462
subst 5454 3236 5098 5465 3446
subst 3445 70 5 1967 3448
subst 768 70 5098 5466 5467
+ 5 0
add0 5
law 5470
= 5444 25
refl 5450
law 5473
subst 5472 4530 0 4546 5474
subst 5453 5469 5 5471 5475
subst 5453 5 5098 5468 5476
mp 5451 5452 5477
intro 5478
mp 5448 5449 5479
intro 5480
mp 5443 1967 5481
intro 5482
gen 5483
mp 943 1967 5484
intro 5485
dne 5486
intro 5487
gen 5488
gen 5489
mp 1654 5435 5490
intro 5491
+ 127 2440
= 4385 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
+ 142 2484
= 4397 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
+ 542 4417
+ 394 2636
= 5509 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
* 549 378
+ 394 5518
= 5519 5501
imp 5520 89
all 5521
imp 5522 89
spec 5515 69 1967
* 542 69
+ 142 5525
* 542 70
+ 127 5527
= 5526 5528
spec 5521 70 1967
= 5519 1
* 3671 5
+ 142 5532
* 549 127
* 5534 17
+ 394 5535
= 5536 1
+ 394 3671
= 5538 1
= 4385 1
+ 127 3672
* 5534 5
+ 142 5542
= 5543 1
* 17 542
* 1 5545
+ 5546 127
* 549 163
+ 142 5548
= 1 5549
= 5549 1
+ 127 5546
+ 1 142
= 143 5553
spec 15 127 1967
spec 5554 5546 5555
= 5549 143
= 5548 1
* 542 3236
* 549 2846
= 5560 1
* 1 3671
* 5 5534
= 5563 59
* 1 549
= 2484 5565
spec 66 542 1967
spec 5566 17 5567
refl 5562
law 5569
subst 5564 3671 5545 5568 5570
* 1 542
* 5572 17
* 5 549
* 5574 1
* 5 2484
= 5575 5576
spec 85 542 3955
spec 5577 17 5578
* 2440 17
* 4396 127
= 5581 3324
spec 5566 1 5567
refl 5580
law 5584
subst 5582 2440 5572 5583 5585
= 1 5581
* 4396 1
* 549 59
= 5588 5589
* 4417 1
* 720 59
= 5591 5592
all 5593
spec 86 542 1967
spec 5594 1 5595
spec 5590 17 5596
subst 5587 5580 5559 5597 5585
subst 5561 5580 5573 5586 5598
subst 5561 5573 5562 5579 5599
subst 5561 5562 5546 5571 5600
= 5548 2484
refl 5527
law 5603
subst 5602 70 3236 3446 5604
subst 5558 5559 5546 5601 5605
refl 5528
law 5607
subst 5557 5527 5546 5606 5608
subst 5551 5552 5547 5556 5609
subst 5550 5528 5547 5610 5608
= 5543 143
= 5542 1
* 5545 1
* 127 549
* 5615 5
= 5616 1
* 17 5572
* 127 5574
= 5619 1
* 3236 542
spec 3984 542 3985
* 70 542
* 163 549
= 5624 5565
refl 5623
law 5626
subst 5625 70 3236 3446 5627
= 1 5624
spec 3851 542 3995
subst 5629 5623 5618 5630 5627
subst 5620 5623 5621 5628 5631
subst 5620 5621 5546 5622 5632
* 17 2440
* 127 4396
= 5635 268
refl 5634
law 5637
subst 5636 2440 5572 5583 5638
* 5615 1
* 127 2484
= 5640 5641
spec 3993 542 3994
spec 5642 1 5643
subst 5617 5634 5618 5639 5644
subst 5617 5618 5546 5633 5645
= 5542 64
refl 3672
law 5648
subst 5647 3671 5545 5568 5649
subst 5613 5614 5546 5646 5650
refl 5541
law 5652
subst 5612 3672 5546 5651 5653
subst 5544 5552 5547 5556 5654
subst 5544 5547 5528 5611 5655
+ 142 64
= 4385 5657
= 1 5534
refl 3671
law 5660
subst 5659 3671 394 1967 5661
refl 1589
law 5663
subst 5658 394 3671 5662 5664
subst 5540 5541 5528 5656 5665
subst 5539 1589 5528 5666 1967
+ 394 3236
= 5536 5668
refl 5533
law 5670
subst 5669 3671 394 1967 5671
subst 5537 1587 5528 5667 5672
* 5 5545
+ 5674 142
= 1 5536
+ 142 5674
+ 1 394
= 2530 5678
spec 15 142 1967
spec 5679 5674 5680
= 5536 2530
= 5535 1
* 5545 5
* 5615 17
= 5685 1
* 5 542
* 17 5687
* 17 549
* 127 5689
= 5690 1
* 1069 542
= 3977 4000
spec 3852 17 3853
spec 5693 542 5694
* 69 542
* 378 549
= 5697 5565
refl 5696
law 5699
subst 5698 69 1069 3327 5700
= 1 5697
= 1751 3932
spec 3993 5 3994
spec 5703 542 5704
subst 5702 5696 5688 5705 5700
subst 5691 5696 5692 5701 5706
subst 5691 5692 5674 5695 5707
* 17 3673
* 549 17
* 127 5710
= 5711 268
spec 5566 5 5567
refl 5709
law 5714
subst 5712 3673 5687 5713 5715
spec 5642 5 5643
subst 5686 5709 5688 5716 5717
subst 5686 5688 5674 5708 5718
= 5535 3236
refl 5532
law 5721
subst 5720 3671 5545 5568 5722
subst 5683 5684 5674 5719 5723
subst 5682 5532 5674 5724 5671
subst 5537 5677 5675 5681 5725
subst 5676 5533 5675 5726 5671
= 5519 2530
= 5518 1
* 542 1069
* 549 929
= 5731 1
* 5 3671
* 17 5534
= 5734 70
refl 5733
law 5736
subst 5735 3671 5545 5568 5737
* 5687 17
* 5689 1
* 17 2484
= 5740 5741
spec 3852 542 3853
spec 5742 17 5743
* 3673 17
* 5710 127
= 5746 3324
refl 5745
law 5748
subst 5747 3673 5687 5713 5749
= 1 5746
* 5710 1
* 549 70
= 5752 5753
spec 5594 5 5595
spec 5754 17 5755
subst 5751 5745 5730 5756 5749
subst 5732 5745 5739 5750 5757
subst 5732 5739 5733 5744 5758
subst 5732 5733 5674 5738 5759
= 5518 2484
refl 5525
law 5762
subst 5761 69 1069 3327 5763
subst 5729 5730 5674 5760 5764
refl 5526
law 5766
subst 5728 5525 5674 5765 5767
subst 5531 5677 5675 5681 5768
subst 5531 5675 5533 5727 5769
subst 5531 5533 5528 5673 5770
mp 5529 5530 5771
intro 5772
mp 5523 5524 5773
intro 5774
mp 5517 1967 5775
intro 5776
gen 5777
mp 1592 1967 5778
intro 5779
dne 5780
mp 5508 1967 5781
intro 5782
gen 5783
mp 1595 1967 5784
intro 5785
dne 5786
mp 5500 1967 5787
intro 5788
gen 5789
mp 1644 1967 5790
intro 5791
dne 5792
intro 5793
intro 5794
gen 5795
gen 5796
gen 5797
gen 5798
mp 1651 5492 5799
intro 5800
spec 4391 1 1967
= 1621 1619
spec 4379 5 1967
+ 142 3664
= 1 5805
refl 1619
law 5807
subst 5806 1619 1621 1967 5808
mp 5803 5804 5809
intro 5810
mp 4381 5802 5811
intro 5812
mp 4393 1967 5813
intro 5814
gen 5815
mp 1624 1967 5816
intro 5817
dne 5818
mp 4384 1967 5819
intro 5820
gen 5821
mp 1627 1967 5822
intro 5823
dne 5824
intro 5825
gen 5826
gen 5827
gen 5828
mp 1641 5801 5829
intro 5830
= 5196 5493
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
= 5381 5501
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
+ 549 4417
= 5846 5510
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
* 896 5
+ 720 5854
* 896 1
+ 542 5856
= 5855 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
* 720 148
+ 549 5865
= 5866 5510
imp 5867 89
all 5868
imp 5869 89
spec 5862 150 1967
* 549 150
+ 542 5872
* 549 25
+ 142 5874
= 5873 5875
spec 5868 25 1967
= 5866 1
+ 542 5534
+ 5879 4396
* 720 142
+ 549 5881
* 720 17
+ 5882 5883
= 5884 1
+ 394 5710
+ 5886 4396
+ 542 4872
+ 5888 5883
= 5889 1
+ 4397 5710
+ 542 5883
+ 5892 4872
= 5893 1
+ 5501 5710
+ 394 4417
+ 5896 4872
= 5897 1
+ 5689 142
+ 5565 5899
* 720 150
+ 394 5901
= 1 5902
= 5902 1
+ 5565 5689
+ 142 5905
* 5 720
* 127 720
+ 5907 5908
+ 394 5909
= 5910 1
+ 142 5689
+ 5565 5912
+ 394 5908
+ 5907 5914
+ 5907 1
= 5915 5916
spec 5679 5689 5680
refl 5913
law 5919
subst 5917 5912 5899 5918 5920
+ 394 5916
+ 5907 2530
= 5922 5923
+ 542 8
+ 5 2545
= 5925 5926
all 5927
spec 34 142 1967
spec 5928 5565 5929
spec 5924 5689 5930
subst 5911 5913 5900 5921 5931
= 5902 2530
= 5901 1
* 549 42
+ 5 127
* 720 5936
= 5937 1
+ 2484 5710
+ 4417 4872
= 5940 1
+ 5565 5710
+ 5907 4872
= 5943 5916
* 1 720
= 2636 5945
spec 66 549 1967
spec 5946 17 5947
refl 5942
law 5949
subst 5944 5710 5689 5948 5950
+ 1 4872
= 5940 5952
spec 5946 1 5947
refl 5939
law 5955
subst 5953 2484 5565 5954 5956
subst 5941 5942 5905 5951 5957
* 720 8
+ 4417 2636
= 5959 5960
* 896 8
+ 5854 5856
= 5962 5963
all 5964
spec 74 549 1967
spec 5965 1 5966
spec 5961 17 5967
subst 5938 5939 5905 5958 5968
= 5901 2636
+ 1 127
= 128 5971
spec 15 17 1967
spec 5972 1 5973
refl 5874
law 5975
subst 5970 25 42 5974 5976
subst 5934 5935 5905 5969 5977
refl 5875
law 5979
subst 5933 5874 5905 5978 5980
subst 5904 5906 5900 5932 5981
subst 5903 5875 5900 5982 5980
+ 5565 142
+ 5984 5689
+ 5907 394
+ 5986 5908
= 5987 1
+ 5986 1
= 5989 5923
* 17 896
+ 5991 5
+ 5992 1
+ 5991 8
= 5993 5994
all 5995
spec 23 5565 1967
spec 5996 142 5997
spec 5990 5689 5998
subst 5988 5913 5900 5921 5999
+ 5984 5710
+ 5986 4872
= 6002 5989
refl 6001
law 6004
subst 6003 5710 5689 5948 6005
= 5897 5952
= 5896 1
+ 142 5565
spec 5679 5565 5680
= 5896 2530
refl 5501
law 6012
subst 6011 2484 5565 5954 6013
subst 6008 6009 5984 6010 6014
refl 5895
law 6016
subst 6007 5501 5984 6015 6017
subst 5898 6001 5985 6006 6018
subst 5898 5985 5900 6000 6019
subst 5898 5900 5875 5983 6020
= 5893 5952
refl 5891
law 6023
subst 6022 4397 5501 1967 6024
subst 5894 5895 5875 6021 6025
+ 5689 394
+ 5574 6027
= 1 5893
+ 5574 394
+ 6030 5689
* 17 720
+ 6032 542
+ 6033 5908
= 6034 1
+ 394 5689
+ 5574 6036
+ 542 5908
+ 6032 6038
+ 6032 1
= 6039 6040
+ 1 542
= 2545 6042
spec 15 394 1967
spec 6043 5689 6044
refl 6037
law 6046
subst 6041 6036 6027 6045 6047
+ 6033 1
+ 6032 2545
= 6049 6050
* 127 896
+ 6052 5
+ 6053 1
+ 6052 8
= 6054 6055
all 6056
spec 23 5574 1967
spec 6057 394 6058
spec 6051 5689 6059
subst 6035 6037 6028 6048 6060
+ 6030 5710
+ 6033 4872
= 6063 6049
refl 6062
law 6065
subst 6064 5710 5689 5948 6066
= 5892 1
+ 394 5574
spec 6043 5574 6044
= 5892 2545
spec 5946 5 5947
refl 4397
law 6073
subst 6071 4396 5574 6072 6074
subst 6068 6069 6030 6070 6075
subst 6022 4397 6030 6076 6024
subst 5894 6062 6031 6067 6077
subst 5894 6031 6028 6061 6078
subst 6029 5891 6028 6079 6024
+ 6027 5574
+ 5908 542
+ 6082 6032
= 6083 1
+ 5689 6030
+ 5908 6040
+ 5908 1
+ 6032 6087
= 6086 6088
* 142 896
+ 6090 8
+ 6090 1
+ 5 6092
= 6091 6093
all 6094
spec 34 5689 1967
spec 6095 5574 6096
spec 6089 394 6097
+ 5689 6069
+ 542 6032
+ 5908 6100
= 6101 6087
refl 6099
law 6103
subst 6102 6069 6030 6070 6104
+ 6082 1
+ 5908 2545
= 6106 6107
+ 6090 5
+ 6109 1
= 6110 6091
all 6111
spec 23 5689 1967
spec 6112 394 6113
spec 6108 5574 6114
subst 6084 6099 6085 6105 6115
subst 6084 6085 6028 6098 6116
+ 6027 4396
+ 6082 5883
= 6119 6106
refl 6118
law 6121
subst 6120 4396 5574 6072 6122
+ 1 5883
= 5889 6124
= 5888 1
= 5888 2545
refl 5886
law 6128
subst 6127 5710 5689 5948 6129
subst 6126 6036 6027 6045 6130
refl 5887
law 6132
subst 6125 5886 6027 6131 6133
subst 5890 6118 6081 6123 6134
subst 5890 6081 6028 6117 6135
subst 5890 6028 5891 6080 6136
subst 5890 5891 5875 6026 6137
= 5884 6124
refl 5880
law 6140
subst 6139 5879 5886 1967 6141
subst 5885 5887 5875 6138 6142
+ 5615 542
+ 5574 6144
= 1 5884
+ 6144 5574
* 142 720
+ 6148 549
+ 6149 6032
= 6150 1
+ 5574 542
+ 5615 6152
+ 6148 6040
+ 6148 1
+ 6032 6155
= 6154 6156
* 394 896
+ 6158 8
+ 6158 1
+ 5 6160
= 6159 6161
all 6162
spec 34 5615 1967
spec 6163 5574 6164
spec 6157 542 6165
+ 542 5574
+ 5615 6167
+ 549 6032
+ 6148 6169
= 6170 6155
+ 549 1
+ 1 549
= 6172 6173
spec 15 542 1967
spec 6174 5574 6175
refl 6168
law 6177
subst 6171 6167 6152 6176 6178
+ 6149 1
+ 6148 6172
= 6180 6181
+ 6158 5
+ 6183 1
= 6184 6159
all 6185
spec 23 5615 1967
spec 6186 542 6187
spec 6182 5574 6188
subst 6151 6168 6153 6179 6189
subst 6151 6153 6145 6166 6190
+ 6144 4396
+ 6149 5883
= 6193 6180
refl 6192
law 6195
subst 6194 4396 5574 6072 6196
= 5882 1
+ 542 5615
spec 6174 5615 6175
= 5882 6172
spec 5946 127 5947
refl 5879
law 6203
subst 6201 5534 5615 6202 6204
subst 6198 6199 6144 6200 6205
subst 6139 5879 6144 6206 6141
subst 5885 6192 6147 6197 6207
subst 5885 6147 6145 6191 6208
subst 6146 5880 6145 6209 6141
+ 5574 5615
+ 542 6211
+ 6032 6148
+ 549 6213
= 6214 1
+ 5574 6199
+ 549 6148
+ 6032 6217
= 6218 6040
refl 6216
law 6220
subst 6219 6199 6144 6200 6221
+ 549 6040
+ 6032 6172
= 6223 6224
+ 720 8
+ 720 1
+ 5 6227
= 6226 6228
all 6229
spec 34 542 1967
spec 6230 5574 6231
spec 6225 5615 6232
subst 6215 6216 6145 6222 6233
= 5866 6172
= 5865 1
* 549 5936
+ 17 142
* 720 6238
= 6239 1
+ 4396 5534
+ 5883 5881
= 6242 1
+ 5574 5534
+ 6032 5881
= 6245 6040
refl 6244
law 6247
subst 6246 5534 5615 6202 6248
+ 1 5881
= 6242 6250
refl 6241
law 6252
subst 6251 4396 5574 6072 6253
subst 6243 6244 6211 6249 6254
* 720 25
+ 5883 2636
= 6256 6257
spec 5965 5 5966
spec 6258 127 6259
subst 6240 6241 6211 6255 6260
= 5865 2636
spec 5554 5 5555
refl 5872
law 6264
subst 6262 150 5936 6263 6265
subst 6236 6237 6211 6261 6266
refl 5873
law 6268
subst 6235 5872 6211 6267 6269
subst 5878 6212 6145 6234 6270
subst 5878 6145 5880 6210 6271
subst 5878 5880 5875 6143 6272
mp 5876 5877 6273
intro 6274
mp 5870 5871 6275
intro 6276
mp 5864 1967 6277
intro 6278
gen 6279
mp 5504 1967 6280
intro 6281
dne 6282
mp 5853 1967 6283
intro 6284
gen 6285
mp 5507 1967 6286
intro 6287
dne 6288
mp 5845 1967 6289
intro 6290
gen 6291
mp 1592 1967 6292
intro 6293
dne 6294
mp 5838 1967 6295
intro 6296
gen 6297
mp 1595 1967 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
gen 6305
gen 6306
mp 1618 5831 6307
intro 6308
+ 127 161
= 1620 6310
imp 6311 89
all 6312
imp 6313 89
= 1620 161
imp 6315 89
all 6316
imp 6317 89
+ 142 5
= 1588 6319
imp 6320 89
all 6321
imp 6322 89
= 1588 142
imp 6324 89
all 6325
imp 6326 89
imp 6323 6327
imp 3607 6328
= 2440 18
imp 6330 89
all 6331
imp 6332 89
imp 6333 2453
imp 2444 6334
all 6335
spec 1572 127 1967
spec 6336 17 6337
spec 6329 163 6338
= 163 163
spec 6316 5 1967
refl 163
law 6342
mp 6340 6341 6343
intro 6344
mp 6318 6339 6345
= 268 1574
spec 6312 1 1967
= 761 1
= 1 6310
refl 1574
law 6351
subst 6350 1574 1575 1967 6352
+ 0 761
= 1 6354
= 6354 1
+ 0 3324
spec 3 3324 1967
= 6354 2
refl 1575
law 6360
subst 6359 268 3324 3961 6361
subst 6356 6357 3324 6358 6362
subst 6355 1575 3324 6363 6361
subst 6349 3324 1575 6364 3961
subst 6349 1575 1574 6353 6365
mp 6347 6348 6366
intro 6367
mp 6314 6346 6368
mp 1645 1967 6369
intro 6370
gen 6371
mp 1578 1967 6372
intro 6373
dne 6374
mp 272 1967 6375
intro 6376
gen 6377
mp 1581 1967 6378
intro 6379
dne 6380
intro 6381
gen 6382
gen 6383
mp 1585 6309 6384
intro 6385
+ 5 17
= 268 6387
imp 6388 89
all 6389
imp 6390 89
= 1620 18
imp 6392 89
all 6393
imp 6394 89
imp 6395 2011
imp 3246 6396
= 1588 18
imp 6398 89
all 6399
imp 6400 89
imp 6401 3607
imp 3255 6402
all 6403
spec 1567 17 1967
spec 6404 1 6405
spec 6397 5 6406
mp 1154 6407 1967
spec 4669 1 4670
subst 2011 8 13 6409 1967
mp 6391 6408 6410
intro 6411
intro 6412
gen 6413
gen 6414
gen 6415
mp 1573 6386 6416
intro 6417
+ 127 17
= 1620 6419
imp 6420 89
all 6421
= 1588 127
imp 6423 89
all 6424
imp 6425 89
+ 142 127
+ 6427 1
= 6428 142
imp 6429 89
all 6430
imp 6431 89
refl 17
law 6433
subst 1501 17 0 1967 6434
spec 102 142 1967
subst 2444 0 17 6435 6436
intro 6437
= 128 0
imp 6439 89
all 6440
imp 6441 89
spec 1480 17 1967
+ 127 142
+ 6444 1
+ 0 142
= 6445 6446
imp 6447 89
all 6448
imp 6449 89
+ 6319 1
+ 0 5
= 6451 6452
imp 6453 89
all 6454
imp 6455 89
= 143 0
imp 6457 89
all 6458
imp 6459 89
imp 6456 6460
+ 505 1
= 6462 18
imp 6463 89
all 6464
imp 6465 89
= 2530 17
imp 6467 89
all 6468
imp 6469 89
imp 6466 6470
all 6471
spec 181 17 1967
spec 6472 0 6473
spec 6461 127 6474
= 6428 6446
imp 6476 89
all 6477
imp 6478 89
= 6445 6427
imp 6480 89
all 6481
imp 6482 89
+ 142 394
+ 6484 1
+ 394 142
= 6485 6486
imp 6487 89
all 6488
imp 6489 89
+ 6486 1
= 6491 5
imp 6492 89
all 6493
imp 6494 89
= 6485 5
imp 6496 89
all 6497
imp 6498 89
imp 6495 6499
imp 6490 6500
+ 0 127
+ 394 542
+ 6503 1
= 6504 17
imp 6505 89
all 6506
imp 6507 89
= 6504 5
imp 6509 89
all 6510
imp 6511 89
imp 123 6512
imp 6508 6513
all 6514
+ 17 127
spec 140 6516 1967
spec 6515 6419 6517
spec 6501 6502 6518
= 6516 6419
= 6444 1
imp 6521 6499
spec 125 6516 1967
spec 6522 6419 6523
= 1 6427
spec 5554 17 5555
refl 6419
law 6527
subst 6525 6419 6516 6526 6528
mp 6520 6524 6529
mp 6483 6519 6530
= 143 6446
imp 6532 89
all 6533
imp 6534 89
= 6491 394
imp 6536 89
all 6537
imp 6538 89
imp 2542 6495
imp 6539 6540
+ 542 394
+ 6542 1
= 6543 17
imp 6544 89
all 6545
imp 6546 89
= 6543 5
imp 6548 89
all 6549
imp 6550 89
imp 123 6551
imp 6547 6552
all 6553
spec 140 6419 1967
spec 6554 127 6555
spec 6541 6502 6556
mp 6432 6557 1967
= 127 6502
= 142 1
imp 6560 2542
spec 125 127 1967
spec 6561 6502 6562
= 1 6446
spec 3 127 1967
refl 6502
law 6566
subst 6564 6502 127 6565 6567
mp 6559 6563 6568
mp 6535 6558 6569
mp 6479 6531 6570
mp 6450 6475 6571
mp 6442 6443 6572
mp 780 6438 6573
intro 6574
= 4810 142
imp 6576 89
all 6577
imp 6578 89
= 6428 1586
imp 6580 89
all 6581
imp 6582 89
= 6491 3671
imp 6584 89
all 6585
imp 6586 89
+ 3671 1
= 6588 5
imp 6589 89
all 6590
imp 6591 89
imp 6592 6495
imp 6587 6593
spec 6554 1620 6555
spec 6594 127 6595
= 6419 1620
= 6427 1
imp 6598 6495
spec 125 6419 1967
spec 6599 1620 6600
= 1 1586
refl 1620
law 6603
subst 6602 1620 6419 1967 6604
mp 6597 6601 6605
mp 6583 6596 6606
= 4598 142
imp 6608 89
all 6609
imp 6610 89
= 4810 3664
imp 6612 89
all 6613
imp 6614 89
* 542 127
= 6588 6616
imp 6617 89
all 6618
imp 6619 89
+ 6616 1
= 6621 5
imp 6622 89
all 6623
imp 6624 89
imp 6625 6592
imp 6620 6626
+ 5534 1
= 6628 17
imp 6629 89
all 6630
imp 6631 89
= 6628 5
imp 6633 89
all 6634
imp 6635 89
imp 123 6636
imp 6632 6637
all 6638
spec 140 1620 1967
spec 6639 761 6640
spec 6627 127 6641
= 2530 394
imp 6643 89
all 6644
imp 6645 89
= 2545 542
imp 6647 89
all 6648
imp 6649 89
= 6588 3673
imp 6651 89
all 6652
imp 6653 89
imp 123 6654
imp 6650 6655
= 6172 549
imp 6657 89
all 6658
imp 6659 89
+ 5710 1
= 6661 4396
imp 6662 89
all 6663
imp 6664 89
imp 123 6665
imp 6660 6666
all 6667
= 6227 127
imp 6669 89
all 6670
imp 6671 89
+ 5883 1
= 6673 163
imp 6674 89
all 6675
imp 6676 89
imp 123 6677
imp 6672 6678
all 6679
all 6680
spec 172 142 1967
spec 6681 142 6682
spec 6668 1 6683
spec 6656 5 6684
spec 107 142 1967
mp 6646 6685 6686
imp 302 294
spec 221 5 1967
spec 6688 1 6689
mp 215 6690 1967
mp 219 6687 6691
mp 6615 6642 6692
= 761 127
= 3664 1
imp 6695 6625
spec 125 761 1967
spec 6696 127 6697
mp 6694 6698 1967
mp 6611 6693 6699
mp 6579 6607 6700
mp 6432 6575 6701
mp 6426 1967 6702
intro 6703
= 2440 142
imp 6705 89
all 6706
imp 6707 89
spec 6706 1 1967
= 4377 6427
+ 1 3673
= 6711 5553
= 3673 142
imp 6712 6713
+ 1 5710
= 6715 13
= 5710 5
imp 6716 6717
all 6718
spec 46 1588 1967
spec 6719 127 6720
spec 6714 142 6721
= 5196 1
+ 3664 1588
+ 6616 3673
= 6725 1
* 394 25
* 542 150
= 6728 1
= 6728 2440
refl 6727
law 6731
subst 6730 25 5 1967 6732
subst 6729 1586 6427 1967 6733
= 1 6728
* 542 128
+ 6616 2440
= 6736 6737
* 549 8
+ 4396 2484
= 6739 6740
all 6741
spec 74 394 1967
spec 6742 17 6743
spec 6738 1 6744
subst 6735 6727 6724 6745 6732
subst 6726 6727 6427 6734 6746
= 5196 6711
= 1 6616
refl 3664
law 6750
subst 6749 3664 142 1967 6751
refl 4377
law 6753
subst 6748 142 3664 6752 6754
subst 6723 6724 6427 6747 6755
mp 6710 6722 6756
mp 6423 6709 6757
intro 6758
mp 6708 1967 6759
intro 6760
gen 6761
mp 122 1967 6762
intro 6763
dne 6764
mp 6426 1967 6765
intro 6766
mp 215 6704 6767
intro 6768
dne 6769
mp 6426 1967 6770
intro 6771
gen 6772
mp 6422 1967 6773
intro 6774
dne 6775
mp 3246 1967 6776
intro 6777
gen 6778
mp 271 1967 6779
intro 6780
dne 6781
intro 6782
intro 6783
gen 6784
gen 6785
gen 6786
mp 1568 6418 6787
intro 6788
mp 1543 1967 1967
intro 6790
intro 6791
mp 1545 1967 6792
intro 6793
dne 6794
mp 298 1967 1967
intro 6796
intro 6797
mp 1542 6795 6798
intro 6799
dne 6800
mp 298 1967 6801
mp 1545 1967 5247
intro 6803
dne 6804
mp 446 1967 6805
imp 527 446
imp 398 6807
all 6808
imp 6809 89
imp 3339 6810
imp 6811 89
imp 6812 89
imp 3460 6813
mp 6812 1967 1967
intro 6815
intro 6816
mp 6814 1967 6817
intro 6818
dne 6819
mp 6809 1967 1967
intro 6821
intro 6822
mp 6811 6820 6823
intro 6824
dne 6825
spec 6808 1 6826
mp 527 6827 1967
mp 446 6828 1967
intro 6829
intro 6830
gen 6831
mp 1549 6806 6832
intro 6833
mp 1552 6802 6834
intro 6835
intro 6836
gen 6837
gen 6838
gen 6839
mp 1559 6789 6840
intro 6841
imp 1514 89
all 6843
imp 6844 89
imp 4594 89
all 6846
imp 6847 89
spec 6846 1 1967
imp 791 4594
imp 766 4622
all 6851
imp 4717 4648
all 6853
all 6854
spec 1518 127 1967
spec 6855 17 6856
spec 6852 5 6857
spec 6850 1 6858
mp 822 6859 1967
mp 1514 6849 6860
intro 6861
mp 6848 1967 6862
intro 6863
gen 6864
mp 1493 1967 6865
intro 6866
dne 6867
mp 6845 1967 6868
intro 6869
gen 6870
mp 1496 5014 6871
intro 6872
dne 6873
mp 1535 1967 6874
intro 6875
= 5 5
imp 206 6877
+ 59 17
= 6879 17
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 201 6884
imp 6885 89
imp 259 6886
imp 6887 89
imp 6878 6888
imp 6889 89
spec 1533 5 1967
intro 3157
mp 6878 1967 6892
mp 6887 6893 5083
intro 6894
mp 6890 6891 6895
intro 6896
mp 1535 1967 6897
intro 6898
mp 207 6876 6899
intro 6900
dne 6901
gen 6902
gen 6903
mp 1537 6842 6904
intro 6905
spec 5073 17 5074
= 246 183
imp 6908 89
all 6909
imp 6910 89
imp 201 259
imp 6911 6912
imp 123 259
imp 255 6914
all 6915
spec 140 51 1967
spec 6916 208 6917
spec 6913 17 6918
imp 112 250
spec 190 0 1967
spec 6920 1 6921
mp 112 6922 5008
mp 250 6919 6923
mp 821 1967 4179
intro 6925
dne 6926
mp 453 6924 6927
mp 523 6907 6928
mp 4160 6929 6435
intro 6930
dne 6931
intro 6932
mp 1502 1967 6933
mp 453 1967 6927
spec 1505 5 1967
mp 821 1967 4732
intro 6937
dne 6938
mp 819 6936 6939
intro 6940
mp 1507 6935 6941
intro 6942
intro 6943
mp 1511 6934 6944
intro 6945
intro 6946
gen 6947
gen 6948
gen 6949
gen 6950
mp 1519 6906 6951
intro 6952
spec 367 1 1967
mp 259 6954 1967
imp 807 89
all 6956
imp 6957 89
imp 4510 89
all 6959
imp 6960 89
subst 1399 5 208 1967 3157
= 7 183
imp 6963 89
all 6964
imp 6965 89
* 183 1
+ 6967 5
= 6968 142
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 89
all 6976
spec 330 1 1967
spec 329 17 6978
* 313 5
+ 6980 1
= 6981 394
imp 6982 89
imp 2340 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
+ 598 1
= 6992 542
imp 6993 89
imp 2416 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
spec 7000 1 1967
imp 616 6970
imp 7004 89
spec 6986 5 1967
mp 616 1967 1967
mp 6969 7007 1967
intro 7008
mp 7005 7006 7009
intro 7010
mp 6988 7003 7011
intro 7012
mp 7002 1967 7013
intro 7014
gen 7015
mp 6971 1967 7016
intro 7017
dne 7018
intro 7019
mp 6972 1967 1967
intro 7021
intro 7022
mp 6974 1967 7023
intro 7024
dne 7025
mp 6972 7020 7026
intro 7027
mp 6966 1967 1967
intro 7029
intro 7030
mp 6974 1967 7031
intro 7032
dne 7033
mp 6966 7028 7034
intro 7035
mp 6975 7036 1967
mp 6991 1967 7037
intro 7038
gen 7039
mp 6977 6979 7040
intro 7041
dne 7042
subst 6961 208 5 6962 7043
mp 6958 1967 7044
intro 7045
gen 7046
mp 211 6955 7047
intro 7048
dne 7049
intro 7050
gen 7051
gen 7052
mp 1500 6953 7053
intro 7054
mp 102 1967 3784
spec 92 1 1967
mp 92 1967 7057
intro 1967
intro 7059
gen 7060
mp 1484 7058 7061
intro 7062
mp 1487 7056 7063
intro 7064
gen 7065
mp 1491 7055 7066
intro 7067
spec 229 1 1967
spec 228 0 7069
mp 1479 7070 1967
mp 112 7071 5008
intro 7072
gen 7073
mp 1481 7068 7074
intro 7075
spec 3146 1 3147
mp 1120 1967 1967
intro 7078
intro 7079
mp 1210 1967 7080
intro 7081
dne 7082
mp 1120 7077 7083
subst 1205 1 51 1967 5078
mp 3144 7084 7085
intro 7086
spec 1472 1 1967
mp 1471 7088 1967
mp 1203 7087 7089
intro 7090
intro 7091
gen 7092
mp 1476 7076 7093
intro 7094
spec 1466 1 1967
spec 1465 51 7096
mp 1471 7097 1967
mp 97 7098 3480
intro 7099
gen 7100
mp 1473 7095 7101
intro 7102
imp 294 768
imp 136 7104
spec 229 5 1967
spec 7105 1 7106
imp 207 136
imp 1154 7108
spec 1347 5 1967
spec 7109 1 7110
mp 944 7111 1967
mp 207 7112 1967
mp 123 7107 7113
spec 1347 1 1967
spec 1346 5 7115
mp 298 7116 1967
mp 1340 7117 1967
mp 219 7114 7118
mp 119 1967 7119
intro 7120
subst 119 0 5 3778 1967
intro 7122
= 48 17
imp 7124 89
all 7125
imp 7126 89
spec 1338 5 1967
subst 446 1 0 1967 1967
mp 7127 7128 7129
mp 781 7123 7130
subst 1205 1 5 7131 5078
mp 119 1967 7132
intro 7133
mp 207 7121 7134
intro 7135
dne 7136
mp 119 1967 7137
intro 7138
subst 768 0 1 5079 1967
intro 7140
spec 1338 1 1967
subst 298 5 0 1967 1967
mp 1337 7142 7143
mp 206 7141 7144
mp 119 1967 7145
intro 7146
mp 1340 7139 7147
intro 7148
dne 7149
intro 7150
intro 7151
gen 7152
gen 7153
mp 1467 7103 7154
intro 7155
spec 1453 1 1967
mp 1450 1967 1967
intro 7158
intro 7159
mp 1452 7157 7160
intro 7161
dne 7162
imp 527 89
imp 453 7164
imp 1120 7165
spec 7166 1 1967
mp 1120 7167 1967
mp 409 7168 1967
imp 1154 944
imp 3339 7170
spec 1158 1 1967
spec 1157 5 7172
spec 7171 17 7173
mp 298 7174 1967
mp 3339 7175 1967
mp 446 7169 7176
intro 7177
intro 7178
intro 7179
gen 7180
mp 1445 7078 7181
intro 7182
mp 1448 7163 7183
intro 7184
mp 1417 1967 1967
intro 7186
intro 7187
mp 1456 1967 7188
intro 7189
dne 7190
mp 1417 7185 7191
intro 7192
mp 1456 1967 6798
intro 7194
dne 7195
mp 298 7193 7196
intro 7197
mp 1457 1967 1967
intro 7199
intro 7200
mp 1459 1967 7201
intro 7202
dne 7203
mp 1457 7198 7204
intro 7205
mp 1459 1967 7080
intro 7207
dne 7208
mp 1120 7206 7209
intro 7210
mp 1460 7211 1967
intro 7212
gen 7213
gen 7214
mp 1463 7156 7215
intro 7216
mp 1120 1967 7083
spec 1225 1 1967
spec 1224 5 7219
mp 298 7220 1967
mp 1120 7221 1967
mp 409 7222 1967
mp 1405 7223 1967
intro 7224
intro 7225
intro 7226
gen 7227
mp 1445 7218 7228
intro 7229
intro 7230
mp 1449 1967 7231
spec 1359 1 1967
mp 1120 7233 1967
mp 1212 7234 1967
spec 1429 1 1967
mp 1120 7236 1967
mp 409 7237 1967
mp 298 7238 1967
intro 7239
mp 409 1967 1967
intro 7241
intro 7242
mp 1350 1967 7243
intro 7244
dne 7245
mp 409 7240 7246
intro 7247
mp 1350 1967 7080
intro 7249
dne 7250
mp 1120 7248 7251
intro 7252
mp 1351 1967 1967
intro 7254
intro 7255
mp 1353 1967 7256
intro 7257
dne 7258
mp 1351 7253 7259
intro 7260
mp 1353 1967 6798
intro 7262
dne 7263
mp 298 7261 7264
intro 7265
mp 1354 7266 1967
mp 89 1967 7267
intro 7268
gen 7269
mp 1356 7235 7270
intro 7271
dne 7272
intro 7273
dne 7274
intro 7275
mp 1445 1967 1967
intro 7277
intro 7278
mp 1447 1967 7279
intro 7280
dne 7281
mp 1445 7276 7282
intro 7283
mp 1447 1967 7080
intro 7285
dne 7286
mp 1120 7284 7287
intro 7288
mp 1448 7289 1967
intro 7290
mp 1450 7232 7291
intro 7292
gen 7293
mp 1454 7217 7294
intro 7295
mp 1427 1967 3164
spec 1224 17 7219
mp 446 7298 1967
mp 1120 7299 1967
mp 453 7300 1967
all 7166
= 695 1361
imp 7303 89
all 7304
imp 7305 89
= 592 369
imp 7307 89
all 7308
imp 7309 89
imp 398 89
imp 409 7311
imp 1120 7312
all 7313
imp 3207 89
imp 7314 7315
imp 7310 7316
imp 1120 7317
imp 3204 7318
spec 1422 17 1967
spec 7319 5 7320
mp 1861 7321 1967
mp 1221 7322 1967
mp 7306 7323 1967
mp 7302 7324 1967
mp 1867 7301 7325
intro 7326
intro 7327
intro 7328
gen 7329
mp 1430 7297 7330
intro 7331
mp 1433 3149 7332
intro 7333
intro 7334
intro 7335
intro 7336
intro 7337
gen 7338
gen 7339
mp 1442 7296 7340
intro 7341
= 246 845
imp 7343 89
all 7344
imp 7345 89
imp 1120 259
imp 7346 7347
spec 6916 845 6917
spec 7348 1 7349
spec 117 51 1967
mp 7346 7350 7351
mp 1120 7352 1967
mp 259 6954 7353
imp 219 7164
imp 1120 7355
all 7356
= 592 1243
imp 7358 89
all 7359
imp 7360 89
imp 219 7311
imp 1120 7362
all 7363
imp 7364 7315
imp 7361 7365
imp 3204 7366
spec 1409 17 1967
spec 7367 1 7368
mp 1861 7369 1967
subst 7310 5 208 1967 1967
mp 1374 7370 7371
imp 786 7311
imp 1120 7373
spec 7374 1 1967
mp 1120 7375 1967
subst 1501 17 6 1967 6434
spec 190 1 1967
spec 189 5 7378
mp 219 7379 1967
subst 201 6 17 7377 7380
mp 453 7376 7381
intro 7382
intro 7383
gen 7384
mp 7357 7372 7385
mp 1867 1967 7386
intro 7387
gen 7388
mp 211 7354 7389
intro 7390
dne 7391
intro 7392
intro 7393
intro 7394
intro 7395
gen 7396
gen 7397
mp 1423 7342 7398
intro 7399
= 1249 142
imp 7401 89
all 7402
imp 7403 89
imp 7361 89
imp 7404 7405
imp 7406 89
imp 7407 123
all 7408
imp 7409 1170
imp 1120 7410
all 7411
imp 7412 89
imp 1221 7413
imp 7414 89
imp 1405 7415
imp 7415 1405
imp 7417 89
imp 7416 7418
spec 1394 5 1967
mp 7417 1967 1967
intro 7421
intro 7422
mp 7419 7420 7423
intro 7424
dne 7425
imp 294 7164
imp 1120 7427
spec 7428 1 1967
mp 1120 7429 1967
imp 2987 89
imp 7431 294
spec 1162 5 1967
spec 7432 1 7433
imp 7407 89
all 7435
spec 1289 17 1967
= 592 142
imp 7438 89
all 7439
imp 7440 89
spec 196 127 1967
* 313 313
+ 7443 1
= 7444 142
imp 7445 89
all 7446
imp 7447 89
= 592 7443
imp 7449 89
all 7450
imp 7451 89
* 591 591
= 2012 7453
imp 7454 89
all 7455
imp 7456 89
+ 7453 1
= 7458 5
imp 7459 89
all 7460
imp 7461 89
imp 7462 2538
imp 7457 7463
= 2342 17
imp 7465 89
all 7466
imp 7467 89
= 2342 5
imp 7469 89
all 7470
imp 7471 89
imp 123 7472
imp 7468 7473
all 7474
* 183 183
spec 140 313 1967
spec 7475 7476 7477
spec 7464 127 7478
mp 7452 7479 1967
= 7444 369
imp 7481 89
all 7482
imp 7483 89
= 7458 1361
imp 7485 89
all 7486
imp 7487 89
= 1362 5
imp 7489 89
all 7490
imp 7491 89
imp 7492 7462
imp 7488 7493
* 593 593
+ 7495 1
= 7496 17
imp 7497 89
all 7498
imp 7499 89
= 7496 5
imp 7501 89
all 7502
imp 7503 89
imp 123 7504
imp 7500 7505
all 7506
* 1 1
spec 140 7476 1967
spec 7507 7508 7509
spec 7494 127 7510
= 592 17
imp 7512 89
all 7513
imp 7514 89
= 592 5
imp 7516 89
all 7517
imp 7518 89
= 7458 69
imp 7520 89
all 7521
imp 7522 89
imp 7519 7523
imp 7515 7524
= 2012 127
imp 7526 89
all 7527
imp 7528 89
* 593 17
+ 7530 1
= 7531 163
imp 7532 89
all 7533
imp 7534 89
imp 123 7535
imp 7529 7536
all 7537
= 2342 127
imp 7539 89
all 7540
imp 7541 89
* 2341 17
+ 7543 1
= 7544 163
imp 7545 89
all 7546
imp 7547 89
imp 123 7548
imp 7542 7549
all 7550
all 7551
spec 172 183 1967
spec 7552 1 7553
spec 7538 183 7554
spec 7525 1 7555
imp 136 7519
imp 1294 7557
= 2012 17
imp 7559 89
all 7560
imp 7561 89
imp 123 2538
imp 7562 7563
all 7564
spec 140 183 1967
spec 7565 5 7566
spec 7558 1 7567
mp 2983 7568 1967
= 1249 394
imp 7570 89
all 7571
imp 7572 89
= 2012 1243
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7573 7578
imp 7579 89
imp 7580 136
spec 7581 1 1967
mp 7407 7582 1967
mp 123 7569 7583
mp 2987 7556 7584
mp 2987 7585 7584
mp 7484 7511 7586
mp 7404 1967 1967
intro 7588
intro 7589
mp 7406 1967 7590
intro 7591
dne 7592
mp 7404 7587 7593
mp 7448 7480 7594
mp 7441 7442 7595
mp 89 1967 7596
intro 7597
gen 7598
mp 7436 7437 7599
intro 7600
dne 7601
intro 7602
mp 1160 7434 7603
mp 219 7430 7604
mp 446 7605 1967
intro 7606
intro 7607
intro 7608
gen 7609
mp 7412 3149 7610
intro 7611
mp 7415 7426 7612
intro 7613
intro 7614
intro 7615
gen 7616
gen 7617
mp 1410 7400 7618
intro 7619
imp 1377 89
all 7621
spec 1289 5 1967
imp 2987 1212
imp 1861 7624
imp 1154 7625
spec 1225 5 1967
spec 7626 17 7627
mp 3339 7628 1967
mp 1221 7629 1967
= 695 183
imp 7631 89
all 7632
imp 7633 89
imp 201 2987
imp 7634 7635
imp 123 7519
imp 7515 7637
all 7638
spec 140 6 1967
spec 7639 208 7640
spec 7636 17 7641
= 695 6
imp 7643 89
all 7644
imp 7645 89
imp 136 7646
spec 190 5 1967
spec 7647 1 7648
imp 7407 136
spec 7650 1 1967
mp 1377 7651 1967
mp 123 7649 7652
mp 188 7642 7653
imp 7407 786
spec 1319 17 1967
mp 1861 1967 1967
intro 7657
intro 7658
mp 1866 1967 7659
intro 7660
dne 7661
mp 1861 7656 7662
spec 7655 1 7663
mp 1377 7664 1967
mp 453 7654 7665
mp 4557 7630 7666
mp 1867 7667 1967
mp 89 1967 7668
intro 7669
gen 7670
mp 7622 7623 7671
intro 7672
dne 7673
intro 7674
intro 7675
intro 7676
gen 7677
mp 1386 7218 7678
intro 7679
intro 7680
mp 1390 1967 7681
imp 7580 123
all 7683
imp 7684 7164
imp 1120 7685
spec 7686 1 1967
imp 3145 1120
imp 259 7688
spec 225 51 1967
spec 7689 1 7690
spec 1343 1 1967
spec 1342 17 7692
= 64 17
spec 444 5 1967
subst 2723 59 17 1967 3242
mp 7694 7695 7696
intro 7697
mp 446 7693 7698
spec 7348 17 7349
mp 7346 7700 7351
mp 1861 7701 1967
mp 523 6907 7702
mp 4160 7703 6435
intro 7704
mp 1760 7699 7705
mp 206 7706 5010
intro 7707
mp 4163 5009 7708
mp 259 7691 7709
imp 2987 769
spec 204 5 1967
spec 7711 17 7712
mp 4557 7713 1967
spec 53 5 1967
subst 1424 51 1 7085 7715
subst 3235 59 5 7716 3241
subst 768 59 17 1967 7717
mp 1714 7714 7718
intro 7719
refl 51
law 7721
subst 1203 51 1 1967 7722
mp 1203 7720 7723
intro 7724
mp 3145 7710 7725
mp 1120 7687 7726
= 1362 142
imp 7728 89
all 7729
imp 7730 89
* 127 127
+ 7732 1
= 7733 394
imp 7734 89
all 7735
imp 7736 89
imp 7737 7581
= 1362 542
imp 7739 89
all 7740
imp 7741 89
= 1249 542
imp 7743 89
all 7744
imp 7745 89
= 2342 1243
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7746 7751
imp 7752 89
imp 7753 123
imp 7742 7754
all 7755
spec 1381 127 1967
spec 7756 5 7757
spec 7738 1 7758
all 789
imp 7760 89
= 1362 378
imp 7762 89
all 7763
imp 7764 89
= 7733 751
imp 7766 89
all 7767
imp 7768 89
= 4696 5
imp 7770 89
all 7771
imp 7772 89
= 7733 5
imp 7774 89
all 7775
imp 7776 89
imp 7773 7777
imp 7769 7778
* 142 142
+ 7780 1
= 7781 17
imp 7782 89
all 7783
imp 7784 89
= 7781 5
imp 7786 89
all 7787
imp 7788 89
imp 123 7789
imp 7785 7790
all 7791
spec 140 369 1967
spec 7792 69 7793
spec 7779 127 7794
= 128 142
imp 7796 89
all 7797
imp 7798 89
= 7733 761
imp 7800 89
all 7801
imp 7802 89
imp 136 7803
imp 7799 7804
= 143 394
imp 7806 89
all 7807
imp 7808 89
= 162 1586
imp 7810 89
all 7811
imp 7812 89
imp 123 7813
imp 7809 7814
all 7815
= 2530 127
imp 7817 89
all 7818
imp 7819 89
= 4598 163
imp 7821 89
all 7822
imp 7823 89
imp 123 7824
imp 7820 7825
all 7826
all 7827
spec 172 5 1967
spec 7828 17 7829
spec 7816 5 7830
spec 7805 5 7831
imp 132 89
imp 665 89
imp 7834 393
spec 221 17 1967
spec 7835 5 7836
mp 7833 7837 1967
mp 405 7832 7838
mp 4036 7839 4058
mp 7765 7795 7840
= 69 127
imp 4748 7773
spec 125 69 1967
spec 7843 127 7844
mp 7842 7845 1967
mp 7761 7841 7846
mp 7731 7759 7847
mp 7407 7848 1967
intro 7849
gen 7850
mp 7409 7727 7851
mp 446 7852 7698
mp 89 1967 7853
intro 7854
all 7650
spec 7686 5 1967
mp 1221 7857 1967
= 7733 142
imp 7859 89
all 7860
imp 7861 89
= 7781 394
imp 7863 89
all 7864
imp 7865 89
imp 7580 665
imp 7866 7867
spec 7756 17 7757
spec 7868 1 7869
= 7733 378
imp 7871 89
all 7872
imp 7873 89
= 7781 751
imp 7875 89
all 7876
imp 7877 89
imp 7773 7789
imp 7878 7879
* 394 394
+ 7881 1
= 7882 17
imp 7883 89
all 7884
imp 7885 89
= 7882 5
imp 7887 89
all 7888
imp 7889 89
imp 123 7890
imp 7886 7891
all 7892
spec 140 1361 1967
spec 7893 69 7894
spec 7880 127 7895
= 143 142
imp 7897 89
all 7898
imp 7899 89
= 7781 761
imp 7901 89
all 7902
imp 7903 89
imp 665 7904
imp 7900 7905
= 4598 1586
imp 7907 89
all 7908
imp 7909 89
imp 123 7910
imp 6646 7911
all 7912
= 2545 127
imp 7914 89
all 7915
imp 7916 89
= 6588 163
imp 7918 89
all 7919
imp 7920 89
imp 123 7921
imp 7917 7922
all 7923
all 7924
spec 172 17 1967
spec 7925 17 7926
spec 7913 17 7927
spec 7906 5 7928
mp 2080 7929 2082
mp 132 7930 1967
mp 7874 7896 7931
mp 7761 7932 7846
mp 7862 7870 7933
mp 7407 7934 1967
intro 7935
gen 7936
mp 7856 7858 7937
mp 3339 7938 1967
mp 89 1967 7939
intro 7940
mp 215 7855 7941
intro 7942
dne 7943
mp 89 1967 7944
intro 7945
gen 7946
mp 297 1967 7947
intro 7948
dne 7949
intro 7950
mp 409 7951 7246
intro 7952
mp 1120 7953 7251
intro 7954
mp 1351 7955 7259
intro 7956
mp 298 7957 7264
intro 7958
mp 1354 7959 1967
mp 89 1967 7960
intro 7961
gen 7962
mp 1356 7235 7963
intro 7964
dne 7965
intro 7966
dne 7967
intro 7968
mp 1386 1967 1967
intro 7970
intro 7971
mp 1388 1967 7972
intro 7973
dne 7974
mp 1386 7969 7975
intro 7976
mp 1388 1967 7080
intro 7978
dne 7979
mp 1120 7977 7980
intro 7981
mp 1389 7982 1967
intro 7983
mp 1391 7682 7984
intro 7985
gen 7986
mp 1395 7620 7987
intro 7988
spec 1162 1 1967
spec 1161 5 7990
= 695 127
imp 7992 89
all 7993
imp 7994 89
spec 196 17 1967
+ 1243 1
= 7997 127
imp 7998 89
all 7999
imp 8000 89
= 592 7476
imp 8002 89
all 8003
imp 8004 89
+ 7476 1
= 8006 5
imp 8007 89
all 8008
imp 8009 89
imp 8010 7519
imp 8005 8011
* 208 208
spec 7565 8013 7566
spec 8012 17 8014
mp 1374 1967 1967
intro 8016
intro 8017
mp 1376 1967 8018
intro 8019
dne 8020
mp 1374 8015 8021
= 7997 1361
imp 8023 89
all 8024
imp 8025 89
= 8006 7732
imp 8027 89
all 8028
imp 8029 89
imp 7777 8010
imp 8030 8031
= 7444 17
imp 8033 89
all 8034
imp 8035 89
= 7444 5
imp 8037 89
all 8038
imp 8039 89
imp 123 8040
imp 8036 8041
all 8042
spec 140 8013 1967
spec 8043 369 8044
spec 8032 17 8045
= 8006 163
imp 8047 89
all 8048
imp 8049 89
imp 201 8050
imp 4557 8051
= 695 142
imp 8053 89
all 8054
imp 8055 89
* 313 17
+ 8057 1
= 8058 761
imp 8059 89
all 8060
imp 8061 89
imp 123 8062
imp 8056 8063
all 8064
* 591 17
+ 8066 1
= 8067 163
imp 8068 89
all 8069
imp 8070 89
imp 123 8071
imp 1294 8072
all 8073
all 8074
spec 172 208 1967
spec 8075 5 8076
spec 8065 208 8077
spec 8052 5 8078
mp 409 8079 1967
mp 409 8080 1967
mp 8026 8046 8081
mp 1366 8082 1967
mp 8001 8022 8083
mp 7995 7996 8084
intro 8085
mp 1349 7991 8086
intro 8087
intro 8088
gen 8089
gen 8090
gen 8091
mp 1382 7989 8092
intro 8093
spec 1332 1 1967
mp 1120 8095 1967
mp 1212 8096 1967
imp 453 89
imp 1120 8098
imp 8099 89
imp 8100 89
imp 446 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
spec 8104 1 1967
spec 1342 5 7692
mp 298 8108 1967
= 0 5
spec 5073 5 5074
spec 7348 5 7349
mp 7346 8112 7351
mp 1221 8113 1967
mp 255 8111 8114
mp 8110 8115 3778
intro 8116
mp 1340 8109 8117
mp 206 8118 5010
intro 8119
mp 4163 5009 8120
mp 259 7691 8121
mp 1203 1967 7723
intro 8123
mp 3145 8122 8124
mp 1120 1967 8125
spec 225 1 1967
spec 224 5 8127
mp 1340 7117 8117
mp 219 8128 8129
mp 1321 8130 1967
mp 409 8126 8131
intro 8132
mp 1351 6796 8133
intro 8134
mp 1354 8107 8135
intro 8136
intro 8137
mp 1321 1967 1967
intro 8139
intro 8140
mp 1323 1967 8141
intro 8142
dne 8143
mp 1321 8138 8144
intro 8145
mp 1204 1967 1967
intro 8147
intro 8148
mp 1323 1967 8149
intro 8150
dne 8151
mp 1204 8146 8152
intro 8153
mp 1324 1967 1967
intro 8155
intro 8156
mp 1326 1967 8157
intro 8158
dne 8159
mp 1324 8154 8160
intro 8161
mp 1326 1967 6798
intro 8163
dne 8164
mp 298 8162 8165
intro 8166
mp 1327 8167 1967
mp 8106 1967 8168
intro 8169
gen 8170
mp 1329 8097 8171
intro 8172
dne 8173
intro 8174
intro 8175
gen 8176
mp 1360 8094 8177
intro 8178
all 829
imp 8180 89
= 128 163
imp 8182 89
all 8183
imp 8184 89
= 143 161
imp 8186 89
all 8187
imp 8188 89
= 162 5
imp 8190 89
all 8191
imp 8192 89
imp 8193 665
imp 8189 8194
imp 123 2542
imp 6470 8196
all 8197
spec 140 17 1967
spec 8198 70 8199
spec 8195 5 8200
= 143 761
imp 8202 89
all 8203
imp 8204 89
imp 259 8205
spec 289 17 1967
spec 8206 1 8207
mp 259 8208 5013
mp 8185 8201 8209
imp 5454 8193
spec 125 70 1967
spec 8211 5 8212
mp 839 8213 1967
mp 8181 8210 8214
intro 8215
= 163 268
subst 8217 1 0 1967 3448
subst 5454 4530 0 4546 8218
subst 768 70 0 8219 5467
mp 781 1967 8220
intro 8221
mp 207 8216 8222
mp 132 1967 8223
intro 8224
gen 8225
mp 943 1967 8226
intro 8227
dne 8228
intro 8229
intro 8230
gen 8231
gen 8232
mp 1348 8179 8233
intro 8234
mp 206 1967 7144
intro 8236
intro 8237
intro 8238
gen 8239
gen 8240
mp 1344 8235 8241
intro 8242
spec 49 1 1967
= 1 4749
refl 48
law 8246
subst 8245 48 5 1967 8247
subst 768 48 0 8244 8248
mp 781 1967 8249
intro 8250
gen 8251
mp 1336 1967 8252
intro 8253
dne 8254
intro 8255
gen 8256
mp 1339 8243 8257
intro 8258
imp 1399 89
imp 8260 89
imp 1204 8261
imp 8262 89
imp 8263 89
imp 446 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
spec 8267 1 1967
mp 1321 8147 1967
intro 8271
mp 1324 6796 8272
intro 8273
mp 1327 8270 8274
intro 8275
mp 8269 1967 8276
intro 8277
dne 8278
intro 8279
intro 8280
gen 8281
mp 1208 7078 8282
intro 8283
mp 1211 1967 8284
intro 8285
dne 8286
intro 8287
intro 8288
gen 8289
mp 1333 8259 8290
intro 8291
imp 1377 453
imp 1861 8293
spec 1316 5 1967
spec 8294 1 8295
mp 1221 8296 1967
mp 1268 8297 1967
intro 8298
gen 8299
intro 8300
gen 8301
mp 1320 8292 8302
intro 8303
imp 302 453
spec 589 5 1967
spec 8305 1 8306
= 184 17
imp 8308 89
all 8309
imp 8310 89
spec 196 5 1967
= 1362 17
imp 8313 89
all 8314
imp 8315 89
= 184 1361
imp 8317 89
all 8318
imp 8319 89
= 695 7732
imp 8321 89
all 8322
imp 8323 89
imp 7777 2987
imp 8324 8325
spec 7639 369 7640
spec 8326 5 8327
spec 1312 5 1967
mp 1221 8329 1967
mp 8320 8328 8330
= 1362 369
imp 8332 89
all 8333
imp 8334 89
= 7733 1361
imp 8336 89
all 8337
imp 8338 89
imp 7492 7777
imp 8339 8340
spec 7792 7508 7793
spec 8341 5 8342
= 7733 69
imp 8344 89
all 8345
imp 8346 89
imp 136 8347
imp 132 8348
spec 7828 1 7829
spec 170 5 8350
spec 8349 1 8351
mp 123 8352 1967
mp 123 8353 1967
mp 8335 8343 8354
mp 1261 1967 1967
intro 8356
intro 8357
mp 1267 1967 8358
intro 8359
dne 8360
mp 1261 8355 8361
mp 8316 8331 8362
mp 8311 8312 8363
intro 8364
mp 215 8307 8365
intro 8366
intro 8367
gen 8368
gen 8369
mp 1317 8304 8370
intro 8371
* 51 5
s 8373
+ 8374 1
= 8375 369
imp 8376 89
all 8377
imp 8378 89
= 7 8374
imp 8380 89
all 8381
imp 8382 89
* 51 17
s 8384
= 184 8385
imp 8386 89
all 8387
imp 8388 89
+ 8385 1
= 8390 5
imp 8391 89
all 8392
imp 8393 89
imp 8394 201
imp 8389 8395
s 55
spec 2990 8397 2991
spec 8396 7508 8398
= 208 8397
= 6 1
imp 8401 201
spec 125 208 1967
spec 8402 8397 8403
= 1 8374
= 8374 1
+ 1 51
spec 15 1 1967
spec 14 51 8408
+ 5 51
= 1 8410
= 8410 1
+ 1 0
s 8413
s 5469
= 8415 208
add0 1
law 8417
refl 8414
law 8419
subst 8416 8413 1 8418 8420
addS 1 0
law 8422
subst 8412 8414 208 8421 8423
refl 8407
law 8425
subst 8411 8407 208 8424 8426
= 8374 208
spec 56 1 1967
refl 8397
law 8430
subst 8428 55 1 8429 8431
subst 8406 208 8407 8427 8432
subst 8406 8407 246 8409 8433
subst 8405 8397 246 8434 8431
subst 8401 8407 246 8409 8427
subst 8401 246 8397 8435 8436
mp 8400 8404 8437
mp 8383 8399 8438
= 8390 1361
imp 8440 89
all 8441
imp 8442 89
imp 7492 8394
imp 8443 8444
* 51 127
s 8446
+ 8447 1
= 8448 17
imp 8449 89
all 8450
imp 8451 89
= 8448 5
imp 8453 89
all 8454
imp 8455 89
imp 123 8456
imp 8452 8457
all 8458
spec 140 8397 1967
spec 8459 7508 8460
spec 8445 7508 8461
= 8390 69
imp 8463 89
all 8464
imp 8465 89
imp 123 8466
imp 255 8467
imp 1221 8468
= 8390 163
imp 8470 89
all 8471
imp 8472 89
imp 123 8473
imp 255 8474
imp 1861 8475
all 8476
all 8477
spec 1306 51 1967
spec 8478 1 8479
spec 8477 1 8480
spec 8469 1 8481
mp 1120 8482 1967
mp 259 8483 7353
spec 107 1 1967
mp 107 8484 8485
mp 8379 8462 8486
= 7508 7508
= 369 1
imp 8489 7492
spec 125 7508 1967
spec 8490 7508 8491
refl 7508
law 8493
mp 8488 8492 8494
mp 1253 8487 8495
mp 8379 8439 8496
intro 8497
gen 8498
mp 1313 8372 8499
intro 8500
= 1296 8066
imp 8502 89
all 8503
imp 8504 89
s 3815
+ 8506 1
* 593 127
= 8507 8508
imp 8509 89
all 8510
imp 8511 89
+ 8508 1
= 8513 5
imp 8514 89
all 8515
imp 8516 89
= 8507 5
imp 8518 89
all 8519
imp 8520 89
imp 8517 8521
imp 8512 8522
* 542 142
s 8524
+ 8525 1
= 8526 17
imp 8527 89
all 8528
imp 8529 89
= 8526 5
imp 8531 89
all 8532
imp 8533 89
imp 123 8534
imp 8530 8535
all 8536
s 163
spec 140 8538 1967
spec 8537 6980 8539
spec 8523 70 8540
+ 161 51
+ 8542 1
= 8543 8066
imp 8544 89
all 8545
imp 8546 89
= 1296 8542
imp 8548 89
all 8549
imp 8550 89
+ 3815 51
= 8507 8552
imp 8553 89
all 8554
imp 8555 89
+ 8552 1
= 8557 5
imp 8558 89
all 8559
imp 8560 89
imp 8561 8521
imp 8556 8562
+ 163 51
spec 8537 8564 8539
spec 8563 6980 8565
= 8538 8564
= 1295 1
imp 8568 8521
spec 125 8538 1967
spec 8569 8564 8570
+ 51 2846
= 1 8542
= 8542 1
+ 2846 51
+ 945 1
+ 1 945
= 8576 8577
spec 15 2846 1967
spec 8578 51 8579
= 8542 8407
refl 8564
law 8582
subst 8581 163 2846 3861 8583
subst 8574 8575 8572 8580 8584
subst 8573 8564 8572 8585 8583
+ 945 51
= 1 8587
= 8587 1
+ 2846 0
s 8590
+ 945 0
s 8592
= 8593 208
add0 2846
law 8595
refl 8591
law 8597
subst 8594 8590 2846 8596 8598
addS 2846 0
law 8600
subst 8589 8591 2847 8599 8601
refl 8575
law 8603
subst 8588 8575 2847 8602 8604
= 1295 208
refl 8538
law 8607
subst 8606 163 2846 3861 8608
subst 8568 2847 8575 8605 8609
subst 8568 8575 8572 8580 8610
subst 8568 8572 8564 8586 8611
mp 8567 8571 8612
mp 8551 8566 8613
+ 161 17
+ 8615 1
= 8616 8066
imp 8617 89
all 8618
imp 8619 89
= 8543 8615
imp 8621 89
all 8622
imp 8623 89
+ 3815 127
= 8557 8625
imp 8626 89
all 8627
imp 8628 89
+ 8625 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
imp 8634 8561
imp 8629 8635
+ 8524 51
+ 8637 1
= 8638 17
imp 8639 89
all 8640
imp 8641 89
= 8638 5
imp 8643 89
all 8644
imp 8645 89
imp 123 8646
imp 8642 8647
all 8648
+ 163 5
spec 140 8564 1967
spec 8649 8650 8651
spec 8636 6980 8652
= 162 161
imp 8654 89
all 8655
imp 8656 89
+ 3815 1
= 8658 3815
imp 8659 89
all 8660
imp 8661 89
+ 3815 5
= 8557 8663
imp 8664 89
all 8665
imp 8666 89
imp 259 8667
imp 8662 8668
+ 8524 1
= 8670 8524
imp 8671 89
all 8672
imp 8673 89
+ 8524 17
+ 8675 1
+ 8524 5
= 8676 8677
imp 8678 89
all 8679
imp 8680 89
imp 123 8681
imp 8674 8682
all 8683
* 549 394
+ 8685 1
= 8686 127
imp 8687 89
all 8688
imp 8689 89
+ 8685 17
+ 8691 1
= 8692 150
imp 8693 89
all 8694
imp 8695 89
imp 123 8696
imp 8690 8697
all 8698
all 8699
spec 159 163 1967
spec 8700 163 8701
spec 8684 51 8702
spec 8669 5 8703
spec 107 163 1967
mp 8657 8704 8705
mp 255 8706 1967
mp 8624 8653 8707
= 8650 6980
= 8615 1
imp 8710 8634
spec 125 8650 1967
spec 8711 6980 8712
+ 5 2846
= 1 8066
= 8066 1
+ 51 127
* 8717 5
+ 51 142
* 8719 17
= 8720 1
+ 8373 163
+ 8384 161
= 8723 1
+ 5 163
+ 17 161
= 8726 25
refl 8725
law 8728
subst 8727 163 2846 3861 8729
+ 1 161
= 8723 8731
spec 56 5 1967
refl 8722
law 8734
subst 8732 8373 5 8733 8735
subst 8724 8725 8714 8730 8736
* 8719 1
+ 55 1620
= 8738 8739
+ 51 5
* 8741 1
+ 55 59
= 8742 8743
all 8744
spec 80 51 1967
spec 8745 127 8746
spec 8740 5 8747
subst 8721 8722 8714 8737 8748
= 8066 3236
= 591 1
+ 127 51
spec 5554 51 5555
+ 142 51
= 1 8754
= 8754 1
s 4541
+ 142 0
s 8758
= 8759 208
refl 8757
law 8761
subst 8760 4541 127 4543 8762
addS 127 0
law 8764
subst 8756 8757 313 8763 8765
refl 8752
law 8767
subst 8755 8752 313 8766 8768
subst 8751 8752 8717 8753 8769
refl 6980
law 8771
subst 8750 313 8717 8770 8772
subst 8716 8718 8714 8749 8773
subst 8715 6980 8714 8774 8772
+ 2846 5
spec 8578 5 8579
= 8615 42
refl 8650
law 8779
subst 8778 163 2846 3861 8780
subst 8710 8776 8714 8777 8781
subst 8710 8714 6980 8775 8782
mp 8709 8713 8783
mp 8620 8708 8784
mp 8547 8614 8785
mp 8505 8541 8786
= 2012 142
imp 8788 89
all 8789
imp 8790 89
= 8513 761
imp 8792 89
all 8793
imp 8794 89
imp 136 8795
imp 8791 8796
= 2342 394
imp 8798 89
all 8799
imp 8800 89
= 7544 1586
imp 8802 89
all 8803
imp 8804 89
imp 123 8805
imp 8801 8806
all 8807
= 2418 127
imp 8809 89
all 8810
imp 8811 89
* 2417 17
+ 8813 1
= 8814 163
imp 8815 89
all 8816
imp 8817 89
imp 123 8818
imp 8812 8819
all 8820
all 8821
spec 172 313 1967
spec 8822 17 8823
spec 8808 5 8824
spec 8797 1 8825
mp 1294 8826 1967
mp 123 8827 1967
mp 8071 8787 8828
intro 8829
intro 8830
intro 8831
gen 8832
gen 8833
gen 8834
gen 8835
mp 1307 8501 8836
intro 8837
= 1249 183
imp 8839 89
all 8840
imp 8841 89
+ 2088 1
= 8843 1243
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8842 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 1289 8853
all 8854
= 1249 0
imp 8856 89
all 8857
imp 8858 89
= 246 1243
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8859 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
ind 1289
spec 8867 0 1967
mp 1240 8871 1967
intro 8872
mp 8869 8870 8873
= 1249 591
imp 8875 89
all 8876
imp 8877 89
+ 2669 1
= 8879 1243
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 1377 8889
spec 1285 5 1967
spec 8890 1 8891
mp 1268 8892 1967
mp 1283 1967 8893
intro 8894
gen 8895
mp 1288 1967 8896
intro 8897
dne 8898
intro 8899
gen 8900
mp 8855 8874 8901
mp 1290 8838 8902
intro 8903
= 7997 183
imp 8905 89
all 8906
imp 8907 89
s 6
* 8909 8909
= 8843 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8908 8915
imp 8916 89
spec 1281 208 1967
* 2088 2088
= 7 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8010 8924
imp 8925 89
= 8 7476
imp 8927 89
all 8928
imp 8929 89
= 1243 1
imp 8930 8931
imp 8010 8932
spec 229 8013 1967
spec 8933 6 8934
= 1273 5
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
= 8 313
imp 8941 89
all 8942
imp 8943 89
imp 8940 8944
spec 1162 6 1967
spec 8945 8013 8946
mp 8848 8947 1967
mp 8908 8935 8948
mp 1265 1967 1967
intro 8950
intro 8951
mp 1267 1967 8952
intro 8953
dne 8954
mp 1265 8949 8955
spec 1256 208 1967
subst 8926 8013 6 8956 8957
mp 8917 8918 8958
intro 8959
mp 1283 1967 8960
intro 8961
spec 1281 1 1967
= 25 183
imp 8964 89
all 8965
imp 8966 89
imp 136 7492
imp 1366 8968
= 7733 17
imp 8970 89
all 8971
imp 8972 89
imp 123 7777
imp 8973 8974
all 8975
spec 140 7508 1967
spec 8976 5 8977
spec 8969 6 8978
mp 1261 8979 8361
spec 117 5 1967
mp 8967 8980 8981
mp 8842 1967 8982
mp 8847 8983 1967
intro 8984
mp 8850 8963 8985
intro 8986
mp 1283 1967 8987
intro 8988
mp 8848 8962 8989
intro 8990
dne 8991
intro 8992
gen 8993
gen 8994
mp 1286 8904 8995
intro 8996
spec 107 7508 1967
mp 1253 1967 8998
spec 1247 1 1967
mp 1247 8999 9000
intro 9001
gen 9002
mp 1257 8997 9003
intro 9004
s 7508
+ 1 1
+ 9006 9007
= 9008 8013
spec 1245 9007 1967
+ 5 5
+ 1241 9011
= 9012 1
+ 1 7508
+ 1 9014
+ 51 9015
= 1 1243
* 246 246
* 8741 8741
= 9019 1
+ 246 9014
+ 8741 1
+ 51 8
= 9022 9023
all 9024
spec 23 51 1967
spec 9025 1 9026
spec 9024 9014 9027
* 51 246
* 1 246
+ 9029 9030
* 51 8741
* 5 8741
+ 9032 9033
= 9034 1
+ 246 9030
+ 8741 9033
= 9037 9022
= 9033 1
+ 52 7508
* 5 51
+ 9041 369
+ 1 369
= 9042 9043
spec 53 1 1967
refl 9040
law 9046
subst 9044 52 1 9045 9047
* 5 246
+ 9041 59
= 9049 9050
spec 74 1 1967
spec 73 51 9052
spec 9051 1 9053
subst 9039 9040 9014 9048 9054
refl 9036
law 9056
subst 9038 9030 9014 9055 9057
+ 1 9033
= 9034 9059
= 9032 1
+ 1233 55
+ 1233 8373
= 9063 1
+ 51 55
+ 51 8373
= 9066 246
refl 9065
law 9068
subst 9067 55 1 8429 9069
+ 1 8373
= 9063 9071
spec 56 51 1967
refl 9062
law 9074
subst 9072 1233 51 9073 9075
subst 9064 9065 246 9070 9076
= 9029 9062
* 51 8
+ 8373 55
= 9079 9080
all 9081
spec 74 51 1967
spec 9082 51 9083
spec 9078 1 9084
subst 9061 9062 246 9077 9085
refl 9031
law 9087
subst 9060 9029 246 9086 9088
subst 9035 9036 9021 9058 9089
spec 8745 1 8746
spec 8744 246 9091
subst 9020 9031 9021 9090 9092
subst 9020 9021 9016 9028 9093
* 246 208
* 8741 6
= 9096 8742
refl 9095
law 9098
subst 9097 208 246 8436 9099
* 1 6
= 1243 9101
refl 8013
law 9103
subst 9102 208 246 8436 9104
subst 8931 9095 9018 9100 9105
subst 8931 9018 9016 9094 9106
subst 9017 8013 9016 9107 9104
+ 51 7508
+ 9109 9007
+ 51 369
+ 9111 9011
= 9112 1
+ 7508 9007
+ 51 9114
+ 369 9011
+ 51 9116
= 9117 246
= 9116 1
+ 7508 1
+ 1 9120
+ 369 5
+ 5 9122
= 9123 8
= 1249 9043
spec 15 7508 1967
spec 9125 1 9126
refl 9121
law 9128
subst 9124 9120 9014 9127 9129
+ 369 8
+ 5 1249
= 9131 9132
+ 1361 8
+ 5 1362
= 9134 9135
all 9136
spec 34 7508 1967
spec 9137 1 9138
spec 9133 1 9139
subst 9119 9121 9015 9130 9140
refl 9115
law 9142
subst 9118 9114 9015 9141 9143
+ 9111 1
+ 51 1249
= 9145 9146
spec 9025 7508 9026
spec 9147 9007 9148
subst 9113 9115 9016 9144 9149
+ 1 9011
= 9012 9151
= 1241 1
+ 7508 51
spec 9125 51 9126
+ 369 51
= 1 9156
= 9156 1
+ 7508 0
s 9159
+ 369 0
s 9161
= 9162 208
add0 7508
law 9164
refl 9160
law 9166
subst 9163 9159 7508 9165 9167
addS 7508 0
law 9169
subst 9158 9160 9006 9168 9170
refl 9154
law 9172
subst 9157 9154 9006 9171 9173
subst 9153 9154 9109 9155 9174
refl 9008
law 9176
subst 9152 9006 9109 9175 9177
subst 9013 9110 9016 9150 9178
subst 9013 9016 8013 9108 9179
mp 9009 9010 9180
intro 9181
gen 9182
mp 1248 9005 9183
intro 9184
+ 1227 0
= 9186 0
spec 1230 0 1967
= 9186 1
+ 0 0
add0 0
law 9191
= 9186 8413
mul0 0
law 9194
refl 9186
law 9196
subst 9193 1227 0 9195 9197
subst 9189 9190 0 9192 9198
mp 9187 9188 9199
intro 9200
mp 1232 1967 9201
+ 51 0
= 9203 1233
spec 1235 0 1967
= 9203 1
= 1 1233
refl 1233
law 9208
subst 9207 1233 51 9073 9209
add0 51
law 9211
subst 9206 51 1233 9210 9212
mp 9204 9205 9213
intro 9214
mp 1237 9202 9215
intro 9216
mp 1240 9185 9217
intro 9218
= 17 51
imp 9220 89
imp 769 1212
imp 9221 9222
imp 1154 9223
spec 1216 5 1967
spec 9224 1 9225
mp 944 9226 1967
mp 1221 3148 1967
mp 3143 9228 3158
intro 9229
mp 1202 9227 9230
spec 7711 1 7712
mp 201 9232 1967
mp 202 9231 9233
intro 9234
intro 9235
intro 9236
gen 9237
gen 9238
mp 1226 9219 9239
intro 9240
mp 1202 3142 1967
mp 119 1967 9242
intro 9243
intro 9244
intro 9245
intro 9246
gen 9247
gen 9248
mp 1217 9241 9249
intro 9250
imp 1169 89
= 1 1175
imp 9253 89
= 1111 127
imp 9255 89
all 9256
imp 9257 89
imp 944 1115
imp 1185 9259
all 9260
spec 1158 845 1967
spec 9261 1 9262
spec 9260 17 9263
* 845 6
= 9265 1
spec 1113 6 1967
* 845 183
= 9268 1
s 1175
+ 1187 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
= 8 1187
imp 9276 89
all 9277
imp 9278 89
spec 228 9270 7069
spec 281 9270 4144
mp 1192 9281 1967
mp 9279 9280 9282
= 1175 1
imp 9284 89
+ 1165 1
= 9286 5
imp 9287 89
all 9288
imp 9289 89
* 845 127
+ 9291 51
+ 9292 1
= 9293 5
imp 9294 89
all 9295
imp 9296 89
= 1165 1
imp 9298 89
s 9292
+ 9300 1
= 9301 5
imp 9302 89
all 9303
imp 9304 89
imp 9299 9305
imp 9297 9306
spec 225 1175 1967
spec 9307 1 9308
spec 1161 1175 7990
mp 9252 9310 1967
mp 9290 9309 9311
= 1 1165
refl 1175
law 9314
subst 9313 1175 1 1967 9315
mp 9253 1967 9316
intro 9317
mp 9285 9312 9318
mp 9275 9283 9319
subst 1205 1 9270 9320 5078
+ 51 9011
+ 51 9322
= 1 1187
= 1187 1
+ 9322 51
+ 17 17
+ 51 9327
+ 9328 51
= 9329 1
+ 9011 51
+ 51 9331
+ 9327 51
+ 51 9333
= 9334 246
= 9333 1
+ 5 8741
+ 17 246
+ 51 25
= 9338 9339
+ 127 8
+ 5 128
= 9341 9342
all 9343
spec 34 5 1967
spec 9344 51 9345
spec 9340 5 9346
+ 5 8410
+ 17 51
+ 17 9349
= 9350 25
spec 4669 51 4670
refl 9348
law 9353
subst 9351 8410 8741 9352 9354
+ 9327 1
+ 17 25
= 9356 9357
= 174 9341
all 9359
spec 23 5 1967
spec 9360 5 9361
spec 9358 51 9362
subst 9336 9348 9337 9355 9363
subst 9336 9337 9322 9347 9364
refl 9332
law 9366
subst 9335 9331 9322 9365 9367
+ 9328 1
+ 51 9356
= 9369 9370
spec 9025 9011 9026
spec 9371 51 9372
subst 9330 9332 9323 9368 9373
s 9322
= 1 9329
+ 9322 0
s 9377
+ 9328 0
s 9379
= 9380 208
add0 9322
law 9382
refl 9378
law 9384
subst 9381 9377 9322 9383 9385
addS 9322 0
law 9387
subst 9330 9378 9375 9386 9388
refl 9326
law 9390
subst 9376 9326 9375 9389 9391
= 1187 208
= 1165 8407
= 1164 1
+ 51 51
* 9396 5
* 9396 17
= 9398 1
+ 8373 8373
+ 8384 8384
= 9401 1
+ 5 8373
+ 17 8384
= 9404 25
refl 9403
law 9406
subst 9405 8373 5 8733 9407
+ 1 8384
= 9401 9409
refl 9400
law 9411
subst 9410 8373 5 8733 9412
subst 9402 9403 9011 9408 9413
* 9396 1
+ 55 55
= 9415 9416
spec 8745 51 8746
spec 9417 5 9418
subst 9399 9400 9011 9414 9419
= 1164 3236
= 1 9396
= 9396 1
s 9203
= 9424 208
refl 9424
law 9426
subst 9425 9203 51 9212 9427
addS 51 0
law 9429
subst 9423 9424 845 9428 9430
refl 9396
law 9432
subst 9422 9396 845 9431 9433
refl 1174
law 9435
subst 9421 845 9396 9434 9436
subst 9395 9397 9011 9420 9437
subst 9394 1174 9011 9438 9315
subst 9298 9331 9322 9365 9439
refl 9270
law 9441
subst 9393 1175 9322 9440 9442
subst 9325 9375 9326 9392 9443
subst 9325 9326 9323 9374 9444
subst 9324 9270 9323 9445 9442
* 9396 8741
+ 51 17
* 9396 9448
= 9449 1
+ 8741 8741
+ 9448 9448
= 9452 1
+ 51 9337
+ 17 9448
+ 51 9455
= 9456 246
refl 9454
law 9458
subst 9457 9337 9322 9347 9459
+ 9448 1
= 9461 9339
spec 9025 5 9026
spec 9462 8741 9463
subst 9453 9454 9323 9460 9464
+ 9032 9032
* 51 9448
+ 9467 9467
= 9468 1
+ 8741 9032
+ 9448 9467
= 9471 9461
= 9467 1
+ 1233 8384
= 9474 1
+ 51 8384
= 9476 246
refl 9066
law 9478
subst 9477 8373 5 8733 9479
= 9474 9409
refl 9063
law 9482
subst 9481 1233 51 9073 9483
subst 9475 9066 8741 9480 9484
spec 9078 5 9084
subst 9473 9063 8741 9485 9486
refl 9470
law 9488
subst 9472 9032 8741 9487 9489
+ 1 9467
= 9468 9491
refl 9466
law 9493
subst 9492 9032 8741 9487 9494
subst 9469 9470 9451 9490 9495
spec 9417 8741 9418
subst 9450 9466 9451 9496 9497
subst 9450 9451 9323 9465 9498
* 9396 6
* 9396 183
= 9501 9415
= 183 1
= 1 9349
= 9349 1
+ 17 0
s 9506
= 9507 208
refl 8415
law 9509
subst 9508 5469 5 5471 9510
addS 5 0
law 9512
subst 9505 8415 6 9511 9513
refl 8410
law 9515
subst 9504 8410 6 9514 9516
subst 9503 8410 8741 9352 9517
refl 9500
law 9519
subst 9502 6 8741 9518 9520
* 1 183
= 9268 9522
refl 9265
law 9524
subst 9523 845 9396 9434 9525
subst 9269 9500 9447 9521 9526
subst 9269 9447 9323 9499 9527
subst 9269 9323 9270 9446 9528
subst 9269 9270 1 9321 9529
mp 9266 9267 9530
intro 9531
mp 1115 9264 9532
mp 446 9533 1967
mp 9258 1967 9534
intro 9535
mp 1170 1967 9536
intro 9537
subst 1205 1 1175 1967 5078
subst 7164 1175 1 9539 1967
mp 1170 1967 9540
intro 9541
mp 9254 9538 9542
intro 9543
dne 9544
mp 1170 1967 9545
intro 9546
= 7 9292
imp 9548 89
all 9549
imp 9550 89
imp 9551 7164
imp 1120 9552
spec 9553 1 1967
mp 1120 9554 1967
mp 1169 9555 1967
mp 1170 1967 9556
intro 9557
mp 9252 9547 9558
intro 9559
dne 9560
intro 9561
intro 9562
gen 9563
intro 9564
intro 9565
intro 9566
gen 9567
gen 9568
mp 1200 9251 9569
intro 9570
imp 219 89
spec 589 1 1967
spec 588 5 9573
mp 9572 9574 1967
mp 201 1967 9575
intro 9576
dne 9577
intro 9578
gen 9579
gen 9580
mp 1163 9571 9581
intro 9582
= 3966 17
spec 6424 59 1967
* 394 69
= 9586 1
* 3664 5
= 9588 1
= 9588 64
refl 3712
law 9591
subst 9590 761 127 1967 9592
subst 9589 268 17 1967 9593
= 1 9588
* 394 70
= 3665 9596
* 3673 1
* 542 59
= 9598 9599
all 9600
spec 86 142 1967
spec 9601 5 9602
spec 9597 1 9603
subst 9595 3712 3966 9604 9592
subst 9587 3712 17 9594 9605
mp 9584 9585 9606
intro 9607
mp 6426 1967 9608
intro 9609
gen 9610
mp 271 1967 9611
intro 9612
dne 9613
mp 3246 1967 9614
intro 9615
gen 9616
mp 271 1967 9617
intro 9618
dne 9619
intro 9620
intro 9621
gen 9622
gen 9623
gen 9624
mp 1159 9583 9625
intro 9626
spec 107 845 1967
mp 1135 1967 9628
mp 1115 1967 1967
spec 196 1 1967
= 184 845
imp 9632 89
all 9633
imp 9634 89
imp 1120 201
imp 9635 9636
spec 2990 845 2991
spec 9637 1 9638
mp 1139 9639 1967
mp 1120 9640 1967
mp 195 9631 9641
intro 9642
dne 9643
intro 9644
intro 9645
gen 9646
mp 1142 9630 9647
intro 9648
mp 1145 9629 9649
intro 9650
intro 9651
gen 9652
mp 1150 9627 9653
intro 9654
= 8 845
imp 9656 89
all 9657
imp 9658 89
spec 228 845 7069
spec 281 845 4144
mp 1125 9661 1967
mp 9659 9660 9662
mp 1120 9663 1967
subst 1205 1 845 9664 5078
subst 1170 845 1 9665 1967
intro 9666
intro 9667
gen 9668
intro 9669
gen 9670
mp 1131 9655 9671
intro 9672
imp 729 446
imp 1097 9674
all 9675
all 9676
imp 729 9677
all 9678
imp 294 9679
all 9680
imp 558 446
imp 541 9682
all 9683
all 9684
imp 1068 9685
spec 9680 5 1967
mp 4036 9687 4058
spec 9686 1 9688
mp 1041 9689 1967
intro 9690
* 2088 549
s 9692
= 7 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 5
= 720 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
= 184 591
imp 9707 89
all 9708
imp 9709 89
imp 9710 9674
all 9711
all 9712
imp 9706 9713
all 9714
imp 453 9715
imp 9680 9716
all 9717
= 2 17
imp 9719 89
all 9720
imp 9721 89
= 7 848
imp 9723 89
all 9724
imp 9725 89
+ 853 5
= 549 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
= 184 0
imp 9735 89
all 9736
imp 9737 89
imp 9738 9682
all 9739
all 9740
imp 9734 9741
all 9742
imp 9722 9743
ind 9680
= 695 0
imp 9746 89
all 9747
imp 9748 89
imp 112 2987
imp 9749 9750
spec 7639 0 7640
spec 9751 5 9752
mp 9738 9753 1967
spec 112 5 1967
mp 9722 9754 9755
mp 8311 8312 9756
intro 9757
dne 9758
intro 9759
intro 9760
gen 9761
gen 9762
intro 9763
gen 9764
intro 9765
mp 9744 9745 9766
* 593 903
s 9768
= 7 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 5
= 949 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
imp 9782 89
all 9783
* 183 949
s 9785
= 7 9786
imp 9787 89
all 9788
imp 9789 89
* 1 9786
+ 9791 5
= 956 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9790 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
= 2733 348
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 337 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
all 9812
spec 365 896 1967
spec 9813 720 9814
spec 9802 127 9815
* 2341 896
s 9817
= 7 9818
imp 9819 89
all 9820
imp 9821 89
* 1 9818
+ 9823 5
= 903 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9822 9829
imp 9830 89
imp 9831 89
all 9832
spec 2322 142 2335
= 127 394
imp 9835 89
* 2726 949
s 9837
= 2012 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 394
= 956 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
= 1071 9838
imp 9852 89
all 9853
imp 9854 89
+ 9843 1069
= 956 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
s 2417
* 9864 956
s 9865
= 2698 9866
imp 9867 89
all 9868
imp 9869 89
* 1 9866
+ 9871 929
= 2733 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9870 9877
imp 9878 89
= 7 9866
imp 9880 89
all 9881
imp 9882 89
+ 9871 5
= 2733 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9890 89
imp 9891 2723
imp 9879 9892
s 2493
* 9894 2733
s 9895
= 184 9896
imp 9897 89
all 9898
imp 9899 89
* 1 9896
+ 9901 17
= 2764 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9900 9907
imp 9908 89
= 7 9896
imp 9910 89
all 9911
imp 9912 89
+ 9901 5
= 2764 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9913 9919
imp 9920 89
imp 9921 119
imp 9909 9922
all 9923
* 313 2764
s 9925
= 184 9926
imp 9927 89
all 9928
imp 9929 89
* 1 9926
+ 9931 17
= 2790 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9930 9937
imp 9938 89
= 7 9926
imp 9940 89
all 9941
imp 9942 89
+ 9931 5
= 2790 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
imp 9951 119
imp 9939 9952
all 9953
all 9954
v n16
= 9956 492
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 490 9961
imp 9962 89
= 9956 647
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 646 9968
imp 9969 89
imp 9970 119
imp 9963 9971
all 9972
all 9973
all 9974
spec 660 949 1967
spec 9975 903 9976
spec 9955 593 9977
spec 9924 64 9978
spec 9893 142 9979
* 2341 949
s 9981
= 184 9982
imp 9983 89
all 9984
imp 9985 89
* 1 9982
+ 9987 17
= 956 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9986 9993
imp 9994 89
= 2342 720
imp 9996 89
all 9997
imp 9998 89
= 2418 896
imp 10000 89
all 10001
imp 10002 89
* 2417 956
s 10004
= 695 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 127
= 2733 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
* 2417 903
s 10019
= 7 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 5
= 949 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
= 2848 9866
imp 10034 89
all 10035
imp 10036 89
+ 9871 2846
= 2733 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
imp 10033 10045
imp 10018 10046
imp 10003 10047
= 2494 903
imp 10049 89
all 10050
imp 10051 89
* 2493 2733
s 10053
= 184 10054
imp 10055 89
all 10056
imp 10057 89
* 1 10054
+ 10059 17
= 2764 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10058 10065
imp 10066 89
* 2493 949
s 10068
= 7 10069
imp 10070 89
all 10071
imp 10072 89
* 1 10069
+ 10074 5
= 956 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10073 10080
imp 10081 89
= 1071 9896
imp 10083 89
all 10084
imp 10085 89
+ 9901 1069
= 2764 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 10082 10094
imp 10067 10095
imp 10052 10096
all 10097
= 695 949
imp 10099 89
all 10100
imp 10101 89
* 313 956
s 10103
= 7 10104
imp 10105 89
all 10106
imp 10107 89
* 1 10104
+ 10109 5
= 2733 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10108 10115
imp 10116 89
* 1072 2764
s 10118
= 1071 10119
imp 10120 89
all 10121
imp 10122 89
* 1 10119
+ 10124 1069
= 2790 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
imp 10117 10132
imp 9939 10133
imp 10102 10134
all 10135
all 10136
spec 10137 394 1967
spec 10098 5 10138
spec 10048 1 10139
mp 9999 10140 1967
mp 9995 10141 1967
mp 9831 10142 1967
mp 9863 9980 10143
mp 9851 10144 1967
* 591 896
s 10146
= 695 10147
imp 10148 89
all 10149
imp 10150 89
* 1 10147
+ 10152 127
= 903 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10151 10158
imp 10159 89
= 592 542
imp 10161 89
all 10162
imp 10163 89
= 2012 549
imp 10165 89
all 10166
imp 10167 89
imp 9782 446
imp 10168 10169
= 184 720
imp 10171 89
all 10172
imp 10173 89
imp 9799 527
imp 10174 10175
all 10176
= 7 10005
imp 10178 89
all 10179
imp 10180 89
+ 10010 5
= 2733 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
* 183 956
s 10190
= 7 10191
imp 10192 89
all 10193
imp 10194 89
* 1 10191
+ 10196 5
= 2733 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10195 10202
imp 10203 89
imp 10204 446
imp 3071 10205
all 10206
all 10207
imp 10189 10208
= 2545 720
imp 10210 89
all 10211
imp 10212 89
= 2545 2341
imp 10214 89
all 10215
imp 10216 89
= 6172 2417
imp 10218 89
all 10219
imp 10220 89
= 2418 5
imp 10222 89
all 10223
imp 10224 89
= 6172 5
imp 10226 89
all 10227
imp 10228 89
imp 10225 10229
imp 10221 10230
= 6227 17
imp 10232 89
all 10233
imp 10234 89
= 6227 5
imp 10236 89
all 10237
imp 10238 89
imp 123 10239
imp 10235 10240
all 10241
spec 140 394 1967
spec 10242 593 10243
spec 10231 549 10244
spec 117 394 1967
mp 10217 10245 10246
mp 9999 10247 1967
mp 10213 1967 10248
spec 10209 5 10249
mp 9995 10250 1967
spec 10177 127 10251
spec 10170 17 10252
= 143 542
imp 10254 89
all 10255
imp 10256 89
imp 6560 89
imp 10258 2538
imp 2542 10259
spec 225 127 1967
spec 10260 394 10261
= 592 2341
imp 10263 89
all 10264
imp 10265 89
= 2012 6
imp 10267 89
all 10268
imp 10269 89
imp 10270 2542
spec 282 127 1967
spec 10271 394 10272
mp 10266 10273 1967
mp 10257 10262 10274
mp 9836 10275 1967
mp 10164 10253 10276
mp 10160 10277 1967
mp 272 3276 10278
subst 2011 59 64 3239 10279
subst 2011 64 142 10145 10280
mp 1769 1967 10281
intro 10282
= 695 9818
imp 10284 89
all 10285
imp 10286 89
+ 9823 127
= 903 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
= 592 10020
imp 10296 89
all 10297
imp 10298 89
+ 10025 142
= 949 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 10033 4797
imp 10307 10308
= 184 10069
imp 10310 89
all 10311
imp 10312 89
+ 10074 17
= 956 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
imp 10082 119
imp 10321 10322
all 10323
= 184 10104
imp 10325 89
all 10326
imp 10327 89
+ 10109 17
= 2733 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10117 119
imp 10336 10337
all 10338
all 10339
= 2764 492
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 490 10345
imp 10346 89
= 2764 647
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 646 10352
imp 10353 89
imp 10354 119
imp 10347 10355
all 10356
all 10357
all 10358
spec 660 896 1967
spec 10359 720 10360
spec 10340 394 10361
spec 10324 17 10362
spec 10309 1 10363
= 592 2496
imp 10365 89
all 10366
imp 10367 89
+ 2501 142
= 949 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
subst 10376 127 394 1967 1967
mp 10295 10364 10377
mp 9831 10378 1967
subst 1501 17 1 10379 6434
= 64 64
= 59 1069
imp 10382 89
spec 10383 5 1967
mp 10381 10384 2962
intro 10385
subst 944 64 142 10145 10386
subst 1777 1 17 10380 10387
mp 1769 1967 10388
intro 10389
mp 9836 10283 10390
intro 10391
dne 10392
mp 1769 1967 10393
intro 10394
gen 10395
mp 9833 9834 10396
intro 10397
dne 10398
mp 3460 1967 10399
intro 10400
gen 10401
mp 9784 9816 10402
intro 10403
dne 10404
intro 10405
intro 10406
gen 10407
gen 10408
intro 10409
gen 10410
intro 10411
intro 10412
gen 10413
mp 9718 9767 10414
mp 9681 9691 10415
intro 10416
intro 10417
intro 10418
gen 10419
gen 10420
gen 10421
gen 10422
gen 10423
gen 10424
mp 1110 9673 10425
intro 10426
imp 927 119
imp 912 10428
all 10429
all 10430
imp 393 10431
all 10432
= 695 2040
imp 10434 89
all 10435
imp 10436 89
+ 2045 127
= 720 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 10437 10443
imp 10444 89
* 591 394
s 10446
= 7 10447
imp 10448 89
all 10449
imp 10450 89
* 1 10447
+ 10452 5
= 542 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10451 10458
imp 10459 89
imp 10460 768
imp 10445 10461
* 593 720
s 10463
= 184 10464
imp 10465 89
all 10466
imp 10467 89
* 1 10464
+ 10469 17
= 896 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10468 10475
imp 10476 89
* 593 542
s 10478
= 7 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 5
= 549 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
imp 10492 119
imp 10477 10493
all 10494
spec 10432 17 1967
mp 2080 10496 2082
spec 10495 5 10497
spec 10462 1 10498
mp 891 10499 1967
mp 654 10500 1967
intro 10501
= 184 1888
imp 10503 89
all 10504
imp 10505 89
+ 1893 17
= 903 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10506 10512
imp 10513 89
* 1072 549
s 10515
= 7 10516
imp 10517 89
all 10518
imp 10519 89
* 1 10516
+ 10521 5
= 720 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10520 10527
imp 10528 89
imp 10529 119
imp 10514 10530
all 10531
all 10532
imp 786 10533
imp 10432 10534
all 10535
imp 9734 119
imp 2180 10537
all 10538
all 10539
imp 2118 10540
ind 10432
= 184 2120
imp 10543 89
all 10544
imp 10545 89
+ 2125 17
= 720 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 2133 119
imp 10554 10555
all 2194
imp 2302 119
imp 912 10558
all 10559
all 10560
= 949 492
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 490 10566
imp 10567 89
= 949 647
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 646 10573
imp 10574 89
imp 10575 119
imp 10568 10576
all 10577
all 10578
all 10579
spec 660 542 1967
spec 10580 394 10581
spec 10561 0 10582
spec 10557 1 10583
spec 10556 51 10584
mp 9734 10585 1967
mp 861 10586 1967
subst 1205 1 51 10587 5078
= 846 2167
imp 10589 89
all 10590
imp 10591 89
+ 2172 51
= 896 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10592 10598
imp 10599 89
= 695 2196
imp 10601 89
all 10602
imp 10603 89
+ 2201 127
= 903 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10604 10610
imp 10611 89
imp 2221 768
imp 10612 10613
* 51 903
s 10615
= 184 10616
imp 10617 89
all 10618
imp 10619 89
* 1 10616
+ 10621 17
= 949 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10620 10627
imp 10628 89
= 7 10616
imp 10630 89
all 10631
imp 10632 89
+ 10621 5
= 949 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10633 10639
imp 10640 89
imp 10641 119
imp 10629 10642
all 10643
= 184 2919
imp 10645 89
all 10646
imp 10647 89
+ 2924 17
= 956 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10648 10654
imp 10655 89
imp 2932 119
imp 10656 10657
all 10658
all 10659
= 2733 492
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 490 10665
imp 10666 89
= 2733 647
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 646 10672
imp 10673 89
imp 10674 119
imp 10667 10675
all 10676
all 10677
all 10678
spec 660 720 1967
spec 10679 549 10680
spec 10660 0 10681
spec 10644 5 10682
spec 10614 51 10683
mp 2180 10684 1967
mp 10600 10685 1967
subst 768 51 1 10588 10686
intro 10687
intro 10688
gen 10689
gen 10690
intro 10691
mp 10541 10542 10692
= 7 2455
imp 10694 89
all 10695
imp 10696 89
+ 2460 5
= 949 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10705 89
all 10706
spec 9802 17 9815
imp 2845 89
all 10709
spec 2322 127 2335
= 127 17
* 9864 2733
s 10713
= 947 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 945
= 2764 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
* 9864 949
s 10728
= 7 10729
imp 10730 89
all 10731
imp 10732 89
* 1 10729
+ 10734 5
= 956 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10733 10740
imp 10741 89
imp 10742 89
imp 10727 10743
imp 10744 89
imp 10745 89
imp 944 10746
imp 10747 89
imp 10748 89
imp 941 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
= 184 2470
imp 10757 89
all 10758
imp 10759 89
+ 2475 17
= 956 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10760 10766
imp 10767 89
= 695 2869
imp 10769 89
all 10770
imp 10771 89
+ 2874 127
= 2733 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 10772 10778
imp 10779 89
s 1787
+ 10781 1
* 9894 2764
s 10783
= 10782 10784
imp 10785 89
all 10786
imp 10787 89
* 1 10784
+ 10789 1787
= 2790 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10788 10795
imp 10796 89
* 9894 956
s 10798
= 7 10799
imp 10800 89
all 10801
imp 10802 89
* 1 10799
+ 10804 5
= 2733 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10803 10810
imp 10811 89
imp 10812 89
imp 10797 10813
imp 10814 89
imp 10815 89
imp 944 10816
imp 10817 89
imp 10818 89
imp 941 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 2897 10827
imp 10780 10828
imp 2867 10829
= 2418 903
imp 10831 89
all 10832
imp 10833 89
* 2417 2733
s 10835
= 184 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 17
= 2764 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
* 2417 949
s 10850
= 7 10851
imp 10852 89
all 10853
imp 10854 89
* 1 10851
+ 10856 5
= 956 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
s 896
s 10865
* 10866 2790
s 10867
= 947 10868
imp 10869 89
all 10870
imp 10871 89
* 1 10868
+ 10873 945
= 9956 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10872 10879
imp 10880 89
* 10866 2733
s 10882
= 7 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 5
= 2764 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
imp 10896 89
imp 10881 10897
imp 10898 89
imp 10899 89
imp 944 10900
imp 10901 89
imp 10902 89
imp 941 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10864 10911
imp 10849 10912
imp 10834 10913
all 10914
* 948 9956
s 10916
= 947 10917
imp 10918 89
all 10919
imp 10920 89
v n17
* 1 10917
+ 10923 945
= 10922 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10921 10929
imp 10930 89
* 948 2764
s 10932
= 7 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 5
= 2790 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
imp 10946 89
imp 10931 10947
imp 10948 89
imp 10949 89
imp 944 10950
imp 10951 89
imp 10952 89
imp 941 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10117 10961
imp 9939 10962
imp 10102 10963
all 10964
all 10965
spec 10966 142 1967
spec 10915 5 10967
spec 10830 1 10968
mp 2818 10969 1967
mp 10768 10970 1967
mp 2845 10971 1967
= 142 127
= 394 142
= 945 1
= 929 1
= 2012 10729
imp 10977 89
all 10978
imp 10979 89
+ 10734 394
= 956 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
= 184 10799
imp 10989 89
all 10990
imp 10991 89
+ 10804 17
= 2733 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10992 10998
imp 10999 89
imp 10812 119
imp 11000 11001
= 184 10883
imp 11003 89
all 11004
imp 11005 89
+ 10888 17
= 2764 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 11006 11012
imp 11013 89
imp 10896 119
imp 11014 11015
all 11016
spec 9955 2341 9977
spec 11017 1 11018
spec 11002 142 11019
mp 10742 11020 1967
mp 10988 11021 1967
= 762 17
imp 11023 89
imp 760 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 389 11029
imp 11030 89
imp 5016 11031
imp 11032 89
imp 11033 1151
imp 3246 11034
all 11035
spec 843 5 1967
spec 11036 1 11037
spec 841 17 11038
mp 944 11039 1967
mp 941 11040 1967
subst 10976 1 142 11022 11041
= 70 929
= 695 10851
imp 11044 89
all 11045
imp 11046 89
+ 10856 127
= 956 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
= 592 10836
imp 11056 89
all 11057
imp 11058 89
+ 10841 142
= 2764 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11059 11065
imp 11066 89
* 2493 2764
s 11068
= 2012 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 394
= 2790 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
* 2493 956
s 11083
= 7 11084
imp 11085 89
all 11086
imp 11087 89
* 1 11084
+ 11089 5
= 2733 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11088 11095
imp 11096 89
imp 11097 6560
imp 11082 11098
* 10865 2790
s 11100
= 184 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 17
= 9956 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
* 10865 2733
s 11115
= 7 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 5
= 2764 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
imp 11129 119
imp 11114 11130
all 11131
= 6172 903
imp 11133 89
all 11134
imp 11135 89
= 6227 2493
imp 11137 89
all 11138
imp 11139 89
= 2494 5
imp 11141 89
all 11142
imp 11143 89
imp 11144 10239
imp 11140 11145
+ 896 1
= 11147 17
imp 11148 89
all 11149
imp 11150 89
= 11147 5
imp 11152 89
all 11153
imp 11154 89
imp 123 11155
imp 11151 11156
all 11157
spec 140 542 1967
spec 11158 2341 11159
spec 11146 896 11160
spec 117 542 1967
mp 10221 11161 11162
mp 10834 11163 1967
mp 11136 1967 11164
spec 11132 127 11165
spec 11099 17 11166
mp 11067 11167 1967
mp 11055 11168 1967
refl 127
law 11170
subst 3198 127 17 11169 11171
subst 11043 17 127 11172 3782
subst 10975 1069 142 11042 11173
= 2342 10714
imp 11175 89
all 11176
imp 11177 89
+ 10719 542
= 2764 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
= 2418 10784
imp 11187 89
all 11188
imp 11189 89
+ 10789 549
= 2790 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11190 11196
imp 11197 89
= 7 10784
imp 11199 89
all 11200
imp 11201 89
+ 10789 5
= 2790 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 3055
imp 11198 11211
= 184 10868
imp 11213 89
all 11214
imp 11215 89
+ 10873 17
= 9956 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11216 11222
imp 11223 89
= 7 10868
imp 11225 89
all 11226
imp 11227 89
+ 10873 5
= 9956 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 119
imp 11224 11237
all 11238
* 313 9956
s 11240
= 184 11241
imp 11242 89
all 11243
imp 11244 89
* 1 11241
+ 11246 17
= 10922 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11245 11252
imp 11253 89
= 7 11241
imp 11255 89
all 11256
imp 11257 89
+ 11246 5
= 10922 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
imp 11266 119
imp 11254 11267
all 11268
all 11269
v n18
= 11271 492
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 490 11276
imp 11277 89
= 11271 647
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 646 11283
imp 11284 89
imp 11285 119
imp 11278 11286
all 11287
all 11288
all 11289
spec 660 2733 1967
spec 11290 956 11291
spec 11270 2341 11292
spec 11239 394 11293
spec 11212 2846 11294
mp 11186 11295 1967
mp 10727 11296 1967
subst 3055 2846 142 11174 11297
intro 11298
mp 10742 1967 1967
intro 11300
intro 11301
mp 10744 1967 11302
intro 11303
dne 11304
mp 10742 11299 11305
intro 11306
mp 10727 1967 1967
intro 11308
intro 11309
mp 10744 1967 11310
intro 11311
dne 11312
mp 10727 11307 11313
intro 11314
mp 10745 1967 1967
intro 11316
intro 11317
mp 10747 1967 11318
intro 11319
dne 11320
mp 10745 11315 11321
intro 11322
mp 944 1967 1967
intro 11324
intro 11325
mp 10747 1967 11326
intro 11327
dne 11328
mp 944 11323 11329
intro 11330
mp 10748 1967 1967
intro 11332
intro 11333
mp 10750 1967 11334
intro 11335
dne 11336
mp 10748 11331 11337
intro 11338
mp 941 1967 1967
intro 11340
intro 11341
mp 10750 1967 11342
intro 11343
dne 11344
mp 941 11339 11345
intro 11346
mp 10751 11347 1967
mp 10974 1967 11348
intro 11349
gen 11350
mp 10753 1967 11351
intro 11352
dne 11353
mp 10973 1967 11354
intro 11355
gen 11356
mp 10756 10972 11357
intro 11358
dne 11359
mp 10712 1967 11360
intro 11361
gen 11362
mp 10710 10711 11363
intro 11364
dne 11365
mp 37 1967 11366
intro 11367
gen 11368
mp 10707 10708 11369
intro 11370
dne 11371
intro 11372
intro 11373
gen 11374
gen 11375
intro 11376
intro 11377
gen 11378
mp 10536 10693 11379
mp 10433 10502 11380
intro 11381
intro 11382
intro 11383
intro 11384
intro 11385
gen 11386
gen 11387
gen 11388
gen 11389
gen 11390
gen 11391
gen 11392
mp 1013 10427 11393
intro 11394
= 161 1
= 161 1620
= 762 127
imp 11398 89
imp 760 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 389 11404
imp 11405 89
imp 5016 11406
imp 11407 89
= 162 127
imp 11409 89
imp 760 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 389 11415
imp 11416 89
imp 4570 11417
imp 11418 89
imp 3718 780
= 8658 142
imp 11421 89
imp 2492 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 4204 11427
imp 11428 89
imp 11420 11429
imp 11430 89
imp 3718 206
imp 2492 6577
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 4204 11437
imp 11438 89
imp 11432 11439
imp 11440 89
imp 11441 768
imp 11431 11442
imp 3722 781
= 6588 394
imp 11445 89
imp 4829 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 4233 11451
imp 11452 89
imp 11444 11453
imp 11454 89
imp 3722 206
= 4830 394
imp 11457 89
imp 4829 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 4233 11463
imp 11464 89
imp 11456 11465
imp 11466 89
imp 11467 119
imp 11455 11468
all 11469
= 787 542
imp 11471 89
imp 786 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 523 11477
imp 11478 89
imp 782 11479
imp 11480 89
= 800 542
imp 11482 89
imp 786 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 523 11488
imp 11489 89
imp 799 11490
imp 11491 89
imp 11492 119
imp 11481 11493
all 11494
all 11495
spec 816 17 1967
spec 11496 127 11497
spec 11470 5 11498
spec 11443 1 11499
mp 11419 11500 1967
+ 268 0
= 11502 17
imp 11503 89
imp 389 11504
imp 11505 89
imp 2492 6609
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 4204 11511
imp 11512 89
imp 4597 11513
imp 11514 89
imp 11401 11515
imp 11434 11455
all 11517
imp 4507 11481
all 11519
all 11520
spec 826 17 1967
spec 11521 127 11522
spec 11518 1 11523
spec 11516 0 11524
= 0 127
imp 11526 89
= 2 142
imp 11528 89
all 11529
imp 11530 89
spec 4165 127 4166
spec 112 127 1967
mp 11531 11532 11533
subst 206 0 127 1967 4171
mp 1713 1967 11535
intro 11536
mp 11527 11534 11537
mp 389 1967 11538
+ 761 0
= 11540 1
subst 3731 268 3324 3961 3733
+ 3324 0
add0 3324
law 11544
= 11540 8413
refl 11502
law 11547
subst 11546 268 3324 3961 11548
subst 11541 11543 3324 11545 11549
subst 11541 3324 268 11542 11550
subst 11541 268 17 1967 11551
mp 11503 11539 11552
intro 11553
mp 11506 11525 11554
mp 11408 11501 11555
subst 11397 5 1 11556 6343
subst 11396 268 17 1967 11557
mp 3807 1967 11558
intro 11559
* 0 17
= 11561 1
= 4749 1
= 4749 64
subst 3198 127 0 1967 11171
subst 11564 0 127 11565 8247
subst 11563 268 17 1967 11566
subst 8245 48 0 8244 8247
subst 11562 0 48 11568 4750
subst 11562 48 17 11567 11569
= 161 3236
subst 11571 127 0 1967 6343
subst 11396 4749 17 11570 11572
mp 3807 1967 11573
intro 11574
mp 3717 11560 11575
intro 11576
dne 11577
mp 3807 1967 11578
intro 11579
gen 11580
mp 271 1967 11581
intro 11582
dne 11583
intro 11584
intro 11585
gen 11586
gen 11587
gen 11588
mp 844 11395 11589
intro 11590
mp 782 1967 6933
spec 792 1 1967
mp 822 11593 1967
intro 11594
intro 11595
mp 795 11592 11596
intro 11597
intro 11598
gen 11599
gen 11600
gen 11601
gen 11602
mp 827 11591 11603
intro 11604
mp 523 4777 4175
mp 4578 1967 1967
intro 11607
intro 11608
mp 4580 1967 11609
intro 11610
dne 11611
mp 389 11612 11538
imp 10712 202
= 8658 542
imp 11615 89
imp 2492 11616
imp 11617 89
imp 10973 769
imp 11619 89
imp 11618 11620
imp 4809 11621
spec 4841 17 4909
spec 11622 1 11623
mp 4804 11624 1967
mp 4574 11625 1967
mp 10712 1967 1967
intro 11627
intro 11628
mp 11614 11626 11629
intro 11630
dne 11631
intro 11632
mp 4571 1967 1967
intro 11634
intro 11635
mp 4573 1967 11636
intro 11637
dne 11638
mp 4571 11633 11639
intro 11640
mp 4573 1967 3013
intro 11642
dne 11643
mp 760 11641 11644
intro 11645
mp 4574 11646 1967
mp 10712 1967 11647
intro 11648
gen 11649
mp 4576 11613 11650
intro 11651
dne 11652
intro 11653
mp 788 11654 4967
intro 11655
mp 786 11656 4975
intro 11657
mp 791 11658 1967
mp 37 1967 11659
intro 11660
gen 11661
mp 793 11606 11662
intro 11663
dne 11664
mp 119 1967 11665
intro 11666
mp 799 1967 1967
intro 11668
intro 11669
mp 810 1967 11670
intro 11671
dne 11672
mp 780 11673 1967
subst 1205 1 0 11674 5078
mp 782 1967 1967
intro 11676
intro 11677
mp 797 1967 11678
intro 11679
dne 11680
mp 780 11681 1967
subst 768 0 1 11675 11682
mp 119 1967 11683
intro 11684
mp 1760 11667 11685
intro 11686
dne 11687
intro 11688
intro 11689
gen 11690
gen 11691
gen 11692
gen 11693
mp 817 11605 11694
intro 11695
= 394 208
imp 11697 89
all 11698
spec 367 142 1967
= 246 313
imp 11701 89
all 11702
imp 11703 89
= 246 591
imp 11705 89
all 11706
imp 11707 89
imp 7519 259
imp 11708 11709
spec 6916 183 6917
spec 11710 142 11711
spec 6920 17 6921
mp 2118 11713 4168
mp 11704 11712 11714
intro 4922
intro 11716
mp 755 1967 11717
intro 11718
dne 11719
mp 750 11715 11720
mp 4204 11700 11721
= 142 17
imp 767 89
imp 11723 11724
imp 11725 89
= 592 6
imp 11727 89
all 11728
imp 11729 89
* 208 142
+ 11731 127
= 11732 542
imp 11733 89
imp 11730 11734
imp 11735 89
* 208 17
+ 11737 5
= 11738 542
imp 11739 89
imp 188 11740
imp 11741 89
= 128 394
imp 11743 89
all 11744
imp 11745 89
= 8 542
imp 11747 89
all 11748
imp 11749 89
imp 11750 3050
imp 2553 11751
spec 229 142 1967
spec 11752 17 11753
* 6 127
+ 11755 17
= 11756 549
+ 58 142
= 11758 549
imp 11759 393
imp 11757 11760
imp 7634 11761
= 592 313
imp 11763 89
all 11764
imp 11765 89
* 183 5
+ 11767 127
= 11768 720
+ 6967 394
= 11770 720
imp 11771 219
imp 11769 11772
imp 11766 11773
all 11774
= 2012 591
imp 11776 89
all 11777
imp 11778 89
+ 6980 142
= 11780 896
= 617 896
imp 11782 219
imp 11781 11783
imp 11779 11784
all 11785
all 11786
= 599 903
= 602 903
imp 11789 219
imp 11788 11790
imp 597 11791
all 11792
all 11793
all 11794
= 599 949
= 602 949
imp 11797 219
imp 11796 11798
imp 597 11799
all 11800
all 11801
all 11802
all 11803
spec 611 542 1967
spec 11804 1 11805
spec 11795 5 11806
spec 11787 127 11807
spec 11775 17 11808
spec 11762 142 11809
mp 188 11810 1967
mp 11739 11811 1967
mp 11733 11812 1967
mp 7820 11754 11813
= 2012 183
imp 11815 89
all 11816
imp 11817 89
+ 1912 142
= 11819 549
+ 58 17
= 11821 549
imp 11822 11750
imp 11820 11823
imp 11818 11824
= 2342 313
imp 11826 89
all 11827
imp 11828 89
+ 11767 394
= 11830 720
+ 6967 127
= 11832 720
imp 11833 219
imp 11831 11834
imp 11829 11835
all 11836
= 2418 591
imp 11838 89
all 11839
imp 11840 89
+ 6980 542
= 11842 896
imp 11843 11783
imp 11841 11844
all 11845
all 11846
spec 11795 127 11806
spec 11847 5 11848
spec 11837 142 11849
spec 11825 17 11850
mp 11730 11851 1967
mp 11733 11852 1967
mp 11739 11853 1967
mp 11746 11814 11854
mp 11723 1967 11855
+ 11731 5
= 11732 11857
= 5553 42
imp 11859 11723
= 5678 13
imp 11861 4835
all 11862
spec 46 127 1967
spec 11863 5 11864
spec 11860 11731 11865
= 11819 1
= 549 1
= 11756 11821
refl 142
law 11870
subst 4610 142 17 11855 11871
refl 11738
law 11873
subst 11869 17 142 11872 11874
= 1 11756
subst 11876 11738 542 1967 11874
subst 11868 11738 11857 11875 11877
subst 11867 542 11857 11878 1967
mp 11858 11866 11879
mp 767 11856 11880
intro 11881
intro 11882
mp 11739 1967 1967
intro 11884
intro 11885
mp 11741 1967 11886
intro 11887
dne 11888
mp 11739 11883 11889
intro 11890
mp 188 1967 1967
intro 11892
intro 11893
mp 11741 1967 11894
intro 11895
dne 11896
mp 188 11891 11897
intro 11898
+ 3324 17
= 11900 549
imp 11901 89
imp 2987 11902
imp 11903 89
subst 11904 394 208 1967 1967
mp 11742 11899 11905
intro 11906
mp 11733 1967 1967
intro 11908
intro 11909
mp 11735 1967 11910
intro 11911
dne 11912
mp 11733 11907 11913
intro 11914
mp 11730 1967 1967
intro 11916
intro 11917
mp 11735 1967 11918
intro 11919
dne 11920
mp 11730 11915 11921
intro 11922
+ 3832 142
= 11924 549
imp 11925 89
imp 2538 11926
imp 11927 89
subst 11928 394 208 1967 1967
mp 11736 11923 11929
mp 11726 1967 11930
intro 11931
gen 11932
mp 11699 11722 11933
intro 11934
dne 11935
intro 11936
intro 11937
gen 11938
gen 11939
gen 11940
gen 11941
gen 11942
gen 11943
mp 779 11696 11944
intro 11945
imp 393 298
imp 259 11947
all 11948
+ 394 17
+ 11950 1
= 11951 5
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
imp 11958 89
imp 259 11959
imp 11960 89
imp 11961 89
all 11962
+ 542 127
+ 11964 1
= 11965 5
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 301 11970
imp 11971 89
imp 11972 89
imp 259 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
spec 311 128 1967
spec 11978 5 11979
* 593 5
s 11981
= 592 11982
imp 11983 89
all 11984
imp 11985 89
* 1 11982
+ 11987 142
= 17 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11986 11993
imp 11994 89
imp 2007 355
imp 4275 11996
all 11997
all 11998
imp 11999 89
imp 11995 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 729 680
imp 713 12009
all 12010
all 12011
imp 12012 89
all 12013
= 8 394
imp 12015 89
all 12016
imp 12017 89
imp 12018 298
imp 259 12019
all 12020
imp 2007 680
imp 4275 12022
all 12023
all 12024
imp 12025 89
all 12026
imp 12027 89
imp 2553 12028
imp 12021 12029
imp 259 12030
imp 2395 680
imp 541 12032
all 12033
all 12034
imp 12035 89
all 12036
imp 12037 89
imp 10229 12038
imp 301 12039
imp 259 12040
all 12041
= 949 551
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 548 12047
imp 12048 89
imp 12049 680
imp 541 12050
all 12051
all 12052
imp 12053 89
all 12054
imp 12055 89
imp 10239 12056
imp 301 12057
imp 259 12058
all 12059
all 12060
spec 693 142 1967
spec 12061 127 12062
spec 12042 17 12063
spec 12031 1 12064
mp 259 12065 1967
mp 11949 12066 1967
= 2530 11950
imp 12068 89
all 12069
imp 12070 89
= 2545 11964
imp 12072 89
all 12073
imp 12074 89
imp 11969 2553
imp 12075 12076
= 6172 17
imp 12078 89
all 12079
imp 12080 89
imp 123 10229
imp 12081 12082
all 12083
spec 140 142 1967
spec 12084 6319 12085
spec 12077 1 12086
= 6319 6319
spec 12069 5 1967
refl 6319
law 12090
mp 12088 12089 12091
intro 12092
mp 12071 12087 12093
mp 11955 12094 1967
mp 2542 12067 12095
* 2341 5
s 12097
= 2012 12098
imp 12099 89
all 12100
imp 12101 89
* 1 12098
+ 12103 394
= 17 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12102 12109
imp 12110 89
imp 2395 355
imp 10174 12112
all 12113
all 12114
imp 12115 89
imp 12111 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
s 8508
= 592 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 142
= 5 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
= 142 1034
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 1032 12143
imp 12144 89
= 127 1034
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 1032 12150
imp 12151 89
imp 12145 12152
imp 4275 12153
all 12154
all 12155
imp 12156 89
imp 12138 12157
imp 12158 89
imp 12159 89
all 12160
imp 12018 446
imp 259 12162
all 12163
imp 11750 527
imp 259 12165
all 12166
* 2341 142
s 12168
= 184 12169
imp 12170 89
all 12171
imp 12172 89
* 1 12169
+ 12174 17
= 5 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12173 12180
imp 12181 89
= 394 551
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 548 12187
imp 12188 89
imp 12189 565
imp 10174 12190
all 12191
all 12192
imp 12193 89
imp 12182 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 294 12199
imp 12167 12200
imp 523 12201
imp 294 398
imp 259 12203
all 12204
= 184 414
imp 12206 89
all 12207
imp 12208 89
* 1 414
+ 12210 17
= 5 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12209 12216
imp 12217 89
= 542 722
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 719 12223
imp 12224 89
= 127 722
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 719 12230
imp 12231 89
imp 12225 12232
imp 541 12233
all 12234
all 12235
imp 12236 89
imp 12218 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 393 12242
imp 12205 12243
imp 389 12244
all 12245
spec 581 1 1967
spec 580 5 12247
spec 12246 127 12248
spec 12202 17 12249
mp 255 12250 1967
mp 12164 12251 1967
= 11965 17
imp 12253 89
all 12254
imp 12255 89
= 128 11964
imp 12257 89
all 12258
imp 12259 89
+ 549 142
= 143 12261
imp 12262 89
all 12263
imp 12264 89
+ 12261 1
= 12266 5
imp 12267 89
all 12268
imp 12269 89
imp 12270 665
imp 12265 12271
spec 8198 11950 8199
spec 12272 5 12273
+ 17 394
= 12275 11950
spec 12258 394 1967
spec 5972 394 5973
mp 12276 12277 12278
intro 12279
mp 12260 12274 12280
mp 12256 12281 1967
mp 132 12252 12282
* 2417 5
s 12284
= 2342 12285
imp 12286 89
all 12287
imp 12288 89
* 1 12285
+ 12290 542
= 17 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12289 12296
imp 12297 89
imp 2319 355
imp 3071 12299
all 12300
all 12301
imp 12302 89
imp 12298 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
spec 12309 1 1967
imp 2007 12152
imp 4275 12313
all 12314
all 12315
imp 12316 89
imp 12138 12317
imp 12318 89
spec 12119 17 1967
mp 12138 1967 1967
= 394 1061
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 1060 12326
imp 12327 89
= 142 1061
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 1060 12333
imp 12334 89
imp 12328 12335
imp 4845 12336
= 394 722
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 719 12342
imp 12343 89
imp 12225 12344
imp 3071 12345
all 12346
spec 12347 5 1967
spec 12337 1 12348
mp 4275 12349 1967
imp 2302 12328
imp 4845 12351
imp 2319 12225
imp 3071 12353
all 12354
spec 12355 5 1967
spec 12352 1 12356
mp 4275 12357 1967
mp 2007 12358 1967
mp 12145 12350 12359
intro 12360
intro 12361
gen 12362
gen 12363
mp 12316 12321 12364
intro 12365
mp 12319 12320 12366
intro 12367
mp 12121 12312 12368
intro 12369
intro 12370
mp 12156 1967 1967
intro 12372
intro 12373
mp 12158 1967 12374
intro 12375
dne 12376
mp 12156 12371 12377
intro 12378
intro 12321
intro 12380
mp 12158 1967 12381
intro 12382
dne 12383
mp 12138 12379 12384
intro 12385
mp 12159 12386 1967
mp 12311 1967 12387
intro 12388
gen 12389
mp 12161 12283 12390
intro 12391
dne 12392
mp 12124 1967 12393
intro 12394
gen 12395
mp 12014 12096 12396
intro 12397
dne 12398
intro 12399
mp 11955 1967 1967
intro 12401
intro 12402
mp 11957 1967 12403
intro 12404
dne 12405
mp 11955 12400 12406
intro 12407
mp 11949 1967 1967
intro 12409
intro 12410
mp 11957 1967 12411
intro 12412
dne 12413
mp 11949 12408 12414
intro 12415
mp 11958 1967 1967
intro 12417
intro 12418
mp 11960 1967 12419
intro 12420
dne 12421
mp 11958 12416 12422
intro 12423
mp 259 1967 1967
intro 12425
intro 12426
mp 11960 1967 12427
intro 12428
dne 12429
mp 259 12424 12430
intro 12431
mp 11961 12432 1967
mp 12008 1967 12433
intro 12434
gen 12435
mp 11963 11980 12436
intro 12437
dne 12438
gen 12439
gen 12440
gen 12441
gen 12442
mp 746 11946 12443
intro 12444
imp 729 12152
imp 1097 12446
all 12447
all 12448
imp 12449 89
all 12450
imp 12451 89
imp 294 12452
all 12453
spec 12453 5 1967
mp 4036 12455 4058
intro 12456
imp 9710 12446
all 12458
all 12459
imp 12460 89
all 12461
imp 12462 89
imp 453 12463
imp 12453 12464
all 12465
imp 9738 681
all 12467
all 12468
imp 12469 89
all 12470
imp 12471 89
imp 9722 12472
ind 12453
= 0 348
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 337 12479
imp 12480 89
imp 1041 12481
imp 9738 12482
all 12483
all 12484
spec 12470 0 1967
mp 12485 12486 9763
intro 12487
intro 12488
mp 12473 12474 12489
mp 294 1967 1967
= 184 593
imp 12492 89
all 12493
imp 12494 89
imp 2007 565
imp 12495 12496
all 12497
all 12498
imp 12499 89
all 12500
imp 12501 89
imp 1068 89
all 12503
imp 729 89
all 12505
imp 12506 89
= 896 348
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 337 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
all 12517
spec 365 394 1967
spec 12518 142 12519
spec 12507 5 12520
= 184 2341
imp 12522 89
all 12523
imp 12524 89
imp 2395 12232
imp 12525 12526
all 12527
all 12528
imp 12529 89
all 12530
imp 12531 89
= 184 10447
imp 12533 89
all 12534
imp 12535 89
+ 10452 17
= 5 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12536 12542
imp 12543 89
imp 12344 12232
imp 713 12545
all 12546
all 12547
imp 12548 89
imp 12544 12549
imp 12550 89
imp 12551 89
all 12552
imp 12018 1777
imp 259 12554
all 12555
= 184 10479
imp 12557 89
all 12558
imp 12559 89
+ 10484 17
= 5 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12560 12566
imp 12567 89
= 542 2000
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 1998 12573
imp 12574 89
= 127 2000
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 1998 12580
imp 12581 89
imp 12575 12582
imp 4275 12583
all 12584
all 12585
imp 12586 89
imp 12568 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12018 12592
imp 12556 12593
imp 4204 12594
imp 294 2582
imp 259 12596
all 12597
= 184 914
imp 12599 89
all 12600
imp 12601 89
+ 919 17
= 5 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12602 12608
imp 12609 89
= 549 2388
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 2386 12615
imp 12616 89
= 127 2388
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 2386 12622
imp 12623 89
imp 12617 12624
imp 541 12625
all 12626
all 12627
imp 12628 89
imp 12610 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 11750 12634
imp 12598 12635
imp 4233 12636
all 12637
= 720 551
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 548 12643
imp 12644 89
imp 12645 565
imp 541 12646
all 12647
all 12648
imp 12649 89
imp 537 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 294 12655
imp 530 12656
imp 523 12657
all 12658
all 12659
spec 581 5 1967
spec 12660 127 12661
spec 12638 17 12662
spec 12595 1 12663
mp 389 12664 1967
= 8 549
imp 12666 89
all 12667
imp 12668 89
imp 12669 1777
imp 259 12670
spec 12671 1 1967
mp 259 12672 1967
imp 2542 123
imp 4134 12674
spec 140 1 1967
spec 139 127 12676
spec 12675 394 12677
mp 393 12678 1967
mp 10257 12679 1967
mp 11750 12673 12680
intro 12681
intro 12682
gen 12683
mp 401 12665 12684
= 6172 142
imp 12686 89
all 12687
imp 12688 89
= 25 720
imp 12690 89
all 12691
imp 12692 89
imp 10239 123
imp 12693 12694
spec 139 542 12676
spec 12695 127 12696
= 8 720
imp 12698 89
all 12699
imp 12700 89
imp 2053 12701
= 8 896
imp 12703 89
all 12704
imp 12705 89
imp 2007 12706
all 12707
= 903 348
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 337 12713
imp 12714 89
= 8 903
imp 12716 89
all 12717
imp 12718 89
imp 12715 12719
all 12720
all 12721
spec 586 542 1967
spec 12722 394 12723
spec 12708 17 12724
spec 12702 1 12725
mp 1068 12726 1967
mp 12669 12697 12727
mp 12689 12728 1967
mp 393 12685 12729
= 184 2417
imp 12731 89
all 12732
imp 12733 89
imp 2319 12582
imp 12734 12735
all 12736
all 12737
imp 12738 89
all 12739
imp 12740 89
spec 12739 1 1967
= 5 394
imp 12743 89
= 695 549
imp 12745 89
all 12746
imp 12747 89
= 7 1043
imp 12749 89
all 12750
imp 12751 89
+ 1048 5
= 542 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12752 12758
imp 12759 89
= 142 12753
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12752 12765
imp 12766 89
imp 12760 12767
imp 12748 12768
= 394 2388
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 2386 12774
imp 12775 89
imp 12617 12776
imp 10174 12777
all 12778
spec 12779 5 1967
spec 12769 1 12780
mp 713 12781 1967
imp 2251 12760
imp 12748 12783
imp 9799 12617
imp 10174 12785
all 12786
spec 12787 5 1967
spec 12784 1 12788
mp 713 12789 1967
mp 2395 12790 1967
mp 12344 12782 12791
intro 12792
imp 769 2987
imp 136 12794
spec 225 5 1967
spec 12795 394 12796
imp 7646 136
spec 282 5 1967
spec 12798 394 12799
mp 12525 12800 1967
mp 4139 12797 12801
mp 12744 12802 1967
mp 713 12793 12803
mp 12232 1967 12804
intro 12805
= 184 2344
imp 12807 89
all 12808
imp 12809 89
+ 2349 17
= 142 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 12810 12816
imp 12817 89
subst 1399 5 394 1967 3157
* 2417 720
s 12820
= 7 12821
imp 12822 89
all 12823
imp 12824 89
* 1 12821
+ 12826 5
= 142 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12825 12832
imp 12833 89
= 592 9818
imp 12835 89
all 12836
imp 12837 89
+ 9823 142
= 903 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12838 12844
imp 12845 89
= 2012 10020
imp 12847 89
all 12848
imp 12849 89
+ 10025 394
= 949 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
imp 10033 6560
imp 12858 12859
spec 10324 127 10362
spec 12860 1 12861
mp 12846 12862 1967
mp 9831 12863 1967
subst 12834 127 1 12864 1967
intro 12865
= 184 2496
imp 12867 89
all 12868
imp 12869 89
+ 2501 17
= 949 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12870 12876
imp 12877 89
subst 2583 394 5 12819 3088
subst 12878 5 394 12879 1967
mp 9831 12866 12880
subst 12818 394 5 12819 12881
mp 12232 1967 12882
intro 12883
mp 12744 12806 12884
intro 12885
dne 12886
intro 12887
intro 12888
gen 12889
gen 12890
mp 12529 12742 12891
intro 12892
intro 12893
mp 12548 1967 1967
intro 12895
intro 12896
mp 12550 1967 12897
intro 12898
dne 12899
mp 12548 12894 12900
intro 12901
mp 12544 1967 1967
intro 12903
intro 12904
mp 12550 1967 12905
intro 12906
dne 12907
mp 12544 12902 12908
intro 12909
mp 12551 12910 1967
mp 12741 1967 12911
intro 12912
gen 12913
mp 12553 12730 12914
intro 12915
dne 12916
mp 12532 1967 12917
intro 12918
gen 12919
mp 12504 12521 12920
intro 12921
dne 12922
mp 12502 1967 12923
intro 12924
gen 12925
mp 12451 12491 12926
intro 12927
dne 12928
intro 12929
imp 201 123
imp 8967 12931
spec 139 208 12676
spec 12932 17 12933
spec 117 1 1967
mp 117 12934 12935
mp 453 12936 1967
mp 294 12930 12937
intro 12938
intro 12939
gen 12940
mp 12466 12490 12941
mp 12454 12457 12942
intro 12943
intro 12944
intro 12945
gen 12946
gen 12947
gen 12948
gen 12949
mp 694 12445 12950
intro 12951
+ 500 5
= 12953 394
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 646 12958
imp 12959 89
+ 500 17
= 12961 394
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 490 12966
imp 12967 89
= 695 10447
imp 12969 89
all 12970
imp 12971 89
* 10447 1
+ 12973 127
= 12974 542
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12972 12979
imp 12980 89
+ 12973 5
= 12982 542
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 10451 12987
imp 12988 89
imp 12989 768
imp 12981 12990
* 10479 1
+ 12992 17
= 12993 549
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12560 12998
imp 12999 89
+ 12992 5
= 13001 549
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 10483 13006
imp 13007 89
imp 13008 119
imp 13000 13009
all 13010
= 617 720
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 616 13016
imp 13017 89
= 319 720
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 317 13023
imp 13024 89
imp 13025 119
imp 13018 13026
all 13027
all 13028
spec 636 142 1967
spec 13029 332 13030
spec 13011 5 13031
spec 12991 1 13032
imp 10460 12989
* 544 1
+ 13035 5
= 13036 549
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 548 13041
imp 13042 89
imp 558 13043
all 13044
= 720 348
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 337 13050
imp 13051 89
= 339 720
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 337 13057
imp 13058 89
imp 13052 13059
all 13060
all 13061
spec 641 142 1967
spec 13062 127 13063
spec 13045 17 13064
spec 13034 5 13065
mp 499 13066 1967
mp 12968 13033 13067
spec 13034 1 13065
mp 654 13069 1967
mp 12960 13068 13070
intro 13071
intro 13072
gen 13073
gen 13074
gen 13075
gen 13076
gen 13077
mp 661 12952 13078
intro 13079
mp 337 1967 1967
intro 13081
intro 13082
mp 354 1967 13083
intro 13084
dne 13085
mp 337 1967 13086
mp 352 1967 1967
intro 13088
intro 13089
mp 354 1967 13090
intro 13091
dne 13092
spec 12963 1 1967
* 458 5
+ 13095 17
= 13096 1
subst 4610 142 348 1967 11871
= 13096 42
= 500 491
spec 66 333 1967
spec 13100 1 13101
refl 339
law 13103
subst 13099 338 347 13102 13104
subst 13097 348 142 13098 13105
mp 340 13094 13106
intro 13107
mp 12965 1967 13108
intro 13109
gen 13110
mp 351 13093 13111
intro 13112
dne 13113
mp 343 13087 13114
intro 13115
intro 13116
gen 13117
gen 13118
gen 13119
gen 13120
mp 642 13080 13121
intro 13122
imp 603 89
all 13124
+ 598 17
= 599 13126
= 5553 5971
imp 13128 10973
spec 11863 17 11864
spec 13129 598 13130
+ 7530 142
= 13132 1
* 593 1
+ 13134 127
+ 7530 127
= 13135 13136
= 695 593
imp 13138 89
all 13139
imp 13140 89
+ 11981 127
= 13142 542
+ 13134 142
= 13144 542
imp 13145 219
imp 13143 13146
imp 10266 13147
= 2012 2417
imp 13149 89
all 13150
imp 13151 89
+ 12097 142
= 13153 549
* 2341 1
+ 13155 394
= 13156 549
imp 13157 219
imp 13154 13158
imp 13152 13159
all 13160
= 2342 2493
imp 13162 89
all 13163
imp 13164 89
+ 12284 394
= 13166 720
* 2417 1
+ 13168 17
= 13169 720
imp 13170 219
imp 13167 13171
imp 13165 13172
all 13173
all 13174
= 592 10865
imp 13176 89
all 13177
imp 13178 89
* 2493 5
+ 13180 127
= 13181 896
* 2493 1
+ 13183 17
= 13184 896
imp 13185 219
imp 13182 13186
imp 13179 13187
all 13188
all 13189
all 13190
all 11795
spec 611 394 1967
spec 13192 142 13193
spec 13191 17 13194
spec 13175 127 13195
spec 13161 1 13196
spec 13148 5 13197
mp 13141 13198 1967
mp 603 13199 1967
mp 600 13200 1967
mp 123 7107 13201
= 2012 2341
imp 13203 89
all 13204
imp 13205 89
= 13132 542
= 13135 542
imp 13208 294
imp 13207 13209
imp 13206 13210
= 2342 2417
imp 13212 89
all 13213
imp 13214 89
+ 12097 394
= 13216 549
+ 13155 142
= 13218 549
imp 13219 219
imp 13217 13220
imp 13215 13221
all 13222
= 2418 2493
imp 13224 89
all 13225
imp 13226 89
+ 12284 542
= 13228 720
imp 13229 13171
imp 13227 13230
all 13231
all 13232
spec 13191 127 13194
spec 13233 17 13234
spec 13223 5 13235
spec 13211 1 13236
mp 597 13237 1967
mp 600 13238 1967
mp 603 13239 1967
mp 219 13202 13240
subst 1399 5 1 13241 3157
subst 1205 1 5 13242 5078
refl 13126
law 13244
subst 13137 5 1 13243 13245
= 1 13142
refl 602
law 13248
subst 13247 602 394 1967 13249
subst 3055 602 13126 13246 13250
subst 13133 394 13126 13251 1967
mp 13127 13131 13252
mp 10712 1967 13253
intro 13254
gen 13255
mp 13125 1967 13256
intro 13257
dne 13258
mp 37 1967 13259
intro 13260
gen 13261
mp 620 1967 13262
intro 13263
dne 13264
intro 13265
mp 628 1967 1967
intro 13267
intro 13268
mp 630 1967 13269
intro 13270
dne 13271
mp 628 13266 13272
intro 13273
mp 317 1967 1967
intro 13275
intro 13276
mp 630 1967 13277
intro 13278
dne 13279
mp 317 13274 13280
intro 13281
mp 631 13282 1967
intro 13283
mp 621 1967 1967
intro 13285
intro 13286
mp 623 1967 13287
intro 13288
dne 13289
mp 621 13284 13290
intro 13291
intro 7007
intro 13293
mp 623 1967 13294
intro 13295
dne 13296
mp 616 13292 13297
intro 13298
mp 624 13299 1967
intro 13300
intro 13301
gen 13302
gen 13303
gen 13304
gen 13305
mp 637 13123 13306
intro 13307
s 13132
+ 13309 1
= 13310 13132
imp 13311 89
all 13312
imp 13313 89
spec 196 599 1967
+ 13142 1
= 13316 13132
imp 13317 89
all 13318
imp 13319 89
= 13310 13142
imp 13321 89
all 13322
imp 13323 89
* 2341 127
+ 13325 394
s 13326
+ 13327 1
+ 7543 142
= 13328 13329
imp 13330 89
all 13331
imp 13332 89
+ 13329 1
= 13334 5
imp 13335 89
all 13336
imp 13337 89
= 13328 5
imp 13339 89
all 13340
imp 13341 89
imp 13338 13342
imp 13333 13343
* 2417 142
+ 13345 542
s 13346
+ 13347 1
= 13348 17
imp 13349 89
all 13350
imp 13351 89
= 13348 5
imp 13353 89
all 13354
imp 13355 89
imp 123 13356
imp 13352 13357
all 13358
s 599
spec 140 13360 1967
spec 13359 602 13361
spec 13344 599 13362
+ 7530 593
+ 13364 1
= 13365 13142
imp 13366 89
all 13367
imp 13368 89
= 13310 13364
imp 13370 89
all 13371
imp 13372 89
+ 13325 2341
= 13328 13374
imp 13375 89
all 13376
imp 13377 89
+ 13374 1
= 13379 5
imp 13380 89
all 13381
imp 13382 89
imp 13383 13342
imp 13378 13384
+ 598 591
spec 13359 13386 13361
spec 13385 602 13387
+ 7530 591
+ 13389 1
= 13390 13364
imp 13391 89
all 13392
imp 13393 89
= 13310 13389
imp 13395 89
all 13396
imp 13397 89
+ 13325 593
= 13328 13399
imp 13400 89
all 13401
imp 13402 89
+ 13399 1
= 13404 5
imp 13405 89
all 13406
imp 13407 89
imp 13408 13342
imp 13403 13409
+ 598 313
spec 13359 13411 13361
spec 13410 13386 13412
= 13360 13411
= 13309 1
imp 13415 13342
spec 125 13360 1967
spec 13416 13411 13417
= 1 13389
addS 598 127
law 13420
refl 13411
law 13422
subst 13419 13411 13360 13421 13423
mp 13414 13418 13424
mp 13398 13413 13425
= 7531 7530
imp 13427 89
all 13428
imp 13429 89
+ 13325 1
= 13431 13325
imp 13432 89
all 13433
imp 13434 89
+ 13325 5
= 13404 13436
imp 13437 89
all 13438
imp 13439 89
imp 2538 13440
imp 13435 13441
+ 13345 1
= 13443 13345
imp 13444 89
all 13445
imp 13446 89
+ 13345 17
+ 13448 1
+ 13345 5
= 13449 13450
imp 13451 89
all 13452
imp 13453 89
imp 123 13454
imp 13447 13455
all 13456
* 2493 394
+ 13458 1
= 13459 127
imp 13460 89
all 13461
imp 13462 89
+ 13458 17
+ 13464 1
= 13465 150
imp 13466 89
all 13467
imp 13468 89
imp 123 13469
imp 13463 13470
all 13471
all 13472
spec 159 598 1967
spec 13473 598 13474
spec 13457 313 13475
spec 13442 591 13476
spec 107 598 1967
mp 13430 13477 13478
mp 597 13479 1967
mp 13394 13426 13480
mp 13373 13388 13481
+ 11981 1
= 13483 13142
imp 13484 89
all 13485
imp 13486 89
= 13365 11981
imp 13488 89
all 13489
imp 13490 89
= 13379 7543
imp 13492 89
all 13493
imp 13494 89
= 7544 5
imp 13496 89
all 13497
imp 13498 89
imp 13499 13383
imp 13495 13500
+ 13345 2417
+ 13502 1
= 13503 17
imp 13504 89
all 13505
imp 13506 89
= 13503 5
imp 13508 89
all 13509
imp 13510 89
imp 123 13511
imp 13507 13512
all 13513
spec 140 13386 1967
spec 13514 601 13515
spec 13501 602 13516
* 593 183
+ 13518 1
= 13519 11981
imp 13520 89
all 13521
imp 13522 89
= 13365 13518
imp 13524 89
all 13525
imp 13526 89
* 2341 313
= 13379 13528
imp 13529 89
all 13530
imp 13531 89
+ 13528 1
= 13533 5
imp 13534 89
all 13535
imp 13536 89
imp 13537 13383
imp 13532 13538
* 591 6
spec 13514 13540 13515
spec 13539 601 13541
= 13386 13540
= 13364 1
imp 13544 13383
spec 125 13386 1967
spec 13545 13540 13546
= 1 13518
mulS 591 5
law 13549
refl 13540
law 13551
subst 13548 13540 13386 13550 13552
mp 13543 13547 13553
mp 13527 13542 13554
= 2012 593
imp 13556 89
all 13557
imp 13558 89
= 2342 2341
imp 13560 89
all 13561
imp 13562 89
= 13533 12097
imp 13564 89
all 13565
imp 13566 89
imp 2987 13567
imp 13563 13568
= 2418 2417
imp 13570 89
all 13571
imp 13572 89
= 8814 12284
imp 13574 89
all 13575
imp 13576 89
imp 123 13577
imp 13573 13578
all 13579
= 2494 127
imp 13581 89
all 13582
imp 13583 89
* 2493 17
+ 13585 1
= 13586 163
imp 13587 89
all 13588
imp 13589 89
imp 123 13590
imp 13584 13591
all 13592
all 13593
spec 172 591 1967
spec 13594 591 13595
spec 13580 6 13596
spec 13569 1 13597
spec 107 591 1967
mp 13559 13598 13599
mp 201 13600 1967
mp 13523 13555 13601
mp 13491 13517 13602
= 602 602
spec 13485 17 1967
mp 13604 13605 13249
intro 13606
mp 13487 13603 13607
mp 13369 13482 13608
mp 13324 13363 13609
= 602 599
= 13142 1
imp 13612 13338
spec 125 602 1967
spec 13613 599 13614
= 1 13132
refl 599
law 13617
subst 13616 599 394 1967 13618
subst 13612 394 599 13619 1967
mp 13611 13615 13620
mp 13320 13610 13621
mp 13314 13315 13622
intro 13623
mp 201 13624 9575
intro 13625
dne 13626
intro 13627
intro 13628
intro 13629
gen 13630
gen 13631
gen 13632
gen 13633
gen 13634
gen 13635
mp 612 13308 13636
intro 13637
mp 219 8128 6691
imp 768 136
spec 125 5 1967
spec 13640 1 13641
subst 1205 1 5 1967 5078
mp 119 13642 13643
mp 123 1967 13644
intro 13645
mp 1321 13639 13646
intro 13647
gen 13648
gen 13649
mp 590 13638 13650
intro 13651
+ 5 347
= 13653 142
spec 4132 347 1967
* 5 458
+ 17 13656
= 13657 1
spec 4669 347 4670
subst 13658 348 142 13098 13659
mp 13654 13655 13660
intro 13661
mp 4134 1967 13662
intro 13663
gen 13664
mp 351 13093 13665
intro 13666
dne 13667
intro 13668
gen 13669
gen 13670
gen 13671
gen 13672
mp 587 13652 13673
intro 13674
* 1913 1
* 10447 17
s 13677
= 13676 13678
imp 13679 89
all 13680
imp 13681 89
imp 786 13682
all 13683
imp 13684 89
all 13685
imp 219 398
imp 259 13687
all 13688
* 2055 1
* 878 17
s 13691
= 13690 13692
imp 13693 89
all 13694
imp 13695 89
imp 453 13696
all 13697
imp 13698 89
all 13699
imp 13700 89
imp 13689 13701
imp 389 13702
spec 472 17 1967
spec 13703 5 13704
mp 523 13705 1967
mp 530 13706 1967
+ 10452 127
= 5 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 12972 13713
imp 13714 89
imp 729 12232
imp 713 13716
all 13717
all 13718
imp 13719 89
imp 13715 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
s 13095
* 457 394
+ 13727 17
* 13726 13728
+ 394 13729
= 13730 492
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 490 13735
imp 13736 89
* 10479 127
s 13738
* 10478 549
+ 13740 142
* 13739 13741
+ 549 13742
= 13743 551
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 548 13748
imp 13749 89
imp 558 13750
imp 541 13751
all 13752
all 13753
imp 13754 89
imp 13737 13755
imp 13756 89
s 338
* 332 142
+ 13759 5
* 13758 13760
+ 142 13761
spec 13723 13762 1967
= 25 457
imp 13764 89
all 13765
imp 13766 89
spec 7647 332 7648
= 143 457
imp 13769 89
all 13770
imp 13771 89
imp 2542 136
imp 11746 13773
= 143 17
imp 13775 89
all 13776
imp 13777 89
imp 123 665
imp 13778 13779
all 13780
spec 140 5 1967
spec 13781 127 13782
spec 13774 332 13783
mp 4052 13784 1967
+ 862 1
= 13786 457
imp 13787 89
all 13788
imp 13789 89
= 143 862
imp 13791 89
all 13792
imp 13793 89
= 2530 1014
imp 13795 89
all 13796
imp 13797 89
+ 1014 1
= 13799 5
imp 13800 89
all 13801
imp 13802 89
imp 13803 2542
imp 13798 13804
spec 2556 8446 2557
spec 13805 332 13806
= 127 8446
spec 6561 8446 6562
= 1 862
spec 56 127 1967
refl 8446
law 13812
subst 13810 8446 127 13811 13813
mp 13808 13809 13814
mp 13794 13807 13815
= 13799 598
imp 13817 89
all 13818
imp 13819 89
imp 2542 13820
imp 11708 13821
= 246 593
imp 13823 89
all 13824
imp 13825 89
+ 8384 1
= 13827 11981
imp 13828 89
all 13829
imp 13830 89
imp 123 13831
imp 13826 13832
all 13833
= 13827 163
imp 13835 89
all 13836
imp 13837 89
imp 123 13838
imp 523 13839
all 13840
all 13841
spec 172 51 1967
spec 13842 183 13843
spec 13834 127 13844
spec 13822 127 13845
spec 250 17 1967
mp 11704 13846 13847
spec 107 127 1967
mp 7900 13848 13849
mp 13790 13816 13850
mp 13772 13785 13851
mp 13767 13768 13852
mp 490 1967 13853
* 1 13760
+ 13855 142
* 13856 333
+ 13857 5
= 13762 13858
spec 13732 13856 1967
s 500
* 13861 13728
+ 394 13862
* 1 13728
+ 13864 394
* 13865 458
+ 13866 17
= 13863 13867
s 12973
* 10446 542
+ 13870 5
* 13869 13871
+ 542 13872
* 1 13871
+ 13874 542
* 13875 10447
+ 13876 5
= 13873 13877
all 13878
s 12992
* 10478 17
+ 13881 5
* 13880 13882
+ 17 13883
* 1 13882
+ 13885 17
* 13886 10479
+ 13887 5
= 13884 13888
all 13889
all 13890
spec 485 332 1967
spec 13891 142 13892
spec 13879 5 13893
spec 13868 1 13894
mp 13859 13860 13895
intro 13896
mp 13734 13854 13897
intro 13898
mp 13737 1967 13899
= 13035 13742
imp 13901 89
all 13902
imp 13903 89
= 720 12603
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 12602 13909
imp 13910 89
* 914 1
= 13912 5
imp 13913 89
all 13914
imp 13915 89
+ 720 5
= 13917 12603
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 12602 13922
imp 13923 89
imp 13916 13924
imp 13911 13925
+ 13870 127
* 13678 13927
= 184 2365
imp 13929 89
all 13930
imp 13931 89
+ 2370 17
= 896 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
* 2365 1
= 13941 5
imp 13942 89
all 13943
imp 13944 89
+ 896 5
= 13946 13933
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13932 13951
imp 13952 89
imp 13945 13953
imp 13940 13954
all 13955
* 898 1
= 13957 5
imp 13958 89
all 13959
imp 13960 89
+ 903 5
= 13962 905
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 902 13967
imp 13968 89
imp 13961 13969
imp 912 13970
all 13971
all 13972
+ 949 5
= 13974 492
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 490 13979
imp 13980 89
imp 504 13981
imp 10568 13982
all 13983
all 13984
all 13985
spec 518 542 1967
spec 13986 394 13987
spec 13973 5 13988
spec 13956 1 13989
spec 13926 13928 13990
mp 558 13991 1967
= 13035 13739
imp 13993 89
all 13994
imp 13995 89
* 2341 549
s 13997
* 13998 142
s 13999
= 13912 14000
imp 14001 89
all 14002
imp 14003 89
* 14000 5
= 13912 14005
imp 14006 89
all 14007
imp 14008 89
imp 14004 14009
= 13941 17
imp 14011 89
all 14012
imp 14013 89
= 13941 69
imp 14015 89
all 14016
imp 14017 89
imp 14014 14018
all 14019
spec 279 1913 1967
spec 14020 13678 14021
spec 14010 13927 14022
* 2014 1
= 14024 14000
imp 14025 89
all 14026
imp 14027 89
imp 2492 14028
spec 14029 5 1967
mp 541 14030 1967
mp 13996 14023 14031
mp 13904 13992 14032
intro 14033
intro 14034
gen 14035
gen 14036
mp 13754 13900 14037
intro 14038
mp 13757 13763 14039
intro 14040
mp 13725 1967 14041
intro 14042
gen 14043
mp 13686 13707 14044
intro 14045
dne 14046
intro 14047
intro 14048
intro 14049
gen 14050
gen 14051
gen 14052
gen 14053
mp 582 13675 14054
intro 14055
mp 490 1967 1967
intro 14057
intro 14058
mp 498 1967 14059
intro 14060
dne 14061
mp 490 1967 14062
mp 496 1967 1967
intro 14064
intro 14065
mp 498 1967 14066
intro 14067
dne 14068
+ 542 17
= 14070 13708
imp 14071 89
all 14072
imp 14073 89
= 12973 17
imp 14075 89
all 14076
+ 549 127
+ 10484 142
= 14078 14079
imp 14080 89
all 14081
imp 14082 89
* 8 10447
+ 14084 127
= 14070 14085
spec 14081 8 1967
* 18 10479
+ 14088 142
= 5971 14089
* 5 10447
+ 14091 127
refl 542
law 14093
subst 2598 542 14092 1967 14094
* 17 10479
+ 14096 142
+ 14097 1
= 14098 14089
* 10479 5
= 1 14100
refl 12973
law 14102
subst 14101 12973 17 1967 14103
subst 1501 17 12973 14104 6434
+ 14097 14100
= 14106 1
* 1 3593
* 5 3593
* 5 394
+ 14110 127
+ 14109 14111
+ 5 14112
+ 3832 14113
+ 14108 14114
+ 1 14115
= 1 14089
= 14089 1
+ 14109 14110
+ 5 14119
+ 3832 14120
+ 14108 14121
+ 1 14122
+ 14123 127
* 5 3659
* 17 3659
+ 14126 5545
+ 17 14127
+ 5687 14128
+ 14125 14129
+ 5 14130
+ 14131 142
= 14132 1
+ 14122 127
+ 1 14134
+ 14130 142
+ 5 14136
= 14137 8
= 14136 1
+ 14121 127
+ 14108 14140
+ 14129 142
+ 14125 14142
+ 14125 1
= 14143 14144
= 14142 1
+ 14120 127
+ 3832 14147
+ 14128 142
+ 5687 14149
+ 5687 1
= 14150 14151
= 14149 1
+ 14119 127
+ 5 14154
+ 14127 142
+ 17 14156
= 14157 25
+ 14127 1
+ 5545 1
+ 14126 14160
= 14159 14161
* 542 549
* 127 14163
+ 14164 5
+ 14165 1
+ 14164 8
= 14166 14167
all 14168
spec 23 14109 1967
spec 14169 14110 14170
spec 14162 127 14171
refl 14155
law 14173
subst 14158 14154 14112 14172 14174
+ 14128 1
+ 17 14159
= 14176 14177
spec 9360 14119 9361
spec 14178 127 14179
subst 14153 14155 14113 14175 14180
refl 14148
law 14182
subst 14152 14147 14113 14181 14183
+ 14129 1
+ 5687 14176
= 14185 14186
+ 5689 5
+ 14188 1
+ 5689 8
= 14189 14190
all 14191
spec 23 3832 1967
spec 14192 14120 14193
spec 14187 127 14194
subst 14146 14148 14114 14184 14195
refl 14141
law 14197
subst 14145 14140 14114 14196 14198
+ 14130 1
+ 14125 14185
= 14200 14201
* 17 14163
+ 14203 5
+ 14204 1
+ 14203 8
= 14205 14206
all 14207
spec 23 14108 1967
spec 14208 14121 14209
spec 14202 127 14210
subst 14139 14141 14115 14199 14211
refl 14135
law 14213
subst 14138 14134 14115 14212 14214
+ 14131 1
+ 5 14200
= 14216 14217
spec 23 1 1967
spec 22 14122 14219
spec 14218 127 14220
subst 14133 14135 14116 14215 14221
= 14089 5553
= 14088 1
+ 3593 394
+ 51 14225
* 13 14226
+ 3659 542
+ 51 14228
* 6387 14229
= 14230 1
+ 14108 3832
+ 1 14232
+ 14233 14120
+ 14125 5687
+ 5 14235
+ 14236 14128
= 14237 1
+ 14232 14120
+ 1 14239
+ 14235 14128
+ 5 14241
= 14242 8
+ 14235 1
+ 14125 14151
= 14244 14245
spec 14208 3832 14209
spec 14246 14120 14247
refl 14240
law 14249
subst 14243 14239 14122 14248 14250
+ 14236 1
+ 5 14244
= 14252 14253
spec 22 14232 14219
spec 14254 14120 14255
subst 14238 14240 14123 14251 14256
* 1 14226
* 5 14226
+ 14258 14259
* 5 14229
* 17 14229
+ 14261 14262
= 14263 1
+ 14233 14259
+ 14236 14262
= 14266 14252
= 14262 1
* 5 14225
+ 9041 14269
* 17 14228
+ 3359 14271
= 14272 1
+ 5 14269
+ 17 14271
= 14275 25
+ 3659 1
* 17 14277
+ 14126 70
= 14278 14279
* 127 8
+ 163 268
= 14281 14282
all 14283
spec 74 5 1967
spec 14284 3593 14285
spec 14280 394 14286
refl 14274
law 14288
subst 14276 14269 14119 14287 14289
+ 1 14271
= 14272 14291
refl 14270
law 14293
subst 14292 9041 5 7715 14294
subst 14273 14274 14120 14290 14295
* 17 246
+ 3359 70
= 14297 14298
spec 14284 51 14285
spec 14299 14225 14300
subst 14268 14270 14120 14296 14301
refl 14265
law 14303
subst 14267 14259 14120 14302 14304
+ 1 14262
= 14263 14306
= 14261 1
* 1 14225
+ 52 14309
* 5 14228
+ 9041 14311
= 14312 1
+ 1 14309
+ 5 14311
= 14315 8
* 5 14277
+ 14125 59
= 14317 14318
spec 73 3593 9052
spec 14319 394 14320
refl 14314
law 14322
subst 14316 14309 14232 14321 14323
+ 1 14311
= 14312 14325
refl 14310
law 14327
subst 14326 52 1 9045 14328
subst 14313 14314 14233 14324 14329
spec 9051 14225 9053
subst 14308 14310 14233 14330 14331
refl 14260
law 14333
subst 14307 14258 14233 14332 14334
subst 14264 14265 14234 14305 14335
* 6387 1
+ 59 70
= 14337 14338
spec 80 1 1967
spec 79 5 14340
spec 14339 14226 14341
subst 14231 14260 14234 14336 14342
subst 14231 14234 14123 14257 14343
* 13 10447
* 6387 10479
= 14346 14337
= 10479 1
+ 14225 51
+ 14228 51
= 14350 1
+ 51 394
+ 3593 14352
+ 3659 246
+ 51 14277
= 14354 14355
+ 14163 8
+ 14163 1
+ 5 14358
= 14357 14359
all 14360
spec 34 3593 1967
spec 14361 51 14362
spec 14356 394 14363
+ 394 51
+ 3593 14365
+ 542 51
+ 3659 14367
= 14368 14277
spec 6043 51 6044
refl 14366
law 14371
subst 14369 14365 14352 14370 14372
+ 14228 1
+ 3659 2545
= 14374 14375
+ 14163 5
+ 14377 1
= 14378 14357
all 14379
spec 23 3593 1967
spec 14380 394 14381
spec 14376 51 14382
subst 14351 14366 14353 14373 14383
subst 14351 14353 14226 14364 14384
s 14225
= 1 14350
+ 14225 0
s 14388
+ 14228 0
s 14390
= 14391 208
add0 14225
law 14393
refl 14389
law 14395
subst 14392 14388 14225 14394 14396
addS 14225 0
law 14398
subst 14351 14389 14386 14397 14399
refl 14349
law 14401
subst 14387 14349 14386 14400 14402
= 10479 208
= 10478 1
* 8719 394
* 14352 542
= 14407 1
+ 394 3593
spec 6043 3593 6044
+ 1014 3593
+ 847 3659
+ 1 3659
= 14412 14413
spec 56 394 1967
refl 14411
law 14416
subst 14414 1014 394 14415 14417
* 14352 1
+ 55 1588
= 14419 14420
spec 8745 142 8746
spec 14421 394 14422
subst 14408 14411 14409 14418 14423
subst 14408 14409 14225 14410 14424
= 10478 5572
= 593 1
spec 5679 51 5680
= 1 14365
= 14365 1
+ 394 0
s 14431
= 14432 208
add0 142
law 14434
refl 8759
law 14436
subst 14433 8758 142 14435 14437
addS 142 0
law 14439
subst 14430 8759 591 14438 14440
refl 8754
law 14442
subst 14429 8754 591 14441 14443
subst 14427 8754 8719 14428 14444
refl 10446
law 14446
subst 14426 591 8719 14445 14447
subst 14405 14406 14225 14425 14448
refl 10447
law 14450
subst 14404 10446 14225 14449 14451
subst 14348 14386 14349 14403 14452
subst 14348 14349 14226 14385 14453
refl 14345
law 14455
subst 14347 10447 14226 14454 14456
= 14088 10484
refl 14084
law 14459
subst 14458 8 13 6409 14460
subst 14224 14345 14227 14457 14461
subst 14224 14227 14123 14344 14462
refl 14085
law 14464
subst 14223 14084 14123 14463 14465
subst 14118 14124 14116 14222 14466
subst 14117 14085 14116 14467 14465
+ 14113 14233
+ 5545 142
+ 14126 14470
+ 17 14471
+ 14472 14236
= 14473 1
+ 3832 14112
+ 14108 14475
+ 1 14476
+ 5 14477
+ 5687 14471
+ 14125 14479
+ 5 14480
+ 17 14481
= 14482 1
+ 5 14476
+ 1 14484
+ 17 14480
+ 5 14486
= 14487 8
= 14486 1
+ 5 14475
+ 14108 14490
+ 17 14479
+ 14125 14492
= 14493 14144
+ 17 14151
+ 5687 25
= 14495 14496
spec 9344 3832 9345
spec 14497 14112 14498
refl 14491
law 14500
subst 14494 14490 14114 14499 14501
+ 17 14144
+ 14125 25
= 14503 14504
spec 9344 14108 9345
spec 14505 14475 14506
subst 14489 14491 14115 14502 14507
refl 14485
law 14509
subst 14488 14484 14115 14508 14510
spec 9344 1 9345
spec 32 14476 14512
subst 14483 14485 14116 14511 14513
+ 14112 14233
+ 5 14515
+ 14471 14236
+ 17 14517
= 14518 25
= 14517 1
+ 3832 14111
+ 14108 14521
+ 1 14522
+ 14109 14523
+ 5687 14470
+ 14125 14525
+ 5 14526
+ 14126 14527
= 14528 1
+ 14109 14522
+ 1 14530
+ 14126 14526
+ 5 14532
= 14533 8
= 14532 1
+ 14109 14521
+ 14108 14536
+ 14126 14525
+ 14125 14538
= 14539 14144
+ 14126 14151
+ 14126 1
+ 5687 14542
= 14541 14543
+ 14164 1
+ 5 14545
= 14167 14546
all 14547
spec 34 14109 1967
spec 14548 3832 14549
spec 14544 14111 14550
refl 14537
law 14552
subst 14540 14536 14475 14551 14553
+ 14126 14144
+ 14125 14542
= 14555 14556
spec 14548 14108 14549
spec 14557 14521 14558
subst 14535 14537 14476 14554 14559
refl 14531
law 14561
subst 14534 14530 14476 14560 14562
+ 14126 8
+ 5 14542
= 14564 14565
spec 14548 1 14549
spec 14566 14522 14567
subst 14529 14531 14477 14563 14568
+ 14111 14233
+ 14109 14570
+ 14470 14236
+ 14126 14572
= 14573 14542
= 14572 1
+ 3832 127
+ 14108 14576
+ 1 14577
+ 14110 14578
+ 5687 142
+ 14125 14580
+ 5 14581
+ 5545 14582
= 14583 1
+ 14110 14577
+ 1 14585
+ 5545 14581
+ 5 14587
= 14588 8
= 14587 1
+ 14110 14576
+ 14108 14591
+ 5545 14580
+ 14125 14593
= 14594 14144
+ 5545 14151
+ 5687 14160
= 14596 14597
+ 5615 8
+ 5615 1
+ 5 14600
= 14599 14601
all 14602
spec 34 14110 1967
spec 14603 3832 14604
spec 14598 127 14605
refl 14592
law 14607
subst 14595 14591 14521 14606 14608
+ 5545 14144
+ 14125 14160
= 14610 14611
spec 14603 14108 14604
spec 14612 14576 14613
subst 14590 14592 14522 14609 14614
refl 14586
law 14616
subst 14589 14585 14522 14615 14617
+ 5545 8
+ 5 14160
= 14619 14620
spec 14603 1 14604
spec 14621 14577 14622
subst 14584 14586 14523 14618 14623
+ 127 14233
+ 14110 14625
+ 142 14236
+ 5545 14627
= 14628 14160
= 14627 1
+ 127 14232
+ 1 14631
+ 142 14235
+ 5 14633
= 14634 8
= 14633 1
+ 127 3832
+ 14108 14637
+ 142 5687
+ 14125 14639
= 14640 14144
spec 5554 3832 5555
refl 14638
law 14643
subst 14641 14637 14576 14642 14644
+ 142 14144
+ 14125 143
= 14646 14647
+ 394 8
+ 5 2530
= 14649 14650
all 14651
spec 34 127 1967
spec 14652 14108 14653
spec 14648 3832 14654
subst 14636 14638 14577 14645 14655
refl 14632
law 14657
subst 14635 14631 14577 14656 14658
+ 142 8
+ 5 143
= 14660 14661
spec 14652 1 14653
spec 14662 14232 14663
subst 14630 14632 14578 14659 14664
refl 14626
law 14666
subst 14629 14625 14578 14665 14667
+ 14470 1
+ 5545 143
= 14669 14670
+ 5615 5
+ 14672 1
= 14673 14599
all 14674
spec 23 14110 1967
spec 14675 127 14676
spec 14671 14233 14677
subst 14575 14626 14579 14668 14678
subst 14575 14579 14523 14624 14679
refl 14571
law 14681
subst 14574 14570 14523 14680 14682
+ 14471 1
+ 14126 14669
= 14684 14685
spec 14169 14111 14170
spec 14686 14233 14687
subst 14520 14571 14524 14683 14688
subst 14520 14524 14477 14569 14689
refl 14516
law 14691
subst 14519 14515 14477 14690 14692
+ 14472 1
+ 17 14684
= 14694 14695
spec 9360 14112 9361
spec 14696 14233 14697
subst 14474 14516 14478 14693 14698
subst 14474 14478 14116 14514 14699
+ 14113 12973
+ 14472 14100
= 14702 14694
= 14100 1
* 14226 1
* 14229 5
= 14706 1
* 14225 1
+ 55 14708
* 14228 5
+ 8373 14710
= 14711 1
+ 1 14708
+ 5 14710
= 14714 8
= 14710 1
+ 3885 1588
* 3659 5
+ 14718 3673
= 14719 1
+ 14108 1588
+ 14125 3673
= 14722 14144
= 2440 5572
spec 66 394 1967
spec 14724 1 14725
refl 14721
law 14727
subst 14723 1588 3832 14726 14728
= 14719 6711
= 14718 1
* 142 3832
* 394 5687
= 14733 1
* 3858 394
* 14110 1
* 5 1588
= 14736 14737
spec 85 142 3955
spec 14738 394 14739
* 1620 394
* 1586 542
= 14742 5572
spec 3833 1 3834
refl 14741
law 14745
subst 14743 1620 3858 14744 14746
= 1 14742
spec 9601 1 9602
spec 3870 394 14749
subst 14748 14741 14732 14750 14746
subst 14734 14741 14735 14747 14751
subst 14734 14735 14108 14740 14752
* 394 3673
= 14754 1588
refl 3886
law 14756
subst 14755 1588 3832 14726 14757
* 3659 1
* 394 2440
= 14759 14760
spec 9601 394 9602
spec 14761 1 14762
subst 14731 3886 14732 14758 14763
subst 14731 14732 14108 14753 14764
refl 14717
law 14766
subst 14730 3885 14108 14765 14767
subst 14720 14721 14232 14729 14768
* 14228 1
+ 14759 2440
= 14770 14771
* 14377 1
* 14163 1
+ 14774 59
= 14773 14775
all 14776
spec 80 3593 1967
spec 14777 394 14778
spec 14772 1 14779
subst 14716 14717 14232 14769 14780
refl 14713
law 14782
subst 14715 14708 14232 14781 14783
+ 1 14710
= 14711 14785
refl 14709
law 14787
subst 14786 55 1 8429 14788
subst 14712 14713 14233 14784 14789
* 14229 1
+ 55 14770
= 14791 14792
spec 8745 14225 8746
spec 14793 1 14794
subst 14707 14709 14233 14790 14795
= 14100 64
subst 14797 10447 14226 14454 14103
subst 14704 14705 14233 14796 14798
refl 14701
law 14800
subst 14703 12973 14233 14799 14801
+ 1 14100
= 14106 14803
= 14097 1
= 14097 5553
= 14096 1
= 14096 70
refl 14091
law 14809
subst 14808 10447 14226 14454 14810
subst 14807 14259 14120 14302 14811
refl 14092
law 14813
subst 14806 14091 14120 14812 14814
subst 14805 14147 14113 14181 14815
+ 14092 12973
refl 14817
law 14818
subst 14804 14092 14113 14816 14819
subst 14107 14701 14469 14802 14820
subst 14107 14469 14116 14700 14821
subst 14107 14116 14085 14468 14822
subst 14099 12973 17 14105 14823
subst 14090 14092 542 14095 14824
mp 14086 14087 14825
intro 14826
mp 14083 1967 14827
intro 14828
gen 14829
mp 14077 1967 14830
intro 14831
dne 14832
mp 14074 1967 14833
intro 14834
gen 14835
mp 495 14069 14836
intro 14837
dne 14838
mp 509 14063 14839
intro 14840
intro 14841
intro 14842
gen 14843
gen 14844
gen 14845
gen 14846
gen 14847
mp 519 14056 14848
intro 14849
* 696 752
+ 127 14851
= 14852 1
* 1 2846
* 17 7732
* 1 14855
+ 17 929
+ 5 14857
+ 14856 14858
+ 3938 14859
+ 14854 14860
+ 64 14861
* 5 752
+ 14863 127
* 14864 591
+ 14865 17
= 1 14866
= 14866 1
+ 14856 14857
+ 3938 14869
+ 14854 14870
+ 64 14871
+ 14872 5
* 5 945
* 127 7780
* 5 14875
+ 127 3296
+ 14876 14877
+ 3837 14878
+ 14874 14879
+ 1069 14880
+ 14881 17
= 14882 1
+ 14871 5
+ 64 14884
+ 14880 17
+ 1069 14886
+ 1069 1
= 14887 14888
= 14886 1
+ 14870 5
+ 14854 14891
+ 14879 17
+ 14874 14893
+ 14874 1
= 14894 14895
= 14893 1
+ 14869 5
+ 3938 14898
+ 14878 17
+ 3837 14900
+ 3837 1
= 14901 14902
= 14900 1
+ 14857 5
+ 14856 14905
+ 14877 17
+ 14876 14907
+ 14876 1
= 14908 14909
= 14907 1
+ 5 929
+ 17 14912
+ 127 25
+ 17 128
= 14914 14915
all 14662
spec 34 17 1967
spec 14917 5 14918
spec 14916 929 14919
+ 929 5
+ 17 14921
+ 3296 17
+ 127 14923
= 14924 128
+ 3296 1
+ 1 3296
= 14926 14927
spec 15 929 1967
spec 14928 5 14929
refl 14922
law 14931
subst 14925 14921 14912 14930 14932
+ 14877 1
+ 127 14926
= 14934 14935
= 6451 14660
all 14937
spec 23 17 1967
spec 14938 929 14939
spec 14936 5 14940
subst 14911 14922 14913 14933 14941
subst 14911 14913 14858 14920 14942
refl 14906
law 14944
subst 14910 14905 14858 14943 14945
+ 14878 1
+ 14876 14934
= 14947 14948
* 142 7881
* 17 14950
+ 14951 5
+ 14952 1
+ 14951 8
= 14953 14954
all 14955
spec 23 14856 1967
spec 14956 14857 14957
spec 14949 5 14958
subst 14904 14906 14859 14946 14959
refl 14899
law 14961
subst 14903 14898 14859 14960 14962
+ 14879 1
+ 3837 14947
= 14964 14965
* 17 3593
+ 14967 5
+ 14968 1
+ 14967 8
= 14969 14970
all 14971
spec 23 3938 1967
spec 14972 14869 14973
spec 14966 5 14974
subst 14897 14899 14860 14963 14975
refl 14892
law 14977
subst 14896 14891 14860 14976 14978
+ 14880 1
+ 14874 14964
= 14980 14981
* 17 3509
+ 14983 5
+ 14984 1
+ 14983 8
= 14985 14986
all 14987
spec 23 14854 1967
spec 14988 14870 14989
spec 14982 5 14990
subst 14890 14892 14861 14979 14991
refl 14885
law 14993
subst 14889 14884 14861 14992 14994
+ 14881 1
+ 1069 14980
= 14996 14997
+ 14921 1
+ 929 8
= 14999 15000
all 15001
spec 23 64 1967
spec 15002 14871 15003
spec 14998 5 15004
subst 14883 14885 14862 14995 15005
= 14866 42
= 14865 1
+ 3938 17
+ 64 15009
* 15010 8717
+ 3837 127
+ 1069 15012
* 15013 8719
= 15014 1
+ 64 14854
+ 15016 14870
+ 1069 14874
+ 15018 1
+ 1069 14895
= 15019 15020
spec 15002 14854 15003
spec 15021 14870 15022
* 64 8717
* 15009 8717
+ 15024 15025
* 1069 8719
* 15012 8719
+ 15027 15028
= 15029 1
+ 15016 15025
+ 15018 15028
= 15032 15019
= 15028 1
+ 3938 14856
+ 15035 14857
+ 3837 14876
+ 15037 1
+ 3837 14909
= 15038 15039
spec 14972 14856 14973
spec 15040 14857 15041
* 3938 8717
* 17 8717
+ 15043 15044
* 3837 8719
* 127 8719
+ 15046 15047
= 15048 1
+ 15035 15044
+ 15037 15047
= 15051 15038
= 15047 1
+ 3359 929
* 127 51
+ 15055 3296
= 15056 14927
refl 15054
law 15058
subst 15057 3359 17 3360 15059
* 127 246
+ 15055 268
= 15061 15062
* 142 8
+ 761 1620
= 15064 15065
all 15066
spec 74 17 1967
spec 15067 51 15068
spec 15063 127 15069
subst 15053 15054 14857 15060 15070
refl 15050
law 15072
subst 15052 15044 14857 15071 15073
+ 1 15047
= 15048 15075
= 15046 1
* 3938 51
* 3938 127
+ 15078 15079
* 3837 51
* 3837 142
+ 15081 15082
= 15083 1
+ 3938 15079
+ 3837 15082
= 15086 14902
= 15082 1
* 929 127
* 1 15089
* 3296 142
* 5 15091
= 15092 59
spec 4007 127 4008
refl 15090
law 15095
subst 15093 15089 14855 15094 15096
* 3837 1
* 5 4005
= 15098 15099
spec 85 929 3955
spec 15100 127 15101
subst 15088 15090 14856 15097 15102
refl 15085
law 15104
subst 15087 15079 14856 15103 15105
+ 1 15082
= 15083 15107
spec 53 3938 1967
refl 15080
law 15110
subst 15108 15078 3938 15109 15111
subst 15084 15085 15035 15106 15112
* 3837 246
+ 15081 15098
= 15114 15115
* 14967 8
* 14967 5
* 14967 1
+ 15118 15119
= 15117 15120
all 15121
spec 74 3938 1967
spec 15122 51 15123
spec 15116 127 15124
subst 15077 15080 15035 15113 15125
refl 15045
law 15127
subst 15076 15043 15035 15126 15128
subst 15049 15050 15036 15074 15129
* 15012 1
+ 15098 268
= 15131 15132
* 14968 1
+ 15119 59
= 15134 15135
all 15136
spec 80 3938 1967
spec 15137 17 15138
spec 15133 8717 15139
subst 15034 15045 15036 15130 15140
subst 15034 15036 14870 15042 15141
refl 15031
law 15143
subst 15033 15025 14870 15142 15144
+ 1 15028
= 15029 15146
= 15027 1
* 64 51
* 64 127
+ 15149 15150
* 1069 51
* 1069 142
+ 15152 15153
= 15154 1
+ 64 15150
+ 1069 15153
= 15157 14888
* 1069 1
* 5 70
= 15159 15160
spec 85 5 3955
spec 15161 127 15162
refl 15156
law 15164
subst 15158 15150 14854 15163 15165
+ 1 15153
= 15154 15167
spec 53 64 1967
refl 15151
law 15170
subst 15168 15149 64 15169 15171
subst 15155 15156 15016 15166 15172
* 1069 246
+ 15152 15159
= 15174 15175
* 929 8
* 929 5
+ 15178 3977
= 15177 15179
all 15180
spec 74 64 1967
spec 15181 51 15182
spec 15176 127 15183
subst 15148 15151 15016 15173 15184
refl 15026
law 15186
subst 15147 15024 15016 15185 15187
subst 15030 15031 15017 15145 15188
* 15013 1
+ 15159 15131
= 15190 15191
* 14921 1
+ 3977 59
= 15193 15194
all 15195
spec 80 64 1967
spec 15196 15009 15197
spec 15192 8717 15198
subst 15015 15026 15017 15189 15199
subst 15015 15017 14872 15023 15200
* 15010 313
* 15013 591
= 15203 15190
refl 15202
law 15205
subst 15204 313 8717 8770 15206
* 1 591
= 14865 15208
= 14864 1
+ 64 3938
+ 15211 17
+ 1069 3837
+ 15213 1
+ 1069 14902
= 15214 15215
spec 15002 3938 15003
spec 15216 17 15217
= 14864 5971
= 14863 1
* 1 14912
* 5 25
+ 1069 59
= 15222 15223
spec 73 5 9052
spec 15224 929 15225
= 14863 59
= 752 1
= 752 42
refl 475
law 15230
subst 15229 378 929 3947 15231
subst 15228 14921 14912 14930 15232
refl 478
law 15234
subst 15227 475 14912 15233 15235
subst 15220 15221 15211 15226 15236
refl 479
law 15238
subst 15219 478 15211 15237 15239
subst 15210 15212 15010 15218 15240
refl 480
law 15242
subst 15209 479 15010 15241 15243
subst 15008 15202 15011 15207 15244
subst 15008 15011 14872 15201 15245
refl 481
law 15247
subst 15007 480 14872 15246 15248
subst 14868 14873 14862 15006 15249
subst 14867 481 14862 15250 15248
+ 14856 14912
+ 3938 15252
+ 14854 15253
+ 64 15254
+ 17 15255
+ 17 3296
+ 14876 15257
+ 3837 15258
+ 14874 15259
+ 1069 15260
+ 127 15261
= 15262 1
+ 17 15254
+ 64 15264
+ 127 15260
+ 1069 15266
= 15267 14888
= 15266 1
+ 17 15253
+ 14854 15270
+ 127 15259
+ 14874 15272
= 15273 14895
= 15272 1
+ 17 15252
+ 3938 15276
+ 127 15258
+ 3837 15278
= 15279 14902
= 15278 1
+ 14856 14913
+ 127 15257
+ 14876 15283
= 15284 14909
refl 15282
law 15286
subst 15285 14913 14858 14920 15287
+ 127 14909
+ 14876 128
= 15289 15290
spec 14917 14856 14918
spec 15291 14912 15292
subst 15281 15282 14859 15288 15293
refl 15277
law 15295
subst 15280 15276 14859 15294 15296
+ 127 14902
+ 3837 128
= 15298 15299
spec 14917 3938 14918
spec 15300 15252 15301
subst 15275 15277 14860 15297 15302
refl 15271
law 15304
subst 15274 15270 14860 15303 15305
+ 127 14895
+ 14874 128
= 15307 15308
spec 14917 14854 14918
spec 15309 15253 15310
subst 15269 15271 14861 15306 15311
refl 15265
law 15313
subst 15268 15264 14861 15312 15314
+ 127 14888
+ 1069 128
= 15316 15317
spec 14917 64 14918
spec 15318 15254 15319
subst 15263 15265 14862 15315 15320
= 14852 128
= 14851 1
+ 1 3324
+ 51 15324
* 15325 14912
+ 5 3551
+ 51 15327
* 15328 15257
= 15329 1
+ 14854 15035
+ 64 15331
+ 14912 15332
+ 14874 15037
+ 1069 15334
+ 15257 15335
= 15336 1
+ 14856 929
+ 3938 15338
+ 14854 15339
+ 64 15340
+ 5 15341
+ 14876 3296
+ 3837 15343
+ 14874 15344
+ 1069 15345
+ 17 15346
= 15347 1
+ 5 15340
+ 64 15349
+ 17 15345
+ 1069 15351
= 15352 14888
= 15351 1
+ 5 15339
+ 14854 15355
+ 17 15344
+ 14874 15357
= 15358 14895
= 15357 1
+ 5 15338
+ 3938 15361
+ 17 15343
+ 3837 15363
= 15364 14902
+ 17 14909
+ 14876 25
= 15366 15367
spec 9344 14856 9345
spec 15368 929 15369
refl 15362
law 15371
subst 15365 15361 15252 15370 15372
+ 17 14902
+ 3837 25
= 15374 15375
spec 9344 3938 9345
spec 15376 15338 15377
subst 15360 15362 15253 15373 15378
refl 15356
law 15380
subst 15359 15355 15253 15379 15381
+ 17 14895
+ 14874 25
= 15383 15384
spec 9344 14854 9345
spec 15385 15339 15386
subst 15354 15356 15254 15382 15387
refl 15350
law 15389
subst 15353 15349 15254 15388 15390
+ 17 14888
+ 1069 25
= 15392 15393
spec 9344 64 9345
spec 15394 15340 15395
subst 15348 15350 15255 15391 15396
+ 929 15332
+ 5 15398
+ 3296 15335
+ 17 15400
= 15401 25
= 15400 1
+ 929 15331
+ 64 15404
+ 3296 15334
+ 1069 15406
= 15407 14888
= 15406 1
+ 929 15035
+ 14854 15410
+ 3296 15037
+ 14874 15412
= 15413 14895
= 15412 1
+ 929 14856
+ 3938 15416
+ 3296 14876
+ 3837 15418
= 15419 14902
spec 14928 14856 14929
refl 15417
law 15422
subst 15420 15416 15338 15421 15423
+ 3296 14902
+ 3837 14926
= 15425 15426
+ 3593 8
+ 3593 1
+ 5 15429
= 15428 15430
all 15431
spec 34 929 1967
spec 15432 3938 15433
spec 15427 14856 15434
subst 15415 15417 15339 15424 15435
refl 15411
law 15437
subst 15414 15410 15339 15436 15438
+ 3296 14895
+ 14874 14926
= 15440 15441
spec 15432 14854 15433
spec 15442 15035 15443
subst 15409 15411 15340 15439 15444
refl 15405
law 15446
subst 15408 15404 15340 15445 15447
+ 3296 14888
+ 1069 14926
= 15449 15450
spec 15432 64 15433
spec 15451 15331 15452
subst 15403 15405 15341 15448 15453
refl 15399
law 15455
subst 15402 15398 15341 15454 15456
+ 15257 1
+ 17 14926
= 15458 15459
spec 9360 929 9361
spec 15460 15332 15461
subst 15337 15399 15342 15457 15462
subst 15337 15342 15255 15397 15463
* 51 14912
* 15324 14912
+ 15465 15466
* 51 15257
* 15327 15257
+ 15468 15469
= 15470 1
+ 14912 15466
+ 15257 15469
= 15473 15458
= 15469 1
+ 14854 14856
+ 15211 15476
+ 14874 14876
+ 15213 15478
= 15479 1
+ 3938 15476
+ 64 15481
+ 3837 15478
+ 1069 15483
= 15484 14888
+ 3837 14895
+ 14874 14902
= 15486 15487
+ 14967 1
+ 5 15489
= 14970 15490
all 15491
spec 34 3938 1967
spec 15492 14854 15493
spec 15488 14856 15494
refl 15482
law 15496
subst 15485 15481 15331 15495 15497
spec 15216 15476 15217
subst 15480 15482 15332 15498 15499
* 3324 14912
+ 15221 15501
* 5 15257
* 3551 15257
+ 15503 15504
= 15505 1
+ 15211 15501
+ 15213 15504
= 15508 15214
= 15504 1
* 3324 5
* 3324 929
+ 15511 15512
* 3551 17
* 3551 3296
+ 15514 15515
= 15516 1
+ 14854 15512
+ 14874 15515
= 15519 14895
= 15515 1
* 127 929
* 1 15522
* 142 3296
* 5 15524
= 15525 59
= 15524 1
* 378 127
* 751 142
= 15529 3858
refl 15528
law 15531
subst 15530 378 929 3947 15532
= 1 15529
* 142 268
= 3925 15535
spec 3871 17 3872
spec 15536 127 15537
subst 15534 15528 15522 15538 15532
subst 15527 15528 15089 15533 15539
subst 15527 15089 14855 15094 15540
refl 15523
law 15542
subst 15526 15522 14855 15541 15543
spec 3954 929 3956
subst 15521 15523 14856 15544 15545
refl 15518
law 15547
subst 15520 15512 14856 15546 15548
+ 1 15515
= 15516 15550
= 15514 1
* 1 163
* 5 161
= 15554 59
refl 15553
law 15556
subst 15555 163 2846 3861 15557
spec 3954 5 3956
subst 15552 15553 14854 15558 15559
refl 15513
law 15561
subst 15551 15511 14854 15560 15562
subst 15517 15518 15476 15549 15563
* 3551 25
+ 15514 3952
= 15565 15566
* 1787 8
* 1787 5
* 1787 1
+ 15569 15570
= 15568 15571
all 15572
spec 74 3324 1967
spec 15573 5 15574
spec 15567 929 15575
subst 15510 15513 15476 15564 15576
refl 15507
law 15578
subst 15509 15501 15476 15577 15579
+ 1 15504
= 15505 15581
refl 15502
law 15583
subst 15582 15221 15211 15226 15584
subst 15506 15507 15477 15580 15585
* 15327 1
+ 59 3952
= 15587 15588
spec 79 3324 14340
spec 15589 14912 15590
subst 15475 15502 15477 15586 15591
subst 15475 15477 15332 15500 15592
refl 15472
law 15594
subst 15474 15466 15332 15593 15595
+ 1 15469
= 15470 15597
= 15468 1
* 51 929
+ 8373 15600
* 51 3296
+ 8384 15602
= 15603 1
+ 5 15600
+ 17 15602
= 15606 25
spec 56 929 1967
refl 15605
law 15609
subst 15607 15600 929 15608 15610
+ 1 15602
= 15603 15612
refl 15601
law 15614
subst 15613 8373 5 8733 15615
subst 15604 15605 14912 15611 15616
* 51 25
+ 8384 55
= 15618 15619
spec 9082 5 9083
spec 15620 929 15621
subst 15599 15601 14912 15617 15622
refl 15467
law 15624
subst 15598 15465 14912 15623 15625
subst 15471 15472 15333 15596 15626
* 15328 1
+ 55 15587
= 15628 15629
spec 8745 15324 8746
spec 15630 14912 15631
subst 15330 15467 15333 15627 15632
subst 15330 15333 15255 15464 15633
* 15325 475
* 15328 752
= 15636 15628
refl 15635
law 15638
subst 15637 475 14912 15233 15639
* 1 752
= 14851 15641
= 696 1
+ 15324 51
+ 15327 51
= 15645 1
+ 51 3324
+ 1 15647
+ 5 246
= 15649 9023
spec 34 1 1967
spec 33 51 15651
spec 15650 3324 15652
+ 3324 51
+ 1 15654
+ 3551 51
+ 5 15656
= 15657 8
+ 3551 1
+ 1 3551
= 15659 15660
spec 15 3324 1967
spec 15661 51 15662
refl 15655
law 15664
subst 15658 15654 15647 15663 15665
+ 15327 1
+ 5 15659
= 15667 15668
spec 22 3324 14219
spec 15669 51 15670
subst 15646 15655 15648 15666 15671
subst 15646 15648 15325 15653 15672
s 15324
= 1 15645
+ 15324 0
s 15676
+ 15327 0
s 15678
= 15679 208
add0 15324
law 15681
refl 15677
law 15683
subst 15680 15676 15324 15682 15684
addS 15324 0
law 15686
subst 15646 15677 15674 15685 15687
refl 15644
law 15689
subst 15675 15644 15674 15688 15690
= 696 208
= 598 1
* 8717 1
* 8719 5
= 15695 1
+ 55 268
+ 8373 761
= 15698 1
+ 1 268
+ 5 761
= 15701 8
refl 15700
law 15703
subst 15702 268 3324 3961 15704
+ 1 761
= 15698 15706
refl 15697
law 15708
subst 15707 55 1 8429 15709
subst 15699 15700 15324 15705 15710
spec 8740 1 8747
subst 15696 15697 15324 15711 15712
= 598 64
refl 318
law 15715
subst 15714 313 8717 8770 15716
subst 15693 15694 15324 15713 15717
refl 474
law 15719
subst 15692 318 15324 15718 15720
subst 15643 15674 15644 15691 15721
subst 15643 15644 15325 15673 15722
refl 476
law 15724
subst 15642 474 15325 15723 15725
subst 15323 15635 15326 15640 15726
subst 15323 15326 15255 15634 15727
refl 477
law 15729
subst 15322 476 15255 15728 15730
subst 14853 15256 14862 15321 15731
subst 14853 14862 481 15251 15732
gen 15733
gen 15734
gen 15735
gen 15736
mp 486 14850 15737
intro 15738
imp 453 13682
all 15740
imp 15741 89
all 15742
imp 15743 89
imp 219 15744
all 15745
spec 15745 1 1967
mp 107 15747 8485
intro 15748
imp 317 13682
all 15750
imp 15751 89
all 15752
imp 15753 89
imp 409 15754
imp 15745 15755
all 15756
imp 2137 464
all 15758
imp 15759 89
all 15760
imp 15761 89
imp 112 15762
ind 15745
s 11755
* 15765 1
* 333 0
s 15767
= 15766 15768
imp 15769 89
all 15770
imp 15771 89
imp 2137 15772
all 15773
spec 15760 0 1967
imp 112 201
imp 9738 15776
spec 2990 0 2991
spec 15777 1 15778
mp 2137 15779 1967
mp 112 15780 5008
mp 195 9631 15781
intro 15782
dne 15783
intro 15784
gen 15785
mp 15774 15775 15786
intro 15787
intro 15788
mp 15763 15764 15789
spec 12932 5 12933
mp 117 15791 12935
mp 409 15792 1967
mp 219 1967 15793
* 10479 17
s 15795
= 13690 15796
imp 15797 89
all 15798
imp 15799 89
imp 2340 15800
all 15801
imp 15802 89
all 15803
imp 15804 89
* 414 5
= 15806 13869
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
* 544 5
= 15813 13880
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 786 15820
imp 7900 15821
imp 12556 15822
imp 4204 15823
imp 11750 2582
imp 259 15825
all 15826
* 715 5
s 13912
= 15828 15829
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 409 15836
imp 4134 15837
imp 15827 15838
imp 4233 15839
all 15840
imp 393 2597
imp 259 15842
all 15843
* 1994 5
* 1043 1
s 15846
= 15845 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 409 15854
imp 405 15855
imp 15844 15856
imp 4271 15857
all 15858
all 15859
spec 430 127 1967
spec 15860 17 15861
spec 15841 17 15862
spec 15824 5 15863
mp 389 15864 1967
mp 401 15865 1967
mp 2080 15866 2082
mp 4557 15867 1967
* 13998 17
s 15869
= 14024 15870
imp 15871 89
all 15872
imp 15873 89
imp 2416 15874
all 15875
imp 15876 89
all 15877
imp 15878 89
* 2344 1
* 12821 17
s 15881
= 15880 15882
imp 15883 89
all 15884
imp 15885 89
imp 2971 15886
all 15887
imp 15888 89
all 15889
imp 15890 89
* 142 15870
+ 15892 17
* 13998 15893
s 15894
= 14024 15895
imp 15896 89
all 15897
imp 15898 89
imp 2416 15899
all 15900
* 17 13869
+ 15902 1
spec 15889 15903 1967
* 1994 1
= 15905 5
imp 15906 89
all 15907
imp 15908 89
s 14100
* 13739 15910
* 127 15910
+ 15912 5
* 10479 15913
s 15914
= 1 15895
* 13998 1
s 15917
* 142 15918
+ 15919 1
* 13998 15920
s 15921
* 14000 15918
= 15922 15923
* 12821 1
s 15925
* 5 15926
+ 15927 1
* 12821 15928
s 15929
* 12821 5
s 15931
* 15932 15926
= 15930 15933
all 15934
spec 441 10479 1967
spec 15935 127 15936
spec 15924 5 15937
refl 15915
law 15939
subst 15916 15915 15911 15938 15940
imp 3198 89
* 14000 15870
= 14024 15943
imp 15944 89
all 15945
imp 15946 89
* 12821 394
s 15948
= 15905 15949
imp 15950 89
all 15951
imp 15952 89
* 15949 5
= 15905 15954
imp 15955 89
all 15956
imp 15957 89
imp 15953 15958
= 13957 17
imp 15960 89
all 15961
imp 15962 89
= 13957 69
imp 15964 89
all 15965
imp 15966 89
imp 15963 15967
all 15968
* 208 542
s 15970
spec 279 15971 1967
spec 15969 13739 15972
spec 15959 15910 15973
= 15880 15949
imp 15975 89
all 15976
imp 15977 89
imp 2492 15978
spec 15979 1 1967
spec 224 142 8127
spec 281 142 4144
mp 2416 15982 1967
mp 12018 15981 15983
mp 15942 15984 1967
mp 760 15980 15985
mp 14028 15974 15986
mp 15947 1967 15987
intro 15988
* 12821 127
s 15990
* 15949 15991
= 15880 15992
imp 15993 89
all 15994
imp 15995 89
subst 1205 1 142 1967 5078
* 2341 720
s 15998
* 15999 1
= 16000 5
imp 16001 89
all 16002
imp 16003 89
* 15910 13739
= 1 15943
* 14000 1
* 1 14000
= 16007 16008
spec 66 13739 1967
spec 16009 15910 16010
refl 15911
law 16012
subst 16006 15911 16005 16011 16013
* 593 549
s 16015
* 16016 1
= 16017 15870
imp 16018 89
all 16019
imp 16020 89
= 16000 15991
imp 16022 89
all 16023
imp 16024 89
* 15991 5
= 16000 16026
imp 16027 89
all 16028
imp 16029 89
imp 16025 16030
* 2417 896
s 16032
* 16033 1
= 16034 17
imp 16035 89
all 16036
imp 16037 89
= 16034 69
imp 16039 89
all 16040
imp 16041 89
imp 16038 16042
all 16043
* 591 542
s 16045
spec 279 16046 1967
spec 16044 15910 16047
spec 16031 13739 16048
* 16046 17
= 16050 15910
spec 16019 17 1967
mp 16051 16052 1967
intro 16053
mp 16021 16049 16054
subst 16004 16005 15911 16014 16055
subst 15996 142 1 15997 16056
mp 15947 1967 16057
intro 16058
mp 15942 15989 16059
intro 16060
dne 16061
subst 15909 15911 15915 15941 16062
intro 16063
gen 16064
mp 15901 15904 16065
intro 16066
mp 15891 1967 16067
intro 16068
gen 16069
mp 15809 1967 16070
intro 16071
dne 16072
mp 15879 1967 16073
intro 16074
gen 16075
mp 15812 15868 16076
intro 16077
dne 16078
mp 15805 1967 16079
intro 16080
gen 16081
mp 15743 15794 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
mp 15757 15790 16088
mp 15746 15749 16089
intro 16090
intro 16091
gen 16092
gen 16093
mp 473 15739 16094
intro 16095
* 17 8538
+ 16097 5
* 127 16098
s 16099
= 16100 1
* 5 1361
* 1 16102
+ 3236 1069
+ 16103 16104
+ 51 16105
s 378
* 16107 8538
= 1 16108
= 16108 1
+ 51 1069
+ 51 3236
* 16111 16112
+ 51 929
* 16114 8572
= 16115 1
+ 16103 1069
+ 16112 16117
* 5 14855
+ 16119 929
+ 8572 16120
= 16121 1
+ 3236 16117
+ 51 16123
+ 2846 16120
+ 51 16125
= 16126 246
+ 16119 1
+ 2846 16128
+ 2846 1
+ 16119 16130
= 16129 16131
+ 945 8
+ 5 8576
= 16133 16134
all 16135
spec 34 3236 1967
spec 16136 16103 16137
spec 16132 1069 16138
refl 16124
law 16140
subst 16127 16123 16105 16139 16141
+ 8572 1
+ 51 16130
= 16143 16144
spec 9025 3236 9026
spec 16145 16117 16146
subst 16122 16124 16106 16142 16147
* 51 16112
* 1069 16112
+ 16149 16150
* 51 8572
* 929 8572
+ 16152 16153
= 16154 1
+ 16112 16150
+ 8572 16153
= 16157 16143
= 16153 1
+ 1069 16103
+ 1 929
= 930 16161
spec 15 1069 1967
spec 16162 16103 16163
* 1069 3236
+ 15152 16165
* 929 51
* 929 2846
+ 16167 16168
= 16169 1
+ 1069 16165
+ 929 16168
= 16172 930
= 16168 1
* 1 1361
* 5 16175
* 5 7732
* 17 16177
= 16178 1
* 64 1361
spec 15161 1361 15162
* 59 1361
* 69 7732
* 1 7732
= 16183 16184
refl 16182
law 16186
subst 16185 59 64 3239 16187
= 1 16183
spec 3852 1 3853
spec 84 1361 16190
subst 16189 16182 16176 16191 16187
subst 16179 16182 16180 16188 16192
subst 16179 16180 16103 16181 16193
* 17 3236
* 5 16195
* 127 2846
* 17 16197
= 16198 70
= 16197 1
* 3236 17
spec 3984 17 3985
* 70 17
* 163 127
= 16204 3324
refl 16203
law 16206
subst 16205 70 3236 3446 16207
= 1 16204
spec 3851 17 3995
subst 16209 16203 16195 16210 16207
subst 16200 16203 16201 16208 16211
subst 16200 16201 16175 16202 16212
refl 16196
law 16214
subst 16199 16195 16175 16213 16215
spec 5693 3236 5694
subst 16174 16196 16176 16216 16217
subst 16174 16176 16103 16194 16218
refl 16171
law 16220
subst 16173 16165 16103 16219 16221
+ 1 16168
= 16169 16223
spec 53 1069 1967
refl 16166
law 16226
subst 16224 15152 1069 16225 16227
subst 16170 16171 16160 16222 16228
* 929 246
+ 16167 3977
= 16230 16231
* 3296 8
+ 3839 4005
= 16233 16234
all 16235
spec 74 1069 1967
spec 16236 51 16237
spec 16232 3236 16238
subst 16159 16166 16160 16229 16239
subst 16159 16160 16117 16164 16240
refl 16156
law 16242
subst 16158 16150 16117 16241 16243
+ 1 16153
= 16154 16245
= 16152 1
* 51 3236
+ 1233 16248
* 51 2846
+ 1233 16250
= 16251 1
+ 51 16248
+ 51 16250
= 16254 246
spec 56 3236 1967
refl 16253
law 16257
subst 16255 16248 3236 16256 16258
+ 1 16250
= 16251 16260
refl 16249
law 16262
subst 16261 1233 51 9073 16263
subst 16252 16253 16112 16259 16264
spec 9078 3236 9084
subst 16247 16249 16112 16265 16266
refl 16151
law 16268
subst 16246 16149 16112 16267 16269
subst 16155 16156 16118 16244 16270
* 16114 1
+ 55 3977
= 16272 16273
spec 8745 1069 8746
spec 16274 16112 16275
subst 16116 16151 16118 16271 16276
subst 16116 16118 16106 16148 16277
* 16111 432
* 16114 8538
= 16280 16272
= 8538 1
+ 3236 51
+ 1 2846
= 16130 16284
spec 15 3236 1967
spec 16285 51 16286
s 3236
= 1 8575
= 8575 1
+ 3236 0
s 16291
= 8591 208
add0 3236
law 16294
refl 16292
law 16296
subst 16293 16291 3236 16295 16297
addS 3236 0
law 16299
subst 16290 16292 16288 16298 16300
refl 16283
law 16302
subst 16289 16283 16288 16301 16303
= 8538 208
refl 432
law 16306
subst 16305 70 3236 3446 16307
subst 16282 16288 16283 16304 16308
subst 16282 16283 16112 16287 16309
refl 16279
law 16311
subst 16281 432 16112 16310 16312
* 1 8538
= 16108 16314
= 16107 1
+ 1069 51
spec 16162 51 16163
+ 929 51
= 1 16319
= 16319 1
+ 1069 0
s 16322
+ 929 0
s 16324
= 16325 208
add0 1069
law 16327
refl 16323
law 16329
subst 16326 16322 1069 16328 16330
addS 1069 0
law 16332
subst 16321 16323 1070 16331 16333
refl 16317
law 16335
subst 16320 16317 1070 16334 16336
= 16107 208
refl 437
law 16339
subst 16338 69 1069 3327 16340
subst 16316 1070 16317 16337 16341
subst 16316 16317 16111 16318 16342
refl 438
law 16344
subst 16315 437 16111 16343 16345
subst 16110 16279 16113 16313 16346
subst 16110 16113 16106 16278 16347
subst 16109 438 16106 16348 16345
+ 16105 51
+ 2846 929
+ 16119 16351
+ 16352 51
= 16353 1
+ 51 16104
+ 16103 16355
+ 16119 246
+ 51 16128
= 16357 16358
* 17 14875
+ 16360 8
+ 16360 1
+ 5 16362
= 16361 16363
all 16364
spec 34 16103 1967
spec 16365 51 16366
spec 16359 16104 16367
+ 16104 51
+ 16103 16369
+ 16351 51
+ 16119 16371
= 16372 16128
= 16371 1
+ 3236 16111
+ 2846 246
= 16376 16144
spec 16136 51 16137
spec 16377 1069 16378
+ 3236 16317
+ 2846 16319
= 16381 16130
refl 16380
law 16383
subst 16382 16317 16111 16318 16384
+ 16351 1
+ 2846 930
= 16386 16387
+ 945 5
+ 16389 1
= 16390 16133
all 16391
spec 23 3236 1967
spec 16392 1069 16393
spec 16388 51 16394
subst 16374 16380 16375 16385 16395
subst 16374 16375 16355 16379 16396
refl 16370
law 16398
subst 16373 16369 16355 16397 16399
+ 16352 1
+ 16119 16386
= 16401 16402
+ 16360 5
+ 16404 1
= 16405 16361
all 16406
spec 23 16103 1967
spec 16407 16104 16408
spec 16403 51 16409
subst 16354 16370 16356 16400 16410
subst 16354 16356 16106 16368 16411
s 16105
= 1 16353
+ 16105 0
s 16415
+ 16352 0
s 16417
= 16418 208
add0 16105
law 16420
refl 16416
law 16422
subst 16419 16415 16105 16421 16423
addS 16105 0
law 16425
subst 16354 16416 16413 16424 16426
refl 16350
law 16428
subst 16414 16350 16413 16427 16429
= 16100 208
= 16099 1
* 1 1069
+ 16433 5
+ 1 16434
* 17 16435
* 5 929
+ 16437 17
+ 5 16438
* 127 16439
= 16440 1
* 17 16434
+ 70 16442
* 127 16438
+ 163 16444
= 16445 1
+ 3236 16442
+ 2846 16444
= 16448 16130
= 16444 1
* 17 16433
+ 16451 69
* 127 16437
+ 16453 378
= 16454 1
+ 16103 69
+ 16119 378
= 16457 16128
refl 16456
law 16459
subst 16458 69 1069 3327 16460
+ 1 378
= 16454 16462
= 16453 1
* 17 1069
* 1 16465
* 5 15522
= 16467 59
= 15522 1
* 1069 17
spec 5693 17 5694
* 69 17
= 15528 3324
refl 16472
law 16474
subst 16473 69 1069 3327 16475
= 1 15528
spec 5703 17 5704
subst 16477 16472 16465 16478 16475
subst 16469 16472 16470 16476 16479
subst 16469 16470 16102 16471 16480
refl 16466
law 16482
subst 16468 16465 16102 16481 16483
* 3236 1069
spec 3984 1069 3985
* 70 1069
* 163 929
= 16488 3938
refl 16487
law 16490
subst 16489 70 3236 3446 16491
= 1 16488
spec 3851 1069 3995
subst 16493 16487 16451 16494 16491
subst 16464 16487 16485 16492 16495
subst 16464 16485 16466 16486 16496
subst 16464 16466 16103 16484 16497
refl 16452
law 16499
subst 16463 16451 16103 16498 16500
subst 16455 16456 16117 16461 16501
+ 16437 1
* 127 16503
+ 16453 268
= 16504 16505
spec 15067 16433 15068
spec 16506 5 16507
subst 16450 16452 16117 16502 16508
refl 16447
law 16510
subst 16449 16442 16117 16509 16511
+ 1 16444
= 16445 16513
refl 16443
law 16515
subst 16514 70 3236 3446 16516
subst 16446 16447 16123 16512 16517
spec 15067 1 15068
spec 14283 16434 16519
subst 16441 16443 16123 16518 16520
subst 16441 16123 16105 16139 16521
= 16099 268
= 16098 1
+ 16434 1
+ 16438 5
= 16526 1
+ 16433 13
+ 16437 8
+ 5 16503
= 16529 16530
* 17 3296
+ 16532 8
+ 16532 1
+ 5 16534
= 16533 16535
all 16536
spec 34 16433 1967
spec 16537 1 16538
spec 16531 5 16539
+ 16433 8
+ 16437 18
= 16542 16503
refl 16541
law 16544
subst 16543 8 13 6409 16545
+ 16438 1
+ 16437 25
= 16547 16548
+ 16532 5
+ 16550 1
= 16551 16533
all 16552
spec 23 16433 1967
spec 16553 5 16554
spec 16549 1 16555
subst 16527 16541 16528 16546 16556
subst 16527 16528 16435 16540 16557
= 16098 13
= 16097 1
* 5 16112
* 17 8572
= 16562 1
+ 5 16433
spec 4669 16433 4670
* 5 3236
+ 9041 16566
* 17 2846
+ 3359 16568
= 16569 1
+ 5 16566
+ 17 16568
= 16572 25
= 16568 1
* 64 17
spec 15161 17 15162
* 59 17
* 69 127
= 16578 3324
refl 16577
law 16580
subst 16579 59 64 3239 16581
= 1 16578
spec 84 17 16190
subst 16583 16577 16566 16584 16581
subst 16574 16577 16575 16582 16585
subst 16574 16575 16433 16576 16586
refl 16571
law 16588
subst 16573 16566 16433 16587 16589
+ 1 16568
= 16569 16591
refl 16567
law 16593
subst 16592 9041 5 7715 16594
subst 16570 16571 16564 16590 16595
spec 14299 3236 14300
subst 16563 16567 16564 16596 16597
subst 16563 16564 16434 16565 16598
= 16097 70
refl 433
law 16601
subst 16600 432 16112 16310 16602
subst 16560 16561 16434 16599 16603
refl 434
law 16605
subst 16559 433 16434 16604 16606
subst 16524 16525 16435 16558 16607
refl 435
law 16609
subst 16523 434 16435 16608 16610
subst 16432 16436 16105 16522 16611
refl 436
law 16613
subst 16431 435 16105 16612 16614
subst 16101 16413 16350 16430 16615
subst 16101 16350 16106 16412 16616
subst 16101 16106 438 16349 16617
gen 16618
gen 16619
gen 16620
mp 442 16096 16621
intro 16622
* 878 5
* 16046 1
s 16625
= 16624 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
= 58 394
imp 16634 89
all 16635
spec 12555 208 1967
spec 250 1 1967
mp 250 16637 16638
spec 4151 127 4152
+ 208 5
= 16641 17
spec 451 5 1967
+ 6 17
= 16644 1
+ 51 13
+ 183 5
= 1 16647
= 16647 1
+ 9448 5
= 16650 1
+ 51 18
= 16652 246
refl 9023
law 16654
subst 16653 8 13 6409 16655
spec 9462 1 9463
subst 16651 9023 16646 16656 16657
= 16647 13
refl 7
law 16660
subst 16659 6 8741 9518 16661
subst 16649 9022 16646 16658 16662
subst 16648 7 16646 16663 16661
+ 246 5
spec 9024 5 9027
= 16644 42
refl 16641
law 16668
subst 16667 208 246 8436 16669
subst 16645 16665 16646 16666 16670
subst 16645 16646 7 16664 16671
subst 16645 7 17 1967 16672
mp 16642 16643 16673
intro 16674
mp 453 16640 16675
mp 7799 16676 1967
mp 786 16639 16677
* 2040 5
s 16017
= 16679 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
* 878 1
* 877 877
* 877 16689
s 16690
= 16688 16691
imp 16692 89
all 16693
= 246 877
imp 16695 89
all 16696
imp 16697 89
spec 376 410 1967
= 246 598
imp 16700 89
all 16701
imp 16702 89
imp 259 16703
imp 11708 16704
spec 266 183 1967
spec 16705 394 16706
mp 11704 16707 13847
mp 4233 16708 1967
mp 16698 16699 16709
* 10464 5
s 16000
= 16711 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
* 591 2039
* 8066 16720
+ 16721 5
* 2040 16722
= 16723 16680
imp 16724 89
all 16725
imp 16726 89
* 313 877
* 6980 16728
+ 16729 1
spec 16717 16730 1967
* 878 16730
* 16046 16729
s 16733
= 16732 16734
spec 16725 16729 1967
= 16723 1
* 878 16729
+ 16738 16688
* 2040 16721
+ 16740 16679
= 16741 1
+ 16738 16691
* 2039 2039
* 2039 16744
s 16745
+ 16740 16746
= 16747 1
* 543 16729
s 16749
+ 16738 16750
* 913 16721
s 16752
+ 16740 16753
= 16754 1
+ 878 543
* 16756 16729
s 16757
+ 2040 913
* 16759 16721
s 16760
* 1 16721
s 16762
= 16761 16763
= 1 16016
= 16016 1
+ 313 183
* 16767 542
s 16768
+ 591 313
* 16770 549
s 16771
= 16772 1
+ 877 543
s 16774
= 1 16759
+ 2040 1
+ 2039 1
s 16778
= 16777 16779
spec 11 877 1967
spec 16780 543 16781
refl 16756
law 16783
subst 16776 16756 16775 16782 16784
= 16772 208
* 16770 1
+ 601 318
= 16787 16788
+ 593 5
* 16790 1
+ 13134 59
= 16791 16792
all 16793
spec 80 313 1967
spec 16794 183 16795
spec 16789 542 16796
refl 16769
law 16798
subst 16786 16768 16774 16797 16799
subst 16773 16775 16756 16785 16800
s 5565
= 16016 16802
+ 313 17
s 16804
= 1 16770
addS 313 17
law 16807
refl 16767
law 16809
subst 16806 16767 16805 16808 16810
= 593 208
+ 591 127
= 1 16813
refl 16804
law 16815
subst 16814 16804 142 1967 16816
refl 591
law 16818
subst 16812 142 16804 16817 16819
subst 14427 16805 16767 16811 16820
refl 16046
law 16822
subst 16803 591 16767 16821 16823
subst 16766 16769 16756 16801 16824
subst 16765 16046 16756 16825 16823
refl 16758
law 16827
subst 16764 16756 16046 16826 16828
+ 16738 16749
s 16830
+ 16740 16752
s 16832
= 16833 208
= 1 16760
* 16759 1
* 2040 1
* 913 1
+ 16837 16838
= 16836 16839
+ 10464 5
* 16841 1
* 10464 1
+ 16843 59
= 16842 16844
all 16845
spec 80 878 1967
spec 16846 543 16847
spec 16840 16729 16848
refl 16757
law 16850
subst 16835 16757 16830 16849 16851
refl 16831
law 16853
subst 16834 16830 16757 16852 16854
addS 16738 16749
law 16856
subst 16755 16831 16758 16855 16857
subst 16755 16758 16734 16829 16858
+ 16740 208
= 16747 16860
= 1 16752
= 16752 1
* 183 6980
* 542 16728
* 16864 16865
* 549 16720
* 1 16867
= 16868 16745
* 313 8066
= 1 16870
= 16870 1
* 313 11767
* 591 8057
= 16874 601
refl 16873
law 16876
subst 16875 11767 542 1967 16877
+ 16437 2846
+ 1069 16879
+ 5 16880
= 1 16874
= 16874 1
+ 5 1069
* 8717 16884
* 8719 14857
= 16886 1
+ 16884 16879
+ 14857 1
+ 17 930
= 16889 16890
spec 9360 1069 9361
spec 16891 16879 16892
* 51 16884
* 127 16884
+ 16894 16895
* 51 14857
* 142 14857
+ 16897 16898
= 16899 1
+ 16884 16895
+ 14857 16898
= 16902 16889
= 16898 1
+ 2846 16437
spec 8578 16437 8579
* 127 1069
+ 163 16907
* 142 929
+ 161 16909
= 16910 1
+ 2846 16907
+ 945 16909
= 16913 8576
= 16909 1
* 5 378
* 17 751
= 16917 70
refl 16916
law 16919
subst 16918 378 929 3947 16920
* 2846 17
spec 3848 17 3854
* 163 17
* 161 127
= 16925 3324
refl 16924
law 16927
subst 16926 163 2846 3861 16928
= 1 16925
spec 3867 17 3873
subst 16930 16924 16907 16931 16928
subst 16915 16924 16922 16929 16932
subst 16915 16922 16916 16923 16933
subst 16915 16916 16437 16921 16934
refl 16912
law 16936
subst 16914 16907 16437 16935 16937
+ 1 16909
= 16910 16939
refl 16908
law 16941
subst 16940 163 2846 3861 16942
subst 16911 16912 16905 16938 16943
* 142 25
+ 161 1620
= 16945 16946
* 394 8
+ 1586 1588
= 16948 16949
all 16950
spec 74 127 1967
spec 16951 5 16952
spec 16947 1069 16953
subst 16904 16908 16905 16944 16954
subst 16904 16905 16879 16906 16955
refl 16901
law 16957
subst 16903 16895 16879 16956 16958
+ 1 16898
= 16899 16960
= 16897 1
* 51 1069
+ 8373 16963
+ 8384 15600
= 16965 1
+ 5 16963
+ 17 15600
= 16968 25
spec 56 1069 1967
refl 16967
law 16971
subst 16969 16963 1069 16970 16972
+ 1 15600
= 16965 16974
refl 16964
law 16976
subst 16975 8373 5 8733 16977
subst 16966 16967 16884 16973 16978
spec 15620 1069 15621
subst 16962 16964 16884 16979 16980
refl 16896
law 16982
subst 16961 16894 16884 16981 16983
subst 16900 16901 16888 16959 16984
spec 8740 16884 8747
subst 16887 16896 16888 16985 16986
subst 16887 16888 16881 16893 16987
* 8717 11767
* 8719 8057
= 16990 8738
= 8057 1
* 9448 5
* 8717 17
= 16994 1
+ 8373 69
+ 8384 378
= 16997 1
+ 5 69
+ 17 378
= 17000 25
refl 16999
law 17002
subst 17001 69 1069 3327 17003
= 16997 16462
refl 16996
law 17006
subst 17005 8373 5 8733 17007
subst 16998 16999 16884 17004 17008
= 15694 15697
spec 8745 17 8746
spec 17010 5 17011
subst 16995 16996 16884 17009 17012
= 8057 3236
= 313 1
spec 5972 51 5973
= 1 8752
= 8752 1
= 8757 208
add0 17
law 17020
refl 9507
law 17022
subst 17019 9506 17 17021 17023
addS 17 0
law 17025
subst 17018 9507 183 17024 17026
refl 9349
law 17028
subst 17017 9349 183 17027 17029
subst 17015 9349 9448 17016 17030
refl 11767
law 17032
subst 17014 183 9448 17031 17033
subst 16992 16993 16884 17013 17034
refl 16989
law 17036
subst 16991 11767 16884 17035 17037
* 1 8057
= 16874 17039
subst 17040 313 8717 8770 16877
subst 16883 16989 16885 17038 17041
subst 16883 16885 16881 16988 17042
subst 16882 16873 16881 17043 16877
* 9448 8714
+ 17 945
* 8717 17046
= 17047 1
+ 1069 16437
+ 8714 17049
+ 929 16532
+ 17046 17051
= 17052 1
+ 2846 17049
+ 5 17054
+ 945 17051
+ 17 17056
= 17057 25
= 17056 1
+ 1069 16905
+ 945 16532
+ 929 17061
= 17062 930
refl 17060
law 17064
subst 17063 16905 16879 16906 17065
+ 945 930
+ 929 8576
= 17067 17068
+ 3509 8
+ 3509 1
+ 5 17071
= 17070 17072
all 17073
spec 34 2846 1967
spec 17074 1069 17075
spec 17069 16437 17076
subst 17059 17060 16880 17066 17077
refl 17055
law 17079
subst 17058 17054 16880 17078 17080
+ 17046 1
+ 17 8576
= 17082 17083
spec 9360 2846 9361
spec 17084 17049 17085
subst 17053 17055 16881 17081 17086
* 51 8714
* 17 8714
+ 17088 17089
* 51 17046
* 127 17046
+ 17091 17092
= 17093 1
+ 8714 17089
+ 17046 17092
= 17096 17082
= 17092 1
+ 69 16568
* 127 945
+ 378 17100
= 17101 1
+ 1069 16568
+ 929 17100
= 17104 930
= 17100 1
* 1069 127
spec 5693 127 5694
* 378 142
= 17109 3858
refl 16578
law 17111
subst 17110 69 1069 3327 17112
= 1 17109
spec 5703 127 5704
subst 17114 16578 16568 17115 17112
subst 17106 16578 17107 17113 17116
subst 17106 17107 16437 17108 17117
refl 17103
law 17119
subst 17105 16568 16437 17118 17120
+ 1 17100
= 17101 17122
refl 17099
law 17124
subst 17123 69 1069 3327 17125
subst 17102 17103 17049 17121 17126
* 127 25
+ 378 268
= 17128 17129
spec 15067 5 15068
spec 17130 2846 17131
subst 17098 17099 17049 17127 17132
refl 17095
law 17134
subst 17097 17089 17049 17133 17135
+ 1 17092
= 17093 17137
= 17091 1
+ 8373 16250
* 51 945
+ 8384 17141
= 17142 1
+ 5 16250
+ 17 17141
= 17145 25
spec 56 2846 1967
refl 17144
law 17148
subst 17146 16250 2846 17147 17149
+ 1 17141
= 17142 17151
refl 17140
law 17153
subst 17152 8373 5 8733 17154
subst 17143 17144 8714 17150 17155
spec 15620 2846 15621
subst 17139 17140 8714 17156 17157
refl 17090
law 17159
subst 17138 17088 8714 17158 17160
subst 17094 17095 17050 17136 17161
spec 17010 8714 17011
subst 17048 17090 17050 17162 17163
subst 17048 17050 16881 17087 17164
* 9448 6980
* 8717 8066
= 17167 15694
refl 17166
law 17169
subst 17168 6980 8714 8774 17170
* 1 8066
= 16870 17172
refl 16864
law 17174
subst 17173 183 9448 17031 17175
subst 16872 17166 17045 17171 17176
subst 16872 17045 16881 17165 17177
subst 16872 16881 16873 17044 17178
subst 16872 16873 877 16878 17179
subst 16871 16864 877 17180 17175
* 2039 1
= 17182 16745
= 1 16867
= 16867 1
* 542 313
* 17186 877
* 549 591
* 17188 2039
* 1 2039
= 17189 17190
spec 5566 313 5567
refl 17187
law 17193
subst 17191 17186 877 17192 17194
= 1 17189
* 17188 1
* 549 601
= 17197 17198
spec 5594 313 5595
spec 17199 877 17200
subst 17196 17187 16865 17201 17194
subst 17185 17187 16689 17195 17202
refl 16865
law 17204
subst 17184 16865 16689 17203 17205
refl 16690
law 17207
subst 17183 16689 16865 17206 17208
subst 16869 877 16864 17181 17209
* 8066 1
* 913 17211
* 16870 2484
= 17212 17213
* 2364 59
* 598 2636
= 17215 17216
all 17217
* 7530 59
* 11981 70
= 17219 17220
all 17221
all 17222
spec 384 183 1967
spec 17223 542 17224
spec 17218 6980 17225
spec 17214 16728 17226
subst 16863 16866 16690 17210 17227
refl 16749
law 17229
subst 16862 16749 16690 17228 17230
refl 16743
law 17232
subst 16861 16690 16749 17231 17233
subst 16748 16751 16734 16859 17234
+ 16740 1
= 16741 17236
refl 16739
law 17238
subst 17237 16688 16691 1967 17239
subst 16742 16743 16734 17235 17240
+ 16721 1
* 2040 17242
+ 16740 16837
= 17243 17244
* 10464 8
+ 16711 16843
= 17246 17247
all 17248
spec 74 878 1967
spec 17249 16729 17250
spec 17245 1 17251
subst 16737 16739 16734 17241 17252
mp 16735 16736 17253
intro 17254
mp 16727 16731 17255
intro 17256
mp 16719 1967 17257
intro 17258
gen 17259
mp 16694 16710 17260
intro 17261
dne 17262
mp 16687 1967 17263
intro 17264
gen 17265
mp 16636 16678 17266
intro 17267
dne 17268
mp 16633 1967 17269
intro 17270
gen 17271
mp 408 1967 17272
intro 17273
dne 17274
intro 17275
intro 17276
intro 17277
intro 17278
gen 17279
gen 17280
gen 17281
gen 17282
mp 431 16623 17283
intro 17284
* 751 69
= 17286 1
* 127 83
* 127 69
* 142 17289
= 17290 1
* 127 15160
* 161 163
= 1 17293
spec 3867 70 3873
refl 380
law 17296
subst 17294 380 17292 17295 17297
= 17290 1620
= 17289 1
* 17 163
= 1 17301
= 17301 1
= 17301 70
refl 15160
law 17305
subst 17304 70 3236 3446 17306
subst 17303 16566 16433 16587 17307
subst 17302 15160 16433 17308 17306
* 17 64
= 16907 1
* 1 69
= 16916 59
refl 17312
law 17314
subst 17313 69 1069 3327 17315
* 3236 5
spec 3984 5 3985
* 70 5
= 16924 3236
refl 17319
law 17321
subst 17320 70 3236 3446 17322
= 1 16924
spec 3851 5 3995
subst 17324 17319 17310 17325 17322
subst 17311 17319 17317 17323 17326
subst 17311 17317 17312 17318 17327
subst 17311 17312 16433 17316 17328
= 17289 268
refl 83
law 17331
subst 17330 59 64 3239 17332
subst 17300 17310 16433 17329 17333
subst 17300 16433 15160 17309 17334
refl 17288
law 17336
subst 17299 83 15160 17335 17337
subst 17291 17292 380 17298 17338
spec 15536 59 15537
subst 17287 17288 380 17339 17340
gen 17341
gen 17342
gen 17343
gen 17344
mp 385 17285 17345
intro 17346
* 17 1361
s 17348
= 6967 17349
imp 17350 89
all 17351
imp 17352 89
s 59
* 6 17354
= 17355 371
spec 17351 17354 1967
s 64
* 208 17358
* 1 7508
s 17360
= 17359 17361
* 6 5
s 17363
* 8909 17364
= 17365 1
+ 7508 17360
+ 7508 17367
+ 7508 17368
+ 1 17369
+ 1 17370
+ 1 17371
+ 51 17372
+ 51 17373
* 208 8013
s 17375
* 6 1243
s 17377
= 1 17378
= 17378 1
+ 17373 51
+ 369 370
+ 369 17382
+ 369 17383
+ 5 17384
+ 5 17385
+ 5 17386
+ 51 17387
+ 17388 51
= 17389 1
+ 17372 51
+ 51 17391
+ 17387 51
+ 51 17393
= 17394 246
= 17393 1
+ 51 17371
+ 1 17397
spec 15650 17371 15652
+ 17371 51
+ 1 17400
+ 17386 51
+ 5 17402
= 17403 8
= 17402 1
+ 51 17370
+ 1 17406
spec 15650 17370 15652
+ 17370 51
+ 1 17409
+ 17385 51
+ 5 17411
= 17412 8
= 17411 1
+ 51 17369
+ 1 17415
spec 15650 17369 15652
+ 17369 51
+ 1 17418
+ 17384 51
+ 5 17420
= 17421 8
= 17420 1
+ 51 17368
+ 7508 17424
+ 369 246
= 17426 9146
spec 9137 51 9138
spec 17427 17368 17428
+ 17368 51
+ 7508 17430
+ 17383 51
+ 369 17432
= 17433 1249
= 17432 1
+ 51 17367
+ 7508 17436
spec 17427 17367 17428
+ 17367 51
+ 7508 17439
+ 17382 51
+ 369 17441
= 17442 1249
= 17441 1
+ 51 17360
+ 7508 17445
spec 17427 17360 17428
+ 17360 51
+ 7508 17448
+ 370 51
+ 369 17450
= 17451 1249
+ 370 1
+ 1 370
= 17453 17454
spec 15 17360 1967
spec 17455 51 17456
refl 17449
law 17458
subst 17452 17448 17445 17457 17459
+ 17382 1
+ 369 17453
= 17461 17462
+ 1361 5
+ 17464 1
= 17465 9134
all 17466
spec 23 7508 1967
spec 17467 17360 17468
spec 17463 51 17469
subst 17444 17449 17446 17460 17470
subst 17444 17446 17436 17447 17471
refl 17440
law 17473
subst 17443 17439 17436 17472 17474
+ 17383 1
+ 369 17461
= 17476 17477
spec 17467 17367 17468
spec 17478 51 17479
subst 17435 17440 17437 17475 17480
subst 17435 17437 17424 17438 17481
refl 17431
law 17483
subst 17434 17430 17424 17482 17484
+ 17384 1
+ 369 17476
= 17486 17487
spec 17467 17368 17468
spec 17488 51 17489
subst 17423 17431 17425 17485 17490
subst 17423 17425 17415 17429 17491
refl 17419
law 17493
subst 17422 17418 17415 17492 17494
+ 17385 1
+ 5 17486
= 17496 17497
spec 22 17369 14219
spec 17498 51 17499
subst 17414 17419 17416 17495 17500
subst 17414 17416 17406 17417 17501
refl 17410
law 17503
subst 17413 17409 17406 17502 17504
+ 17386 1
+ 5 17496
= 17506 17507
spec 22 17370 14219
spec 17508 51 17509
subst 17405 17410 17407 17505 17510
subst 17405 17407 17397 17408 17511
refl 17401
law 17513
subst 17404 17400 17397 17512 17514
+ 17387 1
+ 5 17506
= 17516 17517
spec 22 17371 14219
spec 17518 51 17519
subst 17396 17401 17398 17515 17520
subst 17396 17398 17373 17399 17521
refl 17392
law 17523
subst 17395 17391 17373 17522 17524
+ 17388 1
+ 51 17516
= 17526 17527
spec 9025 17372 9026
spec 17528 51 17529
subst 17390 17392 17374 17525 17530
s 17373
= 1 17389
+ 17373 0
s 17534
+ 17388 0
s 17536
= 17537 208
add0 17373
law 17539
refl 17535
law 17541
subst 17538 17534 17373 17540 17542
addS 17373 0
law 17544
subst 17390 17535 17532 17543 17545
refl 17381
law 17547
subst 17533 17381 17532 17546 17548
= 17378 208
= 17377 1
* 246 9016
+ 5 369
+ 5 17553
+ 51 17554
* 8741 17555
= 17556 1
+ 1 17368
+ 9016 17558
+ 5 17383
+ 17555 17560
= 17561 1
+ 9015 17558
+ 51 17563
+ 17554 17560
+ 51 17565
= 17566 246
= 17565 1
+ 9014 17558
+ 1 17569
+ 17553 17560
+ 5 17571
= 17572 8
= 17571 1
+ 7508 17558
+ 1 17575
+ 369 17560
+ 5 17577
= 17578 8
spec 9133 17368 9139
refl 17576
law 17581
subst 17579 17575 17370 17580 17582
+ 17553 1
= 17584 9132
spec 22 7508 14219
spec 17585 17558 17586
subst 17574 17576 17371 17583 17587
refl 17570
law 17589
subst 17573 17569 17371 17588 17590
+ 17554 1
+ 5 17584
= 17592 17593
spec 22 9014 14219
spec 17594 17558 17595
subst 17568 17570 17372 17591 17596
refl 17564
law 17598
subst 17567 17563 17372 17597 17599
+ 17555 1
+ 51 17592
= 17601 17602
spec 9025 9015 9026
spec 17603 17558 17604
subst 17562 17564 17373 17600 17605
* 51 9016
* 1 9016
+ 17607 17608
* 51 17555
* 5 17555
+ 17610 17611
= 17612 1
+ 9016 17608
+ 17555 17611
= 17615 17601
= 17611 1
* 1 9015
+ 52 17618
* 5 17554
+ 9041 17620
= 17621 1
+ 1 17618
+ 5 17620
= 17624 8
= 17620 1
* 1 9014
+ 7508 17627
* 5 17553
+ 369 17629
= 17630 1249
* 5 8
+ 369 59
= 17632 17633
spec 73 1 9052
spec 17634 7508 17635
refl 17628
law 17637
subst 17631 17627 17367 17636 17638
spec 17634 9014 17635
subst 17626 17628 17368 17639 17640
refl 17623
law 17642
subst 17625 17618 17368 17641 17643
+ 1 17620
= 17621 17645
refl 17619
law 17647
subst 17646 52 1 9045 17648
subst 17622 17623 17558 17644 17649
spec 9051 9015 9053
subst 17617 17619 17558 17650 17651
refl 17614
law 17653
subst 17616 17608 17558 17652 17654
+ 1 17611
= 17612 17656
= 17610 1
* 51 9015
+ 1233 17659
* 51 17554
+ 1233 17661
= 17662 1
+ 51 17659
+ 51 17661
= 17665 246
= 17661 1
* 51 9014
+ 55 17668
* 51 17553
+ 8373 17670
= 17671 1
+ 1 17668
+ 5 17670
= 17674 8
= 17670 1
* 51 7508
+ 55 17677
* 51 369
+ 8373 17679
= 17680 1
+ 1 17677
+ 5 17679
= 17683 8
spec 56 7508 1967
refl 17682
law 17686
subst 17684 17677 7508 17685 17687
+ 1 17679
= 17680 17689
refl 17678
law 17691
subst 17690 55 1 8429 17692
subst 17681 17682 9014 17688 17693
spec 9082 1 9083
spec 9081 7508 17695
subst 17676 17678 9014 17694 17696
refl 17673
law 17698
subst 17675 17668 9014 17697 17699
+ 1 17670
= 17671 17701
refl 17669
law 17703
subst 17702 55 1 8429 17704
subst 17672 17673 9015 17700 17705
spec 9081 9014 17695
subst 17667 17669 9015 17706 17707
refl 17664
law 17709
subst 17666 17659 9015 17708 17710
+ 1 17661
= 17662 17712
refl 17660
law 17714
subst 17713 1233 51 9073 17715
subst 17663 17664 9016 17711 17716
spec 9078 9015 9084
subst 17658 17660 9016 17717 17718
refl 17609
law 17720
subst 17657 17607 9016 17719 17721
subst 17613 17614 17559 17655 17722
spec 8744 9016 9091
subst 17557 17609 17559 17723 17724
subst 17557 17559 17373 17606 17725
* 246 8013
* 8741 1243
= 17728 8742
refl 17727
law 17730
subst 17729 8013 9016 9107 17731
* 1 1243
= 17377 17733
refl 17375
law 17735
subst 17734 208 246 8436 17736
subst 17551 17727 17552 17732 17737
subst 17551 17552 17373 17726 17738
refl 17376
law 17740
subst 17550 17375 17373 17739 17741
subst 17380 17532 17381 17549 17742
subst 17380 17381 17374 17531 17743
subst 17379 17376 17374 17744 17741
+ 51 246
+ 51 9014
* 17746 17747
+ 51 8741
+ 51 17553
* 17749 17750
= 17751 1
+ 1 17558
+ 51 17753
+ 17747 17754
+ 5 17560
+ 51 17756
+ 17750 17757
= 17758 1
+ 9014 17754
+ 51 17760
+ 17553 17757
+ 51 17762
= 17763 246
= 17762 1
+ 7508 17754
+ 1 17766
+ 369 17757
+ 5 17768
= 17769 8
= 17768 1
+ 7508 17753
+ 51 17772
+ 369 17756
+ 51 17774
= 17775 246
= 17774 1
spec 9133 17558 9139
subst 17777 17576 17371 17583 17778
refl 17773
law 17780
subst 17776 17772 17371 17779 17781
spec 17427 17753 17428
subst 17771 17773 17397 17782 17783
refl 17767
law 17785
subst 17770 17766 17397 17784 17786
spec 17585 17754 17586
subst 17765 17767 17398 17787 17788
subst 17765 17398 17373 17399 17789
refl 17761
law 17791
subst 17764 17760 17373 17790 17792
+ 17750 1
+ 51 17584
= 17794 17795
spec 9025 9014 9026
spec 17796 17754 17797
subst 17759 17761 17374 17793 17798
* 51 17747
* 246 17747
+ 17800 17801
* 51 17750
* 8741 17750
+ 17803 17804
= 17805 1
+ 17747 17801
+ 17750 17804
= 17808 17794
= 17804 1
+ 1 17367
+ 17747 17811
+ 5 17382
+ 17750 17813
= 17814 1
+ 9014 17811
+ 51 17816
+ 17553 17813
+ 51 17818
= 17819 246
= 17818 1
+ 7508 17811
+ 1 17822
+ 369 17813
+ 5 17824
= 17825 8
spec 9133 17367 9139
refl 17823
law 17828
subst 17826 17822 17558 17827 17829
spec 17585 17811 17586
subst 17821 17823 17753 17830 17831
refl 17817
law 17833
subst 17820 17816 17753 17832 17834
spec 17796 17811 17797
subst 17815 17817 17754 17835 17836
* 1 17747
+ 17800 17838
* 5 17750
+ 17803 17840
= 17841 1
+ 17747 17838
+ 17750 17840
= 17844 17794
= 17840 1
+ 52 17627
+ 9041 17629
= 17848 1
+ 1 17627
+ 5 17629
= 17851 8
refl 17850
law 17853
subst 17852 17627 17367 17636 17854
+ 1 17629
= 17848 17856
refl 17847
law 17858
subst 17857 52 1 9045 17859
subst 17849 17850 17811 17855 17860
spec 9051 9014 9053
subst 17846 17847 17811 17861 17862
refl 17843
law 17864
subst 17845 17838 17811 17863 17865
+ 1 17840
= 17841 17867
= 17803 1
+ 1233 17668
+ 1233 17670
= 17871 1
+ 51 17668
+ 51 17670
= 17874 246
refl 17873
law 17876
subst 17875 17668 9014 17697 17877
= 17871 17701
refl 17870
law 17880
subst 17879 1233 51 9073 17881
subst 17872 17873 17747 17878 17882
spec 9078 9014 9084
subst 17869 17870 17747 17883 17884
refl 17839
law 17886
subst 17868 17800 17747 17885 17887
subst 17842 17843 17812 17866 17888
spec 8744 17747 9091
subst 17810 17839 17812 17889 17890
subst 17810 17812 17754 17837 17891
refl 17807
law 17893
subst 17809 17801 17754 17892 17894
+ 1 17804
= 17805 17896
refl 17802
law 17898
subst 17897 17800 17747 17885 17899
subst 17806 17807 17755 17895 17900
* 17749 1
+ 55 8742
= 17902 17903
spec 8745 246 8746
spec 17904 17747 17905
subst 17752 17802 17755 17901 17906
subst 17752 17755 17374 17799 17907
* 208 1
s 17909
* 17746 17910
* 17749 17364
= 17912 17902
= 17364 1
+ 9014 51
+ 17553 51
= 17916 1
+ 1 9109
spec 15650 7508 15652
+ 1 9154
+ 5 9156
= 17921 8
refl 17920
law 17923
subst 17922 9154 9109 9155 17924
spec 17585 51 17586
subst 17917 17920 17918 17925 17926
subst 17917 17918 17747 17919 17927
s 9014
= 1 17916
+ 9014 0
s 17931
+ 17553 0
s 17933
= 17934 208
add0 9014
law 17936
refl 17932
law 17938
subst 17935 17931 9014 17937 17939
addS 9014 0
law 17941
subst 17917 17932 17929 17940 17942
refl 17915
law 17944
subst 17930 17915 17929 17943 17945
= 17364 208
= 17363 1
* 246 1
* 8741 5
= 17950 1
+ 55 7508
+ 8373 369
= 17953 9043
refl 17952
law 17955
subst 17954 55 1 8429 17956
spec 8744 1 9091
subst 17951 17952 9014 17957 17958
= 17363 64
refl 17909
law 17961
subst 17960 208 246 8436 17962
subst 17948 17949 9014 17959 17963
refl 17910
law 17965
subst 17947 17909 9014 17964 17966
subst 17914 17929 17915 17946 17967
subst 17914 17915 17747 17928 17968
refl 17911
law 17970
subst 17913 17910 17747 17969 17971
* 1 17364
= 17365 17973
s 208
= 8909 1
+ 246 51
+ 8741 51
= 17978 1
+ 51 8407
+ 51 8410
= 17981 246
refl 17980
law 17983
subst 17982 8407 246 8409 17984
spec 9024 51 9027
subst 17979 17980 17746 17985 17986
s 246
= 1 17978
+ 246 0
s 17990
+ 8741 0
s 17992
= 17993 208
add0 246
law 17995
refl 17991
law 17997
subst 17994 17990 246 17996 17998
addS 246 0
law 18000
subst 17979 17991 17988 17999 18001
refl 17977
law 18003
subst 17989 17977 17988 18002 18004
= 8909 208
refl 17975
law 18007
subst 18006 208 246 8436 18008
subst 17976 17988 17977 18005 18009
subst 17976 17977 17746 17987 18010
* 17975 17910
refl 18012
law 18013
subst 17974 17975 17746 18011 18014
subst 17366 17911 17748 17972 18015
subst 17366 17748 17374 17908 18016
subst 17366 17374 17376 17745 18017
subst 17362 208 5 6962 18018
mp 17356 17357 18019
intro 18020
mp 17353 1967 18021
intro 18022
gen 18023
mp 211 6955 18024
intro 18025
dne 18026
intro 18027
gen 18028
mp 377 17347 18029
intro 18030
spec 213 1 1967
mp 207 18032 5081
intro 18033
gen 18034
mp 368 18031 18035
intro 18036
imp 346 89
all 18038
= 12953 17
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 646 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
* 208 5
spec 330 18050 1967
spec 18049 17 18051
imp 654 89
all 18053
imp 18054 89
spec 18053 1 1967
imp 12960 654
* 411 1
+ 18058 5
= 18059 542
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 1032 18064
imp 18065 89
imp 18066 1041
all 18067
= 339 549
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 337 18073
imp 18074 89
= 549 348
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 337 18080
imp 18081 89
imp 18075 18082
all 18083
all 18084
spec 359 127 1967
spec 18085 17 18086
spec 18068 5 18087
spec 18057 1 18088
mp 346 18089 1967
mp 355 18056 18090
intro 18091
mp 18055 1967 18092
intro 18093
gen 18094
mp 18039 18052 18095
intro 18096
dne 18097
gen 18098
gen 18099
gen 18100
mp 366 18037 18101
intro 18102
mp 345 1967 13083
intro 18104
dne 18105
mp 337 1967 18106
mp 343 1967 1967
intro 18108
intro 18109
mp 345 1967 18110
intro 18111
dne 18112
spec 494 1 1967
= 1 13096
subst 18115 339 142 1967 13104
subst 3050 339 348 13105 18116
mp 349 18114 18117
intro 18118
mp 496 1967 18119
intro 18120
gen 18121
mp 342 18113 18122
intro 18123
dne 18124
mp 352 18107 18125
intro 18126
intro 18127
gen 18128
gen 18129
gen 18130
gen 18131
mp 360 18103 18132
intro 18133
= 319 183
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 317 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 329 18144
all 18145
= 6968 0
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 6966 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
ind 329
+ 58 0
= 18158 0
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 250 18163
imp 18164 89
spec 18154 0 1967
mp 250 1967 16638
* 208 0
+ 18168 0
= 18169 0
spec 18160 0 1967
* 6 0
+ 18172 0
= 18173 1
mul0 208
law 18175
add0 18168
law 18177
subst 18174 18168 0 18176 18178
mp 18170 18171 18179
intro 18180
mp 18162 18167 18181
intro 18182
mp 18165 18166 18183
intro 18184
mp 18156 18157 18185
+ 601 5
= 18187 313
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 2340 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
mp 323 1967 1967
intro 18198
intro 18199
mp 325 1967 18200
intro 18201
dne 18202
+ 13134 5
= 18204 591
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 2416 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
= 6 313
imp 18215 89
= 8843 591
imp 18217 89
all 18218
imp 18219 89
+ 601 183
= 18221 313
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 18220 18226
imp 18227 89
spec 18212 6 1967
imp 9503 89
imp 18230 8939
imp 2987 18231
spec 225 6 1967
spec 18232 313 18233
mp 9710 18234 1967
mp 18216 18235 1967
mp 18220 1967 18236
+ 318 6
= 18238 183
spec 18223 1 1967
+ 598 183
= 18241 1
s 319
s 13126
= 18244 208
refl 18243
law 18246
subst 18245 319 17 1967 18247
addS 318 5
law 18249
subst 18242 18243 183 18248 18250
mp 18239 18240 18251
intro 18252
mp 18225 18237 18253
intro 18254
mp 18228 18229 18255
intro 18256
mp 18214 1967 18257
intro 18258
+ 601 0
= 18260 313
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 11708 18265
imp 18266 89
spec 18212 0 1967
spec 250 127 1967
mp 11708 1967 18269
* 313 208
+ 18271 0
= 18272 183
spec 18262 208 1967
+ 13540 0
= 18275 1
+ 318 313
= 13386 1
+ 64 1
+ 64 183
= 18279 18280
= 1 591
= 1 183
refl 6
law 18284
subst 18283 6 313 1967 18285
refl 313
law 18287
subst 18282 313 6 18286 18288
+ 58 6
refl 18290
law 18291
subst 18281 6 313 18289 18292
subst 18278 18238 183 18251 18293
mulS 313 1
law 18295
add0 18271
law 18297
subst 18276 18271 18277 18296 18298
subst 18276 18277 183 18294 18299
mp 18273 18274 18300
intro 18301
mp 18264 18270 18302
intro 18303
mp 18267 18268 18304
intro 18305
mp 18214 1967 18306
intro 18307
mp 18216 18259 18308
intro 18309
dne 18310
mp 18214 1967 18311
intro 18312
gen 18313
mp 322 18203 18314
intro 18315
dne 18316
intro 18317
mp 325 1967 13277
intro 18319
dne 18320
mp 317 18318 18321
mp 18197 1967 18322
intro 18323
gen 18324
mp 328 1967 18325
intro 18326
dne 18327
intro 18328
gen 18329
mp 18146 18186 18330
gen 18331
mp 331 18134 18332
intro 18333
imp 8944 298
imp 259 18335
all 18336
imp 18337 302
imp 18338 89
imp 18339 89
imp 259 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 310 18345
all 18346
imp 1479 298
imp 259 18348
all 18349
imp 18350 215
imp 18351 89
imp 18352 89
imp 259 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
ind 310
= 59 183
imp 18360 89
all 18361
imp 18362 89
imp 1479 18363
imp 259 18364
all 18365
imp 117 89
imp 18366 18367
imp 18368 89
imp 18369 89
imp 250 18370
imp 18371 89
spec 18356 208 1967
= 246 0
imp 18374 89
all 18375
imp 18376 89
spec 196 0 1967
spec 6916 1 6917
spec 6915 0 18379
mp 259 18380 1967
mp 1479 18381 1967
mp 18377 18378 18382
intro 18383
dne 18384
intro 18385
intro 18386
gen 18387
mp 18366 1967 18388
mp 117 18389 12935
intro 18390
mp 18369 18167 18391
intro 18392
mp 18372 18373 18393
intro 18394
mp 18358 18359 18395
= 8 591
imp 18397 89
all 18398
imp 18399 89
imp 18400 298
imp 259 18401
all 18402
imp 18403 7834
imp 18404 89
imp 18405 89
imp 259 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
* 5 183
= 246 18412
imp 18413 89
all 18414
imp 18415 89
* 17 313
= 59 18417
imp 18418 89
all 18419
imp 18420 89
imp 8944 18421
imp 259 18422
all 18423
= 128 18412
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 18424 18429
imp 18430 89
imp 18431 89
imp 18416 18432
imp 18433 89
spec 18409 9101 1967
spec 266 1 1967
spec 265 6 18436
mp 259 18437 1967
spec 250 5 1967
mp 6911 18438 18439
mp 18416 1967 18440
imp 18283 89
spec 3344 183 3346
imp 393 446
imp 259 18444
spec 18445 1 1967
mp 259 18446 1967
spec 281 17 4144
spec 224 183 8127
mp 8944 18449 1967
mp 18442 18450 1967
mp 317 18448 18451
mp 294 18447 18452
mp 298 18443 18453
mp 18421 1967 18454
intro 18455
= 64 18412
spec 18419 5 1967
= 3236 18417
subst 1205 1 183 1967 5078
* 1 313
= 318 18461
spec 66 183 1967
spec 18462 5 18463
subst 18459 183 1 18460 18464
mp 18457 18458 18465
intro 18466
mp 18421 1967 18467
intro 18468
mp 18442 18456 18469
intro 18470
dne 18471
intro 18472
intro 18473
gen 18474
mp 18424 1967 18475
= 8 18412
imp 18477 89
all 18478
imp 18479 89
spec 8198 1 8199
spec 13780 9101 18481
mp 136 18482 1967
spec 289 1 1967
spec 288 6 18484
mp 6911 18485 18439
mp 18480 18483 18486
mp 18428 18476 18487
intro 18488
mp 18431 18441 18489
intro 18490
mp 18434 18435 18491
intro 18492
intro 18493
mp 136 1967 1967
intro 18495
intro 18496
mp 303 1967 18497
intro 18498
dne 18499
mp 136 18494 18500
intro 18501
mp 301 1967 1967
intro 18503
intro 18504
mp 303 1967 18505
intro 18506
dne 18507
mp 301 18502 18508
intro 18509
mp 304 1967 1967
intro 18511
intro 18512
mp 306 1967 18513
intro 18514
dne 18515
mp 304 18510 18516
intro 18517
mp 306 1967 12427
intro 18519
dne 18520
mp 259 18518 18521
intro 18522
mp 307 18523 1967
mp 18411 1967 18524
intro 18525
gen 18526
mp 309 1967 18527
intro 18528
dne 18529
intro 18530
gen 18531
mp 18347 18396 18532
gen 18533
mp 312 18334 18534
intro 18535
+ 3359 1
= 18537 69
imp 18538 89
all 18539
imp 18540 89
= 25 3359
imp 18542 89
all 18543
imp 18544 89
= 128 15055
imp 18546 89
all 18547
imp 18548 89
+ 15055 1
= 18550 5
imp 18551 89
all 18552
imp 18553 89
imp 18554 136
imp 18549 18555
spec 13781 9041 13782
spec 18556 59 18557
= 5 9041
spec 13640 9041 13641
= 1 3359
refl 9041
law 18562
subst 18561 9041 5 7715 18563
mp 18559 18560 18564
mp 18545 18558 18565
= 18550 163
imp 18567 89
all 18568
imp 18569 89
imp 259 18570
imp 2080 18571
= 162 761
imp 18573 89
all 18574
imp 18575 89
imp 123 18576
imp 7900 18577
all 18578
spec 7828 5 7829
spec 18579 51 18580
spec 18572 1 18581
mp 4036 18582 4058
mp 259 18583 1967
mp 18541 18566 18584
intro 18585
gen 18586
gen 18587
mp 290 18536 18588
intro 18589
+ 9349 1
= 18591 8410
imp 18592 89
all 18593
imp 18594 89
= 6451 18
imp 18596 89
all 18597
imp 18598 89
imp 18599 13778
all 18600
spec 181 5 1967
spec 18601 1 18602
spec 179 51 18603
= 184 8410
imp 18605 89
all 18606
imp 18607 89
= 18591 183
imp 18609 89
all 18610
imp 18611 89
+ 8752 1
= 18613 313
imp 18614 89
all 18615
imp 18616 89
= 18613 5
imp 18618 89
all 18619
imp 18620 89
imp 2987 18621
imp 18617 18622
+ 8754 1
= 18624 17
imp 18625 89
all 18626
imp 18627 89
= 18624 5
imp 18629 89
all 18630
imp 18631 89
imp 123 18632
imp 18628 18633
all 18634
spec 140 8410 1967
spec 18635 6 18636
spec 18623 8407 18637
= 8410 6
imp 9505 18621
spec 125 8410 1967
spec 18640 6 18641
subst 18283 6 8741 9518 18285
subst 9505 8741 6 18643 9352
mp 18639 18642 18644
mp 18612 18638 18645
= 7 8410
imp 18647 89
all 18648
imp 18649 89
spec 7636 8407 7641
mp 188 18651 1967
= 208 8407
spec 8402 8407 8403
subst 8411 8407 246 8409 8426
subst 8401 246 8407 18655 8436
mp 18653 18654 18656
mp 18650 18652 18657
mp 18608 18646 18658
mp 18595 18604 18659
intro 18660
gen 18661
gen 18662
mp 283 18590 18663
intro 18664
= 1620 378
imp 18666 89
all 18667
imp 18668 89
* 127 64
= 18670 69
spec 18667 64 1967
* 142 1069
= 18673 1
* 268 5
* 761 17
= 18676 3236
refl 18675
law 18678
subst 18677 268 17 1967 18679
= 1 18676
spec 3967 5 3968
subst 18681 18675 18670 18682 18679
subst 18674 18675 69 18680 18683
mp 18671 18672 18684
intro 18685
mp 18669 1967 18686
intro 18687
gen 18688
mp 271 1967 18689
intro 18690
dne 18691
intro 18692
gen 18693
gen 18694
gen 18695
mp 280 18665 18696
intro 18697
+ 1233 1
= 18699 69
imp 18700 89
all 18701
imp 18702 89
= 18699 5
imp 18704 89
all 18705
imp 18706 89
imp 18707 259
imp 1237 18708
spec 6916 1233 6917
spec 18709 59 18710
= 51 1233
imp 3144 259
spec 125 51 1967
spec 18713 1233 18714
mp 18712 18715 9210
mp 1237 18711 18716
= 18699 163
imp 18718 89
all 18719
imp 18720 89
imp 259 18721
imp 523 18722
= 13827 761
imp 18724 89
all 18725
imp 18726 89
imp 123 18727
imp 389 18728
all 18729
spec 13842 5 13843
spec 18730 51 18731
spec 18723 1 18732
mp 255 18733 1967
mp 259 18734 1967
mp 18703 18717 18735
intro 18736
intro 18737
gen 18738
gen 18739
mp 267 18698 18740
intro 18741
gen 6923
mp 251 18742 18743
intro 18744
= 236 235
= 235 3811
imp 18747 4199
imp 7799 18748
= 3811 236
imp 18750 767
imp 13778 18751
all 18752
spec 241 5 1967
spec 18753 17 18754
spec 18749 1 18755
mp 405 18756 7838
* 127 6
= 1 18758
refl 235
law 18760
subst 18759 235 236 1967 18761
mp 18746 18757 18762
subst 1399 5 17 18763 3157
mp 37 1967 18764
intro 18765
= 3811 235
imp 18767 10712
imp 147 18768
* 142 208
= 18770 236
imp 18771 4815
imp 6470 18772
all 18773
spec 241 17 1967
spec 18774 5 18775
spec 18769 1 18776
mp 132 18777 1967
mp 237 18778 1967
mp 37 1967 18779
intro 18780
mp 7833 18766 18781
intro 18782
dne 18783
intro 18784
gen 18785
gen 18786
gen 18787
mp 245 18745 18788
intro 18789
= 9101 0
= 142 143
= 1 8758
refl 4541
law 18794
subst 18793 4541 127 4543 18795
subst 18792 0 1 5079 18796
subst 6560 128 17 1967 18797
intro 18798
= 18279 0
= 14888 0
imp 18801 206
spec 233 64 1967
spec 18802 1 18803
+ 1069 5
= 18805 1
= 1 18412
mulS 1 5
law 18808
refl 9101
law 18810
subst 18807 9101 18279 18809 18811
subst 18806 9101 0 1967 18812
mp 18800 18804 18813
mp 206 18799 18814
intro 18815
+ 18758 9101
+ 18758 0
= 18817 18818
+ 1 18412
= 18820 8413
= 18412 0
imp 18821 18822
+ 1 18417
= 18824 13
= 18417 5
imp 18825 18826
all 18827
spec 46 9101 1967
spec 18828 0 18829
spec 18823 18758 18830
* 142 183
+ 18832 18412
= 18833 1
* 128 6
* 6319 183
= 18836 1
* 17 6
* 127 183
= 18839 1
+ 18832 0
= 1 18841
add0 18758
law 18843
refl 18818
law 18845
subst 18842 18818 18758 18844 18846
= 1 18832
refl 18758
law 18849
subst 18848 18758 18838 1967 18850
subst 18840 18758 18818 18847 18851
= 18836 9522
refl 18835
law 18854
subst 18853 128 17 1967 18855
subst 18837 18838 18818 18852 18856
+ 2846 127
+ 64 18858
+ 1 18859
= 1 18836
* 5971 8741
+ 5 142
* 18863 9448
= 18864 1
+ 1 64
+ 18866 18858
+ 16884 1
+ 5 14888
= 18868 18869
spec 22 64 14219
spec 18870 18858 18871
* 1 8741
* 127 8741
+ 18873 18874
* 5 9448
* 142 9448
+ 18876 18877
= 18878 1
+ 18866 18874
+ 16884 18877
= 18881 18868
= 18877 1
+ 127 2846
spec 5554 2846 5555
+ 15055 163
+ 3391 161
= 18887 1
+ 127 163
+ 142 161
= 18890 143
refl 18889
law 18892
subst 18891 163 2846 3861 18893
= 18887 8731
spec 53 127 1967
refl 18886
law 18897
subst 18895 15055 127 18896 18898
subst 18888 18889 18884 18894 18899
* 142 246
+ 3391 1620
= 18901 18902
spec 16951 51 16952
spec 18903 5 18904
subst 18883 18886 18884 18900 18905
subst 18883 18884 18858 18885 18906
refl 18880
law 18908
subst 18882 18874 18858 18907 18909
+ 1 18877
= 18878 18911
= 18876 1
+ 52 64
+ 9041 1069
+ 1 1069
= 18915 18916
refl 18914
law 18918
subst 18917 52 1 9045 18919
spec 9051 5 9053
subst 18913 18914 18866 18920 18921
refl 18875
law 18923
subst 18912 18873 18866 18922 18924
subst 18879 18880 18867 18910 18925
* 18863 1
+ 59 1620
= 18927 18928
spec 79 127 14340
spec 18929 8741 18930
subst 18865 18875 18867 18926 18931
subst 18865 18867 18860 18872 18932
* 5971 6
* 18863 183
= 18935 18927
refl 18934
law 18937
subst 18936 6 8741 9518 18938
spec 5554 1 5555
subst 18853 128 5971 18940 18855
subst 18837 18934 18862 18939 18941
subst 18837 18862 18860 18933 18942
subst 18861 18835 18860 18943 18855
+ 18858 18866
+ 945 142
+ 18946 16884
= 18947 1
+ 64 127
+ 1 18949
+ 2846 18950
+ 1069 142
+ 5 18952
+ 945 18953
= 18954 1
+ 2846 18949
+ 1 18956
+ 945 18952
+ 5 18958
= 18959 8
+ 945 14888
+ 1069 8576
= 18961 18962
spec 17074 64 17075
spec 18963 127 18964
refl 18957
law 18966
subst 18960 18956 18859 18965 18967
spec 17074 1 17075
spec 16135 18949 18969
subst 18955 18957 18860 18968 18970
+ 127 18866
+ 2846 18972
+ 142 16884
+ 945 18974
= 18975 8576
= 18974 1
+ 127 64
+ 1 18978
+ 142 1069
+ 5 18980
= 18981 8
spec 5554 64 5555
refl 18979
law 18984
subst 18982 18978 18949 18983 18985
spec 14662 64 14663
subst 18977 18979 18950 18986 18987
refl 18973
law 18989
subst 18976 18972 18950 18988 18990
+ 18946 1
+ 945 143
= 18992 18993
+ 3509 5
+ 18995 1
= 18996 17070
all 18997
spec 23 2846 1967
spec 18998 127 18999
spec 18994 18866 19000
subst 18948 18973 18951 18991 19001
subst 18948 18951 18860 18971 19002
+ 18858 9101
+ 18946 18412
= 19005 18992
= 18412 1
= 18412 59
subst 19008 6 8741 9518 18811
subst 19007 18873 18866 18922 19009
refl 19004
law 19011
subst 19006 9101 18866 19010 19012
= 18833 18820
= 18832 1
= 18832 1620
subst 19016 6 8741 9518 18850
subst 19015 18874 18858 18907 19017
refl 18817
law 19019
subst 19014 18758 18858 19018 19020
subst 18834 19004 18945 19013 19021
subst 18834 18945 18860 19003 19022
subst 18834 18860 18835 18944 19023
subst 18834 18835 18818 18857 19024
mp 18819 18831 19025
mp 18791 18816 19026
mp 10712 1967 19027
intro 19028
gen 19029
mp 131 1967 19030
intro 19031
dne 19032
intro 19033
intro 19034
gen 19035
gen 19036
gen 19037
mp 242 18790 19038
intro 19039
+ 5 208
= 19041 0
= 208 0
imp 19042 19043
imp 232 19044
all 19045
= 8413 0
imp 19047 5055
ind 232
mp 19048 19049 5071
= 9 0
nz 8
law 19052
s 18
= 19054 1
+ 17 6
= 1 19056
addS 5 1
law 19058
refl 19041
law 19060
subst 19057 19041 9 19059 19061
subst 19055 19041 0 1967 19062
mp 19051 19053 19063
intro 19064
dne 19065
intro 19066
intro 19067
gen 19068
mp 19046 19050 19069
gen 19070
mp 234 19040 19071
intro 19072
spec 7639 1 7640
spec 2989 5 19074
spec 12795 1 12796
mp 123 19076 1967
mp 202 19077 1967
mp 201 19075 19078
mp 219 19079 1967
mp 8311 8312 19080
intro 19081
dne 19082
intro 19083
intro 19084
gen 19085
gen 19086
mp 230 19073 19087
intro 19088
mp 207 18032 1967
spec 1292 1 1967
+ 591 5
= 19092 1
= 1 148
refl 150
law 19095
subst 19094 150 17 1967 19096
subst 1501 17 150 19097 6434
= 19092 143
+ 51 5971
+ 127 208
+ 142 6
= 1 19102
= 19102 1
+ 127 246
+ 142 8741
= 19106 1
+ 51 128
+ 51 6319
= 19109 246
refl 19108
law 19111
subst 19110 128 5971 18940 19112
+ 142 246
+ 51 143
= 19114 19115
spec 14652 51 14653
spec 19116 1 19117
subst 19107 19108 19100 19113 19118
= 19102 143
refl 19101
law 19121
subst 19120 208 246 8436 19122
subst 19104 19105 19100 19119 19123
subst 19103 19101 19100 19124 19122
+ 8717 1
+ 8719 5
= 19127 1
+ 8719 1
= 19129 19115
spec 9025 127 9026
spec 19130 1 19131
subst 19128 19108 19100 19113 19132
= 19092 13
refl 695
law 19135
subst 19134 313 8717 8770 19136
subst 19093 19126 19100 19133 19137
subst 19093 19100 19101 19125 19138
subst 19099 208 5 6962 19139
subst 19093 150 17 19098 19140
mp 2980 19091 19141
intro 19142
mp 1294 1967 19143
intro 19144
gen 19145
mp 211 19090 19146
intro 19147
dne 19148
mp 2983 1967 19149
intro 19150
= 127 128
= 1 4541
refl 9506
law 19154
subst 19153 9506 17 17021 19155
subst 19152 0 1 5079 19156
subst 4797 25 5 1967 19157
mp 37 1967 19158
intro 19159
dne 19160
mp 2983 1967 19161
intro 19162
mp 207 19151 19163
intro 19164
dne 19165
mp 2983 1967 19166
intro 19167
gen 19168
mp 122 1967 19169
intro 19170
dne 19171
intro 19172
intro 19173
gen 19174
gen 19175
mp 226 19089 19176
intro 19177
= 8 183
imp 19179 89
all 19180
imp 19181 89
imp 1160 19182
all 19183
imp 221 19184
all 19185
imp 112 89
imp 19187 1479
all 19188
ind 221
mp 112 1967 5008
intro 19191
dne 19192
intro 19193
gen 19194
mp 19189 19190 19195
spec 189 17 7378
spec 7835 1 1967
imp 665 11730
spec 190 17 1967
spec 19199 1 19200
mp 136 19201 1967
subst 7519 208 5 6962 19202
mp 2983 1967 19203
intro 19204
mp 302 19198 19205
mp 294 19197 19206
subst 18400 208 5 6962 19207
mp 4067 1967 19208
intro 19209
gen 19210
mp 211 19090 19211
intro 19212
dne 19213
mp 19182 1967 19214
intro 19215
spec 112 6 1967
subst 8944 0 1 5079 19217
mp 19182 1967 19218
intro 19219
mp 207 19216 19220
intro 19221
dne 19222
intro 19223
gen 19224
intro 19225
gen 19226
mp 19186 19196 19227
mp 222 19178 19228
intro 19229
imp 19043 89
= 6 208
imp 19232 89
all 19233
imp 19234 89
imp 19231 19235
imp 213 19236
all 19237
imp 5055 89
= 0 208
imp 19240 89
all 19241
imp 19242 89
imp 19239 19243
ind 213
mp 5055 1967 4171
intro 19246
dne 19247
intro 19248
mp 19244 19245 19249
= 208 208
spec 19233 1 1967
refl 208
law 19253
mp 19251 19252 19254
intro 19255
intro 19256
intro 19257
gen 19258
mp 19238 19250 19259
mp 214 19230 19260
intro 19261
mp 201 19075 1967
spec 125 1 1967
spec 124 5 19264
subst 1399 5 1 1967 3157
mp 1205 19265 19266
mp 219 19263 19267
mp 8311 8312 19268
intro 19269
intro 19270
gen 19271
gen 19272
mp 205 19262 19273
intro 19274
nz 1
law 19276
= 19041 5469
+ 1 6
= 19279 8413
= 6 0
imp 19280 19281
+ 1 183
= 19283 13
= 183 5
imp 19284 19285
all 19286
spec 46 208 1967
spec 19287 0 19288
spec 19282 5 19289
= 19056 1
= 1 9506
refl 5469
law 19293
subst 19292 5469 5 5471 19294
subst 16649 5 5469 19295 1967
+ 17 8741
= 19297 1
spec 9340 1 9346
subst 19298 9023 16646 16656 19299
= 19056 25
subst 19301 208 246 8436 19061
subst 19291 15649 16646 19300 19302
subst 19291 16646 7 16664 19303
subst 19291 7 5469 19296 19304
mp 19278 19290 19305
mp 19043 19277 19306
mp 89 1967 19307
intro 19308
gen 19309
mp 194 1967 19310
intro 19311
dne 19312
intro 19313
gen 19314
mp 197 19275 19315
intro 19316
spec 7632 1 1967
+ 313 5
= 19319 208
= 1 150
refl 25
law 19322
subst 19321 25 5 1967 19323
subst 1399 5 25 19324 3157
= 19319 1
+ 51 42
s 25
s 150
= 1 19329
= 19329 1
+ 42 51
+ 5936 51
= 19333 1
+ 1 9448
spec 15650 17 15652
+ 1 9349
+ 5 8752
= 19338 8
refl 19337
law 19340
subst 19339 9349 9448 17016 19341
+ 5936 1
= 19343 9342
spec 22 17 14219
spec 19344 51 19345
subst 19334 19337 19335 19342 19346
subst 19334 19335 19327 19336 19347
s 42
= 1 19333
+ 42 0
s 19351
+ 5936 0
s 19353
= 19354 208
add0 42
law 19356
refl 19352
law 19358
subst 19355 19351 42 19357 19359
addS 42 0
law 19361
subst 19334 19352 19349 19360 19362
refl 19332
law 19364
subst 19350 19332 19349 19363 19365
= 19329 208
refl 19328
law 19368
subst 19367 25 42 5974 19369
subst 19331 19349 19332 19366 19370
subst 19331 19332 19327 19348 19371
subst 19330 19328 19327 19372 19369
+ 8717 5
= 19374 1
+ 51 150
= 19376 246
refl 9339
law 19378
subst 19377 25 42 5974 19379
= 19126 19108
spec 9025 17 9026
spec 19381 1 19382
subst 19375 9339 19327 19380 19383
= 19319 13
refl 184
law 19386
subst 19385 183 9448 17031 19387
subst 19326 9461 19327 19384 19388
subst 19326 19327 19328 19373 19389
subst 19320 25 5 19325 19390
mp 185 19318 19391
intro 19392
mp 7634 1967 19393
intro 19394
gen 19395
mp 122 1967 19396
intro 19397
dne 19398
intro 19399
gen 19400
gen 19401
mp 191 19317 19402
intro 19403
spec 145 1 1967
+ 128 5
= 19406 18
= 6451 128
= 6319 127
imp 19408 19409
= 11951 8
= 11950 5
imp 19411 19412
all 19413
spec 40 128 1967
spec 19414 17 19415
spec 19410 5 19416
+ 6319 17
= 19418 1
+ 1 5936
+ 148 5
= 1 19421
= 19421 1
+ 6238 5
= 19424 1
+ 5 5971
spec 32 127 14512
+ 17 6319
= 19428 25
refl 9342
law 19430
subst 19429 128 5971 18940 19431
+ 6238 1
+ 17 143
= 19433 19434
spec 9360 127 9361
spec 19435 1 19436
subst 19425 9342 19426 19432 19437
subst 19425 19426 19420 19427 19438
= 19421 13
refl 174
law 19441
subst 19440 150 5936 6263 19442
subst 19423 19343 19420 19439 19443
subst 19422 174 19420 19444 19442
+ 5971 5
+ 18863 17
= 19447 1
+ 1 150
+ 5 148
= 19450 8
refl 19449
law 19452
subst 19451 150 5936 6263 19453
+ 18863 1
= 19455 14661
spec 22 127 14219
spec 19456 5 19457
subst 19448 19449 19420 19454 19458
= 19418 42
refl 19406
law 19461
subst 19460 128 5971 18940 19462
subst 19419 19446 19420 19459 19463
subst 19419 19420 174 19445 19464
subst 19419 174 18 1967 19465
mp 19407 19417 19466
mp 129 19405 19467
intro 19468
mp 147 1967 19469
intro 19470
gen 19471
mp 177 1967 19472
intro 19473
dne 19474
intro 19475
gen 19476
gen 19477
gen 19478
mp 182 19404 19479
intro 19480
= 8658 161
imp 19482 89
all 19483
imp 19484 89
= 8670 3815
imp 19486 89
all 19487
imp 19488 89
+ 2846 1620
+ 3815 19490
= 19491 161
spec 19487 19490 1967
+ 945 64
+ 8524 19494
= 19495 3324
= 1 14070
refl 505
law 19498
subst 19497 505 142 1967 19499
subst 4610 142 505 19500 11871
* 14070 5
+ 945 19502
+ 8524 19503
* 14070 1
= 19504 19505
= 1 6319
refl 128
law 19508
subst 19507 128 17 1967 19509
subst 1501 17 128 19510 6434
= 19504 1
+ 2846 3509
+ 3832 19513
+ 64 19514
* 505 128
* 14070 6319
= 1 19517
= 19517 1
+ 5 394
* 19520 5971
+ 17 542
* 19522 18863
= 19523 1
+ 64 2846
+ 3832 3509
+ 19525 19526
+ 1069 945
+ 5687 3519
+ 19528 19529
= 19530 1
+ 2846 19526
+ 64 19532
+ 945 19529
+ 1069 19534
= 19535 14888
+ 945 14151
+ 5687 8576
= 19537 19538
spec 17074 3832 17075
spec 19539 3509 19540
refl 19533
law 19542
subst 19536 19532 19514 19541 19543
+ 19528 1
= 19545 18962
spec 15002 2846 15003
spec 19546 19526 19547
subst 19531 19533 19515 19544 19548
* 5 5971
* 394 5971
+ 19550 19551
* 17 18863
* 542 18863
+ 19553 19554
= 19555 1
+ 19525 19551
+ 19528 19554
= 19558 19545
= 19554 1
+ 1588 3815
+ 3673 8524
= 19562 1
+ 3832 3815
+ 5687 8524
= 19565 14151
spec 14724 127 14725
refl 19564
law 19568
subst 19566 3815 3509 19567 19569
+ 1 8524
= 19562 19571
refl 19561
law 19573
subst 19572 1588 3832 14726 19574
subst 19563 19564 19526 19570 19575
* 542 8
+ 3673 2440
= 19577 19578
spec 6742 1 6743
spec 19579 127 19580
subst 19560 19561 19526 19576 19581
refl 19557
law 19583
subst 19559 19551 19526 19582 19584
+ 1 19554
= 19555 19586
= 19553 1
+ 59 2846
+ 69 945
= 19590 8577
refl 19589
law 19592
subst 19591 59 64 3239 19593
spec 14284 1 14285
spec 72 127 19595
subst 19588 19589 19525 19594 19596
refl 19552
law 19598
subst 19587 19550 19525 19597 19599
subst 19556 19557 19527 19585 19600
* 19522 1
+ 70 2440
= 19602 19603
* 150 1
+ 268 59
= 19605 19606
all 19607
spec 80 5 1967
spec 19608 394 19609
spec 19604 5971 19610
subst 19524 19552 19527 19601 19611
subst 19524 19527 19515 19549 19612
* 19520 128
* 19522 6319
= 19615 19602
refl 19614
law 19617
subst 19616 128 5971 18940 19618
* 1 6319
= 19517 19620
spec 6043 5 6044
refl 19516
law 19623
subst 19621 505 19520 19622 19624
subst 19519 19614 19521 19619 19625
subst 19519 19521 19515 19613 19626
subst 19518 19516 19515 19627 19624
+ 3832 2846
+ 64 19629
+ 3509 19630
+ 5687 945
+ 1069 19632
+ 3519 19633
= 19634 1
+ 3509 19629
+ 64 19636
+ 3519 19632
+ 1069 19638
= 19639 14888
= 19638 1
+ 3509 2846
+ 3832 19642
+ 3519 945
+ 5687 19644
= 19645 14151
+ 3519 1
+ 1 3519
= 19647 19648
spec 15 3509 1967
spec 19649 2846 19650
refl 19643
law 19652
subst 19646 19642 19513 19651 19653
+ 3519 14151
+ 5687 19647
= 19655 19656
+ 3622 8
+ 3622 1
+ 5 19659
= 19658 19660
all 19661
spec 34 3509 1967
spec 19662 3832 19663
spec 19657 2846 19664
subst 19641 19643 19514 19654 19665
refl 19637
law 19667
subst 19640 19636 19514 19666 19668
+ 3519 14888
+ 1069 19647
= 19670 19671
spec 19662 64 19663
spec 19672 19629 19673
subst 19635 19637 19515 19669 19674
* 505 1
+ 2846 19676
+ 3509 19677
+ 3519 19503
= 19679 19647
= 19503 1
+ 64 3832
+ 2846 19682
+ 1069 5687
+ 945 19684
= 19685 1
+ 2846 3832
+ 64 19687
+ 945 5687
+ 1069 19689
= 19690 14888
spec 8578 3832 8579
refl 19688
law 19693
subst 19691 19687 19629 19692 19694
spec 18963 3832 18964
subst 19686 19688 19630 19695 19696
= 19503 8576
= 19502 1
* 19520 1
* 19522 5
= 19701 1
+ 59 1588
+ 69 3673
= 19704 1
+ 64 1588
+ 1069 3673
= 19707 14888
refl 19706
law 19709
subst 19708 1588 3832 14726 19710
= 19704 6711
refl 19703
law 19713
subst 19712 59 64 3239 19714
subst 19705 19706 19682 19711 19715
spec 19604 1 19610
subst 19702 19703 19682 19716 19717
= 19502 64
refl 19676
law 19720
subst 19719 505 19520 19622 19721
subst 19699 19700 19682 19718 19722
refl 19677
law 19724
subst 19698 19676 19682 19723 19725
subst 19681 19683 19630 19697 19726
refl 19678
law 19728
subst 19680 19677 19630 19727 19729
+ 1 19503
= 19504 19731
+ 3815 19677
refl 19733
law 19734
subst 19732 3815 3509 19567 19735
subst 19512 19678 19631 19730 19736
subst 19512 19631 19515 19675 19737
subst 19512 19515 19516 19628 19738
subst 19506 128 17 19511 19739
subst 19496 505 142 19501 19740
mp 19492 19493 19741
intro 19742
mp 19489 1967 19743
intro 19744
gen 19745
mp 131 1967 19746
intro 19747
dne 19748
mp 19485 1967 19749
intro 19750
gen 19751
mp 146 1967 19752
intro 19753
dne 19754
intro 19755
intro 19756
gen 19757
gen 19758
gen 19759
gen 19760
mp 173 19481 19761
intro 19762
+ 394 127
+ 19764 1
= 19765 148
imp 19766 89
all 19767
imp 19768 89
+ 542 142
+ 19770 1
= 19771 19764
imp 19772 89
all 19773
imp 19774 89
+ 19764 8
= 19776 148
spec 19773 8 1967
+ 19770 18
= 19779 5971
+ 14070 1
= 19779 19781
= 19779 1
+ 127 394
+ 5 19784
+ 1 19785
+ 505 128
+ 14070 6319
= 1 19788
= 19788 1
+ 19520 5971
+ 19522 18863
= 19792 1
+ 1 19784
+ 5 19794
spec 32 19784 14512
+ 394 5971
+ 5 19797
+ 542 18863
+ 17 19799
= 19800 25
= 19799 1
+ 1 19764
+ 5 19770
= 19804 8
spec 6043 127 6044
refl 19803
law 19807
subst 19805 19764 19784 19806 19808
+ 549 8
+ 5 6172
= 19810 19811
all 19812
spec 34 394 1967
spec 19813 1 19814
spec 5927 127 19815
subst 19802 19803 19794 19809 19816
refl 19798
law 19818
subst 19801 19797 19794 19817 19819
+ 19522 1
+ 17 2545
= 19821 19822
spec 9360 394 9361
spec 19823 5971 19824
subst 19793 19798 19795 19820 19825
subst 19793 19795 19786 19796 19826
+ 19520 128
+ 19522 6319
= 19829 19821
refl 19828
law 19831
subst 19830 128 5971 18940 19832
+ 1 6319
= 19788 19834
refl 19787
law 19836
subst 19835 505 19520 19622 19837
subst 19790 19828 19791 19833 19838
subst 19790 19791 19786 19827 19839
subst 19789 19787 19786 19840 19837
+ 19784 13
+ 142 542
+ 19843 6387
= 19844 1
+ 1 19520
+ 127 19846
+ 5 19522
+ 142 19848
= 19849 1
+ 127 19520
+ 1 19851
+ 142 19522
+ 5 19853
= 19854 8
+ 142 25
= 19856 19434
spec 14652 5 14653
spec 19857 394 19858
refl 19852
law 19860
subst 19855 19851 19785 19859 19861
spec 14662 19520 14663
subst 19850 19852 19786 19862 19863
+ 394 13
+ 127 19865
+ 542 6387
+ 142 19867
= 19868 143
= 19867 1
+ 1 505
+ 5 14070
= 19872 8
refl 19871
law 19874
subst 19873 505 19520 19622 19875
spec 5927 5 19815
subst 19870 19871 19846 19876 19877
refl 19866
law 19879
subst 19869 19865 19846 19878 19880
+ 19843 1
+ 142 2545
= 19882 19883
= 6462 14649
all 19885
spec 23 127 1967
spec 19886 394 19887
spec 19884 13 19888
subst 19845 19866 19847 19881 19889
subst 19845 19847 19786 19864 19890
+ 19784 8
+ 19843 18
= 19893 19882
refl 19892
law 19895
subst 19894 8 13 6409 19896
+ 1 18
= 19779 19898
refl 19776
law 19900
subst 19899 19764 19784 19806 19901
subst 19783 19892 19842 19897 19902
subst 19783 19842 19786 19891 19903
subst 19783 19786 19787 19841 19904
subst 19782 128 17 19511 19905
subst 19780 505 142 19501 19906
mp 19777 19778 19907
intro 19908
mp 19775 1967 19909
intro 19910
gen 19911
mp 131 1967 19912
intro 19913
dne 19914
mp 19769 1967 19915
intro 19916
gen 19917
mp 146 1967 19918
intro 19919
dne 19920
intro 19921
intro 19922
gen 19923
gen 19924
gen 19925
gen 19926
mp 160 19763 19927
intro 19928
= 14660 17
spec 7818 8 1967
+ 394 18
= 19932 1
= 19932 13
= 1 11950
subst 19935 6319 127 1967 12091
subst 3198 127 6319 19936 11171
+ 1 18863
+ 11950 5
= 1 19939
= 19939 1
+ 12275 5
= 19942 1
+ 5 5553
spec 32 142 14512
+ 17 505
= 19946 25
spec 5679 1 5680
refl 14661
law 19949
subst 19947 143 5553 19948 19950
+ 12275 1
+ 17 2530
= 19952 19953
spec 9360 142 9361
spec 19954 1 19955
subst 19943 14661 19944 19951 19956
subst 19943 19944 19938 19945 19957
= 19939 13
spec 5679 5 5680
refl 6451
law 19961
subst 19959 6319 18863 19960 19962
subst 19941 19455 19938 19958 19963
subst 19940 6451 19938 19964 19962
+ 142 13
+ 394 6387
= 19967 1
+ 5 11950
= 19969 8
refl 19834
law 19971
subst 19970 6319 18863 19960 19972
spec 5928 1 5929
spec 14651 5 19974
subst 19968 19834 19938 19973 19975
= 19932 2530
refl 14660
law 19978
subst 19977 8 13 6409 19979
subst 19933 19966 19938 19976 19980
subst 19933 19938 6451 19965 19981
subst 19934 6319 127 19937 19982
subst 19933 128 17 19511 19983
mp 19930 19931 19984
intro 19985
mp 7820 1967 19986
intro 19987
gen 19988
mp 131 1967 19989
intro 19990
dne 19991
mp 13778 1967 19992
intro 19993
gen 19994
mp 131 1967 19995
intro 19996
dne 19997
intro 19998
intro 19999
gen 20000
gen 20001
gen 20002
mp 141 19929 20003
intro 20004
= 5469 1
spec 121 0 1967
= 9506 1
subst 20008 5 1 1967 5471
mp 20006 20007 20009
intro 20010
intro 20011
gen 20012
gen 20013
mp 126 20005 20014
intro 20015
= 8407 208
spec 115 51 1967
= 1 6
subst 20019 208 246 8436 19254
subst 8412 246 208 20020 8409
mp 20017 20018 20021
intro 20022
gen 20023
mp 118 20016 20024
intro 20025
spec 110 1 1967
mp 3 20027 4746
intro 20028
gen 20029
mp 113 20026 20030
intro 20031
= 8413 1
spec 105 0 1967
mp 20033 20034 8418
intro 20035
gen 20036
mp 108 20032 20037
intro 20038
* 1 0
= 20040 0
spec 100 0 1967
mul0 1
law 20043
mp 20041 20042 20044
intro 20045
gen 20046
mp 103 20039 20047
intro 20048
spec 95 1 1967
mp 56 20050 8429
intro 20051
gen 20052
mp 98 20049 20053
intro 20054
spec 90 51 1967
mp 53 20056 9045
intro 20057
gen 20058
mp 93 20055 20059
intro 20060
* 69 208
* 17 236
= 20062 20063
imp 84 20064
all 20065
* 59 0
* 5 20040
= 20067 20068
ind 84
* 69 0
= 20071 1
= 4530 70
= 1 5057
refl 20040
law 20075
subst 20074 20040 0 20044 20076
refl 5057
law 20078
subst 20073 0 20040 20077 20079
= 1 4530
mul0 5
law 20082
subst 20081 5057 0 20083 20079
subst 4162 5057 20068 20080 20084
mul0 59
law 20086
subst 20072 0 20068 20085 20087
mp 20069 20070 20088
* 378 6
= 20090 1
+ 82 69
* 378 5
+ 20093 378
= 20094 1
+ 83 69
+ 17289 378
= 20097 1
+ 59 5
* 17 20099
+ 69 17
* 127 20101
= 20102 268
= 1 18838
mulS 5 1
law 20105
refl 236
law 20107
subst 20104 236 20099 20106 20108
refl 20100
law 20110
subst 20103 20099 236 20109 20111
= 1 20102
* 127 818
+ 17289 268
= 20114 20115
spec 15067 59 15068
spec 20116 5 20117
subst 20113 20100 20096 20118 20111
subst 20098 20100 20063 20112 20119
= 20094 16462
refl 20092
law 20122
subst 20121 82 83 1967 20123
subst 20095 20096 20063 20120 20124
mulS 69 1
law 20126
subst 20091 20092 20063 20125 20127
intro 20128
gen 20129
mp 20066 20089 20130
gen 20131
gen 20132
mp 87 20061 20133
intro 20134
* 6419 5
= 20136 1
* 1 18
* 5 6419
= 20139 1
+ 3236 64
+ 2846 1069
= 20142 1
+ 70 64
+ 163 1069
= 20145 800
spec 66 1 1967
spec 65 5 20147
refl 20144
law 20149
subst 20146 64 59 20148 20150
= 20142 18916
spec 65 17 20147
refl 20141
law 20154
subst 20152 3236 70 20153 20155
subst 20143 20144 77 20151 20156
* 5 128
+ 2846 59
= 20158 20159
spec 73 17 9052
spec 20160 5 20161
subst 20140 20141 77 20157 20162
* 6419 1
* 1 6419
= 20164 20165
spec 66 18 1967
spec 20166 1 20167
subst 20137 20138 77 20163 20168
gen 20169
gen 20170
gen 20171
mp 81 20135 20172
intro 20173
* 17 19041
+ 69 235
= 20175 20176
imp 72 20177
all 20178
* 5 8413
+ 59 5057
= 20180 20181
ind 72
* 17 5469
= 20184 1
= 69 1
+ 59 0
+ 69 0
= 20188 818
refl 20187
law 20190
subst 20189 0 5057 20084 20191
= 1 20188
add0 59
law 20194
subst 20193 20187 59 20195 20191
subst 20186 20187 20181 20192 20196
= 20184 70
refl 20180
law 20199
subst 20198 8413 1 8418 20200
subst 20185 59 20181 20197 20201
mp 20182 20183 20202
* 127 19056
= 20204 1
* 17 9
* 127 19054
= 20207 1
+ 68 17
* 127 18
+ 20210 127
= 20211 1
+ 71 17
+ 378 163
+ 20214 127
= 20215 1
+ 70 17
+ 69 20217
+ 163 127
+ 378 20219
= 20220 787
mulS 17 1
law 20222
subst 18759 235 20217 20223 18761
refl 20218
law 20225
subst 20221 20217 235 20224 20226
+ 20214 1
+ 378 800
= 20228 20229
+ 4800 1
+ 751 8
= 20231 20232
all 20233
spec 23 69 1967
spec 20234 70 20235
spec 20230 17 20236
subst 20216 20218 20176 20227 20237
= 20211 5971
refl 20209
law 20240
subst 20239 68 71 1967 20241
subst 20212 20213 20176 20238 20242
mulS 17 8
law 20244
subst 20208 20209 20176 20243 20245
= 20204 268
refl 20175
law 20248
subst 20247 19041 9 19059 20249
subst 20205 20206 20176 20246 20250
intro 20251
gen 20252
mp 20179 20203 20253
gen 20254
gen 20255
mp 75 20174 20256
intro 20257
= 236 18050
imp 65 20259
all 20260
= 20040 48
ind 65
= 5057 1
subst 20264 0 48 11568 20044
mp 20262 20263 20265
= 18838 1
= 20101 1
+ 64 5
* 6 17
= 1 20270
spec 62 1 1967
spec 61 5 20272
refl 18050
law 20274
subst 20271 18050 20269 20273 20275
= 20101 42
refl 20099
law 20278
subst 20277 59 64 1967 20279
subst 20268 20269 18050 20276 20280
subst 20267 20099 18050 20281 20106
intro 20282
gen 20283
mp 20261 20266 20284
gen 20285
mp 67 20258 20286
intro 20287
* 6 208
+ 236 208
= 20289 20290
imp 61 20291
all 20292
+ 20040 0
= 18168 20294
ind 61
= 18172 1
+ 5057 0
= 1 20298
add0 20040
law 20300
refl 20294
law 20302
subst 20299 20294 20040 20301 20303
subst 4162 20040 20294 20304 20077
subst 20297 0 20294 20305 18176
mp 20295 20296 20306
* 183 6
= 20308 1
+ 11767 183
= 20310 1
+ 60 6
+ 69 5
+ 20313 183
= 20314 1
+ 60 5
s 20316
+ 20313 17
s 20318
= 20319 1
+ 20099 1
s 20321
+ 20101 5
s 20323
= 20324 1
+ 20099 208
+ 20101 6
= 20327 19279
refl 20326
law 20329
subst 20328 20099 236 20109 20330
= 1 20327
addS 20099 1
law 20333
subst 20332 20326 20322 20334 20330
subst 20325 20326 20290 20331 20335
= 20319 208
+ 20313 1
+ 818 5
= 20338 20339
+ 475 1
+ 787 5
= 20341 20342
all 20343
spec 29 59 1967
spec 20344 1 20345
spec 20340 5 20346
refl 20317
law 20348
subst 20337 20316 20321 20347 20349
subst 20320 20322 20290 20336 20350
addS 60 5
law 20352
subst 20315 20317 20290 20351 20353
= 20310 19283
subst 20355 58 60 1967 18292
subst 20311 20312 20290 20354 20356
mulS 6 1
law 20358
subst 20309 18290 20290 20357 20359
intro 20360
gen 20361
mp 20293 20307 20362
gen 20363
mp 63 20288 20364
intro 20365
* 51 208
= 20367 208
imp 56 20368
all 20369
* 51 0
= 20371 0
ind 56
mul0 51
law 20374
mp 20372 20373 20375
* 51 6
= 20377 1
+ 55 51
+ 8373 51
= 20380 1
+ 55 0
s 20382
+ 8373 0
s 20384
= 20385 1
subst 8428 55 1 1967 8431
= 20385 208
add0 55
law 20389
refl 20383
law 20391
subst 20388 20382 55 20390 20392
subst 20386 8397 208 20387 20393
addS 55 0
law 20395
subst 20381 20383 208 20394 20396
mulS 51 1
law 20398
subst 20378 20379 208 20397 20399
intro 20400
gen 20401
mp 20370 20376 20402
mp 57 20366 20403
intro 20404
= 9041 1
+ 20040 1
+ 5057 5
= 20408 1
= 20408 13
refl 20407
law 20411
subst 20410 20040 0 20044 20412
subst 20409 2 1 4746 20413
mulS 1 0
law 20415
subst 20406 20407 1 20414 20416
gen 20417
mp 54 20405 20418
intro 20419
* 0 208
= 20421 0
imp 49 20422
all 20423
= 1227 0
ind 49
mp 20425 20426 9195
* 0 6
= 20428 1
+ 48 0
+ 4749 0
= 20431 1
add0 48
law 20433
subst 20432 48 0 1967 20434
mulS 0 1
law 20436
subst 20429 20430 0 20435 20437
intro 20438
gen 20439
mp 20424 20427 20440
mp 50 20420 20441
intro 20442
= 128 25
imp 20444 10712
= 143 8
imp 20446 4815
all 20447
spec 40 17 1967
spec 20448 5 20449
spec 20445 1 20450
= 150 1
= 5936 1
spec 14 5 8408
subst 20453 13 8 20454 1967
subst 20452 42 8 20455 5974
mp 36 20451 20456
intro 20457
gen 20458
gen 20459
gen 20460
mp 47 20443 20461
intro 20462
+ 17 208
= 20464 19041
imp 20465 37
imp 38 20466
all 20467
= 5469 8413
imp 20469 119
ind 38
subst 20008 8413 1 8418 1967
subst 768 5469 1 20472 19295
intro 20473
mp 20470 20471 20474
= 19328 9
inj 25 8
law 20477
+ 127 6
= 20479 1
subst 20480 19041 9 19059 1967
= 1 20479
addS 17 1
law 20483
refl 20464
law 20485
subst 20482 20464 19328 20484 20486
subst 19331 20464 9 20481 20487
mp 20476 20478 20488
mp 36 1967 20489
intro 20490
intro 20491
gen 20492
mp 20468 20475 20493
gen 20494
gen 20495
mp 41 20463 20496
intro 20497
+ 127 18
= 20499 1
+ 6419 5
= 20501 1
+ 6387 1
+ 6516 1
= 20504 14915
spec 9360 17 9361
spec 20505 1 20506
= 20501 13
spec 5972 5 5973
refl 19
law 20510
subst 20508 18 6387 20509 20511
subst 20502 20503 31 20507 20512
= 1 20501
+ 6419 1
= 20515 14914
spec 14938 5 14939
spec 20516 1 20517
subst 20514 19 20 20518 20511
subst 20500 19 31 20513 20519
gen 20520
gen 20521
gen 20522
mp 35 20498 20523
intro 20524
+ 17 13
+ 150 17
= 1 20527
spec 14938 1 14939
spec 9359 5 20529
refl 26
law 20531
subst 20528 26 20526 20530 20532
= 20499 128
refl 20
law 20535
subst 20534 8 13 6409 20536
subst 20500 20526 26 20533 20537
subst 20502 20 26 20538 20518
gen 20539
gen 20540
gen 20541
mp 30 20525 20542
intro 20543
+ 18 208
+ 17 19041
= 20545 20546
imp 21 20547
all 20548
+ 8 0
+ 5 8413
= 20550 20551
ind 21
+ 18 0
= 20554 1
= 18 25
= 1 5469
refl 8413
law 20558
subst 20557 8413 1 8418 20559
refl 8
law 20561
subst 20556 1 8413 20560 20562
add0 8
law 20564
subst 20555 8 20551 20563 20565
mp 20552 20553 20566
+ 6419 6
= 20568 1
s 19
s 20501
= 20571 1
s 20
s 20499
= 20574 1
+ 17 9
+ 127 19054
= 20577 128
refl 20576
law 20579
subst 20578 9 19041 19062 20580
= 1 20577
addS 17 8
law 20583
subst 20582 20576 20573 20584 20580
subst 20575 20576 20546 20581 20585
= 20571 208
refl 20570
law 20588
subst 20587 19 20 1967 20589
subst 20572 20573 20546 20586 20590
addS 18 1
law 20592
subst 20569 20570 20546 20591 20593
intro 20594
gen 20595
mp 20549 20567 20596
gen 20597
gen 20598
mp 24 20544 20599
intro 20600
= 19041 16641
imp 14 20602
all 20603
= 8413 2
ind 14
= 1 6452
refl 2
law 20608
subst 20607 2 1 4746 20609
subst 20006 1 2 20610 8418
mp 20605 20606 20611
s 13
= 1 16644
spec 11 1 1967
spec 10 5 20615
subst 20614 16641 20613 20616 16669
= 19054 208
refl 9
law 20619
subst 20618 8 13 1967 20620
subst 19055 20613 16641 20617 20621
subst 19291 9 16641 20622 19059
intro 20623
gen 20624
mp 20604 20612 20625
gen 20626
mp 16 20601 20627
intro 20628
+ 6 208
s 19041
= 20630 20631
imp 10 20632
all 20633
+ 208 0
= 20635 8414
ind 10
+ 6 0
= 20638 1
subst 19232 1 8413 20560 19254
add0 208
law 20641
subst 20639 208 8414 20640 20642
mp 20636 20637 20643
+ 183 6
= 20645 1
s 7
s 16647
= 20648 1
s 9
s 19054
= 20651 208
refl 20650
law 20653
subst 20652 9 19041 19062 20654
= 20648 208
refl 20647
law 20657
subst 20656 7 9 1967 20658
subst 20649 20650 20631 20655 20659
addS 6 1
law 20661
subst 20646 20647 20631 20660 20662
intro 20663
gen 20664
mp 20634 20644 20665
gen 20666
mp 12 20629 20667
intro 20668
+ 0 208
= 20670 208
imp 3 20671
all 20672
= 9190 0
ind 3
mp 20674 20675 9192
+ 0 6
= 20677 1
s 2
s 6452
= 20680 208
refl 20679
law 20682
subst 20681 2 1 1967 20683
addS 0 1
law 20685
subst 20678 20679 208 20684 20686
intro 20687
gen 20688
mp 20673 20676 20689
mp 4 20669 20690"
open FactorMemKernel.ReplayBlock
theorem goalOk : allowed FactorMemKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorMemKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorMemKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorMemKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorMemKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorMemKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorMemKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorMemKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorMemKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorMemKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FactorMemKernel.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FactorMemKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FactorMemKernel.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take FactorMemKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take FactorMemKernel.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take FactorMemKernel.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done FactorMemKernel.Theory.pa target part14.rest := by decide +kernel
theorem verified : FactorMemKernel.accept FactorMemKernel.Theory.pa target certificate := 
  finish FactorMemKernel.Theory.pa target certificate goalOk
    (link FactorMemKernel.Theory.pa target (start certificate) 24 result0
    (link FactorMemKernel.Theory.pa target part0.rest 11 result1
    (link FactorMemKernel.Theory.pa target part1.rest 12 result2
    (link FactorMemKernel.Theory.pa target part2.rest 2 result3
    (link FactorMemKernel.Theory.pa target part3.rest 2 result4
    (link FactorMemKernel.Theory.pa target part4.rest 2 result5
    (link FactorMemKernel.Theory.pa target part5.rest 5 result6
    (link FactorMemKernel.Theory.pa target part6.rest 6 result7
    (link FactorMemKernel.Theory.pa target part7.rest 7 result8
    (link FactorMemKernel.Theory.pa target part8.rest 13 result9
    (link FactorMemKernel.Theory.pa target part9.rest 9 result10
    (link FactorMemKernel.Theory.pa target part10.rest 13 result11
    (link FactorMemKernel.Theory.pa target part11.rest 7 result12
    (link FactorMemKernel.Theory.pa target part12.rest 10 result13
    (link FactorMemKernel.Theory.pa target part13.rest 8 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  FactorMemKernel.export_negative verified FactorMemKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))))))))))) :=
  FactorMemKernel.export_correct verified FactorMemKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorMemReplay

-- FactorMemPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorMemReplay
open FactorMemKernel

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

end FactorMemReplay
