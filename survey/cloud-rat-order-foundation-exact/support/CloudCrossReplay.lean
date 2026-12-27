-- Self-contained CloudCrossKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CloudCrossKernel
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

end CloudCrossKernel



namespace CloudCrossKernel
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

end CloudCrossKernel



namespace CloudCrossKernel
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

end CloudCrossKernel



namespace CloudCrossKernel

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

end CloudCrossKernel



namespace CloudCrossKernel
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

end CloudCrossKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CloudCrossKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CloudCrossKernel.Term.var
  | "z" => some ``CloudCrossKernel.Term.zero
  | "s" => some ``CloudCrossKernel.Term.succ
  | "+" => some ``CloudCrossKernel.Term.add
  | "*" => some ``CloudCrossKernel.Term.mul
  | "bot" => some ``CloudCrossKernel.Form.bot
  | "=" => some ``CloudCrossKernel.Form.eq
  | "in" => some ``CloudCrossKernel.Form.mem
  | "imp" => some ``CloudCrossKernel.Form.imp
  | "all" => some ``CloudCrossKernel.Form.allN
  | "allS" => some ``CloudCrossKernel.Form.allS
  | "refl" => some ``CloudCrossKernel.Law.refl
  | "inj" => some ``CloudCrossKernel.Law.injective
  | "nz" => some ``CloudCrossKernel.Law.nonzero
  | "add0" => some ``CloudCrossKernel.Law.addZero
  | "addS" => some ``CloudCrossKernel.Law.addSucc
  | "mul0" => some ``CloudCrossKernel.Law.mulZero
  | "mulS" => some ``CloudCrossKernel.Law.mulSucc
  | "?" => some ``CloudCrossKernel.Proof.hole
  | "hyp" => some ``CloudCrossKernel.Proof.hyp
  | "law" => some ``CloudCrossKernel.Proof.law
  | "intro" => some ``CloudCrossKernel.Proof.intro
  | "mp" => some ``CloudCrossKernel.Proof.app
  | "dne" => some ``CloudCrossKernel.Proof.dne
  | "gen" => some ``CloudCrossKernel.Proof.genN
  | "genS" => some ``CloudCrossKernel.Proof.genS
  | "spec" => some ``CloudCrossKernel.Proof.specN
  | "specS" => some ``CloudCrossKernel.Proof.specS
  | "subst" => some ``CloudCrossKernel.Proof.subst
  | "ind" => some ``CloudCrossKernel.Proof.ind
  | "comp" => some ``CloudCrossKernel.Proof.comp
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

end CloudCrossKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CloudCrossKernel.ReplayBlock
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

end CloudCrossKernel.ReplayBlock


namespace CloudCrossReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CloudCrossKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
= 3 10
imp 11 6
all 12
imp 13 6
v n3
* 10 15
v n9
= 16 17
v n2
* 10 19
v n8
= 20 21
v n4
v n1
* 23 24
v n7
= 25 26
* 23 2
= 28 4
* 24 2
= 30 10
imp 31 6
all 32
imp 33 6
= 30 23
imp 35 6
all 36
imp 37 6
= 2 1
imp 38 39
imp 34 40
all 41
= 30 15
imp 43 6
all 44
imp 45 6
= 30 19
imp 47 6
all 48
imp 49 6
imp 50 39
imp 46 51
all 52
= 3 15
imp 54 6
all 55
imp 56 6
= 3 24
imp 58 6
all 59
imp 60 6
* 17 4
* 26 21
= 62 63
= 15 24
= 19 2
imp 66 6
imp 65 67
imp 68 6
imp 64 69
imp 69 64
imp 71 6
imp 70 72
imp 73 6
imp 61 74
imp 57 75
imp 53 76
imp 42 77
imp 29 78
imp 27 79
imp 22 80
imp 18 81
imp 14 82
imp 9 83
all 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93"
noncomputable def certificate : CloudCrossKernel.Proof :=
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
= 7 17
imp 241 89
all 242
imp 243 89
imp 210 244
all 245
all 246
imp 196 89
imp 248 214
all 249
all 250
s 137
+ 252 1
= 253 122
imp 254 89
all 255
imp 256 89
+ 51 1
= 258 17
imp 259 89
all 260
imp 261 89
s 156
+ 263 1
= 264 158
imp 265 89
all 266
imp 267 89
imp 118 268
imp 262 269
imp 257 270
all 271
all 272
all 273
all 274
= 258 122
imp 276 89
all 277
imp 278 89
= 69 70
imp 280 114
imp 279 281
all 282
all 283
all 284
= 258 5
imp 286 89
all 287
imp 288 89
= 25 69
imp 290 89
all 291
imp 292 89
imp 289 293
all 294
all 295
= 70 5
imp 297 89
all 298
imp 299 89
imp 202 118
imp 300 301
all 302
all 303
= 48 5
imp 305 89
all 306
imp 307 89
imp 308 201
all 309
= 59 17
imp 311 89
all 312
imp 313 89
imp 314 114
imp 300 315
all 316
all 317
imp 226 89
all 319
imp 320 89
imp 321 201
all 322
imp 314 314
imp 102 324
all 325
imp 326 89
imp 92 327
imp 328 89
imp 329 89
imp 102 330
imp 331 89
all 332
imp 289 207
all 334
= 258 6
imp 336 89
all 337
imp 338 89
all 339
s 122
= 7 341
imp 342 89
all 343
imp 344 89
* 341 1
+ 346 5
= 347 17
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
imp 354 89
all 355
imp 356 89
all 357
all 358
= 7 122
imp 360 89
all 361
imp 362 89
+ 69 1
= 364 122
imp 365 89
imp 363 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 289 374
all 375
all 376
= 17 0
= 1 122
imp 378 379
* 122 1
+ 381 5
= 382 137
imp 383 89
all 384
imp 385 89
imp 386 89
imp 363 387
imp 388 89
imp 279 389
imp 390 89
imp 380 391
imp 392 89
imp 368 393
all 394
all 395
all 396
all 397
= 5 0
= 1 17
imp 399 400
+ 70 5
= 402 122
imp 403 89
all 404
imp 405 89
imp 406 89
imp 244 407
imp 408 89
imp 262 409
imp 410 89
imp 401 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
imp 183 118
all 419
all 420
= 59 122
imp 422 89
all 423
imp 424 89
= 59 137
imp 426 89
all 427
imp 428 89
imp 425 314
imp 429 430
all 431
imp 432 89
imp 314 433
imp 434 89
imp 435 89
imp 425 436
imp 437 89
imp 429 314
imp 425 439
all 440
imp 441 89
imp 425 442
imp 443 89
imp 444 89
imp 314 445
imp 446 89
imp 438 447
all 448
all 449
all 450
= 381 17
imp 452 89
all 453
imp 454 89
= 381 18
imp 456 89
all 457
imp 458 89
= 381 5
imp 460 89
all 461
imp 462 89
imp 459 463
imp 455 464
all 465
all 466
all 467
imp 459 455
imp 463 469
all 470
all 471
all 472
+ 17 158
+ 0 381
= 474 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 482 300
all 483
all 484
v n5
* 486 5
+ 137 487
* 486 1
+ 122 489
= 488 490
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
+ 122 487
+ 17 489
= 498 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
= 488 499
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 506 513
imp 497 514
all 515
all 516
all 517
all 518
* 137 5
+ 122 520
* 137 1
+ 17 522
= 521 523
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
+ 17 520
+ 122 522
= 531 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 530 539
all 540
all 541
all 542
= 522 122
imp 544 89
all 545
imp 546 89
imp 530 506
imp 547 548
all 549
all 550
all 551
all 552
imp 300 482
all 554
all 555
= 59 486
imp 557 89
all 558
imp 559 89
imp 560 314
imp 429 561
all 562
imp 563 89
imp 429 564
imp 565 89
imp 566 89
imp 425 567
imp 568 89
imp 425 561
all 570
imp 571 89
imp 429 572
imp 573 89
imp 574 89
imp 314 575
imp 576 89
imp 569 577
imp 497 578
all 579
all 580
all 581
all 582
imp 378 399
= 7 137
imp 585 89
all 586
imp 587 89
* 122 17
+ 589 1
= 590 137
imp 591 89
imp 588 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 279 597
imp 598 89
imp 584 599
imp 600 89
imp 368 601
all 602
all 603
all 604
all 605
imp 399 201
imp 262 371
imp 608 89
imp 607 609
imp 610 89
imp 611 89
all 612
imp 613 89
all 614
all 615
s 486
= 253 617
imp 618 89
all 619
imp 620 89
* 252 5
+ 622 122
= 623 486
* 252 1
+ 625 17
= 626 486
imp 627 214
imp 624 628
imp 621 629
all 630
all 631
all 632
all 633
all 634
all 635
+ 341 1
= 637 486
imp 638 89
all 639
imp 640 89
* 137 122
+ 642 17
= 643 486
imp 644 89
imp 641 645
imp 646 89
= 7 486
imp 648 89
all 649
imp 650 89
+ 520 1
= 652 486
imp 653 89
imp 651 654
imp 655 89
= 122 5
= 17 1
imp 658 89
imp 657 659
imp 660 89
imp 656 661
imp 647 662
all 663
all 664
all 665
all 666
all 667
all 668
imp 393 368
imp 601 670
imp 279 671
all 672
all 673
all 674
all 675
imp 393 365
imp 601 677
all 678
all 679
all 680
all 681
+ 137 381
= 474 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 413 690
all 691
all 692
all 693
= 122 0
= 5 17
imp 695 696
= 258 137
imp 698 89
all 699
imp 700 89
= 179 137
imp 702 89
all 703
imp 704 89
+ 522 17
= 706 122
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 701 713
imp 714 89
imp 697 715
imp 716 89
imp 560 439
all 718
imp 719 89
imp 425 720
imp 721 89
imp 722 89
imp 429 723
imp 724 89
imp 577 725
imp 717 726
all 727
all 728
all 729
all 730
= 25 122
imp 732 89
all 733
imp 734 89
imp 438 89
all 736
imp 737 89
imp 735 738
all 739
all 740
all 741
all 738
all 743
imp 300 463
imp 455 745
all 746
all 747
all 748
* 589 1
= 750 158
imp 751 89
all 752
imp 753 89
imp 300 754
all 755
all 756
all 757
imp 378 89
imp 754 300
imp 759 760
all 761
all 762
all 763
= 381 486
imp 765 89
all 766
imp 767 89
= 381 137
imp 769 89
all 770
imp 771 89
v n6
= 59 773
imp 774 89
all 775
imp 776 89
imp 560 429
imp 777 778
all 779
imp 780 89
imp 772 781
imp 782 89
imp 783 89
imp 768 784
imp 785 89
* 17 486
= 59 787
imp 788 89
all 789
imp 790 89
* 17 137
= 59 792
imp 793 89
all 794
imp 795 89
* 17 122
= 59 797
imp 798 89
all 799
imp 800 89
imp 796 801
imp 791 802
imp 786 803
all 804
all 805
all 806
all 807
all 808
imp 114 300
all 810
all 811
= 1 51
imp 314 813
imp 425 814
all 815
= 55 17
imp 817 89
all 818
imp 819 89
= 59 51
imp 821 89
all 822
imp 823 89
imp 314 824
imp 425 825
all 826
imp 827 89
imp 97 828
imp 829 89
imp 830 89
imp 820 831
imp 832 89
imp 816 833
all 834
all 835
= 381 69
imp 837 89
all 838
imp 839 89
imp 455 840
all 841
all 842
all 843
imp 425 813
imp 314 845
all 846
= 59 589
imp 848 89
all 849
imp 850 89
imp 851 425
imp 425 851
imp 853 89
imp 852 854
imp 855 89
imp 847 856
all 857
all 858
all 859
imp 429 813
imp 560 861
all 862
= 158 70
= 522 5
imp 865 89
all 866
imp 867 89
imp 864 868
imp 863 869
all 870
all 871
all 872
all 873
imp 816 847
all 875
all 876
* 5 17
= 381 878
imp 879 661
imp 289 880
imp 279 881
imp 816 882
imp 863 883
all 884
all 885
all 886
all 887
= 258 69
imp 889 89
all 890
imp 891 89
imp 289 892
imp 262 893
all 894
all 895
= 258 773
imp 897 89
all 898
imp 899 89
= 258 486
imp 901 89
all 902
imp 903 89
* 486 122
v n9
= 905 906
* 486 17
v n8
= 908 909
v n7
= 520 911
= 522 773
* 906 773
* 911 909
= 914 915
imp 916 879
imp 879 916
imp 918 89
imp 917 919
imp 920 89
imp 913 921
imp 912 922
imp 910 923
imp 907 924
imp 904 925
imp 900 926
all 927
all 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
all 936
imp 661 916
imp 916 661
hyp
imp 560 813
imp 777 941
all 942
imp 429 814
all 944
= 522 797
= 137 17
= 122 1
imp 948 89
imp 947 949
imp 950 89
imp 946 951
imp 289 952
imp 701 953
imp 945 954
imp 943 955
= 59 911
imp 957 89
all 958
imp 959 89
imp 777 813
imp 960 961
all 962
* 5 137
= 489 964
= 486 5
= 137 1
imp 967 89
imp 966 968
imp 969 89
imp 965 970
imp 289 971
imp 904 972
imp 816 973
imp 963 974
all 975
= 59 909
imp 977 89
all 978
imp 979 89
imp 980 861
all 981
* 773 1
= 983 878
= 773 5
imp 985 659
imp 986 89
imp 984 987
imp 289 988
imp 279 989
imp 816 990
imp 982 991
all 992
all 993
spec 887 122 940
spec 994 17 995
spec 976 5 996
spec 956 1 997
mp 863 998 940
mp 816 999 940
mp 279 1000 940
mp 289 1001 940
= 258 911
imp 1003 89
all 1004
imp 1005 89
* 773 137
v n10
= 1007 1008
* 773 122
= 1010 906
= 489 911
* 1008 911
* 909 906
= 1013 1014
imp 1015 946
imp 946 1015
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1012 1020
imp 910 1021
imp 1011 1022
imp 1009 1023
imp 900 1024
imp 1006 1025
= 258 909
imp 1027 89
all 1028
imp 1029 89
* 911 486
v n11
= 1031 1032
* 911 137
= 1034 1008
* 773 5
= 1036 906
= 983 909
* 1032 909
* 906 1008
= 1039 1040
imp 1041 965
imp 965 1041
imp 1043 89
imp 1042 1044
imp 1045 89
imp 1038 1046
imp 1037 1047
imp 1035 1048
imp 1033 1049
imp 1006 1050
imp 1030 1051
all 1052
= 258 906
imp 1054 89
all 1055
imp 1056 89
* 909 773
v n12
= 1058 1059
* 909 17
= 1061 1032
* 911 5
= 1063 1008
* 911 1
= 1065 906
* 1059 906
* 1008 1032
= 1067 1068
imp 1069 984
imp 984 1069
imp 1071 89
imp 1070 1072
imp 1073 89
imp 1066 1074
imp 1064 1075
imp 1062 1076
imp 1060 1077
imp 1030 1078
imp 1057 1079
all 1080
all 1081
= 258 1008
imp 1083 89
all 1084
imp 1085 89
* 906 122
v n13
= 1087 1088
* 906 17
= 1090 1059
* 909 5
= 1092 1032
* 909 1
= 1094 1008
* 1088 1008
* 1032 1059
= 1096 1097
imp 1098 879
imp 879 1098
imp 1100 89
imp 1099 1101
imp 1102 89
imp 1095 1103
imp 1093 1104
imp 1091 1105
imp 1089 1106
imp 1057 1107
imp 1086 1108
all 1109
all 1110
all 1111
= 258 1032
imp 1113 89
all 1114
imp 1115 89
* 1008 122
v n14
= 1117 1118
* 1008 17
= 1120 1088
= 520 1059
= 522 1032
* 1118 1032
* 1059 1088
= 1124 1125
imp 1126 879
imp 879 1126
imp 1128 89
imp 1127 1129
imp 1130 89
imp 1123 1131
imp 1122 1132
imp 1121 1133
imp 1119 1134
imp 904 1135
imp 1116 1136
all 1137
all 1138
all 1139
all 1140
v n15
= 905 1142
= 908 1118
= 520 1088
= 522 1059
* 1142 1059
* 1088 1118
= 1147 1148
imp 1149 879
imp 879 1149
imp 1151 89
imp 1150 1152
imp 1153 89
imp 1146 1154
imp 1145 1155
imp 1144 1156
imp 1143 1157
imp 904 1158
imp 900 1159
all 1160
all 1161
all 1162
all 1163
all 1164
v n16
= 905 1166
= 908 1142
= 520 1118
* 1166 773
* 1118 1142
= 1170 1171
imp 1172 879
imp 879 1172
imp 1174 89
imp 1173 1175
imp 1176 89
imp 913 1177
imp 1169 1178
imp 1168 1179
imp 1167 1180
imp 904 1181
imp 900 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
v n17
= 905 1190
= 908 1166
* 1190 773
* 911 1166
= 1193 1194
imp 1195 879
imp 879 1195
imp 1197 89
imp 1196 1198
imp 1199 89
imp 913 1200
imp 912 1201
imp 1192 1202
imp 1191 1203
imp 904 1204
imp 900 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
v n18
= 905 1214
* 1214 773
= 1216 915
imp 1217 879
imp 879 1217
imp 1219 89
imp 1218 1220
imp 1221 89
imp 913 1222
imp 912 1223
imp 910 1224
imp 1215 1225
imp 904 1226
imp 900 1227
all 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
spec 936 906 940
spec 1236 909 1237
spec 1213 911 1238
spec 1189 773 1239
spec 1165 486 1240
spec 1141 137 1241
spec 1112 122 1242
spec 1082 17 1243
spec 1053 5 1244
spec 1026 1 1245
mp 900 1246 940
mp 904 1247 940
mp 907 1248 940
mp 910 1249 940
mp 912 1250 940
mp 913 1251 940
mp 917 940 940
intro 1253
intro 1254
mp 920 1252 1255
intro 1256
dne 1257
mp 916 1258 940
mp 879 1002 1259
intro 1260
mp 939 940 1261
mp 918 940 940
intro 1263
intro 1264
mp 920 1252 1265
intro 1266
dne 1267
= 520 1
mp 658 940 940
intro 1270
intro 1271
mp 660 940 1272
intro 1273
dne 1274
refl 17
law 1276
subst 379 17 1 1275 1277
refl 59
law 1279
subst 280 1 17 1278 1280
= 520 64
mp 657 940 940
intro 1283
intro 1284
mp 660 940 1285
intro 1286
dne 1287
refl 381
law 1289
subst 1282 122 5 1288 1290
subst 1269 59 878 1281 1291
mp 879 1268 1292
intro 1293
mp 938 1262 1294
intro 1295
intro 1296
intro 1297
intro 1298
intro 1299
intro 1300
intro 1301
intro 1302
intro 1303
intro 1304
intro 1305
gen 1306
gen 1307
gen 1308
gen 1309
gen 1310
gen 1311
gen 1312
gen 1313
gen 1314
gen 1315
intro 1316
* 486 137
* 1318 381
* 1318 878
= 1319 1320
* 773 486
= 258 1322
imp 1323 89
all 1324
imp 1325 89
* 911 773
= 258 1327
imp 1328 89
all 1329
imp 1330 89
* 1322 520
* 1322 1
= 1332 1333
imp 1334 1269
imp 1331 1335
* 909 911
= 258 1337
imp 1338 89
all 1339
imp 1340 89
* 1327 5
* 1327 1
= 1342 1343
imp 1344 114
imp 1341 1345
all 1346
spec 284 1318 940
spec 1347 381 1348
spec 1336 878 1349
= 258 1063
imp 1351 89
all 1352
imp 1353 89
imp 289 1354
imp 1006 1355
spec 895 486 940
spec 1356 137 1357
mp 900 1358 940
mp 904 1359 940
mp 1326 1350 1360
= 1332 1
= 1013 1
* 1322 797
= 1 1364
= 1364 1
* 520 908
* 908 1010
= 1368 1
* 911 908
* 909 1010
= 1371 1094
refl 1370
law 1373
subst 1372 908 909 940 1374
* 1 1010
= 1368 1376
refl 1367
law 1378
subst 1377 520 911 940 1379
subst 1369 1370 915 1375 1380
* 137 486
* 17 1382
* 5 1383
= 1 1368
* 964 787
* 122 773
* 787 1387
= 1388 1
* 137 787
* 5 1390
* 486 1387
* 17 1392
= 1393 70
= 1392 1
* 792 486
* 122 486
* 1397 1
* 122 489
= 1398 1399
* 520 1
* 137 59
= 1401 1402
all 1403
spec 86 17 940
spec 1404 137 1405
spec 1400 486 1406
* 156 486
* 905 773
* 1 773
= 1409 1410
* 1 486
= 489 1412
spec 66 137 940
spec 1413 17 1414
refl 1408
law 1416
subst 1411 156 792 1415 1417
= 1 1409
* 905 1
* 486 381
= 1420 1421
* 1036 1
* 773 59
= 1423 1424
all 1425
spec 86 137 940
spec 1426 17 1427
spec 1422 486 1428
subst 1419 1408 1390 1429 1417
subst 1395 1408 1396 1418 1430
subst 1395 1396 1383 1407 1431
refl 1391
law 1433
subst 1394 1390 1383 1432 1434
* 787 1
* 17 489
= 1436 1437
* 158 1
* 122 59
= 1439 1440
all 1441
spec 86 5 940
spec 1442 137 1443
spec 1438 787 1444
subst 1389 1391 1384 1435 1445
* 964 908
* 787 1010
= 1448 1436
= 983 1410
spec 66 486 940
spec 1450 17 1451
refl 1447
law 1453
subst 1449 908 787 1452 1454
spec 1413 5 1414
subst 1377 520 964 1456 1379
subst 1369 1447 1386 1455 1457
subst 1369 1386 1384 1446 1458
subst 1385 1367 1384 1459 1379
* 1382 878
* 486 773
* 1462 797
= 1463 1
* 5 787
* 137 1465
* 17 1387
* 486 1467
= 1468 1
* 520 787
* 908 1387
* 1 1387
= 1471 1472
refl 1470
law 1474
subst 1473 520 964 1456 1475
= 1 1471
* 908 1
* 486 70
= 1478 1479
spec 1426 5 1427
spec 1480 787 1481
subst 1477 1470 1466 1482 1475
subst 1469 1470 1386 1476 1483
subst 1469 1386 1391 1445 1484
subst 1469 1391 1384 1435 1485
* 486 878
* 137 1487
* 773 797
* 486 1489
= 1490 489
= 1489 1
* 5 908
* 17 1010
= 1494 70
refl 1493
law 1496
subst 1495 908 787 1452 1497
* 5 486
* 1499 17
* 17 773
* 1501 1
* 17 983
= 1502 1503
spec 1442 486 1443
spec 1504 17 1505
* 487 17
* 773 17
* 1508 122
* 1 122
= 1509 1510
spec 1450 5 1451
refl 1507
law 1513
subst 1511 487 1499 1512 1514
= 1 1509
* 1508 1
* 773 70
= 1517 1518
* 1063 1
* 911 59
= 1520 1521
all 1522
spec 86 486 940
spec 1523 5 1524
spec 1519 17 1525
subst 1516 1507 1487 1526 1514
subst 1492 1507 1500 1515 1527
subst 1492 1500 1493 1506 1528
subst 1492 1493 1465 1498 1529
refl 1488
law 1531
subst 1491 1487 1465 1530 1532
* 1462 1
* 486 983
= 1534 1535
spec 1426 486 1427
spec 1536 878 1537
subst 1464 1488 1466 1533 1538
subst 1464 1466 1384 1486 1539
* 1 797
= 1364 1541
spec 1450 137 1451
refl 1320
law 1544
subst 1542 1318 1382 1543 1545
subst 1366 1461 1384 1540 1546
subst 1366 1384 1367 1460 1547
subst 1366 1367 915 1381 1548
subst 1365 1320 915 1549 1545
subst 1363 915 1320 1550 940
* 905 522
* 1007 487
= 1553 1
* 906 522
* 1008 487
* 1008 1
= 1556 1557
refl 1555
law 1559
subst 1558 522 773 940 1560
* 1 487
= 1553 1562
refl 1552
law 1564
subst 1563 905 906 940 1565
subst 1554 1555 914 1561 1566
* 122 1382
* 1 1568
= 1 1553
* 1 137
* 1397 1571
* 137 773
* 1573 1499
= 1574 1
* 1 1382
* 122 1576
* 5 1462
* 137 1578
= 1579 1
* 1510 1382
* 964 1
* 5 522
= 1582 1583
spec 86 1 940
spec 85 122 1585
spec 1584 1382 1586
* 381 1382
* 520 1462
* 1 1462
= 1589 1590
= 522 1571
spec 66 122 940
spec 1592 1 1593
refl 1588
law 1595
subst 1591 381 1510 1594 1596
= 1 1589
* 487 1
* 486 59
= 1599 1600
all 1601
spec 86 122 940
spec 1602 1 1603
spec 1403 1382 1604
subst 1598 1588 1577 1605 1596
subst 1580 1588 1581 1597 1606
subst 1580 1581 1569 1587 1607
* 486 1571
* 122 1609
* 773 1499
* 137 1611
= 1612 522
= 1611 1
* 1 1318
* 5 1322
= 1616 59
refl 1615
law 1618
subst 1617 1318 1382 1543 1619
* 1412 137
* 5 773
* 1622 1
* 5 983
= 1623 1624
spec 85 486 1585
spec 1625 137 1626
* 489 137
* 1036 486
= 1629 1412
spec 1450 1 1451
refl 1628
law 1632
subst 1630 489 1412 1631 1633
= 1 1629
spec 1523 1 1524
spec 1425 137 1636
subst 1635 1628 1609 1637 1633
subst 1614 1628 1621 1634 1638
subst 1614 1621 1615 1627 1639
subst 1614 1615 1576 1620 1640
refl 1610
law 1642
subst 1613 1609 1576 1641 1643
* 1573 1
* 137 983
= 1645 1646
spec 1602 486 1603
spec 1647 1571 1648
subst 1575 1610 1577 1644 1649
subst 1575 1577 1569 1608 1650
* 1397 522
* 1573 487
= 1653 1645
spec 1413 1 1414
refl 1652
law 1656
subst 1654 522 1571 1655 1657
spec 1450 122 1451
subst 1563 905 1397 1659 1565
subst 1554 1652 1572 1658 1660
subst 1554 1572 1569 1651 1661
subst 1570 1552 1569 1662 1565
* 1382 1510
* 1462 964
= 1665 1
* 1 1397
* 137 1667
* 5 1573
* 486 1669
= 1670 1
* 137 1397
* 1 1672
* 486 1573
* 5 1674
= 1675 59
= 1674 1
* 122 137
* 1678 486
* 1382 1
* 137 489
= 1680 1681
spec 1602 137 1603
spec 1682 486 1683
* 642 486
* 1318 773
= 1686 1410
spec 1413 122 1414
refl 1685
law 1689
subst 1687 642 1678 1688 1690
= 1 1686
* 1318 1
* 486 522
= 1693 1694
spec 1426 122 1427
spec 1695 486 1696
subst 1692 1685 1672 1697 1690
subst 1677 1685 1679 1691 1698
subst 1677 1679 1568 1684 1699
refl 1673
law 1701
subst 1676 1672 1568 1700 1702
* 1571 1397
* 1499 1
* 5 489
= 1705 1706
spec 85 137 1585
spec 1707 1397 1708
* 522 1397
* 487 1573
* 1 1573
= 1711 1712
refl 1710
law 1714
subst 1713 522 1571 1655 1715
= 1 1711
spec 1426 1 1427
spec 1601 1397 1718
subst 1717 1710 1668 1719 1715
subst 1671 1710 1704 1716 1720
subst 1671 1704 1673 1709 1721
subst 1671 1673 1569 1703 1722
* 486 1510
* 137 1724
* 773 964
* 486 1726
= 1727 489
= 1726 1
* 1 905
* 5 1007
= 1731 59
refl 1730
law 1733
subst 1732 905 1397 1659 1734
* 1412 122
spec 1625 122 1626
* 489 122
* 1036 137
= 1739 1571
refl 1738
law 1741
subst 1740 489 1412 1631 1742
= 1 1739
spec 1425 122 1636
subst 1744 1738 1724 1745 1742
subst 1729 1738 1736 1743 1746
subst 1729 1736 1730 1737 1747
subst 1729 1730 1667 1735 1748
refl 1725
law 1750
subst 1728 1724 1667 1749 1751
spec 1536 1510 1537
subst 1666 1725 1668 1752 1753
subst 1666 1668 1569 1723 1754
* 1382 381
* 1462 520
= 1757 1534
refl 1756
law 1759
subst 1758 381 1510 1594 1760
* 1 520
= 1332 1762
refl 1319
law 1764
subst 1763 1318 1382 1543 1765
subst 1362 1756 1664 1761 1766
subst 1362 1664 1569 1755 1767
subst 1362 1569 1552 1663 1768
subst 1362 1552 914 1567 1769
subst 1362 914 1320 1551 1770
mp 1321 1361 1771
intro 1772
mp 917 940 1773
subst 1334 381 878 940 1765
subst 1362 1320 915 1549 1775
= 1 1332
subst 1777 1319 914 1770 1765
subst 1363 1319 915 1776 1778
intro 1779
mp 918 1774 1780
intro 1781
intro 1782
intro 1783
intro 1784
intro 1785
intro 1786
intro 1787
gen 1788
gen 1789
gen 1790
gen 1791
gen 1792
gen 1793
gen 1794
gen 1795
gen 1796
gen 1797
mp 937 1317 1798
intro 1799
* 51 51
+ 1801 1
= 1802 69
imp 1803 89
all 1804
imp 1805 89
= 258 1801
imp 1807 89
all 1808
imp 1809 89
= 1802 5
imp 1811 89
all 1812
imp 1813 89
imp 1814 289
imp 1810 1815
imp 118 289
imp 262 1817
all 1818
spec 135 51 940
spec 1819 1801 1820
spec 1816 59 1821
= 51 1801
= 51 1
imp 1824 289
spec 120 51 940
spec 1825 1801 1826
= 1 1801
spec 56 51 940
refl 1801
law 1830
subst 1828 1801 51 1829 1831
mp 1823 1827 1832
mp 1810 1822 1833
= 1802 158
imp 1835 89
all 1836
imp 1837 89
imp 289 1838
imp 279 1839
* 51 17
+ 1841 1
= 1842 520
imp 1843 89
all 1844
imp 1845 89
imp 118 1846
imp 701 1847
all 1848
= 1842 158
imp 1850 89
all 1851
imp 1852 89
imp 118 1853
imp 279 1854
all 1855
all 1856
spec 167 51 940
spec 1857 5 1858
spec 1849 51 1859
spec 1840 1 1860
mp 262 1861 940
mp 289 1862 940
mp 1806 1834 1863
intro 1864
intro 1865
gen 1866
gen 1867
mp 896 1800 1868
intro 1869
= 797 69
= 1678 381
imp 1872 967
imp 701 1873
= 520 522
imp 1875 114
imp 904 1876
all 1877
spec 284 17 940
spec 1878 122 1879
spec 1874 5 1880
mp 279 1881 940
= 1678 1
= 642 1
= 1 589
= 381 1510
spec 66 17 940
spec 1886 5 1887
refl 69
law 1889
subst 1885 69 878 1888 1890
= 642 522
imp 429 948
imp 868 1893
spec 317 17 940
spec 1894 1 1895
= 69 381
imp 429 941
all 1898
imp 560 961
all 1900
= 589 522
imp 1902 868
imp 1901 1903
imp 960 813
imp 777 1905
all 1906
= 520 489
= 489 5
imp 1909 89
all 1910
imp 1911 89
imp 1908 1912
imp 1907 1913
all 1914
imp 960 861
all 1916
= 487 70
= 983 5
imp 1919 89
all 1920
imp 1921 89
imp 1918 1922
imp 1917 1923
all 1924
all 1925
spec 873 17 940
spec 1926 122 1927
spec 1915 5 1928
spec 1904 1 1929
imp 777 814
all 1931
imp 314 961
all 1933
imp 1932 1934
spec 876 122 940
spec 1935 17 1936
mp 863 1937 940
mp 1899 1930 1938
= 589 1
= 1 520
subst 1941 381 878 940 1290
subst 1940 878 381 1942 1888
mp 1897 1939 1943
mp 463 1896 1944
= 1510 878
imp 425 861
all 1947
= 964 70
imp 1949 300
imp 1948 1950
imp 1897 463
imp 1899 1952
all 1953
spec 873 1 940
spec 872 5 1955
spec 1954 122 1956
spec 1951 17 1957
imp 314 861
all 1959
imp 945 1960
spec 876 5 940
spec 1961 1 1962
mp 816 1963 940
mp 847 1958 1964
= 964 1
subst 1941 381 1510 1594 1290
subst 1966 381 878 940 1967
mp 1946 1965 1968
mp 425 1945 1969
refl 589
law 1971
subst 1892 17 1 1970 1972
subst 1884 381 878 940 1973
subst 1884 878 69 1891 1974
= 1 642
spec 1592 17 1593
subst 1976 589 797 1977 1972
subst 1883 589 69 1975 1978
mp 1871 1882 1979
mp 657 940 1980
mp 658 1981 1970
intro 1982
intro 1983
intro 1984
intro 1985
intro 1986
intro 1987
gen 1988
gen 1989
gen 1990
gen 1991
mp 888 1870 1992
intro 1993
imp 429 845
spec 1995 1 940
mp 425 1996 940
mp 314 1997 940
intro 1998
intro 1999
gen 2000
intro 2001
gen 2002
gen 2003
mp 877 1994 2004
intro 2005
* 5 122
= 522 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 868
imp 868 2011
imp 2013 89
imp 2012 2014
imp 314 941
all 2016
imp 796 314
imp 314 796
imp 2019 89
imp 2018 2020
imp 2021 89
imp 2017 2022
spec 859 1 940
spec 858 17 2024
spec 2023 122 2025
mp 863 2026 940
mp 2012 940 940
intro 2028
intro 2029
mp 2015 2027 2030
intro 2031
dne 2032
* 1 17
= 158 2034
spec 2009 5 940
= 156 1
spec 1886 1 1887
subst 2037 70 2034 2038 940
mp 2035 2036 2039
intro 2040
mp 2011 2033 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
gen 2047
mp 874 2006 2048
intro 2049
* 17 51
spec 53 17 940
= 59 158
imp 2053 89
all 2054
imp 2055 89
imp 425 824
imp 314 2057
all 2058
imp 2059 89
imp 820 2060
imp 2061 89
imp 2062 89
imp 97 2063
imp 2064 89
= 55 122
imp 2066 89
all 2067
imp 2068 89
imp 429 824
imp 425 2070
all 2071
imp 2072 89
imp 2069 2073
imp 2074 89
imp 2075 89
imp 820 2076
imp 2077 89
= 59 156
imp 2079 89
all 2080
imp 2081 89
= 59 642
imp 2083 89
all 2084
imp 2085 89
* 137 51
= 59 2087
imp 2088 89
all 2089
imp 2090 89
imp 2086 2091
imp 2082 2092
imp 2078 2093
= 55 137
imp 2095 89
all 2096
imp 2097 89
imp 560 824
imp 429 2099
all 2100
imp 2101 89
imp 2098 2102
imp 2103 89
imp 2104 89
imp 2069 2105
imp 2106 89
= 59 2051
imp 2108 89
all 2109
imp 2110 89
imp 796 2111
imp 801 2112
imp 2107 2113
all 2114
imp 777 429
imp 560 2116
all 2117
imp 2118 89
imp 768 2119
imp 2120 89
imp 2121 89
imp 772 2122
imp 2123 89
imp 791 801
imp 796 2125
imp 2124 2126
all 2127
all 2128
spec 808 1 940
spec 807 5 2130
spec 2129 51 2131
spec 2115 17 2132
spec 2094 1 2133
spec 835 1 940
spec 834 5 2135
mp 847 2136 940
mp 2065 2134 2137
= 2034 70
spec 2054 17 940
= 1 158
refl 70
law 2142
subst 2141 70 2034 2038 2143
mp 2139 2140 2144
intro 2145
mp 2056 2138 2146
mp 851 2147 940
subst 300 2051 17 2052 2148
intro 2149
mp 852 940 2150
= 70 137
imp 2152 89
all 2153
imp 2154 89
= 70 520
imp 2156 89
all 2157
imp 2158 89
imp 2155 2159
spec 843 1 940
spec 842 17 2161
spec 2160 5 2162
mp 425 2163 940
intro 2164
mp 853 2151 2165
intro 2166
intro 2167
gen 2168
gen 2169
gen 2170
mp 860 2050 2171
intro 2172
= 522 589
imp 2174 89
all 2175
imp 2176 89
* 122 64
= 2178 69
spec 2175 64 940
* 137 878
= 2181 1
* 381 5
* 520 17
= 2184 2034
refl 2183
law 2186
subst 2185 381 17 940 2187
= 1 2184
spec 1403 5 1604
subst 2189 2183 2178 2190 2187
subst 2182 2183 69 2188 2191
mp 2179 2180 2192
intro 2193
mp 2177 940 2194
intro 2195
gen 2196
mp 454 940 2197
intro 2198
dne 2199
intro 2200
gen 2201
gen 2202
gen 2203
mp 844 2173 2204
intro 2205
spec 97 5 940
mp 820 940 2207
spec 97 1 940
mp 97 940 2209
spec 811 1 940
spec 810 51 2211
mp 813 2212 1998
intro 2213
intro 2214
gen 2215
mp 827 2210 2216
intro 2217
mp 830 2208 2218
intro 2219
intro 2220
gen 2221
gen 2222
mp 836 2206 2223
intro 2224
spec 92 5 940
subst 463 5 1 940 2226
intro 2227
gen 2228
gen 2229
mp 812 2225 2230
intro 2231
imp 399 89
= 59 1387
imp 2234 89
all 2235
imp 2236 89
= 59 1397
imp 2238 89
all 2239
imp 2240 89
* 137 911
= 59 2242
imp 2243 89
all 2244
imp 2245 89
= 59 1573
imp 2247 89
all 2248
imp 2249 89
imp 2250 314
imp 2246 2251
all 2252
imp 2253 89
imp 2241 2254
imp 2255 89
imp 2256 89
imp 2237 2257
imp 2258 89
imp 2259 89
all 2260
* 486 909
= 59 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 430
all 2267
imp 2268 89
imp 314 2269
imp 2270 89
imp 2271 89
imp 2246 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
spec 743 964 940
spec 2277 2007 2278
= 70 1678
imp 2280 89
all 2281
imp 2282 89
= 381 1397
imp 2284 89
all 2285
imp 2286 89
= 381 1387
imp 2288 89
all 2289
imp 2290 89
mp 2256 940 940
intro 2292
intro 2293
mp 2258 940 2294
intro 2295
dne 2296
mp 2253 940 940
intro 2298
intro 2299
mp 2255 2297 2300
intro 2301
dne 2302
spec 2252 17 2303
= 787 787
spec 2289 486 940
refl 787
law 2307
mp 2305 2306 2308
intro 2309
mp 2291 2304 2310
= 792 792
spec 2285 137 940
refl 792
law 2314
mp 2312 2313 2315
intro 2316
mp 2287 2311 2317
= 381 1382
imp 2319 89
all 2320
imp 2321 89
= 70 1382
imp 2323 89
all 2324
imp 2325 89
imp 463 868
imp 547 2327
= 489 17
imp 2329 89
all 2330
imp 2331 89
imp 300 1912
imp 2332 2333
all 2334
spec 748 17 940
spec 2335 5 2336
spec 2328 1678 2337
= 381 1573
imp 2339 89
all 2340
imp 2341 89
= 381 2242
imp 2343 89
all 2344
imp 2345 89
* 486 911
= 59 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 425
imp 2266 2352
= 70 1573
imp 2354 89
all 2355
imp 2356 89
all 2353
imp 2358 89
imp 2357 2359
= 70 2242
imp 2361 89
all 2362
imp 2363 89
imp 2360 89
imp 2365 89
imp 2364 2366
mp 2365 940 940
intro 2368
intro 2369
mp 2367 940 2370
intro 2371
dne 2372
mp 2358 940 940
intro 2374
intro 2375
mp 2360 2373 2376
intro 2377
dne 2378
spec 2353 17 2379
mp 2346 2380 940
mp 2342 2381 940
mp 455 2338 2382
= 59 1462
imp 2384 89
all 2385
imp 2386 89
= 1478 487
imp 2388 89
all 2389
imp 2390 89
imp 300 2391
= 1517 1036
imp 2393 89
all 2394
imp 2395 89
imp 300 2396
all 2397
spec 757 122 940
spec 2398 1 2399
spec 2392 137 2400
imp 960 777
imp 980 2402
= 489 773
imp 2404 89
all 2405
imp 2406 89
all 2403
imp 2408 89
imp 2407 2409
imp 1012 89
all 2411
imp 2412 89
imp 2410 89
imp 2414 89
imp 2413 2415
mp 2414 940 940
intro 2417
intro 2418
mp 2416 940 2419
intro 2420
dne 2421
mp 2408 940 940
intro 2423
intro 2424
mp 2410 2422 2425
intro 2426
dne 2427
spec 2403 1 2428
= 1401 2242
imp 2430 89
all 2431
imp 2432 89
imp 695 89
= 137 0
imp 2435 89
imp 2391 300
imp 2436 2437
= 486 0
imp 2439 89
imp 2396 300
imp 2440 2441
all 2442
spec 763 122 940
spec 2443 1 2444
spec 2438 773 2445
mp 2434 2446 940
subst 1941 381 5 940 1290
mp 2364 940 940
intro 2449
intro 2450
mp 2367 940 2451
intro 2452
dne 2453
subst 2266 5 381 2448 2454
mp 2433 2447 2455
mp 960 2429 2456
= 1401 1573
imp 2458 89
all 2459
imp 2460 89
spec 2438 486 2445
mp 2434 2462 940
mp 2357 940 940
intro 2464
intro 2465
mp 2360 2373 2466
intro 2467
dne 2468
subst 2351 5 381 2448 2469
mp 2461 2463 2470
mp 777 2457 2471
mp 560 2401 2472
subst 2387 381 5 940 2473
mp 2326 2383 2474
mp 2322 940 2475
intro 2476
gen 2477
mp 462 2318 2478
intro 2479
dne 2480
mp 2283 940 2481
intro 2482
gen 2483
mp 2261 2279 2484
intro 2485
dne 2486
mp 801 940 2487
intro 2488
= 1 797
= 1510 0
refl 5
law 2492
subst 400 5 0 940 2493
spec 49 17 940
subst 2491 0 5 2494 2495
refl 878
law 2497
subst 2490 878 0 2496 2498
spec 102 1 940
subst 300 0 878 2499 2500
mp 801 940 2501
intro 2502
mp 2233 2489 2503
intro 2504
dne 2505
intro 2506
intro 2507
intro 2508
gen 2509
gen 2510
gen 2511
gen 2512
gen 2513
mp 809 2232 2514
intro 2515
spec 453 1 940
= 137 203
imp 2518 89
all 2519
spec 208 122 940
mp 2434 2521 940
= 158 17
* 158 203
= 2524 230
* 156 203
* 122 203
= 2526 2527
= 156 122
imp 2528 2529
* 905 203
= 2531 231
= 905 5
imp 2532 2533
all 2534
spec 239 158 940
spec 2535 17 2536
spec 2530 1 2537
* 156 1
= 2539 381
= 1408 1
* 642 5
* 1318 17
= 2543 1
subst 2544 156 792 1415 940
* 5 1678
= 1 2543
* 1678 5
* 1382 17
= 2549 1
* 122 964
= 1390 1
* 2007 137
* 792 1
* 17 522
= 2554 2555
spec 1442 122 1443
spec 2556 137 2557
* 158 137
= 1408 1412
spec 1592 5 1593
refl 2559
law 2562
subst 2560 158 2007 2561 2563
= 1 1408
* 137 70
= 2539 2566
spec 1602 5 1603
spec 2567 137 2568
subst 2565 2559 2551 2569 2563
subst 2552 2559 2553 2564 2570
subst 2552 2553 2546 2558 2571
* 122 520
* 137 908
= 2574 522
refl 2573
law 2576
subst 2575 520 964 1456 2577
spec 1682 5 1683
subst 2550 2573 2551 2578 2579
subst 2550 2551 2546 2572 2580
= 2543 2034
refl 2542
law 2583
subst 2582 642 1678 1688 2584
subst 2544 2548 2546 2581 2585
subst 2547 2542 2546 2586 2584
subst 2541 2553 2546 2558 2564
subst 2541 2546 2542 2587 2588
subst 2541 2542 792 2545 2589
subst 2540 137 203 940 2590
mp 2525 2538 2591
mp 2523 940 2592
intro 2593
gen 2594
mp 2520 2522 2595
intro 2596
dne 2597
mp 297 2517 2598
intro 2599
mp 455 940 2600
intro 2601
gen 2602
mp 753 940 2603
intro 2604
dne 2605
intro 2606
intro 2607
gen 2608
gen 2609
gen 2610
mp 764 2516 2611
intro 2612
* 642 1
= 2614 156
imp 2615 89
all 2616
imp 2617 89
spec 2616 1 940
= 2542 1
* 122 70
* 137 158
= 2622 522
refl 2621
law 2624
subst 2623 70 5 940 2625
= 1 2622
= 2622 1
* 122 2034
* 137 2007
= 2630 1
* 1 589
* 5 642
= 2633 59
refl 2632
law 2635
subst 2634 589 797 1977 2636
* 1510 17
spec 1584 17 1586
* 381 17
* 520 122
= 2641 1510
refl 2640
law 2643
subst 2642 381 1510 1594 2644
= 1 2641
spec 1403 17 1604
subst 2646 2640 2629 2647 2644
subst 2631 2640 2638 2645 2648
subst 2631 2638 2632 2639 2649
subst 2631 2632 1541 2637 2650
subst 2623 70 2034 2038 2625
subst 2628 2629 1541 2651 2652
subst 2627 2621 1541 2653 2625
* 797 1
= 2548 1
* 17 1510
= 2551 1
* 2034 122
* 2007 1
* 5 381
= 2660 2661
spec 85 17 1585
spec 2662 122 2663
* 70 122
= 2559 1571
refl 2665
law 2667
subst 2666 70 2034 2038 2668
= 1 2559
spec 1404 1 1405
spec 1441 122 2671
subst 2670 2665 2657 2672 2668
subst 2658 2665 2659 2669 2673
subst 2658 2659 1541 2664 2674
* 17 381
= 2573 381
refl 2676
law 2678
subst 2677 381 1510 1594 2679
* 1678 1
* 122 522
= 2681 2682
spec 1404 122 1405
spec 2683 1 2684
subst 2656 2676 2657 2680 2685
subst 2656 2657 1541 2675 2686
= 2542 64
refl 750
law 2689
subst 2688 589 797 1977 2690
subst 2620 2655 1541 2687 2691
subst 2620 1541 2621 2654 2692
subst 2620 2621 158 2626 2693
mp 751 2619 2694
intro 2695
mp 2618 940 2696
intro 2697
gen 2698
mp 299 940 2699
intro 2700
dne 2701
intro 2702
gen 2703
gen 2704
gen 2705
mp 758 2613 2706
intro 2707
= 522 17
imp 2709 89
all 2710
imp 2711 89
= 489 122
imp 2713 89
all 2714
imp 2715 89
= 1402 17
spec 2714 59 940
* 486 69
= 2719 1
* 908 5
= 2721 1
= 2721 64
refl 1401
law 2724
subst 2723 520 122 940 2725
subst 2722 381 17 940 2726
= 1 2721
spec 1480 1 1481
subst 2728 1401 1402 2729 2725
subst 2720 1401 17 2727 2730
mp 2717 2718 2731
intro 2732
mp 2716 940 2733
intro 2734
gen 2735
mp 454 940 2736
intro 2737
dne 2738
mp 2712 940 2739
intro 2740
gen 2741
mp 454 940 2742
intro 2743
dne 2744
intro 2745
intro 2746
gen 2747
gen 2748
gen 2749
mp 749 2708 2750
intro 2751
= 25 17
imp 2753 89
all 2754
imp 2755 89
= 123 122
imp 2757 89
all 2758
imp 2759 89
imp 560 430
all 2761
imp 2762 89
imp 314 2763
imp 2764 89
imp 2765 89
imp 429 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2760 2771
= 25 137
imp 2773 89
all 2774
imp 2775 89
imp 2776 738
all 2777
spec 741 5 940
spec 2778 5 2779
spec 2772 1 2780
spec 107 5 940
mp 2756 2781 2782
gen 2783
gen 2784
mp 744 2752 2785
intro 2786
= 25 341
imp 2788 89
all 2789
imp 2790 89
imp 2791 738
all 2792
all 2793
imp 741 2794
all 2795
= 25 0
imp 2797 89
all 2798
imp 2799 89
imp 2800 738
all 2801
all 2802
ind 741
imp 425 324
all 2805
imp 2806 89
imp 92 2807
imp 2808 89
imp 2809 89
imp 314 2810
imp 2811 89
spec 736 1 940
= 70 17
imp 2814 89
all 2815
imp 2816 89
imp 425 425
imp 314 2818
all 2819
imp 2820 89
imp 2817 2821
imp 2822 89
imp 2823 89
imp 300 2824
imp 2825 89
spec 322 5 940
mp 2800 2827 940
subst 400 5 0 2828 2493
spec 332 1 940
subst 2826 0 5 2829 2830
mp 2812 2813 2831
intro 2832
intro 2833
gen 2834
gen 2835
mp 2803 2804 2836
= 1 5
imp 378 2838
= 382 17
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 363 2844
imp 2845 89
imp 279 2846
imp 2847 89
imp 2839 2848
imp 2849 89
imp 2850 89
all 2851
spec 417 1 940
spec 416 5 2853
imp 725 89
all 2855
imp 2856 89
imp 577 89
all 2858
= 8 137
imp 2860 89
all 2861
imp 2862 89
= 25 486
imp 2864 89
all 2865
imp 2866 89
imp 2867 738
= 25 773
imp 2869 89
all 2870
imp 2871 89
imp 2872 738
all 2873
spec 2874 1 940
spec 2868 17 2875
= 7 252
imp 2877 89
all 2878
imp 2879 89
spec 420 1 940
spec 419 122 2881
= 123 252
imp 2883 89
all 2884
imp 2885 89
= 138 5
imp 2887 89
all 2888
imp 2889 89
imp 2890 196
imp 705 2891
= 637 17
imp 2893 89
all 2894
imp 2895 89
= 637 5
imp 2897 89
all 2898
imp 2899 89
imp 118 2900
imp 2896 2901
all 2902
spec 135 203 940
spec 2903 17 2904
spec 2892 341 2905
mp 2847 940 940
intro 2907
intro 2908
mp 2849 940 2909
intro 2910
dne 2911
= 0 17
imp 2913 89
= 2 122
imp 2915 89
all 2916
imp 2917 89
= 0 1
imp 2919 89
imp 2920 289
imp 112 2921
spec 220 0 940
spec 2922 17 2923
spec 112 17 940
mp 2918 2924 2925
refl 0
law 2927
subst 201 0 17 940 2928
mp 378 940 2929
intro 2930
mp 2914 2926 2931
mp 279 2912 2932
mp 363 940 940
intro 2934
intro 2935
mp 2845 2933 2936
intro 2937
dne 2938
mp 363 2906 2939
mp 2886 2940 940
mp 2880 2882 2941
mp 2863 2876 2942
imp 777 561
all 2944
imp 2945 89
imp 429 2946
imp 2947 89
imp 2948 89
imp 560 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
spec 2952 1 940
= 17 122
imp 2435 2956
+ 489 122
= 2958 137
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 641 2963
imp 2964 89
imp 904 2965
imp 2966 89
imp 2957 2967
imp 2968 89
imp 777 314
imp 429 2970
all 2971
imp 2972 89
imp 560 2973
imp 2974 89
imp 2975 89
imp 425 2976
imp 2977 89
imp 2978 2951
imp 2969 2979
= 5 137
imp 2439 2981
= 179 773
imp 2983 89
all 2984
imp 2985 89
+ 983 17
= 2987 486
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 900 2994
imp 2995 89
imp 2982 2996
imp 2997 89
imp 960 314
imp 425 2999
all 3000
imp 3001 89
imp 777 3002
imp 3003 89
imp 3004 89
imp 314 3005
imp 3006 89
imp 960 2970
all 3008
imp 3009 89
imp 560 3010
imp 3011 89
imp 3012 89
imp 777 3013
imp 3014 89
imp 3007 3015
imp 2998 3016
all 3017
= 773 0
imp 3019 696
= 179 911
imp 3021 89
all 3022
imp 3023 89
+ 1065 17
= 3025 122
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 1006 3032
imp 3033 89
imp 3020 3034
imp 3035 89
imp 980 314
imp 425 3037
all 3038
imp 3039 89
imp 960 3040
imp 3041 89
imp 3042 89
imp 314 3043
imp 3044 89
imp 980 439
all 3046
imp 3047 89
imp 425 3048
imp 3049 89
imp 3050 89
imp 960 3051
imp 3052 89
imp 3045 3053
imp 3036 3054
all 3055
all 3056
spec 730 122 940
spec 3057 17 3058
spec 3018 5 3059
spec 2980 1 3060
mp 717 3061 940
mp 577 3062 940
mp 725 2955 3063
intro 3064
mp 2954 940 3065
intro 3066
gen 3067
mp 2859 2943 3068
intro 3069
dne 3070
mp 2857 940 3071
intro 3072
gen 3073
mp 2852 2854 3074
intro 3075
dne 3076
mp 738 940 3077
intro 3078
subst 2826 0 5 2494 2830
mp 2812 2813 3080
intro 3081
mp 738 940 3082
intro 3083
mp 2233 3079 3084
intro 3085
dne 3086
intro 3087
gen 3088
gen 3089
intro 3090
gen 3091
mp 2796 2837 3092
mp 742 2787 3093
intro 3094
imp 560 2970
all 3096
imp 3097 89
imp 560 3098
imp 3099 89
imp 3100 89
imp 429 3101
imp 3102 89
imp 3103 2951
imp 777 430
all 3105
imp 3106 89
imp 314 3107
imp 3108 89
imp 3109 89
imp 560 3110
imp 3111 89
imp 425 2970
all 3113
imp 3114 89
imp 560 3115
imp 3116 89
imp 3117 89
imp 314 3118
imp 3119 89
imp 3112 3120
all 3121
spec 450 17 940
spec 3122 122 3123
spec 3104 1 3124
+ 137 489
= 498 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 137 1036
+ 486 983
= 3134 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 2978 3103
imp 3142 3143
+ 486 1063
+ 122 1065
= 3145 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 560 2999
all 3154
imp 3155 89
imp 777 3156
imp 3157 89
imp 3158 89
imp 429 3159
imp 3160 89
imp 3161 3007
imp 3153 3162
all 3163
+ 137 1092
+ 122 1094
= 3165 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 429 3037
all 3174
imp 3175 89
imp 960 3176
imp 3177 89
imp 3178 89
imp 425 3179
imp 3180 89
imp 3181 3045
imp 3173 3182
all 3183
all 3184
spec 582 122 940
spec 3185 5 3186
spec 3164 17 3187
spec 3144 1 3188
imp 2435 379
+ 489 5
= 3191 137
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 651 3196
imp 3197 89
imp 904 3198
imp 3199 89
imp 3190 3200
imp 3201 89
+ 17 1036
= 3203 3135
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3202 3210
= 1 137
imp 399 3212
= 402 486
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 244 3218
imp 3219 89
imp 262 3220
imp 3221 89
imp 3213 3222
imp 3223 89
+ 773 381
= 474 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3224 3232
all 3233
spec 693 17 940
spec 3234 122 3235
spec 3211 5 3236
mp 717 3237 940
mp 3133 3189 3238
mp 577 3239 940
mp 569 3125 3240
intro 3241
intro 3242
gen 3243
gen 3244
gen 3245
gen 3246
mp 731 3095 3247
intro 3248
imp 378 201
+ 158 1
= 3251 137
imp 3252 89
imp 588 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 279 3258
imp 3259 89
imp 3250 3260
imp 3261 89
imp 3262 89
all 3263
= 364 486
imp 3265 89
imp 363 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 262 3271
imp 3272 89
imp 607 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
spec 615 17 940
spec 3278 5 3279
+ 486 522
= 521 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
spec 3286 1 940
+ 5 70
* 17 0
+ 122 3291
= 3290 3292
spec 685 0 940
= 474 1
+ 158 17
= 3296 1
* 122 0
+ 137 3298
= 1 3299
= 3299 1
+ 122 0
add0 122
law 3303
= 3299 138
mul0 17
law 3306
refl 3292
law 3308
subst 3305 3291 0 3307 3309
subst 3301 3302 122 3304 3310
subst 3300 3292 122 3311 3309
= 5 122
imp 378 3313
= 179 122
imp 3315 89
all 3316
imp 3317 89
+ 381 17
= 3319 137
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 279 3326
imp 3327 89
imp 3314 3328
imp 3329 89
imp 695 399
= 157 486
imp 3332 89
imp 651 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 701 3338
imp 3339 89
imp 3331 3340
imp 3341 89
imp 695 3212
+ 522 5
= 3344 486
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 588 3349
imp 3350 89
imp 701 3351
imp 3352 89
imp 3343 3353
imp 3354 89
imp 3355 3252
imp 3342 3356
imp 2435 399
= 7 773
imp 3359 89
all 3360
imp 3361 89
+ 908 1
= 3363 773
imp 3364 89
imp 3362 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 904 3370
imp 3371 89
imp 3358 3372
imp 3373 89
= 1 486
imp 2435 3375
= 3191 773
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 651 3381
imp 3382 89
imp 904 3383
imp 3384 89
imp 3376 3385
imp 3386 89
imp 3387 653
imp 3374 3388
all 3389
= 590 911
imp 3391 89
imp 588 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 279 3397
imp 3398 89
imp 584 3399
imp 3400 89
= 1 773
imp 378 3402
= 382 911
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 363 3408
imp 3409 89
imp 279 3410
imp 3411 89
imp 3403 3412
imp 3413 89
= 364 773
imp 3414 3415
imp 3401 3416
all 3417
all 3418
spec 681 122 940
spec 3419 17 3420
spec 3390 1 3421
spec 3357 5 3422
mp 3262 3423 940
mp 3330 3424 940
subst 3297 122 3292 3312 3425
+ 2034 5
= 1 3296
= 3296 42
refl 402
law 3430
subst 3429 70 2034 2038 3431
subst 3428 402 3427 3432 3431
+ 5 2034
= 25 42
spec 15 5 940
spec 3435 2034 3436
= 474 25
refl 3290
law 3439
subst 3438 70 2034 2038 3440
subst 3295 3434 3427 3437 3441
subst 3295 3427 402 3433 3442
subst 3295 402 3292 3426 3443
mp 3293 3294 3444
intro 3445
mp 687 3289 3446
intro 3447
mp 3288 940 3448
intro 3449
gen 3450
mp 3264 3280 3451
intro 3452
dne 3453
intro 3454
gen 3455
gen 3456
gen 3457
mp 694 3249 3458
intro 3459
imp 695 378
+ 642 1
= 3462 486
imp 3463 89
imp 651 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 701 3469
imp 3470 89
imp 3461 3471
imp 3472 89
imp 3355 594
imp 3473 3474
imp 701 3475
imp 3387 656
imp 3374 3477
imp 904 3478
all 3479
imp 3415 89
imp 363 3481
imp 3482 89
imp 3414 3483
imp 3401 3484
imp 279 3485
all 3486
all 3487
spec 675 122 940
spec 3488 17 3489
spec 3480 5 3490
spec 3476 1 3491
mp 279 3492 2932
mp 601 3493 940
mp 393 3494 940
mp 365 940 940
intro 3496
intro 3497
mp 367 3495 3498
intro 3499
dne 3500
mp 365 940 3501
intro 3502
+ 589 5
= 3504 1
mp 380 940 940
intro 3506
intro 3507
mp 392 940 3508
intro 3509
dne 3510
mp 378 3511 940
spec 3 1 940
= 3504 13
* 0 5
spec 49 5 940
= 589 2034
subst 3517 17 0 940 1890
subst 1940 3515 0 3516 3518
refl 364
law 3520
subst 3514 69 0 3519 3521
subst 3505 2 1 3513 3522
subst 3505 1 122 3512 3523
mp 365 940 3524
intro 3525
mp 759 3503 3526
intro 3527
dne 3528
intro 3529
intro 3530
gen 3531
gen 3532
gen 3533
gen 3534
mp 682 3460 3535
intro 3536
mp 598 940 940
intro 3538
intro 3539
mp 600 940 3540
intro 3541
dne 3542
mp 279 3543 940
= 3504 137
imp 3545 89
imp 705 3546
imp 3547 89
= 706 486
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 705 3553
imp 3554 89
imp 641 3550
imp 3556 89
+ 1318 1
= 3558 773
imp 3559 89
imp 3362 3560
imp 3561 89
imp 696 89
imp 948 3563
= 179 486
imp 3565 89
all 3566
imp 3567 89
+ 642 5
= 3569 486
imp 3570 89
imp 3568 3571
imp 3572 89
= 637 773
imp 3574 89
all 3575
imp 3576 89
+ 1318 17
= 3578 773
imp 3579 89
imp 3577 3580
imp 3581 89
+ 487 1
= 3583 773
imp 3584 89
imp 3362 3585
imp 3586 89
= 137 5
imp 3588 659
imp 3589 89
imp 3587 3590
imp 3582 3591
= 253 911
imp 3593 89
all 3594
imp 3595 89
+ 1322 122
= 3597 911
imp 3598 89
imp 3596 3599
imp 3600 89
= 7 911
imp 3602 89
all 3603
imp 3604 89
+ 1036 1
= 3606 911
imp 3607 89
imp 3605 3608
imp 3609 89
imp 966 949
imp 3611 89
imp 3610 3612
imp 3601 3613
all 3614
= 637 909
imp 3616 89
all 3617
imp 3618 89
+ 1327 17
= 3620 909
imp 3621 89
imp 3619 3622
imp 3623 89
= 7 909
imp 3625 89
all 3626
imp 3627 89
+ 1063 1
= 3629 909
imp 3630 89
imp 3628 3631
imp 3632 89
imp 3633 987
imp 3624 3634
all 3635
all 3636
= 637 906
imp 3638 89
all 3639
imp 3640 89
* 909 122
+ 3642 17
= 3643 906
imp 3644 89
imp 3641 3645
imp 3646 89
= 7 906
imp 3648 89
all 3649
imp 3650 89
+ 1092 1
= 3652 906
imp 3653 89
imp 3651 3654
imp 3655 89
imp 3656 661
imp 3647 3657
all 3658
all 3659
all 3660
= 643 1008
imp 3662 89
imp 641 3663
imp 3664 89
= 652 1008
imp 3666 89
imp 651 3667
imp 3668 89
imp 3669 661
imp 3665 3670
all 3671
all 3672
all 3673
all 3674
spec 668 486 940
spec 3675 137 3676
spec 3661 122 3677
spec 3637 5 3678
spec 3615 1 3679
spec 3592 17 3680
mp 3573 3681 940
mp 3557 3682 940
mp 696 940 940
intro 3684
intro 3685
mp 3564 3683 3686
intro 3687
dne 3688
subst 3562 5 17 3689 940
intro 3690
mp 641 940 940
mp 3549 3692 940
intro 3693
mp 3557 3691 3694
mp 647 940 3695
intro 3696
gen 3697
mp 3551 940 3698
intro 3699
dne 3700
intro 3701
mp 3552 940 940
intro 3703
intro 3704
mp 3554 940 3705
intro 3706
dne 3707
mp 3552 3702 3708
intro 3709
mp 705 940 940
intro 3711
intro 3712
mp 3554 940 3713
intro 3714
dne 3715
mp 705 3710 3716
intro 3717
imp 695 2981
imp 701 3555
imp 3720 89
imp 3719 3721
mp 3720 940 940
intro 3723
intro 3724
mp 3722 940 3725
intro 3726
dne 3727
mp 701 3728 940
mp 3555 3718 3729
intro 3730
mp 591 940 940
intro 3732
intro 3733
mp 593 940 3734
intro 3735
dne 3736
mp 591 3731 3737
intro 3738
mp 588 940 940
intro 3740
intro 3741
mp 593 940 3742
intro 3743
dne 3744
mp 588 3739 3745
intro 3746
mp 594 3747 940
mp 3548 940 3748
intro 3749
gen 3750
mp 596 3544 3751
intro 3752
dne 3753
intro 3754
intro 3755
intro 3756
gen 3757
gen 3758
gen 3759
gen 3760
mp 676 3537 3761
intro 3762
= 486 203
imp 3764 89
all 3765
spec 334 137 940
= 258 341
imp 3768 89
all 3769
imp 3770 89
= 258 252
imp 3772 89
all 3773
imp 3774 89
= 253 5
imp 3776 89
all 3777
imp 3778 89
imp 3779 289
imp 3775 3780
spec 1819 178 1820
spec 3781 137 3782
imp 112 339
spec 185 0 940
spec 3784 17 3785
mp 2918 3786 2925
mp 3771 3783 3787
intro 3692
intro 3789
mp 646 940 3790
intro 3791
dne 3792
mp 641 3788 3793
mp 904 3767 3794
imp 657 89
imp 947 3796
imp 3797 89
= 253 6
imp 3799 89
all 3800
imp 3801 89
* 203 137
+ 3803 122
= 3804 773
imp 3805 89
imp 3802 3806
imp 3807 89
* 203 17
+ 3809 5
= 3810 773
imp 3811 89
imp 183 3812
imp 3813 89
= 123 486
imp 3815 89
all 3816
imp 3817 89
+ 486 1
= 3819 122
imp 3820 89
all 3821
imp 3822 89
+ 773 1
= 3824 5
imp 3825 89
all 3826
imp 3827 89
= 8 773
imp 3829 89
all 3830
imp 3831 89
= 486 1
imp 3832 3833
imp 3828 3834
spec 224 137 940
spec 3835 17 3836
= 637 178
imp 3838 89
all 3839
imp 3840 89
* 6 122
+ 3842 17
= 3843 911
+ 58 137
= 3845 911
imp 3846 2863
imp 3844 3847
imp 3841 3848
= 253 341
imp 3850 89
all 3851
imp 3852 89
* 178 5
+ 3854 122
= 3855 909
* 178 1
+ 3857 486
= 3858 909
imp 3859 214
imp 3856 3860
imp 3853 3861
all 3862
+ 617 1
= 3864 252
imp 3865 89
all 3866
imp 3867 89
* 341 5
+ 3869 137
= 3870 906
+ 346 17
= 3872 906
imp 3873 214
imp 3871 3874
imp 3868 3875
all 3876
all 3877
= 623 1008
= 626 1008
imp 3880 214
imp 3879 3881
imp 621 3882
all 3883
all 3884
all 3885
= 623 1032
= 626 1032
imp 3888 214
imp 3887 3889
imp 621 3890
all 3891
all 3892
all 3893
all 3894
spec 635 773 940
spec 3895 1 3896
spec 3886 5 3897
spec 3878 122 3898
spec 3863 17 3899
spec 3849 137 3900
mp 183 3901 940
mp 3811 3902 940
mp 3805 3903 940
mp 3823 3837 3904
= 3864 178
imp 3906 89
all 3907
imp 3908 89
* 6 486
+ 3910 137
= 3911 911
+ 58 17
= 3913 911
imp 3914 3832
imp 3912 3915
imp 3909 3916
s 773
+ 3918 1
= 3919 341
imp 3920 89
all 3921
imp 3922 89
+ 3854 486
= 3924 909
+ 3857 122
= 3926 909
imp 3927 214
imp 3925 3928
imp 3923 3929
all 3930
s 911
+ 3932 1
= 3933 252
imp 3934 89
all 3935
imp 3936 89
+ 3869 773
= 3938 906
imp 3939 3874
imp 3937 3940
all 3941
all 3942
spec 3886 122 3897
spec 3943 5 3944
spec 3931 137 3945
spec 3917 17 3946
mp 3802 3947 940
mp 3805 3948 940
mp 3811 3949 940
mp 3818 3905 3950
mp 947 940 3951
+ 3803 5
= 3804 3953
+ 1 137
= 3955 42
imp 3956 947
+ 1 486
= 3958 13
imp 3959 966
all 3960
spec 46 122 940
spec 3961 5 3962
spec 3957 3803 3963
= 3911 1
= 911 1
= 3843 3913
refl 137
law 3968
subst 3375 137 17 3951 3969
refl 3810
law 3971
subst 3967 17 137 3970 3972
= 1 3843
subst 3974 3810 773 940 3972
subst 3966 3810 3953 3973 3975
subst 3965 773 3953 3976 940
mp 3954 3964 3977
mp 657 3952 3978
intro 3979
intro 3980
mp 3811 940 940
intro 3982
intro 3983
mp 3813 940 3984
intro 3985
dne 3986
mp 3811 3981 3987
intro 3988
mp 183 940 940
intro 3990
intro 3991
mp 3813 940 3992
intro 3993
dne 3994
mp 183 3989 3995
intro 3996
+ 1510 17
= 3998 911
imp 3999 89
imp 2900 4000
imp 4001 89
subst 4002 486 203 940 940
mp 3814 3997 4003
intro 4004
mp 3805 940 940
intro 4006
intro 4007
mp 3807 940 4008
intro 4009
dne 4010
mp 3805 4005 4011
intro 4012
mp 3802 940 940
intro 4014
intro 4015
mp 3807 940 4016
intro 4017
dne 4018
mp 3802 4013 4019
intro 4020
= 3864 5
imp 4022 89
all 4023
imp 4024 89
+ 1412 137
= 4026 911
imp 4027 89
imp 4025 4028
imp 4029 89
subst 4030 486 203 940 940
mp 3808 4021 4031
mp 3798 940 4032
intro 4033
gen 4034
mp 3766 3795 4035
intro 4036
dne 4037
intro 4038
intro 4039
gen 4040
gen 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 669 3763 4046
intro 4047
* 617 17
+ 4049 137
s 4050
+ 4051 1
= 4052 4050
imp 4053 89
all 4054
imp 4055 89
spec 191 623 940
* 617 5
+ 4058 122
+ 4059 1
= 4060 4050
imp 4061 89
all 4062
imp 4063 89
= 4052 4059
imp 4065 89
all 4066
imp 4067 89
* 3918 122
+ 4069 486
s 4070
+ 4071 1
* 3918 17
+ 4073 137
= 4072 4074
imp 4075 89
all 4076
imp 4077 89
+ 4074 1
= 4079 5
imp 4080 89
all 4081
imp 4082 89
= 4072 5
imp 4084 89
all 4085
imp 4086 89
imp 4083 4087
imp 4078 4088
* 3932 137
+ 4090 773
s 4091
+ 4092 1
= 4093 17
imp 4094 89
all 4095
imp 4096 89
= 4093 5
imp 4098 89
all 4099
imp 4100 89
imp 118 4101
imp 4097 4102
all 4103
s 623
spec 135 4105 940
spec 4104 626 4106
spec 4089 623 4107
+ 4049 617
+ 4109 1
= 4110 4059
imp 4111 89
all 4112
imp 4113 89
= 4052 4109
imp 4115 89
all 4116
imp 4117 89
+ 4069 3918
= 4072 4119
imp 4120 89
all 4121
imp 4122 89
+ 4119 1
= 4124 5
imp 4125 89
all 4126
imp 4127 89
imp 4128 4087
imp 4123 4129
+ 622 252
spec 4104 4131 4106
spec 4130 626 4132
+ 4049 252
+ 4134 1
= 4135 4109
imp 4136 89
all 4137
imp 4138 89
= 4052 4134
imp 4140 89
all 4141
imp 4142 89
+ 4069 617
= 4072 4144
imp 4145 89
all 4146
imp 4147 89
+ 4144 1
= 4149 5
imp 4150 89
all 4151
imp 4152 89
imp 4153 4087
imp 4148 4154
+ 622 341
spec 4104 4156 4106
spec 4155 4131 4157
= 4105 4156
= 4051 1
imp 4160 4087
spec 120 4105 940
spec 4161 4156 4162
= 1 4134
addS 622 122
law 4165
refl 4156
law 4167
subst 4164 4156 4105 4166 4168
mp 4159 4163 4169
mp 4143 4158 4170
+ 4049 1
= 4172 4049
imp 4173 89
all 4174
imp 4175 89
+ 4069 1
= 4177 4069
imp 4178 89
all 4179
imp 4180 89
+ 4069 5
= 4149 4182
imp 4183 89
all 4184
imp 4185 89
imp 4025 4186
imp 4181 4187
+ 4090 1
= 4189 4090
imp 4190 89
all 4191
imp 4192 89
+ 4090 17
+ 4194 1
+ 4090 5
= 4195 4196
imp 4197 89
all 4198
imp 4199 89
imp 118 4200
imp 4193 4201
all 4202
s 909
* 4204 486
+ 4205 1
= 4206 122
imp 4207 89
all 4208
imp 4209 89
+ 4205 17
+ 4211 1
= 4212 145
imp 4213 89
all 4214
imp 4215 89
imp 118 4216
imp 4210 4217
all 4218
all 4219
spec 154 622 940
spec 4220 622 4221
spec 4203 341 4222
spec 4188 252 4223
spec 107 622 940
mp 4176 4224 4225
mp 621 4226 940
mp 4139 4171 4227
mp 4118 4133 4228
+ 4058 1
= 4230 4059
imp 4231 89
all 4232
imp 4233 89
= 4110 4058
imp 4235 89
all 4236
imp 4237 89
= 4124 4073
imp 4239 89
all 4240
imp 4241 89
+ 4073 1
= 4243 5
imp 4244 89
all 4245
imp 4246 89
imp 4247 4128
imp 4242 4248
+ 4090 3932
+ 4250 1
= 4251 17
imp 4252 89
all 4253
imp 4254 89
= 4251 5
imp 4256 89
all 4257
imp 4258 89
imp 118 4259
imp 4255 4260
all 4261
spec 135 4131 940
spec 4262 625 4263
spec 4249 626 4264
* 617 178
+ 4266 1
= 4267 4058
imp 4268 89
all 4269
imp 4270 89
= 4110 4266
imp 4272 89
all 4273
imp 4274 89
* 3918 341
= 4124 4276
imp 4277 89
all 4278
imp 4279 89
+ 4276 1
= 4281 5
imp 4282 89
all 4283
imp 4284 89
imp 4285 4128
imp 4280 4286
* 252 6
spec 4262 4288 4263
spec 4287 625 4289
= 4131 4288
= 4109 1
imp 4292 4128
spec 120 4131 940
spec 4293 4288 4294
= 1 4266
mulS 252 5
law 4297
refl 4288
law 4299
subst 4296 4288 4131 4298 4300
mp 4291 4295 4301
mp 4275 4290 4302
= 3864 617
imp 4304 89
all 4305
imp 4306 89
= 3919 3918
imp 4308 89
all 4309
imp 4310 89
* 3918 5
= 4281 4312
imp 4313 89
all 4314
imp 4315 89
imp 2900 4316
imp 4311 4317
= 3933 3932
imp 4319 89
all 4320
imp 4321 89
* 3932 17
+ 4323 1
* 3932 5
= 4324 4325
imp 4326 89
all 4327
imp 4328 89
imp 118 4329
imp 4322 4330
all 4331
+ 4204 1
= 4333 122
imp 4334 89
all 4335
imp 4336 89
* 4204 17
+ 4338 1
= 4339 158
imp 4340 89
all 4341
imp 4342 89
imp 118 4343
imp 4337 4344
all 4345
all 4346
spec 167 252 940
spec 4347 252 4348
spec 4332 6 4349
spec 4318 1 4350
spec 107 252 940
mp 4307 4351 4352
mp 196 4353 940
mp 4271 4303 4354
mp 4238 4265 4355
= 626 626
spec 4232 17 940
refl 626
law 4359
mp 4357 4358 4360
intro 4361
mp 4234 4356 4362
mp 4114 4229 4363
mp 4068 4108 4364
= 626 623
= 4059 1
imp 4367 4083
spec 120 626 940
spec 4368 623 4369
= 1 4050
refl 623
law 4372
subst 4371 623 486 940 4373
subst 4367 486 623 4374 940
mp 4366 4370 4375
mp 4064 4365 4376
mp 4056 4057 4377
intro 4378
imp 214 89
spec 246 1 940
spec 245 5 4381
mp 4380 4382 940
mp 196 4379 4383
intro 4384
dne 4385
intro 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
gen 4392
gen 4393
gen 4394
mp 636 4048 4395
intro 4396
= 364 137
imp 4398 89
imp 363 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 289 4407
spec 376 5 940
spec 4408 1 4409
spec 2922 1 2923
spec 112 1 940
mp 112 4411 4412
subst 201 0 1 940 2928
mp 201 940 4414
intro 4415
mp 2920 4413 4416
mp 289 4410 4417
imp 3264 89
imp 695 201
imp 656 89
all 4421
imp 4422 89
imp 701 4423
imp 4424 89
imp 4420 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
spec 4428 5 940
imp 594 3473
imp 656 3374
all 4433
imp 3483 3401
all 4435
all 4436
spec 605 122 940
spec 4437 17 4438
spec 4434 5 4439
spec 4432 1 4440
mp 368 4441 940
mp 601 4431 4442
intro 4443
mp 4430 940 4444
intro 4445
gen 4446
mp 370 940 4447
intro 4448
dne 4449
mp 4419 940 4450
intro 4451
gen 4452
mp 373 4418 4453
intro 4454
dne 4455
mp 614 940 4456
intro 4457
= 0 0
imp 201 4459
* 5 0
+ 4461 1
= 4462 17
imp 4463 89
imp 244 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 289 4469
imp 4470 89
imp 4460 4471
imp 4472 89
spec 612 0 940
intro 2928
mp 4460 940 4475
imp 289 2920
spec 199 0 940
spec 4477 1 4478
mp 289 4479 940
refl 1
law 4481
subst 2838 1 0 940 4482
mp 2919 4480 4483
intro 4484
dne 4485
intro 4486
mp 4470 4476 4487
intro 4488
mp 4473 4474 4489
intro 4490
mp 614 940 4491
intro 4492
mp 202 4458 4493
intro 4494
dne 4495
gen 4496
gen 4497
mp 616 4397 4498
intro 4499
spec 4477 17 4478
= 258 178
imp 4502 89
all 4503
imp 4504 89
imp 196 289
imp 4505 4506
spec 1819 203 1820
spec 4507 17 4508
spec 3784 1 3785
mp 112 4510 4412
mp 339 4509 4511
mp 367 940 2936
intro 4513
dne 4514
mp 363 4512 4515
mp 279 4501 4516
subst 379 17 0 940 1277
mp 2913 4517 4518
intro 4519
dne 4520
intro 4521
mp 584 940 4522
spec 595 1 940
mp 368 4524 940
intro 4525
intro 4526
mp 598 4523 4527
intro 4528
intro 4529
gen 4530
gen 4531
gen 4532
gen 4533
mp 606 4500 4534
intro 4535
+ 122 69
+ 0 70
= 4537 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
spec 484 1 940
spec 483 5 4546
+ 137 69
= 4548 4538
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
+ 137 70
= 4537 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
+ 137 158
+ 486 381
= 4564 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
+ 486 158
+ 17 381
= 4573 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
= 4564 4574
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4581 4588
imp 4572 4589
+ 486 520
= 4591 532
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
= 4591 523
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 530 4605
imp 4598 4606
all 4607
spec 518 1 940
spec 517 5 4609
spec 4608 17 4610
spec 4590 0 4611
+ 122 70
= 4548 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 474 4565
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4581 4627
spec 542 1 940
spec 541 17 4629
spec 4628 5 4630
= 70 486
imp 4632 89
all 4633
imp 4634 89
+ 486 1036
+ 17 983
= 4636 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 4581
imp 4635 4645
= 381 773
imp 4647 89
all 4648
imp 4649 89
+ 122 1063
+ 17 1065
= 4651 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 530
imp 4650 4660
all 4661
spec 552 1 940
spec 551 122 4663
spec 4662 17 4664
spec 4646 5 4665
mp 566 940 940
intro 4667
intro 4668
mp 568 940 4669
intro 4670
dne 4671
mp 429 940 940
intro 4673
intro 4674
mp 565 4672 4675
intro 4676
dne 4677
mp 429 4666 4678
mp 497 4679 940
mp 4620 4631 4680
mp 4563 4612 4681
spec 555 1 940
spec 554 17 4683
mp 425 940 940
intro 4685
intro 4686
mp 568 940 4687
intro 4688
dne 4689
mp 425 4684 4690
mp 4555 4682 4691
mp 4545 4547 4692
mp 314 940 4693
mp 429 940 4678
imp 777 425
imp 560 4696
all 4697
imp 4698 89
imp 4635 4699
imp 4700 89
imp 4701 89
imp 2155 4702
mp 4701 940 940
intro 4704
intro 4705
mp 4703 940 4706
intro 4707
dne 4708
mp 4698 940 940
intro 4710
intro 4711
mp 4700 4709 4712
intro 4713
dne 4714
spec 4697 1 4715
+ 486 69
= 4717 4538
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
spec 483 122 4546
= 4717 4556
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
+ 773 158
= 4733 4565
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 4733 4574
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4581 4747
imp 4740 4748
+ 911 520
= 4750 532
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
= 4750 523
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 530 4764
imp 4757 4765
all 4766
spec 517 122 4609
spec 4767 17 4768
spec 4749 0 4769
+ 486 70
= 4548 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
spec 4628 122 4630
= 70 773
imp 4780 89
all 4781
imp 4782 89
= 3145 4652
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 4581
imp 4783 4791
= 381 911
imp 4793 89
all 4794
imp 4795 89
+ 122 1092
+ 17 1094
= 4797 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 530
imp 4796 4806
all 4807
spec 551 137 4663
spec 4808 17 4809
spec 4792 122 4810
mp 560 4811 940
+ 137 983
= 4636 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
+ 773 1063
= 4821 4652
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
+ 17 1063
+ 773 1065
= 4829 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4828 4837
+ 17 1092
= 4839 3166
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4805 4846
all 4847
spec 542 137 940
spec 4848 122 4849
spec 4838 17 4850
mp 4820 4851 940
mp 3142 4812 4852
mp 4778 4779 4853
mp 4732 4770 4854
mp 425 4684 940
mp 4555 4855 4856
mp 4724 4725 4857
mp 429 4716 4858
mp 560 4859 940
intro 4860
intro 4861
gen 4862
mp 571 4695 4863
intro 4864
mp 574 4694 4865
intro 4866
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 583 4536 4873
intro 4874
+ 0 522
= 521 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
+ 17 3298
= 4884 475
imp 4885 89
all 4886
imp 4887 89
spec 4881 0 940
+ 5 3291
= 4890 4538
spec 4886 1 940
= 4884 1
= 158 1
+ 0 158
= 1 4895
= 4895 1
+ 0 2034
spec 3 2034 940
= 4895 2
refl 4538
law 4901
subst 4900 70 2034 2038 4902
subst 4897 4898 2034 4899 4903
subst 4896 4538 2034 4904 4902
subst 4894 2034 4538 4905 2038
subst 2141 70 5 940 2143
subst 658 70 4538 4906 4907
+ 5 0
add0 5
law 4910
= 4884 25
refl 4890
law 4913
subst 4912 3291 0 3307 4914
subst 4893 4909 5 4911 4915
subst 4893 5 4538 4908 4916
mp 4891 4892 4917
intro 4918
mp 4888 4889 4919
intro 4920
mp 4883 940 4921
intro 4922
gen 4923
mp 299 940 4924
intro 4925
dne 4926
intro 4927
gen 4928
gen 4929
mp 556 4875 4930
intro 4931
+ 122 983
= 3134 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
+ 137 1065
= 3145 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
+ 773 1092
+ 486 1094
= 4949 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
* 911 589
+ 486 4958
= 4959 4941
imp 4960 89
all 4961
imp 4962 89
spec 4955 69 940
* 773 69
+ 137 4965
+ 122 1518
= 4966 4967
spec 4961 70 940
= 4959 1
* 1508 5
+ 137 4971
* 911 122
* 4973 17
+ 486 4974
= 4975 1
+ 486 1508
= 4977 1
= 3134 1
+ 122 1517
* 4973 5
+ 137 4981
= 4982 1
* 1 1501
+ 4984 122
* 911 158
+ 137 4986
= 1 4987
= 4987 1
+ 122 4984
= 138 3955
spec 15 122 940
spec 4991 4984 4992
= 4987 138
= 4986 1
* 773 2034
* 911 2007
= 4997 1
* 1 1508
* 5 4973
= 5000 59
* 1 911
= 1065 5002
spec 66 773 940
spec 5003 17 5004
refl 4999
law 5006
subst 5001 1508 1501 5005 5007
* 1410 17
* 5 911
* 5010 1
* 5 1065
= 5011 5012
spec 85 773 1585
spec 5013 17 5014
* 983 17
* 1063 122
= 5017 1510
spec 5003 1 5004
refl 5016
law 5020
subst 5018 983 1410 5019 5021
= 1 5017
* 1092 1
* 909 59
= 5024 5025
all 5026
spec 86 773 940
spec 5027 1 5028
spec 1522 17 5029
subst 5023 5016 4996 5030 5021
subst 4998 5016 5009 5022 5031
subst 4998 5009 4999 5015 5032
subst 4998 4999 4984 5008 5033
= 4986 1065
refl 1518
law 5036
subst 5035 70 2034 2038 5037
subst 4995 4996 4984 5034 5038
refl 4967
law 5040
subst 4994 1518 4984 5039 5041
subst 4989 4990 4985 4993 5042
subst 4988 4967 4985 5043 5041
= 4982 138
= 4981 1
* 122 911
* 5047 5
= 5048 1
* 17 1410
* 122 5010
= 5051 1
* 2034 773
spec 2662 773 2663
* 70 773
* 158 911
= 5056 5002
refl 5055
law 5058
subst 5057 70 2034 2038 5059
= 1 5056
spec 1441 773 2671
subst 5061 5055 5050 5062 5059
subst 5052 5055 5053 5060 5063
subst 5052 5053 4984 5054 5064
* 122 1063
= 5066 381
refl 1503
law 5068
subst 5067 983 1410 5019 5069
* 5047 1
* 122 1065
= 5071 5072
spec 1404 773 1405
spec 5073 1 5074
subst 5049 1503 5050 5070 5075
subst 5049 5050 4984 5065 5076
= 4981 64
refl 1517
law 5079
subst 5078 1508 1501 5005 5080
subst 5046 1502 4984 5077 5081
refl 4980
law 5083
subst 5045 1517 4984 5082 5084
subst 4983 4990 4985 4993 5085
subst 4983 4985 4967 5044 5086
+ 137 64
= 3134 5088
= 1 4973
refl 1508
law 5091
subst 5090 1508 486 940 5092
refl 490
law 5094
subst 5089 486 1508 5093 5095
subst 4979 4980 4967 5087 5096
subst 4978 490 4967 5097 940
+ 486 2034
= 4975 5099
refl 4972
law 5101
subst 5100 1508 486 940 5102
subst 4976 488 4967 5098 5103
* 5 1501
+ 5105 137
= 1 4975
+ 137 5105
= 3819 3958
spec 15 137 940
spec 5109 5105 5110
= 4975 3819
= 4974 1
* 1501 5
* 5047 17
= 5115 1
* 17 1622
* 17 911
* 122 5118
= 5119 1
* 878 773
= 2655 2676
spec 1442 17 1443
spec 5122 773 5123
* 69 773
* 589 911
= 5126 5002
refl 5125
law 5128
subst 5127 69 878 1888 5129
= 1 5126
= 750 2621
spec 1404 5 1405
spec 5132 773 5133
subst 5131 5125 5117 5134 5129
subst 5120 5125 5121 5130 5135
subst 5120 5121 5105 5124 5136
* 17 1036
* 911 17
* 122 5139
= 5140 381
spec 5003 5 5004
refl 5138
law 5143
subst 5141 1036 1622 5142 5144
spec 5073 5 5074
subst 5116 5138 5117 5145 5146
subst 5116 5117 5105 5137 5147
= 4974 2034
refl 4971
law 5150
subst 5149 1508 1501 5005 5151
subst 5113 5114 5105 5148 5152
subst 5112 4971 5105 5153 5102
subst 4976 5108 5106 5111 5154
subst 5107 4972 5106 5155 5102
= 4959 3819
= 4958 1
* 773 878
* 911 797
= 5160 1
* 5 1508
* 17 4973
= 5163 70
refl 5162
law 5165
subst 5164 1508 1501 5005 5166
* 1622 17
* 5118 1
* 17 1065
= 5169 5170
spec 1442 773 1443
spec 5171 17 5172
* 1036 17
* 5139 122
= 5175 1510
refl 5174
law 5177
subst 5176 1036 1622 5142 5178
= 1 5175
* 5139 1
* 911 70
= 5181 5182
spec 5027 5 5028
spec 5183 17 5184
subst 5180 5174 5159 5185 5178
subst 5161 5174 5168 5179 5186
subst 5161 5168 5162 5173 5187
subst 5161 5162 5105 5167 5188
= 4958 1065
refl 4965
law 5191
subst 5190 69 878 1888 5192
subst 5158 5159 5105 5189 5193
refl 4966
law 5195
subst 5157 4965 5105 5194 5196
subst 4970 5108 5106 5111 5197
subst 4970 5106 4972 5156 5198
subst 4970 4972 4967 5104 5199
mp 4968 4969 5200
intro 5201
mp 4963 4964 5202
intro 5203
mp 4957 940 5204
intro 5205
gen 5206
mp 493 940 5207
intro 5208
dne 5209
mp 4948 940 5210
intro 5211
gen 5212
mp 496 940 5213
intro 5214
dne 5215
mp 4940 940 5216
intro 5217
gen 5218
mp 546 940 5219
intro 5220
dne 5221
intro 5222
intro 5223
gen 5224
gen 5225
gen 5226
gen 5227
mp 553 4932 5228
intro 5229
spec 3140 1 940
= 523 521
spec 3128 5 940
+ 137 908
= 1 5234
refl 521
law 5236
subst 5235 521 523 940 5237
mp 5232 5233 5238
intro 5239
mp 3130 5231 5240
intro 5241
mp 3142 940 5242
intro 5243
gen 5244
mp 526 940 5245
intro 5246
dne 5247
mp 3133 940 5248
intro 5249
gen 5250
mp 529 940 5251
intro 5252
dne 5253
intro 5254
gen 5255
gen 5256
gen 5257
mp 543 5230 5258
intro 5259
= 4636 4933
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
= 4821 4941
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
+ 911 1092
= 5275 4950
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
* 906 5
+ 909 5283
* 906 1
+ 773 5285
= 5284 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
* 909 143
+ 911 5294
= 5295 4950
imp 5296 89
all 5297
imp 5298 89
spec 5291 145 940
* 911 145
+ 773 5301
* 911 25
+ 137 5303
= 5302 5304
spec 5297 25 940
= 5295 1
+ 773 4973
+ 5308 1063
* 909 137
+ 911 5310
+ 5311 1061
= 5312 1
+ 486 5139
+ 5314 1063
+ 773 3642
+ 5316 1061
= 5317 1
+ 3145 5139
+ 773 1061
+ 5320 3642
= 5321 1
+ 4941 5139
+ 486 1092
+ 5324 3642
= 5325 1
+ 5118 137
+ 5002 5327
* 909 145
+ 486 5329
= 1 5330
= 5330 1
+ 5002 5118
+ 137 5333
* 5 909
* 122 909
+ 5335 5336
+ 486 5337
= 5338 1
+ 137 5118
+ 5002 5340
+ 486 5336
+ 5335 5342
+ 5335 1
= 5343 5344
spec 5109 5118 5110
refl 5341
law 5347
subst 5345 5340 5327 5346 5348
+ 486 5344
+ 5335 3819
= 5350 5351
+ 773 8
+ 5 3824
= 5353 5354
all 5355
spec 34 137 940
spec 5356 5002 5357
spec 5352 5118 5358
subst 5339 5341 5328 5349 5359
= 5330 3819
= 5329 1
* 911 42
+ 5 122
* 909 5364
= 5365 1
+ 1065 5139
+ 1092 3642
= 5368 1
+ 5002 5139
+ 5335 3642
= 5371 5344
* 1 909
= 1094 5373
spec 66 911 940
spec 5374 17 5375
refl 5370
law 5377
subst 5372 5139 5118 5376 5378
+ 1 3642
= 5368 5380
spec 5374 1 5375
refl 5367
law 5383
subst 5381 1065 5002 5382 5384
subst 5369 5370 5333 5379 5385
* 909 8
+ 1092 1094
= 5387 5388
* 906 8
+ 5283 5285
= 5390 5391
all 5392
spec 74 911 940
spec 5393 1 5394
spec 5389 17 5395
subst 5366 5367 5333 5386 5396
= 5329 1094
+ 1 122
= 123 5399
spec 15 17 940
spec 5400 1 5401
refl 5303
law 5403
subst 5398 25 42 5402 5404
subst 5362 5363 5333 5397 5405
refl 5304
law 5407
subst 5361 5303 5333 5406 5408
subst 5332 5334 5328 5360 5409
subst 5331 5304 5328 5410 5408
+ 5002 137
+ 5412 5118
+ 5335 486
+ 5414 5336
= 5415 1
+ 5414 1
= 5417 5351
* 17 906
+ 5419 5
+ 5420 1
+ 5419 8
= 5421 5422
all 5423
spec 23 5002 940
spec 5424 137 5425
spec 5418 5118 5426
subst 5416 5341 5328 5349 5427
+ 5412 5139
+ 5414 3642
= 5430 5417
refl 5429
law 5432
subst 5431 5139 5118 5376 5433
= 5325 5380
= 5324 1
+ 137 5002
spec 5109 5002 5110
= 5324 3819
refl 4941
law 5440
subst 5439 1065 5002 5382 5441
subst 5436 5437 5412 5438 5442
refl 5323
law 5444
subst 5435 4941 5412 5443 5445
subst 5326 5429 5413 5434 5446
subst 5326 5413 5328 5428 5447
subst 5326 5328 5304 5411 5448
= 5321 5380
refl 5319
law 5451
subst 5450 3145 4941 940 5452
subst 5322 5323 5304 5449 5453
+ 5118 486
+ 5010 5455
= 1 5321
+ 5010 486
+ 5458 5118
* 17 909
+ 5460 773
+ 5461 5336
= 5462 1
+ 486 5118
+ 5010 5464
+ 773 5336
+ 5460 5466
+ 5460 1
= 5467 5468
+ 1 773
= 3824 5470
spec 15 486 940
spec 5471 5118 5472
refl 5465
law 5474
subst 5469 5464 5455 5473 5475
+ 5461 1
+ 5460 3824
= 5477 5478
* 122 906
+ 5480 5
+ 5481 1
+ 5480 8
= 5482 5483
all 5484
spec 23 5010 940
spec 5485 486 5486
spec 5479 5118 5487
subst 5463 5465 5456 5476 5488
+ 5458 5139
+ 5461 3642
= 5491 5477
refl 5490
law 5493
subst 5492 5139 5118 5376 5494
= 5320 1
+ 486 5010
spec 5471 5010 5472
= 5320 3824
spec 5374 5 5375
refl 3145
law 5501
subst 5499 1063 5010 5500 5502
subst 5496 5497 5458 5498 5503
subst 5450 3145 5458 5504 5452
subst 5322 5490 5459 5495 5505
subst 5322 5459 5456 5489 5506
subst 5457 5319 5456 5507 5452
+ 5455 5010
+ 5336 773
+ 5510 5460
= 5511 1
+ 5118 5458
+ 5336 5468
+ 5336 1
+ 5460 5515
= 5514 5516
* 137 906
+ 5518 8
+ 5518 1
+ 5 5520
= 5519 5521
all 5522
spec 34 5118 940
spec 5523 5010 5524
spec 5517 486 5525
+ 5118 5497
+ 773 5460
+ 5336 5528
= 5529 5515
refl 5527
law 5531
subst 5530 5497 5458 5498 5532
+ 5510 1
+ 5336 3824
= 5534 5535
+ 5518 5
+ 5537 1
= 5538 5519
all 5539
spec 23 5118 940
spec 5540 486 5541
spec 5536 5010 5542
subst 5512 5527 5513 5533 5543
subst 5512 5513 5456 5526 5544
+ 5455 1063
+ 5510 1061
= 5547 5534
refl 5546
law 5549
subst 5548 1063 5010 5500 5550
+ 1 1061
= 5317 5552
= 5316 1
= 5316 3824
refl 5314
law 5556
subst 5555 5139 5118 5376 5557
subst 5554 5464 5455 5473 5558
refl 5315
law 5560
subst 5553 5314 5455 5559 5561
subst 5318 5546 5509 5551 5562
subst 5318 5509 5456 5545 5563
subst 5318 5456 5319 5508 5564
subst 5318 5319 5304 5454 5565
= 5312 5552
refl 5309
law 5568
subst 5567 5308 5314 940 5569
subst 5313 5315 5304 5566 5570
+ 5047 773
+ 5010 5572
= 1 5312
+ 5572 5010
* 137 909
+ 5576 911
+ 5577 5460
= 5578 1
+ 5010 773
+ 5047 5580
+ 5576 5468
+ 5576 1
+ 5460 5583
= 5582 5584
* 486 906
+ 5586 8
+ 5586 1
+ 5 5588
= 5587 5589
all 5590
spec 34 5047 940
spec 5591 5010 5592
spec 5585 773 5593
+ 773 5010
+ 5047 5595
+ 911 5460
+ 5576 5597
= 5598 5583
+ 911 1
+ 1 911
= 5600 5601
spec 15 773 940
spec 5602 5010 5603
refl 5596
law 5605
subst 5599 5595 5580 5604 5606
+ 5577 1
+ 5576 5600
= 5608 5609
+ 5586 5
+ 5611 1
= 5612 5587
all 5613
spec 23 5047 940
spec 5614 773 5615
spec 5610 5010 5616
subst 5579 5596 5581 5607 5617
subst 5579 5581 5573 5594 5618
+ 5572 1063
+ 5577 1061
= 5621 5608
refl 5620
law 5623
subst 5622 1063 5010 5500 5624
= 5311 1
+ 773 5047
spec 5602 5047 5603
= 5311 5600
spec 5374 122 5375
refl 5308
law 5631
subst 5629 4973 5047 5630 5632
subst 5626 5627 5572 5628 5633
subst 5567 5308 5572 5634 5569
subst 5313 5620 5575 5625 5635
subst 5313 5575 5573 5619 5636
subst 5574 5309 5573 5637 5569
+ 5010 5047
+ 773 5639
+ 5460 5576
+ 911 5641
= 5642 1
+ 5010 5627
+ 911 5576
+ 5460 5645
= 5646 5468
refl 5644
law 5648
subst 5647 5627 5572 5628 5649
+ 911 5468
+ 5460 5600
= 5651 5652
+ 909 8
+ 909 1
+ 5 5655
= 5654 5656
all 5657
spec 34 773 940
spec 5658 5010 5659
spec 5653 5047 5660
subst 5643 5644 5573 5650 5661
= 5295 5600
= 5294 1
* 911 5364
+ 17 137
* 909 5666
= 5667 1
+ 1063 4973
+ 1061 5310
= 5670 1
+ 5010 4973
+ 5460 5310
= 5673 5468
refl 5672
law 5675
subst 5674 4973 5047 5630 5676
+ 1 5310
= 5670 5678
refl 5669
law 5680
subst 5679 1063 5010 5500 5681
subst 5671 5672 5639 5677 5682
* 909 25
+ 1061 1094
= 5684 5685
spec 5393 5 5394
spec 5686 122 5687
subst 5668 5669 5639 5683 5688
= 5294 1094
spec 4991 5 4992
refl 5301
law 5692
subst 5690 145 5364 5691 5693
subst 5664 5665 5639 5689 5694
refl 5302
law 5696
subst 5663 5301 5639 5695 5697
subst 5307 5640 5573 5662 5698
subst 5307 5573 5309 5638 5699
subst 5307 5309 5304 5571 5700
mp 5305 5306 5701
intro 5702
mp 5299 5300 5703
intro 5704
mp 5293 940 5705
intro 5706
gen 5707
mp 4944 940 5708
intro 5709
dne 5710
mp 5282 940 5711
intro 5712
gen 5713
mp 4947 940 5714
intro 5715
dne 5716
mp 5274 940 5717
intro 5718
gen 5719
mp 493 940 5720
intro 5721
dne 5722
mp 5267 940 5723
intro 5724
gen 5725
mp 496 940 5726
intro 5727
dne 5728
intro 5729
intro 5730
gen 5731
gen 5732
gen 5733
gen 5734
mp 519 5260 5735
intro 5736
+ 122 156
= 522 5738
imp 5739 89
all 5740
imp 5741 89
= 522 156
imp 5743 89
all 5744
imp 5745 89
+ 137 5
= 489 5747
imp 5748 89
all 5749
imp 5750 89
= 489 137
imp 5752 89
all 5753
imp 5754 89
imp 5751 5755
imp 1912 5756
= 983 18
imp 5758 89
all 5759
imp 5760 89
= 983 17
imp 5762 89
all 5763
imp 5764 89
imp 5761 5765
imp 1922 5766
all 5767
spec 472 122 940
spec 5768 17 5769
spec 5757 158 5770
= 158 158
spec 5744 5 940
refl 158
law 5774
mp 5772 5773 5775
intro 5776
mp 5746 5771 5777
= 381 474
spec 5740 1 940
= 1 5738
refl 474
law 5782
subst 5781 474 475 940 5783
+ 0 520
= 1 5785
= 5785 1
+ 0 1510
spec 3 1510 940
= 5785 2
refl 475
law 5791
subst 5790 381 1510 1594 5792
subst 5787 5788 1510 5789 5793
subst 5786 475 1510 5794 5792
subst 1269 1510 475 5795 1594
subst 1269 475 474 5784 5796
mp 5779 5780 5797
intro 5798
mp 5742 5778 5799
mp 547 940 5800
intro 5801
gen 5802
mp 478 940 5803
intro 5804
dne 5805
mp 455 940 5806
intro 5807
gen 5808
mp 481 940 5809
intro 5810
dne 5811
intro 5812
gen 5813
gen 5814
mp 485 5737 5815
intro 5816
+ 5 17
= 381 5818
imp 5819 89
all 5820
imp 5821 89
= 522 18
imp 5823 89
all 5824
imp 5825 89
imp 5826 868
imp 2712 5827
= 489 18
imp 5829 89
all 5830
imp 5831 89
imp 5832 1912
imp 2332 5833
all 5834
spec 467 17 940
spec 5835 1 5836
spec 5828 5 5837
mp 463 5838 940
spec 3435 1 3436
subst 868 8 13 5840 940
mp 5822 5839 5841
intro 5842
intro 5843
gen 5844
gen 5845
gen 5846
mp 473 5817 5847
intro 5848
+ 122 17
= 522 5850
imp 5851 89
all 5852
+ 137 122
+ 5854 1
= 5855 137
imp 5856 89
all 5857
imp 5858 89
spec 102 137 940
subst 1922 0 17 4518 5860
intro 5861
= 123 0
imp 5863 89
all 5864
imp 5865 89
spec 322 17 940
+ 122 137
+ 5868 1
+ 0 137
= 5869 5870
imp 5871 89
all 5872
imp 5873 89
+ 5747 1
+ 0 5
= 5875 5876
imp 5877 89
all 5878
imp 5879 89
= 138 0
imp 5881 89
all 5882
imp 5883 89
imp 5880 5884
+ 486 5
+ 5886 1
= 5887 18
imp 5888 89
all 5889
imp 5890 89
= 3819 17
imp 5892 89
all 5893
imp 5894 89
imp 5891 5895
all 5896
spec 176 17 940
spec 5897 0 5898
spec 5885 122 5899
= 5855 5870
imp 5901 89
all 5902
imp 5903 89
= 5869 5854
imp 5905 89
all 5906
imp 5907 89
+ 137 486
+ 5909 1
+ 486 137
= 5910 5911
imp 5912 89
all 5913
imp 5914 89
+ 5911 1
= 5916 5
imp 5917 89
all 5918
imp 5919 89
= 5910 5
imp 5921 89
all 5922
imp 5923 89
imp 5920 5924
imp 5915 5925
+ 0 122
+ 486 773
+ 5928 1
= 5929 17
imp 5930 89
all 5931
imp 5932 89
= 5929 5
imp 5934 89
all 5935
imp 5936 89
imp 118 5937
imp 5933 5938
all 5939
+ 17 122
spec 135 5941 940
spec 5940 5850 5942
spec 5926 5927 5943
= 5941 5850
= 5868 1
imp 5946 5924
spec 120 5941 940
spec 5947 5850 5948
= 1 5854
spec 4991 17 4992
refl 5850
law 5952
subst 5950 5850 5941 5951 5953
mp 5945 5949 5954
mp 5908 5944 5955
= 138 5870
imp 5957 89
all 5958
imp 5959 89
= 5916 486
imp 5961 89
all 5962
imp 5963 89
= 3819 5
imp 5965 89
all 5966
imp 5967 89
imp 5968 5920
imp 5964 5969
+ 773 486
+ 5971 1
= 5972 17
imp 5973 89
all 5974
imp 5975 89
= 5972 5
imp 5977 89
all 5978
imp 5979 89
imp 118 5980
imp 5976 5981
all 5982
spec 135 5850 940
spec 5983 122 5984
spec 5970 5927 5985
mp 5859 5986 940
= 122 5927
imp 967 5968
spec 120 122 940
spec 5989 5927 5990
= 1 5870
spec 3 122 940
refl 5927
law 5994
subst 5992 5927 122 5993 5995
mp 5988 5991 5996
mp 5960 5987 5997
mp 5904 5956 5998
mp 5874 5900 5999
mp 5866 5867 6000
mp 378 5862 6001
intro 6002
= 3583 137
imp 6004 89
all 6005
imp 6006 89
= 5855 487
imp 6008 89
all 6009
imp 6010 89
= 5916 1508
imp 6012 89
all 6013
imp 6014 89
+ 1508 1
= 6016 5
imp 6017 89
all 6018
imp 6019 89
imp 6020 5920
imp 6015 6021
spec 5983 522 5984
spec 6022 122 6023
= 5850 522
= 5854 1
imp 6026 5920
spec 120 5850 940
spec 6027 522 6028
= 1 487
refl 522
law 6031
subst 6030 522 5850 940 6032
mp 6025 6029 6033
mp 6011 6024 6034
= 3363 137
imp 6036 89
all 6037
imp 6038 89
= 3583 908
imp 6040 89
all 6041
imp 6042 89
= 6016 1010
imp 6044 89
all 6045
imp 6046 89
+ 1010 1
= 6048 5
imp 6049 89
all 6050
imp 6051 89
imp 6052 6020
imp 6047 6053
+ 4973 1
= 6055 17
imp 6056 89
all 6057
imp 6058 89
= 6055 5
imp 6060 89
all 6061
imp 6062 89
imp 118 6063
imp 6059 6064
all 6065
spec 135 522 940
spec 6066 520 6067
spec 6054 122 6068
= 3819 486
imp 6070 89
all 6071
imp 6072 89
= 3824 773
imp 6074 89
all 6075
imp 6076 89
= 6016 1036
imp 6078 89
all 6079
imp 6080 89
imp 118 6081
imp 6077 6082
= 5600 911
imp 6084 89
all 6085
imp 6086 89
+ 5139 1
= 6088 1063
imp 6089 89
all 6090
imp 6091 89
imp 118 6092
imp 6087 6093
all 6094
= 5655 122
imp 6096 89
all 6097
imp 6098 89
+ 1061 1
= 6100 158
imp 6101 89
all 6102
imp 6103 89
imp 118 6104
imp 6099 6105
all 6106
all 6107
spec 167 137 940
spec 6108 137 6109
spec 6095 1 6110
spec 6083 5 6111
spec 107 137 940
mp 6073 6112 6113
imp 131 89
= 8 122
imp 6116 89
all 6117
imp 6118 89
imp 6115 6119
spec 216 5 940
spec 6120 1 6121
mp 210 6122 940
mp 214 6114 6123
mp 6043 6069 6124
= 520 122
= 908 1
imp 6127 6052
spec 120 520 940
spec 6128 122 6129
mp 6126 6130 940
mp 6039 6125 6131
mp 6007 6035 6132
mp 5859 6003 6133
mp 2716 940 6134
intro 6135
= 983 137
imp 6137 89
all 6138
imp 6139 89
spec 6138 1 940
= 3126 5854
+ 1 1036
= 6143 3955
= 1036 137
imp 6144 6145
+ 1 5139
= 6147 13
= 5139 5
imp 6148 6149
all 6150
spec 46 489 940
spec 6151 122 6152
spec 6146 137 6153
= 4636 1
+ 908 489
+ 1010 1036
= 6157 1
* 486 25
* 773 145
= 6160 1
= 6160 983
refl 6159
law 6163
subst 6162 25 5 940 6164
subst 6161 487 5854 940 6165
= 1 6160
* 773 123
+ 1010 983
= 6168 6169
* 911 8
+ 1063 1065
= 6171 6172
all 6173
spec 74 486 940
spec 6174 17 6175
spec 6170 1 6176
subst 6167 6159 6156 6177 6164
subst 6158 6159 5854 6166 6178
= 4636 6143
= 1 1010
refl 908
law 6182
subst 6181 908 137 940 6183
refl 3126
law 6185
subst 6180 137 908 6184 6186
subst 6155 6156 5854 6179 6187
mp 6142 6154 6188
mp 2713 6141 6189
intro 6190
mp 6140 940 6191
intro 6192
gen 6193
mp 117 940 6194
intro 6195
dne 6196
mp 2716 940 6197
intro 6198
mp 210 6136 6199
intro 6200
dne 6201
mp 2716 940 6202
intro 6203
gen 6204
mp 5853 940 6205
intro 6206
dne 6207
mp 2712 940 6208
intro 6209
gen 6210
mp 454 940 6211
intro 6212
dne 6213
intro 6214
intro 6215
gen 6216
gen 6217
gen 6218
mp 468 5849 6219
intro 6220
mp 435 940 940
intro 6222
intro 6223
mp 437 940 6224
intro 6225
dne 6226
mp 314 940 940
intro 6228
intro 6229
mp 434 6227 6230
intro 6231
dne 6232
mp 314 940 6233
mp 437 940 4687
intro 6235
dne 6236
mp 425 940 6237
imp 429 425
imp 560 6239
= 70 122
imp 6241 89
all 6242
imp 6243 89
all 6240
imp 6245 89
imp 6244 6246
imp 6247 89
imp 6248 89
imp 2155 6249
mp 6248 940 940
intro 6251
intro 6252
mp 6250 940 6253
intro 6254
dne 6255
mp 6245 940 940
intro 6257
intro 6258
mp 6247 6256 6259
intro 6260
dne 6261
spec 6240 1 6262
mp 429 6263 940
mp 425 6264 940
intro 6265
intro 6266
gen 6267
mp 441 6238 6268
intro 6269
mp 444 6234 6270
intro 6271
intro 6272
gen 6273
gen 6274
gen 6275
mp 451 6221 6276
intro 6277
+ 17 51
+ 6279 1
+ 5 51
= 6280 6281
imp 6282 89
all 6283
imp 6284 89
= 5875 18
imp 6286 89
all 6287
imp 6288 89
= 138 17
imp 6290 89
all 6291
imp 6292 89
imp 6289 6293
all 6294
spec 176 5 940
spec 6295 1 6296
spec 174 51 6297
= 179 6281
imp 6299 89
all 6300
imp 6301 89
= 6280 178
imp 6303 89
all 6304
imp 6305 89
+ 122 51
+ 6307 1
= 6308 341
imp 6309 89
all 6310
imp 6311 89
= 6308 5
imp 6313 89
all 6314
imp 6315 89
imp 2900 6316
imp 6312 6317
+ 1 51
+ 137 51
+ 6320 1
= 6321 17
imp 6322 89
all 6323
imp 6324 89
= 6321 5
imp 6326 89
all 6327
imp 6328 89
imp 118 6329
imp 6325 6330
all 6331
spec 135 6281 940
spec 6332 6 6333
spec 6318 6319 6334
= 6281 6
= 6279 1
imp 6337 6316
spec 120 6281 940
spec 6338 6 6339
+ 51 5
= 1 178
= 178 1
spec 3435 51 3436
= 1 6279
s 4909
+ 17 0
s 6347
= 6348 203
refl 6346
law 6350
subst 6349 4909 5 4911 6351
addS 5 0
law 6353
subst 6337 6346 6 6352 6354
refl 6281
law 6356
subst 6345 6281 6 6355 6357
subst 6343 6281 6341 6344 6358
refl 6
law 6360
subst 6342 6 6341 6359 6361
subst 6337 6341 6 6362 6344
mp 6336 6340 6363
mp 6306 6335 6364
= 7 6281
imp 6366 89
all 6367
imp 6368 89
imp 196 2900
imp 3841 6370
= 253 17
imp 6372 89
all 6373
imp 6374 89
imp 118 3779
imp 6375 6376
all 6377
spec 135 6 940
spec 6378 203 6379
spec 6371 6319 6380
mp 183 6381 940
= 203 6319
= 6 1
imp 6384 196
spec 120 203 940
spec 6385 6319 6386
= 1 6281
spec 15 1 940
spec 14 51 6389
refl 6319
law 6391
subst 6388 6319 258 6390 6392
= 6281 1
+ 1 0
s 6395
= 6346 203
add0 1
law 6398
refl 6396
law 6400
subst 6397 6395 1 6399 6401
addS 1 0
law 6403
subst 6394 6396 203 6402 6404
subst 6388 6319 203 6405 6392
subst 6384 6319 258 6390 6406
subst 6384 258 6319 6393 6407
mp 6383 6387 6408
mp 6369 6382 6409
mp 6302 6365 6410
mp 6285 6298 6411
intro 6412
gen 6413
gen 6414
mp 421 6278 6415
intro 6416
imp 393 89
all 6418
imp 6419 89
imp 3355 89
all 6421
imp 6422 89
spec 6421 1 940
imp 594 3355
imp 656 3387
all 6426
imp 3483 3414
all 6428
all 6429
spec 397 122 940
spec 6430 17 6431
spec 6427 5 6432
spec 6425 1 6433
mp 368 6434 940
mp 393 6424 6435
intro 6436
mp 6423 940 6437
intro 6438
gen 6439
mp 370 940 6440
intro 6441
dne 6442
mp 6420 940 6443
intro 6444
gen 6445
mp 373 4418 6446
intro 6447
dne 6448
mp 416 940 6449
intro 6450
= 5 5
imp 201 6452
+ 59 17
= 6454 17
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 196 6459
imp 6460 89
imp 289 6461
imp 6462 89
imp 6453 6463
imp 6464 89
spec 414 5 940
intro 2493
mp 6453 940 6467
mp 6462 6468 4487
intro 6469
mp 6465 6466 6470
intro 6471
mp 416 940 6472
intro 6473
mp 202 6451 6474
intro 6475
dne 6476
gen 6477
gen 6478
mp 418 6417 6479
intro 6480
mp 380 940 4522
mp 363 940 4515
spec 384 5 940
mp 367 940 3498
intro 6485
dne 6486
mp 365 6484 6487
intro 6488
mp 386 6483 6489
intro 6490
intro 6491
mp 390 6482 6492
intro 6493
intro 6494
gen 6495
gen 6496
gen 6497
gen 6498
mp 398 6481 6499
intro 6500
spec 334 1 940
mp 289 6502 940
imp 3258 89
all 6504
imp 6505 89
imp 3271 89
all 6507
imp 6508 89
subst 400 5 203 940 2493
= 7 178
imp 6511 89
all 6512
imp 6513 89
+ 3857 5
= 6515 137
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6522 89
all 6523
spec 358 1 940
spec 357 17 6525
+ 3869 1
= 6527 486
imp 6528 89
imp 2880 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
= 7 617
imp 6538 89
all 6539
imp 6540 89
+ 622 1
= 6542 773
imp 6543 89
imp 6541 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
spec 6550 1 940
= 179 341
imp 6554 89
all 6555
imp 6556 89
imp 6557 6517
imp 6558 89
spec 6532 5 940
mp 6557 940 940
mp 6516 6561 940
intro 6562
mp 6559 6560 6563
intro 6564
mp 6534 6553 6565
intro 6566
mp 6552 940 6567
intro 6568
gen 6569
mp 6518 940 6570
intro 6571
dne 6572
intro 6573
mp 6519 940 940
intro 6575
intro 6576
mp 6521 940 6577
intro 6578
dne 6579
mp 6519 6574 6580
intro 6581
mp 6514 940 940
intro 6583
intro 6584
mp 6521 940 6585
intro 6586
dne 6587
mp 6514 6582 6588
intro 6589
mp 6522 6590 940
mp 6537 940 6591
intro 6592
gen 6593
mp 6524 6526 6594
intro 6595
dne 6596
subst 6509 203 5 6510 6597
mp 6506 940 6598
intro 6599
gen 6600
mp 206 6503 6601
intro 6602
dne 6603
intro 6604
gen 6605
gen 6606
mp 377 6501 6607
intro 6608
= 347 178
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 345 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 357 6619
all 6620
= 6515 0
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6514 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
ind 357
+ 58 0
= 6633 0
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 339 6638
imp 6639 89
spec 6629 0 940
spec 339 1 940
mp 339 940 6642
* 203 0
+ 6644 0
= 6645 0
spec 6635 0 940
* 6 0
+ 6648 0
= 6649 1
mul0 203
law 6651
add0 6644
law 6653
subst 6650 6644 0 6652 6654
mp 6646 6647 6655
intro 6656
mp 6637 6643 6657
intro 6658
mp 6640 6641 6659
intro 6660
mp 6631 6632 6661
+ 625 5
= 6663 341
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 2880 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
mp 351 940 940
intro 6674
intro 6675
mp 353 940 6676
intro 6677
dne 6678
* 617 1
+ 6680 5
= 6681 252
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6541 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
= 6 341
imp 6692 89
s 178
+ 6694 1
= 6695 252
imp 6696 89
all 6697
imp 6698 89
+ 625 178
= 6700 341
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
spec 6689 6 940
= 179 252
imp 6709 89
all 6710
imp 6711 89
imp 6343 89
s 341
+ 6714 1
= 6715 5
imp 6716 89
all 6717
imp 6718 89
imp 6713 6719
imp 2900 6720
spec 220 6 940
spec 6721 341 6722
mp 6712 6723 940
mp 6693 6724 940
mp 6699 940 6725
+ 346 6
= 6727 178
spec 6702 1 940
+ 622 178
= 6730 1
s 347
+ 622 17
s 6733
= 6734 203
refl 6732
law 6736
subst 6735 347 17 940 6737
addS 346 5
law 6739
subst 6731 6732 178 6738 6740
mp 6728 6729 6741
intro 6742
mp 6704 6726 6743
intro 6744
mp 6707 6708 6745
intro 6746
mp 6691 940 6747
intro 6748
+ 625 0
= 6750 341
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 3775 6755
imp 6756 89
spec 6689 0 940
spec 339 122 940
mp 3775 940 6759
* 341 203
+ 6761 0
= 6762 178
spec 6752 203 940
+ 4288 0
= 6765 1
+ 346 341
= 4131 1
+ 64 1
+ 64 178
= 6769 6770
= 1 252
subst 6342 6 341 940 6361
refl 341
law 6774
subst 6772 341 6 6773 6775
+ 58 6
refl 6777
law 6778
subst 6771 6 341 6776 6779
subst 6768 6727 178 6741 6780
mulS 341 1
law 6782
add0 6761
law 6784
subst 6766 6761 6767 6783 6785
subst 6766 6767 178 6781 6786
mp 6763 6764 6787
intro 6788
mp 6754 6760 6789
intro 6790
mp 6757 6758 6791
intro 6792
mp 6691 940 6793
intro 6794
mp 6693 6749 6795
intro 6796
dne 6797
mp 6691 940 6798
intro 6799
gen 6800
mp 350 6679 6801
intro 6802
dne 6803
intro 6804
mp 345 940 940
intro 6806
intro 6807
mp 353 940 6808
intro 6809
dne 6810
mp 345 6805 6811
mp 6673 940 6812
intro 6813
gen 6814
mp 356 940 6815
intro 6816
dne 6817
intro 6818
gen 6819
mp 6621 6662 6820
gen 6821
mp 359 6609 6822
intro 6823
gen 4511
mp 340 6824 6825
intro 6826
spec 208 1 940
mp 202 6828 4485
intro 6829
gen 6830
mp 335 6827 6831
intro 6832
mp 102 940 2500
spec 92 1 940
mp 92 940 6835
intro 940
intro 6837
gen 6838
mp 326 6836 6839
intro 6840
mp 329 6834 6841
intro 6842
gen 6843
mp 333 6833 6844
intro 6845
spec 224 1 940
spec 223 0 6847
mp 321 6848 940
mp 112 6849 4412
intro 6850
gen 6851
mp 323 6846 6852
intro 6853
imp 6119 658
imp 131 6855
spec 224 5 940
spec 6856 1 6857
imp 202 131
imp 463 6859
spec 303 5 940
spec 6860 1 6861
mp 300 6862 940
mp 202 6863 940
mp 118 6858 6864
spec 303 1 940
spec 302 5 6866
mp 314 6867 940
mp 2233 6868 940
mp 214 6865 6869
mp 114 940 6870
intro 6871
subst 114 0 5 2494 940
intro 6873
= 48 17
imp 6875 89
all 6876
imp 6877 89
spec 309 5 940
subst 425 1 0 940 940
mp 6878 6879 6880
mp 399 6874 6881
subst 2838 1 5 6882 4482
mp 114 940 6883
intro 6884
mp 202 6872 6885
intro 6886
dne 6887
mp 114 940 6888
intro 6889
subst 658 0 1 4483 940
intro 6891
spec 309 1 940
subst 314 5 0 940 940
mp 308 6893 6894
mp 201 6892 6895
mp 114 940 6896
intro 6897
mp 2233 6890 6898
intro 6899
dne 6900
intro 6901
intro 6902
gen 6903
gen 6904
mp 318 6854 6905
intro 6906
spec 49 1 940
= 1 3515
refl 48
law 6910
subst 6909 48 5 940 6911
subst 658 48 0 6908 6912
mp 399 940 6913
intro 6914
gen 6915
mp 307 940 6916
intro 6917
dne 6918
intro 6919
gen 6920
mp 310 6907 6921
intro 6922
= 3251 17
imp 6924 89
all 6925
imp 6926 89
= 123 158
imp 6928 89
all 6929
imp 6930 89
= 138 156
imp 6932 89
all 6933
imp 6934 89
= 157 5
imp 6936 89
all 6937
imp 6938 89
imp 6939 2890
imp 6935 6940
imp 118 5968
imp 5895 6942
all 6943
spec 135 17 940
spec 6944 70 6945
spec 6941 5 6946
= 138 520
imp 6948 89
all 6949
imp 6950 89
imp 289 6951
spec 295 17 940
spec 6952 1 6953
mp 289 6954 4417
mp 6931 6947 6955
imp 4894 6939
spec 120 70 940
spec 6957 5 6958
mp 297 6959 940
mp 6927 6956 6960
intro 6961
= 158 381
subst 6963 1 0 940 2143
subst 4894 3291 0 3307 6964
subst 658 70 0 6965 4907
mp 399 940 6966
intro 6967
mp 202 6962 6968
mp 127 940 6969
intro 6970
gen 6971
mp 299 940 6972
intro 6973
dne 6974
intro 6975
intro 6976
gen 6977
gen 6978
mp 304 6923 6979
intro 6980
+ 2051 1
= 6982 69
imp 6983 89
all 6984
imp 6985 89
= 25 2051
imp 6987 89
all 6988
imp 6989 89
* 122 51
= 123 6991
imp 6992 89
all 6993
imp 6994 89
+ 6991 1
= 6996 5
imp 6997 89
all 6998
imp 6999 89
imp 7000 131
imp 6995 7001
imp 118 2890
imp 6293 7003
all 7004
* 5 51
spec 135 5 940
spec 7005 7006 7007
spec 7002 59 7008
= 5 7006
imp 658 131
spec 120 5 940
spec 7011 7006 7012
= 1 2051
spec 53 5 940
refl 7006
law 7016
subst 7014 7006 5 7015 7017
mp 7010 7013 7018
mp 6990 7009 7019
= 6996 158
imp 7021 89
all 7022
imp 7023 89
imp 289 7024
imp 2760 7025
= 138 137
imp 7027 89
all 7028
imp 7029 89
= 157 520
imp 7031 89
all 7032
imp 7033 89
imp 118 7034
imp 7030 7035
all 7036
= 3363 158
imp 7038 89
all 7039
imp 7040 89
imp 118 7041
imp 3823 7042
all 7043
all 7044
spec 167 5 940
spec 7045 5 7046
spec 7037 51 7047
spec 7026 1 7048
mp 2756 7049 2782
mp 289 7050 940
mp 6986 7020 7051
intro 7052
gen 7053
gen 7054
mp 296 6981 7055
intro 7056
imp 244 89
spec 250 1 940
spec 249 5 7059
= 2034 878
s 2007
+ 7062 1
= 7063 797
imp 7064 89
all 7065
imp 7066 89
s 792
+ 7068 1
= 7069 5
imp 7070 89
all 7071
imp 7072 89
= 2007 1
imp 7074 89
imp 7073 7075
spec 199 2034 940
spec 7076 878 7077
= 7069 158
imp 7079 89
all 7080
imp 7081 89
imp 2890 7082
imp 701 7083
imp 3318 7084
= 637 137
imp 7086 89
all 7087
imp 7088 89
s 589
+ 7090 1
= 7091 520
imp 7092 89
all 7093
imp 7094 89
imp 118 7095
imp 262 7096
imp 7089 7097
all 7098
spec 274 1 940
spec 273 5 7100
spec 7099 17 7101
spec 7085 17 7102
mp 244 7103 940
mp 279 7104 940
spec 107 17 940
mp 2760 7105 7106
mp 7067 7078 7107
= 797 1
subst 1940 70 2034 2038 940
subst 7109 69 2034 7110 1891
subst 2490 878 2034 7111 2498
mp 7061 7108 7112
intro 7113
mp 7058 7060 7114
mp 118 6858 7115
imp 2900 89
imp 7117 6119
spec 250 5 940
spec 7118 1 7119
= 878 2034
s 797
+ 7122 1
= 7123 2007
imp 7124 89
all 7125
imp 7126 89
s 1678
+ 7128 1
= 7129 5
imp 7130 89
all 7131
imp 7132 89
imp 7109 89
imp 7133 7134
spec 199 878 940
spec 7135 2034 7136
= 7129 69
imp 7138 89
all 7139
imp 7140 89
imp 2890 7141
imp 701 7142
imp 2896 7143
= 3864 122
imp 7145 89
all 7146
imp 7147 89
s 908
+ 7149 1
= 7150 158
imp 7151 89
all 7152
imp 7153 89
imp 118 7154
imp 262 7155
imp 7148 7156
all 7157
all 7158
spec 274 5 940
spec 7159 1 7160
spec 272 17 7161
spec 7144 17 7162
mp 196 7163 940
mp 279 7164 940
mp 2760 7165 7106
mp 7127 7137 7166
mp 7121 7167 7111
intro 7168
mp 248 7120 7169
mp 214 7116 7170
intro 7171
intro 7172
gen 7173
gen 7174
gen 7175
mp 285 7057 7176
intro 7177
* 252 17
+ 7179 1
= 7180 158
imp 7181 89
all 7182
imp 7183 89
= 264 7179
imp 7185 89
all 7186
imp 7187 89
s 905
+ 7189 1
* 617 122
= 7190 7191
imp 7192 89
all 7193
imp 7194 89
+ 7191 1
= 7196 5
imp 7197 89
all 7198
imp 7199 89
= 7190 5
imp 7201 89
all 7202
imp 7203 89
imp 7200 7204
imp 7195 7205
s 1007
+ 7207 1
= 7208 17
imp 7209 89
all 7210
imp 7211 89
= 7208 5
imp 7213 89
all 7214
imp 7215 89
imp 118 7216
imp 7212 7217
all 7218
s 158
spec 135 7220 940
spec 7219 3869 7221
spec 7206 70 7222
+ 156 51
+ 7224 1
= 7225 7179
imp 7226 89
all 7227
imp 7228 89
= 264 7224
imp 7230 89
all 7231
imp 7232 89
+ 905 51
= 7190 7234
imp 7235 89
all 7236
imp 7237 89
+ 7234 1
= 7239 5
imp 7240 89
all 7241
imp 7242 89
imp 7243 7204
imp 7238 7244
+ 158 51
spec 7219 7246 7221
spec 7245 3869 7247
= 7220 7246
= 263 1
imp 7250 7204
spec 120 7220 940
spec 7251 7246 7252
+ 51 2007
= 1 7224
= 7224 1
+ 2007 51
+ 792 1
+ 1 792
= 7258 7259
spec 15 2007 940
spec 7260 51 7261
= 7224 6319
refl 7246
law 7264
subst 7263 158 2007 2561 7265
subst 7256 7257 7254 7262 7266
subst 7255 7246 7254 7267 7265
+ 792 51
= 1 7269
= 7269 1
+ 2007 0
s 7272
+ 792 0
s 7274
= 7275 203
add0 2007
law 7277
refl 7273
law 7279
subst 7276 7272 2007 7278 7280
addS 2007 0
law 7282
subst 7271 7273 7062 7281 7283
refl 7257
law 7285
subst 7270 7257 7062 7284 7286
= 263 203
refl 7220
law 7289
subst 7288 158 2007 2561 7290
subst 7250 7062 7257 7287 7291
subst 7250 7257 7254 7262 7292
subst 7250 7254 7246 7268 7293
mp 7249 7253 7294
mp 7233 7248 7295
+ 156 17
+ 7297 1
= 7298 7179
imp 7299 89
all 7300
imp 7301 89
= 7225 7297
imp 7303 89
all 7304
imp 7305 89
+ 905 122
= 7239 7307
imp 7308 89
all 7309
imp 7310 89
+ 7307 1
= 7312 5
imp 7313 89
all 7314
imp 7315 89
imp 7316 7243
imp 7311 7317
+ 1007 51
+ 7319 1
= 7320 17
imp 7321 89
all 7322
imp 7323 89
= 7320 5
imp 7325 89
all 7326
imp 7327 89
imp 118 7328
imp 7324 7329
all 7330
+ 158 5
spec 135 7246 940
spec 7331 7332 7333
spec 7318 3869 7334
= 157 156
imp 7336 89
all 7337
imp 7338 89
+ 905 1
= 7340 905
imp 7341 89
all 7342
imp 7343 89
+ 905 5
= 7239 7345
imp 7346 89
all 7347
imp 7348 89
imp 289 7349
imp 7344 7350
+ 1007 1
= 7352 1007
imp 7353 89
all 7354
imp 7355 89
+ 1007 17
+ 7357 1
+ 1007 5
= 7358 7359
imp 7360 89
all 7361
imp 7362 89
imp 118 7363
imp 7356 7364
all 7365
+ 1031 1
= 7367 122
imp 7368 89
all 7369
imp 7370 89
+ 1031 17
+ 7372 1
= 7373 145
imp 7374 89
all 7375
imp 7376 89
imp 118 7377
imp 7371 7378
all 7379
all 7380
spec 154 158 940
spec 7381 158 7382
spec 7366 51 7383
spec 7351 5 7384
spec 107 158 940
mp 7339 7385 7386
mp 262 7387 940
mp 7306 7335 7388
= 7332 3869
= 7297 1
imp 7391 7316
spec 120 7332 940
spec 7392 3869 7393
+ 5 2007
= 1 7179
= 7179 1
+ 51 122
* 7398 5
+ 51 137
* 7400 17
= 7401 1
* 51 5
+ 7403 158
+ 1841 156
= 7405 1
+ 5 158
+ 17 156
= 7408 25
refl 7407
law 7410
subst 7409 158 2007 2561 7411
+ 1 156
= 7405 7413
spec 56 5 940
refl 7404
law 7416
subst 7414 7403 5 7415 7417
subst 7406 7407 7395 7412 7418
* 7400 1
+ 55 522
= 7420 7421
* 6341 1
+ 55 59
= 7423 7424
all 7425
spec 80 51 940
spec 7426 122 7427
spec 7422 5 7428
subst 7402 7404 7395 7419 7429
= 7179 2034
= 252 1
spec 4991 51 4992
= 1 6320
= 6320 1
s 3302
+ 137 0
s 7437
= 7438 203
refl 7436
law 7440
subst 7439 3302 122 3304 7441
addS 122 0
law 7443
subst 7435 7436 341 7442 7444
refl 6307
law 7446
subst 7434 6307 341 7445 7447
subst 7432 6307 7398 7433 7448
refl 3869
law 7450
subst 7431 341 7398 7449 7451
subst 7397 7399 7395 7430 7452
subst 7396 3869 7395 7453 7451
+ 2007 5
spec 7260 5 7261
= 7297 42
refl 7332
law 7458
subst 7457 158 2007 2561 7459
subst 7391 7455 7395 7456 7460
subst 7391 7395 3869 7454 7461
mp 7390 7394 7462
mp 7302 7389 7463
mp 7229 7296 7464
mp 7188 7223 7465
= 3864 137
imp 7467 89
all 7468
imp 7469 89
= 7196 520
imp 7471 89
all 7472
imp 7473 89
imp 131 7474
imp 7470 7475
= 3919 486
imp 7477 89
all 7478
imp 7479 89
= 4243 487
imp 7481 89
all 7482
imp 7483 89
imp 118 7484
imp 7480 7485
all 7486
= 3933 122
imp 7488 89
all 7489
imp 7490 89
= 4324 158
imp 7492 89
all 7493
imp 7494 89
imp 118 7495
imp 7491 7496
all 7497
all 7498
spec 167 341 940
spec 7499 17 7500
spec 7487 5 7501
spec 7476 1 7502
mp 257 7503 940
mp 118 7504 940
mp 7184 7466 7505
intro 7506
intro 7507
intro 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 275 7178 7513
intro 7514
mp 196 940 4383
intro 7516
dne 7517
intro 7518
gen 7519
gen 7520
mp 251 7515 7521
intro 7522
imp 2838 89
spec 220 1 940
spec 219 5 7525
mp 214 7526 6123
spec 7011 1 7012
subst 2838 1 5 940 4482
mp 114 7528 7529
mp 118 940 7530
intro 7531
mp 7524 7527 7532
intro 7533
gen 7534
gen 7535
mp 247 7523 7536
intro 7537
imp 127 89
= 231 230
= 123 137
imp 7541 89
all 7542
imp 7543 89
= 230 2527
imp 7545 2956
imp 7544 7546
= 2527 231
imp 7548 657
imp 6293 7549
all 7550
spec 236 5 940
spec 7551 17 7552
spec 7547 1 7553
imp 2890 89
imp 7555 2863
spec 216 17 940
spec 7556 5 7557
mp 7539 7558 940
mp 735 7554 7559
* 122 6
= 1 7561
refl 230
law 7563
subst 7562 230 231 940 7564
mp 7540 7560 7565
subst 400 5 17 7566 2493
mp 37 940 7567
intro 7568
= 2527 230
= 122 17
imp 7570 7571
imp 142 7572
* 137 203
= 7574 231
imp 7575 3588
imp 5895 7576
all 7577
spec 236 17 940
spec 7578 5 7579
spec 7573 1 7580
mp 127 7581 940
mp 232 7582 940
mp 37 940 7583
intro 7584
mp 7539 7569 7585
intro 7586
dne 7587
intro 7588
gen 7589
gen 7590
gen 7591
mp 240 7538 7592
intro 7593
* 1 6
= 7595 0
= 137 138
= 1 7437
refl 3302
law 7599
subst 7598 3302 122 3304 7600
subst 7597 0 1 4483 7601
subst 967 123 17 940 7602
intro 7603
= 6769 0
+ 878 1
= 7606 0
imp 7607 201
spec 228 64 940
spec 7608 1 7609
+ 878 5
= 7611 1
* 5 178
= 1 7613
mulS 1 5
law 7615
refl 7595
law 7617
subst 7614 7595 6769 7616 7618
subst 7612 7595 0 940 7619
mp 7605 7610 7620
mp 201 7604 7621
intro 7622
+ 7561 7595
+ 7561 0
= 7624 7625
+ 1 7613
= 7627 6395
= 7613 0
imp 7628 7629
* 17 341
+ 1 7631
= 7632 13
= 7631 5
imp 7633 7634
all 7635
spec 46 7595 940
spec 7636 0 7637
spec 7630 7561 7638
* 137 178
+ 7640 7613
= 7641 1
* 123 6
* 5747 178
= 7644 1
* 17 6
* 122 178
= 7647 1
+ 7640 0
= 1 7649
add0 7561
law 7651
refl 7625
law 7653
subst 7650 7625 7561 7652 7654
= 1 7640
refl 7561
law 7657
subst 7656 7561 7646 940 7658
subst 7648 7561 7625 7655 7659
* 1 178
= 7644 7661
refl 7643
law 7663
subst 7662 123 17 940 7664
subst 7645 7646 7625 7660 7665
+ 2007 122
+ 64 7667
+ 1 7668
= 1 7644
* 5399 6341
+ 5 137
+ 51 17
* 7672 7673
= 7674 1
+ 1 64
+ 7676 7667
+ 5 878
+ 7678 1
+ 5 7606
= 7679 7680
spec 23 1 940
spec 22 64 7682
spec 7681 7667 7683
* 1 6341
* 122 6341
+ 7685 7686
* 5 7673
* 137 7673
+ 7688 7689
= 7690 1
+ 7676 7686
+ 7678 7689
= 7693 7679
= 7689 1
+ 122 2007
spec 4991 2007 4992
+ 6991 158
+ 2087 156
= 7699 1
+ 122 158
+ 137 156
= 7702 138
refl 7701
law 7704
subst 7703 158 2007 2561 7705
= 7699 7413
spec 53 122 940
refl 7698
law 7709
subst 7707 6991 122 7708 7710
subst 7700 7701 7696 7706 7711
* 137 258
+ 2087 522
= 7713 7714
* 486 8
+ 487 489
= 7716 7717
all 7718
spec 74 122 940
spec 7719 51 7720
spec 7715 5 7721
subst 7695 7698 7696 7712 7722
subst 7695 7696 7667 7697 7723
refl 7692
law 7725
subst 7694 7686 7667 7724 7726
+ 1 7689
= 7690 7728
= 7688 1
+ 52 64
+ 7006 878
+ 1 878
= 7732 7733
spec 53 1 940
refl 7731
law 7736
subst 7734 52 1 7735 7737
* 5 258
+ 7006 59
= 7739 7740
spec 74 1 940
spec 73 51 7742
spec 7741 5 7743
subst 7730 7731 7676 7738 7744
refl 7687
law 7746
subst 7729 7685 7676 7745 7747
subst 7691 7692 7677 7727 7748
* 7672 1
+ 59 522
= 7750 7751
spec 80 1 940
spec 79 122 7753
spec 7752 6341 7754
subst 7675 7687 7677 7749 7755
subst 7675 7677 7669 7684 7756
* 5399 6
* 7672 178
= 7759 7750
refl 7758
law 7761
subst 7760 6 6341 6359 7762
spec 4991 1 4992
subst 7662 123 5399 7764 7664
subst 7645 7758 7671 7763 7765
subst 7645 7671 7669 7757 7766
subst 7670 7643 7669 7767 7664
+ 7667 7676
+ 792 137
+ 7770 7678
= 7771 1
+ 64 122
+ 1 7773
+ 2007 7774
+ 878 137
+ 5 7776
+ 792 7777
= 7778 1
+ 2007 7773
+ 1 7780
+ 792 7776
+ 5 7782
= 7783 8
+ 792 7606
+ 878 7258
= 7785 7786
+ 1397 8
+ 1397 1
+ 5 7789
= 7788 7790
all 7791
spec 34 2007 940
spec 7792 64 7793
spec 7787 122 7794
refl 7781
law 7796
subst 7784 7780 7668 7795 7797
+ 792 8
+ 5 7258
= 7799 7800
spec 7792 1 7793
spec 7801 7773 7802
subst 7779 7781 7669 7798 7803
+ 122 7676
+ 2007 7805
+ 137 7678
+ 792 7807
= 7808 7258
= 7807 1
+ 122 64
+ 1 7811
+ 137 878
+ 5 7813
= 7814 8
spec 4991 64 4992
refl 7812
law 7817
subst 7815 7811 7773 7816 7818
+ 137 8
+ 5 138
= 7820 7821
+ 486 8
+ 5 3819
= 7823 7824
all 7825
spec 34 122 940
spec 7826 1 7827
spec 7822 64 7828
subst 7810 7812 7774 7819 7829
refl 7806
law 7831
subst 7809 7805 7774 7830 7832
+ 7770 1
+ 792 138
= 7834 7835
+ 1397 5
+ 7837 1
= 7838 7788
all 7839
spec 23 2007 940
spec 7840 122 7841
spec 7836 7676 7842
subst 7772 7806 7775 7833 7843
subst 7772 7775 7669 7804 7844
+ 7667 7595
+ 7770 7613
= 7847 7834
= 7613 1
= 7613 59
subst 7850 6 6341 6359 7618
subst 7849 7685 7676 7745 7851
refl 7846
law 7853
subst 7848 7595 7676 7852 7854
= 7641 7627
= 7640 1
= 7640 522
subst 7858 6 6341 6359 7658
subst 7857 7686 7667 7724 7859
refl 7624
law 7861
subst 7856 7561 7667 7860 7862
subst 7642 7846 7769 7855 7863
subst 7642 7769 7669 7845 7864
subst 7642 7669 7643 7768 7865
subst 7642 7643 7625 7666 7866
mp 7626 7639 7867
mp 7596 7623 7868
mp 7571 940 7869
intro 7870
gen 7871
mp 126 940 7872
intro 7873
dne 7874
intro 7875
intro 7876
gen 7877
gen 7878
gen 7879
mp 237 7594 7880
intro 7881
+ 5 203
= 7883 0
= 203 0
imp 7884 7885
imp 227 7886
all 7887
= 6395 0
imp 7889 4459
ind 227
mp 7890 7891 4475
= 9 0
nz 8
law 7894
s 18
= 7896 1
+ 17 6
= 1 7898
addS 5 1
law 7900
refl 7883
law 7902
subst 7899 7883 9 7901 7903
subst 7897 7883 0 940 7904
mp 7893 7895 7905
intro 7906
dne 7907
intro 7908
intro 7909
gen 7910
mp 7888 7892 7911
gen 7912
mp 229 7882 7913
intro 7914
= 179 17
imp 7916 89
all 7917
imp 7918 89
spec 191 5 940
spec 6378 1 6379
spec 2902 5 7921
imp 659 2900
imp 131 7923
spec 220 5 940
spec 7924 1 7925
mp 118 7926 940
mp 197 7927 940
mp 196 7922 7928
mp 214 7929 940
mp 7919 7920 7930
intro 7931
dne 7932
intro 7933
intro 7934
gen 7935
gen 7936
mp 225 7915 7937
intro 7938
mp 202 6828 940
spec 255 1 940
+ 252 5
= 7942 1
= 1 143
refl 145
law 7945
subst 7944 145 17 940 7946
subst 379 17 145 7947 1277
= 7942 138
+ 51 5399
+ 122 203
+ 137 6
= 1 7952
= 7952 1
+ 122 258
+ 137 6341
= 7956 1
+ 51 123
+ 51 5747
= 7959 258
refl 7958
law 7961
subst 7960 123 5399 7764 7962
+ 137 258
+ 51 138
= 7964 7965
spec 7826 51 7827
spec 7966 1 7967
subst 7957 7958 7950 7963 7968
= 7952 138
refl 7951
law 7971
subst 7970 203 258 6407 7972
subst 7954 7955 7950 7969 7973
subst 7953 7951 7950 7974 7972
+ 7398 1
+ 7400 5
= 7977 1
+ 7400 1
= 7979 7965
+ 6341 1
+ 51 8
= 7981 7982
all 7983
spec 23 51 940
spec 7984 122 7985
spec 7980 1 7986
subst 7978 7958 7950 7963 7987
= 7942 13
refl 637
law 7990
subst 7989 341 7398 7449 7991
subst 7943 7976 7950 7988 7992
subst 7943 7950 7951 7975 7993
subst 7949 203 5 6510 7994
subst 7943 145 17 7948 7995
mp 2893 7941 7996
intro 7997
mp 257 940 7998
intro 7999
gen 8000
mp 206 7940 8001
intro 8002
dne 8003
mp 2896 940 8004
intro 8005
= 122 123
= 1 3302
add0 17
law 8009
refl 6347
law 8011
subst 8008 6347 17 8010 8012
subst 8007 0 1 4483 8013
subst 948 25 5 940 8014
mp 37 940 8015
intro 8016
dne 8017
mp 2896 940 8018
intro 8019
mp 202 8006 8020
intro 8021
dne 8022
mp 2896 940 8023
intro 8024
gen 8025
mp 117 940 8026
intro 8027
dne 8028
intro 8029
intro 8030
gen 8031
gen 8032
mp 221 7939 8033
intro 8034
= 8 178
imp 8036 89
all 8037
imp 8038 89
imp 248 8039
all 8040
imp 216 8041
all 8042
imp 112 89
imp 8044 321
all 8045
ind 216
mp 112 940 4412
intro 8048
dne 8049
intro 8050
gen 8051
mp 8046 8047 8052
= 8 252
imp 8054 89
all 8055
imp 8056 89
spec 185 1 940
spec 184 17 8058
spec 7556 1 940
imp 2890 3802
spec 185 17 940
spec 8061 1 8062
mp 131 8063 940
subst 3779 203 5 6510 8064
mp 2896 940 8065
intro 8066
mp 6115 8060 8067
mp 6119 8059 8068
subst 8057 203 5 6510 8069
mp 2791 940 8070
intro 8071
gen 8072
mp 206 7940 8073
intro 8074
dne 8075
mp 8039 940 8076
intro 8077
= 8 341
imp 8079 89
all 8080
imp 8081 89
spec 112 6 940
subst 8082 0 1 4483 8083
mp 8039 940 8084
intro 8085
mp 202 8078 8086
intro 8087
dne 8088
intro 8089
gen 8090
intro 8091
gen 8092
mp 8043 8053 8093
mp 217 8035 8094
intro 8095
imp 7885 89
= 6 203
imp 8098 89
all 8099
imp 8100 89
imp 8097 8101
imp 208 8102
all 8103
imp 4459 89
= 0 203
imp 8106 89
all 8107
imp 8108 89
imp 8105 8109
ind 208
mp 4459 940 2928
intro 8112
dne 8113
intro 8114
mp 8110 8111 8115
= 203 203
spec 8099 1 940
refl 203
law 8119
mp 8117 8118 8120
intro 8121
intro 8122
intro 8123
gen 8124
mp 8104 8116 8125
mp 209 8096 8126
intro 8127
mp 196 7922 940
spec 120 1 940
spec 119 5 8130
subst 400 5 1 940 2493
mp 2838 8131 8132
mp 214 8129 8133
mp 7919 7920 8134
intro 8135
intro 8136
gen 8137
gen 8138
mp 200 8128 8139
intro 8140
nz 1
law 8142
= 7883 4909
+ 1 6
= 8145 6395
= 6 0
imp 8146 8147
+ 1 178
= 8149 13
= 178 5
imp 8150 8151
all 8152
spec 46 203 940
spec 8153 0 8154
spec 8148 5 8155
= 7898 1
+ 178 5
= 8158 1
= 1 6347
refl 4909
law 8161
subst 8160 4909 5 4911 8162
subst 8159 5 4909 8163 940
+ 51 13
= 1 8158
+ 7673 5
= 8167 1
+ 51 18
= 8169 258
refl 7982
law 8171
subst 8170 8 13 5840 8172
+ 7673 1
+ 51 25
= 8174 8175
spec 7984 5 7985
spec 8176 1 8177
subst 8168 7982 8165 8173 8178
= 8158 13
refl 7
law 8181
subst 8180 6 6341 6359 8182
subst 8159 7981 8165 8179 8183
subst 8166 7 8165 8184 8182
+ 5 258
+ 17 6341
= 8187 1
+ 17 258
= 8189 8175
+ 122 8
+ 5 123
= 8191 8192
all 8193
spec 34 5 940
spec 8194 51 8195
spec 8190 1 8196
subst 8188 7982 8165 8173 8197
= 7898 25
subst 8199 203 258 6407 7903
subst 8157 8186 8165 8198 8200
subst 8157 8165 7 8185 8201
subst 8157 7 4909 8164 8202
mp 8144 8156 8203
mp 7885 8143 8204
mp 89 940 8205
intro 8206
gen 8207
mp 189 940 8208
intro 8209
dne 8210
intro 8211
gen 8212
mp 192 8141 8213
intro 8214
spec 3839 1 940
+ 341 5
= 8217 203
= 1 145
refl 25
law 8220
subst 8219 25 5 940 8221
subst 400 5 25 8222 2493
= 8217 1
+ 51 42
s 25
s 145
= 1 8227
= 8227 1
+ 42 51
+ 5364 51
= 8231 1
+ 1 7673
= 8186 7982
spec 34 1 940
spec 33 51 8235
spec 8234 17 8236
+ 1 6279
+ 5 6307
= 8239 8
spec 5400 51 5401
refl 8238
law 8242
subst 8240 6279 7673 8241 8243
+ 5364 1
= 8245 8192
spec 22 17 7682
spec 8246 51 8247
subst 8232 8238 8233 8244 8248
subst 8232 8233 8225 8237 8249
s 42
= 1 8231
+ 42 0
s 8253
+ 5364 0
s 8255
= 8256 203
add0 42
law 8258
refl 8254
law 8260
subst 8257 8253 42 8259 8261
addS 42 0
law 8263
subst 8232 8254 8251 8262 8264
refl 8230
law 8266
subst 8252 8230 8251 8265 8267
= 8227 203
refl 8226
law 8270
subst 8269 25 42 5402 8271
subst 8229 8251 8230 8268 8272
subst 8229 8230 8225 8250 8273
subst 8228 8226 8225 8274 8271
+ 7398 5
= 8276 1
+ 51 145
= 8278 258
refl 8175
law 8280
subst 8279 25 42 5402 8281
= 7976 7958
spec 7984 17 7985
spec 8283 1 8284
subst 8277 8175 8225 8282 8285
= 8217 13
= 341 1
= 1 6307
= 6307 1
= 7436 203
refl 6348
law 8292
subst 8291 6347 17 8010 8293
addS 17 0
law 8295
subst 8290 6348 178 8294 8296
refl 6279
law 8298
subst 8289 6279 178 8297 8299
subst 8288 6279 7673 8241 8300
refl 179
law 8302
subst 8287 178 7673 8301 8303
subst 8224 8174 8225 8286 8304
subst 8224 8225 8226 8275 8305
subst 8218 25 5 8223 8306
mp 180 8216 8307
intro 8308
mp 3841 940 8309
intro 8310
gen 8311
mp 117 940 8312
intro 8313
dne 8314
intro 8315
gen 8316
gen 8317
mp 186 8215 8318
intro 8319
spec 140 1 940
+ 123 5
= 8322 18
= 5875 123
= 5747 122
imp 8324 8325
+ 486 17
+ 8327 1
= 8328 8
= 8327 5
imp 8329 8330
all 8331
spec 40 123 940
spec 8332 17 8333
spec 8326 5 8334
+ 5747 17
= 8336 1
+ 1 5364
+ 143 5
= 1 8339
= 8339 1
+ 5666 5
= 8342 1
+ 5 5399
spec 8194 1 8195
spec 32 122 8345
+ 17 5747
= 8347 25
refl 8192
law 8349
subst 8348 123 5399 7764 8350
+ 5666 1
+ 17 138
= 8352 8353
= 169 8191
all 8355
spec 23 5 940
spec 8356 122 8357
spec 8354 1 8358
subst 8343 8192 8344 8351 8359
subst 8343 8344 8338 8346 8360
= 8339 13
refl 169
law 8363
subst 8362 145 5364 5691 8364
subst 8341 8245 8338 8361 8365
subst 8340 169 8338 8366 8364
+ 5399 5
+ 7672 17
= 8369 1
+ 1 145
+ 5 143
= 8372 8
refl 8371
law 8374
subst 8373 145 5364 5691 8375
+ 7672 1
= 8377 7821
spec 22 122 7682
spec 8378 5 8379
subst 8370 8371 8338 8376 8380
= 8336 42
refl 8322
law 8383
subst 8382 123 5399 7764 8384
subst 8337 8368 8338 8381 8385
subst 8337 8338 169 8367 8386
subst 8337 169 18 940 8387
mp 8323 8335 8388
mp 124 8321 8389
intro 8390
mp 142 940 8391
intro 8392
gen 8393
mp 172 940 8394
intro 8395
dne 8396
intro 8397
gen 8398
gen 8399
gen 8400
mp 177 8320 8401
intro 8402
= 7340 156
imp 8404 89
all 8405
imp 8406 89
= 7352 905
imp 8408 89
all 8409
imp 8410 89
+ 2007 522
+ 905 8412
= 8413 156
spec 8409 8412 940
+ 792 64
+ 1007 8416
= 8417 1510
+ 773 17
= 1 8419
refl 5886
law 8421
subst 8420 5886 137 940 8422
subst 3375 137 5886 8423 3969
* 8419 5
+ 792 8425
+ 1007 8426
* 8419 1
= 8427 8428
= 1 5747
refl 123
law 8431
subst 8430 123 17 940 8432
subst 379 17 123 8433 1277
= 8427 1
+ 2007 1397
+ 1412 8436
+ 64 8437
* 5886 123
* 8419 5747
= 1 8440
= 8440 1
+ 5 486
* 8443 5399
+ 17 773
* 8445 7672
= 8446 1
+ 64 2007
+ 1412 1397
+ 8448 8449
+ 878 792
+ 1622 1573
+ 8451 8452
= 8453 1
+ 2007 8449
+ 64 8455
+ 792 8452
+ 878 8457
= 8458 7606
+ 1622 1
+ 792 8460
+ 1622 7258
= 8461 8462
spec 7792 1412 7793
spec 8463 1397 8464
refl 8456
law 8466
subst 8459 8455 8437 8465 8467
+ 8451 1
= 8469 7786
+ 797 5
+ 8471 1
+ 797 8
= 8472 8473
all 8474
spec 23 64 940
spec 8475 2007 8476
spec 8470 8449 8477
subst 8454 8456 8438 8468 8478
* 5 5399
* 486 5399
+ 8480 8481
* 17 7672
* 773 7672
+ 8483 8484
= 8485 1
+ 8448 8481
+ 8451 8484
= 8488 8469
= 8484 1
+ 489 905
+ 1036 1007
= 8492 1
+ 1412 905
+ 1622 1007
= 8495 8460
refl 8494
law 8497
subst 8496 905 1397 1659 8498
+ 1 1007
= 8492 8500
refl 8491
law 8502
subst 8501 489 1412 1631 8503
subst 8493 8494 8449 8499 8504
* 773 8
+ 1036 983
= 8506 8507
spec 6174 1 6175
spec 8508 122 8509
subst 8490 8491 8449 8505 8510
refl 8487
law 8512
subst 8489 8481 8449 8511 8513
+ 1 8484
= 8485 8515
= 8483 1
+ 59 2007
+ 69 792
= 8519 7259
= 70 2034
spec 66 5 940
spec 8521 1 8522
refl 8518
law 8524
subst 8520 59 64 8523 8525
* 122 8
+ 158 381
= 8527 8528
all 8529
spec 74 5 940
spec 8530 1 8531
spec 72 122 8532
subst 8517 8518 8448 8526 8533
refl 8482
law 8535
subst 8516 8480 8448 8534 8536
subst 8486 8487 8450 8514 8537
* 8445 1
+ 70 983
= 8539 8540
* 145 1
+ 381 59
= 8542 8543
all 8544
spec 80 5 940
spec 8545 486 8546
spec 8541 5399 8547
subst 8447 8482 8450 8538 8548
subst 8447 8450 8438 8479 8549
* 8443 123
* 8445 5747
= 8552 8539
refl 8551
law 8554
subst 8553 123 5399 7764 8555
* 1 5747
= 8440 8557
spec 5471 5 5472
refl 8439
law 8560
subst 8558 5886 8443 8559 8561
subst 8442 8551 8444 8556 8562
subst 8442 8444 8438 8550 8563
subst 8441 8439 8438 8564 8561
+ 1412 2007
+ 64 8566
+ 1397 8567
+ 1622 792
+ 878 8569
+ 1573 8570
= 8571 1
+ 1397 8566
+ 64 8573
+ 1573 8569
+ 878 8575
= 8576 7606
= 8575 1
+ 1397 2007
+ 1412 8579
+ 1573 792
+ 1622 8581
= 8582 8460
+ 1573 1
+ 1 1573
= 8584 8585
spec 15 1397 940
spec 8586 2007 8587
refl 8580
law 8589
subst 8583 8579 8436 8588 8590
+ 1573 8460
+ 1622 8584
= 8592 8593
+ 2347 8
+ 2347 1
+ 5 8596
= 8595 8597
all 8598
spec 34 1397 940
spec 8599 1412 8600
spec 8594 2007 8601
subst 8578 8580 8437 8591 8602
refl 8574
law 8604
subst 8577 8573 8437 8603 8605
+ 1573 7606
+ 878 8584
= 8607 8608
spec 8599 64 8600
spec 8609 8566 8610
subst 8572 8574 8438 8606 8611
* 5886 1
+ 2007 8613
+ 1397 8614
+ 1573 8426
= 8616 8584
= 8426 1
+ 64 1412
+ 2007 8619
+ 878 1622
+ 792 8621
= 8622 1
+ 2007 1412
+ 64 8624
+ 792 1622
+ 878 8626
= 8627 7606
spec 7260 1412 7261
refl 8625
law 8630
subst 8628 8624 8566 8629 8631
spec 7787 1412 7794
subst 8623 8625 8567 8632 8633
= 8426 7258
= 8425 1
* 8443 1
* 8445 5
= 8638 1
+ 59 489
+ 69 1036
= 8641 1
+ 64 489
+ 878 1036
= 8644 7606
refl 8643
law 8646
subst 8645 489 1412 1631 8647
= 8641 6143
refl 8640
law 8650
subst 8649 59 64 8523 8651
subst 8642 8643 8619 8648 8652
spec 8541 1 8547
subst 8639 8640 8619 8653 8654
= 8425 64
refl 8613
law 8657
subst 8656 5886 8443 8559 8658
subst 8636 8637 8619 8655 8659
refl 8614
law 8661
subst 8635 8613 8619 8660 8662
subst 8618 8620 8567 8634 8663
refl 8615
law 8665
subst 8617 8614 8567 8664 8666
+ 1 8426
= 8427 8668
+ 905 8614
refl 8670
law 8671
subst 8669 905 1397 1659 8672
subst 8435 8615 8568 8667 8673
subst 8435 8568 8438 8612 8674
subst 8435 8438 8439 8565 8675
subst 8429 123 17 8434 8676
subst 8418 5886 137 8424 8677
mp 8414 8415 8678
intro 8679
mp 8411 940 8680
intro 8681
gen 8682
mp 126 940 8683
intro 8684
dne 8685
mp 8407 940 8686
intro 8687
gen 8688
mp 141 940 8689
intro 8690
dne 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 168 8403 8698
intro 8699
+ 486 122
+ 8701 1
= 8702 143
imp 8703 89
all 8704
imp 8705 89
+ 773 137
+ 8707 1
= 8708 8701
imp 8709 89
all 8710
imp 8711 89
+ 8701 8
= 8713 143
spec 8710 8 940
+ 8707 18
= 8716 5399
+ 8419 1
= 8716 8718
= 8716 1
+ 122 486
+ 5 8721
+ 1 8722
+ 5886 123
+ 8419 5747
= 1 8725
= 8725 1
+ 8443 5399
+ 8445 7672
= 8729 1
+ 1 8721
+ 5 8731
spec 32 8721 8345
+ 486 5399
+ 5 8734
+ 773 7672
+ 17 8736
= 8737 25
= 8736 1
+ 1 8701
+ 5 8707
= 8741 8
spec 5471 122 5472
refl 8740
law 8744
subst 8742 8701 8721 8743 8745
+ 911 8
+ 5 5600
= 8747 8748
all 8749
spec 34 486 940
spec 8750 1 8751
spec 5355 122 8752
subst 8739 8740 8731 8746 8753
refl 8735
law 8755
subst 8738 8734 8731 8754 8756
+ 8445 1
+ 17 3824
= 8758 8759
spec 8356 486 8357
spec 8760 5399 8761
subst 8730 8735 8732 8757 8762
subst 8730 8732 8723 8733 8763
+ 8443 123
+ 8445 5747
= 8766 8758
refl 8765
law 8768
subst 8767 123 5399 7764 8769
+ 1 5747
= 8725 8771
refl 8724
law 8773
subst 8772 5886 8443 8559 8774
subst 8727 8765 8728 8770 8775
subst 8727 8728 8723 8764 8776
subst 8726 8724 8723 8777 8774
+ 8721 13
+ 137 773
+ 8780 5818
= 8781 1
+ 1 8443
+ 122 8783
+ 5 8445
+ 137 8785
= 8786 1
+ 122 8443
+ 1 8788
+ 137 8445
+ 5 8790
= 8791 8
+ 137 25
= 8793 8353
spec 7826 5 7827
spec 8794 486 8795
refl 8789
law 8797
subst 8792 8788 8722 8796 8798
spec 7822 8443 7828
subst 8787 8789 8723 8799 8800
+ 486 13
+ 122 8802
+ 773 5818
+ 137 8804
= 8805 138
= 8804 1
+ 1 5886
+ 5 8419
= 8809 8
refl 8808
law 8811
subst 8810 5886 8443 8559 8812
spec 5355 5 8752
subst 8807 8808 8783 8813 8814
refl 8803
law 8816
subst 8806 8802 8783 8815 8817
+ 8780 1
+ 137 3824
= 8819 8820
= 5887 7823
all 8822
spec 23 122 940
spec 8823 486 8824
spec 8821 13 8825
subst 8782 8803 8784 8818 8826
subst 8782 8784 8723 8801 8827
+ 8721 8
+ 8780 18
= 8830 8819
refl 8829
law 8832
subst 8831 8 13 5840 8833
+ 1 18
= 8716 8835
refl 8713
law 8837
subst 8836 8701 8721 8743 8838
subst 8720 8829 8779 8834 8839
subst 8720 8779 8723 8828 8840
subst 8720 8723 8724 8778 8841
subst 8719 123 17 8434 8842
subst 8717 5886 137 8424 8843
mp 8714 8715 8844
intro 8845
mp 8712 940 8846
intro 8847
gen 8848
mp 126 940 8849
intro 8850
dne 8851
mp 8706 940 8852
intro 8853
gen 8854
mp 141 940 8855
intro 8856
dne 8857
intro 8858
intro 8859
gen 8860
gen 8861
gen 8862
gen 8863
mp 155 8700 8864
intro 8865
= 7820 17
spec 3821 8 940
+ 486 18
= 8869 1
= 8869 13
= 1 8327
refl 5747
law 8873
subst 8872 5747 122 940 8874
refl 122
law 8876
subst 3212 122 5747 8875 8877
+ 1 7672
+ 8327 5
= 1 8880
= 8880 1
+ 17 486
+ 8883 5
= 8884 1
+ 5 3955
spec 32 137 8345
+ 17 5886
= 8888 25
spec 5109 1 5110
refl 7821
law 8891
subst 8889 138 3955 8890 8892
+ 8883 1
+ 17 3819
= 8894 8895
spec 8356 137 8357
spec 8896 1 8897
subst 8885 7821 8886 8893 8898
subst 8885 8886 8879 8887 8899
= 8880 13
spec 5109 5 5110
refl 5875
law 8903
subst 8901 5747 7672 8902 8904
subst 8882 8377 8879 8900 8905
subst 8881 5875 8879 8906 8904
+ 137 13
+ 486 5818
= 8909 1
+ 5 8327
= 8911 8
refl 8771
law 8913
subst 8912 5747 7672 8902 8914
spec 5356 1 5357
spec 7825 5 8916
subst 8910 8771 8879 8915 8917
= 8869 3819
refl 7820
law 8920
subst 8919 8 13 5840 8921
subst 8870 8908 8879 8918 8922
subst 8870 8879 5875 8907 8923
subst 8871 5747 122 8878 8924
subst 8870 123 17 8434 8925
mp 8867 8868 8926
intro 8927
mp 3823 940 8928
intro 8929
gen 8930
mp 126 940 8931
intro 8932
dne 8933
mp 6293 940 8934
intro 8935
gen 8936
mp 126 940 8937
intro 8938
dne 8939
intro 8940
intro 8941
gen 8942
gen 8943
gen 8944
mp 136 8866 8945
intro 8946
= 4909 1
spec 116 0 940
= 6347 1
subst 8950 5 1 940 4911
mp 8948 8949 8951
intro 8952
intro 8953
gen 8954
gen 8955
mp 121 8947 8956
intro 8957
spec 110 1 940
mp 3 8959 3513
intro 8960
gen 8961
mp 113 8958 8962
intro 8963
= 6395 1
spec 105 0 940
mp 8965 8966 6399
intro 8967
gen 8968
mp 108 8964 8969
intro 8970
* 1 0
= 8972 0
spec 100 0 940
mul0 1
law 8975
mp 8973 8974 8976
intro 8977
gen 8978
mp 103 8971 8979
intro 8980
spec 95 1 940
spec 56 1 940
mp 56 8982 8983
intro 8984
gen 8985
mp 98 8981 8986
intro 8987
spec 90 51 940
mp 53 8989 7735
intro 8990
gen 8991
mp 93 8988 8992
intro 8993
* 69 203
* 17 231
= 8995 8996
imp 84 8997
all 8998
* 59 0
* 5 8972
= 9000 9001
ind 84
* 69 0
= 9004 1
= 3291 70
= 1 4461
refl 8972
law 9008
subst 9007 8972 0 8976 9009
refl 4461
law 9011
subst 9006 0 8972 9010 9012
= 1 3291
mul0 5
law 9015
subst 9014 4461 0 9016 9012
subst 2919 4461 9001 9013 9017
mul0 59
law 9019
subst 9005 0 9001 9018 9020
mp 9002 9003 9021
* 589 6
= 9023 1
+ 82 69
* 589 5
+ 9026 589
= 9027 1
+ 83 69
* 122 69
+ 9030 589
= 9031 1
+ 59 5
* 17 9033
+ 69 17
* 122 9035
= 9036 381
= 1 7646
mulS 5 1
law 9039
refl 231
law 9041
subst 9038 231 9033 9040 9042
refl 9034
law 9044
subst 9037 9033 231 9043 9045
= 1 9036
* 122 364
+ 9030 381
= 9048 9049
* 137 8
+ 520 522
= 9051 9052
all 9053
spec 74 17 940
spec 9054 59 9055
spec 9050 5 9056
subst 9047 9034 9029 9057 9045
subst 9032 9034 8996 9046 9058
+ 1 589
= 9027 9060
refl 9025
law 9062
subst 9061 82 83 940 9063
subst 9028 9029 8996 9059 9064
mulS 69 1
law 9066
subst 9024 9025 8996 9065 9067
intro 9068
gen 9069
mp 8999 9022 9070
gen 9071
gen 9072
mp 87 8994 9073
intro 9074
* 5850 5
= 9076 1
* 1 18
* 5 5850
= 9079 1
+ 2034 64
+ 2007 878
= 9082 1
+ 70 64
+ 158 878
= 9085 3251
spec 66 1 940
spec 65 5 9087
refl 9084
law 9089
subst 9086 64 59 9088 9090
= 9082 7733
spec 65 17 9087
refl 9081
law 9094
subst 9092 2034 70 9093 9095
subst 9083 9084 77 9091 9096
* 5 123
+ 2007 59
= 9098 9099
spec 73 17 7742
spec 9100 5 9101
subst 9080 9081 77 9097 9102
* 5850 1
* 1 5850
= 9104 9105
spec 66 18 940
spec 9106 1 9107
subst 9077 9078 77 9103 9108
gen 9109
gen 9110
gen 9111
mp 81 9075 9112
intro 9113
* 17 7883
+ 69 230
= 9115 9116
imp 72 9117
all 9118
* 5 6395
+ 59 4461
= 9120 9121
ind 72
* 17 4909
= 9124 1
= 69 1
+ 59 0
+ 69 0
= 9128 364
refl 9127
law 9130
subst 9129 0 4461 9017 9131
= 1 9128
add0 59
law 9134
subst 9133 9127 59 9135 9131
subst 9126 9127 9121 9132 9136
= 9124 70
refl 9120
law 9139
subst 9138 6395 1 6399 9140
subst 9125 59 9121 9137 9141
mp 9122 9123 9142
* 122 7898
= 9144 1
* 17 9
* 122 7896
= 9147 1
+ 68 17
* 122 18
+ 9150 122
= 9151 1
+ 71 17
+ 589 158
+ 9154 122
= 9155 1
+ 70 17
+ 69 9157
+ 158 122
+ 589 9159
= 9160 590
mulS 17 1
law 9162
subst 7562 230 9157 9163 7564
refl 9158
law 9165
subst 9161 9157 230 9164 9166
+ 9154 1
+ 589 3251
= 9168 9169
+ 3569 1
+ 642 8
= 9171 9172
all 9173
spec 23 69 940
spec 9174 70 9175
spec 9170 17 9176
subst 9156 9158 9116 9167 9177
= 9151 5399
refl 9149
law 9180
subst 9179 68 71 940 9181
subst 9152 9153 9116 9178 9182
mulS 17 8
law 9184
subst 9148 9149 9116 9183 9185
= 9144 381
refl 9115
law 9188
subst 9187 7883 9 7901 9189
subst 9145 9146 9116 9186 9190
intro 9191
gen 9192
mp 9119 9143 9193
gen 9194
gen 9195
mp 75 9114 9196
intro 9197
* 203 5
= 231 9199
imp 65 9200
all 9201
= 8972 48
ind 65
= 4461 1
subst 6909 48 0 6908 6911
subst 9205 0 48 9206 8976
mp 9203 9204 9207
= 7646 1
= 9035 1
+ 64 5
* 6 17
= 1 9212
spec 62 1 940
spec 61 5 9214
refl 9199
law 9216
subst 9213 9199 9211 9215 9217
= 9035 42
refl 9033
law 9220
subst 9219 59 64 940 9221
subst 9210 9211 9199 9218 9222
subst 9209 9033 9199 9223 9040
intro 9224
gen 9225
mp 9202 9208 9226
gen 9227
mp 67 9198 9228
intro 9229
* 6 203
+ 231 203
= 9231 9232
imp 61 9233
all 9234
+ 8972 0
= 6644 9236
ind 61
= 6648 1
+ 4461 0
= 1 9240
add0 8972
law 9242
refl 9236
law 9244
subst 9241 9236 8972 9243 9245
subst 2919 8972 9236 9246 9010
subst 9239 0 9236 9247 6652
mp 9237 9238 9248
* 178 6
= 9250 1
+ 3854 178
= 9252 1
+ 60 6
+ 69 5
+ 9255 178
= 9256 1
+ 60 5
s 9258
+ 9255 17
s 9260
= 9261 1
+ 9033 1
s 9263
+ 9035 5
s 9265
= 9266 1
+ 9033 203
+ 9035 6
= 9269 8145
refl 9268
law 9271
subst 9270 9033 231 9043 9272
= 1 9269
addS 9033 1
law 9275
subst 9274 9268 9264 9276 9272
subst 9267 9268 9232 9273 9277
= 9261 203
+ 9255 1
+ 364 5
= 9280 9281
+ 3504 1
+ 590 5
= 9283 9284
all 9285
spec 29 59 940
spec 9286 1 9287
spec 9282 5 9288
refl 9259
law 9290
subst 9279 9258 9263 9289 9291
subst 9262 9264 9232 9278 9292
addS 60 5
law 9294
subst 9257 9259 9232 9293 9295
= 9252 8149
subst 9297 58 60 940 6779
subst 9253 9254 9232 9296 9298
mulS 6 1
law 9300
subst 9251 6777 9232 9299 9301
intro 9302
gen 9303
mp 9235 9249 9304
gen 9305
mp 63 9230 9306
intro 9307
* 51 203
= 9309 203
imp 56 9310
all 9311
* 51 0
= 9313 0
ind 56
mul0 51
law 9316
mp 9314 9315 9317
* 51 6
= 9319 1
+ 55 51
+ 7403 51
= 9322 1
+ 55 0
s 9324
+ 7403 0
s 9326
= 9327 1
s 55
s 7403
= 9330 203
refl 9329
law 9332
subst 9331 55 1 940 9333
= 9327 203
add0 55
law 9336
refl 9325
law 9338
subst 9335 9324 55 9337 9339
subst 9328 9329 203 9334 9340
addS 55 0
law 9342
subst 9323 9325 203 9341 9343
mulS 51 1
law 9345
subst 9320 9321 203 9344 9346
intro 9347
gen 9348
mp 9312 9318 9349
mp 57 9308 9350
intro 9351
= 7006 1
+ 8972 1
+ 4461 5
= 9355 1
= 9355 13
refl 9354
law 9358
subst 9357 8972 0 8976 9359
subst 9356 2 1 3513 9360
mulS 1 0
law 9362
subst 9353 9354 1 9361 9363
gen 9364
mp 54 9352 9365
intro 9366
* 0 203
= 9368 0
imp 49 9369
all 9370
* 0 0
= 9372 0
ind 49
mul0 0
law 9375
mp 9373 9374 9376
* 0 6
= 9378 1
+ 48 0
+ 3515 0
= 9381 1
add0 48
law 9383
subst 9382 48 0 940 9384
mulS 0 1
law 9386
subst 9379 9380 0 9385 9387
intro 9388
gen 9389
mp 9371 9377 9390
mp 50 9367 9391
intro 9392
= 123 25
imp 9394 7571
= 138 8
imp 9396 3588
all 9397
spec 40 17 940
spec 9398 5 9399
spec 9395 1 9400
= 145 1
= 5364 1
spec 14 5 6389
subst 9403 13 8 9404 940
subst 9402 42 8 9405 5402
mp 36 9401 9406
intro 9407
gen 9408
gen 9409
gen 9410
mp 47 9393 9411
intro 9412
+ 17 203
= 9414 7883
imp 9415 37
imp 38 9416
all 9417
= 4909 6395
imp 9419 114
ind 38
subst 8950 6395 1 6399 940
subst 658 4909 1 9422 8163
intro 9423
mp 9420 9421 9424
= 8226 9
inj 25 8
law 9427
+ 122 6
= 9429 1
subst 9430 7883 9 7901 940
= 1 9429
addS 17 1
law 9433
refl 9414
law 9435
subst 9432 9414 8226 9434 9436
subst 8229 9414 9 9431 9437
mp 9426 9428 9438
mp 36 940 9439
intro 9440
intro 9441
gen 9442
mp 9418 9425 9443
gen 9444
gen 9445
mp 41 9413 9446
intro 9447
+ 122 18
= 9449 1
+ 5850 5
= 9451 1
+ 5818 1
+ 5941 1
+ 17 123
= 9454 9455
spec 8356 17 8357
spec 9456 1 9457
= 9451 13
spec 5400 5 5401
refl 19
law 9461
subst 9459 18 5818 9460 9462
subst 9452 9453 31 9458 9463
= 1 9451
+ 5850 1
+ 122 25
= 9466 9467
= 5875 7820
all 9469
spec 23 17 940
spec 9470 5 9471
spec 9468 1 9472
subst 9465 19 20 9473 9462
subst 9450 19 31 9464 9474
gen 9475
gen 9476
gen 9477
mp 35 9448 9478
intro 9479
+ 17 13
+ 145 17
= 1 9482
spec 9470 1 9471
spec 8355 5 9484
refl 26
law 9486
subst 9483 26 9481 9485 9487
= 9449 123
refl 20
law 9490
subst 9489 8 13 5840 9491
subst 9450 9481 26 9488 9492
subst 9452 20 26 9493 9473
gen 9494
gen 9495
gen 9496
mp 30 9480 9497
intro 9498
+ 18 203
+ 17 7883
= 9500 9501
imp 21 9502
all 9503
+ 8 0
+ 5 6395
= 9505 9506
ind 21
+ 18 0
= 9509 1
= 18 25
= 1 4909
refl 6395
law 9513
subst 9512 6395 1 6399 9514
refl 8
law 9516
subst 9511 1 6395 9515 9517
add0 8
law 9519
subst 9510 8 9506 9518 9520
mp 9507 9508 9521
+ 5850 6
= 9523 1
s 19
s 9451
= 9526 1
s 20
s 9449
= 9529 1
+ 17 9
+ 122 7896
= 9532 123
refl 9531
law 9534
subst 9533 9 7883 7904 9535
= 1 9532
addS 17 8
law 9538
subst 9537 9531 9528 9539 9535
subst 9530 9531 9501 9536 9540
= 9526 203
refl 9525
law 9543
subst 9542 19 20 940 9544
subst 9527 9528 9501 9541 9545
addS 18 1
law 9547
subst 9524 9525 9501 9546 9548
intro 9549
gen 9550
mp 9504 9522 9551
gen 9552
gen 9553
mp 24 9499 9554
intro 9555
+ 203 5
= 7883 9557
imp 14 9558
all 9559
= 6395 2
ind 14
= 1 5876
refl 2
law 9564
subst 9563 2 1 3513 9565
subst 8948 1 2 9566 6399
mp 9561 9562 9567
s 13
+ 6 17
= 1 9570
spec 11 1 940
spec 10 5 9572
refl 9557
law 9574
subst 9571 9557 9569 9573 9575
= 7896 203
refl 9
law 9578
subst 9577 8 13 940 9579
subst 7897 9569 9557 9576 9580
subst 8157 9 9557 9581 7901
intro 9582
gen 9583
mp 9560 9568 9584
gen 9585
mp 16 9556 9586
intro 9587
+ 6 203
s 7883
= 9589 9590
imp 10 9591
all 9592
+ 203 0
= 9594 6396
ind 10
+ 6 0
= 9597 1
subst 8098 1 6395 9515 8120
add0 203
law 9600
subst 9598 203 6396 9599 9601
mp 9595 9596 9602
+ 178 6
= 9604 1
s 7
s 8158
= 9607 1
s 9
s 7896
= 9610 203
refl 9609
law 9612
subst 9611 9 7883 7904 9613
= 9607 203
refl 9606
law 9616
subst 9615 7 9 940 9617
subst 9608 9609 9590 9614 9618
addS 6 1
law 9620
subst 9605 9606 9590 9619 9621
intro 9622
gen 9623
mp 9593 9603 9624
gen 9625
mp 12 9588 9626
intro 9627
+ 0 203
= 9629 203
imp 3 9630
all 9631
+ 0 0
= 9633 0
ind 3
add0 0
law 9636
mp 9634 9635 9637
+ 0 6
= 9639 1
s 2
s 5876
= 9642 203
refl 9641
law 9644
subst 9643 2 1 940 9645
addS 0 1
law 9647
subst 9640 9641 203 9646 9648
intro 9649
gen 9650
mp 9632 9638 9651
mp 4 9628 9652"
open CloudCrossKernel.ReplayBlock
theorem goalOk : allowed CloudCrossKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CloudCrossKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CloudCrossKernel.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CloudCrossKernel.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CloudCrossKernel.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CloudCrossKernel.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CloudCrossKernel.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CloudCrossKernel.Theory.pa part5.rest 11
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take CloudCrossKernel.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done CloudCrossKernel.Theory.pa target part7.rest := by decide +kernel
theorem verified : CloudCrossKernel.accept CloudCrossKernel.Theory.pa target certificate := 
  finish CloudCrossKernel.Theory.pa target certificate goalOk
    (link CloudCrossKernel.Theory.pa target (start certificate) 24 result0
    (link CloudCrossKernel.Theory.pa target part0.rest 10 result1
    (link CloudCrossKernel.Theory.pa target part1.rest 14 result2
    (link CloudCrossKernel.Theory.pa target part2.rest 9 result3
    (link CloudCrossKernel.Theory.pa target part3.rest 6 result4
    (link CloudCrossKernel.Theory.pa target part4.rest 10 result5
    (link CloudCrossKernel.Theory.pa target part5.rest 11 result6
    (link CloudCrossKernel.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (n10 = (Nat.succ 0))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n9) → False)) → False) → (((((n0 * n3) = (n2 * n1)) → (((n6 = n8) → ((n7 = n9) → False)) → False)) → (((((n6 = n8) → ((n7 = n9) → False)) → False) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))))))) :=
  CloudCrossKernel.export_negative verified CloudCrossKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → ((∃ n11 : Nat, ((n10 * n11) = n7)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n8)) → ((∃ n11 : Nat, ((n10 * n11) = n9)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n9)) → ((((n0 * n3) = (n2 * n1)) → ((n6 = n8) ∧ (n7 = n9))) ∧ (((n6 = n8) ∧ (n7 = n9)) → ((n0 * n3) = (n2 * n1)))))))))))))))))))))))) :=
  CloudCrossKernel.export_correct verified CloudCrossKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CloudCrossReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CloudCrossReplay
open CloudCrossKernel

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

end CloudCrossReplay
