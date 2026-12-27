-- Self-contained CloudProductKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CloudProductKernel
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

end CloudProductKernel



namespace CloudProductKernel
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

end CloudProductKernel



namespace CloudProductKernel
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

end CloudProductKernel



namespace CloudProductKernel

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

end CloudProductKernel



namespace CloudProductKernel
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

end CloudProductKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CloudProductKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CloudProductKernel.Term.var
  | "z" => some ``CloudProductKernel.Term.zero
  | "s" => some ``CloudProductKernel.Term.succ
  | "+" => some ``CloudProductKernel.Term.add
  | "*" => some ``CloudProductKernel.Term.mul
  | "bot" => some ``CloudProductKernel.Form.bot
  | "=" => some ``CloudProductKernel.Form.eq
  | "in" => some ``CloudProductKernel.Form.mem
  | "imp" => some ``CloudProductKernel.Form.imp
  | "all" => some ``CloudProductKernel.Form.allN
  | "allS" => some ``CloudProductKernel.Form.allS
  | "refl" => some ``CloudProductKernel.Law.refl
  | "inj" => some ``CloudProductKernel.Law.injective
  | "nz" => some ``CloudProductKernel.Law.nonzero
  | "add0" => some ``CloudProductKernel.Law.addZero
  | "addS" => some ``CloudProductKernel.Law.addSucc
  | "mul0" => some ``CloudProductKernel.Law.mulZero
  | "mulS" => some ``CloudProductKernel.Law.mulSucc
  | "?" => some ``CloudProductKernel.Proof.hole
  | "hyp" => some ``CloudProductKernel.Proof.hyp
  | "law" => some ``CloudProductKernel.Proof.law
  | "intro" => some ``CloudProductKernel.Proof.intro
  | "mp" => some ``CloudProductKernel.Proof.app
  | "dne" => some ``CloudProductKernel.Proof.dne
  | "gen" => some ``CloudProductKernel.Proof.genN
  | "genS" => some ``CloudProductKernel.Proof.genS
  | "spec" => some ``CloudProductKernel.Proof.specN
  | "specS" => some ``CloudProductKernel.Proof.specS
  | "subst" => some ``CloudProductKernel.Proof.subst
  | "ind" => some ``CloudProductKernel.Proof.ind
  | "comp" => some ``CloudProductKernel.Proof.comp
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

end CloudProductKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace CloudProductKernel.ReplayBlock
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

end CloudProductKernel.ReplayBlock


namespace CloudProductReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CloudProductKernel.Form :=
  peanis_table% "v n1
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169"
noncomputable def certificate : CloudProductKernel.Proof :=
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
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 372 766
all 825
imp 768 826
imp 398 827
all 828
all 829
all 830
imp 768 799
all 832
all 833
= 25 69
imp 835 89
all 836
imp 837 89
imp 264 838
all 839
all 840
imp 202 118
imp 429 842
all 843
all 844
= 48 5
imp 846 89
all 847
imp 848 89
imp 849 201
all 850
imp 249 114
imp 429 852
all 853
all 854
imp 776 765
all 856
imp 507 797
all 858
imp 826 859
imp 429 860
imp 494 861
all 862
all 863
all 864
all 865
= 70 137
imp 867 89
all 868
imp 869 89
= 70 122
imp 871 89
all 872
imp 873 89
imp 372 368
imp 507 875
all 876
imp 877 89
imp 874 878
imp 879 89
imp 880 89
imp 870 881
imp 882 89
* 5 17
* 884 1
* 5 137
= 885 886
imp 887 89
all 888
imp 889 89
* 5 122
= 885 891
imp 892 89
all 893
imp 894 89
all 755
imp 896 89
imp 895 897
imp 898 89
imp 899 89
imp 890 900
imp 901 89
imp 883 902
all 903
all 904
all 905
all 906
= 59 594
imp 908 89
all 909
imp 910 89
imp 911 766
all 912
imp 768 913
imp 826 914
all 915
all 916
all 917
imp 372 797
all 919
imp 507 766
all 921
* 433 137
= 59 923
imp 924 89
all 925
imp 926 89
imp 803 765
imp 927 928
all 929
imp 826 930
imp 922 931
imp 920 932
imp 859 933
all 934
all 935
all 936
all 937
= 69 137
imp 871 768
imp 939 940
imp 315 941
imp 738 942
all 943
all 944
all 945
all 946
all 947
* 725 433
* 949 1
v n10
v n9
* 951 952
= 950 953
imp 954 89
all 955
imp 956 89
v n8
v n7
* 958 959
= 950 960
imp 961 89
all 962
imp 963 89
v n11
* 965 951
= 59 966
imp 967 89
all 968
imp 969 89
* 952 958
= 59 971
imp 972 89
all 973
imp 974 89
* 959 725
= 59 976
imp 977 89
all 978
imp 979 89
imp 975 980
imp 970 981
all 982
imp 983 89
imp 964 984
imp 985 89
imp 986 89
imp 957 987
imp 988 89
hyp
imp 729 813
all 991
imp 507 813
all 993
imp 729 766
all 995
= 59 949
imp 997 89
all 998
imp 999 89
= 59 156
imp 1001 89
all 1002
imp 1003 89
imp 1004 765
imp 1000 1005
all 1006
imp 922 1007
imp 996 1008
imp 994 1009
imp 992 1010
= 59 959
imp 1012 89
all 1013
imp 1014 89
imp 1015 797
all 1016
imp 729 797
all 1018
imp 1015 766
all 1020
imp 980 928
all 1022
imp 996 1023
imp 1021 1024
imp 1019 1025
imp 1017 1026
all 1027
= 59 958
imp 1029 89
all 1030
imp 1031 89
imp 1032 797
all 1033
imp 1032 766
all 1035
* 958 137
= 59 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 928
all 1042
imp 826 1043
imp 1036 1044
imp 920 1045
imp 1034 1046
all 1047
all 1048
spec 937 122 990
spec 1049 17 1050
spec 1028 5 1051
spec 1011 1 1052
= 59 965
imp 1054 89
all 1055
imp 1056 89
= 59 952
imp 1058 89
all 1059
imp 1060 89
imp 1061 765
imp 1057 1062
all 1063
= 70 958
imp 1065 89
all 1066
imp 1067 89
= 469 951
imp 1069 89
all 1070
imp 1071 89
= 436 965
imp 1073 89
all 1074
imp 1075 89
v n12
= 59 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 766
all 1082
imp 1083 992
imp 406 1084
imp 1076 1085
* 725 1
= 1087 1077
imp 1088 89
all 1089
imp 1090 89
v n13
= 59 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 766
all 1097
imp 1098 1017
imp 429 1099
imp 1091 1100
all 1101
* 959 1
= 1103 122
imp 1104 89
all 1105
imp 1106 89
imp 826 1034
imp 429 1108
imp 1107 1109
all 1110
all 1111
spec 865 122 990
spec 1112 952 1113
spec 1102 5 1114
spec 1086 959 1115
* 122 433
= 1117 952
spec 1070 433 990
* 137 725
= 1120 1
* 433 122
* 725 137
= 1 1123
* 1 725
= 1087 1125
spec 66 433 990
spec 1126 122 1127
refl 1122
law 1129
subst 1124 1122 1117 1128 1130
subst 1121 1122 952 990 1131
mp 1118 1119 1132
intro 1133
mp 1072 1116 1134
= 886 959
spec 1066 137 990
= 739 1
* 433 17
= 1 1139
* 1 433
= 436 1141
spec 66 137 990
spec 1142 5 1143
refl 467
law 1145
subst 1140 467 886 1144 1146
subst 1138 467 959 990 1147
mp 1136 1137 1148
intro 1149
mp 1068 1135 1150
mp 1064 1151 990
mp 859 1053 1152
= 467 959
= 156 958
= 260 433
imp 1156 89
all 1157
imp 1158 89
= 436 952
imp 1160 89
all 1161
imp 1162 89
= 436 958
imp 1164 89
all 1165
imp 1166 89
= 59 951
imp 1168 89
all 1169
imp 1170 89
imp 1061 729
imp 1171 1172
all 1173
imp 1174 89
imp 1167 1175
imp 1176 89
imp 1177 89
imp 1163 1178
imp 1179 89
= 1087 951
imp 1181 89
all 1182
imp 1183 89
= 1087 952
imp 1185 89
all 1186
imp 1187 89
imp 1171 1015
imp 1057 1189
all 1190
imp 1191 89
imp 1188 1192
imp 1193 89
imp 1194 89
imp 1184 1195
imp 1196 89
= 260 725
imp 1198 89
all 1199
imp 1200 89
= 1122 952
imp 1164 922
imp 1202 1203
imp 1201 1204
imp 1197 1205
= 1103 965
imp 1207 89
all 1208
imp 1209 89
= 1103 951
imp 1211 89
all 1212
imp 1213 89
imp 1057 1032
imp 1081 1215
all 1216
imp 1217 89
imp 1214 1218
imp 1219 89
imp 1220 89
imp 1210 1221
imp 1222 89
= 260 959
imp 1224 89
all 1225
imp 1226 89
* 725 5
= 1228 951
imp 1185 768
imp 1229 1230
imp 1227 1231
imp 1223 1232
all 1233
= 316 1077
imp 1235 89
all 1236
imp 1237 89
= 316 965
imp 1239 89
all 1240
imp 1241 89
imp 1081 372
imp 1096 1243
all 1244
imp 1245 89
imp 1242 1246
imp 1247 89
imp 1248 89
imp 1238 1249
imp 1250 89
= 69 965
= 70 951
imp 1253 768
imp 1252 1254
imp 315 1255
imp 1251 1256
all 1257
all 1258
= 316 1092
imp 1260 89
all 1261
imp 1262 89
v n14
= 59 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 730
all 1269
imp 1270 89
imp 724 1271
imp 1272 89
imp 1273 89
imp 1263 1274
imp 1275 89
= 69 1077
imp 1277 940
imp 315 1278
imp 1276 1279
all 1280
all 1281
all 1282
spec 947 958 990
spec 1283 959 1284
spec 1259 137 1285
spec 1234 17 1286
spec 1206 5 1287
mp 1180 1288 990
mp 1159 1289 990
mp 1155 1290 990
mp 1154 1291 990
mp 920 1153 1292
= 436 725
= 1087 959
imp 1295 89
all 1296
imp 1297 89
imp 1032 1015
imp 1057 1299
all 1300
imp 1301 89
imp 1298 1302
imp 1303 89
imp 1304 89
imp 1184 1305
imp 1306 89
= 1103 958
imp 1308 89
all 1309
imp 1310 89
imp 1061 1032
imp 1081 1312
all 1313
imp 1314 89
imp 1311 1315
imp 1316 89
imp 1317 89
imp 1210 1318
imp 1319 89
= 1123 951
imp 1295 996
imp 1321 1322
imp 1227 1323
imp 1320 1324
* 958 1
= 1326 1077
imp 1327 89
all 1328
imp 1329 89
= 1326 952
imp 1331 89
all 1332
imp 1333 89
imp 1171 1061
imp 1096 1335
all 1336
imp 1337 89
imp 1334 1338
imp 1339 89
imp 1340 89
imp 1330 1341
imp 1342 89
= 260 958
imp 1344 89
all 1345
imp 1346 89
* 959 5
= 1348 965
imp 1308 768
imp 1349 1350
imp 1347 1351
imp 1343 1352
all 1353
= 316 951
imp 1355 89
all 1356
imp 1357 89
imp 1057 372
imp 1268 1359
all 1360
imp 1361 89
imp 1358 1362
imp 1363 89
imp 1364 89
imp 1263 1365
imp 1366 89
= 70 952
imp 1368 768
imp 1277 1369
imp 315 1370
imp 1367 1371
all 1372
all 1373
= 316 1264
imp 1375 89
all 1376
imp 1377 89
v n15
= 59 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 730
all 1384
imp 1385 89
imp 724 1386
imp 1387 89
imp 1388 89
imp 1378 1389
imp 1390 89
= 69 1092
imp 1392 940
imp 315 1393
imp 1391 1394
all 1395
all 1396
all 1397
spec 947 952 990
spec 1398 725 1399
spec 1374 433 1400
spec 1354 122 1401
spec 1325 1 1402
mp 1307 1403 990
mp 1201 1404 990
mp 1202 1405 990
mp 1294 1406 990
mp 922 1293 1407
imp 1032 765
imp 1171 1409
all 1410
= 316 952
imp 1412 89
all 1413
imp 1414 89
imp 1057 766
all 1416
imp 1417 859
imp 429 1418
imp 1072 1419
imp 1083 1019
imp 429 1421
imp 1076 1422
all 1423
= 1087 122
imp 1425 89
all 1426
imp 1427 89
imp 826 1017
imp 429 1429
imp 1428 1430
all 1431
all 1432
spec 865 17 990
spec 1433 958 1434
spec 1424 1 1435
spec 1420 725 1436
= 744 958
spec 1413 137 990
= 1117 1
= 1 1122
spec 1142 17 1143
refl 156
law 1443
subst 1441 156 744 1442 1444
subst 1440 156 958 990 1445
mp 1438 1439 1446
intro 1447
mp 1415 1437 1448
= 1141 725
spec 1013 433 990
* 5 725
= 1452 1
= 1 1228
spec 1126 1 1127
refl 436
law 1456
subst 1454 436 1141 1455 1457
subst 1453 436 725 990 1458
mp 1450 1451 1459
intro 1460
mp 1015 1449 1461
mp 1411 1462 990
mp 826 1408 1463
mp 930 990 1464
* 1077 965
= 59 1466
imp 1467 89
all 1468
imp 1469 89
= 59 953
imp 1471 89
all 1472
imp 1473 89
imp 1474 249
imp 1470 1475
all 1476
imp 1477 89
imp 975 1478
imp 1479 89
imp 1480 89
imp 970 1481
imp 1482 89
* 923 51
* 949 51
= 1485 1
* 137 433
= 1 949
spec 1126 137 1127
refl 923
law 1490
subst 1488 923 1487 1489 1491
* 1487 51
spec 53 1487 990
= 1485 52
refl 1484
law 1496
subst 1495 923 1487 1489 1497
subst 1486 1493 1487 1494 1498
subst 1486 1487 923 1492 1499
* 976 51
* 1501 1
= 1502 966
imp 1503 89
all 1504
imp 1505 89
= 1502 5
imp 1507 89
all 1508
imp 1509 89
* 960 51
= 59 1511
imp 1512 89
all 1513
imp 1514 89
imp 249 1515
imp 1470 1516
all 1517
imp 1518 89
imp 1510 1519
imp 1520 89
imp 1521 89
imp 1506 1522
imp 1523 89
* 923 59
* 949 69
= 1526 1
* 467 436
* 1139 1228
= 1529 1
* 959 436
* 958 1228
= 1532 1326
refl 1531
law 1534
subst 1533 436 725 990 1535
* 1 1228
= 1529 1537
refl 1528
law 1539
subst 1538 467 959 990 1540
subst 1530 1531 976 1536 1541
* 5 1487
* 1 1543
= 1 1529
* 886 1141
* 739 1452
= 1547 1
* 1 1487
* 5 1549
* 433 725
* 5 1551
* 17 1552
= 1553 1
* 64 1487
* 5 70
= 885 1556
spec 86 1 990
spec 85 5 1558
spec 1557 1487 1559
* 59 1487
* 69 1551
* 1 1551
= 1562 1563
* 1 17
= 70 1565
spec 66 5 990
spec 1566 1 1567
refl 1561
law 1569
subst 1564 59 64 1568 1570
= 1 1562
* 158 1
* 122 59
= 1573 1574
all 1575
spec 86 5 990
spec 1576 1 1577
spec 84 1487 1578
subst 1572 1561 1550 1579 1570
subst 1554 1561 1555 1571 1580
subst 1554 1555 1544 1560 1581
* 137 1141
* 5 1583
* 433 1452
* 17 1585
= 1586 70
= 1585 1
* 1 137
* 1589 433
* 5 433
* 1591 1
* 5 436
= 1592 1593
spec 85 137 1558
spec 1594 433 1595
* 469 433
* 434 725
= 1598 1125
spec 1142 1 1143
refl 1597
law 1601
subst 1599 469 1589 1600 1602
= 1 1598
* 434 1
* 433 59
= 1605 1606
* 1228 1
* 725 59
= 1608 1609
all 1610
spec 86 137 990
spec 1611 1 1612
spec 1607 433 1613
subst 1604 1597 1583 1614 1602
subst 1588 1597 1590 1603 1615
subst 1588 1590 1549 1596 1616
refl 1584
law 1618
subst 1587 1583 1549 1617 1619
* 739 1
* 17 436
= 1621 1622
spec 1576 137 1577
spec 1623 1141 1624
subst 1548 1584 1550 1620 1625
subst 1548 1550 1544 1582 1626
* 886 436
* 739 1228
= 1629 1621
refl 1628
law 1631
subst 1630 436 1141 1455 1632
subst 1538 467 886 1144 1540
subst 1530 1628 1546 1633 1634
subst 1530 1546 1544 1627 1635
subst 1545 1528 1544 1636 1540
* 1487 64
* 1551 884
= 1639 1
* 1 1591
* 137 1641
* 17 725
* 5 1643
* 433 1644
= 1645 1
* 137 1591
* 1 1647
* 433 1643
* 5 1649
= 1650 59
= 1649 1
* 886 433
spec 1623 433 1624
* 467 433
* 1139 725
= 1656 1125
refl 1655
law 1658
subst 1657 467 886 1144 1659
= 1 1656
* 1139 1
* 433 70
= 1662 1663
spec 1611 5 1612
spec 1664 433 1665
subst 1661 1655 1647 1666 1659
subst 1652 1655 1653 1660 1667
subst 1652 1653 1543 1654 1668
refl 1648
law 1670
subst 1651 1647 1543 1669 1671
* 1589 1591
spec 1594 1591 1595
* 469 1591
* 434 1643
* 1 1643
= 1676 1677
refl 1675
law 1679
subst 1678 469 1589 1600 1680
= 1 1676
spec 1607 1591 1613
subst 1682 1675 1642 1683 1680
subst 1646 1675 1673 1681 1684
subst 1646 1673 1648 1674 1685
subst 1646 1648 1544 1672 1686
* 433 64
* 137 1688
* 725 884
* 433 1690
= 1691 436
= 1690 1
* 1 434
* 725 17
* 5 1695
= 1696 59
spec 1126 5 1127
refl 1694
law 1699
subst 1697 434 1591 1698 1700
* 1141 5
* 1452 1
* 5 1087
= 1703 1704
spec 85 433 1558
spec 1705 5 1706
* 436 5
* 1228 17
= 1709 1565
refl 1708
law 1711
subst 1710 436 1141 1455 1712
= 1 1709
* 1348 1
* 959 59
= 1715 1716
all 1717
spec 86 433 990
spec 1718 1 1719
spec 1610 5 1720
subst 1714 1708 1688 1721 1712
subst 1693 1708 1702 1713 1722
subst 1693 1702 1694 1707 1723
subst 1693 1694 1641 1701 1724
refl 1689
law 1726
subst 1692 1688 1641 1725 1727
* 1551 1
* 433 1087
= 1729 1730
spec 1611 433 1612
spec 1731 64 1732
subst 1640 1689 1642 1728 1733
subst 1640 1642 1544 1687 1734
* 1487 59
* 1551 69
= 1737 1729
refl 1736
law 1739
subst 1738 59 64 1568 1740
* 1 69
= 1526 1742
refl 1525
law 1744
subst 1743 923 1487 1489 1745
subst 1527 1736 1638 1741 1746
subst 1527 1638 1544 1735 1747
subst 1527 1544 1528 1637 1748
subst 1527 1528 976 1542 1749
* 976 536
= 1502 1751
imp 1752 89
all 1753
imp 1754 89
* 960 594
= 59 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 1515
imp 249 1761
all 1762
imp 1763 89
imp 1755 1764
imp 1765 89
imp 1766 89
imp 1510 1767
imp 1768 89
* 923 536
* 949 594
= 1771 1
* 1122 156
* 1123 1122
= 1774 1
* 952 156
* 951 1122
* 951 1
= 1777 1778
refl 1776
law 1780
subst 1779 156 958 990 1781
* 1 1122
= 1774 1783
refl 1773
law 1785
subst 1784 1122 952 990 1786
subst 1775 1776 971 1782 1787
* 122 1487
* 17 1789
= 1 1774
* 1117 744
* 1120 1117
= 1793 1
* 17 1487
* 122 1795
* 122 1551
* 137 1797
= 1798 1
* 749 1487
* 122 137
* 1801 1
* 122 469
= 1802 1803
* 467 1
* 137 59
= 1805 1806
all 1807
spec 86 17 990
spec 1808 122 1809
spec 1804 1487 1810
* 536 1487
* 594 1551
= 1813 1563
= 469 1589
spec 66 122 990
spec 1815 17 1816
refl 1812
law 1818
subst 1814 536 749 1817 1819
= 1 1813
* 594 1
* 137 316
= 1822 1823
all 1607
spec 86 122 990
spec 1825 17 1826
spec 1824 1487 1827
subst 1821 1812 1796 1828 1819
subst 1799 1812 1800 1820 1829
subst 1799 1800 1790 1811 1830
* 433 744
* 122 1832
* 725 1117
* 137 1834
= 1835 469
= 1834 1
* 17 923
* 122 949
= 1839 316
refl 1838
law 1841
subst 1840 923 1487 1489 1842
* 739 137
* 122 725
* 1845 1
* 122 1087
= 1846 1847
spec 1808 433 1809
spec 1848 137 1849
* 1139 137
* 725 122
* 1852 433
= 1853 1141
spec 1126 17 1127
refl 1851
law 1856
subst 1854 1139 739 1855 1857
= 1 1853
* 1852 1
* 725 316
= 1860 1861
spec 1718 17 1719
spec 1862 137 1863
subst 1859 1851 1832 1864 1857
subst 1837 1851 1844 1858 1865
subst 1837 1844 1838 1850 1866
subst 1837 1838 1795 1843 1867
refl 1833
law 1869
subst 1836 1832 1795 1868 1870
* 1120 1
* 137 1087
= 1872 1873
spec 1825 433 1826
spec 1874 744 1875
subst 1794 1833 1796 1871 1876
subst 1794 1796 1790 1831 1877
* 1117 156
* 1120 1122
= 1880 1872
refl 1879
law 1882
subst 1881 156 744 1442 1883
subst 1784 1122 1117 1128 1786
subst 1775 1879 1792 1884 1885
subst 1775 1792 1790 1878 1886
subst 1791 1773 1790 1887 1786
* 1487 749
* 1551 1801
= 1890 1
* 17 1117
* 137 1892
* 122 1120
* 433 1894
= 1895 1
* 137 1117
* 17 1897
* 433 1120
* 122 1899
= 1900 316
= 1899 1
* 1801 433
* 1487 1
* 137 436
= 1904 1905
spec 1825 137 1826
spec 1906 433 1907
* 594 433
* 923 725
= 1910 1125
spec 1142 122 1143
refl 1909
law 1913
subst 1911 594 1801 1912 1914
= 1 1910
* 923 1
* 433 469
= 1917 1918
spec 1611 122 1612
spec 1919 433 1920
subst 1916 1909 1897 1921 1914
subst 1902 1909 1903 1915 1922
subst 1902 1903 1789 1908 1923
refl 1898
law 1925
subst 1901 1897 1789 1924 1926
* 744 1117
* 1117 1
* 122 436
= 1929 1930
spec 1808 137 1809
spec 1931 1117 1932
* 156 1117
* 1122 1120
* 1 1120
= 1935 1936
refl 1934
law 1938
subst 1937 156 744 1442 1939
= 1 1935
* 1122 1
* 433 316
= 1942 1943
spec 1611 17 1612
spec 1944 1117 1945
subst 1941 1934 1893 1946 1939
subst 1896 1934 1928 1940 1947
subst 1896 1928 1898 1933 1948
subst 1896 1898 1790 1927 1949
* 433 749
* 137 1951
* 725 1801
* 433 1953
= 1954 436
= 1953 1
* 17 1122
* 122 1123
= 1958 316
refl 1957
law 1960
subst 1959 1122 1117 1128 1961
* 739 122
spec 1848 122 1849
* 1139 122
* 1852 137
= 1966 1589
refl 1965
law 1968
subst 1967 1139 739 1855 1969
= 1 1966
spec 1862 122 1863
subst 1971 1965 1951 1972 1969
subst 1956 1965 1963 1970 1973
subst 1956 1963 1957 1964 1974
subst 1956 1957 1892 1962 1975
refl 1952
law 1977
subst 1955 1951 1892 1976 1978
spec 1731 749 1732
subst 1891 1952 1893 1979 1980
subst 1891 1893 1790 1950 1981
* 1487 536
* 1551 594
= 1984 1729
refl 1983
law 1986
subst 1985 536 749 1817 1987
* 1 594
= 1771 1989
refl 1770
law 1991
subst 1990 923 1487 1489 1992
subst 1772 1983 1889 1988 1993
subst 1772 1889 1790 1982 1994
subst 1772 1790 1773 1888 1995
subst 1772 1773 971 1788 1996
= 55 594
imp 1998 89
all 1999
imp 2000 89
= 55 69
imp 2002 89
all 2003
imp 2004 89
imp 803 776
imp 927 2006
all 2007
imp 2008 89
imp 2005 2009
imp 2010 89
imp 2011 89
imp 2001 2012
imp 2013 89
= 55 923
imp 2015 89
all 2016
imp 2017 89
= 55 536
imp 2019 89
all 2020
imp 2021 89
imp 911 776
imp 1000 2023
all 2024
imp 2025 89
imp 2022 2026
imp 2027 89
imp 2028 89
imp 2018 2029
imp 2030 89
* 5 51
* 2032 1
* 5 923
= 2033 2034
imp 2035 89
all 2036
imp 2037 89
* 5 536
= 2033 2039
imp 2040 89
all 2041
imp 2042 89
* 17 949
= 59 2044
imp 2045 89
all 2046
imp 2047 89
* 17 594
= 59 2049
imp 2050 89
all 2051
imp 2052 89
* 17 51
= 59 2054
imp 2055 89
all 2056
imp 2057 89
imp 2053 2058
imp 2048 2059
all 2060
imp 2061 89
imp 2043 2062
imp 2063 89
imp 2064 89
imp 2038 2065
imp 2066 89
imp 2031 2067
= 70 949
imp 2069 89
all 2070
imp 2071 89
= 70 594
imp 2073 89
all 2074
imp 2075 89
imp 927 368
imp 980 2077
all 2078
imp 2079 89
imp 2076 2080
imp 2081 89
imp 2082 89
imp 2072 2083
imp 2084 89
* 5 949
= 885 2086
imp 2087 89
all 2088
imp 2089 89
* 5 594
= 885 2091
imp 2092 89
all 2093
imp 2094 89
* 17 976
= 59 2096
imp 2097 89
all 2098
imp 2099 89
= 59 1838
imp 2101 89
all 2102
imp 2103 89
imp 2104 753
imp 2100 2105
all 2106
imp 2107 89
imp 2095 2108
imp 2109 89
imp 2110 89
imp 2090 2111
imp 2112 89
imp 2085 2113
all 2114
= 70 976
imp 2116 89
all 2117
imp 2118 89
= 59 960
imp 2120 89
all 2121
imp 2122 89
imp 2123 875
all 2124
imp 2125 89
imp 874 2126
imp 2127 89
imp 2128 89
imp 2119 2129
imp 2130 89
* 5 976
= 885 2132
imp 2133 89
all 2134
imp 2135 89
* 17 960
= 59 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 754
all 2142
imp 2143 89
imp 895 2144
imp 2145 89
imp 2146 89
imp 2136 2147
imp 2148 89
imp 2131 2149
all 2150
all 2151
spec 906 536 990
spec 2152 59 2153
spec 2115 51 2154
spec 2068 923 2155
imp 1000 766
all 2157
imp 1000 777
all 2159
imp 2160 89
imp 97 2161
imp 2162 89
imp 2163 89
imp 2018 2164
imp 2165 89
imp 2158 2166
spec 787 536 990
spec 2167 59 2168
mp 930 2169 1464
mp 2014 2156 2170
subst 1769 1770 971 1997 2171
subst 1524 1525 976 1750 2172
subst 1483 1484 923 1500 2173
mp 989 1465 2174
intro 2175
intro 2176
intro 2177
intro 2178
intro 2179
intro 2180
intro 2181
intro 2182
intro 2183
intro 2184
intro 2185
gen 2186
gen 2187
gen 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
gen 2194
gen 2195
intro 2196
spec 856 1 990
* 137 51
= 1805 2199
imp 2200 89
all 2201
imp 2202 89
imp 647 89
= 137 0
imp 2205 89
= 1662 434
imp 2207 89
all 2208
imp 2209 89
imp 2210 429
imp 2206 2211
= 433 0
imp 2213 89
* 1695 1
= 2215 1228
imp 2216 89
all 2217
imp 2218 89
imp 2219 429
imp 2214 2220
all 2221
spec 715 122 990
spec 2222 1 2223
spec 2212 51 2224
= 0 122
= 0 1
imp 2227 89
imp 264 2228
spec 199 0 990
spec 2229 122 2230
mp 653 2231 990
= 1 137
refl 122
law 2234
subst 2233 122 0 990 2235
mp 2226 2232 2236
intro 2237
mp 2204 2225 2238
= 1662 5
imp 2240 89
all 2241
imp 2242 89
* 122 51
= 1 2199
spec 53 122 990
refl 2244
law 2247
subst 2245 2244 122 2246 2248
= 1805 433
imp 2250 89
all 2251
imp 2252 89
= 1805 725
imp 2254 89
all 2255
imp 2256 89
imp 729 507
imp 1015 2258
= 469 433
imp 2260 89
all 2261
imp 2262 89
all 2259
imp 2264 89
imp 2263 2265
= 469 725
imp 2267 89
all 2268
imp 2269 89
imp 2266 89
imp 2271 89
imp 2270 2272
mp 2271 990 990
intro 2274
intro 2275
mp 2273 990 2276
intro 2277
dne 2278
mp 2264 990 990
intro 2280
intro 2281
mp 2266 2279 2282
intro 2283
dne 2284
spec 2259 316 2285
imp 429 2210
imp 429 2219
all 2288
spec 709 122 990
spec 2289 1 2290
spec 2287 17 2291
mp 368 2292 990
subst 2243 536 433 990 2293
mp 2257 2286 2294
spec 2287 5 2291
mp 249 2296 990
subst 2243 158 137 990 2297
mp 2253 2295 2298
subst 2243 122 2244 2249 2299
mp 2203 2239 2300
mp 776 2198 2301
intro 2302
intro 2303
gen 2304
intro 2305
intro 2306
intro 2307
intro 2308
gen 2309
gen 2310
gen 2311
gen 2312
gen 2313
mp 948 2197 2314
intro 2315
imp 927 765
imp 803 2317
all 2318
imp 911 765
imp 249 2320
all 2321
imp 913 2322
spec 833 59 990
spec 2323 536 2324
imp 249 2317
all 2326
imp 368 2317
all 2328
= 59 1122
imp 2330 89
all 2331
imp 2332 89
imp 2333 766
all 2334
imp 768 2335
imp 922 2336
all 2337
spec 917 5 990
spec 2338 1 2339
spec 915 536 2340
imp 927 797
all 2342
imp 1000 765
imp 249 2344
all 2345
imp 2158 2346
spec 833 536 990
spec 2347 5 2348
imp 922 2158
imp 996 2350
* 959 122
= 59 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 766
all 2357
imp 768 2358
imp 1021 2359
all 2360
spec 917 122 990
spec 2361 17 2362
spec 2351 5 2363
mp 859 2364 990
mp 920 2365 990
mp 2343 2349 2366
mp 2329 2341 2367
imp 927 766
all 2369
spec 2347 1 2348
spec 2351 1 2363
mp 922 2372 990
mp 826 2373 990
mp 2370 2371 2374
mp 2327 2368 2375
mp 2319 2325 2376
intro 2377
intro 2378
intro 2379
intro 2380
gen 2381
gen 2382
gen 2383
gen 2384
mp 938 2316 2385
intro 2386
spec 919 1 990
imp 911 368
imp 368 911
imp 2390 89
imp 2389 2391
imp 507 765
imp 249 2393
all 2394
imp 729 765
imp 249 2396
all 2397
imp 927 372
imp 372 927
imp 2400 89
imp 2399 2401
imp 2402 89
imp 2398 2403
imp 1015 765
imp 249 2405
all 2406
= 59 1695
imp 2408 89
all 2409
imp 2410 89
imp 2411 249
imp 249 2411
imp 2413 89
imp 2412 2414
imp 2415 89
imp 2407 2416
all 2417
spec 823 122 990
spec 2418 17 2419
spec 2404 1 2420
imp 368 2393
all 2422
imp 826 768
imp 874 2424
spec 830 1 990
spec 829 5 2426
spec 2425 122 2427
mp 249 2428 990
imp 996 2398
spec 833 122 990
spec 2430 5 2431
mp 859 2432 990
mp 2423 2429 2433
mp 2395 2421 2434
mp 2389 990 990
intro 2436
intro 2437
mp 2392 2435 2438
intro 2439
dne 2440
mp 911 2441 990
mp 368 2388 2442
mp 249 2443 990
intro 2444
intro 2445
gen 2446
intro 2447
intro 2448
gen 2449
gen 2450
gen 2451
mp 918 2387 2452
intro 2453
* 749 1
= 2455 69
imp 2456 89
all 2457
imp 2458 89
imp 406 2459
spec 709 1 990
spec 708 5 2461
spec 2460 122 2462
mp 870 990 990
intro 2464
intro 2465
mp 882 990 2466
intro 2467
dne 2468
mp 870 2463 2469
mp 890 990 2470
spec 2460 17 2462
mp 880 990 990
intro 2473
intro 2474
mp 882 990 2475
intro 2476
dne 2477
mp 874 990 990
intro 2479
intro 2480
mp 879 2478 2481
intro 2482
dne 2483
mp 874 2472 2484
mp 895 990 2485
imp 2273 89
= 59 1845
imp 2488 89
all 2489
imp 2490 89
= 59 1117
imp 2492 89
all 2493
imp 2494 89
= 59 1801
imp 2496 89
all 2497
imp 2498 89
imp 2495 2499
imp 2491 2500
imp 2487 2501
= 436 959
imp 2503 89
all 2504
imp 2505 89
imp 1294 89
all 2507
imp 2508 89
imp 1015 729
imp 1032 2510
all 2511
imp 2512 89
imp 2509 2513
imp 2514 89
imp 2515 89
imp 2506 2516
imp 2517 89
* 17 959
= 59 2519
imp 2520 89
all 2521
imp 2522 89
= 59 1643
imp 2524 89
all 2525
imp 2526 89
imp 2527 743
imp 2523 2528
imp 2518 2529
all 2530
= 316 958
imp 2532 89
all 2533
imp 2534 89
= 316 959
imp 2536 89
all 2537
imp 2538 89
imp 1032 372
imp 1061 2540
all 2541
imp 2542 89
imp 2539 2543
imp 2544 89
imp 2545 89
imp 2535 2546
imp 2547 89
* 17 958
= 59 2549
imp 2550 89
all 2551
imp 2552 89
imp 2523 753
imp 2553 2554
imp 2548 2555
all 2556
all 2557
imp 1171 730
all 2559
imp 2560 89
imp 724 2561
imp 2562 89
imp 2563 89
imp 1415 2564
imp 2565 89
* 17 952
= 59 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 754
imp 2566 2572
all 2573
all 2574
all 2575
spec 760 137 990
spec 2576 122 2577
spec 2558 17 2578
spec 2531 5 2579
spec 2502 1 2580
mp 738 2581 990
mp 743 2582 990
mp 748 2583 990
intro 2584
intro 2585
gen 2586
mp 896 2486 2587
intro 2588
mp 899 2471 2589
intro 2590
intro 2591
gen 2592
gen 2593
gen 2594
gen 2595
mp 907 2454 2596
intro 2597
spec 858 1 990
= 436 137
imp 2600 89
all 2601
imp 2602 89
= 70 725
imp 2604 89
all 2605
imp 2606 89
= 1087 5
imp 2608 89
all 2609
imp 2610 89
imp 2611 429
imp 2607 2612
spec 700 1 990
spec 699 137 2614
spec 2613 122 2615
mp 507 2616 990
mp 2603 2617 990
mp 372 2599 2618
= 469 5
imp 2620 89
all 2621
imp 2622 89
imp 2623 429
imp 870 2624
spec 699 17 2614
spec 2625 5 2626
mp 368 2627 990
mp 398 2628 990
mp 249 2619 2629
intro 2630
intro 2631
gen 2632
intro 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
gen 2639
mp 866 2598 2640
intro 2641
spec 854 1 990
spec 853 51 2643
mp 776 2644 990
spec 97 1 990
mp 97 2645 2646
intro 2647
gen 2648
mp 857 2642 2649
intro 2650
imp 334 89
= 8 122
imp 2653 89
all 2654
imp 2655 89
imp 2656 610
imp 131 2657
spec 224 5 990
spec 2658 1 2659
imp 202 131
imp 406 2661
spec 844 5 990
spec 2662 1 2663
mp 429 2664 990
mp 202 2665 990
mp 118 2660 2666
spec 844 1 990
spec 843 5 2668
mp 249 2669 990
mp 2652 2670 990
mp 214 2667 2671
mp 114 990 2672
intro 2673
= 1 5
refl 5
law 2676
subst 335 5 0 990 2677
subst 114 0 5 2678 990
intro 2679
= 48 17
imp 2681 89
all 2682
imp 2683 89
spec 850 5 990
subst 368 1 0 990 990
mp 2684 2685 2686
mp 334 2680 2687
refl 1
law 2689
subst 2675 1 5 2688 2690
mp 114 990 2691
intro 2692
mp 202 2674 2693
intro 2694
dne 2695
mp 114 990 2696
intro 2697
subst 2675 1 0 990 2690
subst 610 0 1 2699 990
intro 2700
spec 850 1 990
subst 249 5 0 990 990
mp 849 2702 2703
mp 201 2701 2704
mp 114 990 2705
intro 2706
mp 2652 2698 2707
intro 2708
dne 2709
intro 2710
intro 2711
gen 2712
gen 2713
mp 855 2651 2714
intro 2715
spec 49 1 990
* 0 5
= 1 2718
refl 48
law 2720
subst 2719 48 5 990 2721
subst 610 48 0 2717 2722
mp 334 990 2723
intro 2724
gen 2725
mp 848 990 2726
intro 2727
dne 2728
intro 2729
gen 2730
mp 851 2716 2731
intro 2732
+ 158 1
= 2734 17
imp 2735 89
all 2736
imp 2737 89
= 123 158
imp 2739 89
all 2740
imp 2741 89
= 138 156
imp 2743 89
all 2744
imp 2745 89
= 157 5
imp 2747 89
all 2748
imp 2749 89
= 138 5
imp 2751 89
all 2752
imp 2753 89
imp 2750 2754
imp 2746 2755
+ 433 1
= 2757 17
imp 2758 89
all 2759
imp 2760 89
= 2757 5
imp 2762 89
all 2763
imp 2764 89
imp 118 2765
imp 2761 2766
all 2767
spec 135 17 990
spec 2768 70 2769
spec 2756 5 2770
= 138 467
imp 2772 89
all 2773
imp 2774 89
imp 264 2775
spec 840 17 990
spec 2776 1 2777
imp 2228 264
imp 112 2779
spec 220 0 990
spec 2780 1 2781
spec 112 1 990
mp 112 2782 2783
refl 0
law 2785
subst 201 0 1 990 2786
mp 201 990 2787
intro 2788
mp 2228 2784 2789
mp 264 2778 2790
mp 2742 2771 2791
= 158 1
imp 2793 2750
spec 120 70 990
spec 2794 5 2795
mp 426 2796 990
mp 2738 2792 2797
intro 2798
* 17 0
mul0 17
law 2801
= 158 316
refl 70
law 2804
subst 2803 1 0 990 2805
subst 2793 2800 0 2802 2806
= 1 158
subst 2808 70 5 990 2805
subst 610 70 0 2807 2809
mp 334 990 2810
intro 2811
mp 202 2799 2812
mp 127 990 2813
intro 2814
gen 2815
mp 428 990 2816
intro 2817
dne 2818
intro 2819
intro 2820
gen 2821
gen 2822
mp 845 2733 2823
intro 2824
+ 2054 1
= 2826 69
imp 2827 89
all 2828
imp 2829 89
= 25 2054
imp 2831 89
all 2832
imp 2833 89
= 123 2244
imp 2835 89
all 2836
imp 2837 89
+ 2244 1
= 2839 5
imp 2840 89
all 2841
imp 2842 89
imp 2843 131
imp 2838 2844
= 138 17
imp 2846 89
all 2847
imp 2848 89
imp 118 2754
imp 2849 2850
all 2851
spec 135 5 990
spec 2852 2032 2853
spec 2845 59 2854
= 5 2032
imp 610 131
spec 120 5 990
spec 2857 2032 2858
= 1 2054
spec 53 5 990
refl 2032
law 2862
subst 2860 2032 5 2861 2863
mp 2856 2859 2864
mp 2834 2855 2865
= 25 17
imp 2867 89
all 2868
imp 2869 89
= 123 122
imp 2871 89
all 2872
imp 2873 89
= 2839 158
imp 2875 89
all 2876
imp 2877 89
imp 264 2878
imp 2874 2879
= 138 137
imp 2881 89
all 2882
imp 2883 89
= 157 467
imp 2885 89
all 2886
imp 2887 89
imp 118 2888
imp 2884 2889
all 2890
= 2757 122
imp 2892 89
all 2893
imp 2894 89
+ 1139 1
= 2896 158
imp 2897 89
all 2898
imp 2899 89
imp 118 2900
imp 2895 2901
all 2902
all 2903
spec 167 5 990
spec 2904 5 2905
spec 2891 51 2906
spec 2880 1 2907
spec 107 5 990
mp 2870 2908 2909
mp 264 2910 990
mp 2830 2866 2911
intro 2912
gen 2913
gen 2914
mp 841 2825 2915
intro 2916
mp 368 2388 990
mp 249 2918 990
intro 2919
intro 2920
gen 2921
intro 2922
gen 2923
gen 2924
mp 834 2917 2925
intro 2926
= 70 433
imp 2928 89
all 2929
imp 2930 89
= 436 5
imp 2932 89
all 2933
imp 2934 89
imp 2935 429
imp 2931 2936
spec 699 122 2614
spec 2937 17 2938
mp 372 2939 990
mp 494 2940 990
mp 368 2388 2941
mp 249 2942 990
intro 2943
intro 2944
gen 2945
intro 2946
intro 2947
gen 2948
gen 2949
gen 2950
mp 831 2927 2951
intro 2952
imp 753 249
imp 249 753
imp 2955 89
imp 2954 2956
imp 2499 368
imp 368 2499
imp 2959 89
imp 2958 2960
imp 2961 89
imp 2395 2962
imp 1004 372
imp 372 1004
imp 2965 89
imp 2964 2966
imp 2967 89
imp 799 2968
all 2969
spec 811 5 990
spec 2970 17 2971
spec 2963 1 2972
mp 815 2973 990
mp 2954 990 990
intro 2975
intro 2976
mp 2957 2974 2977
intro 2978
dne 2979
* 1 122
= 316 2981
spec 66 17 990
spec 2982 5 2983
subst 429 69 884 2984 990
mp 753 2980 2985
intro 2986
mp 816 990 2987
= 1 536
refl 69
law 2990
subst 2989 69 884 2984 2991
= 70 158
imp 2993 89
all 2994
imp 2995 89
imp 874 2996
spec 795 1 990
spec 794 5 2998
spec 2997 17 2999
mp 249 3000 990
subst 429 884 69 2992 3001
intro 3002
mp 817 2988 3003
intro 3004
intro 3005
gen 3006
gen 3007
gen 3008
mp 824 2953 3009
intro 3010
spec 53 17 990
= 59 158
imp 3013 89
all 3014
imp 3015 89
imp 368 776
imp 249 3017
all 3018
imp 3019 89
imp 772 3020
imp 3021 89
imp 3022 89
imp 97 3023
imp 3024 89
= 55 122
imp 3026 89
all 3027
imp 3028 89
imp 372 776
imp 368 3030
all 3031
imp 3032 89
imp 3029 3033
imp 3034 89
imp 3035 89
imp 772 3036
imp 3037 89
= 59 2199
imp 3039 89
all 3040
imp 3041 89
imp 911 3042
imp 1004 3043
imp 3038 3044
= 55 137
imp 3046 89
all 3047
imp 3048 89
imp 507 776
imp 372 3050
all 3051
imp 3052 89
imp 3049 3053
imp 3054 89
imp 3055 89
imp 3029 3056
imp 3057 89
imp 748 2058
imp 753 3059
imp 3058 3060
all 3061
imp 729 372
imp 507 3063
all 3064
imp 3065 89
imp 720 3066
imp 3067 89
imp 3068 89
imp 724 3069
imp 3070 89
imp 743 753
imp 748 3072
imp 3071 3073
all 3074
all 3075
spec 760 1 990
spec 759 5 3077
spec 3076 51 3078
spec 3062 17 3079
spec 3045 1 3080
spec 787 1 990
spec 786 5 3082
mp 799 3083 990
mp 3025 3081 3084
= 1565 70
spec 3014 17 990
spec 2982 1 2983
subst 2808 70 1565 3088 2805
mp 3086 3087 3089
intro 3090
mp 3016 3085 3091
mp 803 3092 990
subst 429 2054 17 3012 3093
intro 3094
mp 804 990 3095
= 70 467
imp 3097 89
all 3098
imp 3099 89
imp 870 3100
spec 794 17 2998
spec 3101 5 3102
mp 368 3103 990
intro 3104
mp 805 3096 3105
intro 3106
intro 3107
gen 3108
gen 3109
gen 3110
mp 812 3011 3111
intro 3112
= 469 536
imp 3114 89
all 3115
imp 3116 89
* 122 64
= 3118 69
spec 3115 64 990
* 137 884
= 3121 1
* 316 5
* 467 17
= 3124 1565
refl 3123
law 3126
subst 3125 316 17 990 3127
= 1 3124
spec 1825 1 1826
spec 1807 5 3130
subst 3129 3123 3118 3131 3127
subst 3122 3123 69 3128 3132
mp 3119 3120 3133
intro 3134
mp 3117 990 3135
intro 3136
gen 3137
mp 397 990 3138
intro 3139
dne 3140
intro 3141
gen 3142
gen 3143
gen 3144
mp 796 3113 3145
intro 3146
spec 97 5 990
mp 772 990 3148
mp 97 990 2646
spec 763 1 990
spec 762 51 3151
mp 765 3152 2919
intro 3153
intro 3154
gen 3155
mp 779 3150 3156
intro 3157
mp 782 3149 3158
intro 3159
intro 3160
gen 3161
gen 3162
mp 788 3147 3163
intro 3164
spec 92 5 990
subst 406 5 1 990 3166
intro 3167
gen 3168
gen 3169
mp 764 3165 3170
intro 3171
* 137 959
= 59 3173
imp 3174 89
all 3175
imp 3176 89
= 59 1120
imp 3178 89
all 3179
imp 3180 89
imp 3181 249
imp 3177 3182
all 3183
imp 3184 89
imp 2495 3185
imp 3186 89
imp 3187 89
imp 2491 3188
imp 3189 89
imp 3190 89
all 3191
* 433 958
= 59 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 373
all 3198
imp 3199 89
imp 249 3200
imp 3201 89
imp 3202 89
imp 3177 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
spec 695 886 990
spec 3208 891 3209
= 70 1801
imp 3211 89
all 3212
imp 3213 89
= 316 1117
imp 3215 89
all 3216
imp 3217 89
= 316 1845
imp 3219 89
all 3220
imp 3221 89
mp 3187 990 990
intro 3223
intro 3224
mp 3189 990 3225
intro 3226
dne 3227
mp 3184 990 990
intro 3229
intro 3230
mp 3186 3228 3231
intro 3232
dne 3233
spec 3183 17 3234
= 739 739
spec 3220 433 990
refl 739
law 3238
mp 3236 3237 3239
intro 3240
mp 3222 3235 3241
= 744 744
spec 3216 137 990
refl 744
law 3245
mp 3243 3244 3246
intro 3247
mp 3218 3242 3248
= 316 1487
imp 3250 89
all 3251
imp 3252 89
= 70 1487
imp 3254 89
all 3255
imp 3256 89
imp 406 2623
imp 494 3258
= 436 17
imp 3260 89
all 3261
imp 3262 89
imp 429 2935
imp 3263 3264
all 3265
spec 700 17 990
spec 3266 5 3267
spec 3259 1801 3268
= 316 1120
imp 3270 89
all 3271
imp 3272 89
= 316 3173
imp 3274 89
all 3275
imp 3276 89
* 433 959
= 59 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 368
imp 3197 3283
= 70 1120
imp 3285 89
all 3286
imp 3287 89
all 3284
imp 3289 89
imp 3288 3290
= 70 3173
imp 3292 89
all 3293
imp 3294 89
imp 3291 89
imp 3296 89
imp 3295 3297
mp 3296 990 990
intro 3299
intro 3300
mp 3298 990 3301
intro 3302
dne 3303
mp 3289 990 990
intro 3305
intro 3306
mp 3291 3304 3307
intro 3308
dne 3309
spec 3284 17 3310
mp 3277 3311 990
mp 3273 3312 990
mp 398 3269 3313
= 59 1551
imp 3315 89
all 3316
imp 3317 89
spec 2287 137 2291
mp 2515 990 990
intro 3320
intro 3321
mp 2517 990 3322
intro 3323
dne 3324
mp 2512 990 990
intro 3326
intro 3327
mp 2514 3325 3328
intro 3329
dne 3330
spec 2511 1 3331
= 1805 3173
imp 3333 89
all 3334
imp 3335 89
spec 2212 725 2224
mp 2204 3337 990
= 1 467
refl 316
law 3340
subst 3339 316 5 990 3341
mp 3295 990 990
intro 3343
intro 3344
mp 3298 990 3345
intro 3346
dne 3347
subst 3197 5 316 3342 3348
mp 3336 3338 3349
mp 1015 3332 3350
= 1805 1120
imp 3352 89
all 3353
imp 3354 89
spec 2212 433 2224
mp 2204 3356 990
mp 3288 990 990
intro 3358
intro 3359
mp 3291 3304 3360
intro 3361
dne 3362
subst 3282 5 316 3342 3363
mp 3355 3357 3364
mp 729 3351 3365
mp 507 3319 3366
subst 3318 316 5 990 3367
mp 3257 3314 3368
mp 3253 990 3369
intro 3370
gen 3371
mp 405 3249 3372
intro 3373
dne 3374
mp 3214 990 3375
intro 3376
gen 3377
mp 3192 3210 3378
intro 3379
dne 3380
mp 753 990 3381
intro 3382
= 1 749
= 2981 0
spec 49 17 990
subst 3385 0 5 2678 3386
refl 884
law 3388
subst 3384 884 0 3387 3389
spec 102 1 990
subst 429 0 884 3390 3391
mp 753 990 3392
intro 3393
mp 2652 3383 3394
intro 3395
dne 3396
intro 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
gen 3403
gen 3404
mp 761 3172 3405
intro 3406
spec 396 1 990
= 137 203
imp 3409 89
all 3410
spec 208 122 990
mp 2204 3412 990
= 158 17
* 158 203
= 3415 230
* 156 203
* 122 203
= 3417 3418
= 156 122
imp 3419 3420
* 1122 203
= 3422 231
= 1122 5
imp 3423 3424
all 3425
spec 239 158 990
spec 3426 17 3427
spec 3421 1 3428
* 156 1
= 3430 316
* 156 433
= 3432 1
* 594 5
* 923 17
= 3435 1
subst 3436 156 744 1442 990
* 5 1801
= 1 3435
* 1801 5
* 1487 17
= 3441 1
* 122 886
* 137 739
= 3444 1
* 891 137
* 744 1
* 17 469
= 3447 3448
spec 1576 122 1577
spec 3449 137 3450
* 158 137
= 3432 1141
spec 1815 5 1816
refl 3452
law 3455
subst 3453 158 891 3454 3456
= 1 3432
* 137 70
= 3430 3459
spec 1825 5 1826
spec 3460 137 3461
subst 3458 3452 3443 3462 3456
subst 3445 3452 3446 3457 3463
subst 3445 3446 3438 3451 3464
* 122 467
* 137 1139
= 3467 469
refl 3466
law 3469
subst 3468 467 886 1144 3470
spec 1906 5 1907
subst 3442 3466 3443 3471 3472
subst 3442 3443 3438 3465 3473
= 3435 1565
refl 3434
law 3476
subst 3475 594 1801 1912 3477
subst 3436 3440 3438 3474 3478
subst 3439 3434 3438 3479 3477
subst 3433 3446 3438 3451 3457
subst 3433 3438 3434 3480 3481
subst 3433 3434 744 3437 3482
subst 3431 137 203 990 3483
mp 3416 3429 3484
mp 3414 990 3485
intro 3486
gen 3487
mp 3411 3413 3488
intro 3489
dne 3490
mp 426 3408 3491
intro 3492
mp 398 990 3493
intro 3494
gen 3495
mp 705 990 3496
intro 3497
dne 3498
intro 3499
intro 3500
gen 3501
gen 3502
gen 3503
mp 716 3407 3504
intro 3505
= 1822 156
imp 3507 89
all 3508
imp 3509 89
spec 3508 1 990
= 3434 1
* 122 70
* 137 158
= 3514 469
refl 3513
law 3516
subst 3515 70 5 990 3517
* 1 749
= 1 3514
= 3514 1
* 122 1565
* 137 891
= 3523 1
* 1 536
= 2091 59
refl 3525
law 3527
subst 3526 536 749 1817 3528
* 2981 17
* 886 1
* 5 469
= 3531 3532
spec 85 122 1558
spec 3533 17 3534
* 316 17
* 467 122
= 3537 2981
spec 1815 1 1816
refl 3536
law 3540
subst 3538 316 2981 3539 3541
= 1 3537
spec 1807 17 3130
subst 3543 3536 3522 3544 3541
subst 3524 3536 3530 3542 3545
subst 3524 3530 3525 3535 3546
subst 3524 3525 3519 3529 3547
subst 3515 70 1565 3088 3517
subst 3521 3522 3519 3548 3549
subst 3520 3513 3519 3550 3517
= 3440 1
* 17 2981
= 3443 1
* 1565 122
* 891 1
* 5 316
= 3556 3557
spec 85 17 1558
spec 3558 122 3559
* 70 122
= 3452 1589
refl 3561
law 3563
subst 3562 70 1565 3088 3564
= 1 3452
spec 1808 1 1809
spec 1575 122 3567
subst 3566 3561 3553 3568 3564
subst 3554 3561 3555 3565 3569
subst 3554 3555 3519 3560 3570
* 17 316
= 3466 316
refl 3572
law 3574
subst 3573 316 2981 3539 3575
spec 1804 1 1810
subst 3552 3572 3553 3576 3577
subst 3552 3553 3519 3571 3578
= 3434 64
refl 702
law 3581
subst 3580 536 749 1817 3582
subst 3512 2455 3519 3579 3583
subst 3512 3519 3513 3551 3584
subst 3512 3513 158 3518 3585
mp 703 3511 3586
intro 3587
mp 3510 990 3588
intro 3589
gen 3590
mp 428 990 3591
intro 3592
dne 3593
intro 3594
gen 3595
gen 3596
gen 3597
mp 710 3506 3598
intro 3599
= 469 17
imp 3601 89
all 3602
imp 3603 89
= 436 122
imp 3605 89
all 3606
imp 3607 89
= 1806 17
spec 3606 59 990
* 433 69
= 3611 1
* 1139 5
= 3613 1
= 3613 64
refl 1805
law 3616
subst 3615 467 122 990 3617
subst 3614 316 17 990 3618
= 1 3613
spec 1664 1 1665
subst 3620 1805 1806 3621 3617
subst 3612 1805 17 3619 3622
mp 3609 3610 3623
intro 3624
mp 3608 990 3625
intro 3626
gen 3627
mp 397 990 3628
intro 3629
dne 3630
mp 3604 990 3631
intro 3632
gen 3633
mp 397 990 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
gen 3641
mp 701 3600 3642
intro 3643
imp 507 373
all 3645
imp 3646 89
imp 249 3647
imp 3648 89
imp 3649 89
imp 372 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2874 3655
= 25 137
imp 3657 89
all 3658
imp 3659 89
imp 3660 690
all 3661
spec 693 5 990
spec 3662 5 3663
spec 3656 1 3664
mp 2870 3665 2909
gen 3666
gen 3667
mp 696 3644 3668
intro 3669
= 25 272
imp 3671 89
all 3672
imp 3673 89
imp 3674 690
all 3675
all 3676
imp 693 3677
all 3678
= 25 0
imp 3680 89
all 3681
imp 3682 89
imp 3683 690
all 3684
all 3685
ind 693
imp 368 250
all 3688
imp 3689 89
imp 92 3690
imp 3691 89
imp 3692 89
imp 249 3693
imp 3694 89
spec 688 1 990
= 70 17
imp 3697 89
all 3698
imp 3699 89
imp 368 368
imp 249 3701
all 3702
imp 3703 89
imp 3700 3704
imp 3705 89
imp 3706 89
imp 429 3707
imp 3708 89
spec 244 5 990
mp 3683 3710 990
subst 335 5 0 3711 2677
spec 258 1 990
subst 3709 0 5 3712 3713
mp 3695 3696 3714
intro 3715
intro 3716
gen 3717
gen 3718
mp 3686 3687 3719
imp 309 2675
= 317 17
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 294 3726
imp 3727 89
imp 315 3728
imp 3729 89
imp 3721 3730
imp 3731 89
imp 3732 89
all 3733
spec 360 1 990
spec 359 5 3735
imp 677 89
all 3737
imp 3738 89
imp 524 89
all 3740
= 8 137
imp 3742 89
all 3743
imp 3744 89
= 25 433
imp 3746 89
all 3747
imp 3748 89
imp 3749 690
= 25 725
imp 3751 89
all 3752
imp 3753 89
imp 3754 690
all 3755
spec 3756 1 990
spec 3750 17 3757
= 7 567
imp 3759 89
all 3760
imp 3761 89
spec 363 1 990
spec 362 122 3763
= 123 567
imp 3765 89
all 3766
imp 3767 89
imp 2754 196
imp 657 3769
= 589 17
imp 3771 89
all 3772
imp 3773 89
= 589 5
imp 3775 89
all 3776
imp 3777 89
imp 118 3778
imp 3774 3779
all 3780
spec 135 203 990
spec 3781 17 3782
spec 3770 272 3783
mp 3729 990 990
intro 3785
intro 3786
mp 3731 990 3787
intro 3788
dne 3789
= 0 17
imp 3791 89
= 2 122
imp 3793 89
all 3794
imp 3795 89
spec 2780 17 2781
spec 112 17 990
mp 3796 3797 3798
subst 201 0 17 990 2786
mp 309 990 3800
intro 3801
mp 3792 3799 3802
mp 315 3790 3803
mp 294 990 990
intro 3805
intro 3806
mp 3727 3804 3807
intro 3808
dne 3809
mp 294 3784 3810
mp 3768 3811 990
mp 3762 3764 3812
mp 3745 3758 3813
imp 729 508
all 3815
imp 3816 89
imp 372 3817
imp 3818 89
imp 3819 89
imp 507 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
spec 3823 1 990
= 17 122
imp 2205 3827
+ 436 122
= 3829 137
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 593 3834
imp 3835 89
imp 1159 3836
imp 3837 89
imp 3828 3838
imp 3839 89
imp 729 249
imp 372 3841
all 3842
imp 3843 89
imp 507 3844
imp 3845 89
imp 3846 89
imp 368 3847
imp 3848 89
imp 3849 3822
imp 3840 3850
= 5 137
imp 2213 3852
= 179 725
imp 3854 89
all 3855
imp 3856 89
+ 1087 17
= 3858 433
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 1201 3865
imp 3866 89
imp 3853 3867
imp 3868 89
imp 1015 249
imp 368 3870
all 3871
imp 3872 89
imp 729 3873
imp 3874 89
imp 3875 89
imp 249 3876
imp 3877 89
imp 1015 3841
all 3879
imp 3880 89
imp 507 3881
imp 3882 89
imp 3883 89
imp 729 3884
imp 3885 89
imp 3878 3886
imp 3869 3887
all 3888
= 725 0
imp 3890 648
= 179 959
imp 3892 89
all 3893
imp 3894 89
+ 1103 17
= 3896 122
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 1227 3903
imp 3904 89
imp 3891 3905
imp 3906 89
imp 1032 249
imp 368 3908
all 3909
imp 3910 89
imp 1015 3911
imp 3912 89
imp 3913 89
imp 249 3914
imp 3915 89
imp 1032 382
all 3917
imp 3918 89
imp 368 3919
imp 3920 89
imp 3921 89
imp 1015 3922
imp 3923 89
imp 3916 3924
imp 3907 3925
all 3926
all 3927
spec 682 122 990
spec 3928 17 3929
spec 3889 5 3930
spec 3851 1 3931
mp 669 3932 990
mp 524 3933 990
mp 677 3826 3934
intro 3935
mp 3825 990 3936
intro 3937
gen 3938
mp 3741 3814 3939
intro 3940
dne 3941
mp 3739 990 3942
intro 3943
gen 3944
mp 3734 3736 3945
intro 3946
dne 3947
mp 690 990 3948
intro 3949
subst 3709 0 5 2678 3713
mp 3695 3696 3951
intro 3952
mp 690 990 3953
intro 3954
mp 2652 3950 3955
intro 3956
dne 3957
intro 3958
gen 3959
gen 3960
intro 3961
gen 3962
mp 3679 3720 3963
mp 694 3670 3964
intro 3965
imp 507 3841
all 3967
imp 3968 89
imp 507 3969
imp 3970 89
imp 3971 89
imp 372 3972
imp 3973 89
imp 3974 3822
imp 729 373
all 3976
imp 3977 89
imp 249 3978
imp 3979 89
imp 3980 89
imp 507 3981
imp 3982 89
imp 368 3841
all 3984
imp 3985 89
imp 507 3986
imp 3987 89
imp 3988 89
imp 249 3989
imp 3990 89
imp 3983 3991
all 3992
spec 393 17 990
spec 3993 122 3994
spec 3975 1 3995
+ 137 436
= 445 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
+ 137 1228
+ 433 1087
= 4005 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3849 3974
imp 4013 4014
+ 433 1348
+ 122 1103
= 4016 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 507 3870
all 4025
imp 4026 89
imp 729 4027
imp 4028 89
imp 4029 89
imp 372 4030
imp 4031 89
imp 4032 3878
imp 4024 4033
all 4034
* 958 5
+ 137 4036
+ 122 1326
= 4037 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 372 3908
all 4046
imp 4047 89
imp 1015 4048
imp 4049 89
imp 4050 89
imp 368 4051
imp 4052 89
imp 4053 3916
imp 4045 4054
all 4055
all 4056
spec 529 122 990
spec 4057 5 4058
spec 4035 17 4059
spec 4015 1 4060
imp 2205 310
+ 436 5
= 4063 137
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 603 4068
imp 4069 89
imp 1159 4070
imp 4071 89
imp 4062 4072
imp 4073 89
+ 17 1228
= 4075 4006
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4074 4082
imp 334 2233
= 345 433
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 344 4089
imp 4090 89
imp 340 4091
imp 4092 89
imp 4084 4093
imp 4094 89
+ 725 316
= 417 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4095 4103
all 4104
spec 645 17 990
spec 4105 122 4106
spec 4083 5 4107
mp 669 4108 990
mp 4004 4061 4109
mp 524 4110 990
mp 516 3996 4111
intro 4112
intro 4113
gen 4114
gen 4115
gen 4116
gen 4117
mp 683 3966 4118
intro 4119
imp 309 201
= 2734 137
imp 4122 89
imp 535 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 315 4128
imp 4129 89
imp 4121 4130
imp 4131 89
imp 4132 89
all 4133
= 295 433
imp 4135 89
imp 294 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 340 4141
imp 4142 89
imp 554 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
spec 562 17 990
spec 4148 5 4149
+ 433 469
= 468 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
spec 4156 1 990
+ 5 70
+ 122 2800
= 4160 4161
spec 637 0 990
= 417 1
+ 158 17
= 4165 1
* 122 0
+ 137 4167
= 1 4168
= 4168 1
+ 122 0
add0 122
law 4172
= 4168 138
refl 4161
law 4175
subst 4174 2800 0 2802 4176
subst 4170 4171 122 4173 4177
subst 4169 4161 122 4178 4176
= 5 122
imp 309 4180
= 179 122
imp 4182 89
all 4183
imp 4184 89
+ 316 17
= 4186 137
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 315 4193
imp 4194 89
imp 4181 4195
imp 4196 89
imp 647 334
= 157 433
imp 4199 89
imp 603 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 653 4205
imp 4206 89
imp 4198 4207
imp 4208 89
imp 647 2233
+ 469 5
= 4211 433
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 535 4216
imp 4217 89
imp 653 4218
imp 4219 89
imp 4210 4220
imp 4221 89
imp 4222 4122
imp 4209 4223
imp 2205 334
= 7 725
imp 4226 89
all 4227
imp 4228 89
= 2896 725
imp 4230 89
imp 4229 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 1159 4236
imp 4237 89
imp 4225 4238
imp 4239 89
= 1 433
imp 2205 4241
= 4063 725
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 603 4247
imp 4248 89
imp 1159 4249
imp 4250 89
imp 4242 4251
imp 4252 89
imp 4253 605
imp 4240 4254
all 4255
= 537 959
imp 4257 89
imp 535 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 315 4263
imp 4264 89
imp 531 4265
imp 4266 89
= 1 725
imp 309 4268
= 317 959
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 294 4274
imp 4275 89
imp 315 4276
imp 4277 89
imp 4269 4278
imp 4279 89
= 295 725
imp 4280 4281
imp 4267 4282
all 4283
all 4284
spec 633 122 990
spec 4285 17 4286
spec 4256 1 4287
spec 4224 5 4288
mp 4132 4289 990
mp 4197 4290 990
subst 4166 122 4161 4179 4291
+ 1565 5
= 1 4165
= 4165 42
refl 345
law 4296
subst 4295 70 1565 3088 4297
subst 4294 345 4293 4298 4297
+ 5 1565
= 25 42
spec 15 5 990
spec 4301 1565 4302
= 417 25
refl 4160
law 4305
subst 4304 70 1565 3088 4306
subst 4164 4300 4293 4303 4307
subst 4164 4293 345 4299 4308
subst 4164 345 4161 4292 4309
mp 4162 4163 4310
intro 4311
mp 639 4159 4312
intro 4313
mp 4158 990 4314
intro 4315
gen 4316
mp 4134 4150 4317
intro 4318
dne 4319
intro 4320
gen 4321
gen 4322
gen 4323
mp 646 4120 4324
intro 4325
imp 647 309
+ 594 1
= 4328 433
imp 4329 89
imp 603 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 653 4335
imp 4336 89
imp 4327 4337
imp 4338 89
imp 4222 541
imp 4339 4340
imp 653 4341
imp 4253 608
imp 4240 4343
imp 1159 4344
all 4345
imp 4281 89
imp 294 4347
imp 4348 89
imp 4280 4349
imp 4267 4350
imp 315 4351
all 4352
all 4353
spec 627 122 990
spec 4354 17 4355
spec 4346 5 4356
spec 4342 1 4357
mp 315 4358 3803
mp 548 4359 990
mp 328 4360 990
mp 296 990 990
intro 4362
intro 4363
mp 298 4361 4364
intro 4365
dne 4366
mp 296 990 4367
intro 4368
+ 536 5
= 4370 1
mp 311 990 990
intro 4372
intro 4373
mp 327 990 4374
intro 4375
dne 4376
mp 309 4377 990
spec 3 1 990
= 4370 13
= 536 1
spec 49 5 990
= 536 1565
subst 4383 17 0 990 2991
subst 4381 2718 0 4382 4384
refl 295
law 4386
subst 4380 69 0 4385 4387
subst 4371 2 1 4379 4388
subst 4371 1 122 4378 4389
mp 296 990 4390
intro 4391
mp 711 4369 4392
intro 4393
dne 4394
intro 4395
intro 4396
gen 4397
gen 4398
gen 4399
gen 4400
mp 634 4326 4401
intro 4402
mp 545 990 990
intro 4404
intro 4405
mp 547 990 4406
intro 4407
dne 4408
mp 315 4409 990
= 4370 137
imp 4411 89
imp 657 4412
imp 4413 89
= 658 433
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 657 4419
imp 4420 89
imp 593 4416
imp 4422 89
+ 923 1
= 4424 725
imp 4425 89
imp 4229 4426
imp 4427 89
= 122 1
imp 648 89
imp 4429 4430
= 179 433
imp 4432 89
all 4433
imp 4434 89
+ 594 5
= 4436 433
imp 4437 89
imp 4435 4438
imp 4439 89
= 589 725
imp 4441 89
all 4442
imp 4443 89
+ 923 17
= 4445 725
imp 4446 89
imp 4444 4447
imp 4448 89
+ 434 1
= 4450 725
imp 4451 89
imp 4229 4452
imp 4453 89
= 137 5
imp 4455 611
imp 4456 89
imp 4454 4457
imp 4449 4458
= 568 959
imp 4460 89
all 4461
imp 4462 89
+ 949 122
= 4464 959
imp 4465 89
imp 4463 4466
imp 4467 89
= 7 959
imp 4469 89
all 4470
imp 4471 89
+ 1228 1
= 4473 959
imp 4474 89
imp 4472 4475
imp 4476 89
= 433 5
imp 4429 89
imp 4478 4479
imp 4480 89
imp 4477 4481
imp 4468 4482
all 4483
= 589 958
imp 4485 89
all 4486
imp 4487 89
+ 976 17
= 4489 958
imp 4490 89
imp 4488 4491
imp 4492 89
= 7 958
imp 4494 89
all 4495
imp 4496 89
+ 1348 1
= 4498 958
imp 4499 89
imp 4497 4500
imp 4501 89
= 725 5
imp 4503 611
imp 4504 89
imp 4502 4505
imp 4493 4506
all 4507
all 4508
= 589 952
imp 4510 89
all 4511
imp 4512 89
* 958 122
+ 4514 17
= 4515 952
imp 4516 89
imp 4513 4517
imp 4518 89
= 7 952
imp 4520 89
all 4521
imp 4522 89
+ 4036 1
= 4524 952
imp 4525 89
imp 4523 4526
imp 4527 89
imp 4528 613
imp 4519 4529
all 4530
all 4531
all 4532
= 595 951
imp 4534 89
imp 593 4535
imp 4536 89
= 604 951
imp 4538 89
imp 603 4539
imp 4540 89
imp 4541 613
imp 4537 4542
all 4543
all 4544
all 4545
all 4546
spec 620 433 990
spec 4547 137 4548
spec 4533 122 4549
spec 4509 5 4550
spec 4484 1 4551
spec 4459 17 4552
mp 4440 4553 990
mp 4423 4554 990
mp 648 990 990
intro 4556
intro 4557
mp 4431 4555 4558
intro 4559
dne 4560
subst 4428 5 17 4561 990
intro 4562
mp 593 990 990
mp 4415 4564 990
intro 4565
mp 4423 4563 4566
mp 599 990 4567
intro 4568
gen 4569
mp 4417 990 4570
intro 4571
dne 4572
intro 4573
mp 4418 990 990
intro 4575
intro 4576
mp 4420 990 4577
intro 4578
dne 4579
mp 4418 4574 4580
intro 4581
mp 657 990 990
intro 4583
intro 4584
mp 4420 990 4585
intro 4586
dne 4587
mp 657 4582 4588
intro 4589
imp 647 3852
imp 653 4421
imp 4592 89
imp 4591 4593
mp 4592 990 990
intro 4595
intro 4596
mp 4594 990 4597
intro 4598
dne 4599
mp 653 4600 990
mp 4421 4590 4601
intro 4602
mp 538 990 990
intro 4604
intro 4605
mp 540 990 4606
intro 4607
dne 4608
mp 538 4603 4609
intro 4610
mp 535 990 990
intro 4612
intro 4613
mp 540 990 4614
intro 4615
dne 4616
mp 535 4611 4617
intro 4618
mp 541 4619 990
mp 4414 990 4620
intro 4621
gen 4622
mp 543 4410 4623
intro 4624
dne 4625
intro 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
mp 628 4403 4633
intro 4634
= 433 203
imp 4636 89
all 4637
spec 265 137 990
= 260 272
imp 4640 89
all 4641
imp 4642 89
= 260 567
imp 4644 89
all 4645
imp 4646 89
= 568 5
imp 4648 89
all 4649
imp 4650 89
imp 4651 264
imp 4647 4652
imp 118 264
imp 340 4654
all 4655
spec 135 51 990
spec 4656 178 4657
spec 4653 137 4658
imp 112 270
spec 185 0 990
spec 4660 17 4661
mp 3796 4662 3798
mp 4643 4659 4663
intro 4564
intro 4665
mp 598 990 4666
intro 4667
dne 4668
mp 593 4664 4669
mp 1159 4639 4670
= 137 17
imp 609 89
imp 4672 4673
imp 4674 89
= 568 6
imp 4676 89
all 4677
imp 4678 89
* 203 137
+ 4680 122
= 4681 725
imp 4682 89
imp 4679 4683
imp 4684 89
* 203 17
+ 4686 5
= 4687 725
imp 4688 89
imp 183 4689
imp 4690 89
= 123 433
imp 4692 89
all 4693
imp 4694 89
+ 725 1
= 4696 5
imp 4697 89
all 4698
imp 4699 89
= 8 725
imp 4701 89
all 4702
imp 4703 89
= 433 1
imp 4704 4705
imp 4700 4706
spec 224 137 990
spec 4707 17 4708
= 589 178
imp 4710 89
all 4711
imp 4712 89
* 6 122
+ 4714 17
= 4715 959
+ 58 137
= 4717 959
imp 4718 3745
imp 4716 4719
imp 4713 4720
= 568 272
imp 4722 89
all 4723
imp 4724 89
* 178 5
+ 4726 122
= 4727 958
* 178 1
+ 4729 433
= 4730 958
imp 4731 214
imp 4728 4732
imp 4725 4733
all 4734
+ 569 1
= 4736 567
imp 4737 89
all 4738
imp 4739 89
* 272 5
+ 4741 137
= 4742 952
+ 277 17
= 4744 952
imp 4745 214
imp 4743 4746
imp 4740 4747
all 4748
all 4749
= 575 951
= 578 951
imp 4752 214
imp 4751 4753
imp 573 4754
all 4755
all 4756
all 4757
= 575 965
= 578 965
imp 4760 214
imp 4759 4761
imp 573 4762
all 4763
all 4764
all 4765
all 4766
spec 587 725 990
spec 4767 1 4768
spec 4758 5 4769
spec 4750 122 4770
spec 4735 17 4771
spec 4721 137 4772
mp 183 4773 990
mp 4688 4774 990
mp 4682 4775 990
mp 2895 4709 4776
= 4736 178
imp 4778 89
all 4779
imp 4780 89
* 6 433
+ 4782 137
= 4783 959
+ 58 17
= 4785 959
imp 4786 4704
imp 4784 4787
imp 4781 4788
s 725
+ 4790 1
= 4791 272
imp 4792 89
all 4793
imp 4794 89
+ 4726 433
= 4796 958
+ 4729 122
= 4798 958
imp 4799 214
imp 4797 4800
imp 4795 4801
all 4802
s 959
+ 4804 1
= 4805 567
imp 4806 89
all 4807
imp 4808 89
+ 4741 725
= 4810 952
imp 4811 4746
imp 4809 4812
all 4813
all 4814
spec 4758 122 4769
spec 4815 5 4816
spec 4803 137 4817
spec 4789 17 4818
mp 4679 4819 990
mp 4682 4820 990
mp 4688 4821 990
mp 4695 4777 4822
mp 4672 990 4823
+ 4680 5
= 4681 4825
+ 1 137
= 4827 42
imp 4828 4672
+ 1 433
= 4830 13
imp 4831 4478
all 4832
spec 46 122 990
spec 4833 5 4834
spec 4829 4680 4835
= 4783 1
= 959 1
= 4715 4785
refl 137
law 4840
subst 4241 137 17 4823 4841
refl 4687
law 4843
subst 4839 17 137 4842 4844
= 1 4715
subst 4846 4687 725 990 4844
subst 4838 4687 4825 4845 4847
subst 4837 725 4825 4848 990
mp 4826 4836 4849
mp 609 4824 4850
intro 4851
intro 4852
mp 4688 990 990
intro 4854
intro 4855
mp 4690 990 4856
intro 4857
dne 4858
mp 4688 4853 4859
intro 4860
mp 183 990 990
intro 4862
intro 4863
mp 4690 990 4864
intro 4865
dne 4866
mp 183 4861 4867
intro 4868
+ 2981 17
= 4870 959
imp 4871 89
imp 3778 4872
imp 4873 89
subst 4874 433 203 990 990
mp 4691 4869 4875
intro 4876
mp 4682 990 990
intro 4878
intro 4879
mp 4684 990 4880
intro 4881
dne 4882
mp 4682 4877 4883
intro 4884
mp 4679 990 990
intro 4886
intro 4887
mp 4684 990 4888
intro 4889
dne 4890
mp 4679 4885 4891
intro 4892
= 4736 5
imp 4894 89
all 4895
imp 4896 89
+ 1141 137
= 4898 959
imp 4899 89
imp 4897 4900
imp 4901 89
subst 4902 433 203 990 990
mp 4685 4893 4903
mp 4675 990 4904
intro 4905
gen 4906
mp 4638 4671 4907
intro 4908
dne 4909
intro 4910
intro 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
mp 621 4635 4918
intro 4919
* 569 17
+ 4921 137
s 4922
+ 4923 1
= 4924 4922
imp 4925 89
all 4926
imp 4927 89
spec 191 575 990
* 569 5
+ 4930 122
+ 4931 1
= 4932 4922
imp 4933 89
all 4934
imp 4935 89
= 4924 4931
imp 4937 89
all 4938
imp 4939 89
* 4790 122
+ 4941 433
s 4942
+ 4943 1
* 4790 17
+ 4945 137
= 4944 4946
imp 4947 89
all 4948
imp 4949 89
+ 4946 1
= 4951 5
imp 4952 89
all 4953
imp 4954 89
= 4944 5
imp 4956 89
all 4957
imp 4958 89
imp 4955 4959
imp 4950 4960
* 4804 137
+ 4962 725
s 4963
+ 4964 1
= 4965 17
imp 4966 89
all 4967
imp 4968 89
= 4965 5
imp 4970 89
all 4971
imp 4972 89
imp 118 4973
imp 4969 4974
all 4975
s 575
spec 135 4977 990
spec 4976 578 4978
spec 4961 575 4979
+ 4921 569
+ 4981 1
= 4982 4931
imp 4983 89
all 4984
imp 4985 89
= 4924 4981
imp 4987 89
all 4988
imp 4989 89
+ 4941 4790
= 4944 4991
imp 4992 89
all 4993
imp 4994 89
+ 4991 1
= 4996 5
imp 4997 89
all 4998
imp 4999 89
imp 5000 4959
imp 4995 5001
+ 574 567
spec 4976 5003 4978
spec 5002 578 5004
+ 4921 567
+ 5006 1
= 5007 4981
imp 5008 89
all 5009
imp 5010 89
= 4924 5006
imp 5012 89
all 5013
imp 5014 89
+ 4941 569
= 4944 5016
imp 5017 89
all 5018
imp 5019 89
+ 5016 1
= 5021 5
imp 5022 89
all 5023
imp 5024 89
imp 5025 4959
imp 5020 5026
+ 574 272
spec 4976 5028 4978
spec 5027 5003 5029
= 4977 5028
= 4923 1
imp 5032 4959
spec 120 4977 990
spec 5033 5028 5034
= 1 5006
addS 574 122
law 5037
refl 5028
law 5039
subst 5036 5028 4977 5038 5040
mp 5031 5035 5041
mp 5015 5030 5042
+ 4921 1
= 5044 4921
imp 5045 89
all 5046
imp 5047 89
+ 4941 1
= 5049 4941
imp 5050 89
all 5051
imp 5052 89
+ 4941 5
= 5021 5054
imp 5055 89
all 5056
imp 5057 89
imp 4897 5058
imp 5053 5059
+ 4962 1
= 5061 4962
imp 5062 89
all 5063
imp 5064 89
+ 4962 17
+ 5066 1
+ 4962 5
= 5067 5068
imp 5069 89
all 5070
imp 5071 89
imp 118 5072
imp 5065 5073
all 5074
s 958
* 5076 433
+ 5077 1
= 5078 122
imp 5079 89
all 5080
imp 5081 89
+ 5077 17
+ 5083 1
= 5084 145
imp 5085 89
all 5086
imp 5087 89
imp 118 5088
imp 5082 5089
all 5090
all 5091
spec 154 574 990
spec 5092 574 5093
spec 5075 272 5094
spec 5060 567 5095
spec 107 574 990
mp 5048 5096 5097
mp 573 5098 990
mp 5011 5043 5099
mp 4990 5005 5100
+ 4930 1
= 5102 4931
imp 5103 89
all 5104
imp 5105 89
= 4982 4930
imp 5107 89
all 5108
imp 5109 89
= 4996 4945
imp 5111 89
all 5112
imp 5113 89
+ 4945 1
= 5115 5
imp 5116 89
all 5117
imp 5118 89
imp 5119 5000
imp 5114 5120
+ 4962 4804
+ 5122 1
= 5123 17
imp 5124 89
all 5125
imp 5126 89
= 5123 5
imp 5128 89
all 5129
imp 5130 89
imp 118 5131
imp 5127 5132
all 5133
spec 135 5003 990
spec 5134 577 5135
spec 5121 578 5136
* 569 178
+ 5138 1
= 5139 4930
imp 5140 89
all 5141
imp 5142 89
= 4982 5138
imp 5144 89
all 5145
imp 5146 89
* 4790 272
= 4996 5148
imp 5149 89
all 5150
imp 5151 89
+ 5148 1
= 5153 5
imp 5154 89
all 5155
imp 5156 89
imp 5157 5000
imp 5152 5158
* 567 6
spec 5134 5160 5135
spec 5159 577 5161
= 5003 5160
= 4981 1
imp 5164 5000
spec 120 5003 990
spec 5165 5160 5166
= 1 5138
mulS 567 5
law 5169
refl 5160
law 5171
subst 5168 5160 5003 5170 5172
mp 5163 5167 5173
mp 5147 5162 5174
= 4736 569
imp 5176 89
all 5177
imp 5178 89
= 4791 4790
imp 5180 89
all 5181
imp 5182 89
* 4790 5
= 5153 5184
imp 5185 89
all 5186
imp 5187 89
imp 3778 5188
imp 5183 5189
= 4805 4804
imp 5191 89
all 5192
imp 5193 89
* 4804 17
+ 5195 1
* 4804 5
= 5196 5197
imp 5198 89
all 5199
imp 5200 89
imp 118 5201
imp 5194 5202
all 5203
+ 5076 1
= 5205 122
imp 5206 89
all 5207
imp 5208 89
* 5076 17
+ 5210 1
= 5211 158
imp 5212 89
all 5213
imp 5214 89
imp 118 5215
imp 5209 5216
all 5217
all 5218
spec 167 567 990
spec 5219 567 5220
spec 5204 6 5221
spec 5190 1 5222
spec 107 567 990
mp 5179 5223 5224
mp 196 5225 990
mp 5143 5175 5226
mp 5110 5137 5227
= 578 578
spec 5104 17 990
refl 578
law 5231
mp 5229 5230 5232
intro 5233
mp 5106 5228 5234
mp 4986 5101 5235
mp 4940 4980 5236
= 578 575
= 4931 1
imp 5239 4955
spec 120 578 990
spec 5240 575 5241
= 1 4922
refl 575
law 5244
subst 5243 575 433 990 5245
subst 5239 433 575 5246 990
mp 5238 5242 5247
mp 4936 5237 5248
mp 4928 4929 5249
intro 5250
imp 214 89
spec 565 1 990
spec 564 5 5253
mp 5252 5254 990
mp 196 5251 5255
intro 5256
dne 5257
intro 5258
intro 5259
intro 5260
gen 5261
gen 5262
gen 5263
gen 5264
gen 5265
gen 5266
mp 588 4920 5267
intro 5268
imp 2675 89
spec 220 1 990
spec 219 5 5271
imp 131 89
imp 5273 2656
spec 216 5 990
spec 5274 1 5275
mp 210 5276 990
mp 214 5272 5277
spec 2857 1 2858
subst 2675 1 5 990 2690
mp 114 5279 5280
mp 118 990 5281
intro 5282
mp 5270 5278 5283
intro 5284
gen 5285
gen 5286
mp 566 5269 5287
intro 5288
= 295 137
imp 5290 89
imp 294 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 264 5299
spec 307 5 990
spec 5300 1 5301
mp 264 5302 2790
imp 4134 89
imp 647 201
imp 608 89
all 5306
imp 5307 89
imp 653 5308
imp 5309 89
imp 5305 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
spec 5313 5 990
imp 541 4339
imp 608 4240
all 5318
imp 4349 4267
all 5320
all 5321
spec 552 122 990
spec 5322 17 5323
spec 5319 5 5324
spec 5317 1 5325
mp 299 5326 990
mp 548 5316 5327
intro 5328
mp 5315 990 5329
intro 5330
gen 5331
mp 301 990 5332
intro 5333
dne 5334
mp 5304 990 5335
intro 5336
gen 5337
mp 304 5303 5338
intro 5339
dne 5340
mp 561 990 5341
intro 5342
= 0 0
imp 201 5344
* 5 0
+ 5346 1
= 5347 17
imp 5348 89
imp 344 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 264 5354
imp 5355 89
imp 5345 5356
imp 5357 89
spec 559 0 990
intro 2786
mp 5345 990 5360
spec 2229 1 2230
mp 264 5362 990
mp 2227 5363 2699
intro 5364
dne 5365
intro 5366
mp 5355 5361 5367
intro 5368
mp 5358 5359 5369
intro 5370
mp 561 990 5371
intro 5372
mp 202 5343 5373
intro 5374
dne 5375
gen 5376
gen 5377
mp 563 5289 5378
intro 5379
spec 2229 17 2230
= 260 178
imp 5382 89
all 5383
imp 5384 89
imp 196 264
imp 5385 5386
spec 4656 203 4657
spec 5387 17 5388
spec 4660 1 4661
mp 112 5390 2783
mp 270 5389 5391
mp 298 990 3807
intro 5393
dne 5394
mp 294 5392 5395
mp 315 5381 5396
refl 17
law 5398
subst 310 17 0 990 5399
mp 3791 5397 5400
intro 5401
dne 5402
intro 5403
mp 531 990 5404
spec 542 1 990
mp 299 5406 990
intro 5407
intro 5408
mp 545 5405 5409
intro 5410
intro 5411
gen 5412
gen 5413
gen 5414
gen 5415
mp 553 5380 5416
intro 5417
+ 122 69
+ 0 70
= 5419 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
spec 431 1 990
spec 430 5 5428
+ 137 69
= 5430 5420
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
+ 137 70
= 5419 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
+ 137 158
+ 433 316
= 5446 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
+ 433 158
+ 17 316
= 5455 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 5446 5456
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5463 5470
imp 5454 5471
+ 433 467
= 5473 479
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
= 5473 470
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 477 5487
imp 5480 5488
all 5489
spec 465 1 990
spec 464 5 5491
spec 5490 17 5492
spec 5472 0 5493
+ 122 70
= 5430 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 417 5447
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5463 5509
spec 489 1 990
spec 488 17 5511
spec 5510 5 5512
+ 433 1228
+ 17 1087
= 5514 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 5463
imp 2931 5523
= 316 725
imp 5525 89
all 5526
imp 5527 89
+ 122 1348
+ 17 1103
= 5529 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 477
imp 5528 5538
all 5539
spec 499 1 990
spec 498 122 5541
spec 5540 17 5542
spec 5524 5 5543
mp 513 990 990
intro 5545
intro 5546
mp 515 990 5547
intro 5548
dne 5549
mp 372 990 990
intro 5551
intro 5552
mp 512 5550 5553
intro 5554
dne 5555
mp 372 5544 5556
mp 444 5557 990
mp 5502 5513 5558
mp 5445 5494 5559
spec 502 1 990
spec 501 17 5561
mp 368 990 990
intro 5563
intro 5564
mp 515 990 5565
intro 5566
dne 5567
mp 368 5562 5568
mp 5437 5560 5569
mp 5427 5429 5570
mp 249 990 5571
mp 372 990 5556
imp 729 368
imp 507 5574
all 5575
imp 5576 89
imp 2931 5577
imp 5578 89
imp 5579 89
imp 870 5580
mp 5579 990 990
intro 5582
intro 5583
mp 5581 990 5584
intro 5585
dne 5586
mp 5576 990 990
intro 5588
intro 5589
mp 5578 5587 5590
intro 5591
dne 5592
spec 5575 1 5593
+ 433 69
= 5595 5420
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
spec 430 122 5428
= 5595 5438
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
+ 725 158
= 5611 5447
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
= 5611 5456
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5463 5625
imp 5618 5626
+ 959 467
= 5628 479
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 5628 470
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 477 5642
imp 5635 5643
all 5644
spec 464 122 5491
spec 5645 17 5646
spec 5627 0 5647
+ 433 70
= 5430 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
spec 5510 122 5512
= 4016 5530
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 5463
imp 2607 5665
+ 122 4036
+ 17 1326
= 5667 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 477
imp 2539 5676
all 5677
spec 498 137 5541
spec 5678 17 5679
spec 5666 122 5680
mp 507 5681 990
+ 137 1087
= 5514 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
+ 725 1348
= 5691 5530
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
+ 17 1348
+ 725 1103
= 5699 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5698 5707
+ 17 4036
= 5709 4038
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5675 5716
all 5717
spec 489 137 990
spec 5718 122 5719
spec 5708 17 5720
mp 5690 5721 990
mp 4013 5682 5722
mp 5656 5657 5723
mp 5610 5648 5724
mp 368 5562 990
mp 5437 5725 5726
mp 5602 5603 5727
mp 372 5594 5728
mp 507 5729 990
intro 5730
intro 5731
gen 5732
mp 518 5573 5733
intro 5734
mp 521 5572 5735
intro 5736
intro 5737
intro 5738
gen 5739
gen 5740
gen 5741
gen 5742
mp 530 5418 5743
intro 5744
+ 0 469
= 468 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
+ 17 4167
= 5754 418
imp 5755 89
all 5756
imp 5757 89
spec 5751 0 990
+ 5 2800
= 5760 5420
spec 5756 1 990
= 5754 1
+ 0 158
= 1 5764
= 5764 1
+ 0 1565
spec 3 1565 990
= 5764 2
refl 5420
law 5770
subst 5769 70 1565 3088 5771
subst 5766 5767 1565 5768 5772
subst 5765 5420 1565 5773 5771
subst 2793 1565 5420 5774 3088
subst 610 70 5420 5775 2809
+ 5 0
add0 5
law 5778
= 5754 25
refl 5760
law 5781
subst 5780 2800 0 2802 5782
subst 5763 5777 5 5779 5783
subst 5763 5 5420 5776 5784
mp 5761 5762 5785
intro 5786
mp 5758 5759 5787
intro 5788
mp 5753 990 5789
intro 5790
gen 5791
mp 428 990 5792
intro 5793
dne 5794
intro 5795
gen 5796
gen 5797
mp 503 5745 5798
intro 5799
+ 122 1087
= 4005 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 137 1103
= 4016 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
+ 725 4036
+ 433 1326
= 5817 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
* 959 536
+ 433 5826
= 5827 5809
imp 5828 89
all 5829
imp 5830 89
spec 5823 69 990
* 725 69
+ 137 5833
* 725 70
+ 122 5835
= 5834 5836
spec 5829 70 990
= 5827 1
* 1695 5
+ 137 5840
* 2352 17
+ 433 5842
= 5843 1
+ 433 1695
= 5845 1
= 4005 1
+ 122 2215
* 2352 5
+ 137 5849
= 5850 1
+ 1677 122
* 959 158
+ 137 5853
= 1 5854
= 5854 1
+ 122 1677
= 138 4827
spec 15 122 990
spec 5858 1677 5859
= 5854 138
= 5853 1
* 725 1565
* 959 891
= 5864 1
* 1 1695
* 5 2352
= 5867 59
* 1 959
= 1103 5869
spec 66 725 990
spec 5870 17 5871
refl 5866
law 5873
subst 5868 1695 1643 5872 5874
* 1125 17
* 5 959
* 5877 1
* 5 1103
= 5878 5879
spec 85 725 1558
spec 5880 17 5881
* 1087 17
* 1348 122
= 5884 2981
spec 5870 1 5871
refl 5883
law 5887
subst 5885 1087 1125 5886 5888
= 1 5884
* 4036 1
* 958 59
= 5891 5892
all 5893
spec 86 725 990
spec 5894 1 5895
spec 1717 17 5896
subst 5890 5883 5863 5897 5888
subst 5865 5883 5876 5889 5898
subst 5865 5876 5866 5882 5899
subst 5865 5866 1677 5875 5900
= 5853 1103
refl 5835
law 5903
subst 5902 70 1565 3088 5904
subst 5862 5863 1677 5901 5905
refl 5836
law 5907
subst 5861 5835 1677 5906 5908
subst 5856 5857 5852 5860 5909
subst 5855 5836 5852 5910 5908
= 5850 138
= 5849 1
* 1643 1
* 122 959
* 5915 5
= 5916 1
* 17 1125
* 122 5877
= 5919 1
* 1565 725
spec 3558 725 3559
* 70 725
* 158 959
= 5924 5869
refl 5923
law 5926
subst 5925 70 1565 3088 5927
= 1 5924
spec 1575 725 3567
subst 5929 5923 5918 5930 5927
subst 5920 5923 5921 5928 5931
subst 5920 5921 1677 5922 5932
* 17 1087
* 122 1348
= 5935 316
refl 5934
law 5937
subst 5936 1087 1125 5886 5938
* 5915 1
* 122 1103
= 5940 5941
spec 1808 725 1809
spec 5942 1 5943
subst 5917 5934 5918 5939 5944
subst 5917 5918 1677 5933 5945
= 5849 64
refl 2215
law 5948
subst 5947 1695 1643 5872 5949
subst 5913 5914 1677 5946 5950
refl 5848
law 5952
subst 5912 2215 1677 5951 5953
subst 5851 5857 5852 5860 5954
subst 5851 5852 5836 5911 5955
+ 137 64
= 4005 5957
= 1 2352
refl 1695
law 5960
subst 5959 1695 433 990 5961
refl 437
law 5963
subst 5958 433 1695 5962 5964
subst 5847 5848 5836 5956 5965
subst 5846 437 5836 5966 990
+ 433 1565
= 5843 5968
refl 5841
law 5970
subst 5969 1695 433 990 5971
subst 5844 435 5836 5967 5972
+ 1644 137
= 1 5843
+ 137 1644
= 2757 4830
spec 15 137 990
spec 5977 1644 5978
= 5843 2757
= 5842 1
* 1643 5
* 5915 17
= 5983 1
* 17 1452
* 122 2519
= 5986 1
* 884 725
= 2455 3572
spec 1576 17 1577
spec 5989 725 5990
* 69 725
* 536 959
= 5993 5869
refl 5992
law 5995
subst 5994 69 884 2984 5996
= 1 5993
= 702 3513
spec 1808 5 1809
spec 5999 725 6000
subst 5998 5992 5985 6001 5996
subst 5987 5992 5988 5997 6002
subst 5987 5988 1644 5991 6003
* 17 1228
* 959 17
* 122 6006
= 6007 316
spec 5870 5 5871
refl 6005
law 6010
subst 6008 1228 1452 6009 6011
spec 5942 5 5943
subst 5984 6005 5985 6012 6013
subst 5984 5985 1644 6004 6014
= 5842 1565
refl 5840
law 6017
subst 6016 1695 1643 5872 6018
subst 5981 5982 1644 6015 6019
subst 5980 5840 1644 6020 5971
subst 5844 5976 5974 5979 6021
subst 5975 5841 5974 6022 5971
= 5827 2757
= 5826 1
* 959 749
= 6026 1
* 17 2352
= 6028 70
refl 1696
law 6030
subst 6029 1695 1643 5872 6031
* 1452 17
* 2519 1
* 17 1103
= 6034 6035
spec 1576 725 1577
spec 6036 17 6037
* 6006 122
= 6039 2981
refl 1709
law 6041
subst 6040 1228 1452 6009 6042
= 1 6039
* 6006 1
* 959 70
= 6045 6046
spec 5894 5 5895
spec 6047 17 6048
subst 6044 1709 1690 6049 6042
subst 6027 1709 6033 6043 6050
subst 6027 6033 1696 6038 6051
subst 6027 1696 1644 6032 6052
= 5826 1103
refl 5833
law 6055
subst 6054 69 884 2984 6056
subst 6025 1690 1644 6053 6057
refl 5834
law 6059
subst 6024 5833 1644 6058 6060
subst 5839 5976 5974 5979 6061
subst 5839 5974 5841 6023 6062
subst 5839 5841 5836 5973 6063
mp 5837 5838 6064
intro 6065
mp 5831 5832 6066
intro 6067
mp 5825 990 6068
intro 6069
gen 6070
mp 440 990 6071
intro 6072
dne 6073
mp 5816 990 6074
intro 6075
gen 6076
mp 443 990 6077
intro 6078
dne 6079
mp 5808 990 6080
intro 6081
gen 6082
mp 493 990 6083
intro 6084
dne 6085
intro 6086
intro 6087
gen 6088
gen 6089
gen 6090
gen 6091
mp 500 5800 6092
intro 6093
spec 4011 1 990
= 470 468
spec 3999 5 990
+ 137 1139
= 1 6098
refl 468
law 6100
subst 6099 468 470 990 6101
mp 6096 6097 6102
intro 6103
mp 4001 6095 6104
intro 6105
mp 4013 990 6106
intro 6107
gen 6108
mp 473 990 6109
intro 6110
dne 6111
mp 4004 990 6112
intro 6113
gen 6114
mp 476 990 6115
intro 6116
dne 6117
intro 6118
gen 6119
gen 6120
gen 6121
mp 490 6094 6122
intro 6123
= 5514 5801
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
= 5691 5809
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
+ 959 4036
= 6139 5818
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
* 952 5
+ 958 6147
* 952 1
+ 725 6149
= 6148 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
* 958 143
+ 959 6158
= 6159 5818
imp 6160 89
all 6161
imp 6162 89
spec 6155 145 990
* 959 145
+ 725 6165
* 959 25
+ 137 6167
= 6166 6168
spec 6161 25 990
= 6159 1
+ 725 2352
+ 6172 1348
+ 959 1037
* 958 17
+ 6174 6175
= 6176 1
+ 433 6006
+ 6178 1348
+ 725 4514
+ 6180 6175
= 6181 1
+ 4016 6006
+ 725 6175
+ 6184 4514
= 6185 1
+ 5809 6006
+ 433 4036
+ 6188 4514
= 6189 1
+ 2519 137
+ 5869 6191
* 958 145
+ 433 6193
= 1 6194
= 6194 1
+ 5869 2519
+ 137 6197
* 5 958
* 122 958
+ 6199 6200
+ 433 6201
= 6202 1
+ 137 2519
+ 5869 6204
+ 433 6200
+ 6199 6206
+ 6199 1
= 6207 6208
spec 5977 2519 5978
refl 6205
law 6211
subst 6209 6204 6191 6210 6212
+ 433 6208
+ 6199 2757
= 6214 6215
+ 725 8
+ 5 4696
= 6217 6218
all 6219
spec 34 137 990
spec 6220 5869 6221
spec 6216 2519 6222
subst 6203 6205 6192 6213 6223
= 6194 2757
= 6193 1
* 959 42
+ 5 122
* 958 6228
= 6229 1
+ 1103 6006
+ 4036 4514
= 6232 1
+ 5869 6006
+ 6199 4514
= 6235 6208
* 1 958
= 1326 6237
spec 66 959 990
spec 6238 17 6239
refl 6234
law 6241
subst 6236 6006 2519 6240 6242
+ 1 4514
= 6232 6244
spec 6238 1 6239
refl 6231
law 6247
subst 6245 1103 5869 6246 6248
subst 6233 6234 6197 6243 6249
* 958 8
+ 4036 1326
= 6251 6252
* 952 8
+ 6147 6149
= 6254 6255
all 6256
spec 74 959 990
spec 6257 1 6258
spec 6253 17 6259
subst 6230 6231 6197 6250 6260
= 6193 1326
+ 1 122
= 123 6263
spec 15 17 990
spec 6264 1 6265
refl 6167
law 6267
subst 6262 25 42 6266 6268
subst 6226 6227 6197 6261 6269
refl 6168
law 6271
subst 6225 6167 6197 6270 6272
subst 6196 6198 6192 6224 6273
subst 6195 6168 6192 6274 6272
+ 5869 137
+ 6276 2519
+ 6199 433
+ 6278 6200
= 6279 1
+ 6278 1
= 6281 6215
+ 2567 5
+ 6283 1
+ 2567 8
= 6284 6285
all 6286
spec 23 5869 990
spec 6287 137 6288
spec 6282 2519 6289
subst 6280 6205 6192 6213 6290
+ 6276 6006
+ 6278 4514
= 6293 6281
refl 6292
law 6295
subst 6294 6006 2519 6240 6296
= 6189 6244
= 6188 1
+ 137 5869
spec 5977 5869 5978
= 6188 2757
refl 5809
law 6303
subst 6302 1103 5869 6246 6304
subst 6299 6300 6276 6301 6305
refl 6187
law 6307
subst 6298 5809 6276 6306 6308
subst 6190 6292 6277 6297 6309
subst 6190 6277 6192 6291 6310
subst 6190 6192 6168 6275 6311
= 6185 6244
refl 6183
law 6314
subst 6313 4016 5809 990 6315
subst 6186 6187 6168 6312 6316
+ 2519 433
+ 5877 6318
= 1 6185
+ 5877 433
+ 6321 2519
+ 2549 725
+ 6323 6200
= 6324 1
+ 433 2519
+ 5877 6326
+ 725 6200
+ 2549 6328
+ 2549 1
= 6329 6330
+ 1 725
= 4696 6332
spec 15 433 990
spec 6333 2519 6334
refl 6327
law 6336
subst 6331 6326 6318 6335 6337
+ 6323 1
+ 2549 4696
= 6339 6340
* 122 952
+ 6342 5
+ 6343 1
+ 6342 8
= 6344 6345
all 6346
spec 23 5877 990
spec 6347 433 6348
spec 6341 2519 6349
subst 6325 6327 6319 6338 6350
+ 6321 6006
+ 6323 4514
= 6353 6339
refl 6352
law 6355
subst 6354 6006 2519 6240 6356
= 6184 1
+ 433 5877
spec 6333 5877 6334
= 6184 4696
spec 6238 5 6239
refl 4016
law 6363
subst 6361 1348 5877 6362 6364
subst 6358 6359 6321 6360 6365
subst 6313 4016 6321 6366 6315
subst 6186 6352 6322 6357 6367
subst 6186 6322 6319 6351 6368
subst 6320 6183 6319 6369 6315
+ 6318 5877
+ 6200 725
+ 6372 2549
= 6373 1
+ 2519 6321
+ 6200 6330
+ 6200 1
+ 2549 6377
= 6376 6378
* 137 952
+ 6380 8
+ 6380 1
+ 5 6382
= 6381 6383
all 6384
spec 34 2519 990
spec 6385 5877 6386
spec 6379 433 6387
+ 2519 6359
+ 725 2549
+ 6200 6390
= 6391 6377
refl 6389
law 6393
subst 6392 6359 6321 6360 6394
+ 6372 1
+ 6200 4696
= 6396 6397
+ 6380 5
+ 6399 1
= 6400 6381
all 6401
spec 23 2519 990
spec 6402 433 6403
spec 6398 5877 6404
subst 6374 6389 6375 6395 6405
subst 6374 6375 6319 6388 6406
+ 6318 1348
+ 6372 6175
= 6409 6396
refl 6408
law 6411
subst 6410 1348 5877 6362 6412
+ 1 6175
= 6181 6414
= 6180 1
= 6180 4696
refl 6178
law 6418
subst 6417 6006 2519 6240 6419
subst 6416 6326 6318 6335 6420
refl 6179
law 6422
subst 6415 6178 6318 6421 6423
subst 6182 6408 6371 6413 6424
subst 6182 6371 6319 6407 6425
subst 6182 6319 6183 6370 6426
subst 6182 6183 6168 6317 6427
= 6176 6414
refl 6173
law 6430
subst 6429 6172 6178 990 6431
subst 6177 6179 6168 6428 6432
+ 5915 725
+ 5877 6434
= 1 6176
+ 6434 5877
* 137 958
+ 6438 959
+ 6439 2549
= 6440 1
+ 5877 725
+ 5915 6442
+ 6438 6330
+ 6438 1
+ 2549 6445
= 6444 6446
* 433 952
+ 6448 8
+ 6448 1
+ 5 6450
= 6449 6451
all 6452
spec 34 5915 990
spec 6453 5877 6454
spec 6447 725 6455
+ 725 5877
+ 5915 6457
+ 959 2549
+ 6438 6459
= 6460 6445
+ 959 1
+ 1 959
= 6462 6463
spec 15 725 990
spec 6464 5877 6465
refl 6458
law 6467
subst 6461 6457 6442 6466 6468
+ 6439 1
+ 6438 6462
= 6470 6471
+ 6448 5
+ 6473 1
= 6474 6449
all 6475
spec 23 5915 990
spec 6476 725 6477
spec 6472 5877 6478
subst 6441 6458 6443 6469 6479
subst 6441 6443 6435 6456 6480
+ 6434 1348
+ 6439 6175
= 6483 6470
refl 6482
law 6485
subst 6484 1348 5877 6362 6486
= 6174 1
+ 725 5915
spec 6464 5915 6465
= 6174 6462
spec 6238 122 6239
refl 6172
law 6493
subst 6491 2352 5915 6492 6494
subst 6488 6489 6434 6490 6495
subst 6429 6172 6434 6496 6431
subst 6177 6482 6437 6487 6497
subst 6177 6437 6435 6481 6498
subst 6436 6173 6435 6499 6431
+ 5877 5915
+ 725 6501
+ 2549 6438
+ 959 6503
= 6504 1
+ 5877 6489
+ 959 6438
+ 2549 6507
= 6508 6330
refl 6506
law 6510
subst 6509 6489 6434 6490 6511
+ 959 6330
+ 2549 6462
= 6513 6514
+ 958 8
+ 958 1
+ 5 6517
= 6516 6518
all 6519
spec 34 725 990
spec 6520 5877 6521
spec 6515 5915 6522
subst 6505 6506 6435 6512 6523
= 6159 6462
= 6158 1
* 959 6228
+ 17 137
* 958 6528
= 6529 1
+ 1348 2352
+ 6175 1037
= 6532 1
+ 5877 2352
+ 2549 1037
= 6535 6330
refl 6534
law 6537
subst 6536 2352 5915 6492 6538
+ 1 1037
= 6532 6540
refl 6531
law 6542
subst 6541 1348 5877 6362 6543
subst 6533 6534 6501 6539 6544
* 958 25
+ 6175 1326
= 6546 6547
spec 6257 5 6258
spec 6548 122 6549
subst 6530 6531 6501 6545 6550
= 6158 1326
spec 5858 5 5859
refl 6165
law 6554
subst 6552 145 6228 6553 6555
subst 6526 6527 6501 6551 6556
refl 6166
law 6558
subst 6525 6165 6501 6557 6559
subst 6171 6502 6435 6524 6560
subst 6171 6435 6173 6500 6561
subst 6171 6173 6168 6433 6562
mp 6169 6170 6563
intro 6564
mp 6163 6164 6565
intro 6566
mp 6157 990 6567
intro 6568
gen 6569
mp 5812 990 6570
intro 6571
dne 6572
mp 6146 990 6573
intro 6574
gen 6575
mp 5815 990 6576
intro 6577
dne 6578
mp 6138 990 6579
intro 6580
gen 6581
mp 440 990 6582
intro 6583
dne 6584
mp 6131 990 6585
intro 6586
gen 6587
mp 443 990 6588
intro 6589
dne 6590
intro 6591
intro 6592
gen 6593
gen 6594
gen 6595
gen 6596
mp 466 6124 6597
intro 6598
+ 122 156
= 469 6600
imp 6601 89
all 6602
imp 6603 89
= 469 156
imp 6605 89
all 6606
imp 6607 89
+ 137 5
= 436 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 2603
imp 2935 6614
= 1087 18
imp 6616 89
all 6617
imp 6618 89
= 1087 17
imp 6620 89
all 6621
imp 6622 89
imp 6619 6623
imp 2611 6624
all 6625
spec 415 122 990
spec 6626 17 6627
spec 6615 158 6628
= 158 158
spec 6606 5 990
refl 158
law 6632
mp 6630 6631 6633
intro 6634
mp 6608 6629 6635
= 316 417
spec 6602 1 990
= 467 1
= 1 6600
refl 417
law 6641
subst 6640 417 418 990 6642
+ 0 467
= 1 6644
= 6644 1
+ 0 2981
spec 3 2981 990
= 6644 2
refl 418
law 6650
subst 6649 316 2981 3539 6651
subst 6646 6647 2981 6648 6652
subst 6645 418 2981 6653 6651
subst 6639 2981 418 6654 3539
subst 6639 418 417 6643 6655
mp 6637 6638 6656
intro 6657
mp 6604 6636 6658
mp 494 990 6659
intro 6660
gen 6661
mp 421 990 6662
intro 6663
dne 6664
mp 398 990 6665
intro 6666
gen 6667
mp 424 990 6668
intro 6669
dne 6670
intro 6671
gen 6672
gen 6673
mp 432 6599 6674
intro 6675
+ 5 17
= 316 6677
imp 6678 89
all 6679
imp 6680 89
= 469 18
imp 6682 89
all 6683
imp 6684 89
imp 6685 2623
imp 3604 6686
= 436 18
imp 6688 89
all 6689
imp 6690 89
imp 6691 2935
imp 3263 6692
all 6693
spec 410 17 990
spec 6694 1 6695
spec 6687 5 6696
mp 406 6697 990
spec 4301 1 4302
subst 2623 8 13 6699 990
mp 6681 6698 6700
intro 6701
intro 6702
gen 6703
gen 6704
gen 6705
mp 416 6676 6706
intro 6707
+ 122 17
= 469 6709
imp 6710 89
all 6711
+ 137 122
+ 6713 1
= 6714 137
imp 6715 89
all 6716
imp 6717 89
spec 102 137 990
subst 2611 0 17 5400 6719
intro 6720
= 123 0
imp 6722 89
all 6723
imp 6724 89
spec 244 17 990
+ 122 137
+ 6727 1
+ 0 137
= 6728 6729
imp 6730 89
all 6731
imp 6732 89
+ 6609 1
+ 0 5
= 6734 6735
imp 6736 89
all 6737
imp 6738 89
= 138 0
imp 6740 89
all 6741
imp 6742 89
imp 6739 6743
+ 433 5
+ 6745 1
= 6746 18
imp 6747 89
all 6748
imp 6749 89
imp 6750 2761
all 6751
spec 176 17 990
spec 6752 0 6753
spec 6744 122 6754
= 6714 6729
imp 6756 89
all 6757
imp 6758 89
= 6728 6713
imp 6760 89
all 6761
imp 6762 89
+ 137 433
+ 6764 1
+ 433 137
= 6765 6766
imp 6767 89
all 6768
imp 6769 89
+ 6766 1
= 6771 5
imp 6772 89
all 6773
imp 6774 89
= 6765 5
imp 6776 89
all 6777
imp 6778 89
imp 6775 6779
imp 6770 6780
+ 0 122
+ 433 725
+ 6783 1
= 6784 17
imp 6785 89
all 6786
imp 6787 89
= 6784 5
imp 6789 89
all 6790
imp 6791 89
imp 118 6792
imp 6788 6793
all 6794
+ 17 122
spec 135 6796 990
spec 6795 6709 6797
spec 6781 6782 6798
= 6796 6709
= 6727 1
imp 6801 6779
spec 120 6796 990
spec 6802 6709 6803
= 1 6713
spec 5858 17 5859
refl 6709
law 6807
subst 6805 6709 6796 6806 6808
mp 6800 6804 6809
mp 6763 6799 6810
= 138 6729
imp 6812 89
all 6813
imp 6814 89
= 6771 433
imp 6816 89
all 6817
imp 6818 89
imp 2765 6775
imp 6819 6820
+ 725 433
+ 6822 1
= 6823 17
imp 6824 89
all 6825
imp 6826 89
= 6823 5
imp 6828 89
all 6829
imp 6830 89
imp 118 6831
imp 6827 6832
all 6833
spec 135 6709 990
spec 6834 122 6835
spec 6821 6782 6836
mp 6718 6837 990
= 122 6782
= 137 1
imp 6840 2765
spec 120 122 990
spec 6841 6782 6842
= 1 6729
spec 3 122 990
refl 6782
law 6846
subst 6844 6782 122 6845 6847
mp 6839 6843 6848
mp 6815 6838 6849
mp 6759 6811 6850
mp 6733 6755 6851
mp 6725 6726 6852
mp 309 6721 6853
intro 6854
= 4450 137
imp 6856 89
all 6857
imp 6858 89
= 6714 434
imp 6860 89
all 6861
imp 6862 89
= 6771 1695
imp 6864 89
all 6865
imp 6866 89
+ 1695 1
= 6868 5
imp 6869 89
all 6870
imp 6871 89
imp 6872 6775
imp 6867 6873
spec 6834 469 6835
spec 6874 122 6875
= 6709 469
= 6713 1
imp 6878 6775
spec 120 6709 990
spec 6879 469 6880
= 1 434
refl 469
law 6883
subst 6882 469 6709 990 6884
mp 6877 6881 6885
mp 6863 6876 6886
= 2896 137
imp 6888 89
all 6889
imp 6890 89
= 4450 1139
imp 6892 89
all 6893
imp 6894 89
= 6868 1852
imp 6896 89
all 6897
imp 6898 89
+ 1852 1
= 6900 5
imp 6901 89
all 6902
imp 6903 89
imp 6904 6872
imp 6899 6905
+ 2352 1
= 6907 17
imp 6908 89
all 6909
imp 6910 89
= 6907 5
imp 6912 89
all 6913
imp 6914 89
imp 118 6915
imp 6911 6916
all 6917
spec 135 469 990
spec 6918 467 6919
spec 6906 122 6920
= 2757 433
imp 6922 89
all 6923
imp 6924 89
= 4696 725
imp 6926 89
all 6927
imp 6928 89
= 6868 1228
imp 6930 89
all 6931
imp 6932 89
imp 118 6933
imp 6929 6934
= 6462 959
imp 6936 89
all 6937
imp 6938 89
+ 6006 1
= 6940 1348
imp 6941 89
all 6942
imp 6943 89
imp 118 6944
imp 6939 6945
all 6946
= 6517 122
imp 6948 89
all 6949
imp 6950 89
+ 6175 1
= 6952 158
imp 6953 89
all 6954
imp 6955 89
imp 118 6956
imp 6951 6957
all 6958
all 6959
spec 167 137 990
spec 6960 137 6961
spec 6947 1 6962
spec 6935 5 6963
spec 107 137 990
mp 6925 6964 6965
mp 214 6966 5277
mp 6895 6921 6967
= 467 122
= 1139 1
imp 6970 6904
spec 120 467 990
spec 6971 122 6972
mp 6969 6973 990
mp 6891 6968 6974
mp 6859 6887 6975
mp 6718 6855 6976
mp 3608 990 6977
intro 6978
= 1087 137
imp 6980 89
all 6981
imp 6982 89
spec 6981 1 990
= 3997 6713
+ 1 1228
= 6986 4827
= 1228 137
imp 6987 6988
+ 1 6006
= 6990 13
= 6006 5
imp 6991 6992
all 6993
spec 46 436 990
spec 6994 122 6995
spec 6989 137 6996
= 5514 1
+ 1139 436
+ 1852 1228
= 7000 1
* 433 25
* 725 145
= 7003 1
= 7003 1087
refl 7002
law 7006
subst 7005 25 5 990 7007
subst 7004 434 6713 990 7008
= 1 7003
* 725 123
+ 1852 1087
= 7011 7012
* 959 8
+ 1348 1103
= 7014 7015
all 7016
spec 74 433 990
spec 7017 17 7018
spec 7013 1 7019
subst 7010 7002 6999 7020 7007
subst 7001 7002 6713 7009 7021
= 5514 6986
= 1 1852
refl 1139
law 7025
subst 7024 1139 137 990 7026
refl 3997
law 7028
subst 7023 137 1139 7027 7029
subst 6998 6999 6713 7022 7030
mp 6985 6997 7031
mp 3605 6984 7032
intro 7033
mp 6983 990 7034
intro 7035
gen 7036
mp 117 990 7037
intro 7038
dne 7039
mp 3608 990 7040
intro 7041
mp 210 6979 7042
intro 7043
dne 7044
mp 3608 990 7045
intro 7046
gen 7047
mp 6712 990 7048
intro 7049
dne 7050
mp 3604 990 7051
intro 7052
gen 7053
mp 397 990 7054
intro 7055
dne 7056
intro 7057
intro 7058
gen 7059
gen 7060
gen 7061
mp 411 6708 7062
intro 7063
mp 378 990 990
intro 7065
intro 7066
mp 380 990 7067
intro 7068
dne 7069
mp 249 990 990
intro 7071
intro 7072
mp 377 7070 7073
intro 7074
dne 7075
mp 249 990 7076
mp 380 990 5565
intro 7078
dne 7079
mp 368 990 7080
mp 877 990 990
intro 7082
intro 7083
mp 879 2478 7084
intro 7085
dne 7086
spec 876 1 7087
mp 372 7088 990
mp 368 7089 990
intro 7090
intro 7091
gen 7092
mp 384 7081 7093
intro 7094
mp 387 7077 7095
intro 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 394 7064 7101
intro 7102
+ 17 51
+ 7104 1
+ 5 51
= 7105 7106
imp 7107 89
all 7108
imp 7109 89
= 6734 18
imp 7111 89
all 7112
imp 7113 89
imp 7114 2849
all 7115
spec 176 5 990
spec 7116 1 7117
spec 174 51 7118
= 179 7106
imp 7120 89
all 7121
imp 7122 89
= 7105 178
imp 7124 89
all 7125
imp 7126 89
+ 122 51
+ 7128 1
= 7129 272
imp 7130 89
all 7131
imp 7132 89
= 7129 5
imp 7134 89
all 7135
imp 7136 89
imp 3778 7137
imp 7133 7138
+ 1 51
+ 137 51
+ 7141 1
= 7142 17
imp 7143 89
all 7144
imp 7145 89
= 7142 5
imp 7147 89
all 7148
imp 7149 89
imp 118 7150
imp 7146 7151
all 7152
spec 135 7106 990
spec 7153 6 7154
spec 7139 7140 7155
= 7106 6
= 7104 1
imp 7158 7137
spec 120 7106 990
spec 7159 6 7160
+ 51 5
= 1 178
= 178 1
spec 4301 51 4302
= 1 7104
s 5777
+ 17 0
s 7168
= 7169 203
refl 7167
law 7171
subst 7170 5777 5 5779 7172
addS 5 0
law 7174
subst 7158 7167 6 7173 7175
refl 7106
law 7177
subst 7166 7106 6 7176 7178
subst 7164 7106 7162 7165 7179
refl 6
law 7181
subst 7163 6 7162 7180 7182
subst 7158 7162 6 7183 7165
mp 7157 7161 7184
mp 7127 7156 7185
= 7 7106
imp 7187 89
all 7188
imp 7189 89
imp 196 3778
imp 4713 7191
= 568 17
imp 7193 89
all 7194
imp 7195 89
imp 118 4651
imp 7196 7197
all 7198
spec 135 6 990
spec 7199 203 7200
spec 7192 7140 7201
mp 183 7202 990
= 203 7140
= 6 1
imp 7205 196
spec 120 203 990
spec 7206 7140 7207
= 1 7106
spec 15 1 990
spec 14 51 7210
refl 7140
law 7212
subst 7209 7140 260 7211 7213
= 7106 1
+ 1 0
s 7216
= 7167 203
add0 1
law 7219
refl 7217
law 7221
subst 7218 7216 1 7220 7222
addS 1 0
law 7224
subst 7215 7217 203 7223 7225
subst 7209 7140 203 7226 7213
subst 7205 7140 260 7211 7227
subst 7205 260 7140 7214 7228
mp 7204 7208 7229
mp 7190 7203 7230
mp 7123 7186 7231
mp 7110 7119 7232
intro 7233
gen 7234
gen 7235
mp 364 7103 7236
intro 7237
imp 328 89
all 7239
imp 7240 89
imp 4222 89
all 7242
imp 7243 89
spec 7242 1 990
imp 541 4222
imp 608 4253
all 7247
imp 4349 4280
all 7249
all 7250
spec 332 122 990
spec 7251 17 7252
spec 7248 5 7253
spec 7246 1 7254
mp 299 7255 990
mp 328 7245 7256
intro 7257
mp 7244 990 7258
intro 7259
gen 7260
mp 301 990 7261
intro 7262
dne 7263
mp 7241 990 7264
intro 7265
gen 7266
mp 304 5303 7267
intro 7268
dne 7269
mp 359 990 7270
intro 7271
= 5 5
imp 201 7273
+ 59 17
= 7275 17
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 196 7280
imp 7281 89
imp 264 7282
imp 7283 89
imp 7274 7284
imp 7285 89
spec 357 5 990
intro 2677
mp 7274 990 7288
mp 7283 7289 5367
intro 7290
mp 7286 7287 7291
intro 7292
mp 359 990 7293
intro 7294
mp 202 7272 7295
intro 7296
dne 7297
gen 7298
gen 7299
mp 361 7238 7300
intro 7301
mp 311 990 5404
mp 294 990 5395
spec 319 5 990
mp 298 990 4364
intro 7306
dne 7307
mp 296 7305 7308
intro 7309
mp 321 7304 7310
intro 7311
intro 7312
mp 325 7303 7313
intro 7314
intro 7315
gen 7316
gen 7317
gen 7318
gen 7319
mp 333 7302 7320
intro 7321
spec 265 1 990
mp 264 7323 990
imp 4128 89
all 7325
imp 7326 89
imp 4141 89
all 7328
imp 7329 89
subst 335 5 203 990 2677
= 7 178
imp 7332 89
all 7333
imp 7334 89
+ 4729 5
= 7336 137
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 89
all 7344
spec 289 1 990
spec 288 17 7346
+ 4741 1
= 7348 433
imp 7349 89
imp 3762 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
= 7 569
imp 7359 89
all 7360
imp 7361 89
+ 574 1
= 7363 725
imp 7364 89
imp 7362 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
spec 7371 1 990
= 179 272
imp 7375 89
all 7376
imp 7377 89
imp 7378 7338
imp 7379 89
spec 7353 5 990
mp 7378 990 990
mp 7337 7382 990
intro 7383
mp 7380 7381 7384
intro 7385
mp 7355 7374 7386
intro 7387
mp 7373 990 7388
intro 7389
gen 7390
mp 7339 990 7391
intro 7392
dne 7393
intro 7394
mp 7340 990 990
intro 7396
intro 7397
mp 7342 990 7398
intro 7399
dne 7400
mp 7340 7395 7401
intro 7402
mp 7335 990 990
intro 7404
intro 7405
mp 7342 990 7406
intro 7407
dne 7408
mp 7335 7403 7409
intro 7410
mp 7343 7411 990
mp 7358 990 7412
intro 7413
gen 7414
mp 7345 7347 7415
intro 7416
dne 7417
subst 7330 203 5 7331 7418
mp 7327 990 7419
intro 7420
gen 7421
mp 206 7324 7422
intro 7423
dne 7424
intro 7425
gen 7426
gen 7427
mp 308 7322 7428
intro 7429
= 278 178
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 276 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 288 7440
all 7441
= 7336 0
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7335 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
ind 288
+ 58 0
= 7454 0
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 270 7459
imp 7460 89
spec 7450 0 990
spec 270 1 990
mp 270 990 7463
* 203 0
+ 7465 0
= 7466 0
spec 7456 0 990
* 6 0
+ 7469 0
= 7470 1
mul0 203
law 7472
add0 7465
law 7474
subst 7471 7465 0 7473 7475
mp 7467 7468 7476
intro 7477
mp 7458 7464 7478
intro 7479
mp 7461 7462 7480
intro 7481
mp 7452 7453 7482
+ 577 5
= 7484 272
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 3762 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
mp 282 990 990
intro 7495
intro 7496
mp 284 990 7497
intro 7498
dne 7499
* 569 1
+ 7501 5
= 7502 567
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7362 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
= 6 272
imp 7513 89
s 178
+ 7515 1
= 7516 567
imp 7517 89
all 7518
imp 7519 89
+ 577 178
= 7521 272
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
spec 7510 6 990
= 179 567
imp 7530 89
all 7531
imp 7532 89
imp 7164 89
s 272
+ 7535 1
= 7536 5
imp 7537 89
all 7538
imp 7539 89
imp 7534 7540
imp 3778 7541
spec 220 6 990
spec 7542 272 7543
mp 7533 7544 990
mp 7514 7545 990
mp 7520 990 7546
+ 277 6
= 7548 178
spec 7523 1 990
+ 574 178
= 7551 1
s 278
+ 574 17
s 7554
= 7555 203
refl 7553
law 7557
subst 7556 278 17 990 7558
addS 277 5
law 7560
subst 7552 7553 178 7559 7561
mp 7549 7550 7562
intro 7563
mp 7525 7547 7564
intro 7565
mp 7528 7529 7566
intro 7567
mp 7512 990 7568
intro 7569
+ 577 0
= 7571 272
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 4647 7576
imp 7577 89
spec 7510 0 990
spec 270 122 990
mp 4647 990 7580
* 272 203
+ 7582 0
= 7583 178
spec 7573 203 990
+ 5160 0
= 7586 1
+ 277 272
= 5003 1
+ 64 1
+ 64 178
= 7590 7591
= 1 567
subst 7163 6 272 990 7182
refl 272
law 7595
subst 7593 272 6 7594 7596
+ 58 6
refl 7598
law 7599
subst 7592 6 272 7597 7600
subst 7589 7548 178 7562 7601
mulS 272 1
law 7603
add0 7582
law 7605
subst 7587 7582 7588 7604 7606
subst 7587 7588 178 7602 7607
mp 7584 7585 7608
intro 7609
mp 7575 7581 7610
intro 7611
mp 7578 7579 7612
intro 7613
mp 7512 990 7614
intro 7615
mp 7514 7570 7616
intro 7617
dne 7618
mp 7512 990 7619
intro 7620
gen 7621
mp 281 7500 7622
intro 7623
dne 7624
intro 7625
mp 276 990 990
intro 7627
intro 7628
mp 284 990 7629
intro 7630
dne 7631
mp 276 7626 7632
mp 7494 990 7633
intro 7634
gen 7635
mp 287 990 7636
intro 7637
dne 7638
intro 7639
gen 7640
mp 7442 7483 7641
gen 7642
mp 290 7430 7643
intro 7644
gen 5391
mp 271 7645 7646
intro 7647
spec 208 1 990
mp 202 7649 5365
intro 7650
gen 7651
mp 266 7648 7652
intro 7653
mp 102 990 3391
spec 92 1 990
mp 92 990 7656
intro 990
intro 7658
gen 7659
mp 252 7657 7660
intro 7661
mp 255 7655 7662
intro 7663
gen 7664
mp 259 7654 7665
intro 7666
spec 224 1 990
spec 223 0 7668
mp 243 7669 990
mp 112 7670 2783
intro 7671
gen 7672
mp 245 7667 7673
intro 7674
imp 127 89
= 231 230
= 123 137
imp 7678 89
all 7679
imp 7680 89
= 230 3418
imp 7682 3827
imp 7681 7683
= 3418 231
imp 7685 609
imp 2849 7686
all 7687
spec 236 5 990
spec 7688 17 7689
spec 7684 1 7690
imp 2754 89
imp 7692 3745
spec 216 17 990
spec 7693 5 7694
mp 7676 7695 990
mp 687 7691 7696
* 122 6
= 1 7698
refl 230
law 7700
subst 7699 230 231 990 7701
mp 7677 7697 7702
subst 335 5 17 7703 2677
mp 37 990 7704
intro 7705
= 3418 230
= 122 17
imp 7707 7708
imp 142 7709
* 137 203
= 7711 231
imp 7712 4455
imp 2761 7713
all 7714
spec 236 17 990
spec 7715 5 7716
spec 7710 1 7717
mp 127 7718 990
mp 232 7719 990
mp 37 990 7720
intro 7721
mp 7676 7706 7722
intro 7723
dne 7724
intro 7725
gen 7726
gen 7727
gen 7728
mp 240 7675 7729
intro 7730
* 1 6
= 7732 0
= 137 138
+ 137 0
= 1 7735
refl 4171
law 7737
subst 7736 4171 122 4173 7738
subst 7734 0 1 2699 7739
subst 6840 123 17 990 7740
intro 7741
= 7590 0
+ 884 1
= 7744 0
imp 7745 201
spec 228 64 990
spec 7746 1 7747
+ 884 5
= 7749 1
* 5 178
= 1 7751
mulS 1 5
law 7753
refl 7732
law 7755
subst 7752 7732 7590 7754 7756
subst 7750 7732 0 990 7757
mp 7743 7748 7758
mp 201 7742 7759
intro 7760
+ 7698 7732
+ 7698 0
= 7762 7763
+ 1 7751
= 7765 7216
= 7751 0
imp 7766 7767
* 17 272
+ 1 7769
= 7770 13
= 7769 5
imp 7771 7772
all 7773
spec 46 7732 990
spec 7774 0 7775
spec 7768 7698 7776
* 137 178
+ 7778 7751
= 7779 1
* 123 6
* 6609 178
= 7782 1
* 17 6
* 122 178
= 7785 1
+ 7778 0
= 1 7787
add0 7698
law 7789
refl 7763
law 7791
subst 7788 7763 7698 7790 7792
= 1 7778
refl 7698
law 7795
subst 7794 7698 7784 990 7796
subst 7786 7698 7763 7793 7797
* 1 178
= 7782 7799
refl 7781
law 7801
subst 7800 123 17 990 7802
subst 7783 7784 7763 7798 7803
+ 891 122
+ 64 7805
+ 1 7806
= 1 7782
* 6263 7162
+ 5 137
+ 51 17
* 7810 7811
= 7812 1
+ 1 64
+ 7814 7805
+ 5 884
+ 7816 1
+ 5 7744
= 7817 7818
spec 23 1 990
spec 22 64 7820
spec 7819 7805 7821
* 1 7162
* 122 7162
+ 7823 7824
* 5 7811
* 137 7811
+ 7826 7827
= 7828 1
+ 7814 7824
+ 7816 7827
= 7831 7817
= 7827 1
+ 122 891
spec 5858 891 5859
+ 2244 158
+ 2199 156
= 7837 1
+ 122 158
+ 137 156
= 7840 138
refl 7839
law 7842
subst 7841 158 891 3454 7843
+ 1 156
= 7837 7845
refl 7836
law 7847
subst 7846 2244 122 2246 7848
subst 7838 7839 7834 7844 7849
* 137 260
+ 2199 469
= 7851 7852
* 433 8
+ 434 436
= 7854 7855
all 7856
spec 74 122 990
spec 7857 51 7858
spec 7853 5 7859
subst 7833 7836 7834 7850 7860
subst 7833 7834 7805 7835 7861
refl 7830
law 7863
subst 7832 7824 7805 7862 7864
+ 1 7827
= 7828 7866
= 7826 1
+ 52 64
+ 2032 884
+ 1 884
= 7870 7871
spec 53 1 990
refl 7869
law 7874
subst 7872 52 1 7873 7875
* 5 260
+ 2032 59
= 7877 7878
spec 74 1 990
spec 73 51 7880
spec 7879 5 7881
subst 7868 7869 7814 7876 7882
refl 7825
law 7884
subst 7867 7823 7814 7883 7885
subst 7829 7830 7815 7865 7886
* 7810 1
+ 59 469
= 7888 7889
spec 80 1 990
spec 79 122 7891
spec 7890 7162 7892
subst 7813 7825 7815 7887 7893
subst 7813 7815 7807 7822 7894
* 6263 6
* 7810 178
= 7897 7888
refl 7896
law 7899
subst 7898 6 7162 7180 7900
spec 5858 1 5859
subst 7800 123 6263 7902 7802
subst 7783 7896 7809 7901 7903
subst 7783 7809 7807 7895 7904
subst 7808 7781 7807 7905 7802
+ 7805 7814
+ 744 137
+ 7908 7816
= 7909 1
+ 64 122
+ 1 7911
+ 891 7912
+ 884 137
+ 5 7914
+ 744 7915
= 7916 1
+ 891 7911
+ 1 7918
+ 744 7914
+ 5 7920
= 7921 8
+ 744 7744
+ 744 1
+ 884 7924
= 7923 7925
+ 1117 8
+ 1117 1
+ 5 7928
= 7927 7929
all 7930
spec 34 891 990
spec 7931 64 7932
spec 7926 122 7933
refl 7919
law 7935
subst 7922 7918 7806 7934 7936
+ 744 8
+ 5 7924
= 7938 7939
spec 7931 1 7932
spec 7940 7911 7941
subst 7917 7919 7807 7937 7942
+ 122 7814
+ 891 7944
+ 137 7816
+ 744 7946
= 7947 7924
= 7946 1
+ 122 64
+ 1 7950
+ 137 884
+ 5 7952
= 7953 8
spec 5858 64 5859
refl 7951
law 7956
subst 7954 7950 7911 7955 7957
+ 137 8
+ 5 138
= 7959 7960
+ 433 8
+ 5 2757
= 7962 7963
all 7964
spec 34 122 990
spec 7965 1 7966
spec 7961 64 7967
subst 7949 7951 7912 7958 7968
refl 7945
law 7970
subst 7948 7944 7912 7969 7971
+ 7908 1
+ 744 138
= 7973 7974
+ 1117 5
+ 7976 1
= 7977 7927
all 7978
spec 23 891 990
spec 7979 122 7980
spec 7975 7814 7981
subst 7910 7945 7913 7972 7982
subst 7910 7913 7807 7943 7983
+ 7805 7732
+ 7908 7751
= 7986 7973
= 7751 1
= 7751 59
subst 7989 6 7162 7180 7756
subst 7988 7823 7814 7883 7990
refl 7985
law 7992
subst 7987 7732 7814 7991 7993
= 7779 7765
= 7778 1
= 7778 469
subst 7997 6 7162 7180 7796
subst 7996 7824 7805 7862 7998
refl 7762
law 8000
subst 7995 7698 7805 7999 8001
subst 7780 7985 7907 7994 8002
subst 7780 7907 7807 7984 8003
subst 7780 7807 7781 7906 8004
subst 7780 7781 7763 7804 8005
mp 7764 7777 8006
mp 7733 7761 8007
mp 7708 990 8008
intro 8009
gen 8010
mp 126 990 8011
intro 8012
dne 8013
intro 8014
intro 8015
gen 8016
gen 8017
gen 8018
mp 237 7731 8019
intro 8020
+ 5 203
= 8022 0
= 203 0
imp 8023 8024
imp 227 8025
all 8026
= 7216 0
imp 8028 5344
ind 227
mp 8029 8030 5360
= 9 0
nz 8
law 8033
s 18
= 8035 1
+ 17 6
= 1 8037
addS 5 1
law 8039
refl 8022
law 8041
subst 8038 8022 9 8040 8042
subst 8036 8022 0 990 8043
mp 8032 8034 8044
intro 8045
dne 8046
intro 8047
intro 8048
gen 8049
mp 8027 8031 8050
gen 8051
mp 229 8021 8052
intro 8053
= 179 17
imp 8055 89
all 8056
imp 8057 89
spec 191 5 990
spec 7199 1 7200
spec 3780 5 8060
imp 611 3778
imp 131 8062
spec 220 5 990
spec 8063 1 8064
mp 118 8065 990
mp 197 8066 990
mp 196 8061 8067
mp 214 8068 990
mp 8058 8059 8069
intro 8070
dne 8071
intro 8072
intro 8073
gen 8074
gen 8075
mp 225 8054 8076
intro 8077
mp 202 7649 990
= 568 122
imp 8080 89
all 8081
imp 8082 89
spec 8081 1 990
+ 567 5
= 8085 1
= 1 143
refl 145
law 8088
subst 8087 145 17 990 8089
subst 310 17 145 8090 5399
= 8085 138
+ 51 6263
+ 122 203
+ 137 6
= 1 8095
= 8095 1
+ 122 260
+ 137 7162
= 8099 1
+ 51 123
+ 51 6609
= 8102 260
refl 8101
law 8104
subst 8103 123 6263 7902 8105
+ 137 260
+ 51 138
= 8107 8108
spec 7965 51 7966
spec 8109 1 8110
subst 8100 8101 8093 8106 8111
= 8095 138
refl 8094
law 8114
subst 8113 203 260 7228 8115
subst 8097 8098 8093 8112 8116
subst 8096 8094 8093 8117 8115
+ 51 122
+ 8119 1
+ 51 137
+ 8121 5
= 8122 1
+ 8121 1
= 8124 8108
+ 7162 1
+ 51 8
= 8126 8127
all 8128
spec 23 51 990
spec 8129 122 8130
spec 8125 1 8131
subst 8123 8101 8093 8106 8132
= 8085 13
= 567 1
spec 5858 51 5859
= 1 7141
= 7141 1
s 4171
s 7735
= 8140 203
refl 8139
law 8142
subst 8141 4171 122 4173 8143
addS 122 0
law 8145
subst 8138 8139 272 8144 8146
refl 7128
law 8148
subst 8137 7128 272 8147 8149
subst 8135 7128 8119 8136 8150
refl 589
law 8152
subst 8134 272 8119 8151 8153
subst 8086 8120 8093 8133 8154
subst 8086 8093 8094 8118 8155
subst 8092 203 5 7331 8156
subst 8086 145 17 8091 8157
mp 3771 8084 8158
intro 8159
mp 8083 990 8160
intro 8161
gen 8162
mp 206 8079 8163
intro 8164
dne 8165
mp 3774 990 8166
intro 8167
= 122 123
= 1 4171
add0 17
law 8171
refl 7168
law 8173
subst 8170 7168 17 8172 8174
subst 8169 0 1 2699 8175
subst 4429 25 5 990 8176
mp 37 990 8177
intro 8178
dne 8179
mp 3774 990 8180
intro 8181
mp 202 8168 8182
intro 8183
dne 8184
mp 3774 990 8185
intro 8186
gen 8187
mp 117 990 8188
intro 8189
dne 8190
intro 8191
intro 8192
gen 8193
gen 8194
mp 221 8078 8195
intro 8196
imp 196 89
= 8 178
imp 8199 89
all 8200
imp 8201 89
imp 8198 8202
all 8203
imp 216 8204
all 8205
imp 112 89
imp 8207 243
all 8208
ind 216
mp 112 990 2783
intro 8211
dne 8212
intro 8213
gen 8214
mp 8209 8210 8215
= 8 567
imp 8217 89
all 8218
imp 8219 89
spec 185 1 990
spec 184 17 8221
spec 7693 1 990
imp 2754 4679
spec 185 17 990
spec 8224 1 8225
mp 131 8226 990
subst 4651 203 5 7331 8227
mp 3774 990 8228
intro 8229
mp 5273 8223 8230
mp 2656 8222 8231
subst 8220 203 5 7331 8232
mp 3674 990 8233
intro 8234
gen 8235
mp 206 8079 8236
intro 8237
dne 8238
mp 8202 990 8239
intro 8240
= 8 272
imp 8242 89
all 8243
imp 8244 89
spec 112 6 990
subst 8245 0 1 2699 8246
mp 8202 990 8247
intro 8248
mp 202 8241 8249
intro 8250
dne 8251
intro 8252
gen 8253
intro 8254
gen 8255
mp 8206 8216 8256
mp 217 8197 8257
intro 8258
imp 8024 89
= 6 203
imp 8261 89
all 8262
imp 8263 89
imp 8260 8264
imp 208 8265
all 8266
imp 5344 89
= 0 203
imp 8269 89
all 8270
imp 8271 89
imp 8268 8272
ind 208
mp 5344 990 2786
intro 8275
dne 8276
intro 8277
mp 8273 8274 8278
= 203 203
spec 8262 1 990
refl 203
law 8282
mp 8280 8281 8283
intro 8284
intro 8285
intro 8286
gen 8287
mp 8267 8279 8288
mp 209 8259 8289
intro 8290
mp 196 8061 990
spec 120 1 990
spec 119 5 8293
subst 335 5 1 990 2677
mp 2675 8294 8295
mp 214 8292 8296
mp 8058 8059 8297
intro 8298
intro 8299
gen 8300
gen 8301
mp 200 8291 8302
intro 8303
nz 1
law 8305
= 8022 5777
+ 1 6
= 8308 7216
= 6 0
imp 8309 8310
+ 1 178
= 8312 13
= 178 5
imp 8313 8314
all 8315
spec 46 203 990
spec 8316 0 8317
spec 8311 5 8318
= 8037 1
+ 178 5
= 8321 1
= 1 7168
refl 5777
law 8324
subst 8323 5777 5 5779 8325
subst 8322 5 5777 8326 990
+ 51 13
= 1 8321
+ 7811 5
= 8330 1
+ 51 18
= 8332 260
refl 8127
law 8334
subst 8333 8 13 6699 8335
+ 7811 1
+ 51 25
= 8337 8338
spec 8129 5 8130
spec 8339 1 8340
subst 8331 8127 8328 8336 8341
= 8321 13
refl 7
law 8344
subst 8343 6 7162 7180 8345
subst 8322 8126 8328 8342 8346
subst 8329 7 8328 8347 8345
+ 5 260
+ 17 7162
= 8350 1
+ 17 260
= 8352 8338
+ 122 8
+ 5 123
= 8354 8355
all 8356
spec 34 5 990
spec 8357 51 8358
spec 8353 1 8359
subst 8351 8127 8328 8336 8360
= 8037 25
subst 8362 203 260 7228 8042
subst 8320 8349 8328 8361 8363
subst 8320 8328 7 8348 8364
subst 8320 7 5777 8327 8365
mp 8307 8319 8366
mp 8024 8306 8367
mp 89 990 8368
intro 8369
gen 8370
mp 189 990 8371
intro 8372
dne 8373
intro 8374
gen 8375
mp 192 8304 8376
intro 8377
spec 4711 1 990
+ 272 5
= 8380 203
= 1 145
refl 25
law 8383
subst 8382 25 5 990 8384
subst 335 5 25 8385 2677
= 8380 1
+ 51 42
s 25
s 145
= 1 8390
= 8390 1
+ 42 51
+ 6228 51
= 8394 1
+ 1 7811
= 8349 8127
spec 34 1 990
spec 33 51 8398
spec 8397 17 8399
+ 1 7104
+ 5 7128
= 8402 8
spec 6264 51 6265
refl 8401
law 8405
subst 8403 7104 7811 8404 8406
+ 6228 1
= 8408 8355
spec 22 17 7820
spec 8409 51 8410
subst 8395 8401 8396 8407 8411
subst 8395 8396 8388 8400 8412
s 42
= 1 8394
+ 42 0
s 8416
+ 6228 0
s 8418
= 8419 203
add0 42
law 8421
refl 8417
law 8423
subst 8420 8416 42 8422 8424
addS 42 0
law 8426
subst 8395 8417 8414 8425 8427
refl 8393
law 8429
subst 8415 8393 8414 8428 8430
= 8390 203
refl 8389
law 8433
subst 8432 25 42 6266 8434
subst 8392 8414 8393 8431 8435
subst 8392 8393 8388 8413 8436
subst 8391 8389 8388 8437 8434
+ 8119 5
= 8439 1
+ 51 145
= 8441 260
refl 8338
law 8443
subst 8442 25 42 6266 8444
= 8120 8101
spec 8129 17 8130
spec 8446 1 8447
subst 8440 8338 8388 8445 8448
= 8380 13
= 272 1
= 1 7128
= 7128 1
= 8139 203
refl 7169
law 8455
subst 8454 7168 17 8172 8456
addS 17 0
law 8458
subst 8453 7169 178 8457 8459
refl 7104
law 8461
subst 8452 7104 178 8460 8462
subst 8451 7104 7811 8404 8463
refl 179
law 8465
subst 8450 178 7811 8464 8466
subst 8387 8337 8388 8449 8467
subst 8387 8388 8389 8438 8468
subst 8381 25 5 8386 8469
mp 180 8379 8470
intro 8471
mp 4713 990 8472
intro 8473
gen 8474
mp 117 990 8475
intro 8476
dne 8477
intro 8478
gen 8479
gen 8480
mp 186 8378 8481
intro 8482
spec 140 1 990
+ 123 5
= 8485 18
= 6734 123
= 6609 122
imp 8487 8488
+ 433 17
+ 8490 1
= 8491 8
= 8490 5
imp 8492 8493
all 8494
spec 40 123 990
spec 8495 17 8496
spec 8489 5 8497
+ 6609 17
= 8499 1
+ 1 6228
+ 143 5
= 1 8502
= 8502 1
+ 6528 5
= 8505 1
+ 5 6263
spec 8357 1 8358
spec 32 122 8508
+ 17 6609
= 8510 25
refl 8355
law 8512
subst 8511 123 6263 7902 8513
+ 6528 1
+ 17 138
= 8515 8516
= 169 8354
all 8518
spec 23 5 990
spec 8519 122 8520
spec 8517 1 8521
subst 8506 8355 8507 8514 8522
subst 8506 8507 8501 8509 8523
= 8502 13
refl 169
law 8526
subst 8525 145 6228 6553 8527
subst 8504 8408 8501 8524 8528
subst 8503 169 8501 8529 8527
+ 6263 5
+ 7810 17
= 8532 1
+ 1 145
+ 5 143
= 8535 8
refl 8534
law 8537
subst 8536 145 6228 6553 8538
+ 7810 1
= 8540 7960
spec 22 122 7820
spec 8541 5 8542
subst 8533 8534 8501 8539 8543
= 8499 42
refl 8485
law 8546
subst 8545 123 6263 7902 8547
subst 8500 8531 8501 8544 8548
subst 8500 8501 169 8530 8549
subst 8500 169 18 990 8550
mp 8486 8498 8551
mp 124 8484 8552
intro 8553
mp 142 990 8554
intro 8555
gen 8556
mp 172 990 8557
intro 8558
dne 8559
intro 8560
gen 8561
gen 8562
gen 8563
mp 177 8483 8564
intro 8565
+ 1122 1
= 8567 156
imp 8568 89
all 8569
imp 8570 89
+ 1123 1
= 8572 1122
imp 8573 89
all 8574
imp 8575 89
+ 891 469
+ 1122 8577
= 8578 156
spec 8574 8577 990
+ 744 64
+ 1123 8581
= 8582 2981
+ 725 17
= 1 8584
refl 6745
law 8586
subst 8585 6745 137 990 8587
subst 4241 137 6745 8588 4841
* 8584 5
+ 744 8590
+ 1123 8591
* 8584 1
= 8592 8593
= 1 6609
refl 123
law 8596
subst 8595 123 17 990 8597
subst 310 17 123 8598 5399
= 8592 1
+ 891 1117
+ 1141 8601
+ 64 8602
* 6745 123
* 8584 6609
= 1 8605
= 8605 1
+ 5 433
* 8608 6263
+ 17 725
* 8610 7810
= 8611 1
+ 64 891
+ 1141 1117
+ 8613 8614
+ 884 744
+ 1452 1120
+ 8616 8617
= 8618 1
+ 891 8614
+ 64 8620
+ 744 8617
+ 884 8622
= 8623 7744
+ 1452 1
+ 744 8625
+ 1452 7924
= 8626 8627
spec 7931 1141 7932
spec 8628 1117 8629
refl 8621
law 8631
subst 8624 8620 8602 8630 8632
+ 8616 1
= 8634 7925
+ 749 5
+ 8636 1
+ 749 8
= 8637 8638
all 8639
spec 23 64 990
spec 8640 891 8641
spec 8635 8614 8642
subst 8619 8621 8603 8633 8643
* 5 6263
* 433 6263
+ 8645 8646
* 17 7810
* 725 7810
+ 8648 8649
= 8650 1
+ 8613 8646
+ 8616 8649
= 8653 8634
= 8649 1
+ 436 1122
+ 1228 1123
= 8657 1
+ 1141 1122
+ 1452 1123
= 8660 8625
refl 8659
law 8662
subst 8661 1122 1117 1128 8663
+ 1 1123
= 8657 8665
refl 8656
law 8667
subst 8666 436 1141 1455 8668
subst 8658 8659 8614 8664 8669
* 725 8
+ 1228 1087
= 8671 8672
spec 7017 1 7018
spec 8673 122 8674
subst 8655 8656 8614 8670 8675
refl 8652
law 8677
subst 8654 8646 8614 8676 8678
+ 1 8649
= 8650 8680
= 8648 1
+ 59 891
+ 69 744
+ 1 744
= 8684 8685
refl 8683
law 8687
subst 8686 59 64 1568 8688
* 122 8
+ 158 316
= 8690 8691
all 8692
spec 74 5 990
spec 8693 1 8694
spec 72 122 8695
subst 8682 8683 8613 8689 8696
refl 8647
law 8698
subst 8681 8645 8613 8697 8699
subst 8651 8652 8615 8679 8700
* 8610 1
+ 70 1087
= 8702 8703
* 145 1
+ 316 59
= 8705 8706
all 8707
spec 80 5 990
spec 8708 433 8709
spec 8704 6263 8710
subst 8612 8647 8615 8701 8711
subst 8612 8615 8603 8644 8712
* 8608 123
* 8610 6609
= 8715 8702
refl 8714
law 8717
subst 8716 123 6263 7902 8718
* 1 6609
= 8605 8720
spec 6333 5 6334
refl 8604
law 8723
subst 8721 6745 8608 8722 8724
subst 8607 8714 8609 8719 8725
subst 8607 8609 8603 8713 8726
subst 8606 8604 8603 8727 8724
+ 1141 891
+ 64 8729
+ 1117 8730
+ 1452 744
+ 884 8732
+ 1120 8733
= 8734 1
+ 1117 8729
+ 64 8736
+ 1120 8732
+ 884 8738
= 8739 7744
= 8738 1
+ 1117 891
+ 1141 8742
+ 1120 744
+ 1452 8744
= 8745 8625
+ 1120 1
+ 1 1120
= 8747 8748
spec 15 1117 990
spec 8749 891 8750
refl 8743
law 8752
subst 8746 8742 8601 8751 8753
+ 1120 8625
+ 1452 8747
= 8755 8756
+ 3278 8
+ 3278 1
+ 5 8759
= 8758 8760
all 8761
spec 34 1117 990
spec 8762 1141 8763
spec 8757 891 8764
subst 8741 8743 8602 8754 8765
refl 8737
law 8767
subst 8740 8736 8602 8766 8768
+ 1120 7744
+ 884 8747
= 8770 8771
spec 8762 64 8763
spec 8772 8729 8773
subst 8735 8737 8603 8769 8774
* 6745 1
+ 891 8776
+ 1117 8777
+ 1120 8591
= 8779 8747
= 8591 1
+ 64 1141
+ 891 8782
+ 884 1452
+ 744 8784
= 8785 1
+ 891 1141
+ 64 8787
+ 744 1452
+ 884 8789
= 8790 7744
= 7924 8685
spec 15 891 990
spec 8792 1141 8793
refl 8788
law 8795
subst 8791 8787 8729 8794 8796
spec 7926 1141 7933
subst 8786 8788 8730 8797 8798
= 8591 7924
= 8590 1
* 8608 1
* 8610 5
= 8803 1
+ 59 436
+ 69 1228
= 8806 1
+ 64 436
+ 884 1228
= 8809 7744
refl 8808
law 8811
subst 8810 436 1141 1455 8812
= 8806 6986
refl 8805
law 8815
subst 8814 59 64 1568 8816
subst 8807 8808 8782 8813 8817
spec 8704 1 8710
subst 8804 8805 8782 8818 8819
= 8590 64
refl 8776
law 8822
subst 8821 6745 8608 8722 8823
subst 8801 8802 8782 8820 8824
refl 8777
law 8826
subst 8800 8776 8782 8825 8827
subst 8781 8783 8730 8799 8828
refl 8778
law 8830
subst 8780 8777 8730 8829 8831
+ 1 8591
= 8592 8833
+ 1122 8777
refl 8835
law 8836
subst 8834 1122 1117 1128 8837
subst 8600 8778 8731 8832 8838
subst 8600 8731 8603 8775 8839
subst 8600 8603 8604 8728 8840
subst 8594 123 17 8599 8841
subst 8583 6745 137 8589 8842
mp 8579 8580 8843
intro 8844
mp 8576 990 8845
intro 8846
gen 8847
mp 126 990 8848
intro 8849
dne 8850
mp 8571 990 8851
intro 8852
gen 8853
mp 141 990 8854
intro 8855
dne 8856
intro 8857
intro 8858
gen 8859
gen 8860
gen 8861
gen 8862
mp 168 8566 8863
intro 8864
+ 433 122
+ 8866 1
= 8867 143
imp 8868 89
all 8869
imp 8870 89
+ 725 137
+ 8872 1
= 8873 8866
imp 8874 89
all 8875
imp 8876 89
+ 8866 8
= 8878 143
spec 8875 8 990
+ 8872 18
= 8881 6263
+ 8584 1
= 8881 8883
= 8881 1
+ 122 433
+ 5 8886
+ 1 8887
+ 6745 123
+ 8584 6609
= 1 8890
= 8890 1
+ 8608 6263
+ 8610 7810
= 8894 1
+ 1 8886
+ 5 8896
spec 32 8886 8508
+ 433 6263
+ 5 8899
+ 725 7810
+ 17 8901
= 8902 25
= 8901 1
+ 1 8866
+ 5 8872
= 8906 8
spec 6333 122 6334
refl 8905
law 8909
subst 8907 8866 8886 8908 8910
+ 959 8
+ 5 6462
= 8912 8913
all 8914
spec 34 433 990
spec 8915 1 8916
spec 6219 122 8917
subst 8904 8905 8896 8911 8918
refl 8900
law 8920
subst 8903 8899 8896 8919 8921
+ 8610 1
+ 17 4696
= 8923 8924
spec 8519 433 8520
spec 8925 6263 8926
subst 8895 8900 8897 8922 8927
subst 8895 8897 8888 8898 8928
+ 8608 123
+ 8610 6609
= 8931 8923
refl 8930
law 8933
subst 8932 123 6263 7902 8934
+ 1 6609
= 8890 8936
refl 8889
law 8938
subst 8937 6745 8608 8722 8939
subst 8892 8930 8893 8935 8940
subst 8892 8893 8888 8929 8941
subst 8891 8889 8888 8942 8939
+ 8886 13
+ 137 725
+ 8945 6677
= 8946 1
+ 1 8608
+ 122 8948
+ 5 8610
+ 137 8950
= 8951 1
+ 122 8608
+ 1 8953
+ 137 8610
+ 5 8955
= 8956 8
+ 137 25
= 8958 8516
spec 7965 5 7966
spec 8959 433 8960
refl 8954
law 8962
subst 8957 8953 8887 8961 8963
spec 7961 8608 7967
subst 8952 8954 8888 8964 8965
+ 433 13
+ 122 8967
+ 725 6677
+ 137 8969
= 8970 138
= 8969 1
+ 1 6745
+ 5 8584
= 8974 8
refl 8973
law 8976
subst 8975 6745 8608 8722 8977
spec 6219 5 8917
subst 8972 8973 8948 8978 8979
refl 8968
law 8981
subst 8971 8967 8948 8980 8982
+ 8945 1
+ 137 4696
= 8984 8985
= 6746 7962
all 8987
spec 23 122 990
spec 8988 433 8989
spec 8986 13 8990
subst 8947 8968 8949 8983 8991
subst 8947 8949 8888 8966 8992
+ 8886 8
+ 8945 18
= 8995 8984
refl 8994
law 8997
subst 8996 8 13 6699 8998
+ 1 18
= 8881 9000
refl 8878
law 9002
subst 9001 8866 8886 8908 9003
subst 8885 8994 8944 8999 9004
subst 8885 8944 8888 8993 9005
subst 8885 8888 8889 8943 9006
subst 8884 123 17 8599 9007
subst 8882 6745 137 8589 9008
mp 8879 8880 9009
intro 9010
mp 8877 990 9011
intro 9012
gen 9013
mp 126 990 9014
intro 9015
dne 9016
mp 8871 990 9017
intro 9018
gen 9019
mp 141 990 9020
intro 9021
dne 9022
intro 9023
intro 9024
gen 9025
gen 9026
gen 9027
gen 9028
mp 155 8865 9029
intro 9030
= 7959 17
spec 2893 8 990
+ 433 18
= 9034 1
= 9034 13
= 1 8490
refl 6609
law 9038
subst 9037 6609 122 990 9039
subst 2233 122 6609 9040 2235
+ 1 7810
+ 8490 5
= 1 9043
= 9043 1
+ 17 433
+ 9046 5
= 9047 1
+ 5 4827
spec 32 137 8508
+ 17 6745
= 9051 25
spec 5977 1 5978
refl 7960
law 9054
subst 9052 138 4827 9053 9055
+ 9046 1
+ 17 2757
= 9057 9058
spec 8519 137 8520
spec 9059 1 9060
subst 9048 7960 9049 9056 9061
subst 9048 9049 9042 9050 9062
= 9043 13
spec 5977 5 5978
refl 6734
law 9066
subst 9064 6609 7810 9065 9067
subst 9045 8540 9042 9063 9068
subst 9044 6734 9042 9069 9067
+ 137 13
+ 433 6677
= 9072 1
+ 5 8490
= 9074 8
refl 8936
law 9076
subst 9075 6609 7810 9065 9077
spec 6220 1 6221
spec 7964 5 9079
subst 9073 8936 9042 9078 9080
= 9034 2757
refl 7959
law 9083
subst 9082 8 13 6699 9084
subst 9035 9071 9042 9081 9085
subst 9035 9042 6734 9070 9086
subst 9036 6609 122 9041 9087
subst 9035 123 17 8599 9088
mp 9032 9033 9089
intro 9090
mp 2895 990 9091
intro 9092
gen 9093
mp 126 990 9094
intro 9095
dne 9096
mp 2849 990 9097
intro 9098
gen 9099
mp 126 990 9100
intro 9101
dne 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
mp 136 9031 9108
intro 9109
= 5777 1
spec 116 0 990
= 7168 1
subst 9113 5 1 990 5779
mp 9111 9112 9114
intro 9115
intro 9116
gen 9117
gen 9118
mp 121 9110 9119
intro 9120
spec 110 1 990
mp 3 9122 4379
intro 9123
gen 9124
mp 113 9121 9125
intro 9126
= 7216 1
spec 105 0 990
mp 9128 9129 7220
intro 9130
gen 9131
mp 108 9127 9132
intro 9133
* 1 0
= 9135 0
spec 100 0 990
mul0 1
law 9138
mp 9136 9137 9139
intro 9140
gen 9141
mp 103 9134 9142
intro 9143
spec 95 1 990
spec 56 1 990
mp 56 9145 9146
intro 9147
gen 9148
mp 98 9144 9149
intro 9150
spec 90 51 990
mp 53 9152 7873
intro 9153
gen 9154
mp 93 9151 9155
intro 9156
* 69 203
* 17 231
= 9158 9159
imp 84 9160
all 9161
* 59 0
* 5 9135
= 9163 9164
ind 84
* 69 0
= 9167 1
= 2800 70
= 1 5346
refl 9135
law 9171
subst 9170 9135 0 9139 9172
refl 5346
law 9174
subst 9169 0 9135 9173 9175
= 1 2800
mul0 5
law 9178
subst 9177 5346 0 9179 9175
subst 2227 5346 9164 9176 9180
mul0 59
law 9182
subst 9168 0 9164 9181 9183
mp 9165 9166 9184
* 536 6
= 9186 1
+ 82 69
* 536 5
+ 9189 536
= 9190 1
+ 83 69
* 122 69
+ 9193 536
= 9194 1
+ 59 5
* 17 9196
+ 69 17
* 122 9198
= 9199 316
= 1 7784
mulS 5 1
law 9202
refl 231
law 9204
subst 9201 231 9196 9203 9205
refl 9197
law 9207
subst 9200 9196 231 9206 9208
= 1 9199
* 122 295
+ 9193 316
= 9211 9212
* 137 8
+ 467 469
= 9214 9215
all 9216
spec 74 17 990
spec 9217 59 9218
spec 9213 5 9219
subst 9210 9197 9192 9220 9208
subst 9195 9197 9159 9209 9221
+ 1 536
= 9190 9223
refl 9188
law 9225
subst 9224 82 83 990 9226
subst 9191 9192 9159 9222 9227
mulS 69 1
law 9229
subst 9187 9188 9159 9228 9230
intro 9231
gen 9232
mp 9162 9185 9233
gen 9234
gen 9235
mp 87 9157 9236
intro 9237
* 6709 5
= 9239 1
* 1 18
* 5 6709
= 9242 1
+ 1565 64
+ 891 884
= 9245 1
+ 70 64
+ 158 884
= 9248 2734
spec 66 1 990
spec 65 5 9250
refl 9247
law 9252
subst 9249 64 59 9251 9253
= 9245 7871
spec 65 17 9250
refl 9244
law 9257
subst 9255 1565 70 9256 9258
subst 9246 9247 77 9254 9259
* 5 123
+ 891 59
= 9261 9262
spec 73 17 7880
spec 9263 5 9264
subst 9243 9244 77 9260 9265
* 6709 1
* 1 6709
= 9267 9268
spec 66 18 990
spec 9269 1 9270
subst 9240 9241 77 9266 9271
gen 9272
gen 9273
gen 9274
mp 81 9238 9275
intro 9276
* 17 8022
+ 69 230
= 9278 9279
imp 72 9280
all 9281
* 5 7216
+ 59 5346
= 9283 9284
ind 72
* 17 5777
= 9287 1
= 69 1
+ 59 0
+ 69 0
= 9291 295
refl 9290
law 9293
subst 9292 0 5346 9180 9294
= 1 9291
add0 59
law 9297
subst 9296 9290 59 9298 9294
subst 9289 9290 9284 9295 9299
= 9287 70
refl 9283
law 9302
subst 9301 7216 1 7220 9303
subst 9288 59 9284 9300 9304
mp 9285 9286 9305
* 122 8037
= 9307 1
* 17 9
* 122 8035
= 9310 1
+ 68 17
* 122 18
+ 9313 122
= 9314 1
+ 71 17
+ 536 158
+ 9317 122
= 9318 1
+ 70 17
+ 69 9320
+ 158 122
+ 536 9322
= 9323 537
mulS 17 1
law 9325
subst 7699 230 9320 9326 7701
refl 9321
law 9328
subst 9324 9320 230 9327 9329
+ 9317 1
+ 536 2734
= 9331 9332
+ 4436 1
+ 594 8
= 9334 9335
all 9336
spec 23 69 990
spec 9337 70 9338
spec 9333 17 9339
subst 9319 9321 9279 9330 9340
= 9314 6263
refl 9312
law 9343
subst 9342 68 71 990 9344
subst 9315 9316 9279 9341 9345
mulS 17 8
law 9347
subst 9311 9312 9279 9346 9348
= 9307 316
refl 9278
law 9351
subst 9350 8022 9 8040 9352
subst 9308 9309 9279 9349 9353
intro 9354
gen 9355
mp 9282 9306 9356
gen 9357
gen 9358
mp 75 9277 9359
intro 9360
* 203 5
= 231 9362
imp 65 9363
all 9364
= 9135 48
ind 65
= 5346 1
subst 2719 48 0 2717 2721
subst 9368 0 48 9369 9139
mp 9366 9367 9370
= 7784 1
= 9198 1
+ 64 5
* 6 17
= 1 9375
spec 62 1 990
spec 61 5 9377
refl 9362
law 9379
subst 9376 9362 9374 9378 9380
= 9198 42
refl 9196
law 9383
subst 9382 59 64 990 9384
subst 9373 9374 9362 9381 9385
subst 9372 9196 9362 9386 9203
intro 9387
gen 9388
mp 9365 9371 9389
gen 9390
mp 67 9361 9391
intro 9392
* 6 203
+ 231 203
= 9394 9395
imp 61 9396
all 9397
+ 9135 0
= 7465 9399
ind 61
= 7469 1
+ 5346 0
= 1 9403
add0 9135
law 9405
refl 9399
law 9407
subst 9404 9399 9135 9406 9408
subst 2227 9135 9399 9409 9173
subst 9402 0 9399 9410 7473
mp 9400 9401 9411
* 178 6
= 9413 1
+ 4726 178
= 9415 1
+ 60 6
+ 69 5
+ 9418 178
= 9419 1
+ 60 5
s 9421
+ 9418 17
s 9423
= 9424 1
+ 9196 1
s 9426
+ 9198 5
s 9428
= 9429 1
+ 9196 203
+ 9198 6
= 9432 8308
refl 9431
law 9434
subst 9433 9196 231 9206 9435
= 1 9432
addS 9196 1
law 9438
subst 9437 9431 9427 9439 9435
subst 9430 9431 9395 9436 9440
= 9424 203
+ 9418 1
+ 295 5
= 9443 9444
+ 4370 1
+ 537 5
= 9446 9447
all 9448
spec 29 59 990
spec 9449 1 9450
spec 9445 5 9451
refl 9422
law 9453
subst 9442 9421 9426 9452 9454
subst 9425 9427 9395 9441 9455
addS 60 5
law 9457
subst 9420 9422 9395 9456 9458
= 9415 8312
subst 9460 58 60 990 7600
subst 9416 9417 9395 9459 9461
mulS 6 1
law 9463
subst 9414 7598 9395 9462 9464
intro 9465
gen 9466
mp 9398 9412 9467
gen 9468
mp 63 9393 9469
intro 9470
* 51 203
= 9472 203
imp 56 9473
all 9474
* 51 0
= 9476 0
ind 56
mul0 51
law 9479
mp 9477 9478 9480
* 51 6
= 9482 1
+ 55 51
* 51 5
+ 9485 51
= 9486 1
+ 55 0
s 9488
+ 9485 0
s 9490
= 9491 1
s 55
s 9485
= 9494 203
refl 9493
law 9496
subst 9495 55 1 990 9497
= 9491 203
add0 55
law 9500
refl 9489
law 9502
subst 9499 9488 55 9501 9503
subst 9492 9493 203 9498 9504
addS 55 0
law 9506
subst 9487 9489 203 9505 9507
mulS 51 1
law 9509
subst 9483 9484 203 9508 9510
intro 9511
gen 9512
mp 9475 9481 9513
mp 57 9471 9514
intro 9515
= 2032 1
+ 9135 1
+ 5346 5
= 9519 1
= 9519 13
refl 9518
law 9522
subst 9521 9135 0 9139 9523
subst 9520 2 1 4379 9524
mulS 1 0
law 9526
subst 9517 9518 1 9525 9527
gen 9528
mp 54 9516 9529
intro 9530
* 0 203
= 9532 0
imp 49 9533
all 9534
* 0 0
= 9536 0
ind 49
mul0 0
law 9539
mp 9537 9538 9540
* 0 6
= 9542 1
+ 48 0
+ 2718 0
= 9545 1
add0 48
law 9547
subst 9546 48 0 990 9548
mulS 0 1
law 9550
subst 9543 9544 0 9549 9551
intro 9552
gen 9553
mp 9535 9541 9554
mp 50 9531 9555
intro 9556
= 123 25
imp 9558 7708
= 138 8
imp 9560 4455
all 9561
spec 40 17 990
spec 9562 5 9563
spec 9559 1 9564
= 145 1
= 6228 1
spec 14 5 7210
subst 9567 13 8 9568 990
subst 9566 42 8 9569 6266
mp 36 9565 9570
intro 9571
gen 9572
gen 9573
gen 9574
mp 47 9557 9575
intro 9576
+ 17 203
= 9578 8022
imp 9579 37
imp 38 9580
all 9581
= 5777 7216
imp 9583 114
ind 38
subst 9113 7216 1 7220 990
subst 610 5777 1 9586 8326
intro 9587
mp 9584 9585 9588
= 8389 9
inj 25 8
law 9591
+ 122 6
= 9593 1
subst 9594 8022 9 8040 990
= 1 9593
addS 17 1
law 9597
refl 9578
law 9599
subst 9596 9578 8389 9598 9600
subst 8392 9578 9 9595 9601
mp 9590 9592 9602
mp 36 990 9603
intro 9604
intro 9605
gen 9606
mp 9582 9589 9607
gen 9608
gen 9609
mp 41 9577 9610
intro 9611
+ 122 18
= 9613 1
+ 6709 5
= 9615 1
+ 6677 1
+ 6796 1
+ 17 123
= 9618 9619
spec 8519 17 8520
spec 9620 1 9621
= 9615 13
spec 6264 5 6265
refl 19
law 9625
subst 9623 18 6677 9624 9626
subst 9616 9617 31 9622 9627
= 1 9615
+ 6709 1
+ 122 25
= 9630 9631
= 6734 7959
all 9633
spec 23 17 990
spec 9634 5 9635
spec 9632 1 9636
subst 9629 19 20 9637 9626
subst 9614 19 31 9628 9638
gen 9639
gen 9640
gen 9641
mp 35 9612 9642
intro 9643
+ 17 13
+ 145 17
= 1 9646
spec 9634 1 9635
spec 8518 5 9648
refl 26
law 9650
subst 9647 26 9645 9649 9651
= 9613 123
refl 20
law 9654
subst 9653 8 13 6699 9655
subst 9614 9645 26 9652 9656
subst 9616 20 26 9657 9637
gen 9658
gen 9659
gen 9660
mp 30 9644 9661
intro 9662
+ 18 203
+ 17 8022
= 9664 9665
imp 21 9666
all 9667
+ 8 0
+ 5 7216
= 9669 9670
ind 21
+ 18 0
= 9673 1
= 18 25
= 1 5777
refl 7216
law 9677
subst 9676 7216 1 7220 9678
refl 8
law 9680
subst 9675 1 7216 9679 9681
add0 8
law 9683
subst 9674 8 9670 9682 9684
mp 9671 9672 9685
+ 6709 6
= 9687 1
s 19
s 9615
= 9690 1
s 20
s 9613
= 9693 1
+ 17 9
+ 122 8035
= 9696 123
refl 9695
law 9698
subst 9697 9 8022 8043 9699
= 1 9696
addS 17 8
law 9702
subst 9701 9695 9692 9703 9699
subst 9694 9695 9665 9700 9704
= 9690 203
refl 9689
law 9707
subst 9706 19 20 990 9708
subst 9691 9692 9665 9705 9709
addS 18 1
law 9711
subst 9688 9689 9665 9710 9712
intro 9713
gen 9714
mp 9668 9686 9715
gen 9716
gen 9717
mp 24 9663 9718
intro 9719
+ 203 5
= 8022 9721
imp 14 9722
all 9723
= 7216 2
ind 14
= 1 6735
refl 2
law 9728
subst 9727 2 1 4379 9729
subst 9111 1 2 9730 7220
mp 9725 9726 9731
s 13
+ 6 17
= 1 9734
spec 11 1 990
spec 10 5 9736
refl 9721
law 9738
subst 9735 9721 9733 9737 9739
= 8035 203
refl 9
law 9742
subst 9741 8 13 990 9743
subst 8036 9733 9721 9740 9744
subst 8320 9 9721 9745 8040
intro 9746
gen 9747
mp 9724 9732 9748
gen 9749
mp 16 9720 9750
intro 9751
+ 6 203
s 8022
= 9753 9754
imp 10 9755
all 9756
+ 203 0
= 9758 7217
ind 10
+ 6 0
= 9761 1
subst 8261 1 7216 9679 8283
add0 203
law 9764
subst 9762 203 7217 9763 9765
mp 9759 9760 9766
+ 178 6
= 9768 1
s 7
s 8321
= 9771 1
s 9
s 8035
= 9774 203
refl 9773
law 9776
subst 9775 9 8022 8043 9777
= 9771 203
refl 9770
law 9780
subst 9779 7 9 990 9781
subst 9772 9773 9754 9778 9782
addS 6 1
law 9784
subst 9769 9770 9754 9783 9785
intro 9786
gen 9787
mp 9757 9767 9788
gen 9789
mp 12 9752 9790
intro 9791
+ 0 203
= 9793 203
imp 3 9794
all 9795
+ 0 0
= 9797 0
ind 3
add0 0
law 9800
mp 9798 9799 9801
+ 0 6
= 9803 1
s 2
s 6735
= 9806 203
refl 9805
law 9808
subst 9807 2 1 990 9809
addS 0 1
law 9811
subst 9804 9805 203 9810 9812
intro 9813
gen 9814
mp 9796 9802 9815
mp 4 9792 9816"
open CloudProductKernel.ReplayBlock
theorem goalOk : allowed CloudProductKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take CloudProductKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take CloudProductKernel.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take CloudProductKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take CloudProductKernel.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take CloudProductKernel.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take CloudProductKernel.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take CloudProductKernel.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done CloudProductKernel.Theory.pa target part6.rest := by decide +kernel
theorem verified : CloudProductKernel.accept CloudProductKernel.Theory.pa target certificate := 
  finish CloudProductKernel.Theory.pa target certificate goalOk
    (link CloudProductKernel.Theory.pa target (start certificate) 24 result0
    (link CloudProductKernel.Theory.pa target part0.rest 10 result1
    (link CloudProductKernel.Theory.pa target part1.rest 12 result2
    (link CloudProductKernel.Theory.pa target part2.rest 7 result3
    (link CloudProductKernel.Theory.pa target part3.rest 8 result4
    (link CloudProductKernel.Theory.pa target part4.rest 15 result5
    (link CloudProductKernel.Theory.pa target part5.rest 10 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) :=
  CloudProductKernel.export_negative verified CloudProductKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) :=
  CloudProductKernel.export_correct verified CloudProductKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end CloudProductReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace CloudProductReplay
open CloudProductKernel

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

end CloudProductReplay
