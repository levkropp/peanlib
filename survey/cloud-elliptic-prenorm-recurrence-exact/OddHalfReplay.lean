-- Self-contained OddHalfKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace OddHalfKernel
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

end OddHalfKernel



namespace OddHalfKernel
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

end OddHalfKernel



namespace OddHalfKernel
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

end OddHalfKernel



namespace OddHalfKernel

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

end OddHalfKernel



namespace OddHalfKernel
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

end OddHalfKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace OddHalfKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``OddHalfKernel.Term.var
  | "z" => some ``OddHalfKernel.Term.zero
  | "s" => some ``OddHalfKernel.Term.succ
  | "+" => some ``OddHalfKernel.Term.add
  | "*" => some ``OddHalfKernel.Term.mul
  | "bot" => some ``OddHalfKernel.Form.bot
  | "=" => some ``OddHalfKernel.Form.eq
  | "in" => some ``OddHalfKernel.Form.mem
  | "imp" => some ``OddHalfKernel.Form.imp
  | "all" => some ``OddHalfKernel.Form.allN
  | "allS" => some ``OddHalfKernel.Form.allS
  | "refl" => some ``OddHalfKernel.Law.refl
  | "inj" => some ``OddHalfKernel.Law.injective
  | "nz" => some ``OddHalfKernel.Law.nonzero
  | "add0" => some ``OddHalfKernel.Law.addZero
  | "addS" => some ``OddHalfKernel.Law.addSucc
  | "mul0" => some ``OddHalfKernel.Law.mulZero
  | "mulS" => some ``OddHalfKernel.Law.mulSucc
  | "?" => some ``OddHalfKernel.Proof.hole
  | "hyp" => some ``OddHalfKernel.Proof.hyp
  | "law" => some ``OddHalfKernel.Proof.law
  | "intro" => some ``OddHalfKernel.Proof.intro
  | "mp" => some ``OddHalfKernel.Proof.app
  | "dne" => some ``OddHalfKernel.Proof.dne
  | "gen" => some ``OddHalfKernel.Proof.genN
  | "genS" => some ``OddHalfKernel.Proof.genS
  | "spec" => some ``OddHalfKernel.Proof.specN
  | "specS" => some ``OddHalfKernel.Proof.specS
  | "subst" => some ``OddHalfKernel.Proof.subst
  | "ind" => some ``OddHalfKernel.Proof.ind
  | "comp" => some ``OddHalfKernel.Proof.comp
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

end OddHalfKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace OddHalfKernel.ReplayBlock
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

end OddHalfKernel.ReplayBlock


namespace OddHalfReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : OddHalfKernel.Form :=
  peanis_table% "v n1
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
= 3 1
= 4 1
imp 12 13
+ 2 4
= 15 3
imp 16 8
all 17
imp 18 8
s 0
+ 20 4
= 21 3
imp 22 8
all 23
imp 24 8
* 3 0
+ 26 4
v n2
= 27 28
imp 29 8
imp 25 30
imp 31 8
imp 32 8
all 33
imp 34 8
imp 19 35
imp 36 8
imp 14 37
imp 38 8
= 6 0
imp 39 40
all 41
imp 11 42
all 43"
noncomputable def certificate : OddHalfKernel.Proof :=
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
imp 172 107
all 317
all 318
s 51
= 320 0
= 1 5
imp 321 322
= 215 320
imp 324 83
all 325
imp 326 83
= 7 320
imp 328 83
all 329
imp 330 83
* 320 1
+ 332 5
= 333 17
imp 334 83
all 335
imp 336 83
imp 337 83
imp 331 338
imp 339 83
imp 327 340
imp 341 83
imp 323 342
imp 343 83
= 1 51
imp 191 345
imp 344 346
all 347
all 348
+ 1 1
= 5 350
imp 351 83
all 352
imp 353 83
= 332 5
imp 355 83
all 356
imp 357 83
imp 354 358
imp 358 354
imp 360 83
imp 359 361
imp 362 83
all 363
= 8 0
imp 365 83
all 366
imp 367 83
imp 368 190
all 369
= 271 17
imp 371 83
all 372
imp 373 83
= 271 18
imp 375 83
all 376
imp 377 83
= 271 5
imp 379 83
all 380
imp 381 83
imp 378 382
imp 374 383
all 384
all 385
all 386
imp 378 374
imp 382 388
all 389
all 390
all 391
+ 17 147
+ 0 271
= 393 394
imp 395 83
all 396
imp 397 83
imp 398 83
all 399
imp 400 83
= 70 5
imp 402 83
all 403
imp 404 83
imp 401 405
all 406
all 407
* 126 5
+ 111 409
* 126 1
+ 17 411
= 410 412
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
+ 17 409
+ 111 411
= 420 421
imp 422 83
all 423
imp 424 83
imp 425 83
all 426
imp 427 83
imp 419 428
all 429
all 430
all 431
imp 264 289
= 7 126
imp 434 83
all 435
imp 436 83
* 111 17
+ 438 1
= 439 126
imp 440 83
imp 437 441
imp 442 83
imp 443 83
all 444
imp 445 83
imp 270 446
imp 447 83
imp 433 448
imp 449 83
imp 254 450
all 451
all 452
all 453
all 454
imp 289 190
imp 295 257
imp 457 83
imp 456 458
imp 459 83
imp 460 83
all 461
imp 462 83
all 463
all 464
imp 199 299
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 409 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 283 254
imp 450 525
imp 270 526
all 527
all 528
all 529
all 530
imp 283 251
imp 450 532
all 533
all 534
all 535
all 536
+ 126 271
= 393 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 311 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 405 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 405 401
all 593
all 594
+ 111 17
+ 596 411
= 410 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 382
imp 382 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 419 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 419 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 419 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 271
= 393 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 290
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 271 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 283 103
imp 764 765
all 766
all 767
all 768
all 769
= 300 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 299 775
imp 776 83
imp 295 777
imp 778 83
imp 456 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 311 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 289 265
= 300 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 299 812
imp 813 83
imp 295 814
imp 815 83
imp 807 816
imp 817 83
imp 818 290
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 344 190
all 826
imp 354 827
imp 827 354
imp 829 83
imp 828 830
imp 831 83
all 832
imp 354 83
imp 344 345
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 320 5
+ 843 51
= 332 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 350
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 332 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
= 844 1
imp 321 290
= 333 111
imp 871 83
all 872
imp 873 83
imp 874 83
imp 331 875
imp 876 83
imp 327 877
imp 878 83
imp 870 879
imp 880 83
imp 881 83
all 882
imp 818 83
all 884
imp 885 83
hyp
spec 315 5 887
spec 886 320 888
= 844 17
* 320 17
+ 891 51
= 892 1
+ 843 1
imp 321 289
+ 891 1
= 896 111
imp 897 83
imp 331 898
imp 899 83
imp 900 83
all 901
imp 902 83
imp 327 903
imp 904 83
imp 895 905
imp 906 83
imp 321 264
* 320 111
+ 909 1
= 910 126
imp 911 83
imp 331 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 327 917
imp 918 83
imp 908 919
imp 920 83
imp 321 265
= 333 126
imp 923 83
all 924
imp 925 83
imp 926 83
imp 331 927
imp 928 83
imp 327 929
imp 930 83
imp 922 931
imp 932 83
imp 933 897
imp 921 934
= 896 471
imp 936 83
imp 331 937
imp 938 83
imp 939 83
all 940
imp 941 83
imp 327 942
imp 943 83
imp 895 944
imp 945 83
= 1 126
imp 321 947
= 333 471
imp 949 83
all 950
imp 951 83
imp 952 83
imp 331 953
imp 954 83
imp 327 955
imp 956 83
imp 948 957
imp 958 83
= 894 126
imp 959 960
imp 946 961
all 962
= 439 728
imp 964 83
imp 437 965
imp 966 83
imp 967 83
all 968
imp 969 83
imp 270 970
imp 971 83
imp 433 972
imp 973 83
= 1 471
imp 264 975
= 272 728
imp 977 83
all 978
imp 979 83
imp 980 83
imp 249 981
imp 982 83
imp 270 983
imp 984 83
imp 976 985
imp 986 83
= 250 471
imp 987 988
imp 974 989
all 990
all 991
spec 536 17 887
spec 992 320 993
spec 963 5 994
spec 935 1 995
mp 907 996 887
mp 881 997 887
= 892 896
imp 933 345
= 111 350
imp 1001 83
all 1002
imp 1003 83
imp 1004 83
all 1000
imp 1005 1006
imp 1006 1005
imp 1008 83
imp 1007 1009
spec 841 17 887
mp 1007 887 887
intro 1012
intro 1013
mp 1010 1011 1014
intro 1015
dne 1016
= 111 858
imp 1018 83
all 1019
imp 1020 83
imp 1005 1021
imp 1021 1005
imp 1023 83
imp 1022 1024
spec 867 17 887
mp 1023 887 887
intro 1027
intro 1028
mp 1025 1026 1029
intro 1030
dne 1031
mp 1021 1032 887
mp 1005 1017 1033
spec 1000 1 1034
mp 881 1035 887
refl 1
law 1037
subst 322 1 51 1036 1038
refl 844
law 1040
subst 999 51 1 1039 1041
subst 893 894 17 998 1042
mp 890 887 1043
intro 1044
gen 1045
mp 883 889 1046
intro 1047
dne 1048
refl 858
law 1050
subst 869 858 5 1049 1051
intro 1052
gen 1053
intro 1054
gen 1055
intro 1056
imp 321 190
= 894 17
imp 1059 83
imp 331 1060
imp 1061 83
imp 1062 83
all 1063
imp 1064 83
imp 327 1065
imp 1066 83
imp 1058 1067
imp 1068 83
imp 1069 83
all 1070
spec 464 1 887
spec 463 320 1072
= 17 858
imp 1074 83
all 1075
imp 1076 83
= 17 844
spec 1019 5 887
= 1 892
mp 1005 1017 887
spec 1000 1 1081
mp 881 1082 887
subst 322 1 51 1083 1038
subst 999 51 1 1084 1041
subst 893 894 17 998 1085
subst 1080 844 17 1086 1041
mp 1078 1079 1087
intro 1088
mp 1021 887 1089
intro 1090
gen 1091
mp 883 889 1092
intro 1093
dne 1094
mp 1077 887 1095
intro 1096
gen 1097
mp 1071 1073 1098
intro 1099
dne 1100
intro 1101
mp 863 887 1102
= 17 350
imp 1104 83
all 1105
imp 1106 83
imp 1107 83
refl 5
law 1109
subst 290 5 858 887 1110
spec 856 1 887
subst 834 858 5 1111 1112
mp 1108 887 1113
intro 1114
gen 1115
mp 861 887 1116
intro 1117
dne 1118
intro 1119
mp 864 1103 1120
intro 1121
gen 1122
mp 868 1057 1123
intro 1124
spec 850 1 887
imp 855 849
imp 849 855
imp 1128 83
imp 1127 1129
spec 363 858 887
mp 1127 887 887
intro 1132
intro 1133
mp 1130 1131 1134
intro 1135
dne 1136
mp 855 1137 887
mp 849 1126 1138
intro 1139
gen 1140
mp 857 1125 1141
intro 1142
= 332 892
imp 1144 83
spec 847 5 887
spec 1145 1 1146
mp 845 1147 887
mp 83 887 1148
intro 1149
gen 1150
mp 847 887 1151
intro 1152
dne 1153
intro 1154
gen 1155
mp 851 1143 1156
intro 1157
imp 203 83
s 892
+ 1160 1
= 1161 892
imp 1162 83
all 1163
imp 1164 83
spec 180 844 887
+ 892 1
= 1167 892
imp 1168 83
all 1169
imp 1170 83
+ 909 51
s 1172
+ 1173 1
= 1174 1172
imp 1175 83
all 1176
imp 1177 83
+ 1172 1
= 1179 5
imp 1180 83
all 1181
imp 1182 83
= 1174 5
imp 1184 83
all 1185
imp 1186 83
imp 1183 1187
imp 1178 1188
* 320 126
+ 1190 51
s 1191
+ 1192 1
= 1193 17
imp 1194 83
all 1195
imp 1196 83
= 1193 5
imp 1198 83
all 1199
imp 1200 83
imp 107 1201
imp 1197 1202
all 1203
s 844
spec 124 1205 887
spec 1204 844 1206
spec 1189 844 1207
* 320 167
+ 1209 1
= 1210 892
imp 1211 83
all 1212
imp 1213 83
= 1161 1209
imp 1215 83
all 1216
imp 1217 83
* 320 227
= 1174 1219
imp 1220 83
all 1221
imp 1222 83
+ 1219 1
= 1224 5
imp 1225 83
all 1226
imp 1227 83
imp 1228 1187
imp 1223 1229
* 320 6
spec 1204 1231 1206
spec 1230 844 1232
= 1205 1231
= 1160 1
imp 1235 1187
spec 109 1205 887
spec 1236 1231 1237
+ 5 5
+ 51 1239
+ 51 1240
= 1 1209
= 1209 1
+ 51 51
+ 51 5
* 1244 1245
+ 51 17
* 1244 1247
= 1248 1
+ 1245 1245
+ 1247 1247
= 1251 1
+ 5 1245
+ 51 1253
+ 17 1247
+ 51 1255
= 1256 215
+ 17 215
+ 51 25
= 1258 1259
+ 111 8
+ 5 112
= 1261 1262
all 1263
spec 34 5 887
spec 1264 51 1265
spec 1260 5 1266
refl 1254
law 1268
subst 1257 1253 1240 1267 1269
+ 1247 1
= 1271 1259
+ 1245 1
+ 51 8
= 1273 1274
all 1275
spec 23 51 887
spec 1276 5 1277
spec 1272 1245 1278
subst 1252 1254 1241 1270 1279
* 51 1245
+ 1281 1281
* 51 1247
+ 1283 1283
= 1284 1
+ 1245 1281
+ 1247 1283
= 1287 1271
= 1283 1
* 51 51
* 51 5
+ 1290 1291
* 51 17
+ 1290 1293
= 1294 1
+ 51 1291
+ 51 1293
= 1297 215
spec 56 5 887
refl 1296
law 1300
subst 1298 1291 5 1299 1301
+ 1 1293
= 1294 1303
spec 56 51 887
refl 1292
law 1306
subst 1304 1290 51 1305 1307
subst 1295 1296 1245 1302 1308
* 51 215
+ 1290 55
= 1310 1311
* 51 8
+ 1291 55
= 1313 1314
all 1315
spec 74 51 887
spec 1316 51 1317
spec 1312 5 1318
subst 1289 1292 1245 1309 1319
refl 1286
law 1321
subst 1288 1281 1245 1320 1322
+ 1 1283
= 1284 1324
refl 1282
law 1326
subst 1325 1281 1245 1320 1327
subst 1285 1286 1250 1323 1328
* 1244 1
+ 55 55
= 1330 1331
* 1245 1
+ 55 59
= 1333 1334
all 1335
spec 80 51 887
spec 1336 51 1337
spec 1332 1245 1338
subst 1249 1282 1250 1329 1339
subst 1249 1250 1241 1280 1340
* 1244 6
* 1244 167
= 1343 1330
= 167 1
+ 5 51
= 25 42
spec 15 5 887
spec 1347 51 1348
+ 17 51
= 1 1350
= 1350 1
+ 5 0
s 1353
+ 17 0
s 1355
= 1356 192
add0 5
law 1358
refl 1354
law 1360
subst 1357 1353 5 1359 1361
addS 5 0
law 1363
subst 1352 1354 6 1362 1364
refl 1346
law 1366
subst 1351 1346 6 1365 1367
subst 1345 1346 1245 1349 1368
refl 1342
law 1370
subst 1344 6 1245 1369 1371
* 1 167
= 1209 1373
= 1 1244
= 1244 1
+ 51 0
s 1377
= 1378 192
add0 51
law 1380
refl 1378
law 1382
subst 1379 1377 51 1381 1383
addS 51 0
law 1385
subst 1376 1378 320 1384 1386
refl 1244
law 1388
subst 1375 1244 320 1387 1389
refl 1231
law 1391
subst 1374 320 1244 1390 1392
subst 1243 1342 1246 1372 1393
subst 1243 1246 1241 1341 1394
subst 1242 1231 1241 1395 1392
+ 1240 51
+ 17 17
+ 51 1398
+ 1399 51
= 1400 1
+ 1239 51
+ 51 1402
+ 1398 51
+ 51 1404
= 1405 215
= 1404 1
+ 5 1346
+ 17 1350
= 1409 25
refl 1408
law 1411
subst 1410 1346 1245 1349 1412
+ 1398 1
+ 17 25
= 1414 1415
= 158 1261
all 1417
spec 23 5 887
spec 1418 5 1419
spec 1416 51 1420
subst 1407 1408 1253 1413 1421
subst 1407 1253 1240 1267 1422
refl 1403
law 1424
subst 1406 1402 1240 1423 1425
+ 1399 1
+ 51 1414
= 1427 1428
spec 1276 1239 1277
spec 1429 51 1430
subst 1401 1403 1241 1426 1431
s 1240
= 1 1400
+ 1240 0
s 1435
+ 1399 0
s 1437
= 1438 192
add0 1240
law 1440
refl 1436
law 1442
subst 1439 1435 1240 1441 1443
addS 1240 0
law 1445
subst 1401 1436 1433 1444 1446
refl 1397
law 1448
subst 1434 1397 1433 1447 1449
= 1160 192
+ 1 51
= 892 1452
= 891 1
* 1244 5
* 1244 17
= 1456 1
+ 1291 1291
+ 1293 1293
= 1459 1
+ 5 1291
+ 17 1293
= 1462 25
refl 1461
law 1464
subst 1463 1291 5 1299 1465
= 1459 1303
refl 1458
law 1468
subst 1467 1291 5 1299 1469
subst 1460 1461 1239 1466 1470
spec 1332 5 1338
subst 1457 1458 1239 1471 1472
* 1 17
= 891 1474
refl 843
law 1476
subst 1475 320 1244 1390 1477
subst 1454 1455 1239 1473 1478
subst 1453 843 1239 1479 1041
subst 893 1402 1240 1423 1480
refl 1205
law 1482
subst 1451 844 1240 1481 1483
subst 1235 1433 1397 1450 1484
subst 1235 1397 1241 1432 1485
subst 1235 1241 1231 1396 1486
mp 1234 1238 1487
mp 1218 1233 1488
= 894 892
imp 1490 83
all 1491
imp 1492 83
= 1210 843
imp 1494 83
all 1495
imp 1496 83
= 1224 891
imp 1498 83
all 1499
imp 1500 83
= 896 5
imp 1502 83
all 1503
imp 1504 83
imp 1505 1228
imp 1501 1506
* 320 469
+ 1508 1
= 1509 17
imp 1510 83
all 1511
imp 1512 83
= 1509 5
imp 1514 83
all 1515
imp 1516 83
imp 107 1517
imp 1513 1518
all 1519
spec 124 1231 887
spec 1520 332 1521
spec 1507 844 1522
+ 320 1
= 1524 320
imp 1525 83
all 1526
imp 1527 83
= 492 5
imp 1529 83
all 1530
imp 1531 83
= 1224 843
imp 1533 83
all 1534
imp 1535 83
imp 1532 1536
imp 1528 1537
= 896 843
imp 1539 83
all 1540
imp 1541 83
imp 107 1542
imp 1528 1543
all 1544
= 1524 111
imp 1546 83
all 1547
imp 1548 83
= 896 147
imp 1550 83
all 1551
imp 1552 83
imp 107 1553
imp 1549 1554
all 1555
all 1556
spec 156 320 887
spec 1557 320 1558
spec 1545 6 1559
spec 1538 1 1560
spec 91 320 887
mp 1528 1561 1562
spec 467 1 887
spec 466 5 1564
mp 1159 1565 887
mp 185 1563 1566
mp 1497 1523 1567
= 843 1
imp 1569 1505
spec 109 332 887
spec 1570 844 1571
mp 845 1572 887
mp 1493 1568 1573
mp 1214 1489 1574
mp 1165 1208 1575
spec 91 844 887
mp 1171 1576 1577
mp 1165 1166 1578
mp 83 887 1579
intro 1580
s 891
+ 1582 1
= 1583 891
imp 1584 83
all 1585
imp 1586 83
spec 180 843 887
= 896 891
imp 1589 83
all 1590
imp 1591 83
s 909
+ 1593 1
= 1594 909
imp 1595 83
all 1596
imp 1597 83
= 910 5
imp 1599 83
all 1600
imp 1601 83
= 1594 5
imp 1603 83
all 1604
imp 1605 83
imp 1602 1606
imp 1598 1607
s 1190
+ 1609 1
= 1610 17
imp 1611 83
all 1612
imp 1613 83
= 1610 5
imp 1615 83
all 1616
imp 1617 83
imp 107 1618
imp 1614 1619
all 1620
s 843
spec 124 1622 887
spec 1621 843 1623
spec 1608 843 1624
= 894 891
imp 1626 83
all 1627
imp 1628 83
= 1583 843
imp 1630 83
all 1631
imp 1632 83
= 1594 891
imp 1634 83
all 1635
imp 1636 83
imp 1505 1606
imp 1637 1638
spec 1621 332 1623
spec 1639 843 1640
= 1622 332
= 1582 1
imp 1643 1606
spec 109 1622 887
spec 1644 332 1645
= 1 843
refl 332
law 1648
subst 1647 332 844 887 1649
subst 1080 844 1240 1481 1041
s 1239
= 1 1404
+ 1239 0
s 1654
+ 1398 0
s 1656
= 1657 192
add0 1239
law 1659
refl 1655
law 1661
subst 1658 1654 1239 1660 1662
addS 1239 0
law 1664
subst 1407 1655 1652 1663 1665
refl 1402
law 1667
subst 1653 1402 1652 1666 1668
= 1582 192
refl 1622
law 1671
subst 1670 843 1239 1479 1672
subst 1643 1652 1402 1669 1673
subst 1643 1402 1240 1423 1674
subst 1643 1240 844 1651 1675
subst 1643 844 332 1650 1676
mp 1642 1646 1677
mp 1633 1641 1678
spec 1545 1 1559
spec 1544 5 1680
mp 1528 1681 1562
mp 203 1682 887
mp 1629 1679 1683
mp 1587 1625 1684
spec 91 843 887
mp 1592 1685 1686
mp 1587 1588 1687
mp 83 887 1688
intro 1689
mp 1159 1581 1690
intro 1691
dne 1692
intro 1693
gen 1694
gen 1695
mp 848 1158 1696
intro 1697
imp 881 346
spec 348 5 887
spec 1699 1 1700
mp 344 1701 887
= 332 17
imp 1703 83
all 1704
imp 1705 83
imp 1107 1706
imp 1706 1107
imp 1708 83
imp 1707 1709
spec 363 5 887
mp 1708 887 887
intro 1712
intro 1713
mp 1710 1711 1714
intro 1715
dne 1716
imp 190 1706
imp 1706 190
imp 1719 83
imp 1718 1720
= 332 111
imp 1722 83
all 1723
imp 1724 83
imp 190 1725
imp 1725 190
imp 1727 83
imp 1726 1728
imp 1729 83
imp 881 1730
= 70 126
imp 1732 83
all 1733
imp 1734 83
imp 190 1735
imp 1735 190
imp 1737 83
imp 1736 1738
imp 1739 83
imp 818 1740
all 1741
spec 796 5 887
spec 1742 320 1743
spec 1731 1 1744
mp 344 1745 887
mp 1718 887 887
intro 1747
intro 1748
mp 1721 1746 1749
intro 1750
dne 1751
mp 190 1752 887
mp 1706 1717 1753
mp 1107 887 1754
intro 1755
mp 191 1702 1756
intro 1757
gen 1758
intro 1759
mp 837 887 1760
imp 344 83
all 1762
spec 315 1 887
spec 314 320 1764
= 0 51
= 215 51
imp 1767 83
all 1768
imp 1769 83
= 0 1
imp 1771 83
imp 219 1772
spec 188 0 887
spec 1773 51 1774
spec 225 0 887
mp 1770 1775 1776
imp 881 345
spec 1778 1 887
mp 344 1779 887
imp 881 190
all 1781
imp 1107 1782
imp 1782 1107
imp 1784 83
imp 1783 1785
spec 832 5 887
mp 1783 887 887
intro 1788
intro 1789
mp 1786 1787 1790
intro 1791
dne 1792
mp 1107 1793 887
spec 1781 1 1794
mp 344 1795 887
subst 322 1 0 1796 1038
subst 1771 1 51 1780 1797
mp 1766 1777 1798
mp 83 887 1799
intro 1800
gen 1801
mp 1763 1765 1802
intro 1803
dne 1804
intro 1805
intro 1806
mp 838 1761 1807
intro 1808
gen 1809
mp 842 1698 1810
intro 1811
+ 17 843
+ 0 332
= 1813 1814
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
all 1819
imp 1820 83
+ 111 69
+ 0 70
= 1822 1823
imp 1824 83
all 1825
imp 1826 83
imp 1827 83
all 1828
imp 1829 83
imp 311 190
all 1831
imp 219 1832
imp 1830 1833
spec 824 1 887
spec 823 0 1835
spec 1834 320 1836
imp 358 1821
spec 594 320 887
spec 1838 1 1839
spec 363 1 887
mp 359 887 887
intro 1842
intro 1843
mp 362 1841 1844
intro 1845
dne 1846
mp 354 1847 887
mp 358 1840 1848
mp 1821 1837 1849
= 1244 320
spec 325 51 887
= 1 320
refl 320
law 1854
subst 1853 320 1244 1390 1855
mp 1851 1852 1856
intro 1857
mp 327 1850 1858
intro 1859
mp 828 887 1860
mp 360 887 887
intro 1862
intro 1863
mp 362 1841 1864
intro 1865
dne 1866
imp 1821 358
spec 407 320 887
spec 1868 1 1869
+ 111 843
= 1871 1814
imp 1872 83
all 1873
imp 1874 83
imp 1875 83
all 1876
imp 1877 83
+ 126 843
+ 17 332
= 1879 1880
imp 1881 83
all 1882
imp 1883 83
imp 1884 83
all 1885
imp 1886 83
spec 1781 1 887
mp 344 1888 887
+ 111 332
= 1813 1890
imp 1891 83
all 1892
imp 1893 83
imp 1894 83
all 1895
imp 1896 83
= 1871 1880
imp 1898 83
all 1899
imp 1900 83
imp 1901 83
all 1902
imp 1903 83
imp 1904 1897
all 1905
spec 431 320 887
spec 1906 1 1907
spec 1905 5 1908
+ 126 332
= 1813 1910
imp 1911 83
all 1912
imp 1913 83
imp 1914 83
all 1915
imp 1916 83
imp 881 1917
+ 471 271
= 393 1919
imp 1920 83
all 1921
imp 1922 83
imp 1923 83
all 1924
imp 1925 83
imp 818 1926
all 1927
spec 548 5 887
spec 1928 320 1929
spec 1918 1 1930
mp 344 1931 887
mp 1897 1909 1932
subst 1887 1 0 1889 1933
mp 1878 887 1934
intro 1935
gen 1936
mp 1763 1765 1937
intro 1938
dne 1939
mp 1821 1870 1940
mp 358 1867 1941
intro 1942
mp 829 1861 1943
intro 1944
gen 1945
mp 833 1812 1946
intro 1947
= 492 17
imp 1949 83
all 1950
imp 1951 83
= 168 126
imp 1953 83
all 1954
imp 1955 83
imp 437 103
imp 1956 1957
imp 651 1958
all 1959
spec 641 5 887
spec 1960 1 1961
spec 639 17 1962
+ 471 147
= 1964 538
imp 1965 83
all 1966
imp 1967 83
imp 1968 83
all 1969
imp 1970 83
+ 728 411
= 410 1972
imp 1973 83
all 1974
imp 1975 83
imp 1976 83
all 1977
imp 1978 83
+ 728 409
= 1980 412
imp 1981 83
all 1982
imp 1983 83
imp 1984 83
all 1985
imp 1986 83
imp 1987 419
imp 1979 1988
+ 126 729
+ 111 731
= 1990 1991
imp 1992 83
all 1993
imp 1994 83
imp 1995 83
all 1996
imp 1997 83
+ 111 729
+ 17 731
= 1999 2000
imp 2001 83
all 2002
imp 2003 83
imp 2004 83
all 2005
imp 2006 83
= 1990 2000
imp 2008 83
all 2009
imp 2010 83
imp 2011 83
all 2012
imp 2013 83
imp 2007 2014
imp 1998 2015
all 2016
all 2017
spec 663 5 887
spec 2018 1 2019
spec 661 111 2020
spec 1989 17 2021
imp 264 947
= 272 471
imp 2024 83
all 2025
imp 2026 83
imp 2027 83
imp 249 2028
imp 2029 83
imp 270 2030
imp 2031 83
imp 2023 2032
imp 2033 83
= 420 1972
imp 2035 83
all 2036
imp 2037 83
imp 2038 83
all 2039
imp 2040 83
imp 2034 2041
imp 289 975
= 300 728
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
imp 299 2048
imp 2049 83
imp 295 2050
imp 2051 83
imp 2043 2052
imp 2053 83
v n7
+ 2055 271
= 393 2056
imp 2057 83
all 2058
imp 2059 83
imp 2060 83
all 2061
imp 2062 83
imp 2054 2063
all 2064
spec 548 111 887
spec 2065 5 2066
spec 2042 1 2067
mp 818 2068 887
mp 1926 2022 2069
mp 1971 2070 887
mp 545 1963 2071
mp 815 887 887
intro 2073
intro 2074
mp 817 887 2075
intro 2076
dne 2077
= 215 227
imp 2079 83
all 2080
imp 2081 83
= 215 469
imp 2083 83
all 2084
imp 2085 83
= 470 5
imp 2087 83
all 2088
imp 2089 83
imp 2090 219
imp 2086 2091
imp 107 219
imp 295 2093
all 2094
spec 124 51 887
spec 2095 167 2096
spec 2092 5 2097
= 2 111
imp 2099 83
all 2100
imp 2101 83
imp 96 225
spec 174 0 887
spec 2103 17 2104
spec 96 17 887
mp 2102 2105 2106
mp 2082 2098 2107
mp 1952 2108 887
mp 295 2078 2109
mp 299 887 887
intro 2111
intro 2112
mp 813 2110 2113
intro 2114
dne 2115
mp 299 2072 2116
mp 1952 2117 887
intro 2118
gen 2119
intro 2120
intro 2121
gen 2122
gen 2123
gen 2124
mp 825 1948 2125
intro 2126
+ 126 147
= 2128 394
imp 2129 83
all 2130
imp 2131 83
imp 2132 83
all 2133
imp 2134 83
+ 0 411
= 420 2136
imp 2137 83
all 2138
imp 2139 83
imp 2140 83
all 2141
imp 2142 83
imp 2143 382
spec 407 5 887
spec 2144 17 2145
+ 471 409
= 2147 412
imp 2148 83
all 2149
imp 2150 83
imp 2151 83
all 2152
imp 2153 83
+ 17 562
= 2155 575
imp 2156 83
all 2157
imp 2158 83
imp 2159 83
all 2160
imp 2161 83
imp 651 2162
all 2163
spec 431 5 887
spec 2164 1 2165
spec 429 17 2166
+ 471 411
= 420 2168
imp 2169 83
all 2170
imp 2171 83
imp 2172 83
all 2173
imp 2174 83
imp 283 2175
imp 289 947
= 300 471
imp 2178 83
all 2179
imp 2180 83
imp 2181 83
imp 299 2182
imp 2183 83
imp 295 2184
imp 2185 83
imp 2177 2186
imp 2187 83
+ 728 271
= 393 2189
imp 2190 83
all 2191
imp 2192 83
imp 2193 83
all 2194
imp 2195 83
imp 2188 2196
all 2197
spec 548 17 887
spec 2198 5 2199
spec 2176 1 2200
mp 311 2201 887
mp 545 2167 2202
subst 2154 1 0 887 2203
mp 2135 2146 2204
intro 2205
mp 789 887 2206
imp 264 190
= 272 0
imp 2209 83
all 2210
imp 2211 83
imp 2212 83
imp 249 2213
imp 2214 83
imp 270 2215
imp 2216 83
imp 2208 2217
imp 2218 83
imp 2219 83
all 2220
imp 781 83
all 2222
imp 2223 83
spec 315 0 887
spec 2224 5 2225
= 111 0
imp 2227 190
= 215 126
imp 2229 83
all 2230
imp 2231 83
+ 411 5
= 2233 0
imp 2234 83
all 2235
imp 2236 83
imp 2237 83
imp 437 2238
imp 2239 83
imp 2232 2240
imp 2241 83
imp 2228 2242
imp 2243 83
imp 2244 190
spec 783 17 887
spec 2245 1 2246
mp 2219 2247 887
= 2147 2136
imp 2249 83
all 2250
imp 2251 83
imp 2252 83
all 2253
imp 2254 83
imp 2255 103
imp 103 2255
imp 2257 83
imp 2256 2258
= 17 126
imp 2227 2260
= 492 126
imp 2262 83
all 2263
imp 2264 83
+ 411 111
= 2266 471
imp 2267 83
all 2268
imp 2269 83
imp 2270 83
imp 2265 2271
imp 2272 83
imp 2232 2273
imp 2274 83
imp 2261 2275
imp 2276 83
+ 728 562
+ 0 565
= 2278 2279
imp 2280 83
all 2281
imp 2282 83
imp 2283 83
all 2284
imp 2285 83
imp 2286 513
imp 513 2286
imp 2288 83
imp 2287 2289
imp 2290 83
imp 2244 2291
imp 2277 2292
= 5 471
imp 692 2294
= 703 728
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
imp 702 2300
imp 2301 83
imp 698 2302
imp 2303 83
imp 2295 2304
imp 2305 83
imp 692 190
= 716 0
imp 2308 83
all 2309
imp 2310 83
imp 2311 83
imp 506 2312
imp 2313 83
imp 698 2314
imp 2315 83
imp 2307 2316
imp 2317 83
+ 2055 729
+ 0 731
= 2319 2320
imp 2321 83
all 2322
imp 2323 83
imp 2324 83
all 2325
imp 2326 83
imp 2327 103
imp 103 2327
imp 2329 83
imp 2328 2330
imp 2331 83
imp 2318 2332
imp 2306 2333
all 2334
= 471 0
= 5 728
imp 2336 2337
= 215 728
imp 2339 83
all 2340
imp 2341 83
= 168 728
imp 2343 83
all 2344
imp 2345 83
+ 731 17
= 2347 2055
imp 2348 83
all 2349
imp 2350 83
imp 2351 83
imp 2346 2352
imp 2353 83
imp 2342 2354
imp 2355 83
imp 2338 2356
imp 2357 83
imp 2336 290
= 7 728
imp 2360 83
all 2361
imp 2362 83
+ 731 5
= 2364 111
imp 2365 83
all 2366
imp 2367 83
imp 2368 83
imp 2363 2369
imp 2370 83
imp 2342 2371
imp 2372 83
imp 2359 2373
imp 2374 83
v n8
* 2055 5
+ 2376 2377
* 2055 1
+ 126 2379
= 2378 2380
imp 2381 83
all 2382
imp 2383 83
imp 2384 83
all 2385
imp 2386 83
imp 2387 103
imp 103 2387
imp 2389 83
imp 2388 2390
imp 2391 83
imp 2375 2392
imp 2358 2393
all 2394
all 2395
= 728 0
imp 2397 693
= 215 2055
imp 2399 83
all 2400
imp 2401 83
= 168 2055
imp 2403 83
all 2404
imp 2405 83
+ 2379 17
= 2407 126
imp 2408 83
all 2409
imp 2410 83
imp 2411 83
imp 2406 2412
imp 2413 83
imp 2402 2414
imp 2415 83
imp 2398 2416
imp 2417 83
imp 2397 290
= 7 2055
imp 2420 83
all 2421
imp 2422 83
+ 2379 5
= 2424 111
imp 2425 83
all 2426
imp 2427 83
imp 2428 83
imp 2423 2429
imp 2430 83
imp 2402 2431
imp 2432 83
imp 2419 2433
imp 2434 83
* 2376 5
+ 471 2436
* 2376 1
+ 126 2438
= 2437 2439
imp 2440 83
all 2441
imp 2442 83
imp 2443 83
all 2444
imp 2445 83
imp 2446 103
imp 103 2446
imp 2448 83
imp 2447 2449
imp 2450 83
imp 2435 2451
imp 2418 2452
all 2453
all 2454
all 2455
spec 750 17 887
spec 2456 111 2457
spec 2396 0 2458
spec 2335 5 2459
spec 2293 1 2460
mp 764 2461 887
mp 2219 2462 887
mp 2256 887 887
intro 2464
intro 2465
mp 2259 2463 2466
intro 2467
dne 2468
= 271 126
imp 2470 83
all 2471
imp 2472 83
= 411 5
imp 2474 83
all 2475
imp 2476 83
= 2155 2279
imp 2478 83
all 2479
imp 2480 83
imp 2481 83
all 2482
imp 2483 83
imp 2477 2484
spec 594 17 887
spec 2485 111 2486
mp 2473 2487 887
mp 2255 2469 2488
subst 513 1 0 2248 2489
mp 289 887 2490
intro 2491
gen 2492
mp 2221 2226 2493
intro 2494
dne 2495
intro 2496
mp 790 2207 2497
intro 2498
intro 2499
gen 2500
gen 2501
gen 2502
mp 797 2127 2503
intro 2504
= 0 0
imp 289 2506
+ 70 0
= 2508 0
imp 2509 83
all 2510
imp 2511 83
imp 2512 83
imp 295 2513
imp 2514 83
imp 295 2515
imp 2516 83
imp 2507 2517
imp 2518 83
= 753 0
imp 2520 83
all 2521
imp 2522 83
imp 2523 83
imp 636 2524
imp 2525 83
imp 270 2526
imp 2527 83
imp 433 2528
imp 2529 83
imp 2219 103
imp 2530 2531
imp 2227 289
+ 411 17
= 2534 0
imp 2535 83
all 2536
imp 2537 83
imp 2538 83
imp 1956 2539
imp 2540 83
imp 2232 2541
imp 2542 83
imp 2533 2543
imp 2544 83
imp 2244 103
imp 2545 2546
all 2547
all 2532
all 2549
spec 769 0 887
spec 2550 5 2551
spec 2548 1 2552
spec 2532 0 2553
mp 781 2554 887
refl 0
law 2556
intro 2557
mp 2507 887 2558
mp 295 887 887
* 5 0
+ 2561 0
= 2562 0
spec 2510 0 887
* 17 0
+ 2565 0
= 2566 1
+ 0 0
add0 0
law 2569
+ 1 0
= 2566 2571
mul0 5
law 2573
refl 2562
law 2575
subst 2572 2561 0 2574 2576
subst 2567 2568 0 2570 2577
mp 2563 2564 2578
intro 2579
mp 2512 2560 2580
intro 2581
intro 2582
mp 2516 2559 2583
intro 2584
mp 2519 2555 2585
intro 2586
gen 2587
gen 2588
mp 784 2505 2589
intro 2590
imp 264 83
imp 2265 755
imp 2593 83
= 2534 471
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
imp 1956 2599
imp 2600 83
= 111 17
imp 496 2596
imp 2603 83
imp 2602 83
imp 103 2605
= 470 471
imp 2607 83
all 2608
imp 2609 83
+ 409 111
= 2611 471
imp 2612 83
imp 2610 2613
imp 2614 83
+ 472 1
= 2616 728
imp 2617 83
all 2618
imp 2619 83
* 471 17
+ 2621 126
= 2622 728
imp 2623 83
imp 2620 2624
imp 2625 83
+ 562 1
= 2627 728
imp 2628 83
imp 2363 2629
imp 2630 83
= 126 1
imp 2632 83
imp 37 2633
imp 2634 83
imp 2631 2635
imp 2626 2636
s 728
+ 2638 1
= 2639 2055
imp 2640 83
all 2641
imp 2642 83
* 728 111
+ 2644 471
= 2645 2055
imp 2646 83
imp 2643 2647
imp 2648 83
+ 729 1
= 2650 2055
imp 2651 83
imp 2423 2652
imp 2653 83
= 471 1
imp 2655 83
imp 512 2656
imp 2657 83
imp 2654 2658
imp 2649 2659
all 2660
= 492 2376
imp 2662 83
all 2663
imp 2664 83
* 2055 126
+ 2666 17
= 2667 2376
imp 2668 83
imp 2665 2669
imp 2670 83
= 7 2376
imp 2672 83
all 2673
imp 2674 83
+ 2377 1
= 2676 2376
imp 2677 83
imp 2675 2678
imp 2679 83
= 126 5
imp 2681 514
imp 2682 83
imp 2680 2683
imp 2671 2684
all 2685
all 2686
v n9
= 492 2688
imp 2689 83
all 2690
imp 2691 83
* 2376 111
+ 2693 17
= 2694 2688
imp 2695 83
imp 2692 2696
imp 2697 83
= 7 2688
imp 2699 83
all 2700
imp 2701 83
+ 2436 1
= 2703 2688
imp 2704 83
imp 2702 2705
imp 2706 83
imp 2707 516
imp 2698 2708
all 2709
all 2710
all 2711
v n10
= 498 2713
imp 2714 83
imp 496 2715
imp 2716 83
= 507 2713
imp 2718 83
imp 506 2719
imp 2720 83
imp 2721 516
imp 2717 2722
all 2723
all 2724
all 2725
all 2726
spec 523 471 887
spec 2727 126 2728
spec 2712 5 2729
spec 2687 111 2730
spec 2661 1 2731
spec 2637 17 2732
mp 2615 2733 887
mp 2604 2734 887
mp 2602 887 887
intro 2736
intro 2737
mp 2606 2735 2738
intro 2739
dne 2740
intro 2741
mp 496 887 887
mp 2595 2743 887
intro 2744
mp 2604 2742 2745
mp 2602 887 2746
intro 2747
gen 2748
mp 2597 887 2749
intro 2750
dne 2751
intro 2752
mp 2598 887 887
intro 2754
intro 2755
mp 2600 887 2756
intro 2757
dne 2758
mp 2598 2753 2759
intro 2760
mp 1956 887 887
intro 2762
intro 2763
mp 2600 887 2764
intro 2765
dne 2766
mp 1956 2761 2767
intro 2768
= 5 126
imp 2227 2770
imp 2232 2601
imp 2772 83
imp 2771 2773
mp 2772 887 887
intro 2775
intro 2776
mp 2774 887 2777
intro 2778
dne 2779
= 0 111
imp 2781 83
= 2 126
imp 2783 83
all 2784
imp 2785 83
imp 1772 219
imp 96 2787
spec 209 0 887
spec 2788 111 2789
spec 96 111 887
mp 2786 2790 2791
subst 190 0 111 887 2557
mp 2227 887 2793
intro 2794
mp 2782 2792 2795
mp 2232 2780 2796
mp 2601 2769 2797
intro 2798
mp 2265 887 887
mp 754 2800 887
intro 2801
mp 2594 2799 2802
mp 37 887 2803
intro 2804
gen 2805
mp 756 887 2806
intro 2807
dne 2808
intro 2809
mp 757 887 887
intro 2811
intro 2812
mp 759 887 2813
intro 2814
dne 2815
mp 757 2810 2816
intro 2817
mp 636 887 887
intro 2819
intro 2820
mp 759 887 2821
intro 2822
dne 2823
mp 636 2818 2824
intro 2825
mp 761 887 887
intro 2827
intro 2828
mp 763 887 2829
intro 2830
dne 2831
= 0 17
imp 2833 83
spec 2788 17 2789
mp 2102 2835 2106
subst 190 0 17 887 2557
mp 264 887 2837
intro 2838
mp 2834 2836 2839
mp 270 2832 2840
mp 760 2826 2841
mp 103 887 2842
intro 2843
mp 266 887 887
intro 2845
intro 2846
mp 282 887 2847
intro 2848
dne 2849
mp 264 2850 887
subst 322 1 111 2851 1038
mp 752 887 887
intro 2853
intro 2854
mp 763 887 2855
intro 2856
dne 2857
mp 264 2858 887
subst 513 111 1 2852 2859
mp 103 887 2860
intro 2861
mp 2592 2844 2862
intro 2863
dne 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
gen 2870
mp 770 2591 2871
intro 2872
imp 692 83
+ 126 2377
+ 17 2379
= 2875 2876
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
= 492 728
imp 2884 83
all 2885
imp 2886 83
imp 2363 513
imp 2887 2888
imp 2883 2889
+ 111 2436
+ 17 2438
= 2891 2892
imp 2893 83
all 2894
imp 2895 83
imp 2896 83
all 2897
imp 2898 83
imp 2423 103
imp 2406 2900
imp 2899 2901
all 2902
spec 641 126 887
spec 2903 5 2904
spec 2890 1 2905
= 730 2000
imp 2907 83
all 2908
imp 2909 83
imp 2910 83
all 2911
imp 2912 83
+ 471 731
= 1999 2914
imp 2915 83
all 2916
imp 2917 83
imp 2918 83
all 2919
imp 2920 83
+ 728 2379
= 2875 2922
imp 2923 83
all 2924
imp 2925 83
imp 2926 83
all 2927
imp 2928 83
+ 728 2377
= 2930 2876
imp 2931 83
all 2932
imp 2933 83
imp 2934 83
all 2935
imp 2936 83
imp 2937 2883
imp 2929 2938
+ 111 2438
= 2437 2940
imp 2941 83
all 2942
imp 2943 83
imp 2944 83
all 2945
imp 2946 83
= 2437 2892
imp 2948 83
all 2949
imp 2950 83
imp 2951 83
all 2952
imp 2953 83
imp 2899 2954
imp 2947 2955
all 2956
* 2688 5
+ 126 2958
* 2688 1
+ 111 2960
= 2959 2961
imp 2962 83
all 2963
imp 2964 83
imp 2965 83
all 2966
imp 2967 83
+ 111 2958
+ 17 2960
= 2969 2970
imp 2971 83
all 2972
imp 2973 83
imp 2974 83
all 2975
imp 2976 83
= 2959 2970
imp 2978 83
all 2979
imp 2980 83
imp 2981 83
all 2982
imp 2983 83
imp 2977 2984
imp 2968 2985
all 2986
all 2987
spec 663 126 887
spec 2988 5 2989
spec 2957 111 2990
spec 2939 1 2991
imp 2336 947
= 2364 471
imp 2994 83
all 2995
imp 2996 83
imp 2997 83
imp 2363 2998
imp 2999 83
imp 2342 3000
imp 3001 83
imp 2993 3002
imp 3003 83
+ 17 2377
= 3005 2922
imp 3006 83
all 3007
imp 3008 83
imp 3009 83
all 3010
imp 3011 83
imp 3004 3012
spec 2065 126 2066
spec 3013 5 3014
mp 714 3015 887
mp 2921 2992 3016
+ 471 2379
= 2930 3018
imp 3019 83
all 3020
imp 3021 83
imp 3022 83
all 3023
imp 3024 83
+ 471 2377
= 3026 2876
imp 3027 83
all 3028
imp 3029 83
imp 3030 83
all 3031
imp 3032 83
imp 3033 2937
imp 3025 3034
+ 2055 2436
= 3036 2940
imp 3037 83
all 3038
imp 3039 83
imp 3040 83
all 3041
imp 3042 83
= 3036 2892
imp 3044 83
all 3045
imp 3046 83
imp 3047 83
all 3048
imp 3049 83
imp 2899 3050
imp 3043 3051
all 3052
spec 2988 111 2989
spec 3053 17 3054
spec 3035 1 3055
mp 739 3056 887
+ 17 729
= 3058 732
imp 3059 83
all 3060
imp 3061 83
imp 3062 83
all 3063
imp 3064 83
+ 111 2377
= 3066 2876
imp 3067 83
all 3068
imp 3069 83
imp 3070 83
all 3071
imp 3072 83
+ 111 2379
= 3005 3074
imp 3075 83
all 3076
imp 3077 83
imp 3078 83
all 3079
imp 3080 83
imp 3073 3081
+ 17 2436
= 3083 2940
imp 3084 83
all 3085
imp 3086 83
imp 3087 83
all 3088
imp 3089 83
imp 2899 3090
all 3091
spec 431 126 887
spec 3092 1 3093
spec 3082 17 3094
imp 2336 265
= 2364 126
imp 3097 83
all 3098
imp 3099 83
imp 3100 83
imp 2363 3101
imp 3102 83
imp 2342 3103
imp 3104 83
imp 3096 3105
imp 3106 83
= 3005 3018
imp 3108 83
all 3109
imp 3110 83
imp 3111 83
all 3112
imp 3113 83
imp 3107 3114
spec 2198 126 2199
spec 3115 1 3116
mp 727 3117 887
mp 3065 3095 3118
mp 2014 3057 3119
mp 2913 3017 3120
mp 2007 2906 3121
mp 711 887 887
intro 3123
intro 3124
mp 713 887 3125
intro 3126
dne 3127
= 0 126
imp 3129 83
= 2 471
imp 3131 83
all 3132
imp 3133 83
spec 2788 126 2789
spec 96 126 887
mp 3134 3135 3136
subst 190 0 126 887 2557
mp 692 887 3138
intro 3139
mp 3130 3137 3140
mp 698 3128 3141
mp 702 887 887
intro 3143
intro 3144
mp 709 3142 3145
intro 3146
dne 3147
mp 702 3122 3148
mp 724 887 887
intro 3150
intro 3151
mp 726 887 3152
intro 3153
dne 3154
mp 698 3155 3141
mp 506 887 887
intro 3157
intro 3158
mp 722 3156 3159
intro 3160
dne 3161
mp 506 3149 3162
mp 103 887 3163
intro 3164
mp 715 887 887
intro 3166
intro 3167
mp 726 887 3168
intro 3169
dne 3170
mp 692 3171 887
subst 322 1 17 3172 1038
+ 471 675
+ 126 48
= 3174 3175
imp 3176 83
all 3177
imp 3178 83
imp 3179 83
all 3180
imp 3181 83
imp 3182 2602
imp 2602 3182
imp 3184 83
imp 3183 3185
+ 728 675
= 3187 677
imp 3188 83
all 3189
imp 3190 83
imp 3191 83
all 3192
imp 3193 83
imp 3194 2632
imp 2632 3194
imp 3196 83
imp 3195 3197
imp 3198 83
spec 690 111 887
spec 3199 17 3200
mp 3183 887 887
intro 3202
intro 3203
mp 3186 3201 3204
intro 3205
dne 3206
+ 728 69
+ 471 70
= 3208 3209
imp 3210 83
all 3211
imp 3212 83
imp 3213 83
all 3214
imp 3215 83
subst 3216 126 0 887 887
mp 3182 3207 3217
subst 2632 17 1 3173 3218
mp 694 887 887
intro 3220
intro 3221
mp 713 887 3222
intro 3223
dne 3224
mp 692 3225 887
subst 513 111 1 3219 3226
mp 103 887 3227
intro 3228
mp 2874 3165 3229
intro 3230
dne 3231
intro 3232
mp 740 887 3233
= 1999 732
imp 3235 83
all 3236
imp 3237 83
imp 3238 83
all 3239
imp 3240 83
= 730 1991
imp 3242 83
all 3243
imp 3244 83
imp 3245 83
all 3246
imp 3247 83
= 2930 2380
imp 3249 83
all 3250
imp 3251 83
imp 3252 83
all 3253
imp 3254 83
imp 2883 2937
imp 3255 3256
spec 3053 5 3054
spec 3257 17 3258
= 3005 2380
imp 3260 83
all 3261
imp 3262 83
imp 3263 83
all 3264
imp 3265 83
imp 2883 3266
spec 3092 5 3093
spec 3267 111 3268
mp 2921 3269 3016
mp 3248 3259 3270
subst 290 5 1 887 1110
subst 3114 1 5 3272 3118
mp 3241 3271 3273
intro 3274
mp 741 3234 3275
intro 3276
intro 3277
intro 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
mp 751 2873 3284
intro 3285
* 0 17
+ 126 3287
= 3288 1
= 676 1
add0 17
law 3291
= 676 112
spec 49 1 887
refl 677
law 3295
subst 3293 48 0 3294 3296
subst 3290 1355 17 3292 3297
subst 3289 677 17 3298 887
= 1 3288
+ 111 0
add0 111
law 3302
= 3288 127
spec 49 5 887
refl 676
law 3306
subst 3304 675 0 3305 3307
subst 3289 3301 111 3303 3308
subst 3300 676 111 3309 3307
subst 2632 676 17 3299 3310
mp 2602 887 3311
intro 3312
gen 3313
mp 680 887 3314
intro 3315
dne 3316
mp 37 887 3317
intro 3318
gen 3319
mp 683 887 3320
intro 3321
dne 3322
intro 3323
mp 685 887 3324
+ 126 675
= 3326 677
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
+ 17 675
= 3334 677
imp 3335 83
all 3336
imp 3337 83
imp 3338 83
all 3339
imp 3340 83
spec 673 0 887
spec 3341 5 3342
subst 3333 5 1 887 3343
intro 3344
mp 686 3325 3345
intro 3346
gen 3347
gen 3348
mp 691 3286 3349
intro 3350
+ 5 2565
+ 5 70
= 3352 3353
imp 3354 83
all 3355
imp 3356 83
spec 670 0 887
+ 1 2561
= 3359 3359
spec 3355 0 887
refl 3359
law 3362
mp 3360 3361 3363
intro 3364
mp 3357 3358 3365
intro 3366
gen 3367
gen 3368
mp 674 3351 3369
intro 3370
= 3026 2380
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
all 3376
+ 471 2438
= 3036 3378
imp 3379 83
all 3380
imp 3381 83
imp 3382 83
all 3383
imp 3384 83
+ 2376 2958
+ 728 2960
= 3386 3387
imp 3388 83
all 3389
imp 3390 83
imp 3391 83
all 3392
imp 3393 83
* 2376 132
+ 2055 3395
= 3396 3378
imp 3397 83
all 3398
imp 3399 83
spec 3392 134 887
* 2055 134
+ 728 3402
* 2055 25
+ 126 3404
= 3403 3405
spec 3398 25 887
= 3396 1
* 2055 111
+ 728 3409
+ 3410 2377
* 2376 126
+ 2055 3412
* 2376 17
+ 3413 3414
= 3415 1
* 2055 17
+ 471 3417
+ 3418 2377
+ 728 2693
+ 3420 3414
= 3421 1
+ 3026 3417
+ 728 3414
+ 3424 2693
= 3425 1
+ 2380 3417
+ 2437 2693
= 3428 1
* 1 2055
* 17 2055
+ 3431 126
+ 3430 3432
* 2376 134
+ 471 3434
= 1 3435
= 3435 1
+ 3430 3431
+ 126 3438
* 5 2376
* 111 2376
+ 3440 3441
+ 471 3442
= 3443 1
+ 126 3431
+ 3430 3445
+ 471 3441
+ 3440 3447
+ 3440 1
= 3448 3449
+ 471 1
+ 1 471
= 3451 3452
spec 15 126 887
spec 3453 3431 3454
refl 3446
law 3456
subst 3450 3445 3432 3455 3457
+ 471 3449
+ 3440 3451
= 3459 3460
+ 728 8
+ 728 1
+ 5 3463
= 3462 3464
all 3465
spec 34 126 887
spec 3466 3430 3467
spec 3461 3431 3468
subst 3444 3446 3433 3458 3469
= 3435 3451
= 3434 1
* 2055 42
* 2376 623
= 3474 1
+ 2379 3417
+ 2436 2693
= 3477 1
+ 3430 3417
+ 3440 2693
= 3480 3449
* 1 2376
= 2438 3482
spec 66 2055 887
spec 3483 17 3484
refl 3479
law 3486
subst 3481 3417 3431 3485 3487
+ 1 2693
= 3477 3489
spec 3483 1 3484
refl 3476
law 3492
subst 3490 2379 3430 3491 3493
subst 3478 3479 3438 3488 3494
* 2376 8
+ 2436 2438
= 3496 3497
* 2688 8
+ 2958 2960
= 3499 3500
all 3501
spec 74 2055 887
spec 3502 1 3503
spec 3498 17 3504
subst 3475 3476 3438 3495 3505
= 3434 2438
+ 1 111
= 112 3508
spec 15 17 887
spec 3509 1 3510
refl 3404
law 3512
subst 3507 25 42 3511 3513
subst 3472 3473 3438 3506 3514
refl 3405
law 3516
subst 3471 3404 3438 3515 3517
subst 3437 3439 3433 3470 3518
subst 3436 3405 3433 3519 3517
+ 3430 126
+ 3521 3431
+ 3440 471
+ 3523 3441
= 3524 1
+ 3523 1
= 3526 3460
* 17 2688
+ 3528 5
+ 3529 1
+ 3528 8
= 3530 3531
all 3532
spec 23 3430 887
spec 3533 126 3534
spec 3527 3431 3535
subst 3525 3446 3433 3458 3536
+ 3521 3417
+ 3523 2693
= 3539 3526
refl 3538
law 3541
subst 3540 3417 3431 3485 3542
= 3428 3489
= 2437 1
+ 126 3430
spec 3453 3430 3454
= 2437 3451
refl 2380
law 3549
subst 3548 2379 3430 3491 3550
subst 3545 3546 3521 3547 3551
refl 3427
law 3553
subst 3544 2380 3521 3552 3554
subst 3429 3538 3522 3543 3555
subst 3429 3522 3433 3537 3556
subst 3429 3433 3405 3520 3557
= 3425 3489
refl 3423
law 3560
subst 3559 3026 2380 887 3561
subst 3426 3427 3405 3558 3562
* 5 2055
+ 3431 471
+ 3564 3565
= 1 3425
+ 3564 471
+ 3568 3431
* 17 2376
+ 3570 728
+ 3571 3441
= 3572 1
+ 471 3431
+ 3564 3574
+ 728 3441
+ 3570 3576
+ 3570 1
= 3577 3578
+ 1 728
= 3463 3580
spec 15 471 887
spec 3581 3431 3582
refl 3575
law 3584
subst 3579 3574 3565 3583 3585
+ 3571 1
+ 3570 3463
= 3587 3588
* 111 2688
+ 3590 5
+ 3591 1
+ 3590 8
= 3592 3593
all 3594
spec 23 3564 887
spec 3595 471 3596
spec 3589 3431 3597
subst 3573 3575 3566 3586 3598
+ 3568 3417
+ 3571 2693
= 3601 3587
refl 3600
law 3603
subst 3602 3417 3431 3485 3604
= 3424 1
+ 471 3564
spec 3581 3564 3582
= 3424 3463
spec 3483 5 3484
refl 3026
law 3611
subst 3609 2377 3564 3610 3612
subst 3606 3607 3568 3608 3613
subst 3559 3026 3568 3614 3561
subst 3426 3600 3569 3605 3615
subst 3426 3569 3566 3599 3616
subst 3567 3423 3566 3617 3561
+ 3565 3564
+ 3441 728
+ 3620 3570
= 3621 1
+ 3431 3568
+ 3441 3578
+ 3441 1
+ 3570 3625
= 3624 3626
* 126 2688
+ 3628 8
+ 3628 1
+ 5 3630
= 3629 3631
all 3632
spec 34 3431 887
spec 3633 3564 3634
spec 3627 471 3635
+ 3431 3607
+ 728 3570
+ 3441 3638
= 3639 3625
refl 3637
law 3641
subst 3640 3607 3568 3608 3642
+ 3620 1
+ 3441 3463
= 3644 3645
+ 3628 5
+ 3647 1
= 3648 3629
all 3649
spec 23 3431 887
spec 3650 471 3651
spec 3646 3564 3652
subst 3622 3637 3623 3643 3653
subst 3622 3623 3566 3636 3654
+ 3565 2377
+ 3620 3414
= 3657 3644
refl 3656
law 3659
subst 3658 2377 3564 3610 3660
+ 1 3414
= 3421 3662
= 3420 1
= 3420 3463
refl 3418
law 3666
subst 3665 3417 3431 3485 3667
subst 3664 3574 3565 3583 3668
refl 3419
law 3670
subst 3663 3418 3565 3669 3671
subst 3422 3656 3619 3661 3672
subst 3422 3619 3566 3655 3673
subst 3422 3566 3423 3618 3674
subst 3422 3423 3405 3563 3675
= 3415 3662
refl 3411
law 3678
subst 3677 3410 3418 887 3679
subst 3416 3419 3405 3676 3680
* 111 2055
+ 3682 728
+ 3564 3683
= 1 3415
+ 3683 3564
* 126 2376
+ 3687 2055
+ 3688 3570
= 3689 1
+ 3564 728
+ 3682 3691
+ 3687 3578
+ 3687 1
+ 3570 3694
= 3693 3695
* 471 2688
+ 3697 8
+ 3697 1
+ 5 3699
= 3698 3700
all 3701
spec 34 3682 887
spec 3702 3564 3703
spec 3696 728 3704
+ 728 3564
+ 3682 3706
+ 2055 3570
+ 3687 3708
= 3709 3694
+ 2055 1
+ 1 2055
= 3711 3712
spec 15 728 887
spec 3713 3564 3714
refl 3707
law 3716
subst 3710 3706 3691 3715 3717
+ 3688 1
+ 3687 3711
= 3719 3720
+ 3697 5
+ 3722 1
= 3723 3698
all 3724
spec 23 3682 887
spec 3725 728 3726
spec 3721 3564 3727
subst 3690 3707 3692 3718 3728
subst 3690 3692 3684 3705 3729
+ 3683 2377
+ 3688 3414
= 3732 3719
refl 3731
law 3734
subst 3733 2377 3564 3610 3735
= 3413 1
+ 728 3682
spec 3713 3682 3714
= 3413 3711
spec 3483 111 3484
refl 3410
law 3742
subst 3740 3409 3682 3741 3743
subst 3737 3738 3683 3739 3744
subst 3677 3410 3683 3745 3679
subst 3416 3731 3686 3736 3746
subst 3416 3686 3684 3730 3747
subst 3685 3411 3684 3748 3679
+ 3564 3682
+ 728 3750
+ 3570 3687
+ 2055 3752
= 3753 1
+ 3564 3738
+ 2055 3687
+ 3570 3756
= 3757 3578
refl 3755
law 3759
subst 3758 3738 3683 3739 3760
+ 2055 3578
+ 3570 3711
= 3762 3763
+ 2376 8
+ 2376 1
+ 5 3766
= 3765 3767
all 3768
spec 34 728 887
spec 3769 3564 3770
spec 3764 3682 3771
subst 3754 3755 3684 3761 3772
= 3396 3711
= 3395 1
* 2055 623
* 2376 561
= 3777 1
+ 2377 3409
+ 3414 3412
= 3780 1
+ 3564 3409
+ 3570 3412
= 3783 3578
refl 3782
law 3785
subst 3784 3409 3682 3741 3786
+ 1 3412
= 3780 3788
refl 3779
law 3790
subst 3789 2377 3564 3610 3791
subst 3781 3782 3750 3787 3792
* 2376 25
+ 3414 2438
= 3794 3795
spec 3502 5 3503
spec 3796 111 3797
subst 3778 3779 3750 3793 3798
= 3395 2438
+ 1 126
= 127 3801
spec 15 111 887
spec 3802 5 3803
refl 3402
law 3805
subst 3800 134 623 3804 3806
subst 3775 3776 3750 3799 3807
refl 3403
law 3809
subst 3774 3402 3750 3808 3810
subst 3408 3751 3684 3773 3811
subst 3408 3684 3411 3749 3812
subst 3408 3411 3405 3681 3813
mp 3406 3407 3814
intro 3815
mp 3400 3401 3816
intro 3817
mp 3394 887 3818
intro 3819
gen 3820
mp 3374 887 3821
intro 3822
dne 3823
mp 3385 887 3824
intro 3825
gen 3826
mp 3377 887 3827
intro 3828
dne 3829
mp 3255 887 3830
intro 3831
gen 3832
mp 578 887 3833
intro 3834
dne 3835
mp 3248 887 3836
intro 3837
gen 3838
mp 581 887 3839
intro 3840
dne 3841
intro 3842
intro 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 664 3371 3848
intro 3849
= 8 111
imp 3851 83
all 3852
imp 3853 83
imp 3854 513
imp 120 3855
spec 213 5 887
spec 3856 1 3857
+ 5 126
= 492 3859
imp 3860 83
all 3861
imp 3862 83
imp 3863 120
imp 658 3864
+ 5 471
= 168 3866
imp 3867 83
all 3868
imp 3869 83
imp 3870 107
imp 2007 3871
all 3872
spec 631 17 887
spec 3873 5 3874
spec 3865 1 3875
mp 419 3876 887
= 112 623
imp 3878 83
all 3879
imp 3880 83
= 127 5
imp 3882 83
all 3883
imp 3884 83
imp 3885 1532
imp 2265 3886
= 470 17
imp 3888 83
all 3889
imp 3890 83
imp 107 2090
imp 3891 3892
all 3893
spec 124 6 887
spec 3894 17 3895
spec 3887 42 3896
mp 636 3897 887
spec 3879 1 887
mp 1347 3899 3511
intro 3900
mp 3881 3898 3901
mp 627 3877 3902
mp 107 3858 3903
= 7 564
imp 3905 83
all 3906
imp 3907 83
= 168 3859
imp 3909 83
all 3910
imp 3911 83
imp 3912 107
imp 651 3913
spec 3873 1 3874
spec 3914 5 3915
+ 126 565
= 2155 3917
imp 3918 83
all 3919
imp 3920 83
imp 3921 83
all 3922
imp 3923 83
imp 658 3924
= 3058 1991
imp 3926 83
all 3927
imp 3928 83
imp 3929 83
all 3930
imp 3931 83
imp 2007 3932
all 3933
spec 431 17 887
spec 3934 5 3935
spec 3925 1 3936
mp 419 3937 887
mp 428 3916 3938
= 112 564
imp 3940 83
all 3941
imp 3942 83
imp 3885 185
imp 1956 3944
+ 5 17
imp 107 1532
imp 1952 3947
all 3948
spec 124 192 887
spec 3949 17 3950
spec 3945 3946 3951
mp 249 3952 887
= 18 3946
spec 3941 5 887
spec 3509 5 3510
mp 3954 3955 3956
intro 3957
mp 3943 3953 3958
mp 3908 3939 3959
mp 203 3904 3960
intro 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
mp 642 3850 3967
intro 3968
= 168 17
imp 3970 83
all 3971
imp 3972 83
spec 180 5 887
+ 623 1
= 3975 17
imp 3976 83
all 3977
imp 3978 83
= 492 561
imp 3980 83
all 3981
imp 3982 83
+ 561 1
= 3984 5
imp 3985 83
all 3986
imp 3987 83
imp 3988 1532
imp 3983 3989
spec 3894 42 3895
spec 3990 5 3991
mp 627 3992 887
imp 185 3988
imp 651 3994
+ 17 471
+ 3996 1
= 3997 5
imp 3998 83
all 3999
imp 4000 83
imp 185 4001
imp 2007 4002
all 4003
spec 621 17 887
spec 4004 1 4005
spec 3995 5 4006
mp 428 4007 3938
imp 120 83
imp 4009 249
spec 467 5 887
spec 4010 1 4011
mp 199 4012 887
mp 299 4008 4013
mp 3979 3993 4014
mp 3973 3974 4015
intro 4016
dne 4017
intro 4018
intro 4019
gen 4020
gen 4021
gen 4022
mp 632 3969 4023
intro 4024
= 25 167
imp 4026 83
all 4027
imp 4028 83
= 112 227
imp 4030 83
all 4031
imp 4032 83
imp 1532 120
imp 4033 4034
= 127 17
imp 4036 83
all 4037
imp 4038 83
imp 107 3885
imp 4039 4040
all 4041
spec 124 5 887
spec 4042 6 4043
spec 4035 1 4044
spec 101 5 887
mp 4029 4045 4046
mp 185 4047 887
+ 111 126
+ 4049 1
= 4050 17
imp 4051 83
all 4052
imp 4053 83
= 158 17
imp 4055 83
all 4056
imp 4057 83
= 4050 134
imp 4059 83
all 4060
imp 4061 83
+ 126 471
+ 4063 1
= 4064 132
imp 4065 83
all 4066
imp 4067 83
= 133 5
imp 4069 83
all 4070
imp 4071 83
= 4064 5
imp 4073 83
all 4074
imp 4075 83
imp 4072 4076
imp 4068 4077
+ 471 728
+ 4079 1
= 4080 17
imp 4081 83
all 4082
imp 4083 83
= 4080 5
imp 4085 83
all 4086
imp 4087 83
imp 107 4088
imp 4084 4089
all 4090
spec 124 564 887
spec 4091 25 4092
spec 4078 5 4093
= 112 111
imp 4095 83
all 4096
imp 4097 83
= 127 126
imp 4099 83
all 4100
imp 4101 83
= 3451 5
imp 4103 83
all 4104
imp 4105 83
+ 126 5
= 4064 4107
imp 4108 83
all 4109
imp 4110 83
imp 4106 4111
imp 4102 4112
= 3451 471
imp 4114 83
all 4115
imp 4116 83
+ 471 17
+ 4118 1
+ 471 5
= 4119 4120
imp 4121 83
all 4122
imp 4123 83
imp 107 4124
imp 4117 4125
all 4126
= 3463 111
imp 4128 83
all 4129
imp 4130 83
+ 728 17
+ 4132 1
= 4133 134
imp 4134 83
all 4135
imp 4136 83
imp 107 4137
imp 4131 4138
all 4139
all 4140
spec 143 17 887
spec 4141 17 4142
spec 4127 111 4143
spec 4113 1 4144
spec 91 17 887
mp 4098 4145 4146
= 565 5
imp 4148 83
all 4149
imp 4150 83
imp 191 4106
imp 4151 4152
spec 559 111 887
spec 4153 1 4154
+ 132 565
= 574 4156
imp 4157 83
all 4158
imp 4159 83
imp 4160 83
all 4161
imp 4162 83
imp 4163 2477
imp 2477 4163
imp 4165 83
imp 4164 4166
+ 4118 731
= 730 4168
imp 4169 83
all 4170
imp 4171 83
imp 4172 83
all 4173
imp 4174 83
imp 4175 4151
imp 4151 4175
imp 4177 83
imp 4176 4178
imp 4179 83
+ 596 2379
= 3066 4181
imp 4182 83
all 4183
imp 4184 83
imp 4185 83
all 4186
imp 4187 83
= 731 5
imp 4189 83
all 4190
imp 4191 83
imp 4188 4192
imp 4192 4188
imp 4194 83
imp 4193 4195
imp 4196 83
all 4197
spec 611 111 887
spec 4198 17 4199
spec 4180 1 4200
mp 4164 887 887
intro 4202
intro 4203
mp 4167 4201 4204
intro 4205
dne 4206
= 1 134
refl 25
law 4209
subst 4208 25 5 887 4210
subst 2913 5 25 4211 887
mp 4163 4207 4212
mp 2477 4155 4213
mp 191 4214 887
mp 3885 4147 4215
mp 4062 4094 4216
= 134 1
imp 4218 4072
spec 109 25 887
spec 4219 5 4220
mp 104 4221 887
mp 4058 4217 4222
intro 4223
= 111 1
imp 4225 83
imp 2090 4226
spec 188 17 887
spec 4227 5 4228
mp 1952 4229 887
= 3301 1
= 3301 112
subst 322 1 0 887 1038
refl 1355
law 4234
subst 4232 0 1 4233 4235
subst 4231 25 5 887 4236
= 1 3301
subst 4238 1355 17 3292 4235
subst 4225 1355 5 4237 4239
mp 37 4230 4240
intro 4241
mp 191 4224 4242
mp 4054 887 4243
intro 4244
gen 4245
mp 106 4048 4246
intro 4247
dne 4248
intro 4249
intro 4250
gen 4251
gen 4252
gen 4253
mp 622 4025 4254
intro 4255
imp 2484 2477
spec 407 17 887
spec 4257 1 4258
+ 596 409
+ 3301 411
= 4260 4261
imp 4262 83
all 4263
imp 4264 83
imp 4265 83
all 4266
imp 4267 83
+ 564 562
+ 1355 565
= 4269 4270
imp 4271 83
all 4272
imp 4273 83
imp 4274 83
all 4275
imp 4276 83
= 643 2279
imp 4278 83
all 4279
imp 4280 83
imp 4281 83
all 4282
imp 4283 83
imp 4277 4284
+ 561 729
+ 564 731
= 4286 4287
imp 4288 83
all 4289
imp 4290 83
imp 4291 83
all 4292
imp 4293 83
imp 4294 1998
all 4295
+ 561 2377
+ 564 2379
= 4297 4298
imp 4299 83
all 4300
imp 4301 83
imp 4302 83
all 4303
imp 4304 83
= 2875 3074
imp 4306 83
all 4307
imp 4308 83
imp 4309 83
all 4310
imp 4311 83
imp 4305 4312
all 4313
all 4314
spec 586 17 887
spec 4315 1 4316
spec 4296 0 4317
spec 4285 5 4318
+ 126 111
+ 4320 562
= 4321 644
imp 4322 83
all 4323
imp 4324 83
imp 4325 83
all 4326
imp 4327 83
= 1 1355
refl 1353
law 4330
subst 4329 1353 5 1359 4331
refl 8
law 4333
spec 3925 8 3936
mp 604 4335 887
subst 3924 8 8 4334 4336
subst 4328 5 1353 4332 4337
mp 4268 4319 4338
mp 2143 4259 4339
intro 4340
mp 605 887 4341
= 4260 421
imp 4343 83
all 4344
imp 4345 83
imp 4346 83
all 4347
imp 4348 83
+ 4320 565
= 2155 4350
imp 4351 83
all 4352
imp 4353 83
imp 4354 83
all 4355
imp 4356 83
imp 4328 4357
spec 3934 8 3935
spec 4358 5 4359
+ 126 0
+ 4361 565
= 2155 4362
imp 4363 83
all 4364
imp 4365 83
imp 4366 83
all 4367
imp 4368 83
imp 4284 4277
imp 1998 4294
all 4371
imp 4312 4305
all 4373
all 4374
spec 591 17 887
spec 4375 1 4376
spec 4372 0 4377
spec 4370 5 4378
spec 2485 1 2486
mp 382 4380 887
mp 2143 4379 4381
subst 4369 8 8 4334 4382
subst 4328 1353 5 1359 4383
mp 4349 4360 4384
intro 4385
mp 606 4342 4386
intro 4387
gen 4388
gen 4389
gen 4390
mp 612 4256 4391
intro 4392
= 410 2136
imp 4394 83
all 4395
imp 4396 83
imp 4397 83
all 4398
imp 4399 83
* 111 0
+ 17 4401
= 4402 394
imp 4403 83
all 4404
imp 4405 83
spec 4398 0 887
= 3352 1823
spec 4404 1 887
= 4402 1
= 147 1
+ 0 147
= 1 4412
= 4412 1
+ 0 1474
spec 3 1474 887
= 4412 2
* 1 111
= 271 4418
spec 66 17 887
spec 4419 1 4420
refl 1823
law 4422
subst 4417 70 1474 4421 4423
subst 4414 4415 1474 4416 4424
subst 4413 1823 1474 4425 4423
subst 4411 1474 1823 4426 4421
= 1 147
refl 70
law 4429
subst 4428 70 5 887 4430
subst 513 70 1823 4427 4431
= 4402 25
mul0 17
law 4434
refl 3352
law 4436
subst 4433 2565 0 4435 4437
subst 4410 1353 5 1359 4438
subst 4410 5 1823 4432 4439
mp 4408 4409 4440
intro 4441
mp 4406 4407 4442
intro 4443
mp 4400 887 4444
intro 4445
gen 4446
mp 404 887 4447
intro 4448
dne 4449
intro 4450
gen 4451
gen 4452
mp 595 4393 4453
intro 4454
+ 111 471
+ 4456 729
+ 4049 731
= 4457 4458
imp 4459 83
all 4460
imp 4461 83
imp 4462 83
all 4463
imp 4464 83
+ 126 728
+ 4466 2377
+ 4063 2379
= 4467 4468
imp 4469 83
all 4470
imp 4471 83
imp 4472 83
all 4473
imp 4474 83
* 728 17
+ 4456 4476
= 4477 4458
imp 4478 83
all 4479
imp 4480 83
spec 4473 5 887
spec 4479 1 887
= 4477 1
+ 17 574
+ 471 4476
+ 111 4486
= 4487 1
+ 17 575
+ 111 1990
= 4490 1
* 1 471
+ 4492 564
+ 4049 729
= 1 4494
= 4494 1
+ 564 4492
* 5 728
+ 4049 4498
= 4499 1
+ 4492 111
+ 17 4501
+ 4498 1
+ 111 4503
+ 4498 112
= 4504 4505
+ 126 8
+ 5 127
= 4507 4508
all 4509
spec 34 17 887
spec 4510 4492 4511
spec 4506 111 4512
+ 111 4492
+ 17 4514
+ 126 4498
+ 111 4516
= 4517 112
spec 3802 4492 3803
refl 4515
law 4520
subst 4518 4514 4501 4519 4521
+ 111 127
= 4050 4523
+ 4107 1
= 4525 4507
all 4526
spec 23 17 887
spec 4527 111 4528
spec 4524 4492 4529
subst 4500 4515 4502 4522 4530
subst 4500 4502 4493 4513 4531
= 4494 4050
* 1 728
= 731 4534
spec 66 471 887
spec 4535 1 4536
refl 566
law 4538
subst 4533 565 4492 4537 4539
subst 4496 4497 4493 4532 4540
subst 4495 566 4493 4541 4539
= 4490 112
= 1990 1
= 1990 127
refl 575
law 4546
subst 4545 565 4492 4537 4547
subst 4544 4514 4501 4519 4548
refl 4489
law 4550
subst 4543 575 4501 4549 4551
subst 4491 4502 4493 4513 4552
subst 4491 4493 566 4542 4553
= 4487 112
refl 4485
law 4556
subst 4555 574 575 887 4557
subst 4488 4489 566 4554 4558
* 5 471
+ 4560 561
= 1 4487
+ 4560 126
+ 17 4563
* 17 728
+ 4565 1
+ 111 4566
+ 4565 112
= 4567 4568
spec 4510 4560 4511
spec 4569 126 4570
= 4486 1
+ 126 4560
spec 3453 4560 3454
= 4486 3451
spec 4535 5 4536
refl 574
law 4577
subst 4575 562 4560 4576 4578
subst 4572 4573 4563 4574 4579
subst 4555 574 4563 4580 4557
subst 4488 4564 4561 4571 4581
subst 4562 4485 4561 4582 4557
+ 561 4560
+ 4456 4565
= 4585 1
+ 17 4573
+ 471 4565
+ 111 4588
= 4589 112
refl 4587
law 4591
subst 4590 4573 4563 4574 4592
+ 4456 1
+ 111 3451
= 4594 4595
spec 4527 126 4528
spec 4596 4560 4597
subst 4586 4587 4564 4593 4598
subst 4586 4564 4561 4571 4599
= 4477 4594
refl 563
law 4602
subst 4601 562 4560 4576 4603
subst 4484 4584 4561 4600 4604
subst 4484 4561 4485 4583 4605
subst 4484 4485 566 4559 4606
mp 567 4483 4607
intro 4608
mp 4481 4482 4609
intro 4610
mp 4475 887 4611
intro 4612
gen 4613
mp 578 887 4614
intro 4615
dne 4616
mp 4465 887 4617
intro 4618
gen 4619
mp 581 887 4620
intro 4621
dne 4622
intro 4623
gen 4624
gen 4625
gen 4626
gen 4627
mp 592 4455 4628
intro 4629
= 4486 732
imp 4631 83
all 4632
imp 4633 83
spec 3023 5 887
spec 4632 1 887
= 4485 4489
+ 1 4486
+ 1 1990
= 4638 4639
= 4486 1990
imp 4640 4641
+ 1 3410
= 4643 13
= 3410 5
imp 4644 4645
all 4646
spec 46 574 887
spec 4647 575 4648
spec 4642 17 4649
= 1 4490
subst 4651 4489 4493 4553 4551
subst 4496 4493 4489 4652 4541
subst 4484 566 4489 4653 887
= 1 4477
subst 4655 563 4561 4605 4603
subst 4488 4561 563 4656 4582
subst 4488 563 4489 4654 4657
mp 4637 4650 4658
mp 576 4636 4659
intro 4660
mp 4634 4635 4661
intro 4662
mp 3025 887 4663
intro 4664
gen 4665
mp 569 887 4666
intro 4667
dne 4668
mp 739 887 4669
intro 4670
gen 4671
mp 572 887 4672
intro 4673
dne 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
mp 587 4630 4680
intro 4681
+ 147 1
= 4683 17
imp 4684 83
all 4685
imp 4686 83
= 112 147
imp 4688 83
all 4689
imp 4690 83
= 127 145
imp 4692 83
all 4693
imp 4694 83
= 146 5
imp 4696 83
all 4697
imp 4698 83
imp 4699 3885
imp 4695 4700
= 3451 17
imp 4702 83
all 4703
imp 4704 83
imp 107 4106
imp 4705 4706
all 4707
spec 124 17 887
spec 4708 70 4709
spec 4701 5 4710
= 127 409
imp 4712 83
all 4713
imp 4714 83
imp 219 4715
spec 555 17 887
spec 4716 1 4717
spec 2788 1 2789
spec 96 1 887
mp 96 4719 4720
subst 190 0 1 887 2557
mp 190 887 4722
intro 4723
mp 1772 4721 4724
mp 219 4718 4725
mp 4691 4711 4726
imp 4411 4699
spec 109 70 887
spec 4728 5 4729
mp 402 4730 887
mp 4687 4727 4731
intro 4732
= 147 271
subst 4734 1 0 887 4430
subst 4411 2565 0 4435 4735
subst 513 70 0 4736 4431
mp 289 887 4737
intro 4738
mp 191 4733 4739
mp 116 887 4740
intro 4741
gen 4742
mp 404 887 4743
intro 4744
dne 4745
intro 4746
intro 4747
gen 4748
gen 4749
mp 560 4682 4750
intro 4751
* 17 51
+ 4753 1
= 4754 69
imp 4755 83
all 4756
imp 4757 83
= 25 4753
imp 4759 83
all 4760
imp 4761 83
* 111 51
= 112 4763
imp 4764 83
all 4765
imp 4766 83
+ 4763 1
= 4768 5
imp 4769 83
all 4770
imp 4771 83
imp 4772 120
imp 4767 4773
* 5 51
spec 4042 4775 4043
spec 4774 59 4776
= 5 4775
imp 513 120
spec 109 5 887
spec 4779 4775 4780
= 1 4753
spec 53 5 887
refl 4775
law 4784
subst 4782 4775 5 4783 4785
mp 4778 4781 4786
mp 4762 4777 4787
= 25 17
imp 4789 83
all 4790
imp 4791 83
= 4768 147
imp 4793 83
all 4794
imp 4795 83
imp 219 4796
imp 4098 4797
= 146 409
imp 4799 83
all 4800
imp 4801 83
imp 107 4802
imp 4102 4803
all 4804
= 3451 111
imp 4806 83
all 4807
imp 4808 83
+ 2621 1
= 4810 147
imp 4811 83
all 4812
imp 4813 83
imp 107 4814
imp 4809 4815
all 4816
all 4817
spec 156 5 887
spec 4818 5 4819
spec 4805 51 4820
spec 4798 1 4821
spec 91 5 887
mp 4792 4822 4823
mp 219 4824 887
mp 4758 4788 4825
intro 4826
gen 4827
gen 4828
mp 556 4752 4829
intro 4830
= 4683 126
imp 4832 83
imp 437 4833
imp 4834 83
imp 4835 83
all 4836
imp 4837 83
imp 270 4838
imp 4839 83
imp 2208 4840
imp 4841 83
imp 4842 83
all 4843
imp 988 83
imp 249 4845
imp 4846 83
imp 4847 83
all 4848
imp 4849 83
imp 295 4850
imp 4851 83
imp 456 4852
imp 4853 83
imp 4854 83
all 4855
imp 4856 83
spec 464 17 887
spec 4857 5 4858
= 410 2168
imp 4860 83
all 4861
imp 4862 83
imp 4863 83
all 4864
imp 4865 83
spec 4864 1 887
+ 111 2565
= 3353 4868
spec 540 0 887
= 393 1
+ 147 17
= 4872 1
+ 126 4401
= 1 4874
= 4874 1
= 4874 127
refl 4868
law 4878
subst 4877 2565 0 4435 4879
subst 4876 3301 111 3303 4880
subst 4875 4868 111 4881 4879
= 146 471
imp 4883 83
imp 506 4884
imp 4885 83
imp 4886 83
all 4887
imp 4888 83
imp 2232 4889
imp 4890 83
imp 2533 4891
imp 4892 83
imp 2227 947
= 2233 471
imp 4895 83
all 4896
imp 4897 83
imp 4898 83
imp 437 4899
imp 4900 83
imp 2232 4901
imp 4902 83
imp 4894 4903
imp 4904 83
imp 4905 4832
imp 4893 4906
imp 692 289
= 4810 728
imp 4909 83
imp 2363 4910
imp 4911 83
imp 4912 83
all 4913
imp 4914 83
imp 698 4915
imp 4916 83
imp 4908 4917
imp 4918 83
imp 692 975
= 716 728
imp 4921 83
all 4922
imp 4923 83
imp 4924 83
imp 506 4925
imp 4926 83
imp 698 4927
imp 4928 83
imp 4920 4929
imp 4930 83
imp 4931 508
imp 4919 4932
all 4933
= 439 2055
imp 4935 83
imp 437 4936
imp 4937 83
imp 4938 83
all 4939
imp 4940 83
imp 270 4941
imp 4942 83
imp 433 4943
imp 4944 83
= 1 728
imp 264 4946
= 272 2055
imp 4948 83
all 4949
imp 4950 83
imp 4951 83
imp 249 4952
imp 4953 83
imp 270 4954
imp 4955 83
imp 4947 4956
imp 4957 83
= 250 728
imp 4958 4959
imp 4945 4960
all 4961
all 4962
spec 536 111 887
spec 4963 17 4964
spec 4934 1 4965
spec 4907 5 4966
mp 4842 4967 887
mp 764 4968 887
subst 4873 111 4868 4882 4969
+ 1474 5
= 1 4872
= 4872 42
refl 300
law 4974
subst 4973 70 1474 4421 4975
subst 4972 300 4971 4976 4975
+ 5 1474
spec 1347 1474 1348
= 393 25
refl 3353
law 4981
subst 4980 70 1474 4421 4982
subst 4871 4978 4971 4979 4983
subst 4871 4971 300 4977 4984
subst 4871 300 4868 4970 4985
mp 4869 4870 4986
intro 4987
mp 542 4867 4988
intro 4989
mp 4866 887 4990
intro 4991
gen 4992
mp 4844 4859 4993
intro 4994
dne 4995
intro 4996
gen 4997
gen 4998
gen 4999
mp 549 4831 5000
intro 5001
imp 2227 264
+ 497 1
= 5004 471
imp 5005 83
imp 506 5006
imp 5007 83
imp 5008 83
all 5009
imp 5010 83
imp 2232 5011
imp 5012 83
imp 5003 5013
imp 5014 83
imp 4905 443
imp 5015 5016
imp 2232 5017
imp 4931 511
imp 4919 5019
imp 698 5020
all 5021
imp 4959 83
imp 249 5023
imp 5024 83
imp 4958 5025
imp 4945 5026
imp 270 5027
all 5028
all 5029
spec 530 111 887
spec 5030 17 5031
spec 5022 5 5032
spec 5018 1 5033
mp 270 5034 2840
mp 450 5035 887
mp 283 5036 887
mp 251 887 887
intro 5038
intro 5039
mp 253 5037 5040
intro 5041
dne 5042
mp 251 887 5043
intro 5044
+ 438 5
= 5046 1
spec 3 1 887
= 5046 13
= 438 1
= 438 1474
refl 69
law 5052
subst 5051 17 0 887 5053
subst 5050 675 0 3305 5054
refl 250
law 5056
subst 5049 69 0 5055 5057
subst 5047 2 1 5048 5058
subst 5047 1 111 2851 5059
mp 251 887 5060
intro 5061
mp 2592 5045 5062
intro 5063
dne 5064
intro 5065
intro 5066
gen 5067
gen 5068
gen 5069
gen 5070
mp 537 5002 5071
intro 5072
mp 447 887 887
intro 5074
intro 5075
mp 449 887 5076
intro 5077
dne 5078
mp 270 5079 887
= 5046 126
imp 5081 83
imp 1956 5082
imp 5083 83
* 471 126
+ 5085 1
= 5086 728
imp 5087 83
imp 2363 5088
imp 5089 83
= 5 17
imp 5091 83
imp 4225 5092
+ 497 5
= 5094 471
imp 5095 83
imp 702 5096
imp 5097 83
+ 5085 17
= 5099 728
imp 5100 83
imp 2887 5101
imp 5102 83
imp 2631 2683
imp 5103 5104
= 470 2055
imp 5106 83
all 5107
imp 5108 83
* 728 471
+ 5110 111
= 5111 2055
imp 5112 83
imp 5109 5113
imp 5114 83
= 471 5
imp 5116 4226
imp 5117 83
imp 2654 5118
imp 5115 5119
all 5120
* 2055 728
+ 5122 17
= 5123 2376
imp 5124 83
imp 2665 5125
imp 5126 83
= 728 5
imp 5128 514
imp 5129 83
imp 2680 5130
imp 5127 5131
all 5132
all 5133
spec 2712 111 2729
spec 5134 5 5135
spec 5121 1 5136
spec 5105 17 5137
mp 5098 5138 887
mp 2604 5139 887
mp 5091 887 887
intro 5141
intro 5142
mp 5093 5140 5143
intro 5144
dne 5145
subst 5090 5 17 5146 887
intro 5147
mp 2604 5148 2745
mp 502 887 5149
intro 5150
gen 5151
mp 2597 887 5152
intro 5153
dne 5154
intro 5155
mp 2598 5156 2759
intro 5157
mp 1956 5158 2767
intro 5159
mp 2232 2780 887
mp 2601 5160 5161
intro 5162
mp 440 887 887
intro 5164
intro 5165
mp 442 887 5166
intro 5167
dne 5168
mp 440 5163 5169
intro 5170
mp 437 887 887
intro 5172
intro 5173
mp 442 887 5174
intro 5175
dne 5176
mp 437 5171 5177
intro 5178
mp 443 5179 887
mp 5084 887 5180
intro 5181
gen 5182
mp 445 5080 5183
intro 5184
dne 5185
intro 5186
intro 5187
intro 5188
gen 5189
gen 5190
gen 5191
gen 5192
mp 531 5073 5193
intro 5194
= 471 192
imp 5196 83
all 5197
spec 220 126 887
spec 2092 126 2097
mp 2082 5200 2107
intro 2743
intro 5202
mp 501 887 5203
intro 5204
dne 5205
mp 496 5201 5206
mp 698 5199 5207
= 126 17
imp 512 83
imp 5209 5210
imp 5211 83
= 470 6
imp 5213 83
all 5214
imp 5215 83
* 192 126
+ 5217 111
= 5218 728
imp 5219 83
imp 5216 5220
imp 5221 83
* 192 17
+ 5223 5
= 5224 728
imp 5225 83
imp 172 5226
imp 5227 83
= 112 471
imp 5229 83
all 5230
imp 5231 83
= 3463 5
imp 5233 83
all 5234
imp 5235 83
= 8 728
imp 5237 83
all 5238
imp 5239 83
imp 5240 2655
imp 5236 5241
spec 213 126 887
spec 5242 17 5243
= 492 167
imp 5245 83
all 5246
imp 5247 83
* 6 111
+ 5249 17
= 5250 2055
+ 58 126
= 5252 2055
= 8 126
imp 5254 83
all 5255
imp 5256 83
imp 5253 5257
imp 5251 5258
imp 5248 5259
= 470 227
imp 5261 83
all 5262
imp 5263 83
* 167 5
+ 5265 111
= 5266 2376
* 167 1
+ 5268 471
= 5269 2376
imp 5270 203
imp 5267 5271
imp 5264 5272
all 5273
= 2616 469
imp 5275 83
all 5276
imp 5277 83
* 227 5
+ 5279 126
= 5280 2688
+ 232 17
= 5282 2688
imp 5283 203
imp 5281 5284
imp 5278 5285
all 5286
all 5287
= 478 2713
= 481 2713
imp 5290 203
imp 5289 5291
imp 476 5292
all 5293
all 5294
all 5295
v n11
= 478 5297
= 481 5297
imp 5299 203
imp 5298 5300
imp 476 5301
all 5302
all 5303
all 5304
all 5305
spec 490 728 887
spec 5306 1 5307
spec 5296 5 5308
spec 5288 111 5309
spec 5274 17 5310
spec 5260 126 5311
mp 172 5312 887
mp 5225 5313 887
mp 5219 5314 887
mp 4809 5244 5315
= 2616 167
imp 5317 83
all 5318
imp 5319 83
* 6 471
+ 5321 126
= 5322 2055
+ 58 17
= 5324 2055
imp 5325 5240
imp 5323 5326
imp 5320 5327
= 2639 227
imp 5329 83
all 5330
imp 5331 83
+ 5265 471
= 5333 2376
+ 5268 111
= 5335 2376
imp 5336 203
imp 5334 5337
imp 5332 5338
all 5339
s 2055
+ 5341 1
= 5342 469
imp 5343 83
all 5344
imp 5345 83
+ 5279 728
= 5347 2688
imp 5348 5284
imp 5346 5349
all 5350
all 5351
spec 5296 111 5308
spec 5352 5 5353
spec 5340 126 5354
spec 5328 17 5355
mp 5216 5356 887
mp 5219 5357 887
mp 5225 5358 887
mp 5232 5316 5359
mp 5209 887 5360
+ 5217 5
= 5218 5362
= 3801 42
imp 5364 5209
= 3452 13
imp 5366 5116
all 5367
spec 46 111 887
spec 5368 5 5369
spec 5365 5217 5370
= 5322 1
= 2055 1
= 5250 5324
refl 126
law 5375
subst 975 126 17 5360 5376
refl 5224
law 5378
subst 5374 17 126 5377 5379
= 1 5250
subst 5381 5224 728 887 5379
subst 5373 5224 5362 5380 5382
subst 5372 728 5362 5383 887
mp 5363 5371 5384
mp 512 5361 5385
intro 5386
intro 5387
mp 5225 887 887
intro 5389
intro 5390
mp 5227 887 5391
intro 5392
dne 5393
mp 5225 5388 5394
intro 5395
mp 172 887 887
intro 5397
intro 5398
mp 5227 887 5399
intro 5400
dne 5401
mp 172 5396 5402
intro 5403
+ 4418 17
= 5405 2055
imp 5406 83
imp 1532 5407
imp 5408 83
subst 5409 471 192 887 887
mp 5228 5404 5410
intro 5411
mp 5219 887 887
intro 5413
intro 5414
mp 5221 887 5415
intro 5416
dne 5417
mp 5219 5412 5418
intro 5419
mp 5216 887 887
intro 5421
intro 5422
mp 5221 887 5423
intro 5424
dne 5425
mp 5216 5420 5426
intro 5427
= 2616 5
imp 5429 83
all 5430
imp 5431 83
+ 4492 126
= 5433 2055
imp 5434 83
imp 5432 5435
imp 5436 83
subst 5437 471 192 887 887
mp 5222 5428 5438
mp 5212 887 5439
intro 5440
gen 5441
mp 5198 5208 5442
intro 5443
dne 5444
intro 5445
intro 5446
gen 5447
gen 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 524 5195 5453
intro 5454
* 472 17
+ 5456 126
s 5457
+ 5458 1
= 5459 5457
imp 5460 83
all 5461
imp 5462 83
spec 180 478 887
* 472 5
+ 5465 111
+ 5466 1
= 5467 5457
imp 5468 83
all 5469
imp 5470 83
= 5459 5466
imp 5472 83
all 5473
imp 5474 83
* 2638 111
+ 5476 471
s 5477
+ 5478 1
* 2638 17
+ 5480 126
= 5479 5481
imp 5482 83
all 5483
imp 5484 83
+ 5481 1
= 5486 5
imp 5487 83
all 5488
imp 5489 83
= 5479 5
imp 5491 83
all 5492
imp 5493 83
imp 5490 5494
imp 5485 5495
* 5341 126
+ 5497 728
s 5498
+ 5499 1
= 5500 17
imp 5501 83
all 5502
imp 5503 83
= 5500 5
imp 5505 83
all 5506
imp 5507 83
imp 107 5508
imp 5504 5509
all 5510
s 478
spec 124 5512 887
spec 5511 481 5513
spec 5496 478 5514
+ 5456 472
+ 5516 1
= 5517 5466
imp 5518 83
all 5519
imp 5520 83
= 5459 5516
imp 5522 83
all 5523
imp 5524 83
+ 5476 2638
= 5479 5526
imp 5527 83
all 5528
imp 5529 83
+ 5526 1
= 5531 5
imp 5532 83
all 5533
imp 5534 83
imp 5535 5494
imp 5530 5536
+ 477 469
spec 5511 5538 5513
spec 5537 481 5539
+ 5456 469
+ 5541 1
= 5542 5516
imp 5543 83
all 5544
imp 5545 83
= 5459 5541
imp 5547 83
all 5548
imp 5549 83
+ 5476 472
= 5479 5551
imp 5552 83
all 5553
imp 5554 83
+ 5551 1
= 5556 5
imp 5557 83
all 5558
imp 5559 83
imp 5560 5494
imp 5555 5561
+ 477 227
spec 5511 5563 5513
spec 5562 5538 5564
= 5512 5563
= 5458 1
imp 5567 5494
spec 109 5512 887
spec 5568 5563 5569
= 1 5541
addS 477 111
law 5572
refl 5563
law 5574
subst 5571 5563 5512 5573 5575
mp 5566 5570 5576
mp 5550 5565 5577
+ 5456 1
= 5579 5456
imp 5580 83
all 5581
imp 5582 83
+ 5476 1
= 5584 5476
imp 5585 83
all 5586
imp 5587 83
+ 5476 5
= 5556 5589
imp 5590 83
all 5591
imp 5592 83
imp 5432 5593
imp 5588 5594
+ 5497 1
= 5596 5497
imp 5597 83
all 5598
imp 5599 83
+ 5497 17
+ 5601 1
+ 5497 5
= 5602 5603
imp 5604 83
all 5605
imp 5606 83
imp 107 5607
imp 5600 5608
all 5609
s 2376
* 5611 471
+ 5612 1
= 5613 111
imp 5614 83
all 5615
imp 5616 83
+ 5612 17
+ 5618 1
= 5619 134
imp 5620 83
all 5621
imp 5622 83
imp 107 5623
imp 5617 5624
all 5625
all 5626
spec 143 477 887
spec 5627 477 5628
spec 5610 227 5629
spec 5595 469 5630
spec 91 477 887
mp 5583 5631 5632
mp 476 5633 887
mp 5546 5578 5634
mp 5525 5540 5635
+ 5465 1
= 5637 5466
imp 5638 83
all 5639
imp 5640 83
= 5517 5465
imp 5642 83
all 5643
imp 5644 83
= 5531 5480
imp 5646 83
all 5647
imp 5648 83
+ 5480 1
= 5650 5
imp 5651 83
all 5652
imp 5653 83
imp 5654 5535
imp 5649 5655
+ 5497 5341
+ 5657 1
= 5658 17
imp 5659 83
all 5660
imp 5661 83
= 5658 5
imp 5663 83
all 5664
imp 5665 83
imp 107 5666
imp 5662 5667
all 5668
spec 124 5538 887
spec 5669 480 5670
spec 5656 481 5671
* 472 167
+ 5673 1
= 5674 5465
imp 5675 83
all 5676
imp 5677 83
= 5517 5673
imp 5679 83
all 5680
imp 5681 83
* 2638 227
= 5531 5683
imp 5684 83
all 5685
imp 5686 83
+ 5683 1
= 5688 5
imp 5689 83
all 5690
imp 5691 83
imp 5692 5535
imp 5687 5693
* 469 6
spec 5669 5695 5670
spec 5694 480 5696
= 5538 5695
= 5516 1
imp 5699 5535
spec 109 5538 887
spec 5700 5695 5701
= 1 5673
mulS 469 5
law 5704
refl 5695
law 5706
subst 5703 5695 5538 5705 5707
mp 5698 5702 5708
mp 5682 5697 5709
= 2616 472
imp 5711 83
all 5712
imp 5713 83
= 2639 2638
imp 5715 83
all 5716
imp 5717 83
* 2638 5
= 5688 5719
imp 5720 83
all 5721
imp 5722 83
imp 1532 5723
imp 5718 5724
= 5342 5341
imp 5726 83
all 5727
imp 5728 83
* 5341 17
+ 5730 1
* 5341 5
= 5731 5732
imp 5733 83
all 5734
imp 5735 83
imp 107 5736
imp 5729 5737
all 5738
+ 5611 1
= 5740 111
imp 5741 83
all 5742
imp 5743 83
* 5611 17
+ 5745 1
= 5746 147
imp 5747 83
all 5748
imp 5749 83
imp 107 5750
imp 5744 5751
all 5752
all 5753
spec 156 469 887
spec 5754 469 5755
spec 5739 6 5756
spec 5725 1 5757
spec 91 469 887
mp 5714 5758 5759
mp 185 5760 887
mp 5678 5710 5761
mp 5645 5672 5762
= 481 481
spec 5639 17 887
refl 481
law 5766
mp 5764 5765 5767
intro 5768
mp 5641 5763 5769
mp 5521 5636 5770
mp 5475 5515 5771
= 481 478
= 5466 1
imp 5774 5490
spec 109 481 887
spec 5775 478 5776
= 1 5457
refl 478
law 5779
subst 5778 478 471 887 5780
subst 5774 471 478 5781 887
mp 5773 5777 5782
mp 5471 5772 5783
mp 5463 5464 5784
intro 5785
mp 185 5786 1566
intro 5787
dne 5788
intro 5789
intro 5790
intro 5791
gen 5792
gen 5793
gen 5794
gen 5795
gen 5796
gen 5797
mp 491 5455 5798
intro 5799
imp 322 83
spec 209 1 887
spec 208 5 5802
imp 4009 3854
spec 205 5 887
spec 5804 1 5805
mp 199 5806 887
mp 203 5803 5807
spec 4779 1 4780
subst 322 1 5 887 1038
mp 103 5809 5810
mp 107 887 5811
intro 5812
mp 5801 5808 5813
intro 5814
gen 5815
gen 5816
mp 468 5800 5817
intro 5818
= 250 126
imp 5820 83
imp 249 5821
imp 5822 83
imp 5823 83
all 5824
imp 5825 83
imp 5826 83
all 5827
imp 5828 83
imp 219 5829
spec 262 5 887
spec 5830 1 5831
mp 219 5832 4725
imp 4844 83
imp 511 83
all 5835
imp 5836 83
imp 2232 5837
imp 5838 83
imp 2228 5839
imp 5840 83
imp 5841 83
all 5842
imp 5843 83
spec 5842 5 887
imp 443 5015
imp 511 4919
all 5847
imp 5025 4945
all 5849
all 5850
spec 454 111 887
spec 5851 17 5852
spec 5848 5 5853
spec 5846 1 5854
mp 254 5855 887
mp 450 5845 5856
intro 5857
mp 5844 887 5858
intro 5859
gen 5860
mp 256 887 5861
intro 5862
dne 5863
mp 5834 887 5864
intro 5865
gen 5866
mp 259 5833 5867
intro 5868
dne 5869
mp 463 887 5870
intro 5871
imp 190 2506
+ 2561 1
= 5874 17
imp 5875 83
imp 299 5876
imp 5877 83
imp 5878 83
all 5879
imp 5880 83
imp 219 5881
imp 5882 83
imp 5873 5883
imp 5884 83
spec 461 0 887
mp 5873 887 2558
spec 1773 1 1774
mp 219 5888 887
mp 1771 5889 4233
intro 5890
dne 5891
intro 5892
mp 5882 5887 5893
intro 5894
mp 5885 5886 5895
intro 5896
mp 463 887 5897
intro 5898
mp 191 5872 5899
intro 5900
dne 5901
gen 5902
gen 5903
mp 465 5819 5904
intro 5905
spec 1773 17 1774
= 215 167
imp 5908 83
all 5909
imp 5910 83
imp 185 219
imp 5911 5912
spec 2095 192 2096
spec 5913 17 5914
spec 2103 1 2104
mp 96 5916 4720
mp 225 5915 5917
mp 249 887 887
intro 5919
intro 5920
mp 253 887 5921
intro 5922
dne 5923
mp 249 5918 5924
mp 270 5907 5925
refl 17
law 5927
subst 265 17 0 887 5928
mp 2833 5926 5929
intro 5930
dne 5931
intro 5932
mp 433 887 5933
spec 444 1 887
mp 254 5935 887
intro 5936
intro 5937
mp 447 5934 5938
intro 5939
intro 5940
gen 5941
gen 5942
gen 5943
gen 5944
mp 455 5906 5945
intro 5946
= 643 3917
imp 5948 83
all 5949
imp 5950 83
imp 5951 83
all 5952
imp 5953 83
= 1990 2914
imp 5955 83
all 5956
imp 5957 83
imp 5958 83
all 5959
imp 5960 83
spec 5959 1 887
= 412 410
spec 5949 5 887
+ 126 2621
= 1 5965
refl 410
law 5967
subst 5966 410 412 887 5968
mp 5963 5964 5969
intro 5970
mp 5951 5962 5971
intro 5972
mp 5961 887 5973
intro 5974
gen 5975
mp 415 887 5976
intro 5977
dne 5978
mp 5954 887 5979
intro 5980
gen 5981
mp 418 887 5982
intro 5983
dne 5984
intro 5985
gen 5986
gen 5987
gen 5988
mp 432 5947 5989
intro 5990
= 411 111
imp 5992 83
all 5993
imp 5994 83
+ 111 145
= 411 5996
imp 5997 83
all 5998
imp 5999 83
= 411 145
imp 6001 83
all 6002
imp 6003 83
= 565 4107
imp 6005 83
all 6006
imp 6007 83
= 565 126
imp 6009 83
all 6010
imp 6011 83
imp 6008 6012
imp 4151 6013
= 731 18
imp 6015 83
all 6016
imp 6017 83
= 731 17
imp 6019 83
all 6020
imp 6021 83
imp 6018 6022
imp 4192 6023
all 6024
spec 391 111 887
spec 6025 17 6026
spec 6014 147 6027
= 147 147
spec 6002 5 887
refl 147
law 6031
mp 6029 6030 6032
intro 6033
mp 6004 6028 6034
= 271 393
spec 5998 1 887
= 409 1
= 1 5996
refl 393
law 6040
subst 6039 393 394 887 6041
+ 0 409
= 1 6043
= 6043 1
+ 0 4418
spec 3 4418 887
= 6043 2
* 1 126
= 411 6049
spec 66 111 887
spec 6050 1 6051
refl 394
law 6053
subst 6048 271 4418 6052 6054
subst 6045 6046 4418 6047 6055
subst 6044 394 4418 6056 6054
subst 6038 4418 394 6057 6052
subst 6038 394 393 6042 6058
mp 6036 6037 6059
intro 6060
mp 6000 6035 6061
mp 5995 887 6062
intro 6063
gen 6064
mp 397 887 6065
intro 6066
dne 6067
mp 374 887 6068
intro 6069
gen 6070
mp 400 887 6071
intro 6072
dne 6073
intro 6074
gen 6075
gen 6076
mp 408 5991 6077
intro 6078
= 271 3946
imp 6080 83
all 6081
imp 6082 83
= 411 17
imp 6084 83
all 6085
imp 6086 83
= 411 18
imp 6088 83
all 6089
imp 6090 83
imp 6091 2477
imp 6087 6092
= 565 17
imp 6094 83
all 6095
imp 6096 83
= 565 18
imp 6098 83
all 6099
imp 6100 83
imp 6101 4151
imp 6097 6102
all 6103
spec 386 17 887
spec 6104 1 6105
spec 6093 5 6106
mp 382 6107 887
spec 1347 1 1348
subst 2477 8 13 6109 887
mp 6083 6108 6110
intro 6111
intro 6112
gen 6113
gen 6114
gen 6115
mp 392 6079 6116
intro 6117
= 411 596
imp 6119 83
all 6120
= 565 111
imp 6122 83
all 6123
imp 6124 83
+ 4320 1
= 6126 126
imp 6127 83
all 6128
imp 6129 83
spec 86 126 887
subst 4192 0 17 5929 6131
intro 6132
= 112 0
imp 6134 83
all 6135
imp 6136 83
spec 369 17 887
+ 0 126
= 4050 6139
imp 6140 83
all 6141
imp 6142 83
+ 0 5
= 4525 6144
imp 6145 83
all 6146
imp 6147 83
= 127 0
imp 6149 83
all 6150
imp 6151 83
imp 6148 6152
+ 4120 1
= 6154 18
imp 6155 83
all 6156
imp 6157 83
imp 6158 4705
all 6159
spec 165 17 887
spec 6160 0 6161
spec 6153 111 6162
= 6126 6139
imp 6164 83
all 6165
imp 6166 83
= 4050 4320
imp 6168 83
all 6169
imp 6170 83
+ 471 126
= 4064 6172
imp 6173 83
all 6174
imp 6175 83
+ 6172 1
= 6177 5
imp 6178 83
all 6179
imp 6180 83
imp 6181 4076
imp 6176 6182
+ 0 111
spec 4091 596 4092
spec 6183 6184 6185
= 564 596
= 4049 1
imp 6188 4076
spec 109 564 887
spec 6189 596 6190
= 1 4320
spec 3802 17 3803
refl 596
law 6194
subst 6192 596 564 6193 6195
mp 6187 6191 6196
mp 6171 6186 6197
= 127 6139
imp 6199 83
all 6200
imp 6201 83
= 6177 471
imp 6203 83
all 6204
imp 6205 83
imp 4106 6181
imp 6206 6207
+ 728 471
+ 6209 1
= 6210 17
imp 6211 83
all 6212
imp 6213 83
= 6210 5
imp 6215 83
all 6216
imp 6217 83
imp 107 6218
imp 6214 6219
all 6220
spec 124 596 887
spec 6221 111 6222
spec 6208 6184 6223
mp 6130 6224 887
= 111 6184
imp 2632 4106
spec 109 111 887
spec 6227 6184 6228
= 1 6139
spec 3 111 887
refl 6184
law 6232
subst 6230 6184 111 6231 6233
mp 6226 6229 6234
mp 6202 6225 6235
mp 6167 6198 6236
mp 6143 6163 6237
mp 6137 6138 6238
mp 264 6133 6239
intro 6240
= 2627 126
imp 6242 83
all 6243
imp 6244 83
= 6126 562
imp 6246 83
all 6247
imp 6248 83
= 6177 4476
imp 6250 83
all 6251
imp 6252 83
+ 4476 1
= 6254 5
imp 6255 83
all 6256
imp 6257 83
imp 6258 6181
imp 6253 6259
spec 6221 411 6222
spec 6260 111 6261
= 596 411
= 4320 1
imp 6264 6181
spec 109 596 887
spec 6265 411 6266
= 1 562
refl 411
law 6269
subst 6268 411 596 887 6270
mp 6263 6267 6271
mp 6249 6262 6272
= 4810 126
imp 6274 83
all 6275
imp 6276 83
= 2627 2621
imp 6278 83
all 6279
imp 6280 83
= 6254 2644
imp 6282 83
all 6283
imp 6284 83
+ 2644 1
= 6286 5
imp 6287 83
all 6288
imp 6289 83
imp 6290 6258
imp 6285 6291
+ 3409 1
= 6293 17
imp 6294 83
all 6295
imp 6296 83
= 6293 5
imp 6298 83
all 6299
imp 6300 83
imp 107 6301
imp 6297 6302
all 6303
spec 124 411 887
spec 6304 409 6305
spec 6292 111 6306
= 3463 728
imp 6308 83
all 6309
imp 6310 83
= 6254 729
imp 6312 83
all 6313
imp 6314 83
imp 107 6315
imp 6311 6316
= 3711 2055
imp 6318 83
all 6319
imp 6320 83
+ 3417 1
= 6322 2377
imp 6323 83
all 6324
imp 6325 83
imp 107 6326
imp 6321 6327
all 6328
= 3766 111
imp 6330 83
all 6331
imp 6332 83
+ 3414 1
= 6334 147
imp 6335 83
all 6336
imp 6337 83
imp 107 6338
imp 6333 6339
all 6340
all 6341
spec 156 126 887
spec 6342 126 6343
spec 6329 1 6344
spec 6317 5 6345
spec 91 126 887
mp 4117 6346 6347
mp 203 6348 5807
mp 6281 6307 6349
= 409 111
= 2621 1
imp 6352 6290
spec 109 409 887
spec 6353 111 6354
mp 6351 6355 887
mp 6277 6350 6356
mp 6245 6273 6357
mp 6130 6241 6358
mp 6125 887 6359
intro 6360
= 731 126
imp 6362 83
all 6363
imp 6364 83
spec 6363 1 887
= 3917 4320
+ 1 729
= 6368 3801
= 729 126
imp 6369 6370
+ 1 3417
= 6372 13
= 3417 5
imp 6373 6374
all 6375
spec 46 565 887
spec 6376 111 6377
spec 6371 126 6378
= 730 1
+ 2621 565
+ 2644 729
= 6382 1
* 471 25
* 728 134
= 6385 1
= 6385 731
refl 6384
law 6388
subst 6387 25 5 887 6389
subst 6386 562 4320 887 6390
= 1 6385
* 728 112
+ 2644 731
= 6393 6394
* 2055 8
+ 2377 2379
= 6396 6397
all 6398
spec 74 471 887
spec 6399 17 6400
spec 6395 1 6401
subst 6392 6384 6381 6402 6389
subst 6383 6384 4320 6391 6403
= 730 6368
= 1 2644
refl 2621
law 6407
subst 6406 2621 126 887 6408
refl 3917
law 6410
subst 6405 126 2621 6409 6411
subst 6380 6381 4320 6404 6412
mp 6367 6379 6413
mp 6122 6366 6414
intro 6415
mp 6365 887 6416
intro 6417
gen 6418
mp 106 887 6419
intro 6420
dne 6421
mp 6125 887 6422
intro 6423
mp 199 6361 6424
intro 6425
dne 6426
mp 6125 887 6427
intro 6428
gen 6429
mp 6121 887 6430
intro 6431
dne 6432
mp 6087 887 6433
intro 6434
gen 6435
mp 373 887 6436
intro 6437
dne 6438
intro 6439
intro 6440
gen 6441
gen 6442
gen 6443
mp 387 6118 6444
intro 6445
spec 213 1 887
spec 212 0 6447
mp 368 6448 887
mp 96 6449 4720
intro 6450
gen 6451
mp 370 6446 6452
intro 6453
spec 1704 1 887
subst 290 5 350 887 1110
= 1455 1
= 1458 1
+ 1 55
= 1461 8
spec 56 1 887
refl 6459
law 6462
subst 6460 55 1 6461 6463
+ 1 1291
= 1458 6465
refl 1331
law 6467
subst 6466 55 1 6461 6468
subst 6458 6459 350 6464 6469
spec 1332 1 1338
subst 6457 1331 350 6470 6471
= 843 64
subst 6473 320 1244 1390 1649
subst 1569 1330 350 6472 6474
subst 1569 350 5 6456 6475
mp 355 6455 6476
intro 6477
mp 1706 887 6478
intro 6479
gen 6480
mp 353 887 6481
intro 6482
dne 6483
intro 6484
mp 359 887 6485
spec 1105 1 887
subst 1647 332 5 887 1649
subst 513 332 350 6475 6488
mp 351 6487 6489
intro 6490
mp 1107 887 6491
intro 6492
gen 6493
mp 357 887 6494
intro 6495
dne 6496
intro 6497
mp 360 6486 6498
intro 6499
gen 6500
mp 364 6454 6501
intro 6502
= 8 51
imp 6504 83
all 6505
imp 6506 83
spec 212 51 6447
spec 318 1 887
spec 317 51 6509
mp 341 887 887
intro 6511
intro 6512
mp 343 887 6513
intro 6514
dne 6515
spec 225 51 887
mp 327 6516 6517
mp 331 887 887
intro 6519
intro 6520
mp 339 6518 6521
intro 6522
dne 6523
mp 331 6510 6524
mp 6507 6508 6525
mp 219 6526 4725
intro 6527
intro 6528
gen 6529
gen 6530
mp 349 6503 6531
intro 6532
+ 1350 1
= 6534 1346
imp 6535 83
all 6536
imp 6537 83
= 4525 18
imp 6539 83
all 6540
imp 6541 83
imp 6542 4039
all 6543
spec 165 5 887
spec 6544 1 6545
spec 163 51 6546
= 168 1346
imp 6548 83
all 6549
imp 6550 83
= 6534 167
imp 6552 83
all 6553
imp 6554 83
+ 111 51
+ 6556 1
= 6557 227
imp 6558 83
all 6559
imp 6560 83
= 6557 5
imp 6562 83
all 6563
imp 6564 83
imp 1532 6565
imp 6561 6566
+ 126 51
+ 6568 1
= 6569 17
imp 6570 83
all 6571
imp 6572 83
= 6569 5
imp 6574 83
all 6575
imp 6576 83
imp 107 6577
imp 6573 6578
all 6579
spec 124 1346 887
spec 6580 6 6581
spec 6567 1452 6582
= 1346 6
imp 1352 6565
spec 109 1346 887
spec 6585 6 6586
= 1 167
refl 6
law 6589
subst 6588 6 1245 1369 6590
subst 1352 1245 6 6591 1349
mp 6584 6587 6592
mp 6555 6583 6593
= 7 1346
imp 6595 83
all 6596
imp 6597 83
imp 185 1532
imp 5248 6599
spec 3894 192 3895
spec 6600 1452 6601
mp 172 6602 887
= 192 1452
= 6 1
imp 6605 185
spec 109 192 887
spec 6606 1452 6607
= 1 1346
spec 15 1 887
spec 14 51 6610
refl 1452
law 6612
subst 6609 1452 215 6611 6613
= 1346 1
s 2571
= 1354 192
add0 1
law 6618
refl 6616
law 6620
subst 6617 2571 1 6619 6621
addS 1 0
law 6623
subst 6615 6616 192 6622 6624
subst 6609 1452 192 6625 6613
subst 6605 1452 215 6611 6626
subst 6605 215 1452 6614 6627
mp 6604 6608 6628
mp 6598 6603 6629
mp 6551 6594 6630
mp 6538 6547 6631
intro 6632
gen 6633
gen 6634
mp 319 6533 6635
intro 6636
imp 283 83
all 6638
imp 6639 83
imp 4905 83
all 6641
imp 6642 83
spec 6641 1 887
imp 443 4905
imp 511 4931
all 6646
imp 5025 4958
all 6648
all 6649
spec 287 111 887
spec 6650 17 6651
spec 6647 5 6652
spec 6645 1 6653
mp 254 6654 887
mp 283 6644 6655
intro 6656
mp 6643 887 6657
intro 6658
gen 6659
mp 256 887 6660
intro 6661
dne 6662
mp 6640 887 6663
intro 6664
gen 6665
mp 259 5833 6666
intro 6667
dne 6668
mp 314 887 6669
intro 6670
= 5 5
imp 190 6672
+ 59 17
= 6674 17
imp 6675 83
all 6676
imp 6677 83
imp 6678 83
imp 185 6679
imp 6680 83
imp 219 6681
imp 6682 83
imp 6673 6683
imp 6684 83
spec 312 5 887
intro 1110
mp 6673 887 6687
mp 6682 6688 5893
intro 6689
mp 6685 6686 6690
intro 6691
mp 314 887 6692
intro 6693
mp 191 6671 6694
intro 6695
dne 6696
gen 6697
gen 6698
mp 316 6637 6699
intro 6700
mp 266 887 5933
mp 249 887 5924
spec 274 5 887
mp 253 887 5040
intro 6705
dne 6706
mp 251 6704 6707
intro 6708
mp 276 6703 6709
intro 6710
intro 6711
mp 280 6702 6712
intro 6713
intro 6714
gen 6715
gen 6716
gen 6717
gen 6718
mp 288 6701 6719
intro 6720
spec 220 1 887
mp 219 6722 887
imp 4838 83
all 6724
imp 6725 83
imp 4850 83
all 6727
imp 6728 83
subst 290 5 192 887 1110
= 7 167
imp 6731 83
all 6732
imp 6733 83
+ 5268 5
= 6735 126
imp 6736 83
all 6737
imp 6738 83
imp 6739 83
imp 6734 6740
imp 6741 83
imp 6742 83
all 6743
spec 244 1 887
spec 243 17 6745
= 7 469
imp 6747 83
all 6748
imp 6749 83
+ 5279 1
= 6751 471
imp 6752 83
imp 6750 6753
imp 6754 83
imp 6755 83
all 6756
imp 6757 83
imp 6758 83
all 6759
imp 6760 83
= 7 472
imp 6762 83
all 6763
imp 6764 83
+ 477 1
= 6766 728
imp 6767 83
imp 6765 6768
imp 6769 83
imp 6770 83
all 6771
imp 6772 83
imp 6773 83
all 6774
imp 6775 83
spec 6774 1 887
= 168 227
imp 6778 83
all 6779
imp 6780 83
imp 6781 6737
imp 6782 83
spec 6756 5 887
mp 6781 887 887
mp 6736 6785 887
intro 6786
mp 6783 6784 6787
intro 6788
mp 6758 6777 6789
intro 6790
mp 6776 887 6791
intro 6792
gen 6793
mp 6738 887 6794
intro 6795
dne 6796
intro 6797
mp 6739 887 887
intro 6799
intro 6800
mp 6741 887 6801
intro 6802
dne 6803
mp 6739 6798 6804
intro 6805
mp 6734 887 887
intro 6807
intro 6808
mp 6741 887 6809
intro 6810
dne 6811
mp 6734 6806 6812
intro 6813
mp 6742 6814 887
mp 6761 887 6815
intro 6816
gen 6817
mp 6744 6746 6818
intro 6819
dne 6820
subst 6729 192 5 6730 6821
mp 6726 887 6822
intro 6823
gen 6824
mp 195 6723 6825
intro 6826
dne 6827
intro 6828
gen 6829
gen 6830
mp 263 6721 6831
intro 6832
= 233 167
imp 6834 83
all 6835
imp 6836 83
imp 6837 83
imp 231 6838
imp 6839 83
imp 6840 83
all 6841
imp 6842 83
imp 243 6843
all 6844
= 6735 0
imp 6846 83
all 6847
imp 6848 83
imp 6849 83
imp 6734 6850
imp 6851 83
imp 6852 83
all 6853
imp 6854 83
ind 243
+ 58 0
= 6857 0
imp 6858 83
all 6859
imp 6860 83
imp 6861 83
imp 225 6862
imp 6863 83
spec 6853 0 887
spec 225 1 887
mp 225 887 6866
* 192 0
+ 6868 0
= 6869 0
spec 6859 0 887
* 6 0
+ 6872 0
= 6873 1
mul0 192
law 6875
add0 6868
law 6877
subst 6874 6868 0 6876 6878
mp 6870 6871 6879
intro 6880
mp 6861 6867 6881
intro 6882
mp 6864 6865 6883
intro 6884
mp 6855 6856 6885
+ 480 5
= 6887 227
imp 6888 83
all 6889
imp 6890 83
imp 6891 83
imp 6750 6892
imp 6893 83
imp 6894 83
all 6895
imp 6896 83
mp 237 887 887
intro 6898
intro 6899
mp 239 887 6900
intro 6901
dne 6902
* 472 1
+ 6904 5
= 6905 469
imp 6906 83
all 6907
imp 6908 83
imp 6909 83
imp 6765 6910
imp 6911 83
imp 6912 83
all 6913
imp 6914 83
= 6 227
imp 6916 83
s 167
+ 6918 1
= 6919 469
imp 6920 83
all 6921
imp 6922 83
+ 480 167
= 6924 227
imp 6925 83
all 6926
imp 6927 83
imp 6928 83
imp 6923 6929
imp 6930 83
spec 6913 6 887
= 168 469
imp 6933 83
all 6934
imp 6935 83
imp 1345 83
s 227
+ 6938 1
= 6939 5
imp 6940 83
all 6941
imp 6942 83
imp 6937 6943
imp 1532 6944
spec 209 6 887
spec 6945 227 6946
mp 6936 6947 887
mp 6917 6948 887
mp 6923 887 6949
+ 232 6
= 6951 167
spec 6926 1 887
+ 477 167
= 6954 1
s 233
+ 477 17
s 6957
= 6958 192
refl 6956
law 6960
subst 6959 233 17 887 6961
addS 232 5
law 6963
subst 6955 6956 167 6962 6964
mp 6952 6953 6965
intro 6966
mp 6928 6950 6967
intro 6968
mp 6931 6932 6969
intro 6970
mp 6915 887 6971
intro 6972
+ 480 0
= 6974 227
imp 6975 83
all 6976
imp 6977 83
imp 6978 83
imp 2086 6979
imp 6980 83
spec 6913 0 887
spec 225 111 887
mp 2086 887 6983
* 227 192
+ 6985 0
= 6986 167
spec 6976 192 887
+ 5695 0
= 6989 1
+ 232 227
= 5538 1
+ 64 1
+ 64 167
= 6993 6994
= 1 469
subst 6588 6 227 887 6590
refl 227
law 6998
subst 6996 227 6 6997 6999
+ 58 6
refl 7001
law 7002
subst 6995 6 227 7000 7003
subst 6992 6951 167 6965 7004
mulS 227 1
law 7006
add0 6985
law 7008
subst 6990 6985 6991 7007 7009
subst 6990 6991 167 7005 7010
mp 6987 6988 7011
intro 7012
mp 6978 6984 7013
intro 7014
mp 6981 6982 7015
intro 7016
mp 6915 887 7017
intro 7018
mp 6917 6973 7019
intro 7020
dne 7021
mp 6915 887 7022
intro 7023
gen 7024
mp 236 6903 7025
intro 7026
dne 7027
intro 7028
mp 231 887 887
intro 7030
intro 7031
mp 239 887 7032
intro 7033
dne 7034
mp 231 7029 7035
mp 6897 887 7036
intro 7037
gen 7038
mp 242 887 7039
intro 7040
dne 7041
intro 7042
gen 7043
mp 6845 6886 7044
gen 7045
mp 245 6833 7046
intro 7047
gen 5917
mp 226 7048 7049
intro 7050
spec 197 1 887
mp 191 7052 5891
intro 7053
gen 7054
mp 221 7051 7055
intro 7056
spec 3894 1 3895
spec 3948 5 7058
imp 514 1532
imp 120 7060
spec 209 5 887
spec 7061 1 7062
mp 107 7063 887
mp 186 7064 887
mp 185 7059 7065
mp 203 7066 887
mp 3973 3974 7067
intro 7068
dne 7069
intro 7070
intro 7071
gen 7072
gen 7073
mp 214 7057 7074
intro 7075
mp 191 7052 887
= 470 111
imp 7078 83
all 7079
imp 7080 83
spec 7079 1 887
+ 469 5
= 7083 1
= 1 132
refl 134
law 7086
subst 7085 134 17 887 7087
subst 265 17 134 7088 5928
= 7083 127
+ 51 3508
+ 111 192
+ 126 6
= 1 7093
= 7093 1
+ 111 215
+ 126 1245
= 7097 1
+ 51 112
+ 51 4107
= 7100 215
spec 3802 1 3803
refl 7099
law 7103
subst 7101 112 3508 7102 7104
+ 126 215
+ 51 127
= 7106 7107
+ 471 8
+ 5 3451
= 7109 7110
all 7111
spec 34 111 887
spec 7112 51 7113
spec 7108 1 7114
subst 7098 7099 7091 7105 7115
= 7093 127
refl 7092
law 7118
subst 7117 192 215 6627 7119
subst 7095 7096 7091 7116 7120
subst 7094 7092 7091 7121 7119
+ 51 111
+ 7123 1
+ 51 126
+ 7125 5
= 7126 1
+ 7125 1
= 7128 7107
spec 1276 111 1277
spec 7129 1 7130
subst 7127 7099 7091 7105 7131
= 7083 13
= 469 1
spec 3802 51 3803
= 1 6568
= 6568 1
s 3301
s 4361
= 7139 192
refl 7138
law 7141
subst 7140 3301 111 3303 7142
addS 111 0
law 7144
subst 7137 7138 227 7143 7145
refl 6556
law 7147
subst 7136 6556 227 7146 7148
subst 7134 6556 7123 7135 7149
refl 492
law 7151
subst 7133 227 7123 7150 7152
subst 7084 7124 7091 7132 7153
subst 7084 7091 7092 7122 7154
subst 7090 192 5 6730 7155
subst 7084 134 17 7089 7156
mp 1949 7082 7157
intro 7158
mp 7081 887 7159
intro 7160
gen 7161
mp 195 7077 7162
intro 7163
dne 7164
mp 1952 887 7165
intro 7166
= 111 112
subst 7168 0 1 4233 4239
subst 4225 25 5 887 7169
mp 37 887 7170
intro 7171
dne 7172
mp 1952 887 7173
intro 7174
mp 191 7167 7175
intro 7176
dne 7177
mp 1952 887 7178
intro 7179
gen 7180
mp 106 887 7181
intro 7182
dne 7183
intro 7184
intro 7185
gen 7186
gen 7187
mp 210 7076 7188
intro 7189
imp 185 83
= 8 167
imp 7192 83
all 7193
imp 7194 83
imp 7191 7195
all 7196
imp 205 7197
all 7198
imp 96 83
imp 7200 368
all 7201
ind 205
mp 96 887 4720
intro 7204
dne 7205
intro 7206
gen 7207
mp 7202 7203 7208
= 25 227
imp 7210 83
all 7211
imp 7212 83
= 8 469
imp 7214 83
all 7215
imp 7216 83
spec 174 1 887
spec 173 17 7218
imp 3885 83
imp 7220 5257
spec 7221 1 887
imp 3885 5216
spec 174 17 887
spec 7223 1 7224
mp 120 7225 887
subst 2090 192 5 6730 7226
mp 1952 887 7227
intro 7228
mp 4009 7222 7229
mp 3854 7219 7230
subst 7217 192 5 6730 7231
mp 7213 887 7232
intro 7233
gen 7234
mp 195 7077 7235
intro 7236
dne 7237
mp 7195 887 7238
intro 7239
= 8 227
imp 7241 83
all 7242
imp 7243 83
spec 96 6 887
subst 7244 0 1 4233 7245
mp 7195 887 7246
intro 7247
mp 191 7240 7248
intro 7249
dne 7250
intro 7251
gen 7252
intro 7253
gen 7254
mp 7199 7209 7255
mp 206 7190 7256
intro 7257
= 192 0
imp 7259 83
= 6 192
imp 7261 83
all 7262
imp 7263 83
imp 7260 7264
imp 197 7265
all 7266
imp 2506 83
= 0 192
imp 7269 83
all 7270
imp 7271 83
imp 7268 7272
ind 197
mp 2506 887 2557
intro 7275
dne 7276
intro 7277
mp 7273 7274 7278
= 192 192
spec 7262 1 887
refl 192
law 7282
mp 7280 7281 7283
intro 7284
intro 7285
intro 7286
gen 7287
mp 7267 7279 7288
mp 198 7258 7289
intro 7290
mp 185 7059 887
spec 109 1 887
spec 108 5 7293
mp 322 7294 3272
mp 203 7292 7295
mp 3973 3974 7296
intro 7297
intro 7298
gen 7299
gen 7300
mp 189 7291 7301
intro 7302
nz 1
law 7304
+ 5 192
= 7306 1353
+ 1 6
= 7308 2571
= 6 0
imp 7309 7310
+ 1 167
= 7312 13
= 167 5
imp 7313 7314
all 7315
spec 46 192 887
spec 7316 0 7317
spec 7311 5 7318
+ 17 6
= 7320 1
+ 167 5
= 7322 1
subst 7323 5 1353 4332 887
+ 51 13
= 1 7322
+ 1247 5
= 7327 1
+ 51 18
= 7329 215
refl 1274
law 7331
subst 7330 8 13 6109 7332
spec 1272 1 1278
subst 7328 1274 7325 7333 7334
= 7322 13
refl 7
law 7337
subst 7336 6 1245 1369 7338
subst 7323 1273 7325 7335 7339
subst 7326 7 7325 7340 7338
+ 5 215
+ 17 1245
= 7343 1
spec 1260 1 1266
subst 7344 1274 7325 7333 7345
= 7320 25
refl 7306
law 7348
subst 7347 192 215 6627 7349
subst 7321 7342 7325 7346 7350
subst 7321 7325 7 7341 7351
subst 7321 7 1353 7324 7352
mp 7307 7319 7353
mp 7259 7305 7354
mp 83 887 7355
intro 7356
gen 7357
mp 178 887 7358
intro 7359
dne 7360
intro 7361
gen 7362
mp 181 7303 7363
intro 7364
spec 5246 1 887
+ 227 5
= 7367 192
subst 290 5 25 4211 1110
= 7367 1
+ 51 42
s 25
s 134
= 1 7373
= 7373 1
+ 42 51
+ 623 51
= 7377 1
+ 1 1247
= 7342 1274
spec 34 1 887
spec 33 51 7381
spec 7380 17 7382
+ 1 1350
+ 5 6556
= 7385 8
spec 3509 51 3510
refl 7384
law 7388
subst 7386 1350 1247 7387 7389
= 3975 1262
spec 23 1 887
spec 22 17 7392
spec 7391 51 7393
subst 7378 7384 7379 7390 7394
subst 7378 7379 7371 7383 7395
s 42
= 1 7377
+ 42 0
s 7399
+ 623 0
s 7401
= 7402 192
add0 42
law 7404
refl 7400
law 7406
subst 7403 7399 42 7405 7407
addS 42 0
law 7409
subst 7378 7400 7397 7408 7410
refl 7376
law 7412
subst 7398 7376 7397 7411 7413
= 7373 192
refl 7372
law 7416
subst 7415 25 42 3511 7417
subst 7375 7397 7376 7414 7418
subst 7375 7376 7371 7396 7419
subst 7374 7372 7371 7420 7417
+ 7123 5
= 7422 1
+ 51 134
= 7424 215
refl 1259
law 7426
subst 7425 25 42 3511 7427
= 7124 7099
spec 1276 17 1277
spec 7429 1 7430
subst 7423 1259 7371 7428 7431
= 7367 13
= 227 1
= 1 6556
= 6556 1
= 7138 192
refl 1356
law 7438
subst 7437 1355 17 3292 7439
addS 17 0
law 7441
subst 7436 1356 167 7440 7442
refl 1350
law 7444
subst 7435 1350 167 7443 7445
subst 7434 1350 1247 7387 7446
refl 168
law 7448
subst 7433 167 1247 7447 7449
subst 7370 1271 7371 7432 7450
subst 7370 7371 7372 7421 7451
subst 7368 25 5 7369 7452
mp 169 7366 7453
intro 7454
mp 5248 887 7455
intro 7456
gen 7457
mp 106 887 7458
intro 7459
dne 7460
intro 7461
gen 7462
gen 7463
mp 175 7365 7464
intro 7465
spec 129 1 887
+ 112 5
= 7468 18
= 4525 112
= 4107 111
imp 7470 7471
= 4119 8
= 4118 5
imp 7473 7474
all 7475
spec 40 112 887
spec 7476 17 7477
spec 7472 5 7478
+ 4107 17
= 7480 1
+ 1 623
+ 132 5
= 1 7483
= 7483 1
+ 561 5
= 7486 1
+ 5 3508
spec 1264 1 1265
spec 32 111 7489
+ 17 4107
= 7491 25
refl 1262
law 7493
subst 7492 112 3508 7102 7494
+ 17 127
= 3984 7496
spec 1418 111 1419
spec 7497 1 7498
subst 7487 1262 7488 7495 7499
subst 7487 7488 7482 7490 7500
= 7483 13
refl 158
law 7503
subst 7502 134 623 3804 7504
subst 7485 3975 7482 7501 7505
subst 7484 158 7482 7506 7504
+ 3508 5
+ 3859 17
= 7509 1
+ 1 134
+ 5 132
= 7512 8
refl 7511
law 7514
subst 7513 134 623 3804 7515
+ 3859 1
= 7517 4508
spec 22 111 7392
spec 7518 5 7519
subst 7510 7511 7482 7516 7520
= 7480 42
refl 7468
law 7523
subst 7522 112 3508 7102 7524
subst 7481 7508 7482 7521 7525
subst 7481 7482 158 7507 7526
subst 7481 158 18 887 7527
mp 7469 7479 7528
mp 113 7467 7529
intro 7530
mp 131 887 7531
intro 7532
gen 7533
mp 161 887 7534
intro 7535
dne 7536
intro 7537
gen 7538
gen 7539
gen 7540
mp 166 7466 7541
intro 7542
* 471 111
+ 7544 1
= 7545 145
imp 7546 83
all 7547
imp 7548 83
* 728 126
+ 7550 1
= 7551 7544
imp 7552 83
all 7553
imp 7554 83
* 5 111
+ 7556 411
+ 7544 7557
= 7558 145
spec 7553 7557 887
* 17 126
+ 7561 64
+ 7550 7562
= 7563 4418
= 1 4132
refl 4120
law 7566
subst 7565 4120 126 887 7567
subst 975 126 4120 7568 5376
* 4132 5
+ 7561 7570
+ 7550 7571
* 4132 1
= 7572 7573
= 1 4107
refl 112
law 7576
subst 7575 112 17 887 7577
subst 265 17 112 7578 5928
= 7572 1
* 111 471
+ 7556 7581
+ 4492 7582
+ 64 7583
* 4120 112
* 4132 4107
= 1 7586
= 7586 1
* 3866 3508
+ 17 728
* 7590 3859
= 7591 1
+ 64 7556
+ 4492 7581
+ 7593 7594
* 5 17
+ 7596 7561
* 126 728
+ 4498 7598
+ 7597 7599
= 7600 1
+ 7556 7594
+ 64 7602
+ 7561 7599
+ 7596 7604
+ 7596 1
= 7605 7606
+ 7561 4503
+ 7561 1
+ 4498 7609
= 7608 7610
+ 7581 8
+ 7581 1
+ 5 7613
= 7612 7614
all 7615
spec 34 7556 887
spec 7616 4492 7617
spec 7611 7581 7618
refl 7603
law 7620
subst 7607 7602 7583 7619 7621
+ 7597 1
+ 7596 7609
= 7623 7624
* 17 111
+ 7626 5
+ 7627 1
+ 7626 8
= 7628 7629
all 7630
spec 23 64 887
spec 7631 7556 7632
spec 7625 7594 7633
subst 7601 7603 7584 7622 7634
* 5 3508
* 471 3508
+ 7636 7637
* 17 3859
* 728 3859
+ 7639 7640
= 7641 1
+ 7593 7637
+ 7597 7640
= 7644 7623
= 7640 1
+ 565 7544
+ 729 7550
= 7648 1
+ 4492 7544
+ 4498 7550
= 7651 4503
spec 4535 111 4536
refl 7650
law 7654
subst 7652 7544 7581 7653 7655
+ 1 7550
= 7648 7657
refl 7647
law 7659
subst 7658 565 4492 4537 7660
subst 7649 7650 7594 7656 7661
* 728 8
+ 729 731
= 7663 7664
spec 6399 1 6400
spec 7665 111 7666
subst 7646 7647 7594 7662 7667
refl 7643
law 7669
subst 7645 7637 7594 7668 7670
+ 1 7640
= 7641 7672
= 7639 1
+ 59 7556
+ 69 7561
+ 1 7561
= 7676 7677
= 70 1474
spec 66 5 887
spec 7679 1 7680
refl 7675
law 7682
subst 7678 59 64 7681 7683
* 111 8
+ 147 271
= 7685 7686
all 7687
spec 74 5 887
spec 7688 1 7689
spec 72 111 7690
subst 7674 7675 7593 7684 7691
refl 7638
law 7693
subst 7673 7636 7593 7692 7694
subst 7642 7643 7595 7671 7695
* 7590 1
+ 70 731
= 7697 7698
* 134 1
+ 271 59
= 7700 7701
all 7702
spec 80 5 887
spec 7703 471 7704
spec 7699 3508 7705
subst 7592 7638 7595 7696 7706
subst 7592 7595 7584 7635 7707
* 3866 112
* 7590 4107
= 7710 7697
refl 7709
law 7712
subst 7711 112 3508 7102 7713
* 1 4107
= 7586 7715
spec 3581 5 3582
refl 7585
law 7718
subst 7716 4120 3866 7717 7719
subst 7588 7709 7589 7714 7720
subst 7588 7589 7584 7708 7721
subst 7587 7585 7584 7722 7719
+ 4492 7556
+ 64 7724
+ 7581 7725
+ 4498 7561
+ 7596 7727
+ 7598 7728
= 7729 1
+ 7581 7724
+ 64 7731
+ 7598 7727
+ 7596 7733
= 7734 7606
= 7733 1
+ 7581 7556
+ 4492 7737
+ 7598 7561
+ 4498 7739
= 7740 4503
+ 7598 1
+ 1 7598
= 7742 7743
spec 15 7581 887
spec 7744 7556 7745
refl 7738
law 7747
subst 7741 7737 7582 7746 7748
+ 7598 4503
+ 4498 7742
= 7750 7751
* 471 2055
+ 7753 8
+ 7753 1
+ 5 7755
= 7754 7756
all 7757
spec 34 7581 887
spec 7758 4492 7759
spec 7752 7556 7760
subst 7736 7738 7583 7749 7761
refl 7732
law 7763
subst 7735 7731 7583 7762 7764
+ 7598 7606
+ 7596 7742
= 7766 7767
spec 7758 64 7759
spec 7768 7724 7769
subst 7730 7732 7584 7765 7770
* 4120 1
+ 7556 7772
+ 7581 7773
+ 7598 7571
= 7775 7742
= 7571 1
+ 64 4492
+ 7556 7778
+ 7596 4498
+ 7561 7780
= 7781 1
+ 7556 4492
+ 64 7783
+ 7561 4498
+ 7596 7785
= 7786 7606
= 7609 7677
spec 15 7556 887
spec 7788 4492 7789
refl 7784
law 7791
subst 7787 7783 7724 7790 7792
+ 7561 7606
= 7794 7624
spec 7616 64 7617
spec 7795 4492 7796
subst 7782 7784 7725 7793 7797
= 7571 7609
= 7570 1
* 3866 1
* 7590 5
= 7802 1
+ 59 565
+ 69 729
= 7805 1
+ 64 565
+ 7596 729
= 7808 7606
refl 7807
law 7810
subst 7809 565 4492 4537 7811
= 7805 6368
refl 7804
law 7814
subst 7813 59 64 7681 7815
subst 7806 7807 7778 7812 7816
spec 7699 1 7705
subst 7803 7804 7778 7817 7818
= 7570 64
refl 7772
law 7821
subst 7820 4120 3866 7717 7822
subst 7800 7801 7778 7819 7823
refl 7773
law 7825
subst 7799 7772 7778 7824 7826
subst 7777 7779 7725 7798 7827
refl 7774
law 7829
subst 7776 7773 7725 7828 7830
+ 1 7571
= 7572 7832
+ 7544 7773
refl 7834
law 7835
subst 7833 7544 7581 7653 7836
subst 7580 7774 7726 7831 7837
subst 7580 7726 7584 7771 7838
subst 7580 7584 7585 7723 7839
subst 7574 112 17 7579 7840
subst 7564 4120 126 7569 7841
mp 7559 7560 7842
intro 7843
mp 7555 887 7844
intro 7845
gen 7846
mp 115 887 7847
intro 7848
dne 7849
mp 7549 887 7850
intro 7851
gen 7852
mp 130 887 7853
intro 7854
dne 7855
intro 7856
intro 7857
gen 7858
gen 7859
gen 7860
gen 7861
mp 157 7543 7862
intro 7863
+ 471 111
+ 7865 1
= 7866 132
imp 7867 83
all 7868
imp 7869 83
+ 728 126
+ 7871 1
= 7872 7865
imp 7873 83
all 7874
imp 7875 83
+ 7865 8
= 7877 132
spec 7874 8 887
+ 7871 18
= 7880 3508
= 7880 4133
= 7880 1
+ 5 4456
+ 1 7884
+ 4120 112
+ 4132 4107
= 1 7887
= 7887 1
+ 3866 3508
+ 7590 3859
= 7891 1
+ 1 4456
+ 5 7893
spec 32 4456 7489
+ 471 3508
+ 5 7896
+ 728 3859
+ 17 7898
= 7899 25
= 7898 1
+ 1 7865
+ 5 7871
= 7903 8
spec 3581 111 3582
refl 7902
law 7906
subst 7904 7865 4456 7905 7907
+ 2055 8
+ 5 3711
= 7909 7910
all 7911
spec 34 471 887
spec 7912 1 7913
spec 3465 111 7914
subst 7901 7902 7893 7908 7915
refl 7897
law 7917
subst 7900 7896 7893 7916 7918
+ 7590 1
+ 17 3463
= 7920 7921
spec 1418 471 1419
spec 7922 3508 7923
subst 7892 7897 7894 7919 7924
subst 7892 7894 7885 7895 7925
+ 3866 112
+ 7590 4107
= 7928 7920
refl 7927
law 7930
subst 7929 112 3508 7102 7931
+ 1 4107
= 7887 7933
refl 7886
law 7935
subst 7934 4120 3866 7717 7936
subst 7889 7927 7890 7932 7937
subst 7889 7890 7885 7926 7938
subst 7888 7886 7885 7939 7936
+ 4456 13
+ 4466 3946
= 7942 1
+ 1 3866
+ 111 7944
+ 5 7590
+ 126 7946
= 7947 1
+ 111 3866
+ 1 7949
+ 126 7590
+ 5 7951
= 7952 8
+ 126 25
= 7954 7496
spec 7112 5 7113
spec 7955 471 7956
refl 7950
law 7958
subst 7953 7949 7884 7957 7959
spec 7112 1 7113
spec 4509 3866 7961
subst 7948 7950 7885 7960 7962
+ 471 13
+ 111 7964
+ 728 3946
+ 126 7966
= 7967 127
= 7966 1
+ 1 4120
+ 5 4132
= 7971 8
refl 7970
law 7973
subst 7972 4120 3866 7717 7974
spec 3465 5 7914
subst 7969 7970 7944 7975 7976
refl 7965
law 7978
subst 7968 7964 7944 7977 7979
+ 4466 1
+ 126 3463
= 7981 7982
= 6154 7109
all 7984
spec 23 111 887
spec 7985 471 7986
spec 7983 13 7987
subst 7943 7965 7945 7980 7988
subst 7943 7945 7885 7963 7989
+ 4456 8
+ 4466 18
= 7992 7981
refl 7991
law 7994
subst 7993 8 13 6109 7995
+ 1 18
= 7880 7997
refl 7877
law 7999
subst 7998 7865 4456 7905 8000
subst 7883 7991 7941 7996 8001
subst 7883 7941 7885 7990 8002
subst 7883 7885 7886 7940 8003
subst 7882 112 17 7579 8004
subst 7881 4120 126 7569 8005
mp 7878 7879 8006
intro 8007
mp 7876 887 8008
intro 8009
gen 8010
mp 115 887 8011
intro 8012
dne 8013
mp 7870 887 8014
intro 8015
gen 8016
mp 130 887 8017
intro 8018
dne 8019
intro 8020
intro 8021
gen 8022
gen 8023
gen 8024
gen 8025
mp 144 7864 8026
intro 8027
= 4507 17
spec 4807 8 887
+ 471 18
= 8031 1
= 8031 13
= 1 4118
refl 4107
law 8035
subst 8034 4107 111 887 8036
refl 111
law 8038
subst 947 111 4107 8037 8039
+ 1 3859
+ 4118 5
= 1 8042
= 8042 1
+ 3996 5
= 8045 1
+ 5 3801
spec 32 126 7489
+ 17 4120
= 8049 25
spec 3453 1 3454
refl 4508
law 8052
subst 8050 127 3801 8051 8053
+ 17 3451
= 3997 8055
spec 1418 126 1419
spec 8056 1 8057
subst 8046 4508 8047 8054 8058
subst 8046 8047 8041 8048 8059
= 8042 13
spec 3453 5 3454
refl 4525
law 8063
subst 8061 4107 3859 8062 8064
subst 8044 7517 8041 8060 8065
subst 8043 4525 8041 8066 8064
+ 126 13
+ 471 3946
= 8069 1
+ 5 4118
= 8071 8
refl 7933
law 8073
subst 8072 4107 3859 8062 8074
spec 3466 1 3467
spec 7111 5 8076
subst 8070 7933 8041 8075 8077
= 8031 3451
refl 4507
law 8080
subst 8079 8 13 6109 8081
subst 8032 8068 8041 8078 8082
subst 8032 8041 4525 8067 8083
subst 8033 4107 111 8040 8084
subst 8032 112 17 7579 8085
mp 8029 8030 8086
intro 8087
mp 4809 887 8088
intro 8089
gen 8090
mp 115 887 8091
intro 8092
dne 8093
mp 4039 887 8094
intro 8095
gen 8096
mp 115 887 8097
intro 8098
dne 8099
intro 8100
intro 8101
gen 8102
gen 8103
gen 8104
mp 125 8028 8105
intro 8106
= 1353 1
spec 105 0 887
= 1355 1
subst 8110 5 1 887 1359
mp 8108 8109 8111
intro 8112
intro 8113
gen 8114
gen 8115
mp 110 8107 8116
intro 8117
= 1452 192
spec 99 51 887
= 1 6
subst 8121 192 215 6627 7283
subst 6615 215 192 8122 6611
mp 8119 8120 8123
intro 8124
gen 8125
mp 102 8118 8126
intro 8127
spec 94 1 887
mp 3 8129 5048
intro 8130
gen 8131
mp 97 8128 8132
intro 8133
= 2571 1
spec 89 0 887
mp 8135 8136 6619
intro 8137
gen 8138
mp 92 8134 8139
intro 8140
* 1 0
= 8142 0
spec 84 0 887
mul0 1
law 8145
mp 8143 8144 8146
intro 8147
gen 8148
mp 87 8141 8149
intro 8150
* 596 5
= 8152 1
* 1 18
* 5 596
= 8155 1
+ 1474 64
+ 7556 7596
= 8158 1
+ 70 64
+ 147 7596
= 8161 4683
spec 66 1 887
spec 65 5 8163
refl 8160
law 8165
subst 8162 64 59 8164 8166
+ 1 7596
= 8158 8168
spec 65 17 8163
refl 8157
law 8171
subst 8169 1474 70 8170 8172
subst 8159 8160 77 8167 8173
* 5 112
+ 7556 59
= 8175 8176
spec 74 1 887
spec 73 17 8178
spec 8177 5 8179
subst 8156 8157 77 8174 8180
* 596 1
* 1 596
= 8182 8183
spec 66 18 887
spec 8184 1 8185
subst 8153 8154 77 8181 8186
gen 8187
gen 8188
gen 8189
mp 81 8151 8190
intro 8191
* 17 7306
* 17 192
+ 69 8194
= 8193 8195
imp 72 8196
all 8197
* 5 2571
+ 59 2561
= 8199 8200
ind 72
* 17 1353
= 8203 1
= 69 1
+ 59 0
+ 69 0
= 8207 250
= 1 2565
refl 2561
law 8210
subst 8209 2561 0 2574 8211
refl 8206
law 8213
subst 8208 0 2561 8212 8214
= 1 8207
add0 59
law 8217
subst 8216 8206 59 8218 8214
subst 8205 8206 8200 8215 8219
= 8203 70
refl 8199
law 8222
subst 8221 2571 1 6619 8223
subst 8204 59 8200 8220 8224
mp 8201 8202 8225
* 111 7320
= 8227 1
* 17 9
s 18
* 111 8230
= 8231 1
+ 68 17
* 111 18
+ 8234 111
= 8235 1
+ 71 17
+ 438 147
+ 8238 111
= 8239 1
+ 70 17
+ 69 8241
+ 147 111
+ 438 8243
= 8244 439
* 111 6
= 1 8246
mulS 17 1
law 8248
refl 8194
law 8250
subst 8247 8194 8241 8249 8251
refl 8242
law 8253
subst 8245 8241 8194 8252 8254
+ 8238 1
+ 438 4683
= 8256 8257
+ 5094 1
+ 497 8
= 8259 8260
all 8261
spec 23 69 887
spec 8262 70 8263
spec 8258 17 8264
subst 8240 8242 8195 8255 8265
= 8235 3508
refl 8233
law 8268
subst 8267 68 71 887 8269
subst 8236 8237 8195 8266 8270
mulS 17 8
law 8272
subst 8232 8233 8195 8271 8273
= 8227 271
addS 5 1
law 8276
refl 8193
law 8278
subst 8275 7306 9 8277 8279
subst 8228 8229 8195 8274 8280
intro 8281
gen 8282
mp 8198 8226 8283
gen 8284
gen 8285
mp 75 8192 8286
intro 8287
* 5 192
* 192 5
= 8289 8290
imp 65 8291
all 8292
= 8142 48
ind 65
= 2561 1
= 1 675
refl 48
law 8298
subst 8297 48 0 3294 8299
subst 8296 0 48 8300 8146
mp 8294 8295 8301
* 17 6
= 8303 1
+ 59 5
+ 69 17
= 8306 1
+ 64 5
* 6 17
= 1 8309
spec 62 1 887
spec 61 5 8311
refl 8290
law 8313
subst 8310 8290 8308 8312 8314
= 8306 42
refl 8305
law 8317
subst 8316 59 64 887 8318
subst 8307 8308 8290 8315 8319
mulS 5 1
law 8321
subst 8304 8305 8290 8320 8322
intro 8323
gen 8324
mp 8293 8302 8325
gen 8326
mp 67 8288 8327
intro 8328
* 6 192
+ 8289 192
= 8330 8331
imp 61 8332
all 8333
+ 8142 0
= 6868 8335
ind 61
= 6872 1
= 1 2562
add0 8142
law 8340
refl 8335
law 8342
subst 8339 8335 8142 8341 8343
= 1 2561
refl 8142
law 8346
subst 8345 8142 0 8146 8347
subst 1771 8142 8335 8344 8348
subst 8338 0 8335 8349 6876
mp 8336 8337 8350
* 167 6
= 8352 1
+ 5265 167
= 8354 1
+ 60 6
+ 69 5
+ 8357 167
= 8358 1
+ 60 5
s 8360
+ 8357 17
s 8362
= 8363 1
+ 8305 1
s 8365
+ 8306 5
s 8367
= 8368 1
+ 8305 192
+ 8306 6
= 8371 7308
= 1 8303
refl 8289
law 8374
subst 8373 8289 8305 8322 8375
refl 8370
law 8377
subst 8372 8305 8289 8376 8378
= 1 8371
addS 8305 1
law 8381
subst 8380 8370 8366 8382 8378
subst 8369 8370 8331 8379 8383
= 8363 192
+ 8357 1
+ 250 5
= 8386 8387
+ 5046 1
+ 439 5
= 8389 8390
all 8391
spec 29 59 887
spec 8392 1 8393
spec 8388 5 8394
refl 8361
law 8396
subst 8385 8360 8365 8395 8397
subst 8364 8366 8331 8384 8398
addS 60 5
law 8400
subst 8359 8361 8331 8399 8401
= 8354 7312
subst 8403 58 60 887 7003
subst 8355 8356 8331 8402 8404
mulS 6 1
law 8406
subst 8353 7001 8331 8405 8407
intro 8408
gen 8409
mp 8334 8351 8410
gen 8411
mp 63 8329 8412
intro 8413
* 51 192
= 8415 192
imp 56 8416
all 8417
* 51 0
= 8419 0
ind 56
mul0 51
law 8422
mp 8420 8421 8423
* 51 6
= 8425 1
+ 55 51
+ 1291 51
= 8428 1
+ 55 0
s 8430
+ 1291 0
s 8432
= 8433 1
s 55
s 1291
= 8436 192
refl 8435
law 8438
subst 8437 55 1 887 8439
= 8433 192
add0 55
law 8442
refl 8431
law 8444
subst 8441 8430 55 8443 8445
subst 8434 8435 192 8440 8446
addS 55 0
law 8448
subst 8429 8431 192 8447 8449
mulS 51 1
law 8451
subst 8426 8427 192 8450 8452
intro 8453
gen 8454
mp 8418 8424 8455
mp 57 8414 8456
intro 8457
= 4775 1
+ 8142 1
+ 2561 5
= 8461 1
= 8461 13
refl 8460
law 8464
subst 8463 8142 0 8146 8465
subst 8462 2 1 5048 8466
mulS 1 0
law 8468
subst 8459 8460 1 8467 8469
gen 8470
mp 54 8458 8471
intro 8472
* 0 192
= 8474 0
imp 49 8475
all 8476
* 0 0
= 8478 0
ind 49
mul0 0
law 8481
mp 8479 8480 8482
* 0 6
= 8484 1
+ 48 0
+ 675 0
= 8487 1
add0 48
law 8489
subst 8488 48 0 887 8490
mulS 0 1
law 8492
subst 8485 8486 0 8491 8493
intro 8494
gen 8495
mp 8477 8483 8496
mp 50 8473 8497
intro 8498
= 112 25
imp 8500 2602
= 127 8
imp 8502 2681
all 8503
spec 40 17 887
spec 8504 5 8505
spec 8501 1 8506
= 623 1
spec 14 5 6610
subst 8508 13 8 8509 887
subst 4218 42 8 8510 3511
mp 36 8507 8511
intro 8512
gen 8513
gen 8514
gen 8515
mp 47 8499 8516
intro 8517
+ 17 192
= 8519 7306
imp 8520 37
imp 38 8521
all 8522
= 1353 2571
imp 8524 103
ind 38
subst 8110 2571 1 6619 887
subst 513 1353 1 8527 4332
intro 8528
mp 8525 8526 8529
= 7372 9
inj 25 8
law 8532
+ 111 6
= 8534 1
subst 8535 7306 9 8277 887
= 1 8534
addS 17 1
law 8538
refl 8519
law 8540
subst 8537 8519 7372 8539 8541
subst 7375 8519 9 8536 8542
mp 8531 8533 8543
mp 36 887 8544
intro 8545
intro 8546
gen 8547
mp 8523 8530 8548
gen 8549
gen 8550
mp 41 8518 8551
intro 8552
+ 111 18
= 8554 1
+ 596 5
= 8556 1
+ 3946 1
+ 17 112
= 613 8559
spec 1418 17 1419
spec 8560 1 8561
= 8556 13
refl 19
law 8564
subst 8563 18 3946 3956 8565
subst 8557 8558 31 8562 8566
= 1 8556
+ 596 1
+ 111 25
= 8569 8570
spec 4527 5 4528
spec 8571 1 8572
subst 8568 19 20 8573 8565
subst 8555 19 31 8567 8574
gen 8575
gen 8576
gen 8577
mp 35 8553 8578
intro 8579
+ 17 13
+ 134 17
= 1 8582
spec 4527 1 4528
spec 1417 5 8584
refl 26
law 8586
subst 8583 26 8581 8585 8587
= 8554 112
refl 20
law 8590
subst 8589 8 13 6109 8591
subst 8555 8581 26 8588 8592
subst 8557 20 26 8593 8573
gen 8594
gen 8595
gen 8596
mp 30 8580 8597
intro 8598
+ 18 192
+ 17 7306
= 8600 8601
imp 21 8602
all 8603
+ 8 0
+ 5 2571
= 8605 8606
ind 21
+ 18 0
= 8609 1
= 18 25
= 1 1353
refl 2571
law 8613
subst 8612 2571 1 6619 8614
subst 8611 1 2571 8615 4334
add0 8
law 8617
subst 8610 8 8606 8616 8618
mp 8607 8608 8619
+ 596 6
= 8621 1
s 19
s 8556
= 8624 1
s 20
s 8554
= 8627 1
+ 17 9
+ 111 8230
= 8630 112
= 1 7320
subst 8632 7306 9 8277 7349
refl 8629
law 8634
subst 8631 9 7306 8633 8635
= 1 8630
addS 17 8
law 8638
subst 8637 8629 8626 8639 8635
subst 8628 8629 8601 8636 8640
= 8624 192
refl 8623
law 8643
subst 8642 19 20 887 8644
subst 8625 8626 8601 8641 8645
addS 18 1
law 8647
subst 8622 8623 8601 8646 8648
intro 8649
gen 8650
mp 8604 8620 8651
gen 8652
gen 8653
mp 24 8599 8654
intro 8655
+ 192 5
= 7306 8657
imp 14 8658
all 8659
= 2571 2
ind 14
= 1 6144
refl 2
law 8664
subst 8663 2 1 5048 8665
subst 8108 1 2 8666 6619
mp 8661 8662 8667
= 8230 1
s 13
+ 6 17
= 1 8671
spec 11 1 887
spec 10 5 8673
refl 8657
law 8675
subst 8672 8657 8670 8674 8676
= 8230 192
refl 9
law 8679
subst 8678 8 13 887 8680
subst 8669 8670 8657 8677 8681
subst 7321 9 8657 8682 8277
intro 8683
gen 8684
mp 8660 8668 8685
gen 8686
mp 16 8656 8687
intro 8688
+ 6 192
s 7306
= 8690 8691
imp 10 8692
all 8693
+ 192 0
= 8695 6616
ind 10
+ 6 0
= 8698 1
subst 7261 1 2571 8615 7283
add0 192
law 8701
subst 8699 192 6616 8700 8702
mp 8696 8697 8703
+ 167 6
= 8705 1
s 7
s 7322
= 8708 1
s 9
s 8230
= 8711 192
refl 8710
law 8713
subst 8712 9 7306 8633 8714
= 8708 192
refl 8707
law 8717
subst 8716 7 9 887 8718
subst 8709 8710 8691 8715 8719
addS 6 1
law 8721
subst 8706 8707 8691 8720 8722
intro 8723
gen 8724
mp 8694 8704 8725
gen 8726
mp 12 8689 8727
intro 8728
+ 0 192
= 8730 192
imp 3 8731
all 8732
= 2568 0
ind 3
mp 8734 8735 2570
+ 0 6
= 8737 1
s 2
s 6144
= 8740 192
refl 8739
law 8742
subst 8741 2 1 887 8743
addS 0 1
law 8745
subst 8738 8739 192 8744 8746
intro 8747
gen 8748
mp 8733 8736 8749
mp 4 8729 8750"
open OddHalfKernel.ReplayBlock
theorem goalOk : allowed OddHalfKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take OddHalfKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take OddHalfKernel.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take OddHalfKernel.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take OddHalfKernel.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take OddHalfKernel.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take OddHalfKernel.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take OddHalfKernel.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done OddHalfKernel.Theory.pa target part6.rest := by decide +kernel
theorem verified : OddHalfKernel.accept OddHalfKernel.Theory.pa target certificate := 
  finish OddHalfKernel.Theory.pa target certificate goalOk
    (link OddHalfKernel.Theory.pa target (start certificate) 23 result0
    (link OddHalfKernel.Theory.pa target part0.rest 13 result1
    (link OddHalfKernel.Theory.pa target part1.rest 13 result2
    (link OddHalfKernel.Theory.pa target part2.rest 9 result3
    (link OddHalfKernel.Theory.pa target part3.rest 8 result4
    (link OddHalfKernel.Theory.pa target part4.rest 6 result5
    (link OddHalfKernel.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) :=
  OddHalfKernel.export_negative verified OddHalfKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) :=
  OddHalfKernel.export_correct verified OddHalfKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end OddHalfReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace OddHalfReplay
open OddHalfKernel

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

end OddHalfReplay
