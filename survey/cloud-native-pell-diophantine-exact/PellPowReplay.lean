-- Self-contained PellPowKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PellPowKernel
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

end PellPowKernel



namespace PellPowKernel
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

end PellPowKernel



namespace PellPowKernel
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

end PellPowKernel



namespace PellPowKernel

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

end PellPowKernel



namespace PellPowKernel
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

end PellPowKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PellPowKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PellPowKernel.Term.var
  | "z" => some ``PellPowKernel.Term.zero
  | "s" => some ``PellPowKernel.Term.succ
  | "+" => some ``PellPowKernel.Term.add
  | "*" => some ``PellPowKernel.Term.mul
  | "bot" => some ``PellPowKernel.Form.bot
  | "=" => some ``PellPowKernel.Form.eq
  | "in" => some ``PellPowKernel.Form.mem
  | "imp" => some ``PellPowKernel.Form.imp
  | "all" => some ``PellPowKernel.Form.allN
  | "allS" => some ``PellPowKernel.Form.allS
  | "refl" => some ``PellPowKernel.Law.refl
  | "inj" => some ``PellPowKernel.Law.injective
  | "nz" => some ``PellPowKernel.Law.nonzero
  | "add0" => some ``PellPowKernel.Law.addZero
  | "addS" => some ``PellPowKernel.Law.addSucc
  | "mul0" => some ``PellPowKernel.Law.mulZero
  | "mulS" => some ``PellPowKernel.Law.mulSucc
  | "?" => some ``PellPowKernel.Proof.hole
  | "hyp" => some ``PellPowKernel.Proof.hyp
  | "law" => some ``PellPowKernel.Proof.law
  | "intro" => some ``PellPowKernel.Proof.intro
  | "mp" => some ``PellPowKernel.Proof.app
  | "dne" => some ``PellPowKernel.Proof.dne
  | "gen" => some ``PellPowKernel.Proof.genN
  | "genS" => some ``PellPowKernel.Proof.genS
  | "spec" => some ``PellPowKernel.Proof.specN
  | "specS" => some ``PellPowKernel.Proof.specS
  | "subst" => some ``PellPowKernel.Proof.subst
  | "ind" => some ``PellPowKernel.Proof.ind
  | "comp" => some ``PellPowKernel.Proof.comp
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

end PellPowKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace PellPowKernel.ReplayBlock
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

end PellPowKernel.ReplayBlock


namespace PellPowReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PellPowKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
= 4 26
imp 204 9
all 205
imp 206 9
+ 32 1
= 31 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 207 213
imp 214 9
= 49 50
imp 216 9
all 217
imp 218 9
* 48 5
s 220
= 68 221
imp 222 9
all 223
imp 224 9
* 3 221
+ 226 24
= 13 227
imp 228 9
all 229
imp 230 9
imp 231 9
imp 225 232
imp 233 9
* 24 57
s 235
+ 236 3
s 48
* 238 5
s 239
= 237 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 235
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 234 253
imp 219 254
all 255
all 256
s 13
* 258 24
s 259
= 42 260
imp 261 9
all 262
imp 263 9
* 3 260
+ 265 5
= 31 266
imp 267 9
all 268
imp 269 9
imp 270 9
imp 264 271
imp 272 9
imp 273 9
imp 257 274
imp 275 9
imp 276 9
imp 215 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
imp 285 9
all 286
imp 287 9
all 288
all 289
= 23 57
imp 291 9
all 292
imp 293 9
= 23 50
imp 295 9
all 296
imp 297 9
+ 57 3
= 299 75
imp 300 9
all 301
imp 302 9
+ 50 3
= 304 75
imp 305 9
all 306
imp 307 9
* 258 258
+ 5 1
= 309 310
= 42 85
imp 312 9
all 313
imp 314 9
s 85
* 31 316
+ 317 88
s 318
+ 319 3
= 320 94
imp 321 9
all 322
imp 323 9
+ 99 318
= 57 325
imp 326 9
all 327
imp 328 9
imp 329 9
imp 324 330
imp 331 9
* 24 316
+ 31 333
s 334
+ 335 3
= 336 113
imp 337 9
all 338
imp 339 9
+ 118 334
= 75 341
imp 342 9
all 343
imp 344 9
imp 345 9
imp 340 346
imp 347 9
imp 348 9
imp 332 349
imp 350 9
imp 84 351
imp 66 352
imp 315 353
all 354
all 355
all 356
+ 138 3
v n9
s 359
* 360 5
s 361
= 358 362
imp 363 9
all 364
imp 365 9
* 3 362
+ 367 57
= 13 368
imp 369 9
all 370
imp 371 9
imp 372 9
imp 366 373
imp 374 9
* 360 24
s 376
= 137 377
imp 378 9
all 379
imp 380 9
* 3 377
+ 382 50
= 31 383
imp 384 9
all 385
imp 386 9
imp 387 9
imp 381 388
imp 389 9
imp 390 9
imp 375 391
imp 392 9
imp 393 9
imp 357 394
imp 395 9
imp 396 9
imp 40 397
imp 398 9
imp 399 9
imp 22 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
imp 408 9
all 409
imp 410 9
imp 411 9
all 412
imp 413 9
= 49 43
imp 415 9
all 416
imp 417 9
* 24 87
s 419
+ 420 3
= 421 240
imp 422 9
all 423
imp 424 9
+ 245 419
= 13 426
imp 427 9
all 428
imp 429 9
imp 430 9
imp 425 431
imp 432 9
imp 234 433
imp 418 434
all 435
all 436
v n8
s 438
* 439 24
s 440
= 42 441
imp 442 9
all 443
imp 444 9
* 3 441
+ 446 5
= 31 447
imp 448 9
all 449
imp 450 9
imp 451 9
imp 445 452
imp 453 9
imp 454 9
imp 437 455
imp 456 9
imp 457 9
imp 215 458
imp 459 9
imp 460 9
all 461
imp 462 9
imp 463 9
all 464
imp 465 9
= 4 5
imp 467 9
all 468
imp 469 9
= 299 5
imp 471 9
all 472
imp 473 9
* 75 3
= 475 31
imp 476 9
all 477
imp 478 9
* 31 31
* 24 24
* 5 481
+ 482 1
= 480 483
* 57 57
+ 485 1
+ 24 486
s 487
+ 488 3
* 2 5
* 490 57
= 489 491
imp 492 9
all 493
imp 494 9
imp 495 9
imp 484 496
imp 497 9
imp 498 9
imp 479 499
imp 500 9
imp 501 9
imp 474 502
imp 503 9
imp 504 9
imp 470 505
imp 506 9
imp 466 507
imp 414 508
imp 311 509
imp 308 510
imp 303 511
imp 298 512
imp 294 513
all 514
all 515
all 516
all 517
all 518
all 519
all 520
* 438 438
+ 57 1
= 522 523
v n13
= 42 525
imp 526 9
all 527
imp 528 9
v n16
* 31 530
v n15
* 532 24
+ 531 533
s 534
+ 535 3
= 536 94
imp 537 9
all 538
imp 539 9
+ 99 534
= 57 541
imp 542 9
all 543
imp 544 9
imp 545 9
imp 540 546
imp 547 9
* 24 530
+ 31 549
s 550
+ 551 3
= 552 113
imp 553 9
all 554
imp 555 9
+ 118 550
= 75 557
imp 558 9
all 559
imp 560 9
imp 561 9
imp 556 562
imp 563 9
imp 564 9
imp 548 565
imp 566 9
imp 84 567
imp 66 568
imp 529 569
all 570
all 571
all 572
+ 360 3
s 43
* 575 5
s 576
= 574 577
imp 578 9
all 579
imp 580 9
* 3 577
+ 582 359
= 13 583
imp 584 9
all 585
imp 586 9
imp 587 9
imp 581 588
imp 589 9
+ 439 3
* 575 24
s 592
= 591 593
imp 594 9
all 595
imp 596 9
* 3 593
+ 598 438
= 31 599
imp 600 9
all 601
imp 602 9
imp 603 9
imp 597 604
imp 605 9
imp 606 9
imp 590 607
imp 608 9
imp 609 9
imp 573 610
imp 611 9
imp 612 9
imp 40 613
imp 614 9
imp 615 9
imp 22 616
imp 617 9
imp 618 9
all 619
imp 620 9
imp 621 9
all 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 627 9
all 628
imp 629 9
= 155 441
imp 631 9
all 632
imp 633 9
+ 446 75
= 31 635
imp 636 9
all 637
imp 638 9
imp 639 9
imp 634 640
imp 641 9
imp 642 9
imp 437 643
imp 644 9
imp 645 9
imp 215 646
imp 647 9
imp 648 9
all 649
imp 650 9
imp 651 9
all 652
imp 653 9
= 438 304
* 2 438
* 656 50
* 50 50
+ 658 1
+ 24 659
= 657 660
* 5 24
+ 50 662
* 75 31
+ 664 13
* 5 3
+ 665 666
= 663 667
imp 668 9
all 669
imp 670 9
imp 671 9
all 672
imp 673 9
imp 661 674
imp 655 675
imp 654 676
imp 630 677
imp 524 678
all 679
all 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
= 23 525
imp 689 9
all 690
imp 691 9
= 23 85
imp 693 9
all 694
imp 695 9
+ 525 3
= 697 87
imp 698 9
all 699
imp 700 9
+ 85 3
= 702 87
imp 703 9
all 704
imp 705 9
* 575 575
+ 359 1
= 707 708
* 43 438
* 710 710
* 359 711
+ 712 1
= 485 713
= 4 438
imp 715 9
all 716
imp 717 9
+ 50 1
= 485 719
= 697 438
imp 721 9
all 722
imp 723 9
+ 85 13
= 725 57
imp 724 726
+ 438 3
= 728 525
imp 729 9
all 730
imp 731 9
= 13 0
imp 732 733
imp 734 9
imp 727 735
imp 736 9
* 2 57
* 738 85
* 85 85
+ 740 1
+ 75 741
= 739 742
v n19
= 42 744
imp 745 9
all 746
imp 747 9
* 31 532
v n14
* 750 24
+ 749 751
s 752
+ 753 3
= 754 94
imp 755 9
all 756
imp 757 9
+ 99 752
= 57 759
imp 760 9
all 761
imp 762 9
imp 763 9
imp 758 764
imp 765 9
* 24 532
+ 31 767
s 768
+ 769 3
= 770 113
imp 771 9
all 772
imp 773 9
+ 118 768
= 75 775
imp 776 9
all 777
imp 778 9
imp 779 9
imp 774 780
imp 781 9
imp 782 9
imp 766 783
imp 784 9
imp 84 785
imp 66 786
imp 748 787
all 788
all 789
all 790
s 530
* 792 5
s 793
= 591 794
imp 795 9
all 796
imp 797 9
* 3 794
+ 799 438
= 13 800
imp 801 9
all 802
imp 803 9
imp 804 9
imp 798 805
imp 806 9
* 792 24
s 808
= 358 809
imp 810 9
all 811
imp 812 9
* 3 809
+ 814 57
= 31 815
imp 816 9
all 817
imp 818 9
imp 819 9
imp 813 820
imp 821 9
imp 822 9
imp 807 823
imp 824 9
imp 825 9
imp 791 826
imp 827 9
imp 828 9
imp 40 829
imp 830 9
imp 831 9
imp 22 832
imp 833 9
imp 834 9
all 835
imp 836 9
imp 837 9
all 838
imp 839 9
imp 840 9
all 841
imp 842 9
imp 843 9
all 844
imp 845 9
* 57 24
+ 75 847
* 13 50
+ 849 5
* 57 3
+ 850 851
= 848 852
imp 853 9
all 854
imp 855 9
imp 856 9
all 857
imp 858 9
= 49 530
imp 860 9
all 861
imp 862 9
v n17
* 24 864
s 865
+ 866 3
= 867 240
imp 868 9
all 869
imp 870 9
+ 245 865
= 13 872
imp 873 9
all 874
imp 875 9
imp 876 9
imp 871 877
imp 878 9
imp 234 879
imp 863 880
all 881
all 882
s 750
* 884 24
s 885
= 42 886
imp 887 9
all 888
imp 889 9
* 3 886
+ 891 5
= 31 892
imp 893 9
all 894
imp 895 9
imp 896 9
imp 890 897
imp 898 9
imp 899 9
imp 883 900
imp 901 9
imp 902 9
imp 215 903
imp 904 9
imp 905 9
all 906
imp 907 9
imp 908 9
all 909
imp 910 9
= 3 24
imp 911 912
imp 859 913
imp 846 914
imp 219 915
imp 743 916
imp 737 917
imp 720 918
imp 718 919
imp 714 920
imp 709 921
imp 706 922
imp 701 923
imp 696 924
imp 692 925
all 926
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
all 937
all 938
imp 939 9
imp 688 940
imp 941 9
imp 942 9
imp 521 943
imp 944 9
imp 945 9
imp 290 946
imp 947 9
imp 948 9
imp 203 949
imp 950 9"
noncomputable def certificate : PellPowKernel.Proof :=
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
= 59 0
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
s 51
+ 221 1
* 51 117
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 132 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
+ 51 1
* 51 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 0
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
s 117
+ 254 1
= 255 0
imp 256 89
all 257
imp 258 89
v n6
* 254 260
s 261
= 174 262
imp 263 89
all 264
imp 265 89
v n7
* 1 262
+ 268 17
= 267 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 266 274
imp 275 89
* 254 132
s 277
= 7 278
imp 279 89
all 280
imp 281 89
v n5
* 1 278
+ 284 5
= 283 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 282 290
imp 291 89
v n9
* 17 293
v n8
* 295 5
+ 294 296
s 297
+ 298 1
s 254
* 300 260
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 297
= 267 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
* 5 293
+ 17 316
s 317
+ 318 1
* 300 132
s 320
= 319 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 317
= 283 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 315 335
imp 336 89
imp 292 337
imp 276 338
imp 259 339
all 340
all 341
all 342
imp 253 89
imp 237 344
imp 345 89
imp 346 89
imp 343 347
imp 348 89
imp 349 89
imp 253 350
imp 351 89
imp 352 89
imp 237 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
= 238 6
imp 370 89
all 371
imp 372 89
all 373
= 238 17
imp 375 89
all 376
imp 377 89
= 238 5
imp 379 89
all 380
imp 381 89
= 238 69
imp 383 89
all 384
imp 385 89
imp 382 386
imp 378 387
all 388
all 389
* 117 1
= 391 17
imp 392 89
all 393
imp 394 89
= 391 69
imp 396 89
all 397
imp 398 89
imp 395 399
all 400
all 401
all 402
imp 178 113
all 404
all 405
= 25 69
imp 407 89
all 408
imp 409 89
imp 382 410
all 411
all 412
= 8 117
imp 414 89
all 415
imp 416 89
= 59 17
imp 418 89
all 419
imp 420 89
imp 417 421
imp 382 422
all 423
imp 126 89
imp 424 425
imp 426 89
imp 427 89
imp 382 428
imp 429 89
imp 430 89
all 431
imp 432 89
all 433
all 434
= 7 254
imp 436 89
all 437
imp 438 89
* 254 1
+ 440 5
= 441 17
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
all 449
imp 450 89
all 451
all 452
* 173 117
s 454
= 7 455
imp 456 89
all 457
imp 458 89
* 455 1
+ 460 5
= 461 132
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
* 1 455
+ 469 5
= 132 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 459 475
imp 476 89
imp 468 477
all 478
all 479
all 480
all 481
imp 477 89
all 483
imp 484 89
all 485
all 486
all 487
imp 382 202
all 489
* 5 5
* 5 491
s 492
= 58 493
imp 494 89
all 495
imp 496 89
imp 382 497
all 498
* 117 17
* 500 59
* 153 70
= 501 502
all 503
all 504
all 505
all 506
= 238 132
imp 508 89
all 509
imp 510 89
= 8 132
imp 512 89
all 513
imp 514 89
= 59 283
imp 516 89
all 517
imp 518 89
imp 515 519
imp 382 520
all 521
= 25 117
imp 523 89
all 524
imp 525 89
= 7 17
imp 527 89
all 528
imp 529 89
* 173 283
s 531
* 532 5
* 254 283
s 534
* 535 1
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 530 544
imp 526 545
imp 522 546
imp 511 547
all 548
all 549
all 550
all 551
s 70
* 5 553
+ 554 1
* 17 555
s 556
s 69
* 558 553
= 557 559
all 560
all 561
all 562
= 59 117
imp 564 89
all 565
imp 566 89
imp 209 567
imp 382 568
all 569
= 7 117
imp 571 89
all 572
imp 573 89
* 6 132
s 575
* 576 1
* 278 17
s 578
= 577 579
imp 580 89
all 581
imp 582 89
imp 574 583
all 584
imp 585 89
all 586
imp 587 89
imp 570 588
imp 378 589
all 590
all 591
s 440
+ 500 5
* 593 594
+ 17 595
* 1 594
+ 597 17
* 598 254
+ 599 5
= 596 600
all 601
all 602
all 603
all 604
= 174 278
imp 606 89
all 607
imp 608 89
+ 284 17
= 283 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
* 278 1
= 618 5
imp 619 89
all 620
imp 621 89
+ 283 5
= 623 610
imp 624 89
all 625
imp 626 89
imp 627 89
imp 609 628
imp 629 89
imp 622 630
imp 617 631
all 632
all 633
all 634
all 635
all 636
= 238 117
imp 638 89
all 639
imp 640 89
= 59 132
imp 642 89
all 643
imp 644 89
imp 417 645
imp 382 646
all 647
= 5 610
imp 649 89
all 650
imp 651 89
imp 652 89
imp 609 653
imp 654 89
= 174 283
imp 656 89
all 657
imp 658 89
* 173 260
s 660
= 7 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 5
= 267 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
= 117 667
imp 675 89
all 676
imp 677 89
imp 678 89
imp 665 679
imp 680 89
imp 674 681
imp 659 682
all 683
all 684
imp 685 89
imp 655 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 417 691
imp 648 692
imp 641 693
all 694
all 695
all 696
all 697
imp 477 515
all 699
all 700
all 701
all 702
imp 205 530
all 704
all 705
s 132
+ 707 1
s 283
= 708 709
imp 710 89
all 711
imp 712 89
* 707 5
+ 714 117
= 715 283
* 707 1
+ 717 17
= 718 283
imp 719 209
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 174 254
imp 729 89
all 730
imp 731 89
+ 440 17
= 733 132
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 441 132
imp 741 89
all 742
imp 743 89
imp 744 89
imp 439 745
imp 746 89
imp 747 109
imp 740 748
all 749
all 750
all 751
all 752
imp 477 468
all 754
all 755
all 756
all 757
imp 292 109
imp 617 759
all 760
all 761
all 762
all 763
all 764
= 133 5
imp 766 89
all 767
imp 768 89
* 173 132
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 117 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 674 784
imp 659 785
all 786
all 787
imp 788 89
all 789
imp 790 89
imp 769 791
imp 424 792
imp 382 793
all 794
all 795
all 796
all 797
s 714
= 255 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 117
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 174 260
imp 813 89
all 814
imp 815 89
* 173 267
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 295 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 831 477
imp 816 832
all 833
all 834
imp 835 89
imp 812 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
all 844
all 845
all 846
all 847
* 173 295
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 293 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 863 674
imp 659 864
all 865
all 866
= 174 117
imp 868 89
all 869
imp 870 89
= 283 777
imp 872 89
all 873
imp 874 89
imp 875 89
imp 775 876
imp 877 89
imp 878 674
imp 871 879
imp 867 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
v n10
= 255 889
imp 890 89
all 891
imp 892 89
v n12
* 17 894
v n11
* 896 5
+ 895 897
s 898
+ 899 1
= 900 302
imp 901 89
all 902
imp 903 89
+ 307 898
= 267 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
* 5 894
+ 17 913
s 914
+ 915 1
= 916 321
imp 917 89
all 918
imp 919 89
+ 326 914
= 283 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 912 929
imp 930 89
imp 292 931
imp 276 932
imp 893 933
all 934
all 935
all 936
s 260
+ 938 1
s 267
* 940 117
s 941
= 939 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 260
= 132 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
+ 709 1
* 940 5
s 957
= 956 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 283
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 955 972
imp 973 89
imp 974 89
imp 937 975
imp 976 89
imp 977 89
imp 253 978
imp 979 89
imp 980 89
imp 237 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
s 889
= 255 996
imp 997 89
all 998
imp 999 89
imp 1000 933
all 1001
all 1002
all 1003
* 260 293
* 295 283
+ 1005 1006
s 1007
+ 1008 1
s 940
* 1010 117
s 1011
= 1009 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 1007
= 132 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
* 283 293
+ 260 1026
s 1027
+ 1028 1
* 1010 5
s 1030
= 1029 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1027
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1025 1045
imp 1046 89
imp 1047 89
imp 1004 1048
imp 1049 89
imp 1050 89
imp 253 1051
imp 1052 89
imp 1053 89
imp 237 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 995 1068
all 1069
all 1070
all 1071
all 1072
all 1073
imp 995 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
all 1080
all 1081
all 1082
= 222 240
imp 1084 89
all 1085
imp 1086 89
+ 245 51
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
= 174 0
imp 1096 89
all 1097
imp 1098 89
* 5 283
s 1100
+ 1101 1
s 173
* 1103 117
s 1104
= 1102 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 1100
= 132 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 477 1118
imp 1099 1119
all 1120
all 1121
imp 1095 89
imp 1122 1123
imp 1124 89
imp 1125 89
imp 1095 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
all 1134
* 5 267
s 1136
+ 1137 1
= 1138 1105
imp 1139 89
all 1140
imp 1141 89
+ 1110 1136
= 132 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 477 1150
imp 816 1151
all 1152
all 1153
imp 812 89
imp 1154 1155
imp 1156 89
imp 1157 89
imp 1095 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 174 938
imp 1167 89
all 1168
imp 1169 89
imp 1170 1151
all 1171
all 1172
* 117 283
s 1174
+ 1175 1
s 707
* 1177 5
s 1178
= 1176 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 1174
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1173 1193
imp 1194 89
imp 1195 89
imp 1095 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1166 1204
all 1205
all 1206
all 1207
imp 1166 89
all 1209
imp 1210 89
all 1211
all 1212
= 70 5
imp 1214 89
all 1215
imp 1216 89
imp 197 113
imp 1217 1218
all 1219
all 1220
* 5 260
s 1222
+ 1223 1
= 1224 1105
imp 1225 89
all 1226
imp 1227 89
+ 1110 1222
= 132 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 477 1236
imp 1099 1237
all 1238
all 1239
= 255 240
imp 1241 89
all 1242
imp 1243 89
+ 245 117
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 89
imp 1240 1253
imp 1254 89
imp 1255 89
imp 1095 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 1 51
imp 1264 1265
all 1266
all 1267
= 255 1179
imp 1269 89
all 1270
imp 1271 89
+ 1184 117
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 1173 1281
imp 1282 89
imp 1283 89
imp 1095 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
= 174 267
imp 1293 89
all 1294
imp 1295 89
* 5 295
s 1297
+ 1298 1
= 1299 1105
imp 1300 89
all 1301
imp 1302 89
+ 1110 1297
= 132 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
imp 477 1311
imp 1296 1312
all 1313
all 1314
* 709 5
s 1316
= 255 1317
imp 1318 89
all 1319
imp 1320 89
* 1 1317
+ 1322 117
= 17 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1321 1328
imp 1329 89
imp 1330 89
imp 1315 1331
imp 1332 89
imp 1333 89
imp 1095 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
* 1 117
= 5 1343
imp 1344 89
imp 1342 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1292 1350
all 1351
all 1352
all 1353
= 708 1317
imp 1355 89
all 1356
imp 1357 89
+ 1322 132
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1315 1367
imp 1368 89
imp 1369 89
imp 1095 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1342 109
imp 1378 1379
all 1380
all 1381
all 1382
all 1383
s 316
+ 1385 1
= 1386 1105
imp 1387 89
all 1388
imp 1389 89
+ 1110 316
= 132 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 477 1398
imp 816 1399
all 1400
all 1401
imp 1402 1155
imp 1403 89
imp 1404 89
imp 1095 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
+ 295 260
= 174 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 1399
all 1419
all 1420
* 283 117
s 1422
+ 1423 1
+ 260 132
s 1425
* 1426 5
s 1427
= 1424 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 1422
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1421 1442
imp 1443 89
imp 1444 89
imp 1095 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1413 1453
all 1454
all 1455
imp 1166 1456
all 1457
all 1458
all 1459
= 174 295
imp 1461 89
all 1462
imp 1463 89
imp 1464 1399
all 1465
all 1466
* 938 5
s 1468
= 708 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 132
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
imp 1482 89
imp 1467 1483
imp 1484 89
imp 1485 89
imp 1095 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1296 1399
all 1495
all 1496
imp 1497 1331
imp 1498 89
imp 1499 89
imp 1095 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 1217
imp 1494 1509
imp 137 1510
all 1511
all 1512
all 1513
all 1514
all 1515
imp 1166 382
all 1517
all 1518
imp 382 1519
all 1520
= 238 283
imp 1522 89
all 1523
imp 1524 89
imp 1508 113
imp 1494 1526
imp 137 1527
imp 1525 1528
all 1529
all 1530
all 1531
all 1532
all 1533
= 174 51
imp 1535 89
all 1536
imp 1537 89
imp 1538 1119
all 1539
all 1540
* 221 5
s 1542
= 255 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 117
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 89
imp 1541 1557
imp 1558 89
imp 1559 89
imp 1095 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
all 1568
* 17 896
* 889 5
+ 1570 1571
s 1572
+ 1573 1
= 1574 302
imp 1575 89
all 1576
imp 1577 89
+ 307 1572
= 267 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
* 5 896
+ 17 1587
s 1588
+ 1589 1
= 1590 321
imp 1591 89
all 1592
imp 1593 89
+ 326 1588
= 283 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 292 1605
imp 276 1606
imp 259 1607
all 1608
all 1609
all 1610
= 939 224
imp 1612 89
all 1613
imp 1614 89
+ 229 260
= 132 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
= 956 240
imp 1624 89
all 1625
imp 1626 89
+ 245 283
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 89
imp 1623 1636
imp 1637 89
imp 1638 89
imp 1611 1639
imp 1640 89
imp 1641 89
imp 253 1642
imp 1643 89
imp 1644 89
imp 237 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
= 5 51
imp 1660 197
imp 1661 89
imp 1659 1662
all 1663
all 1664
all 1665
all 1666
= 939 1012
imp 1668 89
all 1669
imp 1670 89
+ 1017 260
= 132 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
= 956 1031
imp 1680 89
all 1681
imp 1682 89
+ 1036 283
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 1679 1692
imp 1693 89
imp 1694 89
imp 1004 1695
imp 1696 89
imp 1697 89
imp 253 1698
imp 1699 89
imp 1700 89
imp 237 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
= 255 894
imp 1716 89
all 1717
imp 1718 89
v n14
* 17 1720
v n13
* 1722 5
+ 1721 1723
s 1724
+ 1725 1
= 1726 302
imp 1727 89
all 1728
imp 1729 89
+ 307 1724
= 267 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1730 1736
imp 1737 89
* 5 1720
+ 17 1739
s 1740
+ 1741 1
= 1742 321
imp 1743 89
all 1744
imp 1745 89
+ 326 1740
= 283 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 1754 89
imp 1738 1755
imp 1756 89
imp 292 1757
imp 276 1758
imp 1719 1759
all 1760
all 1761
all 1762
s 293
* 1764 117
s 1765
= 939 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 260
= 132 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
* 1764 5
s 1780
= 956 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 283
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1779 1795
imp 1796 89
imp 1797 89
imp 1763 1798
imp 1799 89
imp 1800 89
imp 253 1801
imp 1802 89
imp 1803 89
imp 237 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
* 283 1
+ 1222 1819
= 117 1820
* 1 260
+ 5 1822
= 17 1823
imp 1824 89
imp 1821 1825
imp 1826 89
imp 1827 89
imp 1818 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1715 1836
all 1837
all 1838
all 1839
all 1840
all 1841
= 255 896
imp 1843 89
all 1844
imp 1845 89
* 17 1722
* 894 5
+ 1847 1848
s 1849
+ 1850 1
= 1851 302
imp 1852 89
all 1853
imp 1854 89
+ 307 1849
= 267 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
* 5 1722
+ 17 1864
s 1865
+ 1866 1
= 1867 321
imp 1868 89
all 1869
imp 1870 89
+ 326 1865
= 283 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1878 89
imp 1879 89
imp 1863 1880
imp 1881 89
imp 292 1882
imp 276 1883
imp 1846 1884
all 1885
all 1886
all 1887
+ 940 1
s 295
* 1890 117
s 1891
= 1889 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 267
= 132 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
* 1890 5
s 1906
= 939 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 260
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 89
imp 1905 1921
imp 1922 89
imp 1923 89
imp 1888 1924
imp 1925 89
imp 1926 89
imp 253 1927
imp 1928 89
imp 1929 89
imp 237 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
* 5 889
s 1945
+ 1946 1
= 1947 1105
imp 1948 89
all 1949
imp 1950 89
+ 1110 1945
= 132 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 477 1959
imp 1464 1960
all 1961
all 1962
= 255 1469
imp 1964 89
all 1965
imp 1966 89
+ 1474 117
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1963 1976
imp 1977 89
imp 1978 89
imp 1095 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 417
imp 1944 1988
all 1989
all 1990
all 1991
all 1992
all 1993
all 1994
= 708 117
imp 1996 89
all 1997
imp 1998 89
s 151
+ 2000 1
= 2001 153
imp 2002 89
all 2003
imp 2004 89
imp 113 2005
imp 378 2006
imp 1999 2007
all 2008
all 2009
all 2010
all 2011
imp 1497 1367
imp 2013 89
imp 2014 89
imp 1095 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1342 113
imp 2023 2024
all 2025
all 2026
all 2027
imp 113 2028
all 2029
all 2030
= 956 132
imp 2032 89
all 2033
imp 2034 89
imp 1342 191
imp 2023 2036
imp 641 2037
imp 2035 2038
imp 1525 2039
all 2040
all 2041
all 2042
all 2043
all 2044
= 8 0
imp 2046 89
all 2047
imp 2048 89
imp 2049 196
all 2050
= 391 18
imp 2052 89
all 2053
imp 2054 89
= 391 5
imp 2056 89
all 2057
imp 2058 89
imp 2055 2059
imp 395 2060
all 2061
all 2062
all 2063
imp 2055 395
imp 2059 2065
all 2066
all 2067
all 2068
+ 17 153
+ 0 391
= 2070 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 1217
all 2079
all 2080
imp 1217 2078
all 2082
all 2083
imp 2082 89
imp 2079 2085
imp 2086 89
all 2087
all 2088
* 283 5
+ 132 2090
+ 117 1819
= 2091 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
+ 117 2090
+ 17 1819
= 2100 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
= 2091 2101
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2108 2115
imp 2099 2116
all 2117
all 2118
all 2119
all 2120
+ 17 391
= 2070 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
all 2129
all 2130
+ 138 2090
+ 117 17
+ 2133 1819
= 2132 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2099 2141
all 2142
all 2143
all 2144
all 2145
+ 17 132
+ 2147 2090
+ 17 117
+ 2149 1819
= 2148 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2099 2157
all 2158
all 2159
all 2160
all 2161
* 260 5
+ 283 2163
* 260 1
+ 132 2165
= 2164 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
+ 117 2163
+ 17 2165
= 2174 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
+ 283 117
+ 2183 2163
+ 138 2165
= 2184 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2182 2192
imp 2173 2193
all 2194
all 2195
all 2196
all 2197
all 2198
+ 151 2090
+ 500 1819
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2099 2208
all 2209
all 2210
all 2211
all 2212
* 17 132
+ 2214 2090
* 17 117
+ 2216 1819
= 2215 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2099 2224
all 2225
all 2226
all 2227
all 2228
+ 1422 2163
+ 151 2165
= 2230 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2182 2238
imp 2173 2239
all 2240
all 2241
all 2242
all 2243
all 2244
* 132 117
+ 2246 17
* 132 5
+ 2247 2248
* 132 1
+ 17 2250
= 2249 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
all 2258
all 2259
all 2260
imp 2141 2099
all 2262
all 2263
all 2264
all 2265
+ 1 51
= 17 2267
* 17 17
+ 5 51
= 2269 2270
imp 893 1884
all 2272
all 2273
all 2274
imp 2275 975
imp 2276 89
imp 2277 89
imp 253 2278
imp 2279 89
imp 2280 89
imp 237 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
+ 51 1819
= 2100 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
+ 17 2090
+ 132 1819
= 2304 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2303 2313
imp 2314 89
imp 2295 2315
all 2316
all 2317
all 2318
imp 2271 2319
imp 2268 2320
all 2321
all 2322
all 2323
+ 17 69
+ 0 70
= 2325 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
all 2333
* 117 117
+ 17 51
= 2335 2336
* 1 1
* 17 2338
+ 2339 51
= 491 2340
* 5 117
+ 2342 70
* 2343 2343
+ 5 1343
* 2345 2345
* 17 2346
+ 2347 51
= 2344 2348
imp 2341 2349
imp 2337 2350
all 2351
all 2352
all 2353
all 2354
= 491 2267
* 117 2338
+ 2357 51
= 491 2358
imp 995 2359
all 2360
all 2361
all 2362
imp 2356 2363
all 2364
all 2365
s 138
+ 2367 1
= 2368 140
imp 2369 89
all 2370
imp 2371 89
imp 113 2372
imp 1999 2373
all 2374
all 2375
all 2376
all 2377
= 7 132
imp 2379 89
all 2380
imp 2381 89
+ 2335 51
+ 5 2383
s 2384
+ 2385 1
* 221 132
* 2387 117
= 2386 2388
imp 2389 89
all 2390
imp 2391 89
imp 1166 2392
imp 2382 2393
imp 378 2394
imp 641 2395
all 2396
all 2397
all 2398
all 2399
= 238 267
imp 2401 89
all 2402
imp 2403 89
= 238 260
imp 2405 89
all 2406
imp 2407 89
+ 267 1
= 2409 283
imp 2410 89
all 2411
imp 2412 89
+ 260 1
= 2414 283
imp 2415 89
all 2416
imp 2417 89
* 707 707
+ 117 51
= 2419 2420
s 894
* 17 2422
+ 2423 897
s 2424
+ 2425 1
= 2426 302
imp 2427 89
all 2428
imp 2429 89
+ 307 2424
= 267 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
* 5 2422
+ 17 2439
s 2440
+ 2441 1
= 2442 321
imp 2443 89
all 2444
imp 2445 89
+ 326 2440
= 283 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 2438 2455
imp 2456 89
imp 292 2457
imp 276 2458
imp 1719 2459
all 2460
all 2461
all 2462
= 1889 1766
imp 2464 89
all 2465
imp 2466 89
+ 1771 267
= 132 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
= 939 1781
imp 2476 89
all 2477
imp 2478 89
+ 1786 260
= 17 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2479 2485
imp 2486 89
imp 2487 89
imp 2475 2488
imp 2489 89
imp 2490 89
imp 2463 2491
imp 2492 89
imp 2493 89
imp 253 2494
imp 2495 89
imp 2496 89
imp 237 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 174 889
imp 2512 89
all 2513
imp 2514 89
s 1587
+ 2516 1
= 2517 1105
imp 2518 89
all 2519
imp 2520 89
+ 1110 1587
= 132 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 477 2529
imp 2515 2530
all 2531
all 2532
= 255 1907
imp 2534 89
all 2535
imp 2536 89
+ 1912 117
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
imp 2545 89
imp 2533 2546
imp 2547 89
imp 2548 89
imp 1095 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 222 117
imp 2558 89
all 2559
imp 2560 89
= 2409 117
imp 2562 89
all 2563
imp 2564 89
= 1819 17
imp 2566 89
all 2567
imp 2568 89
* 117 491
+ 2570 51
= 2269 2571
* 267 267
+ 2573 51
+ 5 2574
s 2575
+ 2576 1
* 221 117
* 2578 267
= 2577 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2572 2584
imp 2585 89
imp 2586 89
imp 2569 2587
imp 2588 89
imp 2589 89
imp 2565 2590
imp 2591 89
imp 2592 89
imp 2561 2593
imp 2594 89
imp 2557 2595
imp 2511 2596
imp 2421 2597
imp 2418 2598
imp 2413 2599
imp 2408 2600
imp 2404 2601
all 2602
all 2603
all 2604
all 2605
all 2606
all 2607
all 2608
imp 1846 1759
all 2610
all 2611
all 2612
imp 2613 1924
imp 2614 89
imp 2615 89
imp 253 2616
imp 2617 89
imp 2618 89
imp 237 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 1467 1976
imp 2634 89
imp 2635 89
imp 1095 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
* 267 17
+ 2645 5
* 221 267
* 2647 283
* 2648 1
+ 2646 2649
* 283 17
+ 2651 117
* 283 283
+ 2653 51
* 2654 1
+ 2652 2655
= 2650 2656
imp 2657 89
all 2658
imp 2659 89
imp 2644 2660
imp 2633 2661
all 2662
all 2663
all 2664
all 2665
imp 2271 2666
all 2667
all 2668
all 2669
* 295 295
+ 267 51
= 2671 2672
= 255 1722
imp 2674 89
all 2675
imp 2676 89
v n16
* 17 2678
v n15
* 2680 5
+ 2679 2681
s 2682
+ 2683 1
= 2684 302
imp 2685 89
all 2686
imp 2687 89
+ 307 2682
= 267 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
* 5 2678
+ 17 2697
s 2698
+ 2699 1
= 2700 321
imp 2701 89
all 2702
imp 2703 89
+ 326 2698
= 283 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 2696 2713
imp 2714 89
imp 292 2715
imp 276 2716
imp 2677 2717
all 2718
all 2719
all 2720
+ 1764 1
* 996 117
s 2723
= 2722 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 293
= 132 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
+ 1890 1
* 996 5
s 2739
= 2738 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 295
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2737 2754
imp 2755 89
imp 2756 89
imp 2721 2757
imp 2758 89
imp 2759 89
imp 253 2760
imp 2761 89
imp 2762 89
imp 237 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 956 1907
imp 2778 89
all 2779
imp 2780 89
+ 1912 283
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 2533 2790
imp 2791 89
imp 2792 89
imp 1095 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
= 295 2414
* 221 295
* 2803 260
* 260 260
+ 2805 51
+ 5 2806
= 2804 2807
+ 260 153
+ 2651 132
+ 2810 391
= 2809 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2808 2818
imp 2802 2819
imp 2801 2820
imp 2777 2821
imp 2673 2822
all 2823
all 2824
all 2825
all 2826
all 2827
all 2828
all 2829
all 2830
all 2831
+ 2269 1
= 2833 491
imp 2834 89
all 2835
imp 2836 89
imp 2837 113
all 2838
all 2839
s 140
+ 2841 1
= 2842 18
imp 2843 89
all 2844
imp 2845 89
= 255 17
imp 2847 89
all 2848
imp 2849 89
imp 2846 2850
all 2851
all 2852
all 2853
s 2269
+ 2855 1
= 2856 491
imp 2857 89
all 2858
imp 2859 89
imp 2860 191
all 2861
all 2862
= 222 132
imp 2864 89
all 2865
imp 2866 89
* 132 2338
+ 2868 51
= 491 2869
+ 1100 2250
= 2871 117
* 1 283
+ 5 2873
= 2874 17
imp 2875 89
imp 2872 2876
imp 2877 89
imp 2878 89
imp 2870 2879
imp 2880 89
imp 2881 89
imp 574 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 382 2890
imp 2341 2891
imp 2337 2892
imp 2867 2893
all 2894
all 2895
all 2896
all 2897
= 222 17
imp 2899 89
all 2900
imp 2901 89
* 17 491
+ 2903 51
= 2338 2904
= 255 295
imp 2906 89
all 2907
imp 2908 89
imp 2909 933
all 2910
all 2911
all 2912
* 709 117
s 2914
= 939 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 260
= 132 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
= 1889 1317
imp 2929 89
all 2930
imp 2931 89
+ 1322 267
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 2928 2941
imp 2942 89
imp 2943 89
imp 2913 2944
imp 2945 89
imp 2946 89
imp 253 2947
imp 2948 89
imp 2949 89
imp 237 2950
imp 2951 89
imp 2952 89
all 2953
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
imp 2905 2967
all 2968
all 2969
imp 2356 2970
imp 2902 2971
all 2972
all 2973
imp 2157 2099
all 2975
all 2976
all 2977
all 2978
+ 117 2248
= 2980 2251
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 17 2248
+ 117 2250
= 2988 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2987 2996
all 2997
all 2998
all 2999
+ 2133 2250
= 2980 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 2059
imp 2059 3008
imp 3010 89
imp 3009 3011
imp 3012 89
all 3013
all 3014
all 3015
+ 2149 1
= 3017 5
imp 3018 89
all 3019
imp 3020 89
imp 191 3021
imp 2987 3022
all 3023
all 3024
all 3025
+ 5 117
= 174 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 113
imp 2987 3032
all 3033
all 3034
all 3035
imp 574 109
imp 871 3037
imp 2987 3038
all 3039
all 3040
all 3041
= 238 1722
imp 3043 89
all 3044
imp 3045 89
= 238 894
imp 3047 89
all 3048
imp 3049 89
+ 1722 1
= 3051 896
imp 3052 89
all 3053
imp 3054 89
+ 894 1
= 3056 896
imp 3057 89
all 3058
imp 3059 89
* 996 996
+ 293 51
= 3061 3062
* 889 295
* 3064 3064
* 293 3065
+ 3066 51
= 2573 3067
= 222 295
imp 3069 89
all 3070
imp 3071 89
+ 260 51
= 2573 3073
= 3051 295
imp 3075 89
all 3076
imp 3077 89
+ 894 132
= 3079 267
imp 3078 3080
+ 295 1
= 3082 1722
imp 3083 89
all 3084
imp 3085 89
= 132 0
imp 3086 3087
imp 3088 89
imp 3081 3089
imp 3090 89
* 2647 894
* 894 894
+ 3093 51
+ 283 3094
= 3092 3095
v n19
= 255 3097
imp 3098 89
all 3099
imp 3100 89
* 17 2680
* 1720 5
+ 3102 3103
s 3104
+ 3105 1
= 3106 302
imp 3107 89
all 3108
imp 3109 89
+ 307 3104
= 267 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
* 5 2680
+ 17 3119
s 3120
+ 3121 1
= 3122 321
imp 3123 89
all 3124
imp 3125 89
+ 326 3120
= 283 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 89
imp 3118 3135
imp 3136 89
imp 292 3137
imp 276 3138
imp 3101 3139
all 3140
all 3141
all 3142
s 2678
* 3144 117
s 3145
= 2738 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 295
= 132 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
* 3144 5
s 3160
= 1889 3161
imp 3162 89
all 3163
imp 3164 89
* 1 3161
+ 3166 267
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3165 3172
imp 3173 89
imp 3174 89
imp 3159 3175
imp 3176 89
imp 3177 89
imp 3143 3178
imp 3179 89
imp 3180 89
imp 253 3181
imp 3182 89
imp 3183 89
imp 237 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 267 5
+ 283 3199
* 132 260
+ 3201 117
* 267 1
+ 3202 3203
= 3200 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
= 174 2678
imp 3212 89
all 3213
imp 3214 89
v n17
* 5 3216
s 3217
+ 3218 1
= 3219 1105
imp 3220 89
all 3221
imp 3222 89
+ 1110 3217
= 132 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 477 3231
imp 3215 3232
all 3233
all 3234
s 1720
* 3236 5
s 3237
= 255 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 117
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 89
imp 3235 3252
imp 3253 89
imp 3254 89
imp 1095 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 1 5
imp 3263 3264
imp 3211 3265
imp 3198 3266
imp 816 3267
imp 3096 3268
imp 3091 3269
imp 3074 3270
imp 3072 3271
imp 3068 3272
imp 3063 3273
imp 3060 3274
imp 3055 3275
imp 3050 3276
imp 3046 3277
all 3278
all 3279
all 3280
all 3281
all 3282
all 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
imp 3291 89
imp 2832 3292
imp 3293 89
imp 3294 89
imp 2609 3295
imp 3296 89
imp 3297 89
imp 1213 3298
imp 3299 89
hyp
mp 1083 3301 3301
mp 1213 3301 3301
mp 2609 3301 3301
mp 2832 3301 3301
mp 3291 3305 3301
intro 3306
mp 3294 3304 3307
intro 3308
mp 3297 3303 3309
intro 3310
mp 3300 3302 3311
intro 3312
intro 3313
s 3097
* 17 3315
v n18
* 3317 5
+ 3316 3318
s 3319
+ 3320 1
= 3321 302
imp 3322 89
all 3323
imp 3324 89
+ 307 3319
= 267 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
* 5 3315
+ 17 3334
s 3335
+ 3336 1
= 3337 321
imp 3338 89
all 3339
imp 3340 89
+ 326 3335
= 283 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3333 3350
imp 3351 89
imp 292 3352
imp 276 3353
imp 2909 3354
all 3355
all 3356
all 3357
s 1722
+ 3359 1
= 3360 2915
imp 3361 89
all 3362
imp 3363 89
+ 2920 1722
= 132 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
* 2678 1720
s 3373
+ 3374 1
= 3375 1317
imp 3376 89
all 3377
imp 3378 89
+ 1322 3373
= 17 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3379 3385
imp 3386 89
imp 3387 89
imp 3372 3388
imp 3389 89
imp 3390 89
imp 3358 3391
imp 3392 89
imp 3393 89
imp 253 3394
imp 3395 89
imp 3396 89
imp 237 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
* 896 293
* 3414 3414
* 889 3415
+ 3416 51
= 2338 3417
v n20
s 3419
* 17 3420
* 3097 5
+ 3421 3422
s 3423
+ 3424 1
= 3425 302
imp 3426 89
all 3427
imp 3428 89
+ 307 3423
= 267 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
* 5 3420
+ 17 3438
s 3439
+ 3440 1
= 3441 321
imp 3442 89
all 3443
imp 3444 89
+ 326 3439
= 283 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 3437 3454
imp 3455 89
imp 292 3456
imp 276 3457
imp 2909 3458
all 3459
all 3460
all 3461
* 3216 2680
s 3463
+ 3464 1
= 3465 1317
imp 3466 89
all 3467
imp 3468 89
+ 1322 3463
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 2928 3478
imp 3479 89
imp 3480 89
imp 3462 3481
imp 3482 89
imp 3483 89
imp 253 3484
imp 3485 89
imp 3486 89
imp 237 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3418 3504
* 896 491
+ 3506 51
= 2338 3507
v n21
s 3509
* 17 3510
* 3419 5
+ 3511 3512
s 3513
+ 3514 1
= 3515 302
imp 3516 89
all 3517
imp 3518 89
+ 307 3513
= 267 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3519 3525
imp 3526 89
* 5 3510
+ 17 3528
s 3529
+ 3530 1
= 3531 321
imp 3532 89
all 3533
imp 3534 89
+ 326 3529
= 283 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
imp 3543 89
imp 3527 3544
imp 3545 89
imp 292 3546
imp 276 3547
imp 2909 3548
all 3549
all 3550
all 3551
imp 3552 2944
imp 3553 89
imp 3554 89
imp 253 3555
imp 3556 89
imp 3557 89
imp 237 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3508 3575
all 3576
s 896
= 222 3578
imp 3579 89
all 3580
imp 3581 89
= 222 2422
imp 3583 89
all 3584
imp 3585 89
* 3578 3578
= 3587 2267
v n22
s 3589
* 17 3590
+ 3591 897
s 3592
+ 3593 1
= 3594 302
imp 3595 89
all 3596
imp 3597 89
+ 307 3592
= 267 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3598 3604
imp 3605 89
* 5 3590
+ 17 3607
s 3608
+ 3609 1
= 3610 321
imp 3611 89
all 3612
imp 3613 89
+ 326 3608
= 283 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 89
imp 3606 3623
imp 3624 89
imp 292 3625
imp 276 3626
imp 2909 3627
all 3628
all 3629
all 3630
imp 3631 2944
imp 3632 89
imp 3633 89
imp 253 3634
imp 3635 89
imp 3636 89
imp 237 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 2905 3654
all 3655
all 3656
imp 3588 3657
imp 3586 3658
spec 2973 996 3301
spec 3659 293 3660
= 238 896
imp 3662 89
all 3663
imp 3664 89
= 222 6
imp 3666 89
all 3667
imp 3668 89
imp 382 3669
spec 180 51 3301
spec 3670 889 3671
= 238 1720
imp 3673 89
all 3674
imp 3675 89
+ 1720 1
= 3677 5
imp 3678 89
all 3679
imp 3680 89
imp 3681 382
imp 3676 3682
imp 113 382
imp 378 3684
all 3685
spec 130 51 3301
spec 3686 894 3687
spec 3683 889 3688
mp 3046 3689 3301
mp 3055 3690 3301
mp 3665 3672 3691
mp 3582 3661 3692
mp 3063 3693 3301
spec 3577 3064 3694
spec 3505 267 3695
mp 3068 3696 3301
= 5 17
* 5 3097
s 3699
+ 3700 1
= 3701 1105
imp 3702 89
all 3703
imp 3704 89
+ 1110 3699
= 132 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 477 3713
imp 816 3714
all 3715
all 3716
imp 3717 1155
imp 3718 89
imp 3719 89
imp 1095 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
* 5 3419
s 3731
+ 3732 1
= 3733 1105
imp 3734 89
all 3735
imp 3736 89
+ 1110 3731
= 132 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3737 3743
imp 3744 89
imp 477 3745
imp 816 3746
all 3747
all 3748
imp 3749 1155
imp 3750 89
imp 3751 89
imp 1095 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
spec 1212 1722 3301
spec 3763 1 3764
= 17 117
s 3317
* 5 3767
s 3768
+ 3769 1
= 3770 1105
imp 3771 89
all 3772
imp 3773 89
+ 1110 3768
= 132 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 477 3782
imp 1296 3783
all 3784
all 3785
imp 3786 1331
imp 3787 89
imp 3788 89
imp 1095 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
s 3334
+ 3800 1
= 3801 1105
imp 3802 89
all 3803
imp 3804 89
+ 1110 3334
= 132 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 477 3813
imp 816 3814
all 3815
all 3816
imp 3817 1155
imp 3818 89
imp 3819 89
imp 1095 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
spec 1212 2422 3301
spec 3831 5 3832
= 117 132
= 956 293
imp 3835 89
all 3836
imp 3837 89
= 708 293
imp 3839 89
all 3840
imp 3841 89
+ 283 1571
* 889 1
+ 260 3844
= 3843 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
+ 260 897
* 896 1
+ 17 3854
= 3853 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 956 889
imp 3863 89
all 3864
imp 3865 89
= 7 889
imp 3867 89
all 3868
imp 3869 89
= 132 1
imp 3870 3871
imp 3866 3872
imp 3862 3873
+ 117 1848
* 894 1
+ 17 3876
= 3875 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
= 174 896
imp 3885 89
all 3886
imp 3887 89
= 7 896
imp 3889 89
all 3890
imp 3891 89
imp 3892 109
imp 3888 3893
imp 3884 3894
all 3895
spec 3041 295 3301
spec 3896 117 3897
spec 3874 132 3898
* 267 293
+ 3900 283
+ 3901 1571
+ 3900 260
+ 3903 3844
= 3902 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
+ 17 260
+ 3912 897
+ 17 267
+ 3914 3854
= 3913 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
+ 267 3854
= 3853 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3922 3930
* 283 267
+ 3914 1848
+ 2149 3876
= 3933 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
+ 267 1848
+ 117 3876
= 3942 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3941 3950
all 3951
+ 2147 1723
* 1722 1
+ 2149 3954
= 3953 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
+ 132 1723
+ 117 3954
= 3963 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3962 3971
all 3972
all 3973
spec 2978 295 3301
spec 3974 117 3975
spec 3952 132 3976
spec 3931 3932 3977
+ 295 1571
= 3979 3904
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
+ 295 3844
= 3902 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
* 295 889
+ 3995 260
+ 3996 897
+ 293 3854
= 3997 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 293 897
= 4006 3855
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
= 3997 3855
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4013 4020
imp 4005 4021
+ 3932 132
* 293 896
+ 4024 267
+ 4025 1848
= 4026 3943
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 4026 3877
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 3884 4040
imp 4033 4041
all 4042
+ 117 1723
+ 17 3954
= 4044 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
= 3963 4045
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4052 4059
imp 3971 4060
all 4061
all 4062
+ 3932 117
spec 2120 295 3301
spec 4063 4064 4065
spec 4043 260 4066
spec 4022 4023 4067
+ 3901 3844
= 3979 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
+ 17 897
= 4077 3998
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4013 4084
+ 17 1848
= 4086 3943
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 3884 4093
all 4094
spec 2999 295 3301
spec 4095 260 4096
spec 4085 4064 4097
* 221 889
* 4099 2680
* 2680 2680
+ 4101 51
+ 295 4102
= 4100 4103
+ 2680 267
= 889 4105
= 174 3097
imp 4107 89
all 4108
imp 4109 89
imp 4110 3746
all 4111
all 4112
s 3216
* 4114 5
s 4115
= 939 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 260
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4113 4130
imp 4131 89
imp 4132 89
imp 1095 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
= 255 3589
imp 4142 89
all 4143
imp 4144 89
* 17 3317
* 3216 5
+ 4146 4147
s 4148
+ 4149 1
= 4150 302
imp 4151 89
all 4152
imp 4153 89
+ 307 4148
= 267 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
* 5 3317
+ 17 4163
s 4164
+ 4165 1
= 4166 321
imp 4167 89
all 4168
imp 4169 89
+ 326 4164
= 283 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
imp 4178 89
imp 4162 4179
imp 4180 89
imp 292 4181
imp 276 4182
imp 4145 4183
all 4184
all 4185
all 4186
+ 3578 1
* 3315 117
s 4189
= 4188 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 896
= 132 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
+ 996 1
* 3315 5
s 4205
= 4204 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 889
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 89
imp 4203 4220
imp 4221 89
imp 4222 89
imp 4187 4223
imp 4224 89
imp 4225 89
imp 253 4226
imp 4227 89
imp 4228 89
imp 237 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
* 889 889
= 4244 3062
* 896 896
+ 889 51
= 4246 4247
v n23
= 255 4249
imp 4250 89
all 4251
imp 4252 89
* 17 3097
+ 4254 3318
s 4255
+ 4256 1
= 4257 302
imp 4258 89
all 4259
imp 4260 89
+ 307 4255
= 267 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
+ 17 3699
s 4270
+ 4271 1
= 4272 321
imp 4273 89
all 4274
imp 4275 89
+ 326 4270
= 283 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 4284 89
imp 4269 4285
imp 4286 89
imp 292 4287
imp 276 4288
imp 4253 4289
all 4290
all 4291
all 4292
+ 2422 1
* 3420 117
s 4295
= 4294 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 894
= 132 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
* 3420 5
s 4310
= 4188 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 896
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4309 4325
imp 4326 89
imp 4327 89
imp 4293 4328
imp 4329 89
imp 4330 89
imp 253 4331
imp 4332 89
imp 4333 89
imp 237 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
= 174 3419
imp 4349 89
all 4350
imp 4351 89
* 5 3509
s 4353
+ 4354 1
= 4355 1105
imp 4356 89
all 4357
imp 4358 89
+ 1110 4353
= 132 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 477 4367
imp 4352 4368
all 4369
all 4370
* 3767 5
s 4372
= 1889 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 267
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 4386 89
imp 4371 4387
imp 4388 89
imp 4389 89
imp 1095 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
+ 2678 1
= 896 4399
* 221 896
* 4401 2678
* 2678 2678
+ 4403 51
+ 293 4404
= 4402 4405
* 295 17
+ 4407 260
+ 4408 3854
= 4006 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4406 4416
imp 4400 4417
imp 4398 4418
imp 4348 4419
imp 4248 4420
+ 896 51
= 3093 4422
v n24
= 255 4424
imp 4425 89
all 4426
imp 4427 89
* 17 3419
+ 4429 3422
s 4430
+ 4431 1
= 4432 302
imp 4433 89
all 4434
imp 4435 89
+ 307 4430
= 267 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
+ 17 3731
s 4445
+ 4446 1
= 4447 321
imp 4448 89
all 4449
imp 4450 89
+ 326 4445
= 283 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4444 4460
imp 4461 89
imp 292 4462
imp 276 4463
imp 4428 4464
all 4465
all 4466
all 4467
* 3510 117
s 4469
= 3360 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 1722
= 132 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
* 3510 5
s 4484
= 4294 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 894
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4483 4499
imp 4500 89
imp 4501 89
imp 4468 4502
imp 4503 89
imp 4504 89
imp 253 4505
imp 4506 89
imp 4507 89
imp 237 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
= 174 3509
imp 4523 89
all 4524
imp 4525 89
* 5 3589
s 4527
+ 4528 1
= 4529 1105
imp 4530 89
all 4531
imp 4532 89
+ 1110 4527
= 132 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 477 4541
imp 4526 4542
all 4543
all 4544
= 2738 4206
imp 4546 89
all 4547
imp 4548 89
+ 4211 295
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 4545 4558
imp 4559 89
imp 4560 89
imp 1095 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
+ 3216 1
= 894 4570
* 221 894
* 4572 3216
* 3216 3216
+ 4574 51
+ 5 4575
= 4573 4576
+ 889 153
* 293 17
+ 4579 267
+ 4580 391
= 4578 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4577 4588
imp 4571 4589
imp 4569 4590
imp 4522 4591
imp 4423 4592
all 4593
* 1722 1722
+ 894 51
= 4595 4596
v n25
= 255 4598
imp 4599 89
all 4600
imp 4601 89
* 17 3509
+ 4603 3512
s 4604
+ 4605 1
= 4606 302
imp 4607 89
all 4608
imp 4609 89
+ 307 4604
= 267 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
+ 17 4353
s 4619
+ 4620 1
= 4621 321
imp 4622 89
all 4623
imp 4624 89
+ 326 4619
= 283 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4625 4631
imp 4632 89
imp 4633 89
imp 4618 4634
imp 4635 89
imp 292 4636
imp 276 4637
imp 4602 4638
all 4639
all 4640
all 4641
+ 3236 1
* 3590 117
s 4644
= 4643 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 1720
= 132 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
* 3590 5
s 4659
= 3360 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 1722
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
imp 4673 89
imp 4658 4674
imp 4675 89
imp 4676 89
imp 4642 4677
imp 4678 89
imp 4679 89
imp 253 4680
imp 4681 89
imp 4682 89
imp 237 4683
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
= 174 3589
imp 4698 89
all 4699
imp 4700 89
* 5 4249
s 4702
+ 4703 1
= 4704 1105
imp 4705 89
all 4706
imp 4707 89
+ 1110 4702
= 132 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 477 4716
imp 4701 4717
all 4718
all 4719
= 956 4311
imp 4721 89
all 4722
imp 4723 89
+ 4316 283
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4732 89
imp 4720 4733
imp 4734 89
imp 4735 89
imp 1095 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
+ 3317 1
= 1722 4745
* 221 1722
* 4747 3317
* 3317 3317
+ 4749 51
+ 5 4750
= 4748 4751
+ 896 153
* 889 17
+ 4754 132
+ 4755 391
= 4753 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4752 4763
imp 4746 4764
imp 4744 4765
imp 4697 4766
imp 4597 4767
all 4768
all 4769
* 1720 1720
+ 1722 51
= 4771 4772
v n26
= 255 4774
imp 4775 89
all 4776
imp 4777 89
* 17 3589
* 3509 5
+ 4779 4780
s 4781
+ 4782 1
= 4783 302
imp 4784 89
all 4785
imp 4786 89
+ 307 4781
= 267 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
+ 17 4527
s 4796
+ 4797 1
= 4798 321
imp 4799 89
all 4800
imp 4801 89
+ 326 4796
= 283 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 89
imp 4795 4811
imp 4812 89
imp 292 4813
imp 276 4814
imp 4778 4815
all 4816
all 4817
all 4818
s 2680
+ 4820 1
s 4249
* 4822 117
s 4823
= 4821 4824
imp 4825 89
all 4826
imp 4827 89
* 1 4824
+ 4829 2680
= 132 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4828 4835
imp 4836 89
* 4822 5
s 4838
= 2738 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 295
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 89
imp 4837 4853
imp 4854 89
imp 4855 89
imp 4819 4856
imp 4857 89
imp 4858 89
imp 253 4859
imp 4860 89
imp 4861 89
imp 237 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
= 174 4249
imp 4877 89
all 4878
imp 4879 89
* 5 4424
s 4881
+ 4882 1
= 4883 1105
imp 4884 89
all 4885
imp 4886 89
+ 1110 4881
= 132 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 477 4895
imp 4880 4896
all 4897
all 4898
= 956 4485
imp 4900 89
all 4901
imp 4902 89
+ 4490 283
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
imp 4911 89
imp 4899 4912
imp 4913 89
imp 4914 89
imp 1095 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
+ 3097 1
= 1720 4924
* 221 1720
* 4926 3097
* 3097 3097
+ 4928 51
+ 5 4929
= 4927 4930
+ 894 153
= 4932 2811
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4931 4939
imp 4925 4940
imp 4923 4941
imp 4876 4942
imp 4773 4943
all 4944
all 4945
all 4946
+ 1720 51
= 4101 4948
v n27
= 255 4950
imp 4951 89
all 4952
imp 4953 89
* 17 4249
* 3589 5
+ 4955 4956
s 4957
+ 4958 1
= 4959 302
imp 4960 89
all 4961
imp 4962 89
+ 307 4957
= 267 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
+ 17 4702
s 4972
+ 4973 1
= 4974 321
imp 4975 89
all 4976
imp 4977 89
+ 326 4972
= 283 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
imp 4971 4987
imp 4988 89
imp 292 4989
imp 276 4990
imp 4954 4991
all 4992
all 4993
all 4994
s 4424
* 4996 117
s 4997
= 2722 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 293
= 132 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
* 4996 5
s 5012
= 2738 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 295
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5026 89
imp 5011 5027
imp 5028 89
imp 5029 89
imp 4995 5030
imp 5031 89
imp 5032 89
imp 253 5033
imp 5034 89
imp 5035 89
imp 237 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 174 4424
imp 5051 89
all 5052
imp 5053 89
* 5 4598
s 5055
+ 5056 1
= 5057 1105
imp 5058 89
all 5059
imp 5060 89
+ 1110 5055
= 132 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 477 5069
imp 5054 5070
all 5071
all 5072
= 956 4660
imp 5074 89
all 5075
imp 5076 89
+ 4665 283
= 17 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 5085 89
imp 5073 5086
imp 5087 89
imp 5088 89
imp 1095 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
+ 3419 1
= 2680 5098
* 221 2680
* 5100 3419
* 3419 3419
+ 5102 51
+ 5 5103
= 5101 5104
imp 5105 2818
imp 5099 5106
imp 5097 5107
imp 5050 5108
imp 4949 5109
all 5110
all 5111
all 5112
all 5113
+ 2680 51
= 4403 5115
* 17 4424
* 4249 5
+ 5117 5118
s 5119
+ 5120 1
= 5121 302
imp 5122 89
all 5123
imp 5124 89
+ 307 5119
= 267 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
+ 17 4881
s 5134
+ 5135 1
= 5136 321
imp 5137 89
all 5138
imp 5139 89
+ 326 5134
= 283 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5140 5146
imp 5147 89
imp 5148 89
imp 5133 5149
imp 5150 89
imp 292 5151
imp 276 5152
imp 2677 5153
all 5154
all 5155
all 5156
imp 5157 2757
imp 5158 89
imp 5159 89
imp 253 5160
imp 5161 89
imp 5162 89
imp 237 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
* 5 4774
s 5178
+ 5179 1
= 5180 1105
imp 5181 89
all 5182
imp 5183 89
+ 1110 5178
= 132 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 477 5192
imp 2515 5193
all 5194
all 5195
imp 5196 2790
imp 5197 89
imp 5198 89
imp 1095 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
+ 3509 1
= 2678 5208
* 221 2678
* 5210 3509
* 3509 3509
+ 5212 51
+ 5 5213
= 5211 5214
imp 5215 2818
imp 5209 5216
imp 5207 5217
imp 5177 5218
imp 5116 5219
all 5220
all 5221
all 5222
all 5223
all 5224
+ 2678 51
= 4574 5226
* 17 4598
* 4424 5
+ 5228 5229
s 5230
+ 5231 1
= 5232 302
imp 5233 89
all 5234
imp 5235 89
+ 307 5230
= 267 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
+ 17 5055
s 5245
+ 5246 1
= 5247 321
imp 5248 89
all 5249
imp 5250 89
+ 326 5245
= 283 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 89
imp 5244 5260
imp 5261 89
imp 292 5262
imp 276 5263
imp 2677 5264
all 5265
all 5266
all 5267
imp 5268 2757
imp 5269 89
imp 5270 89
imp 253 5271
imp 5272 89
imp 5273 89
imp 237 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 3216 2414
* 221 3216
* 5290 260
= 5291 2807
imp 5292 2818
imp 5289 5293
imp 2801 5294
imp 5288 5295
imp 5227 5296
all 5297
all 5298
all 5299
all 5300
all 5301
all 5302
= 4749 2672
* 17 4774
+ 5305 2681
s 5306
+ 5307 1
= 5308 302
imp 5309 89
all 5310
imp 5311 89
+ 307 5306
= 267 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
+ 17 5178
s 5321
+ 5322 1
= 5323 321
imp 5324 89
all 5325
imp 5326 89
+ 326 5321
= 283 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 5320 5336
imp 5337 89
imp 292 5338
imp 276 5339
imp 2677 5340
all 5341
all 5342
all 5343
imp 5344 2757
imp 5345 89
imp 5346 89
imp 253 5347
imp 5348 89
imp 5349 89
imp 237 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
= 3317 2414
* 221 3317
* 5366 260
= 5367 2807
imp 5368 2818
imp 5365 5369
imp 2801 5370
imp 5364 5371
imp 5304 5372
all 5373
all 5374
all 5375
all 5376
all 5377
all 5378
all 5379
spec 2831 889 3301
spec 5380 293 5381
spec 5303 2680 5382
spec 5225 1720 5383
spec 5114 260 5384
spec 4947 283 5385
spec 4770 117 5386
spec 4594 295 5387
spec 4421 267 5388
mp 4245 5389 3301
mp 4243 5390 3301
mp 4141 5391 3301
+ 2678 295
= 1 5393
= 4399 896
imp 5395 89
all 5396
imp 5397 89
= 4105 889
imp 5398 5399
+ 896 1
= 5401 2678
imp 5402 89
all 5403
imp 5404 89
= 267 0
imp 5405 5406
imp 5407 89
imp 5400 5408
mp 5400 3301 3301
intro 5410
intro 5411
mp 5409 3301 5412
intro 5413
dne 5414
= 133 896
imp 5416 89
all 5417
imp 5418 89
= 4399 132
imp 5420 89
all 5421
imp 5422 89
= 4570 283
imp 5424 89
all 5425
imp 5426 89
+ 283 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
= 4570 5
imp 5433 89
all 5434
imp 5435 89
imp 5432 5436
imp 5427 5437
= 4745 17
imp 5439 89
all 5440
imp 5441 89
= 4745 5
imp 5443 89
all 5444
imp 5445 89
imp 113 5446
imp 5442 5447
all 5448
spec 130 2680 3301
spec 5449 117 5450
spec 5438 889 5451
imp 1538 3746
all 5453
all 5454
+ 3767 1
= 5456 1543
imp 5457 89
all 5458
imp 5459 89
+ 1548 3317
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 5455 5469
imp 5470 89
imp 5471 89
imp 1095 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
= 238 2680
imp 5481 89
all 5482
imp 5483 89
= 238 2678
imp 5485 89
all 5486
imp 5487 89
= 238 3216
imp 5489 89
all 5490
imp 5491 89
imp 1538 4368
all 5493
all 5494
+ 3315 1
= 5496 1543
imp 5497 89
all 5498
imp 5499 89
+ 1548 3097
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5508 89
imp 5495 5509
imp 5510 89
imp 5511 89
imp 1095 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
= 255 4373
imp 5521 89
all 5522
imp 5523 89
+ 4378 117
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5532 89
imp 4371 5533
imp 5534 89
imp 5535 89
imp 1095 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 5436
imp 5520 5545
imp 5488 5546
imp 5492 5547
= 238 3317
imp 5549 89
all 5550
imp 5551 89
imp 1538 4542
all 5553
all 5554
= 708 1543
imp 5556 89
all 5557
imp 5558 89
+ 1548 132
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 89
imp 5555 5568
imp 5569 89
imp 5570 89
imp 1095 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
= 255 4206
imp 5580 89
all 5581
imp 5582 89
+ 4211 117
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 89
imp 4545 5592
imp 5593 89
imp 5594 89
imp 1095 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 113
imp 5579 5604
imp 5492 5605
imp 5552 5606
all 5607
= 238 3097
imp 5609 89
all 5610
imp 5611 89
imp 1538 4717
all 5613
all 5614
imp 5615 5568
imp 5616 89
imp 5617 89
imp 1095 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 1296 4717
all 5627
all 5628
imp 5629 1331
imp 5630 89
imp 5631 89
imp 1095 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 113
imp 5626 5641
imp 641 5642
imp 5612 5643
all 5644
all 5645
= 238 3419
imp 5647 89
all 5648
imp 5649 89
imp 1464 4896
all 5651
all 5652
imp 5653 1483
imp 5654 89
imp 5655 89
imp 1095 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 1296 4896
all 5665
all 5666
imp 5667 1331
imp 5668 89
imp 5669 89
imp 1095 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 113
imp 5664 5679
imp 137 5680
imp 5650 5681
all 5682
all 5683
all 5684
spec 1533 2680 3301
spec 5685 51 5686
spec 5646 1720 5687
spec 5608 2680 5688
spec 5548 117 5689
mp 5488 5690 3301
mp 5484 5691 3301
spec 1568 2680 3301
mp 5480 5692 5693
mp 4141 5694 3301
mp 5423 5452 5695
= 708 896
imp 5697 89
all 5698
imp 5699 89
= 133 707
imp 5701 89
all 5702
imp 5703 89
= 5428 709
imp 5705 89
all 5706
imp 5707 89
= 956 5
imp 5709 89
all 5710
imp 5711 89
imp 5712 5432
imp 5708 5713
= 2414 17
imp 5715 89
all 5716
imp 5717 89
= 2414 5
imp 5719 89
all 5720
imp 5721 89
imp 113 5722
imp 5718 5723
all 5724
spec 130 117 3301
spec 5725 254 5726
spec 5714 889 5727
spec 107 117 3301
mp 5704 5728 5729
= 8 896
imp 5731 89
all 5732
imp 5733 89
= 708 5
imp 5735 89
all 5736
imp 5737 89
= 956 17
imp 5739 89
all 5740
imp 5741 89
imp 113 5712
imp 5742 5743
= 939 17
imp 5745 89
all 5746
imp 5747 89
= 939 5
imp 5749 89
all 5750
imp 5751 89
imp 113 5752
imp 5748 5753
all 5754
spec 130 254 3301
spec 5755 1 5756
spec 5744 889 5757
= 708 173
imp 5759 89
all 5760
imp 5761 89
= 956 254
imp 5763 89
all 5764
imp 5765 89
= 255 5
imp 5767 89
all 5768
imp 5769 89
imp 5770 5712
imp 5766 5771
spec 5755 6 5756
spec 5772 1 5773
= 133 17
imp 5775 89
all 5776
imp 5777 89
= 956 6
imp 5779 89
all 5780
imp 5781 89
imp 5432 5782
spec 180 117 3301
spec 5783 5 5784
imp 1296 3746
all 5786
all 5787
imp 5788 1367
imp 5789 89
imp 5790 89
imp 1095 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
+ 2680 1
= 5800 117
imp 5801 89
all 5802
imp 5803 89
imp 1464 4368
all 5805
all 5806
imp 5807 1976
imp 5808 89
imp 5809 89
imp 1095 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 5432
imp 4398 5819
imp 5423 5820
imp 5492 5821
= 708 4206
imp 5823 89
all 5824
imp 5825 89
+ 4211 132
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 4545 5835
imp 5836 89
imp 5837 89
imp 1095 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
= 174 293
imp 5847 89
all 5848
imp 5849 89
imp 5850 4542
all 5851
all 5852
= 255 958
imp 5854 89
all 5855
imp 5856 89
+ 963 117
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 5853 5866
imp 5867 89
imp 5868 89
imp 1095 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 113
imp 5846 5878
imp 5427 5879
imp 5552 5880
all 5881
= 4745 117
imp 5883 89
all 5884
imp 5885 89
= 708 4311
imp 5887 89
all 5888
imp 5889 89
+ 4316 132
= 17 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5890 5896
imp 5897 89
imp 5898 89
imp 4720 5899
imp 5900 89
imp 5901 89
imp 1095 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 5641
imp 5886 5911
imp 5612 5912
all 5913
all 5914
spec 5685 1720 5686
spec 5915 17 5916
spec 5882 117 5917
spec 5822 5 5918
mp 5488 5919 3301
= 3677 117
imp 5921 89
all 5922
imp 5923 89
= 5800 1720
imp 5925 89
all 5926
imp 5927 89
= 4399 2680
imp 5929 89
all 5930
imp 5931 89
= 5800 5
imp 5933 89
all 5934
imp 5935 89
= 4399 5
imp 5937 89
all 5938
imp 5939 89
imp 5936 5940
imp 5932 5941
= 4570 17
imp 5943 89
all 5944
imp 5945 89
imp 113 5436
imp 5946 5947
all 5948
spec 130 1720 3301
spec 5949 1722 5950
spec 5942 17 5951
mp 5928 5952 3301
= 17 0
imp 5954 89
* 1720 1
= 5956 117
imp 5957 89
all 5958
imp 5959 89
* 2680 1
= 5961 5
imp 5962 89
all 5963
imp 5964 89
imp 197 5936
imp 5965 5966
spec 1220 1722 3301
spec 5967 17 5968
+ 132 2681
+ 0 5961
= 5970 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 5960
imp 5960 5978
imp 5980 89
imp 5979 5981
* 2678 5
+ 17 5983
* 2678 1
+ 0 5985
= 5984 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 5965
imp 5965 5993
imp 5995 89
imp 5994 5996
imp 5997 89
spec 2088 1722 3301
spec 5998 17 5999
mp 5979 3301 3301
intro 6001
intro 6002
mp 5982 6000 6003
intro 6004
dne 6005
* 2680 1722
+ 6007 2681
= 6008 5971
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
+ 6007 5961
= 5970 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
+ 283 5983
+ 3373 5985
= 6024 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
+ 3373 5983
+ 17 5985
= 6033 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
= 6024 6034
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6041 6048
imp 6032 6049
+ 260 4147
* 3216 1
+ 117 6052
= 6051 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
+ 117 4147
+ 17 6052
= 6061 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 6051 6062
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6069 6076
imp 6060 6077
all 6078
* 1722 896
+ 132 3318
* 3317 1
+ 117 6082
= 6081 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
+ 117 3318
+ 17 6082
= 6091 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 6081 6092
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6099 6106
imp 6090 6107
all 6108
all 6109
spec 2120 1722 3301
spec 6110 17 6111
spec 6079 6080 6112
spec 6050 0 6113
+ 132 5961
= 6008 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
= 5984 6025
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6041 6129
+ 17 4147
= 6131 6053
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6069 6138
all 6139
spec 2999 1722 3301
spec 6140 6080 6141
spec 6130 17 6142
+ 894 2681
+ 51 5961
= 6144 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6122 89
imp 6152 6153
imp 893 3548
all 6155
all 6156
all 6157
= 4821 942
imp 6159 89
all 6160
imp 6161 89
+ 947 2680
= 132 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6162 6168
imp 6169 89
* 3317 2678
s 6171
+ 6172 1
= 6173 958
imp 6174 89
all 6175
imp 6176 89
+ 963 6171
= 17 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 6185 89
imp 6170 6186
imp 6187 89
imp 6188 89
imp 6158 6189
imp 6190 89
imp 6191 89
imp 253 6192
imp 6193 89
imp 6194 89
imp 237 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
+ 3591 4780
s 6210
+ 6211 1
= 6212 302
imp 6213 89
all 6214
imp 6215 89
+ 307 6210
= 267 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 3623
imp 6225 89
imp 292 6226
imp 276 6227
imp 1846 6228
all 6229
all 6230
all 6231
+ 3144 1
= 6233 1892
imp 6234 89
all 6235
imp 6236 89
+ 1897 2678
= 132 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 2790
imp 6246 89
imp 6247 89
imp 6232 6248
imp 6249 89
imp 6250 89
imp 253 6251
imp 6252 89
imp 6253 89
imp 237 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
+ 1722 5983
+ 51 5985
= 6269 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
+ 283 5985
= 5984 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6277 6286
imp 6287 89
imp 6268 6288
* 17 4822
+ 6290 4956
s 6291
+ 6292 1
= 6293 302
imp 6294 89
all 6295
imp 6296 89
+ 307 6291
= 267 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
* 5 4822
+ 17 6306
s 6307
+ 6308 1
= 6309 321
imp 6310 89
all 6311
imp 6312 89
+ 326 6307
= 283 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 89
imp 6305 6322
imp 6323 89
imp 292 6324
imp 276 6325
imp 1719 6326
all 6327
all 6328
all 6329
imp 6330 1798
imp 6331 89
imp 6332 89
imp 253 6333
imp 6334 89
imp 6335 89
imp 237 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
+ 51 6052
= 6061 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
+ 260 6052
= 6131 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6358 6367
imp 6368 89
imp 6350 6369
all 6370
* 17 4996
+ 6372 5118
s 6373
+ 6374 1
= 6375 302
imp 6376 89
all 6377
imp 6378 89
+ 307 6373
= 267 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
* 5 4996
+ 17 6388
s 6389
+ 6390 1
= 6391 321
imp 6392 89
all 6393
imp 6394 89
+ 326 6389
= 283 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 292 6406
imp 276 6407
imp 893 6408
all 6409
all 6410
all 6411
imp 6412 975
imp 6413 89
imp 6414 89
imp 253 6415
imp 6416 89
imp 6417 89
imp 237 6418
imp 6419 89
imp 6420 89
all 6421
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
+ 51 6082
= 6091 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
+ 17 3318
+ 132 6082
= 6441 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6440 6450
imp 6451 89
imp 6432 6452
all 6453
all 6454
* 3359 3359
= 6456 4596
= 3359 4772
= 3236 2267
* 3236 3236
= 6460 4772
s 4598
* 17 6462
+ 6463 5229
s 6464
+ 6465 1
= 6466 302
imp 6467 89
all 6468
imp 6469 89
+ 307 6464
= 267 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
* 5 6462
+ 17 6479
s 6480
+ 6481 1
= 6482 321
imp 6483 89
all 6484
imp 6485 89
+ 326 6480
= 283 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 89
imp 6478 6495
imp 6496 89
imp 292 6497
imp 276 6498
imp 893 6499
all 6500
all 6501
all 6502
imp 6503 975
imp 6504 89
imp 6505 89
imp 253 6506
imp 6507 89
imp 6508 89
imp 237 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 2315
all 6524
all 6525
all 6526
imp 6461 6527
imp 6459 6528
= 4820 2267
* 4820 4820
= 6531 2270
s 4774
* 17 6533
+ 6534 1848
s 6535
+ 6536 1
= 6537 302
imp 6538 89
all 6539
imp 6540 89
+ 307 6535
= 267 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
* 5 6533
+ 17 6550
s 6551
+ 6552 1
= 6553 321
imp 6554 89
all 6555
imp 6556 89
+ 326 6551
= 283 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 89
imp 6549 6566
imp 6567 89
imp 292 6568
imp 276 6569
imp 893 6570
all 6571
all 6572
all 6573
imp 6574 975
imp 6575 89
imp 6576 89
imp 253 6577
imp 6578 89
imp 6579 89
imp 237 6580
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
imp 6594 2315
all 6595
all 6596
all 6597
imp 6532 6598
imp 6530 6599
all 6600
spec 2323 3359 3301
spec 6601 894 6602
spec 6529 1722 6603
= 3236 1
+ 51 1722
= 1 4948
+ 1 1720
= 3677 6608
spec 15 1722 3301
spec 6609 51 6610
refl 4772
law 6612
subst 6607 4772 6606 6611 6613
= 4948 1
+ 1722 0
s 6616
+ 1720 0
s 6618
= 6619 198
add0 1722
law 6621
refl 6617
law 6623
subst 6620 6616 1722 6622 6624
addS 1722 0
law 6626
subst 6615 6617 3359 6625 6627
subst 6607 4772 3359 6628 6613
subst 6605 4772 6606 6611 6629
subst 6605 6606 4772 6614 6630
mp 6458 6604 6631
mp 6457 6632 3301
spec 6455 17 6633
spec 6371 889 6634
spec 6289 6080 6635
mp 6209 6636 3301
mp 6122 3301 3301
intro 6638
intro 6639
mp 6154 6637 6640
intro 6641
dne 6642
mp 6122 6143 6643
mp 6023 6114 6644
* 1720 894
* 1720 0
+ 6646 6647
+ 0 5956
= 6648 6649
imp 6650 89
all 6651
imp 6652 89
spec 6013 0 3301
* 1722 0
+ 6080 6655
+ 0 6080
= 6656 6657
spec 6651 896 3301
= 6648 1
* 896 1722
+ 0 6646
= 1 6662
= 6662 1
+ 0 6661
spec 3 6661 3301
= 6662 2
* 1 1720
= 5956 6668
spec 66 1722 3301
spec 6669 896 6670
refl 6657
law 6672
subst 6667 6080 6661 6671 6673
subst 6664 6665 6661 6666 6674
subst 6663 6657 6661 6675 6673
+ 6661 0
add0 6661
law 6678
+ 6661 6655
* 894 1720
+ 6681 6647
+ 6681 1
= 6682 6683
mul0 1722
law 6685
refl 6680
law 6687
subst 6684 6655 0 6686 6688
+ 1 6647
= 6648 6690
refl 6656
law 6692
subst 6691 6080 6661 6671 6693
subst 6660 6680 6677 6689 6694
subst 6660 6677 6661 6679 6695
subst 6660 6661 6657 6676 6696
mp 6658 6659 6697
intro 6698
mp 6653 6654 6699
intro 6700
mp 6015 6645 6701
mp 5978 6006 6702
mp 5960 5969 6703
= 222 51
imp 6705 89
all 6706
imp 6707 89
spec 186 51 3301
= 5401 51
imp 6710 89
all 6711
imp 6712 89
= 222 896
imp 6714 89
all 6715
imp 6716 89
= 222 894
imp 6718 89
all 6719
imp 6720 89
= 3056 5
imp 6722 89
all 6723
imp 6724 89
= 222 5
imp 6726 89
all 6727
imp 6728 89
imp 6725 6729
imp 6721 6730
imp 113 6729
imp 2902 6732
all 6733
spec 130 221 3301
spec 6734 889 6735
spec 6731 51 6736
mp 6717 6737 3301
= 889 51
= 896 1
imp 6740 6725
spec 115 889 3301
spec 6741 51 6742
= 6080 0
imp 6744 89
imp 6739 6745
imp 259 3548
all 6747
all 6748
all 6749
= 4821 224
imp 6751 89
all 6752
imp 6753 89
+ 229 2680
= 132 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
= 6173 240
imp 6763 89
all 6764
imp 6765 89
+ 245 6171
= 17 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
imp 6774 89
imp 6762 6775
imp 6776 89
imp 6777 89
imp 6750 6778
imp 6779 89
imp 6780 89
imp 253 6781
imp 6782 89
imp 6783 89
imp 237 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 259 6228
all 6799
all 6800
all 6801
= 6233 224
imp 6803 89
all 6804
imp 6805 89
+ 229 2678
= 132 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 1636
imp 6815 89
imp 6816 89
imp 6802 6817
imp 6818 89
imp 6819 89
imp 253 6820
imp 6821 89
imp 6822 89
imp 237 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
= 896 51
imp 6838 197
imp 6839 89
imp 6837 6840
imp 259 6326
all 6842
all 6843
all 6844
imp 6845 1639
imp 6846 89
imp 6847 89
imp 253 6848
imp 6849 89
imp 6850 89
imp 237 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 1662
all 6866
+ 6372 1571
s 6868
+ 6869 1
= 6870 302
imp 6871 89
all 6872
imp 6873 89
+ 307 6868
= 267 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 6404
imp 6883 89
imp 292 6884
imp 276 6885
imp 259 6886
all 6887
all 6888
all 6889
imp 6890 1639
imp 6891 89
imp 6892 89
imp 253 6893
imp 6894 89
imp 6895 89
imp 237 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 1662
all 6911
all 6912
spec 1666 3359 3301
spec 6913 894 6914
spec 6867 889 6915
spec 6841 6080 6916
imp 2909 6228
all 6918
all 6919
all 6920
= 6233 2915
imp 6922 89
all 6923
imp 6924 89
+ 2920 2678
= 132 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
* 3097 3216
s 6934
+ 6935 1
= 6936 1317
imp 6937 89
all 6938
imp 6939 89
+ 1322 6934
= 17 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6948 89
imp 6933 6949
imp 6950 89
imp 6951 89
imp 6921 6952
imp 6953 89
imp 6954 89
imp 253 6955
imp 6956 89
imp 6957 89
imp 237 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
subst 6972 17 0 3301 3301
mp 6798 6917 6973
mp 6739 3301 3301
intro 6975
intro 6976
mp 6746 6974 6977
intro 6978
dne 6979
mp 6739 6743 6980
mp 6713 6738 6981
mp 6708 6709 6982
intro 6983
mp 5955 6704 6984
mp 5924 5953 6985
mp 5804 5920 6986
mp 4141 6987 3301
mp 5799 6988 3301
mp 5778 5785 6989
mp 5762 5774 6990
= 6233 3236
imp 6992 89
all 6993
imp 6994 89
+ 4114 1
= 6996 4820
imp 6997 89
all 6998
imp 6999 89
= 956 1469
imp 7001 89
all 7002
imp 7003 89
+ 1474 283
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 5807 7013
imp 7014 89
imp 7015 89
imp 1095 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 1464 3814
all 7025
all 7026
imp 7027 1976
imp 7028 89
imp 7029 89
imp 1095 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 5770
imp 7024 7039
imp 511 7040
imp 7000 7041
imp 5492 7042
= 5456 3144
imp 7044 89
all 7045
imp 7046 89
= 708 958
imp 7048 89
all 7049
imp 7050 89
+ 963 132
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7051 7057
imp 7058 89
imp 7059 89
imp 5853 7060
imp 7061 89
imp 7062 89
imp 1095 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
s 3438
+ 7072 1
= 7073 1105
imp 7074 89
all 7075
imp 7076 89
+ 1110 3438
= 132 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
imp 477 7085
imp 5850 7086
all 7087
all 7088
imp 7089 5866
imp 7090 89
imp 7091 89
imp 1095 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 191
imp 7071 7101
imp 1525 7102
imp 7047 7103
imp 5552 7104
all 7105
= 5496 4114
imp 7107 89
all 7108
imp 7109 89
imp 5629 1367
imp 7111 89
imp 7112 89
imp 1095 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
s 3528
+ 7122 1
= 7123 1105
imp 7124 89
all 7125
imp 7126 89
+ 1110 3528
= 132 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 477 7135
imp 1296 7136
all 7137
all 7138
imp 7139 1331
imp 7140 89
imp 7141 89
imp 1095 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 191
imp 7121 7151
imp 641 7152
imp 7110 7153
imp 5612 7154
all 7155
all 7156
+ 3420 1
= 7158 132
imp 7159 89
all 7160
imp 7161 89
imp 5667 1367
imp 7163 89
imp 7164 89
imp 1095 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 2036
imp 641 7174
imp 7162 7175
imp 5650 7176
all 7177
all 7178
all 7179
spec 2044 2680 3301
spec 7180 3359 7181
spec 7157 17 7182
spec 7106 5 7183
spec 7043 1 7184
mp 5488 7185 3301
= 4643 3236
imp 7187 89
all 7188
imp 7189 89
= 4821 5
imp 7191 89
all 7192
imp 7193 89
= 6996 5
imp 7195 89
all 7196
imp 7197 89
imp 7194 7198
imp 7000 7199
= 5456 17
imp 7201 89
all 7202
imp 7203 89
= 5456 5
imp 7205 89
all 7206
imp 7207 89
imp 113 7208
imp 7204 7209
all 7210
spec 130 4820 3301
spec 7211 3359 7212
spec 7200 3359 7213
= 4399 1720
imp 7215 89
all 7216
imp 7217 89
= 6996 6
imp 7219 89
all 7220
imp 7221 89
imp 5436 7222
spec 180 2680 3301
spec 7223 1722 7224
mp 7218 7225 3301
mp 6995 7214 7226
spec 97 3359 3301
mp 7190 7227 7228
mp 6995 7186 7229
= 0 17
imp 7231 89
= 2 117
imp 7233 89
all 7234
imp 7235 89
= 0 1
imp 7237 89
imp 7238 382
imp 102 7239
spec 215 0 3301
spec 7240 17 7241
spec 102 17 3301
mp 7236 7242 7243
refl 0
law 7245
subst 196 0 17 3301 7246
mp 5954 6984 7247
intro 7248
mp 7232 7244 7249
mp 641 7230 7250
mp 5799 7251 3301
mp 3797 7252 3301
mp 191 6991 7253
mp 5738 5758 7254
= 6936 1907
imp 7256 89
all 7257
imp 7258 89
+ 1912 6934
= 17 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7259 7265
imp 7266 89
imp 7267 89
imp 6245 7268
imp 7269 89
imp 7270 89
imp 6232 7271
imp 7272 89
imp 7273 89
imp 253 7274
imp 7275 89
imp 7276 89
imp 237 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
= 8 894
imp 7292 89
all 7293
imp 7294 89
imp 7038 7295
imp 7291 7296
= 6996 1766
imp 7298 89
all 7299
imp 7300 89
+ 1771 3216
= 132 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 2488
imp 7310 89
imp 7311 89
imp 6330 7312
imp 7313 89
imp 7314 89
imp 253 7315
imp 7316 89
imp 7317 89
imp 237 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 8 1722
imp 7333 89
all 7334
imp 7335 89
imp 7100 7336
imp 7332 7337
all 7338
imp 2677 6408
all 7340
all 7341
all 7342
= 1889 2724
imp 7344 89
all 7345
imp 7346 89
+ 2729 267
= 132 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7347 7353
imp 7354 89
= 939 2740
imp 7356 89
all 7357
imp 7358 89
+ 2745 260
= 17 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7359 7365
imp 7366 89
imp 7367 89
imp 7355 7368
imp 7369 89
imp 7370 89
imp 7343 7371
imp 7372 89
imp 7373 89
imp 253 7374
imp 7375 89
imp 7376 89
imp 237 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 2515 7136
all 7392
all 7393
imp 7394 2546
imp 7395 89
imp 7396 89
imp 1095 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 417
imp 7391 7406
all 7407
all 7408
imp 1846 6499
all 7410
all 7411
all 7412
imp 7413 1924
imp 7414 89
imp 7415 89
imp 253 7416
imp 7417 89
imp 7418 89
imp 237 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
s 3607
+ 7434 1
= 7435 1105
imp 7436 89
all 7437
imp 7438 89
+ 1110 3607
= 132 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 477 7447
imp 1464 7448
all 7449
all 7450
imp 7451 1976
imp 7452 89
imp 7453 89
imp 1095 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 417
imp 7433 7463
all 7464
all 7465
all 7466
imp 1846 6570
all 7468
all 7469
all 7470
imp 7471 1924
imp 7472 89
imp 7473 89
imp 253 7474
imp 7475 89
imp 7476 89
imp 237 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
s 6306
+ 7492 1
= 7493 1105
imp 7494 89
all 7495
imp 7496 89
+ 1110 6306
= 132 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7497 7503
imp 7504 89
imp 477 7505
imp 1464 7506
all 7507
all 7508
imp 7509 1976
imp 7510 89
imp 7511 89
imp 1095 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 417
imp 7491 7521
all 7522
all 7523
all 7524
all 7525
spec 1994 3359 3301
spec 7526 894 7527
spec 7467 17 7528
spec 7409 889 7529
spec 7339 6080 7530
spec 7297 1 7531
mp 6209 7532 3301
mp 3797 7533 3301
mp 5734 7255 7534
mp 5700 5730 7535
mp 5419 5696 7536
mp 5398 5415 7537
refl 4105
law 7539
subst 5394 4105 889 7538 7540
mp 4106 5392 7541
mp 4104 7542 3301
mp 4076 4098 7543
mp 3994 4068 7544
mp 3986 7545 3301
mp 3911 3978 7546
mp 3852 3899 7547
+ 132 4404
s 7549
+ 7550 1
= 7551 4405
imp 7552 89
all 7553
imp 7554 89
s 623
+ 7556 1
+ 889 5
= 7557 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 3866
+ 260 5
s 7564
+ 7565 1
= 7566 18
imp 7567 89
all 7568
imp 7569 89
imp 7570 5748
all 7571
spec 2853 117 3301
spec 7572 295 7573
spec 7563 4102 7574
+ 283 4575
s 7576
+ 7577 1
= 7578 5
imp 7579 89
all 7580
imp 7581 89
= 7 894
imp 7583 89
all 7584
imp 7585 89
s 4576
+ 7587 1
= 7588 4573
imp 7589 89
all 7590
imp 7591 89
imp 5544 7592
imp 7586 7593
imp 5488 7594
imp 5492 7595
= 7 1722
imp 7597 89
all 7598
imp 7599 89
imp 816 4542
all 7601
all 7602
imp 7603 1155
imp 7604 89
imp 7605 89
imp 1095 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
s 4751
+ 7615 1
= 7616 4748
imp 7617 89
all 7618
imp 7619 89
imp 7614 7620
imp 7600 7621
imp 378 7622
imp 5552 7623
all 7624
= 7 1720
imp 7626 89
all 7627
imp 7628 89
* 4926 117
= 2386 7630
imp 7631 89
all 7632
imp 7633 89
imp 1166 7634
imp 7629 7635
imp 378 7636
imp 641 7637
all 7638
all 7639
spec 2399 889 3301
spec 7640 2680 7641
spec 7625 1720 7642
spec 7596 117 7643
mp 5488 7644 3301
mp 5484 7645 3301
mp 5700 7646 7535
mp 4141 7647 3301
subst 7582 4100 4103 3301 7648
mp 7555 7575 7649
mp 3842 7548 7650
mp 3838 7651 3301
mp 3834 3301 7652
intro 7653
gen 7654
mp 3799 3833 7655
intro 7656
dne 7657
mp 3766 3301 7658
intro 7659
gen 7660
mp 3730 3765 7661
intro 7662
dne 7663
mp 3698 3301 7664
intro 7665
gen 7666
mp 3413 3697 7667
intro 7668
dne 7669
intro 7670
intro 7671
intro 7672
intro 7673
intro 7674
intro 7675
intro 7676
intro 7677
intro 7678
intro 7679
intro 7680
intro 7681
intro 7682
intro 7683
gen 7684
gen 7685
gen 7686
gen 7687
gen 7688
gen 7689
gen 7690
gen 7691
gen 7692
gen 7693
gen 7694
gen 7695
gen 7696
mp 3291 3314 7697
intro 7698
= 17 1
imp 417 7700
imp 126 7701
spec 219 5 3301
spec 7702 1 7703
+ 5 132
= 255 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 126
imp 2115 7710
+ 5 283
= 174 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 113
imp 2182 7717
all 7718
spec 3035 17 3301
spec 7719 5 7720
spec 7711 1 7721
mp 2987 7722 3301
= 118 3027
imp 7724 89
all 7725
imp 7726 89
= 255 132
imp 7728 89
all 7729
imp 7730 89
imp 769 5770
imp 7731 7732
= 708 17
imp 7734 89
all 7735
imp 7736 89
imp 113 5738
imp 7737 7738
all 7739
spec 130 6 3301
spec 7740 17 7741
spec 7733 42 7742
mp 871 7743 3301
= 25 42
spec 7725 1 3301
+ 1 117
= 118 7747
spec 15 17 3301
spec 7748 1 7749
mp 7745 7746 7750
intro 7751
mp 7727 7744 7752
mp 3031 7723 7753
mp 113 7704 7754
= 7 2149
imp 7756 89
all 7757
imp 7758 89
= 174 7705
imp 7760 89
all 7761
imp 7762 89
imp 7763 113
imp 2108 7764
spec 7719 1 7720
spec 7765 5 7766
imp 2115 2312
+ 17 2163
+ 117 2165
= 7769 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 2182 7777
all 7778
spec 2999 17 3301
spec 7779 5 7780
spec 7768 1 7781
mp 2987 7782 3301
mp 2996 7767 7783
= 118 2149
imp 7785 89
all 7786
imp 7787 89
= 174 132
imp 7789 89
all 7790
imp 7791 89
imp 769 191
imp 7792 7793
+ 5 17
imp 113 5770
imp 2850 7796
all 7797
spec 130 198 3301
spec 7798 17 7799
spec 7794 7795 7800
mp 574 7801 3301
= 18 7795
spec 7786 5 3301
spec 7748 5 7749
mp 7803 7804 7805
intro 7806
mp 7788 7802 7807
mp 7759 7784 7808
mp 209 7755 7809
intro 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
mp 3042 7699 7816
intro 7817
= 174 17
imp 7819 89
all 7820
imp 7821 89
spec 186 5 3301
+ 3027 1
= 7824 17
imp 7825 89
all 7826
imp 7827 89
= 255 2147
imp 7829 89
all 7830
imp 7831 89
+ 2147 1
= 7833 5
imp 7834 89
all 7835
imp 7836 89
imp 7837 5770
imp 7832 7838
spec 7740 42 7741
spec 7839 5 7840
mp 3031 7841 3301
imp 191 7837
imp 2108 7843
+ 17 283
+ 7845 1
= 7846 5
imp 7847 89
all 7848
imp 7849 89
imp 191 7850
imp 2182 7851
all 7852
spec 3025 17 3301
spec 7853 1 7854
spec 7844 5 7855
mp 2996 7856 7783
imp 425 574
spec 705 5 3301
spec 7858 1 7859
mp 205 7860 3301
mp 530 7857 7861
mp 7828 7842 7862
mp 7822 7823 7863
intro 7864
dne 7865
intro 7866
intro 7867
gen 7868
gen 7869
gen 7870
mp 3036 7818 7871
intro 7872
= 25 173
imp 7874 89
all 7875
imp 7876 89
= 118 254
imp 7878 89
all 7879
imp 7880 89
imp 5770 126
imp 7881 7882
imp 113 769
imp 5778 7884
all 7885
spec 130 5 3301
spec 7886 6 7887
spec 7883 1 7888
spec 107 5 3301
mp 7877 7889 7890
mp 191 7891 3301
+ 117 132
+ 7893 1
= 7894 17
imp 7895 89
all 7896
imp 7897 89
= 164 17
imp 7899 89
all 7900
imp 7901 89
= 7894 140
imp 7903 89
all 7904
imp 7905 89
+ 132 283
+ 7907 1
= 7908 138
imp 7909 89
all 7910
imp 7911 89
= 139 5
imp 7913 89
all 7914
imp 7915 89
= 7908 5
imp 7917 89
all 7918
imp 7919 89
imp 7916 7920
imp 7912 7921
+ 283 260
+ 7923 1
= 7924 17
imp 7925 89
all 7926
imp 7927 89
= 7924 5
imp 7929 89
all 7930
imp 7931 89
imp 113 7932
imp 7928 7933
all 7934
spec 130 2149 3301
spec 7935 25 7936
spec 7922 5 7937
= 118 117
imp 7939 89
all 7940
imp 7941 89
= 133 132
imp 7943 89
all 7944
imp 7945 89
+ 132 5
= 7908 7947
imp 7948 89
all 7949
imp 7950 89
imp 5432 7951
imp 7946 7952
= 5428 283
imp 7954 89
all 7955
imp 7956 89
+ 283 17
+ 7958 1
= 7959 623
imp 7960 89
all 7961
imp 7962 89
imp 113 7963
imp 7957 7964
all 7965
= 2414 117
imp 7967 89
all 7968
imp 7969 89
+ 260 17
+ 7971 1
= 7972 140
imp 7973 89
all 7974
imp 7975 89
imp 113 7976
imp 7970 7977
all 7978
all 7979
spec 149 17 3301
spec 7980 17 7981
spec 7966 117 7982
spec 7953 1 7983
spec 97 17 3301
mp 7942 7984 7985
= 2250 5
imp 7987 89
all 7988
imp 7989 89
= 1819 5
imp 7991 89
all 7992
imp 7993 89
imp 197 5432
imp 7994 7995
spec 1220 117 3301
spec 7996 1 7997
+ 138 1819
= 2091 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 7990
imp 7990 8006
imp 8008 89
imp 8007 8009
+ 7958 2165
= 2164 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 7994
imp 7994 8018
imp 8020 89
imp 8019 8021
imp 8022 89
+ 117 3199
+ 2133 3203
= 8024 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
= 2165 5
imp 8033 89
all 8034
imp 8035 89
imp 8032 8036
imp 8036 8032
imp 8038 89
imp 8037 8039
imp 8040 89
all 8041
spec 3015 117 3301
spec 8042 17 8043
spec 8023 1 8044
mp 8007 3301 3301
intro 8046
intro 8047
mp 8010 8045 8048
intro 8049
dne 8050
= 2164 2175
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
= 1 140
refl 25
law 8060
subst 8059 25 5 3301 8061
subst 8058 5 25 8062 3301
mp 8006 8051 8063
mp 7990 7998 8064
mp 197 8065 3301
mp 769 7986 8066
mp 7906 7938 8067
= 140 1
imp 8069 7916
spec 115 25 3301
spec 8070 5 8071
mp 110 8072 3301
mp 7902 8068 8073
intro 8074
= 117 1
imp 8076 89
imp 5738 8077
spec 194 17 3301
spec 8078 5 8079
mp 2850 8080 3301
+ 17 0
+ 117 0
= 8083 1
= 8083 118
refl 1
law 8086
subst 3264 1 0 3301 8087
refl 8082
law 8089
subst 8085 0 1 8088 8090
subst 8084 25 5 3301 8091
= 1 8083
add0 17
law 8094
subst 8093 8082 17 8095 8090
subst 8076 8082 5 8092 8096
mp 37 8081 8097
intro 8098
mp 197 8075 8099
mp 7898 3301 8100
intro 8101
gen 8102
mp 112 7892 8103
intro 8104
dne 8105
intro 8106
intro 8107
gen 8108
gen 8109
gen 8110
mp 3026 7873 8111
intro 8112
+ 0 2250
= 2988 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
+ 0 1819
= 2304 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 7990
spec 2080 17 3301
spec 8130 1 8131
+ 2133 2248
+ 8083 2250
= 8133 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
+ 2149 2090
+ 8082 1819
= 8142 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
= 2100 8122
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8150 8157
+ 2147 2163
+ 2149 2165
= 8159 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
+ 132 2163
= 8168 7770
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8167 8175
all 8176
+ 2147 3199
+ 2149 3203
= 8178 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
+ 132 3199
+ 117 3203
= 8187 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8186 8195
all 8196
all 8197
spec 2978 17 3301
spec 8198 1 8199
spec 8177 0 8200
spec 8158 5 8201
+ 132 117
+ 8203 2090
= 8204 2101
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
+ 5 0
= 1 8082
add0 5
law 8214
refl 8212
law 8216
subst 8213 8212 5 8215 8217
refl 8
law 8219
spec 7768 8 7781
mp 3008 8221 3301
subst 2312 8 8 8220 8222
subst 8211 5 8212 8218 8223
mp 8141 8202 8224
mp 8121 8132 8225
intro 8226
mp 3009 3301 8227
= 8133 2989
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
+ 8203 1819
= 2304 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8211 8243
spec 7779 8 7780
spec 8244 5 8245
+ 132 0
+ 8247 1819
= 2304 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8157 8150
imp 8175 8167
all 8257
imp 8195 8186
all 8259
all 8260
spec 2161 17 3301
spec 8261 1 8262
spec 8258 0 8263
spec 8256 5 8264
imp 7990 8129
spec 2083 17 3301
spec 8266 1 8267
mp 2059 8268 3301
mp 8121 8265 8269
subst 8255 8 8 8220 8270
subst 8211 8212 5 8215 8271
mp 8235 8246 8272
intro 8273
mp 3010 8228 8274
intro 8275
gen 8276
gen 8277
gen 8278
mp 3016 8113 8279
intro 8280
= 2100 2305
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
+ 283 2165
= 8168 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
spec 8294 1 3301
= 2251 2980
spec 8283 5 3301
+ 132 2651
= 1 8300
refl 2980
law 8302
subst 8301 2980 2251 3301 8303
mp 8298 8299 8304
intro 8305
mp 8285 8297 8306
intro 8307
mp 8296 3301 8308
intro 8309
gen 8310
mp 2983 3301 8311
intro 8312
dne 8313
mp 8288 3301 8314
intro 8315
gen 8316
mp 2986 3301 8317
intro 8318
dne 8319
intro 8320
gen 8321
gen 8322
gen 8323
mp 3000 8281 8324
intro 8325
+ 260 3199
+ 283 3203
= 8327 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
* 260 17
+ 283 8336
= 8337 2166
imp 8338 89
all 8339
imp 8340 89
spec 8333 5 3301
spec 8339 1 3301
+ 17 2091
+ 17 2092
= 8344 8345
+ 1 8337
+ 1 8168
= 8347 8348
= 8337 8168
imp 8349 8350
* 267 117
+ 260 8352
+ 1 8353
= 8354 13
= 8353 5
imp 8355 8356
all 8357
spec 46 2091 3301
spec 8358 2092 8359
spec 8351 17 8360
+ 117 8337
= 8362 1
+ 117 283
+ 8364 8336
= 8365 1
+ 7893 2163
= 8367 1
+ 2873 2149
+ 117 8168
= 1 8370
= 8370 1
+ 2873 117
+ 17 8373
+ 1222 1
+ 117 8375
+ 1222 118
= 8376 8377
+ 132 8
+ 5 133
= 8379 8380
all 8381
spec 34 17 3301
spec 8382 2873 8383
spec 8378 117 8384
= 8370 118
= 8168 1
+ 117 2873
+ 1 132
= 133 8389
spec 15 117 3301
spec 8390 2873 8391
= 8168 133
= 2165 1822
spec 66 283 3301
spec 8394 1 8395
refl 2092
law 8397
subst 8393 1819 2873 8396 8398
subst 8387 8388 8373 8392 8399
refl 8345
law 8401
subst 8386 2092 8373 8400 8402
subst 8372 8374 8369 8385 8403
subst 8371 8345 8369 8404 8402
+ 2149 2873
+ 7893 1222
= 8407 1
+ 17 8388
+ 132 1222
+ 117 8410
= 8411 118
refl 8409
law 8413
subst 8412 8388 8373 8392 8414
+ 117 133
= 7894 8416
+ 7947 1
= 8418 8379
all 8419
spec 23 17 3301
spec 8420 117 8421
spec 8417 2873 8422
subst 8408 8409 8374 8415 8423
subst 8408 8374 8369 8385 8424
= 8367 7894
refl 2150
law 8427
subst 8426 1819 2873 8396 8428
subst 8368 8406 8369 8425 8429
subst 8368 8369 8345 8405 8430
subst 8366 2150 8345 8431 3301
+ 1100 2147
= 1 8365
+ 2147 1100
* 17 260
+ 8364 8436
= 8437 1
+ 1100 132
+ 17 8439
+ 8436 1
+ 117 8441
+ 8436 118
= 8442 8443
spec 8382 1100 8383
spec 8444 132 8445
+ 132 1100
+ 17 8447
+ 283 8436
+ 117 8449
= 8450 118
+ 1 283
= 5428 8452
spec 15 132 3301
spec 8453 1100 8454
refl 8448
law 8456
subst 8451 8447 8439 8455 8457
+ 8364 1
+ 117 5428
= 8459 8460
spec 8420 132 8421
spec 8461 1100 8462
subst 8438 8448 8440 8458 8463
subst 8438 8440 8433 8446 8464
= 8365 8459
spec 8394 5 8395
refl 2148
law 8468
subst 8466 2090 1100 8467 8469
subst 8366 8435 8433 8465 8470
subst 8434 2148 8433 8471 8469
= 8362 118
= 8337 1
= 8337 5428
refl 2091
law 8476
subst 8475 2090 1100 8467 8477
subst 8474 8447 8439 8455 8478
refl 8344
law 8480
subst 8473 2091 8439 8479 8481
subst 8363 8440 8433 8446 8482
subst 8363 8433 2148 8472 8483
subst 8363 2148 8345 8432 8484
mp 8346 8361 8485
mp 2093 8343 8486
intro 8487
mp 8341 8342 8488
intro 8489
mp 8335 3301 8490
intro 8491
gen 8492
mp 2153 3301 8493
intro 8494
dne 8495
mp 2173 3301 8496
intro 8497
gen 8498
mp 2156 3301 8499
intro 8500
dne 8501
intro 8502
gen 8503
gen 8504
gen 8505
gen 8506
mp 2979 8326 8507
intro 8508
= 2338 2571
imp 2909 1884
all 8511
all 8512
all 8513
imp 8514 2944
imp 8515 89
imp 8516 89
imp 253 8517
imp 8518 89
imp 8519 89
imp 237 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8510 8537
all 8538
imp 530 8539
all 8540
all 8541
= 7 6
imp 8543 89
all 8544
imp 8545 89
= 7 173
imp 8547 89
all 8548
imp 8549 89
imp 8550 8539
* 132 491
+ 8552 51
= 2338 8553
imp 2909 1759
all 8555
all 8556
all 8557
imp 8558 2944
imp 8559 89
imp 8560 89
imp 253 8561
imp 8562 89
imp 8563 89
imp 237 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8554 8581
all 8582
imp 530 8583
all 8584
spec 8585 198 3301
spec 8551 1 8586
spec 97 198 3301
mp 8546 8587 8588
gen 8589
intro 8590
all 8551
imp 8541 8592
all 8593
= 7 0
imp 8595 89
all 8596
imp 8597 89
imp 8598 2969
all 8599
ind 8541
spec 186 1 3301
imp 102 191
imp 1099 8603
spec 7798 0 7799
spec 8604 1 8605
mp 8598 8606 3301
spec 102 1 3301
mp 102 8607 8608
mp 185 8602 8609
intro 8610
dne 8611
intro 8612
gen 8613
mp 8600 8601 8614
= 5 0
imp 8616 89
* 283 2338
+ 8618 51
= 491 8619
= 1820 17
= 1823 117
imp 8622 89
imp 8621 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
imp 8628 89
imp 2382 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
* 132 132
= 8637 2420
= 222 283
imp 8639 89
all 8640
imp 8641 89
= 222 260
imp 8643 89
all 8644
imp 8645 89
+ 132 51
= 2653 8647
* 260 2338
+ 8649 51
= 491 8650
+ 1136 2165
= 8652 117
* 1 267
+ 5 8654
= 8655 17
imp 8656 89
imp 8653 8657
imp 8658 89
imp 8659 89
imp 8651 8660
imp 8661 89
imp 8662 89
imp 574 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 382 8671
imp 2870 8672
imp 8648 8673
imp 8646 8674
= 222 267
imp 8676 89
all 8677
imp 8678 89
+ 283 51
= 2805 8680
* 267 2338
+ 8682 51
= 491 8683
+ 1297 3203
= 8685 117
* 1 295
+ 5 8687
= 8688 17
imp 8689 89
imp 8686 8690
imp 8691 89
imp 8692 89
imp 8684 8693
imp 8694 89
imp 8695 89
imp 574 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 382 8704
imp 8620 8705
imp 8681 8706
imp 8679 8707
all 8708
= 2573 2336
+ 316 2250
= 8711 117
* 1 293
+ 5 8713
= 8714 17
imp 8715 89
imp 8712 8716
imp 8717 89
imp 8718 89
imp 2870 8719
imp 8720 89
imp 8721 89
imp 574 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 382 8730
imp 2341 8731
imp 8710 8732
imp 3072 8733
all 8734
all 8735
spec 2897 132 3301
spec 8736 117 8737
spec 8709 1 8738
spec 8675 5 8739
mp 8642 8740 3301
mp 8638 8741 3301
mp 8510 8742 3301
= 0 5
imp 8744 89
= 2 17
imp 8746 89
all 8747
imp 8748 89
spec 7240 5 7241
spec 102 5 3301
mp 8749 8750 8751
subst 196 0 5 3301 7246
mp 8616 3301 8753
intro 8754
mp 8745 8752 8755
mp 378 8743 8756
= 1889 2915
imp 8758 89
all 8759
imp 8760 89
+ 2920 267
= 132 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8761 8767
imp 8768 89
= 2738 1317
imp 8770 89
all 8771
imp 8772 89
+ 1322 295
= 17 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 8781 89
imp 8769 8782
imp 8783 89
imp 8784 89
imp 8558 8785
imp 8786 89
imp 8787 89
imp 253 8788
imp 8789 89
imp 8790 89
imp 237 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 2909 3139
all 8809
all 8810
all 8811
= 2738 2915
imp 8813 89
all 8814
imp 8815 89
+ 2920 295
= 132 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
= 2722 1317
imp 8825 89
all 8826
imp 8827 89
+ 1322 293
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
imp 8836 89
imp 8824 8837
imp 8838 89
imp 8839 89
imp 8812 8840
imp 8841 89
imp 8842 89
imp 253 8843
imp 8844 89
imp 8845 89
imp 237 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
= 939 1317
imp 8864 89
all 8865
imp 8866 89
+ 1322 260
= 17 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 89
imp 8769 8876
imp 8877 89
imp 8878 89
imp 8812 8879
imp 8880 89
imp 8881 89
imp 253 8882
imp 8883 89
imp 8884 89
imp 237 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
* 260 491
+ 8902 51
= 2338 8903
imp 2909 2717
all 8905
all 8906
all 8907
imp 8908 2944
imp 8909 89
imp 8910 89
imp 253 8911
imp 8912 89
imp 8913 89
imp 237 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8904 8931
= 7 283
imp 8933 89
all 8934
imp 8935 89
* 267 491
+ 8937 51
= 2338 8938
* 17 3216
+ 8940 5983
s 8941
+ 8942 1
= 8943 302
imp 8944 89
all 8945
imp 8946 89
+ 307 8941
= 267 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8947 8953
imp 8954 89
+ 17 3217
s 8956
+ 8957 1
= 8958 321
imp 8959 89
all 8960
imp 8961 89
+ 326 8956
= 283 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8962 8968
imp 8969 89
imp 8970 89
imp 8955 8971
imp 8972 89
imp 292 8973
imp 276 8974
imp 2909 8975
all 8976
all 8977
all 8978
imp 8979 2944
imp 8980 89
imp 8981 89
imp 253 8982
imp 8983 89
imp 8984 89
imp 237 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 8939 9002
all 9003
imp 8936 9004
spec 9005 1 3301
mp 2382 9006 3301
spec 8932 5 9007
mp 8620 9008 3301
= 2722 2915
imp 9010 89
all 9011
imp 9012 89
+ 2920 293
= 132 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
= 4204 1317
imp 9022 89
all 9023
imp 9024 89
+ 1322 889
= 17 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9025 9031
imp 9032 89
imp 9033 89
imp 9021 9034
imp 9035 89
imp 9036 89
imp 8908 9037
imp 9038 89
imp 9039 89
imp 253 9040
imp 9041 89
imp 9042 89
imp 237 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
= 255 1890
imp 9061 89
all 9062
imp 9063 89
imp 9064 3139
all 9065
all 9066
all 9067
s 709
* 9069 117
s 9070
= 2738 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 295
= 132 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
* 9069 5
s 9085
= 2722 9086
imp 9087 89
all 9088
imp 9089 89
* 1 9086
+ 9091 293
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9090 9097
imp 9098 89
imp 9099 89
imp 9084 9100
imp 9101 89
imp 9102 89
imp 9068 9103
imp 9104 89
imp 9105 89
imp 253 9106
imp 9107 89
imp 9108 89
imp 237 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
spec 9058 198 3301
= 255 1764
imp 9125 89
all 9126
imp 9127 89
imp 9128 2717
all 9129
all 9130
all 9131
s 938
* 9133 117
s 9134
= 2722 9135
imp 9136 89
all 9137
imp 9138 89
* 1 9135
+ 9140 293
= 132 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9139 9146
imp 9147 89
* 9133 5
s 9149
= 956 9150
imp 9151 89
all 9152
imp 9153 89
* 1 9150
+ 9155 283
= 17 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9154 9161
imp 9162 89
imp 9163 89
imp 9148 9164
imp 9165 89
imp 9166 89
imp 9132 9167
imp 9168 89
imp 9169 89
imp 253 9170
imp 9171 89
imp 9172 89
imp 237 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
+ 17 1136
= 956 9135
imp 9189 89
all 9190
imp 9191 89
+ 9140 283
= 132 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9192 9198
imp 9199 89
* 267 1722
+ 295 9201
s 9202
+ 9203 1
= 9204 9150
imp 9205 89
all 9206
imp 9207 89
+ 9155 9202
= 17 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
imp 9216 89
imp 9200 9217
imp 9218 89
imp 9219 89
imp 9132 9220
imp 9221 89
imp 9222 89
imp 253 9223
imp 9224 89
imp 9225 89
imp 237 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
* 17 267
+ 9241 2163
= 255 293
imp 9243 89
all 9244
imp 9245 89
imp 9246 2717
all 9247
all 9248
all 9249
* 938 117
s 9251
= 2738 9252
imp 9253 89
all 9254
imp 9255 89
* 1 9252
+ 9257 295
= 132 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9256 9263
imp 9264 89
imp 9265 7013
imp 9266 89
imp 9267 89
imp 9250 9268
imp 9269 89
imp 9270 89
imp 253 9271
imp 9272 89
imp 9273 89
imp 237 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
* 295 1722
* 894 283
+ 9289 9290
s 9291
+ 9292 1
= 9293 9135
imp 9294 89
all 9295
imp 9296 89
+ 9140 9291
= 132 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9297 9303
imp 9304 89
* 283 1722
+ 295 9306
s 9307
+ 9308 1
= 9309 9150
imp 9310 89
all 9311
imp 9312 89
+ 9155 9307
= 17 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 9321 89
imp 9305 9322
imp 9323 89
imp 9324 89
imp 9132 9325
imp 9326 89
imp 9327 89
imp 253 9328
imp 9329 89
imp 9330 89
imp 237 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9288 9345
imp 893 8975
all 9347
all 9348
all 9349
imp 9350 975
imp 9351 89
imp 9352 89
imp 253 9353
imp 9354 89
imp 9355 89
imp 237 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 1000 8975
all 9371
all 9372
all 9373
* 260 1720
* 1722 283
+ 9375 9376
s 9377
+ 9378 1
= 9379 1012
imp 9380 89
all 9381
imp 9382 89
+ 1017 9377
= 132 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 9383 9389
imp 9390 89
* 283 1720
+ 260 9392
s 9393
+ 9394 1
= 9395 1031
imp 9396 89
all 9397
imp 9398 89
+ 1036 9393
= 17 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9399 9405
imp 9406 89
imp 9407 89
imp 9391 9408
imp 9409 89
imp 9410 89
imp 9374 9411
imp 9412 89
imp 9413 89
imp 253 9414
imp 9415 89
imp 9416 89
imp 237 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9370 9431
all 9432
imp 893 4183
all 9434
all 9435
all 9436
imp 9437 975
imp 9438 89
imp 9439 89
imp 253 9440
imp 9441 89
imp 9442 89
imp 237 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 1000 4183
all 9458
all 9459
all 9460
* 260 2680
* 1720 283
+ 9462 9463
s 9464
+ 9465 1
= 9466 1012
imp 9467 89
all 9468
imp 9469 89
+ 1017 9464
= 132 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9470 9476
imp 9477 89
* 283 2680
+ 260 9479
s 9480
+ 9481 1
= 9482 1031
imp 9483 89
all 9484
imp 9485 89
+ 1036 9480
= 17 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 89
imp 9478 9495
imp 9496 89
imp 9497 89
imp 9461 9498
imp 9499 89
imp 9500 89
imp 253 9501
imp 9502 89
imp 9503 89
imp 237 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9457 9518
all 9519
all 9520
+ 4254 897
s 9522
+ 9523 1
= 9524 302
imp 9525 89
all 9526
imp 9527 89
+ 307 9522
= 267 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
imp 9536 4285
imp 9537 89
imp 292 9538
imp 276 9539
imp 893 9540
all 9541
all 9542
all 9543
imp 9544 975
imp 9545 89
imp 9546 89
imp 253 9547
imp 9548 89
imp 9549 89
imp 237 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 1000 9540
all 9565
all 9566
all 9567
* 260 2678
+ 9569 1006
s 9570
+ 9571 1
= 9572 1012
imp 9573 89
all 9574
imp 9575 89
+ 1017 9570
= 132 9577
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 9576 9582
imp 9583 89
* 283 2678
+ 260 9585
s 9586
+ 9587 1
= 9588 1031
imp 9589 89
all 9590
imp 9591 89
+ 1036 9586
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 89
imp 9584 9601
imp 9602 89
imp 9603 89
imp 9568 9604
imp 9605 89
imp 9606 89
imp 253 9607
imp 9608 89
imp 9609 89
imp 237 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9564 9624
all 9625
all 9626
all 9627
spec 1073 267 3301
spec 9628 260 9629
spec 9521 1 9630
spec 9433 17 9631
spec 9346 5 9632
mp 8899 9633 3301
subst 9240 9242 117 3301 9634
subst 9187 9188 132 3301 9635
mp 9123 9124 9636
intro 9637
mp 9060 3301 9638
intro 9639
gen 9640
mp 8901 9009 9641
intro 9642
dne 9643
intro 9644
mp 8622 3301 3301
intro 9646
intro 9647
mp 8624 3301 9648
intro 9649
dne 9650
mp 8622 9645 9651
intro 9652
mp 8621 3301 3301
intro 9654
intro 9655
mp 8624 3301 9656
intro 9657
dne 9658
mp 8621 9653 9659
intro 9660
mp 8625 3301 3301
intro 9662
intro 9663
mp 8627 3301 9664
intro 9665
dne 9666
mp 8625 9661 9667
intro 9668
mp 8620 3301 3301
intro 9670
intro 9671
mp 8627 3301 9672
intro 9673
dne 9674
mp 8620 9669 9675
intro 9676
mp 8628 3301 3301
intro 9678
intro 9679
mp 8630 3301 9680
intro 9681
dne 9682
mp 8628 9677 9683
intro 9684
mp 2382 3301 3301
intro 9686
intro 9687
mp 8630 3301 9688
intro 9689
dne 9690
mp 2382 9685 9691
intro 9692
mp 8631 9693 3301
mp 8863 3301 9694
intro 9695
gen 9696
mp 8633 3301 9697
intro 9698
dne 9699
mp 8808 3301 9700
intro 9701
gen 9702
mp 8636 8757 9703
intro 9704
dne 9705
mp 8537 3301 9706
intro 9707
imp 259 933
all 9709
all 9710
all 9711
= 956 224
imp 9713 89
all 9714
imp 9715 89
+ 229 283
= 132 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
= 939 240
imp 9725 89
all 9726
imp 9727 89
+ 245 260
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9736 89
imp 9724 9737
imp 9738 89
imp 9739 89
imp 9712 9740
imp 9741 89
imp 9742 89
imp 253 9743
imp 9744 89
imp 9745 89
imp 237 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
spec 8535 0 3301
imp 259 1884
all 9762
all 9763
all 9764
imp 9765 1639
imp 9766 89
imp 9767 89
imp 253 9768
imp 9769 89
imp 9770 89
imp 237 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
= 1 17
refl 5
law 9787
subst 9786 5 0 3301 9788
imp 9724 344
imp 9790 89
imp 9791 89
imp 9765 9792
imp 9793 89
imp 9794 89
imp 253 9795
imp 9796 89
imp 9797 89
imp 237 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
= 8 51
imp 9813 89
all 9814
imp 9815 89
spec 219 1 3301
spec 218 51 9817
+ 491 1
* 51 51
= 9819 9820
imp 9821 89
all 9822
imp 9823 89
spec 2839 1 3301
spec 2838 51 9825
= 2338 9820
= 491 1
= 2833 5
imp 9829 89
all 9830
imp 9831 89
imp 9828 9832
spec 115 2338 3301
spec 9833 9820 9834
= 1 9820
spec 56 51 3301
refl 9820
law 9838
subst 9836 9820 51 9837 9839
= 2869 51
* 0 0
* 132 9842
+ 9843 51
= 9844 1
+ 0 51
spec 3 51 3301
= 9844 2267
* 117 9842
= 9843 1
* 117 0
mul0 117
law 9852
= 9843 2250
mul0 0
law 9855
refl 9849
law 9857
subst 9854 9842 0 9856 9858
subst 9850 9851 0 9853 9859
+ 9849 51
refl 9861
law 9862
subst 9848 9849 0 9860 9863
subst 9845 9846 51 9847 9864
subst 9841 0 5 9789 9865
subst 9828 2571 51 9866 3301
subst 9828 51 9820 9840 9867
mp 9827 9835 9868
mp 9824 9826 9869
mp 9816 9818 9870
+ 9820 1
= 9872 491
imp 9873 89
all 9874
imp 9875 89
imp 9876 382
spec 2839 51 3301
spec 9877 1 9878
= 9820 2338
= 9820 1
= 9872 5
imp 9882 89
all 9883
imp 9884 89
imp 9881 9885
spec 115 9820 3301
spec 9886 2338 9887
= 1 491
refl 2338
law 9890
subst 9889 2338 51 9867 9891
subst 9881 51 2338 9892 9837
mp 9880 9888 9893
mp 9876 9879 9894
mp 382 9871 9895
subst 3264 1 51 9896 8087
+ 1847 296
s 9898
+ 9899 1
= 9900 302
imp 9901 89
all 9902
imp 9903 89
+ 307 9898
= 267 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
imp 9912 1880
imp 9913 89
imp 292 9914
imp 276 9915
imp 259 9916
all 9917
all 9918
all 9919
imp 9920 347
imp 9921 89
imp 9922 89
imp 253 9923
imp 9924 89
imp 9925 89
imp 237 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
spec 368 132 3301
spec 9940 117 9941
subst 9812 51 1 9897 9942
subst 9785 0 5 9789 9943
mp 9760 9761 9944
intro 9945
mp 8537 3301 9946
intro 9947
mp 8617 9708 9948
intro 9949
dne 9950
intro 9951
gen 9952
intro 9953
* 283 491
+ 9955 51
= 2338 9956
imp 8812 2944
imp 9958 89
imp 9959 89
imp 253 9960
imp 9961 89
imp 9962 89
imp 237 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9957 9980
all 9981
imp 2382 9982
spec 9983 1 3301
imp 126 191
imp 871 9985
spec 7798 5 7799
spec 9986 17 9987
mp 530 9988 3301
= 255 6
imp 9990 89
all 9991
imp 9992 89
imp 9993 126
spec 405 5 3301
spec 9994 17 9995
mp 732 9996 3301
mp 526 9989 9997
mp 574 9984 9998
intro 9999
gen 10000
mp 8585 9954 10001
intro 10002
gen 10003
intro 10004
gen 10005
mp 8594 8615 10006
mp 8542 8591 10007
intro 10008
intro 10009
gen 10010
gen 10011
mp 2974 8509 10012
intro 10013
= 132 198
imp 10015 89
all 10016
spec 489 117 3301
= 238 221
imp 10019 89
all 10020
imp 10021 89
imp 6729 382
imp 10022 10023
spec 3686 221 3687
spec 10024 117 10025
= 2 51
imp 10027 89
all 10028
imp 10029 89
imp 102 373
spec 180 0 3301
spec 10031 51 10032
spec 102 51 3301
mp 10030 10033 10034
mp 10022 10026 10035
mp 2867 10036 3301
mp 511 10018 10037
= 1820 132
imp 10039 8623
imp 10040 89
imp 10041 89
imp 8620 10042
imp 10043 89
imp 10044 89
imp 2382 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
= 152 1422
imp 10054 89
all 10055
* 151 151
+ 10057 1
* 1422 1422
= 10058 10059
imp 10060 89
all 10061
imp 10062 89
+ 10059 1
= 10064 491
imp 10065 89
all 10066
imp 10067 89
+ 1422 1
= 10069 5
imp 10070 89
all 10071
imp 10072 89
imp 10068 10073
spec 2839 153 3301
spec 10074 151 10075
* 8637 2269
+ 10077 1
= 10078 10059
imp 10079 89
all 10080
imp 10081 89
= 10058 10077
imp 10083 89
all 10084
imp 10085 89
* 2653 2335
= 10064 10087
imp 10088 89
all 10089
imp 10090 89
+ 10087 1
= 10092 5
imp 10093 89
all 10094
imp 10095 89
= 10064 5
imp 10097 89
all 10098
imp 10099 89
imp 10096 10100
imp 10091 10101
* 260 132
* 10103 10103
+ 10104 1
= 10105 17
imp 10106 89
all 10107
imp 10108 89
= 10105 5
imp 10110 89
all 10111
imp 10112 89
imp 113 10113
imp 10109 10114
all 10115
* 2335 491
* 153 153
spec 130 10118 3301
spec 10116 10117 10119
spec 10102 10057 10120
= 10118 10117
= 10057 1
imp 10123 10100
spec 115 10118 3301
spec 10124 10117 10125
* 5 2335
* 5 10127
= 1 10077
= 10077 1
* 5 2342
* 117 10131
* 17 2214
* 132 10133
= 10134 1
* 117 2342
* 5 10136
* 132 2214
* 17 10138
= 10139 70
= 10138 1
* 2342 117
* 2214 1
* 17 2250
= 10143 10144
* 153 1
* 117 59
= 10146 10147
all 10148
spec 86 5 3301
spec 10149 117 10150
spec 10145 117 10151
* 153 117
* 151 132
* 1 132
= 10154 10155
= 2250 10155
spec 66 117 3301
spec 10157 5 10158
refl 10153
law 10160
subst 10156 153 2342 10159 10161
= 1 10154
* 151 1
* 132 70
= 10164 10165
* 2090 1
* 283 59
= 10167 10168
all 10169
spec 86 117 3301
spec 10170 5 10171
spec 10166 117 10172
subst 10163 10153 10136 10173 10161
subst 10141 10153 10142 10162 10174
subst 10141 10142 10127 10152 10175
refl 10137
law 10177
subst 10140 10136 10127 10176 10178
* 2342 2342
spec 10145 2342 10151
* 153 2342
* 151 2214
* 1 2214
= 10183 10184
refl 10182
law 10186
subst 10185 153 2342 10159 10187
= 1 10183
spec 10166 2342 10172
subst 10189 10182 10132 10190 10187
subst 10135 10182 10180 10188 10191
subst 10135 10180 10137 10181 10192
subst 10135 10137 10128 10179 10193
* 117 2570
* 132 2269
* 132 10196
= 10197 2250
= 10196 1
* 5 153
* 17 151
= 10201 70
refl 10200
law 10203
subst 10202 153 2342 10159 10204
* 2342 5
spec 10145 5 10151
* 153 5
* 151 17
* 1 17
= 10209 10210
refl 10208
law 10212
subst 10211 153 2342 10159 10213
= 1 10209
spec 10166 5 10172
subst 10215 10208 2570 10216 10213
subst 10199 10208 10206 10214 10217
subst 10199 10206 10200 10207 10218
subst 10199 10200 10131 10205 10219
refl 10195
law 10221
subst 10198 2570 10131 10220 10222
* 8637 1
* 132 2250
= 10224 10225
spec 10170 117 10171
spec 10226 491 10227
subst 10130 10195 10132 10223 10228
subst 10130 10132 10128 10194 10229
refl 10117
law 10231
subst 10129 10117 10128 10230 10232
* 2214 2214
= 10234 1
subst 10235 10137 10128 10179 10181
* 2342 153
* 2214 151
= 10238 10143
refl 10237
law 10240
subst 10239 153 2342 10159 10241
* 1 151
= 10057 10243
refl 10118
law 10245
subst 10244 153 2342 10159 10246
subst 10123 10237 10180 10242 10247
subst 10123 10180 10128 10236 10248
subst 10123 10128 10117 10233 10249
mp 10122 10126 10250
mp 10086 10121 10251
+ 10077 10196
+ 10253 8647
+ 10254 1
= 10255 10059
imp 10256 89
all 10257
imp 10258 89
= 10078 10254
imp 10260 89
all 10261
imp 10262 89
* 283 2335
+ 10087 10264
+ 10265 8680
= 10092 10266
imp 10267 89
all 10268
imp 10269 89
+ 10266 1
= 10271 5
imp 10272 89
all 10273
imp 10274 89
imp 10275 10096
imp 10270 10276
* 2805 8637
+ 10278 1
= 10279 17
imp 10280 89
all 10281
imp 10282 89
= 10279 5
imp 10284 89
all 10285
imp 10286 89
imp 113 10287
imp 10283 10288
all 10289
+ 10117 2570
+ 10291 2420
spec 130 10117 3301
spec 10290 10292 10293
spec 10277 10057 10294
+ 2570 2420
+ 10117 10296
= 10297 10292
spec 10261 10296 3301
+ 10196 8647
+ 10077 10300
= 10301 1
+ 10128 117
+ 10131 10303
+ 51 10304
= 1 10254
= 10254 1
+ 10131 10128
+ 51 117
+ 10308 10309
* 17 8637
* 17 10311
+ 10133 10312
+ 51 132
+ 10313 10314
= 10315 1
+ 51 10303
+ 10131 10317
+ 10133 238
+ 10133 1
+ 51 10320
= 10319 10321
* 117 1174
+ 10323 8
+ 10323 1
+ 5 10325
= 10324 10326
all 10327
spec 34 10131 3301
spec 10328 51 10329
spec 10322 10303 10330
+ 10128 10309
+ 10131 10332
+ 10312 10314
+ 10133 10334
= 10335 10320
+ 10312 238
+ 10312 1
+ 51 10338
= 10337 10339
* 117 2653
* 117 10341
+ 10342 8
+ 10342 1
+ 5 10344
= 10343 10345
all 10346
spec 34 10128 3301
spec 10347 51 10348
spec 10340 117 10349
refl 10333
law 10351
subst 10336 10332 10317 10350 10352
+ 10313 1
+ 10133 10338
= 10354 10355
+ 10323 5
+ 10357 1
= 10358 10324
all 10359
spec 23 10131 3301
spec 10360 10128 10361
spec 10356 10309 10362
subst 10316 10333 10318 10353 10363
subst 10316 10318 10305 10331 10364
+ 10308 2420
+ 10313 8647
= 10367 10354
spec 8390 51 8391
refl 10366
law 10370
subst 10368 2420 10309 10369 10371
+ 1 8647
= 10254 10373
= 10253 1
+ 10128 10131
+ 1 10312
= 10338 10377
spec 15 10128 3301
spec 10378 10131 10379
+ 10128 2570
+ 10312 10196
= 10382 10338
refl 10381
law 10384
subst 10383 2570 10131 10220 10385
+ 1 10196
= 10253 10387
refl 10291
law 10389
subst 10388 10117 10128 10230 10390
subst 10375 10381 10376 10386 10391
subst 10375 10376 10308 10380 10392
refl 10292
law 10394
subst 10374 10291 10308 10393 10395
subst 10307 10366 10310 10372 10396
subst 10307 10310 10305 10365 10397
subst 10306 10292 10305 10398 10395
+ 10131 117
+ 51 10400
+ 10128 10401
+ 10133 132
+ 51 10403
+ 10312 10404
= 10405 1
+ 10128 10400
+ 51 10407
+ 10312 10403
+ 51 10409
= 10410 238
+ 10312 10320
= 10412 10355
spec 10347 10131 10348
spec 10413 117 10414
refl 10408
law 10416
subst 10411 10407 10304 10415 10417
spec 10340 10400 10349
subst 10406 10408 10305 10418 10419
+ 10128 10296
+ 10312 10300
= 10422 10338
= 10300 1
+ 10131 10309
spec 10322 117 10330
+ 10131 2420
+ 10133 8647
= 10428 10320
refl 10427
law 10430
subst 10429 2420 10309 10369 10431
= 10300 10373
refl 10296
law 10434
subst 10433 2570 10131 10220 10435
subst 10424 10427 10425 10432 10436
subst 10424 10425 10401 10426 10437
refl 10421
law 10439
subst 10423 10296 10401 10438 10440
+ 1 10300
= 10301 10442
refl 10297
law 10444
subst 10443 10117 10128 10230 10445
subst 10302 10421 10402 10441 10446
subst 10302 10402 10305 10420 10447
subst 10302 10305 10292 10399 10448
mp 10298 10299 10449
intro 10450
mp 10263 10295 10451
= 10292 10057
imp 10307 10275
spec 115 10292 3301
spec 10454 10057 10455
= 1 10059
= 10059 1
= 10087 1
* 2420 2571
+ 10196 51
* 8647 10461
= 10462 1
+ 51 10131
* 10309 10464
+ 51 10133
* 10314 10466
= 10467 1
+ 10464 10303
+ 10466 1
= 10470 10321
+ 51 5
+ 10472 1
+ 51 8
= 10473 10474
all 10475
spec 23 51 3301
spec 10476 10131 10477
spec 10471 10303 10478
* 51 10464
* 117 10464
+ 10480 10481
* 51 10466
* 132 10466
+ 10483 10484
= 10485 1
+ 10464 10481
+ 10466 10484
= 10488 10470
= 10484 1
+ 117 10128
spec 8390 10128 8391
* 117 51
+ 10493 10132
* 132 51
+ 10495 10134
= 10496 1
+ 117 10132
+ 132 10134
= 10499 133
refl 10498
law 10501
subst 10500 10132 10128 10194 10502
+ 1 10134
= 10496 10504
spec 53 117 3301
refl 10494
law 10507
subst 10505 10493 117 10506 10508
subst 10497 10498 10491 10503 10509
* 132 238
+ 10495 2250
= 10511 10512
* 283 8
+ 2090 1819
= 10514 10515
all 10516
spec 74 117 3301
spec 10517 51 10518
spec 10513 10131 10519
subst 10490 10494 10491 10510 10520
subst 10490 10491 10303 10492 10521
refl 10487
law 10523
subst 10489 10481 10303 10522 10524
+ 1 10484
= 10485 10526
= 10483 1
* 51 10131
+ 9820 10529
* 51 10133
+ 9820 10531
= 10532 1
+ 51 10529
+ 51 10531
= 10535 238
spec 56 10131 3301
refl 10534
law 10538
subst 10536 10529 10131 10537 10539
+ 1 10531
= 10532 10541
refl 10530
law 10543
subst 10542 9820 51 9837 10544
subst 10533 10534 10464 10540 10545
* 51 238
+ 9820 55
= 10547 10548
* 51 8
+ 239 55
= 10550 10551
all 10552
spec 74 51 3301
spec 10553 51 10554
spec 10549 10131 10555
subst 10528 10530 10464 10546 10556
refl 10482
law 10558
subst 10527 10480 10464 10557 10559
subst 10486 10487 10469 10525 10560
* 10314 1
+ 55 2250
= 10562 10563
* 10472 1
+ 55 59
= 10565 10566
all 10567
spec 80 51 3301
spec 10568 117 10569
spec 10564 10464 10570
subst 10468 10482 10469 10561 10571
subst 10468 10469 10305 10479 10572
* 10309 2571
* 10314 10461
= 10575 10562
= 10461 1
+ 10131 51
+ 1 10133
= 10320 10579
spec 15 10131 3301
spec 10580 51 10581
= 10461 2267
refl 2571
law 10584
subst 10583 2570 10131 10220 10585
subst 10577 10578 10464 10582 10586
refl 10574
law 10588
subst 10576 2571 10464 10587 10589
* 1 10461
= 10462 10591
refl 10460
law 10593
subst 10592 2420 10309 10369 10594
subst 10463 10574 10465 10590 10595
subst 10463 10465 10305 10573 10596
subst 10463 10305 10292 10399 10597
* 1 2335
= 10599 10462
= 1 2653
refl 8637
law 10602
subst 10601 8637 2420 3301 10603
* 8647 1
= 10605 10462
= 1 2335
refl 2269
law 10608
subst 10607 2269 2571 3301 10609
subst 10606 2571 2269 10610 10594
subst 10600 2420 8637 10604 10611
subst 10459 10460 10292 10598 10612
= 1 10087
* 283 10323
= 10615 1
* 283 1174
* 117 10617
= 10618 391
= 10617 1
* 2214 132
* 1174 1
* 117 1819
= 10622 10623
* 2248 1
* 132 59
= 10625 10626
all 10627
spec 86 17 3301
spec 10628 132 10629
spec 10624 132 10630
* 1422 283
= 10632 2873
= 1819 2873
spec 66 132 3301
spec 10634 17 10635
refl 10154
law 10637
subst 10633 151 2214 10636 10638
= 1 10632
* 1422 1
* 283 391
= 10641 10642
* 2163 1
* 260 59
= 10644 10645
all 10646
spec 86 132 3301
spec 10647 17 10648
spec 10643 132 10649
subst 10640 10154 10138 10650 10638
subst 10620 10154 10621 10639 10651
subst 10620 10621 10311 10631 10652
refl 10139
law 10654
subst 10619 10138 10311 10653 10655
spec 10624 2214 10630
* 1422 1174
* 1 1174
= 10658 10659
refl 10183
law 10661
subst 10660 151 2214 10636 10662
= 1 10658
spec 10643 2214 10649
subst 10664 10183 10134 10665 10662
subst 10616 10183 10234 10663 10666
subst 10616 10234 10139 10657 10667
subst 10616 10139 10312 10656 10668
* 283 10264
= 10670 1819
= 10264 1
* 117 1422
= 10673 391
refl 10201
law 10675
subst 10674 151 2214 10636 10676
* 2214 17
spec 10624 17 10630
* 1422 117
= 10680 1343
refl 10209
law 10682
subst 10681 151 2214 10636 10683
= 1 10680
spec 10643 17 10649
subst 10685 10209 10196 10686 10683
subst 10672 10209 10678 10684 10687
subst 10672 10678 10201 10679 10688
subst 10672 10201 10133 10677 10689
refl 10197
law 10691
subst 10671 10196 10133 10690 10692
* 2653 1
* 283 1819
= 10694 10695
spec 10647 132 10648
spec 10696 2269 10697
subst 10459 10197 10134 10693 10698
subst 10459 10134 10312 10669 10699
refl 10077
law 10701
subst 10614 10077 10312 10700 10702
* 1174 1174
= 10704 1
subst 10705 10139 10312 10656 10657
* 1174 1422
= 10707 10622
refl 10238
law 10709
subst 10708 151 2214 10636 10710
* 1 1422
= 10059 10712
refl 10057
law 10714
subst 10713 151 2214 10636 10715
subst 10458 10238 10234 10711 10716
subst 10458 10234 10312 10706 10717
subst 10458 10312 10077 10703 10718
subst 10458 10077 10292 10613 10719
subst 10457 10057 10292 10720 10715
mp 10453 10456 10721
mp 10259 10452 10722
mp 10082 10252 10723
mp 10063 10076 10724
= 8652 283
= 8655 132
imp 10727 89
imp 10726 10728
imp 10729 89
imp 10730 89
imp 8651 10731
imp 10732 89
imp 10733 89
imp 8936 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
* 260 117
= 133 10743
imp 10744 89
all 10745
+ 8637 1
* 10743 10743
= 10747 10748
imp 10749 89
all 10750
imp 10751 89
+ 2653 1
= 10753 491
imp 10754 89
all 10755
imp 10756 89
imp 10757 5432
spec 2839 117 3301
spec 10758 2651 10759
+ 10264 51
+ 10761 1
= 10762 10748
imp 10763 89
all 10764
imp 10765 89
= 10747 10761
imp 10767 89
all 10768
imp 10769 89
* 260 8637
+ 10771 51
= 10753 10772
imp 10773 89
all 10774
imp 10775 89
+ 10772 1
= 10777 5
imp 10778 89
all 10779
imp 10780 89
= 10753 5
imp 10782 89
all 10783
imp 10784 89
imp 10781 10785
imp 10776 10786
* 2651 2651
+ 2805 1
= 10789 17
imp 10790 89
all 10791
imp 10792 89
= 10789 5
imp 10794 89
all 10795
imp 10796 89
imp 113 10797
imp 10793 10798
all 10799
spec 130 2335 3301
spec 10800 10461 10801
spec 10787 10788 10802
= 2335 10461
= 8637 1
imp 10805 10785
spec 115 2335 3301
spec 10806 10461 10807
mp 10804 10808 3301
mp 10770 10803 10809
* 2805 2335
+ 10811 1
= 10812 10748
imp 10813 89
all 10814
imp 10815 89
= 10762 10811
imp 10817 89
all 10818
imp 10819 89
* 2573 8637
= 10777 10821
imp 10822 89
all 10823
imp 10824 89
+ 10821 1
= 10826 5
imp 10827 89
all 10828
imp 10829 89
imp 10830 10781
imp 10825 10831
* 267 2653
+ 10833 51
+ 10834 1
= 10835 17
imp 10836 89
all 10837
imp 10838 89
= 10835 5
imp 10840 89
all 10841
imp 10842 89
imp 113 10843
imp 10839 10844
all 10845
* 2653 2269
spec 130 10461 3301
spec 10846 10847 10848
spec 10832 10788 10849
* 5 8637
= 10777 10851
imp 10852 89
all 10853
imp 10854 89
= 1 2805
refl 2653
law 10857
subst 10856 2653 8647 3301 10858
+ 10196 2269
* 8647 2269
+ 10264 2335
= 10862 1
+ 2269 10133
* 8680 2335
= 1 10865
= 10865 1
* 10314 2269
+ 51 283
* 10869 2335
= 10870 1
* 51 2269
+ 10872 10196
* 51 2335
+ 10874 10264
= 10875 1
+ 2269 10196
+ 2335 10264
+ 2335 1
= 10878 10879
refl 10877
law 10881
subst 10880 10196 10133 10690 10882
+ 1 10264
= 10875 10884
spec 56 2269 3301
refl 10873
law 10887
subst 10885 10872 2269 10886 10888
subst 10876 10877 10864 10883 10889
* 10869 1
+ 55 1819
= 10891 10892
spec 10568 132 10569
spec 10893 2269 10894
subst 10871 10873 10864 10890 10895
= 10865 10599
spec 8453 51 8454
refl 10861
law 10899
subst 10897 8647 10314 10898 10900
subst 10867 10868 10864 10896 10901
subst 10866 10861 10864 10902 10900
+ 10133 2269
+ 1 10323
= 10325 10905
spec 15 10133 3301
spec 10906 2269 10907
+ 1 2335
= 10862 10909
refl 10860
law 10911
subst 10910 10196 10133 10690 10912
subst 10863 10904 10864 10908 10913
subst 10863 10864 10861 10903 10914
= 238 2335
imp 10916 89
all 10917
imp 10918 89
+ 10264 1
= 10920 10264
imp 10921 89
all 10922
imp 10923 89
+ 10771 1
= 10925 10771
imp 10926 89
all 10927
imp 10928 89
+ 10771 5
= 10777 10930
imp 10931 89
all 10932
imp 10933 89
imp 382 10934
imp 10929 10935
+ 10833 1
= 10937 10833
imp 10938 89
all 10939
imp 10940 89
+ 10833 17
+ 10942 1
+ 10833 5
= 10943 10944
imp 10945 89
all 10946
imp 10947 89
imp 113 10948
imp 10941 10949
all 10950
* 295 2805
+ 10952 1
= 10953 117
imp 10954 89
all 10955
imp 10956 89
+ 10952 17
+ 10958 1
= 10959 140
imp 10960 89
all 10961
imp 10962 89
imp 113 10963
imp 10957 10964
all 10965
all 10966
spec 149 10196 3301
spec 10967 10196 10968
spec 10951 51 10969
spec 10936 2269 10970
spec 97 10196 3301
mp 10924 10971 10972
= 238 2248
imp 10974 89
all 10975
imp 10976 89
imp 382 10977
imp 511 10978
spec 389 17 3301
spec 10979 17 10980
mp 641 10981 3301
mp 641 10982 3301
mp 10919 10973 10983
subst 10781 10860 10861 10915 10984
subst 10855 8647 2653 10859 10985
mp 10820 10850 10986
= 10847 10788
= 10811 1
imp 10989 10830
spec 115 10847 3301
spec 10990 10788 10991
* 17 2653
* 17 10993
= 1 10748
= 10748 1
* 17 283
* 10997 10997
* 117 260
* 10999 10999
= 11000 1
* 283 10997
* 17 11002
* 260 10999
* 117 11004
= 11005 391
= 11004 1
* 10997 283
* 10999 1
* 117 2165
= 11009 11010
spec 10628 283 10629
spec 11011 283 11012
* 2651 283
* 10743 260
= 11015 1822
spec 8394 17 8395
refl 11014
law 11018
subst 11016 2651 10997 11017 11019
= 1 11015
* 10743 1
* 260 391
= 11022 11023
* 3199 1
* 267 59
= 11025 11026
all 11027
spec 86 283 3301
spec 11028 17 11029
spec 11024 283 11030
subst 11021 11014 11002 11031 11019
subst 11007 11014 11008 11020 11032
subst 11007 11008 10993 11013 11033
refl 11003
law 11035
subst 11006 11002 10993 11034 11036
spec 11011 10997 11012
subst 11001 11003 10994 11037 11038
* 10997 2651
* 10999 10743
= 11041 11009
refl 11040
law 11043
subst 11042 2651 10997 11017 11044
* 1 10743
= 10748 11046
refl 10788
law 11048
subst 11047 2651 10997 11017 11049
subst 10996 11040 10998 11045 11050
subst 10996 10998 10994 11039 11051
subst 10995 10788 10994 11052 11049
* 17 10997
* 283 11054
* 117 10999
* 260 11056
= 11057 1
* 2651 10997
* 10743 10999
* 1 10999
= 11060 11061
refl 11059
law 11063
subst 11062 2651 10997 11017 11064
= 1 11060
spec 11024 10997 11030
subst 11066 11059 11055 11067 11064
subst 11058 11059 10998 11065 11068
subst 11058 10998 11003 11038 11069
subst 11058 11003 10994 11037 11070
* 283 2269
* 283 11072
* 260 2335
* 260 11074
= 11075 2165
= 11074 1
* 17 2651
* 117 10743
= 11079 391
refl 11078
law 11081
subst 11080 2651 10997 11017 11082
* 10997 17
spec 11011 17 11012
* 2651 17
* 10743 117
= 11087 1343
refl 11086
law 11089
subst 11088 2651 10997 11017 11090
= 1 11087
spec 11024 17 11030
subst 11092 11086 11072 11093 11090
subst 11077 11086 11084 11091 11094
subst 11077 11084 11078 11085 11095
subst 11077 11078 11054 11083 11096
refl 11073
law 11098
subst 11076 11072 11054 11097 11099
* 2805 1
* 260 2165
= 11101 11102
spec 11028 283 11029
spec 11103 2269 11104
subst 10989 11073 11055 11100 11105
subst 10989 11055 10994 11071 11106
subst 10989 10994 10788 11053 11107
mp 10988 10992 11108
mp 10816 10987 11109
mp 10766 10810 11110
mp 10752 10760 11111
= 7 260
imp 11113 89
all 11114
imp 11115 89
= 8685 260
= 8688 283
imp 11118 89
imp 11117 11119
imp 11120 89
imp 11121 89
imp 8684 11122
imp 11123 89
imp 11124 89
imp 11116 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
= 2269 8650
+ 9241 2165
= 11135 283
+ 17 8654
= 11137 132
imp 11138 89
imp 11136 11139
imp 11140 89
imp 11141 89
imp 11134 11142
imp 11143 89
imp 11144 89
imp 8936 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
spec 11131 5 3301
spec 11148 1 3301
s 7712
+ 11153 1
= 11154 7907
imp 11155 89
all 11156
imp 11157 89
s 18
+ 11159 1
= 11160 623
imp 11161 89
all 11162
imp 11163 89
imp 11164 659
spec 2853 1 3301
spec 2852 117 11166
spec 11165 132 11167
= 7 7923
imp 11169 89
all 11170
imp 11171 89
+ 117 2216
* 117 132
+ 132 11174
= 11175 1
= 277 1
* 267 132
= 11178 1
spec 8453 1 8454
= 1 623
refl 133
law 11182
subst 11181 133 10743 3301 11183
subst 11179 133 8389 11180 11184
= 277 10155
= 1 267
refl 260
law 11188
subst 11187 260 173 3301 11189
refl 454
law 11191
subst 11186 173 260 11190 11192
subst 11177 10743 8389 11185 11193
+ 2216 117
= 1 277
+ 51 17
* 11197 117
* 10309 132
= 11199 1
spec 8390 2216 8391
+ 223 2216
* 51 132
+ 11203 11174
+ 1 11174
= 11204 11205
spec 56 117 3301
refl 11202
law 11208
subst 11206 223 117 11207 11209
* 10309 1
+ 55 391
= 11211 11212
spec 10568 17 10569
spec 11213 117 11214
subst 11200 11202 11173 11210 11215
subst 11200 11173 11195 11201 11216
= 254 1
spec 7748 51 7749
= 1 2420
= 2420 1
s 8082
s 8083
= 11223 198
refl 11222
law 11225
subst 11224 8082 17 8095 11226
addS 17 0
law 11228
subst 11221 11222 173 11227 11229
refl 2336
law 11231
subst 11220 2336 173 11230 11232
subst 11218 2336 11197 11219 11233
subst 11186 173 11197 11234 11192
subst 11177 11198 11195 11217 11235
subst 11196 454 11195 11236 11192
subst 11176 11195 454 11237 11201
subst 11176 454 8389 11194 11238
= 1 11175
refl 11173
law 11241
subst 11240 11173 11195 11201 11242
* 132 283
+ 11244 283
s 11245
+ 11246 1
= 11247 5
imp 11248 89
all 11249
imp 11250 89
spec 8453 117 8454
s 11174
+ 11253 1
= 11254 283
imp 11255 89
all 11256
imp 11257 89
s 11244
+ 11259 1
= 11260 260
imp 11261 89
all 11262
imp 11263 89
= 11247 7564
imp 11265 89
all 11266
imp 11267 89
imp 5432 11268
imp 11264 11269
* 283 260
s 11271
+ 11272 1
= 11273 267
imp 11274 89
all 11275
imp 11276 89
+ 11271 17
s 11278
+ 11279 1
+ 267 5
= 11280 11281
imp 11282 89
all 11283
imp 11284 89
imp 113 11285
imp 11277 11286
all 11287
* 260 267
s 11289
+ 11290 1
= 11291 117
imp 11292 89
all 11293
imp 11294 89
+ 11289 17
s 11296
+ 11297 1
= 11298 140
imp 11299 89
all 11300
imp 11301 89
imp 113 11302
imp 11295 11303
all 11304
all 11305
spec 2377 2216 3301
spec 11306 132 11307
spec 11288 117 11308
spec 11270 117 11309
* 11174 11174
s 11311
+ 11312 1
= 11313 2653
imp 11314 89
all 11315
imp 11316 89
* 11244 11244
s 11318
+ 11319 1
= 11320 491
imp 11321 89
all 11322
imp 11323 89
= 11260 5
imp 11325 89
all 11326
imp 11327 89
imp 11324 11328
spec 2862 2216 3301
spec 11329 132 11330
= 7 2805
imp 11332 89
all 11333
imp 11334 89
* 2269 2335
* 2216 2216
* 2335 8637
= 11338 1
* 17 2335
* 17 11340
= 1 11311
= 11311 1
* 117 2216
* 17 11344
* 132 11174
* 117 11346
= 11347 391
= 11346 1
* 2216 117
* 11174 1
* 117 2250
= 11351 11352
spec 10628 117 10629
spec 11353 117 11354
* 500 117
* 2246 132
= 11357 10155
spec 10157 17 10158
refl 11356
law 11360
subst 11358 500 2216 11359 11361
= 1 11357
* 2246 1
* 132 391
= 11364 11365
spec 10170 17 10171
spec 11366 117 11367
subst 11363 11356 11344 11368 11361
subst 11349 11356 11350 11362 11369
subst 11349 11350 11340 11355 11370
refl 11345
law 11372
subst 11348 11344 11340 11371 11373
spec 11353 2216 11354
subst 11343 11345 11341 11374 11375
refl 11337
law 11377
subst 11342 11337 11341 11376 11378
* 2335 1
* 117 391
= 11380 11381
spec 10628 17 10629
spec 11382 2335 11383
subst 11339 11341 11337 11379 11384
* 8637 2653
s 11386
+ 11387 1
= 11388 5
imp 11389 89
all 11390
imp 11391 89
s 10264
s 10771
= 11394 1
subst 10601 8637 10761 3301 10603
+ 51 10323
= 1 10772
= 10772 1
+ 10323 51
* 132 3201
+ 11401 1
+ 1 11401
= 11402 11403
spec 15 10323 3301
spec 11404 51 11405
= 10772 2267
= 10771 1
* 132 10103
= 11409 2250
spec 8394 117 8395
refl 10673
law 11412
subst 11410 1422 1174 11411 11413
* 1174 117
* 3201 1
* 132 2165
= 11416 11417
spec 10170 283 10171
spec 11418 117 11419
* 10103 132
= 11421 10155
refl 10680
law 11423
subst 11422 1422 1174 11411 11424
= 1 11421
* 10103 1
* 260 2250
= 11427 11428
spec 11028 117 11029
spec 11429 117 11430
subst 11426 10680 10264 11431 11424
subst 11408 10680 11415 11425 11432
subst 11408 11415 10673 11420 11433
subst 11408 10673 10323 11414 11434
refl 10761
law 11436
subst 11407 10264 10323 11435 11437
subst 11399 11400 11397 11406 11438
subst 11398 10761 11397 11439 11437
s 10323
+ 11401 51
= 1 11442
= 11442 1
+ 10323 0
s 11445
+ 11401 0
s 11447
= 11448 198
add0 10323
law 11450
refl 11446
law 11452
subst 11449 11445 10323 11451 11453
addS 10323 0
law 11455
subst 11444 11446 11441 11454 11456
refl 11400
law 11458
subst 11443 11400 11441 11457 11459
= 11394 198
refl 11393
law 11462
subst 11461 10264 10323 11435 11463
subst 11395 11441 11400 11460 11464
subst 11395 11400 11397 11406 11465
subst 11395 11397 10761 11440 11466
subst 11395 10761 8637 11396 11467
+ 11394 1
= 11469 11394
imp 11470 89
all 11471
imp 11472 89
s 11338
+ 11474 1
= 11475 11394
imp 11476 89
all 11477
imp 11478 89
s 10833
= 11388 11480
imp 11481 89
all 11482
imp 11483 89
+ 11480 1
= 11485 5
imp 11486 89
all 11487
imp 11488 89
imp 11489 11392
imp 11484 11490
* 2653 2805
s 11492
+ 11493 1
= 11494 17
imp 11495 89
all 11496
imp 11497 89
= 11494 5
imp 11499 89
all 11500
imp 11501 89
imp 113 11502
imp 11498 11503
all 11504
s 11336
spec 130 11506 3301
spec 11505 11393 11507
spec 11491 11393 11508
+ 11338 1
= 11510 10771
imp 11511 89
all 11512
imp 11513 89
+ 11386 1
= 11515 5
imp 11516 89
all 11517
imp 11518 89
= 11388 6
imp 11520 89
all 11521
imp 11522 89
imp 11519 11523
spec 180 11336 3301
spec 11524 10264 11525
= 10747 8637
imp 11527 89
all 11528
imp 11529 89
= 10879 260
imp 11531 89
all 11532
imp 11533 89
= 10747 267
imp 11535 89
all 11536
imp 11537 89
= 11515 3199
imp 11539 89
all 11540
imp 11541 89
imp 10785 11542
imp 11538 11543
= 10753 295
imp 11545 89
all 11546
imp 11547 89
* 2653 17
+ 11549 1
= 11550 296
imp 11551 89
all 11552
imp 11553 89
imp 113 11554
imp 11548 11555
all 11556
= 10789 117
imp 11558 89
all 11559
imp 11560 89
* 2805 17
+ 11562 1
= 11563 153
imp 11564 89
all 11565
imp 11566 89
imp 113 11567
imp 11561 11568
all 11569
all 11570
spec 162 2269 3301
spec 11571 283 11572
spec 11557 2335 11573
spec 11544 2335 11574
= 10747 5
imp 11576 89
all 11577
imp 11578 89
* 221 17
+ 2269 11580
= 1 260
+ 11581 51
= 8680 11583
+ 2335 2578
+ 11585 1
= 2414 11586
= 260 11585
imp 11587 11588
= 2409 8
= 267 5
imp 11590 11591
all 11592
spec 40 283 3301
spec 11593 11581 11594
spec 11589 51 11595
= 3073 1
= 2573 1
* 173 173
* 254 254
= 11600 1
+ 17 2269
+ 17 11602
+ 51 11603
+ 11585 51
= 1 11605
= 11605 1
+ 11603 51
+ 117 2335
+ 117 11609
+ 11610 51
= 11611 1
+ 51 11602
+ 17 11613
+ 117 238
+ 51 118
= 11615 11616
spec 8382 51 8383
spec 11617 11602 11618
+ 11602 51
+ 17 11620
+ 11609 51
+ 117 11622
= 11623 118
= 11622 1
+ 51 2269
+ 17 11626
spec 11617 2269 11618
+ 2269 51
+ 17 11629
+ 117 2383
= 11631 118
= 10879 10909
spec 15 2269 3301
spec 11633 51 11634
refl 11630
law 11636
subst 11632 11629 11626 11635 11637
+ 11609 1
+ 117 10879
= 11639 11640
spec 8420 2269 8421
spec 11641 51 11642
subst 11625 11630 11627 11638 11643
subst 11625 11627 11613 11628 11644
refl 11621
law 11646
subst 11624 11620 11613 11645 11647
+ 11610 1
+ 117 11639
= 11649 11650
spec 8420 11602 8421
spec 11651 51 11652
subst 11612 11621 11614 11648 11653
subst 11612 11614 11604 11619 11654
= 11605 2267
= 11585 1
+ 17 17
+ 2269 11658
+ 117 117
+ 2335 11660
= 11661 1
+ 2269 17
+ 17 11663
+ 2335 117
+ 117 11665
= 11666 118
spec 11633 17 11634
refl 11664
law 11669
subst 11667 11663 11602 11668 11670
+ 2335 118
= 11672 11640
+ 8637 8
+ 5 10747
= 11674 11675
all 11676
spec 34 2269 3301
spec 11677 17 11678
spec 11673 17 11679
subst 11662 11664 11603 11671 11680
= 11585 10879
= 2578 1
+ 51 51
* 11684 17
* 11684 117
= 11686 1
* 51 17
+ 11688 11688
+ 223 223
= 11690 1
+ 17 11688
+ 117 223
= 11693 118
spec 56 17 3301
refl 11692
law 11696
subst 11694 11688 17 11695 11697
+ 1 223
= 11690 11699
refl 11689
law 11701
subst 11700 11688 17 11695 11702
subst 11691 11692 11658 11698 11703
* 11684 1
+ 55 55
= 11705 11706
spec 10568 51 10569
spec 11707 17 11708
subst 11687 11689 11658 11704 11709
= 2578 1343
= 1 11684
= 11684 1
+ 51 0
s 11714
= 11715 198
add0 51
law 11717
refl 11715
law 11719
subst 11716 11714 51 11718 11720
addS 51 0
law 11722
subst 11713 11715 221 11721 11723
refl 11684
law 11725
subst 11712 11684 221 11724 11726
refl 11580
law 11728
subst 11711 221 11684 11727 11729
subst 11683 11685 11658 11710 11730
refl 11581
law 11732
subst 11682 11580 11658 11731 11733
subst 11657 11659 11603 11681 11734
refl 11583
law 11736
subst 11656 11581 11603 11735 11737
subst 11607 11608 11604 11655 11738
subst 11606 11583 11604 11739 11737
* 11197 11197
* 10309 10309
= 11742 1
+ 11197 11602
+ 10309 1
= 11745 11616
spec 10476 17 10477
spec 11746 11602 11747
* 51 11197
* 17 11197
+ 11749 11750
* 51 10309
* 117 10309
+ 11752 11753
= 11754 1
+ 11197 11750
+ 10309 11753
= 11757 11745
= 11753 1
* 17 51
+ 11760 2269
+ 10493 2335
= 11762 10909
spec 53 17 3301
refl 11761
law 11765
subst 11763 11760 17 11764 11766
* 117 238
+ 10493 391
= 11768 11769
* 132 8
+ 2248 2250
= 11771 11772
all 11773
spec 74 17 3301
spec 11774 51 11775
spec 11770 17 11776
subst 11759 11761 11602 11767 11777
refl 11756
law 11779
subst 11758 11750 11602 11778 11780
+ 1 11753
= 11754 11782
= 11752 1
+ 9820 11688
+ 9820 223
= 11786 1
+ 51 11688
+ 51 223
= 11789 238
refl 11788
law 11791
subst 11790 11688 17 11695 11792
= 11786 11699
refl 11785
law 11795
subst 11794 9820 51 9837 11796
subst 11787 11788 11197 11793 11797
spec 10549 17 10555
subst 11784 11785 11197 11798 11799
refl 11751
law 11801
subst 11783 11749 11197 11800 11802
subst 11755 11756 11744 11781 11803
spec 11213 11197 11214
subst 11743 11751 11744 11804 11805
subst 11743 11744 11604 11748 11806
* 11197 173
* 10309 254
= 11809 11211
refl 11808
law 11811
subst 11810 173 11197 11234 11812
* 1 254
= 11600 11814
refl 11599
law 11816
subst 11815 173 11197 11234 11817
subst 11601 11808 11741 11813 11818
subst 11601 11741 11604 11807 11819
subst 11601 11604 11583 11740 11820
= 2338 11600
subst 11822 173 260 11190 11817
subst 11598 11599 11583 11821 11823
= 1 2573
refl 2805
law 11826
subst 11825 2805 8680 3301 11827
subst 11597 2805 11583 11824 11828
mp 11584 11596 11829
refl 283
law 11831
subst 11582 283 11581 11830 11832
= 11581 11581
= 10879 11585
imp 11835 89
spec 11836 11580 3301
mp 11834 11837 11733
intro 11838
subst 11579 11581 283 11833 11839
mp 11534 11575 11840
spec 97 2335 3301
mp 11530 11841 11842
mp 11514 11526 11843
mp 11479 11509 11844
spec 97 11393 3301
mp 11473 11845 11846
subst 11392 11393 8637 11468 11847
subst 11335 11336 11337 11385 11848
mp 11317 11331 11849
mp 11258 11310 11850
spec 97 117 3301
mp 7946 11851 11852
subst 11251 8203 7893 11252 11853
subst 11172 11195 11173 11243 11854
subst 11172 11173 8389 11239 11855
mp 11158 11168 11856
mp 2382 3301 11857
+ 491 10264
+ 8619 10264
= 11859 11860
+ 8903 1
= 2833 11862
= 2269 8903
imp 11863 11864
= 10879 8
= 2335 5
imp 11866 11867
all 11868
spec 40 491 3301
spec 11869 8619 11870
spec 11865 10264 11871
+ 2269 10771
= 11873 1
* 1823 1823
* 283 11875
+ 491 11876
* 9188 9188
* 260 11878
+ 2269 11879
= 11880 1
* 1820 1820
+ 11882 8618
* 9242 9242
+ 11884 8902
= 11885 1
+ 8637 8618
+ 2653 8902
= 11888 1
+ 10761 8618
+ 10772 8902
= 11891 1
* 1 2873
+ 11893 10323
+ 51 11894
+ 8903 10771
= 1 11896
= 11896 1
+ 51 11893
+ 11899 10323
* 5 1222
+ 51 11901
+ 11902 1
+ 11901 1
+ 51 11904
= 11903 11905
spec 10476 11893 10477
spec 11906 10323 11907
+ 11899 10264
+ 11902 10771
= 11910 11903
refl 11909
law 11912
subst 11911 10264 10323 11435 11913
+ 1 10771
= 11896 11915
= 8903 1
+ 11893 51
+ 1 11901
= 11904 11919
spec 15 11893 3301
spec 11920 51 11921
= 8903 2267
= 8902 1
* 1 1819
* 5 2163
= 11926 59
refl 11925
law 11928
subst 11927 1819 2873 8396 11929
* 2873 1
* 1222 1
* 5 2165
= 11932 11933
spec 86 1 3301
spec 85 283 11935
spec 11934 1 11936
* 1819 1
* 2163 5
= 11939 64
refl 11938
law 11941
subst 11940 1819 2873 8396 11942
= 1 11939
spec 11028 1 11029
spec 10646 1 11945
subst 11944 11938 8618 11946 11942
subst 11924 11938 11931 11943 11947
subst 11924 11931 11925 11937 11948
subst 11924 11925 11893 11930 11949
refl 8619
law 11951
subst 11923 8618 11893 11950 11952
subst 11917 11918 11899 11922 11953
refl 11860
law 11955
subst 11916 8619 11899 11954 11956
subst 11898 11909 11900 11914 11957
subst 11898 11900 11895 11908 11958
subst 11897 11860 11895 11959 11956
+ 11397 11893
+ 51 11401
+ 11962 11901
= 11963 1
+ 10323 11893
+ 51 11965
+ 11401 11901
+ 51 11967
= 11968 238
spec 11404 11893 11405
refl 11966
law 11971
subst 11969 11965 11894 11970 11972
+ 11962 1
+ 51 11402
= 11974 11975
spec 10476 10323 10477
spec 11976 11893 11977
subst 11964 11966 11895 11973 11978
+ 11397 8618
+ 11962 8902
= 11981 11974
refl 11980
law 11983
subst 11982 8618 11893 11950 11984
+ 1 8902
= 11891 11986
refl 11890
law 11988
subst 11987 10761 11397 11439 11989
subst 11892 11980 11961 11985 11990
subst 11892 11961 11895 11979 11991
subst 11892 11895 11860 11960 11992
= 11986 11891
subst 11994 10761 8637 11396 11989
subst 11889 11890 11860 11993 11995
+ 2338 8902
= 11997 11888
= 1 9242
* 260 283
* 12000 117
* 283 132
+ 12001 12002
+ 1820 12003
+ 132 12003
= 12004 12005
+ 9242 1
= 12007 5428
= 9242 283
imp 12008 12009
* 117 295
+ 12011 2645
+ 12012 1
= 12013 8
= 12012 5
imp 12014 12015
all 12016
spec 40 1820 3301
spec 12017 132 12018
spec 12010 12003 12019
* 267 260
* 12021 132
+ 12022 12000
+ 9242 12023
= 12024 1
+ 1422 5
* 260 12026
* 283 133
+ 12027 12028
+ 10103 17
* 267 12030
* 260 623
+ 12031 12032
= 12033 1
* 260 10103
* 283 10743
+ 12035 12036
* 267 283
* 267 12038
* 260 11178
+ 12039 12040
= 12041 1
* 2805 132
+ 12043 12036
* 2573 283
+ 12045 12040
= 12046 1
* 8680 132
+ 12048 12036
* 3073 283
+ 12050 12040
= 12051 1
* 117 11271
+ 132 11244
+ 12053 12054
+ 283 12023
= 1 12056
= 12056 1
+ 12053 11244
+ 132 12059
* 132 11289
+ 12061 1
+ 283 12062
+ 12061 5428
= 12063 12064
+ 260 8
+ 5 2414
= 12066 12067
all 12068
spec 34 132 3301
spec 12069 12053 12070
spec 12065 11244 12071
= 12056 5428
= 12023 1
+ 12053 12002
+ 12061 12000
= 12076 12062
spec 8394 132 8395
refl 12075
law 12079
subst 12077 12002 11244 12078 12080
+ 1 12000
= 12023 12082
= 12022 1
* 11271 117
* 11289 132
= 12086 1
* 283 10999
* 132 267
* 260 12089
= 12090 1
* 1174 260
spec 11418 260 11419
* 1422 260
* 10103 267
= 12095 8654
refl 12094
law 12097
subst 12096 1422 1174 11411 12098
= 1 12095
spec 11429 260 11430
subst 12100 12094 12088 12101 12098
subst 12091 12094 12092 12099 12102
subst 12091 12092 12053 12093 12103
= 12040 2165
= 3203 8654
spec 66 260 3301
spec 12106 117 12107
refl 12036
law 12109
subst 12105 10743 10999 12108 12110
* 11289 1
* 260 3203
= 12112 12113
spec 11028 260 11029
spec 12114 117 12115
subst 12087 12036 12088 12111 12116
subst 12087 12088 12053 12104 12117
= 12022 10155
spec 12106 283 12107
refl 12001
law 12121
subst 12119 12000 11271 12120 12122
subst 12084 12085 12053 12118 12123
refl 12003
law 12125
subst 12083 12001 12053 12124 12126
subst 12074 12075 12059 12081 12127
refl 12005
law 12129
subst 12073 12003 12059 12128 12130
subst 12058 12060 12055 12072 12131
subst 12057 12005 12055 12132 12130
+ 12054 12053
+ 283 11271
+ 12135 12061
= 12136 1
+ 11244 12053
+ 132 12138
+ 11271 12061
+ 283 12140
= 12141 5428
+ 11271 1
+ 1 11271
= 12143 12144
spec 15 11244 3301
spec 12145 12053 12146
refl 12139
law 12148
subst 12142 12138 12059 12147 12149
+ 12135 1
+ 283 12143
= 12151 12152
+ 7564 1
= 12154 12066
all 12155
spec 23 132 3301
spec 12156 11244 12157
spec 12153 12053 12158
subst 12137 12139 12060 12150 12159
subst 12137 12060 12055 12072 12160
+ 12054 12036
+ 12135 12040
= 12163 12151
= 12040 1
subst 12165 12088 12053 12104 12111
refl 12162
law 12167
subst 12164 12036 12053 12166 12168
+ 1 12040
= 12051 12170
= 12050 1
* 10869 132
+ 51 260
* 12174 283
= 12175 1
+ 11203 12002
* 51 283
+ 12178 12000
= 12179 1
+ 132 12002
+ 283 12000
= 12182 5428
refl 12181
law 12184
subst 12183 12002 11244 12078 12185
= 12179 12082
spec 56 132 3301
refl 12177
law 12189
subst 12187 11203 132 12188 12190
subst 12180 12181 12054 12186 12191
* 12174 1
+ 55 2165
= 12193 12194
spec 10568 283 10569
spec 12195 132 12196
subst 12176 12177 12054 12192 12197
= 12050 2873
+ 1 260
= 2414 12200
spec 15 283 3301
spec 12201 51 12202
refl 12048
law 12204
subst 12199 8680 10869 12203 12205
subst 12172 12173 12054 12198 12206
refl 12049
law 12208
subst 12171 12048 12054 12207 12209
subst 12052 12162 12134 12169 12210
subst 12052 12134 12055 12161 12211
subst 12052 12055 12005 12133 12212
+ 2873 12040
= 12214 12051
subst 12215 8680 2805 11828 12209
subst 12047 12049 12005 12213 12216
* 132 2805
+ 12053 12218
= 1 12046
+ 12218 12053
* 283 2573
+ 12222 1
+ 1 12222
= 12223 12224
spec 15 12218 3301
spec 12225 12053 12226
+ 12218 12036
+ 12222 12040
= 12229 12223
refl 12228
law 12231
subst 12230 12036 12053 12166 12232
= 12046 12170
= 12045 1
* 260 3201
* 267 3932
= 12237 1
* 3201 260
* 3932 1
* 283 3203
= 12240 12241
spec 10647 260 10648
spec 12242 260 12243
* 10103 260
* 12038 267
= 12246 8654
spec 12106 132 12107
refl 12245
law 12249
subst 12247 10103 3201 12248 12250
= 1 12246
* 12038 1
* 267 1819
= 12253 12254
* 296 1
* 295 59
= 12256 12257
all 12258
spec 86 260 3301
spec 12259 132 12260
spec 12255 260 12261
subst 12252 12245 12236 12262 12250
subst 12238 12245 12239 12251 12263
subst 12238 12239 12218 12244 12264
= 12039 3203
refl 12035
law 12267
subst 12266 10103 3201 12248 12268
* 2573 1
* 267 3203
= 12270 12271
spec 12259 260 12260
spec 12272 132 12273
subst 12235 12035 12236 12269 12274
subst 12235 12236 12218 12265 12275
refl 12044
law 12277
subst 12234 12043 12218 12276 12278
subst 12047 12228 12221 12233 12279
subst 12047 12221 12219 12227 12280
subst 12220 12044 12219 12281 12278
= 12041 12170
= 12039 1
subst 12284 12236 12218 12265 12269
refl 12037
law 12286
subst 12283 12035 12218 12285 12287
subst 12042 12228 12221 12233 12288
subst 12042 12221 12219 12227 12289
subst 12042 12219 12044 12282 12290
subst 12042 12044 12005 12217 12291
+ 3203 12032
= 12293 12041
= 1 12030
refl 12026
law 12296
subst 12295 12026 10103 3301 12297
+ 12039 2165
= 12299 12041
subst 12300 10743 133 11184 12287
subst 12294 10103 12026 12298 12301
subst 12034 12037 12005 12292 12302
+ 1222 12059
+ 2873 12304
= 1 12033
+ 1222 12053
+ 2873 11244
+ 12307 12308
+ 9241 12061
+ 1222 11271
+ 12310 12311
= 12312 1
+ 2873 12059
+ 1222 12314
+ 9241 8375
+ 9241 1
+ 1222 12317
= 12316 12318
+ 12011 8
+ 12011 1
+ 5 12321
= 12320 12322
all 12323
spec 34 1222 3301
spec 12324 2873 12325
spec 12319 12059 12326
+ 12053 12308
+ 1222 12328
+ 12061 12311
+ 9241 12330
= 12331 12317
+ 12061 8375
+ 1222 12062
= 12333 12334
* 267 295
* 283 12336
+ 12337 8
+ 12337 1
+ 5 12339
= 12338 12340
all 12341
spec 34 12053 3301
spec 12342 2873 12343
spec 12335 11244 12344
refl 12329
law 12346
subst 12332 12328 12314 12345 12347
+ 12310 1
+ 9241 12062
= 12349 12350
+ 12011 5
+ 12352 1
= 12353 12320
all 12354
spec 23 1222 3301
spec 12355 12053 12356
spec 12351 12308 12357
subst 12313 12329 12315 12348 12358
subst 12313 12315 12305 12327 12359
+ 12307 12028
+ 12310 12032
= 12362 12349
= 12032 1
* 283 8389
* 260 7712
= 12366 1
+ 1819 12002
+ 2163 12000
= 12369 1
+ 2873 12002
+ 1222 12000
= 12372 8375
refl 12371
law 12374
subst 12373 12002 11244 12078 12375
= 12369 12082
refl 12368
law 12378
subst 12377 1819 2873 8396 12379
subst 12370 12371 12308 12376 12380
* 260 8
+ 2163 2165
= 12382 12383
* 267 8
+ 3199 3203
= 12385 12386
all 12387
spec 74 283 3301
spec 12388 1 12389
spec 12384 132 12390
subst 12367 12368 12308 12381 12391
= 12032 2165
refl 12028
law 12394
subst 12393 133 8389 11180 12395
subst 12364 12365 12308 12392 12396
refl 12361
law 12398
subst 12363 12028 12308 12397 12399
+ 1 12032
= 12033 12401
= 12031 1
+ 5 1174
* 260 12404
+ 17 3201
* 267 12406
= 12407 1
* 260 1174
+ 2163 12409
* 267 3201
+ 2645 12411
= 12412 1
+ 1222 12409
+ 9241 12411
= 12415 12317
= 12411 1
* 117 12000
* 132 12021
= 12419 2250
refl 12418
law 12421
subst 12420 12000 11271 12120 12422
* 10999 283
* 12089 1
* 132 3203
= 12425 12426
spec 10170 260 10171
spec 12427 283 12428
* 10743 283
* 11178 260
= 12431 1822
refl 12430
law 12433
subst 12432 10743 10999 12108 12434
= 1 12431
* 11178 1
* 267 2250
= 12437 12438
spec 12259 117 12260
spec 12439 283 12440
subst 12436 12430 12409 12441 12434
subst 12417 12430 12424 12435 12442
subst 12417 12424 12418 12429 12443
subst 12417 12418 12053 12423 12444
refl 12414
law 12446
subst 12416 12409 12053 12445 12447
+ 1 12411
= 12412 12449
spec 12106 5 12107
refl 12410
law 12452
subst 12450 2163 1222 12451 12453
subst 12413 12414 12307 12448 12454
* 267 25
+ 2645 3203
= 12456 12457
* 295 8
* 295 1
+ 296 12460
= 12459 12461
all 12462
spec 74 260 3301
spec 12463 5 12464
spec 12458 1174 12465
subst 12408 12410 12307 12455 12466
= 12031 3203
= 12030 1
+ 1174 5
+ 3201 1
+ 1 3201
= 12471 12472
spec 15 1174 3301
spec 12473 5 12474
= 12030 42
subst 12476 1422 1174 11411 12297
subst 12469 12470 12404 12475 12477
refl 12027
law 12479
subst 12468 12026 12404 12478 12480
subst 12403 12405 12307 12467 12481
refl 12029
law 12483
subst 12402 12027 12307 12482 12484
subst 12034 12361 12309 12400 12485
subst 12034 12309 12305 12360 12486
subst 12306 12029 12305 12487 12484
+ 2873 1222
+ 12489 12059
+ 1222 9241
+ 12491 1
= 12492 12318
+ 9241 5
+ 12494 1
+ 9241 8
= 12495 12496
all 12497
spec 23 2873 3301
spec 12498 1222 12499
spec 12493 12059 12500
+ 12489 12003
+ 12491 12023
= 12503 12492
refl 12502
law 12505
subst 12504 12003 12059 12128 12506
+ 1 12023
= 12024 12508
= 9242 1
+ 1222 2873
+ 1 9241
= 12317 12512
spec 15 1222 3301
spec 12513 2873 12514
= 9242 12317
refl 1820
law 12517
subst 12516 1819 2873 8396 12518
subst 12510 12511 12489 12515 12519
refl 12004
law 12521
subst 12509 1820 12489 12520 12522
subst 12025 12502 12490 12507 12523
subst 12025 12490 12305 12501 12524
subst 12025 12305 12029 12488 12525
subst 12025 12029 12005 12303 12526
mp 12006 12020 12527
subst 11999 1820 132 12528 12518
refl 11887
law 12530
subst 11998 132 1820 12529 12531
subst 11886 11887 11860 11996 12532
= 1 11885
* 2805 491
* 12000 5
* 12536 1
* 221 12537
+ 12535 12538
* 2653 2338
+ 12539 12540
+ 12541 8618
* 2573 2269
* 12021 17
* 12544 5
* 221 12545
+ 12543 12546
+ 12547 12535
+ 12548 8902
= 12549 1
+ 491 9955
+ 12551 12538
* 283 2805
* 12553 2338
+ 12552 12554
* 260 2269
+ 2269 12556
+ 12557 12546
* 260 2573
* 12559 491
+ 12558 12560
= 12561 1
* 1 12553
* 1 12563
* 5 11271
* 1 12565
* 5 1100
+ 491 12567
+ 12566 12568
+ 12566 12569
+ 12564 12570
= 1 11880
+ 12566 12567
+ 12566 12573
+ 12564 12574
+ 491 12575
* 5 12559
* 5 12577
* 17 11289
* 5 12579
* 17 8436
+ 12580 12581
+ 12580 12582
+ 12578 12583
+ 2269 12584
= 12585 1
+ 491 12574
+ 12564 12587
+ 2269 12583
+ 12578 12589
+ 12578 1
= 12590 12591
= 12589 1
+ 491 12573
+ 12566 12594
+ 2269 12582
+ 12580 12596
+ 12580 1
= 12597 12598
+ 2269 12598
+ 12580 2833
= 12600 12601
+ 2335 8
+ 5 10879
= 12603 12604
all 12605
spec 34 491 3301
spec 12606 12566 12607
spec 12602 12567 12608
refl 12595
law 12610
subst 12599 12594 12569 12609 12611
spec 12602 12573 12608
subst 12593 12595 12570 12612 12613
refl 12588
law 12615
subst 12592 12587 12570 12614 12616
+ 2269 12591
+ 12578 2833
= 12618 12619
spec 12606 12564 12607
spec 12620 12574 12621
subst 12586 12588 12571 12617 12622
= 11880 2833
= 11879 1
* 1 2805
* 1 12626
* 1 1222
+ 12628 491
+ 12628 12629
+ 12627 12630
* 283 12631
* 5 2573
* 5 12633
* 5 9241
+ 12635 2269
+ 12635 12636
+ 12634 12637
* 260 12638
= 12639 1
* 283 12627
* 283 12630
+ 12641 12642
* 260 12634
* 260 12637
+ 12644 12645
= 12646 1
+ 12564 12642
+ 12578 12645
= 12649 12591
= 12645 1
* 283 12628
* 283 12629
+ 12652 12653
* 260 12635
* 260 12636
+ 12655 12656
= 12657 1
+ 12566 12653
+ 12580 12656
= 12660 12598
= 12656 1
+ 12652 9955
+ 12655 12556
= 12664 1
+ 12566 9955
+ 12580 12556
= 12667 12598
= 12556 1
* 5 2090
* 17 8336
= 12671 70
refl 12670
law 12673
subst 12672 2090 1100 8467 12674
* 1100 5
* 8436 1
* 17 2165
= 12677 12678
spec 10149 283 10150
spec 12679 5 12680
* 2090 5
* 8336 17
= 12683 10210
refl 12682
law 12685
subst 12684 2090 1100 8467 12686
= 1 12683
* 8336 1
* 260 70
= 12689 12690
spec 11028 5 11029
spec 12691 5 12692
subst 12688 12682 9955 12693 12686
subst 12669 12682 12676 12687 12694
subst 12669 12676 12670 12681 12695
subst 12669 12670 12567 12675 12696
refl 12666
law 12698
subst 12668 9955 12567 12697 12699
+ 1 12556
= 12664 12701
= 12655 1
* 283 1222
* 1 12704
* 260 9241
* 5 12706
= 12707 59
= 12706 1
* 1100 260
spec 12679 260 12680
* 2090 260
* 8336 267
= 12713 8654
refl 12712
law 12715
subst 12714 2090 1100 8467 12716
= 1 12713
spec 12691 260 12692
subst 12718 12712 12704 12719 12716
subst 12709 12712 12710 12717 12720
subst 12709 12710 12565 12711 12721
refl 12705
law 12723
subst 12708 12704 12565 12722 12724
* 2873 1222
spec 11934 1222 11936
* 1819 1222
* 2163 9241
* 1 9241
= 12729 12730
refl 12728
law 12732
subst 12731 1819 2873 8396 12733
= 1 12729
spec 10646 1222 11945
subst 12735 12728 12652 12736 12733
subst 12703 12728 12726 12734 12737
subst 12703 12726 12705 12727 12738
subst 12703 12705 12566 12725 12739
refl 12663
law 12741
subst 12702 12652 12566 12740 12742
subst 12665 12666 12573 12700 12743
+ 12635 1
* 260 12745
+ 12655 2165
= 12746 12747
spec 12388 12628 12389
spec 12748 491 12749
subst 12662 12663 12573 12744 12750
refl 12659
law 12752
subst 12661 12653 12573 12751 12753
+ 1 12656
= 12657 12755
refl 12654
law 12757
subst 12756 12652 12566 12740 12758
subst 12658 12659 12574 12754 12759
spec 12748 12629 12749
subst 12651 12654 12574 12760 12761
refl 12648
law 12763
subst 12650 12642 12574 12762 12764
+ 1 12645
= 12646 12766
= 12644 1
* 283 12626
* 1 12769
* 260 12633
* 5 12771
= 12772 59
= 12771 1
* 2873 2805
spec 11934 2805 11936
* 1819 2805
* 2163 2573
* 1 2573
= 12778 12779
refl 12777
law 12781
subst 12780 1819 2873 8396 12782
= 1 12778
spec 10646 2805 11945
subst 12784 12777 12769 12785 12782
subst 12774 12777 12775 12783 12786
subst 12774 12775 12563 12776 12787
refl 12770
law 12789
subst 12773 12769 12563 12788 12790
* 2873 12626
spec 11934 12626 11936
* 1819 12626
* 2163 12633
* 1 12633
= 12795 12796
refl 12794
law 12798
subst 12797 1819 2873 8396 12799
= 1 12795
spec 10646 12626 11945
subst 12801 12794 12641 12802 12799
subst 12768 12794 12792 12800 12803
subst 12768 12792 12770 12793 12804
subst 12768 12770 12564 12791 12805
refl 12643
law 12807
subst 12767 12641 12564 12806 12808
subst 12647 12648 12575 12765 12809
+ 12634 1
* 260 12811
+ 12644 2165
= 12812 12813
spec 12388 12627 12389
spec 12814 12630 12815
subst 12640 12643 12575 12810 12816
= 11879 2165
= 11878 1
+ 1822 5
* 12820 12820
+ 1136 17
* 12822 12822
= 12823 1
+ 12627 12628
+ 12825 12629
+ 12634 12635
+ 12827 1
+ 12634 12745
= 12828 12829
* 17 2671
* 17 12831
+ 12832 5
+ 12833 1
+ 12832 8
= 12834 12835
all 12836
spec 23 12627 3301
spec 12837 12628 12838
spec 12830 12629 12839
* 1822 12820
* 5 12820
+ 12841 12842
* 1136 12822
* 17 12822
+ 12844 12845
= 12846 1
+ 12825 12842
+ 12827 12845
= 12849 12828
= 12845 1
* 5 1822
+ 12852 491
* 17 1136
+ 12854 2269
+ 1 2269
= 12855 12856
= 12854 1
* 64 260
* 5 17
* 12860 1
* 5 70
= 12861 12862
spec 85 5 11935
spec 12863 260 12864
* 59 260
* 69 267
= 12867 8654
= 70 10210
spec 66 5 3301
spec 12869 1 12870
refl 12866
law 12872
subst 12868 59 64 12871 12873
= 1 12867
spec 10149 1 10150
spec 84 260 12876
subst 12875 12866 12852 12877 12873
subst 12858 12866 12859 12874 12878
subst 12858 12859 12628 12865 12879
refl 12853
law 12881
subst 12857 12852 12628 12880 12882
+ 1136 1
* 17 12884
+ 12854 70
= 12885 12886
* 117 8
+ 153 391
= 12888 12889
all 12890
spec 74 5 3301
spec 12891 1822 12892
spec 12887 5 12893
subst 12851 12853 12629 12883 12894
refl 12848
law 12896
subst 12850 12842 12629 12895 12897
+ 1 12845
= 12846 12899
= 12844 1
* 1822 1822
* 1822 5
+ 12902 12903
* 1136 1136
* 1136 17
+ 12905 12906
= 12907 1
+ 12627 12903
+ 12634 12906
= 12910 12811
= 12906 1
* 1 2163
* 5 2645
= 12914 59
refl 12913
law 12916
subst 12915 2163 1222 12451 12917
* 1136 1
* 5 3203
= 12919 12920
spec 85 260 11935
spec 12921 5 12922
subst 12912 12913 12628 12918 12923
refl 12909
law 12925
subst 12911 12903 12628 12924 12926
+ 1 12906
= 12907 12928
= 12905 1
* 260 1822
* 1 12931
* 267 1136
* 5 12933
= 12934 59
= 12933 1
* 1822 260
spec 12921 260 12922
* 2165 260
* 3199 267
= 12940 8654
spec 12106 1 12107
refl 12939
law 12943
subst 12941 2165 1822 12942 12944
= 1 12940
spec 12259 1 12260
spec 11027 260 12947
subst 12946 12939 12931 12948 12944
subst 12936 12939 12937 12945 12949
subst 12936 12937 12626 12938 12950
refl 12932
law 12952
subst 12935 12931 12626 12951 12953
spec 12921 1822 12922
subst 12930 12932 12627 12954 12955
refl 12904
law 12957
subst 12929 12902 12627 12956 12958
subst 12908 12909 12825 12927 12959
* 1136 12884
+ 12905 12919
= 12961 12962
* 17 295
* 12964 8
* 12964 5
* 12964 1
+ 12966 12967
= 12965 12968
all 12969
spec 74 1822 3301
spec 12970 1822 12971
spec 12963 5 12972
subst 12901 12904 12825 12960 12973
refl 12843
law 12975
subst 12900 12841 12825 12974 12976
subst 12847 12848 12826 12898 12977
* 12822 1
+ 12919 70
= 12979 12980
+ 12964 5
* 12982 1
+ 12967 59
= 12983 12984
all 12985
spec 80 1822 3301
spec 12986 5 12987
spec 12981 12820 12988
subst 12824 12843 12826 12978 12989
subst 12824 12826 12631 12840 12990
* 12820 1823
* 12822 9188
= 12993 12979
spec 15 5 3301
spec 7745 1822 12995
refl 12992
law 12997
subst 12994 1823 12820 12996 12998
* 1 9188
= 11878 13000
refl 11875
law 13002
subst 13001 1823 12820 12996 13003
subst 12819 12992 12821 12999 13004
subst 12819 12821 12631 12991 13005
refl 11876
law 13007
subst 12818 11875 12631 13006 13008
subst 12625 12632 12575 12817 13009
refl 11877
law 13011
subst 12624 11876 12575 13010 13012
subst 11881 12576 12571 12623 13013
subst 12572 11877 12571 13014 13012
+ 12570 12564
+ 2269 12581
+ 12580 13017
+ 12580 13018
+ 13019 12578
= 13020 1
+ 12564 12569
+ 12566 13022
+ 12580 12591
+ 12578 12598
= 13024 13025
* 117 12336
* 17 13027
+ 13028 8
+ 13028 1
+ 5 13030
= 13029 13031
all 13032
spec 34 12566 3301
spec 13033 12564 13034
spec 13026 12569 13035
+ 12569 12564
+ 12566 13037
+ 13018 12578
+ 12580 13039
= 13040 12598
= 13039 1
+ 12564 12568
+ 12566 13043
spec 13026 12568 13035
+ 12568 12564
+ 12566 13046
+ 13017 12578
+ 12580 13048
= 13049 12598
= 13048 1
+ 12564 12567
+ 491 13052
spec 12620 12567 12621
+ 12567 12564
+ 491 13055
+ 12581 12578
+ 2269 13057
= 13058 2833
+ 12581 1
+ 1 12581
= 13060 13061
spec 15 12567 3301
spec 13062 12564 13063
refl 13056
law 13065
subst 13059 13055 13052 13064 13066
+ 13017 1
+ 2269 13060
= 13068 13069
+ 2335 5
+ 13071 1
= 13072 12603
all 13073
spec 23 491 3301
spec 13074 12567 13075
spec 13070 12564 13076
subst 13051 13056 13053 13067 13077
subst 13051 13053 13043 13054 13078
refl 13047
law 13080
subst 13050 13046 13043 13079 13081
+ 13018 1
+ 12580 13068
= 13083 13084
+ 13028 5
+ 13086 1
= 13087 13029
all 13088
spec 23 12566 3301
spec 13089 12568 13090
spec 13085 12564 13091
subst 13042 13047 13044 13082 13092
subst 13042 13044 13022 13045 13093
refl 13038
law 13095
subst 13041 13037 13022 13094 13096
+ 13019 1
+ 12580 13083
= 13098 13099
spec 13089 12569 13090
spec 13100 12564 13101
subst 13021 13038 13023 13097 13102
subst 13021 13023 12571 13036 13103
+ 12570 12554
+ 13019 12560
= 13106 13098
= 12560 1
* 2805 2338
* 283 13109
* 2573 491
* 260 13111
= 13112 2165
= 13111 1
* 1 1822
* 260 13115
* 5 1136
* 267 13117
= 13118 1
* 2165 1822
* 3199 1136
* 1 1136
= 13121 13122
refl 13120
law 13124
subst 13123 2165 1822 12942 13125
= 1 13121
spec 11027 1822 12947
subst 13127 13120 13116 13128 13125
subst 13119 13120 12902 13126 13129
subst 13119 12902 12932 12955 13130
subst 13119 12932 12627 12954 13131
* 260 8649
* 267 8937
= 13134 3203
= 8937 1
* 1 2165
* 5 3199
= 13138 59
refl 13137
law 13140
subst 13139 2165 1822 12942 13141
* 1822 1
spec 12921 1 12922
* 2165 1
* 3199 5
= 13146 64
refl 13145
law 13148
subst 13147 2165 1822 12942 13149
= 1 13146
spec 11027 1 12947
subst 13151 13145 8649 13152 13149
subst 13136 13145 13143 13150 13153
subst 13136 13143 13137 13144 13154
subst 13136 13137 13115 13142 13155
refl 13133
law 13157
subst 13135 8649 13115 13156 13158
spec 12272 2338 12273
subst 13114 13133 13116 13159 13160
subst 13114 13116 12627 13132 13161
refl 13110
law 13163
subst 13113 13109 12627 13162 13164
* 12559 1
* 260 12270
= 13166 13167
spec 11028 2805 11029
spec 13168 2338 13169
subst 13108 13110 12641 13165 13170
subst 13108 12641 12564 12806 13171
refl 13105
law 13173
subst 13107 12554 12564 13172 13174
+ 1 12560
= 12561 13176
= 12558 1
+ 12566 12566
+ 12568 13179
+ 12580 12580
+ 13017 13181
= 13182 1
+ 12567 13179
+ 491 13184
+ 12581 13181
+ 2269 13186
= 13187 2833
= 13186 1
+ 12567 12566
+ 12566 13190
+ 12581 12580
+ 12580 13192
= 13193 12598
spec 13062 12566 13063
refl 13191
law 13196
subst 13194 13190 12573 13195 13197
+ 12581 12598
+ 12580 13060
= 13199 13200
* 117 267
* 117 13202
+ 13203 8
+ 13203 1
+ 5 13205
= 13204 13206
all 13207
spec 34 12567 3301
spec 13208 12566 13209
spec 13201 12566 13210
subst 13189 13191 12574 13198 13211
refl 13185
law 13213
subst 13188 13184 12574 13212 13214
spec 13070 13179 13076
subst 13183 13185 12587 13215 13216
subst 13183 12587 12570 12614 13217
+ 12568 12538
+ 13017 12546
= 13220 13068
= 12546 1
* 11684 12566
* 11684 12580
= 13224 1
* 51 12566
+ 13226 13226
* 51 12580
+ 13228 13228
= 13229 1
+ 12566 13226
+ 12580 13228
= 13232 12598
spec 56 12566 3301
refl 13231
law 13235
subst 13233 13226 12566 13234 13236
+ 1 13228
= 13229 13238
refl 13227
law 13240
subst 13239 13226 12566 13234 13241
subst 13230 13231 13179 13237 13242
spec 11707 12566 11708
subst 13225 13227 13179 13243 13244
* 11684 12537
* 11684 12545
= 13247 11705
= 12545 1
* 12565 1
* 12579 5
= 13251 1
* 1 11271
* 5 13253
* 5 11289
* 17 13255
= 13256 1
* 64 11271
spec 12863 11271 12864
* 59 11271
* 69 11289
* 1 11289
= 13261 13262
refl 13260
law 13264
subst 13263 59 64 12871 13265
= 1 13261
spec 84 11271 12876
subst 13267 13260 13254 13268 13265
subst 13257 13260 13258 13266 13269
subst 13257 13258 12566 13259 13270
* 11271 1
* 5 13272
* 11289 5
* 17 13274
= 13275 70
= 13274 1
* 283 1822
* 260 1136
= 13279 1
* 2873 260
spec 11934 260 11936
* 1819 260
* 2163 267
= 13284 8654
refl 13283
law 13286
subst 13285 1819 2873 8396 13287
= 1 13284
spec 10646 260 11945
subst 13289 13283 13278 13290 13287
subst 13280 13283 13281 13288 13291
subst 13280 13281 13253 13282 13292
* 283 2165
* 260 3199
= 13295 2165
refl 13294
law 13297
subst 13296 2165 1822 12942 13298
spec 12114 1 12115
subst 13277 13294 13278 13299 13300
subst 13277 13278 13253 13293 13301
refl 13273
law 13303
subst 13276 13272 13253 13302 13304
* 12579 1
* 17 12112
= 13306 13307
spec 10149 11271 10150
spec 13308 1 13309
subst 13252 13273 13254 13305 13310
subst 13252 13254 12566 13271 13311
= 12545 64
= 12544 1
* 11271 5
* 11289 17
= 13316 1
* 283 2163
* 260 2645
= 13319 2165
refl 13318
law 13321
subst 13320 2163 1222 12451 13322
spec 12114 5 12115
subst 13317 13318 12704 13323 13324
subst 13317 12704 12565 12722 13325
= 12544 10210
refl 12536
law 13328
subst 13327 12000 11271 12120 13329
subst 13314 13315 12565 13326 13330
refl 12537
law 13332
subst 13313 12536 12565 13331 13333
subst 13249 13250 12566 13312 13334
refl 13246
law 13336
subst 13248 12537 12566 13335 13337
* 1 12545
= 12546 13339
refl 12538
law 13341
subst 13340 221 11684 11727 13342
subst 13222 13246 13223 13338 13343
subst 13222 13223 13179 13245 13344
refl 13219
law 13346
subst 13221 12538 13179 13345 13347
+ 1 12546
= 12558 13349
= 12557 2833
refl 12551
law 13352
subst 13351 9955 12567 12697 13353
refl 12552
law 13355
subst 13350 12551 12568 13354 13356
subst 13178 13219 13180 13348 13357
subst 13178 13180 12570 13218 13358
refl 12555
law 13360
subst 13177 12552 12570 13359 13361
subst 12562 13105 13016 13175 13362
subst 12562 13016 12571 13104 13363
subst 12562 12571 11877 13015 13364
* 1 2269
+ 13366 12546
+ 13367 12535
+ 13368 8902
* 2165 491
+ 12558 13370
= 13369 13371
* 3073 2269
+ 13373 12546
+ 13374 12535
+ 13375 8902
= 13376 1
* 1 2653
* 1 13378
+ 13379 12570
+ 11893 13380
* 283 8680
* 13382 2338
+ 12552 13383
* 260 3073
* 13385 491
+ 12558 13386
= 1 13387
= 13387 1
+ 11893 13379
+ 12570 13390
* 5 2805
* 5 13392
+ 11901 13393
+ 13019 13394
= 13395 1
+ 13379 12569
+ 11893 13397
+ 12566 13398
+ 13393 13018
+ 11901 13400
+ 12580 13401
= 13402 1
+ 12566 13397
+ 11893 13404
+ 12580 13400
+ 11901 13406
= 13407 11904
+ 13393 1
+ 12580 13409
+ 13393 12598
= 13410 13411
spec 13033 13379 13034
spec 13412 12569 13413
refl 13405
law 13415
subst 13408 13404 13380 13414 13416
+ 12580 11904
+ 11901 12598
= 13418 13419
spec 13033 11893 13034
spec 13420 13397 13421
subst 13403 13405 13381 13417 13422
+ 12569 13390
+ 12566 13424
+ 13018 13394
+ 12580 13426
= 13427 12598
= 13426 1
+ 13379 12568
+ 11893 13430
+ 12566 13431
+ 13393 13017
+ 11901 13433
+ 12580 13434
= 13435 1
+ 12566 13430
+ 11893 13437
+ 12580 13433
+ 11901 13439
= 13440 11904
spec 13412 12568 13413
refl 13438
law 13443
subst 13441 13437 13397 13442 13444
spec 13420 13430 13421
subst 13436 13438 13398 13445 13446
+ 12568 13390
+ 12566 13448
+ 13017 13394
+ 12580 13450
= 13451 12598
= 13450 1
+ 13379 12567
+ 11893 13454
+ 491 13455
+ 13393 12581
+ 11901 13457
+ 2269 13458
= 13459 1
+ 491 13454
+ 11893 13461
+ 2269 13457
+ 11901 13463
= 13464 11904
+ 2269 13409
+ 13393 2833
= 13466 13467
spec 12606 13379 12607
spec 13468 12567 13469
refl 13462
law 13471
subst 13465 13461 13430 13470 13472
+ 2269 11904
+ 11901 2833
= 13474 13475
spec 12606 11893 12607
spec 13476 13454 13477
subst 13460 13462 13431 13473 13478
+ 12567 13390
+ 491 13480
+ 12581 13394
+ 2269 13482
= 13483 2833
= 13482 1
+ 12567 13379
+ 11893 13486
+ 12581 13393
+ 11901 13488
= 13489 11904
spec 13062 13379 13063
refl 13487
law 13492
subst 13490 13486 13454 13491 13493
+ 12581 11904
+ 11901 13060
= 13495 13496
spec 13208 11893 13209
spec 13497 13379 13498
subst 13485 13487 13455 13494 13499
refl 13481
law 13501
subst 13484 13480 13455 13500 13502
spec 13070 13390 13076
subst 13453 13481 13456 13503 13504
subst 13453 13456 13431 13479 13505
refl 13449
law 13507
subst 13452 13448 13431 13506 13508
spec 13085 13390 13091
subst 13429 13449 13432 13509 13510
subst 13429 13432 13398 13447 13511
refl 13425
law 13513
subst 13428 13424 13398 13512 13514
spec 13100 13390 13101
subst 13396 13425 13399 13515 13516
subst 13396 13399 13381 13423 13517
+ 12570 13383
+ 13019 13386
= 13520 13098
= 13386 1
+ 283 2653
* 13523 2338
+ 260 2805
* 13525 491
= 13526 1
+ 8618 12540
+ 8902 12535
= 13529 1
+ 11893 12540
+ 11901 12535
= 13532 11904
= 12535 1
* 283 11893
* 260 11901
= 13536 1
* 283 2873
* 1 13538
* 260 1222
* 5 13540
= 13541 59
= 13540 1
* 2873 283
spec 11934 283 11936
* 1819 283
* 2163 260
= 13547 1822
refl 13546
law 13549
subst 13548 1819 2873 8396 13550
= 1 13547
spec 10646 283 11945
subst 13552 13546 13538 13553 13550
subst 13543 13546 13544 13551 13554
subst 13543 13544 13378 13545 13555
refl 13539
law 13557
subst 13542 13538 13378 13556 13558
* 2873 2873
spec 11934 2873 11936
* 1819 2873
* 2163 1222
= 13563 12628
refl 13562
law 13565
subst 13564 1819 2873 8396 13566
= 1 13563
spec 10646 2873 11945
subst 13568 13562 13535 13569 13566
subst 13537 13562 13560 13567 13570
subst 13537 13560 13539 13561 13571
subst 13537 13539 13379 13559 13572
* 283 8618
* 260 8902
= 13575 2165
refl 13574
law 13577
subst 13576 8618 11893 11950 13578
spec 11103 2338 11104
subst 13534 13574 13535 13579 13580
subst 13534 13535 13379 13573 13581
refl 13531
law 13583
subst 13533 12540 13379 13582 13584
+ 1 12535
= 13529 13586
refl 13528
law 13588
subst 13587 8618 11893 11950 13589
subst 13530 13531 13390 13585 13590
* 13525 1
+ 2165 11101
= 13592 13593
* 11281 1
+ 3203 59
= 13595 13596
all 13597
spec 80 283 3301
spec 13598 2653 13599
spec 13594 2338 13600
subst 13527 13528 13390 13591 13601
* 1 491
= 13386 13603
= 13385 1
* 283 10869
* 260 12174
= 13607 1
* 283 51
+ 13609 2653
* 260 51
+ 13611 2805
+ 1 2805
= 13612 13613
spec 53 283 3301
refl 13610
law 13616
subst 13614 13609 283 13615 13617
* 260 238
+ 13611 2165
= 13619 13620
spec 12388 51 12389
spec 13621 283 13622
subst 13608 13610 13523 13618 13623
= 13385 2165
refl 13382
law 13626
subst 13625 8680 10869 12203 13627
subst 13605 13606 13523 13624 13628
refl 13383
law 13630
subst 13604 13382 13523 13629 13631
subst 13522 13524 13390 13602 13632
refl 13519
law 13634
subst 13521 13383 13390 13633 13635
+ 1 13386
= 13387 13637
refl 13384
law 13639
subst 13638 12552 12570 13359 13640
subst 13389 13519 13391 13636 13641
subst 13389 13391 13381 13518 13642
subst 13388 13384 13381 13643 13640
+ 13380 11893
+ 13393 13019
+ 13646 11901
= 13647 1
+ 11893 12570
+ 13379 13649
+ 13393 11904
+ 11901 13409
= 13651 13652
* 17 2573
* 17 13654
+ 13655 8
+ 13655 1
+ 5 13657
= 13656 13658
all 13659
spec 34 13379 3301
spec 13660 11893 13661
spec 13653 12570 13662
+ 12570 11893
+ 13379 13664
+ 13019 11901
+ 13393 13666
= 13667 13409
= 13666 1
+ 11893 12569
+ 12566 13670
spec 13420 12569 13421
+ 12569 11893
+ 12566 13673
+ 13018 11901
+ 12580 13675
= 13676 12598
= 13675 1
+ 11893 12568
+ 12566 13679
spec 13420 12568 13421
+ 12568 11893
+ 12566 13682
+ 13017 11901
+ 12580 13684
= 13685 12598
= 13684 1
+ 11893 12567
+ 491 13688
spec 13476 12567 13477
+ 12567 11893
+ 491 13691
+ 12581 11901
+ 2269 13693
= 13694 2833
spec 13062 11893 13063
refl 13692
law 13697
subst 13695 13691 13688 13696 13698
spec 13070 11893 13076
subst 13687 13692 13689 13699 13700
subst 13687 13689 13679 13690 13701
refl 13683
law 13703
subst 13686 13682 13679 13702 13704
spec 13085 11893 13091
subst 13678 13683 13680 13705 13706
subst 13678 13680 13670 13681 13707
refl 13674
law 13709
subst 13677 13673 13670 13708 13710
spec 13100 11893 13101
subst 13669 13674 13671 13711 13712
subst 13669 13671 13649 13672 13713
refl 13665
law 13715
subst 13668 13664 13649 13714 13716
+ 13646 1
+ 13393 13098
= 13718 13719
+ 13655 5
+ 13721 1
= 13722 13656
all 13723
spec 23 13379 3301
spec 13724 12570 13725
spec 13720 11893 13726
subst 13648 13665 13650 13717 13727
subst 13648 13650 13381 13663 13728
+ 13380 8618
+ 13646 8902
= 13731 13718
refl 13730
law 13733
subst 13732 8618 11893 11950 13734
= 13376 11986
* 8680 491
+ 13737 12538
+ 13738 12540
= 13375 1
+ 12570 13379
+ 13019 13393
= 13742 1
+ 12569 13379
+ 12566 13744
+ 13018 13393
+ 12580 13746
= 13747 12598
= 13746 1
+ 12568 13379
+ 12566 13750
+ 13017 13393
+ 12580 13752
= 13753 12598
= 13752 1
+ 491 13486
+ 2269 13488
= 13757 2833
refl 13756
law 13759
subst 13758 13486 13454 13491 13760
spec 13070 13379 13076
subst 13755 13756 13461 13761 13762
subst 13755 13461 13430 13470 13763
refl 13751
law 13765
subst 13754 13750 13430 13764 13766
spec 13085 13379 13091
subst 13749 13751 13437 13767 13768
subst 13749 13437 13397 13442 13769
refl 13745
law 13771
subst 13748 13744 13397 13770 13772
spec 13100 13379 13101
subst 13743 13745 13404 13773 13774
subst 13743 13404 13380 13414 13775
+ 12570 12540
+ 13019 12535
= 13778 13098
refl 13777
law 13780
subst 13779 12540 13379 13582 13781
= 13375 13586
= 13374 1
= 13374 13349
= 13373 1
* 10869 491
* 12174 2269
= 13788 1
* 51 491
+ 13790 9955
+ 10872 12556
= 13792 1
= 13792 12701
spec 56 491 3301
refl 13791
law 13796
subst 13794 13790 491 13795 13797
subst 13793 12551 12568 13354 13798
spec 12195 491 12196
subst 13789 13791 12568 13799 13800
= 13373 13366
refl 13737
law 13803
subst 13802 8680 10869 12203 13804
subst 13786 13787 12568 13801 13805
refl 13738
law 13807
subst 13785 13737 12568 13806 13808
subst 13784 13219 13180 13348 13809
subst 13784 13180 12570 13218 13810
refl 13739
law 13812
subst 13783 13738 12570 13811 13813
subst 13740 13777 13741 13782 13814
subst 13740 13741 13380 13776 13815
+ 13739 8618
refl 13817
law 13818
subst 13736 13739 13380 13816 13819
subst 13377 13730 13645 13735 13820
subst 13377 13645 13381 13729 13821
subst 13377 13381 13384 13644 13822
subst 13372 8680 2805 11828 13823
subst 12550 12555 11877 13365 13824
+ 12566 13393
+ 12566 13826
+ 13379 13827
+ 11893 13828
= 1 12549
+ 13828 11893
+ 12580 13655
+ 12580 13832
+ 13393 13833
+ 13834 11901
= 13835 1
+ 11893 13827
+ 13379 13837
spec 13653 13827 13662
+ 13827 11893
+ 13379 13840
+ 13833 11901
+ 13393 13842
= 13843 13409
= 13842 1
+ 11893 13826
+ 12566 13846
spec 13420 13826 13421
+ 13826 11893
+ 12566 13849
+ 13832 11901
+ 12580 13851
= 13852 12598
= 13851 1
+ 11893 13393
+ 12566 13855
spec 13420 13393 13421
+ 13393 11893
+ 12566 13858
+ 13655 11901
+ 12580 13860
= 13861 12598
+ 1 13655
= 13657 13863
spec 15 13393 3301
spec 13864 11893 13865
refl 13859
law 13867
subst 13862 13858 13855 13866 13868
+ 13832 1
+ 12580 13657
= 13870 13871
spec 13089 13393 13090
spec 13872 11893 13873
subst 13854 13859 13856 13869 13874
subst 13854 13856 13846 13857 13875
refl 13850
law 13877
subst 13853 13849 13846 13876 13878
+ 13833 1
+ 12580 13870
= 13880 13881
spec 13089 13826 13090
spec 13882 11893 13883
subst 13845 13850 13847 13879 13884
subst 13845 13847 13837 13848 13885
refl 13841
law 13887
subst 13844 13840 13837 13886 13888
+ 13834 1
+ 13393 13880
= 13890 13891
spec 13724 13827 13725
spec 13892 11893 13893
subst 13836 13841 13838 13889 13894
subst 13836 13838 13829 13839 13895
+ 13828 8618
+ 13834 8902
= 13898 13890
refl 13897
law 13900
subst 13899 8618 11893 11950 13901
= 12549 11986
= 12548 1
+ 13827 13379
+ 13833 13393
= 13906 1
+ 13379 13826
+ 12566 13908
spec 13412 13826 13413
+ 13826 13379
+ 12566 13911
+ 13832 13393
+ 12580 13913
= 13914 12598
= 13913 1
+ 13379 13393
+ 12566 13917
spec 13412 13393 13413
+ 13393 13379
+ 12566 13920
+ 13655 13393
+ 12580 13922
= 13923 12598
spec 13864 13379 13865
refl 13921
law 13926
subst 13924 13920 13917 13925 13927
spec 13872 13379 13873
subst 13916 13921 13918 13928 13929
subst 13916 13918 13908 13919 13930
refl 13912
law 13932
subst 13915 13911 13908 13931 13933
spec 13882 13379 13883
subst 13907 13912 13909 13934 13935
subst 13907 13909 13828 13910 13936
+ 13827 12540
+ 13833 12535
= 13939 13880
refl 13938
law 13941
subst 13940 12540 13379 13582 13942
= 12548 13586
= 12547 1
+ 13393 13179
+ 13655 13181
= 13947 1
+ 13393 12566
+ 12566 13949
+ 13655 12580
+ 12580 13951
= 13952 12598
spec 13864 12566 13865
refl 13950
law 13955
subst 13953 13949 13826 13954 13956
+ 13655 12598
= 13958 13871
* 117 2671
* 117 13960
+ 13961 8
+ 13961 1
+ 5 13963
= 13962 13964
all 13965
spec 34 13393 3301
spec 13966 12566 13967
spec 13959 12566 13968
subst 13948 13950 13827 13957 13969
+ 13393 12538
+ 13655 12546
= 13972 13657
refl 13971
law 13974
subst 13973 12538 13179 13345 13975
= 12547 13349
= 12543 1
* 17 9241
* 267 13979
= 13980 1
* 267 9241
* 17 13982
= 13983 70
= 13982 1
* 1222 260
* 9241 1
* 17 3203
= 13987 13988
spec 10149 260 10150
spec 13989 260 13990
* 2645 267
= 13992 8654
refl 13547
law 13994
subst 13993 2163 1222 12451 13995
= 1 13992
* 2645 1
* 267 70
= 13998 13999
spec 12259 5 12260
spec 14000 260 14001
subst 13997 13547 13540 14002 13995
subst 13985 13547 13986 13996 14003
subst 13985 13986 13392 13991 14004
refl 13541
law 14006
subst 13984 13540 13392 14005 14007
* 1222 1222
spec 13989 1222 13990
* 2645 9241
= 14011 12730
refl 13563
law 14013
subst 14012 2163 1222 12451 14014
= 1 14011
spec 14000 1222 14001
subst 14016 13563 13536 14017 14014
subst 13981 13563 14009 14015 14018
subst 13981 14009 13541 14010 14019
subst 13981 13541 13393 14008 14020
* 267 2269
* 267 14022
= 14023 3203
= 14022 1
* 17 2645
= 14026 70
refl 11926
law 14028
subst 14027 2163 1222 12451 14029
* 1222 5
spec 13989 5 13990
* 2645 17
= 14033 10210
refl 11939
law 14035
subst 14034 2163 1222 12451 14036
= 1 14033
spec 14000 5 14001
subst 14038 11939 8902 14039 14036
subst 14025 11939 14031 14037 14040
subst 14025 14031 11926 14032 14041
subst 14025 11926 11901 14030 14042
refl 13575
law 14044
subst 14024 8902 11901 14043 14045
spec 12272 491 12273
subst 13978 13575 13536 14046 14047
subst 13978 13536 13393 14021 14048
refl 12539
law 14050
subst 13977 12535 13393 14049 14051
subst 13945 13971 13946 13976 14052
subst 13945 13946 13827 13970 14053
refl 12541
law 14055
subst 13944 12539 13827 14054 14056
subst 13904 13938 13905 13943 14057
subst 13904 13905 13828 13937 14058
refl 12542
law 14060
subst 13903 12541 13828 14059 14061
subst 12550 13897 13831 13902 14062
subst 12550 13831 13829 13896 14063
subst 13830 12542 13829 14064 14061
= 11885 11986
= 11884 1
* 12489 12489
* 12491 12491
= 14069 1
+ 13379 12566
+ 14071 13826
+ 13393 12580
+ 14073 1
= 14074 13411
spec 13724 12566 13725
spec 14075 13826 14076
* 2873 12489
* 1222 12489
+ 14078 14079
* 1222 12491
* 9241 12491
+ 14081 14082
= 14083 1
+ 14071 14079
+ 14073 14082
= 14086 14074
= 14082 1
* 1222 2873
+ 14089 14009
* 9241 1222
* 9241 9241
+ 14091 14092
= 14093 1
+ 12566 14009
+ 12580 14092
= 14096 12598
= 14092 1
subst 14098 13541 13393 14008 14010
refl 14095
law 14100
subst 14097 14009 13393 14099 14101
+ 1 14092
= 14093 14103
= 14091 1
* 260 2873
* 5 14106
* 267 1222
* 17 14108
= 14109 70
= 14108 1
* 1 12000
* 5 12021
= 14113 59
refl 14112
law 14115
subst 14114 12000 11271 12120 14116
* 1822 283
spec 12921 283 12922
* 2165 283
* 3199 260
= 14121 1822
refl 14120
law 14123
subst 14122 2165 1822 12942 14124
= 1 14121
spec 11027 283 12947
subst 14126 14120 14106 14127 14124
subst 14111 14120 14118 14125 14128
subst 14111 14118 14112 14119 14129
subst 14111 14112 13253 14117 14130
refl 14107
law 14132
subst 14110 14106 13253 14131 14133
spec 13989 2873 13990
subst 14105 14107 13254 14134 14135
subst 14105 13254 12566 13271 14136
refl 14090
law 14138
subst 14104 14089 12566 14137 14139
subst 14094 14095 13826 14102 14140
* 9241 8375
+ 14091 13987
= 14142 14143
* 12011 8
* 12011 5
* 12011 1
+ 14146 14147
= 14145 14148
all 14149
spec 74 1222 3301
spec 14150 2873 14151
spec 14144 1222 14152
subst 14088 14090 13826 14141 14153
refl 14085
law 14155
subst 14087 14079 13826 14154 14156
+ 1 14082
= 14083 14158
= 14081 1
+ 13560 12726
* 1222 9241
+ 14009 14162
= 14163 1
+ 13379 12726
+ 13393 14162
= 14166 13409
= 14162 1
subst 14168 12705 12566 12725 12727
refl 14165
law 14170
subst 14167 12726 12566 14169 14171
+ 1 14162
= 14163 14173
= 14009 1
subst 14175 13539 13379 13559 13561
refl 14161
law 14177
subst 14174 13560 13379 14176 14178
subst 14164 14165 14071 14172 14179
* 1222 8375
+ 14009 11932
= 14181 14182
* 9241 8
* 9241 5
+ 14185 13987
= 14184 14186
all 14187
spec 74 2873 3301
spec 14188 2873 14189
spec 14183 1222 14190
subst 14160 14161 14071 14180 14191
refl 14080
law 14193
subst 14159 14078 14071 14192 14194
subst 14084 14085 14072 14157 14195
* 12491 1
+ 11932 13987
= 14197 14198
* 12494 1
+ 13987 59
= 14200 14201
all 14202
spec 80 2873 3301
spec 14203 1222 14204
spec 14199 12489 14205
subst 14070 14080 14072 14196 14206
subst 14070 14072 13828 14077 14207
* 12489 1820
* 12491 9242
= 14210 14197
refl 14209
law 14212
subst 14211 1820 12489 12520 14213
* 1 9242
= 11884 14215
refl 11882
law 14217
subst 14216 1820 12489 12520 14218
subst 14067 14209 14068 14214 14219
subst 14067 14068 13828 14208 14220
refl 11883
law 14222
subst 14066 11882 13828 14221 14223
subst 11886 13897 13831 13902 14224
subst 11886 13831 13829 13896 14225
subst 11886 13829 12542 14065 14226
subst 11886 12542 11877 13825 14227
subst 12534 11883 11877 14228 14223
subst 11881 11883 11860 12533 14229
+ 2269 8649
= 11873 14231
= 1 9188
+ 1422 10103
+ 1823 14234
+ 117 14234
= 14235 14236
+ 9188 1
= 14238 133
= 9188 132
imp 14239 14240
+ 117 12964
+ 14242 1
= 14243 8
= 14242 5
imp 14244 14245
all 14246
spec 40 1823 3301
spec 14247 117 14248
spec 14241 14234 14249
+ 10103 12038
+ 9188 14251
= 14252 1
* 260 133
+ 12026 14254
* 267 623
+ 12030 14256
= 14257 1
* 260 10743
+ 10103 14259
* 267 11178
+ 12038 14261
= 14262 1
* 2805 117
+ 10103 14264
* 2573 132
+ 12038 14266
= 14267 1
* 8680 117
+ 10103 14269
* 3073 132
+ 12038 14271
= 14272 1
+ 1174 3201
+ 117 14274
+ 132 14251
= 1 14276
= 14276 133
= 14251 1
+ 1174 10103
+ 3201 12038
= 14281 12471
refl 14280
law 14283
subst 14282 10103 3201 12248 14284
+ 1 12038
= 14251 14286
refl 14234
law 14288
subst 14287 1422 1174 11411 14289
subst 14279 14280 14274 14285 14290
refl 14236
law 14292
subst 14278 14234 14274 14291 14293
subst 14277 14236 14275 14294 14293
+ 117 1174
+ 3201 14296
+ 132 3201
+ 3932 14298
= 14299 1
+ 3201 1174
+ 117 14301
+ 3932 3201
+ 132 14303
= 14304 133
+ 3932 1
+ 1 3932
= 14306 14307
spec 15 3201 3301
spec 14308 1174 14309
refl 14302
law 14311
subst 14305 14301 14274 14310 14312
+ 3932 133
+ 132 14306
= 14314 14315
* 260 295
+ 14317 8
+ 14317 1
+ 5 14319
= 14318 14320
all 14321
spec 34 3201 3301
spec 14322 117 14323
spec 14316 1174 14324
subst 14300 14302 14275 14313 14325
+ 3201 14269
+ 3932 14271
= 14328 14306
= 14271 1
* 10869 117
* 12174 132
= 14332 1
+ 223 1422
+ 11203 10103
= 14335 1
+ 117 1422
+ 132 10103
= 14338 133
refl 14337
law 14340
subst 14339 1422 1174 11411 14341
+ 1 10103
= 14335 14343
refl 14334
law 14345
subst 14344 223 117 11207 14346
subst 14336 14337 14296 14342 14347
spec 12195 117 12196
subst 14333 14334 14296 14348 14349
= 14271 10155
refl 14269
law 14352
subst 14351 8680 10869 12203 14353
subst 14330 14331 14296 14350 14354
refl 14327
law 14356
subst 14329 14269 14296 14355 14357
+ 1 14271
= 14272 14359
refl 14270
law 14361
subst 14360 10103 3201 12248 14362
subst 14273 14327 14297 14358 14363
subst 14273 14297 14275 14326 14364
subst 14273 14275 14236 14295 14365
+ 12038 10155
= 14367 14272
subst 14368 8680 2805 11828 14362
subst 14268 14270 14236 14366 14369
* 117 2805
+ 14371 3201
= 1 14267
+ 3201 14371
spec 14308 14371 14309
+ 3201 14264
+ 3932 14266
= 14377 14306
= 14266 1
* 267 12089
= 14380 1
* 10999 260
spec 12427 260 12428
* 11178 267
= 14384 8654
refl 11015
law 14386
subst 14385 10743 10999 12108 14387
= 1 14384
spec 12439 260 12440
subst 14389 11015 11004 14390 14387
subst 14381 11015 14382 14388 14391
subst 14381 14382 14371 14383 14392
= 14261 3203
refl 14259
law 14395
subst 14394 10743 10999 12108 14396
spec 12272 117 12273
subst 14379 14259 11004 14397 14398
subst 14379 11004 14371 14393 14399
refl 14376
law 14401
subst 14378 14264 14371 14400 14402
+ 1 14266
= 14267 14404
refl 14265
law 14406
subst 14405 10103 3201 12248 14407
subst 14268 14376 14374 14403 14408
subst 14268 14374 14372 14375 14409
subst 14373 14265 14372 14410 14407
+ 3201 14259
+ 3932 14261
= 14413 14306
= 14261 1
subst 14415 11004 14371 14393 14397
refl 14412
law 14417
subst 14414 14259 14371 14416 14418
+ 1 14261
= 14262 14420
refl 14260
law 14422
subst 14421 10103 3201 12248 14423
subst 14263 14412 14374 14419 14424
subst 14263 14374 14372 14375 14425
subst 14263 14372 14265 14411 14426
subst 14263 14265 14236 14370 14427
+ 1 14256
= 14429 14262
+ 12038 3203
= 14431 14262
subst 14432 10743 133 11184 14423
subst 14430 10103 12026 12298 14433
subst 14258 14260 14236 14428 14434
+ 5 14274
+ 1822 14436
= 1 14257
+ 1822 3201
+ 12404 14439
+ 1136 3932
+ 12406 14441
= 14442 1
+ 1822 14274
+ 5 14444
+ 17 12884
+ 1136 25
= 14446 14447
+ 117 8
+ 5 118
= 14449 14450
all 14451
spec 34 5 3301
spec 14452 1822 14453
spec 14448 14274 14454
+ 1174 14439
+ 5 14456
+ 3201 14441
+ 17 14458
= 14459 25
+ 3201 12884
+ 1136 12471
= 14461 14462
+ 3932 8
+ 5 14306
= 14464 14465
all 14466
spec 34 1174 3301
spec 14467 1822 14468
spec 14463 3201 14469
refl 14457
law 14471
subst 14460 14456 14444 14470 14472
+ 12406 1
+ 17 12471
= 14474 14475
= 164 14449
all 14477
spec 23 5 3301
spec 14478 1174 14479
spec 14476 14439 14480
subst 14443 14457 14445 14473 14481
subst 14443 14445 14437 14455 14482
+ 12404 14254
+ 12406 14256
= 14485 14474
= 14256 1
* 260 8389
* 267 7712
= 14489 1
+ 2165 10103
+ 3199 12038
= 14492 1
+ 1822 10103
+ 1136 12038
= 14495 12884
refl 14494
law 14497
subst 14496 10103 3201 12248 14498
= 14492 14286
refl 14491
law 14501
subst 14500 2165 1822 12942 14502
subst 14493 14494 14439 14499 14503
spec 12463 1 12464
spec 12387 132 14505
subst 14490 14491 14439 14504 14506
= 14256 3203
refl 14254
law 14509
subst 14508 133 8389 11180 14510
subst 14487 14488 14439 14507 14511
refl 14484
law 14513
subst 14486 14254 14439 14512 14514
= 14257 14429
refl 14255
law 14517
subst 14516 12026 12404 12478 14518
subst 14258 14484 14440 14515 14519
subst 14258 14440 14437 14483 14520
subst 14438 14255 14437 14521 14518
+ 12820 14274
+ 12822 1
= 14524 14447
+ 12982 1
+ 12964 8
= 14526 14527
all 14528
spec 23 1822 3301
spec 14529 5 14530
spec 14525 14274 14531
+ 12820 14234
+ 12822 14251
= 14534 14524
refl 14533
law 14536
subst 14535 14234 14274 14291 14537
+ 1 14251
= 14252 14539
refl 14235
law 14541
subst 14540 1823 12820 12996 14542
subst 14253 14533 14523 14538 14543
subst 14253 14523 14437 14532 14544
subst 14253 14437 14255 14522 14545
subst 14253 14255 14236 14435 14546
mp 14237 14250 14547
refl 1823
law 14549
subst 14233 1823 117 14548 14550
refl 11859
law 14552
subst 14232 117 1823 14551 14553
subst 11874 11877 11860 14230 14554
mp 11861 11872 14555
mp 8620 3301 14556
mp 10039 3301 12528
mp 8622 14558 14548
intro 14559
mp 10041 14557 14560
intro 14561
mp 10044 11858 14562
intro 14563
mp 10047 11152 14564
intro 14565
mp 11150 11151 14566
intro 14567
mp 11133 3301 14568
intro 14569
gen 14570
mp 10746 11112 14571
intro 14572
dne 14573
mp 10742 3301 14574
intro 14575
gen 14576
mp 10056 10725 14577
intro 14578
dne 14579
mp 10053 3301 14580
intro 14581
gen 14582
mp 10017 10038 14583
intro 14584
dne 14585
intro 14586
intro 14587
intro 14588
intro 14589
gen 14590
gen 14591
gen 14592
gen 14593
mp 2898 10014 14594
intro 14595
imp 209 89
spec 705 1 3301
spec 704 5 14598
= 2856 2269
imp 14600 89
all 14601
imp 14602 89
spec 186 491 3301
= 9819 2269
imp 14605 89
all 14606
imp 14607 89
s 2335
+ 14609 1
= 14610 2269
imp 14611 89
all 14612
imp 14613 89
= 14610 5
imp 14615 89
all 14616
imp 14617 89
imp 9832 14618
imp 14614 14619
s 8637
+ 14621 1
= 14622 17
imp 14623 89
all 14624
imp 14625 89
= 14622 5
imp 14627 89
all 14628
imp 14629 89
imp 113 14630
imp 14626 14631
all 14632
s 491
spec 130 14634 3301
spec 14633 2338 14635
spec 14620 491 14636
mp 2860 14637 3301
= 2833 153
imp 14639 89
all 14640
imp 14641 89
imp 113 14642
imp 526 14643
= 118 132
imp 14645 89
all 14646
imp 14647 89
+ 500 1
= 14649 2248
imp 14650 89
all 14651
imp 14652 89
imp 113 14653
imp 14648 14654
all 14655
spec 162 1 3301
spec 161 5 14657
spec 14656 1 14658
spec 14644 5 14659
mp 209 14660 3301
mp 209 14661 3301
mp 14608 14638 14662
mp 14603 14604 14663
intro 14664
mp 14597 14599 14665
intro 14666
gen 14667
gen 14668
mp 2863 14596 14669
intro 14670
+ 254 5
+ 14672 1
= 14673 18
imp 14674 89
all 14675
imp 14676 89
+ 707 5
+ 14678 1
= 14679 140
imp 14680 89
all 14681
imp 14682 89
imp 14683 1999
+ 709 5
+ 14685 1
= 14686 18
imp 14687 89
all 14688
imp 14689 89
imp 14690 5742
all 14691
spec 171 173 3301
spec 14692 5 14693
spec 14684 1 14694
= 14673 2841
imp 14696 89
all 14697
imp 14698 89
+ 707 17
+ 14700 1
= 14701 2367
imp 14702 89
all 14703
imp 14704 89
= 2368 5
imp 14706 89
all 14707
imp 14708 89
= 14701 5
imp 14710 89
all 14711
imp 14712 89
imp 14709 14713
imp 14705 14714
+ 709 117
+ 14716 1
= 14717 17
imp 14718 89
all 14719
imp 14720 89
= 14717 5
imp 14722 89
all 14723
imp 14724 89
imp 113 14725
imp 14721 14726
all 14727
s 25
spec 130 174 3301
spec 14728 14729 14730
spec 14715 8 14731
= 174 14729
= 14672 1
imp 14734 14713
spec 115 174 3301
spec 14735 14729 14736
s 118
= 255 14738
spec 11 17 3301
spec 14739 1 14740
mp 14733 14737 14741
mp 14699 14732 14742
mp 2846 14743 3301
mp 14677 14695 14744
intro 14745
gen 14746
gen 14747
gen 14748
mp 2854 14671 14749
intro 14750
+ 14634 1
= 14752 491
imp 14753 89
all 14754
imp 14755 89
spec 186 2338 3301
= 14752 2269
imp 14758 89
all 14759
imp 14760 89
= 2856 2335
imp 14762 89
all 14763
imp 14764 89
= 10879 5
imp 14766 89
all 14767
imp 14768 89
= 2856 5
imp 14770 89
all 14771
imp 14772 89
imp 14769 14773
imp 14765 14774
= 14610 17
imp 14776 89
all 14777
imp 14778 89
imp 113 14618
imp 14779 14780
all 14781
s 2338
spec 130 14783 3301
spec 14782 491 14784
spec 14775 2338 14785
s 12860
+ 14787 1
= 14788 2269
imp 14789 89
all 14790
imp 14791 89
= 14752 14787
imp 14793 89
all 14794
imp 14795 89
s 2216
= 2856 14797
imp 14798 89
all 14799
imp 14800 89
+ 14797 1
= 14802 5
imp 14803 89
all 14804
imp 14805 89
imp 14806 14773
imp 14801 14807
s 64
spec 14782 14809 14784
spec 14808 491 14810
= 9819 12860
imp 14812 89
all 14813
imp 14814 89
= 2856 6
imp 14816 89
all 14817
imp 14818 89
imp 9832 14819
spec 180 2338 3301
spec 14820 64 14821
= 25 17
imp 14823 89
all 14824
imp 14825 89
= 2833 69
imp 14827 89
all 14828
imp 14829 89
imp 113 14830
imp 14826 14831
= 14649 153
imp 14833 89
all 14834
imp 14835 89
imp 113 14836
imp 7942 14837
all 14838
spec 161 1 14657
spec 14839 1 14840
spec 14832 5 14841
spec 97 1 3301
mp 97 14842 14843
imp 191 113
imp 7877 14845
spec 130 1 3301
spec 129 198 14847
spec 14846 5 14848
spec 107 1 3301
mp 107 14849 14850
mp 530 14851 7861
mp 209 14844 14852
mp 14815 14822 14853
mp 14796 14811 14854
= 14802 153
imp 14856 89
all 14857
imp 14858 89
imp 126 14859
imp 641 14860
imp 871 14861
s 500
+ 14863 1
= 14864 2248
imp 14865 89
all 14866
imp 14867 89
imp 113 14868
imp 378 14869
imp 7731 14870
all 14871
spec 2011 1 3301
spec 2010 5 14873
spec 14872 5 14874
spec 14862 5 14875
mp 530 14876 7861
= 238 173
imp 14878 89
all 14879
imp 14880 89
imp 191 382
imp 14881 14882
spec 3686 198 3687
spec 14883 5 14884
spec 10031 1 10032
mp 102 14886 8608
mp 373 14885 14887
mp 530 14888 7861
mp 378 14877 14889
spec 97 5 3301
mp 14826 14890 14891
mp 14792 14855 14892
mp 14761 14786 14893
mp 2837 14894 3301
mp 14756 14757 14895
intro 14896
dne 14897
intro 14898
gen 14899
gen 14900
mp 2840 14751 14901
intro 14902
* 293 132
+ 14904 117
* 221 293
* 14906 267
* 14907 1
+ 14905 14908
+ 11178 283
* 2574 1
+ 14910 14911
= 14909 14912
imp 14913 89
all 14914
= 255 1720
imp 14916 89
all 14917
imp 14918 89
imp 14919 8975
all 14920
all 14921
all 14922
* 3578 117
s 14924
= 4204 14925
imp 14926 89
all 14927
imp 14928 89
* 1 14925
+ 14930 889
= 132 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14929 14936
imp 14937 89
* 3578 5
s 14939
= 2722 14940
imp 14941 89
all 14942
imp 14943 89
* 1 14940
+ 14945 293
= 17 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14944 14951
imp 14952 89
imp 14953 89
imp 14938 14954
imp 14955 89
imp 14956 89
imp 14923 14957
imp 14958 89
imp 14959 89
imp 253 14960
imp 14961 89
imp 14962 89
imp 237 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
s 913
+ 14978 1
= 14979 1105
imp 14980 89
all 14981
imp 14982 89
+ 1110 913
= 132 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 477 14991
imp 3888 14992
all 14993
all 14994
= 255 1781
imp 14996 89
all 14997
imp 14998 89
+ 1786 117
= 17 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
imp 15007 89
imp 14995 15008
imp 15009 89
imp 15010 89
imp 1095 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
* 889 283
+ 15020 5
* 4099 295
* 15022 1
+ 15021 15023
+ 1006 260
+ 2671 51
* 15026 1
+ 15025 15027
= 15024 15028
imp 15029 89
all 15030
imp 15031 89
imp 15019 15032
imp 14977 15033
= 255 2680
imp 15035 89
all 15036
imp 15037 89
imp 15038 4183
all 15039
all 15040
all 15041
* 2422 117
s 15043
= 4188 15044
imp 15045 89
all 15046
imp 15047 89
* 1 15044
+ 15049 896
= 132 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 15048 15055
imp 15056 89
* 2422 5
s 15058
= 939 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 260
= 17 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
imp 15072 89
imp 15057 15073
imp 15074 89
imp 15075 89
imp 15042 15076
imp 15077 89
imp 15078 89
imp 253 15079
imp 15080 89
imp 15081 89
imp 237 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
= 174 894
imp 15097 89
all 15098
imp 15099 89
s 1864
+ 15101 1
= 15102 1105
imp 15103 89
all 15104
imp 15105 89
+ 1110 1864
= 132 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15106 15112
imp 15113 89
imp 477 15114
imp 15100 15115
all 15116
all 15117
= 255 2740
imp 15119 89
all 15120
imp 15121 89
+ 2745 117
= 17 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15122 15128
imp 15129 89
imp 15130 89
imp 15118 15131
imp 15132 89
imp 15133 89
imp 1095 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
* 896 17
+ 15143 5
* 4401 293
* 15145 1
+ 15144 15146
* 293 293
+ 15148 51
* 15149 1
+ 4580 15150
= 15147 15151
imp 15152 89
all 15153
imp 15154 89
imp 15142 15155
imp 15096 15156
all 15157
= 255 2678
imp 15159 89
all 15160
imp 15161 89
imp 15162 4289
all 15163
all 15164
all 15165
* 3359 117
s 15167
= 1889 15168
imp 15169 89
all 15170
imp 15171 89
* 1 15168
+ 15173 267
= 132 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15172 15179
imp 15180 89
* 3359 5
s 15182
= 939 15183
imp 15184 89
all 15185
imp 15186 89
* 1 15183
+ 15188 260
= 17 15189
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 15187 15194
imp 15195 89
imp 15196 89
imp 15181 15197
imp 15198 89
imp 15199 89
imp 15166 15200
imp 15201 89
imp 15202 89
imp 253 15203
imp 15204 89
imp 15205 89
imp 237 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
= 174 1722
imp 15221 89
all 15222
imp 15223 89
s 1739
+ 15225 1
= 15226 1105
imp 15227 89
all 15228
imp 15229 89
+ 1110 1739
= 132 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
imp 477 15238
imp 15224 15239
all 15240
all 15241
= 255 14940
imp 15243 89
all 15244
imp 15245 89
+ 14945 117
= 17 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15246 15252
imp 15253 89
imp 15254 89
imp 15242 15255
imp 15256 89
imp 15257 89
imp 1095 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
* 894 17
+ 15267 5
* 4572 889
* 15269 1
+ 15268 15270
+ 4754 117
+ 4244 51
* 15273 1
+ 15272 15274
= 15271 15275
imp 15276 89
all 15277
imp 15278 89
imp 15266 15279
imp 15220 15280
all 15281
all 15282
imp 1846 4464
all 15284
all 15285
all 15286
imp 15287 1924
imp 15288 89
imp 15289 89
imp 253 15290
imp 15291 89
imp 15292 89
imp 237 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
s 3119
+ 15308 1
= 15309 1105
imp 15310 89
all 15311
imp 15312 89
+ 1110 3119
= 132 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15313 15319
imp 15320 89
imp 477 15321
imp 1464 15322
all 15323
all 15324
imp 15325 1976
imp 15326 89
imp 15327 89
imp 1095 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
* 1722 17
+ 15337 5
* 4747 896
* 15339 1
+ 15338 15340
+ 15143 117
+ 4246 51
* 15343 1
+ 15342 15344
= 15341 15345
imp 15346 89
all 15347
imp 15348 89
imp 15336 15349
imp 15307 15350
all 15351
all 15352
all 15353
+ 295 51
= 15148 15355
imp 1846 4638
all 15357
all 15358
all 15359
imp 15360 1924
imp 15361 89
imp 15362 89
imp 253 15363
imp 15364 89
imp 15365 89
imp 237 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
* 1720 17
+ 15381 5
* 4926 283
* 15383 1
+ 15382 15384
= 15385 2656
imp 15386 89
all 15387
imp 15388 89
imp 2644 15389
imp 15380 15390
all 15391
all 15392
all 15393
all 15394
imp 15356 15395
= 4244 2270
+ 4779 1723
s 15398
+ 15399 1
= 15400 302
imp 15401 89
all 15402
imp 15403 89
+ 307 15398
= 267 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15404 15410
imp 15411 89
imp 15412 4811
imp 15413 89
imp 292 15414
imp 276 15415
imp 1846 15416
all 15417
all 15418
all 15419
imp 15420 1924
imp 15421 89
imp 15422 89
imp 253 15423
imp 15424 89
imp 15425 89
imp 237 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
* 2680 17
+ 15441 5
* 5100 283
* 15443 1
+ 15442 15444
= 15445 2656
imp 15446 89
all 15447
imp 15448 89
imp 2644 15449
imp 15440 15450
all 15451
all 15452
all 15453
all 15454
imp 15397 15455
all 15456
spec 2669 295 3301
spec 15457 267 15458
spec 15396 260 15459
mp 2673 15460 3301
spec 15354 283 15461
spec 15283 132 15462
spec 15158 117 15463
spec 15034 17 15464
mp 2777 15465 3301
mp 2801 15466 3301
+ 267 2248
+ 10743 283
+ 15469 2250
= 15468 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
+ 260 9851
= 15478 2811
imp 15479 89
all 15480
imp 15481 89
spec 15475 0 3301
* 17 0
+ 283 15484
+ 2248 117
+ 15486 70
= 15485 15487
spec 15480 1 3301
= 15478 1
= 260 1
refl 15487
law 15492
+ 11178 14911
+ 283 15494
+ 15487 15494
= 15495 15496
+ 2810 153
+ 15498 1
= 2414 15499
= 260 15498
imp 15500 15501
spec 11593 15487 11594
spec 15502 15494 15503
* 15026 5
+ 1006 15505
+ 260 15506
= 15507 1
+ 15025 15505
= 15509 1
+ 15020 132
* 15022 5
+ 15511 15512
= 15513 1
* 11281 132
+ 15515 117
+ 17 2574
* 15517 1
+ 15516 15518
+ 295 17
* 15520 283
+ 15521 132
+ 117 15026
* 15523 5
+ 15522 15524
= 15525 1
* 5 132
+ 117 12089
+ 15527 15528
+ 12779 15529
+ 10210 15530
+ 1 15531
+ 15498 15506
= 1 15533
= 15533 1
+ 15527 117
+ 10210 15536
+ 12779 12089
+ 1 15538
+ 15537 15539
+ 10997 132
+ 2342 15541
* 5 2671
* 283 295
+ 15543 15544
+ 5 15545
+ 15542 15546
= 15547 1
+ 1 15530
+ 10210 15549
+ 2342 8
+ 2342 1
+ 5 15552
= 15551 15553
+ 2214 8
+ 2214 1
+ 5 15556
= 15555 15557
all 15558
spec 34 10210 3301
spec 15559 1 15560
spec 15554 15530 15561
+ 15536 15539
+ 10210 15563
+ 15541 15546
+ 2342 15565
= 15566 15552
= 15565 1
+ 12779 15528
+ 1 15569
+ 15527 15570
+ 132 15544
+ 15543 15572
+ 5 15573
+ 10997 15574
= 15575 1
+ 15527 15569
+ 1 15577
+ 10997 15573
+ 5 15579
= 15580 8
+ 15543 1
+ 10997 15582
+ 10997 1
+ 15543 15584
= 15583 15585
+ 10999 8
+ 10999 1
+ 5 15588
= 15587 15589
all 15590
spec 34 15527 3301
spec 15591 12779 15592
spec 15586 15528 15593
refl 15578
law 15595
subst 15581 15577 15530 15594 15596
+ 10997 8
+ 5 15584
= 15598 15599
spec 15591 1 15592
spec 15600 15569 15601
subst 15576 15578 15549 15597 15602
+ 117 15539
+ 15527 15604
+ 132 15546
+ 10997 15606
= 15607 15584
= 15606 1
+ 117 15538
+ 1 15610
+ 132 15545
+ 5 15612
= 15613 8
+ 132 15582
+ 15543 133
= 15615 15616
+ 283 8
+ 5 5428
= 15618 15619
all 15620
spec 34 117 3301
spec 15621 12779 15622
spec 15617 12089 15623
refl 15611
law 15625
subst 15614 15610 15569 15624 15626
spec 15621 1 15622
spec 8381 15538 15628
subst 15609 15611 15570 15627 15629
refl 15605
law 15631
subst 15608 15604 15570 15630 15632
+ 15541 1
+ 10997 133
= 15634 15635
+ 10999 5
+ 15637 1
= 15638 15587
all 15639
spec 23 15527 3301
spec 15640 117 15641
spec 15636 15539 15642
subst 15568 15605 15571 15633 15643
subst 15568 15571 15549 15603 15644
refl 15564
law 15646
subst 15567 15563 15549 15645 15647
+ 15542 1
+ 2342 15634
= 15649 15650
+ 2214 5
+ 15652 1
= 15653 15555
all 15654
spec 23 10210 3301
spec 15655 15536 15656
spec 15651 15539 15657
subst 15548 15564 15550 15648 15658
subst 15548 15550 15532 15562 15659
+ 15537 15494
+ 15542 15506
= 15662 15649
= 15506 1
+ 1 12779
+ 12089 15665
+ 5 15543
+ 15544 15667
= 15668 1
+ 12089 12779
+ 1 15670
+ 15544 15543
+ 5 15672
= 15673 8
+ 15544 1
+ 1 15544
= 15675 15676
spec 15 12089 3301
spec 15677 12779 15678
refl 15671
law 15680
subst 15674 15670 15538 15679 15681
+ 15544 8
+ 5 15675
= 15683 15684
+ 1005 8
+ 1005 1
+ 5 15687
= 15686 15688
all 15689
spec 34 12089 3301
spec 15690 1 15691
spec 15685 12779 15692
subst 15669 15671 15539 15682 15693
+ 12089 14911
+ 15544 15505
= 15696 15675
= 15505 1
+ 51 2573
* 15699 1
+ 51 2671
* 15701 5
= 15702 1
+ 55 12270
* 2671 5
+ 239 15705
= 15706 1
+ 1 12270
+ 5 15705
= 15709 8
= 15705 1
* 267 8654
* 295 1297
= 15713 1
* 8654 267
* 1297 1
* 5 12460
= 15716 15717
spec 85 267 11935
spec 15718 267 15719
* 3203 267
* 296 295
= 15722 8687
= 12460 8687
spec 66 267 3301
spec 15724 1 15725
refl 15721
law 15727
subst 15723 3203 8654 15726 15728
= 1 15722
* 293 5
* 15731 1
* 293 59
= 15732 15733
all 15734
spec 86 267 3301
spec 15735 1 15736
spec 12258 267 15737
subst 15730 15721 15712 15738 15728
subst 15714 15721 15715 15729 15739
subst 15714 15715 12779 15720 15740
* 295 296
= 15742 12460
refl 12271
law 15744
subst 15743 3203 8654 15726 15745
* 2671 1
* 295 12460
= 15747 15748
spec 15735 267 15736
spec 15749 1 15750
subst 15711 12271 15712 15746 15751
subst 15711 15712 12779 15741 15752
refl 15708
law 15754
subst 15710 12270 12779 15753 15755
+ 1 15705
= 15706 15757
spec 56 1 3301
refl 15704
law 15760
subst 15758 55 1 15759 15761
subst 15707 15708 15665 15756 15762
* 15701 1
+ 55 15747
= 15764 15765
spec 10568 2573 10569
spec 15766 1 15767
subst 15703 15704 15665 15763 15768
= 15505 64
+ 2671 1
+ 1 2671
= 15771 15772
spec 15 2573 3301
spec 15773 51 15774
refl 14911
law 15776
subst 15770 2574 15699 15775 15777
subst 15698 15700 15665 15769 15778
refl 15695
law 15780
subst 15697 14911 15665 15779 15781
+ 1 15505
= 15506 15783
spec 15724 132 15725
refl 15494
law 15786
subst 15784 11178 12089 15785 15787
subst 15664 15695 15666 15782 15788
subst 15664 15666 15539 15694 15789
refl 15661
law 15791
subst 15663 15494 15539 15790 15792
+ 1 15506
= 15533 15794
= 15498 1
+ 15536 10210
+ 15541 2342
= 15798 1
+ 10210 117
+ 15527 15800
+ 10997 15552
+ 2342 15584
= 15802 15803
spec 15591 10210 15592
spec 15804 117 15805
+ 117 10210
+ 15527 15807
+ 132 2342
+ 10997 15809
= 15810 15584
spec 8390 10210 8391
refl 15808
law 15813
subst 15811 15807 15800 15812 15814
spec 15636 10210 15642
subst 15799 15808 15801 15815 15816
subst 15799 15801 15537 15806 15817
+ 15536 70
+ 15541 153
= 15820 15634
= 391 1343
spec 66 17 3301
spec 15822 1 15823
refl 15819
law 15825
subst 15821 70 10210 15824 15826
+ 1 153
= 15498 15828
= 2810 8389
spec 10634 5 10635
refl 15486
law 15832
subst 15830 2248 15527 15831 15833
subst 15829 15486 15536 15834 15493
subst 15796 15819 15797 15827 15835
subst 15796 15797 15537 15818 15836
refl 15496
law 15838
subst 15795 15487 15537 15837 15839
subst 15535 15661 15540 15793 15840
subst 15535 15540 15532 15660 15841
subst 15534 15496 15532 15842 15839
+ 10210 12779
+ 1 15844
+ 15529 15845
+ 10997 15572
+ 2342 15543
+ 5 15848
+ 15847 15849
= 15850 1
+ 10210 15569
+ 1 15852
+ 15527 15853
+ 2342 15573
+ 5 15855
+ 10997 15856
= 15857 1
+ 15527 15852
+ 1 15859
+ 10997 15855
+ 5 15861
= 15862 8
= 15861 1
+ 10210 15577
+ 2342 15579
= 15866 15552
refl 15865
law 15868
subst 15867 15577 15530 15594 15869
spec 15804 15569 15805
subst 15864 15865 15531 15870 15871
refl 15860
law 15873
subst 15863 15859 15531 15872 15874
spec 15600 15852 15601
subst 15858 15860 15532 15875 15876
+ 15528 15845
+ 15527 15878
+ 15572 15849
+ 10997 15880
= 15881 15584
= 15880 1
+ 10210 15538
+ 1 15884
+ 117 15885
+ 2342 15545
+ 5 15887
+ 132 15888
= 15889 1
+ 117 15884
+ 1 15891
+ 132 15887
+ 5 15893
= 15894 8
= 15893 1
+ 10210 15610
+ 2342 15612
= 15898 15552
refl 15897
law 15900
subst 15899 15610 15569 15624 15901
+ 132 15552
+ 2342 133
= 15903 15904
spec 15621 10210 15622
spec 15905 15538 15906
subst 15896 15897 15852 15902 15907
refl 15892
law 15909
subst 15895 15891 15852 15908 15910
spec 8381 15884 15628
subst 15890 15892 15853 15911 15912
+ 12089 15845
+ 117 15914
+ 15544 15849
+ 132 15916
= 15917 133
= 15916 1
+ 12089 15844
+ 1 15920
+ 15544 15848
+ 5 15922
= 15923 8
= 15922 1
+ 10210 15670
+ 2342 15672
= 15927 15552
refl 15926
law 15929
subst 15928 15670 15538 15679 15930
+ 15544 15552
+ 2342 15675
= 15932 15933
spec 15690 10210 15691
spec 15934 12779 15935
subst 15925 15926 15884 15931 15936
refl 15921
law 15938
subst 15924 15920 15884 15937 15939
spec 15685 15844 15692
subst 15919 15921 15885 15940 15941
refl 15915
law 15943
subst 15918 15914 15885 15942 15944
+ 15572 1
+ 132 15675
= 15946 15947
+ 623 1
= 15949 15618
all 15950
spec 23 117 3301
spec 15951 12089 15952
spec 15948 15845 15953
subst 15883 15915 15886 15945 15954
subst 15883 15886 15853 15913 15955
refl 15879
law 15957
subst 15882 15878 15853 15956 15958
+ 15847 1
+ 10997 15946
= 15960 15961
spec 15640 15528 15641
spec 15962 15845 15963
subst 15851 15879 15854 15959 15964
subst 15851 15854 15532 15877 15965
+ 15529 15518
+ 15847 15524
= 15968 15960
= 15524 1
+ 17 2573
+ 51 15971
* 15972 1
+ 117 2671
+ 51 15974
* 15975 5
= 15976 1
* 15971 1
+ 55 15978
* 15974 5
+ 239 15980
= 15981 1
+ 1 15978
+ 5 15980
= 15984 8
= 15980 1
+ 70 12270
+ 153 15705
= 15988 1
+ 10210 12270
+ 2342 15705
= 15991 15552
refl 15990
law 15993
subst 15992 12270 12779 15753 15994
= 15988 15757
refl 15987
law 15997
subst 15996 70 10210 15824 15998
subst 15989 15990 15844 15995 15999
* 15974 1
+ 391 15747
= 16001 16002
* 7947 1
+ 2250 59
= 16004 16005
all 16006
spec 80 17 3301
spec 16007 2573 16008
spec 16003 1 16009
subst 15986 15987 15844 16000 16010
refl 15983
law 16012
subst 15985 15978 15844 16011 16013
+ 1 15980
= 15981 16015
refl 15979
law 16017
subst 16016 55 1 15759 16018
subst 15982 15983 15845 16014 16019
* 15975 1
+ 55 16001
= 16021 16022
spec 10568 15971 10569
spec 16023 1 16024
subst 15977 15979 15845 16020 16025
= 15524 64
= 15523 1
+ 17 15699
spec 11617 2573 11618
= 15523 118
refl 15517
law 16032
subst 16031 2574 15699 15775 16033
subst 16028 16029 15972 16030 16034
refl 15518
law 16036
subst 16027 15517 15972 16035 16037
subst 15970 15973 15845 16026 16038
refl 15967
law 16040
subst 15969 15518 15845 16039 16041
+ 1 15524
= 15525 16043
= 15522 1
+ 15527 12089
+ 16046 117
+ 10997 15544
+ 16048 132
= 16049 1
+ 12089 117
+ 15527 16051
+ 15544 132
+ 10997 16053
= 16054 15584
spec 15677 117 15678
refl 16052
law 16057
subst 16055 16051 15528 16056 16058
+ 16048 1
+ 10997 15675
= 16060 16061
spec 15640 12089 15641
spec 16062 117 16063
subst 16050 16052 15529 16059 16064
= 15522 8389
= 15521 1
+ 5 267
* 16068 132
+ 17 295
* 16070 283
= 16071 1
+ 15527 11178
+ 10997 1006
= 16074 15584
refl 16073
law 16076
subst 16075 11178 12089 15785 16077
* 16070 1
+ 70 12460
= 16079 16080
* 140 1
+ 391 59
= 16082 16083
all 16084
spec 80 5 3301
spec 16085 267 16086
spec 16081 132 16087
subst 16072 16073 16046 16078 16088
= 15521 2873
+ 1 295
= 3082 16091
spec 15 267 3301
spec 16092 5 16093
refl 15515
law 16095
subst 16090 11281 16068 16094 16096
subst 16067 16069 16046 16089 16097
refl 15516
law 16099
subst 16066 15515 16046 16098 16100
subst 16045 16047 15529 16065 16101
refl 15519
law 16103
subst 16044 15516 15529 16102 16104
subst 15526 15967 15846 16042 16105
subst 15526 15846 15532 15966 16106
subst 15526 15532 15496 15843 16107
+ 15511 64
= 16109 15525
= 1 15022
refl 14907
law 16112
subst 16111 14907 15517 3301 16113
+ 2873 132
+ 16115 15524
= 16116 15525
= 1 889
refl 293
law 16119
subst 16118 293 11281 3301 16120
subst 16117 11281 293 16121 16104
subst 16110 15517 14907 16114 16122
subst 15514 15519 15496 16108 16123
= 1 15513
refl 14909
law 16126
subst 16125 14909 14912 3301 16127
subst 15510 14909 15496 16124 16128
+ 12089 283
+ 12779 16130
+ 1 16131
= 1 15509
+ 16130 15665
+ 15544 260
+ 16135 15667
= 16136 1
+ 12779 283
+ 1 16138
+ 12089 16139
+ 15543 260
+ 5 16141
+ 15544 16142
= 16143 1
+ 12089 16138
+ 1 16145
+ 15544 16141
+ 5 16147
= 16148 8
+ 15544 15582
+ 15543 15675
= 16150 16151
spec 15690 12779 15691
spec 16152 283 16153
refl 16146
law 16155
subst 16149 16145 16131 16154 16156
spec 15685 16138 15692
subst 16144 16146 16132 16157 16158
+ 283 15665
+ 12089 16160
+ 260 15667
+ 15544 16162
= 16163 15675
= 16162 1
+ 283 12779
+ 1 16166
+ 260 15543
+ 5 16168
= 16169 8
spec 12201 12779 12202
refl 16167
law 16172
subst 16170 16166 16138 16171 16173
+ 267 8
+ 5 2409
= 16175 16176
all 16177
spec 34 283 3301
spec 16178 1 16179
spec 12068 12779 16180
subst 16165 16167 16139 16174 16181
refl 16161
law 16183
subst 16164 16160 16139 16182 16184
+ 16135 1
+ 15544 2414
= 16186 16187
+ 1005 5
+ 16189 1
= 16190 15686
all 16191
spec 23 12089 3301
spec 16192 283 16193
spec 16188 15665 16194
subst 16137 16161 16140 16185 16195
subst 16137 16140 16132 16159 16196
+ 16130 14911
+ 16135 15505
= 16199 16186
refl 16198
law 16201
subst 16200 14911 15665 15779 16202
= 15509 15783
= 15025 12200
refl 14910
law 16206
subst 16205 11178 12089 15785 16207
refl 14912
law 16209
subst 16204 14910 16130 16208 16210
subst 15510 16198 16134 16203 16211
subst 15510 16134 16132 16197 16212
subst 16133 14912 16132 16213 16210
+ 283 15539
+ 260 15546
= 16216 1
+ 283 15538
+ 1 16218
+ 260 15545
+ 5 16220
= 16221 8
= 16220 1
+ 283 12089
+ 12779 16224
+ 260 15544
+ 15543 16226
= 16227 15582
spec 12201 12089 12202
refl 16225
law 16230
subst 16228 16224 16130 16229 16231
+ 260 15582
+ 15543 2414
= 16233 16234
spec 16178 12779 16179
spec 16235 12089 16236
subst 16223 16225 16131 16232 16237
refl 16219
law 16239
subst 16222 16218 16131 16238 16240
spec 12068 15538 16180
subst 16217 16219 16132 16241 16242
= 15507 2414
refl 15495
law 16245
subst 16244 15494 15539 15790 16246
subst 15508 16215 16132 16243 16247
subst 15508 16132 14912 16214 16248
subst 15508 14912 15496 16129 16249
mp 15497 15504 16250
subst 15491 15487 15487 15493 16251
+ 283 0
add0 283
law 16254
= 15478 2414
mul0 17
law 16257
refl 15485
law 16259
subst 16256 15484 0 16258 16260
subst 15490 16253 283 16255 16261
subst 15490 283 15487 16252 16262
mp 15488 15489 16263
intro 16264
mp 15482 15483 16265
intro 16266
mp 15477 3301 16267
intro 16268
gen 16269
mp 14915 15467 16270
intro 16271
dne 16272
intro 16273
intro 16274
intro 16275
intro 16276
intro 16277
gen 16278
gen 16279
gen 16280
gen 16281
gen 16282
gen 16283
gen 16284
gen 16285
gen 16286
mp 2832 14903 16287
intro 16288
= 255 3578
imp 16290 89
all 16291
imp 16292 89
imp 16293 1759
all 16294
all 16295
all 16296
s 1890
* 16298 117
s 16299
= 1889 16300
imp 16301 89
all 16302
imp 16303 89
* 1 16300
+ 16305 267
= 132 16306
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 16304 16311
imp 16312 89
* 16298 5
s 16314
= 939 16315
imp 16316 89
all 16317
imp 16318 89
* 1 16315
+ 16320 260
= 17 16321
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 16319 16326
imp 16327 89
imp 16328 89
imp 16313 16329
imp 16330 89
imp 16331 89
imp 16297 16332
imp 16333 89
imp 16334 89
imp 253 16335
imp 16336 89
imp 16337 89
imp 237 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
= 174 1890
imp 16353 89
all 16354
imp 16355 89
imp 16356 1399
all 16357
all 16358
= 255 9150
imp 16360 89
all 16361
imp 16362 89
+ 9155 117
= 17 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 89
imp 16359 16372
imp 16373 89
imp 16374 89
imp 1095 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 2660
imp 16352 16384
all 16385
all 16386
all 16387
imp 2665 16388
all 16389
= 1889 224
imp 16391 89
all 16392
imp 16393 89
+ 229 267
= 132 16395
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 16394 16400
imp 16401 89
imp 16402 9737
imp 16403 89
imp 16404 89
imp 9765 16405
imp 16406 89
imp 16407 89
imp 253 16408
imp 16409 89
imp 16410 89
imp 237 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 1099 1312
all 16426
all 16427
imp 16428 1253
imp 16429 89
imp 16430 89
imp 1095 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
+ 8336 5
* 221 260
* 16441 132
* 16442 1
+ 16440 16443
+ 151 117
+ 8637 51
* 16446 1
+ 16445 16447
= 16444 16448
imp 16449 89
all 16450
imp 16451 89
imp 16439 16452
imp 16425 16453
all 16454
all 16455
all 16456
ind 2665
+ 8352 17
+ 16459 2649
+ 12026 2655
= 16460 16461
imp 16462 89
all 16463
imp 16464 89
= 1 117
= 17 51
imp 16467 8617
imp 259 1759
all 16469
all 16470
all 16471
= 2738 224
imp 16473 89
all 16474
imp 16475 89
+ 229 295
= 132 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 16476 16482
imp 16483 89
imp 16484 1636
imp 16485 89
imp 16486 89
imp 16472 16487
imp 16488 89
imp 16489 89
imp 253 16490
imp 16491 89
imp 16492 89
imp 237 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
= 117 51
imp 16508 197
imp 16509 89
imp 16507 16510
imp 259 3139
all 16512
all 16513
all 16514
imp 16515 1639
imp 16516 89
imp 16517 89
imp 253 16518
imp 16519 89
imp 16520 89
imp 237 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 1662
all 16536
+ 2679 1571
s 16538
+ 16539 1
= 16540 302
imp 16541 89
all 16542
imp 16543 89
+ 307 16538
= 267 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16544 16550
imp 16551 89
imp 16552 2713
imp 16553 89
imp 292 16554
imp 276 16555
imp 259 16556
all 16557
all 16558
all 16559
imp 16560 1639
imp 16561 89
imp 16562 89
imp 253 16563
imp 16564 89
imp 16565 89
imp 237 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 1662
all 16581
all 16582
spec 1666 283 3301
spec 16583 132 16584
spec 16537 17 16585
spec 16511 5 16586
mp 16425 16587 3301
mp 16467 3301 3301
intro 16589
intro 16590
mp 16468 16588 16591
intro 16592
dne 16593
refl 17
law 16595
subst 16466 17 51 16594 16596
+ 3199 17
+ 16598 2649
+ 2090 51
+ 16600 2655
= 16599 16601
imp 16602 89
all 16603
imp 16604 89
mp 8616 3301 3301
intro 16606
intro 16607
mp 16468 16588 16608
intro 16609
dne 16610
subst 9786 5 0 16611 9788
* 267 0
+ 16613 5
+ 16614 2649
* 283 0
+ 16616 51
+ 16617 2655
= 16615 16618
imp 16619 89
all 16620
imp 16621 89
imp 1099 1399
all 16623
all 16624
imp 16625 1253
imp 16626 89
imp 16627 89
imp 1095 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16636 1265
spec 1267 117 3301
spec 16637 1 16638
mp 16439 16639 3301
subst 3264 1 51 16640 8087
* 221 283
* 16642 117
* 16643 0
+ 16617 16644
+ 9851 51
* 2383 0
+ 16646 16647
= 16645 16648
* 260 0
+ 16650 51
+ 16651 16443
* 132 0
+ 16653 51
+ 16654 16447
= 16652 16655
imp 16656 89
spec 16657 0 3301
* 16442 0
+ 16651 16659
= 16660 1
* 16446 0
+ 16654 16662
= 1 16663
= 16663 1
+ 51 16647
+ 51 16662
= 16667 238
= 16662 1
+ 51 2335
* 16670 0
mul0 16670
law 16672
* 1 0
= 16662 16674
+ 1 8637
= 10747 16676
spec 15 2335 3301
spec 16677 51 16678
refl 16647
law 16680
subst 16675 2383 16670 16679 16681
subst 16669 16671 0 16673 16682
refl 16666
law 16684
subst 16668 16647 0 16683 16685
+ 1 16662
= 16663 16687
= 16654 1
= 16654 2267
refl 16646
law 16691
subst 16690 9851 0 9853 16692
subst 16689 9846 51 9847 16693
refl 16648
law 16695
subst 16688 16646 51 16694 16696
subst 16665 16666 11714 16686 16697
subst 16665 11714 51 11718 16698
subst 16664 16648 51 16699 16696
+ 51 16644
+ 51 16659
= 16702 238
= 16659 1
+ 1174 1174
* 16705 0
mul0 16705
law 16707
= 16659 16674
= 16442 1
+ 283 283
* 16711 117
+ 260 260
* 16713 132
= 16714 1
+ 1422 1422
+ 10103 10103
= 16717 1
+ 1174 1422
+ 3201 10103
= 16720 12471
refl 16719
law 16722
subst 16721 1422 1174 11411 16723
= 16717 14343
refl 16716
law 16726
subst 16725 1422 1174 11411 16727
subst 16718 16719 16705 16724 16728
* 16713 1
+ 2165 2165
= 16730 16731
spec 13598 283 13599
spec 16732 117 16733
subst 16715 16716 16705 16729 16734
= 16442 10155
= 16441 1
* 11684 283
* 11684 260
= 16739 1
+ 12178 12178
* 51 260
+ 16742 16742
= 16743 1
+ 283 12178
+ 260 16742
= 16746 2414
spec 56 283 3301
refl 16745
law 16749
subst 16747 12178 283 16748 16750
+ 1 16742
= 16743 16752
refl 16741
law 16754
subst 16753 12178 283 16748 16755
subst 16744 16745 16711 16751 16756
spec 11707 283 11708
subst 16740 16741 16711 16757 16758
= 16441 1822
refl 16642
law 16761
subst 16760 221 11684 11727 16762
subst 16737 16738 16711 16759 16763
refl 16643
law 16765
subst 16736 16642 16711 16764 16766
subst 16710 16712 16705 16735 16767
refl 16644
law 16769
subst 16709 16643 16705 16768 16770
subst 16704 16706 0 16708 16771
refl 16701
law 16773
subst 16703 16644 0 16772 16774
+ 1 16659
= 16660 16776
= 16651 1
= 16651 2267
mul0 283
law 16780
refl 16617
law 16782
subst 16779 16616 0 16781 16783
subst 16778 9846 51 9847 16784
refl 16645
law 16786
subst 16777 16617 51 16785 16787
subst 16661 16701 11714 16775 16788
subst 16661 11714 51 11718 16789
subst 16661 51 16648 16700 16790
mp 16649 16658 16791
intro 16792
subst 16622 51 1 16641 16793
subst 16605 0 5 16612 16794
subst 16465 51 17 16597 16795
intro 16796
intro 16797
gen 16798
gen 16799
gen 16800
mp 16457 16458 16801
= 939 2724
imp 16803 89
all 16804
imp 16805 89
+ 2729 260
= 132 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 16806 16812
imp 16813 89
= 956 2740
imp 16815 89
all 16816
imp 16817 89
+ 2745 283
= 17 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 16818 16824
imp 16825 89
imp 16826 89
imp 16814 16827
imp 16828 89
imp 16829 89
imp 2721 16830
imp 16831 89
imp 16832 89
imp 253 16833
imp 16834 89
imp 16835 89
imp 237 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
= 132 8685
= 117 8688
imp 16852 89
imp 16851 16853
imp 16854 89
imp 16855 89
imp 16850 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
= 255 2422
imp 16864 89
all 16865
imp 16866 89
imp 16867 3139
all 16868
all 16869
all 16870
s 1764
* 16872 117
s 16873
= 2738 16874
imp 16875 89
all 16876
imp 16877 89
* 1 16874
+ 16879 295
= 132 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16878 16885
imp 16886 89
* 16872 5
s 16888
= 956 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 283
= 17 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 16902 89
imp 16887 16903
imp 16904 89
imp 16905 89
imp 16871 16906
imp 16907 89
imp 16908 89
imp 253 16909
imp 16910 89
imp 16911 89
imp 237 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
= 939 14925
imp 16927 89
all 16928
imp 16929 89
+ 14930 260
= 132 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
imp 16930 16936
imp 16937 89
= 956 14940
imp 16939 89
all 16940
imp 16941 89
+ 14945 283
= 17 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16942 16948
imp 16949 89
imp 16950 89
imp 16938 16951
imp 16952 89
imp 16953 89
imp 14923 16954
imp 16955 89
imp 16956 89
imp 253 16957
imp 16958 89
imp 16959 89
imp 237 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
+ 316 12460
= 283 16975
= 17 8714
imp 16977 89
imp 16976 16978
imp 16979 89
imp 16980 89
imp 16974 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16926 16989
= 255 3359
imp 16991 89
all 16992
imp 16993 89
imp 16994 2717
all 16995
all 16996
all 16997
s 996
* 16999 117
s 17000
= 939 17001
imp 17002 89
all 17003
imp 17004 89
* 1 17001
+ 17006 260
= 132 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17005 17012
imp 17013 89
* 16999 5
s 17015
= 956 17016
imp 17017 89
all 17018
imp 17019 89
* 1 17016
+ 17021 283
= 17 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17020 17027
imp 17028 89
imp 17029 89
imp 17014 17030
imp 17031 89
imp 17032 89
imp 16998 17033
imp 17034 89
imp 17035 89
imp 253 17036
imp 17037 89
imp 17038 89
imp 237 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
= 939 15044
imp 17054 89
all 17055
imp 17056 89
+ 15049 260
= 132 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17057 17063
imp 17064 89
= 956 15059
imp 17066 89
all 17067
imp 17068 89
+ 15064 283
= 17 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17069 17075
imp 17076 89
imp 17077 89
imp 17065 17078
imp 17079 89
imp 17080 89
imp 15042 17081
imp 17082 89
imp 17083 89
imp 253 17084
imp 17085 89
imp 17086 89
imp 237 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
* 293 1
+ 1945 17102
= 117 17103
* 1 889
+ 5 17105
= 17 17106
imp 17107 89
imp 17104 17108
imp 17109 89
imp 17110 89
imp 17101 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17053 17119
all 17120
imp 9374 1695
imp 17122 89
imp 17123 89
imp 253 17124
imp 17125 89
imp 17126 89
imp 237 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 1719 4289
all 17142
all 17143
all 17144
imp 17145 1798
imp 17146 89
imp 17147 89
imp 253 17148
imp 17149 89
imp 17150 89
imp 237 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
+ 1587 3844
= 117 17166
* 1 896
+ 5 17168
= 17 17169
imp 17170 89
imp 17167 17171
imp 17172 89
imp 17173 89
imp 17165 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17141 17182
all 17183
all 17184
+ 4146 897
s 17186
+ 17187 1
= 17188 302
imp 17189 89
all 17190
imp 17191 89
+ 307 17186
= 267 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
imp 17192 17198
imp 17199 89
imp 17200 4179
imp 17201 89
imp 292 17202
imp 276 17203
imp 1000 17204
all 17205
all 17206
all 17207
imp 17208 1695
imp 17209 89
imp 17210 89
imp 253 17211
imp 17212 89
imp 17213 89
imp 237 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
+ 4429 1723
s 17229
+ 17230 1
= 17231 302
imp 17232 89
all 17233
imp 17234 89
+ 307 17229
= 267 17236
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 17235 17241
imp 17242 89
imp 17243 4460
imp 17244 89
imp 292 17245
imp 276 17246
imp 1719 17247
all 17248
all 17249
all 17250
imp 17251 1798
imp 17252 89
imp 17253 89
imp 253 17254
imp 17255 89
imp 17256 89
imp 237 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
+ 913 1819
= 117 17272
* 1 894
+ 5 17274
= 17 17275
imp 17276 89
imp 17273 17277
imp 17278 89
imp 17279 89
imp 17271 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17228 17288
all 17289
all 17290
all 17291
spec 1841 260 3301
spec 17292 283 17293
spec 17185 117 17294
spec 17121 17 17295
spec 16990 5 17296
mp 16352 17297 3301
* 295 117
+ 17299 17
* 2804 1
+ 17300 17301
+ 10743 132
* 2806 1
+ 17303 17304
= 17302 17305
imp 17306 89
all 17307
imp 17308 89
imp 14915 89
= 117 8654
imp 17311 89
imp 15019 17312
imp 17313 89
imp 17314 89
all 17315
= 174 996
imp 17317 89
all 17318
imp 17319 89
imp 17320 2530
all 17321
all 17322
= 956 16315
imp 17324 89
all 17325
imp 17326 89
+ 16320 283
= 17 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17327 17333
imp 17334 89
imp 17335 89
imp 17323 17336
imp 17337 89
imp 17338 89
imp 1095 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
= 174 3578
imp 17348 89
all 17349
imp 17350 89
imp 17351 14992
all 17352
all 17353
= 255 16889
imp 17355 89
all 17356
imp 17357 89
+ 16894 117
= 17 17359
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 17358 17364
imp 17365 89
imp 17366 89
imp 17354 17367
imp 17368 89
imp 17369 89
imp 1095 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
= 5 8687
imp 17379 89
imp 15142 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17378 17385
imp 1170 15115
all 17387
all 17388
imp 17389 1281
imp 17390 89
imp 17391 89
imp 1095 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 1296 15239
all 17401
all 17402
imp 17403 1331
imp 17404 89
imp 17405 89
imp 1095 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
= 5 8713
imp 17415 89
imp 17414 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17400 17421
all 17422
spec 1353 260 3301
spec 17423 283 17424
spec 17386 17 17425
mp 17347 17426 3301
+ 15511 15023
= 17428 15028
imp 17429 89
all 17430
imp 17431 89
+ 4754 5
+ 17433 15023
+ 4407 117
+ 17435 15027
= 17434 17436
imp 17437 89
all 17438
= 1889 14925
imp 17440 89
all 17441
imp 17442 89
+ 14930 267
= 132 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
= 939 14940
imp 17452 89
all 17453
imp 17454 89
+ 14945 260
= 17 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17455 17461
imp 17462 89
imp 17463 89
imp 17451 17464
imp 17465 89
imp 17466 89
imp 14923 17467
imp 17468 89
imp 17469 89
imp 253 17470
imp 17471 89
imp 17472 89
imp 237 17473
imp 17474 89
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
= 2738 15044
imp 17488 89
all 17489
imp 17490 89
+ 15049 295
= 132 17492
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 17491 17497
imp 17498 89
= 1889 15059
imp 17500 89
all 17501
imp 17502 89
+ 15064 267
= 17 17504
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 17503 17509
imp 17510 89
imp 17511 89
imp 17499 17512
imp 17513 89
imp 17514 89
imp 15042 17515
imp 17516 89
imp 17517 89
imp 253 17518
imp 17519 89
imp 17520 89
imp 237 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
* 896 117
+ 17536 5
+ 17537 15146
* 293 117
+ 17539 132
+ 17540 15150
= 17538 17541
imp 17542 89
all 17543
imp 17544 89
imp 15142 17545
imp 17535 17546
= 2722 15168
imp 17548 89
all 17549
imp 17550 89
+ 15173 293
= 132 17552
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
imp 17551 17557
imp 17558 89
imp 17559 15197
imp 17560 89
imp 17561 89
imp 15166 17562
imp 17563 89
imp 17564 89
imp 253 17565
imp 17566 89
imp 17567 89
imp 237 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
+ 4754 283
+ 17583 15274
= 15271 17584
imp 17585 89
all 17586
imp 17587 89
imp 15266 17588
imp 17582 17589
all 17590
= 255 3216
imp 17592 89
all 17593
imp 17594 89
imp 17595 4464
all 17596
all 17597
all 17598
* 3236 117
s 17600
= 1889 17601
imp 17602 89
all 17603
imp 17604 89
* 1 17601
+ 17606 267
= 132 17607
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 17605 17612
imp 17613 89
= 939 3238
imp 17615 89
all 17616
imp 17617 89
+ 3243 260
= 17 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17618 17624
imp 17625 89
imp 17626 89
imp 17614 17627
imp 17628 89
imp 17629 89
imp 17599 17630
imp 17631 89
imp 17632 89
imp 253 17633
imp 17634 89
imp 17635 89
imp 237 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
= 174 1720
imp 17651 89
all 17652
imp 17653 89
imp 17654 15322
all 17655
all 17656
= 255 15059
imp 17658 89
all 17659
imp 17660 89
+ 15064 117
= 17 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17661 17667
imp 17668 89
imp 17669 89
imp 17657 17670
imp 17671 89
imp 17672 89
imp 1095 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 15349
imp 17650 17682
all 17683
all 17684
spec 17685 17 3301
spec 17591 5 17686
spec 17547 1 17687
mp 17487 17688 3301
mp 15019 17689 3301
* 896 260
+ 17691 283
+ 17692 15146
* 293 260
+ 17694 267
+ 17695 15150
= 17693 17696
imp 17697 89
all 17698
imp 17699 89
* 894 267
+ 17701 260
+ 17702 15270
* 889 267
+ 17704 5
+ 17705 15274
= 17703 17706
imp 17707 89
all 17708
imp 17709 89
* 117 889
+ 17711 4579
subst 11187 260 17712 3301 11189
+ 1848 260
+ 17714 15270
* 283 894
* 896 132
+ 17716 17717
+ 1571 17718
+ 17719 15274
= 17715 17720
imp 17721 89
all 17722
imp 17723 89
* 17 889
+ 117 17725
subst 11582 283 17726 3301 11832
* 132 894
+ 283 17728
* 894 17729
+ 17730 5
+ 17731 15270
* 889 17729
+ 17733 17718
+ 17734 15274
= 17732 17735
imp 17736 89
all 17737
imp 17738 89
= 1 283
refl 132
law 17741
subst 17740 132 1297 3301 17742
* 889 17726
+ 17744 1297
+ 12460 17
* 15022 17746
+ 17745 17747
* 295 17726
+ 17749 17712
* 15026 17746
+ 17750 17751
= 17748 17752
* 117 896
+ 132 17754
* 896 17755
+ 17756 294
+ 17757 15146
* 293 17755
* 132 896
* 889 117
+ 17760 17761
+ 17759 17762
+ 17763 15150
= 17758 17764
imp 17765 89
spec 17766 17746 3301
+ 15731 117
* 15145 17768
+ 17757 17769
= 17770 1
* 4244 17
+ 17761 17772
+ 17773 296
+ 17774 17747
* 4246 117
+ 17717 17776
+ 17777 4579
+ 17778 17769
= 17779 1
* 295 17434
+ 17761 4579
* 3064 17
+ 17 17783
+ 17782 17784
+ 17781 17785
+ 17536 17
* 15145 5
+ 17787 17788
* 293 17789
+ 17717 17761
* 3414 117
+ 117 17792
+ 17791 17793
+ 17790 17794
= 17795 1
* 295 17436
+ 17797 17785
* 15149 5
+ 17540 17799
* 293 17800
+ 17801 17794
= 17802 1
* 295 2671
* 1 17804
* 17 3995
+ 12011 17711
+ 294 17807
+ 17806 17808
+ 12831 17809
+ 17 17810
+ 17805 17811
+ 8687 17812
* 15149 17768
+ 17763 17814
= 1 17815
= 17815 1
+ 17 12831
+ 17805 17818
+ 8687 17819
+ 17809 17820
* 117 4024
* 132 293
+ 17823 17760
+ 17711 17824
+ 17822 17825
* 293 15148
* 5 17827
* 117 15148
+ 117 17829
+ 17828 17830
+ 316 17831
+ 17826 17832
= 17833 1
+ 12831 17808
+ 17 17835
+ 17805 17836
+ 8687 17837
+ 17806 17838
+ 17829 17825
+ 117 17840
+ 17828 17841
+ 316 17842
+ 17822 17843
= 17844 1
+ 17806 17837
+ 8687 17846
+ 17822 17842
+ 316 17848
+ 316 1
= 17849 17850
= 17848 1
+ 17806 17836
+ 17805 17853
+ 17822 17841
+ 17828 17855
+ 17828 1
= 17856 17857
= 17855 1
+ 17806 17835
+ 17 17860
+ 17822 17840
+ 117 17862
= 17863 118
+ 17829 1
+ 17822 17865
+ 17822 1
+ 17829 17867
= 17866 17868
* 889 894
* 132 17870
+ 17871 8
+ 17871 1
+ 5 17873
= 17872 17874
all 17875
spec 34 17806 3301
spec 17876 12831 17877
spec 17869 17808 17878
refl 17861
law 17880
subst 17864 17860 17810 17879 17881
+ 17822 118
+ 117 17867
= 17883 17884
spec 17876 17 17877
spec 17885 17835 17886
subst 17859 17861 17811 17882 17887
refl 17854
law 17889
subst 17858 17853 17811 17888 17890
+ 17822 17857
+ 17828 17867
= 17892 17893
spec 17876 17805 17877
spec 17894 17836 17895
subst 17852 17854 17812 17891 17896
refl 17847
law 17898
subst 17851 17846 17812 17897 17899
+ 17822 17850
+ 316 17867
= 17901 17902
spec 17876 8687 17877
spec 17903 17837 17904
subst 17845 17847 17813 17900 17905
+ 17808 17820
+ 17806 17907
+ 17825 17832
+ 17822 17909
= 17910 17867
= 17909 1
+ 12831 17807
+ 17 17913
+ 17805 17914
+ 8687 17915
+ 294 17916
+ 17829 17824
+ 117 17918
+ 17828 17919
+ 316 17920
+ 17711 17921
= 17922 1
+ 294 17915
+ 8687 17924
+ 17711 17920
+ 316 17926
= 17927 17850
= 17926 1
+ 294 17914
+ 17805 17930
+ 17711 17919
+ 17828 17932
= 17933 17857
= 17932 1
+ 294 17913
+ 17 17936
+ 17711 17918
+ 117 17938
= 17939 118
+ 17711 17865
+ 17711 1
+ 17829 17942
= 17941 17943
+ 17760 8
+ 17760 1
+ 5 17946
= 17945 17947
all 17948
spec 34 294 3301
spec 17949 12831 17950
spec 17944 17807 17951
refl 17937
law 17953
subst 17940 17936 17835 17952 17954
+ 17711 118
+ 117 17942
= 17956 17957
spec 17949 17 17950
spec 17958 17913 17959
subst 17935 17937 17836 17955 17960
refl 17931
law 17962
subst 17934 17930 17836 17961 17963
+ 17711 17857
+ 17828 17942
= 17965 17966
spec 17949 17805 17950
spec 17967 17914 17968
subst 17929 17931 17837 17964 17969
refl 17925
law 17971
subst 17928 17924 17837 17970 17972
+ 17711 17850
+ 316 17942
= 17974 17975
spec 17949 8687 17950
spec 17976 17915 17977
subst 17923 17925 17838 17973 17978
+ 17807 17820
+ 294 17980
+ 17824 17832
+ 17711 17982
= 17983 17942
= 17982 1
+ 12831 17711
+ 17 17986
+ 17805 17987
+ 8687 17988
+ 12011 17989
+ 17829 17760
+ 117 17991
+ 17828 17992
+ 316 17993
+ 17823 17994
= 17995 1
+ 12011 17988
+ 8687 17997
+ 17823 17993
+ 316 17999
= 18000 17850
= 17999 1
+ 12011 17987
+ 17805 18003
+ 17823 17992
+ 17828 18005
= 18006 17857
= 18005 1
+ 12011 17986
+ 17 18009
+ 17823 17991
+ 117 18011
= 18012 118
+ 17823 17865
+ 17823 1
+ 17829 18015
= 18014 18016
* 283 889
+ 18018 8
+ 18018 1
+ 5 18020
= 18019 18021
all 18022
spec 34 12011 3301
spec 18023 12831 18024
spec 18017 17711 18025
refl 18010
law 18027
subst 18013 18009 17913 18026 18028
+ 17823 118
+ 117 18015
= 18030 18031
spec 18023 17 18024
spec 18032 17986 18033
subst 18008 18010 17914 18029 18034
refl 18004
law 18036
subst 18007 18003 17914 18035 18037
+ 17823 17857
+ 17828 18015
= 18039 18040
spec 18023 17805 18024
spec 18041 17987 18042
subst 18002 18004 17915 18038 18043
refl 17998
law 18045
subst 18001 17997 17915 18044 18046
+ 17823 17850
+ 316 18015
= 18048 18049
spec 18023 8687 18024
spec 18050 17988 18051
subst 17996 17998 17916 18047 18052
+ 17711 17820
+ 12011 18054
+ 17760 17832
+ 17823 18056
= 18057 18015
= 18056 1
+ 17711 17819
+ 8687 18060
+ 17760 17831
+ 316 18062
= 18063 17850
= 18062 1
+ 17711 17818
+ 17805 18066
+ 17760 17830
+ 17828 18068
= 18069 17857
= 18068 1
+ 17711 12831
+ 17 18072
+ 17760 17829
+ 117 18074
= 18075 118
+ 1 17760
= 17946 18077
spec 15 17711 3301
spec 18078 12831 18079
refl 18073
law 18081
subst 18076 18072 17986 18080 18082
+ 17760 118
+ 117 17946
= 18084 18085
+ 17716 8
+ 17716 1
+ 5 18088
= 18087 18089
all 18090
spec 34 17711 3301
spec 18091 17 18092
spec 18086 12831 18093
subst 18071 18073 17987 18083 18094
refl 18067
law 18096
subst 18070 18066 17987 18095 18097
+ 17760 17857
+ 17828 17946
= 18099 18100
spec 18091 17805 18092
spec 18101 17818 18102
subst 18065 18067 17988 18098 18103
refl 18061
law 18105
subst 18064 18060 17988 18104 18106
+ 17760 17850
+ 316 17946
= 18108 18109
spec 18091 8687 18092
spec 18110 17819 18111
subst 18059 18061 17989 18107 18112
refl 18055
law 18114
subst 18058 18054 17989 18113 18115
+ 17824 1
+ 17823 17946
= 18117 18118
+ 18018 5
+ 18120 1
= 18121 18019
all 18122
spec 23 12011 3301
spec 18123 17711 18124
spec 18119 17820 18125
subst 17985 18055 17990 18116 18126
subst 17985 17990 17916 18053 18127
refl 17981
law 18129
subst 17984 17980 17916 18128 18130
+ 17825 1
+ 17711 18117
= 18132 18133
+ 17760 5
+ 18135 1
= 18136 17945
all 18137
spec 23 294 3301
spec 18138 17807 18139
spec 18134 17820 18140
subst 17912 17981 17917 18131 18141
subst 17912 17917 17838 17979 18142
refl 17908
law 18144
subst 17911 17907 17838 18143 18145
+ 17826 1
+ 17822 18132
= 18147 18148
+ 17871 5
+ 18150 1
= 18151 17872
all 18152
spec 23 17806 3301
spec 18153 17808 18154
spec 18149 17820 18155
subst 17834 17908 17839 18146 18156
subst 17834 17839 17813 17906 18157
+ 17809 17751
+ 17826 17814
= 18160 18147
= 17814 1
+ 8687 17
* 15701 18163
+ 51 15148
+ 316 117
* 18165 18166
= 18167 1
+ 17805 12831
+ 18163 18169
+ 17828 17829
+ 18166 18171
= 18172 1
+ 17 18169
+ 8687 18174
+ 117 18171
+ 316 18176
= 18177 17850
+ 117 17857
+ 17828 118
= 18179 18180
spec 8382 17805 8383
spec 18181 12831 18182
refl 18175
law 18184
subst 18178 18174 17819 18183 18185
+ 18166 1
+ 316 118
= 18187 18188
+ 17725 5
+ 18190 1
+ 17725 8
= 18191 18192
all 18193
spec 23 8687 3301
spec 18194 17 18195
spec 18189 18169 18196
subst 18173 18175 17820 18186 18197
* 51 18163
* 2671 18163
+ 18199 18200
* 51 18166
* 15148 18166
+ 18202 18203
= 18204 1
+ 18163 18200
+ 18166 18203
= 18207 18187
= 18203 1
* 2671 8687
* 2671 17
+ 18210 18211
* 15148 316
* 15148 117
+ 18213 18214
= 18215 1
+ 17805 18211
+ 17828 18214
= 18218 17857
= 18214 1
* 295 12964
* 117 293
* 293 18222
= 18223 1
* 12964 295
* 18222 1
* 117 17102
= 18226 18227
spec 10628 295 10629
spec 18228 295 18229
* 4407 295
* 17539 293
= 18232 8713
= 17102 8713
spec 66 295 3301
spec 18234 17 18235
refl 18231
law 18237
subst 18233 4407 12964 18236 18238
= 1 18232
* 17539 1
* 293 391
= 18241 18242
* 1571 1
* 889 59
= 18244 18245
all 18246
spec 86 295 3301
spec 18247 17 18248
spec 18243 295 18249
subst 18240 18231 18221 18250 18238
subst 18224 18231 18225 18239 18251
subst 18224 18225 12831 18230 18252
* 295 4407
* 293 17539
= 18255 17102
refl 18254
law 18257
subst 18256 4407 12964 18236 18258
* 15148 1
* 293 17102
= 18260 18261
spec 18247 295 18248
spec 18262 17 18263
subst 18220 18254 18221 18259 18264
subst 18220 18221 12831 18253 18265
refl 18217
law 18267
subst 18219 18211 12831 18266 18268
+ 1 18214
= 18215 18270
= 18213 1
* 1 2671
* 295 18273
* 5 15148
* 293 18275
= 18276 1
* 8687 2671
* 316 1
* 5 17102
= 18279 18280
spec 85 295 11935
spec 18281 2671 18282
* 12460 2671
* 15731 15148
* 1 15148
= 18285 18286
spec 18234 1 18235
refl 18284
law 18289
subst 18287 12460 8687 18288 18290
= 1 18285
spec 18247 1 18248
spec 15734 2671 18293
subst 18292 18284 18274 18294 18290
subst 18277 18284 18278 18291 18295
subst 18277 18278 17805 18283 18296
* 295 8687
* 295 18298
* 293 316
* 293 18300
= 18301 17102
= 18300 1
* 8687 295
spec 18281 295 18282
* 12460 295
* 15731 293
= 18307 8713
refl 18306
law 18309
subst 18308 12460 8687 18288 18310
= 1 18307
spec 15734 295 18293
subst 18312 18306 18298 18313 18310
subst 18303 18306 18304 18311 18314
subst 18303 18304 18273 18305 18315
refl 18299
law 18317
subst 18302 18298 18273 18316 18318
spec 18262 8687 18263
subst 18272 18299 18274 18319 18320
subst 18272 18274 17805 18297 18321
refl 18212
law 18323
subst 18271 18210 17805 18322 18324
subst 18216 18217 18169 18269 18325
* 15148 17850
+ 18213 18260
= 18327 18328
* 4244 8
* 4244 5
* 4244 1
+ 18331 18332
= 18330 18333
all 18334
spec 74 2671 3301
spec 18335 8687 18336
spec 18329 17 18337
subst 18209 18212 18169 18326 18338
refl 18206
law 18340
subst 18208 18200 18169 18339 18341
+ 1 18203
= 18204 18343
= 18202 1
* 51 8687
+ 18346 11688
* 51 316
+ 18348 223
= 18349 1
+ 8687 11688
+ 316 223
= 18352 17850
refl 18351
law 18354
subst 18353 11688 17 11695 18355
= 18349 11699
spec 56 8687 3301
refl 18347
law 18359
subst 18357 18346 8687 18358 18360
subst 18350 18351 18163 18356 18361
* 51 17850
+ 18348 55
= 18363 18364
spec 10553 8687 10554
spec 18365 17 18366
subst 18345 18347 18163 18362 18367
refl 18201
law 18369
subst 18344 18199 18163 18368 18370
subst 18205 18206 18170 18342 18371
* 18165 1
+ 55 18260
= 18373 18374
spec 10568 2671 10569
spec 18375 18163 18376
subst 18168 18201 18170 18372 18377
subst 18168 18170 17820 18198 18378
* 15701 17746
* 18165 17768
= 18381 18373
= 17768 7747
refl 17746
law 18384
subst 18383 12460 8687 18288 18385
refl 18380
law 18387
subst 18382 17746 18163 18386 18388
* 1 17768
= 17814 18390
+ 15148 1
+ 1 15148
= 18392 18393
spec 15 2671 3301
spec 18394 51 18395
refl 17751
law 18397
subst 18391 15026 15701 18396 18398
subst 18162 18380 18164 18389 18399
subst 18162 18164 17820 18379 18400
refl 18159
law 18402
subst 18161 17751 17820 18401 18403
+ 1 17814
= 17815 18405
= 17763 1
+ 17806 12011
+ 294 17711
+ 18408 18409
+ 17822 17823
+ 17711 17760
+ 18411 18412
= 18413 1
+ 12011 18409
+ 17806 18415
+ 17823 18412
+ 17822 18417
= 18418 17867
+ 17823 17942
+ 17711 18015
= 18420 18421
spec 18023 294 18024
spec 18422 17711 18423
refl 18416
law 18425
subst 18419 18415 17808 18424 18426
+ 18411 1
+ 17822 18015
= 18428 18429
spec 18153 12011 18154
spec 18430 18409 18431
subst 18414 18416 17809 18427 18432
+ 18408 17712
+ 18411 17762
= 18435 18428
= 17762 1
+ 17711 294
spec 18078 294 18079
= 17762 17946
= 3844 17105
spec 66 293 3301
spec 18441 17 18442
refl 17712
law 18444
subst 18440 4579 294 18443 18445
subst 18437 18438 18409 18439 18446
refl 18434
law 18448
subst 18436 17712 18409 18447 18449
+ 1 17762
= 17763 18451
= 17759 1
+ 17725 117
* 295 18454
+ 17754 132
* 293 18456
= 18457 1
* 295 17725
+ 18459 17299
* 293 17754
+ 18461 14904
= 18462 1
+ 17806 17299
+ 17822 14904
= 18465 17867
spec 18234 117 18235
refl 18464
law 18468
subst 18466 17299 12011 18467 18469
+ 1 14904
= 18462 18471
= 18461 1
* 12964 889
spec 18228 889 18229
* 4407 889
* 17539 896
= 18477 17168
refl 18476
law 18479
subst 18478 4407 12964 18236 18480
= 1 18477
spec 18243 889 18249
subst 18482 18476 18459 18483 18480
subst 18473 18476 18474 18481 18484
subst 18473 18474 17806 18475 18485
refl 18460
law 18487
subst 18472 18459 17806 18486 18488
subst 18463 18464 18408 18470 18489
+ 17754 1
* 293 18491
+ 18461 17102
= 18492 18493
* 889 8
+ 1571 3844
= 18495 18496
all 18497
spec 74 295 3301
spec 18498 17725 18499
spec 18494 117 18500
subst 18458 18460 18408 18490 18501
= 17759 17102
spec 8390 17725 8391
refl 17749
law 18505
subst 18503 17726 18454 18504 18506
subst 18453 18455 18408 18502 18507
refl 17750
law 18509
subst 18452 17749 18408 18508 18510
subst 18407 18434 18410 18450 18511
subst 18407 18410 17809 18433 18512
refl 17752
law 18514
subst 18406 17750 17809 18513 18515
subst 17817 18159 17821 18404 18516
subst 17817 17821 17813 18158 18517
subst 17816 17752 17813 18518 18515
+ 12831 12011
+ 17805 18520
+ 8687 18521
+ 17806 18409
+ 17 18523
+ 18522 18524
+ 17829 17823
+ 17828 18526
+ 316 18527
+ 17822 18412
+ 117 18529
+ 18528 18530
= 18531 1
+ 18521 18524
+ 8687 18533
+ 18527 18530
+ 316 18535
= 18536 17850
= 18535 1
+ 18520 18524
+ 17805 18539
+ 18526 18530
+ 17828 18541
= 18542 17857
= 18541 1
+ 17 17809
+ 12831 18545
+ 17829 118
+ 117 17865
= 18547 18548
* 132 4244
+ 18550 8
+ 18550 1
+ 5 18552
= 18551 18553
all 18554
spec 34 12831 3301
spec 18555 17 18556
spec 18549 17809 18557
+ 12011 18524
+ 12831 18559
+ 17823 18530
+ 17829 18561
= 18562 17865
= 18561 1
+ 12011 18523
+ 17 18565
+ 17823 18529
+ 117 18567
= 18568 118
= 18567 1
+ 17823 17867
= 18571 18429
spec 18023 17806 18024
spec 18572 18409 18573
subst 18570 18416 17809 18427 18574
refl 18566
law 18576
subst 18569 18565 17809 18575 18577
spec 18032 18523 18033
subst 18564 18566 18545 18578 18579
refl 18560
law 18581
subst 18563 18559 18545 18580 18582
+ 18526 1
= 18584 18016
+ 18550 5
+ 18586 1
= 18587 18551
all 18588
spec 23 12831 3301
spec 18589 12011 18590
spec 18585 18524 18591
subst 18544 18560 18546 18583 18592
subst 18544 18546 17811 18558 18593
refl 18540
law 18595
subst 18543 18539 17811 18594 18596
+ 18527 1
+ 17828 18584
= 18598 18599
* 889 4244
* 17 18601
+ 18602 5
+ 18603 1
+ 18602 8
= 18604 18605
all 18606
spec 23 17805 3301
spec 18607 18520 18608
spec 18600 18524 18609
subst 18538 18540 17812 18597 18610
refl 18534
law 18612
subst 18537 18533 17812 18611 18613
+ 18528 1
+ 316 18598
= 18615 18616
spec 18194 18521 18195
spec 18617 18524 18618
subst 18532 18534 17813 18614 18619
+ 18522 17785
+ 18528 17794
= 18622 18615
= 17794 1
+ 17 17806
+ 18409 18625
+ 117 17822
+ 18412 18627
= 18628 1
+ 17806 17711
+ 17 18630
+ 294 18631
+ 17822 17760
+ 117 18633
+ 17711 18634
= 18635 1
+ 294 18630
+ 17 18637
+ 17711 18633
+ 117 18639
= 18640 118
+ 17711 17867
+ 17822 17942
= 18642 18643
spec 17949 17806 17950
spec 18644 17711 18645
refl 18638
law 18647
subst 18641 18637 18523 18646 18648
spec 17958 18630 17959
subst 18636 18638 18524 18649 18650
+ 17711 18625
+ 294 18652
+ 17760 18627
+ 17711 18654
= 18655 17942
= 18654 1
+ 17711 17806
+ 17 18658
+ 17760 17822
+ 117 18660
= 18661 118
spec 18078 17806 18079
refl 18659
law 18664
subst 18662 18658 18630 18663 18665
spec 18086 17806 18093
subst 18657 18659 18631 18666 18667
refl 18653
law 18669
subst 18656 18652 18631 18668 18670
+ 18412 1
+ 17711 17946
= 18672 18673
spec 18138 17711 18139
spec 18674 18625 18675
subst 18629 18653 18632 18671 18676
subst 18629 18632 18524 18651 18677
+ 18409 17784
+ 18412 17793
= 18680 18672
= 17793 118
= 17792 1
* 3995 17
* 4024 117
= 18685 1
* 295 4754
* 293 17536
= 18688 17102
= 3854 17168
spec 66 889 3301
spec 18690 17 18691
refl 18687
law 18693
subst 18689 4754 17725 18692 18694
* 4024 1
* 293 3854
= 18696 18697
spec 18247 889 18248
spec 18698 17 18699
subst 18686 18687 18459 18695 18700
subst 18686 18459 17806 18486 18701
= 17792 1343
spec 18690 295 18691
refl 17783
law 18705
subst 18703 3064 3995 18704 18706
subst 18683 18684 17806 18702 18707
refl 17784
law 18709
subst 18682 17783 17806 18708 18710
refl 18679
law 18712
subst 18681 17784 18625 18711 18713
+ 1 17793
= 17794 18715
= 17791 1
+ 1 17761
= 17791 18718
spec 18690 117 18691
refl 17782
law 18721
subst 18719 17761 17711 18720 18722
subst 18717 17712 18438 18446 18723
subst 18717 18438 18409 18439 18724
refl 17785
law 18726
subst 18716 17782 18409 18725 18727
subst 18624 18679 18626 18714 18728
subst 18624 18626 18524 18678 18729
refl 18621
law 18731
subst 18623 17785 18524 18730 18732
+ 1 17794
= 17802 18734
= 17801 1
+ 12964 117
+ 18273 18737
+ 1 18738
* 295 18739
+ 18222 132
+ 18275 18741
+ 5 18742
* 293 18743
= 18744 1
* 295 18738
+ 12460 18746
* 293 18742
+ 15731 18748
= 18749 1
+ 8687 18746
+ 316 18748
= 18752 17850
= 18748 1
* 295 18737
+ 18274 18755
* 293 18741
+ 18276 18757
= 18758 1
+ 17805 18755
+ 17828 18757
= 18761 17857
= 18757 1
+ 18221 17299
+ 18223 14904
= 18765 1
+ 12831 17299
+ 17829 14904
= 18768 17865
refl 18767
law 18770
subst 18769 17299 12011 18467 18771
= 18765 18471
refl 18764
law 18774
subst 18773 18221 12831 18253 18775
subst 18766 18767 18520 18772 18776
+ 18222 1
* 293 18778
+ 18223 17102
= 18779 18780
spec 18498 12964 18499
spec 18781 117 18782
subst 18763 18764 18520 18777 18783
refl 18760
law 18785
subst 18762 18755 18520 18784 18786
+ 1 18757
= 18758 18788
refl 18756
law 18790
subst 18789 18274 17805 18297 18791
subst 18759 18760 18521 18787 18792
+ 18275 1
* 293 18794
+ 18276 17102
= 18795 18796
spec 18498 18273 18499
spec 18797 18737 18798
subst 18754 18756 18521 18793 18799
refl 18751
law 18801
subst 18753 18746 18521 18800 18802
+ 1 18748
= 18749 18804
refl 18747
law 18806
subst 18805 12460 8687 18288 18807
subst 18750 18751 18522 18803 18808
* 293 8
+ 15731 17102
= 18810 18811
spec 18498 1 18499
spec 18812 18738 18813
subst 18745 18747 18522 18809 18814
= 17801 17102
= 17800 1
+ 1 18273
+ 18737 18818
+ 5 18275
+ 18741 18820
= 18821 1
+ 18273 117
+ 1 18823
+ 12964 18824
+ 18275 132
+ 5 18826
+ 18222 18827
= 18828 1
+ 12964 18823
+ 1 18830
+ 18222 18826
+ 5 18832
= 18833 8
+ 18222 18794
+ 18275 18778
= 18835 18836
* 132 889
+ 18838 8
+ 18838 1
+ 5 18840
= 18839 18841
all 18842
spec 34 12964 3301
spec 18843 18273 18844
spec 18837 117 18845
refl 18831
law 18847
subst 18834 18830 18738 18846 18848
+ 18222 8
+ 5 18778
= 18850 18851
spec 18843 1 18844
spec 18852 18823 18853
subst 18829 18831 18739 18849 18854
+ 117 18818
+ 12964 18856
+ 132 18820
+ 18222 18858
= 18859 18778
= 18858 1
+ 117 18273
+ 1 18862
+ 132 18275
+ 5 18864
= 18865 8
spec 8390 18273 8391
refl 18863
law 18868
subst 18866 18862 18823 18867 18869
spec 8381 18273 15628
subst 18861 18863 18824 18870 18871
refl 18857
law 18873
subst 18860 18856 18824 18872 18874
+ 18741 1
+ 18222 133
= 18876 18877
+ 18838 5
+ 18879 1
= 18880 18839
all 18881
spec 23 12964 3301
spec 18882 117 18883
spec 18878 18818 18884
subst 18822 18857 18825 18875 18885
subst 18822 18825 18739 18855 18886
+ 18737 15027
+ 18741 17799
= 18889 18876
= 17799 1
* 18165 5
= 18892 1
* 15148 5
+ 239 18894
= 18895 1
+ 1 15747
+ 5 18894
= 18898 8
= 18894 1
* 293 15731
= 18901 17102
refl 15748
law 18903
subst 18902 12460 8687 18288 18904
spec 18262 1 18263
subst 18900 15748 18298 18905 18906
subst 18900 18298 18273 18316 18907
refl 18897
law 18909
subst 18899 15747 18273 18908 18910
+ 1 18894
= 18895 18912
refl 15765
law 18914
subst 18913 55 1 15759 18915
subst 18896 18897 18818 18911 18916
spec 18375 1 18376
subst 18893 15765 18818 18917 18918
= 17799 64
refl 15027
law 18921
subst 18920 15026 15701 18396 18922
subst 18891 15764 18818 18919 18923
refl 18888
law 18925
subst 18890 15027 18818 18924 18926
+ 1 17799
= 17800 18928
= 17540 8389
refl 17435
law 18931
subst 18930 4407 12964 18236 18932
refl 17436
law 18934
subst 18929 17435 18737 18933 18935
subst 18817 18888 18819 18927 18936
subst 18817 18819 18739 18887 18937
refl 17797
law 18939
subst 18816 17436 18739 18938 18940
subst 18736 18740 18522 18815 18941
refl 17798
law 18943
subst 18735 17797 18522 18942 18944
subst 17803 18621 18525 18733 18945
subst 17803 18525 17813 18620 18946
subst 17803 17813 17752 18519 18947
+ 17102 17794
= 18949 17802
= 1 17789
refl 17434
law 18952
subst 18951 17434 17436 3301 18953
subst 18950 17436 17434 18954 18944
subst 17796 17798 17752 18948 18955
+ 17717 1343
+ 18957 4579
+ 18958 17769
= 18959 17795
= 1 4246
refl 4244
law 18962
subst 18961 4244 3062 3301 18963
* 4247 117
+ 17717 18965
+ 18966 4579
+ 18967 17769
= 18968 1
* 295 3995
* 1 18970
+ 17806 18523
+ 17 18972
+ 1297 18973
+ 18971 18974
+ 18971 18975
= 1 17795
+ 1297 17806
+ 18971 18978
+ 18971 18979
+ 18980 18524
* 293 4024
* 5 18982
+ 294 17822
+ 18983 18984
+ 18983 18985
+ 18986 18530
= 18987 1
+ 18979 18524
+ 18971 18989
+ 18985 18530
+ 18983 18991
+ 18983 1
= 18992 18993
= 18991 1
+ 18978 18524
+ 18971 18996
+ 18984 18530
+ 18983 18998
= 18999 18993
= 18998 1
+ 17806 18524
+ 1297 19002
+ 17822 18530
+ 294 19004
+ 294 1
= 19005 19006
spec 17885 18523 17886
refl 19003
law 19009
subst 19007 19002 18973 19008 19010
+ 18984 1
+ 294 17867
= 19012 19013
+ 17711 5
+ 19015 1
+ 17711 8
= 19016 19017
all 19018
spec 23 1297 3301
spec 19019 17806 19020
spec 19014 18524 19021
subst 19001 19003 18974 19011 19022
refl 18997
law 19024
subst 19000 18996 18974 19023 19025
+ 18985 1
+ 18983 19012
= 19027 19028
* 889 17870
* 17 19030
+ 19031 5
+ 19032 1
+ 19031 8
= 19033 19034
all 19035
spec 23 18971 3301
spec 19036 18978 19037
spec 19029 18524 19038
subst 18995 18997 18975 19026 19039
refl 18990
law 19041
subst 18994 18989 18975 19040 19042
+ 18986 1
+ 18983 19027
= 19044 19045
spec 19036 18979 19037
spec 19046 18524 19047
subst 18988 18990 18976 19043 19048
+ 18980 17785
+ 18986 17794
= 19051 19044
refl 19050
law 19053
subst 19052 17785 18524 18730 19054
= 17795 18734
= 17790 1
* 1 3995
+ 5 17725
+ 19058 19059
+ 19058 19060
* 295 19061
* 5 4024
+ 17 17754
+ 19063 19064
+ 19063 19065
* 293 19066
= 19067 1
* 295 19058
* 295 19060
+ 19069 19070
* 293 19063
* 293 19065
+ 19072 19073
= 19074 1
+ 18971 19070
+ 18983 19073
= 19077 18993
= 19073 1
* 295 19059
+ 19069 19080
* 293 19064
+ 19072 19082
= 19083 1
+ 18971 19080
+ 18983 19082
= 19086 18993
= 19082 1
+ 296 18459
+ 4579 18461
= 19090 1
+ 1297 18459
+ 294 18461
= 19093 19006
refl 19092
law 19095
subst 19094 18459 17806 18486 19096
+ 1 18461
= 19090 19098
spec 18234 5 18235
refl 19089
law 19101
subst 19099 296 1297 19100 19102
subst 19091 19092 18978 19097 19103
* 293 25
+ 4579 17102
= 19105 19106
spec 18498 5 18499
spec 19107 17725 19108
subst 19088 19089 18978 19104 19109
refl 19085
law 19111
subst 19087 19080 18978 19110 19112
+ 1 19082
= 19083 19114
= 19072 1
* 8687 3995
spec 18281 3995 18282
* 12460 3995
* 15731 4024
* 1 4024
= 19120 19121
refl 19119
law 19123
subst 19122 12460 8687 18288 19124
= 1 19120
spec 15734 3995 18293
subst 19126 19119 19069 19127 19124
subst 19116 19119 19117 19125 19128
subst 19116 19117 18971 19118 19129
refl 19081
law 19131
subst 19115 19069 18971 19130 19132
subst 19084 19085 18979 19113 19133
+ 19063 1
* 293 19135
+ 19072 17102
= 19136 19137
spec 18498 19058 18499
spec 19138 19059 19139
subst 19079 19081 18979 19134 19140
refl 19076
law 19142
subst 19078 19070 18979 19141 19143
+ 1 19073
= 19074 19145
refl 19071
law 19147
subst 19146 19069 18971 19130 19148
subst 19075 19076 18980 19144 19149
spec 19138 19060 19139
subst 19068 19071 18980 19150 19151
= 17790 17102
= 17789 1
+ 19058 19058
+ 19059 19155
+ 19063 19063
+ 19064 19157
= 19158 1
+ 19058 17725
+ 19058 19160
+ 5 19161
+ 19063 17754
+ 19063 19163
+ 17 19164
= 19165 1
+ 5 19160
+ 19058 19167
+ 17 19163
+ 19063 19169
= 19170 19135
+ 17 19135
+ 19063 25
= 19172 19173
spec 14452 19058 14453
spec 19174 17725 19175
refl 19168
law 19177
subst 19171 19167 19060 19176 19178
spec 19174 19160 19175
subst 19166 19168 19061 19179 19180
+ 17725 19155
+ 5 19182
+ 17754 19157
+ 17 19184
= 19185 25
= 19184 1
+ 17725 19058
+ 19058 19188
+ 17754 19063
+ 19063 19190
= 19191 19135
+ 1 17754
= 18491 19193
spec 15 17725 3301
spec 19194 19058 19195
refl 19189
law 19197
subst 19192 19188 19160 19196 19198
+ 17754 19135
+ 19063 18491
= 19200 19201
+ 17728 8
+ 17728 1
+ 5 19204
= 19203 19205
all 19206
spec 34 17725 3301
spec 19207 19058 19208
spec 19202 19058 19209
subst 19187 19189 19161 19199 19210
refl 19183
law 19212
subst 19186 19182 19161 19211 19213
+ 19064 1
+ 17 18491
= 19215 19216
spec 14478 17725 14479
spec 19217 19155 19218
subst 19159 19183 19162 19214 19219
subst 19159 19162 19061 19181 19220
+ 19059 15023
+ 19064 17788
= 19223 19215
= 17788 1
+ 3995 3995
* 19226 1
+ 4024 4024
* 19228 5
= 19229 1
* 3995 1
+ 19231 19231
* 4024 5
+ 19233 19233
= 19234 1
+ 19058 19231
+ 19063 19233
= 19237 19135
= 19233 1
* 295 17105
* 293 1587
= 19241 1
* 8687 889
spec 18281 889 18282
* 12460 889
* 15731 896
= 19246 17168
refl 19245
law 19248
subst 19247 12460 8687 18288 19249
= 1 19246
spec 15734 889 18293
subst 19251 19245 19240 19252 19249
subst 19242 19245 19243 19250 19253
subst 19242 19243 19058 19244 19254
* 295 3844
* 293 897
= 19257 17102
spec 18690 1 18691
refl 19256
law 19260
subst 19258 3844 17105 19259 19261
spec 18698 1 18699
subst 19239 19256 19240 19262 19263
subst 19239 19240 19058 19255 19264
refl 19236
law 19266
subst 19238 19231 19058 19265 19267
+ 1 19233
= 19234 19269
refl 19232
law 19271
subst 19270 19231 19058 19265 19272
subst 19235 19236 19155 19268 19273
* 19228 1
+ 18696 18696
= 19275 19276
+ 17870 5
* 19278 1
* 17870 1
+ 19280 59
= 19279 19281
all 19282
spec 80 3995 3301
spec 19283 3995 19284
spec 19277 1 19285
subst 19230 19232 19155 19274 19286
= 17788 64
= 15145 1
+ 889 889
* 19290 295
+ 896 896
* 19292 293
= 19293 1
+ 3064 3064
+ 3414 3414
= 19296 1
+ 3995 3064
+ 4024 3414
+ 4024 1
= 19299 19300
refl 19298
law 19302
subst 19301 3064 3995 18704 19303
+ 1 3414
= 19296 19305
refl 19295
law 19307
subst 19306 3064 3995 18704 19308
subst 19297 19298 19226 19304 19309
* 19292 1
+ 3854 3854
= 19311 19312
+ 894 5
* 19314 1
+ 3876 59
= 19315 19316
all 19317
spec 80 889 3301
spec 19318 889 19319
spec 19313 295 19320
subst 19294 19295 19226 19310 19321
= 15145 8713
= 4401 1
* 11684 889
* 11684 896
= 19326 1
* 51 889
+ 19328 19328
* 51 896
+ 19330 19330
= 19331 1
+ 889 19328
+ 896 19330
= 19334 5401
spec 56 889 3301
refl 19333
law 19337
subst 19335 19328 889 19336 19338
+ 1 19330
= 19331 19340
refl 19329
law 19342
subst 19341 19328 889 19336 19343
subst 19332 19333 19290 19339 19344
spec 11707 889 11708
subst 19327 19329 19290 19345 19346
= 4401 17168
refl 4099
law 19349
subst 19348 221 11684 11727 19350
subst 19324 19325 19290 19347 19351
refl 15022
law 19353
subst 19323 4099 19290 19352 19354
subst 19289 19291 19226 19322 19355
refl 15023
law 19357
subst 19288 15022 19226 19356 19358
subst 19225 19227 19155 19287 19359
refl 19222
law 19361
subst 19224 15023 19155 19360 19362
+ 1 17788
= 17789 19364
= 17787 1
spec 19194 5 19195
= 17787 42
refl 17433
law 19369
subst 19368 4754 17725 18692 19370
subst 19366 18190 19059 19367 19371
subst 19365 17433 19059 19372 18953
subst 19154 19222 19156 19363 19373
subst 19154 19156 19061 19221 19374
refl 17781
law 19376
subst 19153 17434 19061 19375 19377
subst 19057 19062 18980 19152 19378
refl 17786
law 19380
subst 19056 17781 18980 19379 19381
subst 17796 19050 18981 19055 19382
subst 17796 18981 18976 19049 19383
subst 18977 17786 18976 19384 19381
+ 17 18409
+ 1297 19386
+ 17806 17806
+ 18971 19388
+ 18971 19389
+ 19387 19390
+ 117 18412
+ 294 19392
+ 17822 17822
+ 18983 19394
+ 18983 19395
+ 19393 19396
= 19397 1
+ 18971 18973
+ 18971 19399
+ 1297 19400
+ 17822 18529
+ 117 19402
+ 18983 19403
+ 18983 19404
+ 294 19405
= 19406 1
+ 1297 19399
+ 18971 19408
+ 294 19404
+ 18983 19410
= 19411 18993
+ 294 18993
+ 18983 19006
= 19413 19414
+ 5 17942
= 19017 19416
all 19417
spec 34 1297 3301
spec 19418 18971 19419
spec 19415 18973 19420
refl 19409
law 19422
subst 19412 19408 18975 19421 19423
spec 19415 19399 19420
subst 19407 19409 18976 19424 19425
+ 19386 19390
+ 1297 19427
+ 19392 19396
+ 294 19429
= 19430 19006
= 19429 1
+ 18971 18972
+ 18971 19433
+ 17 19434
+ 18983 19402
+ 18983 19436
+ 117 19437
= 19438 1
+ 17 19433
+ 18971 19440
+ 117 19436
+ 18983 19442
= 19443 18993
+ 117 18993
+ 18983 118
= 19445 19446
spec 8382 18971 8383
spec 19447 18972 19448
refl 19441
law 19450
subst 19444 19440 19399 19449 19451
spec 19447 19433 19448
subst 19439 19441 19400 19452 19453
+ 18409 19390
+ 17 19455
+ 18412 19396
+ 117 19457
= 19458 118
= 19457 1
+ 17806 18630
+ 18971 19461
+ 18971 19462
+ 294 19463
+ 17822 18633
+ 18983 19465
+ 18983 19466
+ 17711 19467
= 19468 1
+ 294 19462
+ 18971 19470
+ 17711 19466
+ 18983 19472
= 19473 18993
= 19472 1
+ 294 19461
+ 18971 19476
+ 17711 19465
+ 18983 19478
= 19479 18993
= 19478 1
+ 17806 18637
+ 17822 18639
= 19483 17867
refl 19482
law 19485
subst 19484 18637 18523 18646 19486
spec 18644 18630 18645
subst 19481 19482 18972 19487 19488
refl 19477
law 19490
subst 19480 19476 18972 19489 19491
+ 17711 18993
+ 18983 17942
= 19493 19494
spec 17949 18971 17950
spec 19495 19461 19496
subst 19475 19477 19433 19492 19497
refl 19471
law 19499
subst 19474 19470 19433 19498 19500
spec 19495 19462 19496
subst 19469 19471 19434 19501 19502
+ 17711 19390
+ 294 19504
+ 17760 19396
+ 17711 19506
= 19507 17942
= 19506 1
+ 17711 19389
+ 18971 19510
+ 17760 19395
+ 18983 19512
= 19513 18993
= 19512 1
+ 17711 19388
+ 18971 19516
+ 17760 19394
+ 18983 19518
= 19519 18993
= 19518 1
+ 17806 18658
+ 17822 18660
= 19523 17867
refl 19522
law 19525
subst 19524 18658 18630 18663 19526
+ 17760 17867
+ 17822 17946
= 19528 19529
spec 18091 17806 18092
spec 19530 17806 19531
subst 19521 19522 19461 19527 19532
refl 19517
law 19534
subst 19520 19516 19461 19533 19535
+ 17760 18993
+ 18983 17946
= 19537 19538
spec 18091 18971 18092
spec 19539 19388 19540
subst 19515 19517 19462 19536 19541
refl 19511
law 19543
subst 19514 19510 19462 19542 19544
spec 19539 19389 19540
subst 19509 19511 19463 19545 19546
refl 19505
law 19548
subst 19508 19504 19463 19547 19549
spec 18674 19390 18675
subst 19460 19505 19464 19550 19551
subst 19460 19464 19434 19503 19552
refl 19456
law 19554
subst 19459 19455 19434 19553 19555
+ 19392 1
+ 117 18672
= 19557 19558
spec 8420 18409 8421
spec 19559 19390 19560
subst 19432 19456 19435 19556 19561
subst 19432 19435 19400 19454 19562
refl 19428
law 19564
subst 19431 19427 19400 19563 19565
+ 19393 1
+ 294 19557
= 19567 19568
spec 19019 19386 19020
spec 19569 19390 19570
subst 19398 19428 19401 19566 19571
subst 19398 19401 18976 19426 19572
+ 19387 17747
+ 19393 17769
= 19575 19567
= 17769 1
* 19226 18163
* 19228 18166
= 19579 1
+ 18971 17806
+ 19581 19581
+ 18983 17822
+ 19583 19583
= 19584 1
+ 17806 19581
+ 18971 19586
+ 17822 19583
+ 18983 19588
= 19589 18993
+ 17822 18993
+ 18983 17867
= 19591 19592
spec 17876 18971 17877
spec 19593 17806 19594
refl 19587
law 19596
subst 19590 19586 19389 19595 19597
+ 19583 1
= 19599 19592
spec 19036 17806 19037
spec 19600 19581 19601
subst 19585 19587 19390 19598 19602
* 3995 18163
+ 19604 19604
* 4024 18166
+ 19606 19606
= 19607 1
+ 19581 19604
+ 19583 19606
= 19610 19599
= 19606 1
* 3995 8687
+ 19613 18684
* 4024 316
+ 19615 18685
= 19616 1
+ 18971 18684
+ 18983 18685
= 19619 18993
refl 19618
law 19621
subst 19620 18684 17806 18702 19622
+ 1 18685
= 19616 19624
= 19615 1
* 889 8687
* 295 19627
* 896 316
* 293 19629
= 19630 17102
= 19629 1
* 1 3064
* 5 3414
= 19634 59
refl 19633
law 19636
subst 19635 3064 3995 18704 19637
* 17105 295
* 1587 1
* 5 3854
= 19640 19641
spec 85 889 11935
spec 19642 295 19643
* 3844 295
* 897 293
= 19646 8713
refl 19645
law 19648
subst 19647 3844 17105 19259 19649
= 1 19646
* 897 1
* 896 59
= 19652 19653
* 1848 1
* 894 59
= 19655 19656
all 19657
spec 86 889 3301
spec 19658 1 19659
spec 19654 295 19660
subst 19651 19645 19627 19661 19649
subst 19632 19645 19639 19650 19662
subst 19632 19639 19633 19644 19663
subst 19632 19633 19058 19638 19664
refl 19628
law 19666
subst 19631 19627 19058 19665 19667
spec 18698 8687 18699
subst 19626 19628 19069 19668 19669
subst 19626 19069 18971 19130 19670
refl 19614
law 19672
subst 19625 19613 18971 19671 19673
subst 19617 19618 19581 19623 19674
* 4024 17850
+ 19615 18696
= 19676 19677
* 17870 8
* 17870 5
+ 19680 19280
= 19679 19681
all 19682
spec 74 3995 3301
spec 19683 8687 19684
spec 19678 17 19685
subst 19612 19614 19581 19675 19686
refl 19609
law 19688
subst 19611 19604 19581 19687 19689
+ 1 19606
= 19607 19691
refl 19605
law 19693
subst 19692 19604 19581 19687 19694
subst 19608 19609 19582 19690 19695
spec 19277 18163 19285
subst 19580 19605 19582 19696 19697
subst 19580 19582 19390 19603 19698
* 19226 17746
* 19228 17768
= 19701 19275
refl 19700
law 19703
subst 19702 17746 18163 18386 19704
= 17769 18390
refl 17747
law 19707
subst 19706 15022 19226 19356 19708
subst 19577 19700 19578 19705 19709
subst 19577 19578 19390 19699 19710
refl 19574
law 19712
subst 19576 17747 19390 19711 19713
+ 1 17769
= 18968 19715
* 3062 17
+ 17761 19717
+ 19718 296
= 18967 1
+ 19386 1297
+ 19392 294
= 19722 1
+ 1297 18409
+ 17 19724
+ 117 19006
+ 294 118
= 19726 19727
spec 8382 1297 8383
spec 19728 18409 19729
+ 18409 1297
+ 17 19731
+ 18412 294
+ 117 19733
= 19734 118
= 19733 1
+ 1297 17711
+ 294 19737
+ 17711 19006
+ 294 17942
= 19739 19740
spec 17949 1297 17950
spec 19741 17711 19742
+ 17711 1297
+ 294 19744
+ 17760 294
+ 17711 19746
= 19747 17942
spec 18078 1297 18079
refl 19745
law 19750
subst 19748 19744 19737 19749 19751
spec 18674 1297 18675
subst 19736 19745 19738 19752 19753
subst 19736 19738 19724 19743 19754
refl 19732
law 19756
subst 19735 19731 19724 19755 19757
spec 19559 1297 19560
subst 19723 19732 19725 19758 19759
subst 19723 19725 19387 19730 19760
+ 19386 296
+ 19392 4579
= 19763 19557
refl 19762
law 19765
subst 19764 296 1297 19100 19766
+ 1 4579
= 18967 19768
= 18966 1
+ 17 294
+ 17711 19771
+ 117 17711
+ 17760 19773
= 19774 1
+ 17 18438
+ 17760 17711
+ 117 19777
= 19778 118
refl 19776
law 19780
subst 19779 18438 18409 18439 19781
spec 18086 294 18093
subst 19775 19776 19386 19782 19783
+ 17711 19717
+ 17760 18965
= 19786 17946
= 18965 1
+ 51 293
* 19789 17
+ 51 889
* 19791 117
= 19792 1
+ 11688 4579
+ 223 17761
= 19795 1
+ 17 4579
+ 117 17761
= 19798 118
refl 19797
law 19800
subst 19799 4579 294 18443 19801
= 19795 18718
refl 19794
law 19804
subst 19803 11688 17 11695 19805
subst 19796 19797 19771 19802 19806
* 19791 1
+ 55 3844
= 19808 19809
spec 10568 293 10569
spec 19810 17 19811
subst 19793 19794 19771 19807 19812
= 18965 1343
+ 889 1
+ 1 889
= 19815 19816
spec 15 293 3301
spec 19817 51 19818
refl 19717
law 19820
subst 19814 3062 19789 19819 19821
subst 19788 19790 19771 19813 19822
refl 19785
law 19824
subst 19787 19717 19771 19823 19825
+ 1 18965
= 18966 19827
refl 19718
law 19829
subst 19828 17761 17711 18720 19830
subst 19770 19785 19772 19826 19831
subst 19770 19772 19386 19784 19832
refl 19719
law 19834
subst 19769 19718 19386 19833 19835
subst 19720 19762 19721 19767 19836
subst 19720 19721 19387 19761 19837
+ 19719 17747
refl 19839
law 19840
subst 19716 19719 19387 19838 19841
subst 18969 19574 19391 19714 19842
subst 18969 19391 18976 19573 19843
subst 18969 18976 17786 19385 19844
subst 18960 3062 4244 18964 19845
subst 17780 17786 17752 18956 19846
* 17 4244
+ 19848 17711
+ 17806 19849
+ 17806 19850
+ 1297 19851
+ 18971 19852
+ 18971 19853
= 1 17779
+ 1297 19849
+ 19856 19390
* 117 4246
+ 19858 17760
+ 294 19859
+ 19860 19396
= 19861 1
+ 18971 19851
+ 18971 19863
+ 1297 19864
+ 17822 19859
+ 17822 19866
+ 18983 19867
+ 18983 19868
+ 294 19869
= 19870 1
+ 1297 19863
+ 18971 19872
+ 294 19868
+ 18983 19874
= 19875 18993
spec 19415 19851 19420
refl 19873
law 19878
subst 19876 19872 19853 19877 19879
spec 19415 19863 19420
subst 19871 19873 19854 19880 19881
+ 19849 19390
+ 1297 19883
+ 19859 19396
+ 294 19885
= 19886 19006
= 19885 1
+ 19848 19463
+ 19858 19467
= 19890 1
+ 19848 19462
+ 18971 19892
+ 19858 19466
+ 18983 19894
= 19895 18993
= 19894 1
+ 19848 19461
+ 18971 19898
+ 19858 19465
+ 18983 19900
= 19901 18993
= 19900 1
+ 19848 18630
+ 17806 19904
+ 19858 18633
+ 17822 19906
= 19907 17867
+ 19858 17867
+ 19858 1
+ 17822 19910
= 19909 19911
* 132 3093
+ 19913 8
+ 19913 1
+ 5 19915
= 19914 19916
all 19917
spec 34 19848 3301
spec 19918 17806 19919
spec 19912 17711 19920
refl 19905
law 19922
subst 19908 19904 19850 19921 19923
spec 19912 18630 19920
subst 19903 19905 19851 19924 19925
refl 19899
law 19927
subst 19902 19898 19851 19926 19928
+ 19858 18993
+ 18983 19910
= 19930 19931
spec 19918 18971 19919
spec 19932 19461 19933
subst 19897 19899 19863 19929 19934
refl 19893
law 19936
subst 19896 19892 19863 19935 19937
spec 19932 19462 19933
subst 19891 19893 19864 19938 19939
+ 19848 19504
+ 19858 19506
= 19942 19910
refl 19941
law 19944
subst 19943 19504 19463 19547 19945
+ 19859 1
+ 19858 17946
= 19947 19948
+ 19913 5
+ 19950 1
= 19951 19914
all 19952
spec 23 19848 3301
spec 19953 17711 19954
spec 19949 19390 19955
subst 19888 19941 19889 19946 19956
subst 19888 19889 19864 19940 19957
refl 19884
law 19959
subst 19887 19883 19864 19958 19960
+ 19860 1
+ 294 19947
= 19962 19963
spec 19019 19849 19020
spec 19964 19390 19965
subst 19862 19884 19865 19961 19966
subst 19862 19865 19854 19882 19967
+ 19856 17747
+ 19860 17769
= 19970 19962
refl 19969
law 19972
subst 19971 17747 19390 19711 19973
= 17779 19715
= 17778 1
+ 19849 1297
+ 19859 294
= 19978 1
+ 19848 19737
+ 19858 19006
+ 294 19910
= 19981 19982
spec 19918 1297 19919
spec 19983 17711 19984
+ 19848 19744
+ 19858 19746
= 19987 19910
refl 19986
law 19989
subst 19988 19744 19737 19749 19990
spec 19949 1297 19955
subst 19979 19986 19980 19991 19992
subst 19979 19980 19856 19985 19993
+ 19849 296
+ 19859 4579
= 19996 19947
refl 19995
law 19998
subst 19997 296 1297 19100 19999
= 17778 19768
= 17777 1
+ 17711 19848
spec 18078 19848 18079
+ 17711 17772
+ 17760 17776
= 20006 17946
= 17776 1
* 889 17725
* 896 17754
= 20010 1
* 17725 889
* 17754 1
* 117 3854
= 20013 20014
spec 10628 889 10629
spec 20015 889 20016
* 4754 889
* 17536 896
= 20019 17168
refl 20018
law 20021
subst 20020 4754 17725 18692 20022
= 1 20019
* 17536 1
* 896 391
= 20025 20026
spec 19658 17 19659
spec 20027 889 20028
subst 20024 20018 20009 20029 20022
subst 20011 20018 20012 20023 20030
subst 20011 20012 19848 20017 20031
* 889 4754
* 896 17536
= 20034 3854
refl 20033
law 20036
subst 20035 4754 17725 18692 20037
* 4246 1
* 896 3854
= 20039 20040
spec 19658 889 19659
spec 20041 17 20042
subst 20008 20033 20009 20038 20043
subst 20008 20009 19848 20032 20044
refl 20005
law 20046
subst 20007 17772 19848 20045 20047
+ 1 17776
= 17777 20049
refl 17773
law 20051
subst 20050 17761 17711 18720 20052
subst 20002 20005 20003 20048 20053
subst 20002 20003 19849 20004 20054
refl 17774
law 20056
subst 20001 17773 19849 20055 20057
subst 19976 19995 19977 20000 20058
subst 19976 19977 19856 19994 20059
refl 17775
law 20061
subst 19975 17774 19856 20060 20062
subst 17780 19969 19857 19974 20063
subst 17780 19857 19854 19968 20064
subst 19855 17775 19854 20065 20062
= 17770 19715
= 17757 1
+ 1 294
= 17757 20069
= 17756 1
* 889 18454
* 896 18456
= 20073 1
+ 20009 17761
+ 20010 17717
= 20076 1
+ 19848 17761
+ 19858 17717
= 20079 19910
refl 20078
law 20081
subst 20080 17761 17711 18720 20082
+ 1 17717
= 20076 20084
refl 20075
law 20086
subst 20085 20009 19848 20032 20087
subst 20077 20078 19849 20083 20088
* 896 18491
+ 20010 3854
= 20090 20091
* 894 8
+ 1848 3876
= 20093 20094
all 20095
spec 74 889 3301
spec 20096 17725 20097
spec 20092 117 20098
subst 20074 20075 19849 20089 20099
= 17756 3854
refl 17744
law 20102
subst 20101 17726 18454 18504 20103
subst 20071 20072 19849 20100 20104
refl 17745
law 20106
subst 20070 17744 19849 20105 20107
subst 20068 19977 19856 19994 20108
refl 17748
law 20110
subst 20067 17745 19856 20109 20111
subst 17771 19969 19857 19974 20112
subst 17771 19857 19854 19968 20113
subst 17771 19854 17775 20066 20114
subst 17771 17775 17752 19847 20115
mp 17753 17767 20116
intro 20117
subst 17739 1297 132 17743 20118
subst 17724 17726 283 17727 20119
subst 17710 17712 260 17713 20120
mp 17700 3301 20121
intro 20122
gen 20123
mp 17439 17690 20124
intro 20125
dne 20126
intro 20127
mp 17311 3301 3301
intro 20129
intro 20130
mp 17313 3301 20131
intro 20132
dne 20133
mp 17311 20128 20134
intro 20135
mp 15019 3301 3301
intro 20137
intro 20138
mp 17313 3301 20139
intro 20140
dne 20141
mp 15019 20136 20142
intro 20143
mp 17314 20144 3301
mp 17432 3301 20145
intro 20146
gen 20147
mp 17316 17427 20148
intro 20149
dne 20150
intro 20151
mp 16852 3301 3301
intro 20153
intro 20154
mp 16854 3301 20155
intro 20156
dne 20157
mp 16852 20152 20158
intro 20159
mp 16851 3301 3301
intro 20161
intro 20162
mp 16854 3301 20163
intro 20164
dne 20165
mp 16851 20160 20166
intro 20167
mp 16855 3301 3301
intro 20169
intro 20170
mp 16857 3301 20171
intro 20172
dne 20173
mp 16855 20168 20174
intro 20175
mp 16850 3301 3301
intro 20177
intro 20178
mp 16857 3301 20179
intro 20180
dne 20181
mp 16850 20176 20182
intro 20183
mp 16858 20184 3301
mp 17310 3301 20185
intro 20186
gen 20187
mp 16860 3301 20188
intro 20189
dne 20190
mp 17309 3301 20191
intro 20192
gen 20193
mp 16863 17298 20194
intro 20195
dne 20196
intro 20197
intro 20198
gen 20199
gen 20200
gen 20201
intro 20202
gen 20203
mp 16390 16802 20204
intro 20205
gen 20206
gen 20207
gen 20208
mp 2670 16289 20209
intro 20210
imp 2515 14992
all 20212
all 20213
imp 20214 2546
imp 20215 89
imp 20216 89
imp 1095 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20225 89
all 20226
imp 816 15115
all 20228
all 20229
imp 20230 1155
imp 20231 89
imp 20232 89
imp 1095 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
spec 1212 260 3301
spec 20244 132 20245
= 3082 132
imp 20247 89
all 20248
imp 20249 89
= 2165 117
imp 20251 89
all 20252
imp 20253 89
+ 17 15026
s 20255
+ 20256 1
* 2387 295
= 20257 20258
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
imp 10804 20263
imp 20264 89
imp 20265 89
imp 20254 20266
imp 20267 89
imp 20268 89
imp 20250 20269
imp 20270 89
imp 20271 89
imp 2867 20272
imp 20273 89
* 5 3578
s 20275
+ 20276 1
= 20277 1105
imp 20278 89
all 20279
imp 20280 89
+ 1110 20275
= 132 20282
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 20281 20287
imp 20288 89
imp 477 20289
imp 3888 20290
all 20291
all 20292
imp 20293 15008
imp 20294 89
imp 20295 89
imp 1095 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
all 20305
s 2439
+ 20307 1
= 20308 1105
imp 20309 89
all 20310
imp 20311 89
+ 1110 2439
= 132 20313
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
imp 20312 20318
imp 20319 89
imp 477 20320
imp 816 20321
all 20322
all 20323
imp 20324 1155
imp 20325 89
imp 20326 89
imp 1095 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
spec 1212 709 3301
spec 20338 283 20339
+ 293 1
= 20341 283
imp 20342 89
all 20343
imp 20344 89
= 3203 132
imp 20346 89
all 20347
imp 20348 89
= 8637 10761
+ 117 15149
s 20351
+ 20352 1
* 16642 293
= 20353 20354
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 20350 20359
imp 20360 89
imp 20361 89
imp 20349 20362
imp 20363 89
imp 20364 89
imp 20345 20365
imp 20366 89
imp 20367 89
imp 8642 20368
imp 20369 89
= 1889 283
imp 20371 89
all 20372
imp 20373 89
= 222 940
imp 20375 89
all 20376
imp 20377 89
= 222 1890
imp 20379 89
all 20380
imp 20381 89
= 2738 5
imp 20383 89
all 20384
imp 20385 89
imp 20386 6729
imp 20382 20387
spec 6734 938 6735
spec 20388 132 20389
spec 3670 260 3671
= 20341 267
imp 20392 89
all 20393
imp 20394 89
= 238 293
imp 20396 89
all 20397
imp 20398 89
= 238 889
imp 20400 89
all 20401
imp 20402 89
= 19815 5
imp 20404 89
all 20405
imp 20406 89
imp 20407 382
imp 20403 20408
spec 3686 295 3687
spec 20409 260 20410
mp 20399 20411 3301
mp 20395 20412 3301
mp 2404 20391 20413
mp 20378 20390 20414
= 8 283
imp 20416 89
all 20417
imp 20418 89
= 1889 5
imp 20420 89
all 20421
imp 20422 89
= 2738 17
imp 20424 89
all 20425
imp 20426 89
imp 113 20386
imp 20427 20428
= 2722 17
imp 20430 89
all 20431
imp 20432 89
= 2722 5
imp 20434 89
all 20435
imp 20436 89
imp 113 20437
imp 20433 20438
all 20439
spec 130 938 3301
spec 20440 1 20441
spec 20429 132 20442
imp 1538 20290
all 20444
all 20445
+ 16872 1
= 20447 1543
imp 20448 89
all 20449
imp 20450 89
+ 1548 1764
= 17 20452
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 20451 20457
imp 20458 89
imp 20459 89
imp 20446 20460
imp 20461 89
imp 20462 89
imp 1095 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
= 238 940
imp 20472 89
all 20473
imp 20474 89
= 238 1890
imp 20476 89
all 20477
imp 20478 89
= 238 295
imp 20480 89
all 20481
imp 20482 89
imp 1538 20321
all 20484
all 20485
+ 16999 1
= 20487 1543
imp 20488 89
all 20489
imp 20490 89
+ 1548 996
= 17 20492
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 20491 20497
imp 20498 89
imp 20499 89
imp 20486 20500
imp 20501 89
imp 20502 89
imp 1095 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
all 20509
imp 20510 89
imp 15100 20321
all 20512
all 20513
imp 20514 15131
imp 20515 89
imp 20516 89
imp 1095 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20525 20386
imp 20511 20526
imp 20483 20527
imp 20479 20528
= 238 1764
imp 20530 89
all 20531
imp 20532 89
* 5 3359
s 20534
+ 20535 1
= 20536 1105
imp 20537 89
all 20538
imp 20539 89
+ 1110 20534
= 132 20541
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 20540 20546
imp 20547 89
imp 477 20548
imp 1538 20549
all 20550
all 20551
imp 20552 5568
imp 20553 89
imp 20554 89
imp 1095 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 15224 20549
all 20564
all 20565
imp 20566 15255
imp 20567 89
imp 20568 89
imp 1095 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
all 20575
imp 20576 89
imp 20577 113
imp 20563 20578
imp 20399 20579
imp 20533 20580
all 20581
= 238 996
imp 20583 89
all 20584
imp 20585 89
* 5 3236
s 20587
+ 20588 1
= 20589 1105
imp 20590 89
all 20591
imp 20592 89
+ 1110 20587
= 132 20594
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
imp 20593 20599
imp 20600 89
imp 477 20601
imp 1538 20602
all 20603
all 20604
imp 20605 5568
imp 20606 89
imp 20607 89
imp 1095 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 1296 20602
all 20617
all 20618
imp 20619 1331
imp 20620 89
imp 20621 89
imp 1095 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20630 113
imp 20616 20631
imp 641 20632
imp 20586 20633
all 20634
all 20635
= 238 3578
imp 20637 89
all 20638
imp 20639 89
* 5 4820
s 20641
+ 20642 1
= 20643 1105
imp 20644 89
all 20645
imp 20646 89
+ 1110 20641
= 132 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20647 20653
imp 20654 89
imp 477 20655
imp 1464 20656
all 20657
all 20658
imp 20659 1483
imp 20660 89
imp 20661 89
imp 1095 20662
imp 20663 89
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 1296 20656
all 20671
all 20672
imp 20673 1331
imp 20674 89
imp 20675 89
imp 1095 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 113
imp 20670 20685
imp 137 20686
imp 20640 20687
all 20688
all 20689
all 20690
spec 1533 938 3301
spec 20691 51 20692
spec 20636 260 20693
spec 20582 938 20694
spec 20529 1 20695
spec 373 260 3301
mp 20475 20696 20697
mp 2404 20698 20413
spec 1568 938 3301
mp 20471 20699 20700
mp 20304 20701 3301
mp 20423 20443 20702
* 17 3236
+ 20704 1723
s 20705
+ 20706 1
= 20707 302
imp 20708 89
all 20709
imp 20710 89
+ 307 20705
= 267 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20711 20717
imp 20718 89
+ 17 20587
s 20720
+ 20721 1
= 20722 321
imp 20723 89
all 20724
imp 20725 89
+ 326 20720
= 283 20727
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 20726 20732
imp 20733 89
imp 20734 89
imp 20719 20735
imp 20736 89
imp 292 20737
imp 276 20738
imp 14919 20739
all 20740
all 20741
all 20742
= 2722 14925
imp 20744 89
all 20745
imp 20746 89
+ 14930 293
= 132 20748
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 20747 20753
imp 20754 89
= 2738 14940
imp 20756 89
all 20757
imp 20758 89
+ 14945 295
= 17 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20759 20765
imp 20766 89
imp 20767 89
imp 20755 20768
imp 20769 89
imp 20770 89
imp 20743 20771
imp 20772 89
imp 20773 89
imp 253 20774
imp 20775 89
imp 20776 89
imp 237 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
* 17 4820
+ 20792 3103
s 20793
+ 20794 1
= 20795 302
imp 20796 89
all 20797
imp 20798 89
+ 307 20793
= 267 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 20799 20805
imp 20806 89
+ 17 20641
s 20808
+ 20809 1
= 20810 321
imp 20811 89
all 20812
imp 20813 89
+ 326 20808
= 283 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20814 20820
imp 20821 89
imp 20822 89
imp 20807 20823
imp 20824 89
imp 292 20825
imp 276 20826
imp 15038 20827
all 20828
all 20829
all 20830
= 4204 15044
imp 20832 89
all 20833
imp 20834 89
+ 15049 889
= 132 20836
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
imp 20835 20841
imp 20842 89
= 2722 15059
imp 20844 89
all 20845
imp 20846 89
+ 15064 293
= 17 20848
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
imp 20847 20853
imp 20854 89
imp 20855 89
imp 20843 20856
imp 20857 89
imp 20858 89
imp 20831 20859
imp 20860 89
imp 20861 89
imp 253 20862
imp 20863 89
imp 20864 89
imp 237 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
= 8 260
imp 20880 89
all 20881
imp 20882 89
imp 20525 20883
imp 20879 20884
* 17 3144
+ 20886 2681
s 20887
+ 20888 1
= 20889 302
imp 20890 89
all 20891
imp 20892 89
+ 307 20887
= 267 20894
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
imp 20893 20899
imp 20900 89
* 5 3144
+ 17 20902
s 20903
+ 20904 1
= 20905 321
imp 20906 89
all 20907
imp 20908 89
+ 326 20903
= 283 20910
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
imp 20909 20915
imp 20916 89
imp 20917 89
imp 20901 20918
imp 20919 89
imp 292 20920
imp 276 20921
imp 15162 20922
all 20923
all 20924
all 20925
= 4188 15168
imp 20927 89
all 20928
imp 20929 89
+ 15173 896
= 132 20931
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 20930 20936
imp 20937 89
imp 20938 15197
imp 20939 89
imp 20940 89
imp 20926 20941
imp 20942 89
imp 20943 89
imp 253 20944
imp 20945 89
imp 20946 89
imp 237 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
all 20953
imp 20954 89
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
= 8 267
imp 20962 89
all 20963
imp 20964 89
imp 20577 20965
imp 20961 20966
all 20967
* 17 4114
+ 20969 5983
s 20970
+ 20971 1
= 20972 302
imp 20973 89
all 20974
imp 20975 89
+ 307 20970
= 267 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
* 5 4114
+ 17 20985
s 20986
+ 20987 1
= 20988 321
imp 20989 89
all 20990
imp 20991 89
+ 326 20986
= 283 20993
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 20992 20998
imp 20999 89
imp 21000 89
imp 20984 21001
imp 21002 89
imp 292 21003
imp 276 21004
imp 17595 21005
all 21006
all 21007
all 21008
imp 21009 17630
imp 21010 89
imp 21011 89
imp 253 21012
imp 21013 89
imp 21014 89
imp 237 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 17654 20602
all 21030
all 21031
imp 21032 17670
imp 21033 89
imp 21034 89
imp 1095 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 21043 417
imp 21029 21044
all 21045
all 21046
* 17 3767
+ 21048 4147
s 21049
+ 21050 1
= 21051 302
imp 21052 89
all 21053
imp 21054 89
+ 307 21049
= 267 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 21055 21061
imp 21062 89
+ 17 3768
s 21064
+ 21065 1
= 21066 321
imp 21067 89
all 21068
imp 21069 89
+ 326 21064
= 283 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21070 21076
imp 21077 89
imp 21078 89
imp 21063 21079
imp 21080 89
imp 292 21081
imp 276 21082
imp 1846 21083
all 21084
all 21085
all 21086
imp 21087 1924
imp 21088 89
imp 21089 89
imp 253 21090
imp 21091 89
imp 21092 89
imp 237 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 20659 1976
imp 21108 89
imp 21109 89
imp 1095 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
all 21116
imp 21117 89
imp 21118 417
imp 21107 21119
all 21120
all 21121
all 21122
+ 3316 1848
s 21124
+ 21125 1
= 21126 302
imp 21127 89
all 21128
imp 21129 89
+ 307 21124
= 267 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21130 21136
imp 21137 89
imp 21138 3350
imp 21139 89
imp 292 21140
imp 276 21141
imp 1846 21142
all 21143
all 21144
all 21145
imp 21146 1924
imp 21147 89
imp 21148 89
imp 253 21149
imp 21150 89
imp 21151 89
imp 237 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
s 20902
+ 21167 1
= 21168 1105
imp 21169 89
all 21170
imp 21171 89
+ 1110 20902
= 132 21173
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
imp 21172 21178
imp 21179 89
imp 477 21180
imp 1464 21181
all 21182
all 21183
imp 21184 1976
imp 21185 89
imp 21186 89
imp 1095 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 417
imp 21166 21196
all 21197
all 21198
all 21199
all 21200
spec 1994 938 3301
spec 21201 283 21202
spec 21123 260 21203
spec 21047 132 21204
spec 20968 117 21205
spec 20885 1 21206
mp 20791 21207 3301
mp 20304 21208 3301
mp 20419 20703 21209
mp 20374 20415 21210
mp 8642 3301 21211
= 118 283
imp 21213 89
all 21214
imp 21215 89
= 20341 117
imp 21217 89
all 21218
imp 21219 89
= 19815 132
imp 21221 89
all 21222
imp 21223 89
imp 769 20407
imp 21224 21225
= 5401 17
imp 21227 89
all 21228
imp 21229 89
= 5401 5
imp 21231 89
all 21232
imp 21233 89
imp 113 21234
imp 21230 21235
all 21236
spec 130 295 3301
spec 21237 17 21238
spec 21226 132 21239
imp 15118 16827
imp 21241 89
imp 21242 89
imp 1095 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 1538 15115
all 21252
all 21253
= 4188 1543
imp 21255 89
all 21256
imp 21257 89
+ 1548 896
= 17 21259
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
imp 21258 21264
imp 21265 89
imp 21266 89
imp 21254 21267
imp 21268 89
imp 21269 89
imp 1095 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 1538 15239
all 21279
all 21280
= 4294 1543
imp 21282 89
all 21283
imp 21284 89
+ 1548 894
= 17 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 21285 21291
imp 21292 89
imp 21293 89
imp 21281 21294
imp 21295 89
imp 21296 89
imp 1095 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 15266 20407
imp 21305 21306
imp 20399 21307
imp 20403 21308
imp 1538 15322
all 21310
all 21311
imp 21312 5568
imp 21313 89
imp 21314 89
imp 1095 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 17681 113
imp 21323 21324
imp 20403 21325
imp 3665 21326
all 21327
s 2697
+ 21329 1
= 21330 1105
imp 21331 89
all 21332
imp 21333 89
+ 1110 2697
= 132 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
imp 477 21342
imp 1538 21343
all 21344
all 21345
imp 21346 5568
imp 21347 89
imp 21348 89
imp 1095 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 1296 21343
all 21358
all 21359
imp 21360 1331
imp 21361 89
imp 21362 89
imp 1095 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 113
imp 21357 21372
imp 641 21373
imp 3050 21374
all 21375
all 21376
imp 1464 3232
all 21378
all 21379
imp 21380 1483
imp 21381 89
imp 21382 89
imp 1095 21383
imp 21384 89
imp 21385 89
all 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 1296 3232
all 21392
all 21393
imp 21394 1331
imp 21395 89
imp 21396 89
imp 1095 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 21405 113
imp 21391 21406
imp 137 21407
imp 3046 21408
all 21409
all 21410
all 21411
spec 1533 295 3301
spec 21412 51 21413
spec 21377 267 21414
spec 21328 295 21415
spec 21309 17 21416
mp 20399 21417 3301
mp 20483 21418 3301
spec 1568 295 3301
mp 21278 21419 21420
mp 21251 21421 3301
mp 21220 21240 21422
= 255 283
imp 21424 89
all 21425
imp 21426 89
imp 5738 769
imp 5704 21428
= 5428 17
imp 21430 89
all 21431
imp 21432 89
imp 113 5432
imp 21433 21434
all 21435
spec 130 17 3301
spec 21436 173 21437
spec 21429 132 21438
spec 107 17 3301
mp 7881 21439 21440
all 5744
spec 130 173 3301
spec 21442 1 21443
spec 7739 132 21444
= 255 173
imp 21446 89
all 21447
imp 21448 89
= 708 254
imp 21450 89
all 21451
imp 21452 89
imp 5770 5738
imp 21453 21454
spec 21442 6 21443
spec 21455 1 21456
= 708 6
imp 21458 89
all 21459
imp 21460 89
imp 769 21461
spec 180 17 3301
spec 21462 5 21463
imp 3888 15115
all 21465
all 21466
= 708 1781
imp 21468 89
all 21469
imp 21470 89
+ 1786 132
= 17 21472
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
imp 21471 21477
imp 21478 89
imp 21479 89
imp 21467 21480
imp 21481 89
imp 21482 89
imp 1095 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
= 3082 267
imp 21492 89
all 21493
imp 21494 89
= 20341 295
imp 21496 89
all 21497
imp 21498 89
imp 15242 17464
imp 21500 89
imp 21501 89
imp 1095 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 15100 15239
all 21511
all 21512
imp 21513 15131
imp 21514 89
imp 21515 89
imp 1095 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 769
imp 21510 21525
imp 21499 21526
imp 20403 21527
= 19815 293
imp 21529 89
all 21530
imp 21531 89
= 708 15059
imp 21533 89
all 21534
imp 21535 89
+ 15064 132
= 17 21537
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 21536 21542
imp 21543 89
imp 21544 89
imp 17657 21545
imp 21546 89
imp 21547 89
imp 1095 21548
imp 21549 89
imp 21550 89
all 21551
imp 21552 89
imp 21553 89
all 21554
imp 21555 89
imp 15224 15322
all 21557
all 21558
imp 21559 15255
imp 21560 89
imp 21561 89
imp 1095 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21570 113
imp 21556 21571
imp 21532 21572
imp 3665 21573
all 21574
= 5401 117
imp 21576 89
all 21577
imp 21578 89
= 174 2680
imp 21580 89
all 21581
imp 21582 89
imp 21583 21343
all 21584
all 21585
= 708 15183
imp 21587 89
all 21588
imp 21589 89
+ 15188 132
= 17 21591
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 21590 21596
imp 21597 89
imp 21598 89
imp 21586 21599
imp 21600 89
imp 21601 89
imp 1095 21602
imp 21603 89
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
imp 21610 21372
imp 21579 21611
imp 3050 21612
all 21613
all 21614
spec 21412 267 21413
spec 21615 260 21616
spec 21575 17 21617
spec 21528 5 21618
mp 20399 21619 3301
mp 21495 21620 3301
mp 21251 21621 3301
mp 21491 21622 3301
mp 122 21464 21623
mp 21449 21457 21624
= 2722 940
imp 21626 89
all 21627
imp 21628 89
= 4204 1890
imp 21630 89
all 21631
imp 21632 89
imp 21513 16827
imp 21634 89
imp 21635 89
imp 1095 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 20525 5770
imp 21644 21645
imp 20483 21646
imp 21633 21647
imp 20403 21648
= 4188 1764
imp 21650 89
all 21651
imp 21652 89
= 708 14940
imp 21654 89
all 21655
imp 21656 89
+ 14945 132
= 17 21658
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
imp 21657 21663
imp 21664 89
imp 21665 89
imp 21559 21666
imp 21667 89
imp 21668 89
imp 1095 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
imp 20577 191
imp 21677 21678
imp 20399 21679
imp 21653 21680
imp 3665 21681
all 21682
= 4294 996
imp 21684 89
all 21685
imp 21686 89
imp 21360 1367
imp 21688 89
imp 21689 89
imp 1095 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
imp 20630 191
imp 21698 21699
imp 641 21700
imp 21687 21701
imp 3050 21702
all 21703
all 21704
= 3360 132
imp 21706 89
all 21707
imp 21708 89
imp 21394 1367
imp 21710 89
imp 21711 89
imp 1095 21712
imp 21713 89
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 2036
imp 641 21721
imp 21709 21722
imp 3046 21723
all 21724
all 21725
all 21726
spec 2044 295 3301
spec 21727 938 21728
spec 21705 260 21729
spec 21683 5 21730
spec 21649 1 21731
mp 20399 21732 3301
= 1889 940
imp 21734 89
all 21735
imp 21736 89
= 4204 5
imp 21738 89
all 21739
imp 21740 89
imp 20386 21741
imp 21633 21742
= 4188 17
imp 21744 89
all 21745
imp 21746 89
= 4188 5
imp 21748 89
all 21749
imp 21750 89
imp 113 21751
imp 21747 21752
all 21753
spec 130 1890 3301
spec 21754 938 21755
spec 21743 938 21756
= 4204 6
imp 21758 89
all 21759
imp 21760 89
imp 20407 21761
spec 180 295 3301
spec 21762 260 21763
mp 20395 21764 3301
mp 21629 21757 21765
spec 97 938 3301
mp 21737 21766 21767
mp 21629 21733 21768
mp 2404 21769 20413
mp 21491 21770 3301
mp 20304 21771 3301
mp 191 21625 21772
mp 5770 21445 21773
mp 20419 21774 21209
mp 21427 21441 21775
mp 21216 21423 21776
mp 20345 3301 21777
+ 283 296
+ 0 12460
= 21779 21780
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 20349
imp 20349 21787
imp 21789 89
imp 21788 21790
+ 17 15731
+ 0 17102
= 21792 21793
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
= 12460 5
imp 21801 89
all 21802
imp 21803 89
imp 21800 21804
imp 21804 21800
imp 21806 89
imp 21805 21807
imp 21808 89
spec 2088 260 3301
spec 21809 117 21810
mp 21788 3301 3301
intro 21812
intro 21813
mp 21791 21811 21814
intro 21815
dne 21816
+ 295 296
= 21818 21780
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
+ 295 12460
= 21779 21826
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
+ 260 15731
+ 293 17102
= 21834 21835
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
+ 293 15731
+ 17 17102
= 21843 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
= 21834 21844
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21851 21858
imp 21842 21859
+ 267 1571
+ 117 3844
= 21861 21862
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
+ 117 1571
+ 17 3844
= 21870 21871
imp 21872 89
all 21873
imp 21874 89
imp 21875 89
all 21876
imp 21877 89
= 21861 21871
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21878 21885
imp 21869 21886
all 21887
+ 132 897
+ 117 3854
= 21889 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
+ 117 897
= 21898 3855
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
= 21889 3855
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21905 21912
imp 21897 21913
all 21914
all 21915
spec 2120 260 3301
spec 21916 117 21917
spec 21888 260 21918
spec 21860 0 21919
+ 260 296
+ 51 12460
= 21921 21922
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21833 89
imp 21929 21930
imp 20843 17078
imp 21932 89
imp 21933 89
imp 20831 21934
imp 21935 89
imp 21936 89
imp 253 21937
imp 21938 89
imp 21939 89
imp 237 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
+ 267 15731
+ 51 17102
= 21955 21956
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
= 21792 21835
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21963 21971
imp 21972 89
imp 21954 21973
= 939 15168
imp 21975 89
all 21976
imp 21977 89
+ 15173 260
= 132 21979
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
imp 21978 21984
imp 21985 89
= 956 15183
imp 21987 89
all 21988
imp 21989 89
+ 15188 283
= 17 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 21990 21996
imp 21997 89
imp 21998 89
imp 21986 21999
imp 22000 89
imp 22001 89
imp 20926 22002
imp 22003 89
imp 22004 89
imp 253 22005
imp 22006 89
imp 22007 89
imp 237 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
+ 51 3844
= 21870 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
+ 17 1571
+ 889 3844
= 22031 22032
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22030 22040
imp 22041 89
imp 22022 22042
all 22043
imp 893 21005
all 22045
all 22046
all 22047
imp 22048 975
imp 22049 89
imp 22050 89
imp 253 22051
imp 22052 89
imp 22053 89
imp 237 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
+ 51 3854
= 21898 22069
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
+ 132 3854
= 4077 22077
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
imp 22076 22085
imp 22086 89
imp 22068 22087
all 22088
all 22089
* 938 938
= 22091 8680
= 938 3073
= 940 2267
* 940 940
= 22095 3073
imp 893 21083
all 22097
all 22098
all 22099
imp 22100 975
imp 22101 89
imp 22102 89
imp 253 22103
imp 22104 89
imp 22105 89
imp 237 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22120 2315
all 22121
all 22122
all 22123
imp 22096 22124
imp 22094 22125
= 1890 2267
* 1890 1890
= 22128 2270
imp 893 21142
all 22130
all 22131
all 22132
imp 22133 975
imp 22134 89
imp 22135 89
imp 253 22136
imp 22137 89
imp 22138 89
imp 237 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22153 2315
all 22154
all 22155
all 22156
imp 22129 22157
imp 22127 22158
all 22159
spec 2323 938 3301
spec 22160 283 22161
spec 22126 260 22162
= 940 1
= 1 2672
+ 1 267
= 2409 22166
spec 15 260 3301
spec 22167 51 22168
refl 3073
law 22170
subst 22165 3073 12174 22169 22171
= 2672 1
+ 260 0
s 22174
+ 267 0
s 22176
= 22177 198
add0 260
law 22179
refl 22175
law 22181
subst 22178 22174 260 22180 22182
addS 260 0
law 22184
subst 22173 22175 938 22183 22185
subst 22165 3073 938 22186 22171
subst 22164 3073 12174 22169 22187
subst 22164 12174 3073 22172 22188
mp 22093 22163 22189
mp 22092 22190 3301
spec 22090 260 22191
spec 22044 132 22192
spec 21974 117 22193
mp 20791 22194 3301
mp 21833 3301 3301
intro 22196
intro 22197
mp 21931 22195 22198
intro 22199
dne 22200
mp 21833 21920 22201
spec 2333 260 3301
mp 21825 22202 22203
mp 21787 21817 22204
mp 20349 3301 22205
= 2653 8650
imp 21954 22207
imp 22022 8684
all 22209
* 295 2338
+ 22211 51
= 491 22212
imp 22068 22213
all 22214
all 22215
= 22095 2267
+ 21048 897
s 22218
+ 22219 1
= 22220 302
imp 22221 89
all 22222
imp 22223 89
+ 307 22218
= 267 22225
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 22224 22230
imp 22231 89
imp 22232 21079
imp 22233 89
imp 292 22234
imp 276 22235
imp 893 22236
all 22237
all 22238
all 22239
imp 22240 975
imp 22241 89
imp 22242 89
imp 253 22243
imp 22244 89
imp 22245 89
imp 237 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 2359
all 22261
all 22262
all 22263
imp 22217 22264
spec 2365 938 3301
spec 22265 283 22266
mp 22092 22267 3301
spec 22216 260 22268
spec 22210 132 22269
spec 22208 117 22270
mp 20791 22271 3301
mp 20350 3301 22272
+ 5 15273
s 22274
+ 22275 1
* 16441 889
= 22276 22277
imp 22278 89
all 22279
imp 22280 89
imp 15266 22281
imp 11116 22282
imp 20399 22283
imp 20403 22284
= 7 267
imp 22286 89
all 22287
imp 22288 89
imp 816 15322
all 22290
all 22291
imp 22292 1155
imp 22293 89
imp 22294 89
imp 1095 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
+ 5 15343
s 22304
+ 22305 1
* 2647 896
= 22306 22307
imp 22308 89
all 22309
imp 22310 89
imp 22303 22311
imp 22289 22312
imp 378 22313
imp 3665 22314
all 22315
= 7 295
imp 22317 89
all 22318
imp 22319 89
* 2803 117
= 2386 22321
imp 22322 89
all 22323
imp 22324 89
imp 1166 22325
imp 22320 22326
imp 378 22327
imp 641 22328
all 22329
all 22330
spec 2399 132 3301
spec 22331 295 22332
spec 22316 267 22333
spec 22285 17 22334
mp 20399 22335 3301
mp 20483 22336 3301
mp 21427 22337 21775
mp 21251 22338 3301
mp 20358 22273 22339
intro 22340
mp 20361 22206 22341
intro 22342
mp 20364 21778 22343
intro 22344
mp 20367 21212 22345
intro 22346
mp 20370 3301 22347
intro 22348
gen 22349
mp 20306 20340 22350
intro 22351
dne 22352
mp 20274 3301 22353
intro 22354
gen 22355
mp 20227 20246 22356
intro 22357
dne 22358
intro 22359
intro 22360
intro 22361
intro 22362
intro 22363
intro 22364
intro 22365
gen 22366
gen 22367
gen 22368
gen 22369
gen 22370
gen 22371
gen 22372
mp 2609 20211 22373
intro 22374
+ 132 2383
+ 22376 1
= 22377 2388
imp 22378 89
all 22379
imp 22380 89
= 2386 22376
imp 22382 89
all 22383
imp 22384 89
+ 17 16446
s 22386
+ 22387 1
+ 283 16446
= 22388 22389
imp 22390 89
all 22391
imp 22392 89
+ 22389 1
= 22394 5
imp 22395 89
all 22396
imp 22397 89
= 22388 5
imp 22399 89
all 22400
imp 22401 89
imp 22398 22402
imp 22393 22403
* 2578 17
+ 117 2654
s 22406
+ 22407 1
= 22408 17
imp 22409 89
all 22410
imp 22411 89
= 22408 5
imp 22413 89
all 22414
imp 22415 89
imp 113 22416
imp 22412 22417
all 22418
+ 117 11629
+ 1 11629
s 22421
spec 130 22422 3301
spec 22419 22420 22423
spec 22404 22405 22424
+ 2383 1
= 22426 2383
imp 22427 89
all 22428
imp 22429 89
+ 16446 1
= 22431 5
imp 22432 89
all 22433
imp 22434 89
= 22388 623
imp 22436 89
all 22437
imp 22438 89
imp 22435 22439
imp 659 22440
= 255 260
imp 22442 89
all 22443
imp 22444 89
s 2133
+ 22446 1
= 22447 7564
imp 22448 89
all 22449
imp 22450 89
imp 113 22451
imp 22445 22452
all 22453
spec 2377 1 3301
spec 2376 117 22455
spec 22454 11629 22456
spec 22441 11629 22457
mp 2382 22458 3301
spec 97 11629 3301
mp 22430 22459 22460
mp 22385 22425 22461
= 117 198
imp 22463 89
all 22464
spec 489 17 3301
mp 641 22466 3301
* 16642 132
= 22394 22468
imp 22469 89
all 22470
imp 22471 89
= 708 283
imp 22473 89
all 22474
spec 5772 132 5773
imp 1538 1312
all 22477
all 22478
= 939 1543
imp 22480 89
all 22481
imp 22482 89
+ 1548 260
= 17 22484
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
imp 22483 22489
imp 22490 89
imp 22491 89
imp 22479 22492
imp 22493 89
imp 22494 89
imp 1095 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 1538 1399
all 22504
all 22505
= 1889 1543
imp 22507 89
all 22508
imp 22509 89
+ 1548 267
= 17 22511
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22510 22516
imp 22517 89
imp 22518 89
imp 22506 22519
imp 22520 89
imp 22521 89
imp 1095 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 2644 5432
imp 22530 22531
imp 511 22532
imp 1525 22533
imp 1538 1960
all 22535
all 22536
imp 22537 5568
imp 22538 89
imp 22539 89
imp 1095 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 5850 1960
all 22549
all 22550
imp 22551 5866
imp 22552 89
imp 22553 89
imp 1095 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 113
imp 22548 22563
imp 1525 22564
imp 2408 22565
all 22566
imp 1538 2530
all 22568
all 22569
imp 22570 5568
imp 22571 89
imp 22572 89
imp 1095 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
imp 1296 2530
all 22582
all 22583
imp 22584 1331
imp 22585 89
imp 22586 89
imp 1095 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 113
imp 22581 22596
imp 641 22597
imp 2404 22598
all 22599
all 22600
imp 1464 14992
all 22602
all 22603
imp 22604 1483
imp 22605 89
imp 22606 89
imp 1095 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
all 22613
imp 22614 89
imp 1296 14992
all 22616
all 22617
imp 22618 1331
imp 22619 89
imp 22620 89
imp 1095 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 22629 113
imp 22615 22630
imp 137 22631
imp 20483 22632
all 22633
all 22634
all 22635
spec 1533 117 3301
spec 22636 51 22637
spec 22601 17 22638
spec 22567 117 22639
spec 22534 5 22640
mp 511 22641 3301
mp 641 22642 3301
spec 1568 117 3301
mp 22503 22643 22644
mp 1378 22645 3301
mp 5778 5785 22646
mp 5762 22476 22647
mp 659 22648 3301
+ 260 2654
+ 22650 1
* 16441 283
= 22651 22652
imp 22653 89
all 22654
imp 22655 89
s 221
* 22657 5
+ 491 22658
+ 1542 51
* 1 22660
+ 22659 22661
+ 22389 22662
= 22663 22468
spec 22654 22662 3301
+ 1 2654
* 22657 17
+ 2269 22667
+ 11580 51
* 5 22669
+ 22668 22670
+ 22666 22671
* 221 1
* 22673 283
= 22672 22674
= 1 14685
refl 708
law 22677
subst 22676 708 283 3301 22678
subst 11582 283 708 22679 11832
+ 198 5
+ 2338 51
+ 22681 22682
+ 22683 22671
* 221 22681
* 22685 1
= 22684 22686
subst 17740 132 6 3301 17742
+ 1103 5
+ 11599 51
+ 22689 22690
+ 22691 22671
= 22692 1
+ 491 491
+ 5 22694
+ 5 22695
+ 5 22696
+ 5 22697
+ 5 22698
+ 5 22699
+ 64 22700
+ 64 22701
+ 1 22702
+ 1 22703
+ 51 22704
+ 51 22705
+ 51 22706
+ 51 22707
s 6
+ 22709 1
* 221 22710
* 22711 6
* 221 22689
* 22713 173
= 1 22714
= 22714 1
+ 5 5
+ 1 22717
+ 1 22718
+ 51 22719
+ 51 22720
+ 51 22721
+ 51 22722
* 22723 10472
+ 5 11658
+ 5 22725
+ 51 22726
+ 51 22727
+ 51 22728
+ 51 22729
* 22730 11197
= 22731 1
+ 64 22699
+ 64 22733
+ 1 22734
+ 1 22735
+ 51 22736
+ 51 22737
+ 51 22738
+ 10472 22739
+ 2269 2269
+ 17 22741
+ 17 22742
+ 17 22743
+ 17 22744
+ 17 22745
+ 12860 22746
+ 12860 22747
+ 5 22748
+ 5 22749
+ 51 22750
+ 51 22751
+ 51 22752
+ 11197 22753
= 22754 1
+ 5 22739
+ 51 22756
+ 17 22753
+ 51 22758
= 22759 238
= 22758 1
+ 5 22738
+ 51 22762
+ 17 22752
+ 51 22764
= 22765 238
= 22764 1
+ 5 22737
+ 51 22768
+ 17 22751
+ 51 22770
= 22771 238
= 22770 1
+ 5 22736
+ 51 22774
+ 17 22750
+ 51 22776
= 22777 238
= 22776 1
+ 5 22735
+ 1 22780
+ 17 22749
+ 5 22782
= 22783 8
= 22782 1
+ 5 22734
+ 1 22786
+ 17 22748
+ 5 22788
= 22789 8
= 22788 1
+ 5 22733
+ 64 22792
+ 17 22747
+ 12860 22794
+ 12860 1
= 22795 22796
+ 17 22796
+ 12860 25
= 22798 22799
spec 14452 64 14453
spec 22800 22699 22801
refl 22793
law 22803
subst 22797 22792 22701 22802 22804
spec 22800 22733 22801
subst 22791 22793 22702 22805 22806
refl 22787
law 22808
subst 22790 22786 22702 22807 22809
spec 14452 1 14453
spec 32 22734 22811
subst 22785 22787 22703 22810 22812
refl 22781
law 22814
subst 22784 22780 22703 22813 22815
spec 32 22735 22811
subst 22779 22781 22704 22816 22817
refl 22775
law 22819
subst 22778 22774 22704 22818 22820
+ 17 238
+ 51 25
= 22822 22823
spec 14452 51 14453
spec 22824 22736 22825
subst 22773 22775 22705 22821 22826
refl 22769
law 22828
subst 22772 22768 22705 22827 22829
spec 22824 22737 22825
subst 22767 22769 22706 22830 22831
refl 22763
law 22833
subst 22766 22762 22706 22832 22834
spec 22824 22738 22825
subst 22761 22763 22707 22835 22836
refl 22757
law 22838
subst 22760 22756 22707 22837 22839
+ 11197 1
= 22841 22823
spec 10476 5 10477
spec 22842 22739 22843
subst 22755 22757 22708 22840 22844
* 51 10472
* 22722 10472
+ 22846 22847
* 22729 11197
+ 11749 22849
= 22850 1
+ 10472 22847
+ 11197 22849
= 22853 22841
= 22849 1
+ 64 22698
+ 64 22856
+ 1 22857
+ 1 22858
+ 51 22859
+ 51 22860
+ 10472 22861
+ 12860 22745
+ 12860 22863
+ 5 22864
+ 5 22865
+ 51 22866
+ 51 22867
+ 11197 22868
= 22869 1
+ 5 22861
+ 51 22871
+ 17 22868
+ 51 22873
= 22874 238
= 22873 1
+ 5 22860
+ 51 22877
+ 17 22867
+ 51 22879
= 22880 238
= 22879 1
+ 5 22859
+ 51 22883
+ 17 22866
+ 51 22885
= 22886 238
= 22885 1
+ 5 22858
+ 1 22889
+ 17 22865
+ 5 22891
= 22892 8
= 22891 1
+ 5 22857
+ 1 22895
+ 17 22864
+ 5 22897
= 22898 8
= 22897 1
+ 5 22856
+ 64 22901
+ 17 22863
+ 12860 22903
= 22904 22796
spec 22800 22698 22801
refl 22902
law 22907
subst 22905 22901 22733 22906 22908
spec 22800 22856 22801
subst 22900 22902 22734 22909 22910
refl 22896
law 22912
subst 22899 22895 22734 22911 22913
spec 32 22857 22811
subst 22894 22896 22735 22914 22915
refl 22890
law 22917
subst 22893 22889 22735 22916 22918
spec 32 22858 22811
subst 22888 22890 22736 22919 22920
refl 22884
law 22922
subst 22887 22883 22736 22921 22923
spec 22824 22859 22825
subst 22882 22884 22737 22924 22925
refl 22878
law 22927
subst 22881 22877 22737 22926 22928
spec 22824 22860 22825
subst 22876 22878 22738 22929 22930
refl 22872
law 22932
subst 22875 22871 22738 22931 22933
spec 22842 22861 22843
subst 22870 22872 22739 22934 22935
* 22721 10472
+ 22846 22937
* 22728 11197
+ 11749 22939
= 22940 1
+ 10472 22937
+ 11197 22939
= 22943 22841
= 22939 1
+ 64 22697
+ 64 22946
+ 1 22947
+ 1 22948
+ 51 22949
+ 10472 22950
+ 12860 22744
+ 12860 22952
+ 5 22953
+ 5 22954
+ 51 22955
+ 11197 22956
= 22957 1
+ 5 22950
+ 51 22959
+ 17 22956
+ 51 22961
= 22962 238
= 22961 1
+ 5 22949
+ 51 22965
+ 17 22955
+ 51 22967
= 22968 238
= 22967 1
+ 5 22948
+ 1 22971
+ 17 22954
+ 5 22973
= 22974 8
= 22973 1
+ 5 22947
+ 1 22977
+ 17 22953
+ 5 22979
= 22980 8
= 22979 1
+ 5 22946
+ 64 22983
+ 17 22952
+ 12860 22985
= 22986 22796
spec 22800 22697 22801
refl 22984
law 22989
subst 22987 22983 22856 22988 22990
spec 22800 22946 22801
subst 22982 22984 22857 22991 22992
refl 22978
law 22994
subst 22981 22977 22857 22993 22995
spec 32 22947 22811
subst 22976 22978 22858 22996 22997
refl 22972
law 22999
subst 22975 22971 22858 22998 23000
spec 32 22948 22811
subst 22970 22972 22859 23001 23002
refl 22966
law 23004
subst 22969 22965 22859 23003 23005
spec 22824 22949 22825
subst 22964 22966 22860 23006 23007
refl 22960
law 23009
subst 22963 22959 22860 23008 23010
spec 22842 22950 22843
subst 22958 22960 22861 23011 23012
* 22720 10472
+ 22846 23014
* 22727 11197
+ 11749 23016
= 23017 1
+ 10472 23014
+ 11197 23016
= 23020 22841
= 23016 1
+ 64 22696
+ 64 23023
+ 1 23024
+ 1 23025
+ 10472 23026
+ 12860 22743
+ 12860 23028
+ 5 23029
+ 5 23030
+ 11197 23031
= 23032 1
+ 5 23026
+ 51 23034
+ 17 23031
+ 51 23036
= 23037 238
= 23036 1
+ 5 23025
+ 1 23040
+ 17 23030
+ 5 23042
= 23043 8
= 23042 1
+ 5 23024
+ 1 23046
+ 17 23029
+ 5 23048
= 23049 8
= 23048 1
+ 5 23023
+ 64 23052
+ 17 23028
+ 12860 23054
= 23055 22796
spec 22800 22696 22801
refl 23053
law 23058
subst 23056 23052 22946 23057 23059
spec 22800 23023 22801
subst 23051 23053 22947 23060 23061
refl 23047
law 23063
subst 23050 23046 22947 23062 23064
spec 32 23024 22811
subst 23045 23047 22948 23065 23066
refl 23041
law 23068
subst 23044 23040 22948 23067 23069
spec 32 23025 22811
subst 23039 23041 22949 23070 23071
refl 23035
law 23073
subst 23038 23034 22949 23072 23074
spec 22842 23026 22843
subst 23033 23035 22950 23075 23076
* 22719 10472
+ 22846 23078
* 22726 11197
+ 11749 23080
= 23081 1
+ 10472 23078
+ 11197 23080
= 23084 22841
= 23080 1
+ 1 64
+ 1 23023
+ 23087 23088
+ 5 12860
+ 5 23028
+ 23090 23091
= 23092 1
+ 64 23088
+ 1 23094
+ 12860 23091
+ 5 23096
= 23097 8
+ 12860 8
+ 5 22796
= 23099 23100
+ 2216 8
+ 2216 1
+ 5 23103
= 23102 23104
all 23105
spec 34 64 3301
spec 23106 1 23107
spec 23101 23023 23108
refl 23095
law 23110
subst 23098 23094 23025 23109 23111
+ 23090 1
= 23113 23100
spec 23 1 3301
spec 22 64 23115
spec 23114 23088 23116
subst 23093 23095 23026 23112 23117
* 1 10472
* 22718 10472
+ 23119 23120
* 5 11197
* 22725 11197
+ 23122 23123
= 23124 1
+ 23087 23120
+ 23090 23123
= 23127 23113
= 23123 1
+ 23087 22696
spec 23114 22696 23116
* 22717 10472
+ 23119 23132
* 11658 11197
+ 23122 23134
= 23135 1
+ 23087 23132
+ 23090 23134
= 23138 23113
= 23134 1
+ 5 491
+ 23141 23141
+ 11602 11602
= 23143 1
+ 491 23141
+ 5 23145
+ 2269 11602
+ 17 23147
= 23148 25
+ 2269 25
+ 17 2833
= 23150 23151
spec 12606 5 12607
spec 23152 491 23153
refl 23146
law 23155
subst 23149 23145 22695 23154 23156
+ 11602 1
= 23158 23151
spec 14478 491 14479
spec 23159 23141 23160
subst 23144 23146 22696 23157 23161
* 5 10472
+ 23163 23163
+ 11750 11750
= 23165 1
+ 23141 23163
+ 11602 11750
= 23168 23158
= 11750 1
* 5 51
+ 23171 491
= 11761 12856
spec 53 5 3301
refl 23172
law 23175
subst 23173 23171 5 23174 23176
* 17 238
+ 11760 70
= 23178 23179
spec 12891 51 12892
spec 23180 5 23181
subst 23170 23172 23141 23177 23182
refl 23167
law 23184
subst 23169 23163 23141 23183 23185
+ 1 11750
= 23165 23187
refl 23164
law 23189
subst 23188 23163 23141 23183 23190
subst 23166 23167 23142 23186 23191
* 11658 1
+ 70 70
= 23193 23194
spec 16085 5 16086
spec 23195 10472 23196
subst 23140 23164 23142 23192 23197
subst 23140 23142 22696 23162 23198
refl 23137
law 23200
subst 23139 23132 22696 23199 23201
+ 1 23134
= 23135 23203
= 23122 1
+ 52 64
+ 23171 12860
+ 1 12860
= 23207 23208
spec 53 1 3301
refl 23206
law 23211
subst 23209 52 1 23210 23212
* 5 238
+ 23171 59
= 23214 23215
spec 74 1 3301
spec 73 51 23217
spec 23216 5 23218
subst 23205 23206 23087 23213 23219
refl 23133
law 23221
subst 23204 23119 23087 23220 23222
subst 23136 23137 23130 23202 23223
* 22725 1
+ 59 23193
= 23225 23226
spec 80 1 3301
spec 79 22717 23228
spec 23227 10472 23229
subst 23129 23133 23130 23224 23230
subst 23129 23130 23088 23131 23231
refl 23126
law 23233
subst 23128 23120 23088 23232 23234
+ 1 23123
= 23124 23236
refl 23121
law 23238
subst 23237 23119 23087 23220 23239
subst 23125 23126 23089 23235 23240
* 22726 1
+ 59 23225
= 23242 23243
spec 79 22718 23228
spec 23244 10472 23245
subst 23086 23121 23089 23241 23246
subst 23086 23089 23026 23118 23247
refl 23083
law 23249
subst 23085 23078 23026 23248 23250
+ 1 23080
= 23081 23252
= 11749 1
+ 9820 239
= 11785 1
+ 51 239
= 11788 238
spec 56 5 3301
refl 23257
law 23260
subst 23258 239 5 23259 23261
+ 1 11688
= 11785 23263
refl 23255
law 23265
subst 23264 9820 51 9837 23266
subst 23256 23257 10472 23262 23267
spec 10549 5 10555
subst 23254 23255 10472 23268 23269
refl 23079
law 23271
subst 23253 22846 10472 23270 23272
subst 23082 23083 23027 23251 23273
* 22727 1
+ 55 23242
= 23275 23276
spec 10568 22719 10569
spec 23277 10472 23278
subst 23022 23079 23027 23274 23279
subst 23022 23027 22950 23077 23280
refl 23019
law 23282
subst 23021 23014 22950 23281 23283
+ 1 23016
= 23017 23285
refl 23015
law 23287
subst 23286 22846 10472 23270 23288
subst 23018 23019 22951 23284 23289
* 22728 1
+ 55 23275
= 23291 23292
spec 10568 22720 10569
spec 23293 10472 23294
subst 22945 23015 22951 23290 23295
subst 22945 22951 22861 23013 23296
refl 22942
law 23298
subst 22944 22937 22861 23297 23299
+ 1 22939
= 22940 23301
refl 22938
law 23303
subst 23302 22846 10472 23270 23304
subst 22941 22942 22862 23300 23305
* 22729 1
+ 55 23291
= 23307 23308
spec 10568 22721 10569
spec 23309 10472 23310
subst 22855 22938 22862 23306 23311
subst 22855 22862 22739 22936 23312
refl 22852
law 23314
subst 22854 22847 22739 23313 23315
+ 1 22849
= 22850 23317
refl 22848
law 23319
subst 23318 22846 10472 23270 23320
subst 22851 22852 22740 23316 23321
* 22730 1
+ 55 23307
= 23323 23324
spec 10568 22722 10569
spec 23325 10472 23326
subst 22732 22848 22740 23322 23327
subst 22732 22740 22708 22845 23328
* 22723 6
* 22730 173
= 23331 23323
= 173 1
spec 7745 51 12995
= 1 2336
= 2336 1
s 8212
= 11222 198
refl 23337
law 23339
subst 23338 8212 5 8215 23340
addS 5 0
law 23342
subst 23336 23337 6 23341 23343
refl 2270
law 23345
subst 23335 2270 6 23344 23346
subst 23333 2270 10472 23334 23347
refl 23330
law 23349
subst 23332 6 10472 23348 23350
* 1 173
= 22714 23352
= 22713 1
+ 51 13
+ 51 23355
* 11684 23356
+ 51 7795
+ 51 23358
* 11684 23359
= 23360 1
+ 23356 23356
+ 23359 23359
= 23363 1
+ 23355 23356
+ 51 23365
+ 23358 23359
+ 51 23367
= 23368 238
= 23367 1
+ 13 23356
+ 51 23371
+ 7795 23359
+ 51 23373
= 23374 238
= 23373 1
+ 51 22718
+ 51 23377
+ 1 23378
+ 51 22725
+ 51 23380
+ 5 23381
= 23382 1
+ 1 23377
+ 51 23384
+ 5 23380
+ 51 23386
= 23387 238
+ 5 238
= 23389 10474
spec 34 1 3301
spec 33 51 23391
spec 23390 22718 23392
refl 23385
law 23394
subst 23388 23384 22720 23393 23395
spec 23390 23377 23392
subst 23383 23385 22721 23396 23397
+ 5 23356
+ 1 23399
+ 17 23359
+ 5 23401
= 23402 8
= 23401 1
+ 5 23355
+ 51 23405
+ 17 23358
+ 51 23407
= 23408 238
= 23407 1
+ 5 13
+ 51 23411
+ 17 7795
+ 51 23413
= 23414 238
spec 32 5 22811
refl 23412
law 23417
subst 23415 23411 22718 23416 23418
spec 22824 13 22825
subst 23410 23412 23377 23419 23420
refl 23406
law 23422
subst 23409 23405 23377 23421 23423
spec 22824 23355 22825
subst 23404 23406 23378 23424 23425
refl 23400
law 23427
subst 23403 23399 23378 23426 23428
+ 7795 1
= 23430 31
spec 22 5 23115
spec 23431 23356 23432
subst 23376 23400 23379 23429 23433
subst 23376 23379 22721 23398 23434
refl 23372
law 23436
subst 23375 23371 22721 23435 23437
+ 23358 1
+ 51 23430
= 23439 23440
spec 10476 13 10477
spec 23441 23356 23442
subst 23370 23372 22722 23438 23443
refl 23366
law 23445
subst 23369 23365 22722 23444 23446
+ 23359 1
+ 51 23439
= 23448 23449
spec 10476 23355 10477
spec 23450 23356 23451
subst 23364 23366 22723 23447 23452
* 51 23356
+ 23454 23454
* 51 23359
+ 23456 23456
= 23457 1
+ 23356 23454
+ 23359 23456
= 23460 23448
= 23456 1
* 51 23355
+ 9820 23463
* 51 23358
+ 9820 23465
= 23466 1
+ 51 23463
+ 51 23465
= 23469 238
= 23465 1
* 51 13
+ 9820 23472
* 51 7795
+ 9820 23474
= 23475 1
+ 51 23472
+ 51 23474
= 23478 238
= 23474 1
+ 55 239
+ 239 11688
= 23482 1
+ 1 239
+ 5 11688
= 23485 8
refl 23484
law 23487
subst 23486 239 5 23259 23488
= 23482 23263
refl 23481
law 23491
subst 23490 55 1 15759 23492
subst 23483 23484 13 23489 23493
spec 10553 1 10554
spec 10552 5 23495
subst 23480 23481 13 23494 23496
refl 23477
law 23498
subst 23479 23472 13 23497 23499
+ 1 23474
= 23475 23501
refl 23473
law 23503
subst 23502 9820 51 9837 23504
subst 23476 23477 23355 23500 23505
spec 10549 13 10555
subst 23471 23473 23355 23506 23507
refl 23468
law 23509
subst 23470 23463 23355 23508 23510
+ 1 23465
= 23466 23512
refl 23464
law 23514
subst 23513 9820 51 9837 23515
subst 23467 23468 23356 23511 23516
spec 10549 23355 10555
subst 23462 23464 23356 23517 23518
refl 23459
law 23520
subst 23461 23454 23356 23519 23521
+ 1 23456
= 23457 23523
refl 23455
law 23525
subst 23524 23454 23356 23519 23526
subst 23458 23459 23362 23522 23527
spec 11707 23356 11708
subst 23361 23455 23362 23528 23529
subst 23361 23362 22723 23453 23530
* 11684 22710
* 11684 22689
= 23533 11705
= 22689 1
+ 51 10472
+ 23536 1
+ 51 11197
+ 23538 5
= 23539 1
+ 51 10473
+ 11197 5
+ 51 23542
= 23543 238
= 23542 1
+ 51 18
= 23546 238
spec 7745 1 12995
refl 10474
law 23549
subst 23547 8 13 23548 23550
spec 22842 1 22843
subst 23545 10474 23355 23551 23552
refl 23541
law 23554
subst 23544 10473 23355 23553 23555
+ 23538 1
+ 51 22841
= 23557 23558
spec 10476 10472 10477
spec 23559 1 23560
subst 23540 23541 23356 23556 23561
= 22689 13
= 1103 1
+ 10472 51
+ 11197 51
= 23566 1
+ 51 2270
+ 51 2336
= 23569 238
refl 23568
law 23571
subst 23570 2270 10472 23334 23572
spec 22842 51 22843
subst 23567 23568 23536 23573 23574
s 10472
= 1 23566
+ 10472 0
s 23578
+ 11197 0
s 23580
= 23581 198
add0 10472
law 23583
refl 23579
law 23585
subst 23582 23578 10472 23584 23586
addS 10472 0
law 23588
subst 23567 23579 23576 23587 23589
refl 23565
law 23591
subst 23577 23565 23576 23590 23592
= 1103 198
refl 22709
law 23595
subst 23594 6 10472 23348 23596
subst 23564 23576 23565 23593 23597
subst 23564 23565 23536 23575 23598
refl 22710
law 23600
subst 23563 22709 23536 23599 23601
subst 23535 23537 23356 23562 23602
refl 23532
law 23604
subst 23534 22710 23356 23603 23605
* 1 22689
= 22713 23607
refl 22711
law 23609
subst 23608 221 11684 11727 23610
subst 23354 23532 23357 23606 23611
subst 23354 23357 22723 23531 23612
refl 22712
law 23614
subst 23353 22711 22723 23613 23615
subst 22716 23330 22724 23351 23616
subst 22716 22724 22708 23329 23617
subst 22715 22712 22708 23618 23615
+ 5 23141
+ 5 23620
+ 1 23621
+ 51 23622
+ 51 23623
+ 51 23624
+ 51 23625
+ 64 23621
+ 64 23627
+ 1 23628
+ 23626 23629
+ 17 11603
+ 5 23631
+ 51 23632
+ 51 23633
+ 51 23634
+ 51 23635
+ 12860 23631
+ 12860 23637
+ 5 23638
+ 23636 23639
= 23640 1
+ 23625 23629
+ 51 23642
+ 23635 23639
+ 51 23644
= 23645 238
= 23644 1
+ 23624 23629
+ 51 23648
+ 23634 23639
+ 51 23650
= 23651 238
= 23650 1
+ 23623 23629
+ 51 23654
+ 23633 23639
+ 51 23656
= 23657 238
= 23656 1
+ 23622 23629
+ 51 23660
+ 23632 23639
+ 51 23662
= 23663 238
= 23662 1
+ 23621 23629
+ 1 23666
+ 23631 23639
+ 5 23668
= 23669 8
= 23668 1
+ 23620 23629
+ 5 23672
+ 11603 23639
+ 17 23674
= 23675 25
= 23674 1
+ 23141 23629
+ 5 23678
+ 11602 23639
+ 17 23680
= 23681 25
= 23680 1
+ 491 23629
+ 5 23684
+ 2269 23639
+ 17 23686
= 23687 25
= 23686 1
+ 491 23628
+ 1 23690
+ 2269 23638
+ 5 23692
= 23693 8
= 23692 1
+ 491 23627
+ 64 23696
+ 2269 23637
+ 12860 23698
= 23699 22796
= 23698 1
+ 491 23621
+ 64 23702
+ 2269 23631
+ 12860 23704
= 23705 22796
= 23704 1
+ 491 23620
+ 5 23708
+ 2269 11603
+ 17 23710
= 23711 25
= 23710 1
spec 23152 23141 23153
subst 23713 23146 22696 23157 23714
refl 23709
law 23716
subst 23712 23708 22696 23715 23717
spec 23152 23620 23153
subst 23707 23709 22697 23718 23719
refl 23703
law 23721
subst 23706 23702 22697 23720 23722
+ 2269 22796
+ 12860 2833
= 23724 23725
spec 12606 64 12607
spec 23726 23621 23727
subst 23701 23703 22946 23723 23728
refl 23697
law 23730
subst 23700 23696 22946 23729 23731
spec 23726 23627 23727
subst 23695 23697 22947 23732 23733
refl 23691
law 23735
subst 23694 23690 22947 23734 23736
+ 2269 8
+ 5 2833
= 23738 23739
spec 12606 1 12607
spec 23740 23628 23741
subst 23689 23691 22948 23737 23742
refl 23685
law 23744
subst 23688 23684 22948 23743 23745
spec 23159 23629 23160
subst 23683 23685 22971 23746 23747
subst 23683 22971 22858 22998 23748
refl 23679
law 23750
subst 23682 23678 22858 23749 23751
+ 11603 1
+ 17 23158
= 23753 23754
spec 14478 23141 14479
spec 23755 23629 23756
subst 23677 23679 22889 23752 23757
subst 23677 22889 22735 22916 23758
refl 23673
law 23760
subst 23676 23672 22735 23759 23761
+ 23631 1
+ 17 23753
= 23763 23764
spec 14478 23620 14479
spec 23765 23629 23766
subst 23671 23673 22780 23762 23767
subst 23671 22780 22703 22813 23768
refl 23667
law 23770
subst 23670 23666 22703 23769 23771
+ 23632 1
+ 5 23763
= 23773 23774
spec 22 23621 23115
spec 23775 23629 23776
subst 23665 23667 22704 23772 23777
refl 23661
law 23779
subst 23664 23660 22704 23778 23780
+ 23633 1
+ 51 23773
= 23782 23783
spec 10476 23622 10477
spec 23784 23629 23785
subst 23659 23661 22705 23781 23786
refl 23655
law 23788
subst 23658 23654 22705 23787 23789
+ 23634 1
+ 51 23782
= 23791 23792
spec 10476 23623 10477
spec 23793 23629 23794
subst 23653 23655 22706 23790 23795
refl 23649
law 23797
subst 23652 23648 22706 23796 23798
+ 23635 1
+ 51 23791
= 23800 23801
spec 10476 23624 10477
spec 23802 23629 23803
subst 23647 23649 22707 23799 23804
refl 23643
law 23806
subst 23646 23642 22707 23805 23807
+ 23636 1
+ 51 23800
= 23809 23810
spec 10476 23625 10477
spec 23811 23629 23812
subst 23641 23643 22708 23808 23813
+ 23626 22662
+ 23636 22671
= 23816 23809
= 22671 1
+ 64 64
+ 1 23819
+ 23621 23820
+ 12860 12860
+ 5 23822
+ 23631 23823
= 23824 1
+ 64 23620
+ 64 23826
+ 1 23827
+ 5 23828
+ 12860 11603
+ 12860 23830
+ 5 23831
+ 17 23832
= 23833 1
+ 5 23827
+ 1 23835
+ 17 23831
+ 5 23837
= 23838 8
= 23837 1
+ 5 23826
+ 64 23841
+ 17 23830
+ 12860 23843
= 23844 22796
spec 22800 23620 22801
refl 23842
law 23847
subst 23845 23841 23627 23846 23848
spec 22800 23826 22801
subst 23840 23842 23628 23849 23850
refl 23836
law 23852
subst 23839 23835 23628 23851 23853
spec 32 23827 22811
subst 23834 23836 23629 23854 23855
+ 23620 23820
+ 5 23857
+ 11603 23823
+ 17 23859
= 23860 25
= 23859 1
+ 64 23141
+ 64 23863
+ 1 23864
+ 5 23865
+ 12860 11602
+ 12860 23867
+ 5 23868
+ 17 23869
= 23870 1
+ 5 23864
+ 1 23872
+ 17 23868
+ 5 23874
= 23875 8
= 23874 1
+ 5 23863
+ 64 23878
+ 17 23867
+ 12860 23880
= 23881 22796
spec 22800 23141 22801
refl 23879
law 23884
subst 23882 23878 23826 23883 23885
spec 22800 23863 22801
subst 23877 23879 23827 23886 23887
refl 23873
law 23889
subst 23876 23872 23827 23888 23890
spec 32 23864 22811
subst 23871 23873 23828 23891 23892
+ 23141 23820
+ 5 23894
+ 11602 23823
+ 17 23896
= 23897 25
= 23896 1
+ 64 491
+ 64 23900
+ 1 23901
+ 5 23902
+ 12860 2269
+ 12860 23904
+ 5 23905
+ 17 23906
= 23907 1
+ 5 23901
+ 1 23909
+ 17 23905
+ 5 23911
= 23912 8
= 23911 1
+ 5 23900
+ 64 23915
+ 17 23904
+ 12860 23917
= 23918 22796
spec 22800 491 22801
refl 23916
law 23921
subst 23919 23915 23863 23920 23922
spec 22800 23900 22801
subst 23914 23916 23864 23923 23924
refl 23910
law 23926
subst 23913 23909 23864 23925 23927
spec 32 23901 22811
subst 23908 23910 23865 23928 23929
+ 491 23820
+ 5 23931
+ 2269 23823
+ 17 23933
= 23934 25
= 23933 1
+ 491 23819
+ 1 23937
+ 2269 23822
+ 5 23939
= 23940 8
= 23939 1
+ 491 64
+ 64 23943
+ 2269 12860
+ 12860 23945
= 23946 22796
= 2833 12856
spec 15 491 3301
spec 23948 64 23949
refl 23944
law 23951
subst 23947 23943 23900 23950 23952
spec 23726 64 23727
subst 23942 23944 23901 23953 23954
refl 23938
law 23956
subst 23941 23937 23901 23955 23957
spec 23740 23819 23741
subst 23936 23938 23902 23958 23959
refl 23932
law 23961
subst 23935 23931 23902 23960 23962
spec 23159 23820 23160
subst 23899 23932 23903 23963 23964
subst 23899 23903 23865 23930 23965
refl 23895
law 23967
subst 23898 23894 23865 23966 23968
spec 23755 23820 23756
subst 23862 23895 23866 23969 23970
subst 23862 23866 23828 23893 23971
refl 23858
law 23973
subst 23861 23857 23828 23972 23974
spec 23765 23820 23766
subst 23825 23858 23829 23975 23976
subst 23825 23829 23629 23856 23977
+ 23621 22661
+ 23631 22670
= 23980 23763
= 22670 1
+ 51 22717
* 1 23983
+ 51 11658
* 5 23985
= 23986 1
* 1 22717
+ 52 23988
* 5 11658
+ 23171 23990
= 23991 1
+ 1 23988
+ 5 23990
= 23994 8
* 5 25
+ 12860 59
= 23996 23997
spec 73 5 23217
spec 23998 5 23999
refl 23993
law 24001
subst 23995 23988 23819 24000 24002
+ 1 23990
= 23991 24004
refl 23989
law 24006
subst 24005 52 1 23210 24007
subst 23992 23993 23820 24003 24008
spec 23216 22717 23218
subst 23987 23989 23820 24009 24010
= 22670 59
= 22669 1
+ 22717 51
+ 11658 51
= 24015 1
+ 5 10472
spec 22824 5 22825
+ 5 2270
+ 17 2336
= 24020 25
refl 24019
law 24022
subst 24021 2270 10472 23334 24023
+ 11658 1
+ 17 25
= 24025 24026
spec 14478 5 14479
spec 24027 51 24028
subst 24016 24019 24017 24024 24029
subst 24016 24017 23983 24018 24030
= 22669 2267
= 11580 1
* 11684 5
= 11685 1
+ 239 239
= 11689 1
+ 5 239
= 11692 25
refl 24038
law 24040
subst 24039 239 5 23259 24041
= 11689 23263
refl 24036
law 24044
subst 24043 239 5 23259 24045
subst 24037 24038 22717 24042 24046
spec 11707 5 11708
subst 24035 24036 22717 24047 24048
= 11580 10210
refl 1542
law 24051
subst 24050 221 11684 11727 24052
subst 24033 24034 22717 24049 24053
refl 22660
law 24055
subst 24032 1542 22717 24054 24056
subst 24013 24014 23983 24031 24057
refl 22661
law 24059
subst 24012 22660 23983 24058 24060
subst 23982 23984 23820 24011 24061
refl 23979
law 24063
subst 23981 22661 23820 24062 24064
+ 1 22670
= 22671 24066
= 22668 1
+ 5 22717
+ 491 24069
+ 17 11658
+ 2269 24071
= 24072 1
+ 491 22717
+ 5 24074
+ 17 11659
= 24076 25
= 11659 1
+ 491 5
+ 5 24079
= 11664 25
spec 23948 5 23949
refl 24080
law 24083
subst 24081 24079 23141 24082 24084
spec 23152 5 23153
subst 24078 24080 23620 24085 24086
refl 24075
law 24088
subst 24077 24074 23620 24087 24089
spec 23152 22717 23153
subst 24073 24075 23621 24090 24091
= 22668 2833
= 22667 1
+ 51 11684
* 24095 5
* 24095 17
= 24097 1
+ 239 24034
+ 11688 11685
= 24100 1
+ 5 24034
+ 17 11685
= 24103 25
refl 24102
law 24105
subst 24104 24034 22717 24049 24106
+ 1 11685
= 24100 24108
refl 24099
law 24110
subst 24109 239 5 23259 24111
subst 24101 24102 24069 24107 24112
* 24095 1
+ 55 11705
= 24114 24115
spec 10568 11684 10569
spec 24116 5 24117
subst 24098 24099 24069 24113 24118
= 22667 10210
= 22657 1
+ 11684 51
+ 11684 1
+ 51 238
= 24123 24124
spec 10476 51 10477
spec 24125 51 24126
s 11684
= 1 24122
= 24122 1
+ 11684 0
s 24131
= 24132 198
add0 11684
law 24134
refl 24132
law 24136
subst 24133 24131 11684 24135 24137
addS 11684 0
law 24139
subst 24130 24132 24128 24138 24140
refl 24122
law 24142
subst 24129 24122 24128 24141 24143
= 22657 198
refl 22657
law 24146
subst 24145 221 11684 11727 24147
subst 24121 24128 24122 24144 24148
subst 24121 24122 24095 24127 24149
refl 22658
law 24151
subst 24120 22657 24095 24150 24152
subst 24094 24096 24069 24119 24153
refl 22659
law 24155
subst 24093 22658 24069 24154 24156
subst 24068 24070 23621 24092 24157
refl 22662
law 24159
subst 24067 22659 23621 24158 24160
subst 23818 23979 23821 24065 24161
subst 23818 23821 23629 23978 24162
refl 23815
law 24164
subst 23817 22662 23629 24163 24165
+ 1 22671
= 22692 24167
* 6 6
+ 24169 51
+ 22710 24170
= 22691 1
+ 51 23620
+ 51 24173
+ 23356 24174
+ 51 11604
+ 23359 24176
= 24177 1
+ 23355 24174
+ 51 24179
+ 23358 24176
+ 51 24181
= 24182 238
= 24181 1
+ 13 24174
+ 51 24185
+ 7795 24176
+ 51 24187
= 24188 238
= 24187 1
+ 51 23621
+ 51 24191
+ 1 24192
+ 51 23631
+ 51 24194
+ 5 24195
= 24196 1
+ 1 24191
+ 51 24198
+ 5 24194
+ 51 24200
= 24201 238
spec 23390 23621 23392
refl 24199
law 24204
subst 24202 24198 23623 24203 24205
spec 23390 24191 23392
subst 24197 24199 23624 24206 24207
+ 5 24174
+ 1 24209
+ 17 24176
+ 5 24211
= 24212 8
= 24211 1
+ 5 24173
+ 51 24215
+ 17 11604
+ 51 24217
= 24218 238
spec 22824 23620 22825
refl 24216
law 24221
subst 24219 24215 24191 24220 24222
spec 22824 24173 22825
subst 24214 24216 24192 24223 24224
refl 24210
law 24226
subst 24213 24209 24192 24225 24227
spec 23431 24174 23432
subst 24190 24210 24193 24228 24229
subst 24190 24193 23624 24208 24230
refl 24186
law 24232
subst 24189 24185 23624 24231 24233
spec 23441 24174 23442
subst 24184 24186 23625 24234 24235
refl 24180
law 24237
subst 24183 24179 23625 24236 24238
spec 23450 24174 23451
subst 24178 24180 23626 24239 24240
+ 23356 24170
+ 23359 22690
= 24243 23448
= 22690 1
+ 24173 51
+ 11604 51
= 24247 1
+ 23620 51
+ 51 24249
+ 51 11608
= 24251 238
= 11608 1
+ 51 23141
+ 5 24254
spec 22824 23141 22825
+ 23141 51
+ 5 24257
= 11621 25
= 11620 1
+ 51 491
+ 5 24261
spec 22824 491 22825
+ 491 51
+ 5 24264
= 11630 25
spec 23948 51 23949
refl 24265
law 24268
subst 24266 24264 24261 24267 24269
spec 23159 51 23160
subst 24260 24265 24262 24270 24271
subst 24260 24262 24254 24263 24272
refl 24258
law 24274
subst 24259 24257 24254 24273 24275
spec 23755 51 23756
subst 24253 24258 24255 24276 24277
subst 24253 24255 24173 24256 24278
refl 24250
law 24280
subst 24252 24249 24173 24279 24281
+ 11604 1
+ 51 23753
= 24283 24284
spec 10476 23620 10477
spec 24285 51 24286
subst 24248 24250 24174 24282 24287
= 22690 2267
= 11599 1
* 10472 10472
= 11741 1
+ 10472 23141
spec 22842 23141 22843
+ 22846 23163
= 11751 1
+ 10472 23163
= 11756 22841
refl 24297
law 24299
subst 24298 23163 23141 23183 24300
= 11751 23187
refl 24295
law 24303
subst 24302 22846 10472 23270 24304
subst 24296 24297 24293 24301 24305
* 11197 1
+ 55 70
= 24307 24308
spec 10568 5 10569
spec 24309 10472 24310
subst 24292 24295 24293 24306 24311
subst 24292 24293 24173 24294 24312
* 10472 6
= 11808 24307
refl 24314
law 24316
subst 24315 6 10472 23348 24317
= 11599 23352
refl 24169
law 24320
subst 24319 6 10472 23348 24321
subst 24290 24314 24291 24318 24322
subst 24290 24291 24173 24313 24323
refl 24170
law 24325
subst 24289 24169 24173 24324 24326
subst 24245 24246 24174 24288 24327
refl 24242
law 24329
subst 24244 24170 24174 24328 24330
+ 1 22690
= 22691 24332
refl 24171
law 24334
subst 24333 22710 23356 23603 24335
subst 24172 24242 24175 24331 24336
subst 24172 24175 23626 24241 24337
+ 24171 22662
refl 24339
law 24340
subst 24168 24171 23626 24338 24341
subst 22693 23815 23630 24166 24342
subst 22693 23630 22708 23814 24343
subst 22693 22708 22712 23619 24344
subst 22687 6 132 22688 24345
subst 22675 708 283 22680 24346
mp 22664 22665 24347
intro 24348
mp 22656 3301 24349
intro 24350
gen 24351
mp 22475 22649 24352
intro 24353
dne 24354
mp 22472 3301 24355
intro 24356
gen 24357
mp 22465 22467 24358
intro 24359
dne 24360
mp 22381 22462 24361
intro 24362
intro 24363
intro 24364
intro 24365
gen 24366
gen 24367
gen 24368
gen 24369
mp 2400 22375 24370
intro 24371
= 14701 140
imp 24373 89
all 24374
imp 24375 89
= 2368 14700
imp 24377 89
all 24378
imp 24379 89
s 2183
+ 24381 1
= 24382 14716
imp 24383 89
all 24384
imp 24385 89
= 24382 5
imp 24387 89
all 24388
imp 24389 89
imp 14725 24390
imp 24386 24391
+ 1426 1
= 24393 17
imp 24394 89
all 24395
imp 24396 89
= 24393 5
imp 24398 89
all 24399
imp 24400 89
imp 113 24401
imp 24397 24402
all 24403
spec 130 2841 3301
spec 24404 14672 24405
spec 24392 25 24406
= 2841 14672
= 2367 1
imp 24409 24390
spec 115 2841 3301
spec 24410 14672 24411
= 1 14700
s 133
= 708 24414
spec 11 117 3301
spec 24415 5 24416
refl 14672
law 24418
subst 24413 14672 2841 24417 24419
mp 24408 24412 24420
mp 24380 24407 24421
= 14717 7947
imp 24423 89
all 24424
imp 24425 89
imp 126 24426
imp 2035 24427
= 939 283
imp 24429 89
all 24430
imp 24431 89
+ 938 17
+ 24433 1
= 24434 623
imp 24435 89
all 24436
imp 24437 89
imp 113 24438
imp 24432 24439
all 24440
= 1889 117
imp 24442 89
all 24443
imp 24444 89
+ 940 17
+ 24446 1
= 24447 140
imp 24448 89
all 24449
imp 24450 89
imp 113 24451
imp 24445 24452
all 24453
all 24454
spec 149 254 3301
spec 24455 17 24456
spec 24441 5 24457
spec 24428 1 24458
mp 1999 24459 3301
mp 113 24460 3301
mp 24376 24422 24461
intro 24462
intro 24463
gen 24464
gen 24465
gen 24466
gen 24467
mp 2378 24372 24468
intro 24469
imp 1715 2359
all 24471
all 24472
imp 2362 24473
all 24474
imp 1659 2341
all 24476
all 24477
ind 2362
imp 16402 1636
imp 24480 89
imp 24481 89
imp 9712 24482
imp 24483 89
imp 24484 89
imp 253 24485
imp 24486 89
imp 24487 89
imp 237 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 24499 89
all 24500
imp 24501 89
imp 16467 197
imp 24503 89
imp 24502 24504
imp 9785 1662
all 24506
+ 1721 1571
s 24508
+ 24509 1
= 24510 302
imp 24511 89
all 24512
imp 24513 89
+ 307 24508
= 267 24515
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
imp 24514 24520
imp 24521 89
imp 24522 1755
imp 24523 89
imp 292 24524
imp 276 24525
imp 259 24526
all 24527
all 24528
all 24529
imp 24530 1639
imp 24531 89
imp 24532 89
imp 253 24533
imp 24534 89
imp 24535 89
imp 237 24536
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
imp 24547 89
all 24548
imp 24549 89
imp 24550 1662
all 24551
all 24552
spec 1666 117 3301
spec 24553 17 24554
spec 24507 5 24555
spec 24505 1 24556
mp 1659 24557 3301
mp 1660 3301 3301
intro 24559
intro 24560
mp 1661 24558 24561
intro 24562
dne 24563
subst 9786 5 51 24564 9788
= 9820 2358
mp 196 3301 3301
intro 24567
intro 24568
mp 1661 24558 24569
intro 24570
dne 24571
subst 3264 1 0 24572 8087
* 17 9842
+ 24574 51
= 1 9861
= 9861 1
= 9861 2267
= 9849 1
= 9849 391
refl 24574
law 24581
subst 24580 9842 0 9856 24582
subst 24579 15484 0 16258 24583
refl 24575
law 24585
subst 24578 24574 0 24584 24586
subst 24577 9846 51 9847 24587
subst 24576 24575 51 24588 24586
subst 9881 51 24575 24589 9837
subst 24566 0 1 24573 24590
subst 8510 51 5 24565 24591
intro 24592
gen 24593
gen 24594
mp 24478 24479 24595
imp 16293 1884
all 24597
all 24598
all 24599
imp 16313 17336
imp 24601 89
imp 24602 89
imp 24600 24603
imp 24604 89
imp 24605 89
imp 253 24606
imp 24607 89
imp 24608 89
imp 237 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
all 24621
imp 24622 89
imp 2677 3139
all 24624
all 24625
all 24626
imp 24627 16830
imp 24628 89
imp 24629 89
imp 253 24630
imp 24631 89
imp 24632 89
imp 237 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
= 132 8652
= 17 8655
imp 24649 89
imp 24648 24650
imp 24651 89
imp 24652 89
imp 24647 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24623 24661
imp 16867 1759
all 24663
all 24664
all 24665
= 939 16874
imp 24667 89
all 24668
imp 24669 89
+ 16879 260
= 132 24671
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 24670 24676
imp 24677 89
imp 24678 16903
imp 24679 89
imp 24680 89
imp 24666 24681
imp 24682 89
imp 24683 89
imp 253 24684
imp 24685 89
imp 24686 89
imp 237 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
imp 14919 2717
all 24702
all 24703
all 24704
imp 24705 16954
imp 24706 89
imp 24707 89
imp 253 24708
imp 24709 89
imp 24710 89
imp 237 24711
imp 24712 89
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
= 117 8685
= 17 8688
imp 24727 89
imp 24726 24728
imp 24729 89
imp 24730 89
imp 24725 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 24701 24739
all 24740
imp 1000 3139
all 24742
all 24743
all 24744
imp 24745 1695
imp 24746 89
imp 24747 89
imp 253 24748
imp 24749 89
imp 24750 89
imp 237 24751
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
imp 24762 89
all 24763
imp 24764 89
imp 1719 8975
all 24766
all 24767
all 24768
imp 24769 1798
imp 24770 89
imp 24771 89
imp 253 24772
imp 24773 89
imp 24774 89
imp 237 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
all 24787
imp 24788 89
= 117 16975
imp 24790 16978
imp 24791 89
imp 24792 89
imp 24789 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24765 24801
all 24802
all 24803
+ 2679 897
s 24805
+ 24806 1
= 24807 302
imp 24808 89
all 24809
imp 24810 89
+ 307 24805
= 267 24812
imp 24813 89
all 24814
imp 24815 89
imp 24816 89
imp 24811 24817
imp 24818 89
imp 24819 2713
imp 24820 89
imp 292 24821
imp 276 24822
imp 1000 24823
all 24824
all 24825
all 24826
imp 24827 1695
imp 24828 89
imp 24829 89
imp 253 24830
imp 24831 89
imp 24832 89
imp 237 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
+ 4146 1723
s 24848
+ 24849 1
= 24850 302
imp 24851 89
all 24852
imp 24853 89
+ 307 24848
= 267 24855
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
imp 24854 24860
imp 24861 89
imp 24862 4179
imp 24863 89
imp 292 24864
imp 276 24865
imp 1719 24866
all 24867
all 24868
all 24869
imp 24870 1798
imp 24871 89
imp 24872 89
imp 253 24873
imp 24874 89
imp 24875 89
imp 237 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
all 24888
imp 24889 89
+ 1945 1819
= 117 24891
imp 24892 17108
imp 24893 89
imp 24894 89
imp 24890 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
imp 24847 24903
all 24904
all 24905
all 24906
spec 1841 132 3301
spec 24907 117 24908
spec 24804 17 24909
spec 24741 5 24910
spec 24662 1 24911
mp 1715 24912 3301
= 2269 8553
+ 11072 51
= 2335 24915
+ 11074 51
= 2338 24917
= 1 132
refl 117
law 24920
subst 24919 117 1820 3301 24921
= 11884 8650
subst 16466 17 1823 3301 16596
* 11135 11135
* 11137 11137
* 260 24926
+ 24927 51
= 24925 24928
imp 11134 24929
imp 3074 24930
* 8685 8685
* 8688 8688
* 267 24933
+ 24934 51
= 24932 24935
imp 8684 24936
imp 2673 24937
all 24938
= 15148 2336
+ 316 70
* 24941 24941
* 8714 8714
* 17 24943
+ 24944 51
= 24942 24945
imp 2341 24946
imp 24940 24947
all 24948
all 24949
spec 2354 260 3301
spec 24950 283 24951
spec 24939 5 24952
spec 24931 1 24953
mp 8681 24954 3301
imp 7355 16827
imp 24956 89
imp 24957 89
imp 24627 24958
imp 24959 89
imp 24960 89
imp 253 24961
imp 24962 89
imp 24963 89
imp 237 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
all 24970
imp 24971 89
imp 24972 89
all 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
imp 24978 11134
imp 24725 8684
all 24980
spec 24981 5 3301
spec 24979 1 24982
mp 1818 24983 3301
mp 8620 24955 24984
subst 24923 1823 17 24924 24985
subst 24918 1820 117 24922 24986
intro 24987
mp 1824 3301 3301
intro 24989
intro 24990
mp 1826 3301 24991
intro 24992
dne 24993
mp 1824 24988 24994
intro 24995
mp 1821 3301 3301
intro 24997
intro 24998
mp 1826 3301 24999
intro 25000
dne 25001
mp 1821 24996 25002
intro 25003
mp 1827 3301 3301
intro 25005
intro 25006
mp 1829 3301 25007
intro 25008
dne 25009
mp 1827 25004 25010
intro 25011
mp 1818 3301 3301
intro 25013
intro 25014
mp 1829 3301 25015
intro 25016
dne 25017
mp 1818 25012 25018
intro 25019
mp 1830 25020 3301
mp 24916 3301 25021
intro 25022
gen 25023
mp 1832 3301 25024
intro 25025
dne 25026
mp 24914 3301 25027
intro 25028
gen 25029
mp 1835 24913 25030
intro 25031
dne 25032
intro 25033
gen 25034
gen 25035
intro 25036
gen 25037
mp 24475 24596 25038
intro 25039
gen 25040
gen 25041
mp 2366 24470 25042
intro 25043
+ 2214 153
* 25045 25045
= 25046 1
* 500 5
* 25048 1
* 221 25049
+ 10117 25050
* 2269 2338
+ 25051 25052
* 2246 17
* 25054 5
* 221 25055
+ 10077 25056
+ 25057 10117
= 25058 1
+ 2903 25050
* 11340 2338
+ 25060 25061
+ 25062 51
* 117 2269
+ 25064 25056
* 117 8637
* 25066 491
+ 25065 25067
+ 25068 51
= 25069 1
* 1 11340
* 1 25071
* 5 2216
* 1 25073
* 5 12860
+ 25074 25075
+ 25074 25076
+ 25072 25077
+ 51 25078
+ 17 15527
* 25080 25080
* 117 25081
+ 25082 51
= 1 25083
= 25083 1
+ 25078 51
* 5 25066
* 5 25087
* 17 11174
* 5 25089
* 17 2216
+ 25090 25091
+ 25090 25092
+ 25088 25093
+ 25094 51
= 25095 1
+ 51 25077
+ 25072 25097
+ 25088 238
+ 25088 1
+ 51 25100
= 25099 25101
* 132 2653
* 17 25103
* 17 25104
+ 25105 8
+ 25105 1
+ 5 25107
= 25106 25108
all 25109
spec 34 25072 3301
spec 25110 51 25111
spec 25102 25077 25112
+ 25077 51
+ 25072 25114
+ 25093 51
+ 25088 25116
= 25117 25100
= 25116 1
+ 51 25076
+ 25074 25120
+ 25090 238
+ 25090 1
+ 51 25123
= 25122 25124
* 117 11244
* 17 25126
+ 25127 8
+ 25127 1
+ 5 25129
= 25128 25130
all 25131
spec 34 25074 3301
spec 25132 51 25133
spec 25125 25076 25134
+ 25076 51
+ 25074 25136
+ 25092 51
+ 25090 25138
= 25139 25123
= 25138 1
+ 51 25075
+ 25074 25142
spec 25125 25075 25134
+ 25075 51
+ 25074 25145
+ 25091 51
+ 25090 25147
= 25148 25123
+ 25091 1
+ 1 25091
= 25150 25151
spec 15 25075 3301
spec 25152 51 25153
refl 25146
law 25155
subst 25149 25145 25142 25154 25156
+ 25092 1
+ 25090 25150
= 25158 25159
+ 25127 5
+ 25161 1
= 25162 25128
all 25163
spec 23 25074 3301
spec 25164 25075 25165
spec 25160 51 25166
subst 25141 25146 25143 25157 25167
subst 25141 25143 25120 25144 25168
refl 25137
law 25170
subst 25140 25136 25120 25169 25171
+ 25093 1
+ 25090 25158
= 25173 25174
spec 25164 25076 25165
spec 25175 51 25176
subst 25119 25137 25121 25172 25177
subst 25119 25121 25097 25135 25178
refl 25115
law 25180
subst 25118 25114 25097 25179 25181
+ 25094 1
+ 25088 25173
= 25183 25184
+ 25105 5
+ 25186 1
= 25187 25106
all 25188
spec 23 25072 3301
spec 25189 25077 25190
spec 25185 51 25191
subst 25096 25115 25098 25182 25192
subst 25096 25098 25079 25113 25193
= 25083 2267
= 25082 1
* 1 10599
* 1 2342
+ 25198 491
+ 25198 25199
+ 25197 25200
* 17 25201
* 5 10851
* 5 2214
+ 25204 2269
+ 25204 25205
+ 25203 25206
* 117 25207
= 25208 1
* 17 25197
* 17 25200
+ 25210 25211
* 117 25203
* 117 25206
+ 25213 25214
= 25215 1
+ 25072 25211
+ 25088 25214
= 25218 25100
= 25214 1
* 17 25198
* 17 25199
+ 25221 25222
* 117 25204
* 117 25205
+ 25224 25225
= 25226 1
+ 25074 25222
+ 25090 25225
= 25229 25123
= 25225 1
+ 25221 2903
+ 25224 25064
= 25233 1
+ 25074 2903
+ 25090 25064
= 25236 25123
= 25064 1
* 5 69
* 17 500
= 25240 70
spec 15822 5 15823
refl 25239
law 25243
subst 25241 69 12860 25242 25244
* 12860 5
* 2216 1
* 17 391
= 25247 25248
spec 10149 17 10150
spec 25249 5 25250
* 69 5
* 500 17
= 25253 10210
refl 25252
law 25255
subst 25254 69 12860 25242 25256
= 1 25253
* 500 1
* 117 70
= 25259 25260
spec 10628 5 10629
spec 25261 5 25262
subst 25258 25252 2903 25263 25256
subst 25238 25252 25246 25257 25264
subst 25238 25246 25239 25251 25265
subst 25238 25239 25075 25245 25266
refl 25235
law 25268
subst 25237 2903 25075 25267 25269
+ 1 25064
= 25233 25271
= 25224 1
* 17 2342
* 1 25274
* 117 2214
* 5 25276
= 25277 59
= 25276 1
* 12860 117
spec 25249 117 25250
* 69 117
* 500 132
= 25283 10155
refl 25282
law 25285
subst 25284 69 12860 25242 25286
= 1 25283
spec 25261 117 25262
subst 25288 25282 25274 25289 25286
subst 25279 25282 25280 25287 25290
subst 25279 25280 25073 25281 25291
refl 25275
law 25293
subst 25278 25274 25073 25292 25294
* 10210 2342
* 2342 1
* 5 391
= 25297 25298
spec 85 17 11935
spec 25299 2342 25300
* 70 2342
* 153 2214
= 25303 10184
refl 25302
law 25305
subst 25304 70 10210 15824 25306
= 1 25303
spec 10628 1 10629
spec 10148 2342 25309
subst 25308 25302 25221 25310 25306
subst 25273 25302 25296 25307 25311
subst 25273 25296 25275 25301 25312
subst 25273 25275 25074 25295 25313
refl 25232
law 25315
subst 25272 25221 25074 25314 25316
subst 25234 25235 25076 25270 25317
+ 25204 1
* 117 25319
+ 25224 391
= 25320 25321
spec 11774 25198 11775
spec 25322 491 25323
subst 25231 25232 25076 25318 25324
refl 25228
law 25326
subst 25230 25222 25076 25325 25327
+ 1 25225
= 25226 25329
refl 25223
law 25331
subst 25330 25221 25074 25314 25332
subst 25227 25228 25077 25328 25333
spec 25322 25199 25323
subst 25220 25223 25077 25334 25335
refl 25217
law 25337
subst 25219 25211 25077 25336 25338
+ 1 25214
= 25215 25340
= 25213 1
* 17 10599
* 1 25343
* 117 10851
* 5 25345
= 25346 59
= 25345 1
* 10210 2335
spec 25299 2335 25300
* 70 2335
* 153 8637
* 1 8637
= 25352 25353
refl 25351
law 25355
subst 25354 70 10210 15824 25356
= 1 25352
spec 10148 2335 25309
subst 25358 25351 25343 25359 25356
subst 25348 25351 25349 25357 25360
subst 25348 25349 25071 25350 25361
refl 25344
law 25363
subst 25347 25343 25071 25362 25364
* 10210 10599
spec 25299 10599 25300
* 70 10599
* 153 10851
* 1 10851
= 25369 25370
refl 25368
law 25372
subst 25371 70 10210 15824 25373
= 1 25369
spec 10148 10599 25309
subst 25375 25368 25210 25376 25373
subst 25342 25368 25366 25374 25377
subst 25342 25366 25344 25367 25378
subst 25342 25344 25072 25365 25379
refl 25212
law 25381
subst 25341 25210 25072 25380 25382
subst 25216 25217 25078 25339 25383
+ 25203 1
* 117 25385
+ 25213 391
= 25386 25387
spec 11774 25197 11775
spec 25388 25200 25389
subst 25209 25212 25078 25384 25390
= 25082 391
= 25081 1
+ 1343 5
* 25394 25394
+ 15527 17
* 25396 25396
= 25397 1
+ 25197 25198
+ 25399 25199
+ 25203 25204
+ 25401 1
+ 25203 25319
= 25402 25403
+ 10994 5
+ 25405 1
+ 10994 8
= 25406 25407
all 25408
spec 23 25197 3301
spec 25409 25198 25410
spec 25404 25199 25411
* 1343 25394
* 5 25394
+ 25413 25414
* 15527 25396
* 17 25396
+ 25416 25417
= 25418 1
+ 25399 25414
+ 25401 25417
= 25421 25402
= 25417 1
* 5 1343
+ 25424 491
* 17 15527
+ 25426 2269
= 25427 12856
= 25426 1
* 64 117
spec 12863 117 12864
* 59 117
* 69 132
= 25433 10155
refl 25432
law 25435
subst 25434 59 64 12871 25436
= 1 25433
spec 84 117 12876
subst 25438 25432 25424 25439 25436
subst 25429 25432 25430 25437 25440
subst 25429 25430 25198 25431 25441
refl 25425
law 25443
subst 25428 25424 25198 25442 25444
+ 15527 1
* 17 25446
+ 25426 70
= 25447 25448
spec 12891 1343 12892
spec 25449 5 25450
subst 25423 25425 25199 25445 25451
refl 25420
law 25453
subst 25422 25414 25199 25452 25454
+ 1 25417
= 25418 25456
= 25416 1
* 1343 1343
* 1343 5
+ 25459 25460
* 15527 15527
* 15527 17
+ 25462 25463
= 25464 1
+ 25197 25460
+ 25203 25463
= 25467 25385
= 25463 1
* 1 153
* 5 151
= 25471 59
refl 25470
law 25473
subst 25472 153 2342 10159 25474
* 15527 1
* 5 2250
= 25476 25477
spec 85 117 11935
spec 25478 5 25479
subst 25469 25470 25198 25475 25480
refl 25466
law 25482
subst 25468 25460 25198 25481 25483
+ 1 25463
= 25464 25485
= 25462 1
* 117 1343
* 1 25488
* 132 15527
* 5 25490
= 25491 59
= 25490 1
* 1343 117
spec 25478 117 25479
* 391 117
* 2248 132
= 25497 10155
spec 10157 1 10158
refl 25496
law 25500
subst 25498 391 1343 25499 25501
= 1 25497
spec 10170 1 10171
spec 10627 117 25504
subst 25503 25496 25488 25505 25501
subst 25493 25496 25494 25502 25506
subst 25493 25494 10599 25495 25507
refl 25489
law 25509
subst 25492 25488 10599 25508 25510
spec 25478 1343 25479
subst 25487 25489 25197 25511 25512
refl 25461
law 25514
subst 25486 25459 25197 25513 25515
subst 25465 25466 25399 25484 25516
* 15527 25446
+ 25462 25476
= 25518 25519
* 10997 8
* 10997 5
* 10997 1
+ 25522 25523
= 25521 25524
all 25525
spec 74 1343 3301
spec 25526 1343 25527
spec 25520 5 25528
subst 25458 25461 25399 25517 25529
refl 25415
law 25531
subst 25457 25413 25399 25530 25532
subst 25419 25420 25400 25455 25533
* 25396 1
+ 25476 70
= 25535 25536
+ 10997 5
* 25538 1
+ 25523 59
= 25539 25540
all 25541
spec 80 1343 3301
spec 25542 5 25543
spec 25537 25394 25544
subst 25398 25415 25400 25534 25545
subst 25398 25400 25201 25412 25546
* 25394 2345
* 25396 25080
= 25549 25535
spec 7745 1343 12995
refl 25548
law 25552
subst 25550 2345 25394 25551 25553
* 1 25080
= 25081 25555
refl 2346
law 25557
subst 25556 2345 25394 25551 25558
subst 25393 25548 25395 25554 25559
subst 25393 25395 25201 25547 25560
refl 2347
law 25562
subst 25392 2346 25201 25561 25563
subst 25196 25202 25078 25391 25564
refl 2348
law 25566
subst 25195 2347 25078 25565 25567
subst 25085 25086 25079 25194 25568
subst 25084 2348 25079 25569 25567
= 25069 2267
= 25068 1
+ 25077 25072
+ 25093 25088
= 25574 1
+ 25072 25076
+ 25074 25576
+ 25090 25100
+ 25088 25123
= 25578 25579
spec 25132 25072 25133
spec 25580 25076 25581
+ 25076 25072
+ 25074 25583
+ 25092 25088
+ 25090 25585
= 25586 25123
= 25585 1
+ 25072 25075
+ 25074 25589
spec 25580 25075 25581
+ 25075 25072
+ 25074 25592
+ 25091 25088
+ 25090 25594
= 25595 25123
spec 25152 25072 25153
refl 25593
law 25598
subst 25596 25592 25589 25597 25599
spec 25160 25072 25166
subst 25588 25593 25590 25600 25601
subst 25588 25590 25576 25591 25602
refl 25584
law 25604
subst 25587 25583 25576 25603 25605
spec 25175 25072 25176
subst 25575 25584 25577 25606 25607
subst 25575 25577 25078 25582 25608
+ 25077 25061
+ 25093 25067
= 25611 25173
= 25067 1
* 2335 2338
* 17 25614
* 8637 491
* 117 25616
= 25617 391
= 25616 1
* 1 1343
* 117 25620
* 5 15527
* 132 25622
= 25623 1
* 391 1343
* 2248 15527
* 1 15527
= 25626 25627
refl 25625
law 25629
subst 25628 391 1343 25499 25630
= 1 25626
spec 10627 1343 25504
subst 25632 25625 25621 25633 25630
subst 25624 25625 25459 25631 25634
subst 25624 25459 25489 25512 25635
subst 25624 25489 25197 25511 25636
* 117 2357
* 132 8552
= 25639 2250
= 8552 1
* 1 391
* 5 2248
= 25643 59
refl 25642
law 25645
subst 25644 391 1343 25499 25646
* 1343 1
spec 25478 1 25479
* 391 1
* 2248 5
= 25651 64
refl 25650
law 25653
subst 25652 391 1343 25499 25654
= 1 25651
spec 10627 1 25504
subst 25656 25650 2357 25657 25654
subst 25641 25650 25648 25655 25658
subst 25641 25648 25642 25649 25659
subst 25641 25642 25620 25647 25660
refl 25638
law 25662
subst 25640 2357 25620 25661 25663
spec 10226 2338 10227
subst 25619 25638 25621 25664 25665
subst 25619 25621 25197 25637 25666
refl 25615
law 25668
subst 25618 25614 25197 25667 25669
* 25066 1
* 117 10224
= 25671 25672
spec 10628 2335 10629
spec 25673 2338 25674
subst 25613 25615 25210 25670 25675
subst 25613 25210 25072 25380 25676
refl 25610
law 25678
subst 25612 25061 25072 25677 25679
+ 1 25067
= 25068 25681
= 25065 1
+ 25074 25074
+ 25075 25684
+ 25090 25090
+ 25091 25686
= 25687 1
+ 25075 25074
+ 25074 25689
+ 25091 25090
+ 25090 25691
= 25692 25123
spec 25152 25074 25153
refl 25690
law 25695
subst 25693 25689 25076 25694 25696
+ 25091 25123
= 25698 25159
* 117 11174
+ 25700 8
+ 25700 1
+ 5 25702
= 25701 25703
all 25704
spec 34 25075 3301
spec 25705 25074 25706
spec 25699 25074 25707
subst 25688 25690 25077 25697 25708
+ 25075 25050
+ 25091 25056
= 25711 25150
= 25056 1
* 11684 25074
* 11684 25090
= 25715 1
* 51 25074
+ 25717 25717
* 51 25090
+ 25719 25719
= 25720 1
+ 25074 25717
+ 25090 25719
= 25723 25123
spec 56 25074 3301
refl 25722
law 25726
subst 25724 25717 25074 25725 25727
+ 1 25719
= 25720 25729
refl 25718
law 25731
subst 25730 25717 25074 25725 25732
subst 25721 25722 25684 25728 25733
spec 11707 25074 11708
subst 25716 25718 25684 25734 25735
* 11684 25049
* 11684 25055
= 25738 11705
= 25055 1
* 25073 1
* 25089 5
= 25742 1
* 1 2216
* 5 25744
* 5 11174
* 17 25746
= 25747 1
* 64 2216
spec 12863 2216 12864
* 59 2216
* 69 11174
* 1 11174
= 25752 25753
refl 25751
law 25755
subst 25754 59 64 12871 25756
= 1 25752
spec 84 2216 12876
subst 25758 25751 25745 25759 25756
subst 25748 25751 25749 25757 25760
subst 25748 25749 25074 25750 25761
* 5 25247
* 11174 5
* 17 25764
= 25765 70
= 25764 1
* 17 1343
* 117 15527
= 25769 1
* 10210 117
spec 25299 117 25300
* 70 117
* 153 132
= 25774 10155
refl 25773
law 25776
subst 25775 70 10210 15824 25777
= 1 25774
spec 10148 117 25309
subst 25779 25773 25768 25780 25777
subst 25770 25773 25771 25778 25781
subst 25770 25771 25744 25772 25782
* 117 2248
= 25784 391
refl 25248
law 25786
subst 25785 391 1343 25499 25787
spec 11353 1 11354
subst 25767 25248 25768 25788 25789
subst 25767 25768 25744 25783 25790
refl 25763
law 25792
subst 25766 25247 25744 25791 25793
* 25089 1
* 17 11351
= 25795 25796
spec 10149 2216 10150
spec 25797 1 25798
subst 25743 25763 25745 25794 25799
subst 25743 25745 25074 25762 25800
= 25055 64
= 25054 1
* 2216 5
* 11174 17
= 25805 1
* 17 153
* 117 151
= 25808 391
refl 25807
law 25810
subst 25809 153 2342 10159 25811
spec 11353 5 11354
subst 25806 25807 25274 25812 25813
subst 25806 25274 25073 25292 25814
= 25054 10210
refl 25048
law 25817
subst 25816 500 2216 11359 25818
subst 25803 25804 25073 25815 25819
refl 25049
law 25821
subst 25802 25048 25073 25820 25822
subst 25740 25741 25074 25801 25823
refl 25737
law 25825
subst 25739 25049 25074 25824 25826
* 1 25055
= 25056 25828
refl 25050
law 25830
subst 25829 221 11684 11727 25831
subst 25713 25737 25714 25827 25832
subst 25713 25714 25684 25736 25833
refl 25710
law 25835
subst 25712 25050 25684 25834 25836
+ 1 25056
= 25065 25838
refl 25060
law 25840
subst 25839 2903 25075 25267 25841
subst 25683 25710 25685 25837 25842
subst 25683 25685 25077 25709 25843
refl 25062
law 25845
subst 25682 25060 25077 25844 25846
subst 25572 25610 25573 25680 25847
subst 25572 25573 25078 25609 25848
refl 25063
law 25850
subst 25571 25062 25078 25849 25851
subst 25070 25086 25079 25194 25852
subst 25070 25079 2348 25570 25853
+ 13366 25056
+ 25855 10117
* 391 491
+ 25065 25857
+ 25858 51
= 25856 25859
= 1 8637
refl 2335
law 25862
subst 25861 2335 2336 3301 25863
* 2420 1
+ 25865 25056
+ 25866 10117
+ 391 25056
* 117 2420
* 25869 491
+ 25868 25870
+ 25871 51
= 25867 25872
= 1 2269
refl 491
law 25875
subst 25874 491 2340 3301 25876
+ 10460 25056
+ 25878 10117
= 25879 1
* 1 10210
* 1 13366
+ 25074 17
+ 25074 25883
+ 25882 25884
+ 25882 25885
+ 25881 25886
+ 51 25887
* 17 2340
+ 25889 25050
* 17 2336
* 25891 2338
+ 25890 25892
+ 25893 51
* 117 2571
+ 25895 25056
+ 25896 25870
+ 25897 51
= 1 25898
= 25898 1
+ 25887 51
+ 25090 117
+ 25090 25902
+ 10128 25903
+ 10128 25904
+ 10131 25905
+ 25906 51
= 25907 1
+ 51 25886
+ 25881 25909
+ 10131 238
+ 10131 1
+ 51 25912
= 25911 25913
+ 10133 8
+ 5 10320
= 25915 25916
all 25917
spec 34 25881 3301
spec 25918 51 25919
spec 25914 25886 25920
+ 25886 51
+ 25881 25922
+ 25905 51
+ 10131 25924
= 25925 25912
= 25924 1
+ 51 25885
+ 25882 25928
+ 10128 238
+ 10128 1
+ 51 25931
= 25930 25932
+ 10312 8
+ 5 10338
= 25934 25935
all 25936
spec 34 25882 3301
spec 25937 51 25938
spec 25933 25885 25939
+ 25885 51
+ 25882 25941
+ 25904 51
+ 10128 25943
= 25944 25931
= 25943 1
+ 51 25884
+ 25882 25947
spec 25933 25884 25939
+ 25884 51
+ 25882 25950
+ 25903 51
+ 10128 25952
= 25953 25931
= 25952 1
+ 51 25883
+ 25074 25956
spec 25125 25883 25134
+ 25883 51
+ 25074 25959
+ 25902 51
+ 25090 25961
= 25962 25123
= 25961 1
+ 25074 11197
spec 25125 17 25134
+ 25074 2336
+ 25090 2420
= 25968 25123
refl 25967
law 25970
subst 25969 2336 11197 11219 25971
+ 25902 1
+ 25090 118
= 25973 25974
spec 25164 17 25165
spec 25975 51 25976
subst 25964 25967 25965 25972 25977
subst 25964 25965 25956 25966 25978
refl 25960
law 25980
subst 25963 25959 25956 25979 25981
+ 25903 1
+ 25090 25973
= 25983 25984
spec 25164 25883 25165
spec 25985 51 25986
subst 25955 25960 25957 25982 25987
subst 25955 25957 25947 25958 25988
refl 25951
law 25990
subst 25954 25950 25947 25989 25991
+ 25904 1
+ 10128 25983
= 25993 25994
+ 10312 5
+ 25996 1
= 25997 25934
all 25998
spec 23 25882 3301
spec 25999 25884 26000
spec 25995 51 26001
subst 25946 25951 25948 25992 26002
subst 25946 25948 25928 25949 26003
refl 25942
law 26005
subst 25945 25941 25928 26004 26006
+ 25905 1
+ 10128 25993
= 26008 26009
spec 25999 25885 26000
spec 26010 51 26011
subst 25927 25942 25929 26007 26012
subst 25927 25929 25909 25940 26013
refl 25923
law 26015
subst 25926 25922 25909 26014 26016
+ 25906 1
+ 10131 26008
= 26018 26019
+ 10133 5
+ 26021 1
= 26022 25915
all 26023
spec 23 25881 3301
spec 26024 25886 26025
spec 26020 51 26026
subst 25908 25923 25910 26017 26027
subst 25908 25910 25888 25921 26028
= 25898 2267
= 25897 1
+ 25881 25882
+ 25885 26032
+ 25904 10308
= 26034 1
+ 25881 25885
+ 25882 26036
+ 10128 25912
+ 10131 25931
= 26038 26039
spec 25937 25881 25938
spec 26040 25885 26041
+ 25884 26032
+ 25882 26043
+ 25903 10308
+ 10128 26045
= 26046 25931
= 26045 1
+ 25882 25883
+ 25881 26049
+ 25074 26050
+ 10128 25902
+ 10131 26052
+ 25090 26053
= 26054 1
+ 25074 26049
+ 25881 26056
+ 25090 26052
+ 10131 26058
= 26059 25912
+ 25090 25931
+ 10128 25123
= 26061 26062
spec 25132 25882 25133
spec 26063 25883 26064
refl 26057
law 26066
subst 26060 26056 25885 26065 26067
+ 25090 25912
+ 10131 25123
= 26069 26070
spec 25132 25881 25133
spec 26071 26049 26072
subst 26055 26057 26036 26068 26073
+ 25883 26032
+ 25074 26075
+ 25902 10308
+ 25090 26077
= 26078 25123
= 26077 1
+ 25882 17
+ 25881 26081
+ 25074 26082
+ 25090 10304
= 26084 1
+ 25074 26081
+ 25881 26086
+ 25090 10303
+ 10131 26088
= 26089 25912
spec 26063 17 26064
refl 26087
law 26092
subst 26090 26086 26049 26091 26093
spec 26071 26081 26072
subst 26085 26087 26050 26094 26095
+ 17 26032
+ 25074 26097
+ 117 10308
+ 25090 26099
= 26100 25123
= 26099 1
+ 17 25882
+ 25881 26103
+ 10131 10491
= 26105 25912
spec 7748 25882 7749
refl 26104
law 26108
subst 26106 26103 26081 26107 26109
+ 117 25912
+ 10131 118
= 26111 26112
spec 8382 25881 8383
spec 26113 25882 26114
subst 26102 26104 26082 26110 26115
refl 26098
law 26117
subst 26101 26097 26082 26116 26118
spec 25975 26032 25976
subst 26080 26098 26083 26119 26120
subst 26080 26083 26050 26096 26121
refl 26076
law 26123
subst 26079 26075 26050 26122 26124
spec 25985 26032 25986
subst 26048 26076 26051 26125 26126
subst 26048 26051 26036 26074 26127
refl 26044
law 26129
subst 26047 26043 26036 26128 26130
spec 25995 26032 26001
subst 26035 26044 26037 26131 26132
subst 26035 26037 25887 26042 26133
+ 25885 25892
+ 25904 25870
= 26136 25993
= 25870 1
* 11602 2338
* 11609 491
= 26140 1
+ 2339 25052
+ 2570 10117
= 26143 1
+ 25881 25052
+ 10131 10117
= 26146 25912
= 10117 1
* 17 25881
= 10132 1
* 17 10210
* 1 26151
= 10137 59
= 10136 1
* 10210 17
spec 25299 17 25300
* 70 17
= 10153 1343
refl 26157
law 26159
subst 26158 70 10210 15824 26160
= 1 10153
spec 10148 17 25309
subst 26162 26157 26151 26163 26160
subst 26154 26157 26155 26161 26164
subst 26154 26155 13366 26156 26165
refl 26152
law 26167
subst 26153 26151 13366 26166 26168
* 10210 10210
spec 25299 10210 25300
* 70 10210
= 10182 25198
refl 26172
law 26174
subst 26173 70 10210 15824 26175
= 1 10182
spec 10148 10210 25309
subst 26177 26172 26149 26178 26175
subst 26150 26172 26170 26176 26179
subst 26150 26170 26152 26171 26180
subst 26150 26152 25882 26169 26181
* 17 2339
= 10195 391
= 2570 1
* 1 70
= 10200 59
refl 26186
law 26188
subst 26187 70 10210 15824 26189
* 10210 1
spec 25299 1 25300
* 70 1
= 10208 64
refl 26193
law 26195
subst 26194 70 10210 15824 26196
= 1 10208
spec 10148 1 25309
subst 26198 26193 2339 26199 26196
subst 26185 26193 26191 26197 26200
subst 26185 26191 26186 26192 26201
subst 26185 26186 25881 26190 26202
refl 26183
law 26204
subst 26184 2339 25881 26203 26205
spec 11382 2338 11383
subst 26148 26183 26149 26206 26207
subst 26148 26149 25882 26182 26208
refl 26145
law 26210
subst 26147 25052 25882 26209 26211
+ 1 10117
= 26143 26213
refl 26142
law 26215
subst 26214 2339 25881 26203 26216
subst 26144 26145 26032 26212 26217
* 11609 1
+ 391 11380
= 26219 26220
spec 16007 2269 16008
spec 26221 2338 26222
subst 26141 26142 26032 26218 26223
= 25870 13603
= 25869 1
= 25869 391
refl 25891
law 26228
subst 26227 2336 11197 11219 26229
subst 26226 11750 11602 11778 26230
refl 25892
law 26232
subst 26225 25891 11602 26231 26233
subst 26138 26139 26032 26224 26234
refl 26135
law 26236
subst 26137 25892 26032 26235 26237
+ 1 25870
= 25897 26239
= 25896 1
+ 26081 25684
+ 10303 25686
= 26243 1
+ 17 25684
+ 25882 26245
+ 117 25686
+ 10128 26247
= 26248 25931
= 26247 1
+ 17 25074
+ 25074 26251
+ 117 25090
+ 25090 26253
= 26254 25123
spec 7748 25074 7749
refl 26252
law 26257
subst 26255 26251 25883 26256 26258
+ 117 25123
= 26260 25974
spec 8382 25074 8383
spec 26261 25074 26262
subst 26250 26252 25884 26259 26263
refl 26246
law 26265
subst 26249 26245 25884 26264 26266
+ 10303 1
+ 10128 118
= 26268 26269
spec 25999 17 26000
spec 26270 25684 26271
subst 26244 26246 25885 26267 26272
+ 26081 25050
+ 10303 25056
= 26275 26268
refl 26274
law 26277
subst 26276 25050 25684 25834 26278
= 25896 25838
= 25895 1
+ 51 25881
* 17 26282
= 10481 1
+ 11760 26149
= 10494 1
+ 17 26149
= 10498 118
refl 26287
law 26289
subst 26288 26149 25882 26182 26290
+ 1 10132
= 10494 26292
refl 26285
law 26294
subst 26293 11760 17 11764 26295
subst 26286 26287 26103 26291 26296
spec 11770 25881 11776
subst 26284 26285 26103 26297 26298
subst 26284 26103 26081 26107 26299
= 25895 391
= 2571 1
+ 25881 51
+ 1 10131
= 25912 26304
spec 15 25881 3301
spec 26305 51 26306
= 2571 2267
refl 2340
law 26309
subst 26308 2339 25881 26203 26310
subst 26302 26303 26282 26307 26311
refl 25889
law 26313
subst 26301 2340 26282 26312 26314
subst 26281 26283 26081 26300 26315
refl 25890
law 26317
subst 26280 25889 26081 26316 26318
subst 26241 26274 26242 26279 26319
subst 26241 26242 25885 26273 26320
refl 25893
law 26322
subst 26240 25890 25885 26321 26323
subst 26031 26135 26033 26238 26324
subst 26031 26033 25887 26134 26325
refl 25894
law 26327
subst 26030 25893 25887 26326 26328
subst 25900 25901 25888 26029 26329
subst 25899 25894 25888 26330 26328
+ 51 26036
+ 26332 25882
+ 10131 25904
+ 51 26334
+ 26335 10128
= 26336 1
+ 26036 25882
+ 51 26338
+ 26334 10128
+ 51 26340
= 26341 238
= 26340 1
+ 25885 25882
+ 25881 26344
+ 25904 10128
+ 10131 26346
= 26347 25912
= 26346 1
+ 25884 25882
+ 25882 26350
+ 25903 10128
+ 10128 26352
= 26353 25931
= 26352 1
+ 25883 25882
+ 25074 26356
+ 25902 10128
+ 25090 26358
= 26359 25123
= 26358 1
+ 25074 26103
+ 25090 10491
= 26363 25123
refl 26362
law 26365
subst 26364 26103 26081 26107 26366
spec 25975 25882 25976
subst 26361 26362 26086 26367 26368
subst 26361 26086 26049 26091 26369
refl 26357
law 26371
subst 26360 26356 26049 26370 26372
spec 25985 25882 25986
subst 26355 26357 26056 26373 26374
subst 26355 26056 25885 26065 26375
refl 26351
law 26377
subst 26354 26350 25885 26376 26378
spec 25995 25882 26001
subst 26349 26351 25886 26379 26380
refl 26345
law 26382
subst 26348 26344 25886 26381 26383
+ 26334 1
+ 10131 25993
= 26385 26386
spec 26024 25885 26025
spec 26387 25882 26388
subst 26343 26345 25887 26384 26389
refl 26339
law 26391
subst 26342 26338 25887 26390 26392
+ 26335 1
+ 51 26385
= 26394 26395
spec 10476 26036 10477
spec 26396 25882 26397
subst 26337 26339 25888 26393 26398
+ 26332 25052
+ 26335 10117
= 26401 26394
refl 26400
law 26403
subst 26402 25052 25882 26209 26404
= 25879 26213
* 2336 2340
+ 26407 25050
= 25878 1
+ 51 26082
+ 26410 25684
+ 10305 25686
= 26412 1
+ 26082 25684
+ 51 26414
+ 10304 25686
+ 51 26416
= 26417 238
= 26416 1
+ 25881 26242
+ 10131 26243
= 26421 25912
refl 26420
law 26423
subst 26422 26242 25885 26273 26424
+ 10304 1
+ 10131 26268
= 26426 26427
spec 26024 26081 26025
spec 26428 25684 26429
subst 26419 26420 26036 26425 26430
refl 26415
law 26432
subst 26418 26414 26036 26431 26433
+ 10305 1
+ 51 26426
= 26435 26436
spec 10476 26082 10477
spec 26437 25684 26438
subst 26413 26415 26332 26434 26439
+ 26410 25050
+ 10305 25056
= 26442 26435
refl 26441
law 26444
subst 26443 25050 25684 25834 26445
= 25878 25838
= 10460 1
* 11197 26282
= 10465 1
+ 26282 26081
+ 10464 1
= 26452 25913
spec 10476 25881 10477
spec 26453 26081 26454
* 51 26282
+ 26456 26283
= 10482 1
+ 26282 26283
= 10487 26452
refl 26459
law 26461
subst 26460 26283 26081 26300 26462
+ 1 10481
= 10482 26464
= 10480 1
* 51 25881
+ 9820 26467
= 10530 1
+ 51 26467
= 10534 238
spec 56 25881 3301
refl 26470
law 26473
subst 26471 26467 25881 26472 26474
+ 1 10529
= 10530 26476
refl 26468
law 26478
subst 26477 9820 51 9837 26479
subst 26469 26470 26282 26475 26480
spec 10549 25881 10555
subst 26466 26468 26282 26481 26482
refl 26457
law 26484
subst 26465 26456 26282 26483 26485
subst 26458 26459 26451 26463 26486
spec 11213 26282 11214
subst 26450 26457 26451 26487 26488
subst 26450 26451 26410 26455 26489
* 11197 2340
= 10574 11211
refl 26491
law 26493
subst 26492 2340 26282 26312 26494
* 1 2571
= 10460 26496
refl 26407
law 26498
subst 26497 2336 11197 11219 26499
subst 26448 26491 26449 26495 26500
subst 26448 26449 26410 26490 26501
refl 26408
law 26503
subst 26447 26407 26410 26502 26504
subst 26409 26441 26411 26446 26505
subst 26409 26411 26332 26440 26506
+ 26408 25052
refl 26508
law 26509
subst 26406 26408 26332 26507 26510
subst 25880 26400 26333 26405 26511
subst 25880 26333 25888 26399 26512
subst 25880 25888 25894 26331 26513
subst 25873 2340 491 25877 26514
subst 25860 2336 2335 25864 26515
subst 25059 25063 2348 25854 26516
+ 25074 10128
+ 25074 26518
+ 25882 26519
= 1 25058
+ 26519 25882
+ 25090 10312
+ 25090 26523
+ 26524 10128
= 26525 1
+ 25882 26518
+ 25074 26527
spec 26063 26518 26064
+ 26518 25882
+ 25074 26530
+ 26523 10128
+ 25090 26532
= 26533 25123
= 26532 1
+ 25882 10128
+ 25074 26536
spec 26063 10128 26064
+ 10128 25882
+ 25074 26539
+ 10312 10128
+ 25090 26541
= 26542 25123
spec 10378 25882 10379
refl 26540
law 26545
subst 26543 26539 26536 26544 26546
+ 26523 1
+ 25090 10338
= 26548 26549
spec 25164 10128 25165
spec 26550 25882 26551
subst 26535 26540 26537 26547 26552
subst 26535 26537 26527 26538 26553
refl 26531
law 26555
subst 26534 26530 26527 26554 26556
+ 26524 1
+ 25090 26548
= 26558 26559
spec 25164 26518 25165
spec 26560 25882 26561
subst 26526 26531 26528 26557 26562
subst 26526 26528 26520 26529 26563
+ 26519 25052
+ 26524 10117
= 26566 26558
refl 26565
law 26568
subst 26567 25052 25882 26209 26569
= 25058 26213
= 25057 1
+ 10128 25684
+ 10312 25686
= 26574 1
+ 10128 25074
+ 25074 26576
+ 10312 25090
+ 25090 26578
= 26579 25123
spec 10378 25074 10379
refl 26577
law 26582
subst 26580 26576 26518 26581 26583
+ 10312 25123
= 26585 26549
spec 10347 25074 10348
spec 26586 25074 26587
subst 26575 26577 26519 26584 26588
+ 10128 25050
+ 10312 25056
= 26591 10338
refl 26590
law 26593
subst 26592 25050 25684 25834 26594
= 25057 25838
refl 25051
law 26597
subst 26596 10117 10128 10230 26598
subst 26572 26590 26573 26595 26599
subst 26572 26573 26519 26589 26600
refl 25053
law 26602
subst 26571 25051 26519 26601 26603
subst 25059 26565 26522 26570 26604
subst 25059 26522 26520 26564 26605
subst 26521 25053 26520 26606 26603
+ 10210 2342
* 26608 26608
+ 2342 2214
* 26610 26610
= 26611 1
+ 25882 25074
+ 26613 26518
+ 10128 25090
+ 26615 1
= 26616 26062
spec 25999 25074 26000
spec 26617 26518 26618
* 10210 26608
* 2342 26608
+ 26620 26621
* 2342 26610
* 2214 26610
+ 26623 26624
= 26625 1
+ 26613 26621
+ 26615 26624
= 26628 26616
= 26624 1
* 2342 10210
+ 26631 10180
* 2214 2342
+ 26633 10234
= 26634 1
+ 25074 10180
+ 25090 10234
= 26637 25123
refl 26636
law 26639
subst 26638 10180 10128 10236 26640
+ 1 10234
= 26634 26642
= 26633 1
* 117 10210
* 5 26645
* 132 2342
* 17 26647
= 26648 70
= 26647 1
* 1 500
* 5 2246
= 26652 59
refl 26651
law 26654
subst 26653 500 2216 11359 26655
* 1343 17
spec 25478 17 25479
* 391 17
* 2248 117
= 26660 1343
refl 26659
law 26662
subst 26661 391 1343 25499 26663
= 1 26660
spec 10627 17 25504
subst 26665 26659 26645 26666 26663
subst 26650 26659 26657 26664 26667
subst 26650 26657 26651 26658 26668
subst 26650 26651 25744 26656 26669
refl 26646
law 26671
subst 26649 26645 25744 26670 26672
spec 10145 10210 10151
subst 26644 26646 25745 26673 26674
subst 26644 25745 25074 25762 26675
refl 26632
law 26677
subst 26643 26631 25074 26676 26678
subst 26635 26636 26518 26641 26679
* 2214 15552
+ 26633 10143
= 26681 26682
* 1174 8
* 1174 5
+ 26685 10622
= 26684 26686
all 26687
spec 74 2342 3301
spec 26688 10210 26689
spec 26683 2342 26690
subst 26630 26632 26518 26680 26691
refl 26627
law 26693
subst 26629 26621 26518 26692 26694
+ 1 26624
= 26625 26696
= 26623 1
+ 26170 25296
* 2342 2214
+ 10180 26700
= 26701 1
+ 25882 25296
+ 10128 26700
= 26704 25931
= 26700 1
subst 26706 25275 25074 25295 25301
refl 26703
law 26708
subst 26705 25296 25074 26707 26709
+ 1 26700
= 26701 26711
= 10180 1
subst 26713 26152 25882 26169 26171
refl 26699
law 26715
subst 26712 26170 25882 26714 26716
subst 26702 26703 26613 26710 26717
* 2342 15552
+ 10180 25297
= 26719 26720
* 2214 8
* 2214 5
+ 26723 10143
= 26722 26724
all 26725
spec 74 10210 3301
spec 26726 10210 26727
spec 26721 2342 26728
subst 26698 26699 26613 26718 26729
refl 26622
law 26731
subst 26697 26620 26613 26730 26732
subst 26626 26627 26614 26695 26733
* 26610 1
+ 25297 10143
= 26735 26736
* 15652 1
+ 10143 59
= 26738 26739
all 26740
spec 80 10210 3301
spec 26741 2342 26742
spec 26737 26608 26743
subst 26612 26622 26614 26734 26744
subst 26612 26614 26520 26619 26745
* 26608 2343
* 26610 25045
= 26748 26735
= 25045 1
+ 2342 10210
+ 1 2214
= 15556 26752
spec 15 2342 3301
spec 26753 10210 26754
= 25045 15556
refl 2343
law 26757
subst 26756 70 10210 15824 26758
subst 26750 26751 26608 26755 26759
refl 26747
law 26761
subst 26749 2343 26608 26760 26762
* 1 25045
= 25046 26764
refl 2344
law 26766
subst 26765 2343 26608 26760 26767
subst 25047 26747 26609 26763 26768
subst 25047 26609 26520 26746 26769
subst 25047 26520 25053 26607 26770
subst 25047 25053 2348 26517 26771
intro 26772
intro 26773
gen 26774
gen 26775
gen 26776
gen 26777
mp 2355 25044 26778
intro 26779
* 5 0
+ 5 26781
+ 0 59
= 26782 26783
imp 26784 89
all 26785
imp 26786 89
spec 2331 0 3301
+ 1 16674
+ 0 52
= 26789 26790
spec 26785 51 3301
= 26782 1
+ 0 23171
= 1 26794
= 26794 1
spec 3 1 3301
= 26794 2
refl 26790
law 26799
subst 26798 52 1 23210 26800
subst 26796 2 1 26797 26801
subst 26795 26790 1 26802 26800
+ 1 0
add0 1
law 26805
= 26782 8
mul0 1
law 26808
refl 26789
law 26810
subst 26807 16674 0 26809 26811
subst 26793 26804 1 26806 26812
subst 26793 1 26790 26803 26813
mp 26791 26792 26814
intro 26815
mp 26787 26788 26816
intro 26817
gen 26818
mp 2334 26780 26819
intro 26820
imp 1000 1884
all 26822
all 26823
all 26824
imp 26825 1695
imp 26826 89
imp 26827 89
imp 253 26828
imp 26829 89
imp 26830 89
imp 237 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
+ 707 1819
= 2304 26846
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 2303 26854
imp 26855 89
imp 26845 26856
all 26857
all 26858
imp 2318 26859
all 26860
imp 9712 1639
imp 26862 89
imp 26863 89
imp 253 26864
imp 26865 89
imp 26866 89
imp 237 26867
imp 26868 89
imp 26869 89
all 26870
imp 26871 89
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
all 26879
imp 26880 89
+ 51 2250
= 2980 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
all 26887
imp 26888 89
imp 8121 89
imp 26889 26890
imp 26891 89
imp 26881 26892
all 26893
all 26894
ind 2318
imp 9765 24482
imp 26897 89
imp 26898 89
imp 253 26899
imp 26900 89
imp 26901 89
imp 237 26902
imp 26903 89
imp 26904 89
all 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
all 26911
imp 26912 89
imp 26913 89
all 26914
imp 26915 89
imp 26916 24504
imp 16472 1639
imp 26918 89
imp 26919 89
imp 253 26920
imp 26921 89
imp 26922 89
imp 237 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
all 26935
imp 26936 89
imp 26937 1662
all 26938
+ 3102 1571
s 26940
+ 26941 1
= 26942 302
imp 26943 89
all 26944
imp 26945 89
+ 307 26940
= 267 26947
imp 26948 89
all 26949
imp 26950 89
imp 26951 89
imp 26946 26952
imp 26953 89
imp 26954 3135
imp 26955 89
imp 292 26956
imp 276 26957
imp 259 26958
all 26959
all 26960
all 26961
imp 26962 1639
imp 26963 89
imp 26964 89
imp 253 26965
imp 26966 89
imp 26967 89
imp 237 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
imp 26982 1662
all 26983
all 26984
spec 1666 132 3301
spec 26985 117 26986
spec 26939 5 26987
spec 26917 1 26988
mp 26881 26989 3301
mp 1661 26990 24561
intro 26991
dne 26992
= 2304 2101
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
spec 2130 17 3301
spec 27000 5 27001
subst 2115 5 51 26993 27002
mp 26889 3301 27003
mp 1661 26990 24569
intro 27005
dne 27006
spec 27000 1 27001
subst 2108 1 0 27007 27008
mp 8121 27004 27009
intro 27010
intro 27011
gen 27012
gen 27013
mp 26895 26896 27014
imp 1719 3139
all 27016
all 27017
all 27018
imp 27019 1798
imp 27020 89
imp 27021 89
imp 253 27022
imp 27023 89
imp 27024 89
imp 237 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
imp 27036 89
all 27037
imp 27038 89
= 117 8652
imp 27040 24650
imp 27041 89
imp 27042 89
imp 27039 27043
imp 27044 89
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
all 27049
imp 16297 24603
imp 27051 89
imp 27052 89
imp 253 27053
imp 27054 89
imp 27055 89
imp 237 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
all 27065
imp 27066 89
imp 27067 89
all 27068
imp 27069 89
imp 16851 24728
imp 27071 89
imp 27072 89
imp 16850 27073
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
all 27079
imp 27080 89
imp 27070 27081
imp 16871 24681
imp 27083 89
imp 27084 89
imp 253 27085
imp 27086 89
imp 27087 89
imp 237 27088
imp 27089 89
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
all 27094
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
imp 16974 24793
imp 27103 89
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
imp 27102 27110
all 27111
imp 1000 2717
all 27113
all 27114
all 27115
imp 27116 1695
imp 27117 89
imp 27118 89
imp 253 27119
imp 27120 89
imp 27121 89
imp 237 27122
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
imp 1719 4183
all 27137
all 27138
all 27139
imp 27140 1798
imp 27141 89
imp 27142 89
imp 253 27143
imp 27144 89
imp 27145 89
imp 237 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
all 27155
imp 27156 89
imp 27157 89
all 27158
imp 27159 89
imp 27160 17111
imp 27161 89
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
all 27166
imp 27167 89
imp 27136 27168
all 27169
all 27170
+ 8940 897
s 27172
+ 27173 1
= 27174 302
imp 27175 89
all 27176
imp 27177 89
+ 307 27172
= 267 27179
imp 27180 89
all 27181
imp 27182 89
imp 27183 89
imp 27178 27184
imp 27185 89
imp 27186 8971
imp 27187 89
imp 292 27188
imp 276 27189
imp 1000 27190
all 27191
all 27192
all 27193
imp 27194 1695
imp 27195 89
imp 27196 89
imp 253 27197
imp 27198 89
imp 27199 89
imp 237 27200
imp 27201 89
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
all 27212
imp 27213 89
+ 4254 1723
s 27215
+ 27216 1
= 27217 302
imp 27218 89
all 27219
imp 27220 89
+ 307 27215
= 267 27222
imp 27223 89
all 27224
imp 27225 89
imp 27226 89
imp 27221 27227
imp 27228 89
imp 27229 4285
imp 27230 89
imp 292 27231
imp 276 27232
imp 1719 27233
all 27234
all 27235
all 27236
imp 27237 1798
imp 27238 89
imp 27239 89
imp 253 27240
imp 27241 89
imp 27242 89
imp 237 27243
imp 27244 89
imp 27245 89
all 27246
imp 27247 89
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
imp 27254 89
all 27255
imp 27256 89
+ 1587 1819
= 117 27258
imp 27259 17171
imp 27260 89
imp 27261 89
imp 27257 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 27214 27270
all 27271
all 27272
all 27273
spec 1841 283 3301
spec 27274 132 27275
spec 27171 17 27276
spec 27112 5 27277
spec 27082 1 27278
mp 26845 27279 3301
+ 51 2165
= 8168 27281
imp 27282 89
all 27283
imp 27284 89
imp 27285 89
all 27286
imp 27287 89
+ 709 2165
= 2174 27289
imp 27290 89
all 27291
imp 27292 89
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
imp 27288 27297
imp 27298 89
+ 51 3203
= 3200 27300
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
+ 938 3203
= 8187 27308
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
imp 27307 27316
imp 27317 89
+ 17 12460
= 21921 27319
imp 27320 89
all 27321
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
+ 9820 48
* 0 5
+ 9820 27328
= 27329 1
+ 51 48
+ 51 27328
= 27332 238
spec 49 1 3301
refl 27331
law 27335
subst 27333 48 0 27334 27336
+ 1 27328
= 27329 27338
refl 27327
law 27340
subst 27339 9820 51 9837 27341
subst 27330 27331 11714 27337 27342
subst 27330 11714 51 11718 27343
+ 17 296
* 0 117
+ 9820 27346
+ 27347 12460
= 27345 27348
imp 27349 89
all 27350
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
subst 24919 117 8652 3301 24921
+ 4407 3199
* 0 17
+ 27358 3203
= 27357 27359
imp 27360 89
all 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
+ 18222 3199
+ 9820 3203
= 27367 27368
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
all 27373
imp 27374 89
+ 18838 296
+ 9820 12460
= 27376 27377
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
+ 17539 296
= 27385 27319
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
all 27390
imp 27391 89
+ 18838 17539
+ 27393 296
+ 9820 17
+ 27395 12460
= 27394 27396
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 27392 27403
imp 27384 27404
* 283 896
+ 27406 15731
+ 9820 17102
= 27407 27408
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
all 27413
imp 27414 89
+ 117 15731
= 27416 21844
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
+ 27406 117
+ 27424 15731
+ 27395 17102
= 27425 27426
imp 27427 89
all 27428
imp 27429 89
imp 27430 89
all 27431
imp 27432 89
imp 27423 27433
imp 27415 27434
all 27435
* 260 894
+ 27437 1571
+ 132 3844
= 27438 27439
imp 27440 89
all 27441
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
+ 27437 117
+ 27447 1571
+ 138 3844
= 27448 27449
imp 27450 89
all 27451
imp 27452 89
imp 27453 89
all 27454
imp 27455 89
imp 21878 27456
imp 27446 27457
all 27458
all 27459
+ 283 897
= 27461 22077
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
+ 2183 897
+ 138 3854
= 27469 27470
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
all 27475
imp 27476 89
imp 21905 27477
imp 27468 27478
all 27479
all 27480
all 27481
spec 2198 283 3301
spec 27482 1136 27483
spec 27460 9820 27484
spec 27436 2165 27485
spec 27405 48 27486
+ 293 3199
= 27488 27300
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
all 27493
imp 27494 89
= 8024 27300
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
+ 132 296
= 27503 21922
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
+ 889 296
= 27511 27319
imp 27512 89
all 27513
imp 27514 89
imp 27515 89
all 27516
imp 27517 89
+ 11688 12460
= 27376 27519
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
all 27524
imp 27525 89
imp 27518 27526
imp 27510 27527
+ 283 15731
= 27529 21956
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
+ 1422 15731
+ 11688 17102
= 27537 27538
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
all 27543
imp 27544 89
imp 27423 27545
imp 27536 27546
all 27547
+ 260 1571
= 27549 27439
imp 27550 89
all 27551
imp 27552 89
imp 27553 89
all 27554
imp 27555 89
+ 10743 1571
+ 151 3844
= 27557 27558
imp 27559 89
all 27560
imp 27561 89
imp 27562 89
all 27563
imp 27564 89
imp 21878 27565
imp 27556 27566
all 27567
all 27568
+ 1422 897
+ 151 3854
= 27570 27571
imp 27572 89
all 27573
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
imp 21905 27578
imp 27468 27579
all 27580
all 27581
all 27582
spec 2244 283 3301
spec 27583 5 27584
spec 27569 51 27585
spec 27548 267 27586
spec 27528 51 27587
+ 17 3199
+ 260 3203
= 27589 27590
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
all 27595
imp 27596 89
imp 27597 89
imp 27502 27598
imp 2721 24958
imp 27600 89
imp 27601 89
imp 253 27602
imp 27603 89
imp 27604 89
imp 237 27605
imp 27606 89
imp 27607 89
all 27608
imp 27609 89
imp 27610 89
all 27611
imp 27612 89
imp 27613 89
all 27614
imp 27615 89
imp 27616 89
all 27617
imp 27618 89
+ 267 12460
= 27345 27620
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
imp 27510 27628
imp 27629 89
imp 27619 27630
= 27416 21956
imp 27632 89
all 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
+ 295 17102
= 21792 27639
imp 27640 89
all 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
imp 27646 89
imp 27638 27647
imp 27648 89
imp 16974 27649
all 27650
spec 27651 5 3301
spec 27631 1 27652
mp 27039 27653 3301
mp 27502 3301 3301
intro 27655
intro 27656
mp 27599 27654 27657
intro 27658
dne 27659
mp 27502 27588 27660
= 27345 21922
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
+ 13609 51
+ 13611 51
= 27670 1
= 1 295
refl 267
law 27673
subst 27672 267 8680 3301 27674
= 1 3073
refl 8680
law 27677
subst 27676 8680 10869 12203 27678
= 27670 2267
refl 27669
law 27681
subst 27680 13609 283 13615 27682
subst 27671 8680 10869 12203 27683
subst 27671 10869 8680 27679 27684
subst 27671 8680 267 27675 27685
* 295 51
+ 27687 17
+ 27688 296
= 27689 27319
imp 27690 89
all 27691
imp 27692 89
imp 27693 89
all 27694
imp 27695 89
+ 17539 17
+ 27697 15731
= 27698 21844
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
all 27705
spec 2260 283 3301
spec 27706 51 27707
spec 27696 51 27708
subst 27668 27669 267 27686 27709
mp 27495 27661 27710
mp 27375 27487 27711
+ 17 3203
= 27589 27713
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
all 27718
imp 27719 89
+ 295 3199
+ 0 3203
= 27721 27722
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
+ 293 296
= 27730 21780
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
+ 117 296
= 27738 27319
imp 27739 89
all 27740
imp 27741 89
imp 27742 89
all 27743
imp 27744 89
+ 27358 12460
= 27385 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
imp 27745 27753
imp 27737 27754
+ 889 15731
= 27756 21793
imp 27757 89
all 27758
imp 27759 89
imp 27760 89
all 27761
imp 27762 89
+ 17761 15731
+ 27358 17102
= 27764 27765
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
imp 27423 27772
imp 27763 27773
all 27774
+ 896 1571
= 27776 27439
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
+ 17536 1571
= 27784 27558
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
all 27789
imp 27790 89
imp 21878 27791
imp 27783 27792
all 27793
all 27794
spec 27583 260 27584
spec 27795 0 27796
spec 27775 1 27797
spec 27755 1 27798
+ 15355 3199
+ 9846 3203
= 27800 27801
imp 27802 89
all 27803
imp 27804 89
imp 27805 89
all 27806
imp 27807 89
+ 293 17
+ 27809 296
+ 0 17
+ 27811 12460
= 27810 27812
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
all 27817
imp 27818 89
imp 27819 27737
+ 889 17
+ 27821 15731
+ 2133 17102
= 27822 27823
imp 27824 89
all 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
+ 117 17102
= 27756 27831
imp 27832 89
all 27833
imp 27834 89
imp 27835 89
all 27836
imp 27837 89
imp 27830 27838
all 27839
+ 138 1571
+ 2133 3844
= 27841 27842
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
all 27847
imp 27848 89
+ 132 1571
= 27850 21862
imp 27851 89
all 27852
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
imp 27849 27857
all 27858
all 27859
spec 2265 283 3301
spec 27860 260 27861
spec 27840 0 27862
spec 27820 51 27863
+ 3062 296
= 27865 27319
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
= 1 9846
refl 9846
law 27874
subst 27873 9846 51 9847 27875
subst 9881 51 9846 27876 9837
= 27345 27377
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
= 27511 21922
imp 27885 89
all 27886
imp 27887 89
imp 27888 89
all 27889
imp 27890 89
+ 4244 296
= 27892 27519
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
all 27897
imp 27898 89
imp 27518 27899
imp 27891 27900
+ 896 15731
= 27902 21956
imp 27903 89
all 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
+ 17536 15731
= 27910 27538
imp 27911 89
all 27912
imp 27913 89
imp 27914 89
all 27915
imp 27916 89
imp 27423 27917
imp 27909 27918
all 27919
+ 894 1571
= 27921 27439
imp 27922 89
all 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
* 894 117
+ 27929 1571
= 27930 27558
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 21878 27937
imp 27928 27938
all 27939
all 27940
spec 27583 267 27584
spec 27941 51 27942
spec 27920 267 27943
spec 27901 51 27944
mp 27495 27945 27710
mp 27495 27946 27710
subst 27884 2573 3073 3301 27947
subst 27872 9820 9846 27877 27948
mp 27808 27864 27949
mp 27729 27799 27950
= 27345 27319
imp 27952 89
all 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
spec 2130 283 3301
spec 27958 1 27959
mp 27720 27951 27960
mp 27366 27712 27961
subst 27355 8652 117 27356 27962
subst 27326 27327 51 27344 27963
mp 27307 3301 27964
= 21779 27319
imp 27966 89
all 27967
imp 27968 89
imp 27969 89
all 27970
imp 27971 89
+ 51 10495
+ 51 13609
= 27974 1
= 1 709
= 709 1
= 1 8680
= 8680 1
s 8247
s 16253
= 27981 198
add0 132
law 27983
refl 27980
law 27985
subst 27982 8247 132 27984 27986
addS 132 0
law 27988
subst 27979 27980 707 27987 27989
refl 8647
law 27991
subst 27978 8647 707 27990 27992
subst 27977 8647 10314 10898 27993
refl 707
law 27995
subst 27976 707 10314 27994 27996
= 27974 238
spec 53 132 3301
refl 27973
law 28000
subst 27998 10495 132 27999 28001
subst 27975 10314 707 27997 28002
* 267 51
+ 51 28004
+ 28005 12460
= 27345 28006
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
subst 16466 17 8655 3301 16596
+ 294 3199
+ 13611 3203
= 28015 28016
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
+ 17711 296
= 28024 27319
imp 28025 89
all 28026
imp 28027 89
imp 28028 89
all 28029
imp 28030 89
+ 132 17711
+ 28032 296
+ 11197 12460
= 28033 28034
imp 28035 89
all 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
imp 28031 28041
imp 27510 28042
+ 2183 15731
+ 11197 17102
= 28044 28045
imp 28046 89
all 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
imp 27423 28052
imp 27536 28053
all 28054
+ 260 117
+ 28056 1571
= 28057 27449
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
all 28062
imp 28063 89
imp 21878 28064
imp 27556 28065
all 28066
all 28067
spec 27482 5 27483
spec 28068 51 28069
spec 28055 8654 28070
spec 28043 10495 28071
mp 27502 28072 27660
= 27738 27620
imp 28074 89
all 28075
imp 28076 89
imp 28077 89
all 28078
imp 28079 89
+ 2645 12460
= 28024 28081
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
all 28086
imp 28087 89
imp 27518 28088
imp 28080 28089
+ 132 15731
= 28091 27639
imp 28092 89
all 28093
imp 28094 89
imp 28095 89
all 28096
imp 28097 89
+ 2246 15731
+ 4407 17102
= 28099 28100
imp 28101 89
all 28102
imp 28103 89
imp 28104 89
all 28105
imp 28106 89
imp 27423 28107
imp 28098 28108
all 28109
= 3843 27439
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
+ 1422 1571
= 28118 27558
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
imp 21878 28125
imp 28117 28126
all 28127
all 28128
spec 27583 1 27584
spec 28129 132 28130
spec 28110 267 28131
spec 28090 51 28132
mp 27597 3301 3301
intro 28134
intro 28135
mp 27599 27654 28136
intro 28137
dne 28138
mp 27597 28133 28139
mp 27495 28140 27710
mp 28023 28073 28141
subst 28013 8655 17 28014 28142
subst 27972 27973 707 28003 28143
mp 27315 27965 28144
intro 28145
intro 28146
mp 24649 3301 3301
intro 28148
intro 28149
mp 27041 3301 28150
intro 28151
dne 28152
mp 24649 28147 28153
intro 28154
mp 27040 3301 3301
intro 28156
intro 28157
mp 27041 3301 28158
intro 28159
dne 28160
mp 27040 28155 28161
intro 28162
mp 27042 3301 3301
intro 28164
intro 28165
mp 27044 3301 28166
intro 28167
dne 28168
mp 27042 28163 28169
intro 28170
mp 27039 3301 3301
intro 28172
intro 28173
mp 27044 3301 28174
intro 28175
dne 28176
mp 27039 28171 28177
intro 28178
mp 27045 28179 3301
mp 27318 3301 28180
intro 28181
gen 28182
mp 27047 3301 28183
intro 28184
dne 28185
mp 27299 3301 28186
intro 28187
gen 28188
mp 27050 27280 28189
intro 28190
dne 28191
intro 28192
gen 28193
gen 28194
intro 28195
gen 28196
mp 26861 27015 28197
intro 28198
intro 28199
gen 28200
gen 28201
gen 28202
mp 2324 26821 28203
intro 28204
+ 2183 8336
= 28206 1
+ 8203 2163
= 28208 1
+ 1 2163
= 28208 28210
spec 8390 17 8391
refl 2134
law 28213
subst 28211 2133 2149 28212 28214
subst 28209 2150 8406 8429 28215
subst 28209 8406 8369 8425 28216
subst 28209 8369 8345 8405 28217
subst 28207 2134 8345 28218 3301
= 1 28206
+ 1 8336
= 28206 28221
spec 8453 17 8454
refl 2132
law 28224
subst 28222 138 2147 28223 28225
subst 28207 2148 8435 8470 28226
subst 28207 8435 8433 8465 28227
subst 28220 2132 8433 28228 28225
subst 8363 8433 2132 28229 8483
subst 8363 2132 8345 28219 28230
mp 8346 8361 28231
mp 2093 8343 28232
intro 28233
mp 8341 8342 28234
intro 28235
mp 8335 3301 28236
intro 28237
gen 28238
mp 2137 3301 28239
intro 28240
dne 28241
mp 2173 3301 28242
intro 28243
gen 28244
mp 2140 3301 28245
intro 28246
dne 28247
intro 28248
gen 28249
gen 28250
gen 28251
gen 28252
mp 2266 28205 28253
intro 28254
+ 594 9851
+ 5 391
= 28256 28257
imp 28258 89
all 28259
imp 28260 89
spec 2256 0 3301
+ 69 1
+ 28263 15484
+ 1 69
= 28264 28265
spec 28259 5 3301
= 28256 1
+ 5 500
= 1 28269
= 28269 8
refl 28265
law 28272
subst 28271 69 12860 25242 28273
subst 28270 28265 23208 28274 28273
+ 23208 0
add0 23208
law 28277
+ 23208 15484
+ 5 2216
+ 28280 9851
+ 28280 1
= 28281 28282
refl 28279
law 28284
subst 28283 15484 0 16258 28285
+ 1 9851
= 28256 28287
= 594 1
+ 1 2216
= 23103 28290
spec 15 12860 3301
spec 28291 1 28292
= 594 13
refl 28263
law 28295
subst 28294 69 12860 25242 28296
subst 28289 22796 23208 28293 28297
refl 28264
law 28299
subst 28288 28263 23208 28298 28300
subst 28268 28279 28276 28286 28301
subst 28268 28276 23208 28278 28302
subst 28268 23208 28265 28275 28303
mp 28266 28267 28304
intro 28305
mp 28261 28262 28306
intro 28307
gen 28308
gen 28309
gen 28310
mp 2261 28255 28311
intro 28312
+ 2246 2163
= 28314 2231
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
all 28319
imp 28320 89
+ 2246 2165
= 2230 28322
imp 28323 89
all 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
+ 10103 3199
+ 12002 3203
= 28330 28331
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
+ 12002 3199
= 28339 27713
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
= 28330 27713
imp 28347 89
all 28348
imp 28349 89
imp 28350 89
all 28351
imp 28352 89
imp 28346 28353
imp 28338 28354
+ 12038 296
+ 117 12460
= 28356 28357
imp 28358 89
all 28359
imp 28360 89
imp 28361 89
all 28362
imp 28363 89
= 28356 27319
imp 28365 89
all 28366
imp 28367 89
imp 28368 89
all 28369
imp 28370 89
imp 27745 28371
imp 28364 28372
all 28373
= 28091 27831
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
all 28379
imp 28380 89
= 28091 21844
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
all 28386
imp 28387 89
imp 27423 28388
imp 28381 28389
all 28390
all 28391
spec 2120 132 3301
spec 28392 153 28393
spec 28374 69 28394
spec 28355 70 28395
+ 8336 3199
+ 2651 3203
= 28397 28398
imp 28399 89
all 28400
imp 28401 89
imp 28402 89
all 28403
imp 28404 89
imp 8335 28405
+ 267 296
= 28407 28357
imp 28408 89
all 28409
imp 28410 89
imp 28411 89
all 28412
imp 28413 89
+ 2645 296
+ 500 12460
= 28415 28416
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28414 28423
all 28424
+ 151 15731
+ 500 17102
= 28426 28427
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
imp 28381 28434
all 28435
all 28436
spec 2212 132 3301
spec 28437 117 28438
spec 28425 17 28439
spec 28406 5 28440
mp 2173 28441 3301
mp 28329 28396 28442
+ 2214 3199
+ 2216 3203
= 28444 28445
imp 28446 89
all 28447
imp 28448 89
imp 28449 89
all 28450
imp 28451 89
imp 8195 28452
= 21779 28357
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
all 28458
imp 28459 89
+ 10997 296
+ 2216 12460
= 28461 28462
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
all 28467
imp 28468 89
imp 28460 28469
all 28470
+ 2214 15731
+ 2216 17102
= 28472 28473
imp 28474 89
all 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 28381 28480
all 28481
all 28482
spec 2228 132 3301
spec 28483 5 28484
spec 28471 1 28485
spec 28453 17 28486
mp 2182 28487 3301
mp 28321 28443 28488
intro 28489
intro 28490
gen 28491
gen 28492
gen 28493
gen 28494
gen 28495
mp 2245 28313 28496
intro 28497
+ 1174 2163
+ 11174 2165
= 28499 28500
imp 28501 89
all 28502
imp 28503 89
imp 28504 89
all 28505
imp 28506 89
+ 3201 3199
+ 11244 3203
= 28508 28509
imp 28510 89
all 28511
imp 28512 89
imp 28513 89
all 28514
imp 28515 89
* 260 500
+ 1174 28517
= 28518 28500
imp 28519 89
all 28520
imp 28521 89
spec 28514 69 3301
* 283 69
+ 2214 28524
* 283 70
+ 2216 28526
= 28525 28527
spec 28520 70 3301
= 28518 1
* 17 2091
* 117 8337
= 28532 1
* 17 2092
* 117 8168
= 28535 1
* 1 10997
+ 28537 2216
* 260 153
+ 11174 28539
= 1 28540
= 28540 1
+ 2216 28537
+ 11174 1
= 28544 11205
spec 15 2216 3301
spec 28545 28537 28546
= 28540 28544
= 28539 1
* 283 10210
* 260 2342
= 28551 1
* 1 2651
* 5 10743
= 28554 59
refl 28553
law 28556
subst 28555 2651 10997 11017 28557
* 2873 17
spec 11934 17 11936
* 1819 17
* 2163 117
= 28562 1343
refl 28561
law 28564
subst 28563 1819 2873 8396 28565
= 1 28562
spec 10646 17 11945
subst 28567 28561 28550 28568 28565
subst 28552 28561 28559 28566 28569
subst 28552 28559 28553 28560 28570
subst 28552 28553 28537 28558 28571
= 28539 2165
refl 28526
law 28574
subst 28573 70 10210 15824 28575
subst 28549 28550 28537 28572 28576
refl 28527
law 28578
subst 28548 28526 28537 28577 28579
subst 28542 28543 28538 28547 28580
subst 28541 28527 28538 28581 28579
* 17 8373
+ 1222 132
* 117 28584
= 28585 1
* 17 2873
+ 28587 2216
* 117 1222
+ 28589 11174
= 28590 11205
= 28589 1
* 10210 283
spec 25299 283 25300
* 70 283
* 153 260
= 28596 1822
refl 28595
law 28598
subst 28597 70 10210 15824 28599
= 1 28596
spec 10148 283 25309
subst 28601 28595 28587 28602 28599
subst 28592 28595 28593 28600 28603
subst 28592 28593 28537 28594 28604
refl 28588
law 28606
subst 28591 28587 28537 28605 28607
* 117 8375
+ 28589 391
= 28609 28610
spec 11774 2873 11775
spec 28611 117 28612
subst 28586 28588 28538 28608 28613
= 28535 391
refl 28534
law 28616
subst 28615 2092 8373 8400 28617
subst 28536 28583 28538 28614 28618
subst 28536 28538 28527 28582 28619
= 28532 391
refl 28531
law 28622
subst 28621 2091 2092 3301 28623
subst 28533 28534 28527 28620 28624
* 5 10997
+ 28626 2214
= 1 28532
* 17 8439
+ 8436 283
* 117 28630
= 28631 1
* 17 1100
+ 28633 2214
* 117 8436
+ 28635 1174
+ 1 1174
= 28636 28637
= 28635 1
* 12860 283
spec 25249 283 25250
* 69 283
* 500 260
= 28643 1822
refl 28642
law 28645
subst 28644 69 12860 25242 28646
= 1 28643
spec 25261 283 25262
subst 28648 28642 28633 28649 28646
subst 28639 28642 28640 28647 28650
subst 28639 28640 28626 28641 28651
refl 28634
law 28653
subst 28638 28633 28626 28652 28654
* 117 8441
+ 28635 391
= 28656 28657
spec 11774 1100 11775
spec 28658 132 28659
subst 28632 28634 28627 28655 28660
subst 28621 2091 8439 8479 28623
subst 28533 28629 28627 28661 28662
subst 28628 28531 28627 28663 28623
+ 2214 28626
+ 1174 1
= 28666 28637
spec 15 2214 3301
spec 28667 28626 28668
= 28518 28666
= 28517 1
* 283 12860
* 260 2216
= 28673 1
* 5 2651
* 17 10743
= 28676 70
refl 28675
law 28678
subst 28677 2651 10997 11017 28679
* 1100 17
spec 12679 17 12680
* 2090 17
* 8336 117
= 28684 1343
refl 28683
law 28686
subst 28685 2090 1100 8467 28687
= 1 28684
spec 12691 17 12692
subst 28689 28683 28672 28690 28687
subst 28674 28683 28681 28688 28691
subst 28674 28681 28675 28682 28692
subst 28674 28675 28626 28680 28693
= 28517 2165
refl 28524
law 28696
subst 28695 69 12860 25242 28697
subst 28671 28672 28626 28694 28698
refl 28525
law 28700
subst 28670 28524 28626 28699 28701
subst 28530 28665 28627 28669 28702
subst 28530 28627 28531 28664 28703
subst 28530 28531 28527 28625 28704
mp 28528 28529 28705
intro 28706
mp 28522 28523 28707
intro 28708
mp 28516 3301 28709
intro 28710
gen 28711
mp 2095 3301 28712
intro 28713
dne 28714
mp 28507 3301 28715
intro 28716
gen 28717
mp 2098 3301 28718
intro 28719
dne 28720
intro 28721
gen 28722
gen 28723
gen 28724
gen 28725
mp 2229 28498 28726
intro 28727
+ 1422 28517
= 28729 28322
imp 28730 89
all 28731
imp 28732 89
spec 28336 69 3301
+ 151 28524
+ 500 28526
= 28735 28736
spec 28731 70 3301
= 28729 1
* 2091 17
* 8337 117
= 28741 1
* 2092 17
* 8168 117
= 28744 1
+ 2246 28539
= 1 28746
= 28746 1
+ 1 28539
= 28746 28749
refl 28736
law 28751
subst 28750 500 2216 11359 28752
subst 28748 28527 28543 28580 28753
subst 28748 28543 28538 28547 28754
subst 28747 28736 28538 28755 28752
* 8373 17
* 28584 117
= 28758 1
+ 28559 500
* 1222 117
+ 28761 2246
= 28762 1
+ 28537 500
* 5 10999
+ 28765 2246
+ 28765 1
= 28766 28767
refl 28764
law 28769
subst 28768 500 2216 11359 28770
+ 1 2246
= 28762 28772
= 28761 1
subst 28774 28553 28537 28558 28560
refl 28760
law 28776
subst 28773 28559 28537 28775 28777
subst 28763 28764 28538 28771 28778
* 28584 1
+ 11932 2250
= 28780 28781
spec 14203 117 14204
spec 28782 17 28783
subst 28759 28760 28538 28779 28784
= 28744 1343
refl 28743
law 28787
subst 28786 2092 8373 8400 28788
subst 28745 28757 28538 28785 28789
subst 28745 28538 28736 28756 28790
= 28741 1343
refl 28740
law 28793
subst 28792 2091 2092 3301 28794
subst 28742 28743 28736 28791 28795
= 1 28741
* 8439 17
* 28630 117
= 28799 1
+ 28681 151
* 8436 117
+ 28802 1422
= 28803 1
+ 28626 151
* 17 10999
+ 28806 1422
+ 28806 1
= 28807 28808
refl 28805
law 28810
subst 28809 151 2214 10636 28811
+ 1 1422
= 28803 28813
= 28802 1
subst 28815 28675 28626 28680 28682
refl 28801
law 28817
subst 28814 28681 28626 28816 28818
subst 28804 28805 28627 28812 28819
* 28630 1
+ 12677 1819
= 28821 28822
+ 13202 5
* 28824 1
* 13202 1
+ 28826 59
= 28825 28827
all 28828
spec 80 1100 3301
spec 28829 132 28830
spec 28823 17 28831
subst 28800 28801 28627 28820 28832
subst 28792 2091 8439 8479 28794
subst 28742 28798 28627 28833 28834
subst 28797 28740 28627 28835 28794
+ 1 28517
= 28729 28837
refl 28735
law 28839
subst 28838 151 2214 10636 28840
subst 28739 28525 28665 28702 28841
subst 28739 28665 28627 28669 28842
subst 28739 28627 28740 28836 28843
subst 28739 28740 28736 28796 28844
mp 28737 28738 28845
intro 28846
mp 28733 28734 28847
intro 28848
mp 28338 3301 28849
intro 28850
gen 28851
mp 2095 3301 28852
intro 28853
dne 28854
mp 28329 3301 28855
intro 28856
gen 28857
mp 2098 3301 28858
intro 28859
dne 28860
intro 28861
gen 28862
gen 28863
gen 28864
gen 28865
mp 2213 28728 28866
intro 28867
= 28208 2185
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
+ 8203 2165
= 2184 28876
imp 28877 89
all 28878
imp 28879 89
imp 28880 89
all 28881
imp 28882 89
+ 1425 3199
+ 283 132
+ 28885 3203
= 28884 28886
imp 28887 89
all 28888
imp 28889 89
imp 28890 89
all 28891
imp 28892 89
+ 28885 3199
= 28894 27713
imp 28895 89
all 28896
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
= 28884 27713
imp 28902 89
all 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 28901 28908
imp 28893 28909
+ 267 283
+ 28911 296
= 28912 28357
imp 28913 89
all 28914
imp 28915 89
imp 28916 89
all 28917
imp 28918 89
= 28912 27319
imp 28920 89
all 28921
imp 28922 89
imp 28923 89
all 28924
imp 28925 89
imp 27745 28926
imp 28919 28927
all 28928
spec 28392 140 28393
spec 28929 18 28930
spec 28910 25 28931
+ 7971 3199
+ 7958 3203
= 28933 28934
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
imp 8335 28941
+ 267 17
+ 28943 296
+ 2133 12460
= 28944 28945
imp 28946 89
all 28947
imp 28948 89
imp 28949 89
all 28950
imp 28951 89
imp 28414 28952
all 28953
+ 138 15731
= 28955 27823
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
all 28960
imp 28961 89
imp 28381 28962
all 28963
all 28964
spec 2145 132 3301
spec 28965 117 28966
spec 28954 17 28967
spec 28942 5 28968
mp 2173 28969 3301
mp 28883 28932 28970
+ 7845 296
+ 2149 12460
= 28972 28973
imp 28974 89
all 28975
imp 28976 89
imp 28977 89
all 28978
imp 28979 89
imp 28460 28980
all 28981
+ 2147 15731
+ 2149 17102
= 28983 28984
imp 28985 89
all 28986
imp 28987 89
imp 28988 89
all 28989
imp 28990 89
imp 28381 28991
all 28992
all 28993
spec 2161 132 3301
spec 28994 5 28995
spec 28982 1 28996
spec 8259 17 28997
mp 2182 28998 3301
mp 28875 28971 28999
intro 29000
intro 29001
gen 29002
gen 29003
gen 29004
gen 29005
gen 29006
mp 2199 28868 29007
intro 29008
+ 8364 2163
+ 7893 2165
= 29010 29011
imp 29012 89
all 29013
imp 29014 89
imp 29015 89
all 29016
imp 29017 89
+ 132 260
+ 29019 3199
+ 7907 3203
= 29020 29021
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
all 29026
imp 29027 89
= 8365 29011
imp 29029 89
all 29030
imp 29031 89
spec 29026 5 3301
spec 29030 1 3301
= 1 8367
subst 29035 2150 8369 8430 8428
subst 8372 8369 2150 29036 8404
subst 8473 2091 2092 3301 8481
subst 8363 8345 2150 29037 29038
= 1 8362
subst 29040 8344 8433 8483 8481
subst 8366 8433 8344 29041 8471
subst 8366 8344 2150 29039 29042
mp 2151 29034 29043
intro 29044
mp 29032 29033 29045
intro 29046
mp 29028 3301 29047
intro 29048
gen 29049
mp 2095 3301 29050
intro 29051
dne 29052
mp 29018 3301 29053
intro 29054
gen 29055
mp 2098 3301 29056
intro 29057
dne 29058
intro 29059
gen 29060
gen 29061
gen 29062
gen 29063
mp 2162 29009 29064
intro 29065
= 28206 28876
imp 29067 89
all 29068
imp 29069 89
spec 28891 5 3301
spec 29068 1 3301
+ 2091 17
+ 8337 117
= 29074 1
+ 2092 17
+ 8168 117
= 29077 1
= 1 28208
subst 29079 2134 8369 28217 28214
+ 8373 17
+ 28584 117
= 29082 1
+ 2873 2133
+ 1222 8203
= 29085 8375
refl 29084
law 29087
subst 29086 2133 2149 28212 29088
+ 28584 1
+ 1222 133
= 29090 29091
spec 12498 117 12499
spec 29092 17 29093
subst 29083 29084 8369 29089 29094
= 29077 7747
refl 29076
law 29097
subst 29096 2092 8373 8400 29098
subst 29078 29081 8369 29095 29099
subst 29078 8369 2134 29080 29100
= 29074 7747
refl 29073
law 29103
subst 29102 2091 2092 3301 29104
subst 29075 29076 2134 29101 29105
= 1 29074
+ 8439 17
+ 28630 117
= 29109 1
+ 1100 138
+ 8436 2183
= 29112 8441
refl 29111
law 29114
subst 29113 138 2147 28223 29115
+ 28630 1
+ 8436 5428
= 29117 29118
+ 28824 1
+ 13202 8
= 29120 29121
all 29122
spec 23 1100 3301
spec 29123 132 29124
spec 29119 17 29125
subst 29110 29111 8433 29116 29126
subst 29102 2091 8439 8479 29104
subst 29075 29108 8433 29127 29128
subst 29107 29073 8433 29129 29104
subst 28207 8433 29073 29130 28228
subst 28207 29073 2134 29106 29131
mp 2135 29072 29132
intro 29133
mp 29070 29071 29134
intro 29135
mp 28893 3301 29136
intro 29137
gen 29138
mp 2095 3301 29139
intro 29140
dne 29141
mp 28883 3301 29142
intro 29143
gen 29144
mp 2098 3301 29145
intro 29146
dne 29147
intro 29148
gen 29149
gen 29150
gen 29151
gen 29152
mp 2146 29066 29153
intro 29154
+ 5 15484
+ 5 70
= 29156 29157
imp 29158 89
all 29159
imp 29160 89
spec 2127 0 3301
+ 1 26781
= 29163 29163
spec 29159 0 3301
refl 29163
law 29166
mp 29164 29165 29167
intro 29168
mp 29161 29162 29169
intro 29170
gen 29171
gen 29172
mp 2131 29155 29173
intro 29174
= 2164 7770
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
all 29180
imp 29181 89
+ 132 3203
= 8327 29183
imp 29184 89
all 29185
imp 29186 89
imp 29187 89
all 29188
imp 29189 89
= 3200 29183
imp 29191 89
all 29192
imp 29193 89
imp 29194 89
all 29195
+ 283 12460
= 28407 29197
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
all 29202
imp 29203 89
+ 295 15731
+ 260 17102
= 29205 29206
imp 29207 89
all 29208
imp 29209 89
imp 29210 89
all 29211
imp 29212 89
* 295 138
+ 267 29214
= 29215 29197
imp 29216 89
all 29217
imp 29218 89
spec 29211 140 3301
* 267 140
+ 260 29221
+ 132 12456
= 29222 29223
spec 29217 25 3301
= 29215 1
+ 8353 3199
* 295 132
+ 267 29228
+ 29229 4407
= 29230 1
+ 283 2645
+ 29232 3199
+ 260 17299
+ 29234 4407
= 29235 1
+ 3200 2645
+ 260 4407
+ 29238 17299
= 29239 1
+ 29183 2645
+ 21779 17299
= 29242 1
+ 9241 132
+ 8654 29244
* 295 140
+ 283 29246
= 1 29247
= 29247 1
+ 8654 9241
+ 132 29250
+ 1297 12011
+ 283 29252
= 29253 1
+ 132 9241
+ 8654 29255
+ 283 12011
+ 1297 29257
+ 1297 1
= 29258 29259
spec 8453 9241 8454
refl 29256
law 29262
subst 29260 29255 29244 29261 29263
+ 283 29259
+ 1297 5428
= 29265 29266
spec 12069 8654 12070
spec 29267 9241 29268
subst 29254 29256 29245 29264 29269
= 29247 5428
= 29246 1
* 267 42
* 295 3027
= 29274 1
+ 3203 2645
+ 296 17299
= 29277 1
+ 8654 2645
+ 1297 17299
= 29280 29259
spec 15724 17 15725
refl 29279
law 29283
subst 29281 2645 9241 29282 29284
+ 1 17299
= 29277 29286
refl 29276
law 29288
subst 29287 3203 8654 15726 29289
subst 29278 29279 29250 29285 29290
all 18812
spec 74 267 3301
spec 29292 1 29293
spec 12462 17 29294
subst 29275 29276 29250 29291 29295
= 29246 12460
refl 12456
law 29298
subst 29297 25 42 7750 29299
subst 29272 29273 29250 29296 29300
refl 29223
law 29302
subst 29271 12456 29250 29301 29303
subst 29249 29251 29245 29270 29304
subst 29248 29223 29245 29305 29303
+ 8654 132
+ 29307 9241
+ 1297 283
+ 29309 12011
= 29310 1
+ 29309 1
= 29312 29266
+ 294 5
+ 29314 1
+ 294 8
= 29315 29316
all 29317
spec 23 8654 3301
spec 29318 132 29319
spec 29313 9241 29320
subst 29311 29256 29245 29264 29321
+ 29307 2645
+ 29309 17299
= 29324 29312
refl 29323
law 29326
subst 29325 2645 9241 29282 29327
= 29242 29286
= 21779 1
+ 132 8654
spec 8453 8654 8454
= 21779 5428
refl 29183
law 29334
subst 29333 3203 8654 15726 29335
subst 29330 29331 29307 29332 29336
refl 29241
law 29338
subst 29329 29183 29307 29337 29339
subst 29243 29323 29308 29328 29340
subst 29243 29308 29245 29322 29341
subst 29243 29245 29223 29306 29342
= 29239 29286
refl 29237
law 29345
subst 29344 3200 29183 3301 29346
subst 29240 29241 29223 29343 29347
+ 9241 283
+ 1136 29349
= 1 29239
+ 1136 283
+ 29352 9241
+ 12964 260
+ 29354 12011
= 29355 1
+ 283 9241
+ 1136 29357
+ 260 12011
+ 12964 29359
+ 12964 1
= 29360 29361
spec 12201 9241 12202
refl 29358
law 29364
subst 29362 29357 29349 29363 29365
+ 29354 1
+ 12964 2414
= 29367 29368
+ 18222 5
+ 29370 1
= 29371 18850
all 29372
spec 23 1136 3301
spec 29373 283 29374
spec 29369 9241 29375
subst 29356 29358 29350 29366 29376
+ 29352 2645
+ 29354 17299
= 29379 29367
refl 29378
law 29381
subst 29380 2645 9241 29282 29382
= 29238 1
+ 283 1136
spec 12201 1136 12202
= 29238 2414
spec 15724 5 15725
refl 3200
law 29389
subst 29387 3199 1136 29388 29390
subst 29384 29385 29352 29386 29391
subst 29344 3200 29352 29392 29346
subst 29240 29378 29353 29383 29393
subst 29240 29353 29350 29377 29394
subst 29351 29237 29350 29395 29346
+ 29349 1136
+ 12011 260
+ 29398 12964
= 29399 1
+ 9241 29352
+ 12011 29361
+ 12964 12321
= 29402 29403
+ 17823 8
+ 5 18015
= 29405 29406
all 29407
spec 34 9241 3301
spec 29408 1136 29409
spec 29404 283 29410
+ 9241 29385
+ 260 12964
+ 12011 29413
= 29414 12321
refl 29412
law 29416
subst 29415 29385 29352 29386 29417
+ 29398 1
+ 12011 2414
= 29419 29420
+ 17823 5
+ 29422 1
= 29423 29405
all 29424
spec 23 9241 3301
spec 29425 283 29426
spec 29421 1136 29427
subst 29400 29412 29401 29418 29428
subst 29400 29401 29350 29411 29429
+ 29349 3199
+ 29398 4407
= 29432 29419
refl 29431
law 29434
subst 29433 3199 1136 29388 29435
+ 1 4407
= 29235 29437
= 29234 1
= 29234 2414
refl 29232
law 29441
subst 29440 2645 9241 29282 29442
subst 29439 29357 29349 29363 29443
refl 29233
law 29445
subst 29438 29232 29349 29444 29446
subst 29236 29431 29397 29436 29447
subst 29236 29397 29350 29430 29448
subst 29236 29350 29237 29396 29449
subst 29236 29237 29223 29348 29450
= 29230 29437
refl 29227
law 29453
subst 29452 8353 29232 3301 29454
subst 29231 29233 29223 29451 29455
+ 13202 260
+ 1136 29457
= 1 29230
+ 29457 1136
* 132 295
+ 29461 267
+ 29462 12964
= 29463 1
+ 1136 260
+ 13202 29465
+ 29461 29361
+ 29461 1
+ 12964 29468
= 29467 29469
+ 1026 8
+ 1026 1
+ 5 29472
= 29471 29473
all 29474
spec 34 13202 3301
spec 29475 1136 29476
spec 29470 260 29477
+ 260 1136
+ 13202 29479
+ 267 12964
+ 29461 29481
= 29482 29468
spec 22167 1136 22168
refl 29480
law 29485
subst 29483 29479 29465 29484 29486
+ 29462 1
+ 29461 2409
= 29488 29489
+ 1026 5
+ 29491 1
= 29492 29471
all 29493
spec 23 13202 3301
spec 29494 260 29495
spec 29490 1136 29496
subst 29464 29480 29466 29487 29497
subst 29464 29466 29458 29478 29498
+ 29457 3199
+ 29462 4407
= 29501 29488
refl 29500
law 29503
subst 29502 3199 1136 29388 29504
= 29229 1
+ 260 13202
spec 22167 13202 22168
= 29229 2409
spec 15724 117 15725
refl 8353
law 29511
subst 29509 8352 13202 29510 29512
subst 29506 29507 29457 29508 29513
subst 29452 8353 29457 29514 29454
subst 29231 29500 29460 29505 29515
subst 29231 29460 29458 29499 29516
subst 29459 29227 29458 29517 29454
+ 1136 13202
+ 260 29519
+ 12964 29461
+ 267 29521
= 29522 1
+ 1136 29507
+ 267 29461
+ 12964 29525
= 29526 29361
refl 29524
law 29528
subst 29527 29507 29457 29508 29529
+ 267 29361
+ 12964 2409
= 29531 29532
+ 295 8
+ 5 3082
= 29534 29535
all 29536
spec 34 260 3301
spec 29537 1136 29538
spec 29533 13202 29539
subst 29523 29524 29458 29530 29540
= 29215 2409
= 29214 1
* 267 3027
* 295 2147
= 29545 1
+ 3199 8352
+ 4407 29228
= 29548 1
+ 1136 8352
+ 12964 29228
= 29551 29361
refl 29550
law 29553
subst 29552 8352 13202 29510 29554
+ 1 29228
= 29548 29556
refl 29547
law 29558
subst 29557 3199 1136 29388 29559
subst 29549 29550 29519 29555 29560
* 295 25
+ 4407 12460
= 29562 29563
spec 29292 5 29293
spec 29564 117 29565
subst 29546 29547 29519 29561 29566
= 29214 12460
spec 8390 5 8391
refl 29221
law 29570
subst 29568 140 3027 29569 29571
subst 29543 29544 29519 29567 29572
refl 29222
law 29574
subst 29542 29221 29519 29573 29575
subst 29226 29520 29458 29541 29576
subst 29226 29458 29227 29518 29577
subst 29226 29227 29223 29456 29578
mp 29224 29225 29579
intro 29580
mp 29219 29220 29581
intro 29582
mp 29213 3301 29583
intro 29584
gen 29585
mp 29193 3301 29586
intro 29587
dne 29588
mp 29204 3301 29589
intro 29590
gen 29591
mp 29196 3301 29592
intro 29593
dne 29594
mp 29190 3301 29595
intro 29596
gen 29597
mp 2095 3301 29598
intro 29599
dne 29600
mp 29182 3301 29601
intro 29602
gen 29603
mp 2098 3301 29604
intro 29605
dne 29606
intro 29607
intro 29608
gen 29609
gen 29610
gen 29611
gen 29612
mp 2121 29175 29613
intro 29614
imp 8121 2059
spec 2080 5 3301
spec 29616 1 29617
mp 2079 3301 29618
imp 2059 8121
spec 2083 5 3301
spec 29620 1 29621
mp 2082 29619 29622
intro 29623
gen 29624
gen 29625
mp 2089 29615 29626
intro 29627
= 2980 8114
imp 29629 89
all 29630
imp 29631 89
imp 29632 89
all 29633
imp 29634 89
+ 17 9851
= 29636 2071
imp 29637 89
all 29638
imp 29639 89
spec 29633 0 3301
= 29156 2326
spec 29638 1 3301
= 29636 1
= 153 1
+ 0 153
= 1 29646
= 29646 1
+ 0 10210
spec 3 10210 3301
= 29646 2
refl 2326
law 29652
subst 29651 70 10210 15824 29653
subst 29648 29649 10210 29650 29654
subst 29647 2326 10210 29655 29653
subst 29645 10210 2326 29656 15824
= 1 153
refl 70
law 29659
subst 29658 70 5 3301 29660
subst 7700 70 2326 29657 29661
= 29636 25
refl 29156
law 29664
subst 29663 15484 0 16258 29665
subst 29644 8212 5 8215 29666
subst 29644 5 2326 29662 29667
mp 29642 29643 29668
intro 29669
mp 29640 29641 29670
intro 29671
mp 29635 3301 29672
intro 29673
gen 29674
mp 1216 3301 29675
intro 29676
dne 29677
intro 29678
gen 29679
gen 29680
mp 2084 29628 29681
intro 29682
= 2250 117
imp 29684 89
all 29685
imp 29686 89
+ 117 151
= 2250 29688
imp 29689 89
all 29690
imp 29691 89
= 2250 151
imp 29693 89
all 29694
imp 29695 89
= 1819 7947
imp 29697 89
all 29698
imp 29699 89
= 1819 132
imp 29701 89
all 29702
imp 29703 89
imp 29700 29704
imp 7994 29705
= 2165 18
imp 29707 89
all 29708
imp 29709 89
= 2165 17
imp 29711 89
all 29712
imp 29713 89
imp 29710 29714
imp 8036 29715
all 29716
spec 2068 117 3301
spec 29717 17 29718
spec 29706 153 29719
= 153 153
spec 29694 5 3301
refl 153
law 29723
mp 29721 29722 29724
intro 29725
mp 29696 29720 29726
= 391 2070
spec 29690 1 3301
= 2248 1
= 1 29688
refl 2070
law 29732
subst 29731 2070 2071 3301 29733
+ 0 2248
= 1 29735
= 29735 1
+ 0 1343
spec 3 1343 3301
= 29735 2
refl 2071
law 29741
subst 29740 391 1343 25499 29742
subst 29737 29738 1343 29739 29743
subst 29736 2071 1343 29744 29742
subst 29730 1343 2071 29745 25499
subst 29730 2071 2070 29734 29746
mp 29728 29729 29747
intro 29748
mp 29692 29727 29749
mp 29687 3301 29750
intro 29751
gen 29752
mp 2074 3301 29753
intro 29754
dne 29755
mp 395 3301 29756
intro 29757
gen 29758
mp 2077 3301 29759
intro 29760
dne 29761
intro 29762
gen 29763
gen 29764
mp 2081 29683 29765
intro 29766
= 391 7795
imp 29768 89
all 29769
imp 29770 89
= 2250 17
imp 29772 89
all 29773
imp 29774 89
= 2250 18
imp 29776 89
all 29777
imp 29778 89
imp 29779 7990
imp 29775 29780
= 1819 18
imp 29782 89
all 29783
imp 29784 89
imp 29785 7994
imp 2569 29786
all 29787
spec 2063 17 3301
spec 29788 1 29789
spec 29781 5 29790
mp 2059 29791 3301
subst 7990 8 13 23548 3301
mp 29771 29792 29793
intro 29794
intro 29795
gen 29796
gen 29797
gen 29798
mp 2069 29767 29799
intro 29800
= 2250 2133
imp 29802 89
all 29803
= 1819 117
imp 29805 89
all 29806
imp 29807 89
+ 8203 1
= 29809 132
imp 29810 89
all 29811
imp 29812 89
subst 16466 17 0 3301 16596
spec 92 132 3301
subst 8036 0 17 29814 29815
intro 29816
= 118 0
imp 29818 89
all 29819
imp 29820 89
spec 2050 17 3301
+ 0 132
= 7894 29823
imp 29824 89
all 29825
imp 29826 89
+ 0 5
= 8418 29828
imp 29829 89
all 29830
imp 29831 89
= 133 0
imp 29833 89
all 29834
imp 29835 89
imp 29832 29836
= 15949 18
imp 29838 89
all 29839
imp 29840 89
imp 29841 21433
all 29842
spec 171 17 3301
spec 29843 0 29844
spec 29837 117 29845
= 29809 29823
imp 29847 89
all 29848
imp 29849 89
= 7894 8203
imp 29851 89
all 29852
imp 29853 89
= 7908 28885
imp 29855 89
all 29856
imp 29857 89
+ 28885 1
= 29859 5
imp 29860 89
all 29861
imp 29862 89
imp 29863 7920
imp 29858 29864
+ 0 117
spec 7935 2133 7936
spec 29865 29866 29867
= 2149 2133
= 7893 1
imp 29870 7920
spec 115 2149 3301
spec 29871 2133 29872
= 1 8203
refl 2133
law 29875
subst 29874 2133 2149 28212 29876
mp 29869 29873 29877
mp 29854 29868 29878
= 133 29823
imp 29880 89
all 29881
imp 29882 89
= 29859 283
imp 29884 89
all 29885
imp 29886 89
imp 5432 29863
imp 29887 29888
+ 260 283
+ 29890 1
= 29891 17
imp 29892 89
all 29893
imp 29894 89
= 29891 5
imp 29896 89
all 29897
imp 29898 89
imp 113 29899
imp 29895 29900
all 29901
spec 130 2133 3301
spec 29902 117 29903
spec 29889 29866 29904
mp 29813 29905 3301
= 117 29866
imp 3871 5432
spec 115 117 3301
spec 29908 29866 29909
= 1 29823
spec 3 117 3301
refl 29866
law 29913
subst 29911 29866 117 29912 29914
mp 29907 29910 29915
mp 29883 29906 29916
mp 29850 29879 29917
mp 29827 29846 29918
mp 29821 29822 29919
mp 5954 29817 29920
intro 29921
+ 2090 1
= 29923 132
imp 29924 89
all 29925
imp 29926 89
= 29809 2090
imp 29928 89
all 29929
imp 29930 89
= 29859 8336
imp 29932 89
all 29933
imp 29934 89
+ 8336 1
= 29936 5
imp 29937 89
all 29938
imp 29939 89
imp 29940 29863
imp 29935 29941
spec 29902 2250 29903
spec 29942 117 29943
= 2133 2250
= 8203 1
imp 29946 29863
spec 115 2133 3301
spec 29947 2250 29948
= 1 2090
refl 2250
law 29951
subst 29950 2250 2133 3301 29952
mp 29945 29949 29953
mp 29931 29944 29954
+ 2651 1
= 29956 132
imp 29957 89
all 29958
imp 29959 89
= 29923 2651
imp 29961 89
all 29962
imp 29963 89
= 29936 10743
imp 29965 89
all 29966
imp 29967 89
+ 10743 1
= 29969 5
imp 29970 89
all 29971
imp 29972 89
imp 29973 29940
imp 29968 29974
+ 8352 1
= 29976 17
imp 29977 89
all 29978
imp 29979 89
= 29976 5
imp 29981 89
all 29982
imp 29983 89
imp 113 29984
imp 29980 29985
all 29986
spec 130 2250 3301
spec 29987 2248 29988
spec 29975 117 29989
= 2414 260
imp 29991 89
all 29992
imp 29993 89
= 29936 2163
imp 29995 89
all 29996
imp 29997 89
imp 113 29998
imp 29994 29999
= 2409 267
imp 30001 89
all 30002
imp 30003 89
+ 2645 1
= 30005 3199
imp 30006 89
all 30007
imp 30008 89
imp 113 30009
imp 30004 30010
all 30011
= 3082 117
imp 30013 89
all 30014
imp 30015 89
+ 4407 1
= 30017 153
imp 30018 89
all 30019
imp 30020 89
imp 113 30021
imp 30016 30022
all 30023
all 30024
spec 162 132 3301
spec 30025 132 30026
spec 30012 1 30027
spec 30000 5 30028
spec 97 132 3301
mp 7957 30029 30030
imp 425 417
spec 211 5 3301
spec 30032 1 30033
mp 205 30034 3301
mp 209 30031 30035
mp 29964 29990 30036
= 2248 117
= 2651 1
imp 30039 29973
spec 115 2248 3301
spec 30040 117 30041
mp 30038 30042 3301
mp 29960 30037 30043
mp 29927 29955 30044
mp 29813 29922 30045
mp 29808 3301 30046
intro 30047
= 2165 132
imp 30049 89
all 30050
imp 30051 89
spec 30050 1 3301
= 2305 8203
= 28210 8389
= 2163 132
imp 30055 30056
+ 1 2645
= 30058 13
= 2645 5
imp 30059 30060
all 30061
spec 46 1819 3301
spec 30062 117 30063
spec 30057 132 30064
= 2164 1
+ 2651 1819
+ 10743 2163
= 30068 1
* 283 25
* 260 140
= 30071 1
= 30071 2165
refl 30070
law 30074
subst 30073 25 5 3301 30075
subst 30072 2090 8203 3301 30076
= 1 30071
* 260 118
+ 10743 2165
= 30079 30080
spec 12388 17 12389
spec 30081 1 30082
subst 30078 30070 30067 30083 30075
subst 30069 30070 8203 30077 30084
= 2164 28210
= 1 10743
refl 2651
law 30088
subst 30087 2651 132 3301 30089
refl 2305
law 30091
subst 30086 132 2651 30090 30092
subst 30066 30067 8203 30085 30093
mp 30054 30065 30094
mp 29805 30053 30095
intro 30096
mp 30052 3301 30097
intro 30098
gen 30099
mp 112 3301 30100
intro 30101
dne 30102
mp 29808 3301 30103
intro 30104
mp 205 30048 30105
intro 30106
dne 30107
mp 29808 3301 30108
intro 30109
gen 30110
mp 29804 3301 30111
intro 30112
dne 30113
mp 29775 3301 30114
intro 30115
gen 30116
mp 394 3301 30117
intro 30118
dne 30119
intro 30120
intro 30121
gen 30122
gen 30123
gen 30124
mp 2064 29801 30125
intro 30126
spec 218 0 9817
mp 2049 30128 3301
mp 102 30129 8608
intro 30130
gen 30131
mp 2051 30127 30132
intro 30133
imp 816 2530
all 30135
all 30136
imp 30137 1155
imp 30138 89
imp 30139 89
imp 1095 30140
imp 30141 89
imp 30142 89
all 30143
imp 30144 89
imp 30145 89
all 30146
imp 30147 89
= 117 1822
imp 30149 89
imp 30148 30150
imp 30151 89
imp 30152 89
all 30153
= 174 709
imp 30155 89
all 30156
imp 30157 89
imp 30158 1960
all 30159
all 30160
* 300 5
s 30162
= 956 30163
imp 30164 89
all 30165
imp 30166 89
* 1 30163
+ 30168 283
= 17 30169
imp 30170 89
all 30171
imp 30172 89
imp 30173 89
imp 30167 30174
imp 30175 89
imp 30176 89
imp 30161 30177
imp 30178 89
imp 30179 89
imp 1095 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 1170 2530
all 30189
all 30190
imp 30191 1281
imp 30192 89
imp 30193 89
imp 1095 30194
imp 30195 89
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
all 30200
imp 30201 89
= 5 8654
imp 30203 89
imp 22629 30204
imp 30205 89
imp 30206 89
all 30207
imp 30208 89
imp 30202 30209
imp 1170 14992
all 30211
all 30212
imp 30213 1281
imp 30214 89
imp 30215 89
imp 1095 30216
imp 30217 89
imp 30218 89
all 30219
imp 30220 89
imp 30221 89
all 30222
imp 30223 89
imp 1296 15115
all 30225
all 30226
imp 30227 1331
imp 30228 89
imp 30229 89
imp 1095 30230
imp 30231 89
imp 30232 89
all 30233
imp 30234 89
imp 30235 89
all 30236
imp 30237 89
imp 30238 17380
imp 30239 89
imp 30240 89
all 30241
imp 30242 89
imp 30224 30243
all 30244
spec 1353 283 3301
spec 30245 1 30246
spec 30210 17 30247
imp 659 2530
all 30249
all 30250
* 254 5
s 30252
= 939 30253
imp 30254 89
all 30255
imp 30256 89
* 1 30253
+ 30258 260
= 17 30259
imp 30260 89
all 30261
imp 30262 89
imp 30263 89
imp 30257 30264
imp 30265 89
imp 30266 89
imp 30251 30267
imp 30268 89
imp 30269 89
imp 1095 30270
imp 30271 89
imp 30272 89
all 30273
imp 30274 89
imp 30275 89
all 30276
imp 30277 89
subst 30278 117 198 3301 3301
mp 30188 30248 30279
imp 22595 30150
imp 30281 89
imp 30282 89
all 30283
imp 1170 1960
all 30285
all 30286
= 956 1179
imp 30288 89
all 30289
imp 30290 89
+ 1184 283
= 17 30292
imp 30293 89
all 30294
imp 30295 89
imp 30296 89
imp 30291 30297
imp 30298 89
imp 30299 89
imp 30287 30300
imp 30301 89
imp 30302 89
imp 1095 30303
imp 30304 89
imp 30305 89
all 30306
imp 30307 89
imp 30308 89
all 30309
imp 30310 89
= 174 940
imp 30312 89
all 30313
imp 30314 89
imp 30315 2530
all 30316
all 30317
= 255 9086
imp 30319 89
all 30320
imp 30321 89
+ 9091 117
= 17 30323
imp 30324 89
all 30325
imp 30326 89
imp 30327 89
imp 30322 30328
imp 30329 89
imp 30330 89
imp 30318 30331
imp 30332 89
imp 30333 89
imp 1095 30334
imp 30335 89
imp 30336 89
all 30337
imp 30338 89
imp 30339 89
all 30340
imp 30341 89
imp 22604 1976
imp 30343 89
imp 30344 89
imp 1095 30345
imp 30346 89
imp 30347 89
all 30348
imp 30349 89
imp 30350 89
all 30351
imp 30352 89
imp 30353 30204
imp 30354 89
imp 30355 89
all 30356
imp 30357 89
imp 30342 30358
spec 30245 5 30246
spec 30359 17 30360
subst 30278 132 6 3301 3301
mp 30311 30361 30362
subst 17740 132 1136 3301 17742
s 18222
+ 30365 1
= 30366 5
imp 30367 89
all 30368
imp 30369 89
subst 24919 117 1822 3301 24921
= 7 12964
imp 30372 89
all 30373
imp 30374 89
s 17539
+ 30376 1
= 30377 5
imp 30378 89
all 30379
imp 30380 89
= 2738 267
imp 30382 89
all 30383
imp 30384 89
= 2722 295
imp 30386 89
all 30387
imp 30388 89
= 30377 296
imp 30390 89
all 30391
imp 30392 89
imp 126 30393
imp 641 30394
imp 30389 30395
= 4204 293
imp 30397 89
all 30398
imp 30399 89
s 4754
+ 30401 1
= 30402 15731
imp 30403 89
all 30404
imp 30405 89
imp 113 30406
imp 378 30407
imp 30400 30408
all 30409
= 4188 117
imp 30411 89
all 30412
imp 30413 89
s 15143
+ 30415 1
= 30416 153
imp 30417 89
all 30418
imp 30419 89
imp 113 30420
imp 378 30421
imp 30414 30422
all 30423
all 30424
spec 2011 267 3301
spec 30425 260 30426
spec 30410 5 30427
spec 30396 1 30428
mp 30385 30429 3301
imp 22618 1367
imp 30431 89
imp 30432 89
imp 1095 30433
imp 30434 89
imp 30435 89
all 30436
imp 30437 89
imp 30438 89
all 30439
imp 30440 89
imp 1464 15115
all 30442
all 30443
imp 30444 1976
imp 30445 89
imp 30446 89
imp 1095 30447
imp 30448 89
imp 30449 89
all 30450
imp 30451 89
imp 30452 89
all 30453
imp 30454 89
imp 30455 382
imp 816 15239
all 30457
all 30458
imp 30459 1155
imp 30460 89
imp 30461 89
imp 1095 30462
imp 30463 89
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
all 30468
imp 30469 89
imp 30470 382
all 30471
spec 1520 267 3301
mp 20483 30473 3301
spec 30472 17 30474
spec 30456 5 30475
mp 30441 30476 3301
mp 378 30430 30477
imp 30444 7013
imp 30479 89
imp 30480 89
imp 1095 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
all 30487
imp 30488 89
imp 30353 126
imp 30489 30490
imp 5850 15239
all 30492
all 30493
imp 30494 7060
imp 30495 89
imp 30496 89
imp 1095 30497
imp 30498 89
imp 30499 89
all 30500
imp 30501 89
imp 30502 89
all 30503
imp 30504 89
imp 5850 15115
all 30506
all 30507
imp 30508 5866
imp 30509 89
imp 30510 89
imp 1095 30511
imp 30512 89
imp 30513 89
all 30514
imp 30515 89
imp 30516 89
all 30517
imp 30518 89
imp 30519 113
imp 30505 30520
all 30521
imp 1296 15322
all 30523
all 30524
imp 30525 1367
imp 30526 89
imp 30527 89
imp 1095 30528
imp 30529 89
imp 30530 89
all 30531
imp 30532 89
imp 30533 89
all 30534
imp 30535 89
imp 17414 113
imp 30536 30537
all 30538
all 30539
= 20341 5
imp 30541 89
all 30542
imp 30543 89
imp 21698 2024
all 30545
all 30546
all 30547
imp 30544 30548
spec 2030 267 3301
spec 30549 260 30550
= 3082 1890
imp 30552 89
all 30553
imp 30554 89
= 20341 1764
imp 30556 89
all 30557
imp 30558 89
imp 20437 30544
imp 30559 30560
= 19815 17
imp 30562 89
all 30563
imp 30564 89
imp 113 20407
imp 30565 30566
all 30567
spec 130 267 3301
spec 30568 940 30569
spec 30561 260 30570
spec 107 267 3301
mp 30555 30571 30572
mp 30385 30573 3301
mp 21495 30551 30574
spec 30540 17 30575
spec 30522 5 30576
spec 30491 1 30577
mp 30441 30578 3301
mp 22595 30579 3301
mp 113 30478 30580
subst 30381 2165 1822 12942 30581
subst 30375 3199 1136 29388 30582
subst 30370 1822 117 30371 30583
subst 8936 1136 132 30364 30584
intro 30585
mp 30149 3301 3301
intro 30587
intro 30588
mp 30281 3301 30589
intro 30590
dne 30591
mp 30149 30586 30592
intro 30593
mp 22595 3301 3301
intro 30595
intro 30596
mp 30281 3301 30597
intro 30598
dne 30599
mp 22595 30594 30600
intro 30601
mp 30282 30602 3301
mp 2035 3301 30603
intro 30604
gen 30605
mp 30284 30363 30606
intro 30607
dne 30608
intro 30609
mp 30151 3301 30589
intro 30611
dne 30612
mp 30149 30610 30613
intro 30614
mp 30148 3301 3301
intro 30616
intro 30617
mp 30151 3301 30618
intro 30619
dne 30620
mp 30148 30615 30621
intro 30622
mp 30152 30623 3301
mp 1999 3301 30624
intro 30625
gen 30626
mp 30154 30280 30627
intro 30628
dne 30629
mp 2850 3301 30630
intro 30631
gen 30632
mp 22465 22467 30633
intro 30634
dne 30635
intro 30636
intro 30637
intro 30638
intro 30639
intro 30640
gen 30641
gen 30642
gen 30643
gen 30644
gen 30645
mp 2045 30134 30646
intro 30647
imp 30315 1399
all 30649
all 30650
= 708 9086
imp 30652 89
all 30653
imp 30654 89
+ 9091 132
= 17 30656
imp 30657 89
all 30658
imp 30659 89
imp 30660 89
imp 30655 30661
imp 30662 89
imp 30663 89
imp 30651 30664
imp 30665 89
imp 30666 89
imp 1095 30667
imp 30668 89
imp 30669 89
all 30670
imp 30671 89
imp 30672 89
all 30673
imp 30674 89
imp 30315 1312
all 30676
all 30677
imp 30678 30331
imp 30679 89
imp 30680 89
imp 1095 30681
imp 30682 89
imp 30683 89
all 30684
imp 30685 89
imp 30686 89
all 30687
imp 30688 89
imp 30689 113
imp 30675 30690
all 30691
all 30692
imp 2027 30693
all 30694
= 708 240
imp 30696 89
all 30697
imp 30698 89
+ 245 132
= 17 30700
imp 30701 89
all 30702
imp 30703 89
imp 30704 89
imp 30699 30705
imp 30706 89
imp 30707 89
imp 16428 30708
imp 30709 89
imp 30710 89
imp 1095 30711
imp 30712 89
imp 30713 89
all 30714
imp 30715 89
imp 30716 89
all 30717
imp 30718 89
imp 1099 1151
all 30720
all 30721
imp 30722 1253
imp 30723 89
imp 30724 89
imp 1095 30725
imp 30726 89
imp 30727 89
all 30728
imp 30729 89
imp 30730 89
all 30731
imp 30732 89
imp 30733 113
imp 30719 30734
all 30735
all 30736
ind 2027
imp 7700 126
spec 115 5 3301
spec 30739 1 30740
spec 16637 5 16638
mp 30719 30742 3301
subst 9786 5 51 30743 9788
= 51 1
imp 16439 1265
spec 1267 17 3301
spec 30746 1 30747
mp 30733 30748 3301
subst 3264 1 51 30749 8087
refl 51
law 30751
subst 30745 51 1 30750 30752
subst 3264 51 5 30744 30753
mp 109 30741 30754
intro 30755
intro 30756
gen 30757
gen 30758
mp 30737 30738 30759
= 17 2873
imp 30761 89
imp 1987 30762
imp 30763 89
imp 30764 89
all 30765
imp 16356 1960
all 30767
all 30768
imp 30769 16372
imp 30770 89
imp 30771 89
imp 1095 30772
imp 30773 89
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
all 30778
imp 30779 89
imp 5850 2530
all 30781
all 30782
imp 30783 5866
imp 30784 89
imp 30785 89
imp 1095 30786
imp 30787 89
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
= 5 1822
imp 30795 89
imp 30794 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
imp 30780 30801
all 30210
spec 1353 132 3301
spec 30803 17 30804
spec 30802 5 30805
mp 30675 30806 3301
imp 22562 30762
imp 30808 89
imp 30809 89
all 30810
= 708 9150
imp 30812 89
all 30813
imp 30814 89
+ 9155 132
= 17 30816
imp 30817 89
all 30818
imp 30819 89
imp 30820 89
imp 30815 30821
imp 30822 89
imp 30823 89
imp 16359 30824
imp 30825 89
imp 30826 89
imp 1095 30827
imp 30828 89
imp 30829 89
all 30830
imp 30831 89
imp 30832 89
all 30833
imp 30834 89
= 174 1764
imp 30836 89
all 30837
imp 30838 89
imp 30839 1960
all 30840
all 30841
= 255 1031
imp 30843 89
all 30844
imp 30845 89
+ 1036 117
= 17 30847
imp 30848 89
all 30849
imp 30850 89
imp 30851 89
imp 30846 30852
imp 30853 89
imp 30854 89
imp 30842 30855
imp 30856 89
imp 30857 89
imp 1095 30858
imp 30859 89
imp 30860 89
all 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 2557 30796
imp 30867 89
imp 30868 89
all 30869
imp 30870 89
imp 30866 30871
spec 30803 117 30804
spec 30872 5 30873
mp 30835 30874 3301
= 12317 117
imp 30876 89
all 30877
imp 30878 89
= 133 9241
imp 30880 89
all 30881
imp 30882 89
= 5428 12011
imp 30884 89
all 30885
imp 30886 89
= 12321 5
imp 30888 89
all 30889
imp 30890 89
imp 30891 5432
imp 30887 30892
spec 5725 1222 5726
spec 30893 17 30894
= 117 1222
spec 29908 1222 29909
mp 30896 30897 3301
mp 30883 30895 30898
= 8375 117
imp 30900 89
all 30901
imp 30902 89
= 12317 1222
imp 30904 89
all 30905
imp 30906 89
= 12321 9241
imp 30908 89
all 30909
imp 30910 89
= 12317 5
imp 30912 89
all 30913
imp 30914 89
imp 30915 30891
imp 30911 30916
= 18015 17
imp 30918 89
all 30919
imp 30920 89
= 18015 5
imp 30922 89
all 30923
imp 30924 89
imp 113 30925
imp 30921 30926
all 30927
spec 130 1222 3301
spec 30928 2873 30929
spec 30917 17 30930
= 2409 260
imp 30932 89
all 30933
imp 30934 89
= 3082 5
imp 30936 89
all 30937
imp 30938 89
= 12321 69
imp 30940 89
all 30941
imp 30942 89
imp 30939 30943
imp 122 30944
= 5428 117
imp 30946 89
all 30947
imp 30948 89
= 29956 153
imp 30950 89
all 30951
imp 30952 89
imp 113 30953
imp 30949 30954
all 30955
all 30956
spec 162 5 3301
spec 30957 1 30958
spec 160 260 30959
spec 30945 283 30960
imp 30783 7060
imp 30962 89
imp 30963 89
imp 1095 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
imp 30969 89
all 30970
imp 30971 89
imp 20214 2790
imp 30973 89
imp 30974 89
imp 1095 30975
imp 30976 89
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
all 30981
imp 30982 89
imp 2557 126
imp 30983 30984
imp 15019 113
imp 21491 30986
all 30987
spec 30988 5 3301
spec 30985 1 30989
mp 30972 30990 3301
mp 22562 30991 3301
mp 113 30961 30992
mp 30935 30993 3301
mp 30907 30931 30994
= 2873 17
= 1222 1
imp 30997 30915
spec 115 2873 3301
spec 30998 17 30999
subst 16466 17 2873 3301 16596
mp 30996 31000 31001
mp 30903 30995 31002
mp 30879 30899 31003
intro 31004
mp 30761 3301 3301
intro 31006
intro 31007
mp 30808 3301 31008
intro 31009
dne 31010
mp 30761 31005 31011
intro 31012
mp 22562 3301 3301
intro 31014
intro 31015
mp 30808 3301 31016
intro 31017
dne 31018
mp 22562 31013 31019
intro 31020
mp 30809 31021 3301
mp 137 3301 31022
intro 31023
gen 31024
mp 30811 30875 31025
intro 31026
dne 31027
intro 31028
mp 30763 3301 31008
intro 31030
dne 31031
mp 30761 31029 31032
intro 31033
mp 1987 3301 3301
intro 31035
intro 31036
mp 30763 3301 31037
intro 31038
dne 31039
mp 1987 31034 31040
intro 31041
mp 30764 31042 3301
mp 122 3301 31043
intro 31044
gen 31045
mp 30766 30807 31046
intro 31047
dne 31048
intro 31049
intro 31050
gen 31051
gen 31052
intro 31053
gen 31054
mp 30695 30760 31055
intro 31056
gen 31057
gen 31058
mp 2031 30648 31059
intro 31060
* 707 17
+ 31062 1
= 31063 153
imp 31064 89
all 31065
imp 31066 89
= 2001 31062
imp 31068 89
all 31069
imp 31070 89
= 1424 2914
imp 31072 89
all 31073
imp 31074 89
+ 2914 1
= 31076 5
imp 31077 89
all 31078
imp 31079 89
= 1424 5
imp 31081 89
all 31082
imp 31083 89
imp 31080 31084
imp 31075 31085
s 10103
+ 31087 1
= 31088 17
imp 31089 89
all 31090
imp 31091 89
= 31088 5
imp 31093 89
all 31094
imp 31095 89
imp 113 31096
imp 31092 31097
all 31098
s 153
spec 130 31100 3301
spec 31099 30252 31101
spec 31086 70 31102
+ 151 51
+ 31104 1
= 31105 31062
imp 31106 89
all 31107
imp 31108 89
= 2001 31104
imp 31110 89
all 31111
imp 31112 89
+ 1422 51
= 1424 31114
imp 31115 89
all 31116
imp 31117 89
+ 31114 1
= 31119 5
imp 31120 89
all 31121
imp 31122 89
imp 31123 31084
imp 31118 31124
+ 153 51
spec 31099 31126 31101
spec 31125 30252 31127
= 31100 31126
= 2000 1
imp 31130 31084
spec 115 31100 3301
spec 31131 31126 31132
+ 51 2342
= 1 31104
= 31104 1
+ 2342 51
spec 26753 51 26754
= 31104 2267
refl 31126
law 31140
subst 31139 153 2342 10159 31141
subst 31136 31137 31134 31138 31142
subst 31135 31126 31134 31143 31141
s 2342
+ 2214 51
= 1 31146
= 31146 1
+ 2342 0
s 31149
+ 2214 0
s 31151
= 31152 198
add0 2342
law 31154
refl 31150
law 31156
subst 31153 31149 2342 31155 31157
addS 2342 0
law 31159
subst 31148 31150 31145 31158 31160
refl 31137
law 31162
subst 31147 31137 31145 31161 31163
= 2000 198
refl 31100
law 31166
subst 31165 153 2342 10159 31167
subst 31130 31145 31137 31164 31168
subst 31130 31137 31134 31138 31169
subst 31130 31134 31126 31144 31170
mp 31129 31133 31171
mp 31113 31128 31172
+ 151 17
+ 31174 1
= 31175 31062
imp 31176 89
all 31177
imp 31178 89
= 31105 31174
imp 31180 89
all 31181
imp 31182 89
+ 1422 117
= 31119 31184
imp 31185 89
all 31186
imp 31187 89
+ 31184 1
= 31189 5
imp 31190 89
all 31191
imp 31192 89
imp 31193 31123
imp 31188 31194
+ 10103 51
+ 31196 1
= 31197 17
imp 31198 89
all 31199
imp 31200 89
= 31197 5
imp 31202 89
all 31203
imp 31204 89
imp 113 31205
imp 31201 31206
all 31207
+ 153 5
spec 130 31126 3301
spec 31208 31209 31210
spec 31195 30252 31211
= 152 151
imp 31213 89
all 31214
imp 31215 89
= 10069 1422
imp 31217 89
all 31218
imp 31219 89
= 31119 12026
imp 31221 89
all 31222
imp 31223 89
imp 382 31224
imp 31220 31225
+ 10103 1
= 31227 10103
imp 31228 89
all 31229
imp 31230 89
+ 12030 1
+ 10103 5
= 31232 31233
imp 31234 89
all 31235
imp 31236 89
imp 113 31237
imp 31231 31238
all 31239
+ 12038 1
= 31241 117
imp 31242 89
all 31243
imp 31244 89
+ 12038 17
+ 31246 1
= 31247 140
imp 31248 89
all 31249
imp 31250 89
imp 113 31251
imp 31245 31252
all 31253
all 31254
spec 149 153 3301
spec 31255 153 31256
spec 31240 51 31257
spec 31226 5 31258
spec 97 153 3301
mp 31216 31259 31260
mp 378 31261 3301
mp 31183 31212 31262
= 31209 30252
= 31174 1
imp 31265 31193
spec 115 31209 3301
spec 31266 30252 31267
+ 5 2342
= 1 31062
= 31062 1
* 10309 5
* 10314 17
= 31273 1
+ 239 153
+ 11688 151
= 31276 1
+ 5 153
+ 17 151
= 31279 25
refl 31278
law 31281
subst 31280 153 2342 10159 31282
+ 1 151
= 31276 31284
refl 31275
law 31286
subst 31285 239 5 23259 31287
subst 31277 31278 31269 31283 31288
spec 10564 5 10570
subst 31274 31275 31269 31289 31290
= 31062 10210
= 707 1
= 1 8647
= 8647 1
= 27980 198
add0 117
law 31297
refl 11223
law 31299
subst 31296 8083 117 31298 31300
addS 117 0
law 31302
subst 31295 11223 254 31301 31303
refl 2420
law 31305
subst 31294 2420 254 31304 31306
subst 31293 2420 10309 10369 31307
refl 30252
law 31309
subst 31292 254 10309 31308 31310
subst 31271 31272 31269 31291 31311
subst 31270 30252 31269 31312 31310
+ 2342 5
spec 26753 5 26754
= 31174 42
refl 31209
law 31317
subst 31316 153 2342 10159 31318
subst 31265 31314 31269 31315 31319
subst 31265 31269 30252 31313 31320
mp 31264 31268 31321
mp 31179 31263 31322
mp 31109 31173 31323
mp 31071 31103 31324
= 31076 2248
imp 31326 89
all 31327
imp 31328 89
imp 126 31329
imp 2035 31330
* 938 17
+ 31332 1
= 31333 2090
imp 31334 89
all 31335
imp 31336 89
imp 113 31337
imp 24432 31338
all 31339
* 940 17
+ 31341 1
= 31342 153
imp 31343 89
all 31344
imp 31345 89
imp 113 31346
imp 24445 31347
all 31348
all 31349
spec 162 254 3301
spec 31350 17 31351
spec 31340 5 31352
spec 31331 1 31353
mp 1999 31354 3301
mp 113 31355 3301
mp 31067 31325 31356
intro 31357
intro 31358
intro 31359
gen 31360
gen 31361
gen 31362
gen 31363
mp 2012 31061 31364
intro 31365
imp 24600 16332
imp 31367 89
imp 31368 89
imp 253 31369
imp 31370 89
imp 31371 89
imp 237 31372
imp 31373 89
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
all 31381
imp 31382 89
imp 31383 89
all 31384
imp 31385 89
imp 30780 417
imp 31386 31387
all 31388
all 31389
all 31390
imp 1992 31391
all 31392
imp 9712 16405
imp 31394 89
imp 31395 89
imp 253 31396
imp 31397 89
imp 31398 89
imp 237 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
all 31405
imp 31406 89
imp 31407 89
all 31408
imp 31409 89
imp 31410 89
all 31411
imp 31412 89
imp 16636 417
imp 31413 31414
all 31415
all 31416
all 31417
ind 1992
spec 115 1 3301
spec 114 17 31420
imp 9765 16487
imp 31422 89
imp 31423 89
imp 253 31424
imp 31425 89
imp 31426 89
imp 237 31427
imp 31428 89
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 31438 89
all 31439
imp 31440 89
imp 31441 16510
spec 26939 17 26987
spec 31442 5 31443
mp 31413 31444 3301
mp 16468 31445 16591
intro 31446
dne 31447
subst 16466 17 51 31448 16596
imp 1099 1960
all 31450
all 31451
imp 31452 1253
imp 31453 89
imp 31454 89
imp 1095 31455
imp 31456 89
imp 31457 89
all 31458
imp 31459 89
imp 31460 89
all 31461
imp 31462 89
imp 31463 1265
spec 1267 132 3301
spec 31464 1 31465
mp 16636 31466 3301
subst 109 51 17 31449 31467
mp 9786 31421 31468
intro 31469
intro 31470
gen 31471
gen 31472
gen 31473
mp 31418 31419 31474
= 117 8655
imp 31476 89
imp 24648 31477
imp 31478 89
imp 31479 89
imp 24647 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
all 31486
imp 24666 16906
imp 31488 89
imp 31489 89
imp 253 31490
imp 31491 89
imp 31492 89
imp 237 31493
imp 31494 89
imp 31495 89
all 31496
imp 31497 89
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
all 31505
imp 31506 89
= 283 8685
imp 31508 24728
imp 31509 89
imp 31510 89
imp 24725 31511
imp 31512 89
imp 31513 89
all 31514
imp 31515 89
imp 31516 89
all 31517
imp 31518 89
imp 31507 31519
imp 16994 3139
all 31521
all 31522
all 31523
imp 31524 17033
imp 31525 89
imp 31526 89
imp 253 31527
imp 31528 89
imp 31529 89
imp 237 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
all 31539
imp 31540 89
imp 31541 89
all 31542
imp 31543 89
imp 15038 8975
all 31545
all 31546
all 31547
imp 31548 17081
imp 31549 89
imp 31550 89
imp 253 31551
imp 31552 89
imp 31553 89
imp 237 31554
imp 31555 89
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
all 31560
imp 31561 89
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 31568 24793
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 31573 89
all 31574
imp 31575 89
imp 31544 31576
all 31577
spec 27171 117 27276
spec 31578 17 31579
spec 31520 5 31580
mp 31386 31581 3301
= 25 132
imp 31583 89
all 31584
imp 31585 89
imp 21467 15008
imp 31587 89
imp 31588 89
imp 1095 31589
imp 31590 89
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
all 31595
imp 31596 89
= 117 8687
imp 31598 89
imp 31597 31599
imp 31600 89
imp 31601 89
all 31602
imp 17320 14992
all 31604
all 31605
imp 31606 17336
imp 31607 89
imp 31608 89
imp 1095 31609
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
all 31615
imp 31616 89
imp 17351 15115
all 31618
all 31619
imp 31620 17367
imp 31621 89
imp 31622 89
imp 1095 31623
imp 31624 89
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
all 31629
imp 31630 89
imp 21524 17416
imp 31632 89
imp 31633 89
all 31634
imp 31635 89
imp 31631 31636
imp 1170 15239
all 31638
all 31639
imp 31640 1281
imp 31641 89
imp 31642 89
imp 1095 31643
imp 31644 89
imp 31645 89
all 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
imp 30525 1331
imp 31652 89
imp 31653 89
imp 1095 31654
imp 31655 89
imp 31656 89
all 31657
imp 31658 89
imp 31659 89
all 31660
imp 31661 89
= 5 17105
imp 31663 89
imp 31662 31664
imp 31665 89
imp 31666 89
all 31667
imp 31668 89
imp 31651 31669
all 31670
spec 1353 267 3301
spec 31671 283 31672
spec 31637 17 31673
mp 31617 31674 3301
= 133 260
imp 31676 89
all 31677
imp 31678 89
= 17850 260
imp 31680 89
all 31681
imp 31682 89
= 133 316
imp 31684 89
all 31685
imp 31686 89
= 5428 17725
imp 31688 89
all 31689
imp 31690 89
+ 17725 1
= 31692 5
imp 31693 89
all 31694
imp 31695 89
imp 31696 5432
imp 31691 31697
spec 5725 8687 5726
spec 31698 283 31699
spec 29908 8687 29909
mp 31598 31701 3301
mp 31687 31700 31702
+ 18222 4407
+ 31704 1
= 31705 260
imp 31706 89
all 31707
imp 31708 89
= 17850 31704
imp 31710 89
all 31711
imp 31712 89
= 31692 27393
imp 31714 89
all 31715
imp 31716 89
+ 27393 1
= 31718 5
imp 31719 89
all 31720
imp 31721 89
imp 31722 31696
imp 31717 31723
= 18491 17
imp 31725 89
all 31726
imp 31727 89
= 18491 5
imp 31729 89
all 31730
imp 31731 89
imp 113 31732
imp 31728 31733
all 31734
+ 12964 3199
spec 130 8687 3301
spec 31735 31736 31737
spec 31724 283 31738
= 18778 31704
imp 31740 89
all 31741
imp 31742 89
= 17850 18222
imp 31744 89
all 31745
imp 31746 89
= 31692 18838
imp 31748 89
all 31749
imp 31750 89
= 18840 5
imp 31752 89
all 31753
imp 31754 89
imp 31755 31696
imp 31751 31756
spec 31735 12964 31737
spec 31757 31736 31758
= 20341 293
imp 31760 89
all 31761
imp 31762 89
= 31692 2248
imp 31764 89
all 31765
imp 31766 89
imp 20407 31767
imp 31586 31768
= 14649 2090
imp 31770 89
all 31771
imp 31772 89
imp 113 31773
imp 21216 31774
all 31775
spec 161 17 14657
spec 31776 295 31777
spec 31769 295 31778
imp 24705 17467
imp 31780 89
imp 31781 89
imp 253 31782
imp 31783 89
imp 31784 89
imp 237 31785
imp 31786 89
imp 31787 89
all 31788
imp 31789 89
imp 31790 89
all 31791
imp 31792 89
imp 31793 89
all 31794
imp 31795 89
imp 31796 89
all 31797
imp 31798 89
imp 31548 17515
imp 31800 89
imp 31801 89
imp 253 31802
imp 31803 89
imp 31804 89
imp 237 31805
imp 31806 89
imp 31807 89
all 31808
imp 31809 89
imp 31810 89
all 31811
imp 31812 89
imp 31813 89
all 31814
imp 31815 89
imp 31816 89
all 31817
imp 31818 89
imp 21524 515
imp 31819 31820
imp 15162 4183
all 31822
all 31823
all 31824
imp 31825 17562
imp 31826 89
imp 31827 89
imp 253 31828
imp 31829 89
imp 31830 89
imp 237 31831
imp 31832 89
imp 31833 89
all 31834
imp 31835 89
imp 31836 89
all 31837
imp 31838 89
imp 31839 89
all 31840
imp 31841 89
imp 31842 89
all 31843
imp 31844 89
imp 21570 20419
imp 31845 31846
all 31847
imp 17595 4289
all 31849
all 31850
all 31851
imp 31852 17630
imp 31853 89
imp 31854 89
imp 253 31855
imp 31856 89
imp 31857 89
imp 237 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
all 31867
imp 31868 89
imp 31869 89
all 31870
imp 31871 89
imp 17654 21343
all 31873
all 31874
imp 31875 17670
imp 31876 89
imp 31877 89
imp 1095 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 31883 89
all 31884
imp 31885 89
imp 31886 417
imp 31872 31887
all 31888
all 31889
spec 31890 17 3301
spec 31848 5 31891
spec 31821 1 31892
mp 31799 31893 3301
mp 31597 31894 3301
mp 417 31779 31895
spec 97 295 3301
mp 31763 31896 31897
mp 31747 31759 31898
= 31736 31736
spec 31741 3199 3301
refl 31736
law 31902
mp 31900 31901 31903
intro 31904
mp 31743 31899 31905
mp 31713 31739 31906
= 31736 283
= 31704 1
imp 31909 31722
spec 115 31736 3301
spec 31910 283 31911
subst 11582 283 31736 3301 11832
mp 31908 31912 31913
mp 31709 31907 31914
mp 31683 31703 31915
intro 31916
mp 31598 3301 3301
intro 31918
intro 31919
mp 31600 3301 31920
intro 31921
dne 31922
mp 31598 31917 31923
intro 31924
mp 31597 3301 3301
intro 31926
intro 31927
mp 31600 3301 31928
intro 31929
dne 31930
mp 31597 31925 31931
intro 31932
mp 31601 31933 3301
mp 31679 3301 31934
intro 31935
gen 31936
mp 31603 31675 31937
intro 31938
dne 31939
intro 31940
mp 31476 3301 3301
intro 31942
intro 31943
mp 31478 3301 31944
intro 31945
dne 31946
mp 31476 31941 31947
intro 31948
mp 24648 3301 3301
intro 31950
intro 31951
mp 31478 3301 31952
intro 31953
dne 31954
mp 24648 31949 31955
intro 31956
mp 31479 3301 3301
intro 31958
intro 31959
mp 31481 3301 31960
intro 31961
dne 31962
mp 31479 31957 31963
intro 31964
mp 24647 3301 3301
intro 31966
intro 31967
mp 31481 3301 31968
intro 31969
dne 31970
mp 24647 31965 31971
intro 31972
mp 31482 31973 3301
mp 21216 3301 31974
intro 31975
gen 31976
mp 31484 3301 31977
intro 31978
dne 31979
mp 31586 3301 31980
intro 31981
gen 31982
mp 31487 31582 31983
intro 31984
dne 31985
intro 31986
intro 31987
gen 31988
gen 31989
gen 31990
intro 31991
gen 31992
mp 31393 31475 31993
gen 31994
gen 31995
mp 1995 31366 31996
intro 31997
imp 31487 89
= 132 8688
imp 32000 89
imp 31508 32001
imp 32002 89
imp 32003 89
imp 24725 32004
imp 32005 89
imp 32006 89
all 32007
imp 32008 89
imp 32009 89
all 32010
imp 32011 89
= 260 16975
= 283 8714
imp 32014 89
imp 32013 32015
imp 32016 89
imp 32017 89
imp 31568 32018
imp 32019 89
imp 32020 89
all 32021
imp 32022 89
imp 32023 89
all 32024
imp 32025 89
imp 31825 22002
imp 32027 89
imp 32028 89
imp 253 32029
imp 32030 89
imp 32031 89
imp 237 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
imp 32037 89
all 32038
imp 32039 89
imp 32040 89
all 32041
imp 32042 89
imp 32043 89
all 32044
imp 32045 89
= 267 17103
= 260 17106
imp 32048 89
imp 32047 32049
imp 32050 89
imp 32051 89
imp 32046 32052
imp 32053 89
imp 32054 89
all 32055
imp 32056 89
imp 32057 89
all 32058
imp 32059 89
* 1890 132
s 32061
= 7 32062
imp 32063 89
all 32064
imp 32065 89
* 1 32062
+ 32067 5
= 283 32068
imp 32069 89
all 32070
imp 32071 89
imp 32072 89
imp 32066 32073
imp 32074 89
imp 32075 89
all 32076
= 7 532
imp 32078 89
all 32079
imp 32080 89
* 1 532
+ 32082 5
= 260 32083
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
imp 32081 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
= 267 470
imp 32094 89
all 32095
imp 32096 89
imp 32097 89
imp 459 32098
imp 32099 89
imp 32100 89
all 32101
imp 32102 89
all 32103
spec 487 117 3301
spec 32104 17 32105
spec 32093 260 32106
= 939 17601
imp 32108 89
all 32109
imp 32110 89
+ 17606 260
= 132 32112
imp 32113 89
all 32114
imp 32115 89
imp 32116 89
imp 32111 32117
imp 32118 89
= 956 3238
imp 32120 89
all 32121
imp 32122 89
+ 3243 283
= 17 32124
imp 32125 89
all 32126
imp 32127 89
imp 32128 89
imp 32123 32129
imp 32130 89
imp 32131 89
imp 32119 32132
imp 32133 89
imp 32134 89
imp 31852 32135
imp 32136 89
imp 32137 89
imp 253 32138
imp 32139 89
imp 32140 89
imp 237 32141
imp 32142 89
imp 32143 89
all 32144
imp 32145 89
imp 32146 89
all 32147
imp 32148 89
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
all 32153
imp 32154 89
= 295 17166
= 267 17169
imp 32157 89
imp 32156 32158
imp 32159 89
imp 32160 89
imp 32155 32161
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
imp 32166 89
all 32167
imp 32168 89
= 7 1766
imp 32170 89
all 32171
imp 32172 89
+ 1771 5
= 132 32174
imp 32175 89
all 32176
imp 32177 89
imp 32178 89
imp 32173 32179
imp 32180 89
imp 32181 89
all 32182
imp 878 89
all 32184
imp 32185 89
= 260 470
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
imp 459 32191
imp 32192 89
imp 32193 89
all 32194
imp 32195 89
all 32196
spec 487 17 3301
spec 32197 5 32198
spec 32186 267 32199
= 255 3317
imp 32201 89
all 32202
imp 32203 89
imp 32204 4464
all 32205
all 32206
all 32207
* 4820 117
s 32209
= 939 32210
imp 32211 89
all 32212
imp 32213 89
* 1 32210
+ 32215 260
= 132 32216
imp 32217 89
all 32218
imp 32219 89
imp 32220 89
imp 32214 32221
imp 32222 89
* 4820 5
s 32224
= 956 32225
imp 32226 89
all 32227
imp 32228 89
* 1 32225
+ 32230 283
= 17 32231
imp 32232 89
all 32233
imp 32234 89
imp 32235 89
imp 32229 32236
imp 32237 89
imp 32238 89
imp 32223 32239
imp 32240 89
imp 32241 89
imp 32208 32242
imp 32243 89
imp 32244 89
imp 253 32245
imp 32246 89
imp 32247 89
imp 237 32248
imp 32249 89
imp 32250 89
all 32251
imp 32252 89
imp 32253 89
all 32254
imp 32255 89
imp 32256 89
all 32257
imp 32258 89
imp 32259 89
all 32260
imp 32261 89
+ 913 3854
= 293 32263
= 295 17275
imp 32265 89
imp 32264 32266
imp 32267 89
imp 32268 89
imp 32262 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 32274 89
all 32275
imp 32276 89
imp 17614 32132
imp 32278 89
imp 32279 89
imp 31852 32280
imp 32281 89
imp 32282 89
imp 253 32283
imp 32284 89
imp 32285 89
imp 237 32286
imp 32287 89
imp 32288 89
all 32289
imp 32290 89
imp 32291 89
all 32292
imp 32293 89
imp 32294 89
all 32295
imp 32296 89
imp 32297 89
all 32298
imp 32299 89
+ 1570 3844
= 295 32301
+ 17 17168
= 267 32303
imp 32304 89
imp 32302 32305
imp 32306 89
imp 32307 89
imp 32300 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
spec 32275 5 3301
spec 32311 1 3301
= 293 230
imp 32316 89
all 32317
imp 32318 89
imp 32319 89
imp 228 32320
imp 32321 89
= 894 269
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
imp 266 32327
imp 32328 89
= 894 8948
imp 32330 89
all 32331
imp 32332 89
imp 32333 89
imp 8947 32334
imp 32335 89
imp 32336 8971
imp 32337 89
imp 292 32338
imp 32329 32339
imp 15038 32340
all 32341
all 32342
all 32343
= 956 15044
imp 32345 89
all 32346
imp 32347 89
+ 15049 283
= 293 32349
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
imp 32348 32354
imp 32355 89
imp 32356 21545
imp 32357 89
imp 32358 89
imp 32344 32359
imp 32360 89
imp 32361 89
imp 253 32362
imp 32363 89
imp 32364 89
imp 32322 32365
imp 32366 89
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
all 32371
imp 32372 89
imp 32373 89
all 32374
imp 32375 89
spec 32044 283 3301
* 51 267
s 32378
= 222 32379
imp 32380 89
all 32381
imp 32382 89
* 1 32379
+ 32384 51
= 295 32385
imp 32386 89
all 32387
imp 32388 89
imp 32389 89
imp 32383 32390
imp 32391 89
* 254 889
s 32393
= 174 32394
imp 32395 89
all 32396
imp 32397 89
* 1 32394
+ 32399 17
= 896 32400
imp 32401 89
all 32402
imp 32403 89
imp 32404 89
imp 32398 32405
imp 32406 89
* 300 889
s 32408
= 2684 32409
imp 32410 89
all 32411
imp 32412 89
* 1 32409
+ 32414 2682
= 896 32415
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
imp 32413 32420
imp 32421 89
imp 32422 2713
imp 32423 89
imp 292 32424
imp 32407 32425
imp 14919 32426
all 32427
all 32428
all 32429
* 3578 267
s 32431
= 708 32432
imp 32433 89
all 32434
imp 32435 89
* 1 32432
+ 32437 132
= 295 32438
imp 32439 89
all 32440
imp 32441 89
imp 32442 89
imp 32436 32443
imp 32444 89
imp 32445 15255
imp 32446 89
imp 32447 89
imp 32430 32448
imp 32449 89
imp 32450 89
imp 253 32451
imp 32452 89
imp 32453 89
imp 32392 32454
imp 32455 89
imp 32456 89
all 32457
imp 32458 89
imp 32459 89
all 32460
imp 32461 89
spec 32374 132 3301
s 16742
= 222 32464
imp 32465 89
all 32466
imp 32467 89
* 1 32464
+ 32469 51
= 267 32470
imp 32471 89
all 32472
imp 32473 89
imp 32474 89
imp 32468 32475
imp 32476 89
= 283 246
imp 32478 89
all 32479
imp 32480 89
imp 32481 89
imp 244 32482
imp 32483 89
* 254 293
s 32485
= 174 32486
imp 32487 89
all 32488
imp 32489 89
* 1 32486
+ 32491 17
= 889 32492
imp 32493 89
all 32494
imp 32495 89
imp 32496 89
imp 32490 32497
imp 32498 89
= 295 285
imp 32500 89
all 32501
imp 32502 89
imp 32503 89
imp 282 32504
imp 32505 89
* 300 293
s 32507
= 3106 32508
imp 32509 89
all 32510
imp 32511 89
* 1 32508
+ 32513 3104
= 889 32514
imp 32515 89
all 32516
imp 32517 89
imp 32518 89
imp 32512 32519
imp 32520 89
= 295 3127
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 3126 32526
imp 32527 89
imp 32528 89
imp 32521 32529
imp 32530 89
imp 32506 32531
imp 32499 32532
imp 2677 32533
all 32534
all 32535
all 32536
* 996 260
s 32538
= 255 32539
imp 32540 89
all 32541
imp 32542 89
* 1 32539
+ 32544 117
= 267 32545
imp 32546 89
all 32547
imp 32548 89
imp 32549 89
imp 32543 32550
imp 32551 89
= 174 2740
imp 32553 89
all 32554
imp 32555 89
+ 2745 17
= 283 32557
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
imp 32556 32562
imp 32563 89
imp 32564 89
imp 32552 32565
imp 32566 89
imp 32567 89
imp 32537 32568
imp 32569 89
imp 32570 89
imp 32484 32571
imp 32572 89
imp 32573 89
imp 32477 32574
imp 32575 89
imp 32576 89
all 32577
imp 32578 89
spec 32460 117 3301
s 12178
= 222 32581
imp 32582 89
all 32583
imp 32584 89
* 1 32581
+ 32586 51
= 260 32587
imp 32588 89
all 32589
imp 32590 89
imp 32591 89
imp 32585 32592
imp 32593 89
= 238 224
imp 32595 89
all 32596
imp 32597 89
+ 229 0
= 132 32599
imp 32600 89
all 32601
imp 32602 89
imp 32603 89
imp 32598 32604
imp 32605 89
* 254 295
s 32607
= 174 32608
imp 32609 89
all 32610
imp 32611 89
* 1 32608
+ 32613 17
= 293 32614
imp 32615 89
all 32616
imp 32617 89
imp 32618 89
imp 32612 32619
imp 32620 89
= 7 262
imp 32622 89
all 32623
imp 32624 89
+ 268 5
= 267 32626
imp 32627 89
all 32628
imp 32629 89
imp 32630 89
imp 32625 32631
imp 32632 89
* 300 295
s 32634
= 1726 32635
imp 32636 89
all 32637
imp 32638 89
* 1 32635
+ 32640 1724
= 293 32641
imp 32642 89
all 32643
imp 32644 89
imp 32645 89
imp 32639 32646
imp 32647 89
= 1742 302
imp 32649 89
all 32650
imp 32651 89
+ 307 1740
= 267 32653
imp 32654 89
all 32655
imp 32656 89
imp 32657 89
imp 32652 32658
imp 32659 89
imp 32660 89
imp 32648 32661
imp 32662 89
imp 32633 32663
imp 32621 32664
imp 1719 32665
all 32666
all 32667
all 32668
* 1764 283
s 32670
= 174 32671
imp 32672 89
all 32673
imp 32674 89
* 1 32671
+ 32676 17
= 260 32677
imp 32678 89
all 32679
imp 32680 89
imp 32681 89
imp 32675 32682
imp 32683 89
imp 32684 32182
imp 32685 89
imp 32686 89
imp 32669 32687
imp 32688 89
imp 32689 89
imp 32606 32690
imp 32691 89
imp 32692 89
imp 32594 32693
imp 32694 89
spec 32577 17 3301
mp 32594 3301 3301
mp 32606 3301 3301
= 708 3359
imp 32699 89
all 32700
imp 32701 89
* 707 293
s 32703
= 255 32704
imp 32705 89
all 32706
imp 32707 89
* 1 32704
+ 32709 117
= 889 32710
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
imp 32708 32715
imp 32716 89
* 707 267
s 32718
= 7 32719
imp 32720 89
all 32721
imp 32722 89
* 1 32719
+ 32724 5
= 295 32725
imp 32726 89
all 32727
imp 32728 89
imp 32729 89
imp 32723 32730
imp 32731 89
* 117 2680
+ 32733 3103
s 32734
+ 32735 1
* 1177 293
s 32737
= 32736 32738
imp 32739 89
all 32740
imp 32741 89
* 1 32738
+ 32743 32734
= 889 32744
imp 32745 89
all 32746
imp 32747 89
imp 32748 89
imp 32742 32749
imp 32750 89
+ 117 3119
s 32752
+ 32753 1
* 1177 267
s 32755
= 32754 32756
imp 32757 89
all 32758
imp 32759 89
* 1 32756
+ 32761 32752
= 295 32762
imp 32763 89
all 32764
imp 32765 89
imp 32766 89
imp 32760 32767
imp 32768 89
imp 32769 89
imp 32751 32770
imp 32771 89
imp 32732 32772
imp 32717 32773
imp 32702 32774
= 956 3236
imp 32776 89
all 32777
imp 32778 89
* 709 889
s 32780
= 174 32781
imp 32782 89
all 32783
imp 32784 89
* 1 32781
+ 32786 17
= 896 32787
imp 32788 89
all 32789
imp 32790 89
imp 32791 89
imp 32785 32792
imp 32793 89
* 709 295
s 32795
= 7 32796
imp 32797 89
all 32798
imp 32799 89
* 1 32796
+ 32801 5
= 293 32802
imp 32803 89
all 32804
imp 32805 89
imp 32806 89
imp 32800 32807
imp 32808 89
* 9069 889
s 32810
= 2684 32811
imp 32812 89
all 32813
imp 32814 89
* 1 32811
+ 32816 2682
= 896 32817
imp 32818 89
all 32819
imp 32820 89
imp 32821 89
imp 32815 32822
imp 32823 89
* 9069 295
s 32825
= 2700 32826
imp 32827 89
all 32828
imp 32829 89
* 1 32826
+ 32831 2698
= 293 32832
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
imp 32830 32837
imp 32838 89
imp 32839 89
imp 32824 32840
imp 32841 89
imp 32809 32842
imp 32794 32843
imp 32779 32844
all 32845
= 255 4820
imp 32847 89
all 32848
imp 32849 89
* 254 896
s 32851
= 174 32852
imp 32853 89
all 32854
imp 32855 89
* 1 32852
+ 32857 17
= 894 32858
imp 32859 89
all 32860
imp 32861 89
imp 32862 89
imp 32856 32863
imp 32864 89
= 7 32486
imp 32866 89
all 32867
imp 32868 89
+ 32491 5
= 889 32870
imp 32871 89
all 32872
imp 32873 89
imp 32874 89
imp 32869 32875
imp 32876 89
* 300 896
s 32878
= 8943 32879
imp 32880 89
all 32881
imp 32882 89
* 1 32879
+ 32884 8941
= 894 32885
imp 32886 89
all 32887
imp 32888 89
imp 32889 89
imp 32883 32890
imp 32891 89
= 8958 32508
imp 32893 89
all 32894
imp 32895 89
+ 32513 8956
= 889 32897
imp 32898 89
all 32899
imp 32900 89
imp 32901 89
imp 32896 32902
imp 32903 89
imp 32904 89
imp 32892 32905
imp 32906 89
imp 32877 32907
imp 32865 32908
imp 32850 32909
all 32910
all 32911
spec 32912 17 3301
spec 32846 5 32913
spec 32775 1 32914
= 3056 2422
imp 32916 89
all 32917
imp 32918 89
= 708 1722
imp 32920 89
all 32921
imp 32922 89
= 3051 5
imp 32924 89
all 32925
imp 32926 89
imp 32927 5738
imp 32923 32928
spec 21442 896 21443
spec 32929 3578 32930
mp 1719 32931 3301
spec 107 896 3301
mp 32919 32932 32933
mp 16867 32915 32934
mp 32621 32935 3301
mp 32633 32936 3301
intro 32937
intro 32938
intro 32939
gen 32940
gen 32941
gen 32942
mp 32669 3301 32943
mp 32684 3301 3301
mp 32181 32945 3301
intro 32946
mp 32686 32944 32947
intro 32948
mp 32689 32698 32949
intro 32950
mp 32692 32697 32951
intro 32952
mp 32695 32696 32953
intro 32954
mp 32579 32580 32955
intro 32956
mp 32462 32463 32957
intro 32958
mp 32376 32377 32959
intro 32960
mp 32046 3301 32961
* 16872 283
s 32963
= 1574 32964
imp 32965 89
all 32966
imp 32967 89
* 1 32964
+ 32969 1572
= 260 32970
imp 32971 89
all 32972
imp 32973 89
imp 32974 89
imp 32968 32975
imp 32976 89
= 2738 32964
imp 32978 89
all 32979
imp 32980 89
+ 32969 295
= 260 32982
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 32981 32987
imp 32988 89
* 16999 260
s 32990
= 2722 32991
imp 32992 89
all 32993
imp 32994 89
* 1 32991
+ 32996 293
= 267 32997
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
imp 32995 33002
imp 33003 89
= 7 32991
imp 33005 89
all 33006
imp 33007 89
+ 32996 5
= 267 33009
imp 33010 89
all 33011
imp 33012 89
imp 33013 89
imp 33008 33014
imp 33015 89
= 295 1
imp 33016 33017
imp 33004 33018
s 3578
* 33020 267
s 33021
= 174 33022
imp 33023 89
all 33024
imp 33025 89
* 1 33022
+ 33027 17
= 295 33028
imp 33029 89
all 33030
imp 33031 89
imp 33032 89
imp 33026 33033
imp 33034 89
= 7 33022
imp 33036 89
all 33037
imp 33038 89
+ 33027 5
= 295 33040
imp 33041 89
all 33042
imp 33043 89
imp 33044 89
imp 33039 33045
imp 33046 89
imp 33047 109
imp 33035 33048
all 33049
= 7 32608
imp 33051 89
all 33052
imp 33053 89
+ 32613 5
= 293 33055
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
imp 33054 33060
imp 33061 89
imp 33062 109
imp 32621 33063
all 33064
all 33065
= 889 610
imp 33067 89
all 33068
imp 33069 89
imp 33070 89
imp 609 33071
imp 33072 89
= 889 285
imp 33074 89
all 33075
imp 33076 89
imp 33077 89
imp 282 33078
imp 33079 89
imp 33080 109
imp 33073 33081
all 33082
all 33083
all 33084
spec 764 283 3301
spec 33085 132 33086
spec 33066 1890 33087
spec 33050 267 33088
spec 33019 17103 33089
mp 32989 33090 3301
= 1590 16874
imp 33092 89
all 33093
imp 33094 89
+ 16879 1588
= 132 33096
imp 33097 89
all 33098
imp 33099 89
imp 33100 89
imp 33095 33101
imp 33102 89
imp 33103 89
imp 32977 33104
= 2722 1764
imp 33106 89
all 33107
imp 33108 89
= 4204 996
imp 33110 89
all 33111
imp 33112 89
* 996 132
s 33114
= 7 33115
imp 33116 89
all 33117
imp 33118 89
* 1 33115
+ 33120 5
= 283 33121
imp 33122 89
all 33123
imp 33124 89
imp 33125 89
imp 33119 33126
imp 33127 89
* 117 894
+ 33129 897
s 33130
+ 33131 1
= 33132 32991
imp 33133 89
all 33134
imp 33135 89
+ 32996 33130
= 267 33137
imp 33138 89
all 33139
imp 33140 89
imp 33141 89
imp 33136 33142
imp 33143 89
+ 117 913
s 33145
+ 33146 1
* 16999 132
s 33148
= 33147 33149
imp 33150 89
all 33151
imp 33152 89
* 1 33149
+ 33154 33145
= 283 33155
imp 33156 89
all 33157
imp 33158 89
imp 33159 89
imp 33153 33160
imp 33161 89
imp 33162 89
imp 33144 33163
imp 33164 89
imp 33128 33165
imp 32552 33166
imp 33113 33167
= 4188 3578
imp 33169 89
all 33170
imp 33171 89
= 174 32432
imp 33173 89
all 33174
imp 33175 89
+ 32437 17
= 295 33177
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
imp 33176 33182
imp 33183 89
* 3578 283
s 33185
= 7 33186
imp 33187 89
all 33188
imp 33189 89
* 1 33186
+ 33191 5
= 260 33192
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
imp 33190 33197
imp 33198 89
= 1851 33022
imp 33200 89
all 33201
imp 33202 89
+ 33027 1849
= 295 33204
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
imp 33203 33209
imp 33210 89
* 33020 283
s 33212
= 1867 33213
imp 33214 89
all 33215
imp 33216 89
* 1 33213
+ 33218 1865
= 260 33219
imp 33220 89
all 33221
imp 33222 89
imp 33223 89
imp 33217 33224
imp 33225 89
imp 33226 89
imp 33211 33227
imp 33228 89
imp 33199 33229
imp 33184 33230
imp 33172 33231
all 33232
imp 16867 32665
all 33234
all 33235
spec 33236 295 3301
spec 33233 5 33237
spec 33168 1 33238
spec 97 1890 3301
mp 33109 33239 33240
mp 32684 33241 3301
mp 32181 33242 3301
mp 32977 3301 3301
intro 33244
intro 33245
mp 33105 33243 33246
intro 33247
dne 33248
mp 32977 33091 33249
mp 32047 3301 33250
= 1889 16874
imp 33252 89
all 33253
imp 33254 89
+ 16879 267
= 132 33256
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 33255 33261
imp 33262 89
= 2738 33149
imp 33264 89
all 33265
imp 33266 89
+ 33154 295
= 283 33268
imp 33269 89
all 33270
imp 33271 89
imp 33272 89
imp 33267 33273
imp 33274 89
= 7 33149
imp 33276 89
all 33277
imp 33278 89
+ 33154 5
= 283 33280
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 33279 33285
imp 33286 89
= 267 1
imp 33287 33288
imp 33275 33289
= 174 33213
imp 33291 89
all 33292
imp 33293 89
+ 33218 17
= 260 33295
imp 33296 89
all 33297
imp 33298 89
imp 33299 89
imp 33294 33300
imp 33301 89
= 7 33213
imp 33303 89
all 33304
imp 33305 89
+ 33218 5
= 260 33307
imp 33308 89
all 33309
imp 33310 89
imp 33311 89
imp 33306 33312
imp 33313 89
imp 33314 109
imp 33302 33315
all 33316
imp 32633 109
imp 276 33318
all 33319
all 33320
= 295 610
imp 33322 89
all 33323
imp 33324 89
imp 33325 89
imp 609 33326
imp 33327 89
imp 32506 109
imp 33328 33329
all 33330
all 33331
all 33332
spec 764 117 3301
spec 33333 17 33334
spec 33321 1890 33335
spec 33317 260 33336
spec 33290 17106 33337
mp 33263 33338 3301
mp 33103 3301 3301
intro 33340
intro 33341
mp 33105 33243 33342
intro 33343
dne 33344
mp 33103 33339 33345
mp 32048 33251 33346
intro 33347
mp 32051 32962 33348
intro 33349
mp 32054 32315 33350
intro 33351
mp 32313 32314 33352
intro 33353
mp 32277 3301 33354
intro 33355
gen 33356
mp 32183 32200 33357
intro 33358
dne 33359
mp 32169 3301 33360
intro 33361
gen 33362
mp 32077 32107 33363
intro 33364
dne 33365
intro 33366
mp 1691 3301 3301
intro 33368
intro 33369
mp 1693 3301 33370
intro 33371
dne 33372
mp 1691 33367 33373
intro 33374
mp 1679 3301 3301
intro 33376
intro 33377
mp 1693 3301 33378
intro 33379
dne 33380
mp 1679 33375 33381
intro 33382
mp 1694 3301 3301
intro 33384
intro 33385
mp 1696 3301 33386
intro 33387
dne 33388
mp 1694 33383 33389
intro 33390
mp 1004 3301 3301
intro 33392
intro 33393
mp 1696 3301 33394
intro 33395
dne 33396
mp 1004 33391 33397
intro 33398
mp 1697 3301 3301
intro 33400
intro 33401
mp 1699 3301 33402
intro 33403
dne 33404
mp 1697 33399 33405
intro 33406
mp 253 3301 3301
intro 33408
intro 33409
mp 1699 3301 33410
intro 33411
dne 33412
mp 253 33407 33413
intro 33414
mp 1700 3301 3301
intro 33416
intro 33417
mp 1702 3301 33418
intro 33419
dne 33420
mp 1700 33415 33421
intro 33422
mp 237 3301 3301
intro 33424
intro 33425
mp 1702 3301 33426
intro 33427
dne 33428
mp 237 33423 33429
intro 33430
mp 1703 33431 3301
mp 32060 3301 33432
intro 33433
gen 33434
mp 1705 3301 33435
intro 33436
dne 33437
mp 32026 3301 33438
intro 33439
gen 33440
mp 1708 3301 33441
intro 33442
dne 33443
mp 32012 3301 33444
intro 33445
gen 33446
mp 1711 3301 33447
intro 33448
dne 33449
mp 31999 3301 33450
intro 33451
gen 33452
mp 1714 3301 33453
intro 33454
dne 33455
intro 33456
gen 33457
gen 33458
gen 33459
gen 33460
gen 33461
mp 1842 31998 33462
intro 33463
imp 16468 89
imp 16508 5955
imp 33466 89
= 132 51
= 117 0
imp 33469 89
imp 33468 33470
imp 33471 89
= 283 51
imp 3087 89
imp 33473 33474
imp 33475 89
s 11203
= 1889 33477
imp 33478 89
all 33479
imp 33480 89
* 1 33477
+ 33482 267
= 283 33483
imp 33484 89
all 33485
imp 33486 89
imp 33487 89
imp 33481 33488
imp 33489 89
= 7 33477
imp 33491 89
all 33492
imp 33493 89
+ 33482 5
= 283 33495
imp 33496 89
all 33497
imp 33498 89
imp 33499 89
imp 33494 33500
imp 33501 89
imp 33502 15491
imp 33490 33503
= 174 32581
imp 33505 89
all 33506
imp 33507 89
+ 32586 17
= 260 33509
imp 33510 89
all 33511
imp 33512 89
imp 33513 89
imp 33508 33514
imp 33515 89
= 7 32581
imp 33517 89
all 33518
imp 33519 89
+ 32586 5
= 260 33521
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
imp 33520 33526
imp 33527 89
imp 33528 109
imp 33516 33529
all 33530
spec 33321 0 33335
spec 33531 283 33532
spec 33504 51 33533
mp 1623 33534 3301
mp 237 33535 3301
mp 33473 3301 33536
s 11688
= 939 33538
imp 33539 89
all 33540
imp 33541 89
* 1 33538
+ 33543 260
= 117 33544
imp 33545 89
all 33546
imp 33547 89
imp 33548 89
imp 33542 33549
imp 33550 89
= 7 33538
imp 33552 89
all 33553
imp 33554 89
+ 33543 5
= 117 33556
imp 33557 89
all 33558
imp 33559 89
imp 33560 89
imp 33555 33561
imp 33562 89
= 283 1
imp 33563 33564
imp 33551 33565
= 174 224
imp 33567 89
all 33568
imp 33569 89
+ 229 17
= 132 33571
imp 33572 89
all 33573
imp 33574 89
imp 33575 89
imp 33570 33576
imp 33577 89
= 7 224
imp 33579 89
all 33580
imp 33581 89
+ 229 5
= 132 33583
imp 33584 89
all 33585
imp 33586 89
imp 33587 89
imp 33582 33588
imp 33589 89
imp 33590 109
imp 33578 33591
all 33592
= 260 610
imp 33594 89
all 33595
imp 33596 89
imp 33597 89
imp 609 33598
imp 33599 89
= 260 285
imp 33601 89
all 33602
imp 33603 89
imp 33604 89
imp 282 33605
imp 33606 89
imp 33607 109
imp 33600 33608
all 33609
all 33610
all 33611
spec 764 5 3301
spec 33612 1 33613
spec 762 0 33614
spec 33593 132 33615
spec 33566 0 33616
mp 1635 33617 3301
mp 253 33618 3301
mp 3087 33537 33619
intro 33620
intro 33621
mp 1635 3301 3301
intro 33623
intro 33624
mp 1637 3301 33625
intro 33626
dne 33627
mp 1635 33622 33628
intro 33629
mp 1623 3301 3301
intro 33631
intro 33632
mp 1637 3301 33633
intro 33634
dne 33635
mp 1623 33630 33636
intro 33637
mp 1638 3301 3301
intro 33639
intro 33640
mp 1640 3301 33641
intro 33642
dne 33643
mp 1638 33638 33644
intro 33645
mp 1611 3301 3301
intro 33647
intro 33648
mp 1640 3301 33649
intro 33650
dne 33651
mp 1611 33646 33652
intro 33653
mp 1641 3301 3301
intro 33655
intro 33656
mp 1643 3301 33657
intro 33658
dne 33659
mp 1641 33654 33660
intro 33661
mp 1643 3301 33410
intro 33663
dne 33664
mp 253 33662 33665
intro 33666
mp 1644 3301 3301
intro 33668
intro 33669
mp 1646 3301 33670
intro 33671
dne 33672
mp 1644 33667 33673
intro 33674
mp 1646 3301 33426
intro 33676
dne 33677
mp 237 33675 33678
intro 33679
mp 1647 33680 3301
mp 33476 3301 33681
intro 33682
gen 33683
mp 1649 3301 33684
intro 33685
dne 33686
mp 33472 3301 33687
intro 33688
gen 33689
mp 1652 3301 33690
intro 33691
dne 33692
mp 33467 3301 33693
intro 33694
gen 33695
mp 1655 3301 33696
intro 33697
dne 33698
mp 33465 3301 33699
intro 33700
gen 33701
mp 1658 3301 33702
intro 33703
dne 33704
intro 33705
gen 33706
gen 33707
gen 33708
gen 33709
mp 1667 33464 33710
intro 33711
imp 1538 1237
all 33713
all 33714
imp 33715 1557
imp 33716 89
imp 33717 89
imp 1095 33718
imp 33719 89
imp 33720 89
all 33721
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
= 11254 1543
imp 33727 89
all 33728
imp 33729 89
+ 1548 11174
= 17 33731
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
imp 33730 33736
imp 33737 89
imp 33738 89
imp 33715 33739
imp 33740 89
imp 33741 89
imp 1095 33742
imp 33743 89
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
all 33748
imp 33749 89
imp 1264 33750
spec 1207 1 3301
spec 1206 0 33752
spec 33751 51 33753
spec 1134 1 3301
mp 1134 33754 33755
subst 33726 55 1 15759 33756
gen 33757
mp 1569 33712 33758
intro 33759
imp 197 126
imp 2059 33761
spec 1220 5 3301
spec 33762 1 33763
= 5428 132
imp 33765 89
all 33766
imp 33767 89
imp 22551 972
imp 33769 89
imp 33770 89
imp 1095 33771
imp 33772 89
imp 33773 89
all 33774
imp 33775 89
imp 33776 89
all 33777
imp 33778 89
imp 1987 2059
imp 33779 33780
imp 33768 33781
= 708 1907
imp 33783 89
all 33784
imp 33785 89
+ 1912 132
= 17 33787
imp 33788 89
all 33789
imp 33790 89
imp 33791 89
imp 33786 33792
imp 33793 89
imp 33794 89
imp 2533 33795
imp 33796 89
imp 33797 89
imp 1095 33798
imp 33799 89
imp 33800 89
all 33801
imp 33802 89
imp 33803 89
all 33804
imp 33805 89
imp 30794 1217
imp 33806 33807
imp 2418 33808
all 33809
imp 14995 21480
imp 33811 89
imp 33812 89
imp 1095 33813
imp 33814 89
imp 33815 89
all 33816
imp 33817 89
imp 33818 89
all 33819
imp 33820 89
imp 22629 1217
imp 33821 33822
imp 2565 33823
all 33824
all 33825
imp 30444 1483
imp 33827 89
imp 33828 89
imp 1095 33829
imp 33830 89
imp 33831 89
all 33832
imp 33833 89
imp 33834 89
all 33835
imp 33836 89
imp 30238 1217
imp 33837 33838
imp 137 33839
all 33840
all 33841
all 33842
spec 1515 132 3301
spec 33843 117 33844
spec 33826 17 33845
spec 33810 5 33846
spec 33782 1 33847
mp 137 33848 3301
mp 1494 33849 3301
mp 1508 33850 3301
mp 1217 33764 33851
imp 382 7238
spec 194 0 3301
spec 33853 1 33854
imp 1987 382
imp 30148 382
all 33857
spec 1520 132 3301
mp 1525 33859 3301
spec 33858 17 33860
spec 33856 1 33861
mp 1508 33862 3301
mp 382 33855 33863
mp 7237 33864 8088
intro 33865
mp 197 33852 33866
intro 33867
intro 33868
intro 33869
intro 33870
gen 33871
gen 33872
gen 33873
gen 33874
gen 33875
mp 1534 33760 33876
intro 33877
imp 1292 382
all 33879
imp 1518 33880
all 33881
imp 1264 382
all 33883
ind 1518
imp 30733 1265
spec 1267 5 3301
spec 33886 1 33887
mp 1264 33888 3301
subst 3264 1 51 33889 8087
spec 97 51 3301
subst 382 51 1 33890 33891
intro 33892
gen 33893
mp 33884 33885 33894
= 5 10155
imp 33896 89
imp 2644 33897
imp 33898 89
imp 33899 89
all 33900
imp 33901 89
imp 30689 33902
imp 1170 1399
all 33904
all 33905
imp 33906 1281
imp 33907 89
imp 33908 89
imp 1095 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 1296 1960
all 33918
all 33919
imp 33920 1331
imp 33921 89
imp 33922 89
imp 1095 33923
imp 33924 89
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
all 33929
imp 33930 89
= 5 2873
imp 33932 89
imp 33931 33933
imp 33934 89
imp 33935 89
all 33936
imp 33937 89
imp 33917 33938
all 33939
spec 1353 17 3301
spec 33940 5 33941
spec 33903 1 33942
mp 1292 33943 3301
mp 1344 3301 3301
intro 33945
intro 33946
mp 1346 3301 33947
intro 33948
dne 33949
subst 9786 5 1343 33950 9788
spec 389 1 3301
spec 388 117 33952
imp 2644 382
spec 33954 1 3301
mp 1342 3301 3301
intro 33956
intro 33957
mp 1346 3301 33958
intro 33959
dne 33960
mp 1342 33955 33961
mp 382 33953 33962
mp 511 33963 3301
subst 382 1343 5 33951 33964
mp 378 3301 33965
intro 33966
gen 33967
mp 1349 33944 33968
intro 33969
dne 33970
intro 33971
gen 33972
intro 33973
gen 33974
mp 33882 33895 33975
intro 33976
gen 33977
mp 1521 33878 33978
intro 33979
imp 30148 89
all 33981
imp 816 14992
all 33983
all 33984
imp 33985 1155
imp 33986 89
imp 33987 89
imp 1095 33988
imp 33989 89
imp 33990 89
all 33991
imp 33992 89
imp 33993 89
all 33994
imp 33995 89
imp 33996 89
all 33997
imp 33998 89
spec 1212 283 3301
spec 33999 1 34000
imp 30783 972
imp 34002 89
imp 34003 89
imp 1095 34004
imp 34005 89
imp 34006 89
all 34007
imp 34008 89
imp 34009 89
all 34010
imp 34011 89
s 10743
+ 34013 1
= 34014 958
imp 34015 89
all 34016
imp 34017 89
+ 963 10743
= 17 34019
imp 34020 89
all 34021
imp 34022 89
imp 34023 89
imp 34018 34024
imp 34025 89
imp 34026 89
imp 30783 34027
imp 34028 89
imp 34029 89
imp 1095 34030
imp 34031 89
imp 34032 89
all 34033
imp 34034 89
imp 34035 89
all 34036
imp 34037 89
s 11178
+ 34039 1
= 34040 1907
imp 34041 89
all 34042
imp 34043 89
+ 1912 11178
= 17 34045
imp 34046 89
all 34047
imp 34048 89
imp 34049 89
imp 34044 34050
imp 34051 89
imp 34052 89
imp 20214 34053
imp 34054 89
imp 34055 89
imp 1095 34056
imp 34057 89
imp 34058 89
all 34059
imp 34060 89
imp 34061 89
all 34062
imp 34063 89
imp 20225 29730
imp 34064 34065
imp 31597 109
imp 21491 34067
all 34068
imp 17403 1367
imp 34070 89
imp 34071 89
imp 1095 34072
imp 34073 89
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
imp 17414 109
imp 34080 34081
all 34082
all 34083
spec 1383 260 3301
spec 34084 132 34085
spec 34069 391 34086
spec 34066 17 34087
imp 659 14992
all 34089
all 34090
= 34040 30253
imp 34092 89
all 34093
imp 34094 89
+ 30258 11178
= 17 34096
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
imp 34095 34101
imp 34102 89
imp 34103 89
imp 34091 34104
imp 34105 89
imp 34106 89
imp 1095 34107
imp 34108 89
imp 34109 89
all 34110
imp 34111 89
imp 34112 89
all 34113
imp 34114 89
+ 896 267
= 174 34116
imp 34117 89
all 34118
imp 34119 89
imp 34120 14992
all 34121
all 34122
s 8352
+ 34124 1
+ 293 283
s 34126
* 34127 5
s 34128
= 34125 34129
imp 34130 89
all 34131
imp 34132 89
* 1 34129
+ 34134 8352
= 17 34135
imp 34136 89
all 34137
imp 34138 89
imp 34139 89
imp 34133 34140
imp 34141 89
imp 34142 89
imp 34123 34143
imp 34144 89
imp 34145 89
imp 1095 34146
imp 34147 89
imp 34148 89
all 34149
imp 34150 89
imp 34151 89
all 34152
imp 34153 89
imp 22629 34154
+ 894 260
= 174 34156
imp 34157 89
all 34158
imp 34159 89
imp 34160 15115
all 34161
all 34162
s 17299
+ 34164 1
+ 889 132
s 34166
* 34167 5
s 34168
= 34165 34169
imp 34170 89
all 34171
imp 34172 89
* 1 34169
+ 34174 17299
= 17 34175
imp 34176 89
all 34177
imp 34178 89
imp 34179 89
imp 34173 34180
imp 34181 89
imp 34182 89
imp 34163 34183
imp 34184 89
imp 34185 89
imp 1095 34186
imp 34187 89
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
imp 20241 34194
all 34195
imp 2533 1921
imp 34197 89
imp 34198 89
imp 1095 34199
imp 34200 89
imp 34201 89
all 34202
imp 34203 89
imp 34204 89
all 34205
imp 34206 89
+ 1722 260
= 174 34208
imp 34209 89
all 34210
imp 34211 89
imp 34212 15239
all 34213
all 34214
+ 896 132
s 34216
* 34217 5
s 34218
= 1424 34219
imp 34220 89
all 34221
imp 34222 89
* 1 34219
+ 34224 1422
= 17 34225
imp 34226 89
all 34227
imp 34228 89
imp 34229 89
imp 34223 34230
imp 34231 89
imp 34232 89
imp 34215 34233
imp 34234 89
imp 34235 89
imp 1095 34236
imp 34237 89
imp 34238 89
all 34239
imp 34240 89
imp 34241 89
all 34242
imp 34243 89
imp 30470 34244
all 34245
all 34246
imp 15019 34247
imp 1418 15322
all 34249
all 34250
imp 34251 1442
imp 34252 89
imp 34253 89
imp 1095 34254
imp 34255 89
imp 34256 89
all 34257
imp 34258 89
imp 34259 89
all 34260
imp 34261 89
imp 22303 34262
all 34263
all 34264
imp 20241 34265
all 34266
spec 1459 260 3301
spec 34267 283 34268
spec 34248 117 34269
mp 34207 34270 3301
spec 34196 5 34271
spec 34155 1 34272
mp 30148 34273 3301
subst 34115 623 132 3301 34274
mp 34038 34088 34275
mp 34012 34276 3301
= 391 391
= 2250 2248
imp 34279 89
spec 34280 1 3301
refl 391
law 34282
mp 34278 34281 34283
intro 34284
subst 7994 391 17 34277 34285
mp 29687 3301 34286
intro 34287
gen 34288
mp 33982 34001 34289
intro 34290
dne 34291
mp 395 3301 34292
intro 34293
gen 34294
mp 136 3301 34295
intro 34296
dne 34297
intro 34298
intro 34299
intro 34300
gen 34301
gen 34302
gen 34303
gen 34304
gen 34305
mp 1516 33980 34306
intro 34307
+ 295 938
= 174 34309
imp 34310 89
all 34311
imp 34312 89
imp 34313 1399
all 34314
all 34315
+ 260 707
s 34317
* 34318 5
s 34319
= 1424 34320
imp 34321 89
all 34322
imp 34323 89
* 1 34320
+ 34325 1422
= 17 34326
imp 34327 89
all 34328
imp 34329 89
imp 34330 89
imp 34324 34331
imp 34332 89
imp 34333 89
imp 34316 34334
imp 34335 89
imp 34336 89
imp 1095 34337
imp 34338 89
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
all 34343
imp 34344 89
imp 33917 34345
all 34346
imp 1455 34347
all 34348
= 174 22176
imp 34350 89
all 34351
imp 34352 89
imp 34353 1312
all 34354
all 34355
s 2246
+ 34357 1
* 27981 5
s 34359
= 34358 34360
imp 34361 89
all 34362
imp 34363 89
* 1 34360
+ 34365 2246
= 17 34366
imp 34367 89
all 34368
imp 34369 89
imp 34370 89
imp 34364 34371
imp 34372 89
imp 34373 89
imp 34356 34374
imp 34375 89
imp 34376 89
imp 1095 34377
imp 34378 89
imp 34379 89
all 34380
imp 34381 89
imp 34382 89
all 34383
imp 34384 89
imp 16439 34385
all 34386
ind 1455
+ 295 0
= 174 34389
imp 34390 89
all 34391
imp 34392 89
imp 34393 1399
all 34394
all 34395
* 22175 5
s 34397
= 255 34398
imp 34399 89
all 34400
imp 34401 89
* 1 34398
+ 34403 117
= 17 34404
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
imp 34402 34409
imp 34410 89
imp 34411 89
imp 34396 34412
imp 34413 89
imp 34414 89
imp 1095 34415
imp 34416 89
imp 34417 89
all 34418
imp 34419 89
imp 34420 89
all 34421
imp 34422 89
= 1 69
= 70 17
subst 34425 51 1 16641 23174
refl 59
law 34427
subst 34424 59 5 34426 34428
imp 659 1399
all 34430
all 34431
= 956 30253
imp 34433 89
all 34434
imp 34435 89
+ 30258 283
= 17 34437
imp 34438 89
all 34439
imp 34440 89
imp 34441 89
imp 34436 34442
imp 34443 89
imp 34444 89
imp 34432 34445
imp 34446 89
imp 34447 89
imp 1095 34448
imp 34449 89
imp 34450 89
all 34451
imp 34452 89
imp 34453 89
all 34454
imp 34455 89
subst 34456 17 8082 8096 3301
subst 34423 5 59 34429 34457
intro 34458
gen 34459
mp 34387 34388 34460
imp 30315 1960
all 34462
all 34463
imp 34464 30331
imp 34465 89
imp 34466 89
imp 1095 34467
imp 34468 89
imp 34469 89
all 34470
imp 34471 89
imp 34472 89
all 34473
imp 34474 89
imp 1464 2530
all 34476
all 34477
imp 34478 1976
imp 34479 89
imp 34480 89
imp 1095 34481
imp 34482 89
imp 34483 89
all 34484
imp 34485 89
imp 34486 89
all 34487
imp 34488 89
imp 34489 30796
imp 34490 89
imp 34491 89
all 34492
imp 34493 89
imp 34475 34494
spec 30803 5 30804
spec 34495 1 34496
mp 33917 34497 3301
+ 293 940
= 174 34499
imp 34500 89
all 34501
imp 34502 89
imp 34503 1960
all 34504
all 34505
+ 267 709
s 34507
* 34508 5
s 34509
= 31088 34510
imp 34511 89
all 34512
imp 34513 89
* 1 34510
+ 34515 10103
= 17 34516
imp 34517 89
all 34518
imp 34519 89
imp 34520 89
imp 34514 34521
imp 34522 89
imp 34523 89
imp 34506 34524
imp 34525 89
imp 34526 89
imp 1095 34527
imp 34528 89
imp 34529 89
all 34530
imp 34531 89
imp 34532 89
all 34533
imp 34534 89
+ 889 1890
= 174 34536
imp 34537 89
all 34538
imp 34539 89
imp 34540 2530
all 34541
all 34542
s 34309
* 34544 5
s 34545
= 255 34546
imp 34547 89
all 34548
imp 34549 89
* 1 34546
+ 34551 117
= 17 34552
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
imp 34550 34557
imp 34558 89
imp 34559 89
imp 34543 34560
imp 34561 89
imp 34562 89
imp 1095 34563
imp 34564 89
imp 34565 89
all 34566
imp 34567 89
imp 34568 89
all 34569
imp 34570 89
* 391 283
* 2248 260
= 34573 1
* 117 2873
* 132 1222
= 34576 2250
subst 9786 5 2873 3301 9788
refl 34575
law 34579
subst 34577 2873 5 34578 34580
= 1 34576
= 34576 1
* 1343 283
spec 25478 283 25479
= 34573 1822
refl 34572
law 34587
subst 34586 391 1343 25499 34588
= 1 34573
spec 10627 283 25504
subst 34590 34572 34575 34591 34588
subst 34583 34572 34584 34589 34592
subst 34583 34584 10659 34585 34593
subst 34582 34575 10659 34594 34580
subst 34574 34584 10659 34585 34589
subst 34574 10659 34575 34595 34596
subst 34574 34575 153 34581 34597
* 11178 293
s 34599
+ 34600 1
= 34601 30253
imp 34602 89
all 34603
imp 34604 89
+ 30258 34599
= 17 34606
imp 34607 89
all 34608
imp 34609 89
imp 34610 89
imp 34605 34611
imp 34612 89
imp 34613 89
imp 30251 34614
imp 34615 89
imp 34616 89
imp 1095 34617
imp 34618 89
imp 34619 89
all 34620
imp 34621 89
imp 34622 89
all 34623
imp 34624 89
+ 132 173
= 24381 1
+ 51 2147
+ 283 254
= 1 34629
= 34629 1
+ 132 11197
+ 283 10309
= 34633 1
+ 51 138
+ 51 2183
= 34636 238
refl 34635
law 34638
subst 34637 138 2147 28223 34639
+ 283 238
+ 51 5428
= 34641 34642
spec 12069 51 12070
spec 34643 17 34644
subst 34634 34635 34628 34640 34645
= 34629 5428
refl 34626
law 34648
subst 34647 173 11197 11234 34649
subst 34631 34632 34628 34646 34650
subst 34630 34626 34628 34651 34649
+ 2147 51
+ 8364 51
= 34654 1
+ 17 10314
spec 11617 132 11618
+ 17 8647
+ 117 8680
= 34659 118
refl 34658
law 34661
subst 34660 8647 10314 10898 34662
spec 8461 51 8462
subst 34655 34658 34656 34663 34664
subst 34655 34656 34628 34657 34665
s 2147
= 1 34654
+ 2147 0
s 34669
+ 8364 0
s 34671
= 34672 198
add0 2147
law 34674
refl 34670
law 34676
subst 34673 34669 2147 34675 34677
addS 2147 0
law 34679
subst 34655 34670 34667 34678 34680
refl 34653
law 34682
subst 34668 34653 34667 34681 34683
= 24381 198
refl 2367
law 34686
subst 34685 138 2147 28223 34687
subst 34627 34667 34653 34684 34688
subst 34627 34653 34628 34666 34689
subst 34627 34628 34626 34652 34690
+ 293 267
= 174 34692
imp 34693 89
all 34694
imp 34695 89
imp 34696 1960
all 34697
all 34698
s 28911
* 34700 5
s 34701
= 34014 34702
imp 34703 89
all 34704
imp 34705 89
* 1 34702
+ 34707 10743
= 17 34708
imp 34709 89
all 34710
imp 34711 89
imp 34712 89
imp 34706 34713
imp 34714 89
imp 34715 89
imp 34699 34716
imp 34717 89
imp 34718 89
imp 1095 34719
imp 34720 89
imp 34721 89
all 34722
imp 34723 89
imp 34724 89
all 34725
imp 34726 89
+ 889 295
= 174 34728
imp 34729 89
all 34730
imp 34731 89
imp 34732 2530
all 34733
all 34734
s 1414
* 34736 5
s 34737
= 255 34738
imp 34739 89
all 34740
imp 34741 89
* 1 34738
+ 34743 117
= 17 34744
imp 34745 89
all 34746
imp 34747 89
imp 34748 89
imp 34742 34749
imp 34750 89
imp 34751 89
imp 34735 34752
imp 34753 89
imp 34754 89
imp 1095 34755
imp 34756 89
imp 34757 89
all 34758
imp 34759 89
imp 34760 89
all 34761
imp 34762 89
s 34728
= 174 34764
imp 34765 89
all 34766
imp 34767 89
imp 34768 2530
all 34769
all 34770
s 34736
* 34772 5
s 34773
= 30366 34774
imp 34775 89
all 34776
imp 34777 89
* 1 34774
+ 34779 18222
= 17 34780
imp 34781 89
all 34782
imp 34783 89
imp 34784 89
imp 34778 34785
imp 34786 89
imp 34787 89
imp 34771 34788
imp 34789 89
imp 34790 89
imp 1095 34791
imp 34792 89
imp 34793 89
all 34794
imp 34795 89
imp 34796 89
all 34797
imp 34798 89
imp 34763 34799
s 17711
+ 34801 1
= 34802 1179
imp 34803 89
all 34804
imp 34805 89
+ 1184 17711
= 17 34807
imp 34808 89
all 34809
imp 34810 89
imp 34811 89
imp 34806 34812
imp 34813 89
imp 34814 89
imp 30213 34815
imp 34816 89
imp 34817 89
imp 1095 34818
imp 34819 89
imp 34820 89
all 34821
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
imp 33996 34826
all 34827
spec 1207 283 3301
spec 34828 138 34829
spec 34800 391 34830
= 34125 34738
imp 34832 89
all 34833
imp 34834 89
+ 34743 8352
= 17 34836
imp 34837 89
all 34838
imp 34839 89
imp 34840 89
imp 34835 34841
imp 34842 89
imp 34843 89
imp 34735 34844
imp 34845 89
imp 34846 89
imp 1095 34847
imp 34848 89
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
all 34853
imp 34854 89
imp 34489 34855
spec 34856 1 3301
mp 33931 34857 3301
mp 34727 34831 34858
subst 34625 2367 34626 34691 34859
subst 34571 34572 153 34598 34860
intro 34861
mp 33932 3301 3301
intro 34863
intro 34864
mp 33934 3301 34865
intro 34866
dne 34867
mp 33932 34862 34868
intro 34869
mp 33931 3301 3301
intro 34871
intro 34872
mp 33934 3301 34873
intro 34874
dne 34875
mp 33931 34870 34876
intro 34877
mp 33935 34878 3301
mp 34535 3301 34879
intro 34880
gen 34881
mp 33937 34498 34882
intro 34883
dne 34884
intro 34885
gen 34886
intro 34887
gen 34888
mp 34349 34461 34889
intro 34890
gen 34891
gen 34892
gen 34893
mp 1460 34308 34894
intro 34895
imp 30678 30664
imp 34897 89
imp 34898 89
imp 1095 34899
imp 34900 89
imp 34901 89
all 34902
imp 34903 89
imp 34904 89
all 34905
imp 34906 89
imp 30689 109
imp 34907 34908
all 34909
all 34910
imp 1382 34911
all 34912
imp 30722 30708
imp 34914 89
imp 34915 89
imp 1095 34916
imp 34917 89
imp 34918 89
all 34919
imp 34920 89
imp 34921 89
all 34922
imp 34923 89
imp 30733 109
imp 34924 34925
all 34926
all 34927
ind 1382
spec 30746 5 30747
mp 34924 34930 3301
subst 7700 51 1 30750 34931
intro 34932
intro 34933
gen 34934
gen 34935
mp 34928 34929 34936
= 17 10155
imp 34938 89
imp 2644 34939
imp 34940 89
imp 34941 89
all 34942
imp 22562 33933
imp 34944 89
imp 34945 89
all 34946
imp 34947 89
imp 16383 34948
imp 30287 1281
imp 34950 89
imp 34951 89
imp 1095 34952
imp 34953 89
imp 34954 89
all 34955
imp 34956 89
imp 34957 89
all 34958
imp 34959 89
imp 22595 30796
imp 34961 89
imp 34962 89
all 34963
imp 34964 89
imp 34960 34965
all 34966
spec 1353 117 3301
spec 34967 17 34968
spec 34949 5 34969
mp 34907 34970 3301
= 117 17
= 8436 1
subst 16466 17 2873 31011 16596
= 8436 1822
imp 22551 7060
imp 34976 89
imp 34977 89
imp 1095 34978
imp 34979 89
imp 34980 89
all 34981
imp 34982 89
imp 34983 89
all 34984
imp 34985 89
imp 2557 7700
imp 2801 34987
imp 15019 109
imp 33821 34989
all 34990
spec 34991 5 3301
spec 34988 1 34992
= 117 1100
imp 34994 89
imp 34986 34995
mp 34986 3301 3301
intro 34997
intro 34998
mp 34996 3301 34999
intro 35000
dne 35001
mp 34986 34993 35002
mp 22562 35003 31019
refl 1100
law 35005
subst 34975 5 1 35004 35006
subst 34973 2873 17 34974 35007
mp 34994 3301 3301
intro 35009
intro 35010
mp 34996 3301 35011
intro 35012
dne 35013
subst 3871 1100 17 35008 35014
mp 34972 3301 35015
intro 35016
gen 35017
mp 30811 30875 35018
intro 35019
dne 35020
mp 37 3301 35021
intro 35022
gen 35023
mp 34943 34971 35024
intro 35025
dne 35026
intro 35027
intro 35028
gen 35029
gen 35030
intro 35031
gen 35032
mp 34913 34937 35033
gen 35034
mp 1384 34896 35035
intro 35036
imp 34943 89
= 117 2873
imp 35039 89
imp 22562 35040
imp 35041 89
imp 35042 89
all 35043
imp 35044 89
* 709 17
s 35046
= 7 35047
imp 35048 89
all 35049
imp 35050 89
* 1 35047
+ 35052 5
= 117 35053
imp 35054 89
all 35055
imp 35056 89
imp 35057 89
imp 35051 35058
imp 35059 89
imp 35060 89
all 35061
= 283 470
imp 35063 89
all 35064
imp 35065 89
imp 35066 89
imp 459 35067
imp 35068 89
imp 35069 89
all 35070
imp 35071 89
all 35072
spec 487 5 3301
spec 35073 1 35074
spec 485 117 35075
= 132 1822
imp 35077 89
imp 2557 35078
imp 35079 89
imp 35080 89
all 35081
imp 35082 89
spec 35081 1 3301
= 132 1088
imp 35085 89
all 35086
imp 35087 89
imp 35088 89
imp 1087 35089
imp 35090 89
= 260 1391
imp 35092 89
all 35093
imp 35094 89
imp 35095 89
imp 1390 35096
imp 35097 89
imp 32193 35098
imp 1464 35099
all 35100
all 35101
= 174 1469
imp 35103 89
all 35104
imp 35105 89
+ 1474 17
= 132 35107
imp 35108 89
all 35109
imp 35110 89
imp 35111 89
imp 35106 35112
imp 35113 89
imp 35114 89
imp 35102 35115
imp 35116 89
imp 35117 89
imp 35091 35118
imp 35119 89
imp 35120 89
all 35121
imp 35122 89
spec 22560 17 3301
= 222 33538
imp 35125 89
all 35126
imp 35127 89
+ 33543 51
= 117 35129
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
imp 35128 35134
imp 35135 89
* 1103 132
s 35137
= 1299 35138
imp 35139 89
all 35140
imp 35141 89
* 1 35138
+ 35143 1297
= 283 35144
imp 35145 89
all 35146
imp 35147 89
imp 35148 89
imp 35142 35149
imp 35150 89
imp 878 35151
imp 1296 35152
all 35153
all 35154
imp 35155 35061
imp 35156 89
imp 35157 89
imp 35136 35158
imp 35159 89
spec 35121 5 3301
mp 35136 3301 3301
= 7 535
imp 35163 89
all 35164
imp 35165 89
* 1 535
+ 35167 5
= 260 35168
imp 35169 89
all 35170
imp 35171 89
imp 35172 89
imp 35166 35173
imp 35174 89
* 300 283
s 35176
= 1386 35177
imp 35178 89
all 35179
imp 35180 89
* 1 35177
+ 35182 316
= 260 35183
imp 35184 89
all 35185
imp 35186 89
imp 35187 89
imp 35181 35188
imp 35189 89
imp 35175 35190
imp 9064 35191
* 1103 260
s 35193
= 1947 35194
imp 35195 89
all 35196
imp 35197 89
* 1 35194
+ 35199 1945
= 267 35200
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
imp 35198 35205
imp 35206 89
imp 674 35207
imp 30839 35208
all 35209
spec 35210 5 3301
spec 35192 1 35211
= 2409 940
imp 35213 89
all 35214
imp 35215 89
imp 30939 5770
imp 2909 35217
spec 7740 260 7741
spec 35218 938 35219
mp 1296 35220 3301
spec 107 260 3301
mp 35216 35221 35222
mp 30315 35212 35223
mp 878 35224 3301
intro 35225
intro 35226
gen 35227
gen 35228
mp 35155 3301 35229
mp 35060 35230 3301
intro 35231
mp 35157 35162 35232
intro 35233
mp 35160 35161 35234
intro 35235
mp 35123 35124 35236
intro 35237
mp 22562 3301 35238
* 9069 17
s 35240
= 1224 35241
imp 35242 89
all 35243
imp 35244 89
* 1 35241
+ 35246 1222
= 117 35247
imp 35248 89
all 35249
imp 35250 89
imp 35251 89
imp 35245 35252
imp 35253 89
= 708 35241
imp 35255 89
all 35256
imp 35257 89
+ 35246 132
= 117 35259
imp 35260 89
all 35261
imp 35262 89
imp 35263 89
imp 35258 35264
imp 35265 89
= 7 9135
imp 35267 89
all 35268
imp 35269 89
+ 9140 5
= 132 35271
imp 35272 89
all 35273
imp 35274 89
imp 35275 89
imp 35270 35276
imp 35277 89
imp 35278 3871
imp 9200 35279
* 1010 132
s 35281
= 174 35282
imp 35283 89
all 35284
imp 35285 89
* 1 35282
+ 35287 17
= 283 35288
imp 35289 89
all 35290
imp 35291 89
imp 35292 89
imp 35286 35293
imp 35294 89
= 7 35282
imp 35296 89
all 35297
imp 35298 89
+ 35287 5
= 283 35300
imp 35301 89
all 35302
imp 35303 89
imp 35304 89
imp 35299 35305
imp 35306 89
imp 35307 109
imp 35295 35308
all 35309
= 174 535
imp 35311 89
all 35312
imp 35313 89
+ 35167 17
= 260 35315
imp 35316 89
all 35317
imp 35318 89
imp 35319 89
imp 35314 35320
imp 35321 89
imp 35175 109
imp 35322 35323
all 35324
all 35325
= 267 610
imp 35327 89
all 35328
imp 35329 89
imp 35330 89
imp 609 35331
imp 35332 89
= 267 285
imp 35334 89
all 35335
imp 35336 89
imp 35337 89
imp 282 35338
imp 35339 89
imp 35340 109
imp 35333 35341
all 35342
all 35343
all 35344
spec 764 17 3301
spec 35345 5 35346
spec 35326 707 35347
spec 35310 117 35348
spec 35280 2873 35349
mp 35266 35350 3301
= 956 709
imp 35352 89
all 35353
imp 35354 89
= 939 938
imp 35356 89
all 35357
imp 35358 89
= 7 9252
imp 35360 89
all 35361
imp 35362 89
+ 9257 5
= 132 35364
imp 35365 89
all 35366
imp 35367 89
imp 35368 89
imp 35363 35369
imp 35370 89
= 1138 9135
imp 35372 89
all 35373
imp 35374 89
+ 9140 1136
= 132 35376
imp 35377 89
all 35378
imp 35379 89
imp 35380 89
imp 35375 35381
imp 35382 89
imp 35371 35383
imp 35359 35384
imp 30315 35152
all 35386
spec 35387 132 3301
spec 35385 1 35388
spec 97 707 3301
mp 35355 35389 35390
mp 35060 35391 3301
mp 35254 35351 35392
mp 35039 35239 35393
intro 35394
mp 35042 35084 35395
intro 35396
mp 35083 3301 35397
intro 35398
gen 35399
mp 35062 35076 35400
intro 35401
dne 35402
intro 35403
mp 1280 3301 3301
intro 35405
intro 35406
mp 1282 3301 35407
intro 35408
dne 35409
mp 1280 35404 35410
intro 35411
mp 1173 3301 3301
intro 35413
intro 35414
mp 1282 3301 35415
intro 35416
dne 35417
mp 1173 35412 35418
intro 35419
mp 1283 3301 3301
intro 35421
intro 35422
mp 1285 3301 35423
intro 35424
dne 35425
mp 1283 35420 35426
intro 35427
mp 1095 3301 3301
intro 35429
intro 35430
mp 1285 3301 35431
intro 35432
dne 35433
mp 1095 35428 35434
intro 35435
mp 1286 35436 3301
mp 35045 3301 35437
intro 35438
gen 35439
mp 1288 3301 35440
intro 35441
dne 35442
mp 35038 3301 35443
intro 35444
gen 35445
mp 1291 3301 35446
intro 35447
dne 35448
intro 35449
gen 35450
gen 35451
gen 35452
mp 1354 35037 35453
intro 35454
= 708 33538
imp 35456 89
all 35457
imp 35458 89
+ 33543 132
= 117 35460
imp 35461 89
all 35462
imp 35463 89
imp 35464 89
imp 35459 35465
imp 35466 89
imp 33563 8076
imp 35467 35468
spec 33593 17 33615
spec 35469 51 35470
mp 1252 35471 3301
mp 1095 35472 3301
intro 35473
mp 1252 3301 3301
intro 35475
intro 35476
mp 1254 3301 35477
intro 35478
dne 35479
mp 1252 35474 35480
intro 35481
mp 1240 3301 3301
intro 35483
intro 35484
mp 1254 3301 35485
intro 35486
dne 35487
mp 1240 35482 35488
intro 35489
mp 1255 3301 3301
intro 35491
intro 35492
mp 1257 3301 35493
intro 35494
dne 35495
mp 1255 35490 35496
intro 35497
mp 1257 3301 35431
intro 35499
dne 35500
mp 1095 35498 35501
intro 35502
mp 1258 35503 3301
mp 16467 3301 35504
intro 35505
gen 35506
mp 1260 3301 35507
intro 35508
dne 35509
mp 1660 3301 35510
intro 35511
gen 35512
mp 1263 3301 35513
intro 35514
dne 35515
intro 35516
gen 35517
gen 35518
mp 1268 35455 35519
intro 35520
+ 153 1
= 35522 17
imp 35523 89
all 35524
imp 35525 89
= 118 153
imp 35527 89
all 35528
imp 35529 89
= 133 151
imp 35531 89
all 35532
imp 35533 89
= 152 5
imp 35535 89
all 35536
imp 35537 89
imp 35538 769
imp 35534 35539
spec 21436 70 21437
spec 35540 5 35541
= 133 2248
imp 35543 89
all 35544
imp 35545 89
imp 382 35546
spec 412 17 3301
spec 35547 1 35548
spec 7240 1 7241
mp 102 35550 8608
subst 196 0 1 3301 7246
mp 196 3301 35552
intro 35553
mp 7238 35551 35554
mp 382 35549 35555
mp 35530 35542 35556
imp 29645 35538
spec 115 70 3301
spec 35558 5 35559
mp 1214 35560 3301
mp 35526 35557 35561
intro 35562
= 153 391
subst 35564 1 0 3301 29660
subst 29645 15484 0 16258 35565
subst 7700 70 0 35566 29661
mp 8616 3301 35567
intro 35568
mp 197 35563 35569
mp 122 3301 35570
intro 35571
gen 35572
mp 1216 3301 35573
intro 35574
dne 35575
intro 35576
intro 35577
gen 35578
gen 35579
mp 1221 35521 35580
intro 35581
imp 1292 89
all 35583
imp 35584 89
imp 1211 35585
all 35586
imp 1264 89
all 35588
imp 35589 89
ind 1211
spec 35588 51 3301
mp 1134 35592 33755
intro 35593
mp 35590 35591 35594
imp 30689 89
all 35596
imp 35597 89
spec 35596 10210 3301
s 10999
+ 35600 1
= 35601 9086
imp 35602 89
all 35603
imp 35604 89
+ 9091 10999
= 17 35606
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
imp 35605 35611
imp 35612 89
imp 35613 89
imp 30678 35614
imp 35615 89
imp 35616 89
imp 1095 35617
imp 35618 89
imp 35619 89
all 35620
imp 35621 89
imp 35622 89
all 35623
imp 35624 89
imp 1342 35625
s 13202
+ 35627 1
= 35628 1179
imp 35629 89
all 35630
imp 35631 89
+ 1184 13202
= 17 35633
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
imp 35632 35638
imp 35639 89
imp 35640 89
imp 33906 35641
imp 35642 89
imp 35643 89
imp 1095 35644
imp 35645 89
imp 35646 89
all 35647
imp 35648 89
imp 35649 89
all 35650
imp 35651 89
imp 1413 35652
all 35653
spec 1207 17 3301
spec 35654 5 35655
spec 35626 1 35656
mp 1166 35657 3301
mp 1204 35599 35658
intro 35659
mp 35598 3301 35660
intro 35661
gen 35662
mp 1210 3301 35663
intro 35664
dne 35665
intro 35666
gen 35667
mp 35587 35595 35668
gen 35669
mp 1213 35582 35670
intro 35671
s 3201
+ 35673 1
= 35674 9086
imp 35675 89
all 35676
imp 35677 89
+ 9091 3201
= 17 35679
imp 35680 89
all 35681
imp 35682 89
imp 35683 89
imp 35678 35684
imp 35685 89
imp 35686 89
imp 30678 35687
imp 35688 89
imp 35689 89
imp 1095 35690
imp 35691 89
imp 35692 89
all 35693
imp 35694 89
imp 35695 89
all 35696
imp 35697 89
s 3932
+ 35699 1
= 35700 9150
imp 35701 89
all 35702
imp 35703 89
+ 9155 3932
= 17 35705
imp 35706 89
all 35707
imp 35708 89
imp 35709 89
imp 35704 35710
imp 35711 89
imp 35712 89
imp 16359 35713
imp 35714 89
imp 35715 89
imp 1095 35716
imp 35717 89
imp 35718 89
all 35719
imp 35720 89
imp 35721 89
all 35722
imp 35723 89
imp 32090 477
imp 16356 35725
all 35726
all 35727
imp 35728 89
imp 35712 35729
imp 35730 89
imp 35731 89
all 35732
imp 35733 89
imp 35734 89
all 35735
imp 674 477
imp 30839 35737
all 35738
all 35739
imp 35740 89
imp 30854 35741
imp 35742 89
imp 35743 89
all 35744
imp 35745 89
imp 35746 89
all 35747
imp 35748 89
= 293 824
imp 35750 89
all 35751
imp 35752 89
imp 35753 89
imp 822 35754
imp 35755 89
imp 35756 477
imp 816 35757
all 35758
all 35759
imp 35760 89
imp 812 35761
imp 35762 89
imp 35763 89
all 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
all 35769
all 35770
spec 847 5 3301
spec 35771 1 35772
spec 845 254 35773
spec 35749 2214 35774
s 14317
+ 35776 1
= 35777 1031
imp 35778 89
all 35779
imp 35780 89
+ 1036 14317
= 17 35782
imp 35783 89
all 35784
imp 35785 89
imp 35786 89
imp 35781 35787
imp 35788 89
imp 35789 89
imp 30842 35790
imp 35791 89
imp 35792 89
imp 1095 35793
imp 35794 89
imp 35795 89
all 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
s 3900
+ 35802 1
= 35803 16315
imp 35804 89
all 35805
imp 35806 89
+ 16320 3900
= 17 35808
imp 35809 89
all 35810
imp 35811 89
imp 35812 89
imp 35807 35813
imp 35814 89
imp 35815 89
imp 17323 35816
imp 35817 89
imp 35818 89
imp 1095 35819
imp 35820 89
imp 35821 89
all 35822
imp 35823 89
imp 35824 89
all 35825
imp 35826 89
= 117 1088
imp 35828 89
all 35829
imp 35830 89
imp 35831 89
imp 1087 35832
imp 35833 89
= 283 1952
imp 35835 89
all 35836
imp 35837 89
imp 35838 89
imp 1951 35839
imp 35840 89
imp 35069 35841
imp 30839 35842
all 35843
all 35844
= 117 35782
imp 35846 89
all 35847
imp 35848 89
imp 35849 89
imp 35781 35850
imp 35851 89
imp 35852 89
imp 35845 35853
imp 35854 89
imp 35855 89
imp 35834 35856
imp 35857 89
imp 35858 89
all 35859
imp 35860 89
spec 35825 5 3301
spec 35859 1 3301
= 238 938
imp 35864 89
all 35865
imp 35866 89
imp 33502 33563
imp 20475 35868
spec 35727 0 3301
spec 35869 51 35870
spec 373 283 3301
mp 35867 35871 35872
mp 237 35873 3301
mp 1095 3301 35874
= 5 267
imp 35876 89
* 1103 283
s 35878
= 1386 35879
imp 35880 89
all 35881
imp 35882 89
* 1 35879
+ 35884 316
= 260 35885
imp 35886 89
all 35887
imp 35888 89
imp 35889 89
imp 35883 35890
imp 35891 89
+ 1103 1
= 35893 1890
imp 35894 89
all 35895
imp 35896 89
+ 300 1
= 35898 1764
imp 35899 89
all 35900
imp 35901 89
= 7 302
imp 35903 89
all 35904
imp 35905 89
+ 307 5
= 267 35907
imp 35908 89
all 35909
imp 35910 89
imp 35911 89
imp 35906 35912
imp 35913 89
= 7 321
imp 35915 89
all 35916
imp 35917 89
+ 326 5
= 283 35919
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
imp 35918 35924
imp 35925 89
imp 35914 35926
imp 35902 35927
imp 831 32090
imp 17320 35929
all 35930
spec 35931 6 3301
spec 35928 8687 35932
= 35898 6
imp 35934 89
all 35935
imp 35936 89
imp 5770 35937
spec 180 6 3301
spec 35938 267 35939
mp 1464 35940 3301
mp 35897 35933 35941
= 1947 302
imp 35943 89
all 35944
imp 35945 89
+ 307 1945
= 267 35947
imp 35948 89
all 35949
imp 35950 89
imp 35951 89
imp 35946 35952
imp 35953 89
imp 32633 35954
imp 9246 35955
* 1103 267
s 35957
= 2517 35958
imp 35959 89
all 35960
imp 35961 89
* 1 35958
+ 35963 1587
= 295 35964
imp 35965 89
all 35966
imp 35967 89
imp 35968 89
imp 35962 35969
imp 35970 89
imp 831 35971
imp 2515 35972
all 35973
spec 35974 5 3301
spec 35956 1 35975
mp 1464 35976 3301
all 35931
imp 17351 864
all 35979
all 35980
imp 292 32633
imp 9128 35982
imp 35981 35983
= 174 2422
imp 35985 89
all 35986
imp 35987 89
* 173 293
s 35989
= 7 35990
imp 35991 89
all 35992
imp 35993 89
* 1 35990
+ 35995 5
= 889 35996
imp 35997 89
all 35998
imp 35999 89
imp 36000 89
imp 35994 36001
imp 36002 89
imp 36003 831
imp 35988 36004
all 36005
all 36006
imp 32090 831
imp 17320 36008
imp 36007 36009
all 36010
* 173 889
s 36012
= 7 36013
imp 36014 89
all 36015
imp 36016 89
* 1 36013
+ 36018 5
= 896 36019
imp 36020 89
all 36021
imp 36022 89
imp 36023 89
imp 36017 36024
imp 36025 89
imp 36026 863
imp 659 36027
all 36028
all 36029
imp 674 863
imp 871 36031
imp 36030 36032
all 36033
all 36034
* 173 896
s 36036
= 7 36037
imp 36038 89
all 36039
imp 36040 89
* 1 36037
+ 36042 5
= 894 36043
imp 36044 89
all 36045
imp 36046 89
imp 36047 89
imp 36041 36048
imp 36049 89
= 889 667
imp 36051 89
all 36052
imp 36053 89
imp 36054 89
imp 665 36055
imp 36056 89
imp 36050 36057
imp 659 36058
all 36059
all 36060
= 295 777
imp 36062 89
all 36063
imp 36064 89
imp 36065 89
imp 775 36066
imp 36067 89
imp 36068 36003
imp 871 36069
imp 36061 36070
all 36071
all 36072
all 36073
* 173 894
s 36075
= 7 36076
imp 36077 89
all 36078
imp 36079 89
* 1 36076
+ 36081 5
= 1722 36082
imp 36083 89
all 36084
imp 36085 89
imp 36086 89
imp 36080 36087
imp 36088 89
imp 36089 674
imp 659 36090
all 36091
all 36092
imp 878 36026
imp 871 36094
imp 36093 36095
all 36096
all 36097
all 36098
all 36099
= 1720 856
imp 36101 89
all 36102
imp 36103 89
imp 36104 89
imp 854 36105
imp 36106 89
imp 36107 674
imp 659 36108
all 36109
all 36110
= 894 667
imp 36112 89
all 36113
imp 36114 89
imp 36115 89
imp 665 36116
imp 36117 89
imp 878 36118
imp 871 36119
imp 36111 36120
all 36121
all 36122
all 36123
all 36124
all 36125
spec 887 283 3301
spec 36126 132 36127
spec 36100 117 36128
spec 36074 17 36129
spec 36035 940 36130
spec 36011 5 36131
spec 35984 1 36132
mp 35978 36133 3301
mp 16356 36134 3301
mp 477 36135 3301
mp 32090 35977 36136
mp 35892 35942 36137
intro 36138
= 25 295
imp 36140 89
all 36141
imp 36142 89
imp 7700 89
imp 36144 5770
imp 126 36145
spec 215 5 3301
spec 36146 267 36147
spec 9994 267 9995
mp 16356 36149 3301
mp 36143 36148 36150
mp 35877 36151 3301
mp 1464 36139 36152
mp 1398 3301 36153
intro 36154
s 17725
+ 36156 1
* 22709 132
s 36158
= 36157 36159
imp 36160 89
all 36161
imp 36162 89
* 1 36159
+ 36164 17725
= 283 36165
imp 36166 89
all 36167
imp 36168 89
imp 36169 89
imp 36163 36170
imp 36171 89
subst 9786 5 267 3301 9788
* 16872 132
s 36174
= 1947 36175
imp 36176 89
all 36177
imp 36178 89
* 1 36175
+ 36180 1945
= 283 36181
imp 36182 89
all 36183
imp 36184 89
imp 36185 89
imp 36179 36186
imp 36187 89
= 7 1892
imp 36189 89
all 36190
imp 36191 89
+ 1897 5
= 132 36193
imp 36194 89
all 36195
imp 36196 89
imp 36197 89
imp 36192 36198
imp 36199 89
* 1764 132
s 36201
= 2738 36202
imp 36203 89
all 36204
imp 36205 89
* 1 36202
+ 36207 295
= 283 36208
imp 36209 89
all 36210
imp 36211 89
imp 36212 89
imp 36206 36213
imp 36214 89
= 7 36202
imp 36216 89
all 36217
imp 36218 89
+ 36207 5
= 283 36220
imp 36221 89
all 36222
imp 36223 89
imp 36224 89
imp 36219 36225
imp 36226 89
imp 36227 33288
imp 36215 36228
* 996 283
s 36230
= 174 36231
imp 36232 89
all 36233
imp 36234 89
* 1 36231
+ 36236 17
= 260 36237
imp 36238 89
all 36239
imp 36240 89
imp 36241 89
imp 36235 36242
imp 36243 89
= 7 36231
imp 36245 89
all 36246
imp 36247 89
+ 36236 5
= 260 36249
imp 36250 89
all 36251
imp 36252 89
imp 36253 89
imp 36248 36254
imp 36255 89
imp 36256 109
imp 36244 36257
all 36258
spec 33321 267 33335
spec 36259 260 36260
spec 36229 1 36261
* 1890 283
s 36263
= 1889 36264
imp 36265 89
all 36266
imp 36267 89
* 1 36264
+ 36269 267
= 260 36270
imp 36271 89
all 36272
imp 36273 89
imp 36274 89
imp 36268 36275
imp 36276 89
= 2738 1890
imp 36278 89
all 36279
imp 36280 89
* 1764 260
s 36282
= 7 36283
imp 36284 89
all 36285
imp 36286 89
* 1 36283
+ 36288 5
= 267 36289
imp 36290 89
all 36291
imp 36292 89
imp 36293 89
imp 36287 36294
imp 36295 89
imp 36296 36227
imp 33109 36297
spec 35931 267 3301
spec 36298 260 36299
spec 97 940 3301
mp 36281 36300 36301
mp 36277 36302 3301
mp 1905 36262 36303
= 174 576
imp 36305 89
all 36306
imp 36307 89
* 1 576
+ 36309 17
= 283 36310
imp 36311 89
all 36312
imp 36313 89
imp 36314 89
imp 36308 36315
imp 36316 89
subst 36317 5 267 3301 3301
mp 36200 36304 36318
subst 36188 260 1 36319 3301
subst 36172 267 5 36173 36320
mp 1398 3301 36321
intro 36322
mp 35877 36155 36323
intro 36324
dne 36325
intro 36326
intro 36327
gen 36328
gen 36329
mp 16359 3301 36330
mp 35712 36331 3301
intro 36332
mp 35715 35875 36333
intro 36334
mp 35718 35863 36335
intro 36336
mp 35861 35862 36337
intro 36338
intro 36339
mp 35728 3301 3301
intro 36341
intro 36342
mp 35730 3301 36343
intro 36344
dne 36345
mp 35728 36340 36346
intro 36347
mp 35712 3301 3301
intro 36349
intro 36350
mp 35730 3301 36351
intro 36352
dne 36353
mp 35712 36348 36354
intro 36355
mp 35731 36356 3301
mp 35827 3301 36357
intro 36358
gen 36359
mp 35733 3301 36360
intro 36361
dne 36362
mp 35801 3301 36363
intro 36364
gen 36365
mp 35736 35775 36366
intro 36367
dne 36368
intro 36369
mp 812 3301 3301
intro 36371
intro 36372
mp 1156 3301 36373
intro 36374
dne 36375
mp 812 36370 36376
intro 36377
mp 1154 3301 3301
intro 36379
intro 36380
mp 1156 3301 36381
intro 36382
dne 36383
mp 1154 36378 36384
intro 36385
mp 1157 3301 3301
intro 36387
intro 36388
mp 1159 3301 36389
intro 36390
dne 36391
mp 1157 36386 36392
intro 36393
mp 1159 3301 35431
intro 36395
dne 36396
mp 1095 36394 36397
intro 36398
mp 1160 36399 3301
mp 35724 3301 36400
intro 36401
gen 36402
mp 1162 3301 36403
intro 36404
dne 36405
mp 35698 3301 36406
intro 36407
gen 36408
mp 1165 3301 36409
intro 36410
dne 36411
intro 36412
gen 36413
gen 36414
gen 36415
mp 1208 35672 36416
intro 36417
= 51 1088
imp 36419 89
all 36420
imp 36421 89
imp 36422 89
imp 1087 36423
imp 36424 89
= 51 470
imp 36426 89
all 36427
imp 36428 89
imp 36429 89
imp 459 36430
imp 36431 89
s 15527
+ 36433 1
= 36434 1105
imp 36435 89
all 36436
imp 36437 89
+ 1110 15527
= 51 36439
imp 36440 89
all 36441
imp 36442 89
imp 36443 89
imp 36438 36444
imp 36445 89
imp 36432 36446
imp 1099 36447
all 36448
all 36449
imp 36425 89
imp 36450 36451
imp 36452 89
imp 36453 89
imp 36425 36454
imp 36455 89
imp 36456 89
all 36457
imp 36458 89
spec 1132 51 3301
s 9820
= 222 36461
imp 36462 89
all 36463
imp 36464 89
* 1 36461
+ 36466 51
= 51 36467
imp 36468 89
all 36469
imp 36470 89
imp 36471 89
imp 36465 36472
imp 36473 89
* 173 51
s 36475
= 7 36476
imp 36477 89
all 36478
imp 36479 89
* 1 36476
+ 36481 5
= 51 36482
imp 36483 89
all 36484
imp 36485 89
imp 36486 89
imp 36480 36487
imp 36488 89
+ 31145 1
* 1103 51
s 36491
= 36490 36492
imp 36493 89
all 36494
imp 36495 89
* 1 36492
+ 36497 2342
= 51 36498
imp 36499 89
all 36500
imp 36501 89
imp 36502 89
imp 36496 36503
imp 36504 89
imp 36489 36505
imp 1099 36506
all 36507
all 36508
imp 36474 89
imp 36509 36510
imp 36511 89
imp 36512 89
imp 36474 36513
imp 36514 89
spec 36457 51 3301
+ 221 0
= 36517 36461
spec 36463 0 3301
= 36517 1
= 1 36461
= 36461 1
= 36461 198
refl 36461
law 36524
subst 36523 9820 51 9837 36525
subst 36522 221 11684 11727 36526
subst 36521 36461 11684 36527 36525
= 36517 26804
refl 36517
law 36530
subst 36529 221 11684 11727 36531
subst 36520 24131 11684 24135 36532
subst 36520 11684 36461 36528 36533
mp 36518 36519 36534
intro 36535
mp 36465 3301 36536
* 0 36461
+ 36538 51
= 51 36539
spec 36469 0 3301
= 1 36539
= 36539 1
= 36539 2267
= 36538 1
* 0 11684
spec 49 11684 3301
= 36538 48
refl 36538
law 36549
subst 36548 36461 11684 36527 36550
subst 36545 36546 0 36547 36551
refl 36539
law 36553
subst 36544 36538 0 36552 36554
subst 36543 9846 51 9847 36555
subst 36542 36539 51 36556 36554
mp 36540 36541 36557
intro 36558
mp 36471 36537 36559
intro 36560
mp 36474 3301 36561
imp 102 5770
imp 259 36563
spec 7740 0 7741
spec 36564 5 36565
mp 1099 36566 3301
mp 8749 36567 8751
mp 7822 7823 36568
intro 36569
dne 36570
intro 36571
intro 36572
gen 36573
gen 36574
mp 36509 3301 36575
mp 36474 36576 36561
intro 36577
mp 36512 36562 36578
intro 36579
mp 36515 36516 36580
intro 36581
mp 36459 36460 36582
intro 36583
gen 36584
mp 1135 36418 36585
intro 36586
imp 1715 89
all 36588
imp 36589 89
imp 36590 89
all 36591
imp 36592 89
imp 1080 36593
all 36594
imp 1659 89
all 36596
imp 36597 89
imp 36598 89
all 36599
imp 36600 89
ind 1080
+ 17725 15731
s 36603
+ 36604 1
= 36605 302
imp 36606 89
all 36607
imp 36608 89
+ 307 36603
= 267 36610
imp 36611 89
all 36612
imp 36613 89
imp 36614 89
imp 36609 36615
imp 36616 89
+ 17 1945
s 36618
+ 36619 1
= 36620 321
imp 36621 89
all 36622
imp 36623 89
+ 326 36618
= 283 36625
imp 36626 89
all 36627
imp 36628 89
imp 36629 89
imp 36624 36630
imp 36631 89
imp 36632 89
imp 36617 36633
imp 36634 89
imp 292 36635
imp 276 36636
imp 259 36637
all 36638
all 36639
all 36640
imp 237 1636
imp 36642 89
imp 36643 89
imp 36641 36644
imp 36645 89
imp 36646 89
imp 253 36647
imp 36648 89
imp 36649 89
imp 237 36650
imp 36651 89
imp 36652 89
all 36653
imp 36654 89
imp 36655 89
all 36656
imp 36657 89
imp 36658 89
all 36659
imp 36660 89
imp 36661 89
all 36662
imp 36663 89
imp 36664 89
all 36665
imp 36666 89
spec 36599 51 3301
spec 36665 0 3301
+ 17725 296
s 36670
+ 36671 1
= 36672 302
imp 36673 89
all 36674
imp 36675 89
+ 307 36670
= 267 36677
imp 36678 89
all 36679
imp 36680 89
imp 36681 89
imp 36676 36682
imp 36683 89
imp 36684 36633
imp 36685 89
imp 292 36686
imp 276 36687
imp 259 36688
all 36689
all 36690
all 36691
imp 36692 347
imp 36693 89
imp 36694 89
imp 253 36695
imp 36696 89
imp 36697 89
imp 237 36698
imp 36699 89
imp 36700 89
all 36701
imp 36702 89
imp 36703 89
all 36704
imp 36705 89
imp 36706 89
all 36707
imp 36708 89
imp 36709 89
all 36710
imp 36711 89
spec 368 5 3301
spec 36712 1 36713
mp 367 36669 36714
intro 36715
mp 36667 36668 36716
intro 36717
mp 36601 36602 36718
= 939 16300
imp 36720 89
all 36721
imp 36722 89
+ 16305 260
= 132 36724
imp 36725 89
all 36726
imp 36727 89
imp 36728 89
imp 36723 36729
imp 36730 89
imp 36731 17336
imp 36732 89
imp 36733 89
imp 24600 36734
imp 36735 89
imp 36736 89
imp 253 36737
imp 36738 89
imp 36739 89
imp 237 36740
imp 36741 89
imp 36742 89
all 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 24701 89
all 36761
imp 36762 89
imp 36763 89
all 36764
imp 36765 89
* 267 889
+ 36767 17694
s 36768
+ 36769 1
= 36770 16300
imp 36771 89
all 36772
imp 36773 89
+ 16305 36768
= 132 36775
imp 36776 89
all 36777
imp 36778 89
imp 36779 89
imp 36774 36780
imp 36781 89
imp 36782 17336
imp 36783 89
imp 36784 89
imp 24600 36785
imp 36786 89
imp 36787 89
imp 253 36788
imp 36789 89
imp 36790 89
imp 237 36791
imp 36792 89
imp 36793 89
all 36794
imp 36795 89
imp 36796 89
all 36797
imp 36798 89
imp 36799 89
all 36800
imp 36801 89
imp 36802 89
all 36803
imp 36804 89
imp 36805 89
all 36806
imp 36807 89
+ 15527 391
spec 36764 36809 3301
+ 5 10155
spec 36806 36811 3301
imp 1905 2790
imp 36813 89
imp 36814 89
imp 1888 36815
imp 36816 89
imp 36817 89
imp 253 36818
imp 36819 89
imp 36820 89
imp 237 36821
imp 36822 89
imp 36823 89
all 36824
imp 36825 89
imp 36826 89
all 36827
imp 36828 89
imp 36829 89
all 36830
imp 36831 89
imp 36832 89
all 36833
imp 36834 89
* 293 283
+ 36767 36836
s 36837
+ 36838 1
= 36839 16300
imp 36840 89
all 36841
imp 36842 89
+ 16305 36837
= 132 36844
imp 36845 89
all 36846
imp 36847 89
imp 36848 89
imp 36843 36849
imp 36850 89
+ 267 18018
s 36852
+ 36853 1
= 36854 16315
imp 36855 89
all 36856
imp 36857 89
+ 16320 36852
= 17 36859
imp 36860 89
all 36861
imp 36862 89
imp 36863 89
imp 36858 36864
imp 36865 89
imp 36866 89
imp 36851 36867
imp 36868 89
imp 36869 89
imp 24600 36870
imp 36871 89
imp 36872 89
imp 253 36873
imp 36874 89
imp 36875 89
imp 237 36876
imp 36877 89
imp 36878 89
all 36879
imp 36880 89
imp 36881 89
all 36882
imp 36883 89
imp 36884 89
all 36885
imp 36886 89
imp 36887 89
all 36888
imp 36889 89
imp 36835 36890
* 260 896
+ 36892 15020
s 36893
+ 36894 1
= 36895 16874
imp 36896 89
all 36897
imp 36898 89
+ 16879 36893
= 132 36900
imp 36901 89
all 36902
imp 36903 89
imp 36904 89
imp 36899 36905
imp 36906 89
+ 260 27406
s 36908
+ 36909 1
= 36910 16889
imp 36911 89
all 36912
imp 36913 89
+ 16894 36908
= 17 36915
imp 36916 89
all 36917
imp 36918 89
imp 36919 89
imp 36914 36920
imp 36921 89
imp 36922 89
imp 36907 36923
imp 36924 89
imp 36925 89
imp 24666 36926
imp 36927 89
imp 36928 89
imp 253 36929
imp 36930 89
imp 36931 89
imp 237 36932
imp 36933 89
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
imp 36943 89
all 36944
imp 36945 89
imp 1818 36946
all 36947
imp 893 3139
all 36949
all 36950
all 36951
imp 36952 975
imp 36953 89
imp 36954 89
imp 253 36955
imp 36956 89
imp 36957 89
imp 237 36958
imp 36959 89
imp 36960 89
all 36961
imp 36962 89
imp 36963 89
all 36964
imp 36965 89
imp 36966 89
all 36967
imp 36968 89
imp 36969 89
all 36970
imp 36971 89
* 896 283
+ 27437 36973
s 36974
+ 36975 1
= 36976 1012
imp 36977 89
all 36978
imp 36979 89
+ 1017 36974
= 132 36981
imp 36982 89
all 36983
imp 36984 89
imp 36985 89
imp 36980 36986
imp 36987 89
+ 260 17716
s 36989
+ 36990 1
= 36991 1031
imp 36992 89
all 36993
imp 36994 89
+ 1036 36989
= 17 36996
imp 36997 89
all 36998
imp 36999 89
imp 37000 89
imp 36995 37001
imp 37002 89
imp 37003 89
imp 36988 37004
imp 37005 89
imp 37006 89
imp 24745 37007
imp 37008 89
imp 37009 89
imp 253 37010
imp 37011 89
imp 37012 89
imp 237 37013
imp 37014 89
imp 37015 89
all 37016
imp 37017 89
imp 37018 89
all 37019
imp 37020 89
imp 37021 89
all 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
imp 36972 37027
all 37028
all 37029
imp 893 24823
all 37031
all 37032
all 37033
imp 37034 975
imp 37035 89
imp 37036 89
imp 253 37037
imp 37038 89
imp 37039 89
imp 237 37040
imp 37041 89
imp 37042 89
all 37043
imp 37044 89
imp 37045 89
all 37046
imp 37047 89
imp 37048 89
all 37049
imp 37050 89
imp 37051 89
all 37052
imp 37053 89
* 260 1722
+ 37055 1006
s 37056
+ 37057 1
= 37058 1012
imp 37059 89
all 37060
imp 37061 89
+ 1017 37056
= 132 37063
imp 37064 89
all 37065
imp 37066 89
imp 37067 89
imp 37062 37068
imp 37069 89
+ 260 9306
s 37071
+ 37072 1
= 37073 1031
imp 37074 89
all 37075
imp 37076 89
+ 1036 37071
= 17 37078
imp 37079 89
all 37080
imp 37081 89
imp 37082 89
imp 37077 37083
imp 37084 89
imp 37085 89
imp 37070 37086
imp 37087 89
imp 37088 89
imp 24827 37089
imp 37090 89
imp 37091 89
imp 253 37092
imp 37093 89
imp 37094 89
imp 237 37095
imp 37096 89
imp 37097 89
all 37098
imp 37099 89
imp 37100 89
all 37101
imp 37102 89
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
all 37107
imp 37108 89
imp 37054 37109
all 37110
all 37111
all 37112
spec 1073 132 3301
spec 37113 117 37114
spec 37030 17 37115
spec 36948 5 37116
spec 36891 1 37117
mp 995 37118 3301
mp 1068 36812 37119
intro 37120
mp 36808 36810 37121
intro 37122
mp 36766 3301 37123
intro 37124
gen 37125
mp 1076 3301 37126
intro 37127
dne 37128
mp 36760 3301 37129
intro 37130
gen 37131
mp 1079 3301 37132
intro 37133
dne 37134
intro 37135
gen 37136
mp 36595 36719 37137
gen 37138
gen 37139
mp 1083 36587 37140
intro 37141
* 260 889
+ 267 37143
s 37144
+ 37145 1
= 37146 16315
imp 37147 89
all 37148
imp 37149 89
+ 16320 37144
= 17 37151
imp 37152 89
all 37153
imp 37154 89
imp 37155 89
imp 37150 37156
imp 37157 89
imp 37158 89
imp 36782 37159
imp 37160 89
imp 37161 89
imp 24600 37162
imp 37163 89
imp 37164 89
imp 253 37165
imp 37166 89
imp 37167 89
imp 237 37168
imp 37169 89
imp 37170 89
all 37171
imp 37172 89
imp 37173 89
all 37174
imp 37175 89
imp 37176 89
all 37177
imp 37178 89
imp 37179 89
all 37180
imp 37181 89
* 295 896
+ 37183 17704
s 37184
+ 37185 1
= 37186 16874
imp 37187 89
all 37188
imp 37189 89
+ 16879 37184
= 132 37191
imp 37192 89
all 37193
imp 37194 89
imp 37195 89
imp 37190 37196
imp 37197 89
* 267 896
+ 295 37199
s 37200
+ 37201 1
= 37202 16889
imp 37203 89
all 37204
imp 37205 89
+ 16894 37200
= 17 37207
imp 37208 89
all 37209
imp 37210 89
imp 37211 89
imp 37206 37212
imp 37213 89
imp 37214 89
imp 37198 37215
imp 37216 89
imp 37217 89
imp 24666 37218
imp 37219 89
imp 37220 89
imp 253 37221
imp 37222 89
imp 37223 89
imp 237 37224
imp 37225 89
imp 37226 89
all 37227
imp 37228 89
imp 37229 89
all 37230
imp 37231 89
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
all 37236
imp 37237 89
* 293 894
* 896 295
+ 37239 37240
s 37241
+ 37242 1
= 37243 17001
imp 37244 89
all 37245
imp 37246 89
+ 17006 37241
= 132 37248
imp 37249 89
all 37250
imp 37251 89
imp 37252 89
imp 37247 37253
imp 37254 89
* 295 894
+ 293 37256
s 37257
+ 37258 1
= 37259 17016
imp 37260 89
all 37261
imp 37262 89
+ 17021 37257
= 17 37264
imp 37265 89
all 37266
imp 37267 89
imp 37268 89
imp 37263 37269
imp 37270 89
imp 37271 89
imp 37255 37272
imp 37273 89
imp 37274 89
imp 31524 37275
imp 37276 89
imp 37277 89
imp 253 37278
imp 37279 89
imp 37280 89
imp 237 37281
imp 37282 89
imp 37283 89
all 37284
imp 37285 89
imp 37286 89
all 37287
imp 37288 89
imp 37289 89
all 37290
imp 37291 89
imp 37292 89
all 37293
imp 37294 89
= 255 3236
imp 37296 89
all 37297
imp 37298 89
imp 37299 2717
all 37300
all 37301
all 37302
* 889 1722
* 894 293
+ 37304 37305
s 37306
+ 37307 1
* 33020 117
s 37309
= 37308 37310
imp 37311 89
all 37312
imp 37313 89
* 1 37310
+ 37315 37306
= 132 37316
imp 37317 89
all 37318
imp 37319 89
imp 37320 89
imp 37314 37321
imp 37322 89
* 293 1722
+ 889 37324
s 37325
+ 37326 1
* 33020 5
s 37328
= 37327 37329
imp 37330 89
all 37331
imp 37332 89
* 1 37329
+ 37334 37325
= 17 37335
imp 37336 89
all 37337
imp 37338 89
imp 37339 89
imp 37333 37340
imp 37341 89
imp 37342 89
imp 37323 37343
imp 37344 89
imp 37345 89
imp 37303 37346
imp 37347 89
imp 37348 89
imp 253 37349
imp 37350 89
imp 37351 89
imp 237 37352
imp 37353 89
imp 37354 89
all 37355
imp 37356 89
imp 37357 89
all 37358
imp 37359 89
imp 37360 89
all 37361
imp 37362 89
imp 37363 89
all 37364
imp 37365 89
= 37186 16889
imp 37367 89
all 37368
imp 37369 89
+ 16894 37184
= 17 37371
imp 37372 89
all 37373
imp 37374 89
imp 37375 89
imp 37370 37376
imp 37377 89
imp 17351 832
all 37379
all 37380
imp 37381 89
imp 37378 37382
imp 37383 89
imp 37384 89
all 37385
imp 37386 89
imp 37387 89
all 37388
= 255 17016
imp 37390 89
all 37391
imp 37392 89
+ 17021 117
= 17 37394
imp 37395 89
all 37396
imp 37397 89
imp 37398 89
imp 37393 37399
imp 37400 89
imp 863 477
imp 35988 37402
all 37403
all 37404
imp 37405 89
imp 37401 37406
imp 37407 89
imp 37408 89
all 37409
imp 37410 89
imp 37411 89
all 37412
imp 37413 89
+ 15544 11178
imp 36003 477
imp 816 37416
all 37417
all 37418
imp 37419 89
imp 812 37420
imp 37421 89
imp 37422 89
all 37423
imp 37424 89
imp 37425 89
all 37426
imp 37427 89
all 37428
= 896 824
imp 37430 89
all 37431
imp 37432 89
imp 37433 89
imp 822 37434
imp 37435 89
imp 37436 477
imp 816 37437
all 37438
all 37439
imp 37440 89
imp 812 37441
imp 37442 89
imp 37443 89
all 37444
imp 37445 89
imp 37446 89
all 37447
imp 37448 89
all 37449
all 37450
spec 847 117 3301
spec 37451 17 37452
spec 37429 938 37453
spec 37414 37415 37454
imp 32850 8975
all 37456
all 37457
all 37458
* 896 1720
* 1722 889
+ 37460 37461
s 37462
+ 37463 1
s 2422
* 37465 117
s 37466
= 37464 37467
imp 37468 89
all 37469
imp 37470 89
* 1 37467
+ 37472 37462
= 132 37473
imp 37474 89
all 37475
imp 37476 89
imp 37477 89
imp 37471 37478
imp 37479 89
* 889 1720
+ 896 37481
s 37482
+ 37483 1
* 37465 5
s 37485
= 37484 37486
imp 37487 89
all 37488
imp 37489 89
* 1 37486
+ 37491 37482
= 17 37492
imp 37493 89
all 37494
imp 37495 89
imp 37496 89
imp 37490 37497
imp 37498 89
imp 37499 89
imp 37480 37500
imp 37501 89
imp 37502 89
imp 37459 37503
imp 37504 89
imp 37505 89
imp 253 37506
imp 37507 89
imp 37508 89
imp 237 37509
imp 37510 89
imp 37511 89
all 37512
imp 37513 89
imp 37514 89
all 37515
imp 37516 89
imp 37517 89
all 37518
imp 37519 89
imp 37520 89
all 37521
imp 37522 89
= 255 3144
imp 37524 89
all 37525
imp 37526 89
imp 37527 4183
all 37528
all 37529
all 37530
* 894 2680
* 1720 896
+ 37532 37533
s 37534
+ 37535 1
s 3359
* 37537 117
s 37538
= 37536 37539
imp 37540 89
all 37541
imp 37542 89
* 1 37539
+ 37544 37534
= 132 37545
imp 37546 89
all 37547
imp 37548 89
imp 37549 89
imp 37543 37550
imp 37551 89
* 896 2680
+ 894 37553
s 37554
+ 37555 1
* 37537 5
s 37557
= 37556 37558
imp 37559 89
all 37560
imp 37561 89
* 1 37558
+ 37563 37554
= 17 37564
imp 37565 89
all 37566
imp 37567 89
imp 37568 89
imp 37562 37569
imp 37570 89
imp 37571 89
imp 37552 37572
imp 37573 89
imp 37574 89
imp 37531 37575
imp 37576 89
imp 37577 89
imp 253 37578
imp 37579 89
imp 37580 89
imp 237 37581
imp 37582 89
imp 37583 89
all 37584
imp 37585 89
imp 37586 89
all 37587
imp 37588 89
imp 37589 89
all 37590
imp 37591 89
imp 37592 89
all 37593
imp 37594 89
= 174 3359
imp 37596 89
all 37597
imp 37598 89
imp 37599 832
all 37600
all 37601
imp 37602 89
imp 37342 37603
imp 37604 89
imp 37605 89
all 37606
imp 37607 89
imp 37608 89
all 37609
= 255 37486
imp 37611 89
all 37612
imp 37613 89
+ 37491 117
= 17 37615
imp 37616 89
all 37617
imp 37618 89
imp 37619 89
imp 37614 37620
imp 37621 89
= 174 3236
imp 37623 89
all 37624
imp 37625 89
imp 37626 37402
all 37627
all 37628
imp 37629 89
imp 37622 37630
imp 37631 89
imp 37632 89
all 37633
imp 37634 89
imp 37635 89
all 37636
imp 37637 89
spec 37429 1890 37453
spec 37638 37144 37639
= 255 4114
imp 37641 89
all 37642
imp 37643 89
imp 37644 4289
all 37645
all 37646
all 37647
* 1722 2678
* 2680 894
+ 37649 37650
s 37651
+ 37652 1
s 3236
* 37654 117
s 37655
= 37653 37656
imp 37657 89
all 37658
imp 37659 89
* 1 37656
+ 37661 37651
= 132 37662
imp 37663 89
all 37664
imp 37665 89
imp 37666 89
imp 37660 37667
imp 37668 89
* 894 2678
+ 1722 37670
s 37671
+ 37672 1
* 37654 5
s 37674
= 37673 37675
imp 37676 89
all 37677
imp 37678 89
* 1 37675
+ 37680 37671
= 17 37681
imp 37682 89
all 37683
imp 37684 89
imp 37685 89
imp 37679 37686
imp 37687 89
imp 37688 89
imp 37669 37689
imp 37690 89
imp 37691 89
imp 37648 37692
imp 37693 89
imp 37694 89
imp 253 37695
imp 37696 89
imp 37697 89
imp 237 37698
imp 37699 89
imp 37700 89
all 37701
imp 37702 89
imp 37703 89
all 37704
imp 37705 89
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
all 37710
imp 37711 89
= 255 3767
imp 37713 89
all 37714
imp 37715 89
imp 37716 4464
all 37717
all 37718
all 37719
* 1720 3216
* 2678 1722
+ 37721 37722
s 37723
+ 37724 1
s 4820
* 37726 117
s 37727
= 37725 37728
imp 37729 89
all 37730
imp 37731 89
* 1 37728
+ 37733 37723
= 132 37734
imp 37735 89
all 37736
imp 37737 89
imp 37738 89
imp 37732 37739
imp 37740 89
* 1722 3216
+ 1720 37742
s 37743
+ 37744 1
* 37726 5
s 37746
= 37745 37747
imp 37748 89
all 37749
imp 37750 89
* 1 37747
+ 37752 37743
= 17 37753
imp 37754 89
all 37755
imp 37756 89
imp 37757 89
imp 37751 37758
imp 37759 89
imp 37760 89
imp 37741 37761
imp 37762 89
imp 37763 89
imp 37720 37764
imp 37765 89
imp 37766 89
imp 253 37767
imp 37768 89
imp 37769 89
imp 237 37770
imp 37771 89
imp 37772 89
all 37773
imp 37774 89
imp 37775 89
all 37776
imp 37777 89
imp 37778 89
all 37779
imp 37780 89
imp 37781 89
all 37782
imp 37783 89
= 267 230
imp 37785 89
all 37786
imp 37787 89
imp 37788 89
imp 228 37789
imp 37790 89
= 889 269
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
imp 266 37796
imp 37797 89
= 889 4262
imp 37799 89
all 37800
imp 37801 89
imp 37802 89
imp 4261 37803
imp 37804 89
imp 37805 4285
imp 37806 89
imp 292 37807
imp 37798 37808
imp 37644 37809
all 37810
all 37811
all 37812
= 267 37662
imp 37814 89
all 37815
imp 37816 89
imp 37817 89
imp 37660 37818
imp 37819 89
imp 37820 37689
imp 37821 89
imp 37822 89
imp 37813 37823
imp 37824 89
imp 37825 89
imp 253 37826
imp 37827 89
imp 37828 89
imp 37791 37829
imp 37830 89
imp 37831 89
all 37832
imp 37833 89
imp 37834 89
all 37835
imp 37836 89
imp 37837 89
all 37838
imp 37839 89
spec 37782 117 3301
= 4150 32635
imp 37842 89
all 37843
imp 37844 89
+ 32640 4148
= 293 37846
imp 37847 89
all 37848
imp 37849 89
imp 37850 89
imp 37845 37851
imp 37852 89
imp 37853 4179
imp 37854 89
imp 292 37855
imp 32621 37856
imp 37527 37857
all 37858
all 37859
all 37860
* 37537 283
s 37862
= 37536 37863
imp 37864 89
all 37865
imp 37866 89
* 1 37863
+ 37868 37534
= 260 37869
imp 37870 89
all 37871
imp 37872 89
imp 37873 89
imp 37867 37874
imp 37875 89
imp 37876 37572
imp 37877 89
imp 37878 89
imp 37861 37879
imp 37880 89
imp 37881 89
imp 253 37882
imp 37883 89
imp 37884 89
imp 32594 37885
imp 37886 89
imp 37887 89
all 37888
imp 37889 89
imp 37890 89
all 37891
imp 37892 89
spec 37838 17 3301
= 222 33477
imp 37895 89
all 37896
imp 37897 89
+ 33482 51
= 283 37899
imp 37900 89
all 37901
imp 37902 89
imp 37903 89
imp 37898 37904
imp 37905 89
= 117 246
imp 37907 89
all 37908
imp 37909 89
imp 37910 89
imp 244 37911
imp 37912 89
* 254 267
s 37914
= 174 37915
imp 37916 89
all 37917
imp 37918 89
* 1 37915
+ 37920 17
= 295 37921
imp 37922 89
all 37923
imp 37924 89
imp 37925 89
imp 37919 37926
imp 37927 89
* 300 267
s 37929
= 8943 37930
imp 37931 89
all 37932
imp 37933 89
* 1 37930
+ 37935 8941
= 295 37936
imp 37937 89
all 37938
imp 37939 89
imp 37940 89
imp 37934 37941
imp 37942 89
= 260 8963
imp 37944 89
all 37945
imp 37946 89
imp 37947 89
imp 8962 37948
imp 37949 89
imp 37950 89
imp 37943 37951
imp 37952 89
imp 33607 37953
imp 37928 37954
imp 32850 37955
all 37956
all 37957
all 37958
* 37465 132
s 37960
= 37464 37961
imp 37962 89
all 37963
imp 37964 89
* 1 37961
+ 37966 37462
= 283 37967
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
imp 37965 37972
imp 37973 89
= 117 37492
imp 37975 89
all 37976
imp 37977 89
imp 37978 89
imp 37490 37979
imp 37980 89
imp 37981 89
imp 37974 37982
imp 37983 89
imp 37984 89
imp 37959 37985
imp 37986 89
imp 37987 89
imp 37913 37988
imp 37989 89
imp 37990 89
imp 37906 37991
imp 37992 89
imp 37993 89
all 37994
imp 37995 89
spec 37891 5 3301
spec 37994 1 3301
= 238 2422
imp 37999 89
all 38000
imp 38001 89
* 51 295
s 38003
= 7 38004
imp 38005 89
all 38006
imp 38007 89
* 1 38004
+ 38009 5
= 293 38010
imp 38011 89
all 38012
imp 38013 89
imp 38014 89
imp 38008 38015
imp 38016 89
imp 38017 33502
imp 38002 38018
imp 36003 32090
imp 37599 38020
all 38021
spec 38022 0 3301
spec 38019 51 38023
spec 373 889 3301
mp 20640 38024 38025
mp 32392 38026 3301
mp 237 3301 38027
= 238 32581
imp 38029 89
all 38030
imp 38031 89
+ 32586 0
= 260 38033
imp 38034 89
all 38035
imp 38036 89
imp 38037 89
imp 38032 38038
imp 38039 89
= 7 32464
imp 38041 89
all 38042
imp 38043 89
+ 32469 5
= 267 38045
imp 38046 89
all 38047
imp 38048 89
imp 38049 89
imp 38044 38050
imp 38051 89
imp 38052 33563
imp 38002 38053
spec 37601 0 3301
spec 38054 0 38055
mp 20640 38056 38025
mp 38040 38057 3301
mp 253 3301 38058
= 17 1722
imp 38060 89
= 35898 3236
imp 38062 89
all 38063
imp 38064 89
+ 1177 1
= 38066 4820
imp 38067 89
all 38068
imp 38069 89
* 1177 896
s 38071
= 7 38072
imp 38073 89
all 38074
imp 38075 89
* 1 38072
+ 38077 5
= 894 38078
imp 38079 89
all 38080
imp 38081 89
imp 38082 89
imp 38076 38083
imp 38084 89
= 7 32756
imp 38086 89
all 38087
imp 38088 89
+ 32761 5
= 295 38090
imp 38091 89
all 38092
imp 38093 89
imp 38094 89
imp 38089 38095
imp 38096 89
imp 38085 38097
imp 38070 38098
+ 3119 5956
= 174 3144
imp 38101 89
all 38102
imp 38103 89
imp 36089 863
imp 38104 38105
all 38106
spec 38107 173 3301
spec 38099 38100 38108
= 38066 6
imp 38110 89
all 38111
imp 38112 89
imp 5738 38113
spec 180 173 3301
spec 38114 1722 38115
mp 14919 38116 3301
mp 38065 38109 38117
= 2700 32635
imp 38119 89
all 38120
imp 38121 89
+ 32640 2698
= 293 38123
imp 38124 89
all 38125
imp 38126 89
imp 38127 89
imp 38122 38128
imp 38129 89
imp 38130 89
imp 32422 38131
= 708 2680
imp 38133 89
all 38134
imp 38135 89
* 707 896
s 38137
= 255 38138
imp 38139 89
all 38140
imp 38141 89
* 1 38138
+ 38143 117
= 894 38144
imp 38145 89
all 38146
imp 38147 89
imp 38148 89
imp 38142 38149
imp 38150 89
= 7 32704
imp 38152 89
all 38153
imp 38154 89
+ 32709 5
= 889 38156
imp 38157 89
all 38158
imp 38159 89
imp 38160 89
imp 38155 38161
imp 38162 89
* 117 3216
+ 38164 5983
s 38165
+ 38166 1
= 38167 38072
imp 38168 89
all 38169
imp 38170 89
+ 38077 38165
= 894 38172
imp 38173 89
all 38174
imp 38175 89
imp 38176 89
imp 38171 38177
imp 38178 89
+ 117 3217
s 38180
+ 38181 1
= 38182 32738
imp 38183 89
all 38184
imp 38185 89
+ 32743 38180
= 889 38187
imp 38188 89
all 38189
imp 38190 89
imp 38191 89
imp 38186 38192
imp 38193 89
imp 38194 89
imp 38179 38195
imp 38196 89
imp 38163 38197
imp 38151 38198
imp 38136 38199
= 956 2678
imp 38201 89
all 38202
imp 38203 89
* 709 894
s 38205
= 174 38206
imp 38207 89
all 38208
imp 38209 89
* 1 38206
+ 38211 17
= 1722 38212
imp 38213 89
all 38214
imp 38215 89
imp 38216 89
imp 38210 38217
imp 38218 89
= 7 32781
imp 38220 89
all 38221
imp 38222 89
+ 32786 5
= 896 38224
imp 38225 89
all 38226
imp 38227 89
imp 38228 89
imp 38223 38229
imp 38230 89
* 9069 894
s 38232
= 4150 38233
imp 38234 89
all 38235
imp 38236 89
* 1 38233
+ 38238 4148
= 1722 38239
imp 38240 89
all 38241
imp 38242 89
imp 38243 89
imp 38237 38244
imp 38245 89
= 4166 32811
imp 38247 89
all 38248
imp 38249 89
+ 32816 4164
= 896 38251
imp 38252 89
all 38253
imp 38254 89
imp 38255 89
imp 38250 38256
imp 38257 89
imp 38258 89
imp 38246 38259
imp 38260 89
imp 38231 38261
imp 38219 38262
imp 38204 38263
all 38264
* 254 1722
s 38266
= 174 38267
imp 38268 89
all 38269
imp 38270 89
* 1 38267
+ 38272 17
= 1720 38273
imp 38274 89
all 38275
imp 38276 89
imp 38277 89
imp 38271 38278
imp 38279 89
= 7 32852
imp 38281 89
all 38282
imp 38283 89
+ 32857 5
= 894 38285
imp 38286 89
all 38287
imp 38288 89
imp 38289 89
imp 38284 38290
imp 38291 89
* 300 1722
s 38293
= 4257 38294
imp 38295 89
all 38296
imp 38297 89
* 1 38294
+ 38299 4255
= 1720 38300
imp 38301 89
all 38302
imp 38303 89
imp 38304 89
imp 38298 38305
imp 38306 89
= 4272 32879
imp 38308 89
all 38309
imp 38310 89
+ 32884 4270
= 894 38312
imp 38313 89
all 38314
imp 38315 89
imp 38316 89
imp 38311 38317
imp 38318 89
imp 38319 89
imp 38307 38320
imp 38321 89
imp 38292 38322
imp 38280 38323
imp 17595 38324
all 38325
all 38326
spec 38327 17 3301
spec 38265 5 38328
spec 38200 1 38329
mp 14919 38330 3301
all 38107
= 174 4114
imp 38333 89
all 38334
imp 38335 89
* 173 1722
s 38337
= 7 38338
imp 38339 89
all 38340
imp 38341 89
* 1 38338
+ 38343 5
= 1720 38344
imp 38345 89
all 38346
imp 38347 89
imp 38348 89
imp 38342 38349
imp 38350 89
imp 38351 36003
imp 38336 38352
all 38353
all 38354
= 708 4820
imp 38356 89
all 38357
imp 38358 89
= 7 38138
imp 38360 89
all 38361
imp 38362 89
+ 38143 5
= 894 38364
imp 38365 89
all 38366
imp 38367 89
imp 38368 89
imp 38363 38369
imp 38370 89
imp 32732 38371
imp 38359 38372
imp 38355 38373
= 174 3767
imp 38375 89
all 38376
imp 38377 89
* 173 1720
s 38379
= 7 38380
imp 38381 89
all 38382
imp 38383 89
* 1 38380
+ 38385 5
= 2680 38386
imp 38387 89
all 38388
imp 38389 89
imp 38390 89
imp 38384 38391
imp 38392 89
imp 38393 36026
imp 38378 38394
all 38395
all 38396
imp 863 36089
imp 38104 38398
imp 38397 38399
all 38400
* 173 2680
s 38402
= 7 38403
imp 38404 89
all 38405
imp 38406 89
* 1 38403
+ 38408 5
= 2678 38409
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
imp 38407 38414
imp 38415 89
imp 38416 36050
imp 659 38417
all 38418
all 38419
imp 36003 38351
imp 871 38421
imp 38420 38422
all 38423
all 38424
* 173 2678
s 38426
= 7 38427
imp 38428 89
all 38429
imp 38430 89
* 1 38427
+ 38432 5
= 3216 38433
imp 38434 89
all 38435
imp 38436 89
imp 38437 89
imp 38431 38438
imp 38439 89
= 1722 667
imp 38441 89
all 38442
imp 38443 89
imp 38444 89
imp 665 38445
imp 38446 89
imp 38440 38447
imp 659 38448
all 38449
all 38450
= 896 777
imp 38452 89
all 38453
imp 38454 89
imp 38455 89
imp 775 38456
imp 38457 89
imp 38458 38393
imp 871 38459
imp 38451 38460
all 38461
all 38462
all 38463
* 173 3216
s 38465
= 7 38466
imp 38467 89
all 38468
imp 38469 89
* 1 38466
+ 38471 5
= 3317 38472
imp 38473 89
all 38474
imp 38475 89
imp 38476 89
imp 38470 38477
imp 38478 89
imp 38479 674
imp 659 38480
all 38481
all 38482
imp 878 38416
imp 871 38484
imp 38483 38485
all 38486
all 38487
all 38488
all 38489
= 3097 856
imp 38491 89
all 38492
imp 38493 89
imp 38494 89
imp 854 38495
imp 38496 89
imp 38497 674
imp 659 38498
all 38499
all 38500
= 3216 667
imp 38502 89
all 38503
imp 38504 89
imp 38505 89
imp 665 38506
imp 38507 89
imp 878 38508
imp 871 38509
imp 38501 38510
all 38511
all 38512
all 38513
all 38514
all 38515
spec 887 889 3301
spec 38516 293 38517
spec 38490 260 38518
spec 38464 283 38519
spec 38425 3359 38520
spec 38401 17 38521
spec 38374 5 38522
mp 38332 38523 3301
mp 37299 38524 3301
mp 276 38525 3301
mp 32407 38331 38526
imp 36026 674
imp 38104 38528
all 38529
all 38530
imp 36050 831
imp 38336 38532
all 38533
all 38534
* 707 283
s 38536
= 7 38537
imp 38538 89
all 38539
imp 38540 89
* 1 38537
+ 38542 5
= 260 38543
imp 38544 89
all 38545
imp 38546 89
imp 38547 89
imp 38541 38548
imp 38549 89
imp 38550 38163
imp 38359 38551
imp 38535 38552
imp 38378 38105
all 38554
all 38555
imp 674 36026
imp 38104 38557
imp 38556 38558
all 38559
imp 659 38352
all 38561
all 38562
imp 831 36050
imp 871 38564
imp 38563 38565
all 38566
all 38567
= 896 667
imp 38569 89
all 38570
imp 38571 89
imp 38572 89
imp 665 38573
imp 38574 89
imp 38393 38575
imp 659 38576
all 38577
all 38578
= 293 777
imp 38580 89
all 38581
imp 38582 89
imp 38583 89
imp 775 38584
imp 38585 89
imp 38586 36089
imp 871 38587
imp 38579 38588
all 38589
all 38590
all 38591
imp 38416 674
imp 659 38593
all 38594
all 38595
imp 878 38351
imp 871 38597
imp 38596 38598
all 38599
all 38600
all 38601
all 38602
= 3216 856
imp 38604 89
all 38605
imp 38606 89
imp 38607 89
imp 854 38608
imp 38609 89
imp 38610 674
imp 659 38611
all 38612
all 38613
= 2680 667
imp 38615 89
all 38616
imp 38617 89
imp 38618 89
imp 665 38619
imp 38620 89
imp 878 38621
imp 871 38622
imp 38614 38623
all 38624
all 38625
all 38626
all 38627
all 38628
spec 887 295 3301
spec 38629 267 38630
spec 38603 132 38631
spec 38592 117 38632
spec 38568 3359 38633
spec 38560 17 38634
spec 38553 1 38635
mp 38531 38636 3301
mp 37299 38637 3301
mp 292 38638 3301
mp 33062 38527 38639
mp 32422 3301 3301
intro 38641
intro 38642
mp 38132 38640 38643
intro 38644
dne 38645
mp 32422 38118 38646
mp 2696 3301 38647
= 7 32738
imp 38649 89
all 38650
imp 38651 89
+ 32743 5
= 889 38653
imp 38654 89
all 38655
imp 38656 89
imp 38657 89
imp 38652 38658
imp 38659 89
* 1177 283
s 38661
= 7 38662
imp 38663 89
all 38664
imp 38665 89
* 1 38662
+ 38667 5
= 260 38668
imp 38669 89
all 38670
imp 38671 89
imp 38672 89
imp 38666 38673
imp 38674 89
imp 38660 38675
imp 38070 38676
* 1 2680
+ 5 38678
spec 38530 173 3301
spec 38677 38679 38680
mp 38065 38681 38117
mp 38130 3301 3301
intro 38683
intro 38684
mp 38132 38640 38685
intro 38686
dne 38687
mp 38130 38682 38688
mp 2712 38648 38689
intro 38690
intro 38691
= 118 1720
imp 38693 89
all 38694
imp 38695 89
imp 8077 5738
imp 769 38697
spec 215 17 3301
spec 38698 1722 38699
imp 21461 769
spec 405 17 3301
spec 38701 1722 38702
mp 37299 38703 3301
mp 38696 38700 38704
mp 38061 38705 3301
mp 14919 38692 38706
mp 2715 3301 38707
intro 38708
* 2678 17
+ 38164 38710
s 38711
+ 38712 1
* 22709 267
s 38714
= 38713 38715
imp 38716 89
all 38717
imp 38718 89
* 1 38715
+ 38720 38711
= 295 38721
imp 38722 89
all 38723
imp 38724 89
imp 38725 89
imp 38719 38726
imp 38727 89
+ 117 8940
s 38729
+ 38730 1
* 22709 283
s 38732
= 38731 38733
imp 38734 89
all 38735
imp 38736 89
* 1 38733
+ 38738 38729
= 260 38739
imp 38740 89
all 38741
imp 38742 89
imp 38743 89
imp 38737 38744
imp 38745 89
imp 38746 89
imp 38728 38747
imp 38748 89
subst 16466 17 1722 3301 16596
+ 3217 38710
s 38751
+ 38752 1
* 37726 267
s 38754
= 38753 38755
imp 38756 89
all 38757
imp 38758 89
* 1 38755
+ 38760 38751
= 295 38761
imp 38762 89
all 38763
imp 38764 89
imp 38765 89
imp 38759 38766
imp 38767 89
+ 5 8940
s 38769
+ 38770 1
* 37726 283
s 38772
= 38771 38773
imp 38774 89
all 38775
imp 38776 89
* 1 38773
+ 38778 38769
= 260 38779
imp 38780 89
all 38781
imp 38782 89
imp 38783 89
imp 38777 38784
imp 38785 89
imp 38786 89
imp 38768 38787
imp 38788 89
* 3236 260
s 38790
= 174 38791
imp 38792 89
all 38793
imp 38794 89
* 1 38791
+ 38796 17
= 267 38797
imp 38798 89
all 38799
imp 38800 89
imp 38801 89
imp 38795 38802
imp 38803 89
= 3360 38791
imp 38805 89
all 38806
imp 38807 89
+ 38796 1722
= 267 38809
imp 38810 89
all 38811
imp 38812 89
imp 38813 89
imp 38808 38814
imp 38815 89
* 4820 267
s 38817
= 4643 38818
imp 38819 89
all 38820
imp 38821 89
* 1 38818
+ 38823 1720
= 295 38824
imp 38825 89
all 38826
imp 38827 89
imp 38828 89
imp 38822 38829
imp 38830 89
= 7 38818
imp 38832 89
all 38833
imp 38834 89
+ 38823 5
= 295 38836
imp 38837 89
all 38838
imp 38839 89
imp 38840 89
imp 38835 38841
imp 38842 89
= 1722 1
imp 38843 38844
imp 38831 38845
* 3144 295
s 38847
= 174 38848
imp 38849 89
all 38850
imp 38851 89
* 1 38848
+ 38853 17
= 293 38854
imp 38855 89
all 38856
imp 38857 89
imp 38858 89
imp 38852 38859
imp 38860 89
= 7 38848
imp 38862 89
all 38863
imp 38864 89
+ 38853 5
= 293 38866
imp 38867 89
all 38868
imp 38869 89
imp 38870 89
imp 38865 38871
imp 38872 89
imp 38873 109
imp 38861 38874
all 38875
imp 32877 109
imp 32499 38877
all 38878
all 38879
= 896 610
imp 38881 89
all 38882
imp 38883 89
imp 38884 89
imp 609 38885
imp 38886 89
= 896 285
imp 38888 89
all 38889
imp 38890 89
imp 38891 89
imp 282 38892
imp 38893 89
imp 38894 109
imp 38887 38895
all 38896
all 38897
all 38898
spec 764 260 3301
spec 38899 283 38900
spec 38880 1722 38901
spec 38876 894 38902
spec 38846 5 38903
* 3236 889
s 38905
= 3360 38906
imp 38907 89
all 38908
imp 38909 89
* 1 38906
+ 38911 1722
= 896 38912
imp 38913 89
all 38914
imp 38915 89
imp 38916 89
imp 38910 38917
imp 38918 89
= 4821 4820
imp 38920 89
all 38921
imp 38922 89
* 4820 896
s 38924
= 7 38925
imp 38926 89
all 38927
imp 38928 89
* 1 38925
+ 38930 5
= 894 38931
imp 38932 89
all 38933
imp 38934 89
imp 38935 89
imp 38929 38936
imp 38937 89
imp 38938 38843
imp 38923 38939
spec 38107 1722 3301
spec 38940 894 38941
mp 7190 38942 7228
mp 38919 38943 3301
mp 38816 38904 38944
* 6 267
s 38946
= 255 38947
imp 38948 89
all 38949
imp 38950 89
* 1 38947
+ 38952 117
= 295 38953
imp 38954 89
all 38955
imp 38956 89
imp 38957 89
imp 38951 38958
imp 38959 89
subst 38960 17 1722 3301 3301
mp 38804 38945 38961
+ 37721 5983
s 38963
+ 38964 1
= 38965 38755
imp 38966 89
all 38967
imp 38968 89
+ 38760 38963
= 295 38970
imp 38971 89
all 38972
imp 38973 89
imp 38974 89
imp 38969 38975
imp 38976 89
+ 1720 3217
s 38978
+ 38979 1
= 38980 38773
imp 38981 89
all 38982
imp 38983 89
+ 38778 38978
= 260 38985
imp 38986 89
all 38987
imp 38988 89
imp 38989 89
imp 38984 38990
imp 38991 89
imp 38992 89
imp 38977 38993
imp 38994 89
* 3236 132
s 38996
= 7 38997
imp 38998 89
all 38999
imp 39000 89
* 1 38997
+ 39002 5
= 283 39003
imp 39004 89
all 39005
imp 39006 89
imp 39007 89
imp 39001 39008
imp 39009 89
= 4294 38997
imp 39011 89
all 39012
imp 39013 89
+ 39002 894
= 283 39015
imp 39016 89
all 39017
imp 39018 89
imp 39019 89
imp 39014 39020
imp 39021 89
* 4820 283
s 39023
= 3360 39024
imp 39025 89
all 39026
imp 39027 89
* 1 39024
+ 39029 1722
= 260 39030
imp 39031 89
all 39032
imp 39033 89
imp 39034 89
imp 39028 39035
imp 39036 89
= 7 39024
imp 39038 89
all 39039
imp 39040 89
+ 39029 5
= 260 39042
imp 39043 89
all 39044
imp 39045 89
imp 39046 89
imp 39041 39047
imp 39048 89
= 894 1
imp 39049 39050
imp 39037 39051
* 3144 260
s 39053
= 174 39054
imp 39055 89
all 39056
imp 39057 89
* 1 39054
+ 39059 17
= 267 39060
imp 39061 89
all 39062
imp 39063 89
imp 39064 89
imp 39058 39065
imp 39066 89
= 7 39054
imp 39068 89
all 39069
imp 39070 89
+ 39059 5
= 267 39072
imp 39073 89
all 39074
imp 39075 89
imp 39076 89
imp 39071 39077
imp 39078 89
imp 39079 109
imp 39067 39080
all 39081
= 7 37915
imp 39083 89
all 39084
imp 39085 89
+ 37920 5
= 295 39087
imp 39088 89
all 39089
imp 39090 89
imp 39091 89
imp 39086 39092
imp 39093 89
imp 39094 109
imp 37928 39095
all 39096
all 39097
= 293 610
imp 39099 89
all 39100
imp 39101 89
imp 39102 89
imp 609 39103
imp 39104 89
= 293 285
imp 39106 89
all 39107
imp 39108 89
imp 39109 89
imp 282 39110
imp 39111 89
imp 39112 109
imp 39105 39113
all 39114
all 39115
all 39116
spec 764 132 3301
spec 39117 117 39118
spec 39098 1722 39119
spec 39082 896 39120
spec 39052 1 39121
* 3236 295
s 39123
= 4294 39124
imp 39125 89
all 39126
imp 39127 89
* 1 39124
+ 39129 894
= 293 39130
imp 39131 89
all 39132
imp 39133 89
imp 39134 89
imp 39128 39135
imp 39136 89
* 4820 293
s 39138
= 7 39139
imp 39140 89
all 39141
imp 39142 89
* 1 39139
+ 39144 5
= 889 39145
imp 39146 89
all 39147
imp 39148 89
imp 39149 89
imp 39143 39150
imp 39151 89
imp 39152 39049
imp 38923 39153
spec 38530 1722 3301
spec 39154 896 39155
mp 7190 39156 7228
mp 39137 39157 3301
mp 39022 39122 39158
* 6 283
s 39160
= 174 39161
imp 39162 89
all 39163
imp 39164 89
* 1 39161
+ 39166 17
= 260 39167
imp 39168 89
all 39169
imp 39170 89
imp 39171 89
imp 39165 39172
imp 39173 89
subst 39174 17 1722 3301 3301
mp 39010 39159 39175
* 37654 132
s 39177
= 37673 39178
imp 39179 89
all 39180
imp 39181 89
* 1 39178
+ 39183 37671
= 283 39184
imp 39185 89
all 39186
imp 39187 89
imp 39188 89
imp 39182 39189
imp 39190 89
* 37654 260
s 39192
= 37653 39193
imp 39194 89
all 39195
imp 39196 89
* 1 39193
+ 39198 37651
= 267 39199
imp 39200 89
all 39201
imp 39202 89
imp 39203 89
imp 39197 39204
imp 39205 89
mp 39206 3301 3301
mp 39191 39207 3301
intro 39208
subst 38995 896 1 39176 39209
subst 38789 894 5 38962 39210
subst 38749 1722 17 38750 39211
mp 2715 3301 39212
intro 39213
mp 38061 38709 39214
intro 39215
dne 39216
intro 39217
intro 39218
intro 39219
gen 39220
gen 39221
gen 39222
mp 37303 3301 39223
mp 37323 3301 3301
mp 37342 39225 3301
intro 39226
mp 37345 39224 39227
intro 39228
mp 37348 38059 39229
intro 39230
mp 37351 38028 39231
intro 39232
mp 37354 37998 39233
intro 39234
mp 37996 37997 39235
intro 39236
mp 37893 37894 39237
intro 39238
mp 37840 37841 39239
intro 39240
intro 39241
mp 37602 3301 3301
intro 39243
intro 39244
mp 37604 3301 39245
intro 39246
dne 39247
mp 37602 39242 39248
intro 39249
mp 37342 3301 3301
intro 39251
intro 39252
mp 37604 3301 39253
intro 39254
dne 39255
mp 37342 39250 39256
intro 39257
mp 37605 39258 3301
mp 37784 3301 39259
intro 39260
gen 39261
mp 37607 3301 39262
intro 39263
dne 39264
mp 37712 3301 39265
intro 39266
gen 39267
mp 37610 37640 39268
intro 39269
dne 39270
intro 39271
mp 37381 3301 3301
intro 39273
intro 39274
mp 37383 3301 39275
intro 39276
dne 39277
mp 37381 39272 39278
intro 39279
mp 37378 3301 3301
intro 39281
intro 39282
mp 37383 3301 39283
intro 39284
dne 39285
mp 37378 39280 39286
intro 39287
mp 37384 39288 3301
mp 37595 3301 39289
intro 39290
gen 39291
mp 37386 3301 39292
intro 39293
dne 39294
mp 37523 3301 39295
intro 39296
gen 39297
mp 37389 37455 39298
intro 39299
dne 39300
intro 39301
mp 971 3301 3301
intro 39303
intro 39304
mp 973 3301 39305
intro 39306
dne 39307
mp 971 39302 39308
intro 39309
mp 955 3301 3301
intro 39311
intro 39312
mp 973 3301 39313
intro 39314
dne 39315
mp 955 39310 39316
intro 39317
mp 974 3301 3301
intro 39319
intro 39320
mp 976 3301 39321
intro 39322
dne 39323
mp 974 39318 39324
intro 39325
mp 937 3301 3301
intro 39327
intro 39328
mp 976 3301 39329
intro 39330
dne 39331
mp 937 39326 39332
intro 39333
mp 977 3301 3301
intro 39335
intro 39336
mp 979 3301 39337
intro 39338
dne 39339
mp 977 39334 39340
intro 39341
mp 979 3301 33410
intro 39343
dne 39344
mp 253 39342 39345
intro 39346
mp 980 3301 3301
intro 39348
intro 39349
mp 982 3301 39350
intro 39351
dne 39352
mp 980 39347 39353
intro 39354
mp 982 3301 33426
intro 39356
dne 39357
mp 237 39355 39358
intro 39359
mp 983 39360 3301
mp 37366 3301 39361
intro 39362
gen 39363
mp 985 3301 39364
intro 39365
dne 39366
mp 37295 3301 39367
intro 39368
gen 39369
mp 988 3301 39370
intro 39371
dne 39372
mp 37238 3301 39373
intro 39374
gen 39375
mp 991 3301 39376
intro 39377
dne 39378
mp 37182 3301 39379
intro 39380
gen 39381
mp 994 3301 39382
intro 39383
dne 39384
intro 39385
gen 39386
gen 39387
gen 39388
gen 39389
gen 39390
mp 1074 37142 39391
intro 39392
imp 39094 89
all 39394
imp 863 89
all 39396
imp 39397 89
= 889 470
imp 39399 89
all 39400
imp 39401 89
imp 39402 89
imp 459 39403
imp 39404 89
imp 39405 89
all 39406
imp 39407 89
all 39408
spec 487 260 3301
spec 39409 283 39410
spec 39398 5 39411
* 707 295
s 39413
= 7 39414
imp 39415 89
all 39416
imp 39417 89
* 1 39414
+ 39419 5
= 293 39420
imp 39421 89
all 39422
imp 39423 89
imp 39424 89
imp 39418 39425
imp 39426 89
* 707 260
s 39428
= 174 39429
imp 39430 89
all 39431
imp 39432 89
* 1 39429
+ 39434 17
= 267 39435
imp 39436 89
all 39437
imp 39438 89
imp 39439 89
imp 39433 39440
imp 39441 89
= 7 39429
imp 39443 89
all 39444
imp 39445 89
+ 39434 5
= 267 39447
imp 39448 89
all 39449
imp 39450 89
imp 39451 89
imp 39446 39452
imp 39453 89
imp 39454 109
imp 39442 39455
* 709 267
s 39457
= 174 39458
imp 39459 89
all 39460
imp 39461 89
* 1 39458
+ 39463 17
= 295 39464
imp 39465 89
all 39466
imp 39467 89
imp 39468 89
imp 39462 39469
imp 39470 89
= 7 39458
imp 39472 89
all 39473
imp 39474 89
+ 39463 5
= 295 39476
imp 39477 89
all 39478
imp 39479 89
imp 39480 89
imp 39475 39481
imp 39482 89
imp 39483 109
imp 39471 39484
all 39485
spec 33066 17 33087
spec 39486 1 39487
spec 39456 5 39488
imp 22475 89
imp 39427 39454
imp 39490 39491
imp 816 36004
all 39493
spec 39494 17 3301
spec 39492 1 39495
mp 7731 39496 3301
mp 39094 39497 3301
mp 35175 39489 39498
mp 35322 39499 3301
subst 39427 1 5 39500 3301
mp 37928 3301 39501
intro 39502
gen 39503
mp 39395 39412 39504
intro 39505
dne 39506
intro 39507
intro 39508
intro 39509
gen 39510
gen 39511
gen 39512
gen 39513
gen 39514
gen 39515
gen 39516
mp 888 39393 39517
intro 39518
imp 515 421
imp 382 39520
all 39521
= 7959 5
imp 39523 89
all 39524
imp 39525 89
imp 39526 89
imp 39522 39527
imp 39528 89
imp 39529 89
imp 382 39530
imp 39531 89
imp 39532 89
all 39533
+ 28056 1
= 39535 5
imp 39536 89
all 39537
imp 39538 89
imp 39539 89
imp 424 39540
imp 39541 89
imp 39542 89
imp 382 39543
imp 39544 89
imp 39545 89
all 39546
imp 39547 89
spec 434 118 3301
spec 39548 5 39549
imp 1296 37402
all 39551
all 39552
imp 39553 89
imp 1366 39554
imp 39555 89
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
all 39560
imp 39561 89
imp 831 784
imp 816 39563
all 39564
all 39565
imp 39566 89
all 39567
imp 20419 421
imp 382 39569
all 39570
imp 863 784
imp 1296 39572
all 39573
all 39574
imp 39575 89
all 39576
imp 39577 89
imp 5722 39578
imp 39571 39579
imp 382 39580
= 2409 5
imp 39582 89
all 39583
imp 39584 89
imp 36003 784
imp 659 39586
all 39587
all 39588
imp 39589 89
all 39590
imp 39591 89
imp 39585 39592
imp 424 39593
imp 382 39594
all 39595
imp 38575 784
imp 659 39597
all 39598
all 39599
imp 39600 89
all 39601
imp 39602 89
imp 30939 39603
imp 424 39604
imp 382 39605
all 39606
all 39607
spec 797 132 3301
spec 39608 117 39609
spec 39596 17 39610
spec 39581 1 39611
mp 382 39612 3301
mp 39522 39613 3301
= 5428 7958
imp 39615 89
all 39616
imp 39617 89
= 2414 28056
imp 39619 89
all 39620
imp 39621 89
imp 39539 5722
imp 39622 39623
= 2409 17
imp 39625 89
all 39626
imp 39627 89
imp 113 39585
imp 39628 39629
all 39630
spec 130 132 3301
spec 39631 7947 39632
spec 39624 1 39633
= 7947 7947
spec 39616 5 3301
refl 7947
law 39637
mp 39635 39636 39638
intro 39639
mp 39618 39634 39640
mp 39526 39641 3301
mp 5432 39614 39642
imp 1464 37416
all 39644
all 39645
imp 39646 89
imp 7012 39647
imp 39648 89
imp 39649 89
all 39650
imp 39651 89
imp 39652 89
all 39653
imp 39654 89
= 708 2915
imp 39656 89
all 39657
imp 39658 89
+ 2920 132
= 5 39660
imp 39661 89
all 39662
imp 39663 89
imp 39664 89
imp 39659 39665
imp 39666 89
= 132 32083
imp 39668 89
all 39669
imp 39670 89
imp 39671 89
imp 32081 39672
imp 39673 89
= 117 32083
imp 39675 89
all 39676
imp 39677 89
imp 39678 89
imp 32081 39679
imp 39680 89
imp 39674 39681
imp 1296 39682
all 39683
all 39684
imp 39685 89
imp 39667 39686
imp 39687 89
imp 39688 89
all 39689
imp 20419 567
imp 382 39691
all 39692
imp 20883 645
imp 382 39694
all 39695
* 938 132
s 39697
= 174 39698
imp 39699 89
all 39700
imp 39701 89
* 1 39698
+ 39703 17
= 5 39704
imp 39705 89
all 39706
imp 39707 89
imp 39708 89
imp 39702 39709
imp 39710 89
= 283 667
imp 39712 89
all 39713
imp 39714 89
imp 39715 89
imp 665 39716
imp 39717 89
imp 39718 681
imp 1464 39719
all 39720
all 39721
imp 39722 89
imp 39711 39723
imp 39724 89
imp 39725 89
all 39726
imp 39727 89
imp 417 39728
imp 39696 39729
imp 641 39730
imp 417 519
imp 382 39732
all 39733
= 5 35315
imp 39735 89
all 39736
imp 39737 89
imp 39738 89
imp 35314 39739
imp 39740 89
= 260 824
imp 39742 89
all 39743
imp 39744 89
imp 39745 89
imp 822 39746
imp 39747 89
= 117 824
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
imp 822 39753
imp 39754 89
imp 39748 39755
imp 659 39756
all 39757
all 39758
imp 39759 89
imp 39741 39760
imp 39761 89
imp 39762 89
all 39763
imp 39764 89
imp 515 39765
imp 39734 39766
imp 511 39767
all 39768
spec 697 1 3301
spec 696 5 39770
spec 39769 117 39771
spec 39731 17 39772
mp 378 39773 3301
mp 39693 39774 3301
= 39535 17
imp 39776 89
all 39777
imp 39778 89
= 118 28056
imp 39780 89
all 39781
imp 39782 89
+ 267 132
= 133 39784
imp 39785 89
all 39786
imp 39787 89
+ 39784 1
= 39789 5
imp 39790 89
all 39791
imp 39792 89
imp 39793 769
imp 39788 39794
spec 21436 7958 21437
spec 39795 5 39796
= 7845 7958
spec 39781 283 3301
spec 7748 283 7749
mp 39798 39799 39800
intro 39801
mp 39783 39797 39802
mp 39779 39803 3301
mp 122 39775 39804
= 939 958
imp 39806 89
all 39807
imp 39808 89
+ 963 260
= 17 39810
imp 39811 89
all 39812
imp 39813 89
imp 39814 89
imp 39809 39815
imp 39816 89
imp 36026 477
imp 5850 39818
all 39819
all 39820
imp 39821 89
imp 39817 39822
imp 39823 89
imp 39824 89
all 39825
imp 39826 89
imp 39827 89
all 39828
imp 39829 89
spec 39828 1 3301
imp 863 39681
imp 1296 39832
all 39833
all 39834
imp 39835 89
imp 39667 39836
imp 39837 89
spec 39650 17 3301
mp 39667 3301 3301
= 283 32626
imp 39841 89
all 39842
imp 39843 89
imp 39844 89
imp 32625 39845
imp 39846 89
= 132 32626
imp 39848 89
all 39849
imp 39850 89
imp 39851 89
imp 32625 39852
imp 39853 89
imp 39847 39854
imp 2909 39855
= 283 824
imp 39857 89
all 39858
imp 39859 89
imp 39860 89
imp 822 39861
imp 39862 89
imp 39748 39863
imp 5850 39864
all 39865
spec 39866 5 3301
spec 39856 1 39867
mp 1296 39868 3301
imp 32877 39847
imp 2909 39870
imp 36026 39748
imp 5850 39872
all 39873
spec 39874 5 3301
spec 39871 1 39875
mp 1296 39876 3301
mp 863 39877 3301
mp 39674 39869 39878
intro 39879
intro 39880
gen 39881
gen 39882
mp 39835 39840 39883
intro 39884
mp 39838 39839 39885
intro 39886
mp 39652 39831 39887
intro 39888
intro 39889
mp 39685 3301 3301
intro 39891
intro 39892
mp 39687 3301 39893
intro 39894
dne 39895
mp 39685 39890 39896
intro 39897
intro 39840
intro 39899
mp 39687 3301 39900
intro 39901
dne 39902
mp 39667 39898 39903
intro 39904
mp 39688 39905 3301
mp 39830 3301 39906
intro 39907
gen 39908
mp 39690 39805 39909
intro 39910
dne 39911
mp 39655 3301 39912
intro 39913
gen 39914
mp 39568 39643 39915
intro 39916
dne 39917
intro 39918
mp 39526 3301 3301
intro 39920
intro 39921
mp 39528 3301 39922
intro 39923
dne 39924
mp 39526 39919 39925
intro 39926
mp 39522 3301 3301
intro 39928
intro 39929
mp 39528 3301 39930
intro 39931
dne 39932
mp 39522 39927 39933
intro 39934
mp 39529 3301 3301
intro 39936
intro 39937
mp 39531 3301 39938
intro 39939
dne 39940
mp 39529 39935 39941
intro 39942
mp 382 3301 3301
intro 39944
intro 39945
mp 39531 3301 39946
intro 39947
dne 39948
mp 382 39943 39949
intro 39950
mp 39532 39951 3301
mp 39562 3301 39952
intro 39953
gen 39954
mp 39534 39550 39955
intro 39956
dne 39957
gen 39958
gen 39959
gen 39960
gen 39961
mp 848 39519 39962
intro 39963
imp 831 39681
imp 7792 39965
all 39966
all 39967
imp 39968 89
all 39969
imp 39970 89
imp 417 39971
all 39972
spec 39972 5 3301
mp 14826 39974 14891
intro 39975
= 174 707
imp 39977 89
all 39978
imp 39979 89
imp 39980 39965
all 39981
all 39982
imp 39983 89
all 39984
imp 39985 89
imp 574 39986
imp 39972 39987
all 39988
imp 1099 785
all 39990
all 39991
imp 39992 89
all 39993
imp 39994 89
imp 8749 39995
ind 39972
= 0 470
imp 39998 89
all 39999
imp 40000 89
imp 40001 89
imp 459 40002
imp 40003 89
imp 32090 40004
imp 1099 40005
all 40006
all 40007
spec 39993 0 3301
mp 40008 40009 36575
intro 40010
intro 40011
mp 39996 39997 40012
mp 417 3301 3301
imp 863 681
imp 30158 40015
all 40016
all 40017
imp 40018 89
all 40019
imp 40020 89
imp 32633 89
all 40022
imp 831 89
all 40024
imp 40025 89
= 293 470
imp 40027 89
all 40028
imp 40029 89
imp 40030 89
imp 459 40031
imp 40032 89
imp 40033 89
all 40034
imp 40035 89
all 40036
spec 487 283 3301
spec 40037 132 40038
spec 40026 5 40039
imp 36003 39755
imp 1170 40041
all 40042
all 40043
imp 40044 89
all 40045
imp 40046 89
= 174 38537
imp 40048 89
all 40049
imp 40050 89
+ 38542 17
= 5 40052
imp 40053 89
all 40054
imp 40055 89
imp 40056 89
imp 40051 40057
imp 40058 89
imp 39863 39755
imp 816 40060
all 40061
all 40062
imp 40063 89
imp 40059 40064
imp 40065 89
imp 40066 89
all 40067
= 59 260
imp 40069 89
all 40070
imp 40071 89
imp 20419 40072
imp 382 40073
all 40074
* 709 260
s 40076
= 174 40077
imp 40078 89
all 40079
imp 40080 89
* 1 40077
+ 40082 17
= 5 40083
imp 40084 89
all 40085
imp 40086 89
imp 40087 89
imp 40081 40088
imp 40089 89
= 260 856
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
imp 854 40095
imp 40096 89
= 117 856
imp 40098 89
all 40099
imp 40100 89
imp 40101 89
imp 854 40102
imp 40103 89
imp 40097 40104
imp 1296 40105
all 40106
all 40107
imp 40108 89
imp 40090 40109
imp 40110 89
imp 40111 89
all 40112
imp 40113 89
imp 20419 40114
imp 40075 40115
imp 1525 40116
= 59 267
imp 40118 89
all 40119
imp 40120 89
imp 417 40121
imp 382 40122
all 40123
= 5 37921
imp 40125 89
all 40126
imp 40127 89
imp 40128 89
imp 37919 40129
imp 40130 89
= 267 35996
imp 40132 89
all 40133
imp 40134 89
imp 40135 89
imp 35994 40136
imp 40137 89
= 117 35996
imp 40139 89
all 40140
imp 40141 89
imp 40142 89
imp 35994 40143
imp 40144 89
imp 40138 40145
imp 659 40146
all 40147
all 40148
imp 40149 89
imp 40131 40150
imp 40151 89
imp 40152 89
all 40153
imp 40154 89
imp 20883 40155
imp 40124 40156
imp 2408 40157
all 40158
= 295 667
imp 40160 89
all 40161
imp 40162 89
imp 40163 89
imp 665 40164
imp 40165 89
imp 40166 681
imp 659 40167
all 40168
all 40169
imp 40170 89
imp 655 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
imp 417 40176
imp 648 40177
imp 641 40178
all 40179
all 40180
spec 697 5 3301
spec 40181 117 40182
spec 40159 17 40183
spec 40117 1 40184
mp 511 40185 3301
imp 20965 40072
imp 382 40187
spec 40188 1 3301
mp 382 40189 3301
= 25 283
imp 40191 89
all 40192
imp 40193 89
imp 5432 113
imp 40194 40195
spec 129 117 14847
spec 40196 283 40197
mp 515 40198 3301
mp 31679 40199 3301
mp 20883 40190 40200
intro 40201
intro 40202
gen 40203
mp 522 40186 40204
= 2409 132
imp 40206 89
all 40207
imp 40208 89
imp 30939 113
imp 36143 40210
spec 129 260 14847
spec 40211 117 40212
= 8 295
imp 40214 89
all 40215
imp 40216 89
imp 32732 40217
= 8 293
imp 40219 89
all 40220
imp 40221 89
imp 863 40222
all 40223
= 8 889
imp 40225 89
all 40226
imp 40227 89
imp 39405 40228
all 40229
all 40230
spec 702 260 3301
spec 40231 283 40232
spec 40224 17 40233
spec 40218 1 40234
mp 32633 40235 3301
mp 20965 40213 40236
mp 40209 40237 3301
mp 515 40205 40238
imp 36026 40104
imp 30315 40240
all 40241
all 40242
imp 40243 89
all 40244
imp 40245 89
spec 40244 1 3301
= 5 283
imp 40248 89
= 255 267
imp 40250 89
all 40251
imp 40252 89
= 260 33055
imp 40254 89
all 40255
imp 40256 89
imp 40257 89
imp 33054 40258
imp 40259 89
= 132 33055
imp 40261 89
all 40262
imp 40263 89
imp 40264 89
imp 33054 40265
imp 40266 89
imp 40260 40267
imp 40253 40268
= 283 35996
imp 40270 89
all 40271
imp 40272 89
imp 40273 89
imp 35994 40274
imp 40275 89
imp 40138 40276
imp 1464 40277
all 40278
spec 40279 5 3301
spec 40269 1 40280
mp 816 40281 3301
= 7 32394
imp 40283 89
all 40284
imp 40285 89
+ 32399 5
= 896 40287
imp 40288 89
all 40289
imp 40290 89
imp 40291 89
imp 40286 40292
imp 40293 89
imp 40294 40260
imp 40253 40295
imp 36050 40138
imp 1464 40297
all 40298
spec 40299 5 3301
spec 40296 1 40300
mp 816 40301 3301
mp 36003 40302 3301
mp 39863 40282 40303
intro 40304
= 25 260
imp 40306 89
all 40307
imp 40308 89
spec 36146 283 36147
spec 9994 283 9995
mp 1170 40311 3301
mp 40309 40310 40312
mp 40249 40313 3301
mp 816 40305 40314
mp 39755 3301 40315
intro 40316
* 6 295
s 40318
= 174 40319
imp 40320 89
all 40321
imp 40322 89
* 1 40319
+ 40324 17
= 132 40325
imp 40326 89
all 40327
imp 40328 89
imp 40329 89
imp 40323 40330
imp 40331 89
subst 9786 5 283 3301 9788
* 938 293
s 40334
= 7 40335
imp 40336 89
all 40337
imp 40338 89
* 1 40335
+ 40340 5
= 889 40341
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
imp 40339 40346
imp 40347 89
* 940 295
s 40349
= 7 40350
imp 40351 89
all 40352
imp 40353 89
* 1 40350
+ 40355 5
= 132 40356
imp 40357 89
all 40358
imp 40359 89
imp 40360 89
imp 40354 40361
imp 40362 89
= 708 40335
imp 40364 89
all 40365
imp 40366 89
+ 40340 132
= 889 40368
imp 40369 89
all 40370
imp 40371 89
imp 40372 89
imp 40367 40373
imp 40374 89
* 940 889
s 40376
= 956 40377
imp 40378 89
all 40379
imp 40380 89
* 1 40377
+ 40382 283
= 896 40383
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
imp 40381 40388
imp 40389 89
= 7 40377
imp 40391 89
all 40392
imp 40393 89
+ 40382 5
= 896 40395
imp 40396 89
all 40397
imp 40398 89
imp 40399 89
imp 40394 40400
imp 40401 89
imp 40402 3871
imp 40390 40403
* 1890 896
s 40405
= 174 40406
imp 40407 89
all 40408
imp 40409 89
* 1 40406
+ 40411 17
= 894 40412
imp 40413 89
all 40414
imp 40415 89
imp 40416 89
imp 40410 40417
imp 40418 89
= 7 40406
imp 40420 89
all 40421
imp 40422 89
+ 40411 5
= 894 40424
imp 40425 89
all 40426
imp 40427 89
imp 40428 89
imp 40423 40429
imp 40430 89
imp 40431 109
imp 40419 40432
all 40433
* 254 894
s 40435
= 174 40436
imp 40437 89
all 40438
imp 40439 89
* 1 40436
+ 40441 17
= 1722 40442
imp 40443 89
all 40444
imp 40445 89
imp 40446 89
imp 40440 40447
imp 40448 89
= 7 40436
imp 40450 89
all 40451
imp 40452 89
+ 40441 5
= 1722 40454
imp 40455 89
all 40456
imp 40457 89
imp 40458 89
imp 40453 40459
imp 40460 89
imp 40461 109
imp 40449 40462
all 40463
all 40464
= 1720 610
imp 40466 89
all 40467
imp 40468 89
imp 40469 89
imp 609 40470
imp 40471 89
= 1720 285
imp 40473 89
all 40474
imp 40475 89
imp 40476 89
imp 282 40477
imp 40478 89
imp 40479 109
imp 40472 40480
all 40481
all 40482
all 40483
spec 764 293 3301
spec 40484 295 40485
spec 40465 283 40486
spec 40434 117 40487
spec 40404 1 40488
mp 40375 40489 3301
mp 40348 40490 3301
subst 40363 117 1 40491 3301
intro 40492
* 6 889
s 40494
= 174 40495
imp 40496 89
all 40497
imp 40498 89
* 1 40495
+ 40500 17
= 896 40501
imp 40502 89
all 40503
imp 40504 89
imp 40505 89
imp 40499 40506
imp 40507 89
subst 11582 283 5 40333 11832
subst 40508 5 283 40509 3301
mp 40348 40493 40510
subst 40332 283 5 40333 40511
mp 39755 3301 40512
intro 40513
mp 40249 40317 40514
intro 40515
dne 40516
intro 40517
intro 40518
gen 40519
gen 40520
mp 40044 40247 40521
intro 40522
intro 40523
mp 40063 3301 3301
intro 40525
intro 40526
mp 40065 3301 40527
intro 40528
dne 40529
mp 40063 40524 40530
intro 40531
mp 40059 3301 3301
intro 40533
intro 40534
mp 40065 3301 40535
intro 40536
dne 40537
mp 40059 40532 40538
intro 40539
mp 40066 40540 3301
mp 40246 3301 40541
intro 40542
gen 40543
mp 40068 40239 40544
intro 40545
dne 40546
mp 40047 3301 40547
intro 40548
gen 40549
mp 40023 40040 40550
intro 40551
dne 40552
mp 40021 3301 40553
intro 40554
gen 40555
mp 39970 40014 40556
intro 40557
dne 40558
intro 40559
spec 14846 17 14848
mp 107 40561 14850
mp 574 40562 3301
mp 417 40560 40563
intro 40564
intro 40565
gen 40566
mp 39989 40013 40567
mp 39973 39976 40568
intro 40569
intro 40570
intro 40571
gen 40572
gen 40573
gen 40574
gen 40575
mp 798 39964 40576
intro 40577
+ 618 5
= 40579 283
imp 40580 89
all 40581
imp 40582 89
imp 40583 89
imp 282 40584
imp 40585 89
+ 618 17
= 40587 283
imp 40588 89
all 40589
imp 40590 89
imp 40591 89
imp 609 40592
imp 40593 89
= 255 38537
imp 40595 89
all 40596
imp 40597 89
* 38537 1
+ 40599 117
= 40600 260
imp 40601 89
all 40602
imp 40603 89
imp 40604 89
imp 40598 40605
imp 40606 89
+ 40599 5
= 40608 260
imp 40609 89
all 40610
imp 40611 89
imp 40612 89
imp 38541 40613
imp 40614 89
imp 40615 7700
imp 40607 40616
* 40077 1
+ 40618 17
= 40619 267
imp 40620 89
all 40621
imp 40622 89
imp 40623 89
imp 40081 40624
imp 40625 89
= 7 40077
imp 40627 89
all 40628
imp 40629 89
+ 40618 5
= 40631 267
imp 40632 89
all 40633
imp 40634 89
imp 40635 89
imp 40630 40636
imp 40637 89
imp 40638 109
imp 40626 40639
all 40640
= 733 295
imp 40642 89
all 40643
imp 40644 89
imp 40645 89
imp 732 40646
imp 40647 89
= 441 295
imp 40649 89
all 40650
imp 40651 89
imp 40652 89
imp 439 40653
imp 40654 89
imp 40655 109
imp 40648 40656
all 40657
all 40658
spec 752 132 3301
spec 40659 454 40660
spec 40641 5 40661
spec 40617 1 40662
imp 38550 40615
* 661 1
+ 40665 5
= 40666 267
imp 40667 89
all 40668
imp 40669 89
imp 40670 89
imp 665 40671
imp 40672 89
imp 674 40673
all 40674
= 295 470
imp 40676 89
all 40677
imp 40678 89
imp 40679 89
imp 459 40680
imp 40681 89
= 461 295
imp 40683 89
all 40684
imp 40685 89
imp 40686 89
imp 459 40687
imp 40688 89
imp 40682 40689
all 40690
all 40691
spec 757 132 3301
spec 40692 117 40693
spec 40675 17 40694
spec 40664 5 40695
mp 617 40696 3301
mp 40594 40663 40697
spec 40664 1 40695
mp 292 40699 3301
mp 40586 40698 40700
intro 40701
intro 40702
gen 40703
gen 40704
gen 40705
gen 40706
gen 40707
mp 765 40578 40708
intro 40709
mp 459 3301 3301
intro 40711
intro 40712
mp 476 3301 40713
intro 40714
dne 40715
mp 459 3301 40716
mp 474 3301 3301
intro 40718
intro 40719
mp 476 3301 40720
intro 40721
dne 40722
spec 40589 1 3301
* 278 5
+ 40725 17
= 40726 1
subst 17740 132 470 3301 17742
= 40726 42
= 618 284
spec 66 455 3301
spec 40730 1 40731
refl 461
law 40733
subst 40729 460 469 40732 40734
subst 40727 470 132 40728 40735
mp 462 40724 40736
intro 40737
mp 40591 3301 40738
intro 40739
gen 40740
mp 473 40723 40741
intro 40742
dne 40743
mp 465 40717 40744
intro 40745
intro 40746
gen 40747
gen 40748
gen 40749
gen 40750
mp 758 40710 40751
intro 40752
imp 719 89
all 40754
+ 714 17
= 715 40756
= 8389 7747
= 132 117
imp 40758 40759
= 8452 13
= 283 5
imp 40761 40762
all 40763
spec 46 117 3301
spec 40764 17 40765
spec 40760 714 40766
+ 35046 132
= 40768 1
* 709 1
+ 40770 117
+ 35046 117
= 40771 40772
= 255 709
imp 40774 89
all 40775
imp 40776 89
= 708 938
imp 40778 89
all 40779
imp 40780 89
+ 1316 117
= 40782 260
+ 40770 132
= 40784 260
imp 40785 209
imp 40783 40786
imp 40781 40787
= 956 940
imp 40789 89
all 40790
imp 40791 89
+ 1468 132
= 40793 267
* 938 1
+ 40795 283
= 40796 267
imp 40797 209
imp 40794 40798
imp 40792 40799
all 40800
= 939 1890
imp 40802 89
all 40803
imp 40804 89
+ 957 283
= 40806 295
* 940 1
+ 40808 17
= 40809 295
imp 40810 209
imp 40807 40811
imp 40805 40812
all 40813
all 40814
= 708 1764
imp 40816 89
all 40817
imp 40818 89
+ 1906 117
= 40820 293
* 1890 1
+ 40822 17
= 40823 293
imp 40824 209
imp 40821 40825
imp 40819 40826
all 40827
all 40828
all 40829
= 715 889
= 718 889
imp 40832 209
imp 40831 40833
imp 713 40834
all 40835
all 40836
all 40837
all 40838
spec 727 283 3301
spec 40839 132 40840
spec 40830 17 40841
spec 40815 117 40842
spec 40801 1 40843
spec 40788 5 40844
mp 40777 40845 3301
mp 719 40846 3301
mp 716 40847 3301
mp 113 7704 40848
= 956 938
imp 40850 89
all 40851
imp 40852 89
= 40768 260
= 40771 260
imp 40855 417
imp 40854 40856
imp 40853 40857
= 939 940
imp 40859 89
all 40860
imp 40861 89
+ 1468 283
= 40863 267
+ 40795 132
= 40865 267
imp 40866 209
imp 40864 40867
imp 40862 40868
all 40869
= 1889 1890
imp 40871 89
all 40872
imp 40873 89
+ 957 260
= 40875 295
imp 40876 40811
imp 40874 40877
all 40878
all 40879
spec 40830 117 40841
spec 40880 17 40881
spec 40870 5 40882
spec 40858 1 40883
mp 713 40884 3301
mp 716 40885 3301
mp 719 40886 3301
mp 209 40849 40887
subst 9786 5 1 40888 9788
subst 3264 1 5 40889 8087
refl 40756
law 40891
subst 40773 5 1 40890 40892
= 1 40782
refl 718
law 40895
subst 40894 718 283 3301 40896
subst 15491 718 40756 40893 40897
subst 40769 283 40756 40898 3301
mp 40757 40767 40899
mp 34972 3301 40900
intro 40901
gen 40902
mp 40755 3301 40903
intro 40904
dne 40905
mp 37 3301 40906
intro 40907
gen 40908
mp 736 3301 40909
intro 40910
dne 40911
intro 40912
mp 744 3301 3301
intro 40914
intro 40915
mp 746 3301 40916
intro 40917
dne 40918
mp 744 40913 40919
intro 40920
mp 439 3301 3301
intro 40922
intro 40923
mp 746 3301 40924
intro 40925
dne 40926
mp 439 40921 40927
intro 40928
mp 747 40929 3301
intro 40930
mp 737 3301 3301
intro 40932
intro 40933
mp 739 3301 40934
intro 40935
dne 40936
mp 737 40931 40937
intro 40938
mp 732 3301 3301
intro 40940
intro 40941
mp 739 3301 40942
intro 40943
dne 40944
mp 732 40939 40945
intro 40946
mp 740 40947 3301
intro 40948
intro 40949
gen 40950
gen 40951
gen 40952
gen 40953
mp 753 40753 40954
intro 40955
s 40768
+ 40957 1
= 40958 40768
imp 40959 89
all 40960
imp 40961 89
spec 186 715 3301
+ 40782 1
= 40964 40768
imp 40965 89
all 40966
imp 40967 89
= 40958 40782
imp 40969 89
all 40970
imp 40971 89
+ 9251 283
s 40973
+ 40974 1
+ 31332 132
= 40975 40976
imp 40977 89
all 40978
imp 40979 89
+ 40976 1
= 40981 5
imp 40982 89
all 40983
imp 40984 89
= 40975 5
imp 40986 89
all 40987
imp 40988 89
imp 40985 40989
imp 40980 40990
* 940 132
+ 40992 260
s 40993
+ 40994 1
= 40995 17
imp 40996 89
all 40997
imp 40998 89
= 40995 5
imp 41000 89
all 41001
imp 41002 89
imp 113 41003
imp 40999 41004
all 41005
s 715
spec 130 41007 3301
spec 41006 718 41008
spec 40991 715 41009
+ 35046 709
+ 41011 1
= 41012 40782
imp 41013 89
all 41014
imp 41015 89
= 40958 41011
imp 41017 89
all 41018
imp 41019 89
+ 9251 938
= 40975 41021
imp 41022 89
all 41023
imp 41024 89
+ 41021 1
= 41026 5
imp 41027 89
all 41028
imp 41029 89
imp 41030 40989
imp 41025 41031
+ 714 707
spec 41006 41033 41008
spec 41032 718 41034
+ 35046 707
+ 41036 1
= 41037 41011
imp 41038 89
all 41039
imp 41040 89
= 40958 41036
imp 41042 89
all 41043
imp 41044 89
+ 9251 709
= 40975 41046
imp 41047 89
all 41048
imp 41049 89
+ 41046 1
= 41051 5
imp 41052 89
all 41053
imp 41054 89
imp 41055 40989
imp 41050 41056
+ 714 254
spec 41006 41058 41008
spec 41057 41033 41059
= 41007 41058
= 40957 1
imp 41062 40989
spec 115 41007 3301
spec 41063 41058 41064
= 1 41036
addS 714 117
law 41067
refl 41058
law 41069
subst 41066 41058 41007 41068 41070
mp 41061 41065 41071
mp 41045 41060 41072
+ 35046 1
= 41074 35046
imp 41075 89
all 41076
imp 41077 89
+ 9251 1
= 41079 9251
imp 41080 89
all 41081
imp 41082 89
+ 9251 5
= 41051 41084
imp 41085 89
all 41086
imp 41087 89
imp 5712 41088
imp 41083 41089
+ 40992 1
= 41091 40992
imp 41092 89
all 41093
imp 41094 89
+ 40992 17
+ 41096 1
+ 40992 5
= 41097 41098
imp 41099 89
all 41100
imp 41101 89
imp 113 41102
imp 41095 41103
all 41104
+ 36263 1
= 41106 117
imp 41107 89
all 41108
imp 41109 89
+ 36263 17
+ 41111 1
= 41112 140
imp 41113 89
all 41114
imp 41115 89
imp 113 41116
imp 41110 41117
all 41118
all 41119
spec 149 714 3301
spec 41120 714 41121
spec 41105 254 41122
spec 41090 707 41123
spec 97 714 3301
mp 41078 41124 41125
mp 713 41126 3301
mp 41041 41073 41127
mp 41020 41035 41128
+ 1316 1
= 41130 40782
imp 41131 89
all 41132
imp 41133 89
= 41012 1316
imp 41135 89
all 41136
imp 41137 89
= 41026 31332
imp 41139 89
all 41140
imp 41141 89
= 31333 5
imp 41143 89
all 41144
imp 41145 89
imp 41146 41030
imp 41142 41147
+ 40992 940
+ 41149 1
= 41150 17
imp 41151 89
all 41152
imp 41153 89
= 41150 5
imp 41155 89
all 41156
imp 41157 89
imp 113 41158
imp 41154 41159
all 41160
spec 130 41033 3301
spec 41161 717 41162
spec 41148 718 41163
* 709 173
+ 41165 1
= 41166 1316
imp 41167 89
all 41168
imp 41169 89
= 41012 41165
imp 41171 89
all 41172
imp 41173 89
* 938 254
= 41026 41175
imp 41176 89
all 41177
imp 41178 89
+ 41175 1
= 41180 5
imp 41181 89
all 41182
imp 41183 89
imp 41184 41030
imp 41179 41185
* 707 6
spec 41161 41187 41162
spec 41186 717 41188
= 41033 41187
= 41011 1
imp 41191 41030
spec 115 41033 3301
spec 41192 41187 41193
= 1 41165
mulS 707 5
law 41196
refl 41187
law 41198
subst 41195 41187 41033 41197 41199
mp 41190 41194 41200
mp 41174 41189 41201
= 41180 1468
imp 41203 89
all 41204
imp 41205 89
imp 5770 41206
imp 35359 41207
= 31342 957
imp 41209 89
all 41210
imp 41211 89
imp 113 41212
imp 21737 41213
all 41214
= 2738 117
imp 41216 89
all 41217
imp 41218 89
* 1890 17
+ 41220 1
= 41221 153
imp 41222 89
all 41223
imp 41224 89
imp 113 41225
imp 41219 41226
all 41227
all 41228
spec 162 707 3301
spec 41229 707 41230
spec 41215 6 41231
spec 41208 1 41232
mp 35355 41233 35390
mp 191 41234 3301
mp 41170 41202 41235
mp 41138 41164 41236
= 718 718
spec 41132 17 3301
mp 41238 41239 40896
intro 41240
mp 41134 41237 41241
mp 41016 41129 41242
mp 40972 41010 41243
= 718 715
= 40782 1
imp 41246 40985
spec 115 718 3301
spec 41247 715 41248
= 1 40768
refl 715
law 41251
subst 41250 715 283 3301 41252
subst 41246 283 715 41253 3301
mp 41245 41249 41254
mp 40968 41244 41255
mp 40962 40963 41256
intro 41257
mp 14597 14599 3301
mp 191 41258 41259
intro 41260
dne 41261
intro 41262
intro 41263
intro 41264
gen 41265
gen 41266
gen 41267
gen 41268
gen 41269
gen 41270
mp 728 40956 41271
intro 41272
imp 3264 89
spec 215 1 3301
spec 214 5 41275
mp 209 41276 30035
subst 3264 1 5 3301 8087
mp 109 30741 41278
mp 113 3301 41279
intro 41280
mp 41274 41277 41281
intro 41282
gen 41283
gen 41284
mp 706 41273 41285
intro 41286
+ 5 469
= 41288 132
spec 40192 469 3301
* 5 278
+ 17 41291
= 41292 1
spec 7745 469 12995
subst 41293 470 132 40728 41294
mp 41289 41290 41295
intro 41296
mp 40194 3301 41297
intro 41298
gen 41299
mp 473 40723 41300
intro 41301
dne 41302
intro 41303
gen 41304
gen 41305
gen 41306
gen 41307
mp 703 41287 41308
intro 41309
* 39161 1
* 38537 17
s 41312
= 41311 41313
imp 41314 89
all 41315
imp 41316 89
imp 2382 41317
all 41318
imp 41319 89
all 41320
imp 209 519
imp 382 41322
all 41323
* 6 260
s 41325
* 41326 1
* 262 17
s 41328
= 41327 41329
imp 41330 89
all 41331
imp 41332 89
imp 574 41333
all 41334
imp 41335 89
all 41336
imp 41337 89
imp 41324 41338
imp 511 41339
spec 591 17 3301
spec 41340 5 41341
mp 641 41342 3301
mp 648 41343 3301
+ 38542 117
= 5 41345
imp 41346 89
all 41347
imp 41348 89
imp 41349 89
imp 40598 41350
imp 41351 89
imp 831 39755
imp 816 41353
all 41354
all 41355
imp 41356 89
imp 41352 41357
imp 41358 89
imp 41359 89
all 41360
imp 41361 89
s 40725
* 277 283
+ 41364 17
* 41363 41365
+ 283 41366
= 41367 610
imp 41368 89
all 41369
imp 41370 89
imp 41371 89
imp 609 41372
imp 41373 89
* 40077 117
s 41375
* 40076 267
+ 41377 132
* 41376 41378
+ 267 41379
= 41380 667
imp 41381 89
all 41382
imp 41383 89
imp 41384 89
imp 665 41385
imp 41386 89
imp 674 41387
imp 659 41388
all 41389
all 41390
imp 41391 89
imp 41374 41392
imp 41393 89
s 460
* 454 132
+ 41396 5
* 41395 41397
+ 132 41398
spec 41360 41399 3301
= 25 277
imp 41401 89
all 41402
imp 41403 89
imp 126 9993
spec 180 5 3301
spec 41405 454 41406
= 133 277
imp 41408 89
all 41409
imp 41410 89
imp 5432 126
imp 21216 41412
spec 7886 117 7887
spec 41413 454 41414
mp 31586 41415 3301
+ 11203 1
= 41417 277
imp 41418 89
all 41419
imp 41420 89
= 133 11203
imp 41422 89
all 41423
imp 41424 89
= 5428 12178
imp 41426 89
all 41427
imp 41428 89
+ 12178 1
= 41430 5
imp 41431 89
all 41432
imp 41433 89
imp 41434 5432
imp 41429 41435
spec 5725 223 5726
spec 41436 454 41437
= 117 223
spec 29908 223 29909
= 1 11203
refl 223
law 41442
subst 41441 223 117 11207 41443
mp 41439 41440 41444
mp 41425 41438 41445
= 238 254
imp 41447 89
all 41448
imp 41449 89
= 238 707
imp 41451 89
all 41452
imp 41453 89
= 41430 714
imp 41455 89
all 41456
imp 41457 89
imp 5432 41458
imp 41454 41459
= 238 709
imp 41461 89
all 41462
imp 41463 89
+ 11688 1
= 41465 1316
imp 41466 89
all 41467
imp 41468 89
imp 113 41469
imp 41464 41470
all 41471
= 41465 153
imp 41473 89
all 41474
imp 41475 89
imp 113 41476
imp 641 41477
all 41478
all 41479
spec 162 51 3301
spec 41480 173 41481
spec 41472 117 41482
spec 41460 117 41483
spec 373 17 3301
mp 41450 41484 41485
mp 7946 41486 11852
mp 41421 41446 41487
mp 41411 41416 41488
mp 41404 41407 41489
mp 609 3301 41490
* 1 41397
+ 41492 132
* 41493 455
+ 41494 5
= 41399 41495
spec 41369 41493 3301
s 618
* 41498 41365
+ 283 41499
* 1 41365
+ 41501 283
* 41502 278
+ 41503 17
= 41500 41504
s 40599
* 38536 260
+ 41507 5
* 41506 41508
+ 260 41509
* 1 41508
+ 41511 260
* 41512 38537
+ 41513 5
= 41510 41514
all 41515
s 40618
* 40076 17
+ 41518 5
* 41517 41519
+ 17 41520
* 1 41519
+ 41522 17
* 41523 40077
+ 41524 5
= 41521 41525
all 41526
all 41527
spec 604 454 3301
spec 41528 132 41529
spec 41516 5 41530
spec 41505 1 41531
mp 41496 41497 41532
intro 41533
mp 41371 41491 41534
intro 41535
mp 41374 3301 41536
= 40665 41379
imp 41538 89
all 41539
imp 41540 89
* 37915 1
= 41542 5
imp 41543 89
all 41544
imp 41545 89
+ 295 5
= 41547 37921
imp 41548 89
all 41549
imp 41550 89
imp 41551 89
imp 37919 41552
imp 41553 89
imp 41546 41554
imp 37928 41555
+ 41507 117
* 41313 41557
= 174 39414
imp 41559 89
all 41560
imp 41561 89
+ 39419 17
= 293 41563
imp 41564 89
all 41565
imp 41566 89
imp 41567 89
imp 41562 41568
imp 41569 89
* 39414 1
= 41571 5
imp 41572 89
all 41573
imp 41574 89
+ 293 5
= 41576 41563
imp 41577 89
all 41578
imp 41579 89
imp 41580 89
imp 41562 41581
imp 41582 89
imp 41575 41583
imp 41570 41584
all 41585
* 32486 1
= 41587 5
imp 41588 89
all 41589
imp 41590 89
= 7558 32492
imp 41592 89
all 41593
imp 41594 89
imp 41595 89
imp 32490 41596
imp 41597 89
imp 41591 41598
imp 32499 41599
all 41600
all 41601
+ 896 5
= 41603 610
imp 41604 89
all 41605
imp 41606 89
imp 41607 89
imp 609 41608
imp 41609 89
imp 622 41610
imp 38887 41611
all 41612
all 41613
all 41614
spec 636 260 3301
spec 41615 283 41616
spec 41602 5 41617
spec 41586 1 41618
spec 41556 41558 41619
mp 674 41620 3301
= 40665 41376
imp 41622 89
all 41623
imp 41624 89
* 938 267
s 41626
* 41627 132
s 41628
= 41542 41629
imp 41630 89
all 41631
imp 41632 89
* 41629 5
= 41542 41634
imp 41635 89
all 41636
imp 41637 89
imp 41633 41638
= 41571 17
imp 41640 89
all 41641
imp 41642 89
= 41571 69
imp 41644 89
all 41645
imp 41646 89
imp 41643 41647
all 41648
spec 402 39161 3301
spec 41649 41313 41650
spec 41639 41557 41651
* 38947 1
= 41653 41629
imp 41654 89
all 41655
imp 41656 89
imp 11116 41657
spec 41658 5 3301
mp 659 41659 3301
mp 41625 41652 41660
mp 41541 41621 41661
intro 41662
intro 41663
gen 41664
gen 41665
mp 41391 41537 41666
intro 41667
mp 41394 41400 41668
intro 41669
mp 41362 3301 41670
intro 41671
gen 41672
mp 41321 41344 41673
intro 41674
dne 41675
intro 41676
intro 41677
intro 41678
gen 41679
gen 41680
gen 41681
gen 41682
mp 698 41310 41683
intro 41684
mp 609 3301 3301
intro 41686
intro 41687
mp 616 3301 41688
intro 41689
dne 41690
mp 609 3301 41691
mp 614 3301 3301
intro 41693
intro 41694
mp 616 3301 41695
intro 41696
dne 41697
= 7971 41345
imp 41699 89
all 41700
imp 41701 89
= 40599 17
imp 41703 89
all 41704
+ 267 117
+ 40082 132
= 41706 41707
imp 41708 89
all 41709
imp 41710 89
* 8 38537
+ 41712 117
= 7971 41713
spec 41709 8 3301
* 18 40077
+ 41716 132
= 7747 41717
* 5 38537
+ 41719 117
subst 11187 260 41720 3301 11189
* 17 40077
+ 41722 132
+ 41723 1
= 41724 41717
* 40077 5
= 1 41726
refl 40599
law 41728
subst 41727 40599 17 3301 41729
subst 16466 17 40599 41730 16596
+ 41723 41726
= 41732 1
* 1 11244
* 5 11244
+ 1100 117
+ 41735 41736
+ 5 41737
+ 2873 41738
+ 41734 41739
+ 1 41740
= 1 41717
= 41717 1
+ 41735 1100
+ 5 41744
+ 2873 41745
+ 41734 41746
+ 1 41747
+ 41748 117
* 17 11271
+ 41750 8436
+ 17 41751
+ 1222 41752
+ 12565 41753
+ 5 41754
+ 41755 132
= 41756 1
+ 41747 117
+ 1 41758
+ 41754 132
+ 5 41760
= 41761 8
= 41760 1
+ 41746 117
+ 41734 41764
+ 41753 132
+ 12565 41766
+ 12565 1
= 41767 41768
= 41766 1
+ 41745 117
+ 2873 41771
+ 41752 132
+ 1222 41773
= 41774 8375
= 41773 1
+ 41744 117
+ 5 41777
+ 41751 132
+ 17 41779
= 41780 25
+ 41751 1
+ 41750 8441
= 41782 41783
* 117 11289
+ 41785 5
+ 41786 1
+ 41785 8
= 41787 41788
all 41789
spec 23 41735 3301
spec 41790 1100 41791
spec 41784 117 41792
refl 41778
law 41794
subst 41781 41777 41737 41793 41795
+ 41752 1
+ 17 41782
= 41797 41798
spec 14478 41744 14479
spec 41799 117 41800
subst 41776 41778 41738 41796 41801
refl 41772
law 41803
subst 41775 41771 41738 41802 41804
+ 41753 1
+ 1222 41797
= 41806 41807
spec 12498 41745 12499
spec 41808 117 41809
subst 41770 41772 41739 41805 41810
refl 41765
law 41812
subst 41769 41764 41739 41811 41813
+ 41754 1
+ 12565 41806
= 41815 41816
+ 12579 5
+ 41818 1
+ 12579 8
= 41819 41820
all 41821
spec 23 41734 3301
spec 41822 41746 41823
spec 41817 117 41824
subst 41763 41765 41740 41814 41825
refl 41759
law 41827
subst 41762 41758 41740 41826 41828
+ 41755 1
+ 5 41815
= 41830 41831
spec 22 41747 23115
spec 41832 117 41833
subst 41757 41759 41741 41829 41834
= 41717 8389
= 41716 1
+ 51 11245
* 13 41838
+ 11271 260
+ 51 41840
* 7795 41841
= 41842 1
+ 41734 2873
+ 1 41844
+ 41845 41745
+ 12565 1222
+ 5 41847
+ 41848 41752
= 41849 1
+ 41844 41745
+ 1 41851
+ 41847 41752
+ 5 41853
= 41854 8
+ 41847 1
+ 12565 8375
= 41856 41857
spec 41822 2873 41823
spec 41858 41745 41859
refl 41852
law 41861
subst 41855 41851 41747 41860 41862
+ 41848 1
+ 5 41856
= 41864 41865
spec 22 41844 23115
spec 41866 41745 41867
subst 41850 41852 41748 41863 41868
* 1 41838
* 5 41838
+ 41870 41871
* 5 41841
* 17 41841
+ 41873 41874
= 41875 1
+ 41845 41871
+ 41848 41874
= 41878 41864
= 41874 1
* 5 11245
+ 23171 41881
* 17 41840
+ 11760 41883
= 41884 1
+ 5 41881
+ 17 41883
= 41887 25
* 17 12143
+ 41750 70
= 41889 41890
spec 12891 11244 12892
spec 41891 283 41892
refl 41886
law 41894
subst 41888 41881 41744 41893 41895
+ 1 41883
= 41884 41897
refl 41882
law 41899
subst 41898 23171 5 23174 41900
subst 41885 41886 41745 41896 41901
spec 23180 11245 23181
subst 41880 41882 41745 41902 41903
refl 41877
law 41905
subst 41879 41871 41745 41904 41906
+ 1 41874
= 41875 41908
= 41873 1
* 1 11245
+ 52 41911
* 5 41840
+ 23171 41913
= 41914 1
+ 1 41911
+ 5 41913
= 41917 8
* 5 12143
+ 12565 59
= 41919 41920
spec 73 11244 23217
spec 41921 283 41922
refl 41916
law 41924
subst 41918 41911 41844 41923 41925
+ 1 41913
= 41914 41927
refl 41912
law 41929
subst 41928 52 1 23210 41930
subst 41915 41916 41845 41926 41931
spec 23216 11245 23218
subst 41910 41912 41845 41932 41933
refl 41872
law 41935
subst 41909 41870 41845 41934 41936
subst 41876 41877 41846 41907 41937
* 7795 1
+ 59 70
= 41939 41940
spec 79 5 23228
spec 41941 41838 41942
subst 41843 41872 41846 41938 41943
subst 41843 41846 41748 41869 41944
* 13 38537
* 7795 40077
= 41947 41939
= 40077 1
+ 11245 51
+ 41840 51
= 41951 1
+ 11244 10869
+ 11271 238
+ 51 12143
= 41954 41955
+ 11289 8
+ 11289 1
+ 5 41958
= 41957 41959
all 41960
spec 34 11244 3301
spec 41961 51 41962
spec 41956 283 41963
+ 11244 8680
+ 11271 3073
= 41966 12143
refl 41965
law 41968
subst 41967 8680 10869 12203 41969
+ 41840 1
+ 11271 2414
= 41971 41972
+ 11289 5
+ 41974 1
= 41975 41957
all 41976
spec 23 11244 3301
spec 41977 283 41978
spec 41973 51 41979
subst 41952 41965 41953 41970 41980
subst 41952 41953 41838 41964 41981
= 1 41951
+ 11245 0
s 41984
+ 41840 0
s 41986
= 41987 198
add0 11245
law 41989
refl 41985
law 41991
subst 41988 41984 11245 41990 41992
addS 11245 0
law 41994
subst 41952 41985 11246 41993 41995
refl 41950
law 41997
subst 41983 41950 11246 41996 41998
= 40077 198
= 40076 1
* 10314 283
* 10869 260
= 42003 1
+ 283 11244
spec 12201 11244 12202
+ 12178 11244
+ 16742 11271
= 42008 12144
refl 42007
law 42010
subst 42009 12178 283 16748 42011
spec 10893 283 10894
subst 42004 42007 42005 42012 42013
subst 42004 42005 11245 42006 42014
= 40076 1822
refl 38536
law 42017
subst 42016 707 10314 27994 42018
subst 42001 42002 11245 42015 42019
refl 38537
law 42021
subst 42000 38536 11245 42020 42022
subst 41949 11246 41950 41999 42023
subst 41949 41950 41838 41982 42024
refl 41946
law 42026
subst 41948 38537 41838 42025 42027
= 41716 40082
refl 41712
law 42030
subst 42029 8 13 23548 42031
subst 41837 41946 41839 42028 42032
subst 41837 41839 41748 41945 42033
refl 41713
law 42035
subst 41836 41712 41748 42034 42036
subst 41743 41749 41741 41835 42037
subst 41742 41713 41741 42038 42036
+ 41738 41845
+ 8436 132
+ 41750 42041
+ 17 42042
+ 42043 41848
= 42044 1
+ 2873 41737
+ 41734 42046
+ 1 42047
+ 5 42048
+ 1222 42042
+ 12565 42050
+ 5 42051
+ 17 42052
= 42053 1
+ 5 42047
+ 1 42055
+ 17 42051
+ 5 42057
= 42058 8
= 42057 1
+ 5 42046
+ 41734 42061
+ 17 42050
+ 12565 42063
= 42064 41768
+ 17 8375
+ 1222 25
= 42066 42067
spec 14452 2873 14453
spec 42068 41737 42069
refl 42062
law 42071
subst 42065 42061 41739 42070 42072
+ 17 41768
+ 12565 25
= 42074 42075
spec 14452 41734 14453
spec 42076 42046 42077
subst 42060 42062 41740 42073 42078
refl 42056
law 42080
subst 42059 42055 41740 42079 42081
spec 32 42047 22811
subst 42054 42056 41741 42082 42083
+ 41737 41845
+ 5 42085
+ 42042 41848
+ 17 42087
= 42088 25
= 42087 1
+ 2873 41736
+ 41734 42091
+ 1 42092
+ 41735 42093
+ 1222 42041
+ 12565 42095
+ 5 42096
+ 41750 42097
= 42098 1
+ 41735 42092
+ 1 42100
+ 41750 42096
+ 5 42102
= 42103 8
= 42102 1
+ 41735 42091
+ 41734 42106
+ 41750 42095
+ 12565 42108
= 42109 41768
+ 41750 8375
+ 41750 1
+ 1222 42112
= 42111 42113
+ 41785 1
+ 5 42115
= 41788 42116
all 42117
spec 34 41735 3301
spec 42118 2873 42119
spec 42114 41736 42120
refl 42107
law 42122
subst 42110 42106 42046 42121 42123
+ 41750 41768
+ 12565 42112
= 42125 42126
spec 42118 41734 42119
spec 42127 42091 42128
subst 42105 42107 42047 42124 42129
refl 42101
law 42131
subst 42104 42100 42047 42130 42132
+ 41750 8
+ 5 42112
= 42134 42135
spec 42118 1 42119
spec 42136 42092 42137
subst 42099 42101 42048 42133 42138
+ 41736 41845
+ 41735 42140
+ 42041 41848
+ 41750 42142
= 42143 42112
= 42142 1
+ 41734 8373
+ 1 42146
+ 1100 42147
+ 12565 28584
+ 5 42149
+ 8436 42150
= 42151 1
+ 1100 42146
+ 1 42153
+ 8436 42149
+ 5 42155
= 42156 8
= 42155 1
+ 1100 8373
+ 41734 42159
+ 8436 28584
+ 12565 42161
= 42162 41768
+ 8436 8375
+ 1222 8441
= 42164 42165
+ 13202 1
+ 5 42167
= 29121 42168
all 42169
spec 34 1100 3301
spec 42170 2873 42171
spec 42166 117 42172
refl 42160
law 42174
subst 42163 42159 42091 42173 42175
+ 8436 41768
+ 12565 8441
= 42177 42178
spec 42170 41734 42171
spec 42179 8373 42180
subst 42158 42160 42092 42176 42181
refl 42154
law 42183
subst 42157 42153 42092 42182 42184
+ 8436 8
+ 5 8441
= 42186 42187
spec 42170 1 42171
spec 42188 42146 42189
subst 42152 42154 42093 42185 42190
+ 117 41845
+ 1100 42192
+ 132 41848
+ 8436 42194
= 42195 8441
= 42194 1
+ 117 41844
+ 1 42198
+ 132 41847
+ 5 42200
= 42201 8
= 42200 1
+ 41734 8388
+ 12565 8410
= 42205 41768
refl 42204
law 42207
subst 42206 8388 8373 8392 42208
+ 132 41768
+ 12565 133
= 42210 42211
spec 15621 41734 15622
spec 42212 2873 42213
subst 42203 42204 42146 42209 42214
refl 42199
law 42216
subst 42202 42198 42146 42215 42217
spec 8381 41844 15628
subst 42197 42199 42147 42218 42219
refl 42193
law 42221
subst 42196 42192 42147 42220 42222
+ 42041 1
+ 8436 133
= 42224 42225
spec 29123 117 29124
spec 42226 41845 42227
subst 42145 42193 42148 42223 42228
subst 42145 42148 42093 42191 42229
refl 42141
law 42231
subst 42144 42140 42093 42230 42232
+ 42042 1
+ 41750 42224
= 42234 42235
spec 41790 41736 41791
spec 42236 41845 42237
subst 42090 42141 42094 42233 42238
subst 42090 42094 42048 42139 42239
refl 42086
law 42241
subst 42089 42085 42048 42240 42242
+ 42043 1
+ 17 42234
= 42244 42245
spec 14478 41737 14479
spec 42246 41845 42247
subst 42045 42086 42049 42243 42248
subst 42045 42049 41741 42084 42249
+ 41738 40599
+ 42043 41726
= 42252 42244
= 41726 1
* 41838 1
* 41841 5
= 42256 1
* 11245 1
+ 55 42258
* 41840 5
+ 239 42260
= 42261 1
+ 1 42258
+ 5 42260
= 42264 8
= 42260 1
* 11244 1
+ 42267 1819
+ 13315 2163
= 42269 1
+ 41734 1819
+ 12565 2163
= 42272 41768
refl 42271
law 42274
subst 42273 1819 2873 8396 42275
= 42269 28210
= 13315 1
* 132 2873
= 12704 1
* 10155 283
* 1100 1
* 5 1819
= 42282 42283
spec 85 132 11935
spec 42284 283 42285
* 2250 283
= 12712 1822
spec 10634 1 10635
refl 42287
law 42290
subst 42288 2250 10155 42289 42291
= 1 12712
spec 10647 1 10648
spec 10169 283 42294
subst 42293 42287 42279 42295 42291
subst 42280 42287 42281 42292 42296
subst 42280 42281 41734 42286 42297
* 132 1819
= 13318 1819
refl 42299
law 42301
subst 42300 1819 2873 8396 42302
= 13272 13294
spec 10647 283 10648
spec 42304 1 42305
subst 42278 42299 42279 42303 42306
subst 42278 42279 41734 42298 42307
refl 42268
law 42309
subst 42277 42267 41734 42308 42310
subst 42270 42271 41844 42276 42311
* 41840 1
+ 13272 2165
= 42313 42314
* 41974 1
+ 12112 59
= 42316 42317
all 42318
spec 80 11244 3301
spec 42319 283 42320
spec 42315 1 42321
subst 42266 42268 41844 42312 42322
refl 42263
law 42324
subst 42265 42258 41844 42323 42325
+ 1 42260
= 42261 42327
refl 42259
law 42329
subst 42328 55 1 15759 42330
subst 42262 42263 41845 42326 42331
* 41841 1
+ 55 42313
= 42333 42334
spec 10568 11245 10569
spec 42335 1 42336
subst 42257 42259 41845 42332 42337
= 41726 64
subst 42339 38537 41838 42025 41729
subst 42254 42255 41845 42338 42340
refl 42251
law 42342
subst 42253 40599 41845 42341 42343
+ 1 41726
= 41732 42345
= 41723 1
= 41723 8389
= 41722 1
= 41722 70
refl 41719
law 42351
subst 42350 38537 41838 42025 42352
subst 42349 41871 41745 41904 42353
refl 41720
law 42355
subst 42348 41719 41745 42354 42356
subst 42347 41771 41738 41802 42357
+ 41720 40599
refl 42359
law 42360
subst 42346 41720 41738 42358 42361
subst 41733 42251 42040 42344 42362
subst 41733 42040 41741 42250 42363
subst 41733 41741 41713 42039 42364
subst 41725 40599 17 41731 42365
subst 41718 41720 260 41721 42366
mp 41714 41715 42367
intro 42368
mp 41711 3301 42369
intro 42370
gen 42371
mp 41705 3301 42372
intro 42373
dne 42374
mp 41702 3301 42375
intro 42376
gen 42377
mp 613 41698 42378
intro 42379
dne 42380
mp 627 41692 42381
intro 42382
intro 42383
intro 42384
gen 42385
gen 42386
gen 42387
gen 42388
gen 42389
mp 637 41685 42390
intro 42391
* 799 2247
+ 117 42393
= 42394 1
+ 17 2216
+ 5 42396
+ 25071 42397
+ 25744 42398
+ 25198 42399
+ 64 42400
* 5 2247
+ 42402 117
* 42403 707
+ 42404 17
= 1 42405
= 42405 1
+ 25071 42396
+ 25744 42408
+ 25198 42409
+ 64 42410
+ 42411 5
+ 117 11174
+ 25087 42413
+ 25746 42414
+ 25204 42415
+ 12860 42416
+ 42417 17
= 42418 1
+ 42410 5
+ 64 42420
+ 42416 17
+ 12860 42422
= 42423 22796
= 42422 1
+ 42409 5
+ 25198 42426
+ 42415 17
+ 25204 42428
= 42429 25319
= 42428 1
+ 42408 5
+ 25744 42432
+ 42414 17
+ 25746 42434
+ 25746 1
= 42435 42436
= 42434 1
+ 42396 5
+ 25071 42439
+ 42413 17
+ 25087 42441
+ 25087 1
= 42442 42443
= 42441 1
+ 17 28280
+ 117 25
+ 17 118
= 42447 42448
spec 8382 5 8383
spec 42449 2216 42450
+ 2216 5
+ 17 42452
+ 11174 17
+ 117 42454
= 42455 118
spec 28545 5 28546
refl 42453
law 42458
subst 42456 42452 28280 42457 42459
+ 42413 1
+ 117 28544
= 42461 42462
spec 8420 2216 8421
spec 42463 5 42464
subst 42445 42453 42446 42460 42465
subst 42445 42446 42397 42451 42466
refl 42440
law 42468
subst 42444 42439 42397 42467 42469
+ 42414 1
+ 25087 42461
= 42471 42472
+ 25104 5
+ 42474 1
+ 25104 8
= 42475 42476
all 42477
spec 23 25071 3301
spec 42478 42396 42479
spec 42473 5 42480
subst 42438 42440 42398 42470 42481
refl 42433
law 42483
subst 42437 42432 42398 42482 42484
+ 42415 1
+ 25746 42471
= 42486 42487
* 17 11244
+ 42489 5
+ 42490 1
+ 42489 8
= 42491 42492
all 42493
spec 23 25744 3301
spec 42494 42408 42495
spec 42488 5 42496
subst 42431 42433 42399 42485 42497
refl 42427
law 42499
subst 42430 42426 42399 42498 42500
+ 42416 1
+ 25204 42486
= 42502 42503
* 17 1174
+ 42505 5
+ 42506 1
+ 42505 8
= 42507 42508
all 42509
spec 23 25198 3301
spec 42510 42409 42511
spec 42504 5 42512
subst 42425 42427 42400 42501 42513
refl 42421
law 42515
subst 42424 42420 42400 42514 42516
+ 42417 1
+ 12860 42502
= 42518 42519
+ 42452 1
= 42521 23102
all 42522
spec 23 64 3301
spec 42523 42410 42524
spec 42520 5 42525
subst 42419 42421 42401 42517 42526
= 42405 42
= 42404 1
+ 25744 17
+ 64 42530
* 42531 10309
+ 25746 117
+ 12860 42533
* 42534 10314
= 42535 1
+ 64 25198
+ 42537 42409
+ 12860 25204
+ 42539 1
+ 12860 25319
= 42540 42541
spec 42523 25198 42524
spec 42542 42409 42543
* 64 10309
* 42530 10309
+ 42545 42546
* 12860 10314
* 42533 10314
+ 42548 42549
= 42550 1
+ 42537 42546
+ 42539 42549
= 42553 42540
= 42549 1
+ 25744 25071
+ 42556 42396
+ 25746 25087
+ 42558 1
+ 25746 42443
= 42559 42560
spec 42494 25071 42495
spec 42561 42396 42562
* 25744 10309
* 17 10309
+ 42564 42565
* 25746 10314
* 117 10314
+ 42567 42568
= 42569 1
+ 42556 42565
+ 42558 42568
= 42572 42559
= 42568 1
+ 11760 2216
+ 10493 11174
= 42576 11205
refl 42575
law 42578
subst 42577 11760 17 11764 42579
spec 11770 117 11776
subst 42574 42575 42396 42580 42581
refl 42571
law 42583
subst 42573 42565 42396 42582 42584
+ 1 42568
= 42569 42586
= 42567 1
* 25744 51
* 25744 117
+ 42589 42590
* 25746 51
* 25746 132
+ 42592 42593
= 42594 1
+ 25744 42590
+ 25746 42593
= 42597 42436
= 42593 1
* 1 11350
* 11174 132
* 5 42601
= 42602 59
refl 42600
law 42604
subst 42603 11350 11340 11355 42605
* 25746 1
* 5 11351
= 42607 42608
spec 85 2216 11935
spec 42609 117 42610
subst 42599 42600 25071 42606 42611
refl 42596
law 42613
subst 42598 42590 25071 42612 42614
+ 1 42593
= 42594 42616
spec 53 25744 3301
refl 42591
law 42619
subst 42617 42589 25744 42618 42620
subst 42595 42596 42556 42615 42621
* 25746 238
+ 42592 42607
= 42623 42624
* 42489 8
* 42489 5
* 42489 1
+ 42627 42628
= 42626 42629
all 42630
spec 74 25744 3301
spec 42631 51 42632
spec 42625 117 42633
subst 42588 42591 42556 42622 42634
refl 42566
law 42636
subst 42587 42564 42556 42635 42637
subst 42570 42571 42557 42585 42638
* 42533 1
+ 42607 391
= 42640 42641
* 42490 1
+ 42628 59
= 42643 42644
all 42645
spec 80 25744 3301
spec 42646 17 42647
spec 42642 10309 42648
subst 42555 42566 42557 42639 42649
subst 42555 42557 42409 42563 42650
refl 42552
law 42652
subst 42554 42546 42409 42651 42653
+ 1 42549
= 42550 42655
= 42548 1
* 64 51
+ 42658 25430
* 12860 51
* 12860 132
+ 42660 42661
= 42662 1
+ 64 25430
+ 12860 42661
= 42665 22796
refl 42664
law 42667
subst 42666 25430 25198 25431 42668
+ 1 42661
= 42662 42670
spec 53 64 3301
refl 42659
law 42673
subst 42671 42658 64 42672 42674
subst 42663 42664 42537 42669 42675
* 12860 238
+ 42660 12861
= 42677 42678
* 2216 8
+ 25804 25247
= 42680 42681
all 42682
spec 74 64 3301
spec 42683 51 42684
spec 42679 117 42685
subst 42657 42659 42537 42676 42686
refl 42547
law 42688
subst 42656 42545 42537 42687 42689
subst 42551 42552 42538 42654 42690
* 42534 1
+ 12861 42640
= 42692 42693
* 42452 1
+ 25247 59
= 42695 42696
all 42697
spec 80 64 3301
spec 42698 42530 42699
spec 42694 10309 42700
subst 42536 42547 42538 42691 42701
subst 42536 42538 42411 42544 42702
* 42531 254
* 42534 707
= 42705 42692
refl 42704
law 42707
subst 42706 254 10309 31308 42708
* 1 707
= 42404 42710
= 42403 1
+ 64 25744
+ 42713 17
+ 12860 25746
+ 42715 1
+ 12860 42436
= 42716 42717
spec 42523 25744 42524
spec 42718 17 42719
= 42403 7747
= 42402 1
* 1 28280
spec 23998 2216 23999
= 42402 59
= 2247 1
= 2247 42
refl 594
law 42728
subst 42727 500 2216 11359 42729
subst 42726 42452 28280 42457 42730
refl 597
law 42732
subst 42725 594 28280 42731 42733
subst 42722 42723 42713 42724 42734
refl 598
law 42736
subst 42721 597 42713 42735 42737
subst 42712 42714 42531 42720 42738
refl 599
law 42740
subst 42711 598 42531 42739 42741
subst 42529 42704 42532 42709 42742
subst 42529 42532 42411 42703 42743
refl 600
law 42745
subst 42528 599 42411 42744 42746
subst 42407 42412 42401 42527 42747
subst 42406 600 42401 42748 42746
+ 25071 28280
+ 25744 42750
+ 25198 42751
+ 64 42752
+ 17 42753
+ 17 11174
+ 25087 42755
+ 25746 42756
+ 25204 42757
+ 12860 42758
+ 117 42759
= 42760 1
+ 17 42752
+ 64 42762
+ 117 42758
+ 12860 42764
= 42765 22796
= 42764 1
+ 17 42751
+ 25198 42768
+ 117 42757
+ 25204 42770
= 42771 25319
= 42770 1
+ 17 42750
+ 25744 42774
+ 117 42756
+ 25746 42776
= 42777 42436
= 42776 1
+ 25071 42446
+ 117 42755
+ 25087 42781
= 42782 42443
refl 42780
law 42784
subst 42783 42446 42397 42451 42785
+ 117 42443
+ 25087 118
= 42787 42788
spec 8382 25071 8383
spec 42789 28280 42790
subst 42779 42780 42398 42786 42791
refl 42775
law 42793
subst 42778 42774 42398 42792 42794
+ 117 42436
+ 25746 118
= 42796 42797
spec 8382 25744 8383
spec 42798 42750 42799
subst 42773 42775 42399 42795 42800
refl 42769
law 42802
subst 42772 42768 42399 42801 42803
+ 117 25319
+ 25204 118
= 42805 42806
spec 8382 25198 8383
spec 42807 42751 42808
subst 42767 42769 42400 42804 42809
refl 42763
law 42811
subst 42766 42762 42400 42810 42812
+ 117 22796
+ 12860 118
= 42814 42815
spec 8382 64 8383
spec 42816 42752 42817
subst 42761 42763 42401 42813 42818
= 42394 118
= 42393 1
+ 1 1343
+ 51 42822
* 42823 28280
+ 5 15527
+ 51 42825
* 42826 42755
= 42827 1
+ 25198 42556
+ 64 42829
+ 28280 42830
+ 25204 42558
+ 12860 42832
+ 42755 42833
= 42834 1
+ 25071 2216
+ 25744 42836
+ 25198 42837
+ 64 42838
+ 5 42839
+ 25087 11174
+ 25746 42841
+ 25204 42842
+ 12860 42843
+ 17 42844
= 42845 1
+ 5 42838
+ 64 42847
+ 17 42843
+ 12860 42849
= 42850 22796
= 42849 1
+ 5 42837
+ 25198 42853
+ 17 42842
+ 25204 42855
= 42856 25319
= 42855 1
+ 5 42836
+ 25744 42859
+ 17 42841
+ 25746 42861
= 42862 42436
+ 17 42443
+ 25087 25
= 42864 42865
spec 14452 25071 14453
spec 42866 2216 42867
refl 42860
law 42869
subst 42863 42859 42750 42868 42870
+ 17 42436
+ 25746 25
= 42872 42873
spec 14452 25744 14453
spec 42874 42836 42875
subst 42858 42860 42751 42871 42876
refl 42854
law 42878
subst 42857 42853 42751 42877 42879
+ 17 25319
+ 25204 25
= 42881 42882
spec 14452 25198 14453
spec 42883 42837 42884
subst 42852 42854 42752 42880 42885
refl 42848
law 42887
subst 42851 42847 42752 42886 42888
spec 22800 42838 22801
subst 42846 42848 42753 42889 42890
+ 2216 42830
+ 5 42892
+ 11174 42833
+ 17 42894
= 42895 25
= 42894 1
+ 2216 42829
+ 64 42898
+ 11174 42832
+ 12860 42900
= 42901 22796
= 42900 1
+ 2216 42556
+ 25198 42904
+ 11174 42558
+ 25204 42906
= 42907 25319
= 42906 1
+ 2216 25071
+ 25744 42910
+ 11174 25087
+ 25746 42912
= 42913 42436
spec 28545 25071 28546
refl 42911
law 42916
subst 42914 42910 42836 42915 42917
+ 11174 42436
+ 25746 28544
= 42919 42920
+ 11244 8
+ 11244 1
+ 5 42923
= 42922 42924
all 42925
spec 34 2216 3301
spec 42926 25744 42927
spec 42921 25071 42928
subst 42909 42911 42837 42918 42929
refl 42905
law 42931
subst 42908 42904 42837 42930 42932
+ 11174 25319
+ 25204 28544
= 42934 42935
spec 42926 25198 42927
spec 42936 42556 42937
subst 42903 42905 42838 42933 42938
refl 42899
law 42940
subst 42902 42898 42838 42939 42941
+ 11174 22796
+ 12860 28544
= 42943 42944
spec 42926 64 42927
spec 42945 42829 42946
subst 42897 42899 42839 42942 42947
refl 42893
law 42949
subst 42896 42892 42839 42948 42950
+ 42755 1
+ 17 28544
= 42952 42953
spec 14478 2216 14479
spec 42954 42830 42955
subst 42835 42893 42840 42951 42956
subst 42835 42840 42753 42891 42957
* 51 28280
* 42822 28280
+ 42959 42960
* 51 42755
* 42825 42755
+ 42962 42963
= 42964 1
+ 28280 42960
+ 42755 42963
= 42967 42952
= 42963 1
+ 25198 25071
+ 42713 42970
+ 25204 25087
+ 42715 42972
= 42973 1
+ 25744 42970
+ 64 42975
+ 25746 42972
+ 12860 42977
= 42978 22796
+ 25746 25319
+ 25204 42436
= 42980 42981
+ 42489 1
+ 5 42983
= 42492 42984
all 42985
spec 34 25744 3301
spec 42986 25198 42987
spec 42982 25071 42988
refl 42976
law 42990
subst 42979 42975 42829 42989 42991
spec 42718 42970 42719
subst 42974 42976 42830 42992 42993
* 1343 28280
+ 42723 42995
* 5 42755
* 15527 42755
+ 42997 42998
= 42999 1
+ 42713 42995
+ 42715 42998
= 43002 42716
= 42998 1
* 1343 2216
+ 25460 43005
* 15527 11174
+ 25463 43007
= 43008 1
+ 25198 43005
+ 25204 43007
= 43011 25319
= 43007 1
* 1 11344
* 5 11346
= 43015 59
refl 43014
law 43017
subst 43016 11344 11340 11371 43018
spec 25478 2216 25479
subst 43013 43014 25071 43019 43020
refl 43010
law 43022
subst 43012 43005 25071 43021 43023
+ 1 43007
= 43008 43025
refl 43006
law 43027
subst 43026 25460 25198 25481 43028
subst 43009 43010 42970 43024 43029
* 15527 25
+ 25463 25476
= 43031 43032
spec 25526 5 25527
spec 43033 2216 43034
subst 43004 43006 42970 43030 43035
refl 43001
law 43037
subst 43003 42995 42970 43036 43038
+ 1 42998
= 42999 43040
refl 42996
law 43042
subst 43041 42723 42713 42724 43043
subst 43000 43001 42971 43039 43044
* 42825 1
+ 59 25476
= 43046 43047
spec 79 1343 23228
spec 43048 28280 43049
subst 42969 42996 42971 43045 43050
subst 42969 42971 42830 42994 43051
refl 42966
law 43053
subst 42968 42960 42830 43052 43054
+ 1 42963
= 42964 43056
= 42962 1
* 51 2216
+ 239 43059
* 51 11174
+ 11688 43061
= 43062 1
+ 5 43059
+ 17 43061
= 43065 25
spec 56 2216 3301
refl 43064
law 43068
subst 43066 43059 2216 43067 43069
+ 1 43061
= 43062 43071
refl 43060
law 43073
subst 43072 239 5 23259 43074
subst 43063 43064 28280 43070 43075
* 51 25
+ 11688 55
= 43077 43078
spec 10553 5 10554
spec 43079 2216 43080
subst 43058 43060 28280 43076 43081
refl 42961
law 43083
subst 43057 42959 28280 43082 43084
subst 42965 42966 42831 43055 43085
* 42826 1
+ 55 43046
= 43087 43088
spec 10568 42822 10569
spec 43089 28280 43090
subst 42828 42961 42831 43086 43091
subst 42828 42831 42753 42958 43092
* 42823 594
* 42826 2247
= 43095 43087
refl 43094
law 43097
subst 43096 594 28280 42731 43098
* 1 2247
= 42393 43100
= 799 1
+ 42822 51
+ 42825 51
= 43104 1
+ 51 1343
+ 1 43106
spec 23390 1343 23392
+ 1343 51
+ 1 43109
+ 15527 51
+ 5 43111
= 43112 8
+ 1 15527
= 25446 43114
spec 15 1343 3301
spec 43115 51 43116
refl 43110
law 43118
subst 43113 43109 43106 43117 43119
+ 42825 1
+ 5 25446
= 43121 43122
spec 22 1343 23115
spec 43123 51 43124
subst 43105 43110 43107 43120 43125
subst 43105 43107 42823 43108 43126
s 42822
= 1 43104
+ 42822 0
s 43130
+ 42825 0
s 43132
= 43133 198
add0 42822
law 43135
refl 43131
law 43137
subst 43134 43130 42822 43136 43138
addS 42822 0
law 43140
subst 43105 43131 43128 43139 43141
refl 43103
law 43143
subst 43129 43103 43128 43142 43144
= 799 198
= 714 1
* 10314 5
= 43148 1
+ 239 2248
= 43150 1
+ 1 391
+ 5 2248
= 43153 8
refl 43152
law 43155
subst 43154 391 1343 25499 43156
+ 1 2248
= 43150 43158
refl 11212
law 43160
subst 43159 55 1 15759 43161
subst 43151 43152 42822 43157 43162
spec 10564 1 10570
subst 43149 11212 42822 43163 43164
= 714 64
refl 440
law 43167
subst 43166 254 10309 31308 43168
subst 43147 11211 42822 43165 43169
refl 593
law 43171
subst 43146 440 42822 43170 43172
subst 43102 43128 43103 43145 43173
subst 43102 43103 42823 43127 43174
refl 595
law 43176
subst 43101 593 42823 43175 43177
subst 42821 43094 42824 43099 43178
subst 42821 42824 42753 43093 43179
refl 596
law 43181
subst 42820 595 42753 43180 43182
subst 42395 42754 42401 42819 43183
subst 42395 42401 600 42749 43184
gen 43185
gen 43186
gen 43187
gen 43188
mp 605 42392 43189
intro 43190
imp 574 41317
all 43192
imp 43193 89
all 43194
imp 43195 89
imp 209 43196
all 43197
spec 43197 1 3301
mp 97 43199 14843
intro 43200
imp 439 41317
all 43202
imp 43203 89
all 43204
imp 43205 89
imp 530 43206
imp 43197 43207
all 43208
imp 8598 583
all 43210
imp 43211 89
all 43212
imp 43213 89
imp 102 43214
ind 43197
* 6 117
s 43217
* 43218 1
* 455 0
s 43220
= 43219 43221
imp 43222 89
all 43223
imp 43224 89
imp 8598 43225
all 43226
spec 43212 0 3301
mp 43227 43228 8614
intro 43229
intro 43230
mp 43215 43216 43231
mp 530 14851 3301
mp 209 3301 43233
= 7 707
imp 43235 89
all 43236
imp 43237 89
* 40077 17
s 43239
= 41327 43240
imp 43241 89
all 43242
imp 43243 89
imp 43238 43244
all 43245
imp 43246 89
all 43247
imp 43248 89
* 535 5
= 43250 41506
imp 43251 89
all 43252
imp 43253 89
imp 43254 89
all 43255
* 661 5
= 43257 41517
imp 43258 89
all 43259
imp 43260 89
imp 43261 89
all 43262
imp 43263 89
imp 2382 43264
imp 7946 43265
imp 40075 43266
imp 1525 43267
imp 20883 40121
imp 382 43269
all 43270
* 818 5
s 41542
= 43272 43273
imp 43274 89
all 43275
imp 43276 89
imp 43277 89
all 43278
imp 43279 89
imp 530 43280
imp 40194 43281
imp 43271 43282
imp 2408 43283
all 43284
= 59 295
imp 43286 89
all 43287
imp 43288 89
imp 515 43289
imp 382 43290
all 43291
* 850 5
* 32608 1
s 43294
= 43293 43295
imp 43296 89
all 43297
imp 43298 89
imp 43299 89
all 43300
imp 43301 89
imp 530 43302
imp 526 43303
imp 43292 43304
imp 2404 43305
all 43306
all 43307
spec 551 117 3301
spec 43308 17 43309
spec 43285 17 43310
spec 43268 5 43311
mp 511 43312 3301
mp 522 43313 3301
mp 7942 43314 7985
mp 871 43315 3301
= 7 709
imp 43317 89
all 43318
imp 43319 89
* 41627 17
s 43321
= 41653 43322
imp 43323 89
all 43324
imp 43325 89
imp 43320 43326
all 43327
imp 43328 89
all 43329
imp 43330 89
= 7 938
imp 43332 89
all 43333
imp 43334 89
* 40319 1
* 40350 17
s 43337
= 43336 43338
imp 43339 89
all 43340
imp 43341 89
imp 43335 43342
all 43343
imp 43344 89
all 43345
imp 43346 89
* 132 43322
+ 43348 17
* 41627 43349
s 43350
= 41653 43351
imp 43352 89
all 43353
imp 43354 89
imp 43320 43355
all 43356
* 17 41506
+ 43358 1
spec 43345 43359 3301
* 850 1
= 43361 5
imp 43362 89
all 43363
imp 43364 89
s 41726
* 41376 43366
* 117 43366
+ 43368 5
* 40077 43369
s 43370
= 1 43351
* 41627 1
s 43373
* 132 43374
+ 43375 1
* 41627 43376
s 43377
* 41629 43374
= 43378 43379
* 40350 1
s 43381
* 5 43382
+ 43383 1
* 40350 43384
s 43385
* 40350 5
s 43387
* 43388 43382
= 43386 43389
all 43390
spec 562 40077 3301
spec 43391 117 43392
spec 43380 5 43393
refl 43371
law 43395
subst 43372 43371 43367 43394 43396
imp 24919 89
* 41629 43322
= 41653 43399
imp 43400 89
all 43401
imp 43402 89
* 40350 283
s 43404
= 43361 43405
imp 43406 89
all 43407
imp 43408 89
* 43405 5
= 43361 43410
imp 43411 89
all 43412
imp 43413 89
imp 43409 43414
= 41587 17
imp 43416 89
all 43417
imp 43418 89
= 41587 69
imp 43420 89
all 43421
imp 43422 89
imp 43419 43423
all 43424
* 198 260
s 43426
spec 402 43427 3301
spec 43425 41376 43428
spec 43415 43366 43429
= 43336 43405
imp 43431 89
all 43432
imp 43433 89
imp 11116 43434
spec 43435 1 3301
spec 214 132 41275
spec 405 1 3301
spec 404 132 43438
mp 43320 43439 3301
mp 20419 43437 43440
mp 43398 43441 3301
mp 8936 43436 43442
mp 41657 43430 43443
mp 43403 3301 43444
intro 43445
* 40350 117
s 43447
* 43405 43448
= 43336 43449
imp 43450 89
all 43451
imp 43452 89
subst 3264 1 132 3301 8087
* 938 295
s 43455
* 43456 1
= 43457 5
imp 43458 89
all 43459
imp 43460 89
* 43366 41376
= 1 43399
* 41629 1
* 1 41629
= 43464 43465
spec 66 41376 3301
spec 43466 43366 43467
refl 43367
law 43469
subst 43463 43367 43462 43468 43470
* 39458 1
= 43472 43322
imp 43473 89
all 43474
imp 43475 89
= 43457 43448
imp 43477 89
all 43478
imp 43479 89
* 43448 5
= 43457 43481
imp 43482 89
all 43483
imp 43484 89
imp 43480 43485
* 940 293
s 43487
* 43488 1
= 43489 17
imp 43490 89
all 43491
imp 43492 89
= 43489 69
imp 43494 89
all 43495
imp 43496 89
imp 43493 43497
all 43498
spec 402 39429 3301
spec 43499 43366 43500
spec 43486 41376 43501
* 39429 17
= 43503 43366
spec 43474 17 3301
mp 43504 43505 3301
intro 43506
mp 43476 43502 43507
subst 43461 43462 43367 43471 43508
subst 43453 132 1 43454 43509
mp 43403 3301 43510
intro 43511
mp 43398 43446 43512
intro 43513
dne 43514
subst 43365 43367 43371 43397 43515
intro 43516
gen 43517
mp 43357 43360 43518
intro 43519
mp 43347 3301 43520
intro 43521
gen 43522
mp 43253 3301 43523
intro 43524
dne 43525
mp 43331 3301 43526
intro 43527
gen 43528
mp 43256 43316 43529
intro 43530
dne 43531
mp 43249 3301 43532
intro 43533
gen 43534
mp 43195 43234 43535
intro 43536
dne 43537
intro 43538
intro 43539
gen 43540
mp 43209 43232 43541
mp 43198 43201 43542
intro 43543
intro 43544
gen 43545
gen 43546
mp 592 43191 43547
intro 43548
* 17 31100
+ 43550 5
* 117 43551
s 43552
= 43553 1
* 5 2269
* 1 43555
+ 10210 12860
+ 43556 43557
+ 51 43558
* 14863 31100
= 1 43560
= 43560 1
+ 51 12860
+ 51 10210
* 43563 43564
+ 51 2216
* 43566 31134
= 43567 1
+ 43556 12860
+ 43564 43569
* 5 11340
+ 43571 2216
+ 31134 43572
= 43573 1
+ 10210 43569
+ 51 43575
+ 2342 43572
+ 51 43577
= 43578 238
+ 43571 1
+ 2342 43580
+ 43571 15552
= 43581 43582
spec 15559 43556 15560
spec 43583 12860 43584
refl 43576
law 43586
subst 43579 43575 43558 43585 43587
+ 31134 1
+ 51 15552
= 43589 43590
spec 10476 10210 10477
spec 43591 43569 43592
subst 43574 43576 43559 43588 43593
* 51 43564
* 12860 43564
+ 43595 43596
* 51 31134
* 2216 31134
+ 43598 43599
= 43600 1
+ 43564 43596
+ 31134 43599
= 43603 43589
= 43599 1
+ 12860 43556
spec 28291 43556 28292
* 12860 10210
+ 42660 43608
* 2216 51
* 2216 2342
+ 43610 43611
= 43612 1
+ 12860 43608
+ 2216 43611
= 43615 23103
= 43611 1
* 5 13366
* 17 10127
= 43619 1
* 64 2269
spec 12863 2269 12864
* 59 2269
* 69 2335
= 43624 10599
refl 43623
law 43626
subst 43625 59 64 12871 43627
= 1 43624
spec 84 2269 12876
subst 43629 43623 43618 43630 43627
subst 43620 43623 43621 43628 43631
subst 43620 43621 43556 43622 43632
* 5 26151
* 17 10136
= 43635 70
refl 43634
law 43637
subst 43636 26151 13366 26166 43638
spec 25249 10210 25250
subst 43617 43634 43618 43639 43640
subst 43617 43618 43556 43633 43641
refl 43614
law 43643
subst 43616 43608 43556 43642 43644
+ 1 43611
= 43612 43646
spec 53 12860 3301
refl 43609
law 43649
subst 43647 42660 12860 43648 43650
subst 43613 43614 43606 43645 43651
* 2216 238
+ 43610 25247
= 43653 43654
* 11174 8
+ 25764 11351
= 43656 43657
all 43658
spec 74 12860 3301
spec 43659 51 43660
spec 43655 10210 43661
subst 43605 43609 43606 43652 43662
subst 43605 43606 43569 43607 43663
refl 43602
law 43665
subst 43604 43596 43569 43664 43666
+ 1 43599
= 43600 43668
= 43598 1
* 51 10210
+ 9820 43671
* 51 2342
+ 9820 43673
= 43674 1
+ 51 43671
+ 51 43673
= 43677 238
spec 56 10210 3301
refl 43676
law 43680
subst 43678 43671 10210 43679 43681
+ 1 43673
= 43674 43683
refl 43672
law 43685
subst 43684 9820 51 9837 43686
subst 43675 43676 43564 43682 43687
spec 10549 10210 10555
subst 43670 43672 43564 43688 43689
refl 43597
law 43691
subst 43669 43595 43564 43690 43692
subst 43601 43602 43570 43667 43693
* 43566 1
+ 55 25247
= 43695 43696
spec 10568 12860 10569
spec 43697 43564 43698
subst 43568 43597 43570 43694 43699
subst 43568 43570 43559 43594 43700
* 43563 553
* 43566 31100
= 43703 43695
= 31100 1
+ 10210 51
+ 1 2342
= 15552 43707
spec 15 10210 3301
spec 43708 51 43709
s 10210
= 1 31137
= 31137 1
+ 10210 0
s 43714
= 31150 198
add0 10210
law 43717
refl 43715
law 43719
subst 43716 43714 10210 43718 43720
addS 10210 0
law 43722
subst 43713 43715 43711 43721 43723
refl 43706
law 43725
subst 43712 43706 43711 43724 43726
= 31100 198
refl 553
law 43729
subst 43728 70 10210 15824 43730
subst 43705 43711 43706 43727 43731
subst 43705 43706 43564 43710 43732
refl 43702
law 43734
subst 43704 553 43564 43733 43735
* 1 31100
= 43560 43737
= 14863 1
+ 12860 51
spec 28291 51 28292
+ 2216 51
= 1 43742
= 43742 1
+ 12860 0
s 43745
+ 2216 0
s 43747
= 43748 198
add0 12860
law 43750
refl 43746
law 43752
subst 43749 43745 12860 43751 43753
addS 12860 0
law 43755
subst 43744 43746 14787 43754 43756
refl 43740
law 43758
subst 43743 43740 14787 43757 43759
= 14863 198
refl 558
law 43762
subst 43761 69 12860 25242 43763
subst 43739 14787 43740 43760 43764
subst 43739 43740 43563 43741 43765
refl 559
law 43767
subst 43738 558 43563 43766 43768
subst 43562 43702 43565 43736 43769
subst 43562 43565 43559 43701 43770
subst 43561 559 43559 43771 43768
+ 43558 51
+ 2342 2216
+ 43571 43774
+ 43775 51
= 43776 1
+ 51 43557
+ 43556 43778
+ 43571 238
+ 51 43580
= 43780 43781
* 17 25066
+ 43783 8
+ 43783 1
+ 5 43785
= 43784 43786
all 43787
spec 34 43556 3301
spec 43788 51 43789
spec 43782 43557 43790
+ 43557 51
+ 43556 43792
+ 43774 51
+ 43571 43794
= 43795 43580
= 43794 1
+ 10210 43563
+ 2342 238
= 43799 43590
spec 15559 51 15560
spec 43800 12860 43801
+ 10210 43740
+ 2342 43742
= 43804 15552
refl 43803
law 43806
subst 43805 43740 43563 43741 43807
+ 43774 1
+ 2342 23103
= 43809 43810
spec 15655 12860 15656
spec 43811 51 43812
subst 43797 43803 43798 43808 43813
subst 43797 43798 43778 43802 43814
refl 43793
law 43816
subst 43796 43792 43778 43815 43817
+ 43775 1
+ 43571 43809
= 43819 43820
+ 43783 5
+ 43822 1
= 43823 43784
all 43824
spec 23 43556 3301
spec 43825 43557 43826
spec 43821 51 43827
subst 43777 43793 43779 43818 43828
subst 43777 43779 43559 43791 43829
s 43558
= 1 43776
+ 43558 0
s 43833
+ 43775 0
s 43835
= 43836 198
add0 43558
law 43838
refl 43834
law 43840
subst 43837 43833 43558 43839 43841
addS 43558 0
law 43843
subst 43777 43834 43831 43842 43844
refl 43773
law 43846
subst 43832 43773 43831 43845 43847
= 43553 198
= 43552 1
* 1 12860
+ 43851 5
+ 1 43852
* 17 43853
+ 25073 17
+ 5 43855
* 117 43856
= 43857 1
* 17 43852
+ 70 43859
* 117 43855
+ 153 43861
= 43862 1
+ 10210 43859
+ 2342 43861
= 43865 15552
= 43861 1
* 17 43851
+ 43868 69
* 117 25073
+ 43870 500
= 43871 1
+ 43556 69
+ 43571 500
= 43874 43580
refl 43873
law 43876
subst 43875 69 12860 25242 43877
+ 1 500
= 43871 43879
= 43870 1
* 17 12860
* 1 43882
* 5 11344
= 43884 59
= 11344 1
* 12860 17
spec 25249 17 25250
* 69 17
= 11356 1343
refl 43889
law 43891
subst 43890 69 12860 25242 43892
= 1 11356
spec 25261 17 25262
subst 43894 43889 43882 43895 43892
subst 43886 43889 43887 43893 43896
subst 43886 43887 43555 43888 43897
refl 43883
law 43899
subst 43885 43882 43555 43898 43900
* 10210 12860
spec 25299 12860 25300
* 70 12860
* 153 2216
= 43905 25744
refl 43904
law 43907
subst 43906 70 10210 15824 43908
= 1 43905
spec 10148 12860 25309
subst 43910 43904 43868 43911 43908
subst 43881 43904 43902 43909 43912
subst 43881 43902 43883 43903 43913
subst 43881 43883 43556 43901 43914
refl 43869
law 43916
subst 43880 43868 43556 43915 43917
subst 43872 43873 43569 43878 43918
+ 25073 1
* 117 43920
+ 43870 391
= 43921 43922
spec 11774 43851 11775
spec 43923 5 43924
subst 43867 43869 43569 43919 43925
refl 43864
law 43927
subst 43866 43859 43569 43926 43928
+ 1 43861
= 43862 43930
refl 43860
law 43932
subst 43931 70 10210 15824 43933
subst 43863 43864 43575 43929 43934
spec 11774 1 11775
spec 12890 43852 43936
subst 43858 43860 43575 43935 43937
subst 43858 43575 43558 43585 43938
= 43552 391
= 43551 1
+ 43852 1
+ 43855 5
= 43943 1
+ 43851 13
+ 25073 8
+ 5 43920
= 43946 43947
+ 25089 8
+ 25089 1
+ 5 43950
= 43949 43951
all 43952
spec 34 43851 3301
spec 43953 1 43954
spec 43948 5 43955
+ 43851 8
+ 25073 18
= 43958 43920
refl 43957
law 43960
subst 43959 8 13 23548 43961
+ 43855 1
+ 25073 25
= 43963 43964
+ 25089 5
+ 43966 1
= 43967 43949
all 43968
spec 23 43851 3301
spec 43969 5 43970
spec 43965 1 43971
subst 43944 43957 43945 43962 43972
subst 43944 43945 43853 43956 43973
= 43551 13
= 43550 1
* 5 43564
* 17 31134
= 43978 1
+ 5 43851
spec 7745 43851 12995
* 5 10210
+ 23171 43982
+ 11760 25274
= 43984 1
+ 5 43982
+ 17 25274
= 43987 25
= 25274 1
* 64 17
spec 12863 17 12864
* 59 17
= 25282 1343
refl 43992
law 43994
subst 43993 59 64 12871 43995
= 1 25282
spec 84 17 12876
subst 43997 43992 43982 43998 43995
subst 43989 43992 43990 43996 43999
subst 43989 43990 43851 43991 44000
refl 43986
law 44002
subst 43988 43982 43851 44001 44003
+ 1 25274
= 43984 44005
refl 43983
law 44007
subst 44006 23171 5 23174 44008
subst 43985 43986 43980 44004 44009
spec 23180 10210 23181
subst 43979 43983 43980 44010 44011
subst 43979 43980 43852 43981 44012
= 43550 70
refl 554
law 44015
subst 44014 553 43564 43733 44016
subst 43976 43977 43852 44013 44017
refl 555
law 44019
subst 43975 554 43852 44018 44020
subst 43941 43942 43853 43974 44021
refl 556
law 44023
subst 43940 555 43853 44022 44024
subst 43850 43854 43558 43939 44025
refl 557
law 44027
subst 43849 556 43558 44026 44028
subst 43554 43831 43773 43848 44029
subst 43554 43773 43559 43830 44030
subst 43554 43559 559 43772 44031
gen 44032
gen 44033
gen 44034
mp 563 43549 44035
intro 44036
* 262 5
* 39429 1
s 44039
= 44038 44040
imp 44041 89
all 44042
imp 44043 89
imp 44044 89
all 44045
imp 44046 89
= 58 283
imp 44048 89
all 44049
spec 40074 198 3301
spec 373 1 3301
mp 373 44051 44052
spec 7794 117 7800
= 22681 17
spec 572 5 3301
+ 6 17
= 44057 1
+ 173 5
= 1 44059
= 44059 1
= 44059 13
refl 7
law 44063
subst 44062 6 10472 23348 44064
subst 44061 10473 23355 23553 44065
subst 44060 7 23355 44066 44064
+ 238 5
spec 10476 1 10477
spec 10475 5 44069
= 44057 42
= 6 1
spec 15 1 3301
spec 14 51 44073
= 1 2270
= 2270 1
s 26804
= 23337 198
refl 44077
law 44079
subst 44078 26804 1 26806 44080
addS 1 0
law 44082
subst 44076 44077 198 44081 44083
refl 2267
law 44085
subst 44075 2267 198 44084 44086
subst 44072 2267 238 44074 44087
refl 22681
law 44089
subst 44071 198 238 44088 44090
subst 44058 44068 23355 44070 44091
subst 44058 23355 7 44067 44092
subst 44058 7 17 3301 44093
mp 44055 44056 44094
intro 44095
mp 574 44054 44096
mp 14648 44097 3301
mp 2382 44053 44098
* 32719 5
s 43472
= 44100 44101
imp 44102 89
all 44103
imp 44104 89
imp 44105 89
all 44106
imp 44107 89
* 262 1
* 261 261
* 261 44110
s 44111
= 44109 44112
imp 44113 89
all 44114
= 238 261
imp 44116 89
all 44117
imp 44118 89
spec 498 531 3301
= 238 714
imp 44121 89
all 44122
imp 44123 89
imp 382 44124
imp 41454 44125
spec 389 173 3301
spec 44126 283 44127
mp 41450 44128 41485
mp 2408 44129 3301
mp 44119 44120 44130
* 32796 5
s 43457
= 44132 44133
imp 44134 89
all 44135
imp 44136 89
imp 44137 89
all 44138
imp 44139 89
* 707 32718
* 31062 44141
+ 44142 5
* 32719 44143
= 44144 44101
imp 44145 89
all 44146
imp 44147 89
* 254 261
* 30252 44149
+ 44150 1
spec 44138 44151 3301
* 262 44151
* 39429 44150
s 44154
= 44153 44155
spec 44146 44150 3301
= 44144 1
* 262 44150
+ 44159 44109
* 32719 44142
+ 44161 44100
= 44162 1
+ 44159 44112
* 32718 32718
* 32718 44165
s 44166
+ 44161 44167
= 44168 1
* 660 44150
s 44170
+ 44159 44171
* 37914 44142
s 44173
+ 44161 44174
= 44175 1
+ 262 660
* 44177 44150
s 44178
+ 32719 37914
* 44180 44142
s 44181
* 1 44142
s 44183
= 44182 44184
= 1 39458
= 39458 1
+ 254 173
* 44188 260
s 44189
+ 707 254
* 44191 267
s 44192
= 44193 1
+ 261 660
s 44195
= 1 44180
+ 32719 1
+ 32718 1
s 44199
= 44198 44200
spec 11 261 3301
spec 44201 660 44202
refl 44177
law 44204
subst 44197 44177 44196 44203 44205
= 44193 198
* 44191 1
+ 717 440
= 44208 44209
* 14685 1
+ 40770 59
= 44211 44212
all 44213
spec 80 254 3301
spec 44214 173 44215
spec 44210 260 44216
refl 44190
law 44218
subst 44207 44189 44195 44217 44219
subst 44194 44196 44177 44206 44220
s 8654
= 39458 44222
+ 254 17
s 44224
= 1 44191
addS 254 17
law 44227
refl 44188
law 44229
subst 44226 44188 44225 44228 44230
= 709 198
+ 707 117
= 1 44233
refl 44224
law 44235
subst 44234 44224 132 3301 44236
subst 44232 132 44224 44237 27996
subst 27977 44225 44188 44231 44238
refl 39429
law 44240
subst 44223 707 44188 44239 44241
subst 44187 44190 44177 44221 44242
subst 44186 39429 44177 44243 44241
refl 44179
law 44245
subst 44185 44177 39429 44244 44246
+ 44159 44170
s 44248
+ 44161 44173
s 44250
= 44251 198
= 1 44181
* 44180 1
* 32719 1
* 37914 1
+ 44255 44256
= 44254 44257
+ 32796 5
* 44259 1
* 32796 1
+ 44261 59
= 44260 44262
all 44263
spec 80 262 3301
spec 44264 660 44265
spec 44258 44150 44266
refl 44178
law 44268
subst 44253 44178 44248 44267 44269
refl 44249
law 44271
subst 44252 44248 44178 44270 44272
addS 44159 44170
law 44274
subst 44176 44249 44179 44273 44275
subst 44176 44179 44155 44247 44276
+ 44161 198
= 44168 44278
= 1 44173
= 44173 1
* 173 30252
* 260 44149
* 44282 44283
* 267 44141
* 1 44285
= 44286 44166
* 254 31062
= 1 44288
= 44288 1
* 173 5
* 254 44291
* 254 17
* 707 44293
= 44294 717
refl 44292
law 44296
subst 44295 44291 260 3301 44297
+ 25073 2342
+ 12860 44299
+ 5 44300
= 1 44294
= 44294 1
* 10309 23090
* 10314 42396
= 44305 1
+ 23090 44299
+ 42396 1
+ 17 23103
= 44308 44309
spec 14478 12860 14479
spec 44310 44299 44311
* 51 23090
* 117 23090
+ 44313 44314
* 51 42396
* 132 42396
+ 44316 44317
= 44318 1
+ 23090 44314
+ 42396 44317
= 44321 44308
= 44317 1
+ 2342 25073
spec 26753 25073 26754
* 117 12860
+ 153 44326
* 132 2216
+ 151 44328
= 44329 1
+ 2342 44326
+ 2214 44328
= 44332 15556
= 44328 1
* 5 500
* 17 2246
= 44336 70
refl 44335
law 44338
subst 44337 500 2216 11359 44339
* 2342 17
spec 10145 17 10151
* 153 17
* 151 117
= 44344 1343
refl 44343
law 44346
subst 44345 153 2342 10159 44347
= 1 44344
spec 10166 17 10172
subst 44349 44343 44326 44350 44347
subst 44334 44343 44341 44348 44351
subst 44334 44341 44335 44342 44352
subst 44334 44335 25073 44340 44353
refl 44331
law 44355
subst 44333 44326 25073 44354 44356
+ 1 44328
= 44329 44358
refl 44327
law 44360
subst 44359 153 2342 10159 44361
subst 44330 44331 44324 44357 44362
* 132 25
+ 151 2250
= 44364 44365
spec 10517 5 10518
spec 44366 12860 44367
subst 44323 44327 44324 44363 44368
subst 44323 44324 44299 44325 44369
refl 44320
law 44371
subst 44322 44314 44299 44370 44372
+ 1 44317
= 44318 44374
= 44316 1
* 51 12860
+ 239 44377
+ 11688 43059
= 44379 1
+ 5 44377
+ 17 43059
= 44382 25
spec 56 12860 3301
refl 44381
law 44385
subst 44383 44377 12860 44384 44386
+ 1 43059
= 44379 44388
refl 44378
law 44390
subst 44389 239 5 23259 44391
subst 44380 44381 23090 44387 44392
spec 43079 12860 43080
subst 44376 44378 23090 44393 44394
refl 44315
law 44396
subst 44375 44313 23090 44395 44397
subst 44319 44320 44307 44373 44398
spec 10564 23090 10570
subst 44306 44315 44307 44399 44400
subst 44306 44307 44301 44312 44401
* 10309 44291
* 10314 44293
= 44404 10562
= 44293 1
* 11197 5
* 10309 17
= 44408 1
+ 239 69
+ 11688 500
= 44411 1
+ 5 69
+ 17 500
= 44414 25
refl 44413
law 44416
subst 44415 69 12860 25242 44417
= 44411 43879
refl 44410
law 44420
subst 44419 239 5 23259 44421
subst 44412 44413 23090 44418 44422
spec 11213 5 11214
subst 44409 44410 23090 44423 44424
= 44293 10210
refl 44291
law 44427
subst 44426 173 11197 11234 44428
subst 44406 44407 23090 44425 44429
refl 44403
law 44431
subst 44405 44291 23090 44430 44432
* 1 44293
= 44294 44434
subst 44435 254 10309 31308 44297
subst 44303 44403 44304 44433 44436
subst 44303 44304 44301 44402 44437
subst 44302 44292 44301 44438 44297
* 11197 31269
+ 17 2214
* 10309 44441
= 44442 1
+ 12860 25073
+ 31269 44444
+ 2216 25089
+ 44441 44446
= 44447 1
+ 2342 44444
+ 5 44449
+ 2214 44446
+ 17 44451
= 44452 25
= 44451 1
+ 12860 44324
+ 2214 25089
+ 2216 44456
= 44457 23103
refl 44455
law 44459
subst 44458 44324 44299 44325 44460
+ 2214 23103
+ 2216 15556
= 44462 44463
+ 1174 8
+ 5 28666
= 44465 44466
all 44467
spec 34 2342 3301
spec 44468 12860 44469
spec 44464 25073 44470
subst 44454 44455 44300 44461 44471
refl 44450
law 44473
subst 44453 44449 44300 44472 44474
+ 44441 1
+ 17 15556
= 44476 44477
spec 14478 2342 14479
spec 44478 44444 44479
subst 44448 44450 44301 44475 44480
* 51 31269
* 17 31269
+ 44482 44483
* 51 44441
* 117 44441
+ 44485 44486
= 44487 1
+ 31269 44483
+ 44441 44486
= 44490 44476
= 44486 1
+ 69 25274
+ 500 25276
= 44494 1
+ 12860 25274
+ 2216 25276
= 44497 23103
refl 44496
law 44499
subst 44498 25274 25073 25292 44500
+ 1 25276
= 44494 44502
refl 44493
law 44504
subst 44503 69 12860 25242 44505
subst 44495 44496 44444 44501 44506
* 117 25
+ 500 391
= 44508 44509
spec 11774 5 11775
spec 44510 2342 44511
subst 44492 44493 44444 44507 44512
refl 44489
law 44514
subst 44491 44483 44444 44513 44515
+ 1 44486
= 44487 44517
= 44485 1
+ 239 43673
* 51 2214
+ 11688 44521
= 44522 1
+ 5 43673
+ 17 44521
= 44525 25
spec 56 2342 3301
refl 44524
law 44528
subst 44526 43673 2342 44527 44529
+ 1 44521
= 44522 44531
refl 44520
law 44533
subst 44532 239 5 23259 44534
subst 44523 44524 31269 44530 44535
spec 43079 2342 43080
subst 44519 44520 31269 44536 44537
refl 44484
law 44539
subst 44518 44482 31269 44538 44540
subst 44488 44489 44445 44516 44541
spec 11213 31269 11214
subst 44443 44484 44445 44542 44543
subst 44443 44445 44301 44481 44544
* 11197 30252
* 10309 31062
= 44547 11211
refl 44546
law 44549
subst 44548 30252 31269 31312 44550
* 1 31062
= 44288 44552
refl 44282
law 44554
subst 44553 173 11197 11234 44555
subst 44290 44546 44440 44551 44556
subst 44290 44440 44301 44545 44557
subst 44290 44301 44292 44439 44558
subst 44290 44292 261 44298 44559
subst 44289 44282 261 44560 44555
* 32718 1
= 44562 44166
= 1 44285
= 44285 1
* 260 254
* 44566 261
* 267 707
* 44568 32718
* 1 32718
= 44569 44570
spec 12106 254 12107
refl 44567
law 44573
subst 44571 44566 261 44572 44574
= 1 44569
* 44568 1
* 267 717
= 44577 44578
spec 12259 254 12260
spec 44579 261 44580
subst 44576 44567 44283 44581 44574
subst 44565 44567 44110 44575 44582
refl 44283
law 44584
subst 44564 44283 44110 44583 44585
refl 44111
law 44587
subst 44563 44110 44283 44586 44588
subst 44287 261 44282 44561 44589
* 31062 1
* 37914 44591
* 44288 3203
= 44592 44593
* 39413 59
* 714 12460
= 44595 44596
all 44597
* 35046 59
* 1316 70
= 44599 44600
all 44601
all 44602
spec 506 173 3301
spec 44603 260 44604
spec 44598 30252 44605
spec 44594 44149 44606
subst 44281 44284 44111 44590 44607
refl 44170
law 44609
subst 44280 44170 44111 44608 44610
refl 44164
law 44612
subst 44279 44111 44170 44611 44613
subst 44169 44172 44155 44277 44614
+ 44161 1
= 44162 44616
refl 44160
law 44618
subst 44617 44109 44112 3301 44619
subst 44163 44164 44155 44615 44620
+ 44142 1
* 32719 44622
+ 44161 44255
= 44623 44624
* 32796 8
+ 44132 44261
= 44626 44627
all 44628
spec 74 262 3301
spec 44629 44150 44630
spec 44625 1 44631
subst 44158 44160 44155 44621 44632
mp 44156 44157 44633
intro 44634
mp 44148 44152 44635
intro 44636
mp 44140 3301 44637
intro 44638
gen 44639
mp 44115 44131 44640
intro 44641
dne 44642
mp 44108 3301 44643
intro 44644
gen 44645
mp 44050 44099 44646
intro 44647
dne 44648
mp 44047 3301 44649
intro 44650
gen 44651
mp 529 3301 44652
intro 44653
dne 44654
intro 44655
intro 44656
intro 44657
intro 44658
gen 44659
gen 44660
gen 44661
gen 44662
mp 552 44037 44663
intro 44664
* 2246 69
= 44666 1
* 117 83
* 117 69
* 132 44669
= 44670 1
* 117 12862
* 151 153
= 1 44673
spec 10166 70 10172
refl 502
law 44676
subst 44674 502 44672 44675 44677
= 44670 2250
= 44669 1
= 1 25807
= 25807 1
= 25807 70
refl 12862
law 44684
subst 44683 70 10210 15824 44685
subst 44682 43982 43851 44001 44686
subst 44681 12862 43851 44687 44685
* 17 64
= 44326 1
* 1 69
= 44335 59
refl 44691
law 44693
subst 44692 69 12860 25242 44694
* 10210 5
spec 25299 5 25300
* 70 5
= 44343 10210
refl 44698
law 44700
subst 44699 70 10210 15824 44701
= 1 44343
spec 10148 5 25309
subst 44703 44698 44689 44704 44701
subst 44690 44698 44696 44702 44705
subst 44690 44696 44691 44697 44706
subst 44690 44691 43851 44695 44707
= 44669 391
refl 83
law 44710
subst 44709 59 64 12871 44711
subst 44680 44689 43851 44708 44712
subst 44680 43851 12862 44688 44713
refl 44668
law 44715
subst 44679 83 12862 44714 44716
subst 44671 44672 502 44678 44717
spec 11366 59 11367
subst 44667 44668 502 44718 44719
gen 44720
gen 44721
gen 44722
gen 44723
mp 507 44665 44724
intro 44725
spec 489 1 3301
mp 382 44727 3301
* 173 1
* 17 2269
s 44730
= 44729 44731
imp 44732 89
all 44733
imp 44734 89
s 59
* 6 44736
= 44737 493
spec 44733 44736 3301
* 198 14809
* 1 2338
s 44741
= 44740 44742
subst 9786 5 198 3301 9788
* 6 5
s 44745
* 22709 44746
= 44747 1
+ 2338 44741
+ 2338 44749
+ 2338 44750
+ 1 44751
+ 1 44752
+ 1 44753
+ 51 44754
+ 51 44755
* 198 198
* 198 44757
s 44758
* 6 24169
s 44760
= 1 44761
= 44761 1
+ 44755 51
+ 491 492
+ 491 44765
+ 491 44766
+ 5 44767
+ 5 44768
+ 5 44769
+ 51 44770
+ 44771 51
= 44772 1
+ 44754 51
+ 51 44774
+ 44770 51
+ 51 44776
= 44777 238
= 44776 1
+ 51 44753
+ 1 44780
spec 23390 44753 23392
+ 44753 51
+ 1 44783
+ 44769 51
+ 5 44785
= 44786 8
= 44785 1
+ 51 44752
+ 1 44789
spec 23390 44752 23392
+ 44752 51
+ 1 44792
+ 44768 51
+ 5 44794
= 44795 8
= 44794 1
+ 51 44751
+ 1 44798
spec 23390 44751 23392
+ 44751 51
+ 1 44801
+ 44767 51
+ 5 44803
= 44804 8
= 44803 1
+ 51 44750
+ 2338 44807
+ 491 238
+ 51 9819
= 44809 44810
all 23740
spec 34 2338 3301
spec 44812 51 44813
spec 44811 44750 44814
+ 44750 51
+ 2338 44816
+ 44766 51
+ 491 44818
= 44819 9819
= 44818 1
+ 51 44749
+ 2338 44822
spec 44811 44749 44814
+ 44749 51
+ 2338 44825
+ 44765 51
+ 491 44827
= 44828 9819
= 44827 1
+ 51 44741
+ 2338 44831
spec 44811 44741 44814
+ 44741 51
+ 2338 44834
+ 492 51
+ 491 44836
= 44837 9819
+ 492 1
+ 1 492
= 44839 44840
spec 15 44741 3301
spec 44841 51 44842
refl 44835
law 44844
subst 44838 44834 44831 44843 44845
+ 44765 1
+ 491 44839
= 44847 44848
+ 2269 5
+ 44850 1
= 44851 23738
all 44852
spec 23 2338 3301
spec 44853 44741 44854
spec 44849 51 44855
subst 44830 44835 44832 44846 44856
subst 44830 44832 44822 44833 44857
refl 44826
law 44859
subst 44829 44825 44822 44858 44860
+ 44766 1
+ 491 44847
= 44862 44863
spec 44853 44749 44854
spec 44864 51 44865
subst 44821 44826 44823 44861 44866
subst 44821 44823 44807 44824 44867
refl 44817
law 44869
subst 44820 44816 44807 44868 44870
+ 44767 1
+ 491 44862
= 44872 44873
spec 44853 44750 44854
spec 44874 51 44875
subst 44806 44817 44808 44871 44876
subst 44806 44808 44798 44815 44877
refl 44802
law 44879
subst 44805 44801 44798 44878 44880
+ 44768 1
+ 5 44872
= 44882 44883
spec 22 44751 23115
spec 44884 51 44885
subst 44797 44802 44799 44881 44886
subst 44797 44799 44789 44800 44887
refl 44793
law 44889
subst 44796 44792 44789 44888 44890
+ 44769 1
+ 5 44882
= 44892 44893
spec 22 44752 23115
spec 44894 51 44895
subst 44788 44793 44790 44891 44896
subst 44788 44790 44780 44791 44897
refl 44784
law 44899
subst 44787 44783 44780 44898 44900
+ 44770 1
+ 5 44892
= 44902 44903
spec 22 44753 23115
spec 44904 51 44905
subst 44779 44784 44781 44901 44906
subst 44779 44781 44755 44782 44907
refl 44775
law 44909
subst 44778 44774 44755 44908 44910
+ 44771 1
+ 51 44902
= 44912 44913
spec 10476 44754 10477
spec 44914 51 44915
subst 44773 44775 44756 44911 44916
s 44755
= 1 44772
+ 44755 0
s 44920
+ 44771 0
s 44922
= 44923 198
add0 44755
law 44925
refl 44921
law 44927
subst 44924 44920 44755 44926 44928
addS 44755 0
law 44930
subst 44773 44921 44918 44929 44931
refl 44764
law 44933
subst 44919 44764 44918 44932 44934
= 44761 198
= 44760 1
+ 1 2338
+ 1 44938
+ 51 44939
* 238 44940
* 10472 24173
= 44942 1
+ 1 44750
+ 44940 44944
+ 5 44766
+ 24173 44946
= 44947 1
+ 44939 44944
+ 51 44949
+ 23620 44946
+ 51 44951
= 44952 238
= 44951 1
+ 44938 44944
+ 1 44955
+ 23141 44946
+ 5 44957
= 44958 8
= 44957 1
+ 2338 44944
+ 1 44961
+ 491 44946
+ 5 44963
= 44964 8
+ 491 8
+ 5 9819
= 44966 44967
spec 44812 1 44813
spec 44968 44750 44969
refl 44962
law 44971
subst 44965 44961 44752 44970 44972
+ 23141 1
= 44974 44967
spec 22 2338 23115
spec 44975 44944 44976
subst 44960 44962 44753 44973 44977
refl 44956
law 44979
subst 44959 44955 44753 44978 44980
+ 23620 1
+ 5 44974
= 44982 44983
spec 22 44938 23115
spec 44984 44944 44985
subst 44954 44956 44754 44981 44986
refl 44950
law 44988
subst 44953 44949 44754 44987 44989
+ 24173 1
+ 51 44982
= 44991 44992
spec 10476 44939 10477
spec 44993 44944 44994
subst 44948 44950 44755 44990 44995
* 51 44940
* 1 44940
+ 44997 44998
* 51 24173
* 5 24173
+ 45000 45001
= 45002 1
+ 44940 44998
+ 24173 45001
= 45005 44991
= 45001 1
* 1 44939
+ 52 45008
* 5 23620
+ 23171 45010
= 45011 1
+ 1 45008
+ 5 45010
= 45014 8
= 45010 1
* 1 44938
+ 2338 45017
* 5 23141
+ 491 45019
= 45020 9819
* 5 8
+ 491 59
= 45022 45023
spec 73 1 23217
spec 45024 2338 45025
refl 45018
law 45027
subst 45021 45017 44749 45026 45028
spec 45024 44938 45025
subst 45016 45018 44750 45029 45030
refl 45013
law 45032
subst 45015 45008 44750 45031 45033
+ 1 45010
= 45011 45035
refl 45009
law 45037
subst 45036 52 1 23210 45038
subst 45012 45013 44944 45034 45039
spec 23216 44939 23218
subst 45007 45009 44944 45040 45041
refl 45004
law 45043
subst 45006 44998 44944 45042 45044
+ 1 45001
= 45002 45046
= 45000 1
* 51 44939
+ 9820 45049
* 51 23620
+ 9820 45051
= 45052 1
+ 51 45049
+ 51 45051
= 45055 238
= 45051 1
* 51 44938
+ 55 45058
* 51 23141
+ 239 45060
= 45061 1
+ 1 45058
+ 5 45060
= 45064 8
= 45060 1
* 51 2338
+ 55 45067
+ 239 13790
= 45069 1
+ 1 45067
+ 5 13790
= 45072 8
spec 56 2338 3301
refl 45071
law 45075
subst 45073 45067 2338 45074 45076
+ 1 13790
= 45069 45078
refl 45068
law 45080
subst 45079 55 1 15759 45081
subst 45070 45071 44938 45077 45082
spec 10552 2338 23495
subst 45066 45068 44938 45083 45084
refl 45063
law 45086
subst 45065 45058 44938 45085 45087
+ 1 45060
= 45061 45089
refl 45059
law 45091
subst 45090 55 1 15759 45092
subst 45062 45063 44939 45088 45093
spec 10552 44938 23495
subst 45057 45059 44939 45094 45095
refl 45054
law 45097
subst 45056 45049 44939 45096 45098
+ 1 45051
= 45052 45100
refl 45050
law 45102
subst 45101 9820 51 9837 45103
subst 45053 45054 44940 45099 45104
spec 10549 44939 10555
subst 45048 45050 44940 45105 45106
refl 44999
law 45108
subst 45047 44997 44940 45107 45109
subst 45003 45004 44945 45045 45110
spec 10568 1 10569
spec 10567 44940 45112
subst 44943 44999 44945 45111 45113
subst 44943 44945 44755 44996 45114
* 238 44757
* 10472 24169
= 45117 10565
= 24169 1
* 238 238
= 24291 1
+ 238 44938
spec 10475 44938 44069
* 1 238
+ 10547 45124
= 24295 1
+ 238 45124
= 24297 10473
= 23163 1
+ 52 2338
+ 1 491
= 23172 45131
refl 45130
law 45133
subst 45132 52 1 23210 45134
spec 23216 1 23218
subst 45129 45130 44938 45135 45136
refl 45127
law 45138
subst 45128 45124 44938 45137 45139
+ 1 23163
= 24295 45141
= 22846 1
= 23255 1
+ 51 55
= 23257 238
refl 45145
law 45147
subst 45146 55 1 15759 45148
= 23255 23484
refl 10548
law 45151
subst 45150 9820 51 9837 45152
subst 45144 45145 238 45149 45153
spec 10549 1 10555
subst 45143 10548 238 45154 45155
refl 45125
law 45157
subst 45142 10547 238 45156 45158
subst 45126 45127 45122 45140 45159
spec 10567 238 45112
subst 45121 45125 45122 45160 45161
subst 45121 45122 44940 45123 45162
* 238 198
= 24314 10565
refl 45164
law 45166
subst 45165 198 238 44088 45167
* 1 6
= 24169 45169
refl 44757
law 45171
subst 45170 198 238 44088 45172
subst 45119 45164 45120 45168 45173
subst 45119 45120 44940 45163 45174
refl 45116
law 45176
subst 45118 44757 44940 45175 45177
* 1 24169
= 44760 45179
refl 44758
law 45181
subst 45180 198 238 44088 45182
subst 44937 45116 44941 45178 45183
subst 44937 44941 44755 45115 45184
refl 44759
law 45186
subst 44936 44758 44755 45185 45187
subst 44763 44918 44764 44935 45188
subst 44763 44764 44756 44917 45189
subst 44762 44759 44756 45190 45187
+ 51 44938
* 24124 45192
* 23536 24254
= 45194 1
+ 1 44944
+ 51 45196
+ 45192 45197
+ 5 44946
+ 51 45199
+ 24254 45200
= 45201 1
+ 44938 45197
+ 51 45203
+ 23141 45200
+ 51 45205
= 45206 238
= 45205 1
+ 2338 45197
+ 1 45209
+ 491 45200
+ 5 45211
= 45212 8
= 45211 1
+ 2338 45196
+ 51 45215
+ 491 45199
+ 51 45217
= 45218 238
= 45217 1
spec 44968 44944 44969
subst 45220 44962 44753 44973 45221
refl 45216
law 45223
subst 45219 45215 44753 45222 45224
spec 44811 45196 44814
subst 45214 45216 44780 45225 45226
refl 45210
law 45228
subst 45213 45209 44780 45227 45229
spec 44975 45197 44976
subst 45208 45210 44781 45230 45231
subst 45208 44781 44755 44782 45232
refl 45204
law 45234
subst 45207 45203 44755 45233 45235
+ 24254 1
+ 51 44974
= 45237 45238
spec 10476 44938 10477
spec 45239 45197 45240
subst 45202 45204 44756 45236 45241
* 51 45192
* 238 45192
+ 45243 45244
* 51 24254
* 10472 24254
+ 45246 45247
= 45248 1
+ 45192 45244
+ 24254 45247
= 45251 45237
= 45247 1
+ 1 44749
+ 45192 45254
+ 5 44765
+ 24254 45256
= 45257 1
+ 44938 45254
+ 51 45259
+ 23141 45256
+ 51 45261
= 45262 238
= 45261 1
+ 2338 45254
+ 1 45265
+ 491 45256
+ 5 45267
= 45268 8
spec 44968 44749 44969
refl 45266
law 45271
subst 45269 45265 44944 45270 45272
spec 44975 45254 44976
subst 45264 45266 45196 45273 45274
refl 45260
law 45276
subst 45263 45259 45196 45275 45277
spec 45239 45254 45240
subst 45258 45260 45197 45278 45279
* 1 45192
+ 45243 45281
* 5 24254
+ 45246 45283
= 45284 1
+ 45192 45281
+ 24254 45283
= 45287 45237
= 45283 1
+ 52 45017
+ 23171 45019
= 45291 1
+ 1 45017
+ 5 45019
= 45294 8
refl 45293
law 45296
subst 45295 45017 44749 45026 45297
+ 1 45019
= 45291 45299
refl 45290
law 45301
subst 45300 52 1 23210 45302
subst 45292 45293 45254 45298 45303
spec 23216 44938 23218
subst 45289 45290 45254 45304 45305
refl 45286
law 45307
subst 45288 45281 45254 45306 45308
+ 1 45283
= 45284 45310
= 45246 1
+ 9820 45058
+ 9820 45060
= 45314 1
+ 51 45058
+ 51 45060
= 45317 238
refl 45316
law 45319
subst 45318 45058 44938 45085 45320
= 45314 45089
refl 45313
law 45323
subst 45322 9820 51 9837 45324
subst 45315 45316 45192 45321 45325
spec 10549 44938 10555
subst 45312 45313 45192 45326 45327
refl 45282
law 45329
subst 45311 45243 45192 45328 45330
subst 45285 45286 45255 45309 45331
spec 10567 45192 45112
subst 45253 45282 45255 45332 45333
subst 45253 45255 45197 45280 45334
refl 45250
law 45336
subst 45252 45244 45197 45335 45337
+ 1 45247
= 45248 45339
refl 45245
law 45341
subst 45340 45243 45192 45328 45342
subst 45249 45250 45198 45338 45343
* 23536 1
+ 55 10565
= 45345 45346
spec 10568 238 10569
spec 45347 45192 45348
subst 45195 45245 45198 45344 45349
subst 45195 45198 44756 45242 45350
* 198 1
s 45352
* 24124 45353
* 23536 44746
= 45355 45345
= 44746 1
+ 44938 51
= 24257 1
+ 51 2338
+ 1 45360
spec 23390 2338 23392
+ 1 22682
= 24265 8
= 9819 45131
spec 15 2338 3301
spec 45365 51 45366
refl 45363
law 45368
subst 45364 22682 45360 45367 45369
spec 44975 51 44976
subst 45359 45363 45361 45370 45371
subst 45359 45361 45192 45362 45372
s 44938
= 1 24257
+ 44938 0
s 45376
+ 23141 0
s 45378
= 45379 198
add0 44938
law 45381
refl 45377
law 45383
subst 45380 45376 44938 45382 45384
addS 44938 0
law 45386
subst 45359 45377 45374 45385 45387
refl 45358
law 45389
subst 45375 45358 45374 45388 45390
= 44746 198
= 44745 1
* 238 1
* 10472 5
= 45395 1
+ 55 2338
+ 239 491
= 45398 45131
refl 45397
law 45400
subst 45399 55 1 15759 45401
spec 10567 1 45112
subst 45396 45397 44938 45402 45403
= 44745 64
refl 45352
law 45406
subst 45405 198 238 44088 45407
subst 45393 45394 44938 45404 45408
refl 45353
law 45410
subst 45392 45352 44938 45409 45411
subst 45357 45374 45358 45391 45412
subst 45357 45358 45192 45373 45413
refl 45354
law 45415
subst 45356 45353 45192 45414 45416
* 1 44746
= 44747 45418
s 198
= 22709 1
+ 238 51
= 23565 1
+ 51 2267
= 23568 238
refl 45424
law 45426
subst 45425 2267 238 44074 45427
spec 10475 51 44069
subst 45423 45424 24124 45428 45429
s 238
= 1 23565
+ 238 0
s 45433
= 23579 198
add0 238
law 45436
refl 45434
law 45438
subst 45435 45433 238 45437 45439
addS 238 0
law 45441
subst 45423 45434 45431 45440 45442
refl 45422
law 45444
subst 45432 45422 45431 45443 45445
= 22709 198
refl 45420
law 45448
subst 45447 198 238 44088 45449
subst 45421 45431 45422 45446 45450
subst 45421 45422 24124 45430 45451
* 45420 45353
refl 45453
law 45454
subst 45419 45420 24124 45452 45455
subst 44748 45354 45193 45417 45456
subst 44748 45193 44756 45351 45457
subst 44748 44756 44759 45191 45458
subst 44743 198 5 44744 45459
mp 44738 44739 45460
intro 45461
mp 44735 3301 45462
intro 45463
gen 45464
mp 201 44728 45465
intro 45466
dne 45467
intro 45468
gen 45469
mp 499 44726 45470
intro 45471
spec 203 1 3301
mp 382 33855 3301
mp 7237 45474 8088
intro 45475
mp 197 45473 45476
intro 45477
gen 45478
mp 490 45472 45479
intro 45480
imp 468 89
all 45482
= 40579 17
imp 45484 89
all 45485
imp 45486 89
imp 45487 89
imp 282 45488
imp 45489 89
imp 45490 89
all 45491
imp 45492 89
* 198 5
spec 452 45494 3301
spec 45493 17 45495
imp 292 89
all 45497
imp 45498 89
spec 45497 1 3301
imp 40586 292
* 532 1
+ 45502 5
= 45503 260
imp 45504 89
all 45505
imp 45506 89
imp 45507 89
imp 32081 45508
imp 45509 89
imp 45510 32090
all 45511
= 461 267
imp 45513 89
all 45514
imp 45515 89
imp 45516 89
imp 459 45517
imp 45518 89
imp 45519 32100
all 45520
all 45521
spec 481 117 3301
spec 45522 17 45523
spec 45512 5 45524
spec 45501 1 45525
mp 468 45526 3301
mp 477 45500 45527
intro 45528
mp 45499 3301 45529
intro 45530
gen 45531
mp 45483 45496 45532
intro 45533
dne 45534
gen 45535
gen 45536
gen 45537
mp 488 45481 45538
intro 45539
mp 467 3301 40713
intro 45541
dne 45542
mp 459 3301 45543
mp 465 3301 3301
intro 45545
intro 45546
mp 467 3301 45547
intro 45548
dne 45549
spec 612 1 3301
= 1 40726
subst 45552 461 132 3301 40734
subst 33564 461 470 40735 45553
mp 471 45551 45554
intro 45555
mp 614 3301 45556
intro 45557
gen 45558
mp 464 45550 45559
intro 45560
dne 45561
mp 474 45544 45562
intro 45563
intro 45564
gen 45565
gen 45566
gen 45567
gen 45568
mp 482 45540 45569
intro 45570
= 441 173
imp 45572 89
all 45573
imp 45574 89
imp 45575 89
imp 439 45576
imp 45577 89
imp 45578 89
all 45579
imp 45580 89
imp 451 45581
all 45582
+ 44729 5
= 45584 0
imp 45585 89
all 45586
imp 45587 89
imp 45588 89
imp 8550 45589
imp 45590 89
imp 45591 89
all 45592
imp 45593 89
ind 451
+ 58 0
= 45596 0
imp 45597 89
all 45598
imp 45599 89
imp 45600 89
imp 373 45601
imp 45602 89
spec 45592 0 3301
mp 373 3301 44052
* 198 0
+ 45606 0
= 45607 0
spec 45598 0 3301
* 6 0
+ 45610 0
= 45611 1
mul0 198
law 45613
add0 45606
law 45615
subst 45612 45606 0 45614 45616
mp 45608 45609 45617
intro 45618
mp 45600 45605 45619
intro 45620
mp 45603 45604 45621
intro 45622
mp 45594 45595 45623
+ 717 5
= 45625 254
imp 45626 89
all 45627
imp 45628 89
imp 45629 89
imp 43238 45630
imp 45631 89
imp 45632 89
all 45633
imp 45634 89
mp 445 3301 3301
intro 45636
intro 45637
mp 447 3301 45638
intro 45639
dne 45640
+ 40770 5
= 45642 707
imp 45643 89
all 45644
imp 45645 89
imp 45646 89
imp 43320 45647
imp 45648 89
imp 45649 89
all 45650
imp 45651 89
= 6 254
imp 45653 89
= 35893 707
imp 45655 89
all 45656
imp 45657 89
+ 717 173
= 45659 254
imp 45660 89
all 45661
imp 45662 89
imp 45663 89
imp 45658 45664
imp 45665 89
spec 45650 6 3301
imp 23333 89
= 35898 5
imp 45669 89
all 45670
imp 45671 89
imp 45668 45672
imp 5770 45673
spec 215 6 3301
spec 45674 254 45675
mp 39980 45676 3301
mp 45654 45677 3301
mp 45658 3301 45678
+ 440 6
= 45680 173
spec 45661 1 3301
+ 714 173
= 45683 1
s 441
s 40756
= 45686 198
refl 45685
law 45688
subst 45687 441 17 3301 45689
addS 440 5
law 45691
subst 45684 45685 173 45690 45692
mp 45681 45682 45693
intro 45694
mp 45663 45679 45695
intro 45696
mp 45666 45667 45697
intro 45698
mp 45652 3301 45699
intro 45700
+ 717 0
= 45702 254
imp 45703 89
all 45704
imp 45705 89
imp 45706 89
imp 41454 45707
imp 45708 89
spec 45650 0 3301
spec 373 117 3301
mp 41454 3301 45711
* 254 198
+ 45713 0
= 45714 173
spec 45704 198 3301
+ 41187 0
= 45717 1
+ 440 254
= 41033 1
+ 64 1
+ 64 173
= 45721 45722
= 1 707
= 1 173
refl 6
law 45726
subst 45725 6 254 3301 45727
refl 254
law 45729
subst 45724 254 6 45728 45730
+ 58 6
refl 45732
law 45733
subst 45723 6 254 45731 45734
subst 45720 45680 173 45693 45735
mulS 254 1
law 45737
add0 45713
law 45739
subst 45718 45713 45719 45738 45740
subst 45718 45719 173 45736 45741
mp 45715 45716 45742
intro 45743
mp 45706 45712 45744
intro 45745
mp 45709 45710 45746
intro 45747
mp 45652 3301 45748
intro 45749
mp 45654 45701 45750
intro 45751
dne 45752
mp 45652 3301 45753
intro 45754
gen 45755
mp 444 45641 45756
intro 45757
dne 45758
intro 45759
mp 447 3301 40924
intro 45761
dne 45762
mp 439 45760 45763
mp 45635 3301 45764
intro 45765
gen 45766
mp 450 3301 45767
intro 45768
dne 45769
intro 45770
gen 45771
mp 45583 45624 45772
gen 45773
mp 453 45571 45774
intro 45775
= 8 254
imp 45777 89
all 45778
imp 45779 89
imp 45780 421
imp 382 45781
all 45782
imp 45783 425
imp 45784 89
imp 45785 89
imp 382 45786
imp 45787 89
imp 45788 89
all 45789
imp 45790 89
imp 433 45791
all 45792
imp 2049 421
imp 382 45794
all 45795
imp 45796 205
imp 45797 89
imp 45798 89
imp 382 45799
imp 45800 89
imp 45801 89
all 45802
imp 45803 89
ind 433
= 59 173
imp 45806 89
all 45807
imp 45808 89
imp 2049 45809
imp 382 45810
all 45811
imp 107 89
imp 45812 45813
imp 45814 89
imp 45815 89
imp 373 45816
imp 45817 89
spec 45802 198 3301
= 238 0
imp 45820 89
all 45821
imp 45822 89
spec 186 0 3301
spec 3686 1 3687
spec 3685 0 45825
mp 382 45826 3301
mp 2049 45827 3301
mp 45823 45824 45828
intro 45829
dne 45830
intro 45831
intro 45832
gen 45833
mp 45812 3301 45834
mp 107 45835 14850
intro 45836
mp 45815 45605 45837
intro 45838
mp 45818 45819 45839
intro 45840
mp 45804 45805 45841
= 8 707
imp 45843 89
all 45844
imp 45845 89
imp 45846 421
imp 382 45847
all 45848
imp 769 89
imp 45849 45850
imp 45851 89
imp 45852 89
imp 382 45853
imp 45854 89
imp 45855 89
all 45856
imp 45857 89
* 5 173
= 238 45859
imp 45860 89
all 45861
imp 45862 89
* 17 254
= 59 45864
imp 45865 89
all 45866
imp 45867 89
imp 45780 45868
imp 382 45869
all 45870
= 118 45859
imp 45872 89
all 45873
imp 45874 89
imp 45875 89
imp 45871 45876
imp 45877 89
imp 45878 89
imp 45863 45879
imp 45880 89
spec 45856 45169 3301
spec 388 6 33952
mp 382 45883 3301
spec 373 5 3301
mp 14881 45884 45885
mp 45863 3301 45886
imp 45725 89
= 70 117
imp 45889 89
all 45890
imp 45891 89
= 70 153
imp 45893 89
all 45894
imp 45895 89
imp 45892 45896
spec 402 1 3301
spec 401 5 45898
spec 45897 173 45899
imp 515 567
imp 382 45901
spec 45902 1 3301
mp 382 45903 3301
spec 404 17 43438
spec 214 173 41275
mp 45780 45906 3301
mp 45888 45907 3301
mp 439 45905 45908
mp 417 45904 45909
mp 421 45900 45910
mp 45868 3301 45911
intro 45912
= 64 45859
spec 45866 5 3301
= 10210 45864
subst 3264 1 173 3301 8087
= 440 11814
spec 66 173 3301
spec 45918 5 45919
subst 45916 173 1 45917 45920
mp 45914 45915 45921
intro 45922
mp 45868 3301 45923
intro 45924
mp 45888 45913 45925
intro 45926
dne 45927
intro 45928
intro 45929
gen 45930
mp 45871 3301 45931
= 8 45859
imp 45933 89
all 45934
imp 45935 89
spec 21436 1 21437
spec 7885 45169 45937
mp 126 45938 3301
spec 412 1 3301
spec 411 6 45940
mp 14881 45941 45885
mp 45936 45939 45942
mp 45875 45932 45943
intro 45944
mp 45878 45887 45945
intro 45946
mp 45881 45882 45947
intro 45948
intro 45949
mp 126 3301 3301
intro 45951
intro 45952
mp 426 3301 45953
intro 45954
dne 45955
mp 126 45950 45956
intro 45957
mp 424 3301 3301
intro 45959
intro 45960
mp 426 3301 45961
intro 45962
dne 45963
mp 424 45958 45964
intro 45965
mp 427 3301 3301
intro 45967
intro 45968
mp 429 3301 45969
intro 45970
dne 45971
mp 427 45966 45972
intro 45973
mp 429 3301 39946
intro 45975
dne 45976
mp 382 45974 45977
intro 45978
mp 430 45979 3301
mp 45858 3301 45980
intro 45981
gen 45982
mp 432 3301 45983
intro 45984
dne 45985
intro 45986
gen 45987
mp 45793 45842 45988
gen 45989
mp 435 45776 45990
intro 45991
+ 11760 1
= 45993 69
imp 45994 89
all 45995
imp 45996 89
= 25 11760
imp 45998 89
all 45999
imp 46000 89
= 118 10493
imp 46002 89
all 46003
imp 46004 89
+ 10493 1
= 46006 5
imp 46007 89
all 46008
imp 46009 89
imp 46010 126
imp 46005 46011
spec 7886 23171 7887
spec 46012 59 46013
= 5 23171
spec 30739 23171 30740
= 1 11760
refl 23171
law 46018
subst 46017 23171 5 23174 46019
mp 46015 46016 46020
mp 46001 46014 46021
= 46006 153
imp 46023 89
all 46024
imp 46025 89
imp 382 46026
imp 7942 46027
= 152 2248
imp 46029 89
all 46030
imp 46031 89
imp 113 46032
imp 7946 46033
all 46034
spec 30957 5 30958
spec 46035 51 46036
spec 46028 1 46037
mp 14826 46038 14891
mp 382 46039 3301
mp 45997 46022 46040
intro 46041
gen 46042
gen 46043
mp 413 45992 46044
intro 46045
+ 2336 1
= 46047 2270
imp 46048 89
all 46049
imp 46050 89
= 8418 18
imp 46052 89
all 46053
imp 46054 89
imp 46055 5778
all 46056
spec 171 5 3301
spec 46057 1 46058
spec 169 51 46059
= 174 2270
imp 46061 89
all 46062
imp 46063 89
= 46047 173
imp 46065 89
all 46066
imp 46067 89
+ 2420 1
= 46069 254
imp 46070 89
all 46071
imp 46072 89
= 46069 5
imp 46074 89
all 46075
imp 46076 89
imp 5770 46077
imp 46073 46078
+ 8647 1
= 46080 17
imp 46081 89
all 46082
imp 46083 89
= 46080 5
imp 46085 89
all 46086
imp 46087 89
imp 113 46088
imp 46084 46089
all 46090
spec 130 2270 3301
spec 46091 6 46092
spec 46079 2267 46093
= 2270 6
imp 23336 46077
spec 115 2270 3301
spec 46096 6 46097
subst 45725 6 10472 23348 45727
subst 23336 10472 6 46099 23334
mp 46095 46098 46100
mp 46068 46094 46101
= 7 2270
imp 46103 89
all 46104
imp 46105 89
imp 191 5770
imp 21449 46107
spec 7740 198 7741
spec 46108 2267 46109
mp 178 46110 3301
= 198 2267
imp 44072 191
spec 115 198 3301
spec 46113 2267 46114
subst 44075 2267 238 44074 44086
subst 44072 238 2267 46116 44088
mp 46112 46115 46117
mp 46106 46111 46118
mp 46064 46102 46119
mp 46051 46060 46120
intro 46121
gen 46122
gen 46123
mp 406 46046 46124
intro 46125
= 2250 500
imp 46127 89
all 46128
imp 46129 89
* 117 64
= 46131 69
spec 46128 64 3301
* 132 12860
= 46134 1
* 391 5
* 2248 17
= 46137 10210
refl 46136
law 46139
subst 46138 391 17 3301 46140
= 1 46137
spec 10627 5 25504
subst 46142 46136 46131 46143 46140
subst 46135 46136 69 46141 46144
mp 46132 46133 46145
intro 46146
mp 46130 3301 46147
intro 46148
gen 46149
mp 394 3301 46150
intro 46151
dne 46152
intro 46153
gen 46154
gen 46155
gen 46156
mp 403 46126 46157
intro 46158
= 9872 69
imp 46160 89
all 46161
imp 46162 89
= 238 9820
imp 46164 89
all 46165
imp 46166 89
imp 9885 382
imp 46167 46168
spec 3686 9820 3687
spec 46169 59 46170
= 51 9820
imp 30745 382
spec 115 51 3301
spec 46173 9820 46174
mp 46172 46175 9840
mp 46167 46171 46176
= 9872 153
imp 46178 89
all 46179
imp 46180 89
imp 382 46181
imp 641 46182
= 41465 2248
imp 46184 89
all 46185
imp 46186 89
imp 113 46187
imp 511 46188
all 46189
spec 41480 5 41481
spec 46190 51 46191
spec 46183 1 46192
mp 378 46193 3301
mp 382 46194 3301
mp 46163 46177 46195
intro 46196
intro 46197
gen 46198
gen 46199
mp 390 46159 46200
intro 46201
gen 14887
mp 374 46202 46203
intro 46204
= 51 230
imp 46206 89
all 46207
imp 46208 89
imp 46209 89
imp 228 46210
imp 46211 89
= 51 269
imp 46213 89
all 46214
imp 46215 89
imp 46216 89
imp 266 46217
imp 46218 89
s 31736
+ 46220 1
= 46221 302
imp 46222 89
all 46223
imp 46224 89
+ 307 31736
= 51 46226
imp 46227 89
all 46228
imp 46229 89
imp 46230 89
imp 46225 46231
imp 46232 89
+ 17 1297
s 46234
+ 46235 1
= 46236 321
imp 46237 89
all 46238
imp 46239 89
+ 326 46234
= 283 46241
imp 46242 89
all 46243
imp 46244 89
imp 46245 89
imp 46240 46246
imp 46247 89
imp 46248 89
imp 46233 46249
imp 46250 89
imp 292 46251
imp 46219 46252
imp 259 46253
all 46254
all 46255
all 46256
imp 46212 344
imp 46258 89
imp 46259 89
imp 46257 46260
imp 46261 89
imp 46262 89
imp 253 46263
imp 46264 89
imp 46265 89
imp 46212 46266
imp 46267 89
imp 46268 89
all 46269
imp 46270 89
imp 46271 89
all 46272
imp 46273 89
imp 46274 89
all 46275
imp 46276 89
spec 365 51 3301
* 254 51
s 46279
= 174 46280
imp 46281 89
all 46282
imp 46283 89
* 1 46280
+ 46285 17
= 51 46286
imp 46287 89
all 46288
imp 46289 89
imp 46290 89
imp 46284 46291
imp 46292 89
s 9242
+ 46294 1
* 300 51
s 46296
= 46295 46297
imp 46298 89
all 46299
imp 46300 89
* 1 46297
+ 46302 9242
= 51 46303
imp 46304 89
all 46305
imp 46306 89
imp 46307 89
imp 46301 46308
imp 46309 89
s 9188
+ 46311 1
= 46312 321
imp 46313 89
all 46314
imp 46315 89
+ 326 9188
= 283 46317
imp 46318 89
all 46319
imp 46320 89
imp 46321 89
imp 46316 46322
imp 46323 89
imp 46324 89
imp 46310 46325
imp 46326 89
imp 292 46327
imp 46293 46328
imp 259 46329
all 46330
all 46331
all 46332
imp 36474 344
imp 46334 89
imp 46335 89
imp 46333 46336
imp 46337 89
imp 46338 89
imp 253 46339
imp 46340 89
imp 46341 89
imp 36474 46342
imp 46343 89
imp 46344 89
all 46345
imp 46346 89
imp 46347 89
all 46348
imp 46349 89
spec 46275 51 3301
= 0 246
imp 46352 89
all 46353
imp 46354 89
imp 46355 89
imp 244 46356
imp 46357 89
= 0 285
imp 46359 89
all 46360
imp 46361 89
imp 46362 89
imp 282 46363
imp 46364 89
+ 8436 2090
s 46366
+ 46367 1
= 46368 46297
imp 46369 89
all 46370
imp 46371 89
+ 46302 46366
= 51 46373
imp 46374 89
all 46375
imp 46376 89
imp 46377 89
imp 46372 46378
imp 46379 89
+ 17 1222
s 46381
+ 46382 1
= 46383 321
imp 46384 89
all 46385
imp 46386 89
+ 326 46381
= 0 46388
imp 46389 89
all 46390
imp 46391 89
imp 46392 89
imp 46387 46393
imp 46394 89
imp 46395 89
imp 46380 46396
imp 46397 89
imp 46365 46398
imp 46293 46399
imp 259 46400
all 46401
all 46402
all 46403
imp 46358 89
imp 36474 46405
imp 46406 89
imp 46407 89
imp 46404 46408
imp 46409 89
imp 46410 89
imp 46358 46411
imp 46412 89
imp 46413 89
imp 36474 46414
imp 46415 89
imp 46416 89
all 46417
imp 46418 89
spec 46348 0 3301
= 238 36461
imp 46421 89
all 46422
imp 46423 89
+ 36466 0
= 0 46425
imp 46426 89
all 46427
imp 46428 89
imp 46429 89
imp 46424 46430
imp 46431 89
= 7 46280
imp 46433 89
all 46434
imp 46435 89
+ 46285 5
= 0 46437
imp 46438 89
all 46439
imp 46440 89
imp 46441 89
imp 46436 46442
imp 46443 89
+ 10997 2248
s 46445
+ 46446 1
= 46447 46297
imp 46448 89
all 46449
imp 46450 89
+ 46302 46445
= 51 46452
imp 46453 89
all 46454
imp 46455 89
imp 46456 89
imp 46451 46457
imp 46458 89
+ 17 1100
s 46460
+ 46461 1
= 46462 46297
imp 46463 89
all 46464
imp 46465 89
+ 46302 46460
= 0 46467
imp 46468 89
all 46469
imp 46470 89
imp 46471 89
imp 46466 46472
imp 46473 89
imp 46474 89
imp 46459 46475
imp 46476 89
imp 46444 46477
imp 46293 46478
imp 259 46479
all 46480
all 46481
all 46482
imp 46432 89
imp 36474 46484
imp 46485 89
imp 46486 89
imp 46483 46487
imp 46488 89
imp 46489 89
imp 46432 46490
imp 46491 89
imp 46492 89
imp 36474 46493
imp 46494 89
spec 46417 51 3301
= 11684 36461
spec 46422 51 3301
mp 46497 46498 36528
intro 46499
mp 46424 3301 46500
+ 36538 0
= 0 46502
spec 46427 0 3301
= 1 46502
= 46502 1
+ 0 0
add0 0
law 46508
= 46502 26804
refl 46502
law 46511
subst 46510 36538 0 36552 46512
subst 46506 46507 0 46509 46513
subst 46505 46502 0 46514 46512
mp 46503 46504 46515
intro 46516
mp 46429 46501 46517
intro 46518
mp 46432 3301 46519
= 255 117
imp 46521 89
all 46522
imp 46523 89
spec 186 17 3301
= 708 0
imp 46526 89
all 46527
imp 46528 89
imp 102 5738
imp 46529 46530
spec 21442 0 21443
spec 46531 17 46532
mp 259 46533 3301
mp 7236 46534 7243
mp 46524 46525 46535
intro 46536
dne 46537
intro 46538
intro 46539
intro 46540
gen 46541
gen 46542
gen 46543
mp 46483 3301 46544
mp 46432 36562 46519
intro 46546
mp 46486 46545 46547
intro 46548
mp 46489 46520 46549
intro 46550
mp 46492 36562 46551
intro 46552
mp 46495 46496 46553
intro 46554
mp 46419 46420 46555
intro 46556
mp 46350 46351 46557
intro 46558
mp 46277 46278 46559
intro 46560
gen 46561
gen 46562
mp 369 46205 46563
intro 46564
spec 7740 1 7741
spec 7797 5 46566
spec 36146 1 36147
mp 113 46568 3301
mp 192 46569 3301
mp 191 46567 46570
mp 209 46571 3301
mp 7822 7823 46572
intro 46573
dne 46574
intro 46575
intro 46576
gen 46577
gen 46578
mp 220 46565 46579
intro 46580
mp 197 45473 3301
spec 1997 1 3301
= 14678 1
= 1 138
refl 140
law 46586
subst 46585 140 17 3301 46587
subst 16466 17 140 46588 16596
= 14678 133
+ 51 7747
+ 117 198
+ 132 6
= 1 46593
= 46593 1
+ 132 10472
= 46596 1
+ 51 7947
= 46598 238
spec 8390 1 8391
refl 11616
law 46601
subst 46599 118 7747 46600 46602
+ 132 238
+ 51 133
= 46604 46605
spec 15621 51 15622
spec 46606 1 46607
subst 46597 11616 46591 46603 46608
= 46593 133
refl 46592
law 46611
subst 46610 198 238 44088 46612
subst 46595 11615 46591 46609 46613
subst 46594 46592 46591 46614 46612
+ 10314 5
= 46616 1
+ 10314 1
= 46618 46605
spec 10476 117 10477
spec 46619 1 46620
subst 46617 11616 46591 46603 46621
= 14678 13
refl 255
law 46624
subst 46623 254 10309 31308 46625
subst 46584 11745 46591 46622 46626
subst 46584 46591 46592 46615 46627
subst 46590 198 5 44744 46628
subst 46584 140 17 46589 46629
mp 2847 46583 46630
intro 46631
mp 1999 3301 46632
intro 46633
gen 46634
mp 201 46582 46635
intro 46636
dne 46637
mp 2850 3301 46638
intro 46639
= 117 118
subst 46641 0 1 8088 8096
subst 8076 25 5 3301 46642
mp 37 3301 46643
intro 46644
dne 46645
mp 2850 3301 46646
intro 46647
mp 197 46640 46648
intro 46649
dne 46650
mp 2850 3301 46651
intro 46652
gen 46653
mp 112 3301 46654
intro 46655
dne 46656
intro 46657
intro 46658
gen 46659
gen 46660
mp 216 46581 46661
intro 46662
imp 191 89
= 8 173
imp 46665 89
all 46666
imp 46667 89
imp 46664 46668
all 46669
imp 211 46670
all 46671
imp 102 89
imp 46673 2049
all 46674
ind 211
mp 102 3301 8608
intro 46677
dne 46678
intro 46679
gen 46680
mp 46675 46676 46681
= 25 254
imp 46683 89
all 46684
imp 46685 89
spec 180 1 3301
spec 179 17 46687
imp 45850 515
spec 46689 1 3301
spec 21462 1 21463
mp 126 46691 3301
subst 5738 198 5 44744 46692
mp 2850 3301 46693
intro 46694
mp 425 46690 46695
mp 417 46688 46696
subst 45846 198 5 44744 46697
mp 46686 3301 46698
intro 46699
gen 46700
mp 201 46582 46701
intro 46702
dne 46703
mp 46668 3301 46704
intro 46705
spec 102 6 3301
subst 45780 0 1 8088 46707
mp 46668 3301 46708
intro 46709
mp 197 46706 46710
intro 46711
dne 46712
intro 46713
gen 46714
intro 46715
gen 46716
mp 46672 46682 46717
mp 212 46663 46718
intro 46719
= 198 0
imp 46721 89
= 6 198
imp 46723 89
all 46724
imp 46725 89
imp 46722 46726
imp 203 46727
all 46728
= 0 0
imp 46730 89
= 0 198
imp 46732 89
all 46733
imp 46734 89
imp 46731 46735
ind 203
mp 46730 3301 7246
intro 46738
dne 46739
intro 46740
mp 46736 46737 46741
= 198 198
spec 46724 1 3301
refl 198
law 46745
mp 46743 46744 46746
intro 46747
intro 46748
intro 46749
gen 46750
mp 46729 46742 46751
mp 204 46720 46752
intro 46753
mp 191 46567 3301
spec 114 5 31420
subst 9786 5 1 3301 9788
mp 3264 46756 46757
mp 209 46755 46758
mp 7822 7823 46759
intro 46760
intro 46761
gen 46762
gen 46763
mp 195 46754 46764
intro 46765
nz 1
law 46767
+ 5 198
= 46769 8212
+ 1 6
= 46771 26804
= 6 0
imp 46772 46773
+ 1 173
= 46775 13
= 173 5
imp 46776 46777
all 46778
spec 46 198 3301
spec 46779 0 46780
spec 46774 5 46781
+ 17 6
= 46783 1
subst 44061 5 8212 8218 3301
+ 17 10472
= 46786 1
spec 22824 1 22825
subst 46787 10474 23355 23551 46788
= 46783 25
refl 46769
law 46791
subst 46790 198 238 44088 46792
subst 46784 23389 23355 46789 46793
subst 46784 23355 7 44067 46794
subst 46784 7 8212 46785 46795
mp 46770 46782 46796
mp 46721 46768 46797
mp 89 3301 46798
intro 46799
gen 46800
mp 184 3301 46801
intro 46802
dne 46803
intro 46804
gen 46805
mp 187 46766 46806
intro 46807
spec 21447 1 3301
= 14672 198
subst 9786 5 25 8062 9788
+ 51 42
= 1 2841
= 2841 1
+ 42 51
+ 3027 51
= 46816 1
+ 1 11197
spec 23390 17 23392
+ 1 2336
+ 5 2420
= 46821 8
refl 46820
law 46823
subst 46822 2336 11197 11219 46824
= 7824 14450
spec 22 17 23115
spec 46826 51 46827
subst 46817 46820 46818 46825 46828
subst 46817 46818 46812 46819 46829
s 42
= 1 46816
+ 42 0
s 46833
+ 3027 0
s 46835
= 46836 198
add0 42
law 46838
refl 46834
law 46840
subst 46837 46833 42 46839 46841
addS 42 0
law 46843
subst 46817 46834 46831 46842 46844
refl 46815
law 46846
subst 46832 46815 46831 46845 46847
= 2841 198
refl 14729
law 46850
subst 46849 25 42 7750 46851
subst 46814 46831 46815 46848 46852
subst 46814 46815 46812 46830 46853
subst 46813 14729 46812 46854 46851
+ 10309 5
= 46856 1
+ 51 140
= 46858 238
refl 22823
law 46860
subst 46859 25 42 7750 46861
spec 11746 1 11747
subst 46857 22823 46812 46862 46863
= 14672 13
refl 174
law 46866
subst 46865 173 11197 11234 46867
subst 14734 22841 46812 46864 46868
subst 14734 46812 14729 46855 46869
subst 46810 25 5 46811 46870
mp 175 46809 46871
intro 46872
mp 21449 3301 46873
intro 46874
gen 46875
mp 112 3301 46876
intro 46877
dne 46878
intro 46879
gen 46880
gen 46881
mp 181 46808 46882
intro 46883
spec 135 1 3301
+ 118 5
= 46886 18
= 8418 118
= 7947 117
imp 46888 46889
= 7959 8
= 7958 5
imp 46891 46892
all 46893
spec 40 118 3301
spec 46894 17 46895
spec 46890 5 46896
+ 7947 17
= 46898 1
+ 1 3027
+ 138 5
= 1 46901
= 46901 1
+ 2147 5
= 46904 1
+ 5 7747
spec 32 117 22811
+ 17 7947
= 46908 25
refl 14450
law 46910
subst 46909 118 7747 46600 46911
+ 17 133
= 7833 46913
spec 14478 117 14479
spec 46914 1 46915
subst 46905 14450 46906 46912 46916
subst 46905 46906 46900 46907 46917
= 46901 13
refl 164
law 46920
subst 46919 140 3027 29569 46921
subst 46903 7824 46900 46918 46922
subst 46902 164 46900 46923 46921
+ 7747 5
+ 7705 17
= 46926 1
+ 1 140
+ 5 138
= 46929 8
refl 46928
law 46931
subst 46930 140 3027 29569 46932
+ 7705 1
= 46934 8380
spec 22 117 23115
spec 46935 5 46936
subst 46927 46928 46900 46933 46937
= 46898 42
refl 46886
law 46940
subst 46939 118 7747 46600 46941
subst 46899 46925 46900 46938 46942
subst 46899 46900 164 46924 46943
subst 46899 164 18 3301 46944
mp 46887 46897 46945
mp 119 46885 46946
intro 46947
mp 137 3301 46948
intro 46949
gen 46950
mp 167 3301 46951
intro 46952
dne 46953
intro 46954
gen 46955
gen 46956
gen 46957
mp 172 46884 46958
intro 46959
= 10069 151
imp 46961 89
all 46962
imp 46963 89
= 31227 1422
imp 46965 89
all 46966
imp 46967 89
+ 2342 2250
+ 1422 46969
= 46970 151
spec 46966 46969 3301
+ 2214 64
+ 10103 46973
= 46974 1343
= 1 7971
refl 623
law 46977
subst 46976 623 132 3301 46978
subst 17740 132 623 46979 17742
* 7971 5
+ 2214 46981
+ 10103 46982
* 7971 1
= 46983 46984
= 1 7947
refl 118
law 46987
subst 46986 118 17 3301 46988
subst 16466 17 118 46989 16596
= 46983 1
+ 2342 1174
+ 2873 46992
+ 64 46993
* 623 118
* 7971 7947
= 1 46996
= 46996 1
* 7712 7747
* 3912 7705
= 47000 1
+ 64 2342
+ 2873 1174
+ 47002 47003
+ 12860 2214
+ 1222 3201
+ 47005 47006
= 47007 1
+ 2342 47003
+ 64 47009
+ 2214 47006
+ 12860 47011
= 47012 22796
+ 2214 8375
+ 1222 15556
= 47014 47015
spec 44468 2873 44469
spec 47016 1174 47017
refl 47010
law 47019
subst 47013 47009 46993 47018 47020
+ 47005 1
+ 12860 15556
= 47022 47023
spec 42523 2342 42524
spec 47024 47003 47025
subst 47008 47010 46994 47021 47026
* 5 7747
* 283 7747
+ 47028 47029
* 17 7705
* 260 7705
+ 47031 47032
= 47033 1
+ 47002 47029
+ 47005 47032
= 47036 47022
= 47032 1
+ 1819 1422
+ 2163 10103
= 47040 1
+ 2873 1422
+ 1222 10103
= 47043 8375
refl 47042
law 47045
subst 47044 1422 1174 11411 47046
= 47040 14343
refl 47039
law 47049
subst 47048 1819 2873 8396 47050
subst 47041 47042 47003 47047 47051
spec 12384 117 12390
subst 47038 47039 47003 47052 47053
refl 47035
law 47055
subst 47037 47029 47003 47054 47056
+ 1 47032
= 47033 47058
= 47031 1
+ 59 2342
+ 69 2214
= 47062 26752
refl 47061
law 47064
subst 47063 59 64 12871 47065
spec 12891 1 12892
spec 72 117 47067
subst 47060 47061 47002 47066 47068
refl 47030
law 47070
subst 47059 47028 47002 47069 47071
subst 47034 47035 47004 47057 47072
* 3912 1
+ 70 2165
= 47074 47075
spec 16085 283 16086
spec 47076 7747 47077
subst 47001 47030 47004 47073 47078
subst 47001 47004 46994 47027 47079
* 7712 118
* 3912 7947
= 47082 47074
refl 47081
law 47084
subst 47083 118 7747 46600 47085
* 1 7947
= 46996 47087
spec 12201 5 12202
refl 46995
law 47090
subst 47088 623 7712 47089 47091
subst 46998 47081 46999 47086 47092
subst 46998 46999 46994 47080 47093
subst 46997 46995 46994 47094 47091
+ 2873 2342
+ 64 47096
+ 1174 47097
+ 1222 2214
+ 12860 47099
+ 3201 47100
= 47101 1
+ 1174 47096
+ 64 47103
+ 3201 47099
+ 12860 47105
= 47106 22796
= 47105 1
+ 1174 2342
+ 2873 47109
+ 3201 2214
+ 1222 47111
= 47112 8375
spec 12473 2342 12474
refl 47110
law 47115
subst 47113 47109 46992 47114 47116
+ 3201 8375
+ 1222 12471
= 47118 47119
spec 14467 2873 14468
spec 47120 2342 47121
subst 47108 47110 46993 47117 47122
refl 47104
law 47124
subst 47107 47103 46993 47123 47125
+ 3201 22796
+ 12860 12471
= 47127 47128
spec 14467 64 14468
spec 47129 47096 47130
subst 47102 47104 46994 47126 47131
* 623 1
+ 2342 47133
+ 1174 47134
+ 3201 46982
= 47136 12471
= 46982 1
+ 64 2873
+ 2342 47139
+ 12860 1222
+ 2214 47141
= 47142 1
+ 2342 2873
+ 64 47144
+ 2214 1222
+ 12860 47146
= 47147 22796
spec 26753 2873 26754
refl 47145
law 47150
subst 47148 47144 47096 47149 47151
+ 2214 22796
= 47153 47023
spec 44468 64 44469
spec 47154 2873 47155
subst 47143 47145 47097 47152 47156
= 46982 15556
= 46981 1
* 7712 1
* 3912 5
= 47161 1
+ 59 1819
+ 69 2163
= 47164 1
+ 64 1819
+ 12860 2163
= 47167 22796
refl 47166
law 47169
subst 47168 1819 2873 8396 47170
= 47164 28210
refl 47163
law 47173
subst 47172 59 64 12871 47174
subst 47165 47166 47139 47171 47175
spec 47076 1 47077
subst 47162 47163 47139 47176 47177
= 46981 64
refl 47133
law 47180
subst 47179 623 7712 47089 47181
subst 47159 47160 47139 47178 47182
refl 47134
law 47184
subst 47158 47133 47139 47183 47185
subst 47138 47140 47097 47157 47186
refl 47135
law 47188
subst 47137 47134 47097 47187 47189
+ 1 46982
= 46983 47191
+ 1422 47134
refl 47193
law 47194
subst 47192 1422 1174 11411 47195
subst 46991 47135 47098 47190 47196
subst 46991 47098 46994 47132 47197
subst 46991 46994 46995 47095 47198
subst 46985 118 17 46990 47199
subst 46975 623 132 46980 47200
mp 46971 46972 47201
intro 47202
mp 46968 3301 47203
intro 47204
gen 47205
mp 121 3301 47206
intro 47207
dne 47208
mp 46964 3301 47209
intro 47210
gen 47211
mp 136 3301 47212
intro 47213
dne 47214
intro 47215
intro 47216
gen 47217
gen 47218
gen 47219
gen 47220
mp 163 46960 47221
intro 47222
+ 2183 1
= 47224 138
imp 47225 89
all 47226
imp 47227 89
+ 1425 1
= 47229 2183
imp 47230 89
all 47231
imp 47232 89
+ 2183 8
= 47234 138
spec 47231 8 3301
+ 1425 18
= 47237 7747
= 47237 7972
= 47237 1
+ 5 8364
+ 1 47241
+ 623 118
+ 7971 7947
= 1 47244
= 47244 1
+ 7712 7747
+ 3912 7705
= 47248 1
+ 1 8364
+ 5 47250
spec 32 8364 22811
+ 283 7747
+ 5 47253
+ 260 7705
+ 17 47255
= 47256 25
= 47255 1
+ 1 2183
+ 5 1425
= 47260 8
spec 12201 117 12202
refl 47259
law 47263
subst 47261 2183 8364 47262 47264
spec 12068 117 16180
subst 47258 47259 47250 47265 47266
refl 47254
law 47268
subst 47257 47253 47250 47267 47269
+ 3912 1
+ 17 2414
= 47271 47272
spec 14478 283 14479
spec 47273 7747 47274
subst 47249 47254 47251 47270 47275
subst 47249 47251 47242 47252 47276
+ 7712 118
+ 3912 7947
= 47279 47271
refl 47278
law 47281
subst 47280 118 7747 46600 47282
+ 1 7947
= 47244 47284
refl 47243
law 47286
subst 47285 623 7712 47089 47287
subst 47246 47278 47247 47283 47288
subst 47246 47247 47242 47277 47289
subst 47245 47243 47242 47290 47287
+ 8364 13
+ 29019 7795
= 47293 1
+ 1 7712
+ 117 47295
+ 5 3912
+ 132 47297
= 47298 1
+ 117 7712
+ 1 47300
+ 132 3912
+ 5 47302
= 47303 8
+ 132 25
= 47305 46913
spec 15621 5 15622
spec 47306 283 47307
refl 47301
law 47309
subst 47304 47300 47241 47308 47310
spec 8381 7712 15628
subst 47299 47301 47242 47311 47312
+ 283 13
+ 117 47314
+ 260 7795
+ 132 47316
= 47317 133
= 47316 1
+ 1 623
+ 5 7971
= 47321 8
refl 47320
law 47323
subst 47322 623 7712 47089 47324
spec 12068 5 16180
subst 47319 47320 47295 47325 47326
refl 47315
law 47328
subst 47318 47314 47295 47327 47329
+ 29019 1
+ 132 2414
= 47331 47332
spec 15951 283 15952
spec 47333 13 47334
subst 47294 47315 47296 47330 47335
subst 47294 47296 47242 47313 47336
+ 8364 8
+ 29019 18
= 47339 47331
refl 47338
law 47341
subst 47340 8 13 23548 47342
+ 1 18
= 47237 47344
refl 47234
law 47346
subst 47345 2183 8364 47262 47347
subst 47240 47338 47292 47343 47348
subst 47240 47292 47242 47337 47349
subst 47240 47242 47243 47291 47350
subst 47239 118 17 46990 47351
subst 47238 623 132 46980 47352
mp 47235 47236 47353
intro 47354
mp 47233 3301 47355
intro 47356
gen 47357
mp 121 3301 47358
intro 47359
dne 47360
mp 47228 3301 47361
intro 47362
gen 47363
mp 136 3301 47364
intro 47365
dne 47366
intro 47367
intro 47368
gen 47369
gen 47370
gen 47371
gen 47372
mp 150 47223 47373
intro 47374
= 8379 17
spec 30947 8 3301
+ 283 18
= 47378 1
= 47378 13
= 1 7958
subst 47381 7947 117 3301 39638
subst 24919 117 7947 47382 24921
+ 1 7705
+ 7958 5
= 1 47385
= 47385 1
+ 7845 5
= 47388 1
+ 5 8389
spec 32 132 22811
+ 17 623
= 47392 25
refl 8380
law 47394
subst 47393 133 8389 11180 47395
+ 17 5428
= 7846 47397
spec 14478 132 14479
spec 47398 1 47399
subst 47389 8380 47390 47396 47400
subst 47389 47390 47384 47391 47401
= 47385 13
spec 8453 5 8454
refl 8418
law 47405
subst 47403 7947 7705 47404 47406
subst 47387 46934 47384 47402 47407
subst 47386 8418 47384 47408 47406
+ 132 13
+ 283 7795
= 47411 1
+ 5 7958
= 47413 8
refl 47284
law 47415
subst 47414 7947 7705 47404 47416
spec 12069 1 12070
spec 15620 5 47418
subst 47412 47284 47384 47417 47419
= 47378 5428
refl 8379
law 47422
subst 47421 8 13 23548 47423
subst 47379 47410 47384 47420 47424
subst 47379 47384 8418 47409 47425
subst 47380 7947 117 47383 47426
subst 47379 118 17 46990 47427
mp 47376 47377 47428
intro 47429
mp 30949 3301 47430
intro 47431
gen 47432
mp 121 3301 47433
intro 47434
dne 47435
mp 5778 3301 47436
intro 47437
gen 47438
mp 121 3301 47439
intro 47440
dne 47441
intro 47442
intro 47443
gen 47444
gen 47445
gen 47446
mp 131 47375 47447
intro 47448
= 8212 1
spec 111 0 3301
= 8082 1
subst 47452 5 1 3301 8215
mp 47450 47451 47453
intro 47454
intro 47455
gen 47456
gen 47457
mp 116 47449 47458
intro 47459
= 2267 198
spec 105 51 3301
= 1 6
subst 47463 198 238 44088 46746
subst 44076 238 198 47464 44074
mp 47461 47462 47465
intro 47466
gen 47467
mp 108 47460 47468
intro 47469
spec 100 1 3301
mp 3 47471 26797
intro 47472
gen 47473
mp 103 47470 47474
intro 47475
= 26804 1
spec 95 0 3301
mp 47477 47478 26806
intro 47479
gen 47480
mp 98 47476 47481
intro 47482
= 16674 0
spec 90 0 3301
mp 47484 47485 26809
intro 47486
gen 47487
mp 93 47483 47488
intro 47489
* 69 198
* 5 198
* 17 47492
= 47491 47493
imp 84 47494
all 47495
* 59 0
* 5 16674
= 47497 47498
ind 84
* 69 0
= 47501 1
= 15484 70
= 1 26781
refl 16674
law 47505
subst 47504 16674 0 26809 47506
refl 26781
law 47508
subst 47503 0 16674 47507 47509
= 1 15484
mul0 5
law 47512
subst 47511 26781 0 47513 47509
subst 7237 26781 47498 47510 47514
mul0 59
law 47516
subst 47502 0 47498 47515 47517
mp 47499 47500 47518
* 500 6
= 47520 1
+ 82 69
+ 25048 500
= 47523 1
+ 83 69
+ 44669 500
= 47526 1
+ 59 5
* 17 47528
+ 69 17
* 117 47530
= 47531 391
* 17 6
= 1 47533
mulS 5 1
law 47535
refl 47492
law 47537
subst 47534 47492 47528 47536 47538
refl 47529
law 47540
subst 47532 47528 47492 47539 47541
= 1 47531
* 117 28263
+ 44669 391
= 47544 47545
spec 11774 59 11775
spec 47546 5 47547
subst 47543 47529 47525 47548 47541
subst 47527 47529 47493 47542 47549
= 47523 43879
refl 47522
law 47552
subst 47551 82 83 3301 47553
subst 47524 47525 47493 47550 47554
mulS 69 1
law 47556
subst 47521 47522 47493 47555 47557
intro 47558
gen 47559
mp 47496 47519 47560
gen 47561
gen 47562
mp 87 47490 47563
intro 47564
* 2133 5
= 47566 1
* 1 18
* 5 2133
= 47569 1
+ 10210 64
+ 2342 12860
= 47572 1
+ 70 64
+ 153 12860
= 47575 35522
spec 66 1 3301
spec 65 5 47577
refl 47574
law 47579
subst 47576 64 59 47578 47580
= 47572 23208
spec 65 17 47577
refl 47571
law 47584
subst 47582 10210 70 47583 47585
subst 47573 47574 77 47581 47586
* 5 118
+ 2342 59
= 47588 47589
spec 73 17 23217
spec 47590 5 47591
subst 47570 47571 77 47587 47592
* 2133 1
* 1 2133
= 47594 47595
spec 66 18 3301
spec 47596 1 47597
subst 47567 47568 77 47593 47598
gen 47599
gen 47600
gen 47601
mp 81 47565 47602
intro 47603
* 17 46769
* 17 198
+ 69 47606
= 47605 47607
imp 72 47608
all 47609
* 5 26804
+ 59 26781
= 47611 47612
ind 72
* 17 8212
= 47615 1
= 69 1
+ 59 0
+ 69 0
= 47619 28263
refl 47618
law 47621
subst 47620 0 26781 47514 47622
= 1 47619
add0 59
law 47625
subst 47624 47618 59 47626 47622
subst 47617 47618 47612 47623 47627
= 47615 70
refl 47611
law 47630
subst 47629 26804 1 26806 47631
subst 47616 59 47612 47628 47632
mp 47613 47614 47633
* 117 46783
= 47635 1
* 17 9
* 117 11159
= 47638 1
+ 68 17
* 117 18
+ 47641 117
= 47642 1
+ 71 17
+ 500 153
+ 47645 117
= 47646 1
+ 70 17
+ 69 47648
+ 153 117
+ 500 47650
= 47651 14649
* 117 6
= 1 47653
mulS 17 1
law 47655
refl 47606
law 47657
subst 47654 47606 47648 47656 47658
refl 47649
law 47660
subst 47652 47648 47606 47659 47661
+ 47645 1
+ 500 35522
= 47663 47664
+ 2246 5
+ 47666 1
+ 2246 8
= 47667 47668
all 47669
spec 23 69 3301
spec 47670 70 47671
spec 47665 17 47672
subst 47647 47649 47607 47662 47673
= 47642 7747
refl 47640
law 47676
subst 47675 68 71 3301 47677
subst 47643 47644 47607 47674 47678
mulS 17 8
law 47680
subst 47639 47640 47607 47679 47681
= 47635 391
addS 5 1
law 47684
refl 47605
law 47686
subst 47683 46769 9 47685 47687
subst 47636 47637 47607 47682 47688
intro 47689
gen 47690
mp 47610 47634 47691
gen 47692
gen 47693
mp 75 47604 47694
intro 47695
= 47492 45494
imp 65 47697
all 47698
= 16674 48
ind 65
= 26781 1
= 1 27328
refl 48
law 47704
subst 47703 48 0 27334 47705
subst 47702 0 48 47706 26809
mp 47700 47701 47707
= 47533 1
= 47530 1
+ 64 5
* 6 17
= 1 47712
spec 62 1 3301
spec 61 5 47714
refl 45494
law 47716
subst 47713 45494 47711 47715 47717
= 47530 42
refl 47528
law 47720
subst 47719 59 64 3301 47721
subst 47710 47711 45494 47718 47722
subst 47709 47528 45494 47723 47536
intro 47724
gen 47725
mp 47699 47708 47726
gen 47727
mp 67 47696 47728
intro 47729
* 6 198
+ 47492 198
= 47731 47732
imp 61 47733
all 47734
+ 16674 0
= 45606 47736
ind 61
= 45610 1
+ 26781 0
= 1 47740
add0 16674
law 47742
refl 47736
law 47744
subst 47741 47736 16674 47743 47745
subst 7237 16674 47736 47746 47507
subst 47739 0 47736 47747 45614
mp 47737 47738 47748
* 173 6
= 47750 1
+ 44291 173
= 47752 1
+ 60 6
+ 69 5
+ 47755 173
= 47756 1
+ 60 5
s 47758
+ 47755 17
s 47760
= 47761 1
+ 47528 1
s 47763
+ 47530 5
s 47765
= 47766 1
+ 47528 198
+ 47530 6
= 47769 46771
refl 47768
law 47771
subst 47770 47528 47492 47539 47772
= 1 47769
addS 47528 1
law 47775
subst 47774 47768 47764 47776 47772
subst 47767 47768 47732 47773 47777
= 47761 198
+ 47755 1
+ 28263 5
= 47780 47781
+ 594 1
+ 14649 5
= 47783 47784
all 47785
spec 29 59 3301
spec 47786 1 47787
spec 47782 5 47788
refl 47759
law 47790
subst 47779 47758 47763 47789 47791
subst 47762 47764 47732 47778 47792
addS 60 5
law 47794
subst 47757 47759 47732 47793 47795
= 47752 46775
subst 47797 58 60 3301 45734
subst 47753 47754 47732 47796 47798
mulS 6 1
law 47800
subst 47751 45732 47732 47799 47801
intro 47802
gen 47803
mp 47735 47749 47804
gen 47805
mp 63 47730 47806
intro 47807
* 51 198
= 47809 198
imp 56 47810
all 47811
* 51 0
= 47813 0
ind 56
mul0 51
law 47816
mp 47814 47815 47817
* 51 6
= 47819 1
+ 55 51
+ 239 51
= 47822 1
+ 55 0
s 47824
+ 239 0
s 47826
= 47827 1
s 55
= 240 198
refl 47829
law 47831
subst 47830 55 1 3301 47832
= 47827 198
add0 55
law 47835
refl 47825
law 47837
subst 47834 47824 55 47836 47838
subst 47828 47829 198 47833 47839
addS 55 0
law 47841
subst 47823 47825 198 47840 47842
mulS 51 1
law 47844
subst 47820 47821 198 47843 47845
intro 47846
gen 47847
mp 47812 47818 47848
mp 57 47808 47849
intro 47850
= 23171 1
+ 16674 1
+ 26781 5
= 47854 1
= 47854 13
refl 47853
law 47857
subst 47856 16674 0 26809 47858
subst 47855 2 1 26797 47859
mulS 1 0
law 47861
subst 47852 47853 1 47860 47862
gen 47863
mp 54 47851 47864
intro 47865
* 0 198
= 47867 0
imp 49 47868
all 47869
= 9842 0
ind 49
mp 47871 47872 9856
* 0 6
= 47874 1
+ 48 0
+ 27328 0
= 47877 1
add0 48
law 47879
subst 47878 48 0 3301 47880
mulS 0 1
law 47882
subst 47875 47876 0 47881 47883
intro 47884
gen 47885
mp 47870 47873 47886
mp 50 47866 47887
intro 47888
= 118 25
imp 47890 34972
= 133 8
= 132 5
imp 47892 47893
all 47894
spec 40 17 3301
spec 47895 5 47896
spec 47891 1 47897
= 3027 1
spec 14 5 44073
subst 47899 13 8 47900 3301
subst 8069 42 8 47901 7750
mp 36 47898 47902
intro 47903
gen 47904
gen 47905
gen 47906
mp 47 47889 47907
intro 47908
+ 17 198
= 47910 46769
imp 47911 37
imp 38 47912
all 47913
= 8212 26804
imp 47915 109
ind 38
subst 47452 26804 1 26806 3301
subst 7700 8212 1 47918 8218
intro 47919
mp 47916 47917 47920
= 14729 9
inj 25 8
law 47923
+ 117 6
= 47925 1
subst 47926 46769 9 47685 3301
= 1 47925
addS 17 1
law 47929
refl 47910
law 47931
subst 47928 47910 14729 47930 47932
subst 46814 47910 9 47927 47933
mp 47922 47924 47934
mp 36 3301 47935
intro 47936
intro 47937
gen 47938
mp 47914 47921 47939
gen 47940
gen 47941
mp 41 47909 47942
intro 47943
+ 117 18
= 47945 1
+ 2133 5
= 47947 1
= 3017 42448
spec 14478 17 14479
spec 47949 1 47950
= 47947 13
refl 19
law 47953
subst 47952 18 7795 7805 47954
subst 47948 23430 31 47951 47955
= 1 47947
+ 2133 1
= 47958 42447
spec 8420 5 8421
spec 47959 1 47960
subst 47957 19 20 47961 47954
subst 47946 19 31 47956 47962
gen 47963
gen 47964
gen 47965
mp 35 47944 47966
intro 47967
+ 17 13
+ 140 17
= 1 47970
spec 8420 1 8421
spec 14477 5 47972
refl 26
law 47974
subst 47971 26 47969 47973 47975
= 47945 118
refl 20
law 47978
subst 47977 8 13 23548 47979
subst 47946 47969 26 47976 47980
subst 47948 20 26 47981 47961
gen 47982
gen 47983
gen 47984
mp 30 47968 47985
intro 47986
+ 18 198
+ 17 46769
= 47988 47989
imp 21 47990
all 47991
+ 8 0
+ 5 26804
= 47993 47994
ind 21
+ 18 0
= 47997 1
= 18 25
= 1 8212
refl 26804
law 48001
subst 48000 26804 1 26806 48002
subst 47999 1 26804 48003 8220
add0 8
law 48005
subst 47998 8 47994 48004 48006
mp 47995 47996 48007
+ 2133 6
= 48009 1
s 19
s 47947
= 48012 1
s 20
s 47945
= 48015 1
+ 17 9
+ 117 11159
= 48018 118
= 1 46783
subst 48020 46769 9 47685 46792
refl 48017
law 48022
subst 48019 9 46769 48021 48023
= 1 48018
addS 17 8
law 48026
subst 48025 48017 48014 48027 48023
subst 48016 48017 47989 48024 48028
= 48012 198
refl 48011
law 48031
subst 48030 19 20 3301 48032
subst 48013 48014 47989 48029 48033
addS 18 1
law 48035
subst 48010 48011 47989 48034 48036
intro 48037
gen 48038
mp 47992 48008 48039
gen 48040
gen 48041
mp 24 47987 48042
intro 48043
= 46769 22681
imp 14 48045
all 48046
= 26804 2
ind 14
= 1 29828
refl 2
law 48051
subst 48050 2 1 26797 48052
subst 47450 1 2 48053 26806
mp 48048 48049 48054
= 11159 1
s 13
= 1 44057
spec 11 1 3301
spec 10 5 48059
subst 48058 22681 48057 48060 44090
= 11159 198
refl 9
law 48063
subst 48062 8 13 3301 48064
subst 48056 48057 22681 48061 48065
subst 46784 9 22681 48066 47685
intro 48067
gen 48068
mp 48047 48055 48069
gen 48070
mp 16 48044 48071
intro 48072
+ 6 198
s 46769
= 48074 48075
imp 10 48076
all 48077
+ 198 0
= 48079 44077
ind 10
+ 6 0
= 48082 1
subst 46723 1 26804 48003 46746
add0 198
law 48085
subst 48083 198 44077 48084 48086
mp 48080 48081 48087
+ 173 6
= 48089 1
s 7
s 44059
= 48092 1
s 9
s 11159
= 48095 198
refl 48094
law 48097
subst 48096 9 46769 48021 48098
= 48092 198
refl 48091
law 48101
subst 48100 7 9 3301 48102
subst 48093 48094 48075 48099 48103
addS 6 1
law 48105
subst 48090 48091 48075 48104 48106
intro 48107
gen 48108
mp 48078 48088 48109
gen 48110
mp 12 48073 48111
intro 48112
+ 0 198
= 48114 198
imp 3 48115
all 48116
= 46507 0
ind 3
mp 48118 48119 46509
+ 0 6
= 48121 1
s 2
s 29828
= 48124 198
refl 48123
law 48126
subst 48125 2 1 3301 48127
addS 0 1
law 48129
subst 48122 48123 198 48128 48130
intro 48131
gen 48132
mp 48117 48120 48133
mp 4 48113 48134"
open PellPowKernel.ReplayBlock
theorem goalOk : allowed PellPowKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take PellPowKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take PellPowKernel.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take PellPowKernel.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take PellPowKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take PellPowKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take PellPowKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take PellPowKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take PellPowKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take PellPowKernel.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take PellPowKernel.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take PellPowKernel.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take PellPowKernel.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take PellPowKernel.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take PellPowKernel.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take PellPowKernel.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take PellPowKernel.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take PellPowKernel.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take PellPowKernel.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take PellPowKernel.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take PellPowKernel.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take PellPowKernel.Theory.pa part19.rest 4
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take PellPowKernel.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take PellPowKernel.Theory.pa part21.rest 7
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take PellPowKernel.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
theorem bodyOk : done PellPowKernel.Theory.pa target part23.rest := by decide +kernel
theorem verified : PellPowKernel.accept PellPowKernel.Theory.pa target certificate := 
  finish PellPowKernel.Theory.pa target certificate goalOk
    (link PellPowKernel.Theory.pa target (start certificate) 24 result0
    (link PellPowKernel.Theory.pa target part0.rest 12 result1
    (link PellPowKernel.Theory.pa target part1.rest 7 result2
    (link PellPowKernel.Theory.pa target part2.rest 2 result3
    (link PellPowKernel.Theory.pa target part3.rest 2 result4
    (link PellPowKernel.Theory.pa target part4.rest 2 result5
    (link PellPowKernel.Theory.pa target part5.rest 5 result6
    (link PellPowKernel.Theory.pa target part6.rest 6 result7
    (link PellPowKernel.Theory.pa target part7.rest 3 result8
    (link PellPowKernel.Theory.pa target part8.rest 7 result9
    (link PellPowKernel.Theory.pa target part9.rest 6 result10
    (link PellPowKernel.Theory.pa target part10.rest 6 result11
    (link PellPowKernel.Theory.pa target part11.rest 9 result12
    (link PellPowKernel.Theory.pa target part12.rest 5 result13
    (link PellPowKernel.Theory.pa target part13.rest 2 result14
    (link PellPowKernel.Theory.pa target part14.rest 1 result15
    (link PellPowKernel.Theory.pa target part15.rest 2 result16
    (link PellPowKernel.Theory.pa target part16.rest 1 result17
    (link PellPowKernel.Theory.pa target part17.rest 1 result18
    (link PellPowKernel.Theory.pa target part18.rest 1 result19
    (link PellPowKernel.Theory.pa target part19.rest 4 result20
    (link PellPowKernel.Theory.pa target part20.rest 1 result21
    (link PellPowKernel.Theory.pa target part21.rest 7 result22
    (link PellPowKernel.Theory.pa target part22.rest 1 result23 bodyOk))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n0 + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((((Nat.succ n2) * (Nat.succ n2)) = (n3 + (Nat.succ 0))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * (Nat.succ n2)) + (n3 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * (Nat.succ n2)) + (n3 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * (Nat.succ n2)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * (Nat.succ n2))))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n0 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n5) → False)) → False) → (((((n4 * n4) = ((n3 * (n5 * n5)) + (Nat.succ 0))) → (((∀ n7 : Nat, ((((Nat.succ (n6 + ((n0 * n0) + (Nat.succ 0)))) + n7) = (((Nat.succ (Nat.succ 0)) * n4) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n3) * n10))) + n4)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (n2 + n8)) → (((((Nat.succ (Nat.succ 0)) * n0) * n2) = (n7 + ((n2 * n2) + (Nat.succ 0)))) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n4 + (n7 * n9)) = (((n5 * n8) + n6) + (n7 * n10))) → False)) → False) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n1) → False)) → False) → (((∀ n13 : Nat, (((n0 + n13) = n2) → False)) → False) → (((∀ n13 : Nat, (((n1 + n13) = n2) → False)) → False) → ((((Nat.succ n2) * (Nat.succ n2)) = (n3 + (Nat.succ 0))) → (((n5 * n5) = ((n3 * ((n2 * n4) * (n2 * n4))) + (Nat.succ 0))) → (((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n5) → False)) → False) → (((n5 * n5) = (n6 + (Nat.succ 0))) → ((((((∀ n13 : Nat, (((n0 + n13) = n5) → False)) → False) → ((n0 + n8) = n5)) → ((((∀ n13 : Nat, (((n5 + n13) = n0) → False)) → False) → (n8 = 0)) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n5) * n0) = (n7 + ((n0 * n0) + (Nat.succ 0)))) → (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n1) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n5) + (n6 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n5) + (n6 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n5))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n5)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n1) * n14))) + n9)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((n9 + (n7 * n13)) = (((n10 * n8) + n11) + (n7 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n0)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = n11)))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  PellPowKernel.export_negative verified PellPowKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → ((∃ n7 : Nat, ((n0 + n7) = n2)) → ((∃ n7 : Nat, ((n1 + n7) = n2)) → ((((Nat.succ n2) * (Nat.succ n2)) = (n3 + (Nat.succ 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * (Nat.succ n2)) + (n3 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * (Nat.succ n2)) + (n3 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * (Nat.succ n2)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * (Nat.succ n2)))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n5)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)))))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n4)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n4)) ∧ ((∃ n7 : Nat, ((n2 * n7) = n5)) ∧ (((n4 * n4) = ((n3 * (n5 * n5)) + (Nat.succ 0))) ∧ (∃ n7 : Nat, (((Nat.succ (n6 + ((n0 * n0) + (Nat.succ 0)))) + n7) = (((Nat.succ (Nat.succ 0)) * n4) * n0))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n3) * n10))) + n4)))) ∧ ((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n5)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)))))))) → ((n0 = (n2 + n8)) → (((((Nat.succ (Nat.succ 0)) * n0) * n2) = (n7 + ((n2 * n2) + (Nat.succ 0)))) → (∃ n9 : Nat, (∃ n10 : Nat, ((n4 + (n7 * n9)) = (((n5 * n8) + n6) + (n7 * n10))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n1)) → ((∃ n13 : Nat, ((n0 + n13) = n2)) → ((∃ n13 : Nat, ((n1 + n13) = n2)) → ((((Nat.succ n2) * (Nat.succ n2)) = (n3 + (Nat.succ 0))) → (((n5 * n5) = ((n3 * ((n2 * n4) * (n2 * n4))) + (Nat.succ 0))) → ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n5)) → (((n5 * n5) = (n6 + (Nat.succ 0))) → ((((∃ n13 : Nat, ((n0 + n13) = n5)) → ((n0 + n8) = n5)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n0)) → (n8 = 0))) → (((((Nat.succ (Nat.succ 0)) * n5) * n0) = (n7 + ((n0 * n0) + (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n1)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n5) + (n6 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n5) + (n6 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n5))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n5))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n1) * n14))) + n9)))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n10)))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, ((n9 + (n7 * n13)) = (((n10 * n8) + n11) + (n7 * n14))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n0)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n0))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n12)))))))) → (n12 = n11)))))))))))))))))))))))))))))))) :=
  PellPowKernel.export_correct verified PellPowKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PellPowReplay

-- PellMatHost's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace PellPowReplay
open PellPowKernel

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

end PellPowReplay
