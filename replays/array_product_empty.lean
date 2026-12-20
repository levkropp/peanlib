-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

end Peanis.Export


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 5
+ 23 3
= 24 0
imp 25 9
all 26
imp 27 9
s 13
+ 29 3
v n3
s 31
v n4
* 32 33
s 34
= 30 35
imp 36 9
all 37
imp 38 9
v n5
* 3 35
+ 41 13
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
v n6
* 32 50
s 51
= 24 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 5
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
* 13 5
s 67
+ 68 3
s 32
* 70 33
s 71
= 69 72
imp 73 9
all 74
imp 75 9
* 3 72
+ 77 67
= 40 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 76 83
imp 84 9
imp 85 9
imp 66 86
imp 87 9
imp 88 9
imp 49 89
imp 90 9
imp 91 9
all 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 28 97
all 98
imp 99 9
imp 22 100
imp 101 9
imp 102 9
imp 22 103
imp 104 9
imp 105 9
all 106
imp 107 9
imp 108 9
all 109
imp 110 9
all 111
all 112"
noncomputable def certificate : Peanis.Proof :=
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
s 0
* 46 1
= 47 1
all 48
= 2 5
bot
imp 50 51
all 52
imp 53 51
all 54
= 5 1
= 25 5
imp 57 51
all 58
imp 59 51
imp 56 60
all 61
all 62
v n3
+ 64 1
= 65 17
imp 66 51
all 67
imp 68 51
= 65 5
imp 70 51
all 71
imp 72 51
imp 60 73
imp 69 74
all 75
all 76
all 77
= 7 5
imp 79 51
all 80
imp 81 51
imp 82 51
all 83
s 46
+ 85 1
* 46 5
s 87
= 86 88
imp 89 51
all 90
imp 91 51
* 1 88
+ 93 46
= 46 94
imp 95 51
all 96
imp 97 51
imp 98 51
imp 92 99
imp 100 51
= 7 0
imp 102 51
all 103
imp 104 51
s 17
+ 106 1
s 64
v n4
* 108 109
s 110
= 107 111
imp 112 51
all 113
imp 114 51
* 1 111
+ 116 17
= 46 117
imp 118 51
all 119
imp 120 51
imp 121 51
imp 115 122
imp 123 51
v n5
* 108 125
s 126
= 7 127
imp 128 51
all 129
imp 130 51
v n6
* 1 127
+ 133 5
= 132 134
imp 135 51
all 136
imp 137 51
imp 138 51
imp 131 139
imp 140 51
* 17 5
s 142
+ 143 1
s 108
* 145 109
s 146
= 144 147
imp 148 51
all 149
imp 150 51
* 1 147
+ 152 142
= 46 153
imp 154 51
all 155
imp 156 51
imp 157 51
imp 151 158
imp 159 51
imp 160 51
imp 141 161
imp 162 51
imp 163 51
imp 124 164
imp 165 51
imp 166 51
all 167
imp 168 51
imp 169 51
all 170
imp 171 51
imp 105 172
all 173
imp 174 51
imp 101 175
imp 176 51
imp 177 51
imp 101 178
imp 179 51
imp 180 51
all 181
imp 182 51
= 17 94
imp 184 51
all 185
imp 186 51
imp 187 51
imp 92 188
imp 189 51
= 125 117
imp 191 51
all 192
imp 193 51
imp 194 51
imp 115 195
imp 196 51
* 108 132
s 198
= 7 199
imp 200 51
all 201
imp 202 51
v n7
* 1 199
+ 205 5
= 204 206
imp 207 51
all 208
imp 209 51
imp 210 51
imp 203 211
imp 212 51
= 125 153
imp 214 51
all 215
imp 216 51
imp 217 51
imp 151 218
imp 219 51
imp 220 51
imp 213 221
imp 222 51
imp 223 51
imp 197 224
imp 225 51
imp 226 51
all 227
imp 228 51
imp 229 51
all 230
imp 231 51
imp 105 232
all 233
imp 234 51
imp 190 235
imp 236 51
imp 237 51
imp 190 238
imp 239 51
imp 240 51
all 241
imp 242 51
imp 243 51
hyp
spec 244 46 245
* 46 46
s 247
= 86 248
imp 249 51
all 250
imp 251 51
* 1 248
+ 253 46
= 46 254
imp 255 51
all 256
imp 257 51
imp 258 51
imp 252 259
imp 260 51
* 108 46
s 262
= 107 263
imp 264 51
all 265
imp 266 51
* 1 263
+ 268 17
= 46 269
imp 270 51
all 271
imp 272 51
imp 273 51
imp 267 274
imp 275 51
= 7 111
imp 277 51
all 278
imp 279 51
+ 116 5
= 125 281
imp 282 51
all 283
imp 284 51
imp 285 51
imp 280 286
imp 287 51
* 145 46
s 289
= 144 290
imp 291 51
all 292
imp 293 51
* 1 290
+ 295 142
= 46 296
imp 297 51
all 298
imp 299 51
imp 300 51
imp 294 301
imp 302 51
imp 303 51
imp 288 304
imp 305 51
imp 306 51
imp 276 307
imp 308 51
imp 309 51
all 310
imp 311 51
imp 312 51
all 313
imp 314 51
imp 105 315
all 316
imp 317 51
imp 261 318
imp 319 51
imp 320 51
imp 261 321
imp 322 51
spec 181 46 245
= 85 248
= 85 1
= 86 5
imp 327 51
all 328
imp 329 51
imp 326 330
spec 62 85 245
spec 331 248 332
+ 46 46
= 1 248
= 248 1
= 1 334
= 334 1
+ 46 0
s 339
s 1
= 340 341
add0 46
law 343
refl 340
law 345
subst 342 339 46 344 346
addS 46 0
law 348
subst 338 340 85 347 349
refl 334
law 351
subst 337 334 85 350 352
= 248 341
spec 48 46 245
refl 248
law 356
subst 354 247 46 355 357
subst 336 85 334 353 358
subst 335 248 334 359 357
subst 326 334 248 360 353
mp 325 333 361
mp 252 245 362
* 0 248
+ 364 46
= 46 365
spec 256 0 245
= 1 365
= 365 1
+ 0 46
spec 3 46 245
+ 1 46
= 365 372
= 364 1
* 0 334
spec 44 334 245
= 364 43
refl 364
law 378
subst 377 248 334 359 379
subst 374 375 0 376 380
refl 365
law 382
subst 373 364 0 381 383
subst 369 370 46 371 384
subst 368 365 46 385 383
mp 366 367 386
intro 387
mp 258 363 388
intro 389
mp 261 245 390
spec 83 1 245
= 107 0
imp 393 51
all 394
imp 395 51
= 107 5
imp 397 51
all 398
imp 399 51
imp 54 400
imp 396 401
+ 108 1
= 403 17
imp 404 51
all 405
imp 406 51
= 403 5
imp 408 51
all 409
imp 410 51
imp 60 411
imp 407 412
all 413
spec 77 341 245
spec 414 0 415
spec 402 1 416
mp 105 417 245
spec 54 1 245
mp 54 418 419
mp 82 392 420
intro 421
dne 422
intro 423
gen 424
mp 317 391 425
intro 426
mp 320 391 427
intro 428
mp 323 324 429
intro 430
mp 183 246 431
intro 432
gen 433
gen 434
intro 435
= 341 0
nz 1
law 438
+ 5 341
+ 5 0
= 440 441
+ 1 6
+ 1 0
= 443 444
= 6 0
imp 445 446
+ 1 106
= 448 13
= 106 5
imp 449 450
all 451
spec 41 341 245
spec 452 0 453
spec 447 5 454
+ 17 6
= 456 1
+ 106 5
= 458 1
+ 17 0
= 1 460
add0 5
law 462
refl 441
law 464
subst 461 441 5 463 465
subst 459 5 441 466 245
+ 46 13
= 1 458
+ 46 5
+ 470 1
+ 46 17
+ 472 5
= 473 1
+ 46 8
+ 46 18
+ 46 1
= 476 477
= 25 37
spec 15 5 245
spec 479 1 480
refl 475
law 482
subst 478 8 13 481 483
+ 472 1
+ 46 25
= 485 486
= 471 475
all 488
spec 23 46 245
spec 489 5 490
spec 487 1 491
subst 474 475 468 484 492
= 458 13
= 106 1
+ 5 46
spec 479 46 480
+ 17 46
= 1 498
= 498 1
s 441
s 460
= 502 341
refl 501
law 504
subst 503 441 5 463 505
addS 5 0
law 507
subst 500 501 6 506 508
refl 496
law 510
subst 499 496 6 509 511
subst 495 496 470 497 512
refl 7
law 514
subst 494 6 470 513 515
subst 459 471 468 493 516
subst 469 7 468 517 515
+ 5 477
+ 17 470
= 520 1
+ 17 477
= 522 486
+ 64 8
+ 5 65
= 524 525
all 526
spec 29 5 245
spec 527 46 528
spec 523 1 529
subst 521 475 468 484 530
= 456 25
= 6 1
spec 15 1 245
spec 14 46 534
= 1 496
= 496 1
s 444
= 501 341
add0 1
law 540
refl 538
law 542
subst 539 444 1 541 543
addS 1 0
law 545
subst 537 538 341 544 546
refl 372
law 548
subst 536 372 341 547 549
subst 533 372 477 535 550
refl 440
law 552
subst 532 341 477 551 553
subst 457 519 468 531 554
subst 457 468 7 518 555
subst 457 7 441 467 556
mp 442 455 557
mp 437 439 558
mp 51 245 559
intro 560
gen 561
mp 81 245 562
intro 563
dne 564
intro 565
gen 566
mp 84 436 567
intro 568
+ 109 1
= 570 17
imp 571 51
all 572
imp 573 51
+ 125 1
= 575 64
imp 576 51
all 577
imp 578 51
+ 109 8
= 580 17
spec 577 8 245
+ 125 18
= 583 1
= 1 64
+ 109 5
= 1 586
refl 65
law 588
subst 587 65 17 245 589
refl 17
law 591
subst 585 17 65 590 592
= 583 13
= 1 109
+ 125 17
= 1 596
refl 586
law 598
subst 597 586 64 245 599
refl 64
law 601
subst 595 64 586 600 602
+ 5 109
+ 1 604
+ 586 1
+ 596 5
= 1 607
= 607 1
+ 604 1
+ 17 125
+ 611 5
= 612 1
+ 1 109
+ 5 614
spec 527 1 528
spec 27 109 616
+ 5 570
+ 125 5
+ 17 619
= 620 25
+ 1 125
= 575 622
spec 15 109 245
spec 623 1 624
refl 618
law 626
subst 621 570 614 625 627
+ 611 1
+ 17 575
= 629 630
+ 64 5
+ 632 1
= 633 524
all 634
spec 23 5 245
spec 635 109 636
spec 631 1 637
subst 613 618 615 628 638
subst 613 615 605 617 639
= 607 13
spec 623 5 624
refl 606
law 643
subst 641 586 604 642 644
subst 609 610 605 640 645
subst 608 606 605 646 644
+ 109 13
+ 5 17
+ 125 649
= 650 1
+ 1 586
+ 5 596
= 653 8
refl 652
law 655
subst 654 586 604 642 656
+ 125 8
+ 5 575
= 658 659
+ 132 8
+ 132 1
+ 5 662
= 661 663
all 664
spec 29 109 245
spec 665 1 666
spec 660 5 667
subst 651 652 605 657 668
= 583 575
refl 580
law 671
subst 670 8 13 481 672
subst 584 648 605 669 673
subst 584 605 606 647 674
subst 594 586 64 603 675
subst 584 65 17 593 676
mp 581 582 677
intro 678
mp 579 245 679
intro 680
gen 681
mp 68 245 682
intro 683
dne 684
mp 574 245 685
intro 686
gen 687
mp 68 245 688
intro 689
dne 690
intro 691
intro 692
gen 693
gen 694
gen 695
mp 78 569 696
intro 697
= 441 1
spec 58 0 245
= 460 1
subst 701 5 1 245 463
mp 699 700 702
intro 703
intro 704
gen 705
gen 706
mp 63 698 707
intro 708
spec 52 1 245
spec 3 1 245
mp 3 710 711
intro 712
gen 713
mp 55 709 714
intro 715
* 46 341
= 717 341
imp 48 718
all 719
* 46 0
= 721 0
ind 48
mul0 46
law 724
mp 722 723 725
* 46 6
= 727 1
+ 47 46
+ 87 46
= 730 1
+ 47 0
s 732
+ 87 0
s 734
= 735 1
s 47
= 88 341
refl 737
law 739
subst 738 47 1 245 740
= 735 341
add0 47
law 743
refl 733
law 745
subst 742 732 47 744 746
subst 736 737 341 741 747
addS 47 0
law 749
subst 731 733 341 748 750
mulS 46 1
law 752
subst 728 729 341 751 753
intro 754
gen 755
mp 720 726 756
mp 49 716 757
intro 758
* 0 341
= 760 0
imp 44 761
all 762
* 0 0
= 764 0
ind 44
mul0 0
law 767
mp 765 766 768
* 0 6
= 770 1
+ 43 0
* 0 5
+ 773 0
= 774 1
add0 43
law 776
subst 775 43 0 245 777
mulS 0 1
law 779
subst 771 772 0 778 780
intro 781
gen 782
mp 763 769 783
mp 45 759 784
intro 785
= 65 25
= 64 17
imp 787 788
= 570 8
= 109 5
imp 790 791
all 792
spec 35 17 245
spec 793 5 794
spec 789 1 795
= 632 1
+ 5 64
= 798 1
spec 14 5 534
subst 799 13 8 800 245
+ 1 64
= 65 802
spec 15 17 245
spec 803 1 804
subst 797 37 8 801 805
mp 31 796 806
intro 807
gen 808
gen 809
gen 810
mp 42 786 811
intro 812
+ 17 341
= 814 440
imp 815 32
imp 33 816
all 817
= 441 444
imp 819 56
ind 33
= 17 1
subst 701 444 1 541 245
subst 822 441 1 823 466
intro 824
mp 820 821 825
s 25
= 827 9
inj 25 8
law 829
s 632
= 831 1
+ 64 6
= 833 1
addS 5 1
law 835
subst 834 440 9 836 245
= 1 833
addS 17 1
law 839
refl 814
law 841
subst 838 814 827 840 842
subst 832 814 9 837 843
mp 828 830 844
mp 31 245 845
intro 846
intro 847
gen 848
mp 818 826 849
gen 850
gen 851
mp 36 813 852
intro 853
+ 64 18
= 855 1
+ 64 17
+ 857 5
= 858 1
+ 649 1
+ 17 64
+ 861 1
+ 17 65
= 862 863
spec 635 17 636
spec 864 1 865
= 858 13
spec 803 5 804
refl 19
law 869
subst 867 18 649 868 870
subst 859 860 26 866 871
= 1 858
+ 857 1
+ 64 25
= 874 875
= 606 580
all 877
spec 23 17 245
spec 878 5 879
spec 876 1 880
subst 873 19 20 881 870
subst 856 19 26 872 882
gen 883
gen 884
gen 885
mp 30 854 886
intro 887
+ 18 341
+ 17 440
= 889 890
imp 21 891
all 892
+ 8 0
+ 5 444
= 894 895
ind 21
+ 18 0
= 898 1
= 18 25
= 1 441
refl 444
law 902
subst 901 444 1 541 903
refl 8
law 905
subst 900 1 444 904 906
add0 8
law 908
subst 899 8 895 907 909
mp 896 897 910
+ 857 6
= 912 1
s 19
s 858
= 915 1
s 20
s 855
= 918 1
+ 17 9
s 18
+ 64 921
= 922 65
= 1 456
subst 924 440 9 836 553
refl 920
law 926
subst 923 9 440 925 927
= 1 922
addS 17 8
law 930
subst 929 920 917 931 927
subst 919 920 890 928 932
= 915 341
refl 914
law 935
subst 934 19 20 245 936
subst 916 917 890 933 937
addS 18 1
law 939
subst 913 914 890 938 940
intro 941
gen 942
mp 893 911 943
gen 944
gen 945
mp 24 888 946
intro 947
+ 341 5
= 440 949
imp 14 950
all 951
= 444 2
ind 14
+ 0 5
= 1 955
refl 2
law 957
subst 956 2 1 711 958
subst 699 1 2 959 541
mp 953 954 960
= 921 1
s 13
+ 6 17
= 1 964
spec 11 1 245
spec 10 5 966
refl 949
law 968
subst 965 949 963 967 969
= 921 341
refl 9
law 972
subst 971 8 13 245 973
subst 962 963 949 970 974
subst 457 9 949 975 836
intro 976
gen 977
mp 952 961 978
gen 979
mp 16 948 980
intro 981
+ 6 341
s 440
= 983 984
imp 10 985
all 986
+ 341 0
= 988 538
ind 10
+ 6 0
= 991 1
= 6 341
refl 341
law 994
subst 993 1 444 904 995
add0 341
law 997
subst 992 341 538 996 998
mp 989 990 999
+ 106 6
= 1001 1
s 7
s 458
= 1004 1
s 9
s 921
= 1007 341
refl 1006
law 1009
subst 1008 9 440 925 1010
= 1004 341
refl 1003
law 1013
subst 1012 7 9 245 1014
subst 1005 1006 984 1011 1015
addS 6 1
law 1017
subst 1002 1003 984 1016 1018
intro 1019
gen 1020
mp 987 1000 1021
gen 1022
mp 12 982 1023
intro 1024
+ 0 341
= 1026 341
imp 3 1027
all 1028
+ 0 0
= 1030 0
ind 3
add0 0
law 1033
mp 1031 1032 1034
+ 0 6
= 1036 1
s 2
s 955
= 1039 341
refl 1038
law 1041
subst 1040 2 1 245 1042
addS 0 1
law 1044
subst 1037 1038 341 1043 1045
intro 1046
gen 1047
mp 1029 1035 1048
mp 4 1025 1049"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = 0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (n5 * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = 0)) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((∃ n7 : Nat, (((Nat.succ (n5 * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n6))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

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

end Replay
