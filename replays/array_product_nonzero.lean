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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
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

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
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
v n3
s 23
+ 24 3
v n4
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 5
+ 43 3
v n5
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
* 24 26
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 13
= 45 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
v n8
* 24 67
s 68
= 44 69
imp 70 9
all 71
imp 72 9
v n9
* 3 69
+ 75 5
= 74 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 73 81
imp 82 9
* 13 5
s 84
+ 85 3
s 24
* 87 26
s 88
= 86 89
imp 90 9
all 91
imp 92 9
* 3 89
+ 94 84
= 45 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 93 100
imp 101 9
imp 102 9
imp 83 103
imp 104 9
imp 105 9
imp 66 106
imp 107 9
imp 108 9
all 109
imp 110 9
imp 111 9
all 112
imp 113 9
imp 49 114
all 115
imp 116 9
imp 42 117
imp 118 9
imp 119 9
imp 22 120
imp 121 9
imp 122 9
all 123
imp 124 9
imp 125 9
all 126
imp 127 9
= 3 0
imp 129 9
= 44 23
imp 131 9
all 132
imp 133 9
+ 1 3
* 43 26
s 136
= 135 137
imp 138 9
all 139
imp 140 9
* 3 137
+ 142 0
= 45 143
imp 144 9
all 145
imp 146 9
imp 147 9
imp 141 148
imp 149 9
imp 150 9
imp 134 151
all 152
imp 130 153
imp 153 130
imp 155 9
imp 154 156
imp 157 9
imp 128 158
all 159
all 160
all 161
all 162"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
= 7 17
imp 207 80
all 208
imp 209 80
imp 191 210
all 211
all 212
s 118
+ 214 1
v n5
s 216
= 215 217
imp 218 80
all 219
imp 220 80
* 214 5
+ 222 103
= 223 216
* 214 1
+ 225 17
= 226 216
imp 227 195
imp 224 228
imp 221 229
all 230
all 231
all 232
all 233
all 234
all 235
s 103
= 160 237
imp 238 80
all 239
imp 240 80
* 237 1
+ 242 17
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
= 7 237
imp 251 80
all 252
imp 253 80
+ 242 5
= 255 118
imp 256 80
all 257
imp 258 80
imp 259 80
imp 254 260
imp 261 80
imp 262 95
imp 250 263
all 264
all 265
all 266
all 267
* 159 103
s 269
= 7 270
imp 271 80
all 272
imp 273 80
* 1 270
+ 275 5
= 118 276
imp 277 80
all 278
imp 279 80
imp 280 80
imp 274 281
imp 282 80
* 270 1
+ 284 5
= 285 118
imp 286 80
all 287
imp 288 80
imp 289 80
imp 274 290
imp 291 80
imp 283 292
all 293
all 294
all 295
all 296
* 237 118
s 298
= 160 299
imp 300 80
all 301
imp 302 80
* 1 299
+ 304 17
= 216 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 303 310
imp 311 80
= 7 299
imp 313 80
all 314
imp 315 80
+ 304 5
= 216 317
imp 318 80
all 319
imp 320 80
imp 321 80
imp 316 322
imp 323 80
imp 324 95
imp 312 325
all 326
all 327
all 328
all 329
all 330
s 51
+ 332 1
* 51 5
s 334
= 333 335
imp 336 80
all 337
imp 338 80
* 1 335
+ 340 51
= 17 341
imp 342 80
all 343
imp 344 80
imp 345 80
imp 339 346
imp 347 80
+ 237 1
= 349 335
imp 350 80
all 351
imp 352 80
+ 340 103
= 17 354
imp 355 80
all 356
imp 357 80
imp 358 80
imp 353 359
imp 360 80
= 7 0
imp 362 80
all 363
imp 364 80
v n7
* 237 366
s 367
= 7 368
imp 369 80
all 370
imp 371 80
v n8
* 1 368
+ 374 5
= 373 375
imp 376 80
all 377
imp 378 80
imp 379 80
imp 372 380
imp 381 80
s 66
+ 383 1
s 237
* 385 118
s 386
= 384 387
imp 388 80
all 389
imp 390 80
* 1 387
+ 392 66
= 216 393
imp 394 80
all 395
imp 396 80
imp 397 80
imp 391 398
imp 399 80
imp 400 80
imp 382 401
imp 402 80
imp 403 80
imp 312 404
imp 405 80
imp 406 80
all 407
imp 408 80
imp 409 80
all 410
imp 411 80
imp 365 412
all 413
imp 414 80
imp 361 415
imp 416 80
imp 417 80
imp 348 418
imp 419 80
imp 420 80
all 421
imp 422 80
imp 423 80
all 424
imp 425 80
= 1 51
imp 426 427
all 428
all 429
all 430
s 214
* 432 5
s 433
= 349 434
imp 435 80
all 436
imp 437 80
* 1 434
+ 439 103
= 17 440
imp 441 80
all 442
imp 443 80
imp 444 80
imp 438 445
imp 446 80
= 7 217
imp 448 80
all 449
imp 450 80
* 237 373
s 452
= 7 453
imp 454 80
all 455
imp 456 80
v n9
* 1 453
+ 459 5
= 458 460
imp 461 80
all 462
imp 463 80
imp 464 80
imp 457 465
imp 466 80
imp 467 401
imp 468 80
imp 469 80
imp 312 470
imp 471 80
imp 472 80
all 473
imp 474 80
imp 475 80
all 476
imp 477 80
imp 451 478
all 479
imp 480 80
imp 447 481
imp 482 80
imp 483 80
imp 348 484
imp 485 80
imp 486 80
all 487
imp 488 80
imp 489 80
all 490
imp 491 80
v n6
s 493
* 494 5
s 495
= 215 496
imp 497 80
all 498
imp 499 80
* 1 496
+ 501 118
= 17 502
imp 503 80
all 504
imp 505 80
imp 506 80
imp 500 507
imp 508 80
= 7 366
imp 510 80
all 511
imp 512 80
v n10
* 237 514
s 515
= 7 516
imp 517 80
all 518
imp 519 80
v n11
* 1 516
+ 522 5
= 521 523
imp 524 80
all 525
imp 526 80
imp 527 80
imp 520 528
imp 529 80
imp 530 401
imp 531 80
imp 532 80
imp 312 533
imp 534 80
imp 535 80
all 536
imp 537 80
imp 538 80
all 539
imp 540 80
imp 513 541
all 542
imp 543 80
imp 509 544
imp 545 80
imp 546 80
imp 348 547
imp 548 80
imp 549 80
all 550
imp 551 80
imp 552 80
all 553
imp 554 80
* 214 216
s 556
= 7 557
imp 558 80
all 559
imp 560 80
* 1 557
+ 562 5
= 493 563
imp 564 80
all 565
imp 566 80
imp 567 80
imp 561 568
imp 569 80
= 17 56
imp 571 80
imp 570 572
imp 573 80
imp 574 80
imp 555 575
imp 576 80
imp 577 80
all 578
imp 579 80
imp 580 80
all 581
imp 582 80
imp 492 583
all 584
all 585
all 586
all 587
= 56 0
imp 589 80
= 5 0
imp 591 80
imp 590 592
all 593
all 594
imp 164 99
all 596
all 597
imp 590 183
all 599
all 600
+ 51 1
= 602 17
imp 603 80
all 604
imp 605 80
= 602 5
imp 607 80
all 608
imp 609 80
= 602 66
imp 611 80
all 612
imp 613 80
imp 610 614
imp 606 615
all 616
all 617
imp 183 590
imp 592 619
all 620
all 621
s 222
= 349 623
imp 624 80
all 625
imp 626 80
* 1 623
+ 628 103
= 17 629
imp 630 80
all 631
imp 632 80
imp 633 80
imp 627 634
imp 635 80
= 7 216
imp 637 80
all 638
imp 639 80
imp 640 478
all 641
imp 642 80
imp 636 643
imp 644 80
imp 645 80
imp 348 646
imp 647 80
imp 648 80
all 649
imp 650 80
imp 651 80
all 652
imp 653 80
= 7 103
imp 655 80
all 656
imp 657 80
* 6 118
s 659
= 602 660
imp 661 80
all 662
imp 663 80
* 1 660
+ 665 0
= 216 666
imp 667 80
all 668
imp 669 80
imp 670 80
imp 664 671
imp 672 80
imp 673 80
imp 658 674
all 675
imp 183 676
imp 676 183
imp 678 80
imp 677 679
imp 680 80
imp 654 681
all 682
imp 254 674
all 684
imp 183 685
imp 685 183
imp 687 80
imp 686 688
imp 689 80
imp 492 690
all 691
imp 683 692
all 693
* 6 103
s 695
= 602 696
imp 697 80
all 698
imp 699 80
* 1 696
+ 701 0
= 118 702
imp 703 80
all 704
imp 705 80
imp 706 80
imp 700 707
imp 708 80
imp 709 80
imp 365 710
all 711
imp 183 712
imp 712 183
imp 714 80
imp 713 715
imp 716 80
imp 426 717
all 718
ind 683
hyp
spec 172 1 721
= 160 0
imp 723 80
all 724
imp 725 80
imp 88 177
imp 726 727
= 349 17
imp 729 80
all 730
imp 731 80
= 349 5
imp 733 80
all 734
imp 735 80
imp 99 736
imp 732 737
all 738
spec 116 184 721
spec 739 0 740
spec 728 1 741
mp 365 742 721
spec 88 1 721
mp 88 743 744
mp 171 722 745
intro 746
dne 747
intro 748
gen 749
intro 750
mp 713 721 751
= 1 5
imp 365 478
all 754
imp 755 80
imp 361 756
imp 757 80
imp 758 80
imp 348 759
imp 760 80
imp 761 80
all 762
imp 763 80
imp 764 80
all 765
imp 766 80
imp 767 427
= 514 375
imp 769 80
all 770
imp 771 80
imp 772 80
imp 372 773
imp 774 80
imp 775 401
imp 776 80
imp 777 80
imp 312 778
imp 779 80
imp 780 80
all 781
imp 782 80
imp 783 80
all 784
imp 785 80
imp 365 786
all 787
imp 788 80
imp 361 789
imp 790 80
imp 791 80
imp 348 792
imp 793 80
imp 794 80
all 795
imp 796 80
imp 797 80
all 798
imp 799 80
imp 800 427
all 801
spec 430 17 721
spec 802 5 803
spec 768 1 804
mp 426 805 721
refl 1
law 807
subst 753 1 51 806 808
nz 0
law 810
subst 183 51 1 809 811
intro 812
mp 714 752 813
intro 814
intro 815
gen 816
mp 719 720 817
s 217
* 819 5
s 820
= 349 821
imp 822 80
all 823
imp 824 80
* 1 821
+ 826 103
= 17 827
imp 828 80
all 829
imp 830 80
imp 831 80
imp 825 832
imp 833 80
= 7 494
imp 835 80
all 836
imp 837 80
* 237 458
s 839
= 7 840
imp 841 80
all 842
imp 843 80
* 1 840
+ 845 5
= 514 846
imp 847 80
all 848
imp 849 80
imp 850 80
imp 844 851
imp 852 80
imp 853 401
imp 854 80
imp 855 80
imp 312 856
imp 857 80
imp 858 80
all 859
imp 860 80
imp 861 80
all 862
imp 863 80
imp 838 864
all 865
imp 866 80
imp 834 867
imp 868 80
imp 869 80
imp 348 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 875 80
all 876
imp 877 80
s 366
* 879 5
s 880
= 215 881
imp 882 80
all 883
imp 884 80
* 1 881
+ 886 118
= 17 887
imp 888 80
all 889
imp 890 80
imp 891 80
imp 885 892
imp 893 80
= 7 373
imp 895 80
all 896
imp 897 80
* 237 521
s 899
= 7 900
imp 901 80
all 902
imp 903 80
v n12
* 1 900
+ 906 5
= 905 907
imp 908 80
all 909
imp 910 80
imp 911 80
imp 904 912
imp 913 80
imp 914 401
imp 915 80
imp 916 80
imp 312 917
imp 918 80
imp 919 80
all 920
imp 921 80
imp 922 80
all 923
imp 924 80
imp 898 925
all 926
imp 927 80
imp 894 928
imp 929 80
imp 930 80
imp 348 931
imp 932 80
imp 933 80
all 934
imp 935 80
imp 936 80
all 937
imp 938 80
* 217 493
s 940
= 7 941
imp 942 80
all 943
imp 944 80
* 1 941
+ 946 5
= 366 947
imp 948 80
all 949
imp 950 80
imp 951 80
imp 945 952
imp 953 80
imp 954 572
imp 955 80
imp 956 80
imp 939 957
imp 958 80
imp 959 80
all 960
imp 961 80
imp 962 80
all 963
imp 964 80
imp 878 965
imp 451 541
all 967
imp 968 80
imp 447 969
imp 970 80
imp 971 80
imp 348 972
imp 973 80
imp 974 80
all 975
imp 976 80
imp 977 80
all 978
imp 979 80
* 237 905
s 981
= 7 982
imp 983 80
all 984
imp 985 80
v n13
* 1 982
+ 988 5
= 987 989
imp 990 80
all 991
imp 992 80
imp 993 80
imp 986 994
imp 995 80
imp 996 401
imp 997 80
imp 998 80
imp 312 999
imp 1000 80
imp 1001 80
all 1002
imp 1003 80
imp 1004 80
all 1005
imp 1006 80
imp 513 1007
all 1008
imp 1009 80
imp 509 1010
imp 1011 80
imp 1012 80
imp 348 1013
imp 1014 80
imp 1015 80
all 1016
imp 1017 80
imp 1018 80
all 1019
imp 1020 80
* 214 366
s 1022
= 7 1023
imp 1024 80
all 1025
imp 1026 80
* 1 1023
+ 1028 5
= 373 1029
imp 1030 80
all 1031
imp 1032 80
imp 1033 80
imp 1027 1034
imp 1035 80
imp 1036 572
imp 1037 80
imp 1038 80
imp 1021 1039
imp 1040 80
imp 1041 80
all 1042
imp 1043 80
imp 1044 80
all 1045
imp 1046 80
imp 980 1047
all 1048
= 905 460
imp 1050 80
all 1051
imp 1052 80
imp 1053 80
imp 457 1054
imp 1055 80
imp 1056 401
imp 1057 80
imp 1058 80
imp 312 1059
imp 1060 80
imp 1061 80
all 1062
imp 1063 80
imp 1064 80
all 1065
imp 1066 80
imp 451 1067
all 1068
imp 1069 80
imp 447 1070
imp 1071 80
imp 1072 80
imp 348 1073
imp 1074 80
imp 1075 80
all 1076
imp 1077 80
imp 1078 80
all 1079
imp 1080 80
v n14
= 1082 523
imp 1083 80
all 1084
imp 1085 80
imp 1086 80
imp 520 1087
imp 1088 80
imp 1089 401
imp 1090 80
imp 1091 80
imp 312 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 513 1100
all 1101
imp 1102 80
imp 509 1103
imp 1104 80
imp 1105 80
imp 348 1106
imp 1107 80
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
all 1112
imp 1113 80
= 458 563
imp 1115 80
all 1116
imp 1117 80
imp 1118 80
imp 561 1119
imp 1120 80
imp 1121 572
imp 1122 80
imp 1123 80
imp 1114 1124
imp 1125 80
imp 1126 80
all 1127
imp 1128 80
imp 1129 80
all 1130
imp 1131 80
imp 1081 1132
all 1133
all 1134
spec 587 103 721
spec 1135 17 1136
spec 1049 5 1137
spec 966 1 1138
mp 492 1139 721
= 7 214
imp 1141 80
all 1142
imp 1143 80
* 6 216
s 1145
= 602 1146
imp 1147 80
all 1148
imp 1149 80
* 1 1146
+ 1151 0
= 493 1152
imp 1153 80
all 1154
imp 1155 80
imp 1156 80
imp 1150 1157
imp 1158 80
imp 1159 80
imp 1144 1160
all 1161
imp 592 1162
imp 1162 592
imp 1164 80
imp 1163 1165
imp 1166 80
= 17 0
imp 1168 80
* 6 493
s 1170
= 602 1171
imp 1172 80
all 1173
imp 1174 80
* 1 1171
+ 1176 0
= 366 1177
imp 1178 80
all 1179
imp 1180 80
imp 1181 80
imp 1175 1182
imp 1183 80
imp 1184 80
imp 451 1185
all 1186
imp 1169 1187
imp 1187 1169
imp 1189 80
imp 1188 1190
imp 1191 80
= 1 118
imp 1193 80
= 7 493
imp 1195 80
all 1196
imp 1197 80
* 6 366
s 1199
= 602 1200
imp 1201 80
all 1202
imp 1203 80
* 1 1200
+ 1205 0
= 373 1206
imp 1207 80
all 1208
imp 1209 80
imp 1210 80
imp 1204 1211
imp 1212 80
imp 1213 80
imp 1198 1214
all 1215
imp 1169 1216
imp 1216 1169
imp 1218 80
imp 1217 1219
+ 217 1
= 1221 881
imp 1222 80
all 1223
imp 1224 80
+ 886 216
= 17 1226
imp 1227 80
all 1228
imp 1229 80
imp 1230 80
imp 1225 1231
imp 1232 80
imp 1233 928
imp 1234 80
imp 1235 80
imp 348 1236
imp 1237 80
imp 1238 80
all 1239
imp 1240 80
imp 1241 80
all 1242
imp 1243 80
s 373
* 1245 5
s 1246
= 349 1247
imp 1248 80
all 1249
imp 1250 80
* 1 1247
+ 1252 103
= 17 1253
imp 1254 80
all 1255
imp 1256 80
imp 1257 80
imp 1251 1258
imp 1259 80
= 7 458
imp 1261 80
all 1262
imp 1263 80
imp 1264 1007
all 1265
imp 1266 80
imp 1260 1267
imp 1268 80
imp 1269 80
imp 348 1270
imp 1271 80
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
all 1276
imp 1277 80
* 6 373
s 1279
= 602 1280
imp 1281 80
all 1282
imp 1283 80
* 1 1280
+ 1285 0
= 458 1286
imp 1287 80
all 1288
imp 1289 80
imp 1290 80
imp 1284 1291
imp 1292 80
imp 1293 80
imp 513 1294
all 1295
imp 183 1296
imp 1296 183
imp 1298 80
imp 1297 1299
imp 1300 80
imp 1278 1301
spec 1302 17 721
mp 1244 1303 721
mp 1217 721 721
intro 1305
intro 1306
mp 1220 1304 1307
intro 1308
dne 1309
= 66 0
imp 1311 80
* 103 1
= 1313 0
imp 1314 80
= 103 0
imp 1316 80
imp 1315 1317
spec 594 17 721
spec 1318 5 1319
subst 183 103 66 721 721
mp 1312 1320 1321
mp 1169 1310 1322
spec 1215 1 1323
= 8 216
imp 1325 80
all 1326
imp 1327 80
spec 201 1 721
spec 200 118 1329
spec 597 1 721
spec 596 118 1331
mp 451 1332 721
mp 1328 1330 1333
mp 1194 1334 721
mp 640 1324 1335
mp 1185 721 1336
intro 1337
imp 1315 183
spec 600 17 721
spec 1339 5 1340
mp 1312 1341 1321
= 602 941
imp 1343 80
all 1344
imp 1345 80
+ 946 0
= 366 1347
imp 1348 80
all 1349
imp 1350 80
imp 1351 80
imp 1346 1352
imp 1353 80
= 160 941
imp 1355 80
all 1356
imp 1357 80
+ 946 17
= 366 1359
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
imp 1358 1364
imp 1365 80
* 494 366
s 1367
= 349 1368
imp 1369 80
all 1370
imp 1371 80
* 1 1368
+ 1373 103
= 373 1374
imp 1375 80
all 1376
imp 1377 80
imp 1378 80
imp 1372 1379
imp 1380 80
= 7 1368
imp 1382 80
all 1383
imp 1384 80
+ 1373 5
= 373 1386
imp 1387 80
all 1388
imp 1389 80
imp 1390 80
imp 1385 1391
imp 1392 80
= 17 1
imp 1393 1394
imp 1381 1395
* 879 373
s 1397
= 160 1398
imp 1399 80
all 1400
imp 1401 80
* 1 1398
+ 1403 17
= 458 1404
imp 1405 80
all 1406
imp 1407 80
imp 1408 80
imp 1402 1409
imp 1410 80
= 7 1398
imp 1412 80
all 1413
imp 1414 80
+ 1403 5
= 458 1416
imp 1417 80
all 1418
imp 1419 80
imp 1420 80
imp 1415 1421
imp 1422 80
imp 1423 95
imp 1411 1424
all 1425
= 160 840
imp 1427 80
all 1428
imp 1429 80
+ 845 17
= 514 1431
imp 1432 80
all 1433
imp 1434 80
imp 1435 80
imp 1430 1436
imp 1437 80
imp 853 95
imp 1438 1439
all 1440
all 1441
= 521 305
imp 1443 80
all 1444
imp 1445 80
imp 1446 80
imp 303 1447
imp 1448 80
= 521 317
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
imp 316 1454
imp 1455 80
imp 1456 95
imp 1449 1457
all 1458
all 1459
all 1460
spec 330 493 721
spec 1461 216 1462
spec 1442 118 1463
spec 1426 5 1464
spec 1396 0 1465
mp 1366 1466 721
mp 1354 1467 721
intro 1468
subst 1213 1 118 721 721
mp 1354 1469 1470
mp 591 1342 1471
intro 1472
mp 1185 721 1473
intro 1474
mp 1194 1338 1475
intro 1476
dne 1477
intro 1478
gen 1479
intro 1480
mp 1188 721 1481
= 1 103
refl 17
law 1484
subst 1483 17 56 721 1485
= 67 0
imp 1487 80
imp 183 1488
imp 1169 1489
spec 621 5 721
spec 1490 1 1491
imp 640 1185
all 1493
imp 592 1494
imp 1494 592
imp 1496 80
imp 1495 1497
= 349 881
imp 1499 80
all 1500
imp 1501 80
+ 886 103
= 17 1503
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
imp 1502 1508
imp 1509 80
imp 1510 928
imp 1511 80
imp 1512 80
imp 348 1513
imp 1514 80
imp 1515 80
all 1516
imp 1517 80
imp 1518 80
all 1519
imp 1520 80
imp 183 1216
imp 1216 183
imp 1523 80
imp 1522 1524
imp 1525 80
imp 1521 1526
spec 1527 5 721
mp 555 1528 721
mp 1496 721 721
intro 1530
intro 1531
mp 1498 1529 1532
intro 1533
dne 1534
imp 838 1214
spec 1536 1 721
+ 216 1
= 1538 217
imp 1539 80
all 1540
imp 1541 80
= 160 493
imp 1543 80
all 1544
imp 1545 80
+ 493 1
= 1547 5
imp 1548 80
all 1549
imp 1550 80
imp 1551 177
imp 1546 1552
spec 739 118 740
spec 1553 214 1554
mp 640 1555 721
spec 93 118 721
mp 1542 1556 1557
mp 451 1537 1558
intro 1559
gen 1560
mp 1494 1535 1561
mp 592 1492 1562
= 602 557
imp 1564 80
all 1565
imp 1566 80
+ 562 0
= 493 1568
imp 1569 80
all 1570
imp 1571 80
imp 1572 80
imp 1567 1573
imp 1574 80
= 215 214
imp 1576 80
all 1577
imp 1578 80
spec 1186 103 721
spec 83 237 721
mp 1579 1580 1581
subst 954 1 0 721 721
mp 1575 1582 1583
intro 1584
mp 183 1563 1585
subst 183 56 17 1486 1586
intro 1587
mp 1189 1482 1588
intro 1589
intro 1590
mp 571 721 721
intro 1592
intro 1593
mp 573 721 1594
intro 1595
dne 1596
mp 571 1591 1597
intro 1598
mp 570 721 721
intro 1600
intro 1601
mp 573 721 1602
intro 1603
dne 1604
mp 570 1599 1605
intro 1606
mp 574 721 721
intro 1608
intro 1609
mp 576 721 1610
intro 1611
dne 1612
mp 574 1607 1613
intro 1614
mp 555 721 721
intro 1616
intro 1617
mp 576 721 1618
intro 1619
dne 1620
mp 555 1615 1621
intro 1622
mp 577 1623 721
mp 1192 721 1624
intro 1625
gen 1626
mp 579 721 1627
intro 1628
dne 1629
mp 1167 721 1630
intro 1631
gen 1632
mp 582 1140 1633
intro 1634
dne 1635
intro 1636
gen 1637
intro 1638
gen 1639
mp 694 818 1640
gen 1641
gen 1642
intro 1643
= 0 56
= 0 1
imp 1646 80
imp 610 1647
spec 180 0 721
spec 1648 56 1649
= 602 103
imp 1651 80
all 1652
imp 1653 80
= 602 139
imp 1655 80
all 1656
imp 1657 80
imp 610 1658
imp 1654 1659
spec 617 5 721
spec 1660 1 1661
= 0 5
imp 1663 80
= 2 17
imp 1665 80
all 1666
imp 1667 80
imp 1647 610
imp 88 1669
spec 201 0 721
spec 1670 5 1671
spec 88 5 721
mp 1668 1672 1673
refl 0
law 1675
subst 182 0 5 721 1676
mp 591 721 1677
intro 1678
mp 1664 1674 1679
mp 606 1662 1680
spec 1670 1 1671
mp 88 1682 744
subst 182 0 1 721 1676
mp 182 721 1684
intro 1685
mp 1647 1683 1686
mp 610 1681 1687
mp 614 1650 1688
= 1 66
refl 56
law 1691
subst 1690 56 0 721 1692
mp 1645 1689 1693
intro 1694
intro 1695
intro 1696
gen 1697
gen 1698
mp 622 1644 1699
intro 1700
* 51 51
+ 1702 1
= 1703 66
imp 1704 80
all 1705
imp 1706 80
= 602 1702
imp 1708 80
all 1709
imp 1710 80
= 1703 5
imp 1712 80
all 1713
imp 1714 80
imp 1715 610
imp 1711 1716
imp 99 610
imp 606 1718
all 1719
spec 116 51 721
spec 1720 1702 1721
spec 1717 56 1722
= 51 1702
= 51 1
imp 1725 610
spec 101 51 721
spec 1726 1702 1727
= 1 1702
spec 53 51 721
refl 1702
law 1731
subst 1729 1702 51 1730 1732
mp 1724 1728 1733
mp 1711 1723 1734
= 1703 139
imp 1736 80
all 1737
imp 1738 80
imp 610 1739
imp 1654 1740
= 602 118
imp 1742 80
all 1743
imp 1744 80
* 51 17
+ 1746 1
* 118 5
= 1747 1748
imp 1749 80
all 1750
imp 1751 80
imp 99 1752
imp 1745 1753
all 1754
= 1747 139
imp 1756 80
all 1757
imp 1758 80
imp 99 1759
imp 1654 1760
all 1761
all 1762
spec 148 51 721
spec 1763 5 1764
spec 1755 51 1765
spec 1741 1 1766
mp 606 1767 721
mp 610 1768 721
mp 1707 1735 1769
intro 1770
intro 1771
gen 1772
gen 1773
mp 618 1701 1774
intro 1775
subst 753 1 0 721 808
mul0 5
law 1778
subst 1487 0 1 1777 1779
mp 589 721 1780
intro 1781
intro 1782
gen 1783
gen 1784
mp 601 1776 1785
intro 1786
+ 17 51
+ 1788 1
+ 5 51
= 1789 1790
imp 1791 80
all 1792
imp 1793 80
+ 118 5
+ 1795 1
= 1796 18
imp 1797 80
all 1798
imp 1799 80
= 119 17
imp 1801 80
all 1802
imp 1803 80
imp 1800 1804
all 1805
spec 157 5 721
spec 1806 1 1807
spec 155 51 1808
= 160 1790
imp 1810 80
all 1811
imp 1812 80
= 1789 159
imp 1814 80
all 1815
imp 1816 80
+ 103 51
+ 1818 1
= 1819 237
imp 1820 80
all 1821
imp 1822 80
= 1819 5
imp 1824 80
all 1825
imp 1826 80
imp 736 1827
imp 1823 1828
+ 1 51
+ 118 51
+ 1831 1
= 1832 17
imp 1833 80
all 1834
imp 1835 80
= 1832 5
imp 1837 80
all 1838
imp 1839 80
imp 99 1840
imp 1836 1841
all 1842
spec 116 1790 721
spec 1843 6 1844
spec 1829 1830 1845
= 1790 6
= 1788 1
imp 1848 1827
spec 101 1790 721
spec 1849 6 1850
+ 51 5
= 1 159
= 159 1
= 25 42
spec 15 5 721
spec 1855 51 1856
= 1 1788
+ 5 0
s 1859
+ 17 0
s 1861
= 1862 184
add0 5
law 1864
refl 1860
law 1866
subst 1863 1859 5 1865 1867
addS 5 0
law 1869
subst 1848 1860 6 1868 1870
refl 1790
law 1872
subst 1858 1790 6 1871 1873
subst 1854 1790 1852 1857 1874
refl 6
law 1876
subst 1853 6 1852 1875 1877
subst 1848 1852 6 1878 1857
mp 1847 1851 1879
mp 1817 1846 1880
= 7 1790
imp 1882 80
all 1883
imp 1884 80
= 349 159
imp 1886 80
all 1887
imp 1888 80
imp 177 736
imp 1889 1890
= 215 17
imp 1892 80
all 1893
imp 1894 80
= 215 5
imp 1896 80
all 1897
imp 1898 80
imp 99 1899
imp 1895 1900
all 1901
spec 116 6 721
spec 1902 184 1903
spec 1891 1830 1904
mp 164 1905 721
= 184 1830
= 6 1
imp 1908 177
spec 101 184 721
spec 1909 1830 1910
= 1 1790
spec 15 1 721
spec 14 51 1913
refl 1830
law 1915
subst 1912 1830 602 1914 1916
= 1790 1
+ 1 0
s 1919
= 1860 184
add0 1
law 1922
refl 1920
law 1924
subst 1921 1919 1 1923 1925
addS 1 0
law 1927
subst 1918 1920 184 1926 1928
subst 1912 1830 184 1929 1916
subst 1908 1830 602 1914 1930
subst 1908 602 1830 1917 1931
mp 1907 1911 1932
mp 1885 1906 1933
mp 1813 1881 1934
mp 1794 1809 1935
intro 1936
gen 1937
gen 1938
mp 598 1787 1939
intro 1940
= 61 0
= 1 17
refl 5
law 1944
subst 1943 5 0 721 1945
spec 49 1 721
subst 1942 0 5 1946 1947
mp 589 721 1948
intro 1949
intro 1950
gen 1951
gen 1952
mp 595 1941 1953
intro 1954
= 103 56
imp 1956 80
imp 954 1957
imp 1958 80
imp 1959 80
imp 939 1960
imp 1961 80
imp 1962 80
all 1963
imp 1964 80
imp 1965 80
all 1966
imp 1967 80
= 215 1247
imp 1969 80
all 1970
imp 1971 80
+ 1252 118
= 17 1973
imp 1974 80
all 1975
imp 1976 80
imp 1977 80
imp 1972 1978
imp 1979 80
imp 1980 1267
imp 1981 80
imp 1982 80
imp 348 1983
imp 1984 80
imp 1985 80
all 1986
imp 1987 80
imp 1988 80
all 1989
imp 1990 80
= 118 56
imp 1992 80
imp 1393 1993
imp 1994 80
imp 1995 80
imp 1991 1996
imp 1997 80
imp 1998 80
all 1999
imp 2000 80
imp 2001 80
all 2002
imp 2003 80
* 494 103
s 2005
= 160 2006
imp 2007 80
all 2008
imp 2009 80
* 1 2006
+ 2011 17
= 118 2012
imp 2013 80
all 2014
imp 2015 80
imp 2016 80
imp 2010 2017
imp 2018 80
s 494
* 2020 103
s 2021
= 384 2022
imp 2023 80
all 2024
imp 2025 80
* 1 2022
+ 2027 66
= 118 2028
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
imp 2026 2033
imp 2034 80
imp 2035 80
imp 1393 2036
imp 2037 80
imp 2038 80
imp 2019 2039
imp 2040 80
imp 2041 80
all 2042
imp 2043 80
imp 2044 80
all 2045
spec 479 103 721
mp 1579 2047 1581
s 458
* 2049 5
s 2050
= 215 2051
imp 2052 80
all 2053
imp 2054 80
* 1 2051
+ 2056 118
= 17 2057
imp 2058 80
all 2059
imp 2060 80
imp 2061 80
imp 2055 2062
imp 2063 80
= 7 514
imp 2065 80
all 2066
imp 2067 80
* 237 987
s 2069
= 7 2070
imp 2071 80
all 2072
imp 2073 80
* 1 2070
+ 2075 5
= 1082 2076
imp 2077 80
all 2078
imp 2079 80
imp 2080 80
imp 2074 2081
imp 2082 80
imp 2083 401
imp 2084 80
imp 2085 80
imp 312 2086
imp 2087 80
imp 2088 80
all 2089
imp 2090 80
imp 2091 80
all 2092
imp 2093 80
imp 2068 2094
all 2095
imp 2096 80
imp 2064 2097
imp 2098 80
imp 2099 80
imp 348 2100
imp 2101 80
imp 2102 80
all 2103
imp 2104 80
imp 2105 80
all 2106
imp 2107 80
= 216 56
imp 2109 80
imp 1423 2110
imp 2111 80
imp 2112 80
imp 2108 2113
imp 2114 80
imp 2115 80
all 2116
imp 2117 80
imp 2118 80
all 2119
imp 2120 80
s 514
* 2122 5
s 2123
= 215 2124
imp 2125 80
all 2126
imp 2127 80
* 1 2124
+ 2129 118
= 17 2130
imp 2131 80
all 2132
imp 2133 80
imp 2134 80
imp 2128 2135
imp 2136 80
= 7 521
imp 2138 80
all 2139
imp 2140 80
* 237 1082
s 2142
= 7 2143
imp 2144 80
all 2145
imp 2146 80
v n15
* 1 2143
+ 2149 5
= 2148 2150
imp 2151 80
all 2152
imp 2153 80
imp 2154 80
imp 2147 2155
imp 2156 80
imp 2157 401
imp 2158 80
imp 2159 80
imp 312 2160
imp 2161 80
imp 2162 80
all 2163
imp 2164 80
imp 2165 80
all 2166
imp 2167 80
imp 2141 2168
all 2169
imp 2170 80
imp 2137 2171
imp 2172 80
imp 2173 80
imp 348 2174
imp 2175 80
imp 2176 80
all 2177
imp 2178 80
imp 2179 80
all 2180
imp 2181 80
* 1245 458
s 2183
= 7 2184
imp 2185 80
all 2186
imp 2187 80
* 1 2184
+ 2189 5
= 514 2190
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
imp 2188 2195
imp 2196 80
= 493 56
imp 2198 80
imp 2197 2199
imp 2200 80
imp 2201 80
imp 2182 2202
imp 2203 80
imp 2204 80
all 2205
imp 2206 80
imp 2207 80
all 2208
imp 2209 80
= 1221 2051
imp 2211 80
all 2212
imp 2213 80
+ 2056 216
= 17 2215
imp 2216 80
all 2217
imp 2218 80
imp 2219 80
imp 2214 2220
imp 2221 80
imp 2222 2097
imp 2223 80
imp 2224 80
imp 348 2225
imp 2226 80
imp 2227 80
all 2228
imp 2229 80
imp 2230 80
all 2231
imp 2232 80
= 216 67
imp 2234 80
imp 1423 2235
imp 2236 80
imp 2237 80
imp 2233 2238
imp 2239 80
imp 2240 80
all 2241
imp 2242 80
spec 2208 5 721
spec 2241 1 721
= 216 341
imp 2246 80
all 2247
imp 2248 80
imp 2249 80
imp 339 2250
imp 2251 80
= 216 1503
imp 2253 80
all 2254
imp 2255 80
imp 2256 80
imp 1502 2257
imp 2258 80
= 373 305
imp 2260 80
all 2261
imp 2262 80
imp 2263 80
imp 303 2264
imp 2265 80
= 373 393
imp 2267 80
all 2268
imp 2269 80
imp 2270 80
imp 391 2271
imp 2272 80
imp 2273 80
imp 914 2274
imp 2275 80
imp 2276 80
imp 2266 2277
imp 2278 80
imp 2279 80
all 2280
imp 2281 80
imp 2282 80
all 2283
imp 2284 80
imp 898 2285
all 2286
imp 2287 80
imp 2259 2288
imp 2289 80
imp 2290 80
imp 2252 2291
imp 2292 80
imp 2293 80
all 2294
imp 2295 80
spec 1989 103 721
* 51 103
s 2298
= 333 2299
imp 2300 80
all 2301
imp 2302 80
* 1 2299
+ 2304 51
= 118 2305
imp 2306 80
all 2307
imp 2308 80
imp 2309 80
imp 2303 2310
imp 2311 80
* 237 493
s 2313
= 160 2314
imp 2315 80
all 2316
imp 2317 80
* 1 2314
+ 2319 17
= 366 2320
imp 2321 80
all 2322
imp 2323 80
imp 2324 80
imp 2318 2325
imp 2326 80
* 385 493
s 2328
= 384 2329
imp 2330 80
all 2331
imp 2332 80
* 1 2329
+ 2334 66
= 366 2335
imp 2336 80
all 2337
imp 2338 80
imp 2339 80
imp 2333 2340
imp 2341 80
imp 2342 80
imp 530 2343
imp 2344 80
imp 2345 80
imp 2327 2346
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
imp 2351 80
all 2352
imp 2353 80
imp 513 2354
all 2355
imp 2356 80
imp 2019 2357
imp 2358 80
imp 2359 80
imp 2312 2360
imp 2361 80
spec 2294 17 721
mp 2312 721 721
mp 2019 721 721
= 7 879
imp 2366 80
all 2367
imp 2368 80
= 7 1245
imp 2370 80
all 2371
imp 2372 80
= 160 368
imp 2374 80
all 2375
imp 2376 80
+ 374 17
= 373 2378
imp 2379 80
all 2380
imp 2381 80
imp 2382 80
imp 2377 2383
imp 2384 80
* 385 366
s 2386
= 384 2387
imp 2388 80
all 2389
imp 2390 80
* 1 2387
+ 2392 66
= 373 2393
imp 2394 80
all 2395
imp 2396 80
imp 2397 80
imp 2391 2398
imp 2399 80
imp 2400 80
imp 914 2401
imp 2402 80
imp 2403 80
imp 2385 2404
imp 2405 80
imp 2406 80
all 2407
imp 2408 80
imp 2409 80
all 2410
imp 2411 80
imp 2373 2412
spec 2413 1 721
+ 366 1
= 2415 879
imp 2416 80
all 2417
imp 2418 80
= 160 373
imp 2420 80
all 2421
imp 2422 80
+ 373 1
= 2424 5
imp 2425 80
all 2426
imp 2427 80
imp 2428 177
imp 2423 2429
spec 739 493 740
spec 2430 494 2431
mp 513 2432 721
spec 93 493 721
mp 2419 2433 2434
mp 2369 2414 2435
intro 2436
gen 2437
mp 2356 2365 2438
intro 2439
mp 2359 2364 2440
intro 2441
mp 2362 2363 2442
intro 2443
mp 2296 2297 2444
intro 2445
mp 1991 721 2446
mp 1393 721 721
= 1221 2022
imp 2449 80
all 2450
imp 2451 80
+ 2027 216
= 118 2453
imp 2454 80
all 2455
imp 2456 80
imp 2457 80
imp 2452 2458
imp 2459 80
+ 494 1
s 879
* 2462 118
s 2463
= 2461 2464
imp 2465 80
all 2466
imp 2467 80
* 1 2464
+ 2469 493
= 216 2470
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
imp 2468 2475
imp 2476 80
= 7 2464
imp 2478 80
all 2479
imp 2480 80
+ 2469 5
= 216 2482
imp 2483 80
all 2484
imp 2485 80
imp 2486 80
imp 2481 2487
imp 2488 80
= 216 1
imp 2489 2490
imp 2477 2491
s 1245
* 2493 216
s 2494
= 160 2495
imp 2496 80
all 2497
imp 2498 80
* 1 2495
+ 2500 17
= 493 2501
imp 2502 80
all 2503
imp 2504 80
imp 2505 80
imp 2499 2506
imp 2507 80
= 7 2495
imp 2509 80
all 2510
imp 2511 80
+ 2500 5
= 493 2513
imp 2514 80
all 2515
imp 2516 80
imp 2517 80
imp 2512 2518
imp 2519 80
imp 2520 95
imp 2508 2521
all 2522
= 7 2314
imp 2524 80
all 2525
imp 2526 80
+ 2319 5
= 366 2528
imp 2529 80
all 2530
imp 2531 80
imp 2532 80
imp 2527 2533
imp 2534 80
imp 2535 95
imp 2327 2536
all 2537
all 2538
= 373 317
imp 2540 80
all 2541
imp 2542 80
imp 2543 80
imp 316 2544
imp 2545 80
imp 2546 95
imp 2266 2547
all 2548
all 2549
all 2550
spec 330 103 721
spec 2551 17 2552
spec 2539 217 2553
spec 2523 118 2554
spec 2492 56 2555
mp 2460 2556 721
mp 2035 2557 721
mp 1992 2448 2558
intro 2559
mp 1995 2447 2560
intro 2561
mp 1998 2245 2562
intro 2563
mp 2243 2244 2564
intro 2565
intro 2566
mp 2035 721 721
intro 2568
intro 2569
mp 2037 721 2570
intro 2571
dne 2572
mp 2035 2567 2573
intro 2574
intro 2448
intro 2576
mp 2037 721 2577
intro 2578
dne 2579
mp 1393 2575 2580
intro 2581
mp 2038 721 721
intro 2583
intro 2584
mp 2040 721 2585
intro 2586
dne 2587
mp 2038 2582 2588
intro 2589
intro 2365
intro 2591
mp 2040 721 2592
intro 2593
dne 2594
mp 2019 2590 2595
intro 2596
mp 2041 2597 721
mp 2210 721 2598
intro 2599
gen 2600
mp 2043 721 2601
intro 2602
dne 2603
mp 2121 721 2604
intro 2605
gen 2606
mp 2046 2048 2607
intro 2608
dne 2609
intro 2610
mp 480 721 721
intro 2612
intro 2613
mp 482 721 2614
intro 2615
dne 2616
mp 480 2611 2617
intro 2618
mp 447 721 721
intro 2620
intro 2621
mp 482 721 2622
intro 2623
dne 2624
mp 447 2619 2625
intro 2626
mp 483 721 721
intro 2628
intro 2629
mp 485 721 2630
intro 2631
dne 2632
mp 483 2627 2633
intro 2634
mp 348 721 721
intro 2636
intro 2637
mp 485 721 2638
intro 2639
dne 2640
mp 348 2635 2641
intro 2642
mp 486 2643 721
mp 2004 721 2644
intro 2645
gen 2646
mp 488 721 2647
intro 2648
dne 2649
mp 1968 721 2650
intro 2651
gen 2652
mp 491 721 2653
intro 2654
dne 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
mp 588 1955 2661
intro 2662
= 5 51
= 17 51
s 1746
= 215 2666
imp 2667 80
all 2668
imp 2669 80
* 1 2666
+ 2671 118
= 103 2672
imp 2673 80
all 2674
imp 2675 80
imp 2676 80
imp 2670 2677
imp 2678 80
= 7 2666
imp 2680 80
all 2681
imp 2682 80
+ 2671 5
= 103 2684
imp 2685 80
all 2686
imp 2687 80
imp 2688 80
imp 2683 2689
imp 2690 80
= 103 1
imp 2691 2692
imp 2679 2693
= 160 2299
imp 2695 80
all 2696
imp 2697 80
+ 2304 17
= 118 2699
imp 2700 80
all 2701
imp 2702 80
imp 2703 80
imp 2698 2704
imp 2705 80
= 7 2299
imp 2707 80
all 2708
imp 2709 80
+ 2304 5
= 118 2711
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
imp 2710 2716
imp 2717 80
imp 2718 95
imp 2706 2719
all 2720
= 493 305
imp 2722 80
all 2723
imp 2724 80
imp 2725 80
imp 303 2726
imp 2727 80
= 493 317
imp 2729 80
all 2730
imp 2731 80
imp 2732 80
imp 316 2733
imp 2734 80
imp 2735 95
imp 2728 2736
all 2737
all 2738
all 2739
spec 330 5 721
spec 2740 1 2741
spec 328 0 2742
spec 2721 17 2743
spec 2694 51 2744
mp 361 2745 721
mp 348 2746 721
intro 2747
mp 414 721 721
intro 2749
intro 2750
mp 416 721 2751
intro 2752
dne 2753
mp 414 2748 2754
intro 2755
mp 361 721 721
intro 2757
intro 2758
mp 416 721 2759
intro 2760
dne 2761
mp 361 2756 2762
intro 2763
mp 417 721 721
intro 2765
intro 2766
mp 419 721 2767
intro 2768
dne 2769
mp 417 2764 2770
intro 2771
mp 419 721 2638
intro 2773
dne 2774
mp 348 2772 2775
intro 2776
mp 420 2777 721
mp 2665 721 2778
intro 2779
gen 2780
mp 422 721 2781
intro 2782
dne 2783
mp 2664 721 2784
intro 2785
gen 2786
mp 425 721 2787
intro 2788
dne 2789
intro 2790
gen 2791
gen 2792
gen 2793
mp 431 2663 2794
intro 2795
* 299 1
+ 2797 5
= 2798 216
imp 2799 80
all 2800
imp 2801 80
imp 2802 80
imp 316 2803
imp 2804 80
+ 2797 17
= 2806 216
imp 2807 80
all 2808
imp 2809 80
imp 2810 80
imp 303 2811
imp 2812 80
= 349 557
imp 2814 80
all 2815
imp 2816 80
* 557 1
+ 2818 103
= 2819 493
imp 2820 80
all 2821
imp 2822 80
imp 2823 80
imp 2817 2824
imp 2825 80
+ 2818 5
= 2827 493
imp 2828 80
all 2829
imp 2830 80
imp 2831 80
imp 561 2832
imp 2833 80
imp 2834 1394
imp 2826 2835
* 941 1
+ 2837 17
= 2838 366
imp 2839 80
all 2840
imp 2841 80
imp 2842 80
imp 1358 2843
imp 2844 80
+ 2837 5
= 2846 366
imp 2847 80
all 2848
imp 2849 80
imp 2850 80
imp 945 2851
imp 2852 80
imp 2853 95
imp 2845 2854
all 2855
= 243 373
imp 2857 80
all 2858
imp 2859 80
imp 2860 80
imp 241 2861
imp 2862 80
= 255 373
imp 2864 80
all 2865
imp 2866 80
imp 2867 80
imp 254 2868
imp 2869 80
imp 2870 95
imp 2863 2871
all 2872
all 2873
spec 267 118 721
spec 2874 269 2875
spec 2856 5 2876
spec 2836 1 2877
imp 570 2834
* 159 493
s 2880
= 7 2881
imp 2882 80
all 2883
imp 2884 80
* 1 2881
+ 2886 5
= 366 2887
imp 2888 80
all 2889
imp 2890 80
imp 2891 80
imp 2885 2892
imp 2893 80
* 2881 1
+ 2895 5
= 2896 366
imp 2897 80
all 2898
imp 2899 80
imp 2900 80
imp 2885 2901
imp 2902 80
imp 2894 2903
all 2904
= 373 276
imp 2906 80
all 2907
imp 2908 80
imp 2909 80
imp 274 2910
imp 2911 80
= 285 373
imp 2913 80
all 2914
imp 2915 80
imp 2916 80
imp 274 2917
imp 2918 80
imp 2912 2919
all 2920
all 2921
spec 296 118 721
spec 2922 103 2923
spec 2905 17 2924
spec 2879 5 2925
mp 312 2926 721
mp 2813 2878 2927
spec 2879 1 2925
mp 324 2929 721
mp 2805 2928 2930
intro 2931
intro 2932
gen 2933
gen 2934
gen 2935
gen 2936
gen 2937
mp 331 2796 2938
intro 2939
mp 274 721 721
intro 2941
intro 2942
mp 282 721 2943
intro 2944
dne 2945
mp 274 721 2946
mp 280 721 721
intro 2948
intro 2949
mp 282 721 2950
intro 2951
dne 2952
spec 2808 1 721
* 299 5
+ 2955 17
= 2956 1
= 1 216
refl 118
law 2959
subst 2958 118 276 721 2960
= 2956 42
= 2797 304
spec 63 270 721
spec 2963 1 2964
refl 285
law 2966
subst 2962 284 275 2965 2967
subst 2957 276 118 2961 2968
mp 286 2954 2969
intro 2970
mp 2810 721 2971
intro 2972
gen 2973
mp 279 2953 2974
intro 2975
dne 2976
mp 289 2947 2977
intro 2978
intro 2979
gen 2980
gen 2981
gen 2982
gen 2983
mp 297 2940 2984
intro 2985
imp 227 80
all 2987
= 103 17
+ 222 17
= 223 2990
+ 1 118
+ 1 103
= 2992 2993
= 118 103
imp 2994 2995
+ 1 216
= 2997 13
= 216 5
imp 2998 2999
all 3000
spec 46 103 721
spec 3001 17 3002
spec 2996 222 3003
* 217 17
+ 3005 118
= 3006 1
= 493 1
* 217 1
+ 3009 103
+ 3005 103
= 3010 3011
= 8 103
imp 3013 80
all 3014
imp 3015 80
imp 3016 1394
imp 112 3017
spec 205 5 721
spec 3018 1 3019
= 349 217
imp 3021 80
all 3022
imp 3023 80
= 215 494
imp 3025 80
all 3026
imp 3027 80
* 217 5
+ 3029 103
= 3030 493
+ 3009 118
= 3032 493
imp 3033 195
imp 3031 3034
imp 3028 3035
= 1221 879
imp 3037 80
all 3038
imp 3039 80
+ 495 118
= 3041 366
* 494 1
+ 3043 216
= 3044 366
imp 3045 195
imp 3042 3046
imp 3040 3047
all 3048
= 2461 1245
imp 3050 80
all 3051
imp 3052 80
+ 880 216
= 3054 373
* 879 1
+ 3056 17
= 3057 373
imp 3058 195
imp 3055 3059
imp 3053 3060
all 3061
all 3062
= 215 2049
imp 3064 80
all 3065
imp 3066 80
+ 1246 103
= 3068 458
* 1245 1
+ 3070 17
= 3071 458
imp 3072 195
imp 3069 3073
imp 3067 3074
all 3075
all 3076
all 3077
= 223 514
= 226 514
imp 3080 195
imp 3079 3081
imp 221 3082
all 3083
all 3084
all 3085
all 3086
spec 235 216 721
spec 3087 118 3088
spec 3078 17 3089
spec 3063 103 3090
spec 3049 1 3091
spec 3036 5 3092
mp 3024 3093 721
mp 227 3094 721
mp 224 3095 721
mp 99 3020 3096
= 1221 494
imp 3098 80
all 3099
imp 3100 80
= 3006 493
= 3010 493
imp 3103 3016
imp 3102 3104
imp 3101 3105
= 2461 879
imp 3107 80
all 3108
imp 3109 80
+ 495 216
= 3111 366
+ 3043 118
= 3113 366
imp 3114 195
imp 3112 3115
imp 3110 3116
all 3117
+ 879 1
= 3119 1245
imp 3120 80
all 3121
imp 3122 80
+ 880 493
= 3124 373
imp 3125 3059
imp 3123 3126
all 3127
all 3128
spec 3078 103 3089
spec 3129 17 3130
spec 3118 5 3131
spec 3106 1 3132
mp 221 3133 721
mp 224 3134 721
mp 227 3135 721
mp 195 3097 3136
subst 1943 5 1 3137 1945
subst 753 1 5 3138 808
refl 2990
law 3140
subst 3012 5 1 3139 3141
= 1 3030
refl 226
law 3144
subst 3143 226 216 721 3145
subst 3008 226 2990 3142 3146
subst 3007 216 2990 3147 721
mp 2991 3004 3148
mp 2989 721 3149
intro 3150
gen 3151
mp 2988 721 3152
intro 3153
dne 3154
mp 37 721 3155
intro 3156
gen 3157
mp 246 721 3158
intro 3159
dne 3160
intro 3161
mp 259 721 721
intro 3163
intro 3164
mp 261 721 3165
intro 3166
dne 3167
mp 259 3162 3168
intro 3169
mp 254 721 721
intro 3171
intro 3172
mp 261 721 3173
intro 3174
dne 3175
mp 254 3170 3176
intro 3177
mp 262 3178 721
intro 3179
mp 247 721 721
intro 3181
intro 3182
mp 249 721 3183
intro 3184
dne 3185
mp 247 3180 3186
intro 3187
mp 241 721 721
intro 3189
intro 3190
mp 249 721 3191
intro 3192
dne 3193
mp 241 3188 3194
intro 3195
mp 250 3196 721
intro 3197
intro 3198
gen 3199
gen 3200
gen 3201
gen 3202
mp 268 2986 3203
intro 3204
s 3006
+ 3206 1
= 3207 3006
imp 3208 80
all 3209
imp 3210 80
spec 172 223 721
+ 3030 1
= 3213 3006
imp 3214 80
all 3215
imp 3216 80
= 3207 3030
imp 3218 80
all 3219
imp 3220 80
+ 2005 216
s 3222
+ 3223 1
* 494 17
+ 3225 118
= 3224 3226
imp 3227 80
all 3228
imp 3229 80
+ 3226 1
= 3231 5
imp 3232 80
all 3233
imp 3234 80
= 3224 5
imp 3236 80
all 3237
imp 3238 80
imp 3235 3239
imp 3230 3240
* 879 118
+ 3242 493
s 3243
+ 3244 1
= 3245 17
imp 3246 80
all 3247
imp 3248 80
= 3245 5
imp 3250 80
all 3251
imp 3252 80
imp 99 3253
imp 3249 3254
all 3255
s 223
spec 116 3257 721
spec 3256 226 3258
spec 3241 223 3259
+ 3005 217
+ 3261 1
= 3262 3030
imp 3263 80
all 3264
imp 3265 80
= 3207 3261
imp 3267 80
all 3268
imp 3269 80
+ 2005 494
= 3224 3271
imp 3272 80
all 3273
imp 3274 80
+ 3271 1
= 3276 5
imp 3277 80
all 3278
imp 3279 80
imp 3280 3239
imp 3275 3281
+ 222 214
spec 3256 3283 3258
spec 3282 226 3284
+ 3005 214
+ 3286 1
= 3287 3261
imp 3288 80
all 3289
imp 3290 80
= 3207 3286
imp 3292 80
all 3293
imp 3294 80
+ 2005 217
= 3224 3296
imp 3297 80
all 3298
imp 3299 80
+ 3296 1
= 3301 5
imp 3302 80
all 3303
imp 3304 80
imp 3305 3239
imp 3300 3306
+ 222 237
spec 3256 3308 3258
spec 3307 3283 3309
= 3257 3308
= 3206 1
imp 3312 3239
spec 101 3257 721
spec 3313 3308 3314
= 1 3286
addS 222 103
law 3317
refl 3308
law 3319
subst 3316 3308 3257 3318 3320
mp 3311 3315 3321
mp 3295 3310 3322
+ 3005 1
= 3324 3005
imp 3325 80
all 3326
imp 3327 80
+ 2005 1
= 3329 2005
imp 3330 80
all 3331
imp 3332 80
= 1221 5
imp 3334 80
all 3335
imp 3336 80
+ 2005 5
= 3301 3338
imp 3339 80
all 3340
imp 3341 80
imp 3337 3342
imp 3333 3343
+ 3242 1
= 3345 3242
imp 3346 80
all 3347
imp 3348 80
+ 3242 17
+ 3350 1
+ 3242 5
= 3351 3352
imp 3353 80
all 3354
imp 3355 80
imp 99 3356
imp 3349 3357
all 3358
* 1245 216
+ 3360 1
= 3361 103
imp 3362 80
all 3363
imp 3364 80
+ 3360 17
+ 3366 1
= 3367 126
imp 3368 80
all 3369
imp 3370 80
imp 99 3371
imp 3365 3372
all 3373
all 3374
spec 135 222 721
spec 3375 222 3376
spec 3359 237 3377
spec 3344 214 3378
spec 83 222 721
mp 3328 3379 3380
mp 221 3381 721
mp 3291 3323 3382
mp 3270 3285 3383
+ 3029 1
= 3385 3030
imp 3386 80
all 3387
imp 3388 80
= 3262 3029
imp 3390 80
all 3391
imp 3392 80
= 3276 3225
imp 3394 80
all 3395
imp 3396 80
+ 3225 1
= 3398 5
imp 3399 80
all 3400
imp 3401 80
imp 3402 3280
imp 3397 3403
+ 3242 879
+ 3405 1
= 3406 17
imp 3407 80
all 3408
imp 3409 80
= 3406 5
imp 3411 80
all 3412
imp 3413 80
imp 99 3414
imp 3410 3415
all 3416
spec 116 3283 721
spec 3417 225 3418
spec 3404 226 3419
* 217 159
+ 3421 1
= 3422 3029
imp 3423 80
all 3424
imp 3425 80
= 3262 3421
imp 3427 80
all 3428
imp 3429 80
* 494 237
= 3276 3431
imp 3432 80
all 3433
imp 3434 80
+ 3431 1
= 3436 5
imp 3437 80
all 3438
imp 3439 80
imp 3440 3280
imp 3435 3441
* 214 6
spec 3417 3443 3418
spec 3442 225 3444
= 3283 3443
= 3261 1
imp 3447 3280
spec 101 3283 721
spec 3448 3443 3449
= 1 3421
mulS 214 5
law 3452
refl 3443
law 3454
subst 3451 3443 3283 3453 3455
mp 3446 3450 3456
mp 3430 3445 3457
= 1221 217
imp 3459 80
all 3460
imp 3461 80
= 2461 494
imp 3463 80
all 3464
imp 3465 80
= 3436 495
imp 3467 80
all 3468
imp 3469 80
imp 736 3470
imp 3466 3471
= 3119 879
imp 3473 80
all 3474
imp 3475 80
* 879 17
+ 3477 1
= 3478 880
imp 3479 80
all 3480
imp 3481 80
imp 99 3482
imp 3476 3483
all 3484
+ 1245 1
= 3486 103
imp 3487 80
all 3488
imp 3489 80
* 1245 17
+ 3491 1
= 3492 139
imp 3493 80
all 3494
imp 3495 80
imp 99 3496
imp 3490 3497
all 3498
all 3499
spec 148 214 721
spec 3500 214 3501
spec 3485 6 3502
spec 3472 1 3503
spec 83 214 721
mp 3462 3504 3505
mp 177 3506 721
mp 3426 3458 3507
mp 3393 3420 3508
= 226 226
spec 3387 17 721
mp 3510 3511 3145
intro 3512
mp 3389 3509 3513
mp 3266 3384 3514
mp 3221 3260 3515
= 226 223
= 3030 1
imp 3518 3235
spec 101 226 721
spec 3519 223 3520
= 1 3006
refl 223
law 3523
subst 3522 223 216 721 3524
subst 3518 216 223 3525 721
mp 3517 3521 3526
mp 3217 3516 3527
mp 3211 3212 3528
intro 3529
imp 195 80
spec 212 1 721
spec 211 5 3532
mp 3531 3533 721
mp 177 3530 3534
intro 3535
dne 3536
intro 3537
intro 3538
intro 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
gen 3545
mp 236 3205 3546
intro 3547
imp 753 80
spec 200 5 1329
imp 112 80
imp 3551 3016
spec 197 5 721
spec 3552 1 3553
mp 191 3554 721
mp 195 3550 3555
imp 1394 112
spec 101 5 721
spec 3557 1 3558
subst 753 1 5 721 808
mp 95 3559 3560
mp 99 721 3561
intro 3562
mp 3549 3556 3563
intro 3564
gen 3565
gen 3566
mp 213 3548 3567
intro 3568
= 160 17
imp 3570 80
all 3571
imp 3572 80
spec 172 5 721
spec 1902 1 1903
spec 738 5 3575
imp 1394 80
imp 3577 736
imp 112 3578
spec 201 5 721
spec 3579 1 3580
mp 99 3581 721
mp 178 3582 721
mp 177 3576 3583
mp 195 3584 721
mp 3573 3574 3585
intro 3586
dne 3587
intro 3588
intro 3589
gen 3590
gen 3591
mp 206 3569 3592
intro 3593
spec 189 1 721
mp 183 3595 721
= 215 103
imp 3597 80
all 3598
imp 3599 80
spec 3598 1 721
+ 214 5
= 3602 1
= 1 124
refl 126
law 3605
subst 3604 126 17 721 3606
subst 1483 17 126 3607 1485
= 3602 119
subst 1943 5 184 721 1945
+ 51 2993
+ 103 184
+ 118 6
= 1 3613
= 3613 1
+ 103 602
+ 118 1852
= 3617 1
+ 51 104
+ 51 1795
= 3620 602
= 119 2992
spec 15 103 721
spec 3622 1 3623
refl 3619
law 3625
subst 3621 104 2993 3624 3626
+ 118 602
+ 51 119
= 3628 3629
+ 216 8
+ 5 1538
= 3631 3632
all 3633
spec 34 103 721
spec 3634 51 3635
spec 3630 1 3636
subst 3618 3619 3611 3627 3637
= 3613 119
refl 3612
law 3640
subst 3639 184 602 1931 3641
subst 3615 3616 3611 3638 3642
subst 3614 3612 3611 3643 3641
+ 51 103
+ 3645 1
+ 51 118
+ 3647 5
= 3648 1
+ 3647 1
= 3650 3629
+ 1852 1
+ 51 8
= 3652 3653
all 3654
spec 23 51 721
spec 3655 103 3656
spec 3651 1 3657
subst 3649 3619 3611 3627 3658
= 3602 13
= 214 1
spec 3622 51 3623
= 1 1831
= 1831 1
+ 103 0
s 3665
+ 118 0
s 3667
= 3668 184
add0 103
law 3670
refl 3666
law 3672
subst 3669 3665 103 3671 3673
addS 103 0
law 3675
subst 3664 3666 237 3674 3676
refl 1818
law 3678
subst 3663 1818 237 3677 3679
subst 3661 1818 3645 3662 3680
refl 349
law 3682
subst 3660 237 3645 3681 3683
subst 3603 3646 3611 3659 3684
subst 3603 3611 3612 3644 3685
subst 3609 184 5 3610 3686
subst 3603 126 17 3608 3687
mp 729 3601 3688
intro 3689
mp 3600 721 3690
intro 3691
gen 3692
mp 187 3596 3693
intro 3694
dne 3695
mp 732 721 3696
intro 3697
= 103 104
= 1 3665
add0 17
law 3701
refl 1861
law 3703
subst 3700 1861 17 3702 3704
subst 3699 0 1 1777 3705
subst 2692 25 5 721 3706
mp 37 721 3707
intro 3708
dne 3709
mp 732 721 3710
intro 3711
mp 183 3698 3712
intro 3713
dne 3714
mp 732 721 3715
intro 3716
gen 3717
mp 98 721 3718
intro 3719
dne 3720
intro 3721
intro 3722
gen 3723
gen 3724
mp 202 3594 3725
intro 3726
imp 177 80
= 8 159
imp 3729 80
all 3730
imp 3731 80
imp 3728 3732
all 3733
imp 197 3734
all 3735
imp 88 80
= 8 0
imp 3738 80
all 3739
imp 3740 80
imp 3737 3741
all 3742
ind 197
mp 88 721 744
intro 3745
dne 3746
intro 3747
gen 3748
mp 3743 3744 3749
= 25 237
imp 3751 80
all 3752
imp 3753 80
= 8 214
imp 3755 80
all 3756
imp 3757 80
spec 166 1 721
spec 165 17 3759
= 119 5
imp 3761 80
all 3762
imp 3763 80
imp 3764 80
= 8 118
imp 3766 80
all 3767
imp 3768 80
imp 3765 3769
spec 3770 1 721
= 215 6
imp 3772 80
all 3773
imp 3774 80
imp 3764 3775
spec 166 17 721
spec 3776 1 3777
mp 112 3778 721
subst 1899 184 5 3610 3779
mp 732 721 3780
intro 3781
mp 3551 3771 3782
mp 3016 3760 3783
subst 3758 184 5 3610 3784
mp 3754 721 3785
intro 3786
gen 3787
mp 187 3596 3788
intro 3789
dne 3790
mp 3732 721 3791
intro 3792
= 8 237
imp 3794 80
all 3795
imp 3796 80
spec 88 6 721
subst 3797 0 1 1777 3798
mp 3732 721 3799
intro 3800
mp 183 3793 3801
intro 3802
dne 3803
intro 3804
gen 3805
intro 3806
gen 3807
mp 3736 3750 3808
mp 198 3727 3809
intro 3810
= 184 0
imp 3812 80
= 6 184
imp 3814 80
all 3815
imp 3816 80
imp 3813 3817
imp 189 3818
all 3819
= 0 0
imp 3821 80
= 0 184
imp 3823 80
all 3824
imp 3825 80
imp 3822 3826
ind 189
mp 3821 721 1676
intro 3829
dne 3830
intro 3831
mp 3827 3828 3832
= 184 184
spec 3815 1 721
refl 184
law 3836
mp 3834 3835 3837
intro 3838
intro 3839
intro 3840
gen 3841
mp 3820 3833 3842
mp 190 3811 3843
intro 3844
mp 177 3576 721
spec 101 1 721
spec 100 5 3847
subst 1943 5 1 721 1945
mp 753 3848 3849
mp 195 3846 3850
mp 3573 3574 3851
intro 3852
intro 3853
gen 3854
gen 3855
mp 181 3845 3856
intro 3857
nz 1
law 3859
+ 5 184
= 3861 1859
+ 1 6
= 3863 1919
= 6 0
imp 3864 3865
+ 1 159
= 3867 13
= 159 5
imp 3868 3869
all 3870
spec 46 184 721
spec 3871 0 3872
spec 3866 5 3873
+ 17 6
= 3875 1
+ 159 5
= 3877 1
= 1 1861
refl 1859
law 3880
subst 3879 1859 5 1865 3881
subst 3878 5 1859 3882 721
+ 51 13
= 1 3877
+ 51 17
+ 3886 5
= 3887 1
+ 51 18
= 3889 602
spec 1855 1 1856
refl 3653
law 3892
subst 3890 8 13 3891 3893
+ 3886 1
+ 51 25
= 3895 3896
spec 3655 5 3656
spec 3897 1 3898
subst 3888 3653 3884 3894 3899
= 3877 13
refl 7
law 3902
subst 3901 6 1852 1875 3903
subst 3878 3652 3884 3900 3904
subst 3885 7 3884 3905 3903
+ 5 602
+ 17 1852
= 3908 1
+ 17 602
= 3910 3896
+ 103 8
+ 5 104
= 3912 3913
all 3914
spec 34 5 721
spec 3915 51 3916
spec 3911 1 3917
subst 3909 3653 3884 3894 3918
= 3875 25
refl 3861
law 3921
subst 3920 184 602 1931 3922
subst 3876 3907 3884 3919 3923
subst 3876 3884 7 3906 3924
subst 3876 7 1859 3883 3925
mp 3862 3874 3926
mp 3812 3860 3927
mp 80 721 3928
intro 3929
gen 3930
mp 170 721 3931
intro 3932
dne 3933
intro 3934
gen 3935
mp 173 3858 3936
intro 3937
spec 1887 1 721
+ 237 5
= 3940 184
= 1 126
refl 25
law 3943
subst 3942 25 5 721 3944
subst 1943 5 25 3945 1945
= 3940 1
+ 51 42
s 25
s 126
= 1 3950
= 3950 1
+ 42 51
+ 5 103
+ 3954 51
= 3955 1
+ 1 3886
= 3907 3653
spec 34 1 721
spec 33 51 3959
spec 3958 17 3960
+ 1 1788
+ 5 1818
= 3963 8
= 104 2993
spec 15 17 721
spec 3965 51 3966
refl 3962
law 3968
subst 3964 1788 3886 3967 3969
+ 3954 1
= 3971 3913
spec 23 1 721
spec 22 17 3973
spec 3972 51 3974
subst 3956 3962 3957 3970 3975
subst 3956 3957 3948 3961 3976
s 42
= 1 3955
+ 42 0
s 3980
+ 3954 0
s 3982
= 3983 184
add0 42
law 3985
refl 3981
law 3987
subst 3984 3980 42 3986 3988
addS 42 0
law 3990
subst 3956 3981 3978 3989 3991
refl 3953
law 3993
subst 3979 3953 3978 3992 3994
= 3950 184
spec 3965 1 3966
refl 3949
law 3998
subst 3996 25 42 3997 3999
subst 3952 3978 3953 3995 4000
subst 3952 3953 3948 3977 4001
subst 3951 3949 3948 4002 3999
+ 3645 5
= 4004 1
+ 51 126
= 4006 602
refl 3896
law 4008
subst 4007 25 42 3997 4009
= 3646 3619
spec 3655 17 3656
spec 4011 1 4012
subst 4005 3896 3948 4010 4013
= 3940 13
= 237 1
= 1 1818
= 1818 1
= 3666 184
refl 1862
law 4020
subst 4019 1861 17 3702 4021
addS 17 0
law 4023
subst 4018 1862 159 4022 4024
refl 1788
law 4026
subst 4017 1788 159 4025 4027
subst 4016 1788 3886 3967 4028
refl 160
law 4030
subst 4015 159 3886 4029 4031
subst 3947 3895 3948 4014 4032
subst 3947 3948 3949 4003 4033
subst 3941 25 5 3946 4034
mp 161 3939 4035
intro 4036
mp 1889 721 4037
intro 4038
gen 4039
mp 98 721 4040
intro 4041
dne 4042
intro 4043
gen 4044
gen 4045
mp 167 3938 4046
intro 4047
spec 121 1 721
+ 104 5
= 4050 18
= 1796 104
= 1795 103
imp 4052 4053
+ 216 17
+ 4055 1
= 4056 8
= 4055 5
imp 4057 4058
all 4059
spec 40 104 721
spec 4060 17 4061
spec 4054 5 4062
+ 1795 17
= 4064 1
+ 1 3954
+ 124 5
= 1 4067
= 4067 1
+ 17 118
+ 4070 5
= 4071 1
+ 5 2993
spec 3915 1 3916
spec 32 103 4074
+ 17 1795
= 4076 25
refl 3913
law 4078
subst 4077 104 2993 3624 4079
+ 4070 1
+ 17 119
= 4081 4082
= 150 3912
all 4084
spec 23 5 721
spec 4085 103 4086
spec 4083 1 4087
subst 4072 3913 4073 4080 4088
subst 4072 4073 4066 4075 4089
= 4067 13
spec 3622 5 3623
refl 150
law 4093
subst 4091 126 3954 4092 4094
subst 4069 3971 4066 4090 4095
subst 4068 150 4066 4096 4094
+ 2993 5
+ 5 118
+ 4099 17
= 4100 1
+ 1 126
+ 5 124
= 4103 8
refl 4102
law 4105
subst 4104 126 3954 4092 4106
+ 4099 1
+ 5 119
= 4108 4109
spec 22 103 3973
spec 4110 5 4111
subst 4101 4102 4066 4107 4112
= 4064 42
refl 4050
law 4115
subst 4114 104 2993 3624 4116
subst 4065 4098 4066 4113 4117
subst 4065 4066 150 4097 4118
subst 4065 150 18 721 4119
mp 4051 4063 4120
mp 105 4049 4121
intro 4122
mp 123 721 4123
intro 4124
gen 4125
mp 153 721 4126
intro 4127
dne 4128
intro 4129
gen 4130
gen 4131
gen 4132
mp 158 4048 4133
intro 4134
* 216 103
+ 4136 1
= 4137 137
imp 4138 80
all 4139
imp 4140 80
* 493 118
+ 4142 1
= 4143 4136
imp 4144 80
all 4145
imp 4146 80
* 5 103
* 118 1
+ 4148 4149
+ 4136 4150
= 4151 137
spec 4145 4150 721
* 17 118
+ 4154 61
+ 4142 4155
* 1 103
= 4156 4157
+ 216 5
+ 493 17
= 1 4160
refl 4159
law 4162
subst 4161 4159 118 721 4163
subst 2958 118 4159 4164 2960
* 4160 5
+ 4154 4166
+ 4142 4167
* 4160 1
= 4168 4169
= 1 1795
refl 104
law 4172
subst 4171 104 17 721 4173
subst 1483 17 104 4174 1485
= 4168 1
* 1 216
* 103 216
+ 4148 4178
+ 4177 4179
+ 61 4180
* 4159 104
* 4160 1795
= 1 4183
= 4183 1
+ 5 216
* 4186 2993
+ 17 493
* 4188 4099
= 4189 1
+ 61 4148
+ 4177 4178
+ 4191 4192
* 5 17
+ 4194 4154
* 5 493
* 118 493
+ 4196 4197
+ 4195 4198
= 4199 1
+ 4148 4192
+ 61 4201
+ 4154 4198
+ 4194 4203
+ 4194 1
= 4204 4205
+ 4196 1
+ 4154 4207
+ 4154 1
+ 4196 4209
= 4208 4210
+ 4178 8
+ 4178 1
+ 5 4213
= 4212 4214
all 4215
spec 34 4148 721
spec 4216 4177 4217
spec 4211 4178 4218
refl 4202
law 4220
subst 4206 4201 4180 4219 4221
+ 4195 1
+ 4194 4209
= 4223 4224
* 17 103
+ 4226 5
+ 4227 1
+ 4226 8
= 4228 4229
all 4230
spec 23 61 721
spec 4231 4148 4232
spec 4225 4192 4233
subst 4200 4202 4181 4222 4234
* 5 2993
* 216 2993
+ 4236 4237
* 17 4099
* 493 4099
+ 4239 4240
= 4241 1
+ 4191 4237
+ 4195 4240
= 4244 4223
= 4240 1
* 216 1
+ 4247 4136
* 493 5
+ 4249 4142
= 4250 1
+ 4177 4136
+ 4196 4142
= 4253 4207
* 493 1
* 1 493
= 4255 4256
spec 63 216 721
spec 4257 103 4258
refl 4252
law 4260
subst 4254 4136 4178 4259 4261
+ 1 4142
= 4250 4263
spec 4257 1 4258
refl 4248
law 4266
subst 4264 4247 4177 4265 4267
subst 4251 4252 4192 4262 4268
* 493 8
+ 4249 4255
= 4270 4271
* 366 8
* 366 5
* 366 1
+ 4274 4275
= 4273 4276
all 4277
spec 71 216 721
spec 4278 1 4279
spec 4272 103 4280
subst 4246 4248 4192 4269 4281
refl 4243
law 4283
subst 4245 4237 4192 4282 4284
+ 1 4240
= 4241 4286
= 4239 1
+ 56 4148
+ 66 4154
+ 1 4154
= 4290 4291
* 1 17
= 67 4293
spec 63 5 721
spec 4294 1 4295
refl 4289
law 4297
subst 4292 56 61 4296 4298
* 103 8
+ 139 1313
= 4300 4301
all 4302
spec 71 5 721
spec 4303 1 4304
spec 69 103 4305
subst 4288 4289 4191 4299 4306
refl 4238
law 4308
subst 4287 4236 4191 4307 4309
subst 4242 4243 4193 4285 4310
* 4188 1
+ 67 4255
= 4312 4313
* 126 1
+ 1313 56
= 4315 4316
all 4317
spec 77 5 721
spec 4318 216 4319
spec 4314 2993 4320
subst 4190 4238 4193 4311 4321
subst 4190 4193 4181 4235 4322
* 4186 104
* 4188 1795
= 4325 4312
refl 4324
law 4327
subst 4326 104 2993 3624 4328
* 1 1795
= 4183 4330
+ 1 493
= 1547 4332
spec 15 216 721
spec 4333 5 4334
refl 4182
law 4336
subst 4331 4159 4186 4335 4337
subst 4185 4324 4187 4329 4338
subst 4185 4187 4181 4323 4339
subst 4184 4182 4181 4340 4337
+ 4177 4148
+ 61 4342
+ 4178 4343
+ 4196 4154
+ 4194 4345
+ 4197 4346
= 4347 1
+ 4178 4342
+ 61 4349
+ 4197 4345
+ 4194 4351
= 4352 4205
= 4351 1
+ 4178 4148
+ 4177 4355
+ 4197 4154
+ 4196 4357
= 4358 4207
+ 4197 1
+ 1 4197
= 4360 4361
spec 15 4178 721
spec 4362 4148 4363
refl 4356
law 4365
subst 4359 4355 4179 4364 4366
+ 4197 4207
+ 4196 4360
= 4368 4369
* 216 366
+ 4371 8
+ 4371 1
+ 5 4373
= 4372 4374
all 4375
spec 34 4178 721
spec 4376 4177 4377
spec 4370 4148 4378
subst 4354 4356 4180 4367 4379
refl 4350
law 4381
subst 4353 4349 4180 4380 4382
+ 4197 4205
+ 4194 4360
= 4384 4385
spec 4376 61 4377
spec 4386 4342 4387
subst 4348 4350 4181 4383 4388
* 4159 1
+ 4148 4390
+ 4178 4391
+ 4197 4167
= 4393 4360
= 4167 1
+ 61 4177
+ 4148 4396
+ 4194 4196
+ 4154 4398
= 4399 1
+ 4148 4177
+ 61 4401
+ 4154 4196
+ 4194 4403
= 4404 4205
= 4209 4291
spec 15 4148 721
spec 4406 4177 4407
refl 4402
law 4409
subst 4405 4401 4342 4408 4410
+ 4154 4205
= 4412 4224
spec 4216 61 4217
spec 4413 4177 4414
subst 4400 4402 4343 4411 4415
= 4167 4209
= 4166 1
* 4186 1
* 4188 5
= 4420 1
+ 56 4247
+ 66 4249
= 4423 1
+ 61 4247
+ 4194 4249
= 4426 4205
refl 4425
law 4428
subst 4427 4247 4177 4265 4429
+ 1 4249
= 4423 4431
refl 4422
law 4433
subst 4432 56 61 4296 4434
subst 4424 4425 4396 4430 4435
spec 4314 1 4320
subst 4421 4422 4396 4436 4437
= 4166 61
refl 4390
law 4440
subst 4439 4159 4186 4335 4441
subst 4418 4419 4396 4438 4442
refl 4391
law 4444
subst 4417 4390 4396 4443 4445
subst 4395 4397 4343 4416 4446
refl 4392
law 4448
subst 4394 4391 4343 4447 4449
+ 1 4167
= 4168 4451
+ 4136 4391
refl 4453
law 4454
subst 4452 4136 4178 4259 4455
subst 4176 4392 4344 4450 4456
subst 4176 4344 4181 4389 4457
subst 4176 4181 4182 4341 4458
subst 4170 104 17 4175 4459
subst 4158 4159 118 4165 4460
mp 4152 4153 4461
intro 4462
mp 4147 721 4463
intro 4464
gen 4465
mp 107 721 4466
intro 4467
dne 4468
mp 4141 721 4469
intro 4470
gen 4471
mp 122 721 4472
intro 4473
dne 4474
intro 4475
intro 4476
gen 4477
gen 4478
gen 4479
gen 4480
mp 149 4135 4481
intro 4482
+ 216 103
+ 4484 1
= 4485 124
imp 4486 80
all 4487
imp 4488 80
+ 493 118
+ 4490 1
= 4491 4484
imp 4492 80
all 4493
imp 4494 80
+ 4484 8
= 4496 124
spec 4493 8 721
+ 4490 18
= 4499 2993
+ 4160 1
= 4499 4501
= 4499 1
+ 103 216
+ 5 4504
+ 1 4505
+ 4159 104
+ 4160 1795
= 1 4508
= 4508 1
+ 4186 2993
+ 4188 4099
= 4512 1
+ 1 4504
+ 5 4514
spec 32 4504 4074
+ 216 2993
+ 5 4517
+ 493 4099
+ 17 4519
= 4520 25
= 4519 1
+ 1 4484
+ 5 4490
= 4524 8
spec 4333 103 4334
refl 4523
law 4527
subst 4525 4484 4504 4526 4528
+ 493 8
+ 5 1547
= 4530 4531
+ 366 8
+ 5 2415
= 4533 4534
all 4535
spec 34 216 721
spec 4536 1 4537
spec 4532 103 4538
subst 4522 4523 4514 4529 4539
refl 4518
law 4541
subst 4521 4517 4514 4540 4542
+ 4188 1
+ 17 1547
= 4544 4545
spec 4085 216 4086
spec 4546 2993 4547
subst 4513 4518 4515 4543 4548
subst 4513 4515 4506 4516 4549
+ 4186 104
+ 4188 1795
= 4552 4544
refl 4551
law 4554
subst 4553 104 2993 3624 4555
+ 1 1795
= 4508 4557
refl 4507
law 4559
subst 4558 4159 4186 4335 4560
subst 4510 4551 4511 4556 4561
subst 4510 4511 4506 4550 4562
subst 4509 4507 4506 4563 4560
+ 4504 13
+ 118 493
+ 5 17
+ 4566 4567
= 4568 1
+ 1 4186
+ 103 4570
+ 5 4188
+ 118 4572
= 4573 1
+ 103 4186
+ 1 4575
+ 118 4188
+ 5 4577
= 4578 8
+ 118 25
= 4580 4082
spec 3634 5 3635
spec 4581 216 4582
refl 4576
law 4584
subst 4579 4575 4505 4583 4585
+ 118 8
= 4587 4109
spec 3634 1 3635
spec 4588 4186 4589
subst 4574 4576 4506 4586 4590
+ 216 13
+ 103 4592
+ 493 4567
+ 118 4594
= 4595 119
= 4594 1
+ 1 4159
+ 5 4160
= 4599 8
refl 4598
law 4601
subst 4600 4159 4186 4335 4602
spec 4532 5 4538
subst 4597 4598 4570 4603 4604
refl 4593
law 4606
subst 4596 4592 4570 4605 4607
+ 4566 1
+ 118 1547
= 4609 4610
+ 4159 1
= 4612 3631
all 4613
spec 23 103 721
spec 4614 216 4615
spec 4611 13 4616
subst 4569 4593 4571 4608 4617
subst 4569 4571 4506 4591 4618
+ 4504 8
+ 4566 18
= 4621 4609
refl 4620
law 4623
subst 4622 8 13 3891 4624
+ 1 18
= 4499 4626
refl 4496
law 4628
subst 4627 4484 4504 4526 4629
subst 4503 4620 4565 4625 4630
subst 4503 4565 4506 4619 4631
subst 4503 4506 4507 4564 4632
subst 4502 104 17 4175 4633
subst 4500 4159 118 4165 4634
mp 4497 4498 4635
intro 4636
mp 4495 721 4637
intro 4638
gen 4639
mp 107 721 4640
intro 4641
dne 4642
mp 4489 721 4643
intro 4644
gen 4645
mp 122 721 4646
intro 4647
dne 4648
intro 4649
intro 4650
gen 4651
gen 4652
gen 4653
gen 4654
mp 136 4483 4655
intro 4656
= 1538 103
imp 4658 80
all 4659
imp 4660 80
= 4587 17
spec 4659 8 721
+ 216 18
= 4664 1
= 4664 13
= 1 4055
refl 1795
law 4668
subst 4667 1795 103 721 4669
refl 103
law 4671
subst 1193 103 1795 4670 4672
+ 1 4099
+ 4055 5
= 1 4675
= 4675 1
+ 17 216
+ 4678 5
= 4679 1
+ 5 2992
spec 32 118 4074
+ 17 4159
= 4683 25
= 1538 2997
spec 15 118 721
spec 4685 1 4686
refl 4109
law 4688
subst 4684 119 2992 4687 4689
+ 4678 1
+ 17 1538
= 4691 4692
spec 4085 118 4086
spec 4693 1 4694
subst 4680 4109 4681 4690 4695
subst 4680 4681 4674 4682 4696
= 4675 13
spec 4685 5 4686
refl 1796
law 4700
subst 4698 1795 4099 4699 4701
subst 4677 4108 4674 4697 4702
subst 4676 1796 4674 4703 4701
+ 118 13
+ 216 4567
= 4706 1
+ 5 4055
= 4708 8
refl 4557
law 4710
subst 4709 1795 4099 4699 4711
all 4532
spec 34 118 721
spec 4713 1 4714
spec 3633 5 4715
subst 4707 4557 4674 4712 4716
= 4664 1538
refl 4587
law 4719
subst 4718 8 13 3891 4720
subst 4665 4705 4674 4717 4721
subst 4665 4674 1796 4704 4722
subst 4666 1795 103 4673 4723
subst 4665 104 17 4175 4724
mp 4662 4663 4725
intro 4726
mp 4661 721 4727
intro 4728
gen 4729
mp 107 721 4730
intro 4731
dne 4732
mp 1804 721 4733
intro 4734
gen 4735
mp 107 721 4736
intro 4737
dne 4738
intro 4739
intro 4740
gen 4741
gen 4742
gen 4743
mp 117 4657 4744
intro 4745
= 1859 1
spec 97 0 721
= 1861 1
subst 4749 5 1 721 1865
mp 4747 4748 4750
intro 4751
intro 4752
gen 4753
gen 4754
mp 102 4746 4755
intro 4756
= 1830 184
spec 91 51 721
= 1 6
subst 4760 184 602 1931 3837
subst 1918 602 184 4761 1914
mp 4758 4759 4762
intro 4763
gen 4764
mp 94 4757 4765
intro 4766
spec 86 1 721
spec 3 1 721
mp 3 4768 4769
intro 4770
gen 4771
mp 89 4767 4772
intro 4773
= 1919 1
spec 81 0 721
mp 4775 4776 1923
intro 4777
gen 4778
mp 84 4774 4779
intro 4780
+ 103 17
* 4782 5
= 4783 1
* 1 18
* 5 4782
= 4786 1
+ 4293 61
+ 4148 4194
= 4789 1
+ 67 61
+ 139 4194
+ 139 1
= 4792 4793
spec 63 1 721
spec 62 5 4795
refl 4791
law 4797
subst 4794 61 56 4796 4798
+ 1 4194
= 4789 4800
spec 62 17 4795
refl 4788
law 4803
subst 4801 4293 67 4802 4804
subst 4790 4791 74 4799 4805
* 5 104
+ 4148 56
= 4807 4808
spec 71 1 721
spec 70 17 4810
spec 4809 5 4811
subst 4787 4788 74 4806 4812
* 4782 1
* 1 4782
= 4814 4815
spec 63 18 721
spec 4816 1 4817
subst 4784 4785 74 4813 4818
gen 4819
gen 4820
gen 4821
mp 78 4781 4822
intro 4823
* 17 3861
* 17 184
+ 66 4826
= 4825 4827
imp 69 4828
all 4829
* 5 1919
* 5 0
+ 56 4832
= 4831 4833
ind 69
* 17 1859
= 4836 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4840 4841
* 17 0
= 1 4843
refl 4832
law 4845
subst 4844 4832 0 1779 4846
refl 4839
law 4848
subst 4842 0 4832 4847 4849
= 1 4840
add0 56
law 4852
subst 4851 4839 56 4853 4849
subst 4838 4839 4833 4850 4854
= 4836 67
refl 4831
law 4857
subst 4856 1919 1 1923 4858
subst 4837 56 4833 4855 4859
mp 4834 4835 4860
* 103 3875
= 4862 1
* 17 9
s 18
* 103 4865
= 4866 1
+ 65 17
* 103 18
+ 4869 103
= 4870 1
+ 68 17
* 103 17
+ 4873 139
+ 4874 103
= 4875 1
+ 67 17
+ 66 4877
+ 139 103
+ 4873 4879
+ 4873 1
= 4880 4881
* 103 6
= 1 4883
mulS 17 1
law 4885
refl 4826
law 4887
subst 4884 4826 4877 4886 4888
refl 4878
law 4890
subst 4882 4877 4826 4889 4891
+ 4874 1
+ 4873 4793
= 4893 4894
* 118 103
+ 4896 5
+ 4897 1
+ 4896 8
= 4898 4899
all 4900
spec 23 66 721
spec 4901 67 4902
spec 4895 17 4903
subst 4876 4878 4827 4892 4904
= 4870 2993
refl 4868
law 4907
subst 4906 65 68 721 4908
subst 4871 4872 4827 4905 4909
mulS 17 8
law 4911
subst 4867 4868 4827 4910 4912
= 4862 1313
addS 5 1
law 4915
refl 4825
law 4917
subst 4914 3861 9 4916 4918
subst 4863 4864 4827 4913 4919
intro 4920
gen 4921
mp 4830 4861 4922
gen 4923
gen 4924
mp 72 4824 4925
intro 4926
* 5 184
* 184 5
= 4928 4929
imp 62 4930
all 4931
* 1 0
= 4933 48
ind 62
= 4832 1
* 0 5
= 1 4937
refl 48
law 4939
subst 4938 48 0 1947 4940
mul0 1
law 4942
subst 4936 0 48 4941 4943
mp 4934 4935 4944
* 17 6
= 4946 1
+ 56 5
+ 66 17
= 4949 1
+ 61 5
* 6 17
= 1 4952
spec 59 1 721
spec 58 5 4954
refl 4929
law 4956
subst 4953 4929 4951 4955 4957
= 4949 42
refl 4948
law 4960
subst 4959 56 61 721 4961
subst 4950 4951 4929 4958 4962
mulS 5 1
law 4964
subst 4947 4948 4929 4963 4965
intro 4966
gen 4967
mp 4932 4945 4968
gen 4969
mp 64 4927 4970
intro 4971
* 6 184
+ 4928 184
= 4973 4974
imp 58 4975
all 4976
* 184 0
+ 4933 0
= 4978 4979
ind 58
* 6 0
= 4982 1
+ 4832 0
= 1 4984
add0 4933
law 4986
refl 4979
law 4988
subst 4985 4979 4933 4987 4989
= 1 4832
refl 4933
law 4992
subst 4991 4933 0 4943 4993
subst 1646 4933 4979 4990 4994
mul0 184
law 4996
subst 4983 0 4979 4995 4997
mp 4980 4981 4998
* 159 6
= 5000 1
+ 55 6
* 159 5
+ 5003 159
= 5004 1
+ 57 6
+ 66 5
+ 5007 159
= 5008 1
+ 57 5
s 5010
+ 5007 17
s 5012
= 5013 1
+ 4948 1
s 5015
+ 4949 5
s 5017
= 5018 1
+ 4948 184
+ 4949 6
= 5021 3863
= 1 4946
refl 4928
law 5024
subst 5023 4928 4948 4965 5025
refl 5020
law 5027
subst 5022 4948 4928 5026 5028
= 1 5021
addS 4948 1
law 5031
subst 5030 5020 5016 5032 5028
subst 5019 5020 4974 5029 5033
= 5013 184
+ 5007 1
+ 4841 5
= 5036 5037
+ 4873 5
+ 5039 1
+ 4881 5
= 5040 5041
all 5042
spec 29 56 721
spec 5043 1 5044
spec 5038 5 5045
refl 5011
law 5047
subst 5035 5010 5015 5046 5048
subst 5014 5016 4974 5034 5049
addS 57 5
law 5051
subst 5009 5011 4974 5050 5052
= 5004 3867
refl 5002
law 5055
subst 5054 55 57 721 5056
subst 5005 5006 4974 5053 5057
mulS 6 1
law 5059
subst 5001 5002 4974 5058 5060
intro 5061
gen 5062
mp 4977 4999 5063
gen 5064
mp 60 4972 5065
intro 5066
* 51 184
= 5068 184
imp 53 5069
all 5070
* 51 0
= 5072 0
ind 53
mul0 51
law 5075
mp 5073 5074 5076
* 51 6
= 5078 1
+ 52 51
+ 334 51
= 5081 1
+ 52 0
s 5083
+ 334 0
s 5085
= 5086 1
s 52
= 335 184
refl 5088
law 5090
subst 5089 52 1 721 5091
= 5086 184
add0 52
law 5094
refl 5084
law 5096
subst 5093 5083 52 5095 5097
subst 5087 5088 184 5092 5098
addS 52 0
law 5100
subst 5082 5084 184 5099 5101
mulS 51 1
law 5103
subst 5079 5080 184 5102 5104
intro 5105
gen 5106
mp 5071 5077 5107
mp 54 5067 5108
intro 5109
* 0 184
= 5111 0
imp 49 5112
all 5113
* 0 0
= 5115 0
ind 49
mul0 0
law 5118
mp 5116 5117 5119
* 0 6
= 5121 1
+ 48 0
+ 4937 0
= 5124 1
add0 48
law 5126
subst 5125 48 0 721 5127
mulS 0 1
law 5129
subst 5122 5123 0 5128 5130
intro 5131
gen 5132
mp 5114 5120 5133
mp 50 5110 5134
intro 5135
= 104 25
imp 5137 2989
= 119 8
= 118 5
imp 5139 5140
all 5141
spec 40 17 721
spec 5142 5 5143
spec 5138 1 5144
= 126 1
= 3954 1
spec 14 5 1913
subst 5147 13 8 5148 721
subst 5146 42 8 5149 3997
mp 36 5145 5150
intro 5151
gen 5152
gen 5153
gen 5154
mp 47 5136 5155
intro 5156
+ 17 184
= 5158 3861
imp 5159 37
imp 38 5160
all 5161
= 1859 1919
imp 5163 95
ind 38
subst 4749 1919 1 1923 721
subst 1394 1859 1 5166 3882
intro 5167
mp 5164 5165 5168
= 3949 9
inj 25 8
law 5171
+ 103 6
= 5173 1
subst 5174 3861 9 4916 721
= 1 5173
addS 17 1
law 5177
refl 5158
law 5179
subst 5176 5158 3949 5178 5180
subst 3952 5158 9 5175 5181
mp 5170 5172 5182
mp 36 721 5183
intro 5184
intro 5185
gen 5186
mp 5162 5169 5187
gen 5188
gen 5189
mp 41 5157 5190
intro 5191
+ 103 18
= 5193 1
+ 4782 5
= 5195 1
+ 4567 1
+ 17 103
+ 5198 1
+ 17 104
= 5199 5200
spec 4085 17 4086
spec 5201 1 5202
= 5195 13
spec 3965 5 3966
refl 19
law 5206
subst 5204 18 4567 5205 5207
subst 5196 5197 31 5203 5208
= 1 5195
+ 4782 1
+ 103 25
= 5211 5212
= 1796 4587
all 5214
spec 23 17 721
spec 5215 5 5216
spec 5213 1 5217
subst 5210 19 20 5218 5207
subst 5194 19 31 5209 5219
gen 5220
gen 5221
gen 5222
mp 35 5192 5223
intro 5224
+ 17 13
+ 126 17
= 1 5227
spec 5215 1 5216
spec 4084 5 5229
refl 26
law 5231
subst 5228 26 5226 5230 5232
= 5193 104
refl 20
law 5235
subst 5234 8 13 3891 5236
subst 5194 5226 26 5233 5237
subst 5196 20 26 5238 5218
gen 5239
gen 5240
gen 5241
mp 30 5225 5242
intro 5243
+ 18 184
+ 17 3861
= 5245 5246
imp 21 5247
all 5248
+ 8 0
+ 5 1919
= 5250 5251
ind 21
+ 18 0
= 5254 1
= 18 25
= 1 1859
refl 1919
law 5258
subst 5257 1919 1 1923 5259
refl 8
law 5261
subst 5256 1 1919 5260 5262
add0 8
law 5264
subst 5255 8 5251 5263 5265
mp 5252 5253 5266
+ 4782 6
= 5268 1
s 19
s 5195
= 5271 1
s 20
s 5193
= 5274 1
+ 17 9
+ 103 4865
= 5277 104
= 1 3875
subst 5279 3861 9 4916 3922
refl 5276
law 5281
subst 5278 9 3861 5280 5282
= 1 5277
addS 17 8
law 5285
subst 5284 5276 5273 5286 5282
subst 5275 5276 5246 5283 5287
= 5271 184
refl 5270
law 5290
subst 5289 19 20 721 5291
subst 5272 5273 5246 5288 5292
addS 18 1
law 5294
subst 5269 5270 5246 5293 5295
intro 5296
gen 5297
mp 5249 5267 5298
gen 5299
gen 5300
mp 24 5244 5301
intro 5302
+ 184 5
= 3861 5304
imp 14 5305
all 5306
= 1919 2
ind 14
+ 0 5
= 1 5310
refl 2
law 5312
subst 5311 2 1 4769 5313
subst 4747 1 2 5314 1923
mp 5308 5309 5315
= 4865 1
s 13
+ 6 17
= 1 5319
spec 11 1 721
spec 10 5 5321
refl 5304
law 5323
subst 5320 5304 5318 5322 5324
= 4865 184
refl 9
law 5327
subst 5326 8 13 721 5328
subst 5317 5318 5304 5325 5329
subst 3876 9 5304 5330 4916
intro 5331
gen 5332
mp 5307 5316 5333
gen 5334
mp 16 5303 5335
intro 5336
+ 6 184
s 3861
= 5338 5339
imp 10 5340
all 5341
+ 184 0
= 5343 1920
ind 10
+ 6 0
= 5346 1
subst 3814 1 1919 5260 3837
add0 184
law 5349
subst 5347 184 1920 5348 5350
mp 5344 5345 5351
+ 159 6
= 5353 1
s 7
s 3877
= 5356 1
s 9
s 4865
= 5359 184
refl 5358
law 5361
subst 5360 9 3861 5280 5362
= 5356 184
refl 5355
law 5365
subst 5364 7 9 721 5366
subst 5357 5358 5339 5363 5367
addS 6 1
law 5369
subst 5354 5355 5339 5368 5370
intro 5371
gen 5372
mp 5342 5352 5373
gen 5374
mp 12 5337 5375
intro 5376
+ 0 184
= 5378 184
imp 3 5379
all 5380
+ 0 0
= 5382 0
ind 3
add0 0
law 5385
mp 5383 5384 5386
+ 0 6
= 5388 1
s 2
s 5310
= 5391 184
refl 5390
law 5393
subst 5392 2 1 721 5394
addS 0 1
law 5396
subst 5389 5390 184 5395 5397
intro 5398
gen 5399
mp 5381 5387 5400
mp 4 5377 5401"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)) → False)) → False) → False)) → False) → False)))) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)) → False)) → False) → False)) → False) → False))) → ((n3 = 0) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (((((n3 = 0) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)))) → False)))) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)))) → False))) ∧ (n3 = 0))) → False)))))) :=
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
