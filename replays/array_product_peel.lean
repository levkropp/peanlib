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
s 27
* 28 5
s 29
= 25 30
imp 31 9
all 32
imp 33 9
* 3 30
+ 35 23
= 13 36
imp 37 9
all 38
imp 39 9
imp 40 9
imp 34 41
imp 42 9
s 5
+ 44 3
v n5
s 46
= 45 47
imp 48 9
all 49
imp 50 9
s 13
+ 52 3
* 24 26
s 54
= 53 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 46 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
v n8
* 24 69
s 70
= 45 71
imp 72 9
all 73
imp 74 9
v n9
* 3 71
+ 77 5
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
* 13 5
s 86
+ 87 3
s 24
* 89 26
s 90
= 88 91
imp 92 9
all 93
imp 94 9
* 3 91
+ 96 86
= 46 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 95 102
imp 103 9
imp 104 9
imp 85 105
imp 106 9
imp 107 9
imp 68 108
imp 109 9
imp 110 9
all 111
imp 112 9
imp 113 9
all 114
imp 115 9
imp 51 116
all 117
imp 118 9
imp 43 119
imp 120 9
imp 121 9
imp 22 122
imp 123 9
imp 124 9
all 125
imp 126 9
imp 127 9
all 128
imp 129 9
+ 27 3
v n6
s 132
* 133 5
s 134
= 131 135
imp 136 9
all 137
imp 138 9
* 3 135
+ 140 26
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
v n7
= 45 149
imp 150 9
all 151
imp 152 9
v n10
* 24 154
s 155
= 45 156
imp 157 9
all 158
imp 159 9
v n11
* 3 156
+ 162 5
= 161 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 160 168
imp 169 9
imp 170 105
imp 171 9
imp 172 9
imp 68 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 9
all 179
imp 180 9
imp 153 181
all 182
imp 183 9
imp 148 184
imp 185 9
imp 186 9
imp 22 187
imp 188 9
imp 189 9
all 190
imp 191 9
imp 192 9
all 193
imp 194 9
* 27 46
s 196
= 45 197
imp 198 9
all 199
imp 200 9
* 3 197
+ 202 5
= 132 203
imp 204 9
all 205
imp 206 9
imp 207 9
imp 201 208
imp 209 9
* 5 3
= 13 211
imp 212 9
imp 210 213
imp 214 9
imp 215 9
imp 195 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 130 224
all 225
all 226
all 227
all 228"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
+ 234 1
s 211
* 347 5
s 348
= 346 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 112
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 7 214
imp 363 89
all 364
imp 365 89
v n8
* 234 367
s 368
= 7 369
imp 370 89
all 371
imp 372 89
v n9
* 1 369
+ 375 5
= 374 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 373 381
imp 382 89
s 69
+ 384 1
s 234
* 386 127
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 69
= 213 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
imp 383 402
imp 403 89
imp 404 89
imp 309 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 366 413
all 414
imp 415 89
imp 362 416
imp 417 89
imp 418 89
imp 345 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
hyp
v n7
s 428
* 429 5
s 430
= 212 431
imp 432 89
all 433
imp 434 89
* 1 431
+ 436 127
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
= 7 367
imp 445 89
all 446
imp 447 89
v n11
* 234 449
s 450
= 7 451
imp 452 89
all 453
imp 454 89
v n12
* 1 451
+ 457 5
= 456 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 455 463
imp 464 89
imp 465 402
imp 466 89
imp 467 89
imp 309 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 448 476
all 477
imp 478 89
imp 444 479
imp 480 89
imp 481 89
imp 345 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
v n6
* 214 491
s 492
= 7 493
imp 494 89
all 495
imp 496 89
* 1 493
+ 498 5
= 428 499
imp 500 89
all 501
imp 502 89
imp 503 89
imp 497 504
imp 505 89
= 112 59
imp 507 89
imp 506 508
imp 509 89
imp 510 89
imp 490 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
s 367
* 520 5
s 521
= 212 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 127
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
= 7 374
imp 536 89
all 537
imp 538 89
* 234 456
s 540
= 7 541
imp 542 89
all 543
imp 544 89
v n13
* 1 541
+ 547 5
= 546 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 545 553
imp 554 89
imp 555 402
imp 556 89
imp 557 89
imp 309 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 539 566
all 567
imp 568 89
imp 535 569
imp 570 89
imp 571 89
imp 345 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
s 491
* 581 428
s 582
= 7 583
imp 584 89
all 585
imp 586 89
* 1 583
+ 588 5
= 367 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 587 594
imp 595 89
= 127 59
imp 597 89
imp 596 598
imp 599 89
imp 600 89
imp 580 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
* 581 112
s 610
= 160 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 17
= 127 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
s 581
* 625 112
s 626
= 385 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 69
= 127 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
imp 640 89
imp 596 641
imp 642 89
imp 643 89
imp 624 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
= 212 211
imp 652 89
all 653
imp 654 89
spec 414 112 427
spec 92 234 427
mp 655 656 657
s 374
* 659 5
s 660
= 212 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 127
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
v n10
= 7 675
imp 676 89
all 677
imp 678 89
* 234 546
s 680
= 7 681
imp 682 89
all 683
imp 684 89
v n14
* 1 681
+ 687 5
= 686 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 685 693
imp 694 89
imp 695 402
imp 696 89
imp 697 89
imp 309 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 679 706
all 707
imp 708 89
imp 674 709
imp 710 89
imp 711 89
imp 345 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
* 429 367
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 374 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 213 59
imp 736 89
imp 735 737
imp 738 89
imp 739 89
imp 720 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
s 675
* 749 5
s 750
= 212 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 127
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
= 7 449
imp 765 89
all 766
imp 767 89
* 234 686
s 769
= 7 770
imp 771 89
all 772
imp 773 89
v n15
* 1 770
+ 776 5
= 775 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 774 782
imp 783 89
imp 784 402
imp 785 89
imp 786 89
imp 309 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 768 795
all 796
imp 797 89
imp 764 798
imp 799 89
imp 800 89
imp 345 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
* 520 374
s 810
= 7 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 5
= 675 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 491 59
imp 825 89
imp 824 826
imp 827 89
imp 828 89
imp 809 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
+ 214 1
= 838 661
imp 839 89
all 840
imp 841 89
+ 666 213
= 17 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 842 848
imp 849 89
imp 850 709
imp 851 89
imp 852 89
imp 345 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
= 213 70
imp 862 89
imp 735 863
imp 864 89
imp 865 89
imp 861 866
imp 867 89
imp 868 89
all 869
imp 870 89
spec 835 5 427
spec 869 1 427
= 213 338
imp 874 89
all 875
imp 876 89
imp 877 89
imp 336 878
imp 879 89
= 346 431
imp 881 89
all 882
imp 883 89
+ 436 112
= 213 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 884 890
imp 891 89
= 367 302
imp 893 89
all 894
imp 895 89
imp 896 89
imp 300 897
imp 898 89
= 367 394
imp 900 89
all 901
imp 902 89
imp 903 89
imp 392 904
imp 905 89
imp 906 89
imp 465 907
imp 908 89
imp 909 89
imp 899 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 448 918
all 919
imp 920 89
imp 892 921
imp 922 89
imp 923 89
imp 880 924
imp 925 89
imp 926 89
all 927
imp 928 89
spec 578 112 427
* 51 112
s 931
= 330 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 51
= 127 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
= 7 428
imp 946 89
all 947
imp 948 89
* 234 491
s 950
= 160 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 17
= 428 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
* 234 675
s 965
= 7 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 5
= 449 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
* 386 491
s 980
= 385 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 69
= 428 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
imp 994 89
imp 979 995
imp 996 89
imp 997 89
imp 964 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 949 1006
all 1007
imp 1008 89
imp 624 1009
imp 1010 89
imp 1011 89
imp 945 1012
imp 1013 89
spec 927 17 427
mp 945 427 427
mp 624 427 427
= 7 429
imp 1018 89
all 1019
imp 1020 89
= 7 520
imp 1022 89
all 1023
imp 1024 89
* 234 428
s 1026
= 160 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 17
= 367 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
* 386 428
s 1041
= 385 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 69
= 367 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 465 1056
imp 1057 89
imp 1058 89
imp 1040 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1025 1067
spec 1068 1 427
+ 428 1
= 1070 429
imp 1071 89
all 1072
imp 1073 89
= 160 367
imp 1075 89
all 1076
imp 1077 89
+ 367 1
= 1079 5
imp 1080 89
all 1081
imp 1082 89
imp 1083 195
imp 1078 1084
= 346 17
imp 1086 89
all 1087
imp 1088 89
= 346 5
imp 1090 89
all 1091
imp 1092 89
imp 108 1093
imp 1089 1094
all 1095
spec 125 176 427
spec 1096 491 1097
spec 1085 581 1098
mp 949 1099 427
spec 102 491 427
mp 1074 1100 1101
mp 1021 1069 1102
intro 1103
gen 1104
mp 1008 1017 1105
intro 1106
mp 1011 1016 1107
intro 1108
mp 1014 1015 1109
intro 1110
mp 929 930 1111
intro 1112
mp 580 427 1113
mp 596 427 427
= 838 627
imp 1116 89
all 1117
imp 1118 89
+ 632 213
= 127 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
+ 581 1
s 429
* 1129 127
s 1130
= 1128 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 491
= 213 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
= 7 1131
imp 1145 89
all 1146
imp 1147 89
+ 1136 5
= 213 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
= 213 1
imp 1156 1157
imp 1144 1158
s 520
* 1160 213
s 1161
= 160 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 17
= 491 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
= 7 1162
imp 1176 89
all 1177
imp 1178 89
+ 1167 5
= 491 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1179 1185
imp 1186 89
imp 1187 104
imp 1175 1188
all 1189
= 7 951
imp 1191 89
all 1192
imp 1193 89
+ 956 5
= 428 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 104
imp 964 1203
all 1204
all 1205
= 367 314
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 313 1211
imp 1212 89
imp 1213 104
imp 899 1214
all 1215
all 1216
all 1217
spec 327 112 427
spec 1218 17 1219
spec 1206 214 1220
spec 1190 127 1221
spec 1159 59 1222
mp 1127 1223 427
mp 640 1224 427
mp 597 1115 1225
intro 1226
mp 600 1114 1227
intro 1228
mp 603 873 1229
intro 1230
mp 871 872 1231
intro 1232
intro 1233
mp 640 427 427
intro 1235
intro 1236
mp 642 427 1237
intro 1238
dne 1239
mp 640 1234 1240
intro 1241
intro 1115
intro 1243
mp 642 427 1244
intro 1245
dne 1246
mp 596 1242 1247
intro 1248
mp 643 427 427
intro 1250
intro 1251
mp 645 427 1252
intro 1253
dne 1254
mp 643 1249 1255
intro 1256
intro 1017
intro 1258
mp 645 427 1259
intro 1260
dne 1261
mp 624 1257 1262
intro 1263
mp 646 1264 427
mp 837 427 1265
intro 1266
gen 1267
mp 648 427 1268
intro 1269
dne 1270
mp 748 427 1271
intro 1272
gen 1273
mp 651 658 1274
intro 1275
dne 1276
intro 1277
mp 415 427 427
intro 1279
intro 1280
mp 417 427 1281
intro 1282
dne 1283
mp 415 1278 1284
intro 1285
mp 362 427 427
intro 1287
intro 1288
mp 417 427 1289
intro 1290
dne 1291
mp 362 1286 1292
intro 1293
mp 418 427 427
intro 1295
intro 1296
mp 420 427 1297
intro 1298
dne 1299
mp 418 1294 1300
intro 1301
mp 345 427 427
intro 1303
intro 1304
mp 420 427 1305
intro 1306
dne 1307
mp 345 1302 1308
intro 1309
mp 421 1310 427
mp 609 427 1311
intro 1312
gen 1313
mp 423 427 1314
intro 1315
dne 1316
mp 519 427 1317
intro 1318
gen 1319
mp 426 427 1320
intro 1321
dne 1322
intro 1323
gen 1324
gen 1325
gen 1326
gen 1327
intro 1328
* 296 1
+ 1330 5
= 1331 213
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 313 1336
imp 1337 89
+ 1330 17
= 1339 213
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 300 1344
imp 1345 89
* 211 213
s 1347
= 346 1348
imp 1349 89
all 1350
imp 1351 89
* 1348 1
+ 1353 112
= 1354 491
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
= 7 1348
imp 1362 89
all 1363
imp 1364 89
+ 1353 5
= 1366 491
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1365 1371
imp 1372 89
= 17 1
imp 1373 1374
imp 1361 1375
= 160 493
imp 1377 89
all 1378
imp 1379 89
* 493 1
+ 1381 17
= 1382 428
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
+ 1381 5
= 1390 428
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 497 1395
imp 1396 89
imp 1397 104
imp 1389 1398
all 1399
= 240 367
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 238 1405
imp 1406 89
= 252 367
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 251 1412
imp 1413 89
imp 1414 104
imp 1407 1415
all 1416
all 1417
spec 264 127 427
spec 1418 266 1419
spec 1400 5 1420
spec 1376 1 1421
* 1 1348
+ 1423 5
= 491 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1365 1429
imp 1430 89
imp 1431 1373
* 159 491
s 1433
= 7 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 5
= 428 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
* 1434 1
+ 1448 5
= 1449 428
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1438 1454
imp 1455 89
imp 1447 1456
all 1457
= 367 273
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 271 1463
imp 1464 89
= 282 367
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 271 1470
imp 1471 89
imp 1465 1472
all 1473
all 1474
spec 293 127 427
spec 1475 112 1476
spec 1458 17 1477
spec 1432 5 1478
mp 309 1479 427
mp 1346 1422 1480
spec 1432 1 1478
mp 321 1482 427
mp 1338 1481 1483
intro 1484
intro 1485
gen 1486
gen 1487
gen 1488
gen 1489
gen 1490
mp 328 1329 1491
intro 1492
mp 271 427 427
intro 1494
intro 1495
mp 279 427 1496
intro 1497
dne 1498
mp 271 427 1499
mp 277 427 427
intro 1501
intro 1502
mp 279 427 1503
intro 1504
dne 1505
spec 1341 1 427
* 296 5
+ 1508 17
= 1509 1
= 1 213
refl 127
law 1512
subst 1511 127 273 427 1513
= 1509 42
= 1330 301
spec 66 267 427
spec 1516 1 1517
refl 282
law 1519
subst 1515 281 272 1518 1520
subst 1510 273 127 1514 1521
mp 283 1507 1522
intro 1523
mp 1343 427 1524
intro 1525
gen 1526
mp 276 1506 1527
intro 1528
dne 1529
mp 286 1500 1530
intro 1531
intro 1532
gen 1533
gen 1534
gen 1535
gen 1536
mp 294 1493 1537
intro 1538
imp 224 89
all 1540
= 112 17
+ 219 17
= 220 1543
+ 1 127
+ 1 112
= 1545 1546
= 127 112
imp 1547 1548
+ 1 213
= 1550 13
= 213 5
imp 1551 1552
all 1553
spec 46 112 427
spec 1554 17 1555
spec 1549 219 1556
* 214 17
+ 1558 127
= 1559 1
= 491 1
* 214 1
+ 1562 112
+ 1558 112
= 1563 1564
= 1 5
= 1 17
= 8 112
imp 1568 89
all 1569
imp 1570 89
imp 1571 1374
imp 121 1572
spec 202 5 427
spec 1573 1 1574
= 346 214
imp 1576 89
all 1577
imp 1578 89
= 212 581
imp 1580 89
all 1581
imp 1582 89
* 214 5
+ 1584 112
= 1585 491
+ 1562 127
= 1587 491
imp 1588 187
imp 1586 1589
imp 1583 1590
= 838 429
imp 1592 89
all 1593
imp 1594 89
* 581 5
+ 1596 127
= 1597 428
* 581 1
+ 1599 213
= 1600 428
imp 1601 187
imp 1598 1602
imp 1595 1603
all 1604
= 1128 520
imp 1606 89
all 1607
imp 1608 89
+ 430 213
= 1610 367
* 429 1
+ 1612 17
= 1613 367
imp 1614 187
imp 1611 1615
imp 1609 1616
all 1617
all 1618
= 212 659
imp 1620 89
all 1621
imp 1622 89
+ 521 112
= 1624 374
* 520 1
+ 1626 17
= 1627 374
imp 1628 187
imp 1625 1629
imp 1623 1630
all 1631
all 1632
all 1633
= 220 675
= 223 675
imp 1636 187
imp 1635 1637
imp 218 1638
all 1639
all 1640
all 1641
all 1642
spec 232 213 427
spec 1643 127 1644
spec 1634 17 1645
spec 1619 112 1646
spec 1605 1 1647
spec 1591 5 1648
mp 1579 1649 427
mp 224 1650 427
mp 221 1651 427
mp 108 1575 1652
= 838 581
imp 1654 89
all 1655
imp 1656 89
= 1559 491
= 1563 491
imp 1659 1571
imp 1658 1660
imp 1657 1661
= 1128 429
imp 1663 89
all 1664
imp 1665 89
+ 1596 213
= 1667 428
+ 1599 127
= 1669 428
imp 1670 187
imp 1668 1671
imp 1666 1672
all 1673
+ 429 1
= 1675 520
imp 1676 89
all 1677
imp 1678 89
+ 430 491
= 1680 367
imp 1681 1615
imp 1679 1682
all 1683
all 1684
spec 1634 112 1645
spec 1685 17 1686
spec 1674 5 1687
spec 1662 1 1688
mp 218 1689 427
mp 221 1690 427
mp 224 1691 427
mp 187 1653 1692
refl 5
law 1694
subst 1567 5 1 1693 1695
refl 1
law 1697
subst 1566 1 5 1696 1698
refl 1543
law 1700
subst 1565 5 1 1699 1701
= 1 1585
refl 223
law 1704
subst 1703 223 213 427 1705
subst 1561 223 1543 1702 1706
subst 1560 213 1543 1707 427
mp 1544 1557 1708
mp 1542 427 1709
intro 1710
gen 1711
mp 1541 427 1712
intro 1713
dne 1714
mp 37 427 1715
intro 1716
gen 1717
mp 243 427 1718
intro 1719
dne 1720
intro 1721
mp 256 427 427
intro 1723
intro 1724
mp 258 427 1725
intro 1726
dne 1727
mp 256 1722 1728
intro 1729
mp 251 427 427
intro 1731
intro 1732
mp 258 427 1733
intro 1734
dne 1735
mp 251 1730 1736
intro 1737
mp 259 1738 427
intro 1739
mp 244 427 427
intro 1741
intro 1742
mp 246 427 1743
intro 1744
dne 1745
mp 244 1740 1746
intro 1747
mp 238 427 427
intro 1749
intro 1750
mp 246 427 1751
intro 1752
dne 1753
mp 238 1748 1754
intro 1755
mp 247 1756 427
intro 1757
intro 1758
gen 1759
gen 1760
gen 1761
gen 1762
mp 265 1539 1763
intro 1764
s 1559
+ 1766 1
= 1767 1559
imp 1768 89
all 1769
imp 1770 89
spec 172 220 427
+ 1585 1
= 1773 1559
imp 1774 89
all 1775
imp 1776 89
= 1767 1585
imp 1778 89
all 1779
imp 1780 89
+ 610 213
s 1782
+ 1783 1
* 581 17
+ 1785 127
= 1784 1786
imp 1787 89
all 1788
imp 1789 89
+ 1786 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
= 1784 5
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1790 1800
* 429 127
+ 1802 491
s 1803
+ 1804 1
= 1805 17
imp 1806 89
all 1807
imp 1808 89
= 1805 5
imp 1810 89
all 1811
imp 1812 89
imp 108 1813
imp 1809 1814
all 1815
s 220
spec 125 1817 427
spec 1816 223 1818
spec 1801 220 1819
+ 1558 214
+ 1821 1
= 1822 1585
imp 1823 89
all 1824
imp 1825 89
= 1767 1821
imp 1827 89
all 1828
imp 1829 89
+ 610 581
= 1784 1831
imp 1832 89
all 1833
imp 1834 89
+ 1831 1
= 1836 5
imp 1837 89
all 1838
imp 1839 89
imp 1840 1799
imp 1835 1841
+ 219 211
spec 1816 1843 1818
spec 1842 223 1844
+ 1558 211
+ 1846 1
= 1847 1821
imp 1848 89
all 1849
imp 1850 89
= 1767 1846
imp 1852 89
all 1853
imp 1854 89
+ 610 214
= 1784 1856
imp 1857 89
all 1858
imp 1859 89
+ 1856 1
= 1861 5
imp 1862 89
all 1863
imp 1864 89
imp 1865 1799
imp 1860 1866
+ 219 234
spec 1816 1868 1818
spec 1867 1843 1869
= 1817 1868
= 1766 1
imp 1872 1799
spec 110 1817 427
spec 1873 1868 1874
= 1 1846
addS 219 112
law 1877
refl 1868
law 1879
subst 1876 1868 1817 1878 1880
mp 1871 1875 1881
mp 1855 1870 1882
+ 1558 1
= 1884 1558
imp 1885 89
all 1886
imp 1887 89
+ 610 1
= 1889 610
imp 1890 89
all 1891
imp 1892 89
= 838 5
imp 1894 89
all 1895
imp 1896 89
+ 610 5
= 1861 1898
imp 1899 89
all 1900
imp 1901 89
imp 1897 1902
imp 1893 1903
+ 1802 1
= 1905 1802
imp 1906 89
all 1907
imp 1908 89
+ 1802 17
+ 1910 1
+ 1802 5
= 1911 1912
imp 1913 89
all 1914
imp 1915 89
imp 108 1916
imp 1909 1917
all 1918
* 520 213
+ 1920 1
= 1921 112
imp 1922 89
all 1923
imp 1924 89
+ 1920 17
+ 1926 1
= 1927 135
imp 1928 89
all 1929
imp 1930 89
imp 108 1931
imp 1925 1932
all 1933
all 1934
spec 144 219 427
spec 1935 219 1936
spec 1919 234 1937
spec 1904 211 1938
spec 92 219 427
mp 1888 1939 1940
mp 218 1941 427
mp 1851 1883 1942
mp 1830 1845 1943
+ 1584 1
= 1945 1585
imp 1946 89
all 1947
imp 1948 89
= 1822 1584
imp 1950 89
all 1951
imp 1952 89
= 1836 1785
imp 1954 89
all 1955
imp 1956 89
+ 1785 1
= 1958 5
imp 1959 89
all 1960
imp 1961 89
imp 1962 1840
imp 1957 1963
+ 1802 429
+ 1965 1
= 1966 17
imp 1967 89
all 1968
imp 1969 89
= 1966 5
imp 1971 89
all 1972
imp 1973 89
imp 108 1974
imp 1970 1975
all 1976
spec 125 1843 427
spec 1977 222 1978
spec 1964 223 1979
* 214 159
+ 1981 1
= 1982 1584
imp 1983 89
all 1984
imp 1985 89
= 1822 1981
imp 1987 89
all 1988
imp 1989 89
* 581 234
= 1836 1991
imp 1992 89
all 1993
imp 1994 89
+ 1991 1
= 1996 5
imp 1997 89
all 1998
imp 1999 89
imp 2000 1840
imp 1995 2001
* 211 6
spec 1977 2003 1978
spec 2002 222 2004
= 1843 2003
= 1821 1
imp 2007 1840
spec 110 1843 427
spec 2008 2003 2009
= 1 1981
mulS 211 5
law 2012
refl 2003
law 2014
subst 2011 2003 1843 2013 2015
mp 2006 2010 2016
mp 1990 2005 2017
= 838 214
imp 2019 89
all 2020
imp 2021 89
= 1128 581
imp 2023 89
all 2024
imp 2025 89
= 1996 1596
imp 2027 89
all 2028
imp 2029 89
imp 1093 2030
imp 2026 2031
= 1675 429
imp 2033 89
all 2034
imp 2035 89
* 429 17
+ 2037 1
= 2038 430
imp 2039 89
all 2040
imp 2041 89
imp 108 2042
imp 2036 2043
all 2044
+ 520 1
= 2046 112
imp 2047 89
all 2048
imp 2049 89
* 520 17
+ 2051 1
= 2052 148
imp 2053 89
all 2054
imp 2055 89
imp 108 2056
imp 2050 2057
all 2058
all 2059
spec 157 211 427
spec 2060 211 2061
spec 2045 6 2062
spec 2032 1 2063
spec 92 211 427
mp 2022 2064 2065
mp 195 2066 427
mp 1986 2018 2067
mp 1953 1980 2068
= 223 223
spec 1947 17 427
mp 2070 2071 1705
intro 2072
mp 1949 2069 2073
mp 1826 1944 2074
mp 1781 1820 2075
= 223 220
= 1585 1
imp 2078 1795
spec 110 223 427
spec 2079 220 2080
= 1 1559
refl 220
law 2083
subst 2082 220 213 427 2084
subst 2078 213 220 2085 427
mp 2077 2081 2086
mp 1777 2076 2087
mp 1771 1772 2088
intro 2089
imp 187 89
spec 209 1 427
spec 208 5 2092
mp 2091 2093 427
mp 195 2090 2094
intro 2095
dne 2096
intro 2097
intro 2098
intro 2099
gen 2100
gen 2101
gen 2102
gen 2103
gen 2104
gen 2105
mp 233 1765 2106
intro 2107
imp 1566 89
spec 198 1 427
spec 197 5 2110
imp 121 89
imp 2112 1571
spec 189 5 427
spec 2113 1 2114
mp 183 2115 427
mp 187 2111 2116
imp 1374 121
spec 110 5 427
spec 2118 1 2119
subst 1566 1 5 427 1698
mp 104 2120 2121
mp 108 427 2122
intro 2123
mp 2109 2117 2124
intro 2125
gen 2126
gen 2127
mp 210 2108 2128
intro 2129
= 160 17
imp 2131 89
all 2132
imp 2133 89
spec 172 5 427
= 212 17
imp 2136 89
all 2137
imp 2138 89
= 212 5
imp 2140 89
all 2141
imp 2142 89
imp 108 2143
imp 2139 2144
all 2145
spec 125 6 427
spec 2146 1 2147
spec 1095 5 2148
imp 1374 89
imp 2150 1093
imp 121 2151
spec 198 5 427
spec 2152 1 2153
mp 108 2154 427
mp 191 2155 427
mp 195 2149 2156
mp 187 2157 427
mp 2134 2135 2158
intro 2159
dne 2160
intro 2161
intro 2162
gen 2163
gen 2164
mp 203 2130 2165
intro 2166
spec 181 1 427
mp 175 2168 427
= 212 112
imp 2170 89
all 2171
imp 2172 89
spec 2171 1 427
+ 211 5
= 2175 1
= 1 112
= 1 133
refl 135
law 2179
subst 2178 135 17 427 2180
refl 17
law 2182
subst 2177 17 135 2181 2183
= 2175 128
subst 1567 5 176 427 1695
+ 51 1546
+ 112 176
+ 127 6
= 1 2189
= 2189 1
+ 51 1
+ 112 2192
+ 51 5
+ 127 2194
= 2195 1
+ 51 113
+ 127 5
+ 51 2198
= 2199 2192
= 128 1545
spec 15 112 427
spec 2201 1 2202
refl 2197
law 2204
subst 2200 113 1546 2203 2205
+ 127 2192
+ 51 128
= 2207 2208
+ 213 8
+ 213 1
+ 5 2211
= 2210 2212
all 2213
spec 34 112 427
spec 2214 51 2215
spec 2209 1 2216
subst 2196 2197 2187 2206 2217
= 2189 128
= 6 1
+ 1 51
spec 15 1 427
spec 14 51 2222
+ 5 51
= 1 2224
= 2224 1
+ 1 0
s 2227
+ 5 0
s 2229
= 2230 176
add0 1
law 2232
refl 2228
law 2234
subst 2231 2227 1 2233 2235
addS 1 0
law 2237
subst 2226 2228 176 2236 2238
refl 2221
law 2240
subst 2225 2221 176 2239 2241
subst 2220 2221 2192 2223 2242
refl 2188
law 2244
subst 2219 176 2192 2243 2245
subst 2191 2193 2187 2218 2246
subst 2190 2188 2187 2247 2245
+ 51 112
+ 2249 1
+ 51 127
+ 2251 5
= 2252 1
+ 2251 1
= 2254 2208
+ 2194 1
+ 51 8
= 2256 2257
all 2258
spec 23 51 427
spec 2259 112 2260
spec 2255 1 2261
subst 2253 2197 2187 2206 2262
= 2175 13
= 211 1
+ 112 51
spec 2201 51 2202
+ 127 51
= 1 2268
= 2268 1
+ 112 0
s 2271
+ 127 0
s 2273
= 2274 176
add0 112
law 2276
refl 2272
law 2278
subst 2275 2271 112 2277 2279
addS 112 0
law 2281
subst 2270 2272 234 2280 2282
refl 2266
law 2284
subst 2269 2266 234 2283 2285
subst 2265 2266 2249 2267 2286
refl 346
law 2288
subst 2264 234 2249 2287 2289
subst 2176 2250 2187 2263 2290
subst 2176 2187 2188 2248 2291
subst 2185 176 5 2186 2292
subst 2176 135 17 2184 2293
mp 1086 2174 2294
intro 2295
mp 2173 427 2296
intro 2297
gen 2298
mp 179 2169 2299
intro 2300
dne 2301
mp 1089 427 2302
intro 2303
= 112 1
= 112 113
subst 1566 1 0 427 1698
= 1 2271
+ 17 0
add0 17
law 2310
refl 2309
law 2312
subst 2308 2309 17 2311 2313
subst 2306 0 1 2307 2314
subst 2305 25 5 427 2315
mp 37 427 2316
intro 2317
dne 2318
mp 1089 427 2319
intro 2320
mp 175 2304 2321
intro 2322
dne 2323
mp 1089 427 2324
intro 2325
gen 2326
mp 107 427 2327
intro 2328
dne 2329
intro 2330
intro 2331
gen 2332
gen 2333
mp 199 2167 2334
intro 2335
imp 195 89
= 8 159
imp 2338 89
all 2339
imp 2340 89
imp 2337 2341
all 2342
imp 189 2343
all 2344
imp 97 89
= 8 0
imp 2347 89
all 2348
imp 2349 89
imp 2346 2350
all 2351
ind 189
spec 97 1 427
mp 97 427 2354
intro 2355
dne 2356
intro 2357
gen 2358
mp 2352 2353 2359
= 25 234
imp 2361 89
all 2362
imp 2363 89
= 8 211
imp 2365 89
all 2366
imp 2367 89
spec 166 1 427
spec 165 17 2369
= 128 5
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
= 8 127
imp 2376 89
all 2377
imp 2378 89
imp 2375 2379
spec 2380 1 427
= 212 6
imp 2382 89
all 2383
imp 2384 89
imp 2374 2385
spec 166 17 427
spec 2386 1 2387
mp 121 2388 427
subst 2143 176 5 2186 2389
mp 1089 427 2390
intro 2391
mp 2112 2381 2392
mp 1571 2370 2393
subst 2368 176 5 2186 2394
mp 2364 427 2395
intro 2396
gen 2397
mp 179 2169 2398
intro 2399
dne 2400
mp 2341 427 2401
intro 2402
= 8 234
imp 2404 89
all 2405
imp 2406 89
spec 97 6 427
subst 2407 0 1 2307 2408
mp 2341 427 2409
intro 2410
mp 175 2403 2411
intro 2412
dne 2413
intro 2414
gen 2415
intro 2416
gen 2417
mp 2345 2360 2418
mp 190 2336 2419
intro 2420
= 176 0
imp 2422 89
= 6 176
imp 2424 89
all 2425
imp 2426 89
imp 2423 2427
imp 181 2428
all 2429
= 0 0
imp 2431 89
= 0 176
imp 2433 89
all 2434
imp 2435 89
imp 2432 2436
ind 181
refl 0
law 2439
mp 2431 427 2440
intro 2441
dne 2442
intro 2443
mp 2437 2438 2444
= 176 176
spec 2425 1 427
refl 176
law 2448
mp 2446 2447 2449
intro 2450
intro 2451
intro 2452
gen 2453
mp 2430 2445 2454
mp 182 2421 2455
intro 2456
nz 1
law 2458
+ 5 176
= 2460 2229
+ 1 6
= 2462 2227
= 6 0
imp 2463 2464
+ 1 159
= 2466 13
= 159 5
imp 2467 2468
all 2469
spec 46 176 427
spec 2470 0 2471
spec 2465 5 2472
+ 17 6
= 2474 1
+ 159 5
= 2476 1
= 1 2309
add0 5
law 2479
refl 2229
law 2481
subst 2478 2229 5 2480 2482
subst 2477 5 2229 2483 427
+ 51 13
= 1 2476
+ 51 17
+ 2487 5
= 2488 1
+ 51 18
= 2490 2192
= 25 42
spec 15 5 427
spec 2492 1 2493
refl 2257
law 2495
subst 2491 8 13 2494 2496
+ 2487 1
+ 51 25
= 2498 2499
spec 2259 5 2260
spec 2500 1 2501
subst 2489 2257 2485 2497 2502
= 2476 13
= 159 1
spec 2492 51 2493
+ 17 51
= 1 2507
= 2507 1
s 2309
= 2510 176
refl 2230
law 2512
subst 2511 2229 5 2480 2513
addS 5 0
law 2515
subst 2509 2230 6 2514 2516
refl 2224
law 2518
subst 2508 2224 6 2517 2519
subst 2505 2224 2194 2506 2520
refl 7
law 2522
subst 2504 6 2194 2521 2523
subst 2477 2256 2485 2503 2524
subst 2486 7 2485 2525 2523
+ 5 2192
+ 17 2194
= 2528 1
+ 17 2192
= 2530 2499
+ 112 8
+ 5 113
= 2532 2533
all 2534
spec 34 5 427
spec 2535 51 2536
spec 2531 1 2537
subst 2529 2257 2485 2497 2538
= 2474 25
refl 2460
law 2541
subst 2540 176 2192 2243 2542
subst 2475 2527 2485 2539 2543
subst 2475 2485 7 2526 2544
subst 2475 7 2229 2484 2545
mp 2461 2473 2546
mp 2422 2459 2547
mp 89 427 2548
intro 2549
gen 2550
mp 170 427 2551
intro 2552
dne 2553
intro 2554
gen 2555
mp 173 2457 2556
intro 2557
= 346 159
imp 2559 89
all 2560
imp 2561 89
spec 2560 1 427
+ 234 5
= 2564 176
= 1 135
refl 25
law 2567
subst 2566 25 5 427 2568
subst 1567 5 25 2569 1695
= 2564 1
+ 51 42
s 25
s 135
= 1 2574
= 2574 1
+ 42 51
+ 5 112
+ 2578 51
= 2579 1
+ 1 2487
= 2527 2257
spec 34 1 427
spec 33 51 2583
spec 2582 17 2584
+ 1 2507
+ 5 2266
= 2587 8
= 113 1546
spec 15 17 427
spec 2589 51 2590
refl 2586
law 2592
subst 2588 2507 2487 2591 2593
+ 2578 1
= 2595 2533
spec 23 1 427
spec 22 17 2597
spec 2596 51 2598
subst 2580 2586 2581 2594 2599
subst 2580 2581 2572 2585 2600
s 42
= 1 2579
+ 42 0
s 2604
+ 2578 0
s 2606
= 2607 176
add0 42
law 2609
refl 2605
law 2611
subst 2608 2604 42 2610 2612
addS 42 0
law 2614
subst 2580 2605 2602 2613 2615
refl 2577
law 2617
subst 2603 2577 2602 2616 2618
= 2574 176
spec 2589 1 2590
refl 2573
law 2622
subst 2620 25 42 2621 2623
subst 2576 2602 2577 2619 2624
subst 2576 2577 2572 2601 2625
subst 2575 2573 2572 2626 2623
+ 2249 5
= 2628 1
+ 51 135
= 2630 2192
refl 2499
law 2632
subst 2631 25 42 2621 2633
= 2250 2197
spec 2259 17 2260
spec 2635 1 2636
subst 2629 2499 2572 2634 2637
= 2564 13
= 234 1
= 1 2266
= 2266 1
= 2272 176
refl 2510
law 2644
subst 2643 2309 17 2311 2645
addS 17 0
law 2647
subst 2642 2510 159 2646 2648
refl 2507
law 2650
subst 2641 2507 159 2649 2651
subst 2640 2507 2487 2591 2652
refl 160
law 2654
subst 2639 159 2487 2653 2655
subst 2571 2498 2572 2638 2656
subst 2571 2572 2573 2627 2657
subst 2565 25 5 2570 2658
mp 161 2563 2659
intro 2660
mp 2562 427 2661
intro 2662
gen 2663
mp 107 427 2664
intro 2665
dne 2666
intro 2667
gen 2668
gen 2669
mp 167 2558 2670
intro 2671
* 213 112
+ 2673 1
= 2674 146
imp 2675 89
all 2676
imp 2677 89
* 491 127
+ 2679 1
= 2680 2673
imp 2681 89
all 2682
imp 2683 89
* 5 112
* 127 1
+ 2685 2686
+ 2673 2687
= 2688 146
spec 2682 2687 427
* 17 127
+ 2691 64
+ 2679 2692
* 1 112
= 2693 2694
+ 213 5
+ 491 17
= 1 2697
refl 2696
law 2699
subst 2698 2696 127 427 2700
subst 1511 127 2696 2701 1513
* 2697 5
+ 2691 2703
+ 2679 2704
* 2697 1
= 2705 2706
= 1 2198
refl 113
law 2709
subst 2708 113 17 427 2710
subst 2177 17 113 2711 2183
= 2705 1
* 1 213
* 112 213
+ 2685 2715
+ 2714 2716
+ 64 2717
* 2696 113
* 2697 2198
= 1 2720
= 2720 1
+ 5 213
* 2723 1546
+ 17 491
+ 5 127
* 2725 2726
= 2727 1
+ 64 2685
+ 2714 2715
+ 2729 2730
* 5 17
+ 2732 2691
* 5 491
* 127 491
+ 2734 2735
+ 2733 2736
= 2737 1
+ 2685 2730
+ 64 2739
+ 2691 2736
+ 2732 2741
+ 2732 1
= 2742 2743
+ 2734 1
+ 2691 2745
+ 2691 1
+ 2734 2747
= 2746 2748
+ 2715 8
+ 2715 1
+ 5 2751
= 2750 2752
all 2753
spec 34 2685 427
spec 2754 2714 2755
spec 2749 2715 2756
refl 2740
law 2758
subst 2744 2739 2717 2757 2759
+ 2733 1
+ 2732 2747
= 2761 2762
* 17 112
+ 2764 5
+ 2765 1
+ 2764 8
= 2766 2767
all 2768
spec 23 64 427
spec 2769 2685 2770
spec 2763 2730 2771
subst 2738 2740 2718 2760 2772
* 5 1546
* 213 1546
+ 2774 2775
* 17 2726
* 491 2726
+ 2777 2778
= 2779 1
+ 2729 2775
+ 2733 2778
= 2782 2761
= 2778 1
* 213 1
+ 2785 2673
* 491 5
+ 2787 2679
= 2788 1
+ 2714 2673
+ 2734 2679
= 2791 2745
* 491 1
* 1 491
= 2793 2794
spec 66 213 427
spec 2795 112 2796
refl 2790
law 2798
subst 2792 2673 2715 2797 2799
+ 1 2679
= 2788 2801
spec 2795 1 2796
refl 2786
law 2804
subst 2802 2785 2714 2803 2805
subst 2789 2790 2730 2800 2806
* 491 8
+ 2787 2793
= 2808 2809
* 428 8
* 428 5
* 428 1
+ 2812 2813
= 2811 2814
all 2815
spec 74 213 427
spec 2816 1 2817
spec 2810 112 2818
subst 2784 2786 2730 2807 2819
refl 2781
law 2821
subst 2783 2775 2730 2820 2822
+ 1 2778
= 2779 2824
= 2777 1
+ 59 2685
+ 69 2691
+ 1 2691
= 2828 2829
* 1 17
= 70 2831
spec 66 5 427
spec 2832 1 2833
refl 2827
law 2835
subst 2830 59 64 2834 2836
* 112 8
* 112 1
+ 148 2839
= 2838 2840
all 2841
spec 74 5 427
spec 2842 1 2843
spec 72 112 2844
subst 2826 2827 2729 2837 2845
refl 2776
law 2847
subst 2825 2774 2729 2846 2848
subst 2780 2781 2731 2823 2849
* 2725 1
+ 70 2793
= 2851 2852
* 135 1
+ 2839 59
= 2854 2855
all 2856
spec 80 5 427
spec 2857 213 2858
spec 2853 1546 2859
subst 2728 2776 2731 2850 2860
subst 2728 2731 2718 2773 2861
* 2723 113
* 2725 2198
= 2864 2851
refl 2863
law 2866
subst 2865 113 1546 2203 2867
* 1 2198
= 2720 2869
+ 491 1
+ 1 491
= 2871 2872
spec 15 213 427
spec 2873 5 2874
refl 2719
law 2876
subst 2870 2696 2723 2875 2877
subst 2722 2863 2724 2868 2878
subst 2722 2724 2718 2862 2879
subst 2721 2719 2718 2880 2877
+ 2714 2685
+ 64 2882
+ 2715 2883
+ 2734 2691
+ 2732 2885
+ 2735 2886
= 2887 1
+ 2715 2882
+ 64 2889
+ 2735 2885
+ 2732 2891
= 2892 2743
= 2891 1
+ 2715 2685
+ 2714 2895
+ 2735 2691
+ 2734 2897
= 2898 2745
+ 2735 1
+ 1 2735
= 2900 2901
spec 15 2715 427
spec 2902 2685 2903
refl 2896
law 2905
subst 2899 2895 2716 2904 2906
+ 2735 2745
+ 2734 2900
= 2908 2909
* 213 428
+ 2911 8
+ 2911 1
+ 5 2913
= 2912 2914
all 2915
spec 34 2715 427
spec 2916 2714 2917
spec 2910 2685 2918
subst 2894 2896 2717 2907 2919
refl 2890
law 2921
subst 2893 2889 2717 2920 2922
+ 2735 2743
+ 2732 2900
= 2924 2925
spec 2916 64 2917
spec 2926 2882 2927
subst 2888 2890 2718 2923 2928
* 2696 1
+ 2685 2930
+ 2715 2931
+ 2735 2704
= 2933 2900
= 2704 1
+ 64 2714
+ 2685 2936
+ 2732 2734
+ 2691 2938
= 2939 1
+ 2685 2714
+ 64 2941
+ 2691 2734
+ 2732 2943
= 2944 2743
= 2747 2829
spec 15 2685 427
spec 2946 2714 2947
refl 2942
law 2949
subst 2945 2941 2882 2948 2950
+ 2691 2743
= 2952 2762
spec 2754 64 2755
spec 2953 2714 2954
subst 2940 2942 2883 2951 2955
= 2704 2747
= 2703 1
* 2723 1
* 2725 5
= 2960 1
+ 59 2785
+ 69 2787
= 2963 1
+ 64 2785
+ 2732 2787
= 2966 2743
refl 2965
law 2968
subst 2967 2785 2714 2803 2969
+ 1 2787
= 2963 2971
refl 2962
law 2973
subst 2972 59 64 2834 2974
subst 2964 2965 2936 2970 2975
spec 2853 1 2859
subst 2961 2962 2936 2976 2977
= 2703 64
refl 2930
law 2980
subst 2979 2696 2723 2875 2981
subst 2958 2959 2936 2978 2982
refl 2931
law 2984
subst 2957 2930 2936 2983 2985
subst 2935 2937 2883 2956 2986
refl 2932
law 2988
subst 2934 2931 2883 2987 2989
+ 1 2704
= 2705 2991
+ 2673 2931
refl 2993
law 2994
subst 2992 2673 2715 2797 2995
subst 2713 2932 2884 2990 2996
subst 2713 2884 2718 2929 2997
subst 2713 2718 2719 2881 2998
subst 2707 113 17 2712 2999
subst 2695 2696 127 2702 3000
mp 2689 2690 3001
intro 3002
mp 2684 427 3003
intro 3004
gen 3005
mp 116 427 3006
intro 3007
dne 3008
mp 2678 427 3009
intro 3010
gen 3011
mp 131 427 3012
intro 3013
dne 3014
intro 3015
intro 3016
gen 3017
gen 3018
gen 3019
gen 3020
mp 158 2672 3021
intro 3022
+ 213 112
+ 3024 1
= 3025 133
imp 3026 89
all 3027
imp 3028 89
+ 491 127
+ 3030 1
= 3031 3024
imp 3032 89
all 3033
imp 3034 89
+ 3024 8
= 3036 133
spec 3033 8 427
+ 3030 18
= 3039 1546
+ 2697 1
= 3039 3041
= 3039 1
+ 112 213
+ 5 3044
+ 1 3045
+ 2696 113
+ 2697 2198
= 1 3048
= 3048 1
+ 2723 1546
+ 2725 2726
= 3052 1
+ 1 3044
+ 5 3054
spec 2535 1 2536
spec 32 3044 3056
+ 213 1546
+ 5 3058
+ 491 2726
+ 17 3060
= 3061 25
= 3060 1
+ 1 3024
+ 5 3030
= 3065 8
spec 2873 112 2874
refl 3064
law 3068
subst 3066 3024 3044 3067 3069
+ 491 8
+ 5 2871
= 3071 3072
+ 428 8
+ 5 1070
= 3074 3075
all 3076
spec 34 213 427
spec 3077 1 3078
spec 3073 112 3079
subst 3063 3064 3054 3070 3080
refl 3059
law 3082
subst 3062 3058 3054 3081 3083
+ 2725 1
+ 17 2871
= 3085 3086
+ 135 1
= 3088 2532
all 3089
spec 23 5 427
spec 3090 213 3091
spec 3087 1546 3092
subst 3053 3059 3055 3084 3093
subst 3053 3055 3046 3057 3094
+ 2723 113
+ 2725 2198
= 3097 3085
refl 3096
law 3099
subst 3098 113 1546 2203 3100
+ 1 2198
= 3048 3102
refl 3047
law 3104
subst 3103 2696 2723 2875 3105
subst 3050 3096 3051 3101 3106
subst 3050 3051 3046 3095 3107
subst 3049 3047 3046 3108 3105
+ 3044 13
+ 127 491
+ 5 17
+ 3111 3112
= 3113 1
+ 1 2723
+ 112 3115
+ 5 2725
+ 127 3117
= 3118 1
+ 112 2723
+ 1 3120
+ 127 2725
+ 5 3122
= 3123 8
+ 127 25
+ 17 128
= 3125 3126
spec 2214 5 2215
spec 3127 213 3128
refl 3121
law 3130
subst 3124 3120 3045 3129 3131
+ 127 8
+ 5 128
= 3133 3134
spec 2214 1 2215
spec 3135 2723 3136
subst 3119 3121 3046 3132 3137
+ 213 13
+ 112 3139
+ 491 3112
+ 127 3141
= 3142 128
= 3141 1
+ 1 2696
+ 5 2697
= 3146 8
refl 3145
law 3148
subst 3147 2696 2723 2875 3149
spec 3073 5 3079
subst 3144 3145 3115 3150 3151
refl 3140
law 3153
subst 3143 3139 3115 3152 3154
+ 3111 1
+ 127 2871
= 3156 3157
+ 2696 1
= 3159 2210
all 3160
spec 23 112 427
spec 3161 213 3162
spec 3158 13 3163
subst 3114 3140 3116 3155 3164
subst 3114 3116 3046 3138 3165
+ 3044 8
+ 3111 18
= 3168 3156
refl 3167
law 3170
subst 3169 8 13 2494 3171
+ 1 18
= 3039 3173
refl 3036
law 3175
subst 3174 3024 3044 3067 3176
subst 3043 3167 3110 3172 3177
subst 3043 3110 3046 3166 3178
subst 3043 3046 3047 3109 3179
subst 3042 113 17 2712 3180
subst 3040 2696 127 2702 3181
mp 3037 3038 3182
intro 3183
mp 3035 427 3184
intro 3185
gen 3186
mp 116 427 3187
intro 3188
dne 3189
mp 3029 427 3190
intro 3191
gen 3192
mp 131 427 3193
intro 3194
dne 3195
intro 3196
intro 3197
gen 3198
gen 3199
gen 3200
gen 3201
mp 145 3023 3202
intro 3203
= 128 17
imp 3205 89
all 3206
imp 3207 89
= 2211 112
imp 3209 89
all 3210
imp 3211 89
= 3133 17
spec 3210 8 427
+ 213 18
= 3215 1
= 3215 13
= 1 127
+ 213 17
= 1 3219
refl 2198
law 3221
subst 3220 2198 112 427 3222
refl 112
law 3224
subst 3218 112 2198 3223 3225
+ 1 2726
+ 2198 1
+ 3219 5
= 1 3229
= 3229 1
+ 2726 1
+ 17 213
+ 3233 5
= 3234 1
+ 5 1545
spec 32 127 3056
+ 17 2696
= 3238 25
= 2211 1550
spec 15 127 427
spec 3240 1 3241
refl 3134
law 3243
subst 3239 128 1545 3242 3244
+ 3233 1
+ 17 2211
= 3246 3247
spec 3090 127 3091
spec 3248 1 3249
subst 3235 3134 3236 3245 3250
subst 3235 3236 3227 3237 3251
= 3229 13
spec 3240 5 3241
refl 3228
law 3255
subst 3253 2198 2726 3254 3256
subst 3231 3232 3227 3252 3257
subst 3230 3228 3227 3258 3256
+ 127 13
+ 213 3112
= 3261 1
+ 5 3219
= 3263 8
refl 3102
law 3265
subst 3264 2198 2726 3254 3266
all 3073
spec 34 127 427
spec 3268 1 3269
spec 2213 5 3270
subst 3262 3102 3227 3267 3271
= 3215 2211
refl 3133
law 3274
subst 3273 8 13 2494 3275
subst 3216 3260 3227 3272 3276
subst 3216 3227 3228 3259 3277
subst 3217 2198 112 3226 3278
subst 3216 113 17 2712 3279
mp 3213 3214 3280
intro 3281
mp 3212 427 3282
intro 3283
gen 3284
mp 116 427 3285
intro 3286
dne 3287
mp 3208 427 3288
intro 3289
gen 3290
mp 116 427 3291
intro 3292
dne 3293
intro 3294
intro 3295
gen 3296
gen 3297
gen 3298
mp 126 3204 3299
intro 3300
= 2229 1
spec 106 0 427
= 2309 1
subst 3304 5 1 427 2480
mp 3302 3303 3305
intro 3306
intro 3307
gen 3308
gen 3309
mp 111 3301 3310
intro 3311
= 2221 176
spec 100 51 427
= 1 6
subst 3315 176 2192 2243 2449
subst 2226 2192 176 3316 2223
mp 3313 3314 3317
intro 3318
gen 3319
mp 103 3312 3320
intro 3321
spec 95 1 427
spec 3 1 427
mp 3 3323 3324
intro 3325
gen 3326
mp 98 3322 3327
intro 3328
= 2227 1
spec 90 0 427
mp 3330 3331 2233
intro 3332
gen 3333
mp 93 3329 3334
intro 3335
* 69 176
* 5 176
* 17 3338
= 3337 3339
imp 84 3340
all 3341
* 59 0
* 1 0
* 5 3344
= 3343 3345
ind 84
* 69 0
= 3348 1
= 0 1
* 5 0
* 17 0
= 3352 70
= 1 3351
mul0 1
law 3355
refl 3344
law 3357
subst 3354 3344 0 3356 3358
refl 3351
law 3360
subst 3353 0 3344 3359 3361
= 1 3352
mul0 5
law 3364
subst 3363 3351 0 3365 3361
subst 3350 3351 3345 3362 3366
mul0 59
law 3368
subst 3349 0 3345 3367 3369
mp 3346 3347 3370
* 112 17
* 3372 6
= 3373 1
+ 82 69
* 3372 5
+ 3376 3372
= 3377 1
+ 83 69
* 112 69
+ 3380 3372
= 3381 1
+ 59 5
* 17 3383
+ 69 17
* 112 3385
= 3386 2839
* 17 6
= 1 3388
mulS 5 1
law 3390
refl 3338
law 3392
subst 3389 3338 3383 3391 3393
refl 3384
law 3395
subst 3387 3383 3338 3394 3396
= 1 3386
+ 69 1
* 112 3399
+ 3380 2839
= 3400 3401
* 127 8
* 127 5
+ 3404 2686
= 3403 3405
all 3406
spec 74 17 427
spec 3407 59 3408
spec 3402 5 3409
subst 3398 3384 3379 3410 3396
subst 3382 3384 3339 3397 3411
+ 1 3372
= 3377 3413
refl 3375
law 3415
subst 3414 82 83 427 3416
subst 3378 3379 3339 3412 3417
mulS 69 1
law 3419
subst 3374 3375 3339 3418 3420
intro 3421
gen 3422
mp 3342 3371 3423
gen 3424
gen 3425
mp 87 3336 3426
intro 3427
+ 112 17
* 3429 5
= 3430 1
* 1 18
* 5 3429
= 3433 1
+ 2831 64
+ 2685 2732
= 3436 1
+ 70 64
+ 148 2732
+ 148 1
= 3439 3440
spec 66 1 427
spec 65 5 3442
refl 3438
law 3444
subst 3441 64 59 3443 3445
+ 1 2732
= 3436 3447
spec 65 17 3442
refl 3435
law 3450
subst 3448 2831 70 3449 3451
subst 3437 3438 77 3446 3452
* 5 113
+ 2685 59
= 3454 3455
spec 74 1 427
spec 73 17 3457
spec 3456 5 3458
subst 3434 3435 77 3453 3459
* 3429 1
* 1 3429
= 3461 3462
spec 66 18 427
spec 3463 1 3464
subst 3431 3432 77 3460 3465
gen 3466
gen 3467
gen 3468
mp 81 3428 3469
intro 3470
* 17 2460
* 17 176
+ 69 3473
= 3472 3474
imp 72 3475
all 3476
* 5 2227
+ 59 3351
= 3478 3479
ind 72
* 17 2229
= 3482 1
= 69 1
+ 59 0
+ 69 0
= 3486 3399
refl 3485
law 3488
subst 3487 0 3351 3366 3489
= 1 3486
add0 59
law 3492
subst 3491 3485 59 3493 3489
subst 3484 3485 3479 3490 3494
= 3482 70
refl 3478
law 3497
subst 3496 2227 1 2233 3498
subst 3483 59 3479 3495 3499
mp 3480 3481 3500
* 112 2474
= 3502 1
* 17 9
s 18
* 112 3505
= 3506 1
+ 68 17
* 112 18
+ 3509 112
= 3510 1
+ 71 17
+ 3372 148
+ 3513 112
= 3514 1
+ 70 17
+ 69 3516
+ 148 112
+ 3372 3518
+ 3372 1
= 3519 3520
* 112 6
= 1 3522
mulS 17 1
law 3524
refl 3473
law 3526
subst 3523 3473 3516 3525 3527
refl 3517
law 3529
subst 3521 3516 3473 3528 3530
+ 3513 1
+ 3372 3440
= 3532 3533
* 127 112
+ 3535 5
+ 3536 1
+ 3535 8
= 3537 3538
all 3539
spec 23 69 427
spec 3540 70 3541
spec 3534 17 3542
subst 3515 3517 3474 3531 3543
= 3510 1546
refl 3508
law 3546
subst 3545 68 71 427 3547
subst 3511 3512 3474 3544 3548
mulS 17 8
law 3550
subst 3507 3508 3474 3549 3551
= 3502 2839
addS 5 1
law 3554
refl 3472
law 3556
subst 3553 2460 9 3555 3557
subst 3503 3504 3474 3552 3558
intro 3559
gen 3560
mp 3477 3501 3561
gen 3562
gen 3563
mp 75 3471 3564
intro 3565
* 176 5
= 3338 3567
imp 65 3568
all 3569
= 3344 48
ind 65
= 3351 1
* 0 5
= 1 3574
spec 49 1 427
refl 48
law 3577
subst 3575 48 0 3576 3578
subst 3573 0 48 3579 3356
mp 3571 3572 3580
= 3388 1
= 3385 1
+ 64 5
* 6 17
= 1 3585
spec 62 1 427
spec 61 5 3587
refl 3567
law 3589
subst 3586 3567 3584 3588 3590
= 3385 42
refl 3383
law 3593
subst 3592 59 64 427 3594
subst 3583 3584 3567 3591 3595
subst 3582 3383 3567 3596 3391
intro 3597
gen 3598
mp 3570 3581 3599
gen 3600
mp 67 3566 3601
intro 3602
* 6 176
+ 3338 176
= 3604 3605
imp 61 3606
all 3607
* 176 0
+ 3344 0
= 3609 3610
ind 61
* 6 0
= 3613 1
+ 3351 0
= 1 3615
add0 3344
law 3617
refl 3610
law 3619
subst 3616 3610 3344 3618 3620
subst 3350 3344 3610 3621 3359
mul0 176
law 3623
subst 3614 0 3610 3622 3624
mp 3611 3612 3625
* 159 6
= 3627 1
+ 58 6
* 159 5
+ 3630 159
= 3631 1
+ 60 6
+ 69 5
+ 3634 159
= 3635 1
+ 60 5
s 3637
+ 3634 17
s 3639
= 3640 1
+ 3383 1
s 3642
+ 3385 5
s 3644
= 3645 1
+ 3383 176
+ 3385 6
= 3648 2462
refl 3647
law 3650
subst 3649 3383 3338 3394 3651
= 1 3648
addS 3383 1
law 3654
subst 3653 3647 3643 3655 3651
subst 3646 3647 3605 3652 3656
= 3640 176
+ 3634 1
+ 3399 5
= 3659 3660
+ 3372 5
+ 3662 1
+ 3520 5
= 3663 3664
all 3665
spec 29 59 427
spec 3666 1 3667
spec 3661 5 3668
refl 3638
law 3670
subst 3658 3637 3642 3669 3671
subst 3641 3643 3605 3657 3672
addS 60 5
law 3674
subst 3636 3638 3605 3673 3675
= 3631 2466
refl 3629
law 3678
subst 3677 58 60 427 3679
subst 3632 3633 3605 3676 3680
mulS 6 1
law 3682
subst 3628 3629 3605 3681 3683
intro 3684
gen 3685
mp 3608 3626 3686
gen 3687
mp 63 3603 3688
intro 3689
* 51 176
= 3691 176
imp 56 3692
all 3693
* 51 0
= 3695 0
ind 56
mul0 51
law 3698
mp 3696 3697 3699
* 51 6
= 3701 1
+ 55 51
+ 331 51
= 3704 1
+ 55 0
s 3706
+ 331 0
s 3708
= 3709 1
s 55
= 332 176
refl 3711
law 3713
subst 3712 55 1 427 3714
= 3709 176
add0 55
law 3717
refl 3707
law 3719
subst 3716 3706 55 3718 3720
subst 3710 3711 176 3715 3721
addS 55 0
law 3723
subst 3705 3707 176 3722 3724
mulS 51 1
law 3726
subst 3702 3703 176 3725 3727
intro 3728
gen 3729
mp 3694 3700 3730
mp 57 3690 3731
intro 3732
* 5 51
= 3734 1
+ 3344 1
+ 3351 5
= 3737 1
= 3737 13
refl 3736
law 3740
subst 3739 3344 0 3356 3741
subst 3738 2 1 3324 3742
mulS 1 0
law 3744
subst 3735 3736 1 3743 3745
gen 3746
mp 54 3733 3747
intro 3748
* 0 176
= 3750 0
imp 49 3751
all 3752
* 0 0
= 3754 0
ind 49
mul0 0
law 3757
mp 3755 3756 3758
* 0 6
= 3760 1
+ 48 0
+ 3574 0
= 3763 1
add0 48
law 3765
subst 3764 48 0 427 3766
mulS 0 1
law 3768
subst 3761 3762 0 3767 3769
intro 3770
gen 3771
mp 3753 3759 3772
mp 50 3749 3773
intro 3774
= 113 25
imp 3776 1542
= 128 8
= 127 5
imp 3778 3779
all 3780
spec 40 17 427
spec 3781 5 3782
spec 3777 1 3783
= 135 1
= 2578 1
spec 14 5 2222
subst 3786 13 8 3787 427
subst 3785 42 8 3788 2621
mp 36 3784 3789
intro 3790
gen 3791
gen 3792
gen 3793
mp 47 3775 3794
intro 3795
+ 17 176
= 3797 2460
imp 3798 37
imp 38 3799
all 3800
= 2229 2227
imp 3802 104
ind 38
subst 3304 2227 1 2233 427
subst 1374 2229 1 3805 2483
intro 3806
mp 3803 3804 3807
= 2573 9
inj 25 8
law 3810
+ 112 6
= 3812 1
subst 3813 2460 9 3555 427
= 1 3812
addS 17 1
law 3816
refl 3797
law 3818
subst 3815 3797 2573 3817 3819
subst 2576 3797 9 3814 3820
mp 3809 3811 3821
mp 36 427 3822
intro 3823
intro 3824
gen 3825
mp 3801 3808 3826
gen 3827
gen 3828
mp 41 3796 3829
intro 3830
+ 112 18
= 3832 1
+ 3429 5
= 3834 1
+ 3112 1
+ 17 112
+ 3837 1
+ 17 113
= 3838 3839
spec 3090 17 3091
spec 3840 1 3841
= 3834 13
spec 2589 5 2590
refl 19
law 3845
subst 3843 18 3112 3844 3846
subst 3835 3836 31 3842 3847
= 1 3834
+ 3429 1
+ 112 25
= 3850 3851
= 3228 3133
all 3853
spec 23 17 427
spec 3854 5 3855
spec 3852 1 3856
subst 3849 19 20 3857 3846
subst 3833 19 31 3848 3858
gen 3859
gen 3860
gen 3861
mp 35 3831 3862
intro 3863
+ 17 13
+ 135 17
= 1 3866
spec 3854 1 3855
spec 3089 5 3868
refl 26
law 3870
subst 3867 26 3865 3869 3871
= 3832 113
refl 20
law 3874
subst 3873 8 13 2494 3875
subst 3833 3865 26 3872 3876
subst 3835 20 26 3877 3857
gen 3878
gen 3879
gen 3880
mp 30 3864 3881
intro 3882
+ 18 176
+ 17 2460
= 3884 3885
imp 21 3886
all 3887
+ 8 0
+ 5 2227
= 3889 3890
ind 21
+ 18 0
= 3893 1
= 18 25
= 1 2229
refl 2227
law 3897
subst 3896 2227 1 2233 3898
refl 8
law 3900
subst 3895 1 2227 3899 3901
add0 8
law 3903
subst 3894 8 3890 3902 3904
mp 3891 3892 3905
+ 3429 6
= 3907 1
s 19
s 3834
= 3910 1
s 20
s 3832
= 3913 1
+ 17 9
+ 112 3505
= 3916 113
= 1 2474
subst 3918 2460 9 3555 2542
refl 3915
law 3920
subst 3917 9 2460 3919 3921
= 1 3916
addS 17 8
law 3924
subst 3923 3915 3912 3925 3921
subst 3914 3915 3885 3922 3926
= 3910 176
refl 3909
law 3929
subst 3928 19 20 427 3930
subst 3911 3912 3885 3927 3931
addS 18 1
law 3933
subst 3908 3909 3885 3932 3934
intro 3935
gen 3936
mp 3888 3906 3937
gen 3938
gen 3939
mp 24 3883 3940
intro 3941
+ 176 5
= 2460 3943
imp 14 3944
all 3945
= 2227 2
ind 14
+ 0 5
= 1 3949
refl 2
law 3951
subst 3950 2 1 3324 3952
subst 3302 1 2 3953 2233
mp 3947 3948 3954
= 3505 1
s 13
+ 6 17
= 1 3958
spec 11 1 427
spec 10 5 3960
refl 3943
law 3962
subst 3959 3943 3957 3961 3963
= 3505 176
refl 9
law 3966
subst 3965 8 13 427 3967
subst 3956 3957 3943 3964 3968
subst 2475 9 3943 3969 3555
intro 3970
gen 3971
mp 3946 3955 3972
gen 3973
mp 16 3942 3974
intro 3975
+ 6 176
s 2460
= 3977 3978
imp 10 3979
all 3980
+ 176 0
= 3982 2228
ind 10
+ 6 0
= 3985 1
subst 2424 1 2227 3899 2449
add0 176
law 3988
subst 3986 176 2228 3987 3989
mp 3983 3984 3990
+ 159 6
= 3992 1
s 7
s 2476
= 3995 1
s 9
s 3505
= 3998 176
refl 3997
law 4000
subst 3999 9 2460 3919 4001
= 3995 176
refl 3994
law 4004
subst 4003 7 9 427 4005
subst 3996 3997 3978 4002 4006
addS 6 1
law 4008
subst 3993 3994 3978 4007 4009
intro 4010
gen 4011
mp 3981 3991 4012
gen 4013
mp 12 3976 4014
intro 4015
+ 0 176
= 4017 176
imp 3 4018
all 4019
+ 0 0
= 4021 0
ind 3
add0 0
law 4024
mp 4022 4023 4025
+ 0 6
= 4027 1
s 2
s 3949
= 4030 176
refl 4029
law 4032
subst 4031 2 1 427 4033
addS 0 1
law 4035
subst 4028 4029 176 4034 4036
intro 4037
gen 4038
mp 4020 4026 4039
mp 4 4016 4040"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ n2)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n5)) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ n2))) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n5)))) ∧ (n3 = (n4 * n5))))))))))) :=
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
