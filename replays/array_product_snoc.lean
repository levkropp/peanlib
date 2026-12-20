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
v n4
s 23
+ 24 3
v n5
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
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
v n3
s 52
* 53 23
s 54
= 51 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 26 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
v n9
* 53 69
s 70
= 44 71
imp 72 9
all 73
imp 74 9
v n10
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
s 53
* 89 23
s 90
= 88 91
imp 92 9
all 93
imp 94 9
* 3 91
+ 96 86
= 26 97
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
imp 49 116
all 117
imp 118 9
imp 42 119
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
= 44 55
imp 131 9
all 132
imp 133 9
+ 60 5
= 26 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
* 23 52
s 143
+ 144 3
s 27
* 146 5
s 147
= 145 148
imp 149 9
all 150
imp 151 9
* 3 148
+ 153 143
= 13 154
imp 155 9
all 156
imp 157 9
imp 158 9
imp 152 159
imp 160 9
s 45
= 44 162
imp 163 9
all 164
imp 165 9
imp 166 116
all 167
imp 168 9
imp 161 169
imp 170 9
imp 171 9
imp 22 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 142 180
imp 130 181
all 182
all 183
all 184
all 185
all 186"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
* 563 5
s 734
= 562 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 127
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 7 512
imp 749 89
all 750
imp 751 89
v n9
* 283 753
s 754
= 7 755
imp 756 89
all 757
imp 758 89
v n10
* 1 755
+ 761 5
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 759 767
imp 768 89
+ 407 1
s 283
* 771 127
s 772
= 770 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 69
= 364 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 786 89
imp 769 787
imp 788 89
imp 789 89
imp 469 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 752 798
all 799
imp 800 89
imp 748 801
imp 802 89
imp 803 89
imp 733 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
hyp
* 364 127
s 813
+ 814 1
s 512
s 816
* 817 5
s 818
= 815 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 813
= 17 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
s 519
= 7 833
imp 834 89
all 835
imp 836 89
* 283 760
s 838
= 7 839
imp 840 89
all 841
imp 842 89
v n11
* 1 839
+ 845 5
= 844 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 843 851
imp 852 89
imp 853 787
imp 854 89
imp 855 89
imp 469 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 837 864
all 865
imp 866 89
imp 832 867
imp 868 89
imp 869 89
imp 733 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
* 512 364
s 879
+ 880 1
s 833
* 882 5
s 883
= 881 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 879
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
s 690
= 7 898
imp 899 89
all 900
imp 901 89
* 283 844
s 903
= 7 904
imp 905 89
all 906
imp 907 89
v n12
* 1 904
+ 910 5
= 909 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 908 916
imp 917 89
imp 918 787
imp 919 89
imp 920 89
imp 469 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 902 929
all 930
imp 931 89
imp 897 932
imp 933 89
imp 934 89
imp 733 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
s 753
= 169 944
imp 945 89
all 946
imp 947 89
= 7 381
imp 949 89
all 950
imp 951 89
* 1 381
+ 953 5
= 512 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 325
imp 948 962
all 963
all 964
imp 965 89
imp 897 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
s 898
* 974 5
s 975
= 665 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 112
= 17 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
s 760
= 169 990
imp 991 89
all 992
imp 993 89
imp 528 325
imp 994 995
all 996
all 997
imp 998 89
imp 989 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 753 692
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 689 1012
imp 1013 89
imp 1014 325
imp 683 1015
all 1016
all 1017
imp 1018 89
imp 679 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
all 1027
all 1028
spec 715 5 812
spec 1029 1 1030
spec 713 561 1031
spec 1007 348 1032
* 519 512
s 1034
+ 1035 1
= 1036 976
imp 1037 89
all 1038
imp 1039 89
+ 981 1034
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
= 7 944
imp 1049 89
all 1050
imp 1051 89
* 283 909
s 1053
= 7 1054
imp 1055 89
all 1056
imp 1057 89
v n13
* 1 1054
+ 1060 5
= 1059 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1058 1066
imp 1067 89
imp 1068 787
imp 1069 89
imp 1070 89
imp 469 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1052 1079
all 1080
imp 1081 89
imp 1048 1082
imp 1083 89
imp 1084 89
imp 733 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
* 690 519
s 1094
+ 1095 1
s 944
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
= 7 990
imp 1113 89
all 1114
imp 1115 89
* 283 1059
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
v n14
* 1 1118
+ 1124 5
= 1123 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1122 1130
imp 1131 89
imp 1132 787
imp 1133 89
imp 1134 89
imp 469 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1116 1143
all 1144
imp 1145 89
imp 1112 1146
imp 1147 89
imp 1148 89
imp 733 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
= 112 726
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 724 1162
imp 1163 89
= 112 1041
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1040 1169
imp 1170 89
= 512 462
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 460 1176
imp 1177 89
= 512 779
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 777 1183
imp 1184 89
imp 1185 89
imp 1068 1186
imp 1187 89
imp 1188 89
imp 1178 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1052 1197
all 1198
imp 1199 89
imp 1171 1200
imp 1201 89
imp 1202 89
imp 1164 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
spec 1155 5 812
spec 1206 1 812
* 51 112
s 1211
= 718 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 51
= 127 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
= 216 833
imp 1226 89
all 1227
imp 1228 89
= 216 898
imp 1230 89
all 1231
imp 1232 89
* 51 127
s 1234
= 7 1235
imp 1236 89
all 1237
imp 1238 89
* 1 1235
+ 1240 5
= 364 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1239 1246
imp 1247 89
* 51 17
s 1249
= 7 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 5
= 112 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
imp 1248 1263
imp 1233 1264
spec 964 0 812
spec 1265 51 1266
spec 220 512 812
mp 1229 1267 1268
mp 1225 1269 812
mp 733 812 1270
mp 897 812 812
= 1 519
imp 1273 89
= 7 690
imp 1275 89
all 1276
imp 1277 89
* 283 512
s 1279
= 169 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 17
= 519 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
* 771 512
s 1294
= 770 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 69
= 519 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 918 1309
imp 1310 89
imp 1311 89
imp 1293 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
= 7 753
imp 1320 89
all 1321
imp 1322 89
* 283 519
s 1324
= 169 1325
imp 1326 89
all 1327
imp 1328 89
* 1 1325
+ 1330 17
= 690 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1329 1336
imp 1337 89
* 771 519
s 1339
= 770 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 69
= 690 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
imp 1353 89
imp 1068 1354
imp 1355 89
imp 1356 89
imp 1338 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1323 1365
spec 1366 1 812
mp 1278 1367 812
* 561 364
s 1369
= 169 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 17
= 512 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
* 561 909
s 1384
= 7 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 5
= 1059 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
s 561
* 1399 364
s 1400
= 770 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 69
= 512 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 1383 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
* 563 512
s 1427
= 169 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 17
= 519 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
* 563 1059
s 1442
= 7 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 5
= 1123 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
s 563
* 1457 512
s 1458
= 770 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 69
= 519 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1456 1473
imp 1474 89
imp 1475 89
imp 1441 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
= 665 1370
imp 1485 89
all 1486
imp 1487 89
+ 1375 112
= 512 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
s 148
+ 1497 1
= 1498 1401
imp 1499 89
all 1500
imp 1501 89
+ 1406 148
= 512 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1398 1511
imp 1512 89
imp 1513 89
imp 1496 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
spec 1482 5 812
spec 1517 1 812
= 665 990
imp 1522 89
all 1523
imp 1524 89
s 844
= 562 1526
imp 1527 89
all 1528
imp 1529 89
* 561 519
s 1531
= 7 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 5
= 690 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
= 7 1370
imp 1546 89
all 1547
imp 1548 89
+ 1375 5
= 512 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1545 1557
imp 1530 1558
s 909
= 169 1560
imp 1561 89
all 1562
imp 1563 89
* 168 690
s 1565
= 7 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 5
= 753 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 528
imp 1564 1580
all 1581
spec 1582 17 812
spec 1559 5 1583
mp 1525 1584 812
mp 1293 1585 812
mp 469 812 1586
mp 918 812 812
+ 771 1
= 1589 990
imp 1590 89
all 1591
imp 1592 89
+ 1399 1
= 1594 1526
imp 1595 89
all 1596
imp 1597 89
* 1399 519
s 1599
= 7 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 5
= 690 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
= 7 1401
imp 1614 89
all 1615
imp 1616 89
+ 1406 5
= 512 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1613 1625
imp 1598 1626
spec 1582 168 812
spec 1627 59 1628
= 665 760
imp 1630 89
all 1631
imp 1632 89
= 562 5
imp 1634 89
all 1635
imp 1636 89
= 1594 6
imp 1638 89
all 1639
imp 1640 89
imp 1637 1641
spec 175 168 812
spec 1642 753 1643
mp 1633 1644 812
mp 1593 1629 1645
mp 1308 1646 812
mp 786 1588 1647
intro 1648
mp 920 1587 1649
intro 1650
mp 923 1521 1651
intro 1652
mp 1519 1520 1653
intro 1654
intro 1655
mp 1308 812 812
intro 1657
intro 1658
mp 1310 812 1659
intro 1660
dne 1661
mp 1308 1656 1662
intro 1663
intro 1588
intro 1665
mp 1310 812 1666
intro 1667
dne 1668
mp 918 1664 1669
intro 1670
mp 1311 812 812
intro 1672
intro 1673
mp 1313 812 1674
intro 1675
dne 1676
mp 1311 1671 1677
intro 1678
mp 1293 812 812
intro 1680
intro 1681
mp 1313 812 1682
intro 1683
dne 1684
mp 1293 1679 1685
intro 1686
mp 1314 1687 812
mp 1484 812 1688
intro 1689
gen 1690
mp 1316 812 1691
intro 1692
dne 1693
mp 1426 812 1694
intro 1695
gen 1696
mp 1319 1368 1697
intro 1698
dne 1699
intro 1700
= 8 690
imp 1702 89
all 1703
imp 1704 89
spec 210 1 812
spec 209 519 1706
spec 252 1 812
spec 251 519 1708
mp 902 1709 812
mp 1705 1707 1710
mp 1274 1711 812
mp 1278 1701 1712
mp 929 812 1713
intro 1714
= 169 384
imp 1716 89
all 1717
imp 1718 89
* 1 384
+ 1720 17
= 512 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
* 771 364
s 1729
= 770 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 69
= 512 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
imp 1068 1744
imp 1745 89
imp 1746 89
imp 1728 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 1 5
refl 1
law 1757
subst 1756 1 519 812 1758
+ 898 1
* 944 112
s 1761
= 1760 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 690
= 127 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
* 944 760
s 1776
= 7 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 5
= 844 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
* 690 5
s 1791
+ 1792 1
* 1097 112
s 1794
= 1793 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 1791
= 127 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 89
imp 1790 1809
imp 1810 89
imp 1811 89
imp 1775 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
* 990 127
s 1818
= 169 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 17
= 364 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
* 990 844
s 1833
= 7 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 5
= 909 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
s 990
* 1848 127
s 1849
= 770 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 69
= 364 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1847 1864
imp 1865 89
imp 1866 89
imp 1832 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
spec 1873 512 812
+ 833 1
* 898 17
s 1876
= 1875 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 519
= 112 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
+ 816 1
* 898 753
s 1892
= 1891 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 512
= 760 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
* 974 17
s 1907
= 1036 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 1034
= 112 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
imp 1921 89
imp 1906 1922
imp 1923 89
imp 1924 89
imp 1890 1925
imp 1926 89
spec 1815 364 812
* 898 127
s 1929
= 1875 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 519
= 364 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
= 1760 898
imp 1944 89
all 1945
imp 1946 89
+ 944 1
= 1948 944
imp 1949 89
all 1950
imp 1951 89
* 944 364
s 1953
= 7 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 5
= 512 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
= 7 1762
imp 1968 89
all 1969
imp 1970 89
+ 1767 5
= 127 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1967 1979
imp 1952 1980
= 364 643
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 641 1986
imp 1987 89
imp 528 1988
imp 994 1989
all 1990
spec 1991 519 812
spec 1981 512 1992
spec 92 833 812
mp 1947 1993 1994
mp 1943 1995 812
mp 1890 812 1996
mp 1906 812 812
mp 1921 1998 812
intro 1999
mp 1924 1997 2000
intro 2001
mp 1927 1928 2002
intro 2003
mp 1817 1874 2004
intro 2005
subst 1755 519 1 1759 2006
mp 929 812 2007
intro 2008
mp 1274 1715 2009
intro 2010
dne 2011
intro 2012
gen 2013
mp 931 1272 2014
intro 2015
mp 934 1271 2016
intro 2017
mp 937 1210 2018
intro 2019
mp 1208 1209 2020
intro 2021
intro 2022
mp 965 812 812
intro 2024
intro 2025
mp 967 812 2026
intro 2027
dne 2028
mp 965 2023 2029
intro 2030
intro 1272
intro 2032
mp 967 812 2033
intro 2034
dne 2035
mp 897 2031 2036
intro 2037
mp 968 2038 812
mp 1157 812 2039
intro 2040
gen 2041
mp 970 812 2042
intro 2043
dne 2044
mp 1093 812 2045
intro 2046
gen 2047
mp 973 1033 2048
intro 2049
dne 2050
intro 2051
mp 800 812 812
intro 2053
intro 2054
mp 802 812 2055
intro 2056
dne 2057
mp 800 2052 2058
intro 2059
mp 748 812 812
intro 2061
intro 2062
mp 802 812 2063
intro 2064
dne 2065
mp 748 2060 2066
intro 2067
mp 803 812 812
intro 2069
intro 2070
mp 805 812 2071
intro 2072
dne 2073
mp 803 2068 2074
intro 2075
mp 733 812 812
intro 2077
intro 2078
mp 805 812 2079
intro 2080
dne 2081
mp 733 2076 2082
intro 2083
mp 806 2084 812
mp 943 812 2085
intro 2086
gen 2087
mp 808 812 2088
intro 2089
dne 2090
mp 878 812 2091
intro 2092
gen 2093
mp 811 812 2094
intro 2095
dne 2096
intro 2097
intro 2098
gen 2099
gen 2100
gen 2101
gen 2102
gen 2103
intro 2104
imp 363 268
imp 229 2106
all 2107
+ 364 17
+ 2109 1
= 2110 5
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 229 2118
imp 2119 89
imp 2120 89
all 2121
+ 512 112
+ 2123 1
= 2124 5
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 271 2129
imp 2130 89
imp 2131 89
imp 229 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
spec 281 113 812
spec 2137 5 2138
= 169 519
imp 2140 89
all 2141
imp 2142 89
imp 1579 325
imp 2143 2144
all 2145
all 2146
imp 2147 89
imp 748 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 699 650
imp 683 2157
all 2158
all 2159
imp 2160 89
all 2161
+ 364 1
= 2163 5
imp 2164 89
all 2165
imp 2166 89
= 8 364
imp 2168 89
all 2169
imp 2170 89
imp 2171 268
imp 229 2172
all 2173
+ 512 1
= 2175 5
imp 2176 89
all 2177
imp 2178 89
imp 1579 650
imp 2143 2180
all 2181
all 2182
imp 2183 89
all 2184
imp 2185 89
imp 2179 2186
imp 2174 2187
imp 229 2188
+ 519 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
* 168 753
s 2195
= 7 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 5
= 760 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 650
imp 511 2210
all 2211
all 2212
imp 2213 89
all 2214
imp 2215 89
imp 2194 2216
imp 271 2217
imp 229 2218
all 2219
+ 690 1
= 2221 5
imp 2222 89
all 2223
imp 2224 89
= 844 521
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 518 2230
imp 2231 89
imp 2232 650
imp 511 2233
all 2234
all 2235
imp 2236 89
all 2237
imp 2238 89
imp 2225 2239
imp 271 2240
imp 229 2241
all 2242
all 2243
spec 663 127 812
spec 2244 112 2245
spec 2220 17 2246
spec 2189 1 2247
mp 229 2248 812
mp 2108 2249 812
= 2163 2109
imp 2251 89
all 2252
imp 2253 89
= 2175 2123
imp 2255 89
all 2256
imp 2257 89
imp 2128 2179
imp 2258 2259
= 2190 17
imp 2261 89
all 2262
imp 2263 89
imp 108 2194
imp 2264 2265
all 2266
+ 127 5
spec 125 127 812
spec 2267 2268 2269
spec 2260 1 2270
= 2268 2268
spec 2252 5 812
refl 2268
law 2274
mp 2272 2273 2275
intro 2276
mp 2254 2271 2277
mp 2114 2278 812
mp 2167 2250 2279
+ 563 1
* 816 5
s 2282
= 2281 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 364
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
= 169 690
imp 2297 89
all 2298
imp 2299 89
imp 2209 325
imp 2300 2301
all 2302
all 2303
imp 2304 89
imp 2296 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
* 563 112
s 2314
= 562 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 127
= 5 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
= 127 954
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 952 2333
imp 2334 89
= 112 954
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 952 2340
imp 2341 89
imp 2335 2342
imp 2143 2343
all 2344
all 2345
imp 2346 89
imp 2328 2347
imp 2348 89
imp 2349 89
all 2350
imp 2171 416
imp 229 2352
all 2353
= 8 512
imp 2355 89
all 2356
imp 2357 89
imp 2358 497
imp 229 2359
all 2360
* 816 127
s 2362
= 169 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 17
= 5 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
= 364 521
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 518 2381
imp 2382 89
imp 2383 535
imp 2300 2384
all 2385
all 2386
imp 2387 89
imp 2376 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 264 2393
imp 2361 2394
imp 493 2395
imp 264 368
imp 229 2397
all 2398
= 5 1721
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 1719 2404
imp 2405 89
= 512 692
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 689 2411
imp 2412 89
= 112 692
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 689 2418
imp 2419 89
imp 2413 2420
imp 511 2421
all 2422
all 2423
imp 2424 89
imp 2406 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 363 2430
imp 2399 2431
imp 359 2432
all 2433
spec 551 1 812
spec 550 5 2435
spec 2434 112 2436
spec 2396 17 2437
mp 225 2438 812
mp 2354 2439 812
= 2124 17
imp 2441 89
all 2442
imp 2443 89
= 113 2123
imp 2445 89
all 2446
imp 2447 89
+ 519 127
= 128 2449
imp 2450 89
all 2451
imp 2452 89
+ 2449 1
= 2454 5
imp 2455 89
all 2456
imp 2457 89
imp 2458 635
imp 2453 2459
= 2163 17
imp 2461 89
all 2462
imp 2463 89
imp 108 2167
imp 2464 2465
all 2466
spec 125 17 812
spec 2467 2109 2468
spec 2460 5 2469
+ 17 364
= 2471 2109
spec 2446 364 812
+ 1 112
= 113 2474
spec 15 17 812
spec 2475 364 2476
mp 2472 2473 2477
intro 2478
mp 2448 2470 2479
mp 2444 2480 812
mp 117 2440 2481
* 833 5
s 2483
= 1891 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 512
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
= 169 753
imp 2498 89
all 2499
imp 2500 89
* 168 760
s 2502
= 7 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 5
= 844 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 325
imp 2501 2517
all 2518
all 2519
imp 2520 89
imp 2497 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
spec 2527 1 812
imp 1579 2342
imp 2143 2531
all 2532
all 2533
imp 2534 89
imp 2328 2535
imp 2536 89
spec 2308 17 812
mp 2328 812 812
= 665 690
imp 2540 89
all 2541
imp 2542 89
= 7 1280
imp 2544 89
all 2545
imp 2546 89
+ 1285 5
= 364 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
= 127 2548
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2547 2560
imp 2561 89
imp 2555 2562
imp 2543 2563
= 364 692
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 689 2569
imp 2570 89
imp 2413 2571
imp 2501 2572
all 2573
spec 2574 5 812
spec 2564 1 2575
mp 2143 2576 812
imp 769 2555
imp 2543 2578
imp 2516 2413
imp 2501 2580
all 2581
spec 2582 5 812
spec 2579 1 2583
mp 2143 2584 812
mp 1579 2585 812
mp 2335 2577 2586
intro 2587
intro 2588
gen 2589
gen 2590
mp 2534 2539 2591
intro 2592
mp 2537 2538 2593
intro 2594
mp 2310 2530 2595
intro 2596
intro 2597
mp 2346 812 812
intro 2599
intro 2600
mp 2348 812 2601
intro 2602
dne 2603
mp 2346 2598 2604
intro 2605
intro 2539
intro 2607
mp 2348 812 2608
intro 2609
dne 2610
mp 2328 2606 2611
intro 2612
mp 2349 2613 812
mp 2529 812 2614
intro 2615
gen 2616
mp 2351 2482 2617
intro 2618
dne 2619
mp 2313 812 2620
intro 2621
gen 2622
mp 2162 2280 2623
intro 2624
dne 2625
intro 2626
mp 2114 812 812
intro 2628
intro 2629
mp 2116 812 2630
intro 2631
dne 2632
mp 2114 2627 2633
intro 2634
mp 2108 812 812
intro 2636
intro 2637
mp 2116 812 2638
intro 2639
dne 2640
mp 2108 2635 2641
intro 2642
mp 2117 812 812
intro 2644
intro 2645
mp 2119 812 2646
intro 2647
dne 2648
mp 2117 2643 2649
intro 2650
mp 229 812 812
intro 2652
intro 2653
mp 2119 812 2654
intro 2655
dne 2656
mp 229 2651 2657
intro 2658
mp 2120 2659 812
mp 2156 812 2660
intro 2661
gen 2662
mp 2122 2139 2663
intro 2664
dne 2665
gen 2666
gen 2667
gen 2668
gen 2669
mp 716 2105 2670
intro 2671
= 169 127
imp 2673 89
all 2674
imp 2675 89
imp 699 2342
imp 2676 2677
all 2678
all 2679
imp 2680 89
all 2681
imp 2682 89
imp 264 2683
all 2684
= 25 17
imp 2686 89
all 2687
imp 2688 89
spec 2684 5 812
spec 92 5 812
mp 2689 2690 2691
intro 2692
= 169 561
imp 2694 89
all 2695
imp 2696 89
imp 2697 2677
all 2698
all 2699
imp 2700 89
all 2701
imp 2702 89
imp 423 2703
imp 2684 2704
all 2705
= 2 17
imp 2707 89
all 2708
imp 2709 89
= 169 0
imp 2711 89
all 2712
imp 2713 89
imp 2714 651
all 2715
all 2716
imp 2717 89
all 2718
imp 2719 89
imp 2710 2720
ind 2684
= 0 318
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 307 2727
imp 2728 89
imp 961 2729
imp 2714 2730
all 2731
all 2732
spec 2718 0 812
= 169 17
imp 2735 89
all 2736
imp 2737 89
spec 181 5 812
= 665 0
imp 2740 89
all 2741
imp 2742 89
= 665 5
imp 2744 89
all 2745
imp 2746 89
imp 97 2747
imp 2743 2748
= 562 17
imp 2750 89
all 2751
imp 2752 89
imp 108 1637
imp 2753 2754
all 2755
spec 125 6 812
spec 2756 0 2757
spec 2749 5 2758
mp 2714 2759 812
spec 97 5 812
mp 2710 2760 2761
mp 2738 2739 2762
intro 2763
dne 2764
intro 2765
intro 2766
gen 2767
gen 2768
mp 2733 2734 2769
intro 2770
intro 2771
mp 2721 2722 2772
mp 264 812 812
= 169 563
imp 2775 89
all 2776
imp 2777 89
imp 1579 535
imp 2778 2779
all 2780
all 2781
imp 2782 89
all 2783
imp 2784 89
= 519 2548
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2547 2790
imp 2791 89
imp 2792 89
all 2793
imp 699 89
all 2795
imp 2796 89
= 753 318
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 307 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
all 2807
spec 335 364 812
spec 2808 127 2809
spec 2797 5 2810
= 169 816
imp 2812 89
all 2813
imp 2814 89
imp 2209 2420
imp 2815 2816
all 2817
all 2818
imp 2819 89
all 2820
imp 2821 89
= 5 1376
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 1374 2827
imp 2828 89
imp 2571 2420
imp 683 2830
all 2831
all 2832
imp 2833 89
imp 2829 2834
imp 2835 89
imp 2836 89
all 2837
= 216 364
imp 2839 89
all 2840
imp 2841 89
= 59 512
imp 2843 89
all 2844
imp 2845 89
imp 2171 2846
imp 229 2847
all 2848
= 5 1434
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 1432 2854
imp 2855 89
= 512 1572
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 1570 2861
imp 2862 89
= 112 1572
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 1570 2868
imp 2869 89
imp 2863 2870
imp 2143 2871
all 2872
all 2873
imp 2874 89
imp 2856 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2171 2880
imp 2849 2881
imp 2842 2882
= 216 512
imp 2884 89
all 2885
imp 2886 89
= 59 519
imp 2888 89
all 2889
imp 2890 89
imp 264 2891
imp 229 2892
all 2893
= 5 1331
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 1329 2899
imp 2900 89
= 519 2202
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2200 2906
imp 2907 89
= 112 2202
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2200 2913
imp 2914 89
imp 2908 2915
imp 511 2916
all 2917
all 2918
imp 2919 89
imp 2901 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2358 2925
imp 2894 2926
imp 2887 2927
all 2928
= 690 521
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 518 2934
imp 2935 89
imp 2936 535
imp 511 2937
all 2938
all 2939
imp 2940 89
imp 507 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 264 2946
imp 500 2947
imp 493 2948
all 2949
all 2950
spec 551 5 812
spec 2951 112 2952
spec 2929 17 2953
spec 2883 1 2954
mp 359 2955 812
= 8 519
imp 2957 89
all 2958
imp 2959 89
imp 2960 2846
imp 229 2961
spec 2962 1 812
mp 229 2963 812
= 128 512
imp 2965 89
all 2966
imp 2967 89
= 25 364
imp 2969 89
all 2970
imp 2971 89
imp 2167 108
imp 2972 2973
spec 125 1 812
spec 124 112 2975
spec 2974 364 2976
mp 363 2977 812
mp 2968 2978 812
mp 2358 2964 2979
intro 2980
intro 2981
gen 2982
mp 371 2956 2983
= 2190 127
imp 2985 89
all 2986
imp 2987 89
= 25 690
imp 2989 89
all 2990
imp 2991 89
imp 2225 108
imp 2992 2993
spec 124 512 2975
spec 2994 112 2995
imp 1545 1705
= 8 753
imp 2998 89
all 2999
imp 3000 89
imp 1579 3001
all 3002
= 760 318
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 307 3008
imp 3009 89
= 8 760
imp 3011 89
all 3012
imp 3013 89
imp 3010 3014
all 3015
all 3016
spec 556 512 812
spec 3017 364 3018
spec 3003 17 3019
spec 2997 1 3020
mp 2792 3021 812
mp 2960 2996 3022
mp 2988 3023 812
mp 363 2984 3024
= 169 833
imp 3026 89
all 3027
imp 3028 89
imp 2516 2870
imp 3029 3030
all 3031
all 3032
imp 3033 89
all 3034
imp 3035 89
spec 3034 1 812
= 5 364
imp 3038 89
= 665 519
imp 3040 89
all 3041
imp 3042 89
* 283 690
s 3044
= 7 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 5
= 512 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
= 127 3051
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3049 3063
imp 3064 89
imp 3058 3065
imp 3043 3066
= 364 2202
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 2200 3072
imp 3073 89
imp 2908 3074
imp 2300 3075
all 3076
spec 3077 5 812
spec 3067 1 3078
mp 683 3079 812
imp 853 3058
imp 3043 3081
* 168 844
s 3083
= 7 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 5
= 909 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 2908
imp 2300 3098
all 3099
spec 3100 5 812
spec 3082 1 3101
mp 683 3102 812
mp 2209 3103 812
mp 2571 3080 3104
intro 3105
= 25 512
imp 3107 89
all 3108
imp 3109 89
= 17 1
imp 3111 89
imp 3112 2747
imp 121 3113
spec 210 5 812
spec 3114 364 3115
= 665 6
imp 3117 89
all 3118
imp 3119 89
imp 3120 121
spec 252 5 812
spec 3121 364 3122
mp 2815 3123 812
mp 3110 3116 3124
mp 3039 3125 812
mp 683 3106 3126
mp 2420 812 3127
intro 3128
* 6 690
s 3130
= 169 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 17
= 127 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
= 1 17
refl 5
law 3146
subst 3145 5 364 812 3147
* 816 753
s 3149
= 7 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 5
= 760 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
* 833 690
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 127 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
= 562 3150
imp 3179 89
all 3180
imp 3181 89
+ 3155 127
= 760 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
* 833 760
s 3191
= 2281 3192
imp 3193 89
all 3194
imp 3195 89
* 1 3192
+ 3197 364
= 844 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3196 3203
imp 3204 89
= 7 3192
imp 3206 89
all 3207
imp 3208 89
+ 3197 5
= 844 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
= 127 1
imp 3217 3218
imp 3205 3219
* 898 844
s 3221
= 169 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 17
= 909 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
= 7 3222
imp 3236 89
all 3237
imp 3238 89
+ 3227 5
= 909 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 3247 104
imp 3235 3248
all 3249
= 169 1054
imp 3251 89
all 3252
imp 3253 89
+ 1060 17
= 1059 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 1068 104
imp 3262 3263
all 3264
all 3265
= 1123 462
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 460 3271
imp 3272 89
= 1123 617
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 616 3278
imp 3279 89
imp 3280 104
imp 3273 3281
all 3282
all 3283
all 3284
spec 630 753 812
spec 3285 690 3286
spec 3266 364 3287
spec 3250 112 3288
spec 3220 1 3289
mp 3190 3290 812
mp 3163 3291 812
subst 3178 112 1 3292 812
intro 3293
* 6 760
s 3295
= 169 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 17
= 844 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
= 1 512
refl 364
law 3311
subst 3310 364 5 3148 3312
subst 3309 5 364 3313 812
mp 3163 3294 3314
subst 3144 364 5 3148 3315
mp 2420 812 3316
intro 3317
mp 3039 3129 3318
intro 3319
dne 3320
intro 3321
intro 3322
gen 3323
gen 3324
mp 2819 3037 3325
intro 3326
intro 3327
mp 2833 812 812
intro 3329
intro 3330
mp 2835 812 3331
intro 3332
dne 3333
mp 2833 3328 3334
intro 3335
mp 2829 812 812
intro 3337
intro 3338
mp 2835 812 3339
intro 3340
dne 3341
mp 2829 3336 3342
intro 3343
mp 2836 3344 812
mp 3036 812 3345
intro 3346
gen 3347
mp 2838 3025 3348
intro 3349
dne 3350
mp 2822 812 3351
intro 3352
gen 3353
mp 2794 2811 3354
intro 3355
dne 3356
mp 2785 812 3357
intro 3358
gen 3359
mp 2682 2774 3360
intro 3361
dne 3362
intro 3363
= 25 168
imp 3365 89
all 3366
imp 3367 89
imp 186 108
imp 3368 3369
spec 124 193 2975
spec 3370 17 3371
spec 102 1 812
mp 102 3372 3373
mp 423 3374 812
mp 264 3364 3375
intro 3376
intro 3377
gen 3378
mp 2706 2773 3379
mp 2685 2693 3380
intro 3381
intro 3382
intro 3383
gen 3384
gen 3385
gen 3386
gen 3387
mp 664 2672 3388
intro 3389
+ 470 5
= 3391 364
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 616 3396
imp 3397 89
+ 470 17
= 3399 364
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 460 3404
imp 3405 89
* 1370 1
+ 3407 112
= 3408 512
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 1488 3413
imp 3414 89
+ 3407 5
= 3416 512
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 1549 3421
imp 3422 89
imp 3423 3111
imp 3415 3424
* 1428 1
+ 3426 17
= 3427 519
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 1432 3432
imp 3433 89
= 7 1428
imp 3435 89
all 3436
imp 3437 89
+ 3426 5
= 3439 519
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 104
imp 3434 3447
all 3448
= 587 690
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 586 3454
imp 3455 89
= 289 690
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 287 3461
imp 3462 89
imp 3463 104
imp 3456 3464
all 3465
all 3466
spec 606 127 812
spec 3467 302 3468
spec 3449 5 3469
spec 3425 1 3470
imp 1557 3423
* 514 1
+ 3473 5
= 3474 519
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 518 3479
imp 3480 89
imp 528 3481
all 3482
= 690 318
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 307 3488
imp 3489 89
= 309 690
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 307 3495
imp 3496 89
imp 3490 3497
all 3498
all 3499
spec 611 127 812
spec 3500 112 3501
spec 3483 17 3502
spec 3472 5 3503
mp 469 3504 812
mp 3406 3471 3505
spec 3472 1 3503
mp 624 3507 812
mp 3398 3506 3508
intro 3509
intro 3510
gen 3511
gen 3512
gen 3513
gen 3514
gen 3515
mp 631 3390 3516
intro 3517
mp 307 812 812
intro 3519
intro 3520
mp 324 812 3521
intro 3522
dne 3523
mp 307 812 3524
mp 322 812 812
intro 3526
intro 3527
mp 324 812 3528
intro 3529
dne 3530
spec 3401 1 812
* 428 5
+ 3533 17
= 3534 1
= 1 364
refl 127
law 3537
subst 3536 127 318 812 3538
= 3534 42
= 470 461
spec 66 303 812
spec 3541 1 3542
refl 309
law 3544
subst 3540 308 317 3543 3545
subst 3535 318 127 3539 3546
mp 310 3532 3547
intro 3548
mp 3403 812 3549
intro 3550
gen 3551
mp 321 3531 3552
intro 3553
dne 3554
mp 313 3525 3555
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
gen 3561
mp 612 3518 3562
intro 3563
imp 573 89
all 3565
= 112 17
+ 568 17
= 569 3568
+ 1 127
= 3570 2474
= 127 112
imp 3571 3572
+ 1 364
= 3574 13
= 364 5
imp 3575 3576
all 3577
spec 46 112 812
spec 3578 17 3579
spec 3573 568 3580
* 563 17
+ 3582 127
= 3583 1
= 512 1
* 563 1
+ 3586 112
+ 3582 112
= 3587 3588
imp 264 3111
imp 121 3590
spec 214 5 812
spec 3591 1 3592
= 665 563
imp 3594 89
all 3595
imp 3596 89
= 562 816
imp 3598 89
all 3599
imp 3600 89
+ 734 112
= 3602 512
+ 3586 127
= 3604 512
imp 3605 204
imp 3603 3606
imp 3601 3607
= 2281 833
imp 3609 89
all 3610
imp 3611 89
+ 2282 127
= 3613 519
* 816 1
+ 3615 364
= 3616 519
imp 3617 204
imp 3614 3618
imp 3612 3619
all 3620
= 1891 898
imp 3622 89
all 3623
imp 3624 89
+ 2483 364
= 3626 690
* 833 1
+ 3628 17
= 3629 690
imp 3630 204
imp 3627 3631
imp 3625 3632
all 3633
all 3634
= 562 944
imp 3636 89
all 3637
imp 3638 89
* 898 5
+ 3640 112
= 3641 753
* 898 1
+ 3643 17
= 3644 753
imp 3645 204
imp 3642 3646
imp 3639 3647
all 3648
all 3649
all 3650
= 569 760
= 572 760
imp 3653 204
imp 3652 3654
imp 567 3655
all 3656
all 3657
all 3658
all 3659
spec 581 364 812
spec 3660 127 3661
spec 3651 17 3662
spec 3635 112 3663
spec 3621 1 3664
spec 3608 5 3665
mp 3597 3666 812
mp 573 3667 812
mp 570 3668 812
mp 108 3593 3669
= 2281 816
imp 3671 89
all 3672
imp 3673 89
= 3583 512
= 3587 512
imp 3676 264
imp 3675 3677
imp 3674 3678
= 1891 833
imp 3680 89
all 3681
imp 3682 89
+ 2282 364
= 3684 519
+ 3615 127
= 3686 519
imp 3687 204
imp 3685 3688
imp 3683 3689
all 3690
= 1875 898
imp 3692 89
all 3693
imp 3694 89
+ 2483 512
= 3696 690
imp 3697 3631
imp 3695 3698
all 3699
all 3700
spec 3651 112 3662
spec 3701 17 3702
spec 3691 5 3703
spec 3679 1 3704
mp 567 3705 812
mp 570 3706 812
mp 573 3707 812
mp 204 3670 3708
subst 3145 5 1 3709 3147
subst 1756 1 5 3710 1758
refl 3568
law 3712
subst 3589 5 1 3711 3713
= 1 3602
refl 572
law 3716
subst 3715 572 364 812 3717
subst 3585 572 3568 3714 3718
subst 3584 364 3568 3719 812
mp 3569 3581 3720
mp 3567 812 3721
intro 3722
gen 3723
mp 3566 812 3724
intro 3725
dne 3726
mp 37 812 3727
intro 3728
gen 3729
mp 590 812 3730
intro 3731
dne 3732
intro 3733
mp 598 812 812
intro 3735
intro 3736
mp 600 812 3737
intro 3738
dne 3739
mp 598 3734 3740
intro 3741
mp 287 812 812
intro 3743
intro 3744
mp 600 812 3745
intro 3746
dne 3747
mp 287 3742 3748
intro 3749
mp 601 3750 812
intro 3751
mp 591 812 812
intro 3753
intro 3754
mp 593 812 3755
intro 3756
dne 3757
mp 591 3752 3758
intro 3759
mp 586 812 812
intro 3761
intro 3762
mp 593 812 3763
intro 3764
dne 3765
mp 586 3760 3766
intro 3767
mp 594 3768 812
intro 3769
intro 3770
gen 3771
gen 3772
gen 3773
gen 3774
mp 607 3564 3775
intro 3776
s 3583
+ 3778 1
= 3779 3583
imp 3780 89
all 3781
imp 3782 89
spec 181 569 812
+ 3602 1
= 3785 3583
imp 3786 89
all 3787
imp 3788 89
= 3779 3602
imp 3790 89
all 3791
imp 3792 89
* 816 112
+ 3794 364
s 3795
+ 3796 1
* 816 17
+ 3798 127
= 3797 3799
imp 3800 89
all 3801
imp 3802 89
+ 3799 1
= 3804 5
imp 3805 89
all 3806
imp 3807 89
= 3797 5
imp 3809 89
all 3810
imp 3811 89
imp 3808 3812
imp 3803 3813
* 833 127
+ 3815 512
s 3816
+ 3817 1
= 3818 17
imp 3819 89
all 3820
imp 3821 89
= 3818 5
imp 3823 89
all 3824
imp 3825 89
imp 108 3826
imp 3822 3827
all 3828
s 569
spec 125 3830 812
spec 3829 572 3831
spec 3814 569 3832
+ 3582 563
+ 3834 1
= 3835 3602
imp 3836 89
all 3837
imp 3838 89
= 3779 3834
imp 3840 89
all 3841
imp 3842 89
+ 3794 816
= 3797 3844
imp 3845 89
all 3846
imp 3847 89
+ 3844 1
= 3849 5
imp 3850 89
all 3851
imp 3852 89
imp 3853 3812
imp 3848 3854
+ 568 561
spec 3829 3856 3831
spec 3855 572 3857
+ 3582 561
+ 3859 1
= 3860 3834
imp 3861 89
all 3862
imp 3863 89
= 3779 3859
imp 3865 89
all 3866
imp 3867 89
+ 3794 563
= 3797 3869
imp 3870 89
all 3871
imp 3872 89
+ 3869 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
imp 3878 3812
imp 3873 3879
+ 568 283
spec 3829 3881 3831
spec 3880 3856 3882
= 3830 3881
= 3778 1
imp 3885 3812
spec 110 3830 812
spec 3886 3881 3887
= 1 3859
addS 568 112
law 3890
refl 3881
law 3892
subst 3889 3881 3830 3891 3893
mp 3884 3888 3894
mp 3868 3883 3895
+ 3582 1
= 3897 3582
imp 3898 89
all 3899
imp 3900 89
+ 3794 1
= 3902 3794
imp 3903 89
all 3904
imp 3905 89
= 2281 5
imp 3907 89
all 3908
imp 3909 89
+ 3794 5
= 3874 3911
imp 3912 89
all 3913
imp 3914 89
imp 3910 3915
imp 3906 3916
+ 3815 1
= 3918 3815
imp 3919 89
all 3920
imp 3921 89
+ 3815 17
+ 3923 1
+ 3815 5
= 3924 3925
imp 3926 89
all 3927
imp 3928 89
imp 108 3929
imp 3922 3930
all 3931
* 898 364
+ 3933 1
= 3934 112
imp 3935 89
all 3936
imp 3937 89
+ 3933 17
+ 3939 1
= 3940 135
imp 3941 89
all 3942
imp 3943 89
imp 108 3944
imp 3938 3945
all 3946
all 3947
spec 144 568 812
spec 3948 568 3949
spec 3932 283 3950
spec 3917 561 3951
spec 92 568 812
mp 3901 3952 3953
mp 567 3954 812
mp 3864 3896 3955
mp 3843 3858 3956
+ 734 1
= 3958 3602
imp 3959 89
all 3960
imp 3961 89
= 3835 734
imp 3963 89
all 3964
imp 3965 89
= 3849 3798
imp 3967 89
all 3968
imp 3969 89
+ 3798 1
= 3971 5
imp 3972 89
all 3973
imp 3974 89
imp 3975 3853
imp 3970 3976
+ 3815 833
+ 3978 1
= 3979 17
imp 3980 89
all 3981
imp 3982 89
= 3979 5
imp 3984 89
all 3985
imp 3986 89
imp 108 3987
imp 3983 3988
all 3989
spec 125 3856 812
spec 3990 571 3991
spec 3977 572 3992
* 563 168
+ 3994 1
= 3995 734
imp 3996 89
all 3997
imp 3998 89
= 3835 3994
imp 4000 89
all 4001
imp 4002 89
* 816 283
= 3849 4004
imp 4005 89
all 4006
imp 4007 89
+ 4004 1
= 4009 5
imp 4010 89
all 4011
imp 4012 89
imp 4013 3853
imp 4008 4014
* 561 6
spec 3990 4016 3991
spec 4015 571 4017
= 3856 4016
= 3834 1
imp 4020 3853
spec 110 3856 812
spec 4021 4016 4022
= 1 3994
mulS 561 5
law 4025
refl 4016
law 4027
subst 4024 4016 3856 4026 4028
mp 4019 4023 4029
mp 4003 4018 4030
= 2281 563
imp 4032 89
all 4033
imp 4034 89
= 1891 816
imp 4036 89
all 4037
imp 4038 89
= 4009 2282
imp 4040 89
all 4041
imp 4042 89
imp 2747 4043
imp 4039 4044
= 1875 833
imp 4046 89
all 4047
imp 4048 89
* 833 17
+ 4050 1
= 4051 2483
imp 4052 89
all 4053
imp 4054 89
imp 108 4055
imp 4049 4056
all 4057
= 1760 112
imp 4059 89
all 4060
imp 4061 89
+ 1876 1
= 4063 148
imp 4064 89
all 4065
imp 4066 89
imp 108 4067
imp 4062 4068
all 4069
all 4070
spec 157 561 812
spec 4071 561 4072
spec 4058 6 4073
spec 4045 1 4074
spec 92 561 812
mp 4035 4075 4076
mp 186 4077 812
mp 3999 4031 4078
mp 3966 3993 4079
= 572 572
spec 3960 17 812
mp 4081 4082 3717
intro 4083
mp 3962 4080 4084
mp 3839 3957 4085
mp 3793 3833 4086
= 572 569
= 3602 1
imp 4089 3808
spec 110 572 812
spec 4090 569 4091
= 1 3583
refl 569
law 4094
subst 4093 569 364 812 4095
subst 4089 364 569 4096 812
mp 4088 4092 4097
mp 3789 4087 4098
mp 3783 3784 4099
intro 4100
imp 204 89
spec 559 1 812
spec 558 5 4103
mp 4102 4104 812
mp 186 4101 4105
intro 4106
dne 4107
intro 4108
intro 4109
intro 4110
gen 4111
gen 4112
gen 4113
gen 4114
gen 4115
gen 4116
mp 582 3777 4117
intro 4118
imp 1756 89
spec 209 5 1706
imp 272 264
spec 206 5 812
spec 4122 1 4123
mp 200 4124 812
mp 204 4121 4125
imp 3111 121
spec 110 5 812
spec 4127 1 4128
subst 1756 1 5 812 1758
mp 104 4129 4130
mp 108 812 4131
intro 4132
mp 4120 4126 4133
intro 4134
gen 4135
gen 4136
mp 560 4119 4137
intro 4138
+ 5 317
= 4140 127
spec 2970 317 812
* 5 428
+ 17 4143
= 4144 1
= 25 42
spec 15 5 812
spec 4146 317 4147
subst 4145 318 127 3539 4148
mp 4141 4142 4149
intro 4150
mp 2972 812 4151
intro 4152
gen 4153
mp 321 3531 4154
intro 4155
dne 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
mp 557 4139 4162
intro 4163
= 7 127
imp 4165 89
all 4166
imp 4167 89
* 6 364
s 4169
* 4170 1
* 1370 17
s 4172
= 4171 4173
imp 4174 89
all 4175
imp 4176 89
imp 4168 4177
all 4178
imp 4179 89
all 4180
imp 204 368
imp 229 4182
all 4183
* 6 512
s 4185
* 4186 1
* 1280 17
s 4188
= 4187 4189
imp 4190 89
all 4191
imp 4192 89
imp 423 4193
all 4194
imp 4195 89
all 4196
imp 4197 89
imp 4184 4198
imp 359 4199
spec 442 17 812
spec 4200 5 4201
mp 493 4202 812
mp 500 4203 812
= 5 1489
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 1488 4209
imp 4210 89
imp 699 2420
imp 683 4212
all 4213
all 4214
imp 4215 89
imp 4211 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
s 3533
* 427 364
+ 4223 17
* 4222 4224
+ 364 4225
= 4226 462
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 460 4231
imp 4232 89
* 1428 112
s 4234
* 1427 519
+ 4236 127
* 4235 4237
+ 519 4238
= 4239 521
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 518 4244
imp 4245 89
imp 528 4246
imp 511 4247
all 4248
all 4249
imp 4250 89
imp 4233 4251
imp 4252 89
s 308
* 302 127
+ 4255 5
* 4254 4256
+ 127 4257
spec 4219 4258 812
= 25 427
imp 4260 89
all 4261
imp 4262 89
imp 121 3120
spec 175 5 812
spec 4264 302 4265
= 128 427
imp 4267 89
all 4268
imp 4269 89
= 25 127
imp 4271 89
all 4272
imp 4273 89
= 113 364
imp 4275 89
all 4276
imp 4277 89
imp 2167 121
imp 4278 4279
= 128 17
imp 4281 89
all 4282
imp 4283 89
imp 108 635
imp 4284 4285
all 4286
spec 125 5 812
spec 4287 112 4288
spec 4280 302 4289
mp 4274 4290 812
+ 1234 1
= 4292 427
imp 4293 89
all 4294
imp 4295 89
= 128 1234
imp 4297 89
all 4298
imp 4299 89
* 51 364
= 2163 4301
imp 4302 89
all 4303
imp 4304 89
+ 4301 1
= 4306 5
imp 4307 89
all 4308
imp 4309 89
imp 4310 2167
imp 4305 4311
= 2175 17
imp 4313 89
all 4314
imp 4315 89
imp 108 2179
imp 4316 4317
all 4318
spec 125 112 812
spec 4319 1211 4320
spec 4312 302 4321
= 112 1211
imp 3218 2167
spec 110 112 812
spec 4324 1211 4325
= 1 1234
spec 56 112 812
refl 1211
law 4329
subst 4327 1211 112 4328 4330
mp 4323 4326 4331
mp 4300 4322 4332
= 128 127
imp 4334 89
all 4335
imp 4336 89
= 216 283
imp 4338 89
all 4339
imp 4340 89
= 216 561
imp 4342 89
all 4343
imp 4344 89
= 4306 568
imp 4346 89
all 4347
imp 4348 89
imp 2167 4349
imp 4345 4350
= 216 563
imp 4352 89
all 4353
imp 4354 89
+ 1249 1
= 4356 734
imp 4357 89
all 4358
imp 4359 89
imp 108 4360
imp 4355 4361
all 4362
= 4356 148
imp 4364 89
all 4365
imp 4366 89
imp 108 4367
imp 493 4368
all 4369
all 4370
spec 157 51 812
spec 4371 168 4372
spec 4363 112 4373
spec 4351 112 4374
spec 220 17 812
mp 4341 4375 4376
spec 92 112 812
mp 4337 4377 4378
mp 4296 4333 4379
mp 4270 4291 4380
mp 4263 4266 4381
mp 460 812 4382
* 1 4256
+ 4384 127
* 4385 303
+ 4386 5
= 4258 4387
spec 4228 4385 812
s 470
* 4390 4224
+ 364 4391
* 1 4224
+ 4393 364
* 4394 428
+ 4395 17
= 4392 4396
s 3407
* 1369 512
+ 4399 5
* 4398 4400
+ 512 4401
* 1 4400
+ 4403 512
* 4404 1370
+ 4405 5
= 4402 4406
all 4407
s 3426
* 1427 17
+ 4410 5
* 4409 4411
+ 17 4412
* 1 4411
+ 4414 17
* 4415 1428
+ 4416 5
= 4413 4417
all 4418
all 4419
spec 455 302 812
spec 4420 127 4421
spec 4408 5 4422
spec 4397 1 4423
mp 4388 4389 4424
intro 4425
mp 4230 4383 4426
intro 4427
mp 4233 812 4428
= 3473 4238
imp 4430 89
all 4431
imp 4432 89
* 1325 1
= 4434 5
imp 4435 89
all 4436
imp 4437 89
+ 690 5
= 4439 1331
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 1329 4444
imp 4445 89
imp 4438 4446
imp 1338 4447
+ 4399 112
* 4173 4449
* 561 690
s 4451
= 169 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 17
= 753 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
* 4452 1
= 4466 5
imp 4467 89
all 4468
imp 4469 89
+ 753 5
= 4471 4458
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4456 4476
imp 4477 89
imp 4470 4478
imp 4465 4479
all 4480
= 169 755
imp 4482 89
all 4483
imp 4484 89
+ 761 17
= 760 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
* 755 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
+ 760 5
= 4499 4486
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4485 4504
imp 4505 89
imp 4498 4506
imp 4493 4507
all 4508
all 4509
= 844 462
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 460 4515
imp 4516 89
+ 844 5
= 4518 462
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 460 4523
imp 4524 89
imp 474 4525
imp 4517 4526
all 4527
all 4528
all 4529
spec 488 512 812
spec 4530 364 4531
spec 4510 5 4532
spec 4481 1 4533
spec 4448 4450 4534
mp 528 4535 812
= 3473 4235
imp 4537 89
all 4538
imp 4539 89
* 816 519
s 4541
* 4542 127
s 4543
= 4434 4544
imp 4545 89
all 4546
imp 4547 89
* 4544 5
= 4434 4549
imp 4550 89
all 4551
imp 4552 89
imp 4548 4553
= 4466 17
imp 4555 89
all 4556
imp 4557 89
= 4466 69
imp 4559 89
all 4560
imp 4561 89
imp 4558 4562
all 4563
spec 249 4170 812
spec 4564 4173 4565
spec 4554 4449 4566
* 6 519
s 4568
* 4569 1
= 4570 4544
imp 4571 89
all 4572
imp 4573 89
imp 752 4574
spec 4575 5 812
mp 511 4576 812
mp 4540 4567 4577
mp 4433 4536 4578
intro 4579
intro 4580
gen 4581
gen 4582
mp 4250 4429 4583
intro 4584
mp 4253 4259 4585
intro 4586
mp 4221 812 4587
intro 4588
gen 4589
mp 4181 4204 4590
intro 4591
dne 4592
intro 4593
intro 4594
intro 4595
gen 4596
gen 4597
gen 4598
gen 4599
mp 552 4164 4600
intro 4601
mp 460 812 812
intro 4603
intro 4604
mp 468 812 4605
intro 4606
dne 4607
mp 460 812 4608
mp 466 812 812
intro 4610
intro 4611
mp 468 812 4612
intro 4613
dne 4614
+ 512 17
= 4616 1489
imp 4617 89
all 4618
imp 4619 89
= 3407 17
imp 4621 89
all 4622
+ 519 112
+ 1433 127
= 4624 4625
imp 4626 89
all 4627
imp 4628 89
* 8 1370
+ 4630 112
= 4616 4631
spec 4627 8 812
* 18 1428
+ 4634 127
= 2474 4635
* 5 1370
+ 4637 112
refl 512
law 4639
subst 1273 512 4638 812 4640
* 17 1428
+ 4642 127
+ 4643 1
= 4644 4635
= 1 112
* 1428 5
= 1 4647
refl 3407
law 4649
subst 4648 3407 17 812 4650
refl 17
law 4652
subst 4646 17 3407 4651 4653
+ 4643 4647
= 4655 1
* 127 364
* 1 4657
* 1 364
* 5 4657
* 5 364
+ 4661 112
+ 4660 4662
+ 5 4663
+ 4659 4664
+ 4658 4665
+ 1 4666
= 1 4635
= 4635 1
+ 4660 4661
+ 5 4670
+ 4659 4671
+ 4658 4672
+ 1 4673
+ 4674 112
* 364 512
* 5 4676
* 5 512
* 17 4676
* 17 512
+ 4679 4680
+ 17 4681
+ 4678 4682
+ 4677 4683
+ 5 4684
+ 4685 127
= 4686 1
+ 4673 112
+ 1 4688
+ 4684 127
+ 5 4690
= 4691 8
= 4690 1
+ 4672 112
+ 4658 4694
+ 4683 127
+ 4677 4696
+ 4677 1
= 4697 4698
= 4696 1
+ 4671 112
+ 4659 4701
+ 4682 127
+ 4678 4703
+ 4678 1
= 4704 4705
= 4703 1
+ 4670 112
+ 5 4708
+ 4681 127
+ 17 4710
= 4711 25
+ 4681 1
+ 4680 1
+ 4679 4714
= 4713 4715
* 512 519
* 112 4717
+ 4718 5
+ 4719 1
+ 4718 8
= 4720 4721
all 4722
spec 23 4660 812
spec 4723 4661 4724
spec 4716 112 4725
refl 4709
law 4727
subst 4712 4708 4663 4726 4728
+ 4682 1
+ 17 4713
= 4730 4731
+ 112 8
= 159 4733
all 4734
spec 23 5 812
spec 4735 4670 4736
spec 4732 112 4737
subst 4707 4709 4664 4729 4738
refl 4702
law 4740
subst 4706 4701 4664 4739 4741
+ 4683 1
+ 4678 4730
= 4743 4744
* 17 519
+ 4746 5
+ 4747 1
+ 4746 8
= 4748 4749
all 4750
spec 23 4659 812
spec 4751 4671 4752
spec 4745 112 4753
subst 4700 4702 4665 4742 4754
refl 4695
law 4756
subst 4699 4694 4665 4755 4757
+ 4684 1
+ 4677 4743
= 4759 4760
* 17 4717
+ 4762 5
+ 4763 1
+ 4762 8
= 4764 4765
all 4766
spec 23 4658 812
spec 4767 4672 4768
spec 4761 112 4769
subst 4693 4695 4666 4758 4770
refl 4689
law 4772
subst 4692 4688 4666 4771 4773
+ 4685 1
+ 5 4759
= 4775 4776
spec 23 1 812
spec 22 4673 4778
spec 4777 112 4779
subst 4687 4689 4667 4774 4780
= 4635 3570
= 4634 1
+ 4657 364
+ 51 4784
* 13 4785
+ 5 17
+ 4676 512
+ 51 4788
* 4787 4789
= 4790 1
+ 4658 4659
+ 1 4792
+ 4793 4671
+ 4677 4678
+ 5 4795
+ 4796 4682
= 4797 1
+ 4792 4671
+ 1 4799
+ 4795 4682
+ 5 4801
= 4802 8
+ 4795 1
+ 4677 4705
= 4804 4805
spec 4767 4659 4768
spec 4806 4671 4807
refl 4800
law 4809
subst 4803 4799 4673 4808 4810
+ 4796 1
+ 5 4804
= 4812 4813
spec 22 4792 4778
spec 4814 4671 4815
subst 4798 4800 4674 4811 4816
* 1 4785
* 5 4785
+ 4818 4819
* 5 4789
* 17 4789
+ 4821 4822
= 4823 1
+ 4793 4819
+ 4796 4822
= 4826 4812
= 4822 1
* 5 51
* 5 4784
+ 4829 4830
* 17 51
* 17 4788
+ 4832 4833
= 4834 1
+ 5 4830
+ 17 4833
= 4837 25
+ 4676 1
* 17 4839
+ 4679 70
= 4840 4841
* 112 8
+ 148 238
= 4843 4844
all 4845
spec 74 5 812
spec 4846 4657 4847
spec 4842 364 4848
refl 4836
law 4850
subst 4838 4830 4670 4849 4851
+ 1 4833
= 4834 4853
spec 53 5 812
refl 4831
law 4856
subst 4854 4829 5 4855 4857
subst 4835 4836 4671 4852 4858
* 17 216
+ 4832 70
= 4860 4861
spec 4846 51 4847
spec 4862 4784 4863
subst 4828 4831 4671 4859 4864
refl 4825
law 4866
subst 4827 4819 4671 4865 4867
+ 1 4822
= 4823 4869
= 4821 1
* 1 4784
+ 52 4872
* 5 4788
+ 4829 4874
= 4875 1
+ 1 4872
+ 5 4874
= 4878 8
* 5 4839
+ 4677 59
= 4880 4881
spec 74 1 812
spec 73 4657 4883
spec 4882 364 4884
refl 4877
law 4886
subst 4879 4872 4792 4885 4887
+ 1 4874
= 4875 4889
spec 53 1 812
refl 4873
law 4892
subst 4890 52 1 4891 4893
subst 4876 4877 4793 4888 4894
* 5 216
+ 4829 59
= 4896 4897
spec 73 51 4883
spec 4898 4784 4899
subst 4871 4873 4793 4895 4900
refl 4820
law 4902
subst 4870 4818 4793 4901 4903
subst 4824 4825 4794 4868 4904
* 4787 1
+ 59 70
= 4906 4907
spec 80 1 812
spec 79 5 4909
spec 4908 4785 4910
subst 4791 4820 4794 4905 4911
subst 4791 4794 4674 4817 4912
* 13 1370
* 4787 1428
= 4915 4906
= 1428 1
+ 4784 51
+ 4788 51
= 4919 1
+ 51 364
+ 4657 4921
+ 4676 216
+ 51 4839
= 4923 4924
+ 4717 8
+ 4717 1
+ 5 4927
= 4926 4928
all 4929
spec 34 4657 812
spec 4930 51 4931
spec 4925 364 4932
+ 364 51
+ 4657 4934
+ 512 51
+ 4676 4936
= 4937 4839
+ 1 512
= 2175 4939
spec 15 364 812
spec 4940 51 4941
refl 4935
law 4943
subst 4938 4934 4921 4942 4944
+ 4788 1
+ 4676 2175
= 4946 4947
+ 4717 5
+ 4949 1
= 4950 4926
all 4951
spec 23 4657 812
spec 4952 364 4953
spec 4948 51 4954
subst 4920 4935 4922 4945 4955
subst 4920 4922 4785 4933 4956
s 4784
= 1 4919
+ 4784 0
s 4960
+ 4788 0
s 4962
= 4963 193
add0 4784
law 4965
refl 4961
law 4967
subst 4964 4960 4784 4966 4968
addS 4784 0
law 4970
subst 4920 4961 4958 4969 4971
refl 4918
law 4973
subst 4959 4918 4958 4972 4974
= 1428 193
= 1427 1
+ 51 127
* 4978 364
* 4921 512
= 4980 1
+ 364 4657
spec 4940 4657 4941
+ 4301 4657
* 51 512
+ 4985 4676
+ 1 4676
= 4986 4987
spec 56 364 812
refl 4984
law 4990
subst 4988 4301 364 4989 4991
* 4921 1
* 364 1
+ 55 4994
= 4993 4995
+ 51 5
* 4997 1
+ 55 59
= 4998 4999
all 5000
spec 80 51 812
spec 5001 127 5002
spec 4996 364 5003
subst 4981 4984 4982 4992 5004
subst 4981 4982 4784 4983 5005
* 1 512
= 1427 5007
= 563 1
+ 127 51
= 2163 3574
spec 15 127 812
spec 5011 51 5012
= 1 4934
= 4934 1
+ 127 0
s 5016
+ 364 0
s 5018
= 5019 193
add0 127
law 5021
refl 5017
law 5023
subst 5020 5016 127 5022 5024
addS 127 0
law 5026
subst 5015 5017 561 5025 5027
refl 5010
law 5029
subst 5014 5010 561 5028 5030
subst 5009 5010 4978 5013 5031
refl 1369
law 5033
subst 5008 561 4978 5032 5034
subst 4977 4979 4784 5006 5035
refl 1370
law 5037
subst 4976 1369 4784 5036 5038
subst 4917 4958 4918 4975 5039
subst 4917 4918 4785 4957 5040
refl 4914
law 5042
subst 4916 1370 4785 5041 5043
= 4634 1433
spec 4146 1 4147
refl 4630
law 5047
subst 5045 8 13 5046 5048
subst 4783 4914 4786 5044 5049
subst 4783 4786 4674 4913 5050
refl 4631
law 5052
subst 4782 4630 4674 5051 5053
subst 4669 4675 4667 4781 5054
subst 4668 4631 4667 5055 5053
+ 4664 4793
+ 4680 127
+ 4679 5058
+ 17 5059
+ 5060 4796
= 5061 1
+ 4659 4663
+ 4658 5063
+ 1 5064
+ 5 5065
+ 4678 5059
+ 4677 5067
+ 5 5068
+ 17 5069
= 5070 1
+ 5 5064
+ 1 5072
+ 17 5068
+ 5 5074
= 5075 8
= 5074 1
+ 5 5063
+ 4658 5078
+ 17 5067
+ 4677 5080
= 5081 4698
+ 17 4705
+ 4678 25
= 5083 5084
+ 5 113
= 4733 5086
all 5087
spec 34 5 812
spec 5088 4659 5089
spec 5085 4663 5090
refl 5079
law 5092
subst 5082 5078 4665 5091 5093
+ 17 4698
+ 4677 25
= 5095 5096
spec 5088 4658 5089
spec 5097 5063 5098
subst 5077 5079 4666 5094 5099
refl 5073
law 5101
subst 5076 5072 4666 5100 5102
spec 5088 1 5089
spec 32 5064 5104
subst 5071 5073 4667 5103 5105
+ 4663 4793
+ 5 5107
+ 5059 4796
+ 17 5109
= 5110 25
= 5109 1
+ 4659 4662
+ 4658 5113
+ 1 5114
+ 4660 5115
+ 4678 5058
+ 4677 5117
+ 5 5118
+ 4679 5119
= 5120 1
+ 4660 5114
+ 1 5122
+ 4679 5118
+ 5 5124
= 5125 8
= 5124 1
+ 4660 5113
+ 4658 5128
+ 4679 5117
+ 4677 5130
= 5131 4698
+ 4679 4705
+ 4679 1
+ 4678 5134
= 5133 5135
+ 4718 1
+ 5 5137
= 4721 5138
all 5139
spec 34 4660 812
spec 5140 4659 5141
spec 5136 4662 5142
refl 5129
law 5144
subst 5132 5128 5063 5143 5145
+ 4679 4698
+ 4677 5134
= 5147 5148
spec 5140 4658 5141
spec 5149 5113 5150
subst 5127 5129 5064 5146 5151
refl 5123
law 5153
subst 5126 5122 5064 5152 5154
+ 4679 8
+ 5 5134
= 5156 5157
spec 5140 1 5141
spec 5158 5114 5159
subst 5121 5123 5065 5155 5160
+ 4662 4793
+ 4660 5162
+ 5058 4796
+ 4679 5164
= 5165 5134
= 5164 1
+ 4659 112
+ 4658 5168
+ 1 5169
+ 4661 5170
+ 4678 127
+ 4677 5172
+ 5 5173
+ 4680 5174
= 5175 1
+ 4661 5169
+ 1 5177
+ 4680 5173
+ 5 5179
= 5180 8
= 5179 1
+ 4661 5168
+ 4658 5183
+ 4680 5172
+ 4677 5185
= 5186 4698
+ 4680 4705
+ 4678 4714
= 5188 5189
* 112 519
+ 5191 8
+ 5191 1
+ 5 5193
= 5192 5194
all 5195
spec 34 4661 812
spec 5196 4659 5197
spec 5190 112 5198
refl 5184
law 5200
subst 5187 5183 5113 5199 5201
+ 4680 4698
+ 4677 4714
= 5203 5204
spec 5196 4658 5197
spec 5205 5168 5206
subst 5182 5184 5114 5202 5207
refl 5178
law 5209
subst 5181 5177 5114 5208 5210
+ 4680 8
+ 5 4714
= 5212 5213
spec 5196 1 5197
spec 5214 5169 5215
subst 5176 5178 5115 5211 5216
+ 112 4793
+ 4661 5218
+ 127 4796
+ 4680 5220
= 5221 4714
= 5220 1
+ 112 4792
+ 1 5224
+ 127 4795
+ 5 5226
= 5227 8
= 5226 1
+ 112 4659
+ 4658 5230
+ 127 4678
+ 4677 5232
= 5233 4698
= 128 3570
spec 15 112 812
spec 5235 4659 5236
refl 5231
law 5238
subst 5234 5230 5168 5237 5239
+ 127 4698
+ 4677 128
= 5241 5242
+ 364 8
+ 5 2163
= 5244 5245
all 5246
spec 34 112 812
spec 5247 4658 5248
spec 5243 4659 5249
subst 5229 5231 5169 5240 5250
refl 5225
law 5252
subst 5228 5224 5169 5251 5253
+ 127 8
+ 5 128
= 5255 5256
spec 5247 1 5248
spec 5257 4792 5258
subst 5223 5225 5170 5254 5259
refl 5219
law 5261
subst 5222 5218 5170 5260 5262
+ 5058 1
+ 4680 128
= 5264 5265
+ 5191 5
+ 5267 1
= 5268 5192
all 5269
spec 23 4661 812
spec 5270 112 5271
spec 5266 4793 5272
subst 5167 5219 5171 5263 5273
subst 5167 5171 5115 5217 5274
refl 5163
law 5276
subst 5166 5162 5115 5275 5277
+ 5059 1
+ 4679 5264
= 5279 5280
spec 4723 4662 4724
spec 5281 4793 5282
subst 5112 5163 5116 5278 5283
subst 5112 5116 5065 5161 5284
refl 5108
law 5286
subst 5111 5107 5065 5285 5287
+ 5060 1
+ 17 5279
= 5289 5290
spec 4735 4663 4736
spec 5291 4793 5292
subst 5062 5108 5066 5288 5293
subst 5062 5066 4667 5106 5294
+ 4664 3407
+ 5060 4647
= 5297 5289
= 4647 1
* 4785 1
* 4789 5
= 5301 1
* 4784 1
+ 55 5303
* 4788 5
+ 719 5305
= 5306 1
+ 1 5303
+ 5 5305
= 5309 8
= 5305 1
* 4657 1
+ 5312 4994
* 4676 5
* 512 5
+ 5314 5315
= 5316 1
+ 4658 4994
+ 4677 5315
= 5319 4698
* 512 1
= 5321 5007
spec 66 364 812
spec 5322 1 5323
refl 5318
law 5325
subst 5320 4994 4659 5324 5326
+ 1 5315
= 5316 5328
= 5314 1
* 127 4659
* 364 4678
= 5332 1
* 1 127
* 5334 364
* 4661 1
* 5 4994
= 5336 5337
spec 86 1 812
spec 85 127 5339
spec 5338 364 5340
* 127 1
* 5342 364
* 364 5
* 5344 512
= 5345 5007
= 4994 4659
spec 66 127 812
spec 5347 1 5348
refl 5343
law 5350
subst 5346 5342 5334 5349 5351
= 1 5345
* 5344 1
* 364 59
= 5354 5355
* 5315 1
* 512 59
= 5357 5358
all 5359
spec 86 127 812
spec 5360 1 5361
spec 5356 364 5362
subst 5353 5343 5331 5363 5351
subst 5333 5343 5335 5352 5364
subst 5333 5335 4658 5341 5365
* 127 4994
* 364 5315
= 5368 4994
refl 5367
law 5370
subst 5369 4994 4659 5324 5371
* 4676 1
* 364 5321
= 5373 5374
spec 5360 364 5361
spec 5375 1 5376
subst 5330 5367 5331 5372 5377
subst 5330 5331 4658 5366 5378
refl 5313
law 5380
subst 5329 5312 4658 5379 5381
subst 5317 5318 4792 5327 5382
* 4788 1
+ 5373 5321
= 5384 5385
* 4949 1
* 4717 1
+ 5388 59
= 5387 5389
all 5390
spec 80 4657 812
spec 5391 364 5392
spec 5386 1 5393
subst 5311 5313 4792 5383 5394
refl 5308
law 5396
subst 5310 5303 4792 5395 5397
+ 1 5305
= 5306 5399
spec 56 1 812
refl 5304
law 5402
subst 5400 55 1 5401 5403
subst 5307 5308 4793 5398 5404
* 4789 1
+ 55 5384
= 5406 5407
spec 5001 4784 5002
spec 5408 1 5409
subst 5302 5304 4793 5405 5410
= 4647 64
subst 5412 1370 4785 5041 4650
subst 5299 5300 4793 5411 5413
refl 5296
law 5415
subst 5298 3407 4793 5414 5416
+ 1 4647
= 4655 5418
= 4643 1
= 4643 3570
= 4642 1
= 4642 70
refl 4637
law 5424
subst 5423 1370 4785 5041 5425
subst 5422 4819 4671 4865 5426
refl 4638
law 5428
subst 5421 4637 4671 5427 5429
subst 5420 4701 4664 4739 5430
+ 4638 3407
refl 5432
law 5433
subst 5419 4638 4664 5431 5434
subst 4656 5296 5057 5417 5435
subst 4656 5057 4667 5295 5436
subst 4656 4667 4631 5056 5437
subst 4645 3407 17 4654 5438
subst 4636 4638 512 4641 5439
mp 4632 4633 5440
intro 5441
mp 4629 812 5442
intro 5443
gen 5444
mp 4623 812 5445
intro 5446
dne 5447
mp 4620 812 5448
intro 5449
gen 5450
mp 465 4615 5451
intro 5452
dne 5453
mp 479 4609 5454
intro 5455
intro 5456
intro 5457
gen 5458
gen 5459
gen 5460
gen 5461
gen 5462
mp 489 4602 5463
intro 5464
* 127 112
+ 5466 17
* 666 5467
+ 112 5468
= 5469 1
* 5 112
* 1 5471
* 17 112
* 1 5473
* 112 112
* 17 5475
* 1 5476
+ 17 5473
+ 5 5478
+ 5477 5479
+ 5474 5480
+ 5472 5481
+ 64 5482
* 5 5467
+ 5484 112
* 5485 561
+ 5486 17
= 1 5487
= 5487 1
+ 5477 5478
+ 5474 5490
+ 5472 5491
+ 64 5492
+ 5493 5
* 5 17
* 17 127
* 5 5496
* 112 127
* 5 5498
* 127 127
* 112 5500
* 5 5501
+ 112 5498
+ 5502 5503
+ 5499 5504
+ 5497 5505
+ 5495 5506
+ 5507 17
= 5508 1
+ 5492 5
+ 64 5510
+ 5506 17
+ 5495 5512
+ 5495 1
= 5513 5514
= 5512 1
+ 5491 5
+ 5472 5517
+ 5505 17
+ 5497 5519
+ 5497 1
= 5520 5521
= 5519 1
+ 5490 5
+ 5474 5524
+ 5504 17
+ 5499 5526
+ 5499 1
= 5527 5528
= 5526 1
+ 5478 5
+ 5477 5531
+ 5503 17
+ 5502 5533
+ 5502 1
= 5534 5535
= 5533 1
+ 5 5473
+ 17 5538
+ 112 25
+ 17 113
= 5540 5541
all 5257
spec 34 17 812
spec 5543 5 5544
spec 5542 5473 5545
+ 5473 5
+ 17 5547
+ 5498 17
+ 112 5549
= 5550 113
+ 5498 1
+ 1 5498
= 5552 5553
spec 15 5473 812
spec 5554 5 5555
refl 5548
law 5557
subst 5551 5547 5538 5556 5558
+ 5503 1
+ 112 5552
= 5560 5561
+ 2268 1
= 5563 5255
all 5564
spec 23 17 812
spec 5565 5473 5566
spec 5562 5 5567
subst 5537 5548 5539 5559 5568
subst 5537 5539 5479 5546 5569
refl 5532
law 5571
subst 5536 5531 5479 5570 5572
+ 5504 1
+ 5502 5560
= 5574 5575
* 364 364
* 127 5577
* 17 5578
+ 5579 5
+ 5580 1
+ 5579 8
= 5581 5582
all 5583
spec 23 5477 812
spec 5584 5478 5585
spec 5576 5 5586
subst 5530 5532 5480 5573 5587
refl 5525
law 5589
subst 5529 5524 5480 5588 5590
+ 5505 1
+ 5499 5574
= 5592 5593
* 17 4657
+ 5595 5
+ 5596 1
+ 5595 8
= 5597 5598
all 5599
spec 23 5474 812
spec 5600 5490 5601
spec 5594 5 5602
subst 5523 5525 5481 5591 5603
refl 5518
law 5605
subst 5522 5517 5481 5604 5606
+ 5506 1
+ 5497 5592
= 5608 5609
* 112 364
* 17 5611
+ 5612 5
+ 5613 1
+ 5612 8
= 5614 5615
all 5616
spec 23 5472 812
spec 5617 5491 5618
spec 5610 5 5619
subst 5516 5518 5482 5607 5620
refl 5511
law 5622
subst 5515 5510 5482 5621 5623
+ 5507 1
+ 5495 5608
= 5625 5626
+ 5547 1
+ 5473 8
= 5628 5629
all 5630
spec 23 64 812
spec 5631 5492 5632
spec 5627 5 5633
subst 5509 5511 5483 5624 5634
= 5487 42
= 5486 1
+ 5474 17
+ 64 5638
+ 51 112
* 5639 5640
+ 5499 112
+ 5495 5642
* 5643 4978
= 5644 1
+ 64 5472
+ 5646 5491
+ 5495 5497
+ 5648 1
+ 5495 5521
= 5649 5650
spec 5631 5472 5632
spec 5651 5491 5652
* 64 5640
* 5638 5640
+ 5654 5655
* 5495 4978
* 5642 4978
+ 5657 5658
= 5659 1
+ 5646 5655
+ 5648 5658
= 5662 5649
= 5658 1
+ 5474 5477
+ 5665 5478
+ 5499 5502
+ 5667 1
+ 5499 5535
= 5668 5669
spec 5600 5477 5601
spec 5670 5478 5671
* 5474 5640
* 17 5640
+ 5673 5674
* 5499 4978
* 112 4978
+ 5676 5677
= 5678 1
+ 5665 5674
+ 5667 5677
= 5681 5668
= 5677 1
+ 4832 5473
* 112 51
+ 5685 5498
= 5686 5553
spec 53 17 812
refl 5684
law 5689
subst 5687 4832 17 5688 5690
* 112 216
+ 5685 238
= 5692 5693
* 127 8
* 127 5
+ 5696 5342
= 5695 5697
all 5698
spec 74 17 812
spec 5699 51 5700
spec 5694 112 5701
subst 5683 5684 5478 5691 5702
refl 5680
law 5704
subst 5682 5674 5478 5703 5705
+ 1 5677
= 5678 5707
= 5676 1
* 5474 51
* 5474 112
+ 5710 5711
* 5499 51
* 5499 127
+ 5713 5714
= 5715 1
+ 5474 5711
+ 5499 5714
= 5718 5528
= 5714 1
* 5473 112
* 1 5721
* 5498 127
* 5 5723
= 5724 59
* 5498 1
* 112 5342
= 5726 5727
* 5696 1
* 127 59
= 5729 5730
all 5731
spec 86 17 812
spec 5732 112 5733
spec 5728 112 5734
refl 5722
law 5736
subst 5725 5721 5476 5735 5737
* 5499 1
* 5 5726
= 5739 5740
spec 85 5473 5339
spec 5741 112 5742
subst 5720 5722 5477 5738 5743
refl 5717
law 5745
subst 5719 5711 5477 5744 5746
+ 1 5714
= 5715 5748
spec 53 5474 812
refl 5712
law 5751
subst 5749 5710 5474 5750 5752
subst 5716 5717 5665 5747 5753
* 5499 216
+ 5713 5739
= 5755 5756
* 5595 8
* 5595 5
* 5595 1
+ 5759 5760
= 5758 5761
all 5762
spec 74 5474 812
spec 5763 51 5764
spec 5757 112 5765
subst 5709 5712 5665 5754 5766
refl 5675
law 5768
subst 5708 5673 5665 5767 5769
subst 5679 5680 5666 5706 5770
* 5642 1
+ 5739 238
= 5772 5773
* 5596 1
+ 5760 59
= 5775 5776
all 5777
spec 80 5474 812
spec 5778 17 5779
spec 5774 5640 5780
subst 5664 5675 5666 5771 5781
subst 5664 5666 5491 5672 5782
refl 5661
law 5784
subst 5663 5655 5491 5783 5785
+ 1 5658
= 5659 5787
= 5657 1
* 64 51
* 64 112
+ 5790 5791
* 5495 51
* 5495 127
+ 5793 5794
= 5795 1
+ 64 5791
+ 5495 5794
= 5798 5514
* 5495 1
* 5 70
= 5800 5801
spec 85 5 5339
spec 5802 112 5803
refl 5797
law 5805
subst 5799 5791 5472 5804 5806
+ 1 5794
= 5795 5808
spec 53 64 812
refl 5792
law 5811
subst 5809 5790 64 5810 5812
subst 5796 5797 5646 5807 5813
* 5495 216
+ 5793 5800
= 5815 5816
* 5473 8
* 5473 5
* 5473 1
+ 5819 5820
= 5818 5821
all 5822
spec 74 64 812
spec 5823 51 5824
spec 5817 112 5825
subst 5789 5792 5646 5814 5826
refl 5656
law 5828
subst 5788 5654 5646 5827 5829
subst 5660 5661 5647 5786 5830
* 5643 1
+ 5800 5772
= 5832 5833
* 5547 1
+ 5820 59
= 5835 5836
all 5837
spec 80 64 812
spec 5838 5638 5839
spec 5834 5640 5840
subst 5645 5656 5647 5831 5841
subst 5645 5647 5493 5653 5842
* 5639 283
* 5643 561
= 5845 5832
= 561 1
+ 112 51
spec 5235 51 5236
= 1 5010
= 5010 1
+ 112 0
s 5852
= 5017 193
add0 112
law 5855
refl 5853
law 5857
subst 5854 5852 112 5856 5858
addS 112 0
law 5860
subst 5851 5853 283 5859 5861
refl 5848
law 5863
subst 5850 5848 283 5862 5864
subst 5847 5848 5640 5849 5865
refl 5844
law 5867
subst 5846 283 5640 5866 5868
* 1 561
= 5486 5870
= 5485 1
+ 64 5474
+ 5873 17
+ 5495 5499
+ 5875 1
+ 5495 5528
= 5876 5877
spec 5631 5474 5632
spec 5878 17 5879
= 5485 2474
= 5484 1
* 1 5538
* 5 25
+ 5495 59
= 5884 5885
spec 73 5 4883
spec 5886 5473 5887
= 5484 59
= 5467 1
= 5467 42
= 5342 5334
spec 66 112 812
spec 5892 17 5893
refl 445
law 5895
subst 5891 348 5473 5894 5896
subst 5890 5547 5538 5556 5897
refl 448
law 5899
subst 5889 445 5538 5898 5900
subst 5882 5883 5873 5888 5901
refl 449
law 5903
subst 5881 448 5873 5902 5904
subst 5872 5874 5639 5880 5905
refl 450
law 5907
subst 5871 449 5639 5906 5908
subst 5637 5844 5641 5869 5909
subst 5637 5641 5493 5843 5910
refl 451
law 5912
subst 5636 450 5493 5911 5913
subst 5489 5494 5483 5635 5914
subst 5488 451 5483 5915 5913
+ 5477 5538
+ 5474 5917
+ 5472 5918
+ 64 5919
+ 17 5920
+ 17 5498
+ 5502 5922
+ 5499 5923
+ 5497 5924
+ 5495 5925
+ 112 5926
= 5927 1
+ 17 5919
+ 64 5929
+ 112 5925
+ 5495 5931
= 5932 5514
= 5931 1
+ 17 5918
+ 5472 5935
+ 112 5924
+ 5497 5937
= 5938 5521
= 5937 1
+ 17 5917
+ 5474 5941
+ 112 5923
+ 5499 5943
= 5944 5528
= 5943 1
+ 5477 5539
+ 112 5922
+ 5502 5948
= 5949 5535
refl 5947
law 5951
subst 5950 5539 5479 5546 5952
+ 112 5535
+ 5502 113
= 5954 5955
spec 5543 5477 5544
spec 5956 5538 5957
subst 5946 5947 5480 5953 5958
refl 5942
law 5960
subst 5945 5941 5480 5959 5961
+ 112 5528
+ 5499 113
= 5963 5964
spec 5543 5474 5544
spec 5965 5917 5966
subst 5940 5942 5481 5962 5967
refl 5936
law 5969
subst 5939 5935 5481 5968 5970
+ 112 5521
+ 5497 113
= 5972 5973
spec 5543 5472 5544
spec 5974 5918 5975
subst 5934 5936 5482 5971 5976
refl 5930
law 5978
subst 5933 5929 5482 5977 5979
+ 112 5514
+ 5495 113
= 5981 5982
spec 5543 64 5544
spec 5983 5919 5984
subst 5928 5930 5483 5980 5985
= 5469 113
= 5468 1
* 1 112
+ 1 5989
+ 51 5990
* 5991 5538
* 5 127
+ 5 5993
+ 51 5994
* 5995 5922
= 5996 1
+ 5472 5665
+ 64 5998
+ 5538 5999
+ 5497 5667
+ 5495 6001
+ 5922 6002
= 6003 1
+ 5477 5473
+ 5474 6005
+ 5472 6006
+ 64 6007
+ 5 6008
+ 5502 5498
+ 5499 6010
+ 5497 6011
+ 5495 6012
+ 17 6013
= 6014 1
+ 5 6007
+ 64 6016
+ 17 6012
+ 5495 6018
= 6019 5514
= 6018 1
+ 5 6006
+ 5472 6022
+ 17 6011
+ 5497 6024
= 6025 5521
= 6024 1
+ 5 6005
+ 5474 6028
+ 17 6010
+ 5499 6030
= 6031 5528
+ 17 5535
+ 5502 25
= 6033 6034
spec 5088 5477 5089
spec 6035 5473 6036
refl 6029
law 6038
subst 6032 6028 5917 6037 6039
+ 17 5528
+ 5499 25
= 6041 6042
spec 5088 5474 5089
spec 6043 6005 6044
subst 6027 6029 5918 6040 6045
refl 6023
law 6047
subst 6026 6022 5918 6046 6048
+ 17 5521
+ 5497 25
= 6050 6051
spec 5088 5472 5089
spec 6052 6006 6053
subst 6021 6023 5919 6049 6054
refl 6017
law 6056
subst 6020 6016 5919 6055 6057
+ 17 5514
+ 5495 25
= 6059 6060
spec 5088 64 5089
spec 6061 6007 6062
subst 6015 6017 5920 6058 6063
+ 5473 5999
+ 5 6065
+ 5498 6002
+ 17 6067
= 6068 25
= 6067 1
+ 5473 5998
+ 64 6071
+ 5498 6001
+ 5495 6073
= 6074 5514
= 6073 1
+ 5473 5665
+ 5472 6077
+ 5498 5667
+ 5497 6079
= 6080 5521
= 6079 1
+ 5473 5477
+ 5474 6083
+ 5498 5502
+ 5499 6085
= 6086 5528
spec 5554 5477 5555
refl 6084
law 6089
subst 6087 6083 6005 6088 6090
+ 5498 5528
+ 5499 5552
= 6092 6093
+ 4657 8
+ 4657 1
+ 5 6096
= 6095 6097
all 6098
spec 34 5473 812
spec 6099 5474 6100
spec 6094 5477 6101
subst 6082 6084 6006 6091 6102
refl 6078
law 6104
subst 6081 6077 6006 6103 6105
+ 5498 5521
+ 5497 5552
= 6107 6108
spec 6099 5472 6100
spec 6109 5665 6110
subst 6076 6078 6007 6106 6111
refl 6072
law 6113
subst 6075 6071 6007 6112 6114
+ 5498 5514
+ 5495 5552
= 6116 6117
spec 6099 64 6100
spec 6118 5998 6119
subst 6070 6072 6008 6115 6120
refl 6066
law 6122
subst 6069 6065 6008 6121 6123
+ 5922 1
+ 17 5552
= 6125 6126
spec 4735 5473 4736
spec 6127 5999 6128
subst 6004 6066 6009 6124 6129
subst 6004 6009 5920 6064 6130
* 51 5538
* 5990 5538
+ 6132 6133
* 51 5922
* 5994 5922
+ 6135 6136
= 6137 1
+ 5538 6133
+ 5922 6136
= 6140 6125
= 6136 1
+ 5472 5477
+ 5873 6143
+ 5497 5502
+ 5875 6145
= 6146 1
+ 5474 6143
+ 64 6148
+ 5499 6145
+ 5495 6150
= 6151 5514
+ 5499 5521
+ 5497 5528
= 6153 6154
+ 5595 1
+ 5 6156
= 5598 6157
all 6158
spec 34 5474 812
spec 6159 5472 6160
spec 6155 5477 6161
refl 6149
law 6163
subst 6152 6148 5998 6162 6164
spec 5878 6143 5879
subst 6147 6149 5999 6165 6166
* 5989 5538
+ 5883 6168
* 5 5922
* 5993 5922
+ 6170 6171
= 6172 1
+ 5873 6168
+ 5875 6171
= 6175 5876
= 6171 1
* 5989 5
* 5989 5473
+ 6178 6179
* 5993 17
* 5993 5498
+ 6181 6182
= 6183 1
+ 5472 6179
+ 5497 6182
= 6186 5521
= 6182 1
* 112 5473
* 1 6189
* 127 5498
* 5 6191
= 6192 59
= 6191 1
* 348 112
* 5466 127
= 6196 5334
refl 6195
law 6198
subst 6197 348 5473 5894 6199
= 1 6196
* 5466 1
* 127 238
= 6202 6203
all 5356
spec 86 112 812
spec 6205 17 6206
spec 6204 112 6207
subst 6201 6195 6189 6208 6199
subst 6194 6195 5721 6200 6209
subst 6194 5721 5476 5735 6210
refl 6190
law 6212
subst 6193 6189 5476 6211 6213
* 5993 1
* 5 5342
= 6215 6216
spec 85 112 5339
spec 6217 5473 6218
subst 6188 6190 5477 6214 6219
refl 6185
law 6221
subst 6187 6179 5477 6220 6222
+ 1 6182
= 6183 6224
= 6181 1
* 1 148
* 5 146
= 6228 59
spec 5892 5 5893
refl 6227
law 6231
subst 6229 148 5471 6230 6232
spec 6217 5 6218
subst 6226 6227 5472 6233 6234
refl 6180
law 6236
subst 6225 6178 5472 6235 6237
subst 6184 6185 6143 6223 6238
* 5993 25
+ 6181 6215
= 6240 6241
* 17 364
* 6243 8
* 6243 5
* 6243 1
+ 6245 6246
= 6244 6247
all 6248
spec 74 5989 812
spec 6249 5 6250
spec 6242 5473 6251
subst 6177 6180 6143 6239 6252
refl 6174
law 6254
subst 6176 6168 6143 6253 6255
+ 1 6171
= 6172 6257
refl 6169
law 6259
subst 6258 5883 5873 5888 6260
subst 6173 6174 6144 6256 6261
* 5994 1
+ 59 6215
= 6263 6264
spec 79 5989 4909
spec 6265 5538 6266
subst 6142 6169 6144 6262 6267
subst 6142 6144 5999 6167 6268
refl 6139
law 6270
subst 6141 6133 5999 6269 6271
+ 1 6136
= 6137 6273
= 6135 1
* 51 5473
+ 719 6276
* 51 5498
+ 1249 6278
= 6279 1
+ 5 6276
+ 17 6278
= 6282 25
spec 56 5473 812
refl 6281
law 6285
subst 6283 6276 5473 6284 6286
+ 1 6278
= 6279 6288
spec 56 5 812
refl 6277
law 6291
subst 6289 719 5 6290 6292
subst 6280 6281 5538 6287 6293
* 51 25
+ 1249 55
= 6295 6296
* 51 8
+ 719 55
= 6298 6299
all 6300
spec 74 51 812
spec 6301 5 6302
spec 6297 5473 6303
subst 6275 6277 5538 6294 6304
refl 6134
law 6306
subst 6274 6132 5538 6305 6307
subst 6138 6139 6000 6272 6308
* 5995 1
+ 55 6263
= 6310 6311
spec 5001 5990 5002
spec 6312 5538 6313
subst 5997 6134 6000 6309 6314
subst 5997 6000 5920 6131 6315
* 5991 445
* 5995 5467
= 6318 6310
refl 6317
law 6320
subst 6319 445 5538 5898 6321
* 1 5467
= 5468 6323
= 666 1
+ 5990 51
+ 5994 51
= 6327 1
+ 51 5989
+ 1 6329
+ 5 216
+ 51 8
= 6331 6332
spec 34 1 812
spec 33 51 6334
spec 6333 5989 6335
+ 5989 51
+ 1 6337
+ 5993 51
+ 5 6339
= 6340 8
+ 5993 1
+ 1 5993
= 6342 6343
spec 15 5989 812
spec 6344 51 6345
refl 6338
law 6347
subst 6341 6337 6329 6346 6348
+ 5994 1
+ 5 6342
= 6350 6351
spec 22 5989 4778
spec 6352 51 6353
subst 6328 6338 6330 6349 6354
subst 6328 6330 5991 6336 6355
s 5990
= 1 6327
+ 5990 0
s 6359
+ 5994 0
s 6361
= 6362 193
add0 5990
law 6364
refl 6360
law 6366
subst 6363 6359 5990 6365 6367
addS 5990 0
law 6369
subst 6328 6360 6357 6368 6370
refl 6326
law 6372
subst 6358 6326 6357 6371 6373
= 666 193
= 568 1
* 5640 1
* 4978 5
= 6378 1
+ 55 238
+ 719 5696
= 6381 1
+ 1 238
+ 5 5696
= 6384 8
spec 5892 1 5893
refl 6383
law 6387
subst 6385 238 5989 6386 6388
+ 1 5696
= 6381 6390
refl 6380
law 6392
subst 6391 55 1 5401 6393
subst 6382 6383 5990 6389 6394
* 4978 1
+ 55 5342
= 6396 6397
spec 5001 112 5002
spec 6398 1 6399
subst 6379 6380 5990 6395 6400
= 568 64
refl 288
law 6403
subst 6402 283 5640 5866 6404
subst 6376 6377 5990 6401 6405
refl 444
law 6407
subst 6375 288 5990 6406 6408
subst 6325 6357 6326 6374 6409
subst 6325 6326 5991 6356 6410
refl 446
law 6412
subst 6324 444 5991 6411 6413
subst 5988 6317 5992 6322 6414
subst 5988 5992 5920 6316 6415
refl 447
law 6417
subst 5987 446 5920 6416 6418
subst 5470 5921 5483 5986 6419
subst 5470 5483 451 5916 6420
gen 6421
gen 6422
gen 6423
gen 6424
mp 456 5465 6425
intro 6426
imp 423 4177
all 6428
imp 6429 89
all 6430
imp 6431 89
imp 204 6432
all 6433
spec 6433 1 812
spec 92 1 812
mp 92 6435 6436
intro 6437
imp 287 4177
all 6439
imp 6440 89
all 6441
imp 6442 89
imp 379 6443
imp 6433 6444
all 6445
= 7 0
imp 6447 89
all 6448
imp 6449 89
imp 6450 434
all 6451
imp 6452 89
all 6453
imp 6454 89
imp 97 6455
ind 6433
* 6 112
s 6458
* 6459 1
* 303 0
s 6461
= 6460 6462
imp 6463 89
all 6464
imp 6465 89
imp 6450 6466
all 6467
spec 6453 0 812
spec 181 1 812
imp 97 186
imp 2714 6471
= 665 17
imp 6473 89
all 6474
imp 6475 89
imp 108 2747
imp 6476 6477
all 6478
spec 125 193 812
spec 6479 0 6480
spec 6472 1 6481
mp 6450 6482 812
spec 97 1 812
mp 97 6483 6484
mp 180 6470 6485
intro 6486
dne 6487
intro 6488
gen 6489
mp 6468 6469 6490
intro 6491
intro 6492
mp 6456 6457 6493
spec 3370 5 3371
mp 102 6495 3373
mp 379 6496 812
mp 204 812 6497
= 7 561
imp 6499 89
all 6500
imp 6501 89
* 1428 17
s 6503
= 4187 6504
imp 6505 89
all 6506
imp 6507 89
imp 6502 6508
all 6509
imp 6510 89
all 6511
imp 6512 89
* 384 5
= 6514 4398
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
= 169 112
imp 6521 89
all 6522
imp 6523 89
= 113 112
imp 6525 89
all 6526
imp 6527 89
* 514 5
= 6529 4409
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 4168 6536
imp 4337 6537
imp 2849 6538
imp 2842 6539
imp 2358 2891
imp 229 6541
all 6542
* 685 5
s 4434
= 6544 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 379 6552
imp 2972 6553
imp 6543 6554
imp 2887 6555
all 6556
= 216 519
imp 6558 89
all 6559
imp 6560 89
= 59 690
imp 6562 89
all 6563
imp 6564 89
imp 363 6565
imp 229 6566
all 6567
* 1566 5
* 3045 1
s 6570
= 6569 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 379 6578
imp 375 6579
imp 6568 6580
imp 6561 6581
all 6582
all 6583
spec 400 112 812
spec 6584 17 6585
spec 6557 17 6586
spec 6540 5 6587
mp 359 6588 812
mp 371 6589 812
spec 92 17 812
mp 6528 6590 6591
mp 6524 6592 812
= 7 563
imp 6594 89
all 6595
imp 6596 89
* 4542 17
s 6598
= 4570 6599
imp 6600 89
all 6601
imp 6602 89
imp 6597 6603
all 6604
imp 6605 89
all 6606
imp 6607 89
= 7 816
imp 6609 89
all 6610
imp 6611 89
* 3131 1
* 3165 17
s 6614
= 6613 6615
imp 6616 89
all 6617
imp 6618 89
imp 6612 6619
all 6620
imp 6621 89
all 6622
imp 6623 89
* 127 6599
+ 6625 17
* 4542 6626
s 6627
= 4570 6628
imp 6629 89
all 6630
imp 6631 89
imp 6597 6632
all 6633
* 17 4398
+ 6635 1
spec 6622 6636 812
* 1566 1
= 6638 5
imp 6639 89
all 6640
imp 6641 89
s 4647
* 4235 6643
* 112 6643
+ 6645 5
* 1428 6646
s 6647
= 1 6628
* 4542 1
s 6650
* 127 6651
+ 6652 1
* 4542 6653
s 6654
* 4544 6651
= 6655 6656
* 3165 1
s 6658
* 5 6659
+ 6660 1
* 3165 6661
s 6662
* 3165 5
s 6664
* 6665 6659
= 6663 6666
all 6667
spec 411 1428 812
spec 6668 112 6669
spec 6657 5 6670
refl 6648
law 6672
subst 6649 6648 6644 6671 6673
= 1 127
imp 6675 89
* 4544 6599
= 4570 6677
imp 6678 89
all 6679
imp 6680 89
* 3165 364
s 6682
= 6638 6683
imp 6684 89
all 6685
imp 6686 89
* 6683 5
= 6638 6688
imp 6689 89
all 6690
imp 6691 89
imp 6687 6692
= 4494 17
imp 6694 89
all 6695
imp 6696 89
= 4494 69
imp 6698 89
all 6699
imp 6700 89
imp 6697 6701
all 6702
* 193 512
s 6704
spec 249 6705 812
spec 6703 4235 6706
spec 6693 6643 6707
= 7 364
imp 6709 89
all 6710
imp 6711 89
= 6613 6683
imp 6713 89
all 6714
imp 6715 89
imp 752 6716
spec 6717 1 812
spec 209 127 1706
spec 251 127 1708
mp 6597 6720 812
mp 2171 6719 6721
mp 6676 6722 812
mp 6712 6718 6723
mp 4574 6708 6724
mp 6681 812 6725
intro 6726
* 3165 112
s 6728
* 6683 6729
= 6613 6730
imp 6731 89
all 6732
imp 6733 89
subst 1756 1 127 812 1758
* 816 690
s 6736
* 6737 1
= 6738 5
imp 6739 89
all 6740
imp 6741 89
* 6643 4235
= 1 6677
* 4544 1
* 1 4544
= 6745 6746
spec 66 4235 812
spec 6747 6643 6748
refl 6644
law 6750
subst 6744 6644 6743 6749 6751
* 563 519
s 6753
* 6754 1
= 6755 6599
imp 6756 89
all 6757
imp 6758 89
= 6738 6729
imp 6760 89
all 6761
imp 6762 89
* 6729 5
= 6738 6764
imp 6765 89
all 6766
imp 6767 89
imp 6763 6768
* 833 753
s 6770
* 6771 1
= 6772 17
imp 6773 89
all 6774
imp 6775 89
= 6772 69
imp 6777 89
all 6778
imp 6779 89
imp 6776 6780
all 6781
* 561 512
s 6783
spec 249 6784 812
spec 6782 6643 6785
spec 6769 4235 6786
* 6784 17
= 6788 6643
spec 6757 17 812
mp 6789 6790 812
intro 6791
mp 6759 6787 6792
subst 6742 6743 6644 6752 6793
subst 6734 127 1 6735 6794
mp 6681 812 6795
intro 6796
mp 6676 6727 6797
intro 6798
dne 6799
subst 6642 6644 6648 6674 6800
intro 6801
gen 6802
mp 6634 6637 6803
intro 6804
mp 6624 812 6805
intro 6806
gen 6807
mp 6517 812 6808
intro 6809
dne 6810
mp 6608 812 6811
intro 6812
gen 6813
mp 6520 6593 6814
intro 6815
dne 6816
mp 6513 812 6817
intro 6818
gen 6819
mp 6431 6498 6820
intro 6821
dne 6822
intro 6823
intro 6824
gen 6825
mp 6446 6494 6826
mp 6434 6438 6827
intro 6828
intro 6829
gen 6830
gen 6831
mp 443 6427 6832
intro 6833
* 17 1497
+ 6835 5
* 112 6836
s 6837
= 6838 1
* 17 17
* 5 6840
* 1 6841
* 1 17
+ 6843 5495
+ 6842 6844
+ 51 6845
s 348
* 6847 1497
= 1 6848
= 6848 1
+ 51 5495
+ 51 6843
* 6851 6852
+ 51 5473
+ 51 5471
* 6854 6855
= 6856 1
+ 6842 5495
+ 6852 6858
* 5 5476
+ 6860 5473
+ 6855 6861
= 6862 1
+ 6843 6858
+ 51 6864
+ 5471 6861
+ 51 6866
= 6867 216
+ 6860 1
+ 5471 6869
+ 5471 1
+ 6860 6871
= 6870 6872
+ 5496 8
+ 5496 1
+ 5 6875
= 6874 6876
all 6877
spec 34 6843 812
spec 6878 6842 6879
spec 6873 5495 6880
refl 6865
law 6882
subst 6868 6864 6845 6881 6883
+ 6855 1
+ 51 6871
= 6885 6886
+ 4997 1
= 6888 6332
all 6889
spec 23 51 812
spec 6890 6843 6891
spec 6887 6858 6892
subst 6863 6865 6846 6884 6893
* 51 6852
* 5495 6852
+ 6895 6896
* 51 6855
* 5473 6855
+ 6898 6899
= 6900 1
+ 6852 6896
+ 6855 6899
= 6903 6885
= 6899 1
+ 5495 6842
+ 5473 1
+ 1 5473
= 6907 6908
spec 15 5495 812
spec 6909 6842 6910
* 5495 6843
+ 5793 6912
* 5473 51
* 5473 5471
+ 6914 6915
= 6916 1
+ 5495 6912
+ 5473 6915
= 6919 6907
= 6915 1
* 1 6840
* 5 6922
* 5 5475
* 17 6924
= 6925 1
* 64 6840
spec 5802 6840 5803
* 59 6840
* 69 5475
* 1 5475
= 6930 6931
= 70 6843
spec 66 5 812
spec 6933 1 6934
refl 6929
law 6936
subst 6932 59 64 6935 6937
= 1 6930
* 148 1
* 112 59
= 6940 6941
all 6942
spec 86 5 812
spec 6943 1 6944
spec 84 6840 6945
subst 6939 6929 6923 6946 6937
subst 6926 6929 6927 6938 6947
subst 6926 6927 6842 6928 6948
* 17 6843
* 5 6950
* 112 5471
* 17 6952
= 6953 70
= 6952 1
* 6843 17
* 5471 1
* 5 238
= 6957 6958
spec 85 17 5339
spec 6959 17 6960
* 70 17
* 148 112
= 6963 5989
= 238 5989
spec 66 17 812
spec 6965 1 6966
refl 6962
law 6968
subst 6964 70 6843 6967 6969
= 1 6963
spec 5732 1 5733
spec 6942 17 6972
subst 6971 6962 6950 6973 6969
subst 6955 6962 6956 6970 6974
subst 6955 6956 6922 6961 6975
refl 6951
law 6977
subst 6954 6950 6922 6976 6978
* 17 238
= 5820 6980
spec 6943 17 6944
spec 6981 6843 6982
subst 6921 6951 6923 6979 6983
subst 6921 6923 6842 6949 6984
refl 6918
law 6986
subst 6920 6912 6842 6985 6987
+ 1 6915
= 6916 6989
spec 53 5495 812
refl 6913
law 6992
subst 6990 5793 5495 6991 6993
subst 6917 6918 6906 6988 6994
* 5473 216
+ 6914 5820
= 6996 6997
* 5498 8
* 5498 5
+ 7000 5726
= 6999 7001
all 7002
spec 74 5495 812
spec 7003 51 7004
spec 6998 6843 7005
subst 6905 6913 6906 6995 7006
subst 6905 6906 6858 6911 7007
refl 6902
law 7009
subst 6904 6896 6858 7008 7010
+ 1 6899
= 6900 7012
= 6898 1
* 51 51
* 51 6843
+ 7015 7016
* 51 5471
+ 7015 7018
= 7019 1
+ 51 7016
+ 51 7018
= 7022 216
spec 56 6843 812
refl 7021
law 7025
subst 7023 7016 6843 7024 7026
+ 1 7018
= 7019 7028
spec 56 51 812
refl 7017
law 7031
subst 7029 7015 51 7030 7032
subst 7020 7021 6852 7027 7033
* 51 216
+ 7015 55
= 7035 7036
spec 6301 51 6302
spec 7037 6843 7038
subst 7014 7017 6852 7034 7039
refl 6897
law 7041
subst 7013 6895 6852 7040 7042
subst 6901 6902 6859 7011 7043
* 6854 1
+ 55 5820
= 7045 7046
spec 5001 5495 5002
spec 7047 6852 7048
subst 6857 6897 6859 7044 7049
subst 6857 6859 6846 6894 7050
* 6851 402
* 6854 1497
= 7053 7045
= 1497 1
+ 6843 51
+ 1 5471
= 6871 7057
spec 15 6843 812
spec 7058 51 7059
s 6843
+ 5471 51
= 1 7062
= 7062 1
+ 6843 0
s 7065
+ 5471 0
s 7067
= 7068 193
add0 6843
law 7070
refl 7066
law 7072
subst 7069 7065 6843 7071 7073
addS 6843 0
law 7075
subst 7064 7066 7061 7074 7076
refl 7056
law 7078
subst 7063 7056 7061 7077 7079
= 1497 193
refl 402
law 7082
subst 7081 70 6843 6967 7083
subst 7055 7061 7056 7080 7084
subst 7055 7056 6852 7060 7085
refl 7052
law 7087
subst 7054 402 6852 7086 7088
* 1 1497
= 6848 7090
= 6847 1
+ 5495 51
spec 6909 51 6910
s 5495
+ 5473 51
= 1 7096
= 7096 1
+ 5495 0
s 7099
+ 5473 0
s 7101
= 7102 193
add0 5495
law 7104
refl 7100
law 7106
subst 7103 7099 5495 7105 7107
addS 5495 0
law 7109
subst 7098 7100 7095 7108 7110
refl 7093
law 7112
subst 7097 7093 7095 7111 7113
= 6847 193
spec 6965 5 6966
refl 407
law 7117
subst 7115 69 5495 7116 7118
subst 7092 7095 7093 7114 7119
subst 7092 7093 6851 7094 7120
refl 408
law 7122
subst 7091 407 6851 7121 7123
subst 6850 7052 6853 7089 7124
subst 6850 6853 6846 7051 7125
subst 6849 408 6846 7126 7123
+ 6845 51
+ 5471 5473
+ 6860 7129
+ 7130 51
= 7131 1
+ 51 6844
+ 6842 7133
+ 6860 216
+ 51 6869
= 7135 7136
* 17 5501
+ 7138 8
+ 7138 1
+ 5 7140
= 7139 7141
all 7142
spec 34 6842 812
spec 7143 51 7144
spec 7137 6844 7145
+ 6844 51
+ 6842 7147
+ 7129 51
+ 6860 7149
= 7150 6869
= 7149 1
+ 6843 6851
+ 5471 216
= 7154 6886
spec 6878 51 6879
spec 7155 5495 7156
+ 6843 7093
+ 5471 7096
= 7159 6871
refl 7158
law 7161
subst 7160 7093 6851 7094 7162
+ 7129 1
+ 5471 6907
= 7164 7165
+ 5496 5
+ 7167 1
= 7168 6874
all 7169
spec 23 6843 812
spec 7170 5495 7171
spec 7166 51 7172
subst 7152 7158 7153 7163 7173
subst 7152 7153 7133 7157 7174
refl 7148
law 7176
subst 7151 7147 7133 7175 7177
+ 7130 1
+ 6860 7164
= 7179 7180
+ 7138 5
+ 7182 1
= 7183 7139
all 7184
spec 23 6842 812
spec 7185 6844 7186
spec 7181 51 7187
subst 7132 7148 7134 7178 7188
subst 7132 7134 6846 7146 7189
s 6845
= 1 7131
+ 6845 0
s 7193
+ 7130 0
s 7195
= 7196 193
add0 6845
law 7198
refl 7194
law 7200
subst 7197 7193 6845 7199 7201
addS 6845 0
law 7203
subst 7132 7194 7191 7202 7204
refl 7128
law 7206
subst 7192 7128 7191 7205 7207
= 6838 193
= 6837 1
* 1 5495
+ 7211 5
+ 1 7212
* 17 7213
* 5 5473
+ 7215 17
+ 5 7216
* 112 7217
= 7218 1
* 17 7212
+ 70 7220
* 112 7216
+ 148 7222
= 7223 1
+ 6843 7220
+ 5471 7222
= 7226 6871
= 7222 1
* 17 7211
+ 7229 69
* 112 7215
+ 7231 348
= 7232 1
+ 6842 69
+ 6860 348
= 7235 6869
refl 7234
law 7237
subst 7236 69 5495 7116 7238
+ 1 348
= 7232 7240
= 7231 1
* 17 5495
* 1 7243
* 5 6189
= 7245 59
= 6189 1
* 5495 17
spec 6981 17 6982
* 69 17
= 6195 5989
refl 7250
law 7252
subst 7251 69 5495 7116 7253
= 1 6195
* 348 1
* 112 70
= 7256 7257
spec 5732 5 5733
spec 7258 17 7259
subst 7255 7250 7243 7260 7253
subst 7247 7250 7248 7254 7261
subst 7247 7248 6841 7249 7262
refl 7244
law 7264
subst 7246 7243 6841 7263 7265
* 6843 5495
spec 6959 5495 6960
* 70 5495
* 148 5473
= 7270 5474
refl 7269
law 7272
subst 7271 70 6843 6967 7273
= 1 7270
spec 6942 5495 6972
subst 7275 7269 7229 7276 7273
subst 7242 7269 7267 7274 7277
subst 7242 7267 7244 7268 7278
subst 7242 7244 6842 7266 7279
refl 7230
law 7281
subst 7241 7229 6842 7280 7282
subst 7233 7234 6858 7239 7283
+ 7215 1
* 112 7285
+ 7231 238
= 7286 7287
spec 5699 7211 5700
spec 7288 5 7289
subst 7228 7230 6858 7284 7290
refl 7225
law 7292
subst 7227 7220 6858 7291 7293
+ 1 7222
= 7223 7295
refl 7221
law 7297
subst 7296 70 6843 6967 7298
subst 7224 7225 6864 7294 7299
spec 5699 1 5700
spec 4845 7212 7301
subst 7219 7221 6864 7300 7302
subst 7219 6864 6845 6881 7303
= 6837 238
= 6836 1
+ 7212 1
+ 7216 5
= 7308 1
+ 7211 13
+ 7215 8
+ 5 7285
= 7311 7312
* 17 5498
+ 7314 8
+ 7314 1
+ 5 7316
= 7315 7317
all 7318
spec 34 7211 812
spec 7319 1 7320
spec 7313 5 7321
+ 7211 8
+ 7215 18
= 7324 7285
refl 7323
law 7326
subst 7325 8 13 5046 7327
+ 7216 1
+ 7215 25
= 7329 7330
+ 7314 5
+ 7332 1
= 7333 7315
all 7334
spec 23 7211 812
spec 7335 5 7336
spec 7331 1 7337
subst 7309 7323 7310 7328 7338
subst 7309 7310 7213 7322 7339
= 6836 13
= 6835 1
* 5 6852
* 17 6855
= 7344 1
+ 5 7211
spec 4146 7211 4147
* 5 6843
+ 4829 7348
* 17 5471
+ 4832 7350
= 7351 1
+ 5 7348
+ 17 7350
= 7354 25
= 7350 1
* 64 17
spec 5802 17 5803
* 59 17
* 69 112
= 7360 5989
refl 7359
law 7362
subst 7361 59 64 6935 7363
= 1 7360
spec 84 17 6945
subst 7365 7359 7348 7366 7363
subst 7356 7359 7357 7364 7367
subst 7356 7357 7211 7358 7368
refl 7353
law 7370
subst 7355 7348 7211 7369 7371
+ 1 7350
= 7351 7373
refl 7349
law 7375
subst 7374 4829 5 4855 7376
subst 7352 7353 7346 7372 7377
spec 4862 6843 4863
subst 7345 7349 7346 7378 7379
subst 7345 7346 7212 7347 7380
= 6835 70
refl 403
law 7383
subst 7382 402 6852 7086 7384
subst 7342 7343 7212 7381 7385
refl 404
law 7387
subst 7341 403 7212 7386 7388
subst 7306 7307 7213 7340 7389
refl 405
law 7391
subst 7305 404 7213 7390 7392
subst 7210 7214 6845 7304 7393
refl 406
law 7395
subst 7209 405 6845 7394 7396
subst 6839 7191 7128 7208 7397
subst 6839 7128 6846 7190 7398
subst 6839 6846 408 7127 7399
gen 7400
gen 7401
gen 7402
mp 412 6834 7403
intro 7404
* 1280 5
* 6784 1
s 7407
= 7406 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 58 364
imp 7416 89
all 7417
spec 2848 193 812
spec 220 1 812
mp 220 7419 7420
= 113 127
imp 7422 89
all 7423
imp 7424 89
imp 635 186
imp 2676 7426
spec 6479 17 6480
spec 7427 112 7428
+ 193 5
= 7430 17
spec 421 5 812
+ 6 17
= 7433 1
+ 51 13
+ 168 5
= 1 7436
= 7436 1
+ 51 17
+ 7439 5
= 7440 1
+ 51 18
= 7442 216
refl 6332
law 7444
subst 7443 8 13 5046 7445
+ 7439 1
+ 51 25
= 7447 7448
spec 6890 5 6891
spec 7449 1 7450
subst 7441 6332 7435 7446 7451
= 7436 13
= 168 1
+ 5 51
spec 4146 51 4147
+ 17 51
= 1 7457
= 7457 1
+ 5 0
s 7460
+ 17 0
s 7462
= 7463 193
add0 5
law 7465
refl 7461
law 7467
subst 7464 7460 5 7466 7468
addS 5 0
law 7470
subst 7459 7461 6 7469 7471
refl 7455
law 7473
subst 7458 7455 6 7472 7474
subst 7454 7455 4997 7456 7475
refl 7
law 7477
subst 7453 6 4997 7476 7478
subst 7438 6888 7435 7452 7479
subst 7437 7 7435 7480 7478
+ 216 5
spec 6890 1 6891
spec 6889 5 7483
= 7433 42
= 6 1
+ 1 51
spec 15 1 812
spec 14 51 7488
= 1 7455
= 7455 1
+ 1 0
s 7492
= 7461 193
add0 1
law 7495
refl 7493
law 7497
subst 7494 7492 1 7496 7498
addS 1 0
law 7500
subst 7491 7493 193 7499 7501
refl 7487
law 7503
subst 7490 7487 193 7502 7504
subst 7486 7487 216 7489 7505
refl 7430
law 7507
subst 7485 193 216 7506 7508
subst 7434 7482 7435 7484 7509
subst 7434 7435 7 7481 7510
subst 7434 7 17 812 7511
mp 7431 7432 7512
intro 7513
mp 423 7429 7514
mp 7425 7515 812
mp 4168 7421 7516
* 1532 5
s 6755
= 7518 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
* 1280 1
* 1279 1279
* 1279 7528
s 7529
= 7527 7530
imp 7531 89
all 7532
= 216 1279
imp 7534 89
all 7535
imp 7536 89
spec 346 380 812
= 216 568
imp 7539 89
all 7540
imp 7541 89
imp 229 7542
imp 4345 7543
spec 236 168 812
spec 7544 364 7545
mp 4341 7546 4376
mp 2887 7547 812
mp 7537 7538 7548
* 563 690
s 7550
* 7551 5
s 6738
= 7552 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
* 561 17
* 561 1531
* 7561 7562
+ 7563 5
* 1532 7564
= 7565 7519
imp 7566 89
all 7567
imp 7568 89
* 283 5
* 283 1279
* 7570 7571
+ 7572 1
spec 7558 7573 812
* 1280 7573
* 6784 7572
s 7576
= 7575 7577
spec 7567 7572 812
= 7565 1
* 1280 7572
+ 7581 7527
* 1532 7563
+ 7583 7518
= 7584 1
+ 7581 7530
* 1531 1531
* 1531 7587
s 7588
+ 7583 7589
= 7590 1
* 513 7572
s 7592
+ 7581 7593
* 1324 7563
s 7595
+ 7583 7596
= 7597 1
+ 1280 513
* 7599 7572
s 7600
+ 1532 1324
* 7602 7563
s 7603
* 1 7563
s 7605
= 7604 7606
= 1 6754
= 6754 1
+ 283 168
* 7610 512
s 7611
+ 561 283
* 7613 519
s 7614
= 7615 1
+ 1279 513
s 7617
= 1 7602
+ 1532 1
+ 1531 1
s 7621
= 7620 7622
spec 11 1279 812
spec 7623 513 7624
refl 7599
law 7626
subst 7619 7599 7618 7625 7627
= 7615 193
* 7613 1
+ 571 288
= 7630 7631
+ 563 5
* 7633 1
+ 3586 59
= 7634 7635
all 7636
spec 80 283 812
spec 7637 168 7638
spec 7632 512 7639
refl 7612
law 7641
subst 7629 7611 7617 7640 7642
subst 7616 7618 7599 7628 7643
* 1 519
s 7645
= 6754 7646
+ 283 17
s 7648
= 1 7613
addS 283 17
law 7651
refl 7610
law 7653
subst 7650 7610 7649 7652 7654
= 563 193
+ 561 112
= 1 7657
refl 7648
law 7659
subst 7658 7648 127 812 7660
refl 561
law 7662
subst 7656 127 7648 7661 7663
subst 5009 7649 7610 7655 7664
refl 6784
law 7666
subst 7647 561 7610 7665 7667
subst 7609 7612 7599 7644 7668
subst 7608 6784 7599 7669 7667
refl 7601
law 7671
subst 7607 7599 6784 7670 7672
+ 7581 7592
s 7674
+ 7583 7595
s 7676
= 7677 193
= 1 7603
* 7602 1
* 1532 1
* 1324 1
+ 7681 7682
= 7680 7683
+ 7551 5
* 7685 1
* 7551 1
+ 7687 59
= 7686 7688
all 7689
spec 80 1280 812
spec 7690 513 7691
spec 7684 7572 7692
refl 7600
law 7694
subst 7679 7600 7674 7693 7695
refl 7675
law 7697
subst 7678 7674 7600 7696 7698
addS 7581 7592
law 7700
subst 7598 7675 7601 7699 7701
subst 7598 7601 7577 7673 7702
+ 7583 193
= 7590 7704
= 1 7595
= 7595 1
* 168 7570
* 512 7571
* 7708 7709
* 519 7562
* 1 7711
= 7712 7588
* 283 7561
= 1 7714
= 7714 1
* 168 5
* 283 7717
* 283 17
* 561 7719
= 7720 571
refl 7718
law 7722
subst 7721 7717 512 812 7723
+ 7215 5471
+ 5495 7725
+ 5 7726
= 1 7720
= 7720 1
+ 5 5495
* 5640 7730
* 4978 5478
= 7732 1
+ 7730 7725
+ 5478 1
+ 17 6907
= 7735 7736
spec 4735 5495 4736
spec 7737 7725 7738
* 51 7730
* 112 7730
+ 7740 7741
* 51 5478
* 127 5478
+ 7743 7744
= 7745 1
+ 7730 7741
+ 5478 7744
= 7748 7735
= 7744 1
+ 5471 7215
+ 1 5496
= 6875 7752
spec 15 5471 812
spec 7753 7215 7754
* 112 5495
+ 148 7756
* 127 5473
+ 146 7758
= 7759 1
+ 5471 7756
+ 5496 7758
= 7762 6875
= 7758 1
* 5 348
* 17 5466
= 7766 70
refl 7765
law 7768
subst 7767 348 5473 5894 7769
* 5471 17
* 5496 1
* 17 5342
= 7772 7773
spec 6943 112 6944
spec 7774 17 7775
* 148 17
* 146 112
= 7778 5989
refl 7777
law 7780
subst 7779 148 5471 6230 7781
= 1 7778
* 146 1
* 127 70
= 7784 7785
spec 6205 5 6206
spec 7786 17 7787
subst 7783 7777 7756 7788 7781
subst 7764 7777 7771 7782 7789
subst 7764 7771 7765 7776 7790
subst 7764 7765 7215 7770 7791
refl 7761
law 7793
subst 7763 7756 7215 7792 7794
+ 1 7758
= 7759 7796
refl 7757
law 7798
subst 7797 148 5471 6230 7799
subst 7760 7761 7751 7795 7800
* 127 25
+ 146 5342
= 7802 7803
* 364 8
+ 5344 4994
= 7805 7806
all 7807
spec 74 112 812
spec 7808 5 7809
spec 7804 5495 7810
subst 7750 7757 7751 7801 7811
subst 7750 7751 7725 7755 7812
refl 7747
law 7814
subst 7749 7741 7725 7813 7815
+ 1 7744
= 7745 7817
= 7743 1
* 51 5495
+ 719 7820
+ 1249 6276
= 7822 1
+ 5 7820
+ 17 6276
= 7825 25
spec 56 5495 812
refl 7824
law 7828
subst 7826 7820 5495 7827 7829
+ 1 6276
= 7822 7831
refl 7821
law 7833
subst 7832 719 5 6290 7834
subst 7823 7824 7730 7830 7835
spec 6297 5495 6303
subst 7819 7821 7730 7836 7837
refl 7742
law 7839
subst 7818 7740 7730 7838 7840
subst 7746 7747 7734 7816 7841
spec 6398 7730 6399
subst 7733 7742 7734 7842 7843
subst 7733 7734 7727 7739 7844
* 5640 7717
* 4978 7719
= 7847 6396
= 7719 1
* 7439 5
* 5640 17
= 7851 1
+ 719 69
+ 1249 348
= 7854 1
+ 5 69
+ 17 348
= 7857 25
refl 7856
law 7859
subst 7858 69 5495 7116 7860
= 7854 7240
refl 7853
law 7863
subst 7862 719 5 6290 7864
subst 7855 7856 7730 7861 7865
= 6377 6380
spec 5001 17 5002
spec 7867 5 7868
subst 7852 7853 7730 7866 7869
= 7719 6843
= 283 1
spec 2475 51 2476
= 1 5848
= 5848 1
= 5853 193
add0 17
law 7877
refl 7463
law 7879
subst 7876 7462 17 7878 7880
addS 17 0
law 7882
subst 7875 7463 168 7881 7883
refl 7457
law 7885
subst 7874 7457 168 7884 7886
subst 7872 7457 7439 7873 7887
refl 7717
law 7889
subst 7871 168 7439 7888 7890
subst 7849 7850 7730 7870 7891
refl 7846
law 7893
subst 7848 7717 7730 7892 7894
* 1 7719
= 7720 7896
subst 7897 283 5640 5866 7723
subst 7729 7846 7731 7895 7898
subst 7729 7731 7727 7845 7899
subst 7728 7718 7727 7900 7723
+ 5 5471
* 7439 7902
+ 17 5496
* 5640 7904
= 7905 1
+ 5495 7215
+ 7902 7907
+ 5473 7314
+ 7904 7909
= 7910 1
+ 5471 7907
+ 5 7912
+ 5496 7909
+ 17 7914
= 7915 25
= 7914 1
+ 5495 7751
+ 5496 7314
+ 5473 7919
= 7920 6907
refl 7918
law 7922
subst 7921 7751 7725 7755 7923
+ 5496 6907
+ 5473 6875
= 7925 7926
+ 5611 8
+ 5611 1
+ 5 7929
= 7928 7930
all 7931
spec 34 5471 812
spec 7932 5495 7933
spec 7927 7215 7934
subst 7917 7918 7726 7924 7935
refl 7913
law 7937
subst 7916 7912 7726 7936 7938
+ 7904 1
+ 17 6875
= 7940 7941
spec 4735 5471 4736
spec 7942 7907 7943
subst 7911 7913 7727 7939 7944
* 51 7902
* 17 7902
+ 7946 7947
* 51 7904
* 112 7904
+ 7949 7950
= 7951 1
+ 7902 7947
+ 7904 7950
= 7954 7940
= 7950 1
+ 69 7350
* 112 5496
+ 348 7958
= 7959 1
+ 5495 7350
+ 5473 7958
= 7962 6907
= 7958 1
* 5495 112
spec 6981 112 6982
* 348 127
= 7967 5334
refl 7360
law 7969
subst 7968 69 5495 7116 7970
= 1 7967
spec 7258 112 7259
subst 7972 7360 7350 7973 7970
subst 7964 7360 7965 7971 7974
subst 7964 7965 7215 7966 7975
refl 7961
law 7977
subst 7963 7350 7215 7976 7978
+ 1 7958
= 7959 7980
refl 7957
law 7982
subst 7981 69 5495 7116 7983
subst 7960 7961 7907 7979 7984
* 112 25
+ 348 238
= 7986 7987
spec 5699 5 5700
spec 7988 5471 7989
subst 7956 7957 7907 7985 7990
refl 7953
law 7992
subst 7955 7947 7907 7991 7993
+ 1 7950
= 7951 7995
= 7949 1
+ 719 7018
* 51 5496
+ 1249 7999
= 8000 1
+ 5 7018
+ 17 7999
= 8003 25
spec 56 5471 812
refl 8002
law 8006
subst 8004 7018 5471 8005 8007
+ 1 7999
= 8000 8009
refl 7998
law 8011
subst 8010 719 5 6290 8012
subst 8001 8002 7902 8008 8013
spec 6297 5471 6303
subst 7997 7998 7902 8014 8015
refl 7948
law 8017
subst 7996 7946 7902 8016 8018
subst 7952 7953 7908 7994 8019
spec 7867 7902 7868
subst 7906 7948 7908 8020 8021
subst 7906 7908 7727 7945 8022
* 7439 7570
* 5640 7561
= 8025 6377
= 7561 1
* 5640 5
* 4978 17
= 8029 1
+ 719 148
+ 1249 146
= 8032 1
+ 5 148
+ 17 146
= 8035 25
refl 8034
law 8037
subst 8036 148 5471 6230 8038
+ 1 146
= 8032 8040
refl 8031
law 8042
subst 8041 719 5 6290 8043
subst 8033 8034 7902 8039 8044
spec 6398 5 6399
subst 8030 8031 7902 8045 8046
= 7561 6843
refl 7570
law 8049
subst 8048 283 5640 5866 8050
subst 8027 8028 7902 8047 8051
refl 8024
law 8053
subst 8026 7570 7902 8052 8054
* 1 7561
= 7714 8056
refl 7708
law 8058
subst 8057 168 7439 7888 8059
subst 7716 8024 7903 8055 8060
subst 7716 7903 7727 8023 8061
subst 7716 7727 7718 7901 8062
subst 7716 7718 1279 7724 8063
subst 7715 7708 1279 8064 8059
* 1531 1
= 8066 7588
= 1 7711
= 7711 1
* 512 283
* 8070 1279
* 519 561
* 8072 1531
* 1 1531
= 8073 8074
* 519 1
= 8076 7645
spec 66 512 812
spec 8077 283 8078
refl 8071
law 8080
subst 8075 8070 1279 8079 8081
= 1 8073
* 8072 1
* 519 571
= 8084 8085
* 1791 1
* 690 59
= 8087 8088
all 8089
spec 86 512 812
spec 8090 283 8091
spec 8086 1279 8092
subst 8083 8071 7709 8093 8081
subst 8069 8071 7528 8082 8094
refl 7709
law 8096
subst 8068 7709 7528 8095 8097
refl 7529
law 8099
subst 8067 7528 7709 8098 8100
subst 7713 1279 7708 8065 8101
* 7561 1
* 1324 8103
* 7714 8076
= 8104 8105
* 4451 59
* 690 1
* 568 8108
= 8107 8109
all 8110
* 3582 59
* 734 70
= 8112 8113
all 8114
all 8115
spec 354 168 812
spec 8116 512 8117
spec 8111 7570 8118
spec 8106 7571 8119
subst 7707 7710 7529 8102 8120
refl 7592
law 8122
subst 7706 7592 7529 8121 8123
refl 7586
law 8125
subst 7705 7529 7592 8124 8126
subst 7591 7594 7577 7703 8127
+ 7583 1
= 7584 8129
refl 7582
law 8131
subst 8130 7527 7530 812 8132
subst 7585 7586 7577 8128 8133
+ 7563 1
* 1532 8135
+ 7583 7681
= 8136 8137
* 7551 8
+ 7552 7687
= 8139 8140
all 8141
spec 74 1280 812
spec 8142 7572 8143
spec 8138 1 8144
subst 7580 7582 7577 8134 8145
mp 7578 7579 8146
intro 8147
mp 7569 7574 8148
intro 8149
mp 7560 812 8150
intro 8151
gen 8152
mp 7533 7549 8153
intro 8154
dne 8155
mp 7526 812 8156
intro 8157
gen 8158
mp 7418 7517 8159
intro 8160
dne 8161
mp 7415 812 8162
intro 8163
gen 8164
mp 378 812 8165
intro 8166
dne 8167
intro 8168
intro 8169
intro 8170
intro 8171
gen 8172
gen 8173
gen 8174
gen 8175
mp 401 7405 8176
intro 8177
* 5466 69
= 8179 1
* 112 83
* 112 69
* 127 8182
= 8183 1
* 112 5801
* 146 148
= 1 8186
spec 7786 70 7787
refl 350
law 8189
subst 8187 350 8185 8188 8190
= 8183 5342
= 8182 1
* 17 148
= 1 8194
= 8194 1
= 8194 70
refl 5801
law 8198
subst 8197 70 6843 6967 8199
subst 8196 7348 7211 7369 8200
subst 8195 5801 7211 8201 8199
* 17 64
= 7756 1
* 1 69
= 7765 59
refl 8205
law 8207
subst 8206 69 5495 7116 8208
* 6843 5
spec 6959 5 6960
* 70 5
= 7777 6843
refl 8212
law 8214
subst 8213 70 6843 6967 8215
= 1 7777
spec 6942 5 6972
subst 8217 8212 8203 8218 8215
subst 8204 8212 8210 8216 8219
subst 8204 8210 8205 8211 8220
subst 8204 8205 7211 8209 8221
= 8182 238
refl 83
law 8224
subst 8223 59 64 6935 8225
subst 8193 8203 7211 8222 8226
subst 8193 7211 5801 8202 8227
refl 8181
law 8229
subst 8192 83 5801 8228 8230
subst 8184 8185 350 8191 8231
spec 6204 59 6207
subst 8180 8181 350 8232 8233
gen 8234
gen 8235
gen 8236
gen 8237
mp 355 8178 8238
intro 8239
spec 337 1 812
mp 229 8241 812
* 168 1
* 17 6840
s 8244
= 8243 8245
imp 8246 89
all 8247
imp 8248 89
s 59
* 6 8250
= 8251 341
spec 8247 8250 812
s 64
* 193 8254
* 1 1
* 1 8256
s 8257
= 8255 8258
subst 3145 5 193 812 3147
s 6
* 6 5
s 8262
* 8261 8263
= 8264 1
+ 8256 8257
+ 8256 8266
+ 8256 8267
+ 1 8268
+ 1 8269
+ 1 8270
+ 51 8271
+ 51 8272
* 193 193
* 193 8274
s 8275
* 6 6
* 6 8277
s 8278
= 1 8279
= 8279 1
+ 8272 51
+ 339 340
+ 339 8283
+ 339 8284
+ 5 8285
+ 5 8286
+ 5 8287
+ 51 8288
+ 8289 51
= 8290 1
+ 8271 51
+ 51 8292
+ 8288 51
+ 51 8294
= 8295 216
= 8294 1
+ 51 8270
+ 1 8298
spec 6333 8270 6335
+ 8270 51
+ 1 8301
+ 8287 51
+ 5 8303
= 8304 8
= 8303 1
+ 51 8269
+ 1 8307
spec 6333 8269 6335
+ 8269 51
+ 1 8310
+ 8286 51
+ 5 8312
= 8313 8
= 8312 1
+ 51 8268
+ 1 8316
spec 6333 8268 6335
+ 8268 51
+ 1 8319
+ 8285 51
+ 5 8321
= 8322 8
= 8321 1
+ 51 8267
+ 8256 8325
+ 339 216
+ 339 1
+ 51 8328
= 8327 8329
+ 6840 8
+ 6840 1
+ 5 8332
= 8331 8333
all 8334
spec 34 8256 812
spec 8335 51 8336
spec 8330 8267 8337
+ 8267 51
+ 8256 8339
+ 8284 51
+ 339 8341
= 8342 8328
= 8341 1
+ 51 8266
+ 8256 8345
spec 8330 8266 8337
+ 8266 51
+ 8256 8348
+ 8283 51
+ 339 8350
= 8351 8328
= 8350 1
+ 51 8257
+ 8256 8354
spec 8330 8257 8337
+ 8257 51
+ 8256 8357
+ 340 51
+ 339 8359
= 8360 8328
+ 340 1
+ 1 340
= 8362 8363
spec 15 8257 812
spec 8364 51 8365
refl 8358
law 8367
subst 8361 8357 8354 8366 8368
+ 8283 1
+ 339 8362
= 8370 8371
+ 6840 5
+ 8373 1
= 8374 8331
all 8375
spec 23 8256 812
spec 8376 8257 8377
spec 8372 51 8378
subst 8353 8358 8355 8369 8379
subst 8353 8355 8345 8356 8380
refl 8349
law 8382
subst 8352 8348 8345 8381 8383
+ 8284 1
+ 339 8370
= 8385 8386
spec 8376 8266 8377
spec 8387 51 8388
subst 8344 8349 8346 8384 8389
subst 8344 8346 8325 8347 8390
refl 8340
law 8392
subst 8343 8339 8325 8391 8393
+ 8285 1
+ 339 8385
= 8395 8396
spec 8376 8267 8377
spec 8397 51 8398
subst 8324 8340 8326 8394 8399
subst 8324 8326 8316 8338 8400
refl 8320
law 8402
subst 8323 8319 8316 8401 8403
+ 8286 1
+ 5 8395
= 8405 8406
spec 22 8268 4778
spec 8407 51 8408
subst 8315 8320 8317 8404 8409
subst 8315 8317 8307 8318 8410
refl 8311
law 8412
subst 8314 8310 8307 8411 8413
+ 8287 1
+ 5 8405
= 8415 8416
spec 22 8269 4778
spec 8417 51 8418
subst 8306 8311 8308 8414 8419
subst 8306 8308 8298 8309 8420
refl 8302
law 8422
subst 8305 8301 8298 8421 8423
+ 8288 1
+ 5 8415
= 8425 8426
spec 22 8270 4778
spec 8427 51 8428
subst 8297 8302 8299 8424 8429
subst 8297 8299 8272 8300 8430
refl 8293
law 8432
subst 8296 8292 8272 8431 8433
+ 8289 1
+ 51 8425
= 8435 8436
spec 6890 8271 6891
spec 8437 51 8438
subst 8291 8293 8273 8434 8439
s 8272
= 1 8290
+ 8272 0
s 8443
+ 8289 0
s 8445
= 8446 193
add0 8272
law 8448
refl 8444
law 8450
subst 8447 8443 8272 8449 8451
addS 8272 0
law 8453
subst 8291 8444 8441 8452 8454
refl 8282
law 8456
subst 8442 8282 8441 8455 8457
= 8279 193
= 8278 1
+ 1 8256
+ 1 8461
+ 51 8462
* 216 8463
+ 5 339
+ 5 8465
+ 51 8466
* 4997 8467
= 8468 1
+ 1 8267
+ 8463 8470
+ 5 8284
+ 8467 8472
= 8473 1
+ 8462 8470
+ 51 8475
+ 8466 8472
+ 51 8477
= 8478 216
= 8477 1
+ 8461 8470
+ 1 8481
+ 8465 8472
+ 5 8483
= 8484 8
= 8483 1
+ 8256 8470
+ 1 8487
+ 339 8472
+ 5 8489
= 8490 8
+ 339 8
+ 5 8328
= 8492 8493
spec 8335 1 8336
spec 8494 8267 8495
refl 8488
law 8497
subst 8491 8487 8269 8496 8498
+ 8465 1
= 8500 8493
spec 22 8256 4778
spec 8501 8470 8502
subst 8486 8488 8270 8499 8503
refl 8482
law 8505
subst 8485 8481 8270 8504 8506
+ 8466 1
+ 5 8500
= 8508 8509
spec 22 8461 4778
spec 8510 8470 8511
subst 8480 8482 8271 8507 8512
refl 8476
law 8514
subst 8479 8475 8271 8513 8515
+ 8467 1
+ 51 8508
= 8517 8518
spec 6890 8462 6891
spec 8519 8470 8520
subst 8474 8476 8272 8516 8521
* 51 8463
* 1 8463
+ 8523 8524
* 51 8467
* 5 8467
+ 8526 8527
= 8528 1
+ 8463 8524
+ 8467 8527
= 8531 8517
= 8527 1
* 1 8462
+ 52 8534
* 5 8466
+ 4829 8536
= 8537 1
+ 1 8534
+ 5 8536
= 8540 8
= 8536 1
* 1 8461
+ 8256 8543
* 5 8465
+ 339 8545
= 8546 8328
* 5 8
+ 339 59
= 8548 8549
spec 73 1 4883
spec 8550 8256 8551
refl 8544
law 8553
subst 8547 8543 8266 8552 8554
spec 8550 8461 8551
subst 8542 8544 8267 8555 8556
refl 8539
law 8558
subst 8541 8534 8267 8557 8559
+ 1 8536
= 8537 8561
refl 8535
law 8563
subst 8562 52 1 4891 8564
subst 8538 8539 8470 8560 8565
spec 4898 8462 4899
subst 8533 8535 8470 8566 8567
refl 8530
law 8569
subst 8532 8524 8470 8568 8570
+ 1 8527
= 8528 8572
= 8526 1
* 51 8462
+ 7015 8575
* 51 8466
+ 7015 8577
= 8578 1
+ 51 8575
+ 51 8577
= 8581 216
= 8577 1
* 51 8461
+ 55 8584
* 51 8465
+ 719 8586
= 8587 1
+ 1 8584
+ 5 8586
= 8590 8
= 8586 1
* 51 8256
+ 55 8593
* 51 339
+ 719 8595
= 8596 1
+ 1 8593
+ 5 8595
= 8599 8
spec 56 8256 812
refl 8598
law 8602
subst 8600 8593 8256 8601 8603
+ 1 8595
= 8596 8605
refl 8594
law 8607
subst 8606 55 1 5401 8608
subst 8597 8598 8461 8604 8609
spec 6301 1 6302
spec 6300 8256 8611
subst 8592 8594 8461 8610 8612
refl 8589
law 8614
subst 8591 8584 8461 8613 8615
+ 1 8586
= 8587 8617
refl 8585
law 8619
subst 8618 55 1 5401 8620
subst 8588 8589 8462 8616 8621
spec 6300 8461 8611
subst 8583 8585 8462 8622 8623
refl 8580
law 8625
subst 8582 8575 8462 8624 8626
+ 1 8577
= 8578 8628
refl 8576
law 8630
subst 8629 7015 51 7030 8631
subst 8579 8580 8463 8627 8632
spec 7037 8462 7038
subst 8574 8576 8463 8633 8634
refl 8525
law 8636
subst 8573 8523 8463 8635 8637
subst 8529 8530 8471 8571 8638
spec 5001 1 5002
spec 5000 8463 8640
subst 8469 8525 8471 8639 8641
subst 8469 8471 8272 8522 8642
* 216 8274
* 4997 8277
= 8645 4998
= 8277 1
* 216 216
* 4997 4997
= 8649 1
+ 216 8461
spec 6889 8461 7483
* 1 216
+ 7035 8653
* 51 4997
* 5 4997
+ 8655 8656
= 8657 1
+ 216 8653
+ 4997 8656
= 8660 6888
= 8656 1
+ 52 8256
+ 4829 339
+ 1 339
= 8664 8665
refl 8663
law 8667
subst 8666 52 1 4891 8668
spec 4898 1 4899
subst 8662 8663 8461 8669 8670
refl 8659
law 8672
subst 8661 8653 8461 8671 8673
+ 1 8656
= 8657 8675
= 8655 1
+ 7015 719
= 8678 1
+ 51 55
+ 51 719
= 8681 216
refl 8680
law 8683
subst 8682 55 1 5401 8684
+ 1 719
= 8678 8686
refl 7036
law 8688
subst 8687 7015 51 7030 8689
subst 8679 8680 216 8685 8690
spec 7037 1 7038
subst 8677 7036 216 8691 8692
refl 8654
law 8694
subst 8676 7035 216 8693 8695
subst 8658 8659 8651 8674 8696
spec 5000 216 8640
subst 8650 8654 8651 8697 8698
subst 8650 8651 8463 8652 8699
* 216 193
* 4997 6
= 8702 4998
refl 8701
law 8704
subst 8703 193 216 7506 8705
* 1 6
= 8277 8707
refl 8274
law 8709
subst 8708 193 216 7506 8710
subst 8647 8701 8648 8706 8711
subst 8647 8648 8463 8700 8712
refl 8644
law 8714
subst 8646 8274 8463 8713 8715
* 1 8277
= 8278 8717
refl 8275
law 8719
subst 8718 193 216 7506 8720
subst 8460 8644 8464 8716 8721
subst 8460 8464 8272 8643 8722
refl 8276
law 8724
subst 8459 8275 8272 8723 8725
subst 8281 8441 8282 8458 8726
subst 8281 8282 8273 8440 8727
subst 8280 8276 8273 8728 8725
+ 51 216
+ 51 8461
* 8730 8731
+ 51 4997
+ 51 8465
* 8733 8734
= 8735 1
+ 1 8470
+ 51 8737
+ 8731 8738
+ 5 8472
+ 51 8740
+ 8734 8741
= 8742 1
+ 8461 8738
+ 51 8744
+ 8465 8741
+ 51 8746
= 8747 216
= 8746 1
+ 8256 8738
+ 1 8750
+ 339 8741
+ 5 8752
= 8753 8
= 8752 1
+ 8256 8737
+ 51 8756
+ 339 8740
+ 51 8758
= 8759 216
= 8758 1
spec 8494 8470 8495
subst 8761 8488 8270 8499 8762
refl 8757
law 8764
subst 8760 8756 8270 8763 8765
spec 8330 8737 8337
subst 8755 8757 8298 8766 8767
refl 8751
law 8769
subst 8754 8750 8298 8768 8770
spec 8501 8738 8502
subst 8749 8751 8299 8771 8772
subst 8749 8299 8272 8300 8773
refl 8745
law 8775
subst 8748 8744 8272 8774 8776
+ 8734 1
+ 51 8500
= 8778 8779
spec 6890 8461 6891
spec 8780 8738 8781
subst 8743 8745 8273 8777 8782
* 51 8731
* 216 8731
+ 8784 8785
* 51 8734
* 4997 8734
+ 8787 8788
= 8789 1
+ 8731 8785
+ 8734 8788
= 8792 8778
= 8788 1
+ 1 8266
+ 8731 8795
+ 5 8283
+ 8734 8797
= 8798 1
+ 8461 8795
+ 51 8800
+ 8465 8797
+ 51 8802
= 8803 216
= 8802 1
+ 8256 8795
+ 1 8806
+ 339 8797
+ 5 8808
= 8809 8
spec 8494 8266 8495
refl 8807
law 8812
subst 8810 8806 8470 8811 8813
spec 8501 8795 8502
subst 8805 8807 8737 8814 8815
refl 8801
law 8817
subst 8804 8800 8737 8816 8818
spec 8780 8795 8781
subst 8799 8801 8738 8819 8820
* 1 8731
+ 8784 8822
* 5 8734
+ 8787 8824
= 8825 1
+ 8731 8822
+ 8734 8824
= 8828 8778
= 8824 1
+ 52 8543
+ 4829 8545
= 8832 1
+ 1 8543
+ 5 8545
= 8835 8
refl 8834
law 8837
subst 8836 8543 8266 8552 8838
+ 1 8545
= 8832 8840
refl 8831
law 8842
subst 8841 52 1 4891 8843
subst 8833 8834 8795 8839 8844
spec 4898 8461 4899
subst 8830 8831 8795 8845 8846
refl 8827
law 8848
subst 8829 8822 8795 8847 8849
+ 1 8824
= 8825 8851
= 8787 1
+ 7015 8584
+ 7015 8586
= 8855 1
+ 51 8584
+ 51 8586
= 8858 216
refl 8857
law 8860
subst 8859 8584 8461 8613 8861
= 8855 8617
refl 8854
law 8864
subst 8863 7015 51 7030 8865
subst 8856 8857 8731 8862 8866
spec 7037 8461 7038
subst 8853 8854 8731 8867 8868
refl 8823
law 8870
subst 8852 8784 8731 8869 8871
subst 8826 8827 8796 8850 8872
spec 5000 8731 8640
subst 8794 8823 8796 8873 8874
subst 8794 8796 8738 8821 8875
refl 8791
law 8877
subst 8793 8785 8738 8876 8878
+ 1 8788
= 8789 8880
refl 8786
law 8882
subst 8881 8784 8731 8869 8883
subst 8790 8791 8739 8879 8884
* 8733 1
+ 55 4998
= 8886 8887
spec 5001 216 5002
spec 8888 8731 8889
subst 8736 8786 8739 8885 8890
subst 8736 8739 8273 8783 8891
* 193 1
s 8893
* 8730 8894
* 8733 8263
= 8896 8886
= 8263 1
+ 8461 51
+ 8465 51
= 8900 1
+ 51 8256
+ 1 8902
spec 6333 8256 6335
+ 8256 51
+ 1 8905
+ 339 51
+ 5 8907
= 8908 8
= 8328 8665
spec 15 8256 812
spec 8910 51 8911
refl 8906
law 8913
subst 8909 8905 8902 8912 8914
spec 8501 51 8502
subst 8901 8906 8903 8915 8916
subst 8901 8903 8731 8904 8917
s 8461
= 1 8900
+ 8461 0
s 8921
+ 8465 0
s 8923
= 8924 193
add0 8461
law 8926
refl 8922
law 8928
subst 8925 8921 8461 8927 8929
addS 8461 0
law 8931
subst 8901 8922 8919 8930 8932
refl 8899
law 8934
subst 8920 8899 8919 8933 8935
= 8263 193
= 8262 1
* 216 1
* 4997 5
= 8940 1
+ 55 8256
+ 719 339
= 8943 8665
refl 8942
law 8945
subst 8944 55 1 5401 8946
spec 5000 1 8640
subst 8941 8942 8461 8947 8948
= 8262 64
refl 8893
law 8951
subst 8950 193 216 7506 8952
subst 8938 8939 8461 8949 8953
refl 8894
law 8955
subst 8937 8893 8461 8954 8956
subst 8898 8919 8899 8936 8957
subst 8898 8899 8731 8918 8958
refl 8895
law 8960
subst 8897 8894 8731 8959 8961
* 1 8263
= 8264 8963
s 193
= 8261 1
+ 216 51
+ 4997 51
= 8968 1
+ 51 7487
+ 51 7455
= 8971 216
refl 8970
law 8973
subst 8972 7487 216 7489 8974
spec 6889 51 7483
subst 8969 8970 8730 8975 8976
s 216
= 1 8968
+ 216 0
s 8980
+ 4997 0
s 8982
= 8983 193
add0 216
law 8985
refl 8981
law 8987
subst 8984 8980 216 8986 8988
addS 216 0
law 8990
subst 8969 8981 8978 8989 8991
refl 8967
law 8993
subst 8979 8967 8978 8992 8994
= 8261 193
refl 8965
law 8997
subst 8996 193 216 7506 8998
subst 8966 8978 8967 8995 8999
subst 8966 8967 8730 8977 9000
* 8965 8894
refl 9002
law 9003
subst 8964 8965 8730 9001 9004
subst 8265 8895 8732 8962 9005
subst 8265 8732 8273 8892 9006
subst 8265 8273 8276 8729 9007
subst 8259 193 5 8260 9008
mp 8252 8253 9009
intro 9010
mp 8249 812 9011
intro 9012
gen 9013
mp 196 8242 9014
intro 9015
dne 9016
intro 9017
gen 9018
mp 347 8240 9019
intro 9020
spec 198 1 812
= 0 1
imp 9023 89
imp 229 9024
spec 189 0 812
spec 9025 1 9026
mp 229 9027 812
subst 1756 1 0 812 1758
mp 9023 9028 9029
intro 9030
mp 192 9022 9031
intro 9032
gen 9033
mp 338 9021 9034
intro 9035
imp 316 89
all 9037
= 3391 17
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 616 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
* 193 5
spec 300 9049 812
spec 9048 17 9050
imp 624 89
all 9052
imp 9053 89
spec 9052 1 812
imp 3398 624
* 381 1
+ 9057 5
= 9058 512
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 952 9063
imp 9064 89
imp 9065 961
all 9066
= 309 519
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 307 9072
imp 9073 89
= 519 318
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 307 9079
imp 9080 89
imp 9074 9081
all 9082
all 9083
spec 329 112 812
spec 9084 17 9085
spec 9067 5 9086
spec 9056 1 9087
mp 316 9088 812
mp 325 9055 9089
intro 9090
mp 9054 812 9091
intro 9092
gen 9093
mp 9038 9051 9094
intro 9095
dne 9096
gen 9097
gen 9098
gen 9099
mp 336 9036 9100
intro 9101
mp 315 812 3521
intro 9103
dne 9104
mp 307 812 9105
mp 313 812 812
intro 9107
intro 9108
mp 315 812 9109
intro 9110
dne 9111
spec 464 1 812
= 364 1
= 1 3534
subst 9115 309 127 812 3545
subst 9114 309 318 3546 9116
mp 319 9113 9117
intro 9118
mp 466 812 9119
intro 9120
gen 9121
mp 312 9112 9122
intro 9123
dne 9124
mp 322 9106 9125
intro 9126
intro 9127
gen 9128
gen 9129
gen 9130
gen 9131
mp 330 9102 9132
intro 9133
= 289 168
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 287 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 299 9144
all 9145
= 7 168
imp 9147 89
all 9148
imp 9149 89
+ 8243 5
= 9151 0
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
ind 299
+ 58 0
= 9163 0
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 220 9168
imp 9169 89
spec 9159 0 812
mp 220 812 7420
* 193 0
+ 9173 0
= 9174 0
spec 9165 0 812
* 6 0
+ 9177 0
= 9178 1
mul0 193
law 9180
add0 9173
law 9182
subst 9179 9173 0 9181 9183
mp 9175 9176 9184
intro 9185
mp 9167 9172 9186
intro 9187
mp 9170 9171 9188
intro 9189
mp 9161 9162 9190
+ 571 5
= 9192 283
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 6502 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
mp 293 812 812
intro 9203
intro 9204
mp 295 812 9205
intro 9206
dne 9207
+ 3586 5
= 9209 561
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 6597 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
= 6 283
imp 9220 89
s 168
+ 9222 1
= 9223 561
imp 9224 89
all 9225
imp 9226 89
+ 571 168
= 9228 283
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
spec 9217 6 812
imp 7454 89
= 1589 5
imp 9238 89
all 9239
imp 9240 89
imp 9237 9241
imp 2747 9242
spec 210 6 812
spec 9243 283 9244
mp 2697 9245 812
mp 9221 9246 812
mp 9227 812 9247
+ 288 6
= 9249 168
spec 9230 1 812
+ 568 168
= 9252 1
s 289
s 3568
= 9255 193
refl 9254
law 9257
subst 9256 289 17 812 9258
addS 288 5
law 9260
subst 9253 9254 168 9259 9261
mp 9250 9251 9262
intro 9263
mp 9232 9248 9264
intro 9265
mp 9235 9236 9266
intro 9267
mp 9219 812 9268
intro 9269
+ 571 0
= 9271 283
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 4345 9276
imp 9277 89
spec 9217 0 812
spec 220 112 812
mp 4345 812 9280
* 283 193
+ 9282 0
= 9283 168
spec 9273 193 812
+ 4016 0
= 9286 1
+ 288 283
= 3856 1
+ 64 1
+ 64 168
= 9290 9291
= 1 561
= 1 168
refl 6
law 9295
subst 9294 6 283 812 9296
refl 283
law 9298
subst 9293 283 6 9297 9299
+ 58 6
refl 9301
law 9302
subst 9292 6 283 9300 9303
subst 9289 9249 168 9262 9304
mulS 283 1
law 9306
add0 9282
law 9308
subst 9287 9282 9288 9307 9309
subst 9287 9288 168 9305 9310
mp 9284 9285 9311
intro 9312
mp 9275 9281 9313
intro 9314
mp 9278 9279 9315
intro 9316
mp 9219 812 9317
intro 9318
mp 9221 9270 9319
intro 9320
dne 9321
mp 9219 812 9322
intro 9323
gen 9324
mp 292 9208 9325
intro 9326
dne 9327
intro 9328
mp 295 812 3745
intro 9330
dne 9331
mp 287 9329 9332
mp 9202 812 9333
intro 9334
gen 9335
mp 298 812 9336
intro 9337
dne 9338
intro 9339
gen 9340
mp 9146 9191 9341
gen 9342
mp 301 9134 9343
intro 9344
= 8 283
imp 9346 89
all 9347
imp 9348 89
imp 9349 268
imp 229 9350
all 9351
imp 9352 272
imp 9353 89
imp 9354 89
imp 229 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 280 9360
all 9361
= 8 0
imp 9363 89
all 9364
imp 9365 89
imp 9366 268
imp 229 9367
all 9368
imp 9369 200
imp 9370 89
imp 9371 89
imp 229 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
ind 280
= 59 168
imp 9379 89
all 9380
imp 9381 89
imp 9366 9382
imp 229 9383
all 9384
imp 102 89
imp 9385 9386
imp 9387 89
imp 9388 89
imp 220 9389
imp 9390 89
spec 9375 193 812
= 216 0
imp 9393 89
all 9394
imp 9395 89
spec 181 0 812
imp 108 229
imp 225 9398
all 9399
spec 125 51 812
spec 9400 1 9401
spec 9399 0 9402
mp 229 9403 812
mp 9366 9404 812
mp 9396 9397 9405
intro 9406
dne 9407
intro 9408
intro 9409
gen 9410
mp 9385 812 9411
mp 102 9412 3373
intro 9413
mp 9388 9172 9414
intro 9415
mp 9391 9392 9416
intro 9417
mp 9377 9378 9418
= 8 561
imp 9420 89
all 9421
imp 9422 89
imp 9423 268
imp 229 9424
all 9425
imp 635 89
imp 9426 9427
imp 9428 89
imp 9429 89
imp 229 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
* 5 168
= 216 9436
imp 9437 89
all 9438
imp 9439 89
* 17 283
= 59 9441
imp 9442 89
all 9443
imp 9444 89
imp 9349 9445
imp 229 9446
all 9447
= 113 9436
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9448 9453
imp 9454 89
imp 9455 89
imp 9440 9456
imp 9457 89
spec 9433 8707 812
= 216 168
imp 9460 89
all 9461
imp 9462 89
spec 236 1 812
spec 235 6 9464
mp 229 9465 812
spec 220 5 812
mp 9463 9466 9467
mp 9440 812 9468
imp 9294 89
= 70 112
imp 9471 89
all 9472
imp 9473 89
= 70 148
imp 9475 89
all 9476
imp 9477 89
imp 9474 9478
spec 249 1 812
spec 248 5 9480
spec 9479 168 9481
imp 363 416
imp 229 9483
spec 9484 1 812
mp 229 9485 812
spec 251 17 1708
spec 209 168 1706
mp 9349 9488 812
mp 9470 9489 812
mp 287 9487 9490
mp 264 9486 9491
mp 268 9482 9492
mp 9445 812 9493
intro 9494
= 64 9436
spec 9443 5 812
= 6843 9441
subst 1756 1 168 812 1758
* 1 283
= 288 9500
spec 66 168 812
spec 9501 5 9502
subst 9498 168 1 9499 9503
mp 9496 9497 9504
intro 9505
mp 9445 812 9506
intro 9507
mp 9470 9495 9508
intro 9509
dne 9510
intro 9511
intro 9512
gen 9513
mp 9448 812 9514
= 8 9436
imp 9516 89
all 9517
imp 9518 89
spec 2467 1 2468
spec 4286 8707 9520
mp 121 9521 812
spec 259 1 812
spec 258 6 9523
mp 9463 9524 9467
mp 9519 9522 9525
mp 9452 9515 9526
intro 9527
mp 9455 9469 9528
intro 9529
mp 9458 9459 9530
intro 9531
intro 9532
mp 121 812 812
intro 9534
intro 9535
mp 273 812 9536
intro 9537
dne 9538
mp 121 9533 9539
intro 9540
mp 271 812 812
intro 9542
intro 9543
mp 273 812 9544
intro 9545
dne 9546
mp 271 9541 9547
intro 9548
mp 274 812 812
intro 9550
intro 9551
mp 276 812 9552
intro 9553
dne 9554
mp 274 9549 9555
intro 9556
mp 276 812 2654
intro 9558
dne 9559
mp 229 9557 9560
intro 9561
mp 277 9562 812
mp 9435 812 9563
intro 9564
gen 9565
mp 279 812 9566
intro 9567
dne 9568
intro 9569
gen 9570
mp 9362 9419 9571
gen 9572
mp 282 9345 9573
intro 9574
+ 4832 1
= 9576 69
imp 9577 89
all 9578
imp 9579 89
= 25 4832
imp 9581 89
all 9582
imp 9583 89
= 113 5685
imp 9585 89
all 9586
imp 9587 89
+ 5685 1
= 9589 5
imp 9590 89
all 9591
imp 9592 89
imp 9593 121
imp 9588 9594
spec 4287 4829 4288
spec 9595 59 9596
= 5 4829
spec 4127 4829 4128
= 1 4832
refl 4829
law 9601
subst 9600 4829 5 4855 9602
mp 9598 9599 9603
mp 9584 9597 9604
= 9589 148
imp 9606 89
all 9607
imp 9608 89
imp 229 9609
imp 6528 9610
= 147 5696
imp 9612 89
all 9613
imp 9614 89
imp 108 9615
imp 4337 9616
all 9617
= 2163 112
imp 9619 89
all 9620
imp 9621 89
* 364 17
+ 9623 1
= 9624 148
imp 9625 89
all 9626
imp 9627 89
imp 108 9628
imp 9622 9629
all 9630
all 9631
spec 157 5 812
spec 9632 5 9633
spec 9618 51 9634
spec 9611 1 9635
mp 2689 9636 2691
mp 229 9637 812
mp 9580 9605 9638
intro 9639
gen 9640
gen 9641
mp 260 9575 9642
intro 9643
+ 7457 1
= 9645 7455
imp 9646 89
all 9647
imp 9648 89
= 5563 18
imp 9650 89
all 9651
imp 9652 89
imp 9653 4284
all 9654
spec 166 5 812
spec 9655 1 9656
spec 164 51 9657
= 169 7455
imp 9659 89
all 9660
imp 9661 89
= 9645 168
imp 9663 89
all 9664
imp 9665 89
+ 5848 1
= 9667 283
imp 9668 89
all 9669
imp 9670 89
= 9667 5
imp 9672 89
all 9673
imp 9674 89
imp 2747 9675
imp 9671 9676
+ 5010 1
= 9678 17
imp 9679 89
all 9680
imp 9681 89
= 9678 5
imp 9683 89
all 9684
imp 9685 89
imp 108 9686
imp 9682 9687
all 9688
spec 125 7455 812
spec 9689 6 9690
spec 9677 7487 9691
= 7455 6
imp 7459 9675
spec 110 7455 812
spec 9694 6 9695
subst 9294 6 4997 7476 9296
subst 7459 4997 6 9697 7456
mp 9693 9696 9698
mp 9666 9692 9699
= 7 7455
imp 9701 89
all 9702
imp 9703 89
= 665 168
imp 9705 89
all 9706
imp 9707 89
imp 186 2747
imp 9708 9709
spec 2756 193 2757
spec 9710 7487 9711
mp 173 9712 812
= 193 7487
imp 7486 186
spec 110 193 812
spec 9715 7487 9716
subst 7490 7487 216 7489 7504
subst 7486 216 7487 9718 7506
mp 9714 9717 9719
mp 9704 9713 9720
mp 9662 9700 9721
mp 9649 9658 9722
intro 9723
gen 9724
gen 9725
mp 253 9644 9726
intro 9727
= 5342 348
imp 9729 89
all 9730
imp 9731 89
* 112 64
= 9733 69
spec 9730 64 812
* 127 5495
= 9736 1
* 238 5
* 5696 17
= 9739 6843
refl 9738
law 9741
subst 9740 238 17 812 9742
= 1 9739
spec 6205 1 6206
spec 5731 5 9745
subst 9744 9738 9733 9746 9742
subst 9737 9738 69 9743 9747
mp 9734 9735 9748
intro 9749
mp 9732 812 9750
intro 9751
gen 9752
mp 241 812 9753
intro 9754
dne 9755
intro 9756
gen 9757
gen 9758
gen 9759
mp 250 9728 9760
intro 9761
+ 7015 1
= 9763 69
imp 9764 89
all 9765
imp 9766 89
= 216 7015
imp 9768 89
all 9769
imp 9770 89
= 9763 5
imp 9772 89
all 9773
imp 9774 89
imp 9775 229
imp 9771 9776
spec 9400 7015 9401
spec 9777 59 9778
= 51 7015
= 51 1
imp 9781 229
spec 110 51 812
spec 9782 7015 9783
= 1 7015
refl 7015
law 9786
subst 9785 7015 51 7030 9787
mp 9780 9784 9788
mp 9771 9779 9789
= 9763 148
imp 9791 89
all 9792
imp 9793 89
imp 229 9794
imp 493 9795
= 4356 5696
imp 9797 89
all 9798
imp 9799 89
imp 108 9800
imp 359 9801
all 9802
spec 4371 5 4372
spec 9803 51 9804
spec 9796 1 9805
mp 225 9806 812
mp 229 9807 812
mp 9767 9790 9808
intro 9809
intro 9810
gen 9811
gen 9812
mp 237 9762 9813
intro 9814
imp 97 220
spec 175 0 812
spec 9816 1 9817
mp 97 9818 6484
gen 9819
mp 221 9815 9820
intro 9821
spec 2756 1 2757
spec 6478 5 9823
spec 3114 1 3115
mp 108 9825 812
mp 187 9826 812
mp 186 9824 9827
mp 204 9828 812
mp 2738 2739 9829
intro 9830
dne 9831
intro 9832
intro 9833
gen 9834
gen 9835
mp 215 9822 9836
intro 9837
mp 192 9022 812
= 562 112
imp 9840 89
all 9841
imp 9842 89
spec 9841 1 812
+ 561 5
= 9845 1
= 1 133
refl 135
law 9848
subst 9847 135 17 812 9849
subst 4646 17 135 9850 4653
= 9845 128
+ 51 2474
+ 112 193
+ 127 6
= 1 9855
= 9855 1
+ 112 216
+ 127 4997
= 9859 1
+ 51 113
+ 51 2268
= 9862 216
spec 5235 1 5236
refl 9861
law 9865
subst 9863 113 2474 9864 9866
+ 127 216
+ 51 128
= 9868 9869
spec 5247 51 5248
spec 9870 1 9871
subst 9860 9861 9853 9867 9872
= 9855 128
refl 9854
law 9875
subst 9874 193 216 7506 9876
subst 9857 9858 9853 9873 9877
subst 9856 9854 9853 9878 9876
+ 5640 1
+ 4978 5
= 9881 1
+ 4978 1
= 9883 9869
spec 6890 112 6891
spec 9884 1 9885
subst 9882 9861 9853 9867 9886
= 9845 13
refl 665
law 9889
subst 9888 283 5640 5866 9890
subst 9846 9880 9853 9887 9891
subst 9846 9853 9854 9879 9892
subst 9852 193 5 8260 9893
subst 9846 135 17 9851 9894
mp 6473 9844 9895
intro 9896
mp 9843 812 9897
intro 9898
gen 9899
mp 196 9839 9900
intro 9901
dne 9902
mp 6476 812 9903
intro 9904
= 112 1
= 112 113
= 1 5852
refl 7462
law 9909
subst 9908 7462 17 7878 9910
subst 9907 0 1 9029 9911
subst 9906 25 5 812 9912
mp 37 812 9913
intro 9914
dne 9915
mp 6476 812 9916
intro 9917
mp 192 9905 9918
intro 9919
dne 9920
mp 6476 812 9921
intro 9922
gen 9923
mp 107 812 9924
intro 9925
dne 9926
intro 9927
intro 9928
gen 9929
gen 9930
mp 211 9838 9931
intro 9932
imp 186 89
= 8 168
imp 9935 89
all 9936
imp 9937 89
imp 9934 9938
all 9939
imp 206 9940
all 9941
imp 97 89
imp 9943 9366
all 9944
ind 206
mp 97 812 6484
intro 9947
dne 9948
intro 9949
gen 9950
mp 9945 9946 9951
= 25 283
imp 9953 89
all 9954
imp 9955 89
spec 175 1 812
spec 174 17 9957
imp 9427 363
spec 9959 1 812
= 562 6
imp 9961 89
all 9962
imp 9963 89
imp 635 9964
spec 175 17 812
spec 9965 1 9966
mp 121 9967 812
subst 1637 193 5 8260 9968
mp 6476 812 9969
intro 9970
mp 272 9960 9971
mp 264 9958 9972
subst 9423 193 5 8260 9973
mp 9956 812 9974
intro 9975
gen 9976
mp 196 9839 9977
intro 9978
dne 9979
mp 9938 812 9980
intro 9981
spec 97 6 812
subst 9349 0 1 9029 9983
mp 9938 812 9984
intro 9985
mp 192 9982 9986
intro 9987
dne 9988
intro 9989
gen 9990
intro 9991
gen 9992
mp 9942 9952 9993
mp 207 9933 9994
intro 9995
= 193 0
imp 9997 89
= 6 193
imp 9999 89
all 10000
imp 10001 89
imp 9998 10002
imp 198 10003
all 10004
= 0 0
imp 10006 89
= 0 193
imp 10008 89
all 10009
imp 10010 89
imp 10007 10011
ind 198
refl 0
law 10014
mp 10006 812 10015
intro 10016
dne 10017
intro 10018
mp 10012 10013 10019
= 193 193
spec 10000 1 812
refl 193
law 10023
mp 10021 10022 10024
intro 10025
intro 10026
intro 10027
gen 10028
mp 10005 10020 10029
mp 199 9996 10030
intro 10031
mp 186 9824 812
spec 110 1 812
spec 109 5 10034
subst 3145 5 1 812 3147
mp 1756 10035 10036
mp 204 10033 10037
mp 2738 2739 10038
intro 10039
intro 10040
gen 10041
gen 10042
mp 190 10032 10043
intro 10044
nz 1
law 10046
+ 5 193
= 10048 7460
+ 1 6
= 10050 7492
= 6 0
imp 10051 10052
+ 1 168
= 10054 13
= 168 5
imp 10055 10056
all 10057
spec 46 193 812
spec 10058 0 10059
spec 10053 5 10060
+ 17 6
= 10062 1
= 1 7462
refl 7460
law 10065
subst 10064 7460 5 7466 10066
subst 7438 5 7460 10067 812
+ 17 4997
= 10069 1
+ 17 216
= 10071 7448
spec 5088 51 5089
spec 10072 1 10073
subst 10070 6332 7435 7446 10074
= 10062 25
refl 10048
law 10077
subst 10076 193 216 7506 10078
subst 10063 6331 7435 10075 10079
subst 10063 7435 7 7481 10080
subst 10063 7 7460 10068 10081
mp 10049 10061 10082
mp 9997 10047 10083
mp 89 812 10084
intro 10085
gen 10086
mp 179 812 10087
intro 10088
dne 10089
intro 10090
gen 10091
mp 182 10045 10092
intro 10093
spec 9706 1 812
+ 283 5
= 10096 193
= 1 135
refl 25
law 10099
subst 10098 25 5 812 10100
subst 3145 5 25 10101 3147
= 10096 1
+ 51 42
s 25
s 135
= 1 10106
= 10106 1
+ 42 51
+ 5 112
+ 10110 51
= 10111 1
+ 1 7439
spec 6333 17 6335
+ 1 7457
+ 5 5848
= 10116 8
refl 10115
law 10118
subst 10117 7457 7439 7873 10119
+ 10110 1
= 10121 5086
spec 22 17 4778
spec 10122 51 10123
subst 10112 10115 10113 10120 10124
subst 10112 10113 10104 10114 10125
s 42
= 1 10111
+ 42 0
s 10129
+ 10110 0
s 10131
= 10132 193
add0 42
law 10134
refl 10130
law 10136
subst 10133 10129 42 10135 10137
addS 42 0
law 10139
subst 10112 10130 10127 10138 10140
refl 10109
law 10142
subst 10128 10109 10127 10141 10143
= 10106 193
spec 2475 1 2476
refl 10105
law 10147
subst 10145 25 42 10146 10148
subst 10108 10127 10109 10144 10149
subst 10108 10109 10104 10126 10150
subst 10107 10105 10104 10151 10148
+ 5640 5
= 10153 1
+ 51 135
= 10155 216
refl 7448
law 10157
subst 10156 25 42 10146 10158
= 9880 9861
spec 6890 17 6891
spec 10160 1 10161
subst 10154 7448 10104 10159 10162
= 10096 13
refl 169
law 10165
subst 10164 168 7439 7888 10166
subst 10103 7447 10104 10163 10167
subst 10103 10104 10105 10152 10168
subst 10097 25 5 10102 10169
mp 170 10095 10170
intro 10171
mp 9708 812 10172
intro 10173
gen 10174
mp 107 812 10175
intro 10176
dne 10177
intro 10178
gen 10179
gen 10180
mp 176 10094 10181
intro 10182
spec 130 1 812
+ 113 5
= 10185 18
= 5563 113
= 2268 112
imp 10187 10188
= 2110 8
= 2109 5
imp 10190 10191
all 10192
spec 40 113 812
spec 10193 17 10194
spec 10189 5 10195
+ 2268 17
= 10197 1
+ 1 10110
+ 133 5
= 1 10200
= 10200 1
+ 17 127
+ 10203 5
= 10204 1
+ 5 2474
spec 32 112 5104
+ 17 2268
= 10208 25
refl 5086
law 10210
subst 10209 113 2474 9864 10211
+ 10203 1
+ 17 128
= 10213 10214
spec 4735 112 4736
spec 10215 1 10216
subst 10205 5086 10206 10212 10217
subst 10205 10206 10199 10207 10218
= 10200 13
spec 5235 5 5236
refl 159
law 10222
subst 10220 135 10110 10221 10223
subst 10202 10121 10199 10219 10224
subst 10201 159 10199 10225 10223
+ 2474 5
+ 5 127
+ 10228 17
= 10229 1
+ 1 135
+ 5 133
= 10232 8
refl 10231
law 10234
subst 10233 135 10110 10221 10235
+ 10228 1
= 10237 5256
spec 22 112 4778
spec 10238 5 10239
subst 10230 10231 10199 10236 10240
= 10197 42
refl 10185
law 10243
subst 10242 113 2474 9864 10244
subst 10198 10227 10199 10241 10245
subst 10198 10199 159 10226 10246
subst 10198 159 18 812 10247
mp 10186 10196 10248
mp 114 10184 10249
intro 10250
mp 132 812 10251
intro 10252
gen 10253
mp 162 812 10254
intro 10255
dne 10256
intro 10257
gen 10258
gen 10259
gen 10260
mp 167 10183 10261
intro 10262
* 364 112
+ 10264 1
= 10265 146
imp 10266 89
all 10267
imp 10268 89
* 512 127
+ 10270 1
= 10271 10264
imp 10272 89
all 10273
imp 10274 89
+ 5471 5342
+ 10264 10276
= 10277 146
spec 10273 10276 812
+ 5496 64
+ 10270 10280
= 10281 5989
= 1 4616
refl 475
law 10284
subst 10283 475 127 812 10285
subst 3536 127 475 10286 3538
* 4616 5
+ 5496 10288
+ 10270 10289
* 4616 1
= 10290 10291
= 1 2268
refl 113
law 10294
subst 10293 113 17 812 10295
subst 4646 17 113 10296 4653
= 10290 1
+ 5471 5611
+ 4659 10299
+ 64 10300
* 475 113
* 4616 2268
= 1 10303
= 10303 1
+ 5 364
* 10306 2474
+ 17 512
* 10308 10228
= 10309 1
+ 64 5471
+ 4659 5611
+ 10311 10312
+ 5495 5496
* 127 512
+ 4678 10315
+ 10314 10316
= 10317 1
+ 5471 10312
+ 64 10319
+ 5496 10316
+ 5495 10321
= 10322 5514
+ 5496 4705
+ 4678 6875
= 10324 10325
spec 7932 4659 7933
spec 10326 5611 10327
refl 10320
law 10329
subst 10323 10319 10300 10328 10330
+ 10314 1
+ 5495 6875
= 10332 10333
spec 5631 5471 5632
spec 10334 10312 10335
subst 10318 10320 10301 10331 10336
* 5 2474
* 364 2474
+ 10338 10339
* 17 10228
* 512 10228
+ 10341 10342
= 10343 1
+ 10311 10339
+ 10314 10342
= 10346 10332
= 10342 1
+ 4994 10264
+ 5315 10270
= 10350 1
+ 4659 10264
+ 4678 10270
= 10353 4705
spec 5322 112 5323
refl 10352
law 10356
subst 10354 10264 5611 10355 10357
+ 1 10270
= 10350 10359
refl 10349
law 10361
subst 10360 4994 4659 5324 10362
subst 10351 10352 10312 10358 10363
* 512 8
+ 5315 5321
= 10365 10366
* 519 8
* 519 5
+ 10369 8076
= 10368 10370
all 10371
spec 74 364 812
spec 10372 1 10373
spec 10367 112 10374
subst 10348 10349 10312 10364 10375
refl 10345
law 10377
subst 10347 10339 10312 10376 10378
+ 1 10342
= 10343 10380
= 10341 1
+ 59 5471
+ 69 5496
= 10384 7752
refl 10383
law 10386
subst 10385 59 64 6935 10387
spec 4846 1 4847
spec 72 112 10389
subst 10382 10383 10311 10388 10390
refl 10340
law 10392
subst 10381 10338 10311 10391 10393
subst 10344 10345 10313 10379 10394
* 10308 1
+ 70 5321
= 10396 10397
* 135 1
+ 238 59
= 10399 10400
all 10401
spec 80 5 812
spec 10402 364 10403
spec 10398 2474 10404
subst 10310 10340 10313 10395 10405
subst 10310 10313 10301 10337 10406
* 10306 113
* 10308 2268
= 10409 10396
refl 10408
law 10411
subst 10410 113 2474 9864 10412
* 1 2268
= 10303 10414
spec 4940 5 4941
refl 10302
law 10417
subst 10415 475 10306 10416 10418
subst 10305 10408 10307 10413 10419
subst 10305 10307 10301 10407 10420
subst 10304 10302 10301 10421 10418
+ 4659 5471
+ 64 10423
+ 5611 10424
+ 4678 5496
+ 5495 10426
+ 10315 10427
= 10428 1
+ 5611 10423
+ 64 10430
+ 10315 10426
+ 5495 10432
= 10433 5514
= 10432 1
+ 5611 5471
+ 4659 10436
+ 10315 5496
+ 4678 10438
= 10439 4705
+ 10315 1
+ 1 10315
= 10441 10442
spec 15 5611 812
spec 10443 5471 10444
refl 10437
law 10446
subst 10440 10436 10299 10445 10447
+ 10315 4705
+ 4678 10441
= 10449 10450
* 364 519
+ 10452 8
+ 10452 1
+ 5 10454
= 10453 10455
all 10456
spec 34 5611 812
spec 10457 4659 10458
spec 10451 5471 10459
subst 10435 10437 10300 10448 10460
refl 10431
law 10462
subst 10434 10430 10300 10461 10463
+ 10315 5514
+ 5495 10441
= 10465 10466
spec 10457 64 10458
spec 10467 10423 10468
subst 10429 10431 10301 10464 10469
* 475 1
+ 5471 10471
+ 5611 10472
+ 10315 10289
= 10474 10441
= 10289 1
+ 64 4659
+ 5471 10477
+ 5495 4678
+ 5496 10479
= 10480 1
+ 5471 4659
+ 64 10482
+ 5496 4678
+ 5495 10484
= 10485 5514
spec 7753 4659 7754
refl 10483
law 10488
subst 10486 10482 10423 10487 10489
+ 5496 5514
= 10491 10333
spec 7932 64 7933
spec 10492 4659 10493
subst 10481 10483 10424 10490 10494
= 10289 6875
= 10288 1
* 10306 1
* 10308 5
= 10499 1
+ 59 4994
+ 69 5315
= 10502 1
+ 64 4994
+ 5495 5315
= 10505 5514
refl 10504
law 10507
subst 10506 4994 4659 5324 10508
= 10502 5328
refl 10501
law 10511
subst 10510 59 64 6935 10512
subst 10503 10504 10477 10509 10513
spec 10398 1 10404
subst 10500 10501 10477 10514 10515
= 10288 64
refl 10471
law 10518
subst 10517 475 10306 10416 10519
subst 10497 10498 10477 10516 10520
refl 10472
law 10522
subst 10496 10471 10477 10521 10523
subst 10476 10478 10424 10495 10524
refl 10473
law 10526
subst 10475 10472 10424 10525 10527
+ 1 10289
= 10290 10529
+ 10264 10472
refl 10531
law 10532
subst 10530 10264 5611 10355 10533
subst 10298 10473 10425 10528 10534
subst 10298 10425 10301 10470 10535
subst 10298 10301 10302 10422 10536
subst 10292 113 17 10297 10537
subst 10282 475 127 10287 10538
mp 10278 10279 10539
intro 10540
mp 10275 812 10541
intro 10542
gen 10543
mp 116 812 10544
intro 10545
dne 10546
mp 10269 812 10547
intro 10548
gen 10549
mp 131 812 10550
intro 10551
dne 10552
intro 10553
intro 10554
gen 10555
gen 10556
gen 10557
gen 10558
mp 158 10263 10559
intro 10560
+ 364 112
+ 10562 1
= 10563 133
imp 10564 89
all 10565
imp 10566 89
+ 512 127
+ 10568 1
= 10569 10562
imp 10570 89
all 10571
imp 10572 89
+ 10562 8
= 10574 133
spec 10571 8 812
+ 10568 18
= 10577 2474
+ 4616 1
= 10577 10579
= 10577 1
+ 112 364
+ 5 10582
+ 1 10583
+ 475 113
+ 4616 2268
= 1 10586
= 10586 1
+ 10306 2474
+ 10308 10228
= 10590 1
+ 1 10582
+ 5 10592
spec 32 10582 5104
+ 364 2474
+ 5 10595
+ 512 10228
+ 17 10597
= 10598 25
= 10597 1
+ 1 10562
+ 5 10568
= 10602 8
spec 4940 112 4941
refl 10601
law 10605
subst 10603 10562 10582 10604 10606
+ 512 8
+ 5 2175
= 10608 10609
+ 519 8
+ 5 2190
= 10611 10612
all 10613
spec 34 364 812
spec 10614 1 10615
spec 10610 112 10616
subst 10600 10601 10592 10607 10617
refl 10596
law 10619
subst 10599 10595 10592 10618 10620
+ 10308 1
+ 17 2175
= 10622 10623
spec 4735 364 4736
spec 10624 2474 10625
subst 10591 10596 10593 10621 10626
subst 10591 10593 10584 10594 10627
+ 10306 113
+ 10308 2268
= 10630 10622
refl 10629
law 10632
subst 10631 113 2474 9864 10633
+ 1 2268
= 10586 10635
refl 10585
law 10637
subst 10636 475 10306 10416 10638
subst 10588 10629 10589 10634 10639
subst 10588 10589 10584 10628 10640
subst 10587 10585 10584 10641 10638
+ 10582 13
+ 127 512
+ 10644 4787
= 10645 1
+ 1 10306
+ 112 10647
+ 5 10308
+ 127 10649
= 10650 1
+ 112 10306
+ 1 10652
+ 127 10308
+ 5 10654
= 10655 8
+ 127 25
= 10657 10214
spec 5247 5 5248
spec 10658 364 10659
refl 10653
law 10661
subst 10656 10652 10583 10660 10662
spec 5257 10306 5258
subst 10651 10653 10584 10663 10664
+ 364 13
+ 112 10666
+ 512 4787
+ 127 10668
= 10669 128
= 10668 1
+ 1 475
+ 5 4616
= 10673 8
refl 10672
law 10675
subst 10674 475 10306 10416 10676
spec 10610 5 10616
subst 10671 10672 10647 10677 10678
refl 10667
law 10680
subst 10670 10666 10647 10679 10681
+ 10644 1
+ 127 2175
= 10683 10684
+ 475 1
= 10686 5244
all 10687
spec 23 112 812
spec 10688 364 10689
spec 10685 13 10690
subst 10646 10667 10648 10682 10691
subst 10646 10648 10584 10665 10692
+ 10582 8
+ 10644 18
= 10695 10683
refl 10694
law 10697
subst 10696 8 13 5046 10698
+ 1 18
= 10577 10700
refl 10574
law 10702
subst 10701 10562 10582 10604 10703
subst 10581 10694 10643 10699 10704
subst 10581 10643 10584 10693 10705
subst 10581 10584 10585 10642 10706
subst 10580 113 17 10297 10707
subst 10578 475 127 10287 10708
mp 10575 10576 10709
intro 10710
mp 10573 812 10711
intro 10712
gen 10713
mp 116 812 10714
intro 10715
dne 10716
mp 10567 812 10717
intro 10718
gen 10719
mp 131 812 10720
intro 10721
dne 10722
intro 10723
intro 10724
gen 10725
gen 10726
gen 10727
gen 10728
mp 145 10561 10729
intro 10730
= 5255 17
spec 9620 8 812
+ 364 18
= 10734 1
= 10734 13
= 1 2109
subst 10737 2268 112 812 2275
refl 112
law 10739
subst 6675 112 2268 10738 10740
+ 1 10228
+ 2109 5
= 1 10743
= 10743 1
+ 2471 5
= 10746 1
+ 5 3570
spec 32 127 5104
+ 17 475
= 10750 25
spec 5011 1 5012
refl 5256
law 10753
subst 10751 128 3570 10752 10754
+ 2471 1
+ 17 2163
= 10756 10757
spec 4735 127 4736
spec 10758 1 10759
subst 10747 5256 10748 10755 10760
subst 10747 10748 10742 10749 10761
= 10743 13
spec 5011 5 5012
refl 5563
law 10765
subst 10763 2268 10228 10764 10766
subst 10745 10237 10742 10762 10767
subst 10744 5563 10742 10768 10766
+ 127 13
+ 364 4787
= 10771 1
+ 5 2109
= 10773 8
refl 10635
law 10775
subst 10774 2268 10228 10764 10776
all 10610
spec 34 127 812
spec 10778 1 10779
spec 5246 5 10780
subst 10772 10635 10742 10777 10781
= 10734 2163
refl 5255
law 10784
subst 10783 8 13 5046 10785
subst 10735 10770 10742 10782 10786
subst 10735 10742 5563 10769 10787
subst 10736 2268 112 10741 10788
subst 10735 113 17 10297 10789
mp 10732 10733 10790
intro 10791
mp 9622 812 10792
intro 10793
gen 10794
mp 116 812 10795
intro 10796
dne 10797
mp 4284 812 10798
intro 10799
gen 10800
mp 116 812 10801
intro 10802
dne 10803
intro 10804
intro 10805
gen 10806
gen 10807
gen 10808
mp 126 10731 10809
intro 10810
= 7460 1
spec 106 0 812
= 7462 1
subst 10814 5 1 812 7466
mp 10812 10813 10815
intro 10816
intro 10817
gen 10818
gen 10819
mp 111 10811 10820
intro 10821
= 7487 193
spec 100 51 812
= 1 6
subst 10825 193 216 7506 10024
subst 7491 216 193 10826 7489
mp 10823 10824 10827
intro 10828
gen 10829
mp 103 10822 10830
intro 10831
spec 95 1 812
spec 3 1 812
mp 3 10833 10834
intro 10835
gen 10836
mp 98 10832 10837
intro 10838
= 7492 1
spec 90 0 812
mp 10840 10841 7496
intro 10842
gen 10843
mp 93 10839 10844
intro 10845
* 69 193
* 5 193
* 17 10848
= 10847 10849
imp 84 10850
all 10851
* 59 0
* 1 0
* 5 10854
= 10853 10855
ind 84
* 69 0
= 10858 1
* 5 0
* 17 0
= 10861 70
= 1 10860
mul0 1
law 10864
refl 10854
law 10866
subst 10863 10854 0 10865 10867
refl 10860
law 10869
subst 10862 0 10854 10868 10870
= 1 10861
mul0 5
law 10873
subst 10872 10860 0 10874 10870
subst 9023 10860 10855 10871 10875
mul0 59
law 10877
subst 10859 0 10855 10876 10878
mp 10856 10857 10879
* 348 6
= 10881 1
+ 82 69
* 348 5
+ 10884 348
= 10885 1
+ 83 69
+ 8182 348
= 10888 1
+ 59 5
* 17 10890
+ 69 17
* 112 10892
= 10893 238
* 17 6
= 1 10895
mulS 5 1
law 10897
refl 10848
law 10899
subst 10896 10848 10890 10898 10900
refl 10891
law 10902
subst 10894 10890 10848 10901 10903
= 1 10893
+ 69 1
* 112 10906
+ 8182 238
= 10907 10908
spec 5699 59 5700
spec 10909 5 10910
subst 10905 10891 10887 10911 10903
subst 10889 10891 10849 10904 10912
= 10885 7240
refl 10883
law 10915
subst 10914 82 83 812 10916
subst 10886 10887 10849 10913 10917
mulS 69 1
law 10919
subst 10882 10883 10849 10918 10920
intro 10921
gen 10922
mp 10852 10880 10923
gen 10924
gen 10925
mp 87 10846 10926
intro 10927
+ 112 17
* 10929 5
= 10930 1
* 1 18
* 5 10929
= 10933 1
+ 6843 64
+ 5471 5495
= 10936 1
+ 70 64
+ 148 5495
+ 148 1
= 10939 10940
spec 66 1 812
spec 65 5 10942
refl 10938
law 10944
subst 10941 64 59 10943 10945
+ 1 5495
= 10936 10947
spec 65 17 10942
refl 10935
law 10950
subst 10948 6843 70 10949 10951
subst 10937 10938 77 10946 10952
* 5 113
+ 5471 59
= 10954 10955
spec 73 17 4883
spec 10956 5 10957
subst 10934 10935 77 10953 10958
* 10929 1
* 1 10929
= 10960 10961
spec 66 18 812
spec 10962 1 10963
subst 10931 10932 77 10959 10964
gen 10965
gen 10966
gen 10967
mp 81 10928 10968
intro 10969
* 17 10048
* 17 193
+ 69 10972
= 10971 10973
imp 72 10974
all 10975
* 5 7492
+ 59 10860
= 10977 10978
ind 72
* 17 7460
= 10981 1
= 69 1
+ 59 0
+ 69 0
= 10985 10906
refl 10984
law 10987
subst 10986 0 10860 10875 10988
= 1 10985
add0 59
law 10991
subst 10990 10984 59 10992 10988
subst 10983 10984 10978 10989 10993
= 10981 70
refl 10977
law 10996
subst 10995 7492 1 7496 10997
subst 10982 59 10978 10994 10998
mp 10979 10980 10999
* 112 10062
= 11001 1
* 17 9
s 18
* 112 11004
= 11005 1
+ 68 17
* 112 18
+ 11008 112
= 11009 1
+ 71 17
+ 348 148
+ 11012 112
= 11013 1
+ 70 17
+ 69 11015
+ 148 112
+ 348 11017
+ 348 1
= 11018 11019
* 112 6
= 1 11021
mulS 17 1
law 11023
refl 10972
law 11025
subst 11022 10972 11015 11024 11026
refl 11016
law 11028
subst 11020 11015 10972 11027 11029
+ 11012 1
+ 348 10940
= 11031 11032
+ 5466 5
+ 11034 1
+ 5466 8
= 11035 11036
all 11037
spec 23 69 812
spec 11038 70 11039
spec 11033 17 11040
subst 11014 11016 10973 11030 11041
= 11009 2474
refl 11007
law 11044
subst 11043 68 71 812 11045
subst 11010 11011 10973 11042 11046
mulS 17 8
law 11048
subst 11006 11007 10973 11047 11049
= 11001 238
addS 5 1
law 11052
refl 10971
law 11054
subst 11051 10048 9 11053 11055
subst 11002 11003 10973 11050 11056
intro 11057
gen 11058
mp 10976 11000 11059
gen 11060
gen 11061
mp 75 10970 11062
intro 11063
= 10848 9049
imp 65 11065
all 11066
= 10854 48
ind 65
= 10860 1
* 0 5
= 1 11071
spec 49 1 812
refl 48
law 11074
subst 11072 48 0 11073 11075
subst 11070 0 48 11076 10865
mp 11068 11069 11077
= 10895 1
= 10892 1
+ 64 5
* 6 17
= 1 11082
spec 62 1 812
spec 61 5 11084
refl 9049
law 11086
subst 11083 9049 11081 11085 11087
= 10892 42
refl 10890
law 11090
subst 11089 59 64 812 11091
subst 11080 11081 9049 11088 11092
subst 11079 10890 9049 11093 10898
intro 11094
gen 11095
mp 11067 11078 11096
gen 11097
mp 67 11064 11098
intro 11099
* 6 193
+ 10848 193
= 11101 11102
imp 61 11103
all 11104
+ 10854 0
= 9173 11106
ind 61
= 9177 1
+ 10860 0
= 1 11110
add0 10854
law 11112
refl 11106
law 11114
subst 11111 11106 10854 11113 11115
subst 9023 10854 11106 11116 10868
subst 11109 0 11106 11117 9181
mp 11107 11108 11118
* 168 6
= 11120 1
+ 7717 168
= 11122 1
+ 60 6
+ 69 5
+ 11125 168
= 11126 1
+ 60 5
s 11128
+ 11125 17
s 11130
= 11131 1
+ 10890 1
s 11133
+ 10892 5
s 11135
= 11136 1
+ 10890 193
+ 10892 6
= 11139 10050
refl 11138
law 11141
subst 11140 10890 10848 10901 11142
= 1 11139
addS 10890 1
law 11145
subst 11144 11138 11134 11146 11142
subst 11137 11138 11102 11143 11147
= 11131 193
+ 11125 1
+ 10906 5
= 11150 11151
+ 445 1
+ 11019 5
= 11153 11154
all 11155
spec 29 59 812
spec 11156 1 11157
spec 11152 5 11158
refl 11129
law 11160
subst 11149 11128 11133 11159 11161
subst 11132 11134 11102 11148 11162
addS 60 5
law 11164
subst 11127 11129 11102 11163 11165
= 11122 10054
subst 11167 58 60 812 9303
subst 11123 11124 11102 11166 11168
mulS 6 1
law 11170
subst 11121 9301 11102 11169 11171
intro 11172
gen 11173
mp 11105 11119 11174
gen 11175
mp 63 11100 11176
intro 11177
* 51 193
= 11179 193
imp 56 11180
all 11181
* 51 0
= 11183 0
ind 56
mul0 51
law 11186
mp 11184 11185 11187
* 51 6
= 11189 1
+ 55 51
+ 719 51
= 11192 1
+ 55 0
s 11194
+ 719 0
s 11196
= 11197 1
s 55
= 720 193
refl 11199
law 11201
subst 11200 55 1 812 11202
= 11197 193
add0 55
law 11205
refl 11195
law 11207
subst 11204 11194 55 11206 11208
subst 11198 11199 193 11203 11209
addS 55 0
law 11211
subst 11193 11195 193 11210 11212
mulS 51 1
law 11214
subst 11190 11191 193 11213 11215
intro 11216
gen 11217
mp 11182 11188 11218
mp 57 11178 11219
intro 11220
= 4829 1
+ 10854 1
+ 10860 5
= 11224 1
= 11224 13
refl 11223
law 11227
subst 11226 10854 0 10865 11228
subst 11225 2 1 10834 11229
mulS 1 0
law 11231
subst 11222 11223 1 11230 11232
gen 11233
mp 54 11221 11234
intro 11235
* 0 193
= 11237 0
imp 49 11238
all 11239
* 0 0
= 11241 0
ind 49
mul0 0
law 11244
mp 11242 11243 11245
* 0 6
= 11247 1
+ 48 0
+ 11071 0
= 11250 1
add0 48
law 11252
subst 11251 48 0 812 11253
mulS 0 1
law 11255
subst 11248 11249 0 11254 11256
intro 11257
gen 11258
mp 11240 11246 11259
mp 50 11236 11260
intro 11261
= 113 25
imp 11263 3567
= 128 8
= 127 5
imp 11265 11266
all 11267
spec 40 17 812
spec 11268 5 11269
spec 11264 1 11270
= 135 1
= 10110 1
spec 14 5 7488
subst 11273 13 8 11274 812
subst 11272 42 8 11275 10146
mp 36 11271 11276
intro 11277
gen 11278
gen 11279
gen 11280
mp 47 11262 11281
intro 11282
+ 17 193
= 11284 10048
imp 11285 37
imp 38 11286
all 11287
= 7460 7492
imp 11289 104
ind 38
subst 10814 7492 1 7496 812
subst 3111 7460 1 11292 10067
intro 11293
mp 11290 11291 11294
= 10105 9
inj 25 8
law 11297
+ 112 6
= 11299 1
subst 11300 10048 9 11053 812
= 1 11299
addS 17 1
law 11303
refl 11284
law 11305
subst 11302 11284 10105 11304 11306
subst 10108 11284 9 11301 11307
mp 11296 11298 11308
mp 36 812 11309
intro 11310
intro 11311
gen 11312
mp 11288 11295 11313
gen 11314
gen 11315
mp 41 11283 11316
intro 11317
+ 112 18
= 11319 1
+ 10929 5
= 11321 1
+ 4787 1
+ 17 112
+ 11324 1
= 11325 5541
spec 4735 17 4736
spec 11326 1 11327
= 11321 13
spec 2475 5 2476
refl 19
law 11331
subst 11329 18 4787 11330 11332
subst 11322 11323 31 11328 11333
= 1 11321
+ 10929 1
= 11336 5540
spec 5565 5 5566
spec 11337 1 11338
subst 11335 19 20 11339 11332
subst 11320 19 31 11334 11340
gen 11341
gen 11342
gen 11343
mp 35 11318 11344
intro 11345
+ 17 13
+ 135 17
= 1 11348
spec 5565 1 5566
spec 4734 5 11350
refl 26
law 11352
subst 11349 26 11347 11351 11353
= 11319 113
refl 20
law 11356
subst 11355 8 13 5046 11357
subst 11320 11347 26 11354 11358
subst 11322 20 26 11359 11339
gen 11360
gen 11361
gen 11362
mp 30 11346 11363
intro 11364
+ 18 193
+ 17 10048
= 11366 11367
imp 21 11368
all 11369
+ 8 0
+ 5 7492
= 11371 11372
ind 21
+ 18 0
= 11375 1
= 18 25
= 1 7460
refl 7492
law 11379
subst 11378 7492 1 7496 11380
refl 8
law 11382
subst 11377 1 7492 11381 11383
add0 8
law 11385
subst 11376 8 11372 11384 11386
mp 11373 11374 11387
+ 10929 6
= 11389 1
s 19
s 11321
= 11392 1
s 20
s 11319
= 11395 1
+ 17 9
+ 112 11004
= 11398 113
= 1 10062
subst 11400 10048 9 11053 10078
refl 11397
law 11402
subst 11399 9 10048 11401 11403
= 1 11398
addS 17 8
law 11406
subst 11405 11397 11394 11407 11403
subst 11396 11397 11367 11404 11408
= 11392 193
refl 11391
law 11411
subst 11410 19 20 812 11412
subst 11393 11394 11367 11409 11413
addS 18 1
law 11415
subst 11390 11391 11367 11414 11416
intro 11417
gen 11418
mp 11370 11388 11419
gen 11420
gen 11421
mp 24 11365 11422
intro 11423
= 10048 7430
imp 14 11425
all 11426
= 7492 2
ind 14
+ 0 5
= 1 11430
refl 2
law 11432
subst 11431 2 1 10834 11433
subst 10812 1 2 11434 7496
mp 11428 11429 11435
= 11004 1
s 13
= 1 7433
spec 11 1 812
spec 10 5 11440
subst 11439 7430 11438 11441 7508
= 11004 193
refl 9
law 11444
subst 11443 8 13 812 11445
subst 11437 11438 7430 11442 11446
subst 10063 9 7430 11447 11053
intro 11448
gen 11449
mp 11427 11436 11450
gen 11451
mp 16 11424 11452
intro 11453
+ 6 193
s 10048
= 11455 11456
imp 10 11457
all 11458
+ 193 0
= 11460 7493
ind 10
+ 6 0
= 11463 1
subst 9999 1 7492 11381 10024
add0 193
law 11466
subst 11464 193 7493 11465 11467
mp 11461 11462 11468
+ 168 6
= 11470 1
s 7
s 7436
= 11473 1
s 9
s 11004
= 11476 193
refl 11475
law 11478
subst 11477 9 10048 11401 11479
= 11473 193
refl 11472
law 11482
subst 11481 7 9 812 11483
subst 11474 11475 11456 11480 11484
addS 6 1
law 11486
subst 11471 11472 11456 11485 11487
intro 11488
gen 11489
mp 11459 11469 11490
gen 11491
mp 12 11454 11492
intro 11493
+ 0 193
= 11495 193
imp 3 11496
all 11497
+ 0 0
= 11499 0
ind 3
add0 0
law 11502
mp 11500 11501 11503
+ 0 6
= 11505 1
s 2
s 11430
= 11508 193
refl 11507
law 11510
subst 11509 2 1 812 11511
addS 0 1
law 11513
subst 11506 11507 193 11512 11514
intro 11515
gen 11516
mp 11498 11504 11517
mp 4 11494 11518"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 * n4))))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9)))))))))))))))))))))) :=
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
