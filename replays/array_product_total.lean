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
imp 128 9
all 129
imp 130 9
all 131
all 132
all 133"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 7 0
imp 233 89
all 234
imp 235 89
s 112
* 237 127
s 238
= 169 239
imp 240 89
all 241
imp 242 89
v n5
* 1 239
+ 245 17
= 244 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 243 251
imp 252 89
v n6
* 237 254
s 255
= 7 256
imp 257 89
all 258
imp 259 89
v n7
* 1 256
+ 262 5
= 261 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 260 268
imp 269 89
s 69
+ 271 1
s 237
* 273 127
s 274
= 272 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 69
= 244 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 288 89
imp 270 289
imp 290 89
imp 291 89
imp 253 292
imp 293 89
imp 294 89
all 295
imp 296 89
imp 297 89
all 298
imp 299 89
imp 236 300
all 301
imp 302 89
imp 232 303
imp 304 89
imp 305 89
imp 232 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
+ 51 1
= 317 6
imp 318 89
all 319
imp 320 89
all 321
= 7 237
imp 323 89
all 324
imp 325 89
* 237 1
+ 327 5
= 328 17
imp 329 89
all 330
imp 331 89
imp 332 89
imp 326 333
imp 334 89
imp 335 89
all 336
imp 337 89
all 338
all 339
* 168 112
s 341
= 7 342
imp 343 89
all 344
imp 345 89
* 342 1
+ 347 5
= 348 127
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
* 1 342
+ 356 5
= 127 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 346 362
imp 363 89
imp 355 364
all 365
all 366
all 367
all 368
imp 364 89
all 370
imp 371 89
all 372
all 373
all 374
= 317 17
imp 376 89
all 377
imp 378 89
= 317 5
imp 380 89
all 381
imp 382 89
= 317 69
imp 384 89
all 385
imp 386 89
imp 383 387
imp 379 388
all 389
all 390
* 112 1
= 392 17
imp 393 89
all 394
imp 395 89
= 392 69
imp 397 89
all 398
imp 399 89
imp 396 400
all 401
all 402
all 403
imp 173 108
all 405
all 406
= 25 69
imp 408 89
all 409
imp 410 89
imp 383 411
all 412
all 413
= 8 112
imp 415 89
all 416
imp 417 89
= 59 17
imp 419 89
all 420
imp 421 89
imp 418 422
imp 383 423
all 424
imp 121 89
imp 425 426
imp 427 89
imp 428 89
imp 383 429
imp 430 89
imp 431 89
all 432
imp 433 89
all 434
all 435
imp 383 197
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 383 445
all 446
* 112 17
* 448 59
* 148 70
= 449 450
all 451
all 452
all 453
all 454
= 317 127
imp 456 89
all 457
imp 458 89
= 8 127
imp 460 89
all 461
imp 462 89
= 59 244
imp 464 89
all 465
imp 466 89
imp 463 467
imp 383 468
all 469
= 25 112
imp 471 89
all 472
imp 473 89
= 7 17
imp 475 89
all 476
imp 477 89
* 168 244
s 479
* 480 5
* 237 244
s 482
* 483 1
s 484
= 481 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 478 492
imp 474 493
imp 470 494
imp 459 495
all 496
all 497
all 498
all 499
s 70
* 5 501
+ 502 1
* 17 503
s 504
* 271 501
= 505 506
all 507
all 508
all 509
= 59 112
imp 511 89
all 512
imp 513 89
imp 204 514
imp 383 515
all 516
= 7 112
imp 518 89
all 519
imp 520 89
* 6 127
s 522
* 523 1
* 239 17
s 525
= 524 526
imp 527 89
all 528
imp 529 89
imp 521 530
all 531
imp 532 89
all 533
imp 534 89
imp 517 535
imp 379 536
all 537
all 538
s 327
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 237
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
* 239 1
= 553 5
imp 554 89
all 555
imp 556 89
+ 244 5
= 558 246
imp 559 89
all 560
imp 561 89
imp 562 89
imp 243 563
imp 564 89
imp 557 565
imp 253 566
all 567
all 568
all 569
all 570
all 571
= 317 112
imp 573 89
all 574
imp 575 89
= 59 127
imp 577 89
all 578
imp 579 89
imp 418 580
imp 383 581
all 582
= 5 246
imp 584 89
all 585
imp 586 89
imp 587 89
imp 243 588
imp 589 89
= 169 244
imp 591 89
all 592
imp 593 89
* 168 254
s 595
= 7 596
imp 597 89
all 598
imp 599 89
* 1 596
+ 601 5
= 261 602
imp 603 89
all 604
imp 605 89
imp 606 89
imp 600 607
imp 608 89
= 112 602
imp 610 89
all 611
imp 612 89
imp 613 89
imp 600 614
imp 615 89
imp 609 616
imp 594 617
all 618
all 619
imp 620 89
imp 590 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 418 626
imp 583 627
imp 576 628
all 629
all 630
all 631
all 632
imp 364 463
all 634
all 635
all 636
all 637
imp 200 478
all 639
all 640
s 127
+ 642 1
s 244
= 643 644
imp 645 89
all 646
imp 647 89
* 642 5
+ 649 112
= 650 244
* 642 1
+ 652 17
= 653 244
imp 654 204
imp 651 655
imp 648 656
all 657
all 658
all 659
all 660
all 661
all 662
= 169 237
imp 664 89
all 665
imp 666 89
+ 327 17
= 668 127
imp 669 89
all 670
imp 671 89
imp 672 89
imp 667 673
imp 674 89
= 328 127
imp 676 89
all 677
imp 678 89
imp 679 89
imp 326 680
imp 681 89
imp 682 104
imp 675 683
all 684
all 685
all 686
all 687
imp 364 355
all 689
all 690
all 691
all 692
= 7 239
imp 694 89
all 695
imp 696 89
+ 245 5
= 244 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 104
imp 253 706
all 707
all 708
all 709
all 710
all 711
= 128 5
imp 713 89
all 714
imp 715 89
* 168 127
s 717
= 7 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 5
= 112 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
imp 609 731
imp 594 732
all 733
all 734
imp 735 89
all 736
imp 737 89
imp 716 738
imp 425 739
imp 383 740
all 741
all 742
all 743
all 744
+ 237 1
s 649
= 746 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 112
= 17 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
= 169 254
imp 761 89
all 762
imp 763 89
* 168 261
s 765
= 7 766
imp 767 89
all 768
imp 769 89
v n8
* 1 766
+ 772 5
= 771 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 770 778
imp 779 89
imp 780 364
imp 764 781
all 782
all 783
imp 784 89
imp 760 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
all 793
all 794
all 795
all 796
* 644 5
s 798
= 643 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 127
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 7 254
imp 813 89
all 814
imp 815 89
v n9
* 237 817
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n10
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 289
imp 834 89
imp 835 89
imp 253 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 816 844
all 845
imp 846 89
imp 812 847
imp 848 89
imp 849 89
imp 232 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
* 127 112
s 859
+ 860 1
s 644
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
s 254
= 7 878
imp 879 89
all 880
imp 881 89
imp 882 844
all 883
imp 884 89
imp 877 885
imp 886 89
imp 887 89
imp 232 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 705 896
imp 858 897
all 898
all 899
all 900
all 901
all 902
= 7 244
imp 904 89
all 905
imp 906 89
* 237 771
s 908
= 7 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 5
= 817 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 289
imp 923 89
imp 924 89
imp 253 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 907 933
all 934
imp 935 89
imp 760 936
imp 937 89
imp 938 89
imp 232 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 642
* 951 5
s 952
= 746 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
= 7 644
imp 967 89
all 968
imp 969 89
imp 970 933
all 971
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 232 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 950 987
all 988
= 746 219
imp 990 89
all 991
imp 992 89
+ 224 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
* 237 261
s 1002
= 7 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 5
= 771 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 289
imp 1017 89
imp 1018 89
imp 253 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 236 1027
all 1028
imp 1029 89
imp 1001 1030
imp 1031 89
imp 1032 89
imp 232 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
ind 950
hyp
spec 1042 51 1046
= 771 263
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 260 1052
imp 1053 89
imp 1054 289
imp 1055 89
imp 1056 89
imp 253 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 236 1065
all 1066
imp 1067 89
imp 232 1068
imp 1069 89
imp 1070 89
imp 232 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
spec 315 5 1046
spec 1079 1 1080
mp 314 1047 1081
intro 1082
mp 1044 1045 1083
= 746 864
imp 1085 89
all 1086
imp 1087 89
+ 869 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 885
imp 1097 89
imp 1098 89
imp 232 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 705 89
all 1111
= 7 480
imp 1113 89
all 1114
imp 1115 89
* 1 480
+ 1117 5
= 254 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
= 261 357
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 346 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
all 1138
spec 374 112 1046
spec 1139 17 1140
spec 1128 5 1141
s 878
* 1143 5
s 1144
= 746 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 112
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
s 261
= 7 1159
imp 1160 89
all 1161
imp 1162 89
* 237 824
s 1164
= 7 1165
imp 1166 89
all 1167
imp 1168 89
v n11
* 1 1165
+ 1171 5
= 1170 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1169 1177
imp 1178 89
imp 1179 289
imp 1180 89
imp 1181 89
imp 253 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1163 1190
all 1191
imp 1192 89
imp 1158 1193
imp 1194 89
imp 1195 89
imp 232 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
spec 1205 59 1046
+ 644 1
* 878 5
s 1210
= 1209 1211
imp 1212 89
all 1213
imp 1214 89
* 1 1211
+ 1216 244
= 17 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1215 1222
imp 1223 89
= 7 261
imp 1225 89
all 1226
imp 1227 89
imp 1228 1190
all 1229
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
* 642 244
s 1243
= 7 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 5
= 254 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
* 244 112
s 1258
+ 1259 1
= 1260 1145
imp 1261 89
all 1262
imp 1263 89
+ 1150 1258
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 1272 1193
imp 1273 89
imp 1274 89
imp 232 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1257 1283
imp 1242 1284
* 1159 5
s 1286
= 643 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 127
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
= 7 771
imp 1301 89
all 1302
imp 1303 89
* 237 1170
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
v n12
* 1 1306
+ 1312 5
= 1311 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1310 1318
imp 1319 89
imp 1320 289
imp 1321 89
imp 1322 89
imp 253 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1304 1331
all 1332
imp 1333 89
imp 1300 1334
imp 1335 89
imp 1336 89
imp 232 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
* 644 254
s 1346
= 7 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 5
= 261 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
s 1159
* 1361 5
s 1362
= 861 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 859
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
s 771
= 7 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 1331
all 1382
imp 1383 89
imp 1376 1384
imp 1385 89
imp 1386 89
imp 232 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1360 1395
imp 1345 1396
all 1397
* 237 1311
s 1399
= 7 1400
imp 1401 89
all 1402
imp 1403 89
v n13
* 1 1400
+ 1406 5
= 1405 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1404 1412
imp 1413 89
imp 1414 289
imp 1415 89
imp 1416 89
imp 253 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 816 1425
all 1426
imp 1427 89
imp 812 1428
imp 1429 89
imp 1430 89
imp 232 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 882 1425
all 1440
imp 1441 89
imp 877 1442
imp 1443 89
imp 1444 89
imp 232 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1016 1453
imp 1439 1454
all 1455
all 1456
v n14
= 1458 826
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 823 1463
imp 1464 89
imp 1465 289
imp 1466 89
imp 1467 89
imp 253 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 816 1476
all 1477
imp 1478 89
imp 812 1479
imp 1480 89
imp 1481 89
imp 232 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
= 817 698
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 697 1495
imp 1496 89
imp 882 1476
all 1498
imp 1499 89
imp 877 1500
imp 1501 89
imp 1502 89
imp 232 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1497 1511
imp 1490 1512
all 1513
all 1514
all 1515
spec 902 127 1046
spec 1516 112 1517
spec 1457 17 1518
spec 1398 5 1519
spec 1285 1 1520
mp 858 1521 1046
mp 705 1522 1046
mp 896 1208 1523
intro 1524
mp 1207 1046 1525
intro 1526
gen 1527
mp 1112 1142 1528
intro 1529
dne 1530
mp 1110 1046 1531
intro 1532
gen 1533
mp 949 1046 1534
intro 1535
dne 1536
intro 1537
gen 1538
mp 989 1084 1539
gen 1540
gen 1541
intro 1542
* 244 127
s 1544
+ 1545 1
= 1546 1145
imp 1547 89
all 1548
imp 1549 89
+ 1150 1544
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 1193
imp 1559 89
imp 1560 89
imp 232 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
* 254 244
s 1570
+ 1571 1
= 1572 1363
imp 1573 89
all 1574
imp 1575 89
+ 1368 1570
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 1384
imp 1585 89
imp 1586 89
imp 232 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
s 817
= 169 1596
imp 1597 89
all 1598
imp 1599 89
imp 1125 364
imp 1600 1601
all 1602
all 1603
imp 1604 89
imp 1584 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
s 1377
* 1613 5
s 1614
= 746 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 112
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
s 824
= 169 1629
imp 1630 89
all 1631
imp 1632 89
imp 609 364
imp 1633 1634
all 1635
all 1636
imp 1637 89
imp 1628 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
= 817 773
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 770 1651
imp 1652 89
imp 1653 364
imp 764 1654
all 1655
all 1656
imp 1657 89
imp 760 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
all 1666
all 1667
spec 796 5 1046
spec 1668 1 1669
spec 794 642 1670
spec 1646 448 1671
* 261 254
s 1673
+ 1674 1
= 1675 1615
imp 1676 89
all 1677
imp 1678 89
+ 1620 1673
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
= 7 1596
imp 1688 89
all 1689
imp 1690 89
imp 1691 1425
all 1692
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
imp 232 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
* 771 261
s 1706
+ 1707 1
s 1596
* 1709 5
s 1710
= 1708 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 1706
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 7 1629
imp 1725 89
all 1726
imp 1727 89
* 237 1405
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 5
= 1458 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 289
imp 1744 89
imp 1745 89
imp 253 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1728 1754
all 1755
imp 1756 89
imp 1724 1757
imp 1758 89
imp 1759 89
imp 232 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
= 112 225
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 223 1773
imp 1774 89
= 112 1680
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1679 1780
imp 1781 89
= 254 246
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 243 1787
imp 1788 89
= 254 281
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 279 1794
imp 1795 89
imp 1796 89
imp 1414 1797
imp 1798 89
imp 1799 89
imp 1789 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1691 1808
all 1809
imp 1810 89
imp 1782 1811
imp 1812 89
imp 1813 89
imp 1775 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
spec 1766 5 1046
spec 1817 1 1046
* 51 112
s 1822
= 217 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 51
= 127 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
= 317 1159
imp 1837 89
all 1838
imp 1839 89
= 317 1377
imp 1841 89
all 1842
imp 1843 89
* 51 127
s 1845
= 7 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 5
= 244 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
* 51 17
s 1860
= 7 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 5
= 112 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1859 1874
imp 1844 1875
spec 1603 0 1046
spec 1876 51 1877
spec 321 254 1046
mp 1840 1878 1879
mp 1836 1880 1046
mp 232 1046 1881
mp 1584 1046 1046
= 1 261
imp 1884 89
= 169 256
imp 1886 89
all 1887
imp 1888 89
+ 262 17
= 261 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
* 273 254
s 1898
= 272 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 69
= 261 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1320 1913
imp 1914 89
imp 1915 89
imp 1897 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
= 7 817
imp 1924 89
all 1925
imp 1926 89
= 169 1003
imp 1928 89
all 1929
imp 1930 89
+ 1008 17
= 771 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
* 273 261
s 1940
= 272 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 69
= 771 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
imp 1954 89
imp 1414 1955
imp 1956 89
imp 1957 89
imp 1939 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1927 1966
spec 1967 1 1046
mp 1304 1968 1046
= 169 1244
imp 1970 89
all 1971
imp 1972 89
+ 1249 17
= 254 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
* 642 1311
s 1982
= 7 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 5
= 1405 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
* 951 244
s 1997
= 272 1998
imp 1999 89
all 2000
imp 2001 89
* 1 1998
+ 2003 69
= 254 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
imp 2011 89
imp 1996 2012
imp 2013 89
imp 2014 89
imp 1981 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 169 1347
imp 2024 89
all 2025
imp 2026 89
+ 1352 17
= 261 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2027 2033
imp 2034 89
* 644 1405
s 2036
= 7 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 5
= 1458 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
* 862 254
s 2051
= 272 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 69
= 261 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2065 89
imp 2050 2066
imp 2067 89
imp 2068 89
imp 2035 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 746 1244
imp 2078 89
all 2079
imp 2080 89
+ 1249 112
= 254 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
s 148
+ 2090 1
= 2091 1998
imp 2092 89
all 2093
imp 2094 89
+ 2003 148
= 254 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1996 2104
imp 2105 89
imp 2106 89
imp 2089 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
spec 2075 5 1046
spec 2110 1 1046
= 746 1629
imp 2115 89
all 2116
imp 2117 89
s 1170
= 643 2119
imp 2120 89
all 2121
imp 2122 89
* 642 261
s 2124
= 7 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 5
= 771 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 1257
imp 2123 2139
s 1311
= 169 2141
imp 2142 89
all 2143
imp 2144 89
* 168 771
s 2146
= 7 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 5
= 817 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 609
imp 2145 2161
all 2162
spec 2163 17 1046
spec 2140 5 2164
mp 2118 2165 1046
mp 1897 2166 1046
mp 253 1046 2167
mp 1320 1046 1046
+ 273 1
= 2170 1629
imp 2171 89
all 2172
imp 2173 89
+ 951 1
= 2175 2119
imp 2176 89
all 2177
imp 2178 89
* 951 261
s 2180
= 7 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 5
= 771 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
= 7 1998
imp 2195 89
all 2196
imp 2197 89
+ 2003 5
= 254 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2194 2206
imp 2179 2207
spec 2163 168 1046
spec 2208 59 2209
= 746 824
imp 2211 89
all 2212
imp 2213 89
= 643 5
imp 2215 89
all 2216
imp 2217 89
= 2175 6
imp 2219 89
all 2220
imp 2221 89
imp 2218 2222
spec 175 168 1046
spec 2223 817 2224
mp 2214 2225 1046
mp 2174 2210 2226
mp 1912 2227 1046
mp 288 2169 2228
intro 2229
mp 1322 2168 2230
intro 2231
mp 1325 2114 2232
intro 2233
mp 2112 2113 2234
intro 2235
intro 2236
mp 1912 1046 1046
intro 2238
intro 2239
mp 1914 1046 2240
intro 2241
dne 2242
mp 1912 2237 2243
intro 2244
intro 2169
intro 2246
mp 1914 1046 2247
intro 2248
dne 2249
mp 1320 2245 2250
intro 2251
mp 1915 1046 1046
intro 2253
intro 2254
mp 1917 1046 2255
intro 2256
dne 2257
mp 1915 2252 2258
intro 2259
mp 1897 1046 1046
intro 2261
intro 2262
mp 1917 1046 2263
intro 2264
dne 2265
mp 1897 2260 2266
intro 2267
mp 1918 2268 1046
mp 2077 1046 2269
intro 2270
gen 2271
mp 1920 1046 2272
intro 2273
dne 2274
mp 2023 1046 2275
intro 2276
gen 2277
mp 1923 1969 2278
intro 2279
dne 2280
intro 2281
= 8 771
imp 2283 89
all 2284
imp 2285 89
spec 210 1 1046
spec 209 261 2287
spec 406 1 1046
spec 405 261 2289
mp 1381 2290 1046
mp 2286 2288 2291
mp 1885 2292 1046
mp 1304 2282 2293
mp 1331 1046 2294
intro 2295
= 169 483
imp 2297 89
all 2298
imp 2299 89
* 1 483
+ 2301 17
= 254 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
* 273 244
s 2310
= 272 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 69
= 254 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
imp 2324 89
imp 1414 2325
imp 2326 89
imp 2327 89
imp 2309 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
= 1 5
refl 1
law 2338
subst 2337 1 261 1046 2339
+ 1377 1
* 1596 112
s 2342
= 2341 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 771
= 127 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
* 1596 824
s 2357
= 7 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 5
= 1170 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
* 771 5
s 2372
+ 2373 1
* 1709 112
s 2375
= 2374 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 2372
= 127 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2371 2390
imp 2391 89
imp 2392 89
imp 2356 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
* 1629 127
s 2399
= 169 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 17
= 244 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
* 1629 1170
s 2414
= 7 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 5
= 1311 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
s 1629
* 2429 127
s 2430
= 272 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 69
= 244 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
imp 2428 2445
imp 2446 89
imp 2447 89
imp 2413 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
spec 2454 254 1046
+ 1159 1
* 1377 17
s 2457
= 2456 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 261
= 112 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
+ 878 1
* 1377 817
s 2473
= 2472 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 254
= 824 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
* 1613 17
s 2488
= 1675 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 1673
= 112 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2487 2503
imp 2504 89
imp 2505 89
imp 2471 2506
imp 2507 89
spec 2396 244 1046
* 1377 127
s 2510
= 2456 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 261
= 244 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
= 2341 1377
imp 2525 89
all 2526
imp 2527 89
+ 1596 1
= 2529 1596
imp 2530 89
all 2531
imp 2532 89
* 1596 244
s 2534
= 7 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 5
= 254 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 7 2343
imp 2549 89
all 2550
imp 2551 89
+ 2348 5
= 127 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2548 2560
imp 2533 2561
= 244 724
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 722 2567
imp 2568 89
imp 609 2569
imp 1633 2570
all 2571
spec 2572 261 1046
spec 2562 254 2573
spec 92 1159 1046
mp 2528 2574 2575
mp 2524 2576 1046
mp 2471 1046 2577
mp 2487 1046 1046
mp 2502 2579 1046
intro 2580
mp 2505 2578 2581
intro 2582
mp 2508 2509 2583
intro 2584
mp 2398 2455 2585
intro 2586
subst 2336 261 1 2340 2587
mp 1331 1046 2588
intro 2589
mp 1885 2296 2590
intro 2591
dne 2592
intro 2593
gen 2594
mp 1383 1883 2595
intro 2596
mp 1586 1882 2597
intro 2598
mp 1589 1821 2599
intro 2600
mp 1819 1820 2601
intro 2602
intro 2603
mp 1604 1046 1046
intro 2605
intro 2606
mp 1606 1046 2607
intro 2608
dne 2609
mp 1604 2604 2610
intro 2611
intro 1883
intro 2613
mp 1606 1046 2614
intro 2615
dne 2616
mp 1584 2612 2617
intro 2618
mp 1607 2619 1046
mp 1768 1046 2620
intro 2621
gen 2622
mp 1609 1046 2623
intro 2624
dne 2625
mp 1705 1046 2626
intro 2627
gen 2628
mp 1612 1672 2629
intro 2630
dne 2631
intro 2632
mp 846 1046 1046
intro 2634
intro 2635
mp 848 1046 2636
intro 2637
dne 2638
mp 846 2633 2639
intro 2640
mp 812 1046 1046
intro 2642
intro 2643
mp 848 1046 2644
intro 2645
dne 2646
mp 812 2641 2647
intro 2648
mp 849 1046 1046
intro 2650
intro 2651
mp 851 1046 2652
intro 2653
dne 2654
mp 849 2649 2655
intro 2656
mp 232 1046 1046
intro 2658
intro 2659
mp 851 1046 2660
intro 2661
dne 2662
mp 232 2657 2663
intro 2664
mp 852 2665 1046
mp 1595 1046 2666
intro 2667
gen 2668
mp 854 1046 2669
intro 2670
dne 2671
mp 1569 1046 2672
intro 2673
gen 2674
mp 857 1046 2675
intro 2676
dne 2677
intro 2678
intro 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
mp 903 1543 2685
intro 2686
imp 463 422
imp 383 2688
all 2689
+ 244 17
+ 2691 1
= 2692 5
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 89
imp 383 2700
imp 2701 89
imp 2702 89
all 2703
+ 254 112
+ 2705 1
= 2706 5
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 425 2711
imp 2712 89
imp 2713 89
imp 383 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
spec 435 113 1046
spec 2719 5 2720
= 169 261
imp 2722 89
all 2723
imp 2724 89
imp 2160 364
imp 2725 2726
all 2727
all 2728
imp 2729 89
imp 812 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 780 731
imp 764 2739
all 2740
all 2741
imp 2742 89
all 2743
+ 244 1
= 2745 5
imp 2746 89
all 2747
imp 2748 89
= 8 244
imp 2750 89
all 2751
imp 2752 89
imp 2753 422
imp 383 2754
all 2755
+ 254 1
= 2757 5
imp 2758 89
all 2759
imp 2760 89
imp 2160 731
imp 2725 2762
all 2763
all 2764
imp 2765 89
all 2766
imp 2767 89
imp 2761 2768
imp 2756 2769
imp 383 2770
+ 261 1
= 2772 5
imp 2773 89
all 2774
imp 2775 89
* 168 817
s 2777
= 7 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 5
= 824 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 731
imp 594 2792
all 2793
all 2794
imp 2795 89
all 2796
imp 2797 89
imp 2776 2798
imp 425 2799
imp 383 2800
all 2801
+ 771 1
= 2803 5
imp 2804 89
all 2805
imp 2806 89
= 1170 602
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 600 2812
imp 2813 89
imp 2814 731
imp 594 2815
all 2816
all 2817
imp 2818 89
all 2819
imp 2820 89
imp 2807 2821
imp 425 2822
imp 383 2823
all 2824
all 2825
spec 744 127 1046
spec 2826 112 2827
spec 2802 17 2828
spec 2771 1 2829
mp 383 2830 1046
mp 2690 2831 1046
= 2745 2691
imp 2833 89
all 2834
imp 2835 89
= 2757 2705
imp 2837 89
all 2838
imp 2839 89
imp 2710 2761
imp 2840 2841
= 2772 17
imp 2843 89
all 2844
imp 2845 89
imp 108 2776
imp 2846 2847
all 2848
+ 127 5
spec 125 127 1046
spec 2849 2850 2851
spec 2842 1 2852
= 2850 2850
spec 2834 5 1046
refl 2850
law 2856
mp 2854 2855 2857
intro 2858
mp 2836 2853 2859
mp 2696 2860 1046
mp 2749 2832 2861
= 169 771
imp 2863 89
all 2864
imp 2865 89
imp 2791 364
imp 2866 2867
all 2868
all 2869
imp 2870 89
imp 1224 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
* 644 112
s 2880
= 643 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 127
= 5 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
= 127 1118
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 1116 2899
imp 2900 89
= 112 1118
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 1116 2906
imp 2907 89
imp 2901 2908
imp 2725 2909
all 2910
all 2911
imp 2912 89
imp 2894 2913
imp 2914 89
imp 2915 89
all 2916
imp 2753 514
imp 383 2918
all 2919
= 8 254
imp 2921 89
all 2922
imp 2923 89
imp 2924 580
imp 383 2925
all 2926
* 878 127
s 2928
= 169 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 17
= 5 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
= 244 602
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 600 2947
imp 2948 89
imp 2949 616
imp 2866 2950
all 2951
all 2952
imp 2953 89
imp 2942 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 418 2959
imp 2927 2960
imp 576 2961
imp 418 467
imp 383 2963
all 2964
= 5 2302
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2300 2970
imp 2971 89
= 254 773
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 770 2977
imp 2978 89
= 112 773
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 770 2984
imp 2985 89
imp 2979 2986
imp 594 2987
all 2988
all 2989
imp 2990 89
imp 2972 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 463 2996
imp 2965 2997
imp 459 2998
all 2999
spec 632 1 1046
spec 631 5 3001
spec 3000 112 3002
spec 2962 17 3003
mp 379 3004 1046
mp 2920 3005 1046
= 2706 17
imp 3007 89
all 3008
imp 3009 89
= 113 2705
imp 3011 89
all 3012
imp 3013 89
+ 261 127
= 128 3015
imp 3016 89
all 3017
imp 3018 89
+ 3015 1
= 3020 5
imp 3021 89
all 3022
imp 3023 89
imp 3024 716
imp 3019 3025
= 2745 17
imp 3027 89
all 3028
imp 3029 89
imp 108 2749
imp 3030 3031
all 3032
spec 125 17 1046
spec 3033 2691 3034
spec 3026 5 3035
+ 17 244
= 3037 2691
spec 3012 244 1046
+ 1 112
= 113 3040
spec 15 17 1046
spec 3041 244 3042
mp 3038 3039 3043
intro 3044
mp 3014 3036 3045
mp 3010 3046 1046
mp 117 3006 3047
= 2472 1287
imp 3049 89
all 3050
imp 3051 89
+ 1292 254
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
= 169 817
imp 3061 89
all 3062
imp 3063 89
* 168 824
s 3065
= 7 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 5
= 1170 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
imp 3079 364
imp 3064 3080
all 3081
all 3082
imp 3083 89
imp 3060 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
spec 3090 1 1046
imp 2160 2908
imp 2725 3094
all 3095
all 3096
imp 3097 89
imp 2894 3098
imp 3099 89
spec 2874 17 1046
mp 2894 1046 1046
= 746 771
imp 3103 89
all 3104
imp 3105 89
= 244 263
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 260 3111
imp 3112 89
= 127 263
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 260 3118
imp 3119 89
imp 3113 3120
imp 3106 3121
= 244 773
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 770 3127
imp 3128 89
imp 2979 3129
imp 3064 3130
all 3131
spec 3132 5 1046
spec 3122 1 3133
mp 2725 3134 1046
imp 833 3113
imp 3106 3136
imp 3079 2979
imp 3064 3138
all 3139
spec 3140 5 1046
spec 3137 1 3141
mp 2725 3142 1046
mp 2160 3143 1046
mp 2901 3135 3144
intro 3145
intro 3146
gen 3147
gen 3148
mp 3097 3102 3149
intro 3150
mp 3100 3101 3151
intro 3152
mp 2876 3093 3153
intro 3154
intro 3155
mp 2912 1046 1046
intro 3157
intro 3158
mp 2914 1046 3159
intro 3160
dne 3161
mp 2912 3156 3162
intro 3163
intro 3102
intro 3165
mp 2914 1046 3166
intro 3167
dne 3168
mp 2894 3164 3169
intro 3170
mp 2915 3171 1046
mp 3092 1046 3172
intro 3173
gen 3174
mp 2917 3048 3175
intro 3176
dne 3177
mp 2879 1046 3178
intro 3179
gen 3180
mp 2744 2862 3181
intro 3182
dne 3183
intro 3184
mp 2696 1046 1046
intro 3186
intro 3187
mp 2698 1046 3188
intro 3189
dne 3190
mp 2696 3185 3191
intro 3192
mp 2690 1046 1046
intro 3194
intro 3195
mp 2698 1046 3196
intro 3197
dne 3198
mp 2690 3193 3199
intro 3200
mp 2699 1046 1046
intro 3202
intro 3203
mp 2701 1046 3204
intro 3205
dne 3206
mp 2699 3201 3207
intro 3208
mp 383 1046 1046
intro 3210
intro 3211
mp 2701 1046 3212
intro 3213
dne 3214
mp 383 3209 3215
intro 3216
mp 2702 3217 1046
mp 2738 1046 3218
intro 3219
gen 3220
mp 2704 2721 3221
intro 3222
dne 3223
gen 3224
gen 3225
gen 3226
gen 3227
mp 797 2687 3228
intro 3229
= 169 127
imp 3231 89
all 3232
imp 3233 89
imp 780 2908
imp 3234 3235
all 3236
all 3237
imp 3238 89
all 3239
imp 3240 89
imp 418 3241
all 3242
= 25 17
imp 3244 89
all 3245
imp 3246 89
spec 3242 5 1046
spec 92 5 1046
mp 3247 3248 3249
intro 3250
= 169 642
imp 3252 89
all 3253
imp 3254 89
imp 3255 3235
all 3256
all 3257
imp 3258 89
all 3259
imp 3260 89
imp 521 3261
imp 3242 3262
all 3263
= 2 17
imp 3265 89
all 3266
imp 3267 89
= 169 0
imp 3269 89
all 3270
imp 3271 89
imp 3272 732
all 3273
all 3274
imp 3275 89
all 3276
imp 3277 89
imp 3268 3278
ind 3242
= 0 357
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 346 3285
imp 3286 89
imp 1125 3287
imp 3272 3288
all 3289
all 3290
spec 3276 0 1046
= 169 17
imp 3293 89
all 3294
imp 3295 89
spec 181 5 1046
= 746 0
imp 3298 89
all 3299
imp 3300 89
= 746 5
imp 3302 89
all 3303
imp 3304 89
imp 97 3305
imp 3301 3306
= 643 17
imp 3308 89
all 3309
imp 3310 89
imp 108 2218
imp 3311 3312
all 3313
spec 125 6 1046
spec 3314 0 3315
spec 3307 5 3316
mp 3272 3317 1046
spec 97 5 1046
mp 3268 3318 3319
mp 3296 3297 3320
intro 3321
dne 3322
intro 3323
intro 3324
gen 3325
gen 3326
mp 3291 3292 3327
intro 3328
intro 3329
mp 3279 3280 3330
mp 418 1046 1046
= 169 644
imp 3333 89
all 3334
imp 3335 89
imp 2160 616
imp 3336 3337
all 3338
all 3339
imp 3340 89
all 3341
imp 3342 89
imp 270 89
all 3344
imp 780 89
all 3346
imp 3347 89
= 817 357
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 346 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
all 3358
spec 374 244 1046
spec 3359 127 3360
spec 3348 5 3361
= 169 878
imp 3363 89
all 3364
imp 3365 89
imp 2791 2986
imp 3366 3367
all 3368
all 3369
imp 3370 89
all 3371
imp 3372 89
= 5 1974
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 1973 3378
imp 3379 89
imp 3129 2986
imp 764 3381
all 3382
all 3383
imp 3384 89
imp 3380 3385
imp 3386 89
imp 3387 89
all 3388
= 317 244
imp 3390 89
all 3391
imp 3392 89
= 59 254
imp 3394 89
all 3395
imp 3396 89
imp 2753 3397
imp 383 3398
all 3399
= 5 2028
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 2027 3405
imp 3406 89
= 254 2153
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 2151 3412
imp 3413 89
= 112 2153
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 2151 3419
imp 3420 89
imp 3414 3421
imp 2725 3422
all 3423
all 3424
imp 3425 89
imp 3407 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 2753 3431
imp 3400 3432
imp 3393 3433
= 317 254
imp 3435 89
all 3436
imp 3437 89
= 59 261
imp 3439 89
all 3440
imp 3441 89
imp 418 3442
imp 383 3443
all 3444
= 5 1932
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 1931 3450
imp 3451 89
= 261 2784
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 2782 3457
imp 3458 89
= 112 2784
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 2782 3464
imp 3465 89
imp 3459 3466
imp 594 3467
all 3468
all 3469
imp 3470 89
imp 3452 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 2924 3476
imp 3445 3477
imp 3438 3478
all 3479
= 771 602
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 600 3485
imp 3486 89
imp 3487 616
imp 594 3488
all 3489
all 3490
imp 3491 89
imp 590 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 418 3497
imp 583 3498
imp 576 3499
all 3500
all 3501
spec 632 5 1046
spec 3502 112 3503
spec 3480 17 3504
spec 3434 1 3505
mp 459 3506 1046
= 8 261
imp 3508 89
all 3509
imp 3510 89
imp 3511 3397
imp 383 3512
spec 3513 1 1046
mp 383 3514 1046
= 128 254
imp 3516 89
all 3517
imp 3518 89
= 25 244
imp 3520 89
all 3521
imp 3522 89
imp 2749 108
imp 3523 3524
spec 125 1 1046
spec 124 112 3526
spec 3525 244 3527
mp 463 3528 1046
mp 3519 3529 1046
mp 2924 3515 3530
intro 3531
intro 3532
gen 3533
mp 470 3507 3534
= 2772 127
imp 3536 89
all 3537
imp 3538 89
= 25 771
imp 3540 89
all 3541
imp 3542 89
imp 2807 108
imp 3543 3544
spec 124 254 3526
spec 3545 112 3546
imp 2138 2286
= 8 817
imp 3549 89
all 3550
imp 3551 89
imp 2160 3552
all 3553
= 824 357
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 346 3559
imp 3560 89
= 8 824
imp 3562 89
all 3563
imp 3564 89
imp 3561 3565
all 3566
all 3567
spec 637 254 1046
spec 3568 244 3569
spec 3554 17 3570
spec 3548 1 3571
mp 270 3572 1046
mp 3511 3547 3573
mp 3539 3574 1046
mp 463 3535 3575
= 169 1159
imp 3577 89
all 3578
imp 3579 89
imp 3079 3421
imp 3580 3581
all 3582
all 3583
imp 3584 89
all 3585
imp 3586 89
spec 3585 1 1046
= 5 244
imp 3589 89
= 746 261
imp 3591 89
all 3592
imp 3593 89
= 254 915
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 913 3599
imp 3600 89
= 127 915
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 913 3606
imp 3607 89
imp 3601 3608
imp 3594 3609
= 244 2784
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 2782 3615
imp 3616 89
imp 3459 3617
imp 2866 3618
all 3619
spec 3620 5 1046
spec 3610 1 3621
mp 764 3622 1046
imp 1179 3601
imp 3594 3624
* 168 1170
s 3626
= 7 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 5
= 1311 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 3459
imp 2866 3641
all 3642
spec 3643 5 1046
spec 3625 1 3644
mp 764 3645 1046
mp 2791 3646 1046
mp 3129 3623 3647
intro 3648
= 25 254
imp 3650 89
all 3651
imp 3652 89
= 17 1
imp 3654 89
imp 3655 3305
imp 121 3656
spec 210 5 1046
spec 3657 244 3658
= 746 6
imp 3660 89
all 3661
imp 3662 89
imp 3663 121
spec 406 5 1046
spec 3664 244 3665
mp 3366 3666 1046
mp 3653 3659 3667
mp 3590 3668 1046
mp 764 3649 3669
mp 2986 1046 3670
intro 3671
* 6 771
s 3673
= 169 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 17
= 127 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
= 1 17
refl 5
law 3689
subst 3688 5 244 1046 3690
* 878 817
s 3692
= 7 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 5
= 824 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
* 1159 771
s 3707
= 7 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 5
= 127 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
= 643 3693
imp 3722 89
all 3723
imp 3724 89
+ 3698 127
= 824 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
* 1159 824
s 3734
= 1209 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 244
= 1170 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
= 7 3735
imp 3749 89
all 3750
imp 3751 89
+ 3740 5
= 1170 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
= 127 1
imp 3760 3761
imp 3748 3762
* 1377 1170
s 3764
= 169 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 17
= 1311 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
= 7 3765
imp 3779 89
all 3780
imp 3781 89
+ 3770 5
= 1311 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 104
imp 3778 3791
all 3792
= 169 1400
imp 3794 89
all 3795
imp 3796 89
+ 1406 17
= 1405 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 1414 104
imp 3805 3806
all 3807
all 3808
= 1458 246
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 243 3814
imp 3815 89
= 1458 698
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 697 3821
imp 3822 89
imp 3823 104
imp 3816 3824
all 3825
all 3826
all 3827
spec 711 817 1046
spec 3828 771 3829
spec 3809 244 3830
spec 3793 112 3831
spec 3763 1 3832
mp 3733 3833 1046
mp 3706 3834 1046
subst 3721 112 1 3835 1046
intro 3836
* 6 824
s 3838
= 169 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 17
= 1170 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
= 1 254
refl 244
law 3854
subst 3853 244 5 3691 3855
subst 3852 5 244 3856 1046
mp 3706 3837 3857
subst 3687 244 5 3691 3858
mp 2986 1046 3859
intro 3860
mp 3590 3672 3861
intro 3862
dne 3863
intro 3864
intro 3865
gen 3866
gen 3867
mp 3370 3588 3868
intro 3869
intro 3870
mp 3384 1046 1046
intro 3872
intro 3873
mp 3386 1046 3874
intro 3875
dne 3876
mp 3384 3871 3877
intro 3878
mp 3380 1046 1046
intro 3880
intro 3881
mp 3386 1046 3882
intro 3883
dne 3884
mp 3380 3879 3885
intro 3886
mp 3387 3887 1046
mp 3587 1046 3888
intro 3889
gen 3890
mp 3389 3576 3891
intro 3892
dne 3893
mp 3373 1046 3894
intro 3895
gen 3896
mp 3345 3362 3897
intro 3898
dne 3899
mp 3343 1046 3900
intro 3901
gen 3902
mp 3240 3332 3903
intro 3904
dne 3905
intro 3906
= 25 168
imp 3908 89
all 3909
imp 3910 89
imp 186 108
imp 3911 3912
spec 124 193 3526
spec 3913 17 3914
spec 102 1 1046
mp 102 3915 3916
mp 521 3917 1046
mp 418 3907 3918
intro 3919
intro 3920
gen 3921
mp 3264 3331 3922
mp 3243 3251 3923
intro 3924
intro 3925
intro 3926
gen 3927
gen 3928
gen 3929
gen 3930
mp 745 3230 3931
intro 3932
+ 553 5
= 3934 244
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 697 3939
imp 3940 89
+ 553 17
= 3942 244
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 243 3947
imp 3948 89
* 1244 1
+ 3950 112
= 3951 254
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 2081 3956
imp 3957 89
+ 3950 5
= 3959 254
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 1248 3964
imp 3965 89
imp 3966 3654
imp 3958 3967
* 1347 1
+ 3969 17
= 3970 261
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 2027 3975
imp 3976 89
+ 3969 5
= 3978 261
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 1351 3983
imp 3984 89
imp 3985 104
imp 3977 3986
all 3987
= 668 771
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 667 3993
imp 3994 89
= 328 771
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 326 4000
imp 4001 89
imp 4002 104
imp 3995 4003
all 4004
all 4005
spec 687 127 1046
spec 4006 341 4007
spec 3988 5 4008
spec 3968 1 4009
imp 1257 3966
* 596 1
+ 4012 5
= 4013 261
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 600 4018
imp 4019 89
imp 609 4020
all 4021
= 771 357
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 346 4027
imp 4028 89
= 348 771
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 346 4034
imp 4035 89
imp 4029 4036
all 4037
all 4038
spec 692 127 1046
spec 4039 112 4040
spec 4022 17 4041
spec 4011 5 4042
mp 253 4043 1046
mp 3949 4010 4044
spec 4011 1 4042
mp 705 4046 1046
mp 3941 4045 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 712 3933 4055
intro 4056
mp 346 1046 1046
intro 4058
intro 4059
mp 363 1046 4060
intro 4061
dne 4062
mp 346 1046 4063
mp 361 1046 1046
intro 4065
intro 4066
mp 363 1046 4067
intro 4068
dne 4069
spec 3944 1 1046
* 239 5
+ 4072 17
= 4073 1
= 1 244
refl 127
law 4076
subst 4075 127 357 1046 4077
= 4073 42
= 553 245
spec 66 342 1046
spec 4080 1 4081
refl 348
law 4083
subst 4079 347 356 4082 4084
subst 4074 357 127 4078 4085
mp 349 4071 4086
intro 4087
mp 3946 1046 4088
intro 4089
gen 4090
mp 360 4070 4091
intro 4092
dne 4093
mp 352 4064 4094
intro 4095
intro 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 693 4057 4101
intro 4102
imp 654 89
all 4104
= 112 17
+ 649 17
= 650 4107
+ 1 127
= 4109 3040
= 127 112
imp 4110 4111
+ 1 244
= 4113 13
= 244 5
imp 4114 4115
all 4116
spec 46 112 1046
spec 4117 17 4118
spec 4112 649 4119
* 644 17
+ 4121 127
= 4122 1
= 254 1
* 644 1
+ 4125 112
+ 4121 112
= 4126 4127
imp 418 3654
imp 121 4129
spec 214 5 1046
spec 4130 1 4131
= 746 644
imp 4133 89
all 4134
imp 4135 89
= 643 878
imp 4137 89
all 4138
imp 4139 89
+ 798 112
= 4141 254
+ 4125 127
= 4143 254
imp 4144 204
imp 4142 4145
imp 4140 4146
= 1209 1159
imp 4148 89
all 4149
imp 4150 89
+ 1210 127
= 4152 261
* 878 1
+ 4154 244
= 4155 261
imp 4156 204
imp 4153 4157
imp 4151 4158
all 4159
= 2472 1377
imp 4161 89
all 4162
imp 4163 89
+ 1286 244
= 4165 771
* 1159 1
+ 4167 17
= 4168 771
imp 4169 204
imp 4166 4170
imp 4164 4171
all 4172
all 4173
= 643 1596
imp 4175 89
all 4176
imp 4177 89
* 1377 5
+ 4179 112
= 4180 817
* 1377 1
+ 4182 17
= 4183 817
imp 4184 204
imp 4181 4185
imp 4178 4186
all 4187
all 4188
all 4189
= 650 824
= 653 824
imp 4192 204
imp 4191 4193
imp 648 4194
all 4195
all 4196
all 4197
all 4198
spec 662 244 1046
spec 4199 127 4200
spec 4190 17 4201
spec 4174 112 4202
spec 4160 1 4203
spec 4147 5 4204
mp 4136 4205 1046
mp 654 4206 1046
mp 651 4207 1046
mp 108 4132 4208
= 1209 878
imp 4210 89
all 4211
imp 4212 89
= 4122 254
= 4126 254
imp 4215 418
imp 4214 4216
imp 4213 4217
= 2472 1159
imp 4219 89
all 4220
imp 4221 89
+ 1210 244
= 4223 261
+ 4154 127
= 4225 261
imp 4226 204
imp 4224 4227
imp 4222 4228
all 4229
= 2456 1377
imp 4231 89
all 4232
imp 4233 89
+ 1286 254
= 4235 771
imp 4236 4170
imp 4234 4237
all 4238
all 4239
spec 4190 112 4201
spec 4240 17 4241
spec 4230 5 4242
spec 4218 1 4243
mp 648 4244 1046
mp 651 4245 1046
mp 654 4246 1046
mp 204 4209 4247
subst 3688 5 1 4248 3690
subst 2337 1 5 4249 2339
refl 4107
law 4251
subst 4128 5 1 4250 4252
= 1 4141
refl 653
law 4255
subst 4254 653 244 1046 4256
subst 4124 653 4107 4253 4257
subst 4123 244 4107 4258 1046
mp 4108 4120 4259
mp 4106 1046 4260
intro 4261
gen 4262
mp 4105 1046 4263
intro 4264
dne 4265
mp 37 1046 4266
intro 4267
gen 4268
mp 671 1046 4269
intro 4270
dne 4271
intro 4272
mp 679 1046 1046
intro 4274
intro 4275
mp 681 1046 4276
intro 4277
dne 4278
mp 679 4273 4279
intro 4280
mp 326 1046 1046
intro 4282
intro 4283
mp 681 1046 4284
intro 4285
dne 4286
mp 326 4281 4287
intro 4288
mp 682 4289 1046
intro 4290
mp 672 1046 1046
intro 4292
intro 4293
mp 674 1046 4294
intro 4295
dne 4296
mp 672 4291 4297
intro 4298
mp 667 1046 1046
intro 4300
intro 4301
mp 674 1046 4302
intro 4303
dne 4304
mp 667 4299 4305
intro 4306
mp 675 4307 1046
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 688 4103 4314
intro 4315
s 4122
+ 4317 1
= 4318 4122
imp 4319 89
all 4320
imp 4321 89
spec 181 650 1046
+ 4141 1
= 4324 4122
imp 4325 89
all 4326
imp 4327 89
= 4318 4141
imp 4329 89
all 4330
imp 4331 89
* 878 112
+ 4333 244
s 4334
+ 4335 1
* 878 17
+ 4337 127
= 4336 4338
imp 4339 89
all 4340
imp 4341 89
+ 4338 1
= 4343 5
imp 4344 89
all 4345
imp 4346 89
= 4336 5
imp 4348 89
all 4349
imp 4350 89
imp 4347 4351
imp 4342 4352
* 1159 127
+ 4354 254
s 4355
+ 4356 1
= 4357 17
imp 4358 89
all 4359
imp 4360 89
= 4357 5
imp 4362 89
all 4363
imp 4364 89
imp 108 4365
imp 4361 4366
all 4367
s 650
spec 125 4369 1046
spec 4368 653 4370
spec 4353 650 4371
+ 4121 644
+ 4373 1
= 4374 4141
imp 4375 89
all 4376
imp 4377 89
= 4318 4373
imp 4379 89
all 4380
imp 4381 89
+ 4333 878
= 4336 4383
imp 4384 89
all 4385
imp 4386 89
+ 4383 1
= 4388 5
imp 4389 89
all 4390
imp 4391 89
imp 4392 4351
imp 4387 4393
+ 649 642
spec 4368 4395 4370
spec 4394 653 4396
+ 4121 642
+ 4398 1
= 4399 4373
imp 4400 89
all 4401
imp 4402 89
= 4318 4398
imp 4404 89
all 4405
imp 4406 89
+ 4333 644
= 4336 4408
imp 4409 89
all 4410
imp 4411 89
+ 4408 1
= 4413 5
imp 4414 89
all 4415
imp 4416 89
imp 4417 4351
imp 4412 4418
+ 649 237
spec 4368 4420 4370
spec 4419 4395 4421
= 4369 4420
= 4317 1
imp 4424 4351
spec 110 4369 1046
spec 4425 4420 4426
= 1 4398
addS 649 112
law 4429
refl 4420
law 4431
subst 4428 4420 4369 4430 4432
mp 4423 4427 4433
mp 4407 4422 4434
+ 4121 1
= 4436 4121
imp 4437 89
all 4438
imp 4439 89
+ 4333 1
= 4441 4333
imp 4442 89
all 4443
imp 4444 89
= 1209 5
imp 4446 89
all 4447
imp 4448 89
+ 4333 5
= 4413 4450
imp 4451 89
all 4452
imp 4453 89
imp 4449 4454
imp 4445 4455
+ 4354 1
= 4457 4354
imp 4458 89
all 4459
imp 4460 89
+ 4354 17
+ 4462 1
+ 4354 5
= 4463 4464
imp 4465 89
all 4466
imp 4467 89
imp 108 4468
imp 4461 4469
all 4470
* 1377 244
+ 4472 1
= 4473 112
imp 4474 89
all 4475
imp 4476 89
+ 4472 17
+ 4478 1
= 4479 135
imp 4480 89
all 4481
imp 4482 89
imp 108 4483
imp 4477 4484
all 4485
all 4486
spec 144 649 1046
spec 4487 649 4488
spec 4471 237 4489
spec 4456 642 4490
spec 92 649 1046
mp 4440 4491 4492
mp 648 4493 1046
mp 4403 4435 4494
mp 4382 4397 4495
+ 798 1
= 4497 4141
imp 4498 89
all 4499
imp 4500 89
= 4374 798
imp 4502 89
all 4503
imp 4504 89
= 4388 4337
imp 4506 89
all 4507
imp 4508 89
+ 4337 1
= 4510 5
imp 4511 89
all 4512
imp 4513 89
imp 4514 4392
imp 4509 4515
+ 4354 1159
+ 4517 1
= 4518 17
imp 4519 89
all 4520
imp 4521 89
= 4518 5
imp 4523 89
all 4524
imp 4525 89
imp 108 4526
imp 4522 4527
all 4528
spec 125 4395 1046
spec 4529 652 4530
spec 4516 653 4531
* 644 168
+ 4533 1
= 4534 798
imp 4535 89
all 4536
imp 4537 89
= 4374 4533
imp 4539 89
all 4540
imp 4541 89
* 878 237
= 4388 4543
imp 4544 89
all 4545
imp 4546 89
+ 4543 1
= 4548 5
imp 4549 89
all 4550
imp 4551 89
imp 4552 4392
imp 4547 4553
* 642 6
spec 4529 4555 4530
spec 4554 652 4556
= 4395 4555
= 4373 1
imp 4559 4392
spec 110 4395 1046
spec 4560 4555 4561
= 1 4533
mulS 642 5
law 4564
refl 4555
law 4566
subst 4563 4555 4395 4565 4567
mp 4558 4562 4568
mp 4542 4557 4569
= 1209 644
imp 4571 89
all 4572
imp 4573 89
= 2472 878
imp 4575 89
all 4576
imp 4577 89
= 4548 1210
imp 4579 89
all 4580
imp 4581 89
imp 3305 4582
imp 4578 4583
= 2456 1159
imp 4585 89
all 4586
imp 4587 89
* 1159 17
+ 4589 1
= 4590 1286
imp 4591 89
all 4592
imp 4593 89
imp 108 4594
imp 4588 4595
all 4596
= 2341 112
imp 4598 89
all 4599
imp 4600 89
+ 2457 1
= 4602 148
imp 4603 89
all 4604
imp 4605 89
imp 108 4606
imp 4601 4607
all 4608
all 4609
spec 157 642 1046
spec 4610 642 4611
spec 4597 6 4612
spec 4584 1 4613
spec 92 642 1046
mp 4574 4614 4615
mp 186 4616 1046
mp 4538 4570 4617
mp 4505 4532 4618
= 653 653
spec 4499 17 1046
mp 4620 4621 4256
intro 4622
mp 4501 4619 4623
mp 4378 4496 4624
mp 4332 4372 4625
= 653 650
= 4141 1
imp 4628 4347
spec 110 653 1046
spec 4629 650 4630
= 1 4122
refl 650
law 4633
subst 4632 650 244 1046 4634
subst 4628 244 650 4635 1046
mp 4627 4631 4636
mp 4328 4626 4637
mp 4322 4323 4638
intro 4639
imp 204 89
spec 640 1 1046
spec 639 5 4642
mp 4641 4643 1046
mp 186 4640 4644
intro 4645
dne 4646
intro 4647
intro 4648
intro 4649
gen 4650
gen 4651
gen 4652
gen 4653
gen 4654
gen 4655
mp 663 4316 4656
intro 4657
imp 2337 89
spec 209 5 2287
imp 426 418
spec 206 5 1046
spec 4661 1 4662
mp 200 4663 1046
mp 204 4660 4664
imp 3654 121
spec 110 5 1046
spec 4666 1 4667
subst 2337 1 5 1046 2339
mp 104 4668 4669
mp 108 1046 4670
intro 4671
mp 4659 4665 4672
intro 4673
gen 4674
gen 4675
mp 641 4658 4676
intro 4677
+ 5 356
= 4679 127
spec 3521 356 1046
* 5 239
+ 17 4682
= 4683 1
= 25 42
spec 15 5 1046
spec 4685 356 4686
subst 4684 357 127 4078 4687
mp 4680 4681 4688
intro 4689
mp 3523 1046 4690
intro 4691
gen 4692
mp 360 4070 4693
intro 4694
dne 4695
intro 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 638 4678 4701
intro 4702
= 7 127
imp 4704 89
all 4705
imp 4706 89
* 6 244
s 4708
* 4709 1
* 1244 17
s 4711
= 4710 4712
imp 4713 89
all 4714
imp 4715 89
imp 4707 4716
all 4717
imp 4718 89
all 4719
imp 204 467
imp 383 4721
all 4722
* 6 254
s 4724
* 4725 1
* 256 17
s 4727
= 4726 4728
imp 4729 89
all 4730
imp 4731 89
imp 521 4732
all 4733
imp 4734 89
all 4735
imp 4736 89
imp 4723 4737
imp 459 4738
spec 538 17 1046
spec 4739 5 4740
mp 576 4741 1046
mp 583 4742 1046
= 5 2082
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 2081 4748
imp 4749 89
imp 780 2986
imp 764 4751
all 4752
all 4753
imp 4754 89
imp 4750 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
s 4072
* 238 244
+ 4762 17
* 4761 4763
+ 244 4764
= 4765 246
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 243 4770
imp 4771 89
* 1347 112
s 4773
* 1346 261
+ 4775 127
* 4774 4776
+ 261 4777
= 4778 602
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 600 4783
imp 4784 89
imp 609 4785
imp 594 4786
all 4787
all 4788
imp 4789 89
imp 4772 4790
imp 4791 89
s 347
* 341 127
+ 4794 5
* 4793 4795
+ 127 4796
spec 4758 4797 1046
= 25 238
imp 4799 89
all 4800
imp 4801 89
imp 121 3663
spec 175 5 1046
spec 4803 341 4804
= 128 238
imp 4806 89
all 4807
imp 4808 89
= 25 127
imp 4810 89
all 4811
imp 4812 89
= 113 244
imp 4814 89
all 4815
imp 4816 89
imp 2749 121
imp 4817 4818
= 128 17
imp 4820 89
all 4821
imp 4822 89
imp 108 716
imp 4823 4824
all 4825
spec 125 5 1046
spec 4826 112 4827
spec 4819 341 4828
mp 4813 4829 1046
+ 1845 1
= 4831 238
imp 4832 89
all 4833
imp 4834 89
= 128 1845
imp 4836 89
all 4837
imp 4838 89
* 51 244
= 2745 4840
imp 4841 89
all 4842
imp 4843 89
+ 4840 1
= 4845 5
imp 4846 89
all 4847
imp 4848 89
imp 4849 2749
imp 4844 4850
= 2757 17
imp 4852 89
all 4853
imp 4854 89
imp 108 2761
imp 4855 4856
all 4857
spec 125 112 1046
spec 4858 1822 4859
spec 4851 341 4860
= 112 1822
imp 3761 2749
spec 110 112 1046
spec 4863 1822 4864
= 1 1845
spec 56 112 1046
refl 1822
law 4868
subst 4866 1822 112 4867 4869
mp 4862 4865 4870
mp 4839 4861 4871
= 128 127
imp 4873 89
all 4874
imp 4875 89
= 317 237
imp 4877 89
all 4878
imp 4879 89
= 317 642
imp 4881 89
all 4882
imp 4883 89
= 4845 649
imp 4885 89
all 4886
imp 4887 89
imp 2749 4888
imp 4884 4889
= 317 644
imp 4891 89
all 4892
imp 4893 89
+ 1860 1
= 4895 798
imp 4896 89
all 4897
imp 4898 89
imp 108 4899
imp 4894 4900
all 4901
= 4895 148
imp 4903 89
all 4904
imp 4905 89
imp 108 4906
imp 576 4907
all 4908
all 4909
spec 157 51 1046
spec 4910 168 4911
spec 4902 112 4912
spec 4890 112 4913
spec 321 17 1046
mp 4880 4914 4915
spec 92 112 1046
mp 4876 4916 4917
mp 4835 4872 4918
mp 4809 4830 4919
mp 4802 4805 4920
mp 243 1046 4921
* 1 4795
+ 4923 127
* 4924 342
+ 4925 5
= 4797 4926
spec 4767 4924 1046
s 553
* 4929 4763
+ 244 4930
* 1 4763
+ 4932 244
* 4933 239
+ 4934 17
= 4931 4935
s 3950
* 1243 254
+ 4938 5
* 4937 4939
+ 254 4940
* 1 4939
+ 4942 254
* 4943 1244
+ 4944 5
= 4941 4945
all 4946
s 3969
* 1346 17
+ 4949 5
* 4948 4950
+ 17 4951
* 1 4950
+ 4953 17
* 4954 1347
+ 4955 5
= 4952 4956
all 4957
all 4958
spec 551 341 1046
spec 4959 127 4960
spec 4947 5 4961
spec 4936 1 4962
mp 4927 4928 4963
intro 4964
mp 4769 4922 4965
intro 4966
mp 4772 1046 4967
= 4012 4777
imp 4969 89
all 4970
imp 4971 89
* 1003 1
= 4973 5
imp 4974 89
all 4975
imp 4976 89
+ 771 5
= 4978 1932
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 1931 4983
imp 4984 89
imp 4977 4985
imp 1939 4986
+ 4938 112
* 4712 4988
* 642 771
s 4990
= 169 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 17
= 817 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
* 4991 1
= 5005 5
imp 5006 89
all 5007
imp 5008 89
+ 817 5
= 5010 4997
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 4995 5015
imp 5016 89
imp 5009 5017
imp 5004 5018
all 5019
= 169 819
imp 5021 89
all 5022
imp 5023 89
+ 825 17
= 824 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
* 819 1
= 5033 5
imp 5034 89
all 5035
imp 5036 89
+ 824 5
= 5038 5025
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5024 5043
imp 5044 89
imp 5037 5045
imp 5032 5046
all 5047
all 5048
= 1170 246
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 243 5054
imp 5055 89
+ 1170 5
= 5057 246
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 243 5062
imp 5063 89
imp 557 5064
imp 5056 5065
all 5066
all 5067
all 5068
spec 571 254 1046
spec 5069 244 5070
spec 5049 5 5071
spec 5020 1 5072
spec 4987 4989 5073
mp 609 5074 1046
= 4012 4774
imp 5076 89
all 5077
imp 5078 89
* 878 261
s 5080
* 5081 127
s 5082
= 4973 5083
imp 5084 89
all 5085
imp 5086 89
* 5083 5
= 4973 5088
imp 5089 89
all 5090
imp 5091 89
imp 5087 5092
= 5005 17
imp 5094 89
all 5095
imp 5096 89
= 5005 69
imp 5098 89
all 5099
imp 5100 89
imp 5097 5101
all 5102
spec 403 4709 1046
spec 5103 4712 5104
spec 5093 4988 5105
* 6 261
s 5107
* 5108 1
= 5109 5083
imp 5110 89
all 5111
imp 5112 89
imp 816 5113
spec 5114 5 1046
mp 594 5115 1046
mp 5079 5106 5116
mp 4972 5075 5117
intro 5118
intro 5119
gen 5120
gen 5121
mp 4789 4968 5122
intro 5123
mp 4792 4798 5124
intro 5125
mp 4760 1046 5126
intro 5127
gen 5128
mp 4720 4743 5129
intro 5130
dne 5131
intro 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
gen 5138
mp 633 4703 5139
intro 5140
mp 243 1046 1046
intro 5142
intro 5143
mp 252 1046 5144
intro 5145
dne 5146
mp 243 1046 5147
mp 250 1046 1046
intro 5149
intro 5150
mp 252 1046 5151
intro 5152
dne 5153
+ 254 17
= 5155 2082
imp 5156 89
all 5157
imp 5158 89
= 3950 17
imp 5160 89
all 5161
+ 261 112
+ 1352 127
= 5163 5164
imp 5165 89
all 5166
imp 5167 89
* 8 1244
+ 5169 112
= 5155 5170
spec 5166 8 1046
* 18 1347
+ 5173 127
= 3040 5174
* 5 1244
+ 5176 112
refl 254
law 5178
subst 1884 254 5177 1046 5179
* 17 1347
+ 5181 127
+ 5182 1
= 5183 5174
= 1 112
* 1347 5
= 1 5186
refl 3950
law 5188
subst 5187 3950 17 1046 5189
refl 17
law 5191
subst 5185 17 3950 5190 5192
+ 5182 5186
= 5194 1
* 127 244
* 1 5196
* 1 244
* 5 5196
* 5 244
+ 5200 112
+ 5199 5201
+ 5 5202
+ 5198 5203
+ 5197 5204
+ 1 5205
= 1 5174
= 5174 1
+ 5199 5200
+ 5 5209
+ 5198 5210
+ 5197 5211
+ 1 5212
+ 5213 112
* 244 254
* 5 5215
* 5 254
* 17 5215
* 17 254
+ 5218 5219
+ 17 5220
+ 5217 5221
+ 5216 5222
+ 5 5223
+ 5224 127
= 5225 1
+ 5212 112
+ 1 5227
+ 5223 127
+ 5 5229
= 5230 8
= 5229 1
+ 5211 112
+ 5197 5233
+ 5222 127
+ 5216 5235
+ 5216 1
= 5236 5237
= 5235 1
+ 5210 112
+ 5198 5240
+ 5221 127
+ 5217 5242
+ 5217 1
= 5243 5244
= 5242 1
+ 5209 112
+ 5 5247
+ 5220 127
+ 17 5249
= 5250 25
+ 5220 1
+ 5219 1
+ 5218 5253
= 5252 5254
* 254 261
* 112 5256
+ 5257 5
+ 5258 1
+ 5257 8
= 5259 5260
all 5261
spec 23 5199 1046
spec 5262 5200 5263
spec 5255 112 5264
refl 5248
law 5266
subst 5251 5247 5202 5265 5267
+ 5221 1
+ 17 5252
= 5269 5270
+ 112 8
= 159 5272
all 5273
spec 23 5 1046
spec 5274 5209 5275
spec 5271 112 5276
subst 5246 5248 5203 5268 5277
refl 5241
law 5279
subst 5245 5240 5203 5278 5280
+ 5222 1
+ 5217 5269
= 5282 5283
* 17 261
+ 5285 5
+ 5286 1
+ 5285 8
= 5287 5288
all 5289
spec 23 5198 1046
spec 5290 5210 5291
spec 5284 112 5292
subst 5239 5241 5204 5281 5293
refl 5234
law 5295
subst 5238 5233 5204 5294 5296
+ 5223 1
+ 5216 5282
= 5298 5299
* 17 5256
+ 5301 5
+ 5302 1
+ 5301 8
= 5303 5304
all 5305
spec 23 5197 1046
spec 5306 5211 5307
spec 5300 112 5308
subst 5232 5234 5205 5297 5309
refl 5228
law 5311
subst 5231 5227 5205 5310 5312
+ 5224 1
+ 5 5298
= 5314 5315
spec 23 1 1046
spec 22 5212 5317
spec 5316 112 5318
subst 5226 5228 5206 5313 5319
= 5174 4109
= 5173 1
+ 5196 244
+ 51 5323
* 13 5324
+ 5 17
+ 5215 254
+ 51 5327
* 5326 5328
= 5329 1
+ 5197 5198
+ 1 5331
+ 5332 5210
+ 5216 5217
+ 5 5334
+ 5335 5221
= 5336 1
+ 5331 5210
+ 1 5338
+ 5334 5221
+ 5 5340
= 5341 8
+ 5334 1
+ 5216 5244
= 5343 5344
spec 5306 5198 5307
spec 5345 5210 5346
refl 5339
law 5348
subst 5342 5338 5212 5347 5349
+ 5335 1
+ 5 5343
= 5351 5352
spec 22 5331 5317
spec 5353 5210 5354
subst 5337 5339 5213 5350 5355
* 1 5324
* 5 5324
+ 5357 5358
* 5 5328
* 17 5328
+ 5360 5361
= 5362 1
+ 5332 5358
+ 5335 5361
= 5365 5351
= 5361 1
* 5 51
* 5 5323
+ 5368 5369
* 17 51
* 17 5327
+ 5371 5372
= 5373 1
+ 5 5369
+ 17 5372
= 5376 25
+ 5215 1
* 17 5378
+ 5218 70
= 5379 5380
* 112 8
+ 148 392
= 5382 5383
all 5384
spec 74 5 1046
spec 5385 5196 5386
spec 5381 244 5387
refl 5375
law 5389
subst 5377 5369 5209 5388 5390
+ 1 5372
= 5373 5392
spec 53 5 1046
refl 5370
law 5395
subst 5393 5368 5 5394 5396
subst 5374 5375 5210 5391 5397
* 17 317
+ 5371 70
= 5399 5400
spec 5385 51 5386
spec 5401 5323 5402
subst 5367 5370 5210 5398 5403
refl 5364
law 5405
subst 5366 5358 5210 5404 5406
+ 1 5361
= 5362 5408
= 5360 1
* 1 5323
+ 52 5411
* 5 5327
+ 5368 5413
= 5414 1
+ 1 5411
+ 5 5413
= 5417 8
* 5 5378
+ 5216 59
= 5419 5420
spec 74 1 1046
spec 73 5196 5422
spec 5421 244 5423
refl 5416
law 5425
subst 5418 5411 5331 5424 5426
+ 1 5413
= 5414 5428
spec 53 1 1046
refl 5412
law 5431
subst 5429 52 1 5430 5432
subst 5415 5416 5332 5427 5433
* 5 317
+ 5368 59
= 5435 5436
spec 73 51 5422
spec 5437 5323 5438
subst 5410 5412 5332 5434 5439
refl 5359
law 5441
subst 5409 5357 5332 5440 5442
subst 5363 5364 5333 5407 5443
* 5326 1
+ 59 70
= 5445 5446
spec 80 1 1046
spec 79 5 5448
spec 5447 5324 5449
subst 5330 5359 5333 5444 5450
subst 5330 5333 5213 5356 5451
* 13 1244
* 5326 1347
= 5454 5445
= 1347 1
+ 5323 51
+ 5327 51
= 5458 1
+ 51 244
+ 5196 5460
+ 5215 317
+ 51 5378
= 5462 5463
+ 5256 8
+ 5256 1
+ 5 5466
= 5465 5467
all 5468
spec 34 5196 1046
spec 5469 51 5470
spec 5464 244 5471
+ 244 51
+ 5196 5473
+ 254 51
+ 5215 5475
= 5476 5378
+ 1 254
= 2757 5478
spec 15 244 1046
spec 5479 51 5480
refl 5474
law 5482
subst 5477 5473 5460 5481 5483
+ 5327 1
+ 5215 2757
= 5485 5486
+ 5256 5
+ 5488 1
= 5489 5465
all 5490
spec 23 5196 1046
spec 5491 244 5492
spec 5487 51 5493
subst 5459 5474 5461 5484 5494
subst 5459 5461 5324 5472 5495
s 5323
= 1 5458
+ 5323 0
s 5499
+ 5327 0
s 5501
= 5502 193
add0 5323
law 5504
refl 5500
law 5506
subst 5503 5499 5323 5505 5507
addS 5323 0
law 5509
subst 5459 5500 5497 5508 5510
refl 5457
law 5512
subst 5498 5457 5497 5511 5513
= 1347 193
= 1346 1
+ 51 127
* 5517 244
* 5460 254
= 5519 1
+ 244 5196
spec 5479 5196 5480
+ 4840 5196
* 51 254
+ 5524 5215
+ 1 5215
= 5525 5526
spec 56 244 1046
refl 5523
law 5529
subst 5527 4840 244 5528 5530
* 5460 1
* 244 1
+ 55 5533
= 5532 5534
+ 51 5
* 5536 1
+ 55 59
= 5537 5538
all 5539
spec 80 51 1046
spec 5540 127 5541
spec 5535 244 5542
subst 5520 5523 5521 5531 5543
subst 5520 5521 5323 5522 5544
* 1 254
= 1346 5546
= 644 1
+ 127 51
= 2745 4113
spec 15 127 1046
spec 5550 51 5551
= 1 5473
= 5473 1
+ 127 0
s 5555
+ 244 0
s 5557
= 5558 193
add0 127
law 5560
refl 5556
law 5562
subst 5559 5555 127 5561 5563
addS 127 0
law 5565
subst 5554 5556 642 5564 5566
refl 5549
law 5568
subst 5553 5549 642 5567 5569
subst 5548 5549 5517 5552 5570
refl 1243
law 5572
subst 5547 642 5517 5571 5573
subst 5516 5518 5323 5545 5574
refl 1244
law 5576
subst 5515 1243 5323 5575 5577
subst 5456 5497 5457 5514 5578
subst 5456 5457 5324 5496 5579
refl 5453
law 5581
subst 5455 1244 5324 5580 5582
= 5173 1352
spec 4685 1 4686
refl 5169
law 5586
subst 5584 8 13 5585 5587
subst 5322 5453 5325 5583 5588
subst 5322 5325 5213 5452 5589
refl 5170
law 5591
subst 5321 5169 5213 5590 5592
subst 5208 5214 5206 5320 5593
subst 5207 5170 5206 5594 5592
+ 5203 5332
+ 5219 127
+ 5218 5597
+ 17 5598
+ 5599 5335
= 5600 1
+ 5198 5202
+ 5197 5602
+ 1 5603
+ 5 5604
+ 5217 5598
+ 5216 5606
+ 5 5607
+ 17 5608
= 5609 1
+ 5 5603
+ 1 5611
+ 17 5607
+ 5 5613
= 5614 8
= 5613 1
+ 5 5602
+ 5197 5617
+ 17 5606
+ 5216 5619
= 5620 5237
+ 17 5244
+ 5217 25
= 5622 5623
+ 5 113
= 5272 5625
all 5626
spec 34 5 1046
spec 5627 5198 5628
spec 5624 5202 5629
refl 5618
law 5631
subst 5621 5617 5204 5630 5632
+ 17 5237
+ 5216 25
= 5634 5635
spec 5627 5197 5628
spec 5636 5602 5637
subst 5616 5618 5205 5633 5638
refl 5612
law 5640
subst 5615 5611 5205 5639 5641
spec 5627 1 5628
spec 32 5603 5643
subst 5610 5612 5206 5642 5644
+ 5202 5332
+ 5 5646
+ 5598 5335
+ 17 5648
= 5649 25
= 5648 1
+ 5198 5201
+ 5197 5652
+ 1 5653
+ 5199 5654
+ 5217 5597
+ 5216 5656
+ 5 5657
+ 5218 5658
= 5659 1
+ 5199 5653
+ 1 5661
+ 5218 5657
+ 5 5663
= 5664 8
= 5663 1
+ 5199 5652
+ 5197 5667
+ 5218 5656
+ 5216 5669
= 5670 5237
+ 5218 5244
+ 5218 1
+ 5217 5673
= 5672 5674
+ 5257 1
+ 5 5676
= 5260 5677
all 5678
spec 34 5199 1046
spec 5679 5198 5680
spec 5675 5201 5681
refl 5668
law 5683
subst 5671 5667 5602 5682 5684
+ 5218 5237
+ 5216 5673
= 5686 5687
spec 5679 5197 5680
spec 5688 5652 5689
subst 5666 5668 5603 5685 5690
refl 5662
law 5692
subst 5665 5661 5603 5691 5693
+ 5218 8
+ 5 5673
= 5695 5696
spec 5679 1 5680
spec 5697 5653 5698
subst 5660 5662 5604 5694 5699
+ 5201 5332
+ 5199 5701
+ 5597 5335
+ 5218 5703
= 5704 5673
= 5703 1
+ 5198 112
+ 5197 5707
+ 1 5708
+ 5200 5709
+ 5217 127
+ 5216 5711
+ 5 5712
+ 5219 5713
= 5714 1
+ 5200 5708
+ 1 5716
+ 5219 5712
+ 5 5718
= 5719 8
= 5718 1
+ 5200 5707
+ 5197 5722
+ 5219 5711
+ 5216 5724
= 5725 5237
+ 5219 5244
+ 5217 5253
= 5727 5728
* 112 261
+ 5730 8
+ 5730 1
+ 5 5732
= 5731 5733
all 5734
spec 34 5200 1046
spec 5735 5198 5736
spec 5729 112 5737
refl 5723
law 5739
subst 5726 5722 5652 5738 5740
+ 5219 5237
+ 5216 5253
= 5742 5743
spec 5735 5197 5736
spec 5744 5707 5745
subst 5721 5723 5653 5741 5746
refl 5717
law 5748
subst 5720 5716 5653 5747 5749
+ 5219 8
+ 5 5253
= 5751 5752
spec 5735 1 5736
spec 5753 5708 5754
subst 5715 5717 5654 5750 5755
+ 112 5332
+ 5200 5757
+ 127 5335
+ 5219 5759
= 5760 5253
= 5759 1
+ 112 5331
+ 1 5763
+ 127 5334
+ 5 5765
= 5766 8
= 5765 1
+ 112 5198
+ 5197 5769
+ 127 5217
+ 5216 5771
= 5772 5237
= 128 4109
spec 15 112 1046
spec 5774 5198 5775
refl 5770
law 5777
subst 5773 5769 5707 5776 5778
+ 127 5237
+ 5216 128
= 5780 5781
+ 244 8
+ 5 2745
= 5783 5784
all 5785
spec 34 112 1046
spec 5786 5197 5787
spec 5782 5198 5788
subst 5768 5770 5708 5779 5789
refl 5764
law 5791
subst 5767 5763 5708 5790 5792
+ 127 8
+ 5 128
= 5794 5795
spec 5786 1 5787
spec 5796 5331 5797
subst 5762 5764 5709 5793 5798
refl 5758
law 5800
subst 5761 5757 5709 5799 5801
+ 5597 1
+ 5219 128
= 5803 5804
+ 5730 5
+ 5806 1
= 5807 5731
all 5808
spec 23 5200 1046
spec 5809 112 5810
spec 5805 5332 5811
subst 5706 5758 5710 5802 5812
subst 5706 5710 5654 5756 5813
refl 5702
law 5815
subst 5705 5701 5654 5814 5816
+ 5598 1
+ 5218 5803
= 5818 5819
spec 5262 5201 5263
spec 5820 5332 5821
subst 5651 5702 5655 5817 5822
subst 5651 5655 5604 5700 5823
refl 5647
law 5825
subst 5650 5646 5604 5824 5826
+ 5599 1
+ 17 5818
= 5828 5829
spec 5274 5202 5275
spec 5830 5332 5831
subst 5601 5647 5605 5827 5832
subst 5601 5605 5206 5645 5833
+ 5203 3950
+ 5599 5186
= 5836 5828
= 5186 1
* 5324 1
* 5328 5
= 5840 1
* 5323 1
+ 55 5842
* 5327 5
+ 218 5844
= 5845 1
+ 1 5842
+ 5 5844
= 5848 8
= 5844 1
* 5196 1
+ 5851 5533
* 5215 5
* 254 5
+ 5853 5854
= 5855 1
+ 5197 5533
+ 5216 5854
= 5858 5237
* 254 1
= 5860 5546
spec 66 244 1046
spec 5861 1 5862
refl 5857
law 5864
subst 5859 5533 5198 5863 5865
+ 1 5854
= 5855 5867
= 5853 1
* 127 5198
* 244 5217
= 5871 1
* 1 127
* 5873 244
* 5200 1
* 5 5533
= 5875 5876
spec 86 1 1046
spec 85 127 5878
spec 5877 244 5879
* 127 1
* 5881 244
* 244 5
* 5883 254
= 5884 5546
= 5533 5198
spec 66 127 1046
spec 5886 1 5887
refl 5882
law 5889
subst 5885 5881 5873 5888 5890
= 1 5884
* 5883 1
* 244 59
= 5893 5894
* 5854 1
* 254 59
= 5896 5897
all 5898
spec 86 127 1046
spec 5899 1 5900
spec 5895 244 5901
subst 5892 5882 5870 5902 5890
subst 5872 5882 5874 5891 5903
subst 5872 5874 5197 5880 5904
* 127 5533
* 244 5854
= 5907 5533
refl 5906
law 5909
subst 5908 5533 5198 5863 5910
* 5215 1
* 244 5860
= 5912 5913
spec 5899 244 5900
spec 5914 1 5915
subst 5869 5906 5870 5911 5916
subst 5869 5870 5197 5905 5917
refl 5852
law 5919
subst 5868 5851 5197 5918 5920
subst 5856 5857 5331 5866 5921
* 5327 1
+ 5912 5860
= 5923 5924
* 5488 1
* 5256 1
+ 5927 59
= 5926 5928
all 5929
spec 80 5196 1046
spec 5930 244 5931
spec 5925 1 5932
subst 5850 5852 5331 5922 5933
refl 5847
law 5935
subst 5849 5842 5331 5934 5936
+ 1 5844
= 5845 5938
spec 56 1 1046
refl 5843
law 5941
subst 5939 55 1 5940 5942
subst 5846 5847 5332 5937 5943
* 5328 1
+ 55 5923
= 5945 5946
spec 5540 5323 5541
spec 5947 1 5948
subst 5841 5843 5332 5944 5949
= 5186 64
subst 5951 1244 5324 5580 5189
subst 5838 5839 5332 5950 5952
refl 5835
law 5954
subst 5837 3950 5332 5953 5955
+ 1 5186
= 5194 5957
= 5182 1
= 5182 4109
= 5181 1
= 5181 70
refl 5176
law 5963
subst 5962 1244 5324 5580 5964
subst 5961 5358 5210 5404 5965
refl 5177
law 5967
subst 5960 5176 5210 5966 5968
subst 5959 5240 5203 5278 5969
+ 5177 3950
refl 5971
law 5972
subst 5958 5177 5203 5970 5973
subst 5195 5835 5596 5956 5974
subst 5195 5596 5206 5834 5975
subst 5195 5206 5170 5595 5976
subst 5184 3950 17 5193 5977
subst 5175 5177 254 5180 5978
mp 5171 5172 5979
intro 5980
mp 5168 1046 5981
intro 5982
gen 5983
mp 5162 1046 5984
intro 5985
dne 5986
mp 5159 1046 5987
intro 5988
gen 5989
mp 249 5154 5990
intro 5991
dne 5992
mp 562 5148 5993
intro 5994
intro 5995
intro 5996
gen 5997
gen 5998
gen 5999
gen 6000
gen 6001
mp 572 5141 6002
intro 6003
+ 859 17
* 747 6005
+ 112 6006
= 6007 1
* 5 112
* 1 6009
* 17 112
* 1 6011
* 112 112
* 17 6013
* 1 6014
+ 17 6011
+ 5 6016
+ 6015 6017
+ 6012 6018
+ 6010 6019
+ 64 6020
* 5 6005
+ 6022 112
* 6023 642
+ 6024 17
= 1 6025
= 6025 1
+ 6015 6016
+ 6012 6028
+ 6010 6029
+ 64 6030
+ 6031 5
* 5 17
* 17 127
* 5 6034
* 112 127
* 5 6036
* 127 127
* 112 6038
* 5 6039
+ 112 6036
+ 6040 6041
+ 6037 6042
+ 6035 6043
+ 6033 6044
+ 6045 17
= 6046 1
+ 6030 5
+ 64 6048
+ 6044 17
+ 6033 6050
+ 6033 1
= 6051 6052
= 6050 1
+ 6029 5
+ 6010 6055
+ 6043 17
+ 6035 6057
+ 6035 1
= 6058 6059
= 6057 1
+ 6028 5
+ 6012 6062
+ 6042 17
+ 6037 6064
+ 6037 1
= 6065 6066
= 6064 1
+ 6016 5
+ 6015 6069
+ 6041 17
+ 6040 6071
+ 6040 1
= 6072 6073
= 6071 1
+ 5 6011
+ 17 6076
+ 112 25
+ 17 113
= 6078 6079
all 5796
spec 34 17 1046
spec 6081 5 6082
spec 6080 6011 6083
+ 6011 5
+ 17 6085
+ 6036 17
+ 112 6087
= 6088 113
+ 6036 1
+ 1 6036
= 6090 6091
spec 15 6011 1046
spec 6092 5 6093
refl 6086
law 6095
subst 6089 6085 6076 6094 6096
+ 6041 1
+ 112 6090
= 6098 6099
+ 2850 1
= 6101 5794
all 6102
spec 23 17 1046
spec 6103 6011 6104
spec 6100 5 6105
subst 6075 6086 6077 6097 6106
subst 6075 6077 6017 6084 6107
refl 6070
law 6109
subst 6074 6069 6017 6108 6110
+ 6042 1
+ 6040 6098
= 6112 6113
* 244 244
* 127 6115
* 17 6116
+ 6117 5
+ 6118 1
+ 6117 8
= 6119 6120
all 6121
spec 23 6015 1046
spec 6122 6016 6123
spec 6114 5 6124
subst 6068 6070 6018 6111 6125
refl 6063
law 6127
subst 6067 6062 6018 6126 6128
+ 6043 1
+ 6037 6112
= 6130 6131
* 17 5196
+ 6133 5
+ 6134 1
+ 6133 8
= 6135 6136
all 6137
spec 23 6012 1046
spec 6138 6028 6139
spec 6132 5 6140
subst 6061 6063 6019 6129 6141
refl 6056
law 6143
subst 6060 6055 6019 6142 6144
+ 6044 1
+ 6035 6130
= 6146 6147
* 112 244
* 17 6149
+ 6150 5
+ 6151 1
+ 6150 8
= 6152 6153
all 6154
spec 23 6010 1046
spec 6155 6029 6156
spec 6148 5 6157
subst 6054 6056 6020 6145 6158
refl 6049
law 6160
subst 6053 6048 6020 6159 6161
+ 6045 1
+ 6033 6146
= 6163 6164
+ 6085 1
+ 6011 8
= 6166 6167
all 6168
spec 23 64 1046
spec 6169 6030 6170
spec 6165 5 6171
subst 6047 6049 6021 6162 6172
= 6025 42
= 6024 1
+ 6012 17
+ 64 6176
+ 51 112
* 6177 6178
+ 6037 112
+ 6033 6180
* 6181 5517
= 6182 1
+ 64 6010
+ 6184 6029
+ 6033 6035
+ 6186 1
+ 6033 6059
= 6187 6188
spec 6169 6010 6170
spec 6189 6029 6190
* 64 6178
* 6176 6178
+ 6192 6193
* 6033 5517
* 6180 5517
+ 6195 6196
= 6197 1
+ 6184 6193
+ 6186 6196
= 6200 6187
= 6196 1
+ 6012 6015
+ 6203 6016
+ 6037 6040
+ 6205 1
+ 6037 6073
= 6206 6207
spec 6138 6015 6139
spec 6208 6016 6209
* 6012 6178
* 17 6178
+ 6211 6212
* 6037 5517
* 112 5517
+ 6214 6215
= 6216 1
+ 6203 6212
+ 6205 6215
= 6219 6206
= 6215 1
+ 5371 6011
* 112 51
+ 6223 6036
= 6224 6091
spec 53 17 1046
refl 6222
law 6227
subst 6225 5371 17 6226 6228
* 112 317
+ 6223 392
= 6230 6231
* 127 8
* 127 5
+ 6234 5881
= 6233 6235
all 6236
spec 74 17 1046
spec 6237 51 6238
spec 6232 112 6239
subst 6221 6222 6016 6229 6240
refl 6218
law 6242
subst 6220 6212 6016 6241 6243
+ 1 6215
= 6216 6245
= 6214 1
* 6012 51
* 6012 112
+ 6248 6249
* 6037 51
* 6037 127
+ 6251 6252
= 6253 1
+ 6012 6249
+ 6037 6252
= 6256 6066
= 6252 1
* 6011 112
* 1 6259
* 6036 127
* 5 6261
= 6262 59
* 6036 1
* 112 5881
= 6264 6265
* 6234 1
* 127 59
= 6267 6268
all 6269
spec 86 17 1046
spec 6270 112 6271
spec 6266 112 6272
refl 6260
law 6274
subst 6263 6259 6014 6273 6275
* 6037 1
* 5 6264
= 6277 6278
spec 85 6011 5878
spec 6279 112 6280
subst 6258 6260 6015 6276 6281
refl 6255
law 6283
subst 6257 6249 6015 6282 6284
+ 1 6252
= 6253 6286
spec 53 6012 1046
refl 6250
law 6289
subst 6287 6248 6012 6288 6290
subst 6254 6255 6203 6285 6291
* 6037 317
+ 6251 6277
= 6293 6294
* 6133 8
* 6133 5
* 6133 1
+ 6297 6298
= 6296 6299
all 6300
spec 74 6012 1046
spec 6301 51 6302
spec 6295 112 6303
subst 6247 6250 6203 6292 6304
refl 6213
law 6306
subst 6246 6211 6203 6305 6307
subst 6217 6218 6204 6244 6308
* 6180 1
+ 6277 392
= 6310 6311
* 6134 1
+ 6298 59
= 6313 6314
all 6315
spec 80 6012 1046
spec 6316 17 6317
spec 6312 6178 6318
subst 6202 6213 6204 6309 6319
subst 6202 6204 6029 6210 6320
refl 6199
law 6322
subst 6201 6193 6029 6321 6323
+ 1 6196
= 6197 6325
= 6195 1
* 64 51
* 64 112
+ 6328 6329
* 6033 51
* 6033 127
+ 6331 6332
= 6333 1
+ 64 6329
+ 6033 6332
= 6336 6052
* 6033 1
* 5 70
= 6338 6339
spec 85 5 5878
spec 6340 112 6341
refl 6335
law 6343
subst 6337 6329 6010 6342 6344
+ 1 6332
= 6333 6346
spec 53 64 1046
refl 6330
law 6349
subst 6347 6328 64 6348 6350
subst 6334 6335 6184 6345 6351
* 6033 317
+ 6331 6338
= 6353 6354
* 6011 8
* 6011 5
* 6011 1
+ 6357 6358
= 6356 6359
all 6360
spec 74 64 1046
spec 6361 51 6362
spec 6355 112 6363
subst 6327 6330 6184 6352 6364
refl 6194
law 6366
subst 6326 6192 6184 6365 6367
subst 6198 6199 6185 6324 6368
* 6181 1
+ 6338 6310
= 6370 6371
* 6085 1
+ 6358 59
= 6373 6374
all 6375
spec 80 64 1046
spec 6376 6176 6377
spec 6372 6178 6378
subst 6183 6194 6185 6369 6379
subst 6183 6185 6031 6191 6380
* 6177 237
* 6181 642
= 6383 6370
= 642 1
+ 112 51
spec 5774 51 5775
= 1 5549
= 5549 1
+ 112 0
s 6390
= 5556 193
add0 112
law 6393
refl 6391
law 6395
subst 6392 6390 112 6394 6396
addS 112 0
law 6398
subst 6389 6391 237 6397 6399
refl 6386
law 6401
subst 6388 6386 237 6400 6402
subst 6385 6386 6178 6387 6403
refl 6382
law 6405
subst 6384 237 6178 6404 6406
* 1 642
= 6024 6408
= 6023 1
+ 64 6012
+ 6411 17
+ 6033 6037
+ 6413 1
+ 6033 6066
= 6414 6415
spec 6169 6012 6170
spec 6416 17 6417
= 6023 3040
= 6022 1
* 1 6076
* 5 25
+ 6033 59
= 6422 6423
spec 73 5 5422
spec 6424 6011 6425
= 6022 59
= 6005 1
= 6005 42
= 5881 5873
spec 66 112 1046
spec 6430 17 6431
refl 541
law 6433
subst 6429 448 6011 6432 6434
subst 6428 6085 6076 6094 6435
refl 544
law 6437
subst 6427 541 6076 6436 6438
subst 6420 6421 6411 6426 6439
refl 545
law 6441
subst 6419 544 6411 6440 6442
subst 6410 6412 6177 6418 6443
refl 546
law 6445
subst 6409 545 6177 6444 6446
subst 6175 6382 6179 6407 6447
subst 6175 6179 6031 6381 6448
refl 547
law 6450
subst 6174 546 6031 6449 6451
subst 6027 6032 6021 6173 6452
subst 6026 547 6021 6453 6451
+ 6015 6076
+ 6012 6455
+ 6010 6456
+ 64 6457
+ 17 6458
+ 17 6036
+ 6040 6460
+ 6037 6461
+ 6035 6462
+ 6033 6463
+ 112 6464
= 6465 1
+ 17 6457
+ 64 6467
+ 112 6463
+ 6033 6469
= 6470 6052
= 6469 1
+ 17 6456
+ 6010 6473
+ 112 6462
+ 6035 6475
= 6476 6059
= 6475 1
+ 17 6455
+ 6012 6479
+ 112 6461
+ 6037 6481
= 6482 6066
= 6481 1
+ 6015 6077
+ 112 6460
+ 6040 6486
= 6487 6073
refl 6485
law 6489
subst 6488 6077 6017 6084 6490
+ 112 6073
+ 6040 113
= 6492 6493
spec 6081 6015 6082
spec 6494 6076 6495
subst 6484 6485 6018 6491 6496
refl 6480
law 6498
subst 6483 6479 6018 6497 6499
+ 112 6066
+ 6037 113
= 6501 6502
spec 6081 6012 6082
spec 6503 6455 6504
subst 6478 6480 6019 6500 6505
refl 6474
law 6507
subst 6477 6473 6019 6506 6508
+ 112 6059
+ 6035 113
= 6510 6511
spec 6081 6010 6082
spec 6512 6456 6513
subst 6472 6474 6020 6509 6514
refl 6468
law 6516
subst 6471 6467 6020 6515 6517
+ 112 6052
+ 6033 113
= 6519 6520
spec 6081 64 6082
spec 6521 6457 6522
subst 6466 6468 6021 6518 6523
= 6007 113
= 6006 1
* 1 112
+ 1 6527
+ 51 6528
* 6529 6076
* 5 127
+ 5 6531
+ 51 6532
* 6533 6460
= 6534 1
+ 6010 6203
+ 64 6536
+ 6076 6537
+ 6035 6205
+ 6033 6539
+ 6460 6540
= 6541 1
+ 6015 6011
+ 6012 6543
+ 6010 6544
+ 64 6545
+ 5 6546
+ 6040 6036
+ 6037 6548
+ 6035 6549
+ 6033 6550
+ 17 6551
= 6552 1
+ 5 6545
+ 64 6554
+ 17 6550
+ 6033 6556
= 6557 6052
= 6556 1
+ 5 6544
+ 6010 6560
+ 17 6549
+ 6035 6562
= 6563 6059
= 6562 1
+ 5 6543
+ 6012 6566
+ 17 6548
+ 6037 6568
= 6569 6066
+ 17 6073
+ 6040 25
= 6571 6572
spec 5627 6015 5628
spec 6573 6011 6574
refl 6567
law 6576
subst 6570 6566 6455 6575 6577
+ 17 6066
+ 6037 25
= 6579 6580
spec 5627 6012 5628
spec 6581 6543 6582
subst 6565 6567 6456 6578 6583
refl 6561
law 6585
subst 6564 6560 6456 6584 6586
+ 17 6059
+ 6035 25
= 6588 6589
spec 5627 6010 5628
spec 6590 6544 6591
subst 6559 6561 6457 6587 6592
refl 6555
law 6594
subst 6558 6554 6457 6593 6595
+ 17 6052
+ 6033 25
= 6597 6598
spec 5627 64 5628
spec 6599 6545 6600
subst 6553 6555 6458 6596 6601
+ 6011 6537
+ 5 6603
+ 6036 6540
+ 17 6605
= 6606 25
= 6605 1
+ 6011 6536
+ 64 6609
+ 6036 6539
+ 6033 6611
= 6612 6052
= 6611 1
+ 6011 6203
+ 6010 6615
+ 6036 6205
+ 6035 6617
= 6618 6059
= 6617 1
+ 6011 6015
+ 6012 6621
+ 6036 6040
+ 6037 6623
= 6624 6066
spec 6092 6015 6093
refl 6622
law 6627
subst 6625 6621 6543 6626 6628
+ 6036 6066
+ 6037 6090
= 6630 6631
+ 5196 8
+ 5196 1
+ 5 6634
= 6633 6635
all 6636
spec 34 6011 1046
spec 6637 6012 6638
spec 6632 6015 6639
subst 6620 6622 6544 6629 6640
refl 6616
law 6642
subst 6619 6615 6544 6641 6643
+ 6036 6059
+ 6035 6090
= 6645 6646
spec 6637 6010 6638
spec 6647 6203 6648
subst 6614 6616 6545 6644 6649
refl 6610
law 6651
subst 6613 6609 6545 6650 6652
+ 6036 6052
+ 6033 6090
= 6654 6655
spec 6637 64 6638
spec 6656 6536 6657
subst 6608 6610 6546 6653 6658
refl 6604
law 6660
subst 6607 6603 6546 6659 6661
+ 6460 1
+ 17 6090
= 6663 6664
spec 5274 6011 5275
spec 6665 6537 6666
subst 6542 6604 6547 6662 6667
subst 6542 6547 6458 6602 6668
* 51 6076
* 6528 6076
+ 6670 6671
* 51 6460
* 6532 6460
+ 6673 6674
= 6675 1
+ 6076 6671
+ 6460 6674
= 6678 6663
= 6674 1
+ 6010 6015
+ 6411 6681
+ 6035 6040
+ 6413 6683
= 6684 1
+ 6012 6681
+ 64 6686
+ 6037 6683
+ 6033 6688
= 6689 6052
+ 6037 6059
+ 6035 6066
= 6691 6692
+ 6133 1
+ 5 6694
= 6136 6695
all 6696
spec 34 6012 1046
spec 6697 6010 6698
spec 6693 6015 6699
refl 6687
law 6701
subst 6690 6686 6536 6700 6702
spec 6416 6681 6417
subst 6685 6687 6537 6703 6704
* 6527 6076
+ 6421 6706
* 5 6460
* 6531 6460
+ 6708 6709
= 6710 1
+ 6411 6706
+ 6413 6709
= 6713 6414
= 6709 1
* 6527 5
* 6527 6011
+ 6716 6717
* 6531 17
* 6531 6036
+ 6719 6720
= 6721 1
+ 6010 6717
+ 6035 6720
= 6724 6059
= 6720 1
* 112 6011
* 1 6727
* 127 6036
* 5 6729
= 6730 59
= 6729 1
* 448 112
* 859 127
= 6734 5873
refl 6733
law 6736
subst 6735 448 6011 6432 6737
= 1 6734
* 859 1
* 127 392
= 6740 6741
all 5895
spec 86 112 1046
spec 6743 17 6744
spec 6742 112 6745
subst 6739 6733 6727 6746 6737
subst 6732 6733 6259 6738 6747
subst 6732 6259 6014 6273 6748
refl 6728
law 6750
subst 6731 6727 6014 6749 6751
* 6531 1
* 5 5881
= 6753 6754
spec 85 112 5878
spec 6755 6011 6756
subst 6726 6728 6015 6752 6757
refl 6723
law 6759
subst 6725 6717 6015 6758 6760
+ 1 6720
= 6721 6762
= 6719 1
* 1 148
* 5 146
= 6766 59
spec 6430 5 6431
refl 6765
law 6769
subst 6767 148 6009 6768 6770
spec 6755 5 6756
subst 6764 6765 6010 6771 6772
refl 6718
law 6774
subst 6763 6716 6010 6773 6775
subst 6722 6723 6681 6761 6776
* 6531 25
+ 6719 6753
= 6778 6779
* 17 244
* 6781 8
* 6781 5
* 6781 1
+ 6783 6784
= 6782 6785
all 6786
spec 74 6527 1046
spec 6787 5 6788
spec 6780 6011 6789
subst 6715 6718 6681 6777 6790
refl 6712
law 6792
subst 6714 6706 6681 6791 6793
+ 1 6709
= 6710 6795
refl 6707
law 6797
subst 6796 6421 6411 6426 6798
subst 6711 6712 6682 6794 6799
* 6532 1
+ 59 6753
= 6801 6802
spec 79 6527 5448
spec 6803 6076 6804
subst 6680 6707 6682 6800 6805
subst 6680 6682 6537 6705 6806
refl 6677
law 6808
subst 6679 6671 6537 6807 6809
+ 1 6674
= 6675 6811
= 6673 1
* 51 6011
+ 218 6814
* 51 6036
+ 1860 6816
= 6817 1
+ 5 6814
+ 17 6816
= 6820 25
spec 56 6011 1046
refl 6819
law 6823
subst 6821 6814 6011 6822 6824
+ 1 6816
= 6817 6826
spec 56 5 1046
refl 6815
law 6829
subst 6827 218 5 6828 6830
subst 6818 6819 6076 6825 6831
* 51 25
+ 1860 55
= 6833 6834
* 51 8
+ 218 55
= 6836 6837
all 6838
spec 74 51 1046
spec 6839 5 6840
spec 6835 6011 6841
subst 6813 6815 6076 6832 6842
refl 6672
law 6844
subst 6812 6670 6076 6843 6845
subst 6676 6677 6538 6810 6846
* 6533 1
+ 55 6801
= 6848 6849
spec 5540 6528 5541
spec 6850 6076 6851
subst 6535 6672 6538 6847 6852
subst 6535 6538 6458 6669 6853
* 6529 541
* 6533 6005
= 6856 6848
refl 6855
law 6858
subst 6857 541 6076 6436 6859
* 1 6005
= 6006 6861
= 747 1
+ 6528 51
+ 6532 51
= 6865 1
+ 51 6527
+ 1 6867
+ 5 317
+ 51 8
= 6869 6870
spec 34 1 1046
spec 33 51 6872
spec 6871 6527 6873
+ 6527 51
+ 1 6875
+ 6531 51
+ 5 6877
= 6878 8
+ 6531 1
+ 1 6531
= 6880 6881
spec 15 6527 1046
spec 6882 51 6883
refl 6876
law 6885
subst 6879 6875 6867 6884 6886
+ 6532 1
+ 5 6880
= 6888 6889
spec 22 6527 5317
spec 6890 51 6891
subst 6866 6876 6868 6887 6892
subst 6866 6868 6529 6874 6893
s 6528
= 1 6865
+ 6528 0
s 6897
+ 6532 0
s 6899
= 6900 193
add0 6528
law 6902
refl 6898
law 6904
subst 6901 6897 6528 6903 6905
addS 6528 0
law 6907
subst 6866 6898 6895 6906 6908
refl 6864
law 6910
subst 6896 6864 6895 6909 6911
= 747 193
= 649 1
* 6178 1
* 5517 5
= 6916 1
+ 55 392
+ 218 6234
= 6919 1
+ 1 392
+ 5 6234
= 6922 8
spec 6430 1 6431
refl 6921
law 6925
subst 6923 392 6527 6924 6926
+ 1 6234
= 6919 6928
refl 6918
law 6930
subst 6929 55 1 5940 6931
subst 6920 6921 6528 6927 6932
* 5517 1
+ 55 5881
= 6934 6935
spec 5540 112 5541
spec 6936 1 6937
subst 6917 6918 6528 6933 6938
= 649 64
refl 327
law 6941
subst 6940 237 6178 6404 6942
subst 6914 6915 6528 6939 6943
refl 540
law 6945
subst 6913 327 6528 6944 6946
subst 6863 6895 6864 6912 6947
subst 6863 6864 6529 6894 6948
refl 542
law 6950
subst 6862 540 6529 6949 6951
subst 6526 6855 6530 6860 6952
subst 6526 6530 6458 6854 6953
refl 543
law 6955
subst 6525 542 6458 6954 6956
subst 6008 6459 6021 6524 6957
subst 6008 6021 547 6454 6958
gen 6959
gen 6960
gen 6961
gen 6962
mp 552 6004 6963
intro 6964
imp 521 4716
all 6966
imp 6967 89
all 6968
imp 6969 89
imp 204 6970
all 6971
spec 6971 1 1046
spec 92 1 1046
mp 92 6973 6974
intro 6975
imp 326 4716
all 6977
imp 6978 89
all 6979
imp 6980 89
imp 478 6981
imp 6971 6982
all 6983
imp 236 530
all 6985
imp 6986 89
all 6987
imp 6988 89
imp 97 6989
ind 6971
* 6 112
s 6992
* 6993 1
* 342 0
s 6995
= 6994 6996
imp 6997 89
all 6998
imp 6999 89
imp 236 7000
all 7001
spec 6987 0 1046
spec 181 1 1046
imp 97 186
imp 3272 7005
= 746 17
imp 7007 89
all 7008
imp 7009 89
imp 108 3305
imp 7010 7011
all 7012
spec 125 193 1046
spec 7013 0 7014
spec 7006 1 7015
mp 236 7016 1046
spec 97 1 1046
mp 97 7017 7018
mp 180 7004 7019
intro 7020
dne 7021
intro 7022
gen 7023
mp 7002 7003 7024
intro 7025
intro 7026
mp 6990 6991 7027
spec 3913 5 3914
mp 102 7029 3916
mp 478 7030 1046
mp 204 1046 7031
= 7 642
imp 7033 89
all 7034
imp 7035 89
* 1347 17
s 7037
= 4726 7038
imp 7039 89
all 7040
imp 7041 89
imp 7036 7042
all 7043
imp 7044 89
all 7045
imp 7046 89
* 483 5
= 7048 4937
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
= 169 112
imp 7055 89
all 7056
imp 7057 89
= 113 112
imp 7059 89
all 7060
imp 7061 89
* 596 5
= 7063 4948
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 4707 7070
imp 4876 7071
imp 3400 7072
imp 3393 7073
imp 2924 3442
imp 383 7075
all 7076
* 766 5
s 4973
= 7078 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 478 7086
imp 3523 7087
imp 7077 7088
imp 3438 7089
all 7090
= 317 261
imp 7092 89
all 7093
imp 7094 89
= 59 771
imp 7096 89
all 7097
imp 7098 89
imp 463 7099
imp 383 7100
all 7101
* 2147 5
* 909 1
s 7104
= 7103 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 478 7112
imp 474 7113
imp 7102 7114
imp 7095 7115
all 7116
all 7117
spec 499 112 1046
spec 7118 17 7119
spec 7091 17 7120
spec 7074 5 7121
mp 459 7122 1046
mp 470 7123 1046
spec 92 17 1046
mp 7062 7124 7125
mp 7058 7126 1046
* 5081 17
s 7128
= 5109 7129
imp 7130 89
all 7131
imp 7132 89
imp 970 7133
all 7134
imp 7135 89
all 7136
imp 7137 89
* 3674 1
* 3708 17
s 7140
= 7139 7141
imp 7142 89
all 7143
imp 7144 89
imp 882 7145
all 7146
imp 7147 89
all 7148
imp 7149 89
* 127 7129
+ 7151 17
* 5081 7152
s 7153
= 5109 7154
imp 7155 89
all 7156
imp 7157 89
imp 970 7158
all 7159
* 17 4937
+ 7161 1
spec 7148 7162 1046
* 2147 1
= 7164 5
imp 7165 89
all 7166
imp 7167 89
s 5186
* 4774 7169
* 112 7169
+ 7171 5
* 1347 7172
s 7173
= 1 7154
* 5081 1
s 7176
* 127 7177
+ 7178 1
* 5081 7179
s 7180
* 5083 7177
= 7181 7182
* 3708 1
s 7184
* 5 7185
+ 7186 1
* 3708 7187
s 7188
* 3708 5
s 7190
* 7191 7185
= 7189 7192
all 7193
spec 509 1347 1046
spec 7194 112 7195
spec 7183 5 7196
refl 7174
law 7198
subst 7175 7174 7170 7197 7199
= 1 127
imp 7201 89
* 5083 7129
= 5109 7203
imp 7204 89
all 7205
imp 7206 89
* 3708 244
s 7208
= 7164 7209
imp 7210 89
all 7211
imp 7212 89
* 7209 5
= 7164 7214
imp 7215 89
all 7216
imp 7217 89
imp 7213 7218
= 5033 17
imp 7220 89
all 7221
imp 7222 89
= 5033 69
imp 7224 89
all 7225
imp 7226 89
imp 7223 7227
all 7228
* 193 254
s 7230
spec 403 7231 1046
spec 7229 4774 7232
spec 7219 7169 7233
= 7139 7209
imp 7235 89
all 7236
imp 7237 89
imp 816 7238
spec 7239 1 1046
spec 209 127 2287
spec 405 127 2289
mp 970 7242 1046
mp 2753 7241 7243
mp 7202 7244 1046
mp 907 7240 7245
mp 5113 7234 7246
mp 7207 1046 7247
intro 7248
* 3708 112
s 7250
* 7209 7251
= 7139 7252
imp 7253 89
all 7254
imp 7255 89
subst 2337 1 127 1046 2339
* 878 771
s 7258
* 7259 1
= 7260 5
imp 7261 89
all 7262
imp 7263 89
* 7169 4774
= 1 7203
* 5083 1
* 1 5083
= 7267 7268
spec 66 4774 1046
spec 7269 7169 7270
refl 7170
law 7272
subst 7266 7170 7265 7271 7273
* 644 261
s 7275
* 7276 1
= 7277 7129
imp 7278 89
all 7279
imp 7280 89
= 7260 7251
imp 7282 89
all 7283
imp 7284 89
* 7251 5
= 7260 7286
imp 7287 89
all 7288
imp 7289 89
imp 7285 7290
* 1159 817
s 7292
* 7293 1
= 7294 17
imp 7295 89
all 7296
imp 7297 89
= 7294 69
imp 7299 89
all 7300
imp 7301 89
imp 7298 7302
all 7303
* 642 254
s 7305
spec 403 7306 1046
spec 7304 7169 7307
spec 7291 4774 7308
* 7306 17
= 7310 7169
spec 7279 17 1046
mp 7311 7312 1046
intro 7313
mp 7281 7309 7314
subst 7264 7265 7170 7274 7315
subst 7256 127 1 7257 7316
mp 7207 1046 7317
intro 7318
mp 7202 7249 7319
intro 7320
dne 7321
subst 7168 7170 7174 7200 7322
intro 7323
gen 7324
mp 7160 7163 7325
intro 7326
mp 7150 1046 7327
intro 7328
gen 7329
mp 7051 1046 7330
intro 7331
dne 7332
mp 7138 1046 7333
intro 7334
gen 7335
mp 7054 7127 7336
intro 7337
dne 7338
mp 7047 1046 7339
intro 7340
gen 7341
mp 6969 7032 7342
intro 7343
dne 7344
intro 7345
intro 7346
gen 7347
mp 6984 7028 7348
mp 6972 6976 7349
intro 7350
intro 7351
gen 7352
gen 7353
mp 539 6965 7354
intro 7355
* 17 2090
+ 7357 5
* 112 7358
s 7359
= 7360 1
* 17 17
* 5 7362
* 1 7363
* 1 17
+ 7365 6033
+ 7364 7366
+ 51 7367
s 448
* 7369 2090
= 1 7370
= 7370 1
+ 51 6033
+ 51 7365
* 7373 7374
+ 51 6011
+ 51 6009
* 7376 7377
= 7378 1
+ 7364 6033
+ 7374 7380
* 5 6014
+ 7382 6011
+ 7377 7383
= 7384 1
+ 7365 7380
+ 51 7386
+ 6009 7383
+ 51 7388
= 7389 317
+ 7382 1
+ 6009 7391
+ 6009 1
+ 7382 7393
= 7392 7394
+ 6034 8
+ 6034 1
+ 5 7397
= 7396 7398
all 7399
spec 34 7365 1046
spec 7400 7364 7401
spec 7395 6033 7402
refl 7387
law 7404
subst 7390 7386 7367 7403 7405
+ 7377 1
+ 51 7393
= 7407 7408
+ 5536 1
= 7410 6870
all 7411
spec 23 51 1046
spec 7412 7365 7413
spec 7409 7380 7414
subst 7385 7387 7368 7406 7415
* 51 7374
* 6033 7374
+ 7417 7418
* 51 7377
* 6011 7377
+ 7420 7421
= 7422 1
+ 7374 7418
+ 7377 7421
= 7425 7407
= 7421 1
+ 6033 7364
+ 6011 1
+ 1 6011
= 7429 7430
spec 15 6033 1046
spec 7431 7364 7432
* 6033 7365
+ 6331 7434
* 6011 51
* 6011 6009
+ 7436 7437
= 7438 1
+ 6033 7434
+ 6011 7437
= 7441 7429
= 7437 1
* 1 7362
* 5 7444
* 5 6013
* 17 7446
= 7447 1
* 64 7362
spec 6340 7362 6341
* 59 7362
* 69 6013
* 1 6013
= 7452 7453
= 70 7365
spec 66 5 1046
spec 7455 1 7456
refl 7451
law 7458
subst 7454 59 64 7457 7459
= 1 7452
* 148 1
* 112 59
= 7462 7463
all 7464
spec 86 5 1046
spec 7465 1 7466
spec 84 7362 7467
subst 7461 7451 7445 7468 7459
subst 7448 7451 7449 7460 7469
subst 7448 7449 7364 7450 7470
* 17 7365
* 5 7472
* 112 6009
* 17 7474
= 7475 70
= 7474 1
* 7365 17
* 6009 1
* 5 392
= 7479 7480
spec 85 17 5878
spec 7481 17 7482
* 70 17
* 148 112
= 7485 6527
= 392 6527
spec 66 17 1046
spec 7487 1 7488
refl 7484
law 7490
subst 7486 70 7365 7489 7491
= 1 7485
spec 6270 1 6271
spec 7464 17 7494
subst 7493 7484 7472 7495 7491
subst 7477 7484 7478 7492 7496
subst 7477 7478 7444 7483 7497
refl 7473
law 7499
subst 7476 7472 7444 7498 7500
* 17 392
= 6358 7502
spec 7465 17 7466
spec 7503 7365 7504
subst 7443 7473 7445 7501 7505
subst 7443 7445 7364 7471 7506
refl 7440
law 7508
subst 7442 7434 7364 7507 7509
+ 1 7437
= 7438 7511
spec 53 6033 1046
refl 7435
law 7514
subst 7512 6331 6033 7513 7515
subst 7439 7440 7428 7510 7516
* 6011 317
+ 7436 6358
= 7518 7519
* 6036 8
* 6036 5
+ 7522 6264
= 7521 7523
all 7524
spec 74 6033 1046
spec 7525 51 7526
spec 7520 7365 7527
subst 7427 7435 7428 7517 7528
subst 7427 7428 7380 7433 7529
refl 7424
law 7531
subst 7426 7418 7380 7530 7532
+ 1 7421
= 7422 7534
= 7420 1
* 51 51
* 51 7365
+ 7537 7538
* 51 6009
+ 7537 7540
= 7541 1
+ 51 7538
+ 51 7540
= 7544 317
spec 56 7365 1046
refl 7543
law 7547
subst 7545 7538 7365 7546 7548
+ 1 7540
= 7541 7550
spec 56 51 1046
refl 7539
law 7553
subst 7551 7537 51 7552 7554
subst 7542 7543 7374 7549 7555
* 51 317
+ 7537 55
= 7557 7558
spec 6839 51 6840
spec 7559 7365 7560
subst 7536 7539 7374 7556 7561
refl 7419
law 7563
subst 7535 7417 7374 7562 7564
subst 7423 7424 7381 7533 7565
* 7376 1
+ 55 6358
= 7567 7568
spec 5540 6033 5541
spec 7569 7374 7570
subst 7379 7419 7381 7566 7571
subst 7379 7381 7368 7416 7572
* 7373 501
* 7376 2090
= 7575 7567
= 2090 1
+ 7365 51
+ 1 6009
= 7393 7579
spec 15 7365 1046
spec 7580 51 7581
s 7365
+ 6009 51
= 1 7584
= 7584 1
+ 7365 0
s 7587
+ 6009 0
s 7589
= 7590 193
add0 7365
law 7592
refl 7588
law 7594
subst 7591 7587 7365 7593 7595
addS 7365 0
law 7597
subst 7586 7588 7583 7596 7598
refl 7578
law 7600
subst 7585 7578 7583 7599 7601
= 2090 193
refl 501
law 7604
subst 7603 70 7365 7489 7605
subst 7577 7583 7578 7602 7606
subst 7577 7578 7374 7582 7607
refl 7574
law 7609
subst 7576 501 7374 7608 7610
* 1 2090
= 7370 7612
= 7369 1
+ 6033 51
spec 7431 51 7432
s 6033
+ 6011 51
= 1 7618
= 7618 1
+ 6033 0
s 7621
+ 6011 0
s 7623
= 7624 193
add0 6033
law 7626
refl 7622
law 7628
subst 7625 7621 6033 7627 7629
addS 6033 0
law 7631
subst 7620 7622 7617 7630 7632
refl 7615
law 7634
subst 7619 7615 7617 7633 7635
= 7369 193
spec 7487 5 7488
refl 271
law 7639
subst 7637 69 6033 7638 7640
subst 7614 7617 7615 7636 7641
subst 7614 7615 7373 7616 7642
refl 506
law 7644
subst 7613 271 7373 7643 7645
subst 7372 7574 7375 7611 7646
subst 7372 7375 7368 7573 7647
subst 7371 506 7368 7648 7645
+ 7367 51
+ 6009 6011
+ 7382 7651
+ 7652 51
= 7653 1
+ 51 7366
+ 7364 7655
+ 7382 317
+ 51 7391
= 7657 7658
* 17 6039
+ 7660 8
+ 7660 1
+ 5 7662
= 7661 7663
all 7664
spec 34 7364 1046
spec 7665 51 7666
spec 7659 7366 7667
+ 7366 51
+ 7364 7669
+ 7651 51
+ 7382 7671
= 7672 7391
= 7671 1
+ 7365 7373
+ 6009 317
= 7676 7408
spec 7400 51 7401
spec 7677 6033 7678
+ 7365 7615
+ 6009 7618
= 7681 7393
refl 7680
law 7683
subst 7682 7615 7373 7616 7684
+ 7651 1
+ 6009 7429
= 7686 7687
+ 6034 5
+ 7689 1
= 7690 7396
all 7691
spec 23 7365 1046
spec 7692 6033 7693
spec 7688 51 7694
subst 7674 7680 7675 7685 7695
subst 7674 7675 7655 7679 7696
refl 7670
law 7698
subst 7673 7669 7655 7697 7699
+ 7652 1
+ 7382 7686
= 7701 7702
+ 7660 5
+ 7704 1
= 7705 7661
all 7706
spec 23 7364 1046
spec 7707 7366 7708
spec 7703 51 7709
subst 7654 7670 7656 7700 7710
subst 7654 7656 7368 7668 7711
s 7367
= 1 7653
+ 7367 0
s 7715
+ 7652 0
s 7717
= 7718 193
add0 7367
law 7720
refl 7716
law 7722
subst 7719 7715 7367 7721 7723
addS 7367 0
law 7725
subst 7654 7716 7713 7724 7726
refl 7650
law 7728
subst 7714 7650 7713 7727 7729
= 7360 193
= 7359 1
* 1 6033
+ 7733 5
+ 1 7734
* 17 7735
* 5 6011
+ 7737 17
+ 5 7738
* 112 7739
= 7740 1
* 17 7734
+ 70 7742
* 112 7738
+ 148 7744
= 7745 1
+ 7365 7742
+ 6009 7744
= 7748 7393
= 7744 1
* 17 7733
+ 7751 69
* 112 7737
+ 7753 448
= 7754 1
+ 7364 69
+ 7382 448
= 7757 7391
refl 7756
law 7759
subst 7758 69 6033 7638 7760
+ 1 448
= 7754 7762
= 7753 1
* 17 6033
* 1 7765
* 5 6727
= 7767 59
= 6727 1
* 6033 17
spec 7503 17 7504
* 69 17
= 6733 6527
refl 7772
law 7774
subst 7773 69 6033 7638 7775
= 1 6733
* 448 1
* 112 70
= 7778 7779
spec 6270 5 6271
spec 7780 17 7781
subst 7777 7772 7765 7782 7775
subst 7769 7772 7770 7776 7783
subst 7769 7770 7363 7771 7784
refl 7766
law 7786
subst 7768 7765 7363 7785 7787
* 7365 6033
spec 7481 6033 7482
* 70 6033
* 148 6011
= 7792 6012
refl 7791
law 7794
subst 7793 70 7365 7489 7795
= 1 7792
spec 7464 6033 7494
subst 7797 7791 7751 7798 7795
subst 7764 7791 7789 7796 7799
subst 7764 7789 7766 7790 7800
subst 7764 7766 7364 7788 7801
refl 7752
law 7803
subst 7763 7751 7364 7802 7804
subst 7755 7756 7380 7761 7805
+ 7737 1
* 112 7807
+ 7753 392
= 7808 7809
spec 6237 7733 6238
spec 7810 5 7811
subst 7750 7752 7380 7806 7812
refl 7747
law 7814
subst 7749 7742 7380 7813 7815
+ 1 7744
= 7745 7817
refl 7743
law 7819
subst 7818 70 7365 7489 7820
subst 7746 7747 7386 7816 7821
spec 6237 1 6238
spec 5384 7734 7823
subst 7741 7743 7386 7822 7824
subst 7741 7386 7367 7403 7825
= 7359 392
= 7358 1
+ 7734 1
+ 7738 5
= 7830 1
+ 7733 13
+ 7737 8
+ 5 7807
= 7833 7834
* 17 6036
+ 7836 8
+ 7836 1
+ 5 7838
= 7837 7839
all 7840
spec 34 7733 1046
spec 7841 1 7842
spec 7835 5 7843
+ 7733 8
+ 7737 18
= 7846 7807
refl 7845
law 7848
subst 7847 8 13 5585 7849
+ 7738 1
+ 7737 25
= 7851 7852
+ 7836 5
+ 7854 1
= 7855 7837
all 7856
spec 23 7733 1046
spec 7857 5 7858
spec 7853 1 7859
subst 7831 7845 7832 7850 7860
subst 7831 7832 7735 7844 7861
= 7358 13
= 7357 1
* 5 7374
* 17 7377
= 7866 1
+ 5 7733
spec 4685 7733 4686
* 5 7365
+ 5368 7870
* 17 6009
+ 5371 7872
= 7873 1
+ 5 7870
+ 17 7872
= 7876 25
= 7872 1
* 64 17
spec 6340 17 6341
* 59 17
* 69 112
= 7882 6527
refl 7881
law 7884
subst 7883 59 64 7457 7885
= 1 7882
spec 84 17 7467
subst 7887 7881 7870 7888 7885
subst 7878 7881 7879 7886 7889
subst 7878 7879 7733 7880 7890
refl 7875
law 7892
subst 7877 7870 7733 7891 7893
+ 1 7872
= 7873 7895
refl 7871
law 7897
subst 7896 5368 5 5394 7898
subst 7874 7875 7868 7894 7899
spec 5401 7365 5402
subst 7867 7871 7868 7900 7901
subst 7867 7868 7734 7869 7902
= 7357 70
refl 502
law 7905
subst 7904 501 7374 7608 7906
subst 7864 7865 7734 7903 7907
refl 503
law 7909
subst 7863 502 7734 7908 7910
subst 7828 7829 7735 7862 7911
refl 504
law 7913
subst 7827 503 7735 7912 7914
subst 7732 7736 7367 7826 7915
refl 505
law 7917
subst 7731 504 7367 7916 7918
subst 7361 7713 7650 7730 7919
subst 7361 7650 7368 7712 7920
subst 7361 7368 506 7649 7921
gen 7922
gen 7923
gen 7924
mp 510 7356 7925
intro 7926
* 256 5
* 7306 1
s 7929
= 7928 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
= 58 244
imp 7938 89
all 7939
spec 3399 193 1046
spec 321 1 1046
mp 321 7941 7942
= 113 127
imp 7944 89
all 7945
imp 7946 89
imp 716 186
imp 3234 7948
spec 7013 17 7014
spec 7949 112 7950
+ 193 5
= 7952 17
spec 519 5 1046
+ 6 17
= 7955 1
+ 51 13
+ 168 5
= 1 7958
= 7958 1
+ 51 17
+ 7961 5
= 7962 1
+ 51 18
= 7964 317
refl 6870
law 7966
subst 7965 8 13 5585 7967
+ 7961 1
+ 51 25
= 7969 7970
spec 7412 5 7413
spec 7971 1 7972
subst 7963 6870 7957 7968 7973
= 7958 13
= 168 1
+ 5 51
spec 4685 51 4686
+ 17 51
= 1 7979
= 7979 1
+ 5 0
s 7982
+ 17 0
s 7984
= 7985 193
add0 5
law 7987
refl 7983
law 7989
subst 7986 7982 5 7988 7990
addS 5 0
law 7992
subst 7981 7983 6 7991 7993
refl 7977
law 7995
subst 7980 7977 6 7994 7996
subst 7976 7977 5536 7978 7997
refl 7
law 7999
subst 7975 6 5536 7998 8000
subst 7960 7410 7957 7974 8001
subst 7959 7 7957 8002 8000
+ 317 5
spec 7412 1 7413
spec 7411 5 8005
= 7955 42
= 6 1
+ 1 51
spec 15 1 1046
spec 14 51 8010
= 1 7977
= 7977 1
+ 1 0
s 8014
= 7983 193
add0 1
law 8017
refl 8015
law 8019
subst 8016 8014 1 8018 8020
addS 1 0
law 8022
subst 8013 8015 193 8021 8023
refl 8009
law 8025
subst 8012 8009 193 8024 8026
subst 8008 8009 317 8011 8027
refl 7952
law 8029
subst 8007 193 317 8028 8030
subst 7956 8004 7957 8006 8031
subst 7956 7957 7 8003 8032
subst 7956 7 17 1046 8033
mp 7953 7954 8034
intro 8035
mp 521 7951 8036
mp 7947 8037 1046
mp 4707 7943 8038
* 2125 5
s 7277
= 8040 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
* 256 1
* 255 255
* 255 8050
s 8051
= 8049 8052
imp 8053 89
all 8054
= 317 255
imp 8056 89
all 8057
imp 8058 89
spec 446 479 1046
= 317 649
imp 8061 89
all 8062
imp 8063 89
imp 383 8064
imp 4884 8065
spec 390 168 1046
spec 8066 244 8067
mp 4880 8068 4915
mp 3438 8069 1046
mp 8059 8060 8070
* 644 771
s 8072
* 8073 5
s 7260
= 8074 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
* 642 17
* 642 2124
* 8083 8084
+ 8085 5
* 2125 8086
= 8087 8041
imp 8088 89
all 8089
imp 8090 89
* 237 5
* 237 255
* 8092 8093
+ 8094 1
spec 8080 8095 1046
* 256 8095
* 7306 8094
s 8098
= 8097 8099
spec 8089 8094 1046
= 8087 1
* 256 8094
+ 8103 8049
* 2125 8085
+ 8105 8040
= 8106 1
+ 8103 8052
* 2124 2124
* 2124 8109
s 8110
+ 8105 8111
= 8112 1
* 595 8094
s 8114
+ 8103 8115
* 1002 8085
s 8117
+ 8105 8118
= 8119 1
+ 256 595
* 8121 8094
s 8122
+ 2125 1002
* 8124 8085
s 8125
* 1 8085
s 8127
= 8126 8128
= 1 7276
= 7276 1
+ 237 168
* 8132 254
s 8133
+ 642 237
* 8135 261
s 8136
= 8137 1
+ 255 595
s 8139
= 1 8124
+ 2125 1
+ 2124 1
s 8143
= 8142 8144
spec 11 255 1046
spec 8145 595 8146
refl 8121
law 8148
subst 8141 8121 8140 8147 8149
= 8137 193
* 8135 1
+ 652 327
= 8152 8153
+ 644 5
* 8155 1
+ 4125 59
= 8156 8157
all 8158
spec 80 237 1046
spec 8159 168 8160
spec 8154 254 8161
refl 8134
law 8163
subst 8151 8133 8139 8162 8164
subst 8138 8140 8121 8150 8165
* 1 261
s 8167
= 7276 8168
+ 237 17
s 8170
= 1 8135
addS 237 17
law 8173
refl 8132
law 8175
subst 8172 8132 8171 8174 8176
= 644 193
+ 642 112
= 1 8179
refl 8170
law 8181
subst 8180 8170 127 1046 8182
refl 642
law 8184
subst 8178 127 8170 8183 8185
subst 5548 8171 8132 8177 8186
refl 7306
law 8188
subst 8169 642 8132 8187 8189
subst 8131 8134 8121 8166 8190
subst 8130 7306 8121 8191 8189
refl 8123
law 8193
subst 8129 8121 7306 8192 8194
+ 8103 8114
s 8196
+ 8105 8117
s 8198
= 8199 193
= 1 8125
* 8124 1
* 2125 1
* 1002 1
+ 8203 8204
= 8202 8205
+ 8073 5
* 8207 1
* 8073 1
+ 8209 59
= 8208 8210
all 8211
spec 80 256 1046
spec 8212 595 8213
spec 8206 8094 8214
refl 8122
law 8216
subst 8201 8122 8196 8215 8217
refl 8197
law 8219
subst 8200 8196 8122 8218 8220
addS 8103 8114
law 8222
subst 8120 8197 8123 8221 8223
subst 8120 8123 8099 8195 8224
+ 8105 193
= 8112 8226
= 1 8117
= 8117 1
* 168 8092
* 254 8093
* 8230 8231
* 261 8084
* 1 8233
= 8234 8110
* 237 8083
= 1 8236
= 8236 1
* 168 5
* 237 8239
* 237 17
* 642 8241
= 8242 652
refl 8240
law 8244
subst 8243 8239 254 1046 8245
+ 7737 6009
+ 6033 8247
+ 5 8248
= 1 8242
= 8242 1
+ 5 6033
* 6178 8252
* 5517 6016
= 8254 1
+ 8252 8247
+ 6016 1
+ 17 7429
= 8257 8258
spec 5274 6033 5275
spec 8259 8247 8260
* 51 8252
* 112 8252
+ 8262 8263
* 51 6016
* 127 6016
+ 8265 8266
= 8267 1
+ 8252 8263
+ 6016 8266
= 8270 8257
= 8266 1
+ 6009 7737
+ 1 6034
= 7397 8274
spec 15 6009 1046
spec 8275 7737 8276
* 112 6033
+ 148 8278
* 127 6011
+ 146 8280
= 8281 1
+ 6009 8278
+ 6034 8280
= 8284 7397
= 8280 1
* 5 448
* 17 859
= 8288 70
refl 8287
law 8290
subst 8289 448 6011 6432 8291
* 6009 17
* 6034 1
* 17 5881
= 8294 8295
spec 7465 112 7466
spec 8296 17 8297
* 148 17
* 146 112
= 8300 6527
refl 8299
law 8302
subst 8301 148 6009 6768 8303
= 1 8300
* 146 1
* 127 70
= 8306 8307
spec 6743 5 6744
spec 8308 17 8309
subst 8305 8299 8278 8310 8303
subst 8286 8299 8293 8304 8311
subst 8286 8293 8287 8298 8312
subst 8286 8287 7737 8292 8313
refl 8283
law 8315
subst 8285 8278 7737 8314 8316
+ 1 8280
= 8281 8318
refl 8279
law 8320
subst 8319 148 6009 6768 8321
subst 8282 8283 8273 8317 8322
* 127 25
+ 146 5881
= 8324 8325
* 244 8
+ 5883 5533
= 8327 8328
all 8329
spec 74 112 1046
spec 8330 5 8331
spec 8326 6033 8332
subst 8272 8279 8273 8323 8333
subst 8272 8273 8247 8277 8334
refl 8269
law 8336
subst 8271 8263 8247 8335 8337
+ 1 8266
= 8267 8339
= 8265 1
* 51 6033
+ 218 8342
+ 1860 6814
= 8344 1
+ 5 8342
+ 17 6814
= 8347 25
spec 56 6033 1046
refl 8346
law 8350
subst 8348 8342 6033 8349 8351
+ 1 6814
= 8344 8353
refl 8343
law 8355
subst 8354 218 5 6828 8356
subst 8345 8346 8252 8352 8357
spec 6835 6033 6841
subst 8341 8343 8252 8358 8359
refl 8264
law 8361
subst 8340 8262 8252 8360 8362
subst 8268 8269 8256 8338 8363
spec 6936 8252 6937
subst 8255 8264 8256 8364 8365
subst 8255 8256 8249 8261 8366
* 6178 8239
* 5517 8241
= 8369 6934
= 8241 1
* 7961 5
* 6178 17
= 8373 1
+ 218 69
+ 1860 448
= 8376 1
+ 5 69
+ 17 448
= 8379 25
refl 8378
law 8381
subst 8380 69 6033 7638 8382
= 8376 7762
refl 8375
law 8385
subst 8384 218 5 6828 8386
subst 8377 8378 8252 8383 8387
= 6915 6918
spec 5540 17 5541
spec 8389 5 8390
subst 8374 8375 8252 8388 8391
= 8241 7365
= 237 1
spec 3041 51 3042
= 1 6386
= 6386 1
= 6391 193
add0 17
law 8399
refl 7985
law 8401
subst 8398 7984 17 8400 8402
addS 17 0
law 8404
subst 8397 7985 168 8403 8405
refl 7979
law 8407
subst 8396 7979 168 8406 8408
subst 8394 7979 7961 8395 8409
refl 8239
law 8411
subst 8393 168 7961 8410 8412
subst 8371 8372 8252 8392 8413
refl 8368
law 8415
subst 8370 8239 8252 8414 8416
* 1 8241
= 8242 8418
subst 8419 237 6178 6404 8245
subst 8251 8368 8253 8417 8420
subst 8251 8253 8249 8367 8421
subst 8250 8240 8249 8422 8245
+ 5 6009
* 7961 8424
+ 17 6034
* 6178 8426
= 8427 1
+ 6033 7737
+ 8424 8429
+ 6011 7836
+ 8426 8431
= 8432 1
+ 6009 8429
+ 5 8434
+ 6034 8431
+ 17 8436
= 8437 25
= 8436 1
+ 6033 8273
+ 6034 7836
+ 6011 8441
= 8442 7429
refl 8440
law 8444
subst 8443 8273 8247 8277 8445
+ 6034 7429
+ 6011 7397
= 8447 8448
+ 6149 8
+ 6149 1
+ 5 8451
= 8450 8452
all 8453
spec 34 6009 1046
spec 8454 6033 8455
spec 8449 7737 8456
subst 8439 8440 8248 8446 8457
refl 8435
law 8459
subst 8438 8434 8248 8458 8460
+ 8426 1
+ 17 7397
= 8462 8463
spec 5274 6009 5275
spec 8464 8429 8465
subst 8433 8435 8249 8461 8466
* 51 8424
* 17 8424
+ 8468 8469
* 51 8426
* 112 8426
+ 8471 8472
= 8473 1
+ 8424 8469
+ 8426 8472
= 8476 8462
= 8472 1
+ 69 7872
* 112 6034
+ 448 8480
= 8481 1
+ 6033 7872
+ 6011 8480
= 8484 7429
= 8480 1
* 6033 112
spec 7503 112 7504
* 448 127
= 8489 5873
refl 7882
law 8491
subst 8490 69 6033 7638 8492
= 1 8489
spec 7780 112 7781
subst 8494 7882 7872 8495 8492
subst 8486 7882 8487 8493 8496
subst 8486 8487 7737 8488 8497
refl 8483
law 8499
subst 8485 7872 7737 8498 8500
+ 1 8480
= 8481 8502
refl 8479
law 8504
subst 8503 69 6033 7638 8505
subst 8482 8483 8429 8501 8506
* 112 25
+ 448 392
= 8508 8509
spec 6237 5 6238
spec 8510 6009 8511
subst 8478 8479 8429 8507 8512
refl 8475
law 8514
subst 8477 8469 8429 8513 8515
+ 1 8472
= 8473 8517
= 8471 1
+ 218 7540
* 51 6034
+ 1860 8521
= 8522 1
+ 5 7540
+ 17 8521
= 8525 25
spec 56 6009 1046
refl 8524
law 8528
subst 8526 7540 6009 8527 8529
+ 1 8521
= 8522 8531
refl 8520
law 8533
subst 8532 218 5 6828 8534
subst 8523 8524 8424 8530 8535
spec 6835 6009 6841
subst 8519 8520 8424 8536 8537
refl 8470
law 8539
subst 8518 8468 8424 8538 8540
subst 8474 8475 8430 8516 8541
spec 8389 8424 8390
subst 8428 8470 8430 8542 8543
subst 8428 8430 8249 8467 8544
* 7961 8092
* 6178 8083
= 8547 6915
= 8083 1
* 6178 5
* 5517 17
= 8551 1
+ 218 148
+ 1860 146
= 8554 1
+ 5 148
+ 17 146
= 8557 25
refl 8556
law 8559
subst 8558 148 6009 6768 8560
+ 1 146
= 8554 8562
refl 8553
law 8564
subst 8563 218 5 6828 8565
subst 8555 8556 8424 8561 8566
spec 6936 5 6937
subst 8552 8553 8424 8567 8568
= 8083 7365
refl 8092
law 8571
subst 8570 237 6178 6404 8572
subst 8549 8550 8424 8569 8573
refl 8546
law 8575
subst 8548 8092 8424 8574 8576
* 1 8083
= 8236 8578
refl 8230
law 8580
subst 8579 168 7961 8410 8581
subst 8238 8546 8425 8577 8582
subst 8238 8425 8249 8545 8583
subst 8238 8249 8240 8423 8584
subst 8238 8240 255 8246 8585
subst 8237 8230 255 8586 8581
* 2124 1
= 8588 8110
= 1 8233
= 8233 1
* 254 237
* 8592 255
* 261 642
* 8594 2124
* 1 2124
= 8595 8596
* 261 1
= 8598 8167
spec 66 254 1046
spec 8599 237 8600
refl 8593
law 8602
subst 8597 8592 255 8601 8603
= 1 8595
* 8594 1
* 261 652
= 8606 8607
* 2372 1
* 771 59
= 8609 8610
all 8611
spec 86 254 1046
spec 8612 237 8613
spec 8608 255 8614
subst 8605 8593 8231 8615 8603
subst 8591 8593 8050 8604 8616
refl 8231
law 8618
subst 8590 8231 8050 8617 8619
refl 8051
law 8621
subst 8589 8050 8231 8620 8622
subst 8235 255 8230 8587 8623
* 8083 1
* 1002 8625
* 8236 8598
= 8626 8627
* 4990 59
* 771 1
* 649 8630
= 8629 8631
all 8632
* 4121 59
* 798 70
= 8634 8635
all 8636
all 8637
spec 454 168 1046
spec 8638 254 8639
spec 8633 8092 8640
spec 8628 8093 8641
subst 8229 8232 8051 8624 8642
refl 8114
law 8644
subst 8228 8114 8051 8643 8645
refl 8108
law 8647
subst 8227 8051 8114 8646 8648
subst 8113 8116 8099 8225 8649
+ 8105 1
= 8106 8651
refl 8104
law 8653
subst 8652 8049 8052 1046 8654
subst 8107 8108 8099 8650 8655
+ 8085 1
* 2125 8657
+ 8105 8203
= 8658 8659
* 8073 8
+ 8074 8209
= 8661 8662
all 8663
spec 74 256 1046
spec 8664 8094 8665
spec 8660 1 8666
subst 8102 8104 8099 8656 8667
mp 8100 8101 8668
intro 8669
mp 8091 8096 8670
intro 8671
mp 8082 1046 8672
intro 8673
gen 8674
mp 8055 8071 8675
intro 8676
dne 8677
mp 8048 1046 8678
intro 8679
gen 8680
mp 7940 8039 8681
intro 8682
dne 8683
mp 7937 1046 8684
intro 8685
gen 8686
mp 477 1046 8687
intro 8688
dne 8689
intro 8690
intro 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 500 7927 8698
intro 8699
* 859 69
= 8701 1
* 112 83
* 112 69
* 127 8704
= 8705 1
* 112 6339
* 146 148
= 1 8708
spec 8308 70 8309
refl 450
law 8711
subst 8709 450 8707 8710 8712
= 8705 5881
= 8704 1
* 17 148
= 1 8716
= 8716 1
= 8716 70
refl 6339
law 8720
subst 8719 70 7365 7489 8721
subst 8718 7870 7733 7891 8722
subst 8717 6339 7733 8723 8721
* 17 64
= 8278 1
* 1 69
= 8287 59
refl 8727
law 8729
subst 8728 69 6033 7638 8730
* 7365 5
spec 7481 5 7482
* 70 5
= 8299 7365
refl 8734
law 8736
subst 8735 70 7365 7489 8737
= 1 8299
spec 7464 5 7494
subst 8739 8734 8725 8740 8737
subst 8726 8734 8732 8738 8741
subst 8726 8732 8727 8733 8742
subst 8726 8727 7733 8731 8743
= 8704 392
refl 83
law 8746
subst 8745 59 64 7457 8747
subst 8715 8725 7733 8744 8748
subst 8715 7733 6339 8724 8749
refl 8703
law 8751
subst 8714 83 6339 8750 8752
subst 8706 8707 450 8713 8753
spec 6742 59 6745
subst 8702 8703 450 8754 8755
gen 8756
gen 8757
gen 8758
gen 8759
mp 455 8700 8760
intro 8761
spec 437 1 1046
mp 383 8763 1046
* 168 1
* 17 7362
s 8766
= 8765 8767
imp 8768 89
all 8769
imp 8770 89
s 59
* 6 8772
= 8773 441
spec 8769 8772 1046
s 64
* 193 8776
* 1 1
* 1 8778
s 8779
= 8777 8780
subst 3688 5 193 1046 3690
s 6
* 6 5
s 8784
* 8783 8785
= 8786 1
+ 8778 8779
+ 8778 8788
+ 8778 8789
+ 1 8790
+ 1 8791
+ 1 8792
+ 51 8793
+ 51 8794
* 193 193
* 193 8796
s 8797
* 6 6
* 6 8799
s 8800
= 1 8801
= 8801 1
+ 8794 51
+ 439 440
+ 439 8805
+ 439 8806
+ 5 8807
+ 5 8808
+ 5 8809
+ 51 8810
+ 8811 51
= 8812 1
+ 8793 51
+ 51 8814
+ 8810 51
+ 51 8816
= 8817 317
= 8816 1
+ 51 8792
+ 1 8820
spec 6871 8792 6873
+ 8792 51
+ 1 8823
+ 8809 51
+ 5 8825
= 8826 8
= 8825 1
+ 51 8791
+ 1 8829
spec 6871 8791 6873
+ 8791 51
+ 1 8832
+ 8808 51
+ 5 8834
= 8835 8
= 8834 1
+ 51 8790
+ 1 8838
spec 6871 8790 6873
+ 8790 51
+ 1 8841
+ 8807 51
+ 5 8843
= 8844 8
= 8843 1
+ 51 8789
+ 8778 8847
+ 439 317
+ 439 1
+ 51 8850
= 8849 8851
+ 7362 8
+ 7362 1
+ 5 8854
= 8853 8855
all 8856
spec 34 8778 1046
spec 8857 51 8858
spec 8852 8789 8859
+ 8789 51
+ 8778 8861
+ 8806 51
+ 439 8863
= 8864 8850
= 8863 1
+ 51 8788
+ 8778 8867
spec 8852 8788 8859
+ 8788 51
+ 8778 8870
+ 8805 51
+ 439 8872
= 8873 8850
= 8872 1
+ 51 8779
+ 8778 8876
spec 8852 8779 8859
+ 8779 51
+ 8778 8879
+ 440 51
+ 439 8881
= 8882 8850
+ 440 1
+ 1 440
= 8884 8885
spec 15 8779 1046
spec 8886 51 8887
refl 8880
law 8889
subst 8883 8879 8876 8888 8890
+ 8805 1
+ 439 8884
= 8892 8893
+ 7362 5
+ 8895 1
= 8896 8853
all 8897
spec 23 8778 1046
spec 8898 8779 8899
spec 8894 51 8900
subst 8875 8880 8877 8891 8901
subst 8875 8877 8867 8878 8902
refl 8871
law 8904
subst 8874 8870 8867 8903 8905
+ 8806 1
+ 439 8892
= 8907 8908
spec 8898 8788 8899
spec 8909 51 8910
subst 8866 8871 8868 8906 8911
subst 8866 8868 8847 8869 8912
refl 8862
law 8914
subst 8865 8861 8847 8913 8915
+ 8807 1
+ 439 8907
= 8917 8918
spec 8898 8789 8899
spec 8919 51 8920
subst 8846 8862 8848 8916 8921
subst 8846 8848 8838 8860 8922
refl 8842
law 8924
subst 8845 8841 8838 8923 8925
+ 8808 1
+ 5 8917
= 8927 8928
spec 22 8790 5317
spec 8929 51 8930
subst 8837 8842 8839 8926 8931
subst 8837 8839 8829 8840 8932
refl 8833
law 8934
subst 8836 8832 8829 8933 8935
+ 8809 1
+ 5 8927
= 8937 8938
spec 22 8791 5317
spec 8939 51 8940
subst 8828 8833 8830 8936 8941
subst 8828 8830 8820 8831 8942
refl 8824
law 8944
subst 8827 8823 8820 8943 8945
+ 8810 1
+ 5 8937
= 8947 8948
spec 22 8792 5317
spec 8949 51 8950
subst 8819 8824 8821 8946 8951
subst 8819 8821 8794 8822 8952
refl 8815
law 8954
subst 8818 8814 8794 8953 8955
+ 8811 1
+ 51 8947
= 8957 8958
spec 7412 8793 7413
spec 8959 51 8960
subst 8813 8815 8795 8956 8961
s 8794
= 1 8812
+ 8794 0
s 8965
+ 8811 0
s 8967
= 8968 193
add0 8794
law 8970
refl 8966
law 8972
subst 8969 8965 8794 8971 8973
addS 8794 0
law 8975
subst 8813 8966 8963 8974 8976
refl 8804
law 8978
subst 8964 8804 8963 8977 8979
= 8801 193
= 8800 1
+ 1 8778
+ 1 8983
+ 51 8984
* 317 8985
+ 5 439
+ 5 8987
+ 51 8988
* 5536 8989
= 8990 1
+ 1 8789
+ 8985 8992
+ 5 8806
+ 8989 8994
= 8995 1
+ 8984 8992
+ 51 8997
+ 8988 8994
+ 51 8999
= 9000 317
= 8999 1
+ 8983 8992
+ 1 9003
+ 8987 8994
+ 5 9005
= 9006 8
= 9005 1
+ 8778 8992
+ 1 9009
+ 439 8994
+ 5 9011
= 9012 8
+ 439 8
+ 5 8850
= 9014 9015
spec 8857 1 8858
spec 9016 8789 9017
refl 9010
law 9019
subst 9013 9009 8791 9018 9020
+ 8987 1
= 9022 9015
spec 22 8778 5317
spec 9023 8992 9024
subst 9008 9010 8792 9021 9025
refl 9004
law 9027
subst 9007 9003 8792 9026 9028
+ 8988 1
+ 5 9022
= 9030 9031
spec 22 8983 5317
spec 9032 8992 9033
subst 9002 9004 8793 9029 9034
refl 8998
law 9036
subst 9001 8997 8793 9035 9037
+ 8989 1
+ 51 9030
= 9039 9040
spec 7412 8984 7413
spec 9041 8992 9042
subst 8996 8998 8794 9038 9043
* 51 8985
* 1 8985
+ 9045 9046
* 51 8989
* 5 8989
+ 9048 9049
= 9050 1
+ 8985 9046
+ 8989 9049
= 9053 9039
= 9049 1
* 1 8984
+ 52 9056
* 5 8988
+ 5368 9058
= 9059 1
+ 1 9056
+ 5 9058
= 9062 8
= 9058 1
* 1 8983
+ 8778 9065
* 5 8987
+ 439 9067
= 9068 8850
* 5 8
+ 439 59
= 9070 9071
spec 73 1 5422
spec 9072 8778 9073
refl 9066
law 9075
subst 9069 9065 8788 9074 9076
spec 9072 8983 9073
subst 9064 9066 8789 9077 9078
refl 9061
law 9080
subst 9063 9056 8789 9079 9081
+ 1 9058
= 9059 9083
refl 9057
law 9085
subst 9084 52 1 5430 9086
subst 9060 9061 8992 9082 9087
spec 5437 8984 5438
subst 9055 9057 8992 9088 9089
refl 9052
law 9091
subst 9054 9046 8992 9090 9092
+ 1 9049
= 9050 9094
= 9048 1
* 51 8984
+ 7537 9097
* 51 8988
+ 7537 9099
= 9100 1
+ 51 9097
+ 51 9099
= 9103 317
= 9099 1
* 51 8983
+ 55 9106
* 51 8987
+ 218 9108
= 9109 1
+ 1 9106
+ 5 9108
= 9112 8
= 9108 1
* 51 8778
+ 55 9115
* 51 439
+ 218 9117
= 9118 1
+ 1 9115
+ 5 9117
= 9121 8
spec 56 8778 1046
refl 9120
law 9124
subst 9122 9115 8778 9123 9125
+ 1 9117
= 9118 9127
refl 9116
law 9129
subst 9128 55 1 5940 9130
subst 9119 9120 8983 9126 9131
spec 6839 1 6840
spec 6838 8778 9133
subst 9114 9116 8983 9132 9134
refl 9111
law 9136
subst 9113 9106 8983 9135 9137
+ 1 9108
= 9109 9139
refl 9107
law 9141
subst 9140 55 1 5940 9142
subst 9110 9111 8984 9138 9143
spec 6838 8983 9133
subst 9105 9107 8984 9144 9145
refl 9102
law 9147
subst 9104 9097 8984 9146 9148
+ 1 9099
= 9100 9150
refl 9098
law 9152
subst 9151 7537 51 7552 9153
subst 9101 9102 8985 9149 9154
spec 7559 8984 7560
subst 9096 9098 8985 9155 9156
refl 9047
law 9158
subst 9095 9045 8985 9157 9159
subst 9051 9052 8993 9093 9160
spec 5540 1 5541
spec 5539 8985 9162
subst 8991 9047 8993 9161 9163
subst 8991 8993 8794 9044 9164
* 317 8796
* 5536 8799
= 9167 5537
= 8799 1
* 317 317
* 5536 5536
= 9171 1
+ 317 8983
spec 7411 8983 8005
* 1 317
+ 7557 9175
* 51 5536
* 5 5536
+ 9177 9178
= 9179 1
+ 317 9175
+ 5536 9178
= 9182 7410
= 9178 1
+ 52 8778
+ 5368 439
+ 1 439
= 9186 9187
refl 9185
law 9189
subst 9188 52 1 5430 9190
spec 5437 1 5438
subst 9184 9185 8983 9191 9192
refl 9181
law 9194
subst 9183 9175 8983 9193 9195
+ 1 9178
= 9179 9197
= 9177 1
+ 7537 218
= 9200 1
+ 51 55
+ 51 218
= 9203 317
refl 9202
law 9205
subst 9204 55 1 5940 9206
+ 1 218
= 9200 9208
refl 7558
law 9210
subst 9209 7537 51 7552 9211
subst 9201 9202 317 9207 9212
spec 7559 1 7560
subst 9199 7558 317 9213 9214
refl 9176
law 9216
subst 9198 7557 317 9215 9217
subst 9180 9181 9173 9196 9218
spec 5539 317 9162
subst 9172 9176 9173 9219 9220
subst 9172 9173 8985 9174 9221
* 317 193
* 5536 6
= 9224 5537
refl 9223
law 9226
subst 9225 193 317 8028 9227
* 1 6
= 8799 9229
refl 8796
law 9231
subst 9230 193 317 8028 9232
subst 9169 9223 9170 9228 9233
subst 9169 9170 8985 9222 9234
refl 9166
law 9236
subst 9168 8796 8985 9235 9237
* 1 8799
= 8800 9239
refl 8797
law 9241
subst 9240 193 317 8028 9242
subst 8982 9166 8986 9238 9243
subst 8982 8986 8794 9165 9244
refl 8798
law 9246
subst 8981 8797 8794 9245 9247
subst 8803 8963 8804 8980 9248
subst 8803 8804 8795 8962 9249
subst 8802 8798 8795 9250 9247
+ 51 317
+ 51 8983
* 9252 9253
+ 51 5536
+ 51 8987
* 9255 9256
= 9257 1
+ 1 8992
+ 51 9259
+ 9253 9260
+ 5 8994
+ 51 9262
+ 9256 9263
= 9264 1
+ 8983 9260
+ 51 9266
+ 8987 9263
+ 51 9268
= 9269 317
= 9268 1
+ 8778 9260
+ 1 9272
+ 439 9263
+ 5 9274
= 9275 8
= 9274 1
+ 8778 9259
+ 51 9278
+ 439 9262
+ 51 9280
= 9281 317
= 9280 1
spec 9016 8992 9017
subst 9283 9010 8792 9021 9284
refl 9279
law 9286
subst 9282 9278 8792 9285 9287
spec 8852 9259 8859
subst 9277 9279 8820 9288 9289
refl 9273
law 9291
subst 9276 9272 8820 9290 9292
spec 9023 9260 9024
subst 9271 9273 8821 9293 9294
subst 9271 8821 8794 8822 9295
refl 9267
law 9297
subst 9270 9266 8794 9296 9298
+ 9256 1
+ 51 9022
= 9300 9301
spec 7412 8983 7413
spec 9302 9260 9303
subst 9265 9267 8795 9299 9304
* 51 9253
* 317 9253
+ 9306 9307
* 51 9256
* 5536 9256
+ 9309 9310
= 9311 1
+ 9253 9307
+ 9256 9310
= 9314 9300
= 9310 1
+ 1 8788
+ 9253 9317
+ 5 8805
+ 9256 9319
= 9320 1
+ 8983 9317
+ 51 9322
+ 8987 9319
+ 51 9324
= 9325 317
= 9324 1
+ 8778 9317
+ 1 9328
+ 439 9319
+ 5 9330
= 9331 8
spec 9016 8788 9017
refl 9329
law 9334
subst 9332 9328 8992 9333 9335
spec 9023 9317 9024
subst 9327 9329 9259 9336 9337
refl 9323
law 9339
subst 9326 9322 9259 9338 9340
spec 9302 9317 9303
subst 9321 9323 9260 9341 9342
* 1 9253
+ 9306 9344
* 5 9256
+ 9309 9346
= 9347 1
+ 9253 9344
+ 9256 9346
= 9350 9300
= 9346 1
+ 52 9065
+ 5368 9067
= 9354 1
+ 1 9065
+ 5 9067
= 9357 8
refl 9356
law 9359
subst 9358 9065 8788 9074 9360
+ 1 9067
= 9354 9362
refl 9353
law 9364
subst 9363 52 1 5430 9365
subst 9355 9356 9317 9361 9366
spec 5437 8983 5438
subst 9352 9353 9317 9367 9368
refl 9349
law 9370
subst 9351 9344 9317 9369 9371
+ 1 9346
= 9347 9373
= 9309 1
+ 7537 9106
+ 7537 9108
= 9377 1
+ 51 9106
+ 51 9108
= 9380 317
refl 9379
law 9382
subst 9381 9106 8983 9135 9383
= 9377 9139
refl 9376
law 9386
subst 9385 7537 51 7552 9387
subst 9378 9379 9253 9384 9388
spec 7559 8983 7560
subst 9375 9376 9253 9389 9390
refl 9345
law 9392
subst 9374 9306 9253 9391 9393
subst 9348 9349 9318 9372 9394
spec 5539 9253 9162
subst 9316 9345 9318 9395 9396
subst 9316 9318 9260 9343 9397
refl 9313
law 9399
subst 9315 9307 9260 9398 9400
+ 1 9310
= 9311 9402
refl 9308
law 9404
subst 9403 9306 9253 9391 9405
subst 9312 9313 9261 9401 9406
* 9255 1
+ 55 5537
= 9408 9409
spec 5540 317 5541
spec 9410 9253 9411
subst 9258 9308 9261 9407 9412
subst 9258 9261 8795 9305 9413
* 193 1
s 9415
* 9252 9416
* 9255 8785
= 9418 9408
= 8785 1
+ 8983 51
+ 8987 51
= 9422 1
+ 51 8778
+ 1 9424
spec 6871 8778 6873
+ 8778 51
+ 1 9427
+ 439 51
+ 5 9429
= 9430 8
= 8850 9187
spec 15 8778 1046
spec 9432 51 9433
refl 9428
law 9435
subst 9431 9427 9424 9434 9436
spec 9023 51 9024
subst 9423 9428 9425 9437 9438
subst 9423 9425 9253 9426 9439
s 8983
= 1 9422
+ 8983 0
s 9443
+ 8987 0
s 9445
= 9446 193
add0 8983
law 9448
refl 9444
law 9450
subst 9447 9443 8983 9449 9451
addS 8983 0
law 9453
subst 9423 9444 9441 9452 9454
refl 9421
law 9456
subst 9442 9421 9441 9455 9457
= 8785 193
= 8784 1
* 317 1
* 5536 5
= 9462 1
+ 55 8778
+ 218 439
= 9465 9187
refl 9464
law 9467
subst 9466 55 1 5940 9468
spec 5539 1 9162
subst 9463 9464 8983 9469 9470
= 8784 64
refl 9415
law 9473
subst 9472 193 317 8028 9474
subst 9460 9461 8983 9471 9475
refl 9416
law 9477
subst 9459 9415 8983 9476 9478
subst 9420 9441 9421 9458 9479
subst 9420 9421 9253 9440 9480
refl 9417
law 9482
subst 9419 9416 9253 9481 9483
* 1 8785
= 8786 9485
s 193
= 8783 1
+ 317 51
+ 5536 51
= 9490 1
+ 51 8009
+ 51 7977
= 9493 317
refl 9492
law 9495
subst 9494 8009 317 8011 9496
spec 7411 51 8005
subst 9491 9492 9252 9497 9498
s 317
= 1 9490
+ 317 0
s 9502
+ 5536 0
s 9504
= 9505 193
add0 317
law 9507
refl 9503
law 9509
subst 9506 9502 317 9508 9510
addS 317 0
law 9512
subst 9491 9503 9500 9511 9513
refl 9489
law 9515
subst 9501 9489 9500 9514 9516
= 8783 193
refl 9487
law 9519
subst 9518 193 317 8028 9520
subst 9488 9500 9489 9517 9521
subst 9488 9489 9252 9499 9522
* 9487 9416
refl 9524
law 9525
subst 9486 9487 9252 9523 9526
subst 8787 9417 9254 9484 9527
subst 8787 9254 8795 9414 9528
subst 8787 8795 8798 9251 9529
subst 8781 193 5 8782 9530
mp 8774 8775 9531
intro 9532
mp 8771 1046 9533
intro 9534
gen 9535
mp 196 8764 9536
intro 9537
dne 9538
intro 9539
gen 9540
mp 447 8762 9541
intro 9542
spec 198 1 1046
= 0 1
imp 9545 89
imp 383 9546
spec 189 0 1046
spec 9547 1 9548
mp 383 9549 1046
subst 2337 1 0 1046 2339
mp 9545 9550 9551
intro 9552
mp 192 9544 9553
intro 9554
gen 9555
mp 438 9543 9556
intro 9557
= 8 237
imp 9559 89
all 9560
imp 9561 89
imp 9562 422
imp 383 9563
all 9564
imp 9565 426
imp 9566 89
imp 9567 89
imp 383 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 434 9573
all 9574
= 8 0
imp 9576 89
all 9577
imp 9578 89
imp 9579 422
imp 383 9580
all 9581
imp 9582 200
imp 9583 89
imp 9584 89
imp 383 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
ind 434
= 59 168
imp 9592 89
all 9593
imp 9594 89
imp 9579 9595
imp 383 9596
all 9597
imp 102 89
imp 9598 9599
imp 9600 89
imp 9601 89
imp 321 9602
imp 9603 89
spec 9588 193 1046
mp 321 1046 7942
= 317 0
imp 9607 89
all 9608
imp 9609 89
spec 181 0 1046
imp 108 383
imp 379 9612
all 9613
spec 125 51 1046
spec 9614 1 9615
spec 9613 0 9616
mp 383 9617 1046
mp 9579 9618 1046
mp 9610 9611 9619
intro 9620
dne 9621
intro 9622
intro 9623
gen 9624
mp 9598 1046 9625
mp 102 9626 3916
intro 9627
mp 9601 9606 9628
intro 9629
mp 9604 9605 9630
intro 9631
mp 9590 9591 9632
= 8 642
imp 9634 89
all 9635
imp 9636 89
imp 9637 422
imp 383 9638
all 9639
imp 716 89
imp 9640 9641
imp 9642 89
imp 9643 89
imp 383 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
* 5 168
= 317 9650
imp 9651 89
all 9652
imp 9653 89
* 17 237
= 59 9655
imp 9656 89
all 9657
imp 9658 89
imp 9562 9659
imp 383 9660
all 9661
= 113 9650
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9662 9667
imp 9668 89
imp 9669 89
imp 9654 9670
imp 9671 89
spec 9647 9229 1046
= 317 168
imp 9674 89
all 9675
imp 9676 89
spec 390 1 1046
spec 389 6 9678
mp 383 9679 1046
spec 321 5 1046
mp 9677 9680 9681
mp 9654 1046 9682
= 1 168
imp 9684 89
= 70 112
imp 9686 89
all 9687
imp 9688 89
= 70 148
imp 9690 89
all 9691
imp 9692 89
imp 9689 9693
spec 403 1 1046
spec 402 5 9695
spec 9694 168 9696
imp 463 514
imp 383 9698
spec 9699 1 1046
mp 383 9700 1046
spec 405 17 2289
spec 209 168 2287
mp 9562 9703 1046
mp 9685 9704 1046
mp 326 9702 9705
mp 418 9701 9706
mp 422 9697 9707
mp 9659 1046 9708
intro 9709
= 64 9650
spec 9657 5 1046
= 7365 9655
subst 2337 1 168 1046 2339
* 1 237
= 327 9715
spec 66 168 1046
spec 9716 5 9717
subst 9713 168 1 9714 9718
mp 9711 9712 9719
intro 9720
mp 9659 1046 9721
intro 9722
mp 9685 9710 9723
intro 9724
dne 9725
intro 9726
intro 9727
gen 9728
mp 9662 1046 9729
= 8 9650
imp 9731 89
all 9732
imp 9733 89
spec 3033 1 3034
spec 4825 9229 9735
mp 121 9736 1046
spec 413 1 1046
spec 412 6 9738
mp 9677 9739 9681
mp 9734 9737 9740
mp 9666 9730 9741
intro 9742
mp 9669 9683 9743
intro 9744
mp 9672 9673 9745
intro 9746
intro 9747
mp 121 1046 1046
intro 9749
intro 9750
mp 427 1046 9751
intro 9752
dne 9753
mp 121 9748 9754
intro 9755
mp 425 1046 1046
intro 9757
intro 9758
mp 427 1046 9759
intro 9760
dne 9761
mp 425 9756 9762
intro 9763
mp 428 1046 1046
intro 9765
intro 9766
mp 430 1046 9767
intro 9768
dne 9769
mp 428 9764 9770
intro 9771
mp 430 1046 3212
intro 9773
dne 9774
mp 383 9772 9775
intro 9776
mp 431 9777 1046
mp 9649 1046 9778
intro 9779
gen 9780
mp 433 1046 9781
intro 9782
dne 9783
intro 9784
gen 9785
mp 9575 9633 9786
gen 9787
mp 436 9558 9788
intro 9789
+ 5371 1
= 9791 69
imp 9792 89
all 9793
imp 9794 89
= 25 5371
imp 9796 89
all 9797
imp 9798 89
= 113 6223
imp 9800 89
all 9801
imp 9802 89
+ 6223 1
= 9804 5
imp 9805 89
all 9806
imp 9807 89
imp 9808 121
imp 9803 9809
spec 4826 5368 4827
spec 9810 59 9811
= 5 5368
spec 4666 5368 4667
= 1 5371
refl 5368
law 9816
subst 9815 5368 5 5394 9817
mp 9813 9814 9818
mp 9799 9812 9819
= 9804 148
imp 9821 89
all 9822
imp 9823 89
imp 383 9824
imp 7062 9825
= 147 6234
imp 9827 89
all 9828
imp 9829 89
imp 108 9830
imp 4876 9831
all 9832
= 2745 112
imp 9834 89
all 9835
imp 9836 89
* 244 17
+ 9838 1
= 9839 148
imp 9840 89
all 9841
imp 9842 89
imp 108 9843
imp 9837 9844
all 9845
all 9846
spec 157 5 1046
spec 9847 5 9848
spec 9833 51 9849
spec 9826 1 9850
mp 3247 9851 3249
mp 383 9852 1046
mp 9795 9820 9853
intro 9854
gen 9855
gen 9856
mp 414 9790 9857
intro 9858
+ 7979 1
= 9860 7977
imp 9861 89
all 9862
imp 9863 89
= 6101 18
imp 9865 89
all 9866
imp 9867 89
imp 9868 4823
all 9869
spec 166 5 1046
spec 9870 1 9871
spec 164 51 9872
= 169 7977
imp 9874 89
all 9875
imp 9876 89
= 9860 168
imp 9878 89
all 9879
imp 9880 89
+ 6386 1
= 9882 237
imp 9883 89
all 9884
imp 9885 89
= 9882 5
imp 9887 89
all 9888
imp 9889 89
imp 3305 9890
imp 9886 9891
+ 5549 1
= 9893 17
imp 9894 89
all 9895
imp 9896 89
= 9893 5
imp 9898 89
all 9899
imp 9900 89
imp 108 9901
imp 9897 9902
all 9903
spec 125 7977 1046
spec 9904 6 9905
spec 9892 8009 9906
= 7977 6
imp 7981 9890
spec 110 7977 1046
spec 9909 6 9910
refl 6
law 9912
subst 9684 6 5536 7998 9913
subst 7981 5536 6 9914 7978
mp 9908 9911 9915
mp 9881 9907 9916
= 7 7977
imp 9918 89
all 9919
imp 9920 89
= 746 168
imp 9922 89
all 9923
imp 9924 89
imp 186 3305
imp 9925 9926
spec 3314 193 3315
spec 9927 8009 9928
mp 173 9929 1046
= 193 8009
imp 8008 186
spec 110 193 1046
spec 9932 8009 9933
subst 8012 8009 317 8011 8026
subst 8008 317 8009 9935 8028
mp 9931 9934 9936
mp 9921 9930 9937
mp 9877 9917 9938
mp 9864 9873 9939
intro 9940
gen 9941
gen 9942
mp 407 9859 9943
intro 9944
= 5881 448
imp 9946 89
all 9947
imp 9948 89
* 112 64
= 9950 69
spec 9947 64 1046
* 127 6033
= 9953 1
* 392 5
* 6234 17
= 9956 7365
refl 9955
law 9958
subst 9957 392 17 1046 9959
= 1 9956
spec 6743 1 6744
spec 6269 5 9962
subst 9961 9955 9950 9963 9959
subst 9954 9955 69 9960 9964
mp 9951 9952 9965
intro 9966
mp 9949 1046 9967
intro 9968
gen 9969
mp 395 1046 9970
intro 9971
dne 9972
intro 9973
gen 9974
gen 9975
gen 9976
mp 404 9945 9977
intro 9978
+ 7537 1
= 9980 69
imp 9981 89
all 9982
imp 9983 89
= 317 7537
imp 9985 89
all 9986
imp 9987 89
= 9980 5
imp 9989 89
all 9990
imp 9991 89
imp 9992 383
imp 9988 9993
spec 9614 7537 9615
spec 9994 59 9995
= 51 7537
= 51 1
imp 9998 383
spec 110 51 1046
spec 9999 7537 10000
= 1 7537
refl 7537
law 10003
subst 10002 7537 51 7552 10004
mp 9997 10001 10005
mp 9988 9996 10006
= 9980 148
imp 10008 89
all 10009
imp 10010 89
imp 383 10011
imp 576 10012
= 4895 6234
imp 10014 89
all 10015
imp 10016 89
imp 108 10017
imp 459 10018
all 10019
spec 4910 5 4911
spec 10020 51 10021
spec 10013 1 10022
mp 379 10023 1046
mp 383 10024 1046
mp 9984 10007 10025
intro 10026
intro 10027
gen 10028
gen 10029
mp 391 9979 10030
intro 10031
imp 355 89
all 10033
= 3934 17
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 697 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
* 193 5
spec 339 10045 1046
spec 10044 17 10046
imp 1112 89
spec 1111 1 1046
imp 3941 705
* 480 1
+ 10051 5
= 10052 254
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 1116 10057
imp 10058 89
imp 10059 1125
all 10060
= 348 261
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 346 10066
imp 10067 89
imp 10068 1135
all 10069
all 10070
spec 368 112 1046
spec 10071 17 10072
spec 10061 5 10073
spec 10050 1 10074
mp 355 10075 1046
mp 364 10049 10076
intro 10077
mp 10048 1046 10078
intro 10079
gen 10080
mp 10034 10047 10081
intro 10082
dne 10083
gen 10084
gen 10085
gen 10086
mp 375 10032 10087
intro 10088
mp 354 1046 4060
intro 10090
dne 10091
mp 346 1046 10092
mp 352 1046 1046
intro 10094
intro 10095
mp 354 1046 10096
intro 10097
dne 10098
spec 248 1 1046
= 244 1
= 1 4073
subst 10102 348 127 1046 4084
subst 10101 348 357 4085 10103
mp 358 10100 10104
intro 10105
mp 250 1046 10106
intro 10107
gen 10108
mp 351 10099 10109
intro 10110
dne 10111
mp 361 10093 10112
intro 10113
intro 10114
gen 10115
gen 10116
gen 10117
gen 10118
mp 369 10089 10119
intro 10120
= 328 168
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 326 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 338 10131
all 10132
= 7 168
imp 10134 89
all 10135
imp 10136 89
+ 8765 5
= 10138 0
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
ind 338
+ 58 0
= 10150 0
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
imp 321 10155
imp 10156 89
spec 10146 0 1046
* 193 0
+ 10159 0
= 10160 0
spec 10152 0 1046
* 6 0
+ 10163 0
= 10164 1
mul0 193
law 10166
add0 10159
law 10168
subst 10165 10159 0 10167 10169
mp 10161 10162 10170
intro 10171
mp 10154 9606 10172
intro 10173
mp 10157 10158 10174
intro 10175
mp 10148 10149 10176
+ 652 5
= 10178 237
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 7036 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
mp 332 1046 1046
intro 10189
intro 10190
mp 334 1046 10191
intro 10192
dne 10193
+ 4125 5
= 10195 642
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 970 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
= 6 237
imp 10206 89
s 168
+ 10208 1
= 10209 642
imp 10210 89
all 10211
imp 10212 89
+ 652 168
= 10214 237
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10213 10219
imp 10220 89
spec 10203 6 1046
imp 7976 89
= 2170 5
imp 10224 89
all 10225
imp 10226 89
imp 10223 10227
imp 3305 10228
spec 210 6 1046
spec 10229 237 10230
mp 3255 10231 1046
mp 10207 10232 1046
mp 10213 1046 10233
+ 327 6
= 10235 168
spec 10216 1 1046
+ 649 168
= 10238 1
s 328
s 4107
= 10241 193
refl 10240
law 10243
subst 10242 328 17 1046 10244
addS 327 5
law 10246
subst 10239 10240 168 10245 10247
mp 10236 10237 10248
intro 10249
mp 10218 10234 10250
intro 10251
mp 10221 10222 10252
intro 10253
mp 10205 1046 10254
intro 10255
+ 652 0
= 10257 237
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 4884 10262
imp 10263 89
spec 10203 0 1046
spec 321 112 1046
mp 4884 1046 10266
* 237 193
+ 10268 0
= 10269 168
spec 10259 193 1046
+ 4555 0
= 10272 1
+ 327 237
= 4395 1
+ 64 1
+ 64 168
= 10276 10277
= 1 642
subst 9684 6 237 1046 9913
refl 237
law 10281
subst 10279 237 6 10280 10282
+ 58 6
refl 10284
law 10285
subst 10278 6 237 10283 10286
subst 10275 10235 168 10248 10287
mulS 237 1
law 10289
add0 10268
law 10291
subst 10273 10268 10274 10290 10292
subst 10273 10274 168 10288 10293
mp 10270 10271 10294
intro 10295
mp 10261 10267 10296
intro 10297
mp 10264 10265 10298
intro 10299
mp 10205 1046 10300
intro 10301
mp 10207 10256 10302
intro 10303
dne 10304
mp 10205 1046 10305
intro 10306
gen 10307
mp 331 10194 10308
intro 10309
dne 10310
intro 10311
mp 334 1046 4284
intro 10313
dne 10314
mp 326 10312 10315
mp 10188 1046 10316
intro 10317
gen 10318
mp 337 1046 10319
intro 10320
dne 10321
intro 10322
gen 10323
mp 10133 10177 10324
gen 10325
mp 340 10121 10326
intro 10327
imp 97 321
spec 175 0 1046
spec 10329 1 10330
mp 97 10331 7018
gen 10332
mp 322 10328 10333
intro 10334
= 51 225
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 223 10340
imp 10341 89
= 51 246
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 243 10347
imp 10348 89
= 7 483
imp 10350 89
all 10351
imp 10352 89
+ 2301 5
= 254 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 10353 10359
imp 10360 89
= 51 281
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 279 10366
imp 10367 89
imp 10368 89
imp 10361 10369
imp 10370 89
imp 10371 89
imp 10349 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 236 10380
all 10381
imp 10382 89
imp 10342 10383
imp 10384 89
imp 10385 89
imp 10342 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
spec 312 51 1046
s 7537
= 217 10393
imp 10394 89
all 10395
imp 10396 89
* 1 10393
+ 10398 51
= 51 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10397 10404
imp 10405 89
* 237 51
s 10407
= 169 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 17
= 51 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
* 273 51
s 10422
= 272 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 69
= 51 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
imp 10436 89
imp 705 10437
imp 10438 89
imp 10439 89
imp 10421 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 236 10448
all 10449
imp 10450 89
imp 10406 10451
imp 10452 89
imp 10453 89
imp 10406 10454
imp 10455 89
spec 10389 51 1046
= 216 10393
= 216 1
= 217 5
imp 10460 89
all 10461
imp 10462 89
imp 10459 10463
spec 110 216 1046
spec 10464 10393 10465
+ 51 51
= 1 10393
= 10393 1
= 1 10467
= 10467 1
+ 51 0
s 10472
= 10473 193
add0 51
law 10475
refl 10473
law 10477
subst 10474 10472 51 10476 10478
addS 51 0
law 10480
subst 10471 10473 216 10479 10481
refl 10467
law 10483
subst 10470 10467 216 10482 10484
= 10393 193
refl 10393
law 10487
subst 10486 7537 51 7552 10488
subst 10469 216 10467 10485 10489
subst 10468 10393 10467 10490 10488
subst 10459 10467 10393 10491 10485
mp 10458 10466 10492
mp 10397 1046 10493
* 0 10393
+ 10495 51
= 51 10496
spec 10401 0 1046
= 1 10496
= 10496 1
+ 0 51
spec 3 51 1046
= 10496 8009
= 10495 1
* 0 10467
spec 49 10467 1046
= 10495 48
refl 10495
law 10508
subst 10507 10393 10467 10490 10509
subst 10504 10505 0 10506 10510
refl 10496
law 10512
subst 10503 10495 0 10511 10513
subst 10500 10501 51 10502 10514
subst 10499 10496 51 10515 10513
mp 10497 10498 10516
intro 10517
mp 10403 10494 10518
intro 10519
mp 10406 1046 10520
mp 10450 10521 7024
intro 10522
mp 10453 10521 10523
intro 10524
mp 10456 10457 10525
intro 10526
mp 10391 10392 10527
intro 10528
gen 10529
gen 10530
mp 316 10335 10531
intro 10532
spec 3314 1 3315
spec 7012 5 10534
spec 3657 1 3658
mp 108 10536 1046
mp 187 10537 1046
mp 186 10535 10538
mp 204 10539 1046
mp 3296 3297 10540
intro 10541
dne 10542
intro 10543
intro 10544
gen 10545
gen 10546
mp 215 10533 10547
intro 10548
mp 192 9544 1046
= 643 112
imp 10551 89
all 10552
imp 10553 89
spec 10552 1 1046
+ 642 5
= 10556 1
= 1 133
refl 135
law 10559
subst 10558 135 17 1046 10560
subst 5185 17 135 10561 5192
= 10556 128
+ 51 3040
+ 112 193
+ 127 6
= 1 10566
= 10566 1
+ 112 317
+ 127 5536
= 10570 1
+ 51 113
+ 51 2850
= 10573 317
spec 5774 1 5775
refl 10572
law 10576
subst 10574 113 3040 10575 10577
+ 127 317
+ 51 128
= 10579 10580
spec 5786 51 5787
spec 10581 1 10582
subst 10571 10572 10564 10578 10583
= 10566 128
refl 10565
law 10586
subst 10585 193 317 8028 10587
subst 10568 10569 10564 10584 10588
subst 10567 10565 10564 10589 10587
+ 6178 1
+ 5517 5
= 10592 1
+ 5517 1
= 10594 10580
spec 7412 112 7413
spec 10595 1 10596
subst 10593 10572 10564 10578 10597
= 10556 13
refl 746
law 10600
subst 10599 237 6178 6404 10601
subst 10557 10591 10564 10598 10602
subst 10557 10564 10565 10590 10603
subst 10563 193 5 8782 10604
subst 10557 135 17 10562 10605
mp 7007 10555 10606
intro 10607
mp 10554 1046 10608
intro 10609
gen 10610
mp 196 10550 10611
intro 10612
dne 10613
mp 7010 1046 10614
intro 10615
= 112 1
= 112 113
= 1 6390
refl 7984
law 10620
subst 10619 7984 17 8400 10621
subst 10618 0 1 9551 10622
subst 10617 25 5 1046 10623
mp 37 1046 10624
intro 10625
dne 10626
mp 7010 1046 10627
intro 10628
mp 192 10616 10629
intro 10630
dne 10631
mp 7010 1046 10632
intro 10633
gen 10634
mp 107 1046 10635
intro 10636
dne 10637
intro 10638
intro 10639
gen 10640
gen 10641
mp 211 10549 10642
intro 10643
imp 186 89
= 8 168
imp 10646 89
all 10647
imp 10648 89
imp 10645 10649
all 10650
imp 206 10651
all 10652
imp 97 89
imp 10654 9579
all 10655
ind 206
mp 97 1046 7018
intro 10658
dne 10659
intro 10660
gen 10661
mp 10656 10657 10662
= 25 237
imp 10664 89
all 10665
imp 10666 89
spec 175 1 1046
spec 174 17 10668
imp 9641 463
spec 10670 1 1046
= 643 6
imp 10672 89
all 10673
imp 10674 89
imp 716 10675
spec 175 17 1046
spec 10676 1 10677
mp 121 10678 1046
subst 2218 193 5 8782 10679
mp 7010 1046 10680
intro 10681
mp 426 10671 10682
mp 418 10669 10683
subst 9637 193 5 8782 10684
mp 10667 1046 10685
intro 10686
gen 10687
mp 196 10550 10688
intro 10689
dne 10690
mp 10649 1046 10691
intro 10692
spec 97 6 1046
subst 9562 0 1 9551 10694
mp 10649 1046 10695
intro 10696
mp 192 10693 10697
intro 10698
dne 10699
intro 10700
gen 10701
intro 10702
gen 10703
mp 10653 10663 10704
mp 207 10644 10705
intro 10706
= 193 0
imp 10708 89
= 6 193
imp 10710 89
all 10711
imp 10712 89
imp 10709 10713
imp 198 10714
all 10715
= 0 0
imp 10717 89
= 0 193
imp 10719 89
all 10720
imp 10721 89
imp 10718 10722
ind 198
refl 0
law 10725
mp 10717 1046 10726
intro 10727
dne 10728
intro 10729
mp 10723 10724 10730
= 193 193
spec 10711 1 1046
refl 193
law 10734
mp 10732 10733 10735
intro 10736
intro 10737
intro 10738
gen 10739
mp 10716 10731 10740
mp 199 10707 10741
intro 10742
mp 186 10535 1046
spec 110 1 1046
spec 109 5 10745
subst 3688 5 1 1046 3690
mp 2337 10746 10747
mp 204 10744 10748
mp 3296 3297 10749
intro 10750
intro 10751
gen 10752
gen 10753
mp 190 10743 10754
intro 10755
nz 1
law 10757
+ 5 193
= 10759 7982
+ 1 6
= 10761 8014
= 6 0
imp 10762 10763
+ 1 168
= 10765 13
= 168 5
imp 10766 10767
all 10768
spec 46 193 1046
spec 10769 0 10770
spec 10764 5 10771
+ 17 6
= 10773 1
= 1 7984
refl 7982
law 10776
subst 10775 7982 5 7988 10777
subst 7960 5 7982 10778 1046
+ 17 5536
= 10780 1
+ 17 317
= 10782 7970
spec 5627 51 5628
spec 10783 1 10784
subst 10781 6870 7957 7968 10785
= 10773 25
refl 10759
law 10788
subst 10787 193 317 8028 10789
subst 10774 6869 7957 10786 10790
subst 10774 7957 7 8003 10791
subst 10774 7 7982 10779 10792
mp 10760 10772 10793
mp 10708 10758 10794
mp 89 1046 10795
intro 10796
gen 10797
mp 179 1046 10798
intro 10799
dne 10800
intro 10801
gen 10802
mp 182 10756 10803
intro 10804
spec 9923 1 1046
+ 237 5
= 10807 193
= 1 135
refl 25
law 10810
subst 10809 25 5 1046 10811
subst 3688 5 25 10812 3690
= 10807 1
+ 51 42
s 25
s 135
= 1 10817
= 10817 1
+ 42 51
+ 5 112
+ 10821 51
= 10822 1
+ 1 7961
spec 6871 17 6873
+ 1 7979
+ 5 6386
= 10827 8
refl 10826
law 10829
subst 10828 7979 7961 8395 10830
+ 10821 1
= 10832 5625
spec 22 17 5317
spec 10833 51 10834
subst 10823 10826 10824 10831 10835
subst 10823 10824 10815 10825 10836
s 42
= 1 10822
+ 42 0
s 10840
+ 10821 0
s 10842
= 10843 193
add0 42
law 10845
refl 10841
law 10847
subst 10844 10840 42 10846 10848
addS 42 0
law 10850
subst 10823 10841 10838 10849 10851
refl 10820
law 10853
subst 10839 10820 10838 10852 10854
= 10817 193
spec 3041 1 3042
refl 10816
law 10858
subst 10856 25 42 10857 10859
subst 10819 10838 10820 10855 10860
subst 10819 10820 10815 10837 10861
subst 10818 10816 10815 10862 10859
+ 6178 5
= 10864 1
+ 51 135
= 10866 317
refl 7970
law 10868
subst 10867 25 42 10857 10869
= 10591 10572
spec 7412 17 7413
spec 10871 1 10872
subst 10865 7970 10815 10870 10873
= 10807 13
refl 169
law 10876
subst 10875 168 7961 8410 10877
subst 10814 7969 10815 10874 10878
subst 10814 10815 10816 10863 10879
subst 10808 25 5 10813 10880
mp 170 10806 10881
intro 10882
mp 9925 1046 10883
intro 10884
gen 10885
mp 107 1046 10886
intro 10887
dne 10888
intro 10889
gen 10890
gen 10891
mp 176 10805 10892
intro 10893
spec 130 1 1046
+ 113 5
= 10896 18
= 6101 113
= 2850 112
imp 10898 10899
= 2692 8
= 2691 5
imp 10901 10902
all 10903
spec 40 113 1046
spec 10904 17 10905
spec 10900 5 10906
+ 2850 17
= 10908 1
+ 1 10821
+ 133 5
= 1 10911
= 10911 1
+ 17 127
+ 10914 5
= 10915 1
+ 5 3040
spec 32 112 5643
+ 17 2850
= 10919 25
refl 5625
law 10921
subst 10920 113 3040 10575 10922
+ 10914 1
+ 17 128
= 10924 10925
spec 5274 112 5275
spec 10926 1 10927
subst 10916 5625 10917 10923 10928
subst 10916 10917 10910 10918 10929
= 10911 13
spec 5774 5 5775
refl 159
law 10933
subst 10931 135 10821 10932 10934
subst 10913 10832 10910 10930 10935
subst 10912 159 10910 10936 10934
+ 3040 5
+ 5 127
+ 10939 17
= 10940 1
+ 1 135
+ 5 133
= 10943 8
refl 10942
law 10945
subst 10944 135 10821 10932 10946
+ 10939 1
= 10948 5795
spec 22 112 5317
spec 10949 5 10950
subst 10941 10942 10910 10947 10951
= 10908 42
refl 10896
law 10954
subst 10953 113 3040 10575 10955
subst 10909 10938 10910 10952 10956
subst 10909 10910 159 10937 10957
subst 10909 159 18 1046 10958
mp 10897 10907 10959
mp 114 10895 10960
intro 10961
mp 132 1046 10962
intro 10963
gen 10964
mp 162 1046 10965
intro 10966
dne 10967
intro 10968
gen 10969
gen 10970
gen 10971
mp 167 10894 10972
intro 10973
+ 1258 1
= 10975 146
imp 10976 89
all 10977
imp 10978 89
* 254 127
+ 10980 1
= 10981 1258
imp 10982 89
all 10983
imp 10984 89
+ 6009 5881
+ 1258 10986
= 10987 146
spec 10983 10986 1046
+ 6034 64
+ 10980 10990
= 10991 6527
= 1 5155
refl 558
law 10994
subst 10993 558 127 1046 10995
subst 4075 127 558 10996 4077
* 5155 5
+ 6034 10998
+ 10980 10999
* 5155 1
= 11000 11001
= 1 2850
refl 113
law 11004
subst 11003 113 17 1046 11005
subst 5185 17 113 11006 5192
= 11000 1
+ 6009 6149
+ 5198 11009
+ 64 11010
* 558 113
* 5155 2850
= 1 11013
= 11013 1
+ 5 244
* 11016 3040
+ 17 254
* 11018 10939
= 11019 1
+ 64 6009
+ 5198 6149
+ 11021 11022
+ 6033 6034
* 127 254
+ 5217 11025
+ 11024 11026
= 11027 1
+ 6009 11022
+ 64 11029
+ 6034 11026
+ 6033 11031
= 11032 6052
+ 6034 5244
+ 5217 7397
= 11034 11035
spec 8454 5198 8455
spec 11036 6149 11037
refl 11030
law 11039
subst 11033 11029 11010 11038 11040
+ 11024 1
+ 6033 7397
= 11042 11043
spec 6169 6009 6170
spec 11044 11022 11045
subst 11028 11030 11011 11041 11046
* 5 3040
* 244 3040
+ 11048 11049
* 17 10939
* 254 10939
+ 11051 11052
= 11053 1
+ 11021 11049
+ 11024 11052
= 11056 11042
= 11052 1
+ 5533 1258
+ 5854 10980
= 11060 1
+ 5198 1258
+ 5217 10980
= 11063 5244
spec 5861 112 5862
refl 11062
law 11066
subst 11064 1258 6149 11065 11067
+ 1 10980
= 11060 11069
refl 11059
law 11071
subst 11070 5533 5198 5863 11072
subst 11061 11062 11022 11068 11073
* 254 8
+ 5854 5860
= 11075 11076
* 261 8
* 261 5
+ 11079 8598
= 11078 11080
all 11081
spec 74 244 1046
spec 11082 1 11083
spec 11077 112 11084
subst 11058 11059 11022 11074 11085
refl 11055
law 11087
subst 11057 11049 11022 11086 11088
+ 1 11052
= 11053 11090
= 11051 1
+ 59 6009
+ 69 6034
= 11094 8274
refl 11093
law 11096
subst 11095 59 64 7457 11097
spec 5385 1 5386
spec 72 112 11099
subst 11092 11093 11021 11098 11100
refl 11050
law 11102
subst 11091 11048 11021 11101 11103
subst 11054 11055 11023 11089 11104
* 11018 1
+ 70 5860
= 11106 11107
* 135 1
+ 392 59
= 11109 11110
all 11111
spec 80 5 1046
spec 11112 244 11113
spec 11108 3040 11114
subst 11020 11050 11023 11105 11115
subst 11020 11023 11011 11047 11116
* 11016 113
* 11018 2850
= 11119 11106
refl 11118
law 11121
subst 11120 113 3040 10575 11122
* 1 2850
= 11013 11124
spec 5479 5 5480
refl 11012
law 11127
subst 11125 558 11016 11126 11128
subst 11015 11118 11017 11123 11129
subst 11015 11017 11011 11117 11130
subst 11014 11012 11011 11131 11128
+ 5198 6009
+ 64 11133
+ 6149 11134
+ 5217 6034
+ 6033 11136
+ 11025 11137
= 11138 1
+ 6149 11133
+ 64 11140
+ 11025 11136
+ 6033 11142
= 11143 6052
= 11142 1
+ 6149 6009
+ 5198 11146
+ 11025 6034
+ 5217 11148
= 11149 5244
+ 11025 1
+ 1 11025
= 11151 11152
spec 15 6149 1046
spec 11153 6009 11154
refl 11147
law 11156
subst 11150 11146 11009 11155 11157
+ 11025 5244
+ 5217 11151
= 11159 11160
* 244 261
+ 11162 8
+ 11162 1
+ 5 11164
= 11163 11165
all 11166
spec 34 6149 1046
spec 11167 5198 11168
spec 11161 6009 11169
subst 11145 11147 11010 11158 11170
refl 11141
law 11172
subst 11144 11140 11010 11171 11173
+ 11025 6052
+ 6033 11151
= 11175 11176
spec 11167 64 11168
spec 11177 11133 11178
subst 11139 11141 11011 11174 11179
* 558 1
+ 6009 11181
+ 6149 11182
+ 11025 10999
= 11184 11151
= 10999 1
+ 64 5198
+ 6009 11187
+ 6033 5217
+ 6034 11189
= 11190 1
+ 6009 5198
+ 64 11192
+ 6034 5217
+ 6033 11194
= 11195 6052
spec 8275 5198 8276
refl 11193
law 11198
subst 11196 11192 11133 11197 11199
+ 6034 6052
= 11201 11043
spec 8454 64 8455
spec 11202 5198 11203
subst 11191 11193 11134 11200 11204
= 10999 7397
= 10998 1
* 11016 1
* 11018 5
= 11209 1
+ 59 5533
+ 69 5854
= 11212 1
+ 64 5533
+ 6033 5854
= 11215 6052
refl 11214
law 11217
subst 11216 5533 5198 5863 11218
= 11212 5867
refl 11211
law 11221
subst 11220 59 64 7457 11222
subst 11213 11214 11187 11219 11223
spec 11108 1 11114
subst 11210 11211 11187 11224 11225
= 10998 64
refl 11181
law 11228
subst 11227 558 11016 11126 11229
subst 11207 11208 11187 11226 11230
refl 11182
law 11232
subst 11206 11181 11187 11231 11233
subst 11186 11188 11134 11205 11234
refl 11183
law 11236
subst 11185 11182 11134 11235 11237
+ 1 10999
= 11000 11239
+ 1258 11182
refl 11241
law 11242
subst 11240 1258 6149 11065 11243
subst 11008 11183 11135 11238 11244
subst 11008 11135 11011 11180 11245
subst 11008 11011 11012 11132 11246
subst 11002 113 17 11007 11247
subst 10992 558 127 10997 11248
mp 10988 10989 11249
intro 11250
mp 10985 1046 11251
intro 11252
gen 11253
mp 116 1046 11254
intro 11255
dne 11256
mp 10979 1046 11257
intro 11258
gen 11259
mp 131 1046 11260
intro 11261
dne 11262
intro 11263
intro 11264
gen 11265
gen 11266
gen 11267
gen 11268
mp 158 10974 11269
intro 11270
+ 244 112
+ 11272 1
= 11273 133
imp 11274 89
all 11275
imp 11276 89
+ 254 127
+ 11278 1
= 11279 11272
imp 11280 89
all 11281
imp 11282 89
+ 11272 8
= 11284 133
spec 11281 8 1046
+ 11278 18
= 11287 3040
+ 5155 1
= 11287 11289
= 11287 1
+ 112 244
+ 5 11292
+ 1 11293
+ 558 113
+ 5155 2850
= 1 11296
= 11296 1
+ 11016 3040
+ 11018 10939
= 11300 1
+ 1 11292
+ 5 11302
spec 32 11292 5643
+ 244 3040
+ 5 11305
+ 254 10939
+ 17 11307
= 11308 25
= 11307 1
+ 1 11272
+ 5 11278
= 11312 8
spec 5479 112 5480
refl 11311
law 11315
subst 11313 11272 11292 11314 11316
+ 254 8
+ 5 2757
= 11318 11319
+ 261 8
+ 5 2772
= 11321 11322
all 11323
spec 34 244 1046
spec 11324 1 11325
spec 11320 112 11326
subst 11310 11311 11302 11317 11327
refl 11306
law 11329
subst 11309 11305 11302 11328 11330
+ 11018 1
+ 17 2757
= 11332 11333
spec 5274 244 5275
spec 11334 3040 11335
subst 11301 11306 11303 11331 11336
subst 11301 11303 11294 11304 11337
+ 11016 113
+ 11018 2850
= 11340 11332
refl 11339
law 11342
subst 11341 113 3040 10575 11343
+ 1 2850
= 11296 11345
refl 11295
law 11347
subst 11346 558 11016 11126 11348
subst 11298 11339 11299 11344 11349
subst 11298 11299 11294 11338 11350
subst 11297 11295 11294 11351 11348
+ 11292 13
+ 127 254
+ 11354 5326
= 11355 1
+ 1 11016
+ 112 11357
+ 5 11018
+ 127 11359
= 11360 1
+ 112 11016
+ 1 11362
+ 127 11018
+ 5 11364
= 11365 8
+ 127 25
= 11367 10925
spec 5786 5 5787
spec 11368 244 11369
refl 11363
law 11371
subst 11366 11362 11293 11370 11372
spec 5796 11016 5797
subst 11361 11363 11294 11373 11374
+ 244 13
+ 112 11376
+ 254 5326
+ 127 11378
= 11379 128
= 11378 1
+ 1 558
+ 5 5155
= 11383 8
refl 11382
law 11385
subst 11384 558 11016 11126 11386
spec 11320 5 11326
subst 11381 11382 11357 11387 11388
refl 11377
law 11390
subst 11380 11376 11357 11389 11391
+ 11354 1
+ 127 2757
= 11393 11394
+ 558 1
= 11396 5783
all 11397
spec 23 112 1046
spec 11398 244 11399
spec 11395 13 11400
subst 11356 11377 11358 11392 11401
subst 11356 11358 11294 11375 11402
+ 11292 8
+ 11354 18
= 11405 11393
refl 11404
law 11407
subst 11406 8 13 5585 11408
+ 1 18
= 11287 11410
refl 11284
law 11412
subst 11411 11272 11292 11314 11413
subst 11291 11404 11353 11409 11414
subst 11291 11353 11294 11403 11415
subst 11291 11294 11295 11352 11416
subst 11290 113 17 11007 11417
subst 11288 558 127 10997 11418
mp 11285 11286 11419
intro 11420
mp 11283 1046 11421
intro 11422
gen 11423
mp 116 1046 11424
intro 11425
dne 11426
mp 11277 1046 11427
intro 11428
gen 11429
mp 131 1046 11430
intro 11431
dne 11432
intro 11433
intro 11434
gen 11435
gen 11436
gen 11437
gen 11438
mp 145 11271 11439
intro 11440
= 5794 17
spec 9835 8 1046
+ 244 18
= 11444 1
= 11444 13
= 1 2691
subst 11447 2850 112 1046 2857
refl 112
law 11449
subst 7201 112 2850 11448 11450
+ 1 10939
+ 2691 5
= 1 11453
= 11453 1
+ 3037 5
= 11456 1
+ 5 4109
spec 32 127 5643
+ 17 558
= 11460 25
spec 5550 1 5551
refl 5795
law 11463
subst 11461 128 4109 11462 11464
+ 3037 1
+ 17 2745
= 11466 11467
spec 5274 127 5275
spec 11468 1 11469
subst 11457 5795 11458 11465 11470
subst 11457 11458 11452 11459 11471
= 11453 13
spec 5550 5 5551
refl 6101
law 11475
subst 11473 2850 10939 11474 11476
subst 11455 10948 11452 11472 11477
subst 11454 6101 11452 11478 11476
+ 127 13
+ 244 5326
= 11481 1
+ 5 2691
= 11483 8
refl 11345
law 11485
subst 11484 2850 10939 11474 11486
all 11320
spec 34 127 1046
spec 11488 1 11489
spec 5785 5 11490
subst 11482 11345 11452 11487 11491
= 11444 2745
refl 5794
law 11494
subst 11493 8 13 5585 11495
subst 11445 11480 11452 11492 11496
subst 11445 11452 6101 11479 11497
subst 11446 2850 112 11451 11498
subst 11445 113 17 11007 11499
mp 11442 11443 11500
intro 11501
mp 9837 1046 11502
intro 11503
gen 11504
mp 116 1046 11505
intro 11506
dne 11507
mp 4823 1046 11508
intro 11509
gen 11510
mp 116 1046 11511
intro 11512
dne 11513
intro 11514
intro 11515
gen 11516
gen 11517
gen 11518
mp 126 11441 11519
intro 11520
= 7982 1
spec 106 0 1046
= 7984 1
subst 11524 5 1 1046 7988
mp 11522 11523 11525
intro 11526
intro 11527
gen 11528
gen 11529
mp 111 11521 11530
intro 11531
= 8009 193
spec 100 51 1046
= 1 6
subst 11535 193 317 8028 10735
subst 8013 317 193 11536 8011
mp 11533 11534 11537
intro 11538
gen 11539
mp 103 11532 11540
intro 11541
spec 95 1 1046
spec 3 1 1046
mp 3 11543 11544
intro 11545
gen 11546
mp 98 11542 11547
intro 11548
= 8014 1
spec 90 0 1046
mp 11550 11551 8018
intro 11552
gen 11553
mp 93 11549 11554
intro 11555
* 69 193
* 5 193
* 17 11558
= 11557 11559
imp 84 11560
all 11561
* 59 0
* 1 0
* 5 11564
= 11563 11565
ind 84
* 69 0
= 11568 1
* 5 0
* 17 0
= 11571 70
= 1 11570
mul0 1
law 11574
refl 11564
law 11576
subst 11573 11564 0 11575 11577
refl 11570
law 11579
subst 11572 0 11564 11578 11580
= 1 11571
mul0 5
law 11583
subst 11582 11570 0 11584 11580
subst 9545 11570 11565 11581 11585
mul0 59
law 11587
subst 11569 0 11565 11586 11588
mp 11566 11567 11589
* 448 6
= 11591 1
+ 82 69
* 448 5
+ 11594 448
= 11595 1
+ 83 69
+ 8704 448
= 11598 1
+ 59 5
* 17 11600
+ 69 17
* 112 11602
= 11603 392
* 17 6
= 1 11605
mulS 5 1
law 11607
refl 11558
law 11609
subst 11606 11558 11600 11608 11610
refl 11601
law 11612
subst 11604 11600 11558 11611 11613
= 1 11603
+ 69 1
* 112 11616
+ 8704 392
= 11617 11618
spec 6237 59 6238
spec 11619 5 11620
subst 11615 11601 11597 11621 11613
subst 11599 11601 11559 11614 11622
= 11595 7762
refl 11593
law 11625
subst 11624 82 83 1046 11626
subst 11596 11597 11559 11623 11627
mulS 69 1
law 11629
subst 11592 11593 11559 11628 11630
intro 11631
gen 11632
mp 11562 11590 11633
gen 11634
gen 11635
mp 87 11556 11636
intro 11637
+ 112 17
* 11639 5
= 11640 1
* 1 18
* 5 11639
= 11643 1
+ 7365 64
+ 6009 6033
= 11646 1
+ 70 64
+ 148 6033
+ 148 1
= 11649 11650
spec 66 1 1046
spec 65 5 11652
refl 11648
law 11654
subst 11651 64 59 11653 11655
+ 1 6033
= 11646 11657
spec 65 17 11652
refl 11645
law 11660
subst 11658 7365 70 11659 11661
subst 11647 11648 77 11656 11662
* 5 113
+ 6009 59
= 11664 11665
spec 73 17 5422
spec 11666 5 11667
subst 11644 11645 77 11663 11668
* 11639 1
* 1 11639
= 11670 11671
spec 66 18 1046
spec 11672 1 11673
subst 11641 11642 77 11669 11674
gen 11675
gen 11676
gen 11677
mp 81 11638 11678
intro 11679
* 17 10759
* 17 193
+ 69 11682
= 11681 11683
imp 72 11684
all 11685
* 5 8014
+ 59 11570
= 11687 11688
ind 72
* 17 7982
= 11691 1
= 69 1
+ 59 0
+ 69 0
= 11695 11616
refl 11694
law 11697
subst 11696 0 11570 11585 11698
= 1 11695
add0 59
law 11701
subst 11700 11694 59 11702 11698
subst 11693 11694 11688 11699 11703
= 11691 70
refl 11687
law 11706
subst 11705 8014 1 8018 11707
subst 11692 59 11688 11704 11708
mp 11689 11690 11709
* 112 10773
= 11711 1
* 17 9
s 18
* 112 11714
= 11715 1
+ 68 17
* 112 18
+ 11718 112
= 11719 1
+ 71 17
+ 448 148
+ 11722 112
= 11723 1
+ 70 17
+ 69 11725
+ 148 112
+ 448 11727
+ 448 1
= 11728 11729
* 112 6
= 1 11731
mulS 17 1
law 11733
refl 11682
law 11735
subst 11732 11682 11725 11734 11736
refl 11726
law 11738
subst 11730 11725 11682 11737 11739
+ 11722 1
+ 448 11650
= 11741 11742
+ 859 5
+ 11744 1
+ 859 8
= 11745 11746
all 11747
spec 23 69 1046
spec 11748 70 11749
spec 11743 17 11750
subst 11724 11726 11683 11740 11751
= 11719 3040
refl 11717
law 11754
subst 11753 68 71 1046 11755
subst 11720 11721 11683 11752 11756
mulS 17 8
law 11758
subst 11716 11717 11683 11757 11759
= 11711 392
addS 5 1
law 11762
refl 11681
law 11764
subst 11761 10759 9 11763 11765
subst 11712 11713 11683 11760 11766
intro 11767
gen 11768
mp 11686 11710 11769
gen 11770
gen 11771
mp 75 11680 11772
intro 11773
= 11558 10045
imp 65 11775
all 11776
= 11564 48
ind 65
= 11570 1
* 0 5
= 1 11781
spec 49 1 1046
refl 48
law 11784
subst 11782 48 0 11783 11785
subst 11780 0 48 11786 11575
mp 11778 11779 11787
= 11605 1
= 11602 1
+ 64 5
* 6 17
= 1 11792
spec 62 1 1046
spec 61 5 11794
refl 10045
law 11796
subst 11793 10045 11791 11795 11797
= 11602 42
refl 11600
law 11800
subst 11799 59 64 1046 11801
subst 11790 11791 10045 11798 11802
subst 11789 11600 10045 11803 11608
intro 11804
gen 11805
mp 11777 11788 11806
gen 11807
mp 67 11774 11808
intro 11809
* 6 193
+ 11558 193
= 11811 11812
imp 61 11813
all 11814
+ 11564 0
= 10159 11816
ind 61
= 10163 1
+ 11570 0
= 1 11820
add0 11564
law 11822
refl 11816
law 11824
subst 11821 11816 11564 11823 11825
subst 9545 11564 11816 11826 11578
subst 11819 0 11816 11827 10167
mp 11817 11818 11828
* 168 6
= 11830 1
+ 8239 168
= 11832 1
+ 60 6
+ 69 5
+ 11835 168
= 11836 1
+ 60 5
s 11838
+ 11835 17
s 11840
= 11841 1
+ 11600 1
s 11843
+ 11602 5
s 11845
= 11846 1
+ 11600 193
+ 11602 6
= 11849 10761
refl 11848
law 11851
subst 11850 11600 11558 11611 11852
= 1 11849
addS 11600 1
law 11855
subst 11854 11848 11844 11856 11852
subst 11847 11848 11812 11853 11857
= 11841 193
+ 11835 1
+ 11616 5
= 11860 11861
+ 541 1
+ 11729 5
= 11863 11864
all 11865
spec 29 59 1046
spec 11866 1 11867
spec 11862 5 11868
refl 11839
law 11870
subst 11859 11838 11843 11869 11871
subst 11842 11844 11812 11858 11872
addS 60 5
law 11874
subst 11837 11839 11812 11873 11875
= 11832 10765
subst 11877 58 60 1046 10286
subst 11833 11834 11812 11876 11878
mulS 6 1
law 11880
subst 11831 10284 11812 11879 11881
intro 11882
gen 11883
mp 11815 11829 11884
gen 11885
mp 63 11810 11886
intro 11887
* 51 193
= 11889 193
imp 56 11890
all 11891
* 51 0
= 11893 0
ind 56
mul0 51
law 11896
mp 11894 11895 11897
* 51 6
= 11899 1
+ 55 51
+ 218 51
= 11902 1
+ 55 0
s 11904
+ 218 0
s 11906
= 11907 1
s 55
= 219 193
refl 11909
law 11911
subst 11910 55 1 1046 11912
= 11907 193
add0 55
law 11915
refl 11905
law 11917
subst 11914 11904 55 11916 11918
subst 11908 11909 193 11913 11919
addS 55 0
law 11921
subst 11903 11905 193 11920 11922
mulS 51 1
law 11924
subst 11900 11901 193 11923 11925
intro 11926
gen 11927
mp 11892 11898 11928
mp 57 11888 11929
intro 11930
= 5368 1
+ 11564 1
+ 11570 5
= 11934 1
= 11934 13
refl 11933
law 11937
subst 11936 11564 0 11575 11938
subst 11935 2 1 11544 11939
mulS 1 0
law 11941
subst 11932 11933 1 11940 11942
gen 11943
mp 54 11931 11944
intro 11945
* 0 193
= 11947 0
imp 49 11948
all 11949
* 0 0
= 11951 0
ind 49
mul0 0
law 11954
mp 11952 11953 11955
* 0 6
= 11957 1
+ 48 0
+ 11781 0
= 11960 1
add0 48
law 11962
subst 11961 48 0 1046 11963
mulS 0 1
law 11965
subst 11958 11959 0 11964 11966
intro 11967
gen 11968
mp 11950 11956 11969
mp 50 11946 11970
intro 11971
= 113 25
imp 11973 4106
= 128 8
= 127 5
imp 11975 11976
all 11977
spec 40 17 1046
spec 11978 5 11979
spec 11974 1 11980
= 135 1
= 10821 1
spec 14 5 8010
subst 11983 13 8 11984 1046
subst 11982 42 8 11985 10857
mp 36 11981 11986
intro 11987
gen 11988
gen 11989
gen 11990
mp 47 11972 11991
intro 11992
+ 17 193
= 11994 10759
imp 11995 37
imp 38 11996
all 11997
= 7982 8014
imp 11999 104
ind 38
subst 11524 8014 1 8018 1046
subst 3654 7982 1 12002 10778
intro 12003
mp 12000 12001 12004
= 10816 9
inj 25 8
law 12007
+ 112 6
= 12009 1
subst 12010 10759 9 11763 1046
= 1 12009
addS 17 1
law 12013
refl 11994
law 12015
subst 12012 11994 10816 12014 12016
subst 10819 11994 9 12011 12017
mp 12006 12008 12018
mp 36 1046 12019
intro 12020
intro 12021
gen 12022
mp 11998 12005 12023
gen 12024
gen 12025
mp 41 11993 12026
intro 12027
+ 112 18
= 12029 1
+ 11639 5
= 12031 1
+ 5326 1
+ 17 112
+ 12034 1
= 12035 6079
spec 5274 17 5275
spec 12036 1 12037
= 12031 13
spec 3041 5 3042
refl 19
law 12041
subst 12039 18 5326 12040 12042
subst 12032 12033 31 12038 12043
= 1 12031
+ 11639 1
= 12046 6078
spec 6103 5 6104
spec 12047 1 12048
subst 12045 19 20 12049 12042
subst 12030 19 31 12044 12050
gen 12051
gen 12052
gen 12053
mp 35 12028 12054
intro 12055
+ 17 13
+ 135 17
= 1 12058
spec 6103 1 6104
spec 5273 5 12060
refl 26
law 12062
subst 12059 26 12057 12061 12063
= 12029 113
refl 20
law 12066
subst 12065 8 13 5585 12067
subst 12030 12057 26 12064 12068
subst 12032 20 26 12069 12049
gen 12070
gen 12071
gen 12072
mp 30 12056 12073
intro 12074
+ 18 193
+ 17 10759
= 12076 12077
imp 21 12078
all 12079
+ 8 0
+ 5 8014
= 12081 12082
ind 21
+ 18 0
= 12085 1
= 18 25
= 1 7982
refl 8014
law 12089
subst 12088 8014 1 8018 12090
refl 8
law 12092
subst 12087 1 8014 12091 12093
add0 8
law 12095
subst 12086 8 12082 12094 12096
mp 12083 12084 12097
+ 11639 6
= 12099 1
s 19
s 12031
= 12102 1
s 20
s 12029
= 12105 1
+ 17 9
+ 112 11714
= 12108 113
= 1 10773
subst 12110 10759 9 11763 10789
refl 12107
law 12112
subst 12109 9 10759 12111 12113
= 1 12108
addS 17 8
law 12116
subst 12115 12107 12104 12117 12113
subst 12106 12107 12077 12114 12118
= 12102 193
refl 12101
law 12121
subst 12120 19 20 1046 12122
subst 12103 12104 12077 12119 12123
addS 18 1
law 12125
subst 12100 12101 12077 12124 12126
intro 12127
gen 12128
mp 12080 12098 12129
gen 12130
gen 12131
mp 24 12075 12132
intro 12133
= 10759 7952
imp 14 12135
all 12136
= 8014 2
ind 14
+ 0 5
= 1 12140
refl 2
law 12142
subst 12141 2 1 11544 12143
subst 11522 1 2 12144 8018
mp 12138 12139 12145
= 11714 1
s 13
= 1 7955
spec 11 1 1046
spec 10 5 12150
subst 12149 7952 12148 12151 8030
= 11714 193
refl 9
law 12154
subst 12153 8 13 1046 12155
subst 12147 12148 7952 12152 12156
subst 10774 9 7952 12157 11763
intro 12158
gen 12159
mp 12137 12146 12160
gen 12161
mp 16 12134 12162
intro 12163
+ 6 193
s 10759
= 12165 12166
imp 10 12167
all 12168
+ 193 0
= 12170 8015
ind 10
+ 6 0
= 12173 1
subst 10710 1 8014 12091 10735
add0 193
law 12176
subst 12174 193 8015 12175 12177
mp 12171 12172 12178
+ 168 6
= 12180 1
s 7
s 7958
= 12183 1
s 9
s 11714
= 12186 193
refl 12185
law 12188
subst 12187 9 10759 12111 12189
= 12183 193
refl 12182
law 12192
subst 12191 7 9 1046 12193
subst 12184 12185 12166 12190 12194
addS 6 1
law 12196
subst 12181 12182 12166 12195 12197
intro 12198
gen 12199
mp 12169 12179 12200
gen 12201
mp 12 12164 12202
intro 12203
+ 0 193
= 12205 193
imp 3 12206
all 12207
+ 0 0
= 12209 0
ind 3
add0 0
law 12212
mp 12210 12211 12213
+ 0 6
= 12215 1
s 2
s 12140
= 12218 193
refl 12217
law 12220
subst 12219 2 1 1046 12221
addS 0 1
law 12223
subst 12216 12217 193 12222 12224
intro 12225
gen 12226
mp 12208 12214 12227
mp 4 12204 12228"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))))))) :=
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
