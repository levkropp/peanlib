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
+ 53 3
= 131 29
imp 132 9
all 133
imp 134 9
+ 34 52
= 13 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 135 141
imp 142 9
imp 143 119
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 5 3
imp 154 155
imp 130 156
all 157
all 158
all 159
all 160
all 161"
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
= 346 332
imp 347 89
all 348
imp 349 89
+ 337 112
= 17 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
= 7 0
imp 359 89
all 360
imp 361 89
v n7
* 234 363
s 364
= 7 365
imp 366 89
all 367
imp 368 89
v n8
* 1 365
+ 371 5
= 370 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 369 377
imp 378 89
s 69
+ 380 1
s 234
* 382 127
s 383
= 381 384
imp 385 89
all 386
imp 387 89
* 1 384
+ 389 69
= 213 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 397 89
imp 379 398
imp 399 89
imp 400 89
imp 309 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
imp 362 409
all 410
imp 411 89
imp 358 412
imp 413 89
imp 414 89
imp 345 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
= 1 51
imp 423 424
all 425
all 426
all 427
s 211
* 429 5
s 430
= 346 431
imp 432 89
all 433
imp 434 89
* 1 431
+ 436 112
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
= 7 214
imp 445 89
all 446
imp 447 89
* 234 370
s 449
= 7 450
imp 451 89
all 452
imp 453 89
v n9
* 1 450
+ 456 5
= 455 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 454 462
imp 463 89
imp 464 398
imp 465 89
imp 466 89
imp 309 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 448 475
all 476
imp 477 89
imp 444 478
imp 479 89
imp 480 89
imp 345 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
v n6
s 490
* 491 5
s 492
= 212 493
imp 494 89
all 495
imp 496 89
* 1 493
+ 498 127
= 17 499
imp 500 89
all 501
imp 502 89
imp 503 89
imp 497 504
imp 505 89
= 7 363
imp 507 89
all 508
imp 509 89
v n10
* 234 511
s 512
= 7 513
imp 514 89
all 515
imp 516 89
v n11
* 1 513
+ 519 5
= 518 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 517 525
imp 526 89
imp 527 398
imp 528 89
imp 529 89
imp 309 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 510 538
all 539
imp 540 89
imp 506 541
imp 542 89
imp 543 89
imp 345 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 211 213
s 553
= 7 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 5
= 490 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
= 17 59
imp 568 89
imp 567 569
imp 570 89
imp 571 89
imp 552 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 489 580
all 581
all 582
all 583
all 584
* 214 5
s 586
= 212 587
imp 588 89
all 589
imp 590 89
* 1 587
+ 592 127
= 17 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 591 598
imp 599 89
= 7 490
imp 601 89
all 602
imp 603 89
* 234 455
s 605
= 7 606
imp 607 89
all 608
imp 609 89
* 1 606
+ 611 5
= 511 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 610 617
imp 618 89
imp 619 398
imp 620 89
imp 621 89
imp 309 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 604 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
imp 345 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
= 346 587
imp 645 89
all 646
imp 647 89
+ 592 112
= 17 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
imp 656 633
imp 657 89
imp 658 89
imp 345 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 667 104
imp 644 668
all 669
all 670
s 214
* 672 5
s 673
= 212 674
imp 675 89
all 676
imp 677 89
* 1 674
+ 679 127
= 17 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 678 685
imp 686 89
= 7 491
imp 688 89
all 689
imp 690 89
imp 691 630
all 692
imp 693 89
imp 687 694
imp 695 89
imp 696 89
imp 345 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
= 346 674
imp 706 89
all 707
imp 708 89
+ 679 112
= 17 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 709 715
imp 716 89
imp 717 694
imp 718 89
imp 719 89
imp 345 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 728 104
imp 705 729
all 730
all 731
imp 671 732
all 733
= 212 332
imp 735 89
all 736
imp 737 89
+ 337 127
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 738 744
imp 745 89
imp 362 475
all 747
imp 748 89
imp 746 749
imp 750 89
imp 751 89
imp 345 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 358 749
imp 761 89
imp 762 89
imp 345 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 104
imp 760 772
all 773
all 774
ind 671
= 17 1
= 1 5
imp 362 630
all 779
imp 780 89
imp 358 781
imp 782 89
imp 783 89
imp 345 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 424
= 518 372
imp 794 89
all 795
imp 796 89
imp 797 89
imp 369 798
imp 799 89
imp 800 398
imp 801 89
imp 802 89
imp 309 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 362 811
all 812
imp 813 89
imp 358 814
imp 815 89
imp 816 89
imp 345 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 424
all 826
hyp
spec 427 112 828
spec 827 17 829
spec 793 1 830
mp 771 831 828
refl 1
law 833
subst 778 1 51 832 834
spec 793 5 830
mp 760 836 828
subst 777 51 1 835 837
intro 838
intro 839
gen 840
gen 841
mp 775 776 842
s 363
* 844 5
s 845
= 212 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 127
= 17 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
= 7 370
imp 860 89
all 861
imp 862 89
* 234 518
s 864
= 7 865
imp 866 89
all 867
imp 868 89
v n12
* 1 865
+ 871 5
= 870 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 869 877
imp 878 89
imp 879 398
imp 880 89
imp 881 89
imp 309 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 863 890
all 891
imp 892 89
imp 859 893
imp 894 89
imp 895 89
imp 345 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
* 214 490
s 905
= 7 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 5
= 363 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
= 112 59
imp 920 89
imp 919 921
imp 922 89
imp 923 89
imp 904 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
s 491
* 932 5
s 933
= 346 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 112
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
= 7 844
imp 948 89
all 949
imp 950 89
imp 951 538
all 952
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 345 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
s 370
* 966 5
s 967
= 212 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
= 7 455
imp 982 89
all 983
imp 984 89
* 234 870
s 986
= 7 987
imp 988 89
all 989
imp 990 89
v n13
* 1 987
+ 993 5
= 992 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 991 999
imp 1000 89
imp 1001 398
imp 1002 89
imp 1003 89
imp 309 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 985 1012
all 1013
imp 1014 89
imp 981 1015
imp 1016 89
imp 1017 89
imp 345 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
* 491 363
s 1027
= 7 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 5
= 370 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
imp 1041 569
imp 1042 89
imp 1043 89
imp 1026 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 965 1052
imp 448 890
all 1054
imp 1055 89
imp 444 1056
imp 1057 89
imp 1058 89
imp 345 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
* 234 992
s 1068
= 7 1069
imp 1070 89
all 1071
imp 1072 89
v n14
* 1 1069
+ 1075 5
= 1074 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1073 1081
imp 1082 89
imp 1083 398
imp 1084 89
imp 1085 89
imp 309 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 510 1094
all 1095
imp 1096 89
imp 506 1097
imp 1098 89
imp 1099 89
imp 345 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 211 370
s 1109
= 7 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 5
= 455 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 569
imp 1124 89
imp 1125 89
imp 1108 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1067 1134
all 1135
= 992 457
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 454 1141
imp 1142 89
imp 1143 398
imp 1144 89
imp 1145 89
imp 309 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 448 1154
all 1155
imp 1156 89
imp 444 1157
imp 1158 89
imp 1159 89
imp 345 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
v n15
= 1169 520
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 517 1174
imp 1175 89
imp 1176 398
imp 1177 89
imp 1178 89
imp 309 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 510 1187
all 1188
imp 1189 89
imp 506 1190
imp 1191 89
imp 1192 89
imp 345 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 511 560
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 558 1206
imp 1207 89
imp 1208 569
imp 1209 89
imp 1210 89
imp 1201 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1168 1219
all 1220
all 1221
spec 584 127 828
spec 1222 112 1223
spec 1136 17 1224
spec 1053 5 1225
mp 705 1226 828
= 112 17
s 455
* 1229 5
s 1230
= 212 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
= 7 511
imp 1245 89
all 1246
imp 1247 89
imp 1248 1094
all 1249
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 89
imp 345 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
* 844 370
s 1263
= 7 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 5
= 455 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
= 127 59
imp 1278 89
imp 1277 1279
imp 1280 89
imp 1281 89
imp 1262 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
+ 214 1
s 844
* 1291 5
s 1292
= 1290 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 213
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
= 7 966
imp 1307 89
all 1308
imp 1309 89
imp 1310 890
all 1311
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 345 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
s 966
* 1325 5
s 1326
= 346 1327
imp 1328 89
all 1329
imp 1330 89
* 1 1327
+ 1332 112
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
= 7 1229
imp 1341 89
all 1342
imp 1343 89
imp 1344 1012
all 1345
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
imp 345 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
s 511
* 1359 5
s 1360
= 212 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 127
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
= 7 518
imp 1375 89
all 1376
imp 1377 89
* 234 1074
s 1379
= 7 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 5
= 1169 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 398
imp 1394 89
imp 1395 89
imp 309 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1378 1404
all 1405
imp 1406 89
imp 1374 1407
imp 1408 89
imp 1409 89
imp 345 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
* 966 455
s 1419
= 7 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 5
= 511 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 569
imp 1434 89
imp 1435 89
imp 1418 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1358 1444
imp 448 1094
all 1446
imp 1447 89
imp 444 1448
imp 1449 89
imp 1450 89
imp 345 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 234 1169
s 1460
= 7 1461
imp 1462 89
all 1463
imp 1464 89
v n16
* 1 1461
+ 1467 5
= 1466 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1465 1473
imp 1474 89
imp 1475 398
imp 1476 89
imp 1477 89
imp 309 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 510 1486
all 1487
imp 1488 89
imp 506 1489
imp 1490 89
imp 1491 89
imp 345 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
* 211 511
s 1501
= 7 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 5
= 518 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 569
imp 1516 89
imp 1517 89
imp 1500 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1459 1526
all 1527
= 1169 457
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 454 1533
imp 1534 89
imp 1535 398
imp 1536 89
imp 1537 89
imp 309 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 448 1546
all 1547
imp 1548 89
imp 444 1549
imp 1550 89
imp 1551 89
imp 345 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
v n17
= 1561 520
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 517 1566
imp 1567 89
imp 1568 398
imp 1569 89
imp 1570 89
imp 309 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 510 1579
all 1580
imp 1581 89
imp 506 1582
imp 1583 89
imp 1584 89
imp 345 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 870 560
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 558 1598
imp 1599 89
imp 1600 569
imp 1601 89
imp 1602 89
imp 1593 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1560 1611
all 1612
all 1613
spec 584 490 828
spec 1614 213 1615
spec 1528 127 1616
spec 1445 17 1617
mp 1324 1618 828
= 127 112
= 213 127
= 490 1
* 112 17
* 127 112
= 1624 1
= 1 213
refl 127
law 1627
subst 1626 127 59 828 1628
* 1 112
= 1630 69
= 1 127
+ 491 1
= 1633 1231
imp 1634 89
all 1635
imp 1636 89
+ 1236 490
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 1251
imp 1646 89
imp 1647 89
imp 345 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
+ 844 1
= 1657 1361
imp 1658 89
all 1659
imp 1660 89
+ 1366 363
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1669 1407
imp 1670 89
imp 1671 89
imp 345 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
= 346 1361
imp 1681 89
all 1682
imp 1683 89
+ 1366 112
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
imp 1692 1407
imp 1693 89
imp 1694 89
imp 345 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 127 1
imp 1703 1704
imp 1680 1705
s 518
* 1707 5
s 1708
= 212 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 127
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
= 7 870
imp 1723 89
all 1724
imp 1725 89
imp 1726 1486
all 1727
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 89
imp 345 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 346 1709
imp 1741 89
all 1742
imp 1743 89
+ 1714 112
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 1752 1729
imp 1753 89
imp 1754 89
imp 345 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 104
imp 1740 1764
all 1765
spec 1766 112 828
spec 1706 5 1767
mp 1656 1768 828
mp 1262 1769 828
refl 112
law 1771
subst 1632 112 5 1770 1772
= 70 69
= 1 112
= 346 1264
imp 1776 89
all 1777
imp 1778 89
+ 1269 112
= 455 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
= 212 1420
imp 1788 89
all 1789
imp 1790 89
+ 1425 127
= 511 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
= 112 1
imp 1433 1800
imp 1799 1801
* 1229 511
s 1803
= 160 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 17
= 518 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
= 7 1804
imp 1818 89
all 1819
imp 1820 89
+ 1809 5
= 518 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 1829 104
imp 1817 1830
all 1831
= 160 865
imp 1833 89
all 1834
imp 1835 89
+ 871 17
= 870 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 879 104
imp 1844 1845
all 1846
all 1847
= 992 302
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 300 1853
imp 1854 89
= 992 314
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 313 1860
imp 1861 89
imp 1862 104
imp 1855 1863
all 1864
all 1865
all 1866
spec 327 370 828
spec 1867 363 1868
spec 1848 490 1869
spec 1832 17 1870
spec 1802 1 1871
mp 1787 1872 828
mp 1277 1873 828
refl 17
law 1875
subst 1775 17 1 1874 1876
refl 59
law 1878
subst 1774 1 17 1877 1879
subst 1631 5 112 1773 1880
subst 1625 59 127 1629 1881
subst 1622 1623 127 1882 828
intro 1883
mp 1278 828 828
intro 1885
intro 1886
mp 1280 828 1887
intro 1888
dne 1889
mp 1278 1884 1890
intro 1891
mp 1277 828 828
intro 1893
intro 1894
mp 1280 828 1895
intro 1896
dne 1897
mp 1277 1892 1898
intro 1899
mp 1281 828 828
intro 1901
intro 1902
mp 1283 828 1903
intro 1904
dne 1905
mp 1281 1900 1906
intro 1907
mp 1262 828 828
intro 1909
intro 1910
mp 1283 828 1911
intro 1912
dne 1913
mp 1262 1908 1914
intro 1915
mp 1284 1916 828
mp 1621 828 1917
intro 1918
gen 1919
mp 1286 828 1920
intro 1921
dne 1922
mp 1620 828 1923
intro 1924
gen 1925
mp 1289 1619 1926
intro 1927
dne 1928
intro 1929
mp 920 828 828
intro 1931
intro 1932
mp 922 828 1933
intro 1934
dne 1935
mp 920 1930 1936
intro 1937
mp 919 828 828
intro 1939
intro 1940
mp 922 828 1941
intro 1942
dne 1943
mp 919 1938 1944
intro 1945
mp 923 828 828
intro 1947
intro 1948
mp 925 828 1949
intro 1950
dne 1951
mp 923 1946 1952
intro 1953
mp 904 828 828
intro 1955
intro 1956
mp 925 828 1957
intro 1958
dne 1959
mp 904 1954 1960
intro 1961
mp 926 1962 828
mp 1228 828 1963
intro 1964
gen 1965
mp 928 828 1966
intro 1967
dne 1968
mp 37 828 1969
intro 1970
gen 1971
mp 931 1227 1972
intro 1973
dne 1974
intro 1975
intro 1976
gen 1977
gen 1978
intro 1979
gen 1980
mp 734 843 1981
gen 1982
gen 1983
intro 1984
imp 931 89
imp 1041 1279
imp 1987 89
imp 1988 89
imp 1026 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
* 491 112
s 1998
= 160 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 17
= 127 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
* 932 112
s 2013
= 381 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 69
= 127 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
imp 2027 89
imp 1041 2028
imp 2029 89
imp 2030 89
imp 2012 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
= 212 211
imp 2039 89
all 2040
imp 2041 89
spec 476 112 828
spec 92 234 828
mp 2042 2043 2044
= 213 59
imp 2046 89
imp 1277 2047
imp 2048 89
imp 2049 89
imp 1262 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
= 490 59
imp 2059 89
imp 1433 2060
imp 2061 89
imp 2062 89
imp 1418 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 1290 1231
imp 2072 89
all 2073
imp 2074 89
+ 1236 213
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 1251
imp 2084 89
imp 2085 89
imp 345 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 213 70
imp 2095 89
imp 1277 2096
imp 2097 89
imp 2098 89
imp 2094 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
spec 2069 5 828
spec 2102 1 828
= 213 338
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 336 2111
imp 2112 89
= 346 846
imp 2114 89
all 2115
imp 2116 89
+ 851 112
= 213 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
= 370 302
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 300 2130
imp 2131 89
= 370 390
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 388 2137
imp 2138 89
imp 2139 89
imp 879 2140
imp 2141 89
imp 2142 89
imp 2132 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 863 2151
all 2152
imp 2153 89
imp 2125 2154
imp 2155 89
imp 2156 89
imp 2113 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
spec 1024 112 828
* 51 112
s 2164
= 330 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 51
= 127 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
* 234 490
s 2179
= 160 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 17
= 363 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
* 382 490
s 2194
= 381 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 69
= 363 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 89
imp 527 2209
imp 2210 89
imp 2211 89
imp 2193 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 510 2220
all 2221
imp 2222 89
imp 2012 2223
imp 2224 89
imp 2225 89
imp 2178 2226
imp 2227 89
spec 2160 17 828
mp 2178 828 828
mp 2012 828 828
= 160 365
imp 2232 89
all 2233
imp 2234 89
+ 371 17
= 370 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
* 382 363
s 2244
= 381 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 69
= 370 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 879 2259
imp 2260 89
imp 2261 89
imp 2243 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 1310 2270
spec 2271 1 828
+ 363 1
= 2273 844
imp 2274 89
all 2275
imp 2276 89
= 160 370
imp 2278 89
all 2279
imp 2280 89
+ 370 1
= 2282 5
imp 2283 89
all 2284
imp 2285 89
imp 2286 195
imp 2281 2287
= 346 17
imp 2289 89
all 2290
imp 2291 89
= 346 5
imp 2293 89
all 2294
imp 2295 89
imp 108 2296
imp 2292 2297
all 2298
spec 125 176 828
spec 2299 490 2300
spec 2288 491 2301
mp 510 2302 828
spec 102 490 828
mp 2277 2303 2304
mp 951 2272 2305
intro 2306
gen 2307
mp 2222 2231 2308
intro 2309
mp 2225 2230 2310
intro 2311
mp 2228 2229 2312
intro 2313
mp 2162 2163 2314
intro 2315
mp 1026 828 2316
mp 1041 828 828
= 1290 2014
imp 2319 89
all 2320
imp 2321 89
+ 2019 213
= 127 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2322 2328
imp 2329 89
* 1291 127
s 2331
= 1633 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 490
= 213 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
= 7 2332
imp 2346 89
all 2347
imp 2348 89
+ 2337 5
= 213 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
= 213 1
imp 2357 2358
imp 2345 2359
* 1325 213
s 2361
= 160 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 17
= 490 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
= 7 2362
imp 2376 89
all 2377
imp 2378 89
+ 2367 5
= 490 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 104
imp 2375 2388
all 2389
= 7 2180
imp 2391 89
all 2392
imp 2393 89
+ 2185 5
= 363 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 104
imp 2193 2403
all 2404
all 2405
= 370 314
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 313 2411
imp 2412 89
imp 2413 104
imp 2132 2414
all 2415
all 2416
all 2417
spec 327 112 828
spec 2418 17 2419
spec 2406 214 2420
spec 2390 127 2421
spec 2360 59 2422
mp 2330 2423 828
mp 2027 2424 828
mp 1278 2318 2425
intro 2426
mp 1988 2317 2427
intro 2428
mp 1991 2106 2429
intro 2430
mp 2104 2105 2431
intro 2432
intro 2433
mp 2027 828 828
intro 2435
intro 2436
mp 2029 828 2437
intro 2438
dne 2439
mp 2027 2434 2440
intro 2441
intro 2318
intro 2443
mp 2029 828 2444
intro 2445
dne 2446
mp 1041 2442 2447
intro 2448
mp 2030 828 828
intro 2450
intro 2451
mp 2032 828 2452
intro 2453
dne 2454
mp 2030 2449 2455
intro 2456
intro 2231
intro 2458
mp 2032 828 2459
intro 2460
dne 2461
mp 2012 2457 2462
intro 2463
mp 2033 2464 828
mp 2071 828 2465
intro 2466
gen 2467
mp 2035 828 2468
intro 2469
dne 2470
mp 2058 828 2471
intro 2472
gen 2473
mp 2038 2045 2474
intro 2475
dne 2476
intro 2477
mp 477 828 828
intro 2479
intro 2480
mp 479 828 2481
intro 2482
dne 2483
mp 477 2478 2484
intro 2485
mp 444 828 828
intro 2487
intro 2488
mp 479 828 2489
intro 2490
dne 2491
mp 444 2486 2492
intro 2493
mp 480 828 828
intro 2495
intro 2496
mp 482 828 2497
intro 2498
dne 2499
mp 480 2494 2500
intro 2501
mp 345 828 828
intro 2503
intro 2504
mp 482 828 2505
intro 2506
dne 2507
mp 345 2502 2508
intro 2509
mp 483 2510 828
mp 1997 828 2511
intro 2512
gen 2513
mp 485 828 2514
intro 2515
dne 2516
mp 1986 828 2517
intro 2518
gen 2519
mp 488 828 2520
intro 2521
dne 2522
intro 2523
gen 2524
gen 2525
gen 2526
gen 2527
mp 585 1985 2528
intro 2529
= 5 51
= 17 51
* 51 17
s 2533
= 212 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 127
= 112 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
= 7 2534
imp 2548 89
all 2549
imp 2550 89
+ 2539 5
= 112 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 1800
imp 2547 2560
= 160 2165
imp 2562 89
all 2563
imp 2564 89
+ 2170 17
= 127 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
= 7 2165
imp 2574 89
all 2575
imp 2576 89
+ 2170 5
= 127 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 104
imp 2573 2586
all 2587
= 490 302
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 300 2593
imp 2594 89
= 490 314
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 313 2600
imp 2601 89
imp 2602 104
imp 2595 2603
all 2604
all 2605
all 2606
spec 327 5 828
spec 2607 1 2608
spec 325 0 2609
spec 2588 17 2610
spec 2561 51 2611
mp 358 2612 828
mp 345 2613 828
intro 2614
mp 411 828 828
intro 2616
intro 2617
mp 413 828 2618
intro 2619
dne 2620
mp 411 2615 2621
intro 2622
mp 358 828 828
intro 2624
intro 2625
mp 413 828 2626
intro 2627
dne 2628
mp 358 2623 2629
intro 2630
mp 414 828 828
intro 2632
intro 2633
mp 416 828 2634
intro 2635
dne 2636
mp 414 2631 2637
intro 2638
mp 416 828 2505
intro 2640
dne 2641
mp 345 2639 2642
intro 2643
mp 417 2644 828
mp 2532 828 2645
intro 2646
gen 2647
mp 419 828 2648
intro 2649
dne 2650
mp 2531 828 2651
intro 2652
gen 2653
mp 422 828 2654
intro 2655
dne 2656
intro 2657
gen 2658
gen 2659
gen 2660
mp 428 2530 2661
intro 2662
* 296 1
+ 2664 5
= 2665 213
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 313 2670
imp 2671 89
+ 2664 17
= 2673 213
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 300 2678
imp 2679 89
= 346 554
imp 2681 89
all 2682
imp 2683 89
* 554 1
+ 2685 112
= 2686 490
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
+ 2685 5
= 2694 490
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 558 2699
imp 2700 89
imp 2701 777
imp 2693 2702
= 160 906
imp 2704 89
all 2705
imp 2706 89
* 906 1
+ 2708 17
= 2709 363
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
+ 2708 5
= 2717 363
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 910 2722
imp 2723 89
imp 2724 104
imp 2716 2725
all 2726
= 240 370
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 238 2732
imp 2733 89
= 252 370
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 251 2739
imp 2740 89
imp 2741 104
imp 2734 2742
all 2743
all 2744
spec 264 127 828
spec 2745 266 2746
spec 2727 5 2747
spec 2703 1 2748
imp 567 2701
* 159 490
s 2751
= 7 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 5
= 363 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
* 2752 1
+ 2766 5
= 2767 363
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2756 2772
imp 2773 89
imp 2765 2774
all 2775
= 370 273
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 271 2781
imp 2782 89
= 282 370
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 271 2788
imp 2789 89
imp 2783 2790
all 2791
all 2792
spec 293 127 828
spec 2793 112 2794
spec 2776 17 2795
spec 2750 5 2796
mp 309 2797 828
mp 2680 2749 2798
spec 2750 1 2796
mp 321 2800 828
mp 2672 2799 2801
intro 2802
intro 2803
gen 2804
gen 2805
gen 2806
gen 2807
gen 2808
mp 328 2663 2809
intro 2810
mp 271 828 828
intro 2812
intro 2813
mp 279 828 2814
intro 2815
dne 2816
mp 271 828 2817
mp 277 828 828
intro 2819
intro 2820
mp 279 828 2821
intro 2822
dne 2823
spec 2675 1 828
* 296 5
+ 2826 17
= 2827 1
subst 1626 127 273 828 1628
= 2827 42
= 2664 301
spec 66 267 828
spec 2831 1 2832
refl 282
law 2834
subst 2830 281 272 2833 2835
subst 2828 273 127 2829 2836
mp 283 2825 2837
intro 2838
mp 2677 828 2839
intro 2840
gen 2841
mp 276 2824 2842
intro 2843
dne 2844
mp 286 2818 2845
intro 2846
intro 2847
gen 2848
gen 2849
gen 2850
gen 2851
mp 294 2811 2852
intro 2853
imp 224 89
all 2855
+ 219 17
= 220 2857
+ 1 127
+ 1 112
= 2859 2860
imp 2861 1620
+ 1 213
= 2863 13
= 213 5
imp 2864 2865
all 2866
spec 46 112 828
spec 2867 17 2868
spec 2862 219 2869
* 214 17
+ 2871 127
= 2872 1
* 214 1
+ 2874 112
+ 2871 112
= 2875 2876
= 1 17
= 8 112
imp 2879 89
all 2880
imp 2881 89
imp 2882 777
imp 121 2883
spec 202 5 828
spec 2884 1 2885
= 346 214
imp 2887 89
all 2888
imp 2889 89
= 212 491
imp 2891 89
all 2892
imp 2893 89
+ 586 112
= 2895 490
+ 2874 127
= 2897 490
imp 2898 187
imp 2896 2899
imp 2894 2900
= 1290 844
imp 2902 89
all 2903
imp 2904 89
+ 492 127
= 2906 363
* 491 1
+ 2908 213
= 2909 363
imp 2910 187
imp 2907 2911
imp 2905 2912
all 2913
= 1633 966
imp 2915 89
all 2916
imp 2917 89
+ 845 213
= 2919 370
* 844 1
+ 2921 17
= 2922 370
imp 2923 187
imp 2920 2924
imp 2918 2925
all 2926
all 2927
= 212 1229
imp 2929 89
all 2930
imp 2931 89
+ 967 112
= 2933 455
* 966 1
+ 2935 17
= 2936 455
imp 2937 187
imp 2934 2938
imp 2932 2939
all 2940
all 2941
all 2942
= 220 511
= 223 511
imp 2945 187
imp 2944 2946
imp 218 2947
all 2948
all 2949
all 2950
all 2951
spec 232 213 828
spec 2952 127 2953
spec 2943 17 2954
spec 2928 112 2955
spec 2914 1 2956
spec 2901 5 2957
mp 2890 2958 828
mp 224 2959 828
mp 221 2960 828
mp 108 2886 2961
= 1290 491
imp 2963 89
all 2964
imp 2965 89
= 2872 490
= 2875 490
imp 2968 2882
imp 2967 2969
imp 2966 2970
= 1633 844
imp 2972 89
all 2973
imp 2974 89
+ 492 213
= 2976 363
+ 2908 127
= 2978 363
imp 2979 187
imp 2977 2980
imp 2975 2981
all 2982
= 1657 966
imp 2984 89
all 2985
imp 2986 89
+ 845 490
= 2988 370
imp 2989 2924
imp 2987 2990
all 2991
all 2992
spec 2943 112 2954
spec 2993 17 2994
spec 2983 5 2995
spec 2971 1 2996
mp 218 2997 828
mp 221 2998 828
mp 224 2999 828
mp 187 2962 3000
refl 5
law 3002
subst 2878 5 1 3001 3003
subst 778 1 5 3004 834
refl 2857
law 3006
subst 2877 5 1 3005 3007
= 1 2895
refl 223
law 3010
subst 3009 223 213 828 3011
subst 1622 223 2857 3008 3012
subst 2873 213 2857 3013 828
mp 2858 2870 3014
mp 1228 828 3015
intro 3016
gen 3017
mp 2856 828 3018
intro 3019
dne 3020
mp 37 828 3021
intro 3022
gen 3023
mp 243 828 3024
intro 3025
dne 3026
intro 3027
mp 256 828 828
intro 3029
intro 3030
mp 258 828 3031
intro 3032
dne 3033
mp 256 3028 3034
intro 3035
mp 251 828 828
intro 3037
intro 3038
mp 258 828 3039
intro 3040
dne 3041
mp 251 3036 3042
intro 3043
mp 259 3044 828
intro 3045
mp 244 828 828
intro 3047
intro 3048
mp 246 828 3049
intro 3050
dne 3051
mp 244 3046 3052
intro 3053
mp 238 828 828
intro 3055
intro 3056
mp 246 828 3057
intro 3058
dne 3059
mp 238 3054 3060
intro 3061
mp 247 3062 828
intro 3063
intro 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 265 2854 3069
intro 3070
s 2872
+ 3072 1
= 3073 2872
imp 3074 89
all 3075
imp 3076 89
spec 172 220 828
+ 2895 1
= 3079 2872
imp 3080 89
all 3081
imp 3082 89
= 3073 2895
imp 3084 89
all 3085
imp 3086 89
+ 1998 213
s 3088
+ 3089 1
* 491 17
+ 3091 127
= 3090 3092
imp 3093 89
all 3094
imp 3095 89
+ 3092 1
= 3097 5
imp 3098 89
all 3099
imp 3100 89
= 3090 5
imp 3102 89
all 3103
imp 3104 89
imp 3101 3105
imp 3096 3106
* 844 127
+ 3108 490
s 3109
+ 3110 1
= 3111 17
imp 3112 89
all 3113
imp 3114 89
= 3111 5
imp 3116 89
all 3117
imp 3118 89
imp 108 3119
imp 3115 3120
all 3121
s 220
spec 125 3123 828
spec 3122 223 3124
spec 3107 220 3125
+ 2871 214
+ 3127 1
= 3128 2895
imp 3129 89
all 3130
imp 3131 89
= 3073 3127
imp 3133 89
all 3134
imp 3135 89
+ 1998 491
= 3090 3137
imp 3138 89
all 3139
imp 3140 89
+ 3137 1
= 3142 5
imp 3143 89
all 3144
imp 3145 89
imp 3146 3105
imp 3141 3147
+ 219 211
spec 3122 3149 3124
spec 3148 223 3150
+ 2871 211
+ 3152 1
= 3153 3127
imp 3154 89
all 3155
imp 3156 89
= 3073 3152
imp 3158 89
all 3159
imp 3160 89
+ 1998 214
= 3090 3162
imp 3163 89
all 3164
imp 3165 89
+ 3162 1
= 3167 5
imp 3168 89
all 3169
imp 3170 89
imp 3171 3105
imp 3166 3172
+ 219 234
spec 3122 3174 3124
spec 3173 3149 3175
= 3123 3174
= 3072 1
imp 3178 3105
spec 110 3123 828
spec 3179 3174 3180
= 1 3152
addS 219 112
law 3183
refl 3174
law 3185
subst 3182 3174 3123 3184 3186
mp 3177 3181 3187
mp 3161 3176 3188
+ 2871 1
= 3190 2871
imp 3191 89
all 3192
imp 3193 89
+ 1998 1
= 3195 1998
imp 3196 89
all 3197
imp 3198 89
= 1290 5
imp 3200 89
all 3201
imp 3202 89
+ 1998 5
= 3167 3204
imp 3205 89
all 3206
imp 3207 89
imp 3203 3208
imp 3199 3209
+ 3108 1
= 3211 3108
imp 3212 89
all 3213
imp 3214 89
+ 3108 17
+ 3216 1
+ 3108 5
= 3217 3218
imp 3219 89
all 3220
imp 3221 89
imp 108 3222
imp 3215 3223
all 3224
* 966 213
+ 3226 1
= 3227 112
imp 3228 89
all 3229
imp 3230 89
+ 3226 17
+ 3232 1
= 3233 135
imp 3234 89
all 3235
imp 3236 89
imp 108 3237
imp 3231 3238
all 3239
all 3240
spec 144 219 828
spec 3241 219 3242
spec 3225 234 3243
spec 3210 211 3244
spec 92 219 828
mp 3194 3245 3246
mp 218 3247 828
mp 3157 3189 3248
mp 3136 3151 3249
+ 586 1
= 3251 2895
imp 3252 89
all 3253
imp 3254 89
= 3128 586
imp 3256 89
all 3257
imp 3258 89
= 3142 3091
imp 3260 89
all 3261
imp 3262 89
+ 3091 1
= 3264 5
imp 3265 89
all 3266
imp 3267 89
imp 3268 3146
imp 3263 3269
+ 3108 844
+ 3271 1
= 3272 17
imp 3273 89
all 3274
imp 3275 89
= 3272 5
imp 3277 89
all 3278
imp 3279 89
imp 108 3280
imp 3276 3281
all 3282
spec 125 3149 828
spec 3283 222 3284
spec 3270 223 3285
* 214 159
+ 3287 1
= 3288 586
imp 3289 89
all 3290
imp 3291 89
= 3128 3287
imp 3293 89
all 3294
imp 3295 89
* 491 234
= 3142 3297
imp 3298 89
all 3299
imp 3300 89
+ 3297 1
= 3302 5
imp 3303 89
all 3304
imp 3305 89
imp 3306 3146
imp 3301 3307
* 211 6
spec 3283 3309 3284
spec 3308 222 3310
= 3149 3309
= 3127 1
imp 3313 3146
spec 110 3149 828
spec 3314 3309 3315
= 1 3287
mulS 211 5
law 3318
refl 3309
law 3320
subst 3317 3309 3149 3319 3321
mp 3312 3316 3322
mp 3296 3311 3323
= 1290 214
imp 3325 89
all 3326
imp 3327 89
= 1633 491
imp 3329 89
all 3330
imp 3331 89
= 3302 492
imp 3333 89
all 3334
imp 3335 89
imp 2296 3336
imp 3332 3337
= 1657 844
imp 3339 89
all 3340
imp 3341 89
* 844 17
+ 3343 1
= 3344 845
imp 3345 89
all 3346
imp 3347 89
imp 108 3348
imp 3342 3349
all 3350
+ 966 1
= 3352 112
imp 3353 89
all 3354
imp 3355 89
* 966 17
+ 3357 1
= 3358 148
imp 3359 89
all 3360
imp 3361 89
imp 108 3362
imp 3356 3363
all 3364
all 3365
spec 157 211 828
spec 3366 211 3367
spec 3351 6 3368
spec 3338 1 3369
spec 92 211 828
mp 3328 3370 3371
mp 195 3372 828
mp 3292 3324 3373
mp 3259 3286 3374
= 223 223
spec 3253 17 828
mp 3376 3377 3011
intro 3378
mp 3255 3375 3379
mp 3132 3250 3380
mp 3087 3126 3381
= 223 220
= 2895 1
imp 3384 3101
spec 110 223 828
spec 3385 220 3386
= 1 2872
refl 220
law 3389
subst 3388 220 213 828 3390
subst 3384 213 220 3391 828
mp 3383 3387 3392
mp 3083 3382 3393
mp 3077 3078 3394
intro 3395
imp 187 89
spec 209 1 828
spec 208 5 3398
mp 3397 3399 828
mp 195 3396 3400
intro 3401
dne 3402
intro 3403
intro 3404
intro 3405
gen 3406
gen 3407
gen 3408
gen 3409
gen 3410
gen 3411
mp 233 3071 3412
intro 3413
imp 778 89
spec 198 1 828
spec 197 5 3416
imp 121 89
imp 3418 2882
spec 189 5 828
spec 3419 1 3420
mp 183 3421 828
mp 187 3417 3422
imp 777 121
spec 110 5 828
spec 3424 1 3425
subst 778 1 5 828 834
mp 104 3426 3427
mp 108 828 3428
intro 3429
mp 3415 3423 3430
intro 3431
gen 3432
gen 3433
mp 210 3414 3434
intro 3435
= 160 17
imp 3437 89
all 3438
imp 3439 89
spec 172 5 828
= 212 17
imp 3442 89
all 3443
imp 3444 89
= 212 5
imp 3446 89
all 3447
imp 3448 89
imp 108 3449
imp 3445 3450
all 3451
spec 125 6 828
spec 3452 1 3453
spec 2298 5 3454
imp 777 89
imp 3456 2296
imp 121 3457
spec 198 5 828
spec 3458 1 3459
mp 108 3460 828
mp 191 3461 828
mp 195 3455 3462
mp 187 3463 828
mp 3440 3441 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
gen 3470
mp 203 3436 3471
intro 3472
spec 181 1 828
mp 175 3474 828
= 212 112
imp 3476 89
all 3477
imp 3478 89
spec 3477 1 828
+ 211 5
= 3481 1
= 1 133
refl 135
law 3484
subst 3483 135 17 828 3485
subst 1775 17 135 3486 1876
= 3481 128
subst 2878 5 176 828 3003
+ 51 2860
+ 112 176
+ 127 6
= 1 3492
= 3492 1
+ 51 1
+ 112 3495
+ 51 5
+ 127 3497
= 3498 1
+ 51 113
+ 127 5
+ 51 3501
= 3502 3495
= 128 2859
spec 15 112 828
spec 3504 1 3505
refl 3500
law 3507
subst 3503 113 2860 3506 3508
+ 127 3495
+ 51 128
= 3510 3511
+ 213 8
+ 213 1
+ 5 3514
= 3513 3515
all 3516
spec 34 112 828
spec 3517 51 3518
spec 3512 1 3519
subst 3499 3500 3490 3509 3520
= 3492 128
= 6 1
+ 1 51
spec 15 1 828
spec 14 51 3525
+ 5 51
= 1 3527
= 3527 1
+ 1 0
s 3530
+ 5 0
s 3532
= 3533 176
add0 1
law 3535
refl 3531
law 3537
subst 3534 3530 1 3536 3538
addS 1 0
law 3540
subst 3529 3531 176 3539 3541
refl 3524
law 3543
subst 3528 3524 176 3542 3544
subst 3523 3524 3495 3526 3545
refl 3491
law 3547
subst 3522 176 3495 3546 3548
subst 3494 3496 3490 3521 3549
subst 3493 3491 3490 3550 3548
+ 51 112
+ 3552 1
+ 51 127
+ 3554 5
= 3555 1
+ 3554 1
= 3557 3511
+ 3497 1
+ 51 8
= 3559 3560
all 3561
spec 23 51 828
spec 3562 112 3563
spec 3558 1 3564
subst 3556 3500 3490 3509 3565
= 3481 13
= 211 1
+ 112 51
spec 3504 51 3505
+ 127 51
= 1 3571
= 3571 1
+ 112 0
s 3574
+ 127 0
s 3576
= 3577 176
add0 112
law 3579
refl 3575
law 3581
subst 3578 3574 112 3580 3582
addS 112 0
law 3584
subst 3573 3575 234 3583 3585
refl 3569
law 3587
subst 3572 3569 234 3586 3588
subst 3568 3569 3552 3570 3589
refl 346
law 3591
subst 3567 234 3552 3590 3592
subst 3482 3553 3490 3566 3593
subst 3482 3490 3491 3551 3594
subst 3488 176 5 3489 3595
subst 3482 135 17 3487 3596
mp 2289 3480 3597
intro 3598
mp 3479 828 3599
intro 3600
gen 3601
mp 179 3475 3602
intro 3603
dne 3604
mp 2292 828 3605
intro 3606
= 112 113
subst 778 1 0 828 834
= 1 3574
+ 17 0
add0 17
law 3612
refl 3611
law 3614
subst 3610 3611 17 3613 3615
subst 3608 0 1 3609 3616
subst 1800 25 5 828 3617
mp 37 828 3618
intro 3619
dne 3620
mp 2292 828 3621
intro 3622
mp 175 3607 3623
intro 3624
dne 3625
mp 2292 828 3626
intro 3627
gen 3628
mp 107 828 3629
intro 3630
dne 3631
intro 3632
intro 3633
gen 3634
gen 3635
mp 199 3473 3636
intro 3637
imp 195 89
= 8 159
imp 3640 89
all 3641
imp 3642 89
imp 3639 3643
all 3644
imp 189 3645
all 3646
imp 97 89
= 8 0
imp 3649 89
all 3650
imp 3651 89
imp 3648 3652
all 3653
ind 189
spec 97 1 828
mp 97 828 3656
intro 3657
dne 3658
intro 3659
gen 3660
mp 3654 3655 3661
= 25 234
imp 3663 89
all 3664
imp 3665 89
= 8 211
imp 3667 89
all 3668
imp 3669 89
spec 166 1 828
spec 165 17 3671
= 128 5
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
= 8 127
imp 3678 89
all 3679
imp 3680 89
imp 3677 3681
spec 3682 1 828
= 212 6
imp 3684 89
all 3685
imp 3686 89
imp 3676 3687
spec 166 17 828
spec 3688 1 3689
mp 121 3690 828
subst 3449 176 5 3489 3691
mp 2292 828 3692
intro 3693
mp 3418 3683 3694
mp 2882 3672 3695
subst 3670 176 5 3489 3696
mp 3666 828 3697
intro 3698
gen 3699
mp 179 3475 3700
intro 3701
dne 3702
mp 3643 828 3703
intro 3704
= 8 234
imp 3706 89
all 3707
imp 3708 89
spec 97 6 828
subst 3709 0 1 3609 3710
mp 3643 828 3711
intro 3712
mp 175 3705 3713
intro 3714
dne 3715
intro 3716
gen 3717
intro 3718
gen 3719
mp 3647 3662 3720
mp 190 3638 3721
intro 3722
= 176 0
imp 3724 89
= 6 176
imp 3726 89
all 3727
imp 3728 89
imp 3725 3729
imp 181 3730
all 3731
= 0 0
imp 3733 89
= 0 176
imp 3735 89
all 3736
imp 3737 89
imp 3734 3738
ind 181
refl 0
law 3741
mp 3733 828 3742
intro 3743
dne 3744
intro 3745
mp 3739 3740 3746
= 176 176
spec 3727 1 828
refl 176
law 3750
mp 3748 3749 3751
intro 3752
intro 3753
intro 3754
gen 3755
mp 3732 3747 3756
mp 182 3723 3757
intro 3758
nz 1
law 3760
+ 5 176
= 3762 3532
+ 1 6
= 3764 3530
= 6 0
imp 3765 3766
+ 1 159
= 3768 13
= 159 5
imp 3769 3770
all 3771
spec 46 176 828
spec 3772 0 3773
spec 3767 5 3774
+ 17 6
= 3776 1
+ 159 5
= 3778 1
= 1 3611
add0 5
law 3781
refl 3532
law 3783
subst 3780 3532 5 3782 3784
subst 3779 5 3532 3785 828
+ 51 13
= 1 3778
+ 51 17
+ 3789 5
= 3790 1
+ 51 18
= 3792 3495
= 25 42
spec 15 5 828
spec 3794 1 3795
refl 3560
law 3797
subst 3793 8 13 3796 3798
+ 3789 1
+ 51 25
= 3800 3801
spec 3562 5 3563
spec 3802 1 3803
subst 3791 3560 3787 3799 3804
= 3778 13
= 159 1
spec 3794 51 3795
+ 17 51
= 1 3809
= 3809 1
s 3611
= 3812 176
refl 3533
law 3814
subst 3813 3532 5 3782 3815
addS 5 0
law 3817
subst 3811 3533 6 3816 3818
refl 3527
law 3820
subst 3810 3527 6 3819 3821
subst 3807 3527 3497 3808 3822
refl 7
law 3824
subst 3806 6 3497 3823 3825
subst 3779 3559 3787 3805 3826
subst 3788 7 3787 3827 3825
+ 5 3495
+ 17 3497
= 3830 1
+ 17 3495
= 3832 3801
+ 112 8
+ 5 113
= 3834 3835
all 3836
spec 34 5 828
spec 3837 51 3838
spec 3833 1 3839
subst 3831 3560 3787 3799 3840
= 3776 25
refl 3762
law 3843
subst 3842 176 3495 3546 3844
subst 3777 3829 3787 3841 3845
subst 3777 3787 7 3828 3846
subst 3777 7 3532 3786 3847
mp 3763 3775 3848
mp 3724 3761 3849
mp 89 828 3850
intro 3851
gen 3852
mp 170 828 3853
intro 3854
dne 3855
intro 3856
gen 3857
mp 173 3759 3858
intro 3859
= 346 159
imp 3861 89
all 3862
imp 3863 89
spec 3862 1 828
+ 234 5
= 3866 176
= 1 135
refl 25
law 3869
subst 3868 25 5 828 3870
subst 2878 5 25 3871 3003
= 3866 1
+ 51 42
s 25
s 135
= 1 3876
= 3876 1
+ 42 51
+ 5 112
+ 3880 51
= 3881 1
+ 1 3789
= 3829 3560
spec 34 1 828
spec 33 51 3885
spec 3884 17 3886
+ 1 3809
+ 5 3569
= 3889 8
= 113 2860
spec 15 17 828
spec 3891 51 3892
refl 3888
law 3894
subst 3890 3809 3789 3893 3895
+ 3880 1
= 3897 3835
spec 23 1 828
spec 22 17 3899
spec 3898 51 3900
subst 3882 3888 3883 3896 3901
subst 3882 3883 3874 3887 3902
s 42
= 1 3881
+ 42 0
s 3906
+ 3880 0
s 3908
= 3909 176
add0 42
law 3911
refl 3907
law 3913
subst 3910 3906 42 3912 3914
addS 42 0
law 3916
subst 3882 3907 3904 3915 3917
refl 3879
law 3919
subst 3905 3879 3904 3918 3920
= 3876 176
spec 3891 1 3892
refl 3875
law 3924
subst 3922 25 42 3923 3925
subst 3878 3904 3879 3921 3926
subst 3878 3879 3874 3903 3927
subst 3877 3875 3874 3928 3925
+ 3552 5
= 3930 1
+ 51 135
= 3932 3495
refl 3801
law 3934
subst 3933 25 42 3923 3935
= 3553 3500
spec 3562 17 3563
spec 3937 1 3938
subst 3931 3801 3874 3936 3939
= 3866 13
= 234 1
= 1 3569
= 3569 1
= 3575 176
refl 3812
law 3946
subst 3945 3611 17 3613 3947
addS 17 0
law 3949
subst 3944 3812 159 3948 3950
refl 3809
law 3952
subst 3943 3809 159 3951 3953
subst 3942 3809 3789 3893 3954
refl 160
law 3956
subst 3941 159 3789 3955 3957
subst 3873 3800 3874 3940 3958
subst 3873 3874 3875 3929 3959
subst 3867 25 5 3872 3960
mp 161 3865 3961
intro 3962
mp 3864 828 3963
intro 3964
gen 3965
mp 107 828 3966
intro 3967
dne 3968
intro 3969
gen 3970
gen 3971
mp 167 3860 3972
intro 3973
* 213 112
+ 3975 1
= 3976 146
imp 3977 89
all 3978
imp 3979 89
* 490 127
+ 3981 1
= 3982 3975
imp 3983 89
all 3984
imp 3985 89
* 5 112
* 127 1
+ 3987 3988
+ 3975 3989
= 3990 146
spec 3984 3989 828
* 17 127
+ 3993 64
+ 3981 3994
= 3995 1630
+ 213 5
+ 490 17
= 1 3998
refl 3997
law 4000
subst 3999 3997 127 828 4001
subst 1626 127 3997 4002 1628
* 3998 5
+ 3993 4004
+ 3981 4005
* 3998 1
= 4006 4007
= 1 3501
refl 113
law 4010
subst 4009 113 17 828 4011
subst 1775 17 113 4012 1876
= 4006 1
* 1 213
* 112 213
+ 3987 4016
+ 4015 4017
+ 64 4018
* 3997 113
* 3998 3501
= 1 4021
= 4021 1
+ 5 213
* 4024 2860
+ 17 490
+ 5 127
* 4026 4027
= 4028 1
+ 64 3987
+ 4015 4016
+ 4030 4031
* 5 17
+ 4033 3993
* 5 490
* 127 490
+ 4035 4036
+ 4034 4037
= 4038 1
+ 3987 4031
+ 64 4040
+ 3993 4037
+ 4033 4042
+ 4033 1
= 4043 4044
+ 4035 1
+ 3993 4046
+ 3993 1
+ 4035 4048
= 4047 4049
+ 4016 8
+ 4016 1
+ 5 4052
= 4051 4053
all 4054
spec 34 3987 828
spec 4055 4015 4056
spec 4050 4016 4057
refl 4041
law 4059
subst 4045 4040 4018 4058 4060
+ 4034 1
+ 4033 4048
= 4062 4063
* 17 112
+ 4065 5
+ 4066 1
+ 4065 8
= 4067 4068
all 4069
spec 23 64 828
spec 4070 3987 4071
spec 4064 4031 4072
subst 4039 4041 4019 4061 4073
* 5 2860
* 213 2860
+ 4075 4076
* 17 4027
* 490 4027
+ 4078 4079
= 4080 1
+ 4030 4076
+ 4034 4079
= 4083 4062
= 4079 1
* 213 1
+ 4086 3975
* 490 5
+ 4088 3981
= 4089 1
+ 4015 3975
+ 4035 3981
= 4092 4046
* 490 1
* 1 490
= 4094 4095
spec 66 213 828
spec 4096 112 4097
refl 4091
law 4099
subst 4093 3975 4016 4098 4100
+ 1 3981
= 4089 4102
spec 4096 1 4097
refl 4087
law 4105
subst 4103 4086 4015 4104 4106
subst 4090 4091 4031 4101 4107
* 490 8
+ 4088 4094
= 4109 4110
* 363 8
* 363 5
* 363 1
+ 4113 4114
= 4112 4115
all 4116
spec 74 213 828
spec 4117 1 4118
spec 4111 112 4119
subst 4085 4087 4031 4108 4120
refl 4082
law 4122
subst 4084 4076 4031 4121 4123
+ 1 4079
= 4080 4125
= 4078 1
+ 59 3987
+ 69 3993
+ 1 3993
= 4129 4130
* 1 17
= 70 4132
spec 66 5 828
spec 4133 1 4134
refl 4128
law 4136
subst 4131 59 64 4135 4137
* 112 8
* 112 1
+ 148 4140
= 4139 4141
all 4142
spec 74 5 828
spec 4143 1 4144
spec 72 112 4145
subst 4127 4128 4030 4138 4146
refl 4077
law 4148
subst 4126 4075 4030 4147 4149
subst 4081 4082 4032 4124 4150
* 4026 1
+ 70 4094
= 4152 4153
* 135 1
+ 4140 59
= 4155 4156
all 4157
spec 80 5 828
spec 4158 213 4159
spec 4154 2860 4160
subst 4029 4077 4032 4151 4161
subst 4029 4032 4019 4074 4162
* 4024 113
* 4026 3501
= 4165 4152
refl 4164
law 4167
subst 4166 113 2860 3506 4168
* 1 3501
= 4021 4170
+ 490 1
+ 1 490
= 4172 4173
spec 15 213 828
spec 4174 5 4175
refl 4020
law 4177
subst 4171 3997 4024 4176 4178
subst 4023 4164 4025 4169 4179
subst 4023 4025 4019 4163 4180
subst 4022 4020 4019 4181 4178
+ 4015 3987
+ 64 4183
+ 4016 4184
+ 4035 3993
+ 4033 4186
+ 4036 4187
= 4188 1
+ 4016 4183
+ 64 4190
+ 4036 4186
+ 4033 4192
= 4193 4044
= 4192 1
+ 4016 3987
+ 4015 4196
+ 4036 3993
+ 4035 4198
= 4199 4046
+ 4036 1
+ 1 4036
= 4201 4202
spec 15 4016 828
spec 4203 3987 4204
refl 4197
law 4206
subst 4200 4196 4017 4205 4207
+ 4036 4046
+ 4035 4201
= 4209 4210
* 213 363
+ 4212 8
+ 4212 1
+ 5 4214
= 4213 4215
all 4216
spec 34 4016 828
spec 4217 4015 4218
spec 4211 3987 4219
subst 4195 4197 4018 4208 4220
refl 4191
law 4222
subst 4194 4190 4018 4221 4223
+ 4036 4044
+ 4033 4201
= 4225 4226
spec 4217 64 4218
spec 4227 4183 4228
subst 4189 4191 4019 4224 4229
* 3997 1
+ 3987 4231
+ 4016 4232
+ 4036 4005
= 4234 4201
= 4005 1
+ 64 4015
+ 3987 4237
+ 4033 4035
+ 3993 4239
= 4240 1
+ 3987 4015
+ 64 4242
+ 3993 4035
+ 4033 4244
= 4245 4044
= 4048 4130
spec 15 3987 828
spec 4247 4015 4248
refl 4243
law 4250
subst 4246 4242 4183 4249 4251
+ 3993 4044
= 4253 4063
spec 4055 64 4056
spec 4254 4015 4255
subst 4241 4243 4184 4252 4256
= 4005 4048
= 4004 1
* 4024 1
* 4026 5
= 4261 1
+ 59 4086
+ 69 4088
= 4264 1
+ 64 4086
+ 4033 4088
= 4267 4044
refl 4266
law 4269
subst 4268 4086 4015 4104 4270
+ 1 4088
= 4264 4272
refl 4263
law 4274
subst 4273 59 64 4135 4275
subst 4265 4266 4237 4271 4276
spec 4154 1 4160
subst 4262 4263 4237 4277 4278
= 4004 64
refl 4231
law 4281
subst 4280 3997 4024 4176 4282
subst 4259 4260 4237 4279 4283
refl 4232
law 4285
subst 4258 4231 4237 4284 4286
subst 4236 4238 4184 4257 4287
refl 4233
law 4289
subst 4235 4232 4184 4288 4290
+ 1 4005
= 4006 4292
+ 3975 4232
refl 4294
law 4295
subst 4293 3975 4016 4098 4296
subst 4014 4233 4185 4291 4297
subst 4014 4185 4019 4230 4298
subst 4014 4019 4020 4182 4299
subst 4008 113 17 4013 4300
subst 3996 3997 127 4003 4301
mp 3991 3992 4302
intro 4303
mp 3986 828 4304
intro 4305
gen 4306
mp 116 828 4307
intro 4308
dne 4309
mp 3980 828 4310
intro 4311
gen 4312
mp 131 828 4313
intro 4314
dne 4315
intro 4316
intro 4317
gen 4318
gen 4319
gen 4320
gen 4321
mp 158 3974 4322
intro 4323
+ 213 112
+ 4325 1
= 4326 133
imp 4327 89
all 4328
imp 4329 89
+ 490 127
+ 4331 1
= 4332 4325
imp 4333 89
all 4334
imp 4335 89
+ 4325 8
= 4337 133
spec 4334 8 828
+ 4331 18
= 4340 2860
+ 3998 1
= 4340 4342
= 4340 1
+ 112 213
+ 5 4345
+ 1 4346
+ 3997 113
+ 3998 3501
= 1 4349
= 4349 1
+ 4024 2860
+ 4026 4027
= 4353 1
+ 1 4345
+ 5 4355
spec 3837 1 3838
spec 32 4345 4357
+ 213 2860
+ 5 4359
+ 490 4027
+ 17 4361
= 4362 25
= 4361 1
+ 1 4325
+ 5 4331
= 4366 8
spec 4174 112 4175
refl 4365
law 4369
subst 4367 4325 4345 4368 4370
+ 490 8
+ 5 4172
= 4372 4373
+ 363 8
+ 5 2273
= 4375 4376
all 4377
spec 34 213 828
spec 4378 1 4379
spec 4374 112 4380
subst 4364 4365 4355 4371 4381
refl 4360
law 4383
subst 4363 4359 4355 4382 4384
+ 4026 1
+ 17 4172
= 4386 4387
+ 135 1
= 4389 3834
all 4390
spec 23 5 828
spec 4391 213 4392
spec 4388 2860 4393
subst 4354 4360 4356 4385 4394
subst 4354 4356 4347 4358 4395
+ 4024 113
+ 4026 3501
= 4398 4386
refl 4397
law 4400
subst 4399 113 2860 3506 4401
+ 1 3501
= 4349 4403
refl 4348
law 4405
subst 4404 3997 4024 4176 4406
subst 4351 4397 4352 4402 4407
subst 4351 4352 4347 4396 4408
subst 4350 4348 4347 4409 4406
+ 4345 13
+ 127 490
+ 5 17
+ 4412 4413
= 4414 1
+ 1 4024
+ 112 4416
+ 5 4026
+ 127 4418
= 4419 1
+ 112 4024
+ 1 4421
+ 127 4026
+ 5 4423
= 4424 8
+ 127 25
+ 17 128
= 4426 4427
spec 3517 5 3518
spec 4428 213 4429
refl 4422
law 4431
subst 4425 4421 4346 4430 4432
+ 127 8
+ 5 128
= 4434 4435
spec 3517 1 3518
spec 4436 4024 4437
subst 4420 4422 4347 4433 4438
+ 213 13
+ 112 4440
+ 490 4413
+ 127 4442
= 4443 128
= 4442 1
+ 1 3997
+ 5 3998
= 4447 8
refl 4446
law 4449
subst 4448 3997 4024 4176 4450
spec 4374 5 4380
subst 4445 4446 4416 4451 4452
refl 4441
law 4454
subst 4444 4440 4416 4453 4455
+ 4412 1
+ 127 4172
= 4457 4458
+ 3997 1
= 4460 3513
all 4461
spec 23 112 828
spec 4462 213 4463
spec 4459 13 4464
subst 4415 4441 4417 4456 4465
subst 4415 4417 4347 4439 4466
+ 4345 8
+ 4412 18
= 4469 4457
refl 4468
law 4471
subst 4470 8 13 3796 4472
+ 1 18
= 4340 4474
refl 4337
law 4476
subst 4475 4325 4345 4368 4477
subst 4344 4468 4411 4473 4478
subst 4344 4411 4347 4467 4479
subst 4344 4347 4348 4410 4480
subst 4343 113 17 4013 4481
subst 4341 3997 127 4003 4482
mp 4338 4339 4483
intro 4484
mp 4336 828 4485
intro 4486
gen 4487
mp 116 828 4488
intro 4489
dne 4490
mp 4330 828 4491
intro 4492
gen 4493
mp 131 828 4494
intro 4495
dne 4496
intro 4497
intro 4498
gen 4499
gen 4500
gen 4501
gen 4502
mp 145 4324 4503
intro 4504
= 128 17
imp 4506 89
all 4507
imp 4508 89
= 3514 112
imp 4510 89
all 4511
imp 4512 89
= 4434 17
spec 4511 8 828
+ 213 18
= 4516 1
= 4516 13
+ 213 17
= 1 4519
refl 3501
law 4521
subst 4520 3501 112 828 4522
subst 1632 112 3501 4523 1772
+ 1 4027
+ 3501 1
+ 4519 5
= 1 4527
= 4527 1
+ 4027 1
+ 17 213
+ 4531 5
= 4532 1
+ 5 2859
spec 32 127 4357
+ 17 3997
= 4536 25
= 3514 2863
spec 15 127 828
spec 4538 1 4539
refl 4435
law 4541
subst 4537 128 2859 4540 4542
+ 4531 1
+ 17 3514
= 4544 4545
spec 4391 127 4392
spec 4546 1 4547
subst 4533 4435 4534 4543 4548
subst 4533 4534 4525 4535 4549
= 4527 13
spec 4538 5 4539
refl 4526
law 4553
subst 4551 3501 4027 4552 4554
subst 4529 4530 4525 4550 4555
subst 4528 4526 4525 4556 4554
+ 127 13
+ 213 4413
= 4559 1
+ 5 4519
= 4561 8
refl 4403
law 4563
subst 4562 3501 4027 4552 4564
all 4374
spec 34 127 828
spec 4566 1 4567
spec 3516 5 4568
subst 4560 4403 4525 4565 4569
= 4516 3514
refl 4434
law 4572
subst 4571 8 13 3796 4573
subst 4517 4558 4525 4570 4574
subst 4517 4525 4526 4557 4575
subst 4518 3501 112 4524 4576
subst 4517 113 17 4013 4577
mp 4514 4515 4578
intro 4579
mp 4513 828 4580
intro 4581
gen 4582
mp 116 828 4583
intro 4584
dne 4585
mp 4509 828 4586
intro 4587
gen 4588
mp 116 828 4589
intro 4590
dne 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
mp 126 4505 4597
intro 4598
= 3532 1
spec 106 0 828
= 3611 1
subst 4602 5 1 828 3782
mp 4600 4601 4603
intro 4604
intro 4605
gen 4606
gen 4607
mp 111 4599 4608
intro 4609
= 3524 176
spec 100 51 828
= 1 6
subst 4613 176 3495 3546 3751
subst 3529 3495 176 4614 3526
mp 4611 4612 4615
intro 4616
gen 4617
mp 103 4610 4618
intro 4619
spec 95 1 828
spec 3 1 828
mp 3 4621 4622
intro 4623
gen 4624
mp 98 4620 4625
intro 4626
= 3530 1
spec 90 0 828
mp 4628 4629 3536
intro 4630
gen 4631
mp 93 4627 4632
intro 4633
* 69 176
* 5 176
* 17 4636
= 4635 4637
imp 84 4638
all 4639
* 59 0
* 1 0
* 5 4642
= 4641 4643
ind 84
* 69 0
= 4646 1
= 0 1
* 5 0
* 17 0
= 4650 70
= 1 4649
mul0 1
law 4653
refl 4642
law 4655
subst 4652 4642 0 4654 4656
refl 4649
law 4658
subst 4651 0 4642 4657 4659
= 1 4650
mul0 5
law 4662
subst 4661 4649 0 4663 4659
subst 4648 4649 4643 4660 4664
mul0 59
law 4666
subst 4647 0 4643 4665 4667
mp 4644 4645 4668
* 1623 6
= 4670 1
+ 82 69
* 1623 5
+ 4673 1623
= 4674 1
+ 83 69
* 112 69
+ 4677 1623
= 4678 1
+ 59 5
* 17 4680
+ 69 17
* 112 4682
= 4683 4140
* 17 6
= 1 4685
mulS 5 1
law 4687
refl 4636
law 4689
subst 4686 4636 4680 4688 4690
refl 4681
law 4692
subst 4684 4680 4636 4691 4693
= 1 4683
+ 69 1
* 112 4696
+ 4677 4140
= 4697 4698
* 127 8
* 127 5
+ 4701 3988
= 4700 4702
all 4703
spec 74 17 828
spec 4704 59 4705
spec 4699 5 4706
subst 4695 4681 4676 4707 4693
subst 4679 4681 4637 4694 4708
+ 1 1623
= 4674 4710
refl 4672
law 4712
subst 4711 82 83 828 4713
subst 4675 4676 4637 4709 4714
mulS 69 1
law 4716
subst 4671 4672 4637 4715 4717
intro 4718
gen 4719
mp 4640 4669 4720
gen 4721
gen 4722
mp 87 4634 4723
intro 4724
+ 112 17
* 4726 5
= 4727 1
* 1 18
* 5 4726
= 4730 1
+ 4132 64
+ 3987 4033
= 4733 1
+ 70 64
+ 148 4033
+ 148 1
= 4736 4737
spec 66 1 828
spec 65 5 4739
refl 4735
law 4741
subst 4738 64 59 4740 4742
+ 1 4033
= 4733 4744
spec 65 17 4739
refl 4732
law 4747
subst 4745 4132 70 4746 4748
subst 4734 4735 77 4743 4749
* 5 113
+ 3987 59
= 4751 4752
spec 74 1 828
spec 73 17 4754
spec 4753 5 4755
subst 4731 4732 77 4750 4756
* 4726 1
* 1 4726
= 4758 4759
spec 66 18 828
spec 4760 1 4761
subst 4728 4729 77 4757 4762
gen 4763
gen 4764
gen 4765
mp 81 4725 4766
intro 4767
* 17 3762
* 17 176
+ 69 4770
= 4769 4771
imp 72 4772
all 4773
* 5 3530
+ 59 4649
= 4775 4776
ind 72
* 17 3532
= 4779 1
= 69 1
+ 59 0
+ 69 0
= 4783 4696
refl 4782
law 4785
subst 4784 0 4649 4664 4786
= 1 4783
add0 59
law 4789
subst 4788 4782 59 4790 4786
subst 4781 4782 4776 4787 4791
= 4779 70
refl 4775
law 4794
subst 4793 3530 1 3536 4795
subst 4780 59 4776 4792 4796
mp 4777 4778 4797
* 112 3776
= 4799 1
* 17 9
s 18
* 112 4802
= 4803 1
+ 68 17
* 112 18
+ 4806 112
= 4807 1
+ 71 17
+ 1623 148
+ 4810 112
= 4811 1
+ 70 17
+ 69 4813
+ 148 112
+ 1623 4815
+ 1623 1
= 4816 4817
* 112 6
= 1 4819
mulS 17 1
law 4821
refl 4770
law 4823
subst 4820 4770 4813 4822 4824
refl 4814
law 4826
subst 4818 4813 4770 4825 4827
+ 4810 1
+ 1623 4737
= 4829 4830
+ 1624 5
+ 4832 1
+ 1624 8
= 4833 4834
all 4835
spec 23 69 828
spec 4836 70 4837
spec 4831 17 4838
subst 4812 4814 4771 4828 4839
= 4807 2860
refl 4805
law 4842
subst 4841 68 71 828 4843
subst 4808 4809 4771 4840 4844
mulS 17 8
law 4846
subst 4804 4805 4771 4845 4847
= 4799 4140
addS 5 1
law 4850
refl 4769
law 4852
subst 4849 3762 9 4851 4853
subst 4800 4801 4771 4848 4854
intro 4855
gen 4856
mp 4774 4798 4857
gen 4858
gen 4859
mp 75 4768 4860
intro 4861
* 176 5
= 4636 4863
imp 65 4864
all 4865
= 4642 48
ind 65
= 4649 1
* 0 5
= 1 4870
spec 49 1 828
refl 48
law 4873
subst 4871 48 0 4872 4874
subst 4869 0 48 4875 4654
mp 4867 4868 4876
= 4685 1
= 4682 1
+ 64 5
* 6 17
= 1 4881
spec 62 1 828
spec 61 5 4883
refl 4863
law 4885
subst 4882 4863 4880 4884 4886
= 4682 42
refl 4680
law 4889
subst 4888 59 64 828 4890
subst 4879 4880 4863 4887 4891
subst 4878 4680 4863 4892 4688
intro 4893
gen 4894
mp 4866 4877 4895
gen 4896
mp 67 4862 4897
intro 4898
* 6 176
+ 4636 176
= 4900 4901
imp 61 4902
all 4903
* 176 0
+ 4642 0
= 4905 4906
ind 61
* 6 0
= 4909 1
+ 4649 0
= 1 4911
add0 4642
law 4913
refl 4906
law 4915
subst 4912 4906 4642 4914 4916
subst 4648 4642 4906 4917 4657
mul0 176
law 4919
subst 4910 0 4906 4918 4920
mp 4907 4908 4921
* 159 6
= 4923 1
+ 58 6
* 159 5
+ 4926 159
= 4927 1
+ 60 6
+ 69 5
+ 4930 159
= 4931 1
+ 60 5
s 4933
+ 4930 17
s 4935
= 4936 1
+ 4680 1
s 4938
+ 4682 5
s 4940
= 4941 1
+ 4680 176
+ 4682 6
= 4944 3764
refl 4943
law 4946
subst 4945 4680 4636 4691 4947
= 1 4944
addS 4680 1
law 4950
subst 4949 4943 4939 4951 4947
subst 4942 4943 4901 4948 4952
= 4936 176
+ 4930 1
+ 4696 5
= 4955 4956
+ 1623 5
+ 4958 1
+ 4817 5
= 4959 4960
all 4961
spec 29 59 828
spec 4962 1 4963
spec 4957 5 4964
refl 4934
law 4966
subst 4954 4933 4938 4965 4967
subst 4937 4939 4901 4953 4968
addS 60 5
law 4970
subst 4932 4934 4901 4969 4971
= 4927 3768
refl 4925
law 4974
subst 4973 58 60 828 4975
subst 4928 4929 4901 4972 4976
mulS 6 1
law 4978
subst 4924 4925 4901 4977 4979
intro 4980
gen 4981
mp 4904 4922 4982
gen 4983
mp 63 4899 4984
intro 4985
* 51 176
= 4987 176
imp 56 4988
all 4989
* 51 0
= 4991 0
ind 56
mul0 51
law 4994
mp 4992 4993 4995
* 51 6
= 4997 1
+ 55 51
+ 331 51
= 5000 1
+ 55 0
s 5002
+ 331 0
s 5004
= 5005 1
s 55
= 332 176
refl 5007
law 5009
subst 5008 55 1 828 5010
= 5005 176
add0 55
law 5013
refl 5003
law 5015
subst 5012 5002 55 5014 5016
subst 5006 5007 176 5011 5017
addS 55 0
law 5019
subst 5001 5003 176 5018 5020
mulS 51 1
law 5022
subst 4998 4999 176 5021 5023
intro 5024
gen 5025
mp 4990 4996 5026
mp 57 4986 5027
intro 5028
* 5 51
= 5030 1
+ 4642 1
+ 4649 5
= 5033 1
= 5033 13
refl 5032
law 5036
subst 5035 4642 0 4654 5037
subst 5034 2 1 4622 5038
mulS 1 0
law 5040
subst 5031 5032 1 5039 5041
gen 5042
mp 54 5029 5043
intro 5044
* 0 176
= 5046 0
imp 49 5047
all 5048
* 0 0
= 5050 0
ind 49
mul0 0
law 5053
mp 5051 5052 5054
* 0 6
= 5056 1
+ 48 0
+ 4870 0
= 5059 1
add0 48
law 5061
subst 5060 48 0 828 5062
mulS 0 1
law 5064
subst 5057 5058 0 5063 5065
intro 5066
gen 5067
mp 5049 5055 5068
mp 50 5045 5069
intro 5070
= 113 25
imp 5072 1228
= 128 8
= 127 5
imp 5074 5075
all 5076
spec 40 17 828
spec 5077 5 5078
spec 5073 1 5079
= 135 1
= 3880 1
spec 14 5 3525
subst 5082 13 8 5083 828
subst 5081 42 8 5084 3923
mp 36 5080 5085
intro 5086
gen 5087
gen 5088
gen 5089
mp 47 5071 5090
intro 5091
+ 17 176
= 5093 3762
imp 5094 37
imp 38 5095
all 5096
= 3532 3530
imp 5098 104
ind 38
subst 4602 3530 1 3536 828
subst 777 3532 1 5101 3785
intro 5102
mp 5099 5100 5103
= 3875 9
inj 25 8
law 5106
+ 112 6
= 5108 1
subst 5109 3762 9 4851 828
= 1 5108
addS 17 1
law 5112
refl 5093
law 5114
subst 5111 5093 3875 5113 5115
subst 3878 5093 9 5110 5116
mp 5105 5107 5117
mp 36 828 5118
intro 5119
intro 5120
gen 5121
mp 5097 5104 5122
gen 5123
gen 5124
mp 41 5092 5125
intro 5126
+ 112 18
= 5128 1
+ 4726 5
= 5130 1
+ 4413 1
+ 17 112
+ 5133 1
+ 17 113
= 5134 5135
spec 4391 17 4392
spec 5136 1 5137
= 5130 13
spec 3891 5 3892
refl 19
law 5141
subst 5139 18 4413 5140 5142
subst 5131 5132 31 5138 5143
= 1 5130
+ 4726 1
+ 112 25
= 5146 5147
= 4526 4434
all 5149
spec 23 17 828
spec 5150 5 5151
spec 5148 1 5152
subst 5145 19 20 5153 5142
subst 5129 19 31 5144 5154
gen 5155
gen 5156
gen 5157
mp 35 5127 5158
intro 5159
+ 17 13
+ 135 17
= 1 5162
spec 5150 1 5151
spec 4390 5 5164
refl 26
law 5166
subst 5163 26 5161 5165 5167
= 5128 113
refl 20
law 5170
subst 5169 8 13 3796 5171
subst 5129 5161 26 5168 5172
subst 5131 20 26 5173 5153
gen 5174
gen 5175
gen 5176
mp 30 5160 5177
intro 5178
+ 18 176
+ 17 3762
= 5180 5181
imp 21 5182
all 5183
+ 8 0
+ 5 3530
= 5185 5186
ind 21
+ 18 0
= 5189 1
= 18 25
= 1 3532
refl 3530
law 5193
subst 5192 3530 1 3536 5194
refl 8
law 5196
subst 5191 1 3530 5195 5197
add0 8
law 5199
subst 5190 8 5186 5198 5200
mp 5187 5188 5201
+ 4726 6
= 5203 1
s 19
s 5130
= 5206 1
s 20
s 5128
= 5209 1
+ 17 9
+ 112 4802
= 5212 113
= 1 3776
subst 5214 3762 9 4851 3844
refl 5211
law 5216
subst 5213 9 3762 5215 5217
= 1 5212
addS 17 8
law 5220
subst 5219 5211 5208 5221 5217
subst 5210 5211 5181 5218 5222
= 5206 176
refl 5205
law 5225
subst 5224 19 20 828 5226
subst 5207 5208 5181 5223 5227
addS 18 1
law 5229
subst 5204 5205 5181 5228 5230
intro 5231
gen 5232
mp 5184 5202 5233
gen 5234
gen 5235
mp 24 5179 5236
intro 5237
+ 176 5
= 3762 5239
imp 14 5240
all 5241
= 3530 2
ind 14
+ 0 5
= 1 5245
refl 2
law 5247
subst 5246 2 1 4622 5248
subst 4600 1 2 5249 3536
mp 5243 5244 5250
= 4802 1
s 13
+ 6 17
= 1 5254
spec 11 1 828
spec 10 5 5256
refl 5239
law 5258
subst 5255 5239 5253 5257 5259
= 4802 176
refl 9
law 5262
subst 5261 8 13 828 5263
subst 5252 5253 5239 5260 5264
subst 3777 9 5239 5265 4851
intro 5266
gen 5267
mp 5242 5251 5268
gen 5269
mp 16 5238 5270
intro 5271
+ 6 176
s 3762
= 5273 5274
imp 10 5275
all 5276
+ 176 0
= 5278 3531
ind 10
+ 6 0
= 5281 1
subst 3726 1 3530 5195 3751
add0 176
law 5284
subst 5282 176 3531 5283 5285
mp 5279 5280 5286
+ 159 6
= 5288 1
s 7
s 3778
= 5291 1
s 9
s 4802
= 5294 176
refl 5293
law 5296
subst 5295 9 3762 5215 5297
= 5291 176
refl 5290
law 5300
subst 5299 7 9 828 5301
subst 5292 5293 5274 5298 5302
addS 6 1
law 5304
subst 5289 5290 5274 5303 5305
intro 5306
gen 5307
mp 5277 5287 5308
gen 5309
mp 12 5272 5310
intro 5311
+ 0 176
= 5313 176
imp 3 5314
all 5315
+ 0 0
= 5317 0
ind 3
add0 0
law 5320
mp 5318 5319 5321
+ 0 6
= 5323 1
s 2
s 5245
= 5326 176
refl 5325
law 5328
subst 5327 2 1 828 5329
addS 0 1
law 5331
subst 5324 5325 176 5330 5332
intro 5333
gen 5334
mp 5316 5322 5335
mp 4 5312 5336"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (n3 = n4)))))))) :=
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
