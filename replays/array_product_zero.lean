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
= 25 7
imp 26 9
all 27
imp 28 9
+ 14 23
= 13 30
imp 31 9
all 32
imp 33 9
imp 34 9
imp 29 35
imp 36 9
s 5
+ 38 3
= 39 0
imp 40 9
all 41
imp 42 9
s 13
+ 44 3
v n4
* 24 46
s 47
= 45 48
imp 49 9
all 50
imp 51 9
v n5
* 3 48
+ 54 13
= 53 55
imp 56 9
all 57
imp 58 9
imp 59 9
imp 52 60
imp 61 9
v n7
* 24 63
s 64
= 39 65
imp 66 9
all 67
imp 68 9
v n8
* 3 65
+ 71 5
= 70 72
imp 73 9
all 74
imp 75 9
imp 76 9
imp 69 77
imp 78 9
* 13 5
s 80
+ 81 3
s 24
* 83 46
s 84
= 82 85
imp 86 9
all 87
imp 88 9
* 3 85
+ 90 80
= 53 91
imp 92 9
all 93
imp 94 9
imp 95 9
imp 89 96
imp 97 9
imp 98 9
imp 79 99
imp 100 9
imp 101 9
imp 62 102
imp 103 9
imp 104 9
all 105
imp 106 9
imp 107 9
all 108
imp 109 9
imp 43 110
all 111
imp 112 9
imp 37 113
imp 114 9
imp 115 9
imp 22 116
imp 117 9
imp 118 9
all 119
imp 120 9
imp 121 9
all 122
imp 123 9
= 3 1
imp 124 125
all 126
all 127
all 128"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
+ 229 1
= 341 327
imp 342 89
all 343
imp 344 89
+ 332 107
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
= 7 0
imp 354 89
all 355
imp 356 89
v n7
* 229 358
s 359
= 7 360
imp 361 89
all 362
imp 363 89
v n8
* 1 360
+ 366 5
= 365 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 364 372
imp 373 89
s 69
+ 375 1
s 229
* 377 122
s 378
= 376 379
imp 380 89
all 381
imp 382 89
* 1 379
+ 384 69
= 208 385
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
imp 392 89
imp 374 393
imp 394 89
imp 395 89
imp 304 396
imp 397 89
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 357 404
all 405
imp 406 89
imp 353 407
imp 408 89
imp 409 89
imp 340 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 415 89
all 416
hyp
= 5 51
= 17 51
* 51 17
s 421
= 207 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 122
= 107 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
= 7 422
imp 436 89
all 437
imp 438 89
+ 427 5
= 107 440
imp 441 89
all 442
imp 443 89
imp 444 89
imp 439 445
imp 446 89
= 107 1
imp 447 448
imp 435 449
* 51 107
s 451
= 155 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 17
= 122 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
= 7 452
imp 466 89
all 467
imp 468 89
+ 457 5
= 122 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 469 475
imp 476 89
imp 477 99
imp 465 478
all 479
v n6
= 481 297
imp 482 89
all 483
imp 484 89
imp 485 89
imp 295 486
imp 487 89
= 481 309
imp 489 89
all 490
imp 491 89
imp 492 89
imp 308 493
imp 494 89
imp 495 99
imp 488 496
all 497
all 498
all 499
spec 322 5 418
spec 500 1 501
spec 320 0 502
spec 480 17 503
spec 450 51 504
mp 353 505 418
mp 340 506 418
intro 507
mp 406 418 418
intro 509
intro 510
mp 408 418 511
intro 512
dne 513
mp 406 508 514
intro 515
mp 353 418 418
intro 517
intro 518
mp 408 418 519
intro 520
dne 521
mp 353 516 522
intro 523
mp 409 418 418
intro 525
intro 526
mp 411 418 527
intro 528
dne 529
mp 409 524 530
intro 531
mp 340 418 418
intro 533
intro 534
mp 411 418 535
intro 536
dne 537
mp 340 532 538
intro 539
mp 412 540 418
mp 420 418 541
intro 542
gen 543
mp 414 418 544
intro 545
dne 546
mp 419 418 547
intro 548
gen 549
mp 417 418 550
intro 551
dne 552
intro 553
gen 554
gen 555
gen 556
intro 557
* 291 1
+ 559 5
= 560 208
imp 561 89
all 562
imp 563 89
imp 564 89
imp 308 565
imp 566 89
+ 559 17
= 568 208
imp 569 89
all 570
imp 571 89
imp 572 89
imp 295 573
imp 574 89
* 206 208
s 576
= 341 577
imp 578 89
all 579
imp 580 89
* 577 1
+ 582 107
= 583 481
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
= 7 577
imp 591 89
all 592
imp 593 89
+ 582 5
= 595 481
imp 596 89
all 597
imp 598 89
imp 599 89
imp 594 600
imp 601 89
= 17 1
imp 602 603
imp 590 604
* 209 481
s 606
= 155 607
imp 608 89
all 609
imp 610 89
* 607 1
+ 612 17
= 613 358
imp 614 89
all 615
imp 616 89
imp 617 89
imp 611 618
imp 619 89
= 7 607
imp 621 89
all 622
imp 623 89
+ 612 5
= 625 358
imp 626 89
all 627
imp 628 89
imp 629 89
imp 624 630
imp 631 89
imp 632 99
imp 620 633
all 634
= 235 365
imp 636 89
all 637
imp 638 89
imp 639 89
imp 233 640
imp 641 89
= 247 365
imp 643 89
all 644
imp 645 89
imp 646 89
imp 246 647
imp 648 89
imp 649 99
imp 642 650
all 651
all 652
spec 259 122 418
spec 653 261 654
spec 635 5 655
spec 605 1 656
* 1 577
+ 658 5
= 481 659
imp 660 89
all 661
imp 662 89
imp 663 89
imp 594 664
imp 665 89
imp 666 602
* 154 481
s 668
= 7 669
imp 670 89
all 671
imp 672 89
* 1 669
+ 674 5
= 358 675
imp 676 89
all 677
imp 678 89
imp 679 89
imp 673 680
imp 681 89
* 669 1
+ 683 5
= 684 358
imp 685 89
all 686
imp 687 89
imp 688 89
imp 673 689
imp 690 89
imp 682 691
all 692
= 365 268
imp 694 89
all 695
imp 696 89
imp 697 89
imp 266 698
imp 699 89
= 277 365
imp 701 89
all 702
imp 703 89
imp 704 89
imp 266 705
imp 706 89
imp 700 707
all 708
all 709
spec 288 122 418
spec 710 107 711
spec 693 17 712
spec 667 5 713
mp 304 714 418
mp 575 657 715
spec 667 1 713
mp 316 717 418
mp 567 716 718
intro 719
intro 720
gen 721
gen 722
gen 723
gen 724
gen 725
mp 323 558 726
intro 727
mp 266 418 418
intro 729
intro 730
mp 274 418 731
intro 732
dne 733
mp 266 418 734
mp 272 418 418
intro 736
intro 737
mp 274 418 738
intro 739
dne 740
spec 570 1 418
* 291 5
+ 743 17
= 744 1
= 1 208
refl 122
law 747
subst 746 122 268 418 748
= 744 42
= 559 296
spec 66 262 418
spec 751 1 752
refl 277
law 754
subst 750 276 267 753 755
subst 745 268 122 749 756
mp 278 742 757
intro 758
mp 572 418 759
intro 760
gen 761
mp 271 741 762
intro 763
dne 764
mp 281 735 765
intro 766
intro 767
gen 768
gen 769
gen 770
gen 771
mp 289 728 772
intro 773
imp 219 89
all 775
= 107 17
+ 214 17
= 215 778
+ 1 122
+ 1 107
= 780 781
= 122 107
imp 782 783
+ 1 208
= 785 13
= 208 5
imp 786 787
all 788
spec 46 107 418
spec 789 17 790
spec 784 214 791
* 209 17
+ 793 122
= 794 1
= 481 1
* 209 1
+ 797 107
+ 793 107
= 798 799
= 1 5
= 1 17
= 8 107
imp 803 89
all 804
imp 805 89
imp 806 603
imp 116 807
spec 197 5 418
spec 808 1 809
= 341 209
imp 811 89
all 812
imp 813 89
s 481
= 207 815
imp 816 89
all 817
imp 818 89
* 209 5
+ 820 107
= 821 481
+ 797 122
= 823 481
imp 824 182
imp 822 825
imp 819 826
+ 209 1
s 358
= 828 829
imp 830 89
all 831
imp 832 89
* 815 5
+ 834 122
= 835 358
* 815 1
+ 837 208
= 838 358
imp 839 182
imp 836 840
imp 833 841
all 842
+ 815 1
s 365
= 844 845
imp 846 89
all 847
imp 848 89
* 829 5
+ 850 208
= 851 365
* 829 1
+ 853 17
= 854 365
imp 855 182
imp 852 856
imp 849 857
all 858
all 859
v n9
s 861
= 207 862
imp 863 89
all 864
imp 865 89
* 845 5
+ 867 107
= 868 861
* 845 1
+ 870 17
= 871 861
imp 872 182
imp 869 873
imp 866 874
all 875
all 876
all 877
v n10
= 215 879
= 218 879
imp 881 182
imp 880 882
imp 213 883
all 884
all 885
all 886
all 887
spec 227 208 418
spec 888 122 889
spec 878 17 890
spec 860 107 891
spec 843 1 892
spec 827 5 893
mp 814 894 418
mp 219 895 418
mp 216 896 418
mp 103 810 897
= 828 815
imp 899 89
all 900
imp 901 89
= 794 481
= 798 481
imp 904 806
imp 903 905
imp 902 906
= 844 829
imp 908 89
all 909
imp 910 89
+ 834 208
= 912 358
+ 837 122
= 914 358
imp 915 182
imp 913 916
imp 911 917
all 918
+ 829 1
= 920 845
imp 921 89
all 922
imp 923 89
+ 850 481
= 925 365
imp 926 856
imp 924 927
all 928
all 929
spec 878 107 890
spec 930 17 931
spec 919 5 932
spec 907 1 933
mp 213 934 418
mp 216 935 418
mp 219 936 418
mp 182 898 937
refl 5
law 939
subst 802 5 1 938 940
refl 1
law 942
subst 801 1 5 941 943
refl 778
law 945
subst 800 5 1 944 946
= 1 821
refl 218
law 949
subst 948 218 208 418 950
subst 796 218 778 947 951
subst 795 208 778 952 418
mp 779 792 953
mp 777 418 954
intro 955
gen 956
mp 776 418 957
intro 958
dne 959
mp 37 418 960
intro 961
gen 962
mp 238 418 963
intro 964
dne 965
intro 966
mp 251 418 418
intro 968
intro 969
mp 253 418 970
intro 971
dne 972
mp 251 967 973
intro 974
mp 246 418 418
intro 976
intro 977
mp 253 418 978
intro 979
dne 980
mp 246 975 981
intro 982
mp 254 983 418
intro 984
mp 239 418 418
intro 986
intro 987
mp 241 418 988
intro 989
dne 990
mp 239 985 991
intro 992
mp 233 418 418
intro 994
intro 995
mp 241 418 996
intro 997
dne 998
mp 233 993 999
intro 1000
mp 242 1001 418
intro 1002
intro 1003
gen 1004
gen 1005
gen 1006
gen 1007
mp 260 774 1008
intro 1009
s 794
+ 1011 1
= 1012 794
imp 1013 89
all 1014
imp 1015 89
spec 167 215 418
+ 821 1
= 1018 794
imp 1019 89
all 1020
imp 1021 89
= 1012 821
imp 1023 89
all 1024
imp 1025 89
* 815 107
+ 1027 208
s 1028
+ 1029 1
* 815 17
+ 1031 122
= 1030 1032
imp 1033 89
all 1034
imp 1035 89
+ 1032 1
= 1037 5
imp 1038 89
all 1039
imp 1040 89
= 1030 5
imp 1042 89
all 1043
imp 1044 89
imp 1041 1045
imp 1036 1046
* 829 122
+ 1048 481
s 1049
+ 1050 1
= 1051 17
imp 1052 89
all 1053
imp 1054 89
= 1051 5
imp 1056 89
all 1057
imp 1058 89
imp 103 1059
imp 1055 1060
all 1061
s 215
spec 120 1063 418
spec 1062 218 1064
spec 1047 215 1065
+ 793 209
+ 1067 1
= 1068 821
imp 1069 89
all 1070
imp 1071 89
= 1012 1067
imp 1073 89
all 1074
imp 1075 89
+ 1027 815
= 1030 1077
imp 1078 89
all 1079
imp 1080 89
+ 1077 1
= 1082 5
imp 1083 89
all 1084
imp 1085 89
imp 1086 1045
imp 1081 1087
+ 214 206
spec 1062 1089 1064
spec 1088 218 1090
+ 793 206
+ 1092 1
= 1093 1067
imp 1094 89
all 1095
imp 1096 89
= 1012 1092
imp 1098 89
all 1099
imp 1100 89
+ 1027 209
= 1030 1102
imp 1103 89
all 1104
imp 1105 89
+ 1102 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
imp 1111 1045
imp 1106 1112
+ 214 229
spec 1062 1114 1064
spec 1113 1089 1115
= 1063 1114
= 1011 1
imp 1118 1045
spec 105 1063 418
spec 1119 1114 1120
= 1 1092
addS 214 107
law 1123
refl 1114
law 1125
subst 1122 1114 1063 1124 1126
mp 1117 1121 1127
mp 1101 1116 1128
+ 793 1
= 1130 793
imp 1131 89
all 1132
imp 1133 89
+ 1027 1
= 1135 1027
imp 1136 89
all 1137
imp 1138 89
= 828 5
imp 1140 89
all 1141
imp 1142 89
+ 1027 5
= 1107 1144
imp 1145 89
all 1146
imp 1147 89
imp 1143 1148
imp 1139 1149
+ 1048 1
= 1151 1048
imp 1152 89
all 1153
imp 1154 89
+ 1048 17
+ 1156 1
+ 1048 5
= 1157 1158
imp 1159 89
all 1160
imp 1161 89
imp 103 1162
imp 1155 1163
all 1164
* 845 208
+ 1166 1
= 1167 107
imp 1168 89
all 1169
imp 1170 89
+ 1166 17
+ 1172 1
= 1173 130
imp 1174 89
all 1175
imp 1176 89
imp 103 1177
imp 1171 1178
all 1179
all 1180
spec 139 214 418
spec 1181 214 1182
spec 1165 229 1183
spec 1150 206 1184
spec 92 214 418
mp 1134 1185 1186
mp 213 1187 418
mp 1097 1129 1188
mp 1076 1091 1189
+ 820 1
= 1191 821
imp 1192 89
all 1193
imp 1194 89
= 1068 820
imp 1196 89
all 1197
imp 1198 89
= 1082 1031
imp 1200 89
all 1201
imp 1202 89
+ 1031 1
= 1204 5
imp 1205 89
all 1206
imp 1207 89
imp 1208 1086
imp 1203 1209
+ 1048 829
+ 1211 1
= 1212 17
imp 1213 89
all 1214
imp 1215 89
= 1212 5
imp 1217 89
all 1218
imp 1219 89
imp 103 1220
imp 1216 1221
all 1222
spec 120 1089 418
spec 1223 217 1224
spec 1210 218 1225
* 209 154
+ 1227 1
= 1228 820
imp 1229 89
all 1230
imp 1231 89
= 1068 1227
imp 1233 89
all 1234
imp 1235 89
* 815 229
= 1082 1237
imp 1238 89
all 1239
imp 1240 89
+ 1237 1
= 1242 5
imp 1243 89
all 1244
imp 1245 89
imp 1246 1086
imp 1241 1247
* 206 6
spec 1223 1249 1224
spec 1248 217 1250
= 1089 1249
= 1067 1
imp 1253 1086
spec 105 1089 418
spec 1254 1249 1255
= 1 1227
mulS 206 5
law 1258
refl 1249
law 1260
subst 1257 1249 1089 1259 1261
mp 1252 1256 1262
mp 1236 1251 1263
= 828 209
imp 1265 89
all 1266
imp 1267 89
= 844 815
imp 1269 89
all 1270
imp 1271 89
= 341 5
imp 1273 89
all 1274
imp 1275 89
= 1242 834
imp 1277 89
all 1278
imp 1279 89
imp 1276 1280
imp 1272 1281
= 920 829
imp 1283 89
all 1284
imp 1285 89
* 829 17
+ 1287 1
= 1288 850
imp 1289 89
all 1290
imp 1291 89
imp 103 1292
imp 1286 1293
all 1294
+ 845 1
= 1296 107
imp 1297 89
all 1298
imp 1299 89
* 845 17
+ 1301 1
= 1302 143
imp 1303 89
all 1304
imp 1305 89
imp 103 1306
imp 1300 1307
all 1308
all 1309
spec 152 206 418
spec 1310 206 1311
spec 1295 6 1312
spec 1282 1 1313
spec 92 206 418
mp 1268 1314 1315
mp 190 1316 418
mp 1232 1264 1317
mp 1199 1226 1318
= 218 218
spec 1193 17 418
mp 1320 1321 950
intro 1322
mp 1195 1319 1323
mp 1072 1190 1324
mp 1026 1066 1325
= 218 215
= 821 1
imp 1328 1041
spec 105 218 418
spec 1329 215 1330
= 1 794
refl 215
law 1333
subst 1332 215 208 418 1334
subst 1328 208 215 1335 418
mp 1327 1331 1336
mp 1022 1326 1337
mp 1016 1017 1338
intro 1339
imp 182 89
spec 204 1 418
spec 203 5 1342
mp 1341 1343 418
mp 190 1340 1344
intro 1345
dne 1346
intro 1347
intro 1348
intro 1349
gen 1350
gen 1351
gen 1352
gen 1353
gen 1354
gen 1355
mp 228 1010 1356
intro 1357
imp 801 89
spec 193 1 418
spec 192 5 1360
imp 116 89
imp 1362 806
spec 184 5 418
spec 1363 1 1364
mp 178 1365 418
mp 182 1361 1366
imp 603 116
spec 105 5 418
spec 1368 1 1369
subst 801 1 5 418 943
mp 99 1370 1371
mp 103 418 1372
intro 1373
mp 1359 1367 1374
intro 1375
gen 1376
gen 1377
mp 205 1358 1378
intro 1379
= 155 17
imp 1381 89
all 1382
imp 1383 89
spec 167 5 418
= 341 17
imp 1386 89
all 1387
imp 1388 89
imp 103 1276
imp 1389 1390
= 207 17
imp 1392 89
all 1393
imp 1394 89
= 207 5
imp 1396 89
all 1397
imp 1398 89
imp 103 1399
imp 1395 1400
all 1401
spec 120 6 418
spec 1402 1 1403
spec 1391 5 1404
imp 603 89
imp 1406 1276
imp 116 1407
spec 193 5 418
spec 1408 1 1409
mp 103 1410 418
mp 186 1411 418
mp 190 1405 1412
mp 182 1413 418
mp 1384 1385 1414
intro 1415
dne 1416
intro 1417
intro 1418
gen 1419
gen 1420
mp 198 1380 1421
intro 1422
spec 176 1 418
mp 170 1424 418
= 207 107
imp 1426 89
all 1427
imp 1428 89
spec 1427 1 418
+ 206 5
= 1431 1
= 1 107
= 1 128
refl 130
law 1435
subst 1434 130 17 418 1436
refl 17
law 1438
subst 1433 17 130 1437 1439
= 1431 123
subst 802 5 171 418 940
+ 51 781
+ 107 171
+ 122 6
= 1 1445
= 1445 1
+ 51 1
+ 107 1448
+ 51 5
+ 122 1450
= 1451 1
+ 51 108
+ 122 5
+ 51 1454
= 1455 1448
= 123 780
spec 15 107 418
spec 1457 1 1458
refl 1453
law 1460
subst 1456 108 781 1459 1461
+ 122 1448
+ 51 123
= 1463 1464
+ 208 8
+ 208 1
+ 5 1467
= 1466 1468
all 1469
spec 34 107 418
spec 1470 51 1471
spec 1465 1 1472
subst 1452 1453 1443 1462 1473
= 1445 123
= 6 1
+ 1 51
spec 15 1 418
spec 14 51 1478
+ 5 51
= 1 1480
= 1480 1
+ 1 0
s 1483
+ 5 0
s 1485
= 1486 171
add0 1
law 1488
refl 1484
law 1490
subst 1487 1483 1 1489 1491
addS 1 0
law 1493
subst 1482 1484 171 1492 1494
refl 1477
law 1496
subst 1481 1477 171 1495 1497
subst 1476 1477 1448 1479 1498
refl 1444
law 1500
subst 1475 171 1448 1499 1501
subst 1447 1449 1443 1474 1502
subst 1446 1444 1443 1503 1501
+ 51 107
+ 1505 1
+ 51 122
+ 1507 5
= 1508 1
+ 1507 1
= 1510 1464
+ 1450 1
+ 51 8
= 1512 1513
all 1514
spec 23 51 418
spec 1515 107 1516
spec 1511 1 1517
subst 1509 1453 1443 1462 1518
= 1431 13
= 206 1
+ 107 51
spec 1457 51 1458
+ 122 51
= 1 1524
= 1524 1
+ 107 0
s 1527
+ 122 0
s 1529
= 1530 171
add0 107
law 1532
refl 1528
law 1534
subst 1531 1527 107 1533 1535
addS 107 0
law 1537
subst 1526 1528 229 1536 1538
refl 1522
law 1540
subst 1525 1522 229 1539 1541
subst 1521 1522 1505 1523 1542
refl 341
law 1544
subst 1520 229 1505 1543 1545
subst 1432 1506 1443 1519 1546
subst 1432 1443 1444 1504 1547
subst 1441 171 5 1442 1548
subst 1432 130 17 1440 1549
mp 1386 1430 1550
intro 1551
mp 1429 418 1552
intro 1553
gen 1554
mp 174 1425 1555
intro 1556
dne 1557
mp 1389 418 1558
intro 1559
= 107 108
subst 801 1 0 418 943
= 1 1527
+ 17 0
add0 17
law 1565
refl 1564
law 1567
subst 1563 1564 17 1566 1568
subst 1561 0 1 1562 1569
subst 448 25 5 418 1570
mp 37 418 1571
intro 1572
dne 1573
mp 1389 418 1574
intro 1575
mp 170 1560 1576
intro 1577
dne 1578
mp 1389 418 1579
intro 1580
gen 1581
mp 102 418 1582
intro 1583
dne 1584
intro 1585
intro 1586
gen 1587
gen 1588
mp 194 1423 1589
intro 1590
imp 190 89
= 8 154
imp 1593 89
all 1594
imp 1595 89
imp 1592 1596
all 1597
imp 184 1598
all 1599
imp 97 89
= 8 0
imp 1602 89
all 1603
imp 1604 89
imp 1601 1605
all 1606
ind 184
spec 97 1 418
mp 97 418 1609
intro 1610
dne 1611
intro 1612
gen 1613
mp 1607 1608 1614
= 25 229
imp 1616 89
all 1617
imp 1618 89
= 8 206
imp 1620 89
all 1621
imp 1622 89
spec 161 1 418
spec 160 17 1624
= 123 5
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
= 8 122
imp 1631 89
all 1632
imp 1633 89
imp 1630 1634
spec 1635 1 418
= 207 6
imp 1637 89
all 1638
imp 1639 89
imp 1629 1640
spec 161 17 418
spec 1641 1 1642
mp 116 1643 418
subst 1399 171 5 1442 1644
mp 1389 418 1645
intro 1646
mp 1362 1636 1647
mp 806 1625 1648
subst 1623 171 5 1442 1649
mp 1619 418 1650
intro 1651
gen 1652
mp 174 1425 1653
intro 1654
dne 1655
mp 1596 418 1656
intro 1657
= 8 229
imp 1659 89
all 1660
imp 1661 89
spec 97 6 418
subst 1662 0 1 1562 1663
mp 1596 418 1664
intro 1665
mp 170 1658 1666
intro 1667
dne 1668
intro 1669
gen 1670
intro 1671
gen 1672
mp 1600 1615 1673
mp 185 1591 1674
intro 1675
= 171 0
imp 1677 89
= 6 171
imp 1679 89
all 1680
imp 1681 89
imp 1678 1682
imp 176 1683
all 1684
= 0 0
imp 1686 89
= 0 171
imp 1688 89
all 1689
imp 1690 89
imp 1687 1691
ind 176
refl 0
law 1694
mp 1686 418 1695
intro 1696
dne 1697
intro 1698
mp 1692 1693 1699
= 171 171
spec 1680 1 418
refl 171
law 1703
mp 1701 1702 1704
intro 1705
intro 1706
intro 1707
gen 1708
mp 1685 1700 1709
mp 177 1676 1710
intro 1711
nz 1
law 1713
+ 5 171
= 1715 1485
+ 1 6
= 1717 1483
= 6 0
imp 1718 1719
+ 1 154
= 1721 13
= 154 5
imp 1722 1723
all 1724
spec 46 171 418
spec 1725 0 1726
spec 1720 5 1727
+ 17 6
= 1729 1
+ 154 5
= 1731 1
= 1 1564
add0 5
law 1734
refl 1485
law 1736
subst 1733 1485 5 1735 1737
subst 1732 5 1485 1738 418
+ 51 13
= 1 1731
+ 51 17
+ 1742 5
= 1743 1
+ 51 18
= 1745 1448
= 25 42
spec 15 5 418
spec 1747 1 1748
refl 1513
law 1750
subst 1746 8 13 1749 1751
+ 1742 1
+ 51 25
= 1753 1754
spec 1515 5 1516
spec 1755 1 1756
subst 1744 1513 1740 1752 1757
= 1731 13
= 154 1
spec 1747 51 1748
+ 17 51
= 1 1762
= 1762 1
s 1564
= 1765 171
refl 1486
law 1767
subst 1766 1485 5 1735 1768
addS 5 0
law 1770
subst 1764 1486 6 1769 1771
refl 1480
law 1773
subst 1763 1480 6 1772 1774
subst 1760 1480 1450 1761 1775
refl 7
law 1777
subst 1759 6 1450 1776 1778
subst 1732 1512 1740 1758 1779
subst 1741 7 1740 1780 1778
+ 5 1448
+ 17 1450
= 1783 1
+ 17 1448
= 1785 1754
+ 107 8
+ 5 108
= 1787 1788
all 1789
spec 34 5 418
spec 1790 51 1791
spec 1786 1 1792
subst 1784 1513 1740 1752 1793
= 1729 25
refl 1715
law 1796
subst 1795 171 1448 1499 1797
subst 1730 1782 1740 1794 1798
subst 1730 1740 7 1781 1799
subst 1730 7 1485 1739 1800
mp 1716 1728 1801
mp 1677 1714 1802
mp 89 418 1803
intro 1804
gen 1805
mp 165 418 1806
intro 1807
dne 1808
intro 1809
gen 1810
mp 168 1712 1811
intro 1812
= 341 154
imp 1814 89
all 1815
imp 1816 89
spec 1815 1 418
+ 229 5
= 1819 171
= 1 130
refl 25
law 1822
subst 1821 25 5 418 1823
subst 802 5 25 1824 940
= 1819 1
+ 51 42
s 25
s 130
= 1 1829
= 1829 1
+ 42 51
+ 5 107
+ 1833 51
= 1834 1
+ 1 1742
= 1782 1513
spec 34 1 418
spec 33 51 1838
spec 1837 17 1839
+ 1 1762
+ 5 1522
= 1842 8
= 108 781
spec 15 17 418
spec 1844 51 1845
refl 1841
law 1847
subst 1843 1762 1742 1846 1848
+ 1833 1
= 1850 1788
spec 23 1 418
spec 22 17 1852
spec 1851 51 1853
subst 1835 1841 1836 1849 1854
subst 1835 1836 1827 1840 1855
s 42
= 1 1834
+ 42 0
s 1859
+ 1833 0
s 1861
= 1862 171
add0 42
law 1864
refl 1860
law 1866
subst 1863 1859 42 1865 1867
addS 42 0
law 1869
subst 1835 1860 1857 1868 1870
refl 1832
law 1872
subst 1858 1832 1857 1871 1873
= 1829 171
spec 1844 1 1845
refl 1828
law 1877
subst 1875 25 42 1876 1878
subst 1831 1857 1832 1874 1879
subst 1831 1832 1827 1856 1880
subst 1830 1828 1827 1881 1878
+ 1505 5
= 1883 1
+ 51 130
= 1885 1448
refl 1754
law 1887
subst 1886 25 42 1876 1888
= 1506 1453
spec 1515 17 1516
spec 1890 1 1891
subst 1884 1754 1827 1889 1892
= 1819 13
= 229 1
= 1 1522
= 1522 1
= 1528 171
refl 1765
law 1899
subst 1898 1564 17 1566 1900
addS 17 0
law 1902
subst 1897 1765 154 1901 1903
refl 1762
law 1905
subst 1896 1762 154 1904 1906
subst 1895 1762 1742 1846 1907
refl 155
law 1909
subst 1894 154 1742 1908 1910
subst 1826 1753 1827 1893 1911
subst 1826 1827 1828 1882 1912
subst 1820 25 5 1825 1913
mp 156 1818 1914
intro 1915
mp 1817 418 1916
intro 1917
gen 1918
mp 102 418 1919
intro 1920
dne 1921
intro 1922
gen 1923
gen 1924
mp 162 1813 1925
intro 1926
* 208 107
+ 1928 1
= 1929 141
imp 1930 89
all 1931
imp 1932 89
* 481 122
+ 1934 1
= 1935 1928
imp 1936 89
all 1937
imp 1938 89
* 5 107
* 122 1
+ 1940 1941
+ 1928 1942
= 1943 141
spec 1937 1942 418
* 17 122
+ 1946 64
+ 1934 1947
* 1 107
= 1948 1949
+ 208 5
+ 481 17
= 1 1952
refl 1951
law 1954
subst 1953 1951 122 418 1955
subst 746 122 1951 1956 748
* 1952 5
+ 1946 1958
+ 1934 1959
* 1952 1
= 1960 1961
= 1 1454
refl 108
law 1964
subst 1963 108 17 418 1965
subst 1433 17 108 1966 1439
= 1960 1
* 1 208
* 107 208
+ 1940 1970
+ 1969 1971
+ 64 1972
* 1951 108
* 1952 1454
= 1 1975
= 1975 1
+ 5 208
* 1978 781
+ 17 481
+ 5 122
* 1980 1981
= 1982 1
+ 64 1940
+ 1969 1970
+ 1984 1985
* 5 17
+ 1987 1946
* 5 481
* 122 481
+ 1989 1990
+ 1988 1991
= 1992 1
+ 1940 1985
+ 64 1994
+ 1946 1991
+ 1987 1996
+ 1987 1
= 1997 1998
+ 1989 1
+ 1946 2000
+ 1946 1
+ 1989 2002
= 2001 2003
+ 1970 8
+ 1970 1
+ 5 2006
= 2005 2007
all 2008
spec 34 1940 418
spec 2009 1969 2010
spec 2004 1970 2011
refl 1995
law 2013
subst 1999 1994 1972 2012 2014
+ 1988 1
+ 1987 2002
= 2016 2017
* 17 107
+ 2019 5
+ 2020 1
+ 2019 8
= 2021 2022
all 2023
spec 23 64 418
spec 2024 1940 2025
spec 2018 1985 2026
subst 1993 1995 1973 2015 2027
* 5 781
* 208 781
+ 2029 2030
* 17 1981
* 481 1981
+ 2032 2033
= 2034 1
+ 1984 2030
+ 1988 2033
= 2037 2016
= 2033 1
* 208 1
+ 2040 1928
* 481 5
+ 2042 1934
= 2043 1
+ 1969 1928
+ 1989 1934
= 2046 2000
* 481 1
* 1 481
= 2048 2049
spec 66 208 418
spec 2050 107 2051
refl 2045
law 2053
subst 2047 1928 1970 2052 2054
+ 1 1934
= 2043 2056
spec 2050 1 2051
refl 2041
law 2059
subst 2057 2040 1969 2058 2060
subst 2044 2045 1985 2055 2061
* 481 8
+ 2042 2048
= 2063 2064
* 358 8
* 358 5
* 358 1
+ 2067 2068
= 2066 2069
all 2070
spec 74 208 418
spec 2071 1 2072
spec 2065 107 2073
subst 2039 2041 1985 2062 2074
refl 2036
law 2076
subst 2038 2030 1985 2075 2077
+ 1 2033
= 2034 2079
= 2032 1
+ 59 1940
+ 69 1946
+ 1 1946
= 2083 2084
* 1 17
= 70 2086
spec 66 5 418
spec 2087 1 2088
refl 2082
law 2090
subst 2085 59 64 2089 2091
* 107 8
* 107 1
+ 143 2094
= 2093 2095
all 2096
spec 74 5 418
spec 2097 1 2098
spec 72 107 2099
subst 2081 2082 1984 2092 2100
refl 2031
law 2102
subst 2080 2029 1984 2101 2103
subst 2035 2036 1986 2078 2104
* 1980 1
+ 70 2048
= 2106 2107
* 130 1
+ 2094 59
= 2109 2110
all 2111
spec 80 5 418
spec 2112 208 2113
spec 2108 781 2114
subst 1983 2031 1986 2105 2115
subst 1983 1986 1973 2028 2116
* 1978 108
* 1980 1454
= 2119 2106
refl 2118
law 2121
subst 2120 108 781 1459 2122
* 1 1454
= 1975 2124
+ 481 1
+ 1 481
= 2126 2127
spec 15 208 418
spec 2128 5 2129
refl 1974
law 2131
subst 2125 1951 1978 2130 2132
subst 1977 2118 1979 2123 2133
subst 1977 1979 1973 2117 2134
subst 1976 1974 1973 2135 2132
+ 1969 1940
+ 64 2137
+ 1970 2138
+ 1989 1946
+ 1987 2140
+ 1990 2141
= 2142 1
+ 1970 2137
+ 64 2144
+ 1990 2140
+ 1987 2146
= 2147 1998
= 2146 1
+ 1970 1940
+ 1969 2150
+ 1990 1946
+ 1989 2152
= 2153 2000
+ 1990 1
+ 1 1990
= 2155 2156
spec 15 1970 418
spec 2157 1940 2158
refl 2151
law 2160
subst 2154 2150 1971 2159 2161
+ 1990 2000
+ 1989 2155
= 2163 2164
* 208 358
+ 2166 8
+ 2166 1
+ 5 2168
= 2167 2169
all 2170
spec 34 1970 418
spec 2171 1969 2172
spec 2165 1940 2173
subst 2149 2151 1972 2162 2174
refl 2145
law 2176
subst 2148 2144 1972 2175 2177
+ 1990 1998
+ 1987 2155
= 2179 2180
spec 2171 64 2172
spec 2181 2137 2182
subst 2143 2145 1973 2178 2183
* 1951 1
+ 1940 2185
+ 1970 2186
+ 1990 1959
= 2188 2155
= 1959 1
+ 64 1969
+ 1940 2191
+ 1987 1989
+ 1946 2193
= 2194 1
+ 1940 1969
+ 64 2196
+ 1946 1989
+ 1987 2198
= 2199 1998
= 2002 2084
spec 15 1940 418
spec 2201 1969 2202
refl 2197
law 2204
subst 2200 2196 2137 2203 2205
+ 1946 1998
= 2207 2017
spec 2009 64 2010
spec 2208 1969 2209
subst 2195 2197 2138 2206 2210
= 1959 2002
= 1958 1
* 1978 1
* 1980 5
= 2215 1
+ 59 2040
+ 69 2042
= 2218 1
+ 64 2040
+ 1987 2042
= 2221 1998
refl 2220
law 2223
subst 2222 2040 1969 2058 2224
+ 1 2042
= 2218 2226
refl 2217
law 2228
subst 2227 59 64 2089 2229
subst 2219 2220 2191 2225 2230
spec 2108 1 2114
subst 2216 2217 2191 2231 2232
= 1958 64
refl 2185
law 2235
subst 2234 1951 1978 2130 2236
subst 2213 2214 2191 2233 2237
refl 2186
law 2239
subst 2212 2185 2191 2238 2240
subst 2190 2192 2138 2211 2241
refl 2187
law 2243
subst 2189 2186 2138 2242 2244
+ 1 1959
= 1960 2246
+ 1928 2186
refl 2248
law 2249
subst 2247 1928 1970 2052 2250
subst 1968 2187 2139 2245 2251
subst 1968 2139 1973 2184 2252
subst 1968 1973 1974 2136 2253
subst 1962 108 17 1967 2254
subst 1950 1951 122 1957 2255
mp 1944 1945 2256
intro 2257
mp 1939 418 2258
intro 2259
gen 2260
mp 111 418 2261
intro 2262
dne 2263
mp 1933 418 2264
intro 2265
gen 2266
mp 126 418 2267
intro 2268
dne 2269
intro 2270
intro 2271
gen 2272
gen 2273
gen 2274
gen 2275
mp 153 1927 2276
intro 2277
+ 208 107
+ 2279 1
= 2280 128
imp 2281 89
all 2282
imp 2283 89
+ 481 122
+ 2285 1
= 2286 2279
imp 2287 89
all 2288
imp 2289 89
+ 2279 8
= 2291 128
spec 2288 8 418
+ 2285 18
= 2294 781
+ 1952 1
= 2294 2296
= 2294 1
+ 107 208
+ 5 2299
+ 1 2300
+ 1951 108
+ 1952 1454
= 1 2303
= 2303 1
+ 1978 781
+ 1980 1981
= 2307 1
+ 1 2299
+ 5 2309
spec 1790 1 1791
spec 32 2299 2311
+ 208 781
+ 5 2313
+ 481 1981
+ 17 2315
= 2316 25
= 2315 1
+ 1 2279
+ 5 2285
= 2320 8
spec 2128 107 2129
refl 2319
law 2323
subst 2321 2279 2299 2322 2324
+ 481 8
+ 5 2126
= 2326 2327
+ 358 8
+ 358 1
+ 5 2330
= 2329 2331
all 2332
spec 34 208 418
spec 2333 1 2334
spec 2328 107 2335
subst 2318 2319 2309 2325 2336
refl 2314
law 2338
subst 2317 2313 2309 2337 2339
+ 1980 1
+ 17 2126
= 2341 2342
+ 130 1
= 2344 1787
all 2345
spec 23 5 418
spec 2346 208 2347
spec 2343 781 2348
subst 2308 2314 2310 2340 2349
subst 2308 2310 2301 2312 2350
+ 1978 108
+ 1980 1454
= 2353 2341
refl 2352
law 2355
subst 2354 108 781 1459 2356
+ 1 1454
= 2303 2358
refl 2302
law 2360
subst 2359 1951 1978 2130 2361
subst 2305 2352 2306 2357 2362
subst 2305 2306 2301 2351 2363
subst 2304 2302 2301 2364 2361
+ 2299 13
+ 122 481
+ 5 17
+ 2367 2368
= 2369 1
+ 1 1978
+ 107 2371
+ 5 1980
+ 122 2373
= 2374 1
+ 107 1978
+ 1 2376
+ 122 1980
+ 5 2378
= 2379 8
+ 122 25
+ 17 123
= 2381 2382
spec 1470 5 1471
spec 2383 208 2384
refl 2377
law 2386
subst 2380 2376 2300 2385 2387
+ 122 8
+ 5 123
= 2389 2390
spec 1470 1 1471
spec 2391 1978 2392
subst 2375 2377 2301 2388 2393
+ 208 13
+ 107 2395
+ 481 2368
+ 122 2397
= 2398 123
= 2397 1
+ 1 1951
+ 5 1952
= 2402 8
refl 2401
law 2404
subst 2403 1951 1978 2130 2405
spec 2328 5 2335
subst 2400 2401 2371 2406 2407
refl 2396
law 2409
subst 2399 2395 2371 2408 2410
+ 2367 1
+ 122 2126
= 2412 2413
+ 1951 1
= 2415 1466
all 2416
spec 23 107 418
spec 2417 208 2418
spec 2414 13 2419
subst 2370 2396 2372 2411 2420
subst 2370 2372 2301 2394 2421
+ 2299 8
+ 2367 18
= 2424 2412
refl 2423
law 2426
subst 2425 8 13 1749 2427
+ 1 18
= 2294 2429
refl 2291
law 2431
subst 2430 2279 2299 2322 2432
subst 2298 2423 2366 2428 2433
subst 2298 2366 2301 2422 2434
subst 2298 2301 2302 2365 2435
subst 2297 108 17 1967 2436
subst 2295 1951 122 1957 2437
mp 2292 2293 2438
intro 2439
mp 2290 418 2440
intro 2441
gen 2442
mp 111 418 2443
intro 2444
dne 2445
mp 2284 418 2446
intro 2447
gen 2448
mp 126 418 2449
intro 2450
dne 2451
intro 2452
intro 2453
gen 2454
gen 2455
gen 2456
gen 2457
mp 140 2278 2458
intro 2459
= 123 17
imp 2461 89
all 2462
imp 2463 89
= 1467 107
imp 2465 89
all 2466
imp 2467 89
= 2389 17
spec 2466 8 418
+ 208 18
= 2471 1
= 2471 13
= 1 122
+ 208 17
= 1 2475
refl 1454
law 2477
subst 2476 1454 107 418 2478
refl 107
law 2480
subst 2474 107 1454 2479 2481
+ 1 1981
+ 1454 1
+ 2475 5
= 1 2485
= 2485 1
+ 1981 1
+ 17 208
+ 2489 5
= 2490 1
+ 5 780
spec 32 122 2311
+ 17 1951
= 2494 25
= 1467 785
spec 15 122 418
spec 2496 1 2497
refl 2390
law 2499
subst 2495 123 780 2498 2500
+ 2489 1
+ 17 1467
= 2502 2503
spec 2346 122 2347
spec 2504 1 2505
subst 2491 2390 2492 2501 2506
subst 2491 2492 2483 2493 2507
= 2485 13
spec 2496 5 2497
refl 2484
law 2511
subst 2509 1454 1981 2510 2512
subst 2487 2488 2483 2508 2513
subst 2486 2484 2483 2514 2512
+ 122 13
+ 208 2368
= 2517 1
+ 5 2475
= 2519 8
refl 2358
law 2521
subst 2520 1454 1981 2510 2522
all 2328
spec 34 122 418
spec 2524 1 2525
spec 1469 5 2526
subst 2518 2358 2483 2523 2527
= 2471 1467
refl 2389
law 2530
subst 2529 8 13 1749 2531
subst 2472 2516 2483 2528 2532
subst 2472 2483 2484 2515 2533
subst 2473 1454 107 2482 2534
subst 2472 108 17 1967 2535
mp 2469 2470 2536
intro 2537
mp 2468 418 2538
intro 2539
gen 2540
mp 111 418 2541
intro 2542
dne 2543
mp 2464 418 2544
intro 2545
gen 2546
mp 111 418 2547
intro 2548
dne 2549
intro 2550
intro 2551
gen 2552
gen 2553
gen 2554
mp 121 2460 2555
intro 2556
= 1485 1
spec 101 0 418
= 1564 1
subst 2560 5 1 418 1735
mp 2558 2559 2561
intro 2562
intro 2563
gen 2564
gen 2565
mp 106 2557 2566
intro 2567
spec 95 1 418
spec 3 1 418
mp 3 2569 2570
intro 2571
gen 2572
mp 98 2568 2573
intro 2574
= 1483 1
spec 90 0 418
mp 2576 2577 1489
intro 2578
gen 2579
mp 93 2575 2580
intro 2581
* 69 171
* 5 171
* 17 2584
= 2583 2585
imp 84 2586
all 2587
* 59 0
* 1 0
* 5 2590
= 2589 2591
ind 84
* 69 0
= 2594 1
= 0 1
* 5 0
* 17 0
= 2598 70
= 1 2597
mul0 1
law 2601
refl 2590
law 2603
subst 2600 2590 0 2602 2604
refl 2597
law 2606
subst 2599 0 2590 2605 2607
= 1 2598
mul0 5
law 2610
subst 2609 2597 0 2611 2607
subst 2596 2597 2591 2608 2612
mul0 59
law 2614
subst 2595 0 2591 2613 2615
mp 2592 2593 2616
* 107 17
* 2618 6
= 2619 1
+ 82 69
* 2618 5
+ 2622 2618
= 2623 1
+ 83 69
* 107 69
+ 2626 2618
= 2627 1
+ 59 5
* 17 2629
+ 69 17
* 107 2631
= 2632 2094
* 17 6
= 1 2634
mulS 5 1
law 2636
refl 2584
law 2638
subst 2635 2584 2629 2637 2639
refl 2630
law 2641
subst 2633 2629 2584 2640 2642
= 1 2632
+ 69 1
* 107 2645
+ 2626 2094
= 2646 2647
* 122 8
* 122 5
+ 2650 1941
= 2649 2651
all 2652
spec 74 17 418
spec 2653 59 2654
spec 2648 5 2655
subst 2644 2630 2625 2656 2642
subst 2628 2630 2585 2643 2657
+ 1 2618
= 2623 2659
refl 2621
law 2661
subst 2660 82 83 418 2662
subst 2624 2625 2585 2658 2663
mulS 69 1
law 2665
subst 2620 2621 2585 2664 2666
intro 2667
gen 2668
mp 2588 2617 2669
gen 2670
gen 2671
mp 87 2582 2672
intro 2673
+ 107 17
* 2675 5
= 2676 1
* 1 18
* 5 2675
= 2679 1
+ 2086 64
+ 1940 1987
= 2682 1
+ 70 64
+ 143 1987
+ 143 1
= 2685 2686
spec 66 1 418
spec 65 5 2688
refl 2684
law 2690
subst 2687 64 59 2689 2691
+ 1 1987
= 2682 2693
spec 65 17 2688
refl 2681
law 2696
subst 2694 2086 70 2695 2697
subst 2683 2684 77 2692 2698
* 5 108
+ 1940 59
= 2700 2701
spec 74 1 418
spec 73 17 2703
spec 2702 5 2704
subst 2680 2681 77 2699 2705
* 2675 1
* 1 2675
= 2707 2708
spec 66 18 418
spec 2709 1 2710
subst 2677 2678 77 2706 2711
gen 2712
gen 2713
gen 2714
mp 81 2674 2715
intro 2716
* 17 1715
* 17 171
+ 69 2719
= 2718 2720
imp 72 2721
all 2722
* 5 1483
+ 59 2597
= 2724 2725
ind 72
* 17 1485
= 2728 1
= 69 1
+ 59 0
+ 69 0
= 2732 2645
refl 2731
law 2734
subst 2733 0 2597 2612 2735
= 1 2732
add0 59
law 2738
subst 2737 2731 59 2739 2735
subst 2730 2731 2725 2736 2740
= 2728 70
refl 2724
law 2743
subst 2742 1483 1 1489 2744
subst 2729 59 2725 2741 2745
mp 2726 2727 2746
* 107 1729
= 2748 1
* 17 9
s 18
* 107 2751
= 2752 1
+ 68 17
* 107 18
+ 2755 107
= 2756 1
+ 71 17
+ 2618 143
+ 2759 107
= 2760 1
+ 70 17
+ 69 2762
+ 143 107
+ 2618 2764
+ 2618 1
= 2765 2766
* 107 6
= 1 2768
mulS 17 1
law 2770
refl 2719
law 2772
subst 2769 2719 2762 2771 2773
refl 2763
law 2775
subst 2767 2762 2719 2774 2776
+ 2759 1
+ 2618 2686
= 2778 2779
* 122 107
+ 2781 5
+ 2782 1
+ 2781 8
= 2783 2784
all 2785
spec 23 69 418
spec 2786 70 2787
spec 2780 17 2788
subst 2761 2763 2720 2777 2789
= 2756 781
refl 2754
law 2792
subst 2791 68 71 418 2793
subst 2757 2758 2720 2790 2794
mulS 17 8
law 2796
subst 2753 2754 2720 2795 2797
= 2748 2094
addS 5 1
law 2800
refl 2718
law 2802
subst 2799 1715 9 2801 2803
subst 2749 2750 2720 2798 2804
intro 2805
gen 2806
mp 2723 2747 2807
gen 2808
gen 2809
mp 75 2717 2810
intro 2811
* 171 5
= 2584 2813
imp 65 2814
all 2815
= 2590 48
ind 65
= 2597 1
* 0 5
= 1 2820
spec 49 1 418
refl 48
law 2823
subst 2821 48 0 2822 2824
subst 2819 0 48 2825 2602
mp 2817 2818 2826
= 2634 1
= 2631 1
+ 64 5
* 6 17
= 1 2831
spec 62 1 418
spec 61 5 2833
refl 2813
law 2835
subst 2832 2813 2830 2834 2836
= 2631 42
refl 2629
law 2839
subst 2838 59 64 418 2840
subst 2829 2830 2813 2837 2841
subst 2828 2629 2813 2842 2637
intro 2843
gen 2844
mp 2816 2827 2845
gen 2846
mp 67 2812 2847
intro 2848
* 6 171
+ 2584 171
= 2850 2851
imp 61 2852
all 2853
* 171 0
+ 2590 0
= 2855 2856
ind 61
* 6 0
= 2859 1
+ 2597 0
= 1 2861
add0 2590
law 2863
refl 2856
law 2865
subst 2862 2856 2590 2864 2866
subst 2596 2590 2856 2867 2605
mul0 171
law 2869
subst 2860 0 2856 2868 2870
mp 2857 2858 2871
* 154 6
= 2873 1
+ 58 6
* 154 5
+ 2876 154
= 2877 1
+ 60 6
+ 69 5
+ 2880 154
= 2881 1
+ 60 5
s 2883
+ 2880 17
s 2885
= 2886 1
+ 2629 1
s 2888
+ 2631 5
s 2890
= 2891 1
+ 2629 171
+ 2631 6
= 2894 1717
refl 2893
law 2896
subst 2895 2629 2584 2640 2897
= 1 2894
addS 2629 1
law 2900
subst 2899 2893 2889 2901 2897
subst 2892 2893 2851 2898 2902
= 2886 171
+ 2880 1
+ 2645 5
= 2905 2906
+ 2618 5
+ 2908 1
+ 2766 5
= 2909 2910
all 2911
spec 29 59 418
spec 2912 1 2913
spec 2907 5 2914
refl 2884
law 2916
subst 2904 2883 2888 2915 2917
subst 2887 2889 2851 2903 2918
addS 60 5
law 2920
subst 2882 2884 2851 2919 2921
= 2877 1721
refl 2875
law 2924
subst 2923 58 60 418 2925
subst 2878 2879 2851 2922 2926
mulS 6 1
law 2928
subst 2874 2875 2851 2927 2929
intro 2930
gen 2931
mp 2854 2872 2932
gen 2933
mp 63 2849 2934
intro 2935
* 51 171
= 2937 171
imp 56 2938
all 2939
* 51 0
= 2941 0
ind 56
mul0 51
law 2944
mp 2942 2943 2945
* 51 6
= 2947 1
+ 55 51
+ 326 51
= 2950 1
+ 55 0
s 2952
+ 326 0
s 2954
= 2955 1
s 55
= 327 171
refl 2957
law 2959
subst 2958 55 1 418 2960
= 2955 171
add0 55
law 2963
refl 2953
law 2965
subst 2962 2952 55 2964 2966
subst 2956 2957 171 2961 2967
addS 55 0
law 2969
subst 2951 2953 171 2968 2970
mulS 51 1
law 2972
subst 2948 2949 171 2971 2973
intro 2974
gen 2975
mp 2940 2946 2976
mp 57 2936 2977
intro 2978
* 5 51
= 2980 1
+ 2590 1
+ 2597 5
= 2983 1
= 2983 13
refl 2982
law 2986
subst 2985 2590 0 2602 2987
subst 2984 2 1 2570 2988
mulS 1 0
law 2990
subst 2981 2982 1 2989 2991
gen 2992
mp 54 2979 2993
intro 2994
* 0 171
= 2996 0
imp 49 2997
all 2998
* 0 0
= 3000 0
ind 49
mul0 0
law 3003
mp 3001 3002 3004
* 0 6
= 3006 1
+ 48 0
+ 2820 0
= 3009 1
add0 48
law 3011
subst 3010 48 0 418 3012
mulS 0 1
law 3014
subst 3007 3008 0 3013 3015
intro 3016
gen 3017
mp 2999 3005 3018
mp 50 2995 3019
intro 3020
= 108 25
imp 3022 777
= 123 8
= 122 5
imp 3024 3025
all 3026
spec 40 17 418
spec 3027 5 3028
spec 3023 1 3029
= 130 1
= 1833 1
spec 14 5 1478
subst 3032 13 8 3033 418
subst 3031 42 8 3034 1876
mp 36 3030 3035
intro 3036
gen 3037
gen 3038
gen 3039
mp 47 3021 3040
intro 3041
+ 17 171
= 3043 1715
imp 3044 37
imp 38 3045
all 3046
= 1485 1483
imp 3048 99
ind 38
subst 2560 1483 1 1489 418
subst 603 1485 1 3051 1738
intro 3052
mp 3049 3050 3053
= 1828 9
inj 25 8
law 3056
+ 107 6
= 3058 1
subst 3059 1715 9 2801 418
= 1 3058
addS 17 1
law 3062
refl 3043
law 3064
subst 3061 3043 1828 3063 3065
subst 1831 3043 9 3060 3066
mp 3055 3057 3067
mp 36 418 3068
intro 3069
intro 3070
gen 3071
mp 3047 3054 3072
gen 3073
gen 3074
mp 41 3042 3075
intro 3076
+ 107 18
= 3078 1
+ 2675 5
= 3080 1
+ 2368 1
+ 17 107
+ 3083 1
+ 17 108
= 3084 3085
spec 2346 17 2347
spec 3086 1 3087
= 3080 13
spec 1844 5 1845
refl 19
law 3091
subst 3089 18 2368 3090 3092
subst 3081 3082 31 3088 3093
= 1 3080
+ 2675 1
+ 107 25
= 3096 3097
= 2484 2389
all 3099
spec 23 17 418
spec 3100 5 3101
spec 3098 1 3102
subst 3095 19 20 3103 3092
subst 3079 19 31 3094 3104
gen 3105
gen 3106
gen 3107
mp 35 3077 3108
intro 3109
+ 17 13
+ 130 17
= 1 3112
spec 3100 1 3101
spec 2345 5 3114
refl 26
law 3116
subst 3113 26 3111 3115 3117
= 3078 108
refl 20
law 3120
subst 3119 8 13 1749 3121
subst 3079 3111 26 3118 3122
subst 3081 20 26 3123 3103
gen 3124
gen 3125
gen 3126
mp 30 3110 3127
intro 3128
+ 18 171
+ 17 1715
= 3130 3131
imp 21 3132
all 3133
+ 8 0
+ 5 1483
= 3135 3136
ind 21
+ 18 0
= 3139 1
= 18 25
= 1 1485
refl 1483
law 3143
subst 3142 1483 1 1489 3144
refl 8
law 3146
subst 3141 1 1483 3145 3147
add0 8
law 3149
subst 3140 8 3136 3148 3150
mp 3137 3138 3151
+ 2675 6
= 3153 1
s 19
s 3080
= 3156 1
s 20
s 3078
= 3159 1
+ 17 9
+ 107 2751
= 3162 108
= 1 1729
subst 3164 1715 9 2801 1797
refl 3161
law 3166
subst 3163 9 1715 3165 3167
= 1 3162
addS 17 8
law 3170
subst 3169 3161 3158 3171 3167
subst 3160 3161 3131 3168 3172
= 3156 171
refl 3155
law 3175
subst 3174 19 20 418 3176
subst 3157 3158 3131 3173 3177
addS 18 1
law 3179
subst 3154 3155 3131 3178 3180
intro 3181
gen 3182
mp 3134 3152 3183
gen 3184
gen 3185
mp 24 3129 3186
intro 3187
+ 171 5
= 1715 3189
imp 14 3190
all 3191
= 1483 2
ind 14
+ 0 5
= 1 3195
refl 2
law 3197
subst 3196 2 1 2570 3198
subst 2558 1 2 3199 1489
mp 3193 3194 3200
= 2751 1
s 13
+ 6 17
= 1 3204
spec 11 1 418
spec 10 5 3206
refl 3189
law 3208
subst 3205 3189 3203 3207 3209
= 2751 171
refl 9
law 3212
subst 3211 8 13 418 3213
subst 3202 3203 3189 3210 3214
subst 1730 9 3189 3215 2801
intro 3216
gen 3217
mp 3192 3201 3218
gen 3219
mp 16 3188 3220
intro 3221
+ 6 171
s 1715
= 3223 3224
imp 10 3225
all 3226
+ 171 0
= 3228 1484
ind 10
+ 6 0
= 3231 1
subst 1679 1 1483 3145 1704
add0 171
law 3234
subst 3232 171 1484 3233 3235
mp 3229 3230 3236
+ 154 6
= 3238 1
s 7
s 1731
= 3241 1
s 9
s 2751
= 3244 171
refl 3243
law 3246
subst 3245 9 1715 3165 3247
= 3241 171
refl 3240
law 3250
subst 3249 7 9 418 3251
subst 3242 3243 3224 3248 3252
addS 6 1
law 3254
subst 3239 3240 3224 3253 3255
intro 3256
gen 3257
mp 3227 3237 3258
gen 3259
mp 12 3222 3260
intro 3261
+ 0 171
= 3263 171
imp 3 3264
all 3265
+ 0 0
= 3267 0
ind 3
add0 0
law 3270
mp 3268 3269 3271
+ 0 6
= 3273 1
s 2
s 3195
= 3276 171
refl 3275
law 3278
subst 3277 2 1 418 3279
addS 0 1
law 3281
subst 3274 3275 171 3280 3282
intro 3283
gen 3284
mp 3266 3272 3285
mp 4 3262 3286"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7))))))))))))))) → (n2 = (Nat.succ 0)))))) :=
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
