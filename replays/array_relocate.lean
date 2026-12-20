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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 13
v n9
* 30 31
s 32
= 12 33
imp 34 6
all 35
imp 36 6
v n10
* 2 33
+ 39 10
= 38 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 37 45
imp 46 6
v n7
= 2 48
v n6
= 10 50
imp 49 51
imp 49 6
= 10 2
imp 53 54
imp 55 6
imp 52 56
imp 57 6
imp 58 6
imp 47 59
imp 60 6
imp 61 6
all 62
imp 63 6
imp 29 64
imp 9 65
all 66
all 67
imp 68 6
all 69
imp 70 6
imp 71 6
all 72
imp 73 6
all 74
all 75
all 76
all 77
all 78"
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
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
* 283 690
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 723 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
= 1 512
= 5 364
imp 869 870
imp 869 89
imp 872 104
imp 873 89
imp 871 874
imp 875 89
imp 876 89
imp 868 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 379 885
all 886
* 283 798
s 888
= 7 889
imp 890 89
all 891
imp 892 89
v n11
* 1 889
+ 895 5
= 894 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 893 901
imp 902 89
= 1 690
= 5 519
imp 904 905
imp 904 89
imp 907 104
imp 908 89
imp 906 909
imp 910 89
imp 911 89
imp 903 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 325 917
imp 511 918
all 919
all 920
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 887 927
imp 808 774
imp 929 813
imp 930 89
imp 931 89
imp 807 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 379 940
all 941
* 283 894
s 943
= 7 944
imp 945 89
all 946
imp 947 89
v n12
* 1 944
+ 950 5
= 949 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 948 956
imp 957 89
= 1 723
imp 959 809
imp 959 89
imp 961 104
imp 962 89
imp 960 963
imp 964 89
imp 965 89
imp 958 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 325 971
imp 511 972
all 973
all 974
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 942 981
all 982
imp 903 781
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 379 991
all 992
* 283 949
s 994
= 7 995
imp 996 89
all 997
imp 998 89
v n13
* 1 995
+ 1001 5
= 1000 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 999 1007
imp 1008 89
imp 1009 816
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 325 1014
imp 511 1015
all 1016
all 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 993 1024
all 1025
all 1026
= 949 765
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 763 1032
imp 1033 89
imp 1034 781
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 379 1042
all 1043
v n14
= 1045 800
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 797 1050
imp 1051 89
imp 1052 816
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 325 1057
imp 511 1058
all 1059
all 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1044 1067
all 1068
all 1069
all 1070
hyp
spec 836 127 1072
spec 1071 112 1073
spec 1027 17 1074
spec 983 5 1075
spec 928 1 1076
imp 528 89
all 1078
imp 699 89
all 1080
imp 1081 89
= 723 318
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 307 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
all 1092
spec 335 364 1072
spec 1093 127 1094
spec 1082 1 1095
* 561 690
s 1097
= 7 1098
imp 1099 89
all 1100
imp 1101 89
* 1 1098
+ 1103 5
= 723 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1102 1109
imp 1110 89
imp 1111 877
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 1 127
imp 870 1120
imp 870 89
imp 1122 842
imp 1123 89
imp 1121 1124
imp 1125 89
imp 1126 89
all 1127
= 17 512
imp 1129 773
imp 1129 89
imp 1131 842
imp 1132 89
imp 1130 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 112 519
imp 1139 839
imp 1139 89
imp 1141 842
imp 1142 89
imp 1140 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
all 1148
spec 852 1 1072
spec 851 127 1150
spec 1149 112 1151
spec 1138 1 1152
* 563 723
s 1154
= 7 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 5
= 798 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 816
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
spec 1174 1 1072
= 169 759
imp 1178 89
all 1179
imp 1180 89
+ 764 17
= 690 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1181 1187
imp 1188 89
imp 1189 1127
imp 1190 89
spec 1114 5 1072
mp 1189 1072 1072
mp 1126 1193 1072
intro 1194
mp 1191 1192 1195
intro 1196
mp 1116 1177 1197
intro 1198
mp 1176 1072 1199
intro 1200
gen 1201
mp 1128 1153 1202
intro 1203
dne 1204
mp 1119 1072 1205
intro 1206
gen 1207
mp 1079 1096 1208
intro 1209
dne 1210
intro 1211
gen 1212
mp 791 1077 1213
gen 1214
gen 1215
gen 1216
gen 1217
gen 1218
intro 1219
= 112 17
imp 1221 89
imp 1221 842
= 1 1
imp 1222 1224
imp 1225 89
imp 1223 1226
imp 1227 89
spec 847 1 1072
mp 1221 1072 1072
intro 1230
dne 1231
intro 1232
mp 1223 1072 1233
refl 1
law 1235
intro 1236
mp 1225 1234 1237
intro 1238
mp 1228 1229 1239
intro 1240
mp 849 1072 1241
intro 1242
= 5 5
imp 1221 1244
imp 1222 104
imp 1246 89
imp 1245 1247
imp 1248 89
spec 847 5 1072
refl 5
law 1251
intro 1252
mp 1245 1072 1253
mp 1246 1254 1233
intro 1255
mp 1249 1250 1256
intro 1257
mp 849 1072 1258
intro 1259
mp 1222 1243 1260
intro 1261
dne 1262
gen 1263
gen 1264
gen 1265
gen 1266
mp 853 1220 1267
intro 1268
= 7 168
imp 1270 89
all 1271
imp 1272 89
imp 1273 789
all 1274
= 169 563
imp 1276 89
all 1277
imp 1278 89
imp 1279 822
all 1280
all 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1275 1288
imp 832 1289
all 1290
= 7 0
imp 1292 89
all 1293
imp 1294 89
* 283 512
s 1296
= 7 1297
imp 1298 89
all 1299
imp 1300 89
* 1 1297
+ 1302 5
= 519 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1301 1308
imp 1309 89
= 5 112
imp 1120 1311
imp 1120 89
imp 1313 104
imp 1314 89
imp 1312 1315
imp 1316 89
imp 1317 89
imp 1310 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1295 1326
all 1327
= 169 0
imp 1329 89
all 1330
imp 1331 89
imp 325 882
imp 1332 1333
all 1334
all 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1328 1342
ind 832
= 0 318
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 307 1349
imp 1350 89
imp 1351 786
imp 1332 1352
all 1353
all 1354
imp 1355 89
all 1356
imp 1357 89
spec 1340 0 1072
* 168 0
s 1360
= 7 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 5
= 0 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 1323
imp 1332 1375
all 1376
all 1377
spec 1356 0 1072
= 169 17
imp 1380 89
all 1381
imp 1382 89
spec 181 5 1072
= 2 17
imp 1385 89
all 1386
imp 1387 89
= 665 0
imp 1389 89
all 1390
imp 1391 89
= 665 5
imp 1393 89
all 1394
imp 1395 89
imp 97 1396
imp 1392 1397
= 562 17
imp 1399 89
all 1400
imp 1401 89
= 562 5
imp 1403 89
all 1404
imp 1405 89
imp 108 1406
imp 1402 1407
all 1408
spec 125 6 1072
spec 1409 0 1410
spec 1398 5 1411
mp 1332 1412 1072
spec 97 5 1072
mp 1388 1413 1414
mp 1383 1384 1415
intro 1416
dne 1417
intro 1418
intro 1419
gen 1420
gen 1421
mp 1378 1379 1422
intro 1423
mp 1358 1359 1424
intro 1425
intro 1426
mp 1343 1344 1427
imp 287 885
spec 1429 1 1072
= 25 168
imp 1431 89
all 1432
imp 1433 89
imp 121 186
imp 740 1435
= 665 17
imp 1437 89
all 1438
imp 1439 89
imp 108 1396
imp 1440 1441
all 1442
spec 125 193 1072
spec 1443 5 1444
spec 1436 6 1445
mp 379 1446 1072
spec 102 5 1072
mp 1434 1447 1448
mp 1273 1430 1449
intro 1450
gen 1451
mp 791 1072 1452
s 512
= 169 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 918
all 1459
all 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
s 519
= 169 1468
imp 1469 89
all 1470
imp 1471 89
= 5 690
imp 959 1473
imp 1474 963
imp 1475 89
imp 1476 89
imp 958 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 325 1482
imp 1472 1483
all 1484
all 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
* 563 690
s 1493
= 7 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 5
= 723 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 877
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
= 665 283
imp 1515 89
all 1516
imp 1517 89
= 7 561
imp 1519 89
all 1520
imp 1521 89
imp 821 89
all 1523
imp 1524 89
imp 1522 1525
spec 1526 17 1072
spec 92 168 1072
mp 1518 1527 1528
s 690
= 169 1530
imp 1531 89
all 1532
imp 1533 89
= 1 798
= 5 723
imp 1535 1536
imp 1535 89
imp 1538 104
imp 1539 89
imp 1537 1540
imp 1541 89
imp 1542 89
imp 1009 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 325 1548
imp 1534 1549
all 1550
all 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
* 1454 5
s 1559
= 665 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 112
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
= 169 690
imp 1574 89
all 1575
imp 1576 89
imp 528 325
imp 1577 1578
all 1579
all 1580
imp 1581 89
imp 1573 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
* 1468 5
s 1590
= 665 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 112
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
= 169 723
imp 1605 89
all 1606
imp 1607 89
imp 1608 700
all 1609
all 1610
imp 1611 89
imp 1604 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 732 325
imp 683 1621
all 1622
all 1623
imp 1624 89
imp 679 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
all 1633
= 798 692
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 689 1639
imp 1640 89
imp 1641 325
imp 683 1642
all 1643
all 1644
imp 1645 89
imp 679 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
all 1654
all 1655
spec 715 17 1072
spec 1656 5 1657
spec 1634 112 1658
spec 1620 1 1659
s 723
= 169 1661
imp 1662 89
all 1663
imp 1664 89
* 283 1000
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 1045 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
= 1 894
= 5 798
imp 1681 1682
imp 1681 89
imp 1684 104
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1680 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 325 1694
imp 1665 1695
all 1696
all 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
s 798
= 169 1705
imp 1706 89
all 1707
imp 1708 89
* 283 1045
s 1710
= 7 1711
imp 1712 89
all 1713
imp 1714 89
v n15
* 1 1711
+ 1717 5
= 1716 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1715 1723
imp 1724 89
= 1 949
= 5 894
imp 1726 1727
imp 1726 89
imp 1729 104
imp 1730 89
imp 1728 1731
imp 1732 89
imp 1733 89
imp 1725 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 325 1739
imp 1709 1740
all 1741
all 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 364 318
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 307 1754
imp 1755 89
imp 1756 1694
imp 1665 1757
all 1758
all 1759
imp 1760 89
all 1761
imp 1762 89
spec 1747 5 1072
spec 1761 1 1072
imp 905 89
= 665 723
imp 1767 89
all 1768
imp 1769 89
* 561 1000
s 1771
= 7 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 5
= 1045 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1785 1689
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 772 1790
imp 1770 1791
= 169 798
imp 1793 89
all 1794
imp 1795 89
imp 732 1739
imp 1796 1797
all 1798
spec 1799 5 1072
spec 1792 1 1800
mp 1577 1801 1072
= 7 381
imp 1803 89
all 1804
imp 1805 89
* 1 381
+ 1807 5
= 512 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
imp 732 1815
imp 1796 1816
all 1817
all 1818
= 169 894
imp 1820 89
all 1821
imp 1822 89
* 168 723
s 1824
= 7 1825
imp 1826 89
all 1827
imp 1828 89
* 1 1825
+ 1830 5
= 798 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1829 1836
imp 1837 89
imp 1838 528
imp 1823 1839
all 1840
all 1841
imp 624 772
imp 1770 1843
imp 1842 1844
= 169 949
imp 1846 89
all 1847
imp 1848 89
* 168 798
s 1850
= 7 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 5
= 894 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 699
imp 1849 1865
all 1866
all 1867
imp 1815 732
imp 1796 1869
imp 1868 1870
all 1871
* 168 894
s 1873
= 7 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 5
= 949 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 732
imp 511 1888
all 1889
all 1890
imp 528 1838
imp 740 1892
imp 1891 1893
all 1894
all 1895
* 168 949
s 1897
= 7 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 5
= 1000 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
= 798 521
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 518 1916
imp 1917 89
imp 1911 1918
imp 511 1919
all 1920
all 1921
= 690 643
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 641 1927
imp 1928 89
imp 1929 1864
imp 740 1930
imp 1922 1931
all 1932
all 1933
all 1934
* 168 1000
s 1936
= 7 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 5
= 1045 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 528
imp 511 1951
all 1952
all 1953
imp 747 1887
imp 740 1955
imp 1954 1956
all 1957
all 1958
all 1959
all 1960
= 1716 725
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 722 1966
imp 1967 89
imp 1968 528
imp 511 1969
all 1970
all 1971
= 1000 521
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 518 1977
imp 1978 89
imp 747 1979
imp 740 1980
imp 1972 1981
all 1982
all 1983
all 1984
all 1985
all 1986
spec 756 512 1072
spec 1987 364 1988
spec 1961 112 1989
spec 1935 17 1990
spec 1896 519 1991
spec 1872 5 1992
spec 1845 1 1993
mp 1819 1994 1072
mp 1577 1995 1072
mp 325 1996 1072
mp 528 1802 1997
intro 1998
= 25 690
imp 2000 89
all 2001
imp 2002 89
= 17 1
imp 2004 89
imp 2005 1396
imp 121 2006
spec 210 5 1072
spec 2007 519 2008
= 665 6
imp 2010 89
all 2011
imp 2012 89
imp 2013 121
spec 252 5 1072
spec 2014 519 2015
mp 1534 2016 1072
mp 2003 2009 2017
mp 1766 2018 1072
mp 1577 1999 2019
mp 1548 1072 2020
intro 2021
= 17 798
imp 1681 2023
imp 1684 2004
imp 2025 89
imp 2024 2026
imp 2027 89
imp 2028 89
imp 1950 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
subst 839 5 519 1072 1252
* 1705 1000
s 2036
= 7 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 5
= 1045 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 1689
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
* 1530 112
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 127 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
+ 563 1
= 2071 2057
imp 2072 89
all 2073
imp 2074 89
+ 2062 364
= 127 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
+ 1454 1
* 1661 127
s 2085
= 2084 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 512
= 364 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
= 7 2086
imp 2100 89
all 2101
imp 2102 89
+ 2091 5
= 364 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
= 364 1
imp 2111 2112
imp 2099 2113
* 1705 364
s 2115
= 169 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 17
= 512 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
= 7 2116
imp 2130 89
all 2131
imp 2132 89
+ 2121 5
= 512 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2141 104
imp 2129 2142
all 2143
= 169 1297
imp 2145 89
all 2146
imp 2147 89
+ 1302 17
= 519 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 1310 104
imp 2156 2157
all 2158
all 2159
= 690 462
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 460 2165
imp 2166 89
= 690 617
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 616 2172
imp 2173 89
imp 2174 104
imp 2167 2175
all 2176
all 2177
all 2178
spec 630 112 1072
spec 2179 17 2180
spec 2160 519 2181
spec 2144 127 2182
spec 2114 1 2183
mp 2083 2184 1072
= 169 425
imp 2186 89
all 2187
imp 2188 89
* 1 425
+ 2190 17
= 364 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
subst 2198 5 519 1072 1072
mp 2070 2185 2199
subst 2055 127 1 2200 1072
subst 2034 519 5 2035 2201
mp 1548 1072 2202
intro 2203
mp 1766 2022 2204
intro 2205
dne 2206
intro 2207
intro 2208
gen 2209
gen 2210
mp 1552 1765 2211
intro 2212
mp 1763 1764 2213
intro 2214
intro 2215
mp 1581 1072 1072
intro 2217
intro 2218
mp 1583 1072 2219
intro 2220
dne 2221
mp 1581 2216 2222
intro 2223
mp 1573 1072 1072
intro 2225
intro 2226
mp 1583 1072 2227
intro 2228
dne 2229
mp 1573 2224 2230
intro 2231
mp 1584 2232 1072
mp 1749 1072 2233
intro 2234
gen 2235
mp 1586 1072 2236
intro 2237
dne 2238
mp 1704 1072 2239
intro 2240
gen 2241
mp 1589 1660 2242
intro 2243
dne 2244
mp 1558 1072 2245
intro 2246
gen 2247
mp 1514 1529 2248
intro 2249
dne 2250
mp 1492 1072 2251
intro 2252
gen 2253
mp 827 1072 2254
intro 2255
dne 2256
mp 1467 1072 2257
intro 2258
gen 2259
mp 830 1453 2260
intro 2261
dne 2262
intro 2263
intro 2264
gen 2265
mp 1291 1428 2266
gen 2267
gen 2268
gen 2269
gen 2270
mp 837 1269 2271
intro 2272
imp 772 89
all 2274
imp 732 89
all 2276
imp 2277 89
= 798 318
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 307 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
all 2288
spec 335 512 1072
spec 2289 364 2290
spec 2278 5 2291
= 169 384
imp 2293 89
all 2294
imp 2295 89
* 1 384
+ 2297 17
= 512 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
= 7 384
imp 2306 89
all 2307
imp 2308 89
+ 2297 5
= 512 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
* 561 512
s 2318
= 169 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 17
= 519 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 7 2319
imp 2333 89
all 2334
imp 2335 89
+ 2324 5
= 519 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 2344 104
imp 2332 2345
* 563 519
s 2347
= 169 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 17
= 690 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
= 7 2348
imp 2362 89
all 2363
imp 2364 89
+ 2353 5
= 690 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 104
imp 2361 2374
all 2375
= 169 855
imp 2377 89
all 2378
imp 2379 89
+ 860 17
= 723 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
imp 868 104
imp 2388 2389
all 2390
all 2391
= 798 462
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 460 2397
imp 2398 89
= 798 617
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 616 2404
imp 2405 89
imp 2406 104
imp 2399 2407
all 2408
all 2409
all 2410
spec 630 364 1072
spec 2411 127 2412
spec 2392 17 2413
spec 2376 1 2414
spec 2346 5 2415
= 665 127
imp 2417 89
all 2418
imp 2419 89
= 562 364
imp 2421 89
all 2422
imp 2423 89
imp 1111 2344
imp 2424 2425
imp 1838 699
imp 683 2427
all 2428
spec 2429 17 1072
spec 2426 1 2430
mp 2420 2431 1072
mp 772 2432 1072
mp 2317 2416 2433
mp 2305 2434 1072
subst 1111 1 5 2435 1072
mp 1189 1072 2436
intro 2437
gen 2438
mp 2275 2292 2439
intro 2440
dne 2441
intro 2442
intro 2443
intro 2444
gen 2445
gen 2446
gen 2447
gen 2448
gen 2449
gen 2450
gen 2451
mp 757 2273 2452
intro 2453
imp 363 268
imp 229 2455
all 2456
+ 364 17
+ 2458 1
= 2459 5
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
imp 229 2467
imp 2468 89
imp 2469 89
all 2470
+ 512 112
+ 2472 1
= 2473 5
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 271 2478
imp 2479 89
imp 2480 89
imp 229 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
spec 281 113 1072
spec 2486 5 2487
* 563 5
s 2489
= 562 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 127
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
= 169 519
imp 2504 89
all 2505
imp 2506 89
imp 2507 1621
all 2508
all 2509
imp 2510 89
imp 2503 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 699 650
imp 683 2520
all 2521
all 2522
imp 2523 89
all 2524
+ 364 1
= 2526 5
imp 2527 89
all 2528
imp 2529 89
= 8 364
imp 2531 89
all 2532
imp 2533 89
imp 2534 268
imp 229 2535
all 2536
+ 512 1
= 2538 5
imp 2539 89
all 2540
imp 2541 89
imp 732 650
imp 2507 2543
all 2544
all 2545
imp 2546 89
all 2547
imp 2548 89
imp 2542 2549
imp 2537 2550
imp 229 2551
+ 519 1
= 2553 5
imp 2554 89
all 2555
imp 2556 89
imp 1838 650
imp 511 2558
all 2559
all 2560
imp 2561 89
all 2562
imp 2563 89
imp 2557 2564
imp 271 2565
imp 229 2566
all 2567
+ 690 1
= 2569 5
imp 2570 89
all 2571
imp 2572 89
= 894 521
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 518 2578
imp 2579 89
imp 2580 650
imp 511 2581
all 2582
all 2583
imp 2584 89
all 2585
imp 2586 89
imp 2573 2587
imp 271 2588
imp 229 2589
all 2590
all 2591
spec 663 127 1072
spec 2592 112 2593
spec 2568 17 2594
spec 2552 1 2595
mp 229 2596 1072
mp 2457 2597 1072
= 2526 2458
imp 2599 89
all 2600
imp 2601 89
= 2538 2472
imp 2603 89
all 2604
imp 2605 89
imp 2477 2542
imp 2606 2607
= 2553 17
imp 2609 89
all 2610
imp 2611 89
imp 108 2557
imp 2612 2613
all 2614
+ 127 5
spec 125 127 1072
spec 2615 2616 2617
spec 2608 1 2618
= 2616 2616
spec 2600 5 1072
refl 2616
law 2622
mp 2620 2621 2623
intro 2624
mp 2602 2619 2625
mp 2463 2626 1072
mp 2530 2598 2627
= 2071 1560
imp 2629 89
all 2630
imp 2631 89
+ 1565 364
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2632 2638
imp 2639 89
imp 1838 325
imp 1577 2641
all 2642
all 2643
imp 2644 89
imp 2640 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
* 563 112
s 2654
= 562 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 127
= 5 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
= 127 1808
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 1806 2673
imp 2674 89
= 112 1808
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 1806 2680
imp 2681 89
imp 2675 2682
imp 2507 2683
all 2684
all 2685
imp 2686 89
imp 2668 2687
imp 2688 89
imp 2689 89
all 2690
imp 2534 416
imp 229 2692
all 2693
= 8 512
imp 2695 89
all 2696
imp 2697 89
imp 2698 497
imp 229 2699
all 2700
* 1454 127
s 2702
= 169 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 17
= 5 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
= 364 521
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 518 2721
imp 2722 89
imp 2723 535
imp 1577 2724
all 2725
all 2726
imp 2727 89
imp 2716 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 264 2733
imp 2701 2734
imp 493 2735
imp 264 368
imp 229 2737
all 2738
= 5 2298
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2296 2744
imp 2745 89
= 512 692
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 689 2751
imp 2752 89
= 112 692
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 689 2758
imp 2759 89
imp 2753 2760
imp 511 2761
all 2762
all 2763
imp 2764 89
imp 2746 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 363 2770
imp 2739 2771
imp 359 2772
all 2773
spec 551 1 1072
spec 550 5 2775
spec 2774 112 2776
spec 2736 17 2777
mp 225 2778 1072
mp 2694 2779 1072
= 2473 17
imp 2781 89
all 2782
imp 2783 89
= 113 2472
imp 2785 89
all 2786
imp 2787 89
+ 519 127
= 128 2789
imp 2790 89
all 2791
imp 2792 89
+ 2789 1
= 2794 5
imp 2795 89
all 2796
imp 2797 89
imp 2798 635
imp 2793 2799
= 2526 17
imp 2801 89
all 2802
imp 2803 89
imp 108 2530
imp 2804 2805
all 2806
spec 125 17 1072
spec 2807 2458 2808
spec 2800 5 2809
+ 17 364
= 2811 2458
spec 2786 364 1072
+ 1 112
= 113 2814
spec 15 17 1072
spec 2815 364 2816
mp 2812 2813 2817
intro 2818
mp 2788 2810 2819
mp 2784 2820 1072
mp 117 2780 2821
= 2084 1591
imp 2823 89
all 2824
imp 2825 89
+ 1596 512
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 1864 325
imp 1608 2835
all 2836
all 2837
imp 2838 89
imp 2834 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
spec 2845 1 1072
imp 732 2682
imp 2507 2849
all 2850
all 2851
imp 2852 89
imp 2668 2853
imp 2854 89
spec 2648 17 1072
mp 2668 1072 1072
= 665 690
imp 2858 89
all 2859
imp 2860 89
= 364 1303
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 1301 2866
imp 2867 89
= 127 1303
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 1301 2873
imp 2874 89
imp 2868 2875
imp 2861 2876
= 364 692
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 689 2882
imp 2883 89
imp 2753 2884
imp 1608 2885
all 2886
spec 2887 5 1072
spec 2877 1 2888
mp 2507 2889 1072
imp 807 2868
imp 2861 2891
imp 1864 2753
imp 1608 2893
all 2894
spec 2895 5 1072
spec 2892 1 2896
mp 2507 2897 1072
mp 732 2898 1072
mp 2675 2890 2899
intro 2900
intro 2901
gen 2902
gen 2903
mp 2852 2857 2904
intro 2905
mp 2855 2856 2906
intro 2907
mp 2650 2848 2908
intro 2909
intro 2910
mp 2686 1072 1072
intro 2912
intro 2913
mp 2688 1072 2914
intro 2915
dne 2916
mp 2686 2911 2917
intro 2918
intro 2857
intro 2920
mp 2688 1072 2921
intro 2922
dne 2923
mp 2668 2919 2924
intro 2925
mp 2689 2926 1072
mp 2847 1072 2927
intro 2928
gen 2929
mp 2691 2822 2930
intro 2931
dne 2932
mp 2653 1072 2933
intro 2934
gen 2935
mp 2525 2628 2936
intro 2937
dne 2938
intro 2939
mp 2463 1072 1072
intro 2941
intro 2942
mp 2465 1072 2943
intro 2944
dne 2945
mp 2463 2940 2946
intro 2947
mp 2457 1072 1072
intro 2949
intro 2950
mp 2465 1072 2951
intro 2952
dne 2953
mp 2457 2948 2954
intro 2955
mp 2466 1072 1072
intro 2957
intro 2958
mp 2468 1072 2959
intro 2960
dne 2961
mp 2466 2956 2962
intro 2963
mp 229 1072 1072
intro 2965
intro 2966
mp 2468 1072 2967
intro 2968
dne 2969
mp 229 2964 2970
intro 2971
mp 2469 2972 1072
mp 2519 1072 2973
intro 2974
gen 2975
mp 2471 2488 2976
intro 2977
dne 2978
gen 2979
gen 2980
gen 2981
gen 2982
mp 716 2454 2983
intro 2984
= 169 127
imp 2986 89
all 2987
imp 2988 89
imp 699 2682
imp 2989 2990
all 2991
all 2992
imp 2993 89
all 2994
imp 2995 89
imp 264 2996
all 2997
= 25 17
imp 2999 89
all 3000
imp 3001 89
spec 2997 5 1072
spec 92 5 1072
mp 3002 3003 3004
intro 3005
= 169 561
imp 3007 89
all 3008
imp 3009 89
imp 3010 2990
all 3011
all 3012
imp 3013 89
all 3014
imp 3015 89
imp 423 3016
imp 2997 3017
all 3018
imp 1332 651
all 3020
all 3021
imp 3022 89
all 3023
imp 3024 89
imp 1388 3025
ind 2997
imp 1815 1351
imp 1332 3028
all 3029
all 3030
spec 3023 0 1072
mp 3031 3032 1422
intro 3033
intro 3034
mp 3026 3027 3035
mp 264 1072 1072
imp 732 535
imp 1279 3038
all 3039
all 3040
imp 3041 89
all 3042
imp 3043 89
imp 1310 89
all 3045
spec 1082 5 1095
imp 1838 2760
imp 1458 3048
all 3049
all 3050
imp 3051 89
all 3052
imp 3053 89
* 561 364
s 3055
= 169 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 17
= 5 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 2884 2760
imp 683 3070
all 3071
all 3072
imp 3073 89
imp 3069 3074
imp 3075 89
imp 3076 89
all 3077
= 216 364
imp 3079 89
all 3080
imp 3081 89
= 59 512
imp 3083 89
all 3084
imp 3085 89
imp 2534 3086
imp 229 3087
all 3088
* 563 512
s 3090
= 169 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 17
= 5 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
= 512 725
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 722 3109
imp 3110 89
= 112 725
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 722 3116
imp 3117 89
imp 3111 3118
imp 2507 3119
all 3120
all 3121
imp 3122 89
imp 3104 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 2534 3128
imp 3089 3129
imp 3082 3130
= 216 512
imp 3132 89
all 3133
imp 3134 89
= 59 519
imp 3136 89
all 3137
imp 3138 89
imp 264 3139
imp 229 3140
all 3141
= 5 1182
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 1181 3147
imp 3148 89
= 519 1831
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 1829 3154
imp 3155 89
= 112 1831
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 1829 3161
imp 3162 89
imp 3156 3163
imp 511 3164
all 3165
all 3166
imp 3167 89
imp 3149 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 2698 3173
imp 3142 3174
imp 3135 3175
all 3176
= 690 521
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 518 3182
imp 3183 89
imp 3184 535
imp 511 3185
all 3186
all 3187
imp 3188 89
imp 507 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 264 3194
imp 500 3195
imp 493 3196
all 3197
all 3198
spec 551 5 1072
spec 3199 112 3200
spec 3177 17 3201
spec 3131 1 3202
mp 359 3203 1072
= 8 519
imp 3205 89
all 3206
imp 3207 89
imp 3208 3086
imp 229 3209
spec 3210 1 1072
mp 229 3211 1072
= 128 512
imp 3213 89
all 3214
imp 3215 89
= 25 364
imp 3217 89
all 3218
imp 3219 89
imp 2530 108
imp 3220 3221
spec 125 1 1072
spec 124 112 3223
spec 3222 364 3224
mp 363 3225 1072
mp 3216 3226 1072
mp 2698 3212 3227
intro 3228
intro 3229
gen 3230
mp 371 3204 3231
= 2553 127
imp 3233 89
all 3234
imp 3235 89
imp 2573 108
imp 2003 3237
spec 124 512 3223
spec 3238 112 3239
* 561 519
s 3241
= 7 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 5
= 690 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
= 8 690
imp 3256 89
all 3257
imp 3258 89
imp 3255 3259
= 8 723
imp 3261 89
all 3262
imp 3263 89
imp 732 3264
all 3265
= 8 798
imp 3267 89
all 3268
imp 3269 89
imp 2285 3270
all 3271
all 3272
spec 556 512 1072
spec 3273 364 3274
spec 3266 17 3275
spec 3260 1 3276
mp 1310 3277 1072
mp 3208 3240 3278
mp 3236 3279 1072
mp 363 3232 3280
imp 1864 3118
imp 1472 3282
all 3283
all 3284
imp 3285 89
all 3286
imp 3287 89
spec 3286 1 1072
= 665 519
imp 3290 89
all 3291
imp 3292 89
= 512 861
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 859 3298
imp 3299 89
= 127 861
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 859 3305
imp 3306 89
imp 3300 3307
imp 3293 3308
= 364 1831
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 1829 3314
imp 3315 89
imp 3156 3316
imp 1577 3317
all 3318
spec 3319 5 1072
spec 3309 1 3320
mp 683 3321 1072
imp 903 3300
imp 3293 3323
imp 1887 3156
imp 1577 3325
all 3326
spec 3327 5 1072
spec 3324 1 3328
mp 683 3329 1072
mp 1838 3330 1072
mp 2884 3322 3331
intro 3332
= 25 512
imp 3334 89
all 3335
imp 3336 89
spec 2007 364 2008
spec 2014 364 2015
mp 1458 3339 1072
mp 3337 3338 3340
mp 1122 3341 1072
mp 683 3333 3342
mp 2760 1072 3343
intro 3344
* 6 690
s 3346
= 169 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 17
= 127 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
subst 839 5 364 1072 1252
* 1454 723
s 3362
= 7 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 5
= 798 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
* 1468 690
s 3377
= 7 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 5
= 127 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
= 562 3363
imp 3392 89
all 3393
imp 3394 89
+ 3368 127
= 798 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
* 1468 798
s 3404
= 2071 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 364
= 894 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
= 7 3405
imp 3419 89
all 3420
imp 3421 89
+ 3410 5
= 894 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3422 3428
imp 3429 89
= 127 1
imp 3430 3431
imp 3418 3432
* 1530 894
s 3434
= 169 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 17
= 949 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
= 7 3435
imp 3449 89
all 3450
imp 3451 89
+ 3440 5
= 949 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 104
imp 3448 3461
all 3462
= 169 995
imp 3464 89
all 3465
imp 3466 89
+ 1001 17
= 1000 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 1009 104
imp 3475 3476
all 3477
all 3478
= 1045 462
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 460 3484
imp 3485 89
= 1045 617
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 616 3491
imp 3492 89
imp 3493 104
imp 3486 3494
all 3495
all 3496
all 3497
spec 630 723 1072
spec 3498 690 3499
spec 3479 364 3500
spec 3463 112 3501
spec 3433 1 3502
mp 3403 3503 1072
mp 3376 3504 1072
subst 3391 112 1 3505 1072
intro 3506
* 6 798
s 3508
= 169 3509
imp 3510 89
all 3511
imp 3512 89
* 1 3509
+ 3514 17
= 894 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
refl 364
law 3523
subst 869 364 5 3361 3524
subst 3522 5 364 3525 1072
mp 3376 3507 3526
subst 3360 364 5 3361 3527
mp 2760 1072 3528
intro 3529
mp 1122 3345 3530
intro 3531
dne 3532
intro 3533
intro 3534
gen 3535
gen 3536
mp 3051 3289 3537
intro 3538
intro 3539
mp 3073 1072 1072
intro 3541
intro 3542
mp 3075 1072 3543
intro 3544
dne 3545
mp 3073 3540 3546
intro 3547
mp 3069 1072 1072
intro 3549
intro 3550
mp 3075 1072 3551
intro 3552
dne 3553
mp 3069 3548 3554
intro 3555
mp 3076 3556 1072
mp 3288 1072 3557
intro 3558
gen 3559
mp 3078 3281 3560
intro 3561
dne 3562
mp 3054 1072 3563
intro 3564
gen 3565
mp 3046 3047 3566
intro 3567
dne 3568
mp 3044 1072 3569
intro 3570
gen 3571
mp 2995 3037 3572
intro 3573
dne 3574
intro 3575
imp 186 108
imp 1434 3577
spec 124 193 3223
spec 3578 17 3579
spec 102 1 1072
mp 102 3580 3581
mp 423 3582 1072
mp 264 3576 3583
intro 3584
intro 3585
gen 3586
mp 3019 3036 3587
mp 2998 3006 3588
intro 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
gen 3595
mp 664 2985 3596
intro 3597
+ 470 5
= 3599 364
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 616 3604
imp 3605 89
+ 470 17
= 3607 364
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 460 3612
imp 3613 89
= 665 3056
imp 3615 89
all 3616
imp 3617 89
* 3056 1
+ 3619 112
= 3620 512
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
= 7 3056
imp 3628 89
all 3629
imp 3630 89
+ 3619 5
= 3632 512
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 3639 2004
imp 3627 3640
* 3091 1
+ 3642 17
= 3643 519
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3095 3648
imp 3649 89
= 7 3091
imp 3651 89
all 3652
imp 3653 89
+ 3642 5
= 3655 519
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 104
imp 3650 3663
all 3664
= 587 690
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 586 3670
imp 3671 89
= 289 690
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 287 3677
imp 3678 89
imp 3679 104
imp 3672 3680
all 3681
all 3682
spec 606 127 1072
spec 3683 302 3684
spec 3665 5 3685
spec 3641 1 3686
+ 3061 5
= 512 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3631 3693
imp 3694 89
imp 3695 3639
* 514 1
+ 3697 5
= 3698 519
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 518 3703
imp 3704 89
imp 528 3705
all 3706
= 690 318
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 307 3712
imp 3713 89
= 309 690
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 307 3719
imp 3720 89
imp 3714 3721
all 3722
all 3723
spec 611 127 1072
spec 3724 112 3725
spec 3707 17 3726
spec 3696 5 3727
mp 469 3728 1072
mp 3614 3687 3729
spec 3696 1 3727
mp 624 3731 1072
mp 3606 3730 3732
intro 3733
intro 3734
gen 3735
gen 3736
gen 3737
gen 3738
gen 3739
mp 631 3598 3740
intro 3741
mp 307 1072 1072
intro 3743
intro 3744
mp 324 1072 3745
intro 3746
dne 3747
mp 307 1072 3748
mp 322 1072 1072
intro 3750
intro 3751
mp 324 1072 3752
intro 3753
dne 3754
spec 3609 1 1072
* 428 5
+ 3757 17
= 3758 1
refl 127
law 3760
subst 773 127 318 1072 3761
= 3758 42
= 470 461
spec 66 303 1072
spec 3764 1 3765
refl 309
law 3767
subst 3763 308 317 3766 3768
subst 3759 318 127 3762 3769
mp 310 3756 3770
intro 3771
mp 3611 1072 3772
intro 3773
gen 3774
mp 321 3755 3775
intro 3776
dne 3777
mp 313 3749 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 612 3742 3785
intro 3786
imp 573 89
all 3788
+ 568 17
= 569 3790
+ 1 127
= 3792 2814
imp 3793 838
+ 1 364
= 3795 13
= 364 5
imp 3796 3797
all 3798
spec 46 112 1072
spec 3799 17 3800
spec 3794 568 3801
* 563 17
+ 3803 127
= 3804 1
= 512 1
* 563 1
+ 3807 112
+ 3803 112
= 3808 3809
imp 264 2004
imp 121 3811
spec 214 5 1072
spec 3812 1 3813
= 665 563
imp 3815 89
all 3816
imp 3817 89
= 562 1454
imp 3819 89
all 3820
imp 3821 89
+ 2489 112
= 3823 512
+ 3807 127
= 3825 512
imp 3826 204
imp 3824 3827
imp 3822 3828
= 2071 1468
imp 3830 89
all 3831
imp 3832 89
+ 1559 127
= 3834 519
* 1454 1
+ 3836 364
= 3837 519
imp 3838 204
imp 3835 3839
imp 3833 3840
all 3841
= 2084 1530
imp 3843 89
all 3844
imp 3845 89
+ 1590 364
= 3847 690
* 1468 1
+ 3849 17
= 3850 690
imp 3851 204
imp 3848 3852
imp 3846 3853
all 3854
all 3855
= 562 1661
imp 3857 89
all 3858
imp 3859 89
* 1530 5
+ 3861 112
= 3862 723
* 1530 1
+ 3864 17
= 3865 723
imp 3866 204
imp 3863 3867
imp 3860 3868
all 3869
all 3870
all 3871
= 569 798
= 572 798
imp 3874 204
imp 3873 3875
imp 567 3876
all 3877
all 3878
all 3879
all 3880
spec 581 364 1072
spec 3881 127 3882
spec 3872 17 3883
spec 3856 112 3884
spec 3842 1 3885
spec 3829 5 3886
mp 3818 3887 1072
mp 573 3888 1072
mp 570 3889 1072
mp 108 3814 3890
= 2071 1454
imp 3892 89
all 3893
imp 3894 89
= 3804 512
= 3808 512
imp 3897 264
imp 3896 3898
imp 3895 3899
= 2084 1468
imp 3901 89
all 3902
imp 3903 89
+ 1559 364
= 3905 519
+ 3836 127
= 3907 519
imp 3908 204
imp 3906 3909
imp 3904 3910
all 3911
+ 1468 1
= 3913 1530
imp 3914 89
all 3915
imp 3916 89
+ 1590 512
= 3918 690
imp 3919 3852
imp 3917 3920
all 3921
all 3922
spec 3872 112 3883
spec 3923 17 3924
spec 3912 5 3925
spec 3900 1 3926
mp 567 3927 1072
mp 570 3928 1072
mp 573 3929 1072
mp 204 3891 3930
subst 839 5 1 3931 1252
subst 842 1 5 3932 1236
refl 3790
law 3934
subst 3810 5 1 3933 3935
= 1 3823
refl 572
law 3938
subst 3937 572 364 1072 3939
subst 3806 572 3790 3936 3940
subst 3805 364 3790 3941 1072
mp 3791 3802 3942
mp 1221 1072 3943
intro 3944
gen 3945
mp 3789 1072 3946
intro 3947
dne 3948
mp 37 1072 3949
intro 3950
gen 3951
mp 590 1072 3952
intro 3953
dne 3954
intro 3955
mp 598 1072 1072
intro 3957
intro 3958
mp 600 1072 3959
intro 3960
dne 3961
mp 598 3956 3962
intro 3963
mp 287 1072 1072
intro 3965
intro 3966
mp 600 1072 3967
intro 3968
dne 3969
mp 287 3964 3970
intro 3971
mp 601 3972 1072
intro 3973
mp 591 1072 1072
intro 3975
intro 3976
mp 593 1072 3977
intro 3978
dne 3979
mp 591 3974 3980
intro 3981
mp 586 1072 1072
intro 3983
intro 3984
mp 593 1072 3985
intro 3986
dne 3987
mp 586 3982 3988
intro 3989
mp 594 3990 1072
intro 3991
intro 3992
gen 3993
gen 3994
gen 3995
gen 3996
mp 607 3787 3997
intro 3998
s 3804
+ 4000 1
= 4001 3804
imp 4002 89
all 4003
imp 4004 89
spec 181 569 1072
+ 3823 1
= 4007 3804
imp 4008 89
all 4009
imp 4010 89
= 4001 3823
imp 4012 89
all 4013
imp 4014 89
* 1454 112
+ 4016 364
s 4017
+ 4018 1
* 1454 17
+ 4020 127
= 4019 4021
imp 4022 89
all 4023
imp 4024 89
+ 4021 1
= 4026 5
imp 4027 89
all 4028
imp 4029 89
= 4019 5
imp 4031 89
all 4032
imp 4033 89
imp 4030 4034
imp 4025 4035
* 1468 127
+ 4037 512
s 4038
+ 4039 1
= 4040 17
imp 4041 89
all 4042
imp 4043 89
= 4040 5
imp 4045 89
all 4046
imp 4047 89
imp 108 4048
imp 4044 4049
all 4050
s 569
spec 125 4052 1072
spec 4051 572 4053
spec 4036 569 4054
+ 3803 563
+ 4056 1
= 4057 3823
imp 4058 89
all 4059
imp 4060 89
= 4001 4056
imp 4062 89
all 4063
imp 4064 89
+ 4016 1454
= 4019 4066
imp 4067 89
all 4068
imp 4069 89
+ 4066 1
= 4071 5
imp 4072 89
all 4073
imp 4074 89
imp 4075 4034
imp 4070 4076
+ 568 561
spec 4051 4078 4053
spec 4077 572 4079
+ 3803 561
+ 4081 1
= 4082 4056
imp 4083 89
all 4084
imp 4085 89
= 4001 4081
imp 4087 89
all 4088
imp 4089 89
+ 4016 563
= 4019 4091
imp 4092 89
all 4093
imp 4094 89
+ 4091 1
= 4096 5
imp 4097 89
all 4098
imp 4099 89
imp 4100 4034
imp 4095 4101
+ 568 283
spec 4051 4103 4053
spec 4102 4078 4104
= 4052 4103
= 4000 1
imp 4107 4034
spec 110 4052 1072
spec 4108 4103 4109
= 1 4081
addS 568 112
law 4112
refl 4103
law 4114
subst 4111 4103 4052 4113 4115
mp 4106 4110 4116
mp 4090 4105 4117
+ 3803 1
= 4119 3803
imp 4120 89
all 4121
imp 4122 89
+ 4016 1
= 4124 4016
imp 4125 89
all 4126
imp 4127 89
= 2071 5
imp 4129 89
all 4130
imp 4131 89
+ 4016 5
= 4096 4133
imp 4134 89
all 4135
imp 4136 89
imp 4132 4137
imp 4128 4138
+ 4037 1
= 4140 4037
imp 4141 89
all 4142
imp 4143 89
+ 4037 17
+ 4145 1
+ 4037 5
= 4146 4147
imp 4148 89
all 4149
imp 4150 89
imp 108 4151
imp 4144 4152
all 4153
* 1530 364
+ 4155 1
= 4156 112
imp 4157 89
all 4158
imp 4159 89
+ 4155 17
+ 4161 1
= 4162 135
imp 4163 89
all 4164
imp 4165 89
imp 108 4166
imp 4160 4167
all 4168
all 4169
spec 144 568 1072
spec 4170 568 4171
spec 4154 283 4172
spec 4139 561 4173
spec 92 568 1072
mp 4123 4174 4175
mp 567 4176 1072
mp 4086 4118 4177
mp 4065 4080 4178
+ 2489 1
= 4180 3823
imp 4181 89
all 4182
imp 4183 89
= 4057 2489
imp 4185 89
all 4186
imp 4187 89
= 4071 4020
imp 4189 89
all 4190
imp 4191 89
+ 4020 1
= 4193 5
imp 4194 89
all 4195
imp 4196 89
imp 4197 4075
imp 4192 4198
+ 4037 1468
+ 4200 1
= 4201 17
imp 4202 89
all 4203
imp 4204 89
= 4201 5
imp 4206 89
all 4207
imp 4208 89
imp 108 4209
imp 4205 4210
all 4211
spec 125 4078 1072
spec 4212 571 4213
spec 4199 572 4214
* 563 168
+ 4216 1
= 4217 2489
imp 4218 89
all 4219
imp 4220 89
= 4057 4216
imp 4222 89
all 4223
imp 4224 89
* 1454 283
= 4071 4226
imp 4227 89
all 4228
imp 4229 89
+ 4226 1
= 4231 5
imp 4232 89
all 4233
imp 4234 89
imp 4235 4075
imp 4230 4236
* 561 6
spec 4212 4238 4213
spec 4237 571 4239
= 4078 4238
= 4056 1
imp 4242 4075
spec 110 4078 1072
spec 4243 4238 4244
= 1 4216
mulS 561 5
law 4247
refl 4238
law 4249
subst 4246 4238 4078 4248 4250
mp 4241 4245 4251
mp 4225 4240 4252
= 2071 563
imp 4254 89
all 4255
imp 4256 89
= 2084 1454
imp 4258 89
all 4259
imp 4260 89
= 4231 1559
imp 4262 89
all 4263
imp 4264 89
imp 1396 4265
imp 4261 4266
= 3913 1468
imp 4268 89
all 4269
imp 4270 89
* 1468 17
+ 4272 1
= 4273 1590
imp 4274 89
all 4275
imp 4276 89
imp 108 4277
imp 4271 4278
all 4279
+ 1530 1
= 4281 112
imp 4282 89
all 4283
imp 4284 89
* 1530 17
+ 4286 1
= 4287 148
imp 4288 89
all 4289
imp 4290 89
imp 108 4291
imp 4285 4292
all 4293
all 4294
spec 157 561 1072
spec 4295 561 4296
spec 4280 6 4297
spec 4267 1 4298
spec 92 561 1072
mp 4257 4299 4300
mp 186 4301 1072
mp 4221 4253 4302
mp 4188 4215 4303
= 572 572
spec 4182 17 1072
mp 4305 4306 3939
intro 4307
mp 4184 4304 4308
mp 4061 4179 4309
mp 4015 4055 4310
= 572 569
= 3823 1
imp 4313 4030
spec 110 572 1072
spec 4314 569 4315
= 1 3804
refl 569
law 4318
subst 4317 569 364 1072 4319
subst 4313 364 569 4320 1072
mp 4312 4316 4321
mp 4011 4311 4322
mp 4005 4006 4323
intro 4324
imp 204 89
spec 559 1 1072
spec 558 5 4327
mp 4326 4328 1072
mp 186 4325 4329
intro 4330
dne 4331
intro 4332
intro 4333
intro 4334
gen 4335
gen 4336
gen 4337
gen 4338
gen 4339
gen 4340
mp 582 3999 4341
intro 4342
imp 842 89
spec 210 1 1072
spec 209 5 4345
imp 272 264
spec 206 5 1072
spec 4347 1 4348
mp 200 4349 1072
mp 204 4346 4350
imp 2004 121
spec 110 5 1072
spec 4352 1 4353
subst 842 1 5 1072 1236
mp 104 4354 4355
mp 108 1072 4356
intro 4357
mp 4344 4351 4358
intro 4359
gen 4360
gen 4361
mp 560 4343 4362
intro 4363
+ 5 317
= 4365 127
spec 3218 317 1072
* 5 428
+ 17 4368
= 4369 1
= 25 42
spec 15 5 1072
spec 4371 317 4372
subst 4370 318 127 3762 4373
mp 4366 4367 4374
intro 4375
mp 3220 1072 4376
intro 4377
gen 4378
mp 321 3755 4379
intro 4380
dne 4381
intro 4382
gen 4383
gen 4384
gen 4385
gen 4386
mp 557 4364 4387
intro 4388
= 7 127
imp 4390 89
all 4391
imp 4392 89
* 6 364
s 4394
* 4395 1
* 3056 17
s 4397
= 4396 4398
imp 4399 89
all 4400
imp 4401 89
imp 4393 4402
all 4403
imp 4404 89
all 4405
imp 204 368
imp 229 4407
all 4408
* 6 512
s 4410
* 4411 1
* 1297 17
s 4413
= 4412 4414
imp 4415 89
all 4416
imp 4417 89
imp 423 4418
all 4419
imp 4420 89
all 4421
imp 4422 89
imp 4409 4423
imp 359 4424
spec 442 17 1072
spec 4425 5 4426
mp 493 4427 1072
mp 500 4428 1072
+ 3061 112
= 5 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 3618 4435
imp 4436 89
imp 699 2760
imp 683 4438
all 4439
all 4440
imp 4441 89
imp 4437 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
s 3757
* 427 364
+ 4449 17
* 4448 4450
+ 364 4451
= 4452 462
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 460 4457
imp 4458 89
* 3091 112
s 4460
* 3090 519
+ 4462 127
* 4461 4463
+ 519 4464
= 4465 521
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 518 4470
imp 4471 89
imp 528 4472
imp 511 4473
all 4474
all 4475
imp 4476 89
imp 4459 4477
imp 4478 89
s 308
* 302 127
+ 4481 5
* 4480 4482
+ 127 4483
spec 4445 4484 1072
= 25 427
imp 4486 89
all 4487
imp 4488 89
imp 121 2013
spec 175 5 1072
spec 4490 302 4491
= 128 427
imp 4493 89
all 4494
imp 4495 89
= 25 127
imp 4497 89
all 4498
imp 4499 89
= 113 364
imp 4501 89
all 4502
imp 4503 89
imp 2530 121
imp 4504 4505
= 128 17
imp 4507 89
all 4508
imp 4509 89
imp 108 635
imp 4510 4511
all 4512
spec 125 5 1072
spec 4513 112 4514
spec 4506 302 4515
mp 4500 4516 1072
* 51 127
+ 4518 1
= 4519 427
imp 4520 89
all 4521
imp 4522 89
= 128 4518
imp 4524 89
all 4525
imp 4526 89
* 51 364
= 2526 4528
imp 4529 89
all 4530
imp 4531 89
+ 4528 1
= 4533 5
imp 4534 89
all 4535
imp 4536 89
imp 4537 2530
imp 4532 4538
= 2538 17
imp 4540 89
all 4541
imp 4542 89
imp 108 2542
imp 4543 4544
all 4545
* 51 112
spec 125 112 1072
spec 4546 4547 4548
spec 4539 302 4549
= 112 4547
imp 3431 2530
spec 110 112 1072
spec 4552 4547 4553
= 1 4518
spec 56 112 1072
refl 4547
law 4557
subst 4555 4547 112 4556 4558
mp 4551 4554 4559
mp 4527 4550 4560
= 128 127
imp 4562 89
all 4563
imp 4564 89
= 216 283
imp 4566 89
all 4567
imp 4568 89
= 216 561
imp 4570 89
all 4571
imp 4572 89
= 4533 568
imp 4574 89
all 4575
imp 4576 89
imp 2530 4577
imp 4573 4578
= 216 563
imp 4580 89
all 4581
imp 4582 89
* 51 17
+ 4584 1
= 4585 2489
imp 4586 89
all 4587
imp 4588 89
imp 108 4589
imp 4583 4590
all 4591
= 4585 148
imp 4593 89
all 4594
imp 4595 89
imp 108 4596
imp 493 4597
all 4598
all 4599
spec 157 51 1072
spec 4600 168 4601
spec 4592 112 4602
spec 4579 112 4603
spec 220 17 1072
mp 4569 4604 4605
spec 92 112 1072
mp 4565 4606 4607
mp 4523 4561 4608
mp 4496 4517 4609
mp 4489 4492 4610
mp 460 1072 4611
* 1 4482
+ 4613 127
* 4614 303
+ 4615 5
= 4484 4616
spec 4454 4614 1072
s 470
* 4619 4450
+ 364 4620
* 1 4450
+ 4622 364
* 4623 428
+ 4624 17
= 4621 4625
s 3619
* 3055 512
+ 4628 5
* 4627 4629
+ 512 4630
* 1 4629
+ 4632 512
* 4633 3056
+ 4634 5
= 4631 4635
all 4636
s 3642
* 3090 17
+ 4639 5
* 4638 4640
+ 17 4641
* 1 4640
+ 4643 17
* 4644 3091
+ 4645 5
= 4642 4646
all 4647
all 4648
spec 455 302 1072
spec 4649 127 4650
spec 4637 5 4651
spec 4626 1 4652
mp 4617 4618 4653
intro 4654
mp 4456 4612 4655
intro 4656
mp 4459 1072 4657
= 3697 4464
imp 4659 89
all 4660
imp 4661 89
* 759 1
= 4663 5
imp 4664 89
all 4665
imp 4666 89
+ 690 5
= 4668 1182
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 1181 4673
imp 4674 89
imp 4667 4675
imp 1189 4676
+ 4628 112
* 4398 4678
= 169 1098
imp 4680 89
all 4681
imp 4682 89
+ 1103 17
= 723 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
* 1098 1
= 4692 5
imp 4693 89
all 4694
imp 4695 89
+ 723 5
= 4697 4684
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4683 4702
imp 4703 89
imp 4696 4704
imp 4691 4705
all 4706
= 169 793
imp 4708 89
all 4709
imp 4710 89
+ 799 17
= 798 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
* 793 1
= 4720 5
imp 4721 89
all 4722
imp 4723 89
+ 798 5
= 4725 4712
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4711 4730
imp 4731 89
imp 4724 4732
imp 4719 4733
all 4734
all 4735
= 894 462
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 460 4741
imp 4742 89
+ 894 5
= 4744 462
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 460 4749
imp 4750 89
imp 474 4751
imp 4743 4752
all 4753
all 4754
all 4755
spec 488 512 1072
spec 4756 364 4757
spec 4736 5 4758
spec 4707 1 4759
spec 4677 4679 4760
mp 528 4761 1072
= 3697 4461
imp 4763 89
all 4764
imp 4765 89
* 1454 519
s 4767
* 4768 127
s 4769
= 4663 4770
imp 4771 89
all 4772
imp 4773 89
* 4770 5
= 4663 4775
imp 4776 89
all 4777
imp 4778 89
imp 4774 4779
= 4692 17
imp 4781 89
all 4782
imp 4783 89
= 4692 69
imp 4785 89
all 4786
imp 4787 89
imp 4784 4788
all 4789
spec 249 4395 1072
spec 4790 4398 4791
spec 4780 4678 4792
= 7 512
imp 4794 89
all 4795
imp 4796 89
* 6 519
s 4798
* 4799 1
= 4800 4770
imp 4801 89
all 4802
imp 4803 89
imp 4797 4804
spec 4805 5 1072
mp 511 4806 1072
mp 4766 4793 4807
mp 4662 4762 4808
intro 4809
intro 4810
gen 4811
gen 4812
mp 4476 4658 4813
intro 4814
mp 4479 4485 4815
intro 4816
mp 4447 1072 4817
intro 4818
gen 4819
mp 4406 4429 4820
intro 4821
dne 4822
intro 4823
intro 4824
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
mp 552 4389 4830
intro 4831
mp 460 1072 1072
intro 4833
intro 4834
mp 468 1072 4835
intro 4836
dne 4837
mp 460 1072 4838
mp 466 1072 1072
intro 4840
intro 4841
mp 468 1072 4842
intro 4843
dne 4844
+ 512 17
= 4846 4430
imp 4847 89
all 4848
imp 4849 89
= 3619 17
imp 4851 89
all 4852
+ 519 112
+ 3096 127
= 4854 4855
imp 4856 89
all 4857
imp 4858 89
* 8 3056
+ 4860 112
= 4846 4861
spec 4857 8 1072
* 18 3091
+ 4864 127
= 2814 4865
* 5 3056
+ 4867 112
refl 512
law 4869
subst 808 512 4868 1072 4870
* 17 3091
+ 4872 127
+ 4873 1
= 4874 4865
= 1 112
* 3091 5
= 1 4877
refl 3619
law 4879
subst 4878 3619 17 1072 4880
refl 17
law 4882
subst 4876 17 3619 4881 4883
+ 4873 4877
= 4885 1
* 127 364
* 1 4887
* 1 364
* 5 4887
* 5 364
+ 4891 112
+ 4890 4892
+ 5 4893
+ 4889 4894
+ 4888 4895
+ 1 4896
= 1 4865
= 4865 1
+ 4890 4891
+ 5 4900
+ 4889 4901
+ 4888 4902
+ 1 4903
+ 4904 112
* 364 512
* 5 4906
* 5 512
* 17 4906
* 17 512
+ 4909 4910
+ 17 4911
+ 4908 4912
+ 4907 4913
+ 5 4914
+ 4915 127
= 4916 1
+ 4903 112
+ 1 4918
+ 4914 127
+ 5 4920
= 4921 8
= 4920 1
+ 4902 112
+ 4888 4924
+ 4913 127
+ 4907 4926
+ 4907 1
= 4927 4928
= 4926 1
+ 4901 112
+ 4889 4931
+ 4912 127
+ 4908 4933
+ 4908 1
= 4934 4935
= 4933 1
+ 4900 112
+ 5 4938
+ 4911 127
+ 17 4940
= 4941 25
+ 4911 1
+ 4910 1
+ 4909 4944
= 4943 4945
* 512 519
* 112 4947
+ 4948 5
+ 4949 1
+ 4948 8
= 4950 4951
all 4952
spec 23 4890 1072
spec 4953 4891 4954
spec 4946 112 4955
refl 4939
law 4957
subst 4942 4938 4893 4956 4958
+ 4912 1
+ 17 4943
= 4960 4961
+ 112 8
= 159 4963
all 4964
spec 23 5 1072
spec 4965 4900 4966
spec 4962 112 4967
subst 4937 4939 4894 4959 4968
refl 4932
law 4970
subst 4936 4931 4894 4969 4971
+ 4913 1
+ 4908 4960
= 4973 4974
* 17 519
+ 4976 5
+ 4977 1
+ 4976 8
= 4978 4979
all 4980
spec 23 4889 1072
spec 4981 4901 4982
spec 4975 112 4983
subst 4930 4932 4895 4972 4984
refl 4925
law 4986
subst 4929 4924 4895 4985 4987
+ 4914 1
+ 4907 4973
= 4989 4990
* 17 4947
+ 4992 5
+ 4993 1
+ 4992 8
= 4994 4995
all 4996
spec 23 4888 1072
spec 4997 4902 4998
spec 4991 112 4999
subst 4923 4925 4896 4988 5000
refl 4919
law 5002
subst 4922 4918 4896 5001 5003
+ 4915 1
+ 5 4989
= 5005 5006
spec 23 1 1072
spec 22 4903 5008
spec 5007 112 5009
subst 4917 4919 4897 5004 5010
= 4865 3792
= 4864 1
+ 4887 364
+ 51 5014
* 13 5015
+ 5 17
+ 4906 512
+ 51 5018
* 5017 5019
= 5020 1
+ 4888 4889
+ 1 5022
+ 5023 4901
+ 4907 4908
+ 5 5025
+ 5026 4912
= 5027 1
+ 5022 4901
+ 1 5029
+ 5025 4912
+ 5 5031
= 5032 8
+ 5025 1
+ 4907 4935
= 5034 5035
spec 4997 4889 4998
spec 5036 4901 5037
refl 5030
law 5039
subst 5033 5029 4903 5038 5040
+ 5026 1
+ 5 5034
= 5042 5043
spec 22 5022 5008
spec 5044 4901 5045
subst 5028 5030 4904 5041 5046
* 1 5015
* 5 5015
+ 5048 5049
* 5 5019
* 17 5019
+ 5051 5052
= 5053 1
+ 5023 5049
+ 5026 5052
= 5056 5042
= 5052 1
* 5 51
* 5 5014
+ 5059 5060
* 17 51
* 17 5018
+ 5062 5063
= 5064 1
+ 5 5060
+ 17 5063
= 5067 25
+ 4906 1
* 17 5069
+ 4909 70
= 5070 5071
* 112 8
+ 148 238
= 5073 5074
all 5075
spec 74 5 1072
spec 5076 4887 5077
spec 5072 364 5078
refl 5066
law 5080
subst 5068 5060 4900 5079 5081
+ 1 5063
= 5064 5083
spec 53 5 1072
refl 5061
law 5086
subst 5084 5059 5 5085 5087
subst 5065 5066 4901 5082 5088
* 17 216
+ 5062 70
= 5090 5091
spec 5076 51 5077
spec 5092 5014 5093
subst 5058 5061 4901 5089 5094
refl 5055
law 5096
subst 5057 5049 4901 5095 5097
+ 1 5052
= 5053 5099
= 5051 1
* 1 5014
+ 52 5102
* 5 5018
+ 5059 5104
= 5105 1
+ 1 5102
+ 5 5104
= 5108 8
* 5 5069
+ 4907 59
= 5110 5111
spec 74 1 1072
spec 73 4887 5113
spec 5112 364 5114
refl 5107
law 5116
subst 5109 5102 5022 5115 5117
+ 1 5104
= 5105 5119
spec 53 1 1072
refl 5103
law 5122
subst 5120 52 1 5121 5123
subst 5106 5107 5023 5118 5124
* 5 216
+ 5059 59
= 5126 5127
spec 73 51 5113
spec 5128 5014 5129
subst 5101 5103 5023 5125 5130
refl 5050
law 5132
subst 5100 5048 5023 5131 5133
subst 5054 5055 5024 5098 5134
* 5017 1
+ 59 70
= 5136 5137
spec 80 1 1072
spec 79 5 5139
spec 5138 5015 5140
subst 5021 5050 5024 5135 5141
subst 5021 5024 4904 5047 5142
* 13 3056
* 5017 3091
= 5145 5136
= 3091 1
+ 5014 51
+ 5018 51
= 5149 1
+ 51 364
+ 4887 5151
+ 4906 216
+ 51 5069
= 5153 5154
+ 4947 8
+ 4947 1
+ 5 5157
= 5156 5158
all 5159
spec 34 4887 1072
spec 5160 51 5161
spec 5155 364 5162
+ 364 51
+ 4887 5164
+ 512 51
+ 4906 5166
= 5167 5069
+ 1 512
= 2538 5169
spec 15 364 1072
spec 5170 51 5171
refl 5165
law 5173
subst 5168 5164 5151 5172 5174
+ 5018 1
+ 4906 2538
= 5176 5177
+ 4947 5
+ 5179 1
= 5180 5156
all 5181
spec 23 4887 1072
spec 5182 364 5183
spec 5178 51 5184
subst 5150 5165 5152 5175 5185
subst 5150 5152 5015 5163 5186
s 5014
= 1 5149
+ 5014 0
s 5190
+ 5018 0
s 5192
= 5193 193
add0 5014
law 5195
refl 5191
law 5197
subst 5194 5190 5014 5196 5198
addS 5014 0
law 5200
subst 5150 5191 5188 5199 5201
refl 5148
law 5203
subst 5189 5148 5188 5202 5204
= 3091 193
= 3090 1
+ 51 127
* 5208 364
* 5151 512
= 5210 1
+ 364 4887
spec 5170 4887 5171
+ 4528 4887
* 51 512
+ 5215 4906
+ 1 4906
= 5216 5217
spec 56 364 1072
refl 5214
law 5220
subst 5218 4528 364 5219 5221
* 5151 1
* 364 1
+ 55 5224
= 5223 5225
+ 51 5
* 5227 1
+ 55 59
= 5228 5229
all 5230
spec 80 51 1072
spec 5231 127 5232
spec 5226 364 5233
subst 5211 5214 5212 5222 5234
subst 5211 5212 5014 5213 5235
* 1 512
= 3090 5237
= 563 1
+ 127 51
= 2526 3795
spec 15 127 1072
spec 5241 51 5242
= 1 5164
= 5164 1
+ 127 0
s 5246
+ 364 0
s 5248
= 5249 193
add0 127
law 5251
refl 5247
law 5253
subst 5250 5246 127 5252 5254
addS 127 0
law 5256
subst 5245 5247 561 5255 5257
refl 5240
law 5259
subst 5244 5240 561 5258 5260
subst 5239 5240 5208 5243 5261
refl 3055
law 5263
subst 5238 561 5208 5262 5264
subst 5207 5209 5014 5236 5265
refl 3056
law 5267
subst 5206 3055 5014 5266 5268
subst 5147 5188 5148 5205 5269
subst 5147 5148 5015 5187 5270
refl 5144
law 5272
subst 5146 3056 5015 5271 5273
= 4864 3096
spec 4371 1 4372
refl 4860
law 5277
subst 5275 8 13 5276 5278
subst 5013 5144 5016 5274 5279
subst 5013 5016 4904 5143 5280
refl 4861
law 5282
subst 5012 4860 4904 5281 5283
subst 4899 4905 4897 5011 5284
subst 4898 4861 4897 5285 5283
+ 4894 5023
+ 4910 127
+ 4909 5288
+ 17 5289
+ 5290 5026
= 5291 1
+ 4889 4893
+ 4888 5293
+ 1 5294
+ 5 5295
+ 4908 5289
+ 4907 5297
+ 5 5298
+ 17 5299
= 5300 1
+ 5 5294
+ 1 5302
+ 17 5298
+ 5 5304
= 5305 8
= 5304 1
+ 5 5293
+ 4888 5308
+ 17 5297
+ 4907 5310
= 5311 4928
+ 17 4935
+ 4908 25
= 5313 5314
+ 5 113
= 4963 5316
all 5317
spec 34 5 1072
spec 5318 4889 5319
spec 5315 4893 5320
refl 5309
law 5322
subst 5312 5308 4895 5321 5323
+ 17 4928
+ 4907 25
= 5325 5326
spec 5318 4888 5319
spec 5327 5293 5328
subst 5307 5309 4896 5324 5329
refl 5303
law 5331
subst 5306 5302 4896 5330 5332
spec 5318 1 5319
spec 32 5294 5334
subst 5301 5303 4897 5333 5335
+ 4893 5023
+ 5 5337
+ 5289 5026
+ 17 5339
= 5340 25
= 5339 1
+ 4889 4892
+ 4888 5343
+ 1 5344
+ 4890 5345
+ 4908 5288
+ 4907 5347
+ 5 5348
+ 4909 5349
= 5350 1
+ 4890 5344
+ 1 5352
+ 4909 5348
+ 5 5354
= 5355 8
= 5354 1
+ 4890 5343
+ 4888 5358
+ 4909 5347
+ 4907 5360
= 5361 4928
+ 4909 4935
+ 4909 1
+ 4908 5364
= 5363 5365
+ 4948 1
+ 5 5367
= 4951 5368
all 5369
spec 34 4890 1072
spec 5370 4889 5371
spec 5366 4892 5372
refl 5359
law 5374
subst 5362 5358 5293 5373 5375
+ 4909 4928
+ 4907 5364
= 5377 5378
spec 5370 4888 5371
spec 5379 5343 5380
subst 5357 5359 5294 5376 5381
refl 5353
law 5383
subst 5356 5352 5294 5382 5384
+ 4909 8
+ 5 5364
= 5386 5387
spec 5370 1 5371
spec 5388 5344 5389
subst 5351 5353 5295 5385 5390
+ 4892 5023
+ 4890 5392
+ 5288 5026
+ 4909 5394
= 5395 5364
= 5394 1
+ 4889 112
+ 4888 5398
+ 1 5399
+ 4891 5400
+ 4908 127
+ 4907 5402
+ 5 5403
+ 4910 5404
= 5405 1
+ 4891 5399
+ 1 5407
+ 4910 5403
+ 5 5409
= 5410 8
= 5409 1
+ 4891 5398
+ 4888 5413
+ 4910 5402
+ 4907 5415
= 5416 4928
+ 4910 4935
+ 4908 4944
= 5418 5419
* 112 519
+ 5421 8
+ 5421 1
+ 5 5423
= 5422 5424
all 5425
spec 34 4891 1072
spec 5426 4889 5427
spec 5420 112 5428
refl 5414
law 5430
subst 5417 5413 5343 5429 5431
+ 4910 4928
+ 4907 4944
= 5433 5434
spec 5426 4888 5427
spec 5435 5398 5436
subst 5412 5414 5344 5432 5437
refl 5408
law 5439
subst 5411 5407 5344 5438 5440
+ 4910 8
+ 5 4944
= 5442 5443
spec 5426 1 5427
spec 5444 5399 5445
subst 5406 5408 5345 5441 5446
+ 112 5023
+ 4891 5448
+ 127 5026
+ 4910 5450
= 5451 4944
= 5450 1
+ 112 5022
+ 1 5454
+ 127 5025
+ 5 5456
= 5457 8
= 5456 1
+ 112 4889
+ 4888 5460
+ 127 4908
+ 4907 5462
= 5463 4928
= 128 3792
spec 15 112 1072
spec 5465 4889 5466
refl 5461
law 5468
subst 5464 5460 5398 5467 5469
+ 127 4928
+ 4907 128
= 5471 5472
+ 364 8
+ 5 2526
= 5474 5475
all 5476
spec 34 112 1072
spec 5477 4888 5478
spec 5473 4889 5479
subst 5459 5461 5399 5470 5480
refl 5455
law 5482
subst 5458 5454 5399 5481 5483
+ 127 8
+ 5 128
= 5485 5486
spec 5477 1 5478
spec 5487 5022 5488
subst 5453 5455 5400 5484 5489
refl 5449
law 5491
subst 5452 5448 5400 5490 5492
+ 5288 1
+ 4910 128
= 5494 5495
+ 5421 5
+ 5497 1
= 5498 5422
all 5499
spec 23 4891 1072
spec 5500 112 5501
spec 5496 5023 5502
subst 5397 5449 5401 5493 5503
subst 5397 5401 5345 5447 5504
refl 5393
law 5506
subst 5396 5392 5345 5505 5507
+ 5289 1
+ 4909 5494
= 5509 5510
spec 4953 4892 4954
spec 5511 5023 5512
subst 5342 5393 5346 5508 5513
subst 5342 5346 5295 5391 5514
refl 5338
law 5516
subst 5341 5337 5295 5515 5517
+ 5290 1
+ 17 5509
= 5519 5520
spec 4965 4893 4966
spec 5521 5023 5522
subst 5292 5338 5296 5518 5523
subst 5292 5296 4897 5336 5524
+ 4894 3619
+ 5290 4877
= 5527 5519
= 4877 1
* 5015 1
* 5019 5
= 5531 1
* 5014 1
+ 55 5533
* 51 5
* 5018 5
+ 5535 5536
= 5537 1
+ 1 5533
+ 5 5536
= 5540 8
= 5536 1
* 4887 1
+ 5543 5224
* 4906 5
* 512 5
+ 5545 5546
= 5547 1
+ 4888 5224
+ 4907 5546
= 5550 4928
* 512 1
= 5552 5237
spec 66 364 1072
spec 5553 1 5554
refl 5549
law 5556
subst 5551 5224 4889 5555 5557
+ 1 5546
= 5547 5559
= 5545 1
* 127 4889
* 364 4908
= 5563 1
* 1 127
* 5565 364
* 4891 1
* 5 5224
= 5567 5568
spec 86 1 1072
spec 85 127 5570
spec 5569 364 5571
* 127 1
* 5573 364
* 364 5
* 5575 512
= 5576 5237
= 5224 4889
spec 66 127 1072
spec 5578 1 5579
refl 5574
law 5581
subst 5577 5573 5565 5580 5582
= 1 5576
* 5575 1
* 364 59
= 5585 5586
* 5546 1
* 512 59
= 5588 5589
all 5590
spec 86 127 1072
spec 5591 1 5592
spec 5587 364 5593
subst 5584 5574 5562 5594 5582
subst 5564 5574 5566 5583 5595
subst 5564 5566 4888 5572 5596
* 127 5224
* 364 5546
= 5599 5224
refl 5598
law 5601
subst 5600 5224 4889 5555 5602
* 4906 1
* 364 5552
= 5604 5605
spec 5591 364 5592
spec 5606 1 5607
subst 5561 5598 5562 5603 5608
subst 5561 5562 4888 5597 5609
refl 5544
law 5611
subst 5560 5543 4888 5610 5612
subst 5548 5549 5022 5558 5613
* 5018 1
+ 5604 5552
= 5615 5616
* 5179 1
* 4947 1
+ 5619 59
= 5618 5620
all 5621
spec 80 4887 1072
spec 5622 364 5623
spec 5617 1 5624
subst 5542 5544 5022 5614 5625
refl 5539
law 5627
subst 5541 5533 5022 5626 5628
+ 1 5536
= 5537 5630
spec 56 1 1072
refl 5534
law 5633
subst 5631 55 1 5632 5634
subst 5538 5539 5023 5629 5635
* 5019 1
+ 55 5615
= 5637 5638
spec 5231 5014 5232
spec 5639 1 5640
subst 5532 5534 5023 5636 5641
= 4877 64
subst 5643 3056 5015 5271 4880
subst 5529 5530 5023 5642 5644
refl 5526
law 5646
subst 5528 3619 5023 5645 5647
+ 1 4877
= 4885 5649
= 4873 1
= 4873 3792
= 4872 1
= 4872 70
refl 4867
law 5655
subst 5654 3056 5015 5271 5656
subst 5653 5049 4901 5095 5657
refl 4868
law 5659
subst 5652 4867 4901 5658 5660
subst 5651 4931 4894 4969 5661
+ 4868 3619
refl 5663
law 5664
subst 5650 4868 4894 5662 5665
subst 4886 5526 5287 5648 5666
subst 4886 5287 4897 5525 5667
subst 4886 4897 4861 5286 5668
subst 4875 3619 17 4884 5669
subst 4866 4868 512 4871 5670
mp 4862 4863 5671
intro 5672
mp 4859 1072 5673
intro 5674
gen 5675
mp 4853 1072 5676
intro 5677
dne 5678
mp 4850 1072 5679
intro 5680
gen 5681
mp 465 4845 5682
intro 5683
dne 5684
mp 479 4839 5685
intro 5686
intro 5687
intro 5688
gen 5689
gen 5690
gen 5691
gen 5692
gen 5693
mp 489 4832 5694
intro 5695
* 127 112
+ 5697 17
* 666 5698
+ 112 5699
= 5700 1
* 5 112
* 1 5702
* 17 112
* 1 5704
* 112 112
* 17 5706
* 1 5707
+ 17 5704
+ 5 5709
+ 5708 5710
+ 5705 5711
+ 5703 5712
+ 64 5713
* 5 5698
+ 5715 112
* 5716 561
+ 5717 17
= 1 5718
= 5718 1
+ 5708 5709
+ 5705 5721
+ 5703 5722
+ 64 5723
+ 5724 5
* 5 17
* 17 127
* 5 5727
* 112 127
* 5 5729
* 127 127
* 112 5731
* 5 5732
+ 112 5729
+ 5733 5734
+ 5730 5735
+ 5728 5736
+ 5726 5737
+ 5738 17
= 5739 1
+ 5723 5
+ 64 5741
+ 5737 17
+ 5726 5743
+ 5726 1
= 5744 5745
= 5743 1
+ 5722 5
+ 5703 5748
+ 5736 17
+ 5728 5750
+ 5728 1
= 5751 5752
= 5750 1
+ 5721 5
+ 5705 5755
+ 5735 17
+ 5730 5757
+ 5730 1
= 5758 5759
= 5757 1
+ 5709 5
+ 5708 5762
+ 5734 17
+ 5733 5764
+ 5733 1
= 5765 5766
= 5764 1
+ 5 5704
+ 17 5769
+ 112 25
+ 17 113
= 5771 5772
all 5487
spec 34 17 1072
spec 5774 5 5775
spec 5773 5704 5776
+ 5704 5
+ 17 5778
+ 5729 17
+ 112 5780
= 5781 113
+ 5729 1
+ 1 5729
= 5783 5784
spec 15 5704 1072
spec 5785 5 5786
refl 5779
law 5788
subst 5782 5778 5769 5787 5789
+ 5734 1
+ 112 5783
= 5791 5792
+ 2616 1
= 5794 5485
all 5795
spec 23 17 1072
spec 5796 5704 5797
spec 5793 5 5798
subst 5768 5779 5770 5790 5799
subst 5768 5770 5710 5777 5800
refl 5763
law 5802
subst 5767 5762 5710 5801 5803
+ 5735 1
+ 5733 5791
= 5805 5806
* 364 364
* 127 5808
* 17 5809
+ 5810 5
+ 5811 1
+ 5810 8
= 5812 5813
all 5814
spec 23 5708 1072
spec 5815 5709 5816
spec 5807 5 5817
subst 5761 5763 5711 5804 5818
refl 5756
law 5820
subst 5760 5755 5711 5819 5821
+ 5736 1
+ 5730 5805
= 5823 5824
* 17 4887
+ 5826 5
+ 5827 1
+ 5826 8
= 5828 5829
all 5830
spec 23 5705 1072
spec 5831 5721 5832
spec 5825 5 5833
subst 5754 5756 5712 5822 5834
refl 5749
law 5836
subst 5753 5748 5712 5835 5837
+ 5737 1
+ 5728 5823
= 5839 5840
* 112 364
* 17 5842
+ 5843 5
+ 5844 1
+ 5843 8
= 5845 5846
all 5847
spec 23 5703 1072
spec 5848 5722 5849
spec 5841 5 5850
subst 5747 5749 5713 5838 5851
refl 5742
law 5853
subst 5746 5741 5713 5852 5854
+ 5738 1
+ 5726 5839
= 5856 5857
+ 5778 1
+ 5704 8
= 5859 5860
all 5861
spec 23 64 1072
spec 5862 5723 5863
spec 5858 5 5864
subst 5740 5742 5714 5855 5865
= 5718 42
= 5717 1
+ 5705 17
+ 64 5869
+ 51 112
* 5870 5871
+ 5730 112
+ 5726 5873
* 5874 5208
= 5875 1
+ 64 5703
+ 5877 5722
+ 5726 5728
+ 5879 1
+ 5726 5752
= 5880 5881
spec 5862 5703 5863
spec 5882 5722 5883
* 64 5871
* 5869 5871
+ 5885 5886
* 5726 5208
* 5873 5208
+ 5888 5889
= 5890 1
+ 5877 5886
+ 5879 5889
= 5893 5880
= 5889 1
+ 5705 5708
+ 5896 5709
+ 5730 5733
+ 5898 1
+ 5730 5766
= 5899 5900
spec 5831 5708 5832
spec 5901 5709 5902
* 5705 5871
* 17 5871
+ 5904 5905
* 5730 5208
* 112 5208
+ 5907 5908
= 5909 1
+ 5896 5905
+ 5898 5908
= 5912 5899
= 5908 1
+ 5062 5704
* 112 51
+ 5916 5729
= 5917 5784
spec 53 17 1072
refl 5915
law 5920
subst 5918 5062 17 5919 5921
* 112 216
+ 5916 238
= 5923 5924
* 127 8
* 127 5
+ 5927 5573
= 5926 5928
all 5929
spec 74 17 1072
spec 5930 51 5931
spec 5925 112 5932
subst 5914 5915 5709 5922 5933
refl 5911
law 5935
subst 5913 5905 5709 5934 5936
+ 1 5908
= 5909 5938
= 5907 1
* 5705 51
* 5705 112
+ 5941 5942
* 5730 51
* 5730 127
+ 5944 5945
= 5946 1
+ 5705 5942
+ 5730 5945
= 5949 5759
= 5945 1
* 5704 112
* 1 5952
* 5729 127
* 5 5954
= 5955 59
* 5729 1
* 112 5573
= 5957 5958
* 5927 1
* 127 59
= 5960 5961
all 5962
spec 86 17 1072
spec 5963 112 5964
spec 5959 112 5965
refl 5953
law 5967
subst 5956 5952 5707 5966 5968
* 5730 1
* 5 5957
= 5970 5971
spec 85 5704 5570
spec 5972 112 5973
subst 5951 5953 5708 5969 5974
refl 5948
law 5976
subst 5950 5942 5708 5975 5977
+ 1 5945
= 5946 5979
spec 53 5705 1072
refl 5943
law 5982
subst 5980 5941 5705 5981 5983
subst 5947 5948 5896 5978 5984
* 5730 216
+ 5944 5970
= 5986 5987
* 5826 8
* 5826 5
* 5826 1
+ 5990 5991
= 5989 5992
all 5993
spec 74 5705 1072
spec 5994 51 5995
spec 5988 112 5996
subst 5940 5943 5896 5985 5997
refl 5906
law 5999
subst 5939 5904 5896 5998 6000
subst 5910 5911 5897 5937 6001
* 5873 1
+ 5970 238
= 6003 6004
* 5827 1
+ 5991 59
= 6006 6007
all 6008
spec 80 5705 1072
spec 6009 17 6010
spec 6005 5871 6011
subst 5895 5906 5897 6002 6012
subst 5895 5897 5722 5903 6013
refl 5892
law 6015
subst 5894 5886 5722 6014 6016
+ 1 5889
= 5890 6018
= 5888 1
* 64 51
* 64 112
+ 6021 6022
* 5726 51
* 5726 127
+ 6024 6025
= 6026 1
+ 64 6022
+ 5726 6025
= 6029 5745
* 5726 1
* 5 70
= 6031 6032
spec 85 5 5570
spec 6033 112 6034
refl 6028
law 6036
subst 6030 6022 5703 6035 6037
+ 1 6025
= 6026 6039
spec 53 64 1072
refl 6023
law 6042
subst 6040 6021 64 6041 6043
subst 6027 6028 5877 6038 6044
* 5726 216
+ 6024 6031
= 6046 6047
* 5704 8
* 5704 5
* 5704 1
+ 6050 6051
= 6049 6052
all 6053
spec 74 64 1072
spec 6054 51 6055
spec 6048 112 6056
subst 6020 6023 5877 6045 6057
refl 5887
law 6059
subst 6019 5885 5877 6058 6060
subst 5891 5892 5878 6017 6061
* 5874 1
+ 6031 6003
= 6063 6064
* 5778 1
+ 6051 59
= 6066 6067
all 6068
spec 80 64 1072
spec 6069 5869 6070
spec 6065 5871 6071
subst 5876 5887 5878 6062 6072
subst 5876 5878 5724 5884 6073
* 5870 283
* 5874 561
= 6076 6063
= 561 1
+ 112 51
spec 5465 51 5466
= 1 5240
= 5240 1
+ 112 0
s 6083
= 5247 193
add0 112
law 6086
refl 6084
law 6088
subst 6085 6083 112 6087 6089
addS 112 0
law 6091
subst 6082 6084 283 6090 6092
refl 6079
law 6094
subst 6081 6079 283 6093 6095
subst 6078 6079 5871 6080 6096
refl 6075
law 6098
subst 6077 283 5871 6097 6099
* 1 561
= 5717 6101
= 5716 1
+ 64 5705
+ 6104 17
+ 5726 5730
+ 6106 1
+ 5726 5759
= 6107 6108
spec 5862 5705 5863
spec 6109 17 6110
= 5716 2814
= 5715 1
* 1 5769
* 5 25
+ 5726 59
= 6115 6116
spec 73 5 5113
spec 6117 5704 6118
= 5715 59
= 5698 1
= 5698 42
= 5573 5565
spec 66 112 1072
spec 6123 17 6124
refl 445
law 6126
subst 6122 348 5704 6125 6127
subst 6121 5778 5769 5787 6128
refl 448
law 6130
subst 6120 445 5769 6129 6131
subst 6113 6114 6104 6119 6132
refl 449
law 6134
subst 6112 448 6104 6133 6135
subst 6103 6105 5870 6111 6136
refl 450
law 6138
subst 6102 449 5870 6137 6139
subst 5868 6075 5872 6100 6140
subst 5868 5872 5724 6074 6141
refl 451
law 6143
subst 5867 450 5724 6142 6144
subst 5720 5725 5714 5866 6145
subst 5719 451 5714 6146 6144
+ 5708 5769
+ 5705 6148
+ 5703 6149
+ 64 6150
+ 17 6151
+ 17 5729
+ 5733 6153
+ 5730 6154
+ 5728 6155
+ 5726 6156
+ 112 6157
= 6158 1
+ 17 6150
+ 64 6160
+ 112 6156
+ 5726 6162
= 6163 5745
= 6162 1
+ 17 6149
+ 5703 6166
+ 112 6155
+ 5728 6168
= 6169 5752
= 6168 1
+ 17 6148
+ 5705 6172
+ 112 6154
+ 5730 6174
= 6175 5759
= 6174 1
+ 5708 5770
+ 112 6153
+ 5733 6179
= 6180 5766
refl 6178
law 6182
subst 6181 5770 5710 5777 6183
+ 112 5766
+ 5733 113
= 6185 6186
spec 5774 5708 5775
spec 6187 5769 6188
subst 6177 6178 5711 6184 6189
refl 6173
law 6191
subst 6176 6172 5711 6190 6192
+ 112 5759
+ 5730 113
= 6194 6195
spec 5774 5705 5775
spec 6196 6148 6197
subst 6171 6173 5712 6193 6198
refl 6167
law 6200
subst 6170 6166 5712 6199 6201
+ 112 5752
+ 5728 113
= 6203 6204
spec 5774 5703 5775
spec 6205 6149 6206
subst 6165 6167 5713 6202 6207
refl 6161
law 6209
subst 6164 6160 5713 6208 6210
+ 112 5745
+ 5726 113
= 6212 6213
spec 5774 64 5775
spec 6214 6150 6215
subst 6159 6161 5714 6211 6216
= 5700 113
= 5699 1
* 1 112
+ 1 6220
+ 51 6221
* 6222 5769
* 5 127
+ 5 6224
+ 51 6225
* 6226 6153
= 6227 1
+ 5703 5896
+ 64 6229
+ 5769 6230
+ 5728 5898
+ 5726 6232
+ 6153 6233
= 6234 1
+ 5708 5704
+ 5705 6236
+ 5703 6237
+ 64 6238
+ 5 6239
+ 5733 5729
+ 5730 6241
+ 5728 6242
+ 5726 6243
+ 17 6244
= 6245 1
+ 5 6238
+ 64 6247
+ 17 6243
+ 5726 6249
= 6250 5745
= 6249 1
+ 5 6237
+ 5703 6253
+ 17 6242
+ 5728 6255
= 6256 5752
= 6255 1
+ 5 6236
+ 5705 6259
+ 17 6241
+ 5730 6261
= 6262 5759
+ 17 5766
+ 5733 25
= 6264 6265
spec 5318 5708 5319
spec 6266 5704 6267
refl 6260
law 6269
subst 6263 6259 6148 6268 6270
+ 17 5759
+ 5730 25
= 6272 6273
spec 5318 5705 5319
spec 6274 6236 6275
subst 6258 6260 6149 6271 6276
refl 6254
law 6278
subst 6257 6253 6149 6277 6279
+ 17 5752
+ 5728 25
= 6281 6282
spec 5318 5703 5319
spec 6283 6237 6284
subst 6252 6254 6150 6280 6285
refl 6248
law 6287
subst 6251 6247 6150 6286 6288
+ 17 5745
+ 5726 25
= 6290 6291
spec 5318 64 5319
spec 6292 6238 6293
subst 6246 6248 6151 6289 6294
+ 5704 6230
+ 5 6296
+ 5729 6233
+ 17 6298
= 6299 25
= 6298 1
+ 5704 6229
+ 64 6302
+ 5729 6232
+ 5726 6304
= 6305 5745
= 6304 1
+ 5704 5896
+ 5703 6308
+ 5729 5898
+ 5728 6310
= 6311 5752
= 6310 1
+ 5704 5708
+ 5705 6314
+ 5729 5733
+ 5730 6316
= 6317 5759
spec 5785 5708 5786
refl 6315
law 6320
subst 6318 6314 6236 6319 6321
+ 5729 5759
+ 5730 5783
= 6323 6324
+ 4887 8
+ 4887 1
+ 5 6327
= 6326 6328
all 6329
spec 34 5704 1072
spec 6330 5705 6331
spec 6325 5708 6332
subst 6313 6315 6237 6322 6333
refl 6309
law 6335
subst 6312 6308 6237 6334 6336
+ 5729 5752
+ 5728 5783
= 6338 6339
spec 6330 5703 6331
spec 6340 5896 6341
subst 6307 6309 6238 6337 6342
refl 6303
law 6344
subst 6306 6302 6238 6343 6345
+ 5729 5745
+ 5726 5783
= 6347 6348
spec 6330 64 6331
spec 6349 6229 6350
subst 6301 6303 6239 6346 6351
refl 6297
law 6353
subst 6300 6296 6239 6352 6354
+ 6153 1
+ 17 5783
= 6356 6357
spec 4965 5704 4966
spec 6358 6230 6359
subst 6235 6297 6240 6355 6360
subst 6235 6240 6151 6295 6361
* 51 5769
* 6221 5769
+ 6363 6364
* 51 6153
* 6225 6153
+ 6366 6367
= 6368 1
+ 5769 6364
+ 6153 6367
= 6371 6356
= 6367 1
+ 5703 5708
+ 6104 6374
+ 5728 5733
+ 6106 6376
= 6377 1
+ 5705 6374
+ 64 6379
+ 5730 6376
+ 5726 6381
= 6382 5745
+ 5730 5752
+ 5728 5759
= 6384 6385
+ 5826 1
+ 5 6387
= 5829 6388
all 6389
spec 34 5705 1072
spec 6390 5703 6391
spec 6386 5708 6392
refl 6380
law 6394
subst 6383 6379 6229 6393 6395
spec 6109 6374 6110
subst 6378 6380 6230 6396 6397
* 6220 5769
+ 6114 6399
* 5 6153
* 6224 6153
+ 6401 6402
= 6403 1
+ 6104 6399
+ 6106 6402
= 6406 6107
= 6402 1
* 6220 5
* 6220 5704
+ 6409 6410
* 6224 17
* 6224 5729
+ 6412 6413
= 6414 1
+ 5703 6410
+ 5728 6413
= 6417 5752
= 6413 1
* 112 5704
* 1 6420
* 127 5729
* 5 6422
= 6423 59
= 6422 1
* 348 112
* 5697 127
= 6427 5565
refl 6426
law 6429
subst 6428 348 5704 6125 6430
= 1 6427
* 5697 1
* 127 238
= 6433 6434
all 5587
spec 86 112 1072
spec 6436 17 6437
spec 6435 112 6438
subst 6432 6426 6420 6439 6430
subst 6425 6426 5952 6431 6440
subst 6425 5952 5707 5966 6441
refl 6421
law 6443
subst 6424 6420 5707 6442 6444
* 6224 1
* 5 5573
= 6446 6447
spec 85 112 5570
spec 6448 5704 6449
subst 6419 6421 5708 6445 6450
refl 6416
law 6452
subst 6418 6410 5708 6451 6453
+ 1 6413
= 6414 6455
= 6412 1
* 1 148
* 5 146
= 6459 59
spec 6123 5 6124
refl 6458
law 6462
subst 6460 148 5702 6461 6463
spec 6448 5 6449
subst 6457 6458 5703 6464 6465
refl 6411
law 6467
subst 6456 6409 5703 6466 6468
subst 6415 6416 6374 6454 6469
* 6224 25
+ 6412 6446
= 6471 6472
* 17 364
* 6474 8
* 6474 5
* 6474 1
+ 6476 6477
= 6475 6478
all 6479
spec 74 6220 1072
spec 6480 5 6481
spec 6473 5704 6482
subst 6408 6411 6374 6470 6483
refl 6405
law 6485
subst 6407 6399 6374 6484 6486
+ 1 6402
= 6403 6488
refl 6400
law 6490
subst 6489 6114 6104 6119 6491
subst 6404 6405 6375 6487 6492
* 6225 1
+ 59 6446
= 6494 6495
spec 79 6220 5139
spec 6496 5769 6497
subst 6373 6400 6375 6493 6498
subst 6373 6375 6230 6398 6499
refl 6370
law 6501
subst 6372 6364 6230 6500 6502
+ 1 6367
= 6368 6504
= 6366 1
* 51 5704
+ 5535 6507
* 51 5729
+ 4584 6509
= 6510 1
+ 5 6507
+ 17 6509
= 6513 25
spec 56 5704 1072
refl 6512
law 6516
subst 6514 6507 5704 6515 6517
+ 1 6509
= 6510 6519
spec 56 5 1072
refl 6508
law 6522
subst 6520 5535 5 6521 6523
subst 6511 6512 5769 6518 6524
* 51 25
+ 4584 55
= 6526 6527
* 51 8
+ 5535 55
= 6529 6530
all 6531
spec 74 51 1072
spec 6532 5 6533
spec 6528 5704 6534
subst 6506 6508 5769 6525 6535
refl 6365
law 6537
subst 6505 6363 5769 6536 6538
subst 6369 6370 6231 6503 6539
* 6226 1
+ 55 6494
= 6541 6542
spec 5231 6221 5232
spec 6543 5769 6544
subst 6228 6365 6231 6540 6545
subst 6228 6231 6151 6362 6546
* 6222 445
* 6226 5698
= 6549 6541
refl 6548
law 6551
subst 6550 445 5769 6129 6552
* 1 5698
= 5699 6554
= 666 1
+ 6221 51
+ 6225 51
= 6558 1
+ 51 6220
+ 1 6560
+ 5 216
+ 51 8
= 6562 6563
spec 34 1 1072
spec 33 51 6565
spec 6564 6220 6566
+ 6220 51
+ 1 6568
+ 6224 51
+ 5 6570
= 6571 8
+ 6224 1
+ 1 6224
= 6573 6574
spec 15 6220 1072
spec 6575 51 6576
refl 6569
law 6578
subst 6572 6568 6560 6577 6579
+ 6225 1
+ 5 6573
= 6581 6582
spec 22 6220 5008
spec 6583 51 6584
subst 6559 6569 6561 6580 6585
subst 6559 6561 6222 6567 6586
s 6221
= 1 6558
+ 6221 0
s 6590
+ 6225 0
s 6592
= 6593 193
add0 6221
law 6595
refl 6591
law 6597
subst 6594 6590 6221 6596 6598
addS 6221 0
law 6600
subst 6559 6591 6588 6599 6601
refl 6557
law 6603
subst 6589 6557 6588 6602 6604
= 666 193
= 568 1
* 5871 1
* 5208 5
= 6609 1
+ 55 238
+ 5535 5927
= 6612 1
+ 1 238
+ 5 5927
= 6615 8
spec 6123 1 6124
refl 6614
law 6618
subst 6616 238 6220 6617 6619
+ 1 5927
= 6612 6621
refl 6611
law 6623
subst 6622 55 1 5632 6624
subst 6613 6614 6221 6620 6625
* 5208 1
+ 55 5573
= 6627 6628
spec 5231 112 5232
spec 6629 1 6630
subst 6610 6611 6221 6626 6631
= 568 64
refl 288
law 6634
subst 6633 283 5871 6097 6635
subst 6607 6608 6221 6632 6636
refl 444
law 6638
subst 6606 288 6221 6637 6639
subst 6556 6588 6557 6605 6640
subst 6556 6557 6222 6587 6641
refl 446
law 6643
subst 6555 444 6222 6642 6644
subst 6219 6548 6223 6553 6645
subst 6219 6223 6151 6547 6646
refl 447
law 6648
subst 6218 446 6151 6647 6649
subst 5701 6152 5714 6217 6650
subst 5701 5714 451 6147 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 456 5696 6656
intro 6657
imp 423 4402
all 6659
imp 6660 89
all 6661
imp 6662 89
imp 204 6663
all 6664
spec 6664 1 1072
spec 92 1 1072
mp 92 6666 6667
intro 6668
imp 287 4402
all 6670
imp 6671 89
all 6672
imp 6673 89
imp 379 6674
imp 6664 6675
all 6676
imp 1295 434
all 6678
imp 6679 89
all 6680
imp 6681 89
imp 97 6682
ind 6664
* 6 112
s 6685
* 6686 1
* 303 0
s 6688
= 6687 6689
imp 6690 89
all 6691
imp 6692 89
imp 1295 6693
all 6694
spec 6680 0 1072
spec 181 1 1072
imp 97 186
imp 1332 6698
spec 1443 0 1444
spec 6699 1 6700
mp 1295 6701 1072
spec 97 1 1072
mp 97 6702 6703
mp 180 6697 6704
intro 6705
dne 6706
intro 6707
gen 6708
mp 6695 6696 6709
intro 6710
intro 6711
mp 6683 6684 6712
spec 3578 5 3579
mp 102 6714 3581
mp 379 6715 1072
mp 204 1072 6716
* 3091 17
s 6718
= 4412 6719
imp 6720 89
all 6721
imp 6722 89
imp 1522 6723
all 6724
imp 6725 89
all 6726
imp 6727 89
* 384 5
= 6729 4627
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
= 113 112
imp 6736 89
all 6737
imp 6738 89
* 514 5
= 6740 4638
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 4393 6747
imp 4565 6748
imp 3089 6749
imp 3082 6750
imp 2698 3139
imp 229 6752
all 6753
* 685 5
s 4663
= 6755 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 379 6763
imp 3220 6764
imp 6754 6765
imp 3135 6766
all 6767
= 216 519
imp 6769 89
all 6770
imp 6771 89
= 59 690
imp 6773 89
all 6774
imp 6775 89
imp 363 6776
imp 229 6777
all 6778
* 718 5
* 855 1
s 6781
= 6780 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 379 6789
imp 375 6790
imp 6779 6791
imp 6772 6792
all 6793
all 6794
spec 400 112 1072
spec 6795 17 6796
spec 6768 17 6797
spec 6751 5 6798
mp 359 6799 1072
mp 371 6800 1072
spec 92 17 1072
mp 6739 6801 6802
mp 740 6803 1072
= 7 563
imp 6805 89
all 6806
imp 6807 89
* 4768 17
s 6809
= 4800 6810
imp 6811 89
all 6812
imp 6813 89
imp 6808 6814
all 6815
imp 6816 89
all 6817
imp 6818 89
= 7 1454
imp 6820 89
all 6821
imp 6822 89
* 3347 1
* 3378 17
s 6825
= 6824 6826
imp 6827 89
all 6828
imp 6829 89
imp 6823 6830
all 6831
imp 6832 89
all 6833
imp 6834 89
* 127 6810
+ 6836 17
* 4768 6837
s 6838
= 4800 6839
imp 6840 89
all 6841
imp 6842 89
imp 6808 6843
all 6844
* 17 4627
+ 6846 1
spec 6833 6847 1072
* 718 1
= 6849 5
imp 6850 89
all 6851
imp 6852 89
s 4877
* 4461 6854
* 112 6854
+ 6856 5
* 3091 6857
s 6858
= 1 6839
* 4768 1
s 6861
* 127 6862
+ 6863 1
* 4768 6864
s 6865
* 4770 6862
= 6866 6867
* 3378 1
s 6869
* 5 6870
+ 6871 1
* 3378 6872
s 6873
* 3378 5
s 6875
* 6876 6870
= 6874 6877
all 6878
spec 411 3091 1072
spec 6879 112 6880
spec 6868 5 6881
refl 6859
law 6883
subst 6860 6859 6855 6882 6884
* 4770 6810
= 4800 6886
imp 6887 89
all 6888
imp 6889 89
* 3378 364
s 6891
= 6849 6892
imp 6893 89
all 6894
imp 6895 89
* 6892 5
= 6849 6897
imp 6898 89
all 6899
imp 6900 89
imp 6896 6901
= 4720 17
imp 6903 89
all 6904
imp 6905 89
= 4720 69
imp 6907 89
all 6908
imp 6909 89
imp 6906 6910
all 6911
* 193 512
s 6913
spec 249 6914 1072
spec 6912 4461 6915
spec 6902 6854 6916
= 7 364
imp 6918 89
all 6919
imp 6920 89
= 6824 6892
imp 6922 89
all 6923
imp 6924 89
imp 4797 6925
spec 6926 1 1072
spec 209 127 4345
spec 252 1 1072
spec 251 127 6929
mp 6808 6930 1072
mp 2534 6928 6931
mp 1313 6932 1072
mp 6921 6927 6933
mp 4804 6917 6934
mp 6890 1072 6935
intro 6936
* 3378 112
s 6938
* 6892 6939
= 6824 6940
imp 6941 89
all 6942
imp 6943 89
subst 842 1 127 1072 1236
* 1454 690
s 6946
* 6947 1
= 6948 5
imp 6949 89
all 6950
imp 6951 89
* 6854 4461
= 1 6886
* 4770 1
* 1 4770
= 6955 6956
spec 66 4461 1072
spec 6957 6854 6958
refl 6855
law 6960
subst 6954 6855 6953 6959 6961
* 2348 1
= 6963 6810
imp 6964 89
all 6965
imp 6966 89
= 6948 6939
imp 6968 89
all 6969
imp 6970 89
* 6939 5
= 6948 6972
imp 6973 89
all 6974
imp 6975 89
imp 6971 6976
* 1468 723
s 6978
* 6979 1
= 6980 17
imp 6981 89
all 6982
imp 6983 89
= 6980 69
imp 6985 89
all 6986
imp 6987 89
imp 6984 6988
all 6989
spec 249 2319 1072
spec 6990 6854 6991
spec 6977 4461 6992
* 2319 17
= 6994 6854
spec 6965 17 1072
mp 6995 6996 1072
intro 6997
mp 6967 6993 6998
subst 6952 6953 6855 6962 6999
subst 6944 127 1 6945 7000
mp 6890 1072 7001
intro 7002
mp 1313 6937 7003
intro 7004
dne 7005
subst 6853 6855 6859 6885 7006
intro 7007
gen 7008
mp 6845 6848 7009
intro 7010
mp 6835 1072 7011
intro 7012
gen 7013
mp 6732 1072 7014
intro 7015
dne 7016
mp 6819 1072 7017
intro 7018
gen 7019
mp 6735 6804 7020
intro 7021
dne 7022
mp 6728 1072 7023
intro 7024
gen 7025
mp 6662 6717 7026
intro 7027
dne 7028
intro 7029
intro 7030
gen 7031
mp 6677 6713 7032
mp 6665 6669 7033
intro 7034
intro 7035
gen 7036
gen 7037
mp 443 6658 7038
intro 7039
s 148
* 17 7041
+ 7042 5
* 112 7043
s 7044
= 7045 1
* 17 17
* 5 7047
* 1 7048
* 1 17
+ 7050 5726
+ 7049 7051
+ 51 7052
s 348
* 7054 7041
= 1 7055
= 7055 1
+ 51 5726
+ 51 7050
* 7058 7059
+ 51 5704
+ 51 5702
* 7061 7062
= 7063 1
+ 7049 5726
+ 7059 7065
* 5 5707
+ 7067 5704
+ 7062 7068
= 7069 1
+ 7050 7065
+ 51 7071
+ 5702 7068
+ 51 7073
= 7074 216
+ 7067 1
+ 5702 7076
+ 5702 1
+ 7067 7078
= 7077 7079
+ 5727 8
+ 5727 1
+ 5 7082
= 7081 7083
all 7084
spec 34 7050 1072
spec 7085 7049 7086
spec 7080 5726 7087
refl 7072
law 7089
subst 7075 7071 7052 7088 7090
+ 7062 1
+ 51 7078
= 7092 7093
+ 5227 1
= 7095 6563
all 7096
spec 23 51 1072
spec 7097 7050 7098
spec 7094 7065 7099
subst 7070 7072 7053 7091 7100
* 51 7059
* 5726 7059
+ 7102 7103
* 51 7062
* 5704 7062
+ 7105 7106
= 7107 1
+ 7059 7103
+ 7062 7106
= 7110 7092
= 7106 1
+ 5726 7049
+ 5704 1
+ 1 5704
= 7114 7115
spec 15 5726 1072
spec 7116 7049 7117
* 5726 7050
+ 6024 7119
* 5704 51
* 5704 5702
+ 7121 7122
= 7123 1
+ 5726 7119
+ 5704 7122
= 7126 7114
= 7122 1
* 1 7047
* 5 7129
* 5 5706
* 17 7131
= 7132 1
* 64 7047
spec 6033 7047 6034
* 59 7047
* 69 5706
* 1 5706
= 7137 7138
= 70 7050
spec 66 5 1072
spec 7140 1 7141
refl 7136
law 7143
subst 7139 59 64 7142 7144
= 1 7137
* 148 1
* 112 59
= 7147 7148
all 7149
spec 86 5 1072
spec 7150 1 7151
spec 84 7047 7152
subst 7146 7136 7130 7153 7144
subst 7133 7136 7134 7145 7154
subst 7133 7134 7049 7135 7155
* 17 7050
* 5 7157
* 112 5702
* 17 7159
= 7160 70
= 7159 1
* 7050 17
* 5702 1
* 5 238
= 7164 7165
spec 85 17 5570
spec 7166 17 7167
* 70 17
* 148 112
= 7170 6220
= 238 6220
spec 66 17 1072
spec 7172 1 7173
refl 7169
law 7175
subst 7171 70 7050 7174 7176
= 1 7170
spec 5963 1 5964
spec 7149 17 7179
subst 7178 7169 7157 7180 7176
subst 7162 7169 7163 7177 7181
subst 7162 7163 7129 7168 7182
refl 7158
law 7184
subst 7161 7157 7129 7183 7185
* 17 238
= 6051 7187
spec 7150 17 7151
spec 7188 7050 7189
subst 7128 7158 7130 7186 7190
subst 7128 7130 7049 7156 7191
refl 7125
law 7193
subst 7127 7119 7049 7192 7194
+ 1 7122
= 7123 7196
spec 53 5726 1072
refl 7120
law 7199
subst 7197 6024 5726 7198 7200
subst 7124 7125 7113 7195 7201
* 5704 216
+ 7121 6051
= 7203 7204
* 5729 8
* 5729 5
+ 7207 5957
= 7206 7208
all 7209
spec 74 5726 1072
spec 7210 51 7211
spec 7205 7050 7212
subst 7112 7120 7113 7202 7213
subst 7112 7113 7065 7118 7214
refl 7109
law 7216
subst 7111 7103 7065 7215 7217
+ 1 7106
= 7107 7219
= 7105 1
* 51 51
* 51 7050
+ 7222 7223
* 51 5702
+ 7222 7225
= 7226 1
+ 51 7223
+ 51 7225
= 7229 216
spec 56 7050 1072
refl 7228
law 7232
subst 7230 7223 7050 7231 7233
+ 1 7225
= 7226 7235
spec 56 51 1072
refl 7224
law 7238
subst 7236 7222 51 7237 7239
subst 7227 7228 7059 7234 7240
* 51 216
+ 7222 55
= 7242 7243
spec 6532 51 6533
spec 7244 7050 7245
subst 7221 7224 7059 7241 7246
refl 7104
law 7248
subst 7220 7102 7059 7247 7249
subst 7108 7109 7066 7218 7250
* 7061 1
+ 55 6051
= 7252 7253
spec 5231 5726 5232
spec 7254 7059 7255
subst 7064 7104 7066 7251 7256
subst 7064 7066 7053 7101 7257
* 7058 402
* 7061 7041
= 7260 7252
= 7041 1
+ 7050 51
+ 1 5702
= 7078 7264
spec 15 7050 1072
spec 7265 51 7266
s 7050
+ 5702 51
= 1 7269
= 7269 1
+ 7050 0
s 7272
+ 5702 0
s 7274
= 7275 193
add0 7050
law 7277
refl 7273
law 7279
subst 7276 7272 7050 7278 7280
addS 7050 0
law 7282
subst 7271 7273 7268 7281 7283
refl 7263
law 7285
subst 7270 7263 7268 7284 7286
= 7041 193
refl 402
law 7289
subst 7288 70 7050 7174 7290
subst 7262 7268 7263 7287 7291
subst 7262 7263 7059 7267 7292
refl 7259
law 7294
subst 7261 402 7059 7293 7295
* 1 7041
= 7055 7297
= 7054 1
+ 5726 51
spec 7116 51 7117
s 5726
+ 5704 51
= 1 7303
= 7303 1
+ 5726 0
s 7306
+ 5704 0
s 7308
= 7309 193
add0 5726
law 7311
refl 7307
law 7313
subst 7310 7306 5726 7312 7314
addS 5726 0
law 7316
subst 7305 7307 7302 7315 7317
refl 7300
law 7319
subst 7304 7300 7302 7318 7320
= 7054 193
spec 7172 5 7173
refl 407
law 7324
subst 7322 69 5726 7323 7325
subst 7299 7302 7300 7321 7326
subst 7299 7300 7058 7301 7327
refl 408
law 7329
subst 7298 407 7058 7328 7330
subst 7057 7259 7060 7296 7331
subst 7057 7060 7053 7258 7332
subst 7056 408 7053 7333 7330
+ 7052 51
+ 5702 5704
+ 7067 7336
+ 7337 51
= 7338 1
+ 51 7051
+ 7049 7340
+ 7067 216
+ 51 7076
= 7342 7343
* 17 5732
+ 7345 8
+ 7345 1
+ 5 7347
= 7346 7348
all 7349
spec 34 7049 1072
spec 7350 51 7351
spec 7344 7051 7352
+ 7051 51
+ 7049 7354
+ 7336 51
+ 7067 7356
= 7357 7076
= 7356 1
+ 7050 7058
+ 5702 216
= 7361 7093
spec 7085 51 7086
spec 7362 5726 7363
+ 7050 7300
+ 5702 7303
= 7366 7078
refl 7365
law 7368
subst 7367 7300 7058 7301 7369
+ 7336 1
+ 5702 7114
= 7371 7372
+ 5727 5
+ 7374 1
= 7375 7081
all 7376
spec 23 7050 1072
spec 7377 5726 7378
spec 7373 51 7379
subst 7359 7365 7360 7370 7380
subst 7359 7360 7340 7364 7381
refl 7355
law 7383
subst 7358 7354 7340 7382 7384
+ 7337 1
+ 7067 7371
= 7386 7387
+ 7345 5
+ 7389 1
= 7390 7346
all 7391
spec 23 7049 1072
spec 7392 7051 7393
spec 7388 51 7394
subst 7339 7355 7341 7385 7395
subst 7339 7341 7053 7353 7396
s 7052
= 1 7338
+ 7052 0
s 7400
+ 7337 0
s 7402
= 7403 193
add0 7052
law 7405
refl 7401
law 7407
subst 7404 7400 7052 7406 7408
addS 7052 0
law 7410
subst 7339 7401 7398 7409 7411
refl 7335
law 7413
subst 7399 7335 7398 7412 7414
= 7045 193
= 7044 1
* 1 5726
+ 7418 5
+ 1 7419
* 17 7420
* 5 5704
+ 7422 17
+ 5 7423
* 112 7424
= 7425 1
* 17 7419
+ 70 7427
* 112 7423
+ 148 7429
= 7430 1
+ 7050 7427
+ 5702 7429
= 7433 7078
= 7429 1
* 17 7418
+ 7436 69
* 112 7422
+ 7438 348
= 7439 1
+ 7049 69
+ 7067 348
= 7442 7076
refl 7441
law 7444
subst 7443 69 5726 7323 7445
+ 1 348
= 7439 7447
= 7438 1
* 17 5726
* 1 7450
* 5 6420
= 7452 59
= 6420 1
* 5726 17
spec 7188 17 7189
* 69 17
= 6426 6220
refl 7457
law 7459
subst 7458 69 5726 7323 7460
= 1 6426
* 348 1
* 112 70
= 7463 7464
spec 5963 5 5964
spec 7465 17 7466
subst 7462 7457 7450 7467 7460
subst 7454 7457 7455 7461 7468
subst 7454 7455 7048 7456 7469
refl 7451
law 7471
subst 7453 7450 7048 7470 7472
* 7050 5726
spec 7166 5726 7167
* 70 5726
* 148 5704
= 7477 5705
refl 7476
law 7479
subst 7478 70 7050 7174 7480
= 1 7477
spec 7149 5726 7179
subst 7482 7476 7436 7483 7480
subst 7449 7476 7474 7481 7484
subst 7449 7474 7451 7475 7485
subst 7449 7451 7049 7473 7486
refl 7437
law 7488
subst 7448 7436 7049 7487 7489
subst 7440 7441 7065 7446 7490
+ 7422 1
* 112 7492
+ 7438 238
= 7493 7494
spec 5930 7418 5931
spec 7495 5 7496
subst 7435 7437 7065 7491 7497
refl 7432
law 7499
subst 7434 7427 7065 7498 7500
+ 1 7429
= 7430 7502
refl 7428
law 7504
subst 7503 70 7050 7174 7505
subst 7431 7432 7071 7501 7506
spec 5930 1 5931
spec 5075 7419 7508
subst 7426 7428 7071 7507 7509
subst 7426 7071 7052 7088 7510
= 7044 238
= 7043 1
+ 7419 1
+ 7423 5
= 7515 1
+ 7418 13
+ 7422 8
+ 5 7492
= 7518 7519
* 17 5729
+ 7521 8
+ 7521 1
+ 5 7523
= 7522 7524
all 7525
spec 34 7418 1072
spec 7526 1 7527
spec 7520 5 7528
+ 7418 8
+ 7422 18
= 7531 7492
refl 7530
law 7533
subst 7532 8 13 5276 7534
+ 7423 1
+ 7422 25
= 7536 7537
+ 7521 5
+ 7539 1
= 7540 7522
all 7541
spec 23 7418 1072
spec 7542 5 7543
spec 7538 1 7544
subst 7516 7530 7517 7535 7545
subst 7516 7517 7420 7529 7546
= 7043 13
= 7042 1
* 5 7059
* 17 7062
= 7551 1
+ 5 7418
spec 4371 7418 4372
* 5 7050
+ 5059 7555
* 17 5702
+ 5062 7557
= 7558 1
+ 5 7555
+ 17 7557
= 7561 25
= 7557 1
* 64 17
spec 6033 17 6034
* 59 17
* 69 112
= 7567 6220
refl 7566
law 7569
subst 7568 59 64 7142 7570
= 1 7567
spec 84 17 7152
subst 7572 7566 7555 7573 7570
subst 7563 7566 7564 7571 7574
subst 7563 7564 7418 7565 7575
refl 7560
law 7577
subst 7562 7555 7418 7576 7578
+ 1 7557
= 7558 7580
refl 7556
law 7582
subst 7581 5059 5 5085 7583
subst 7559 7560 7553 7579 7584
spec 5092 7050 5093
subst 7552 7556 7553 7585 7586
subst 7552 7553 7419 7554 7587
= 7042 70
refl 403
law 7590
subst 7589 402 7059 7293 7591
subst 7549 7550 7419 7588 7592
refl 404
law 7594
subst 7548 403 7419 7593 7595
subst 7513 7514 7420 7547 7596
refl 405
law 7598
subst 7512 404 7420 7597 7599
subst 7417 7421 7052 7511 7600
refl 406
law 7602
subst 7416 405 7052 7601 7603
subst 7046 7398 7335 7415 7604
subst 7046 7335 7053 7397 7605
subst 7046 7053 408 7334 7606
gen 7607
gen 7608
gen 7609
mp 412 7040 7610
intro 7611
* 1297 5
* 2319 1
s 7614
= 7613 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
= 58 364
imp 7623 89
all 7624
spec 3088 193 1072
spec 220 1 1072
mp 220 7626 7627
= 113 127
imp 7629 89
all 7630
imp 7631 89
imp 635 186
imp 2989 7633
spec 1443 17 1444
spec 7634 112 7635
+ 193 5
= 7637 17
spec 421 5 1072
+ 6 17
= 7640 1
+ 51 13
+ 168 5
= 1 7643
= 7643 1
+ 51 17
+ 7646 5
= 7647 1
+ 51 18
= 7649 216
refl 6563
law 7651
subst 7650 8 13 5276 7652
+ 7646 1
+ 51 25
= 7654 7655
spec 7097 5 7098
spec 7656 1 7657
subst 7648 6563 7642 7653 7658
= 7643 13
= 168 1
+ 5 51
spec 4371 51 4372
+ 17 51
= 1 7664
= 7664 1
+ 5 0
s 7667
+ 17 0
s 7669
= 7670 193
add0 5
law 7672
refl 7668
law 7674
subst 7671 7667 5 7673 7675
addS 5 0
law 7677
subst 7666 7668 6 7676 7678
refl 7662
law 7680
subst 7665 7662 6 7679 7681
subst 7661 7662 5227 7663 7682
refl 7
law 7684
subst 7660 6 5227 7683 7685
subst 7645 7095 7642 7659 7686
subst 7644 7 7642 7687 7685
+ 216 5
spec 7097 1 7098
spec 7096 5 7690
= 7640 42
= 6 1
+ 1 51
spec 15 1 1072
spec 14 51 7695
= 1 7662
= 7662 1
+ 1 0
s 7699
= 7668 193
add0 1
law 7702
refl 7700
law 7704
subst 7701 7699 1 7703 7705
addS 1 0
law 7707
subst 7698 7700 193 7706 7708
refl 7694
law 7710
subst 7697 7694 193 7709 7711
subst 7693 7694 216 7696 7712
refl 7637
law 7714
subst 7692 193 216 7713 7715
subst 7641 7689 7642 7691 7716
subst 7641 7642 7 7688 7717
subst 7641 7 17 1072 7718
mp 7638 7639 7719
intro 7720
mp 423 7636 7721
mp 7632 7722 1072
mp 4393 7628 7723
* 3242 5
s 6963
= 7725 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
* 1297 1
* 1296 1296
* 1296 7735
s 7736
= 7734 7737
imp 7738 89
all 7739
= 216 1296
imp 7741 89
all 7742
imp 7743 89
spec 346 380 1072
= 216 568
imp 7746 89
all 7747
imp 7748 89
imp 229 7749
imp 4573 7750
spec 236 168 1072
spec 7751 364 7752
mp 4569 7753 4605
mp 3135 7754 1072
mp 7744 7745 7755
* 1494 5
s 6948
= 7757 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
* 561 17
* 561 3241
* 7766 7767
+ 7768 5
* 3242 7769
= 7770 7726
imp 7771 89
all 7772
imp 7773 89
* 283 5
* 283 1296
* 7775 7776
+ 7777 1
spec 7763 7778 1072
* 1297 7778
* 2319 7777
s 7781
= 7780 7782
spec 7772 7777 1072
= 7770 1
* 1297 7777
+ 7786 7734
* 3242 7768
+ 7788 7725
= 7789 1
+ 7786 7737
* 3241 3241
* 3241 7792
s 7793
+ 7788 7794
= 7795 1
* 513 7777
s 7797
+ 7786 7798
* 758 7768
s 7800
+ 7788 7801
= 7802 1
+ 1297 513
* 7804 7777
s 7805
+ 3242 758
* 7807 7768
s 7808
* 1 7768
s 7810
= 7809 7811
= 1 2348
= 2348 1
+ 283 168
* 7815 512
s 7816
+ 561 283
* 7818 519
s 7819
= 7820 1
+ 1296 513
s 7822
= 1 7807
+ 3242 1
+ 3241 1
s 7826
= 7825 7827
spec 11 1296 1072
spec 7828 513 7829
refl 7804
law 7831
subst 7824 7804 7823 7830 7832
= 7820 193
* 7818 1
+ 571 288
= 7835 7836
+ 563 5
* 7838 1
+ 3807 59
= 7839 7840
all 7841
spec 80 283 1072
spec 7842 168 7843
spec 7837 512 7844
refl 7817
law 7846
subst 7834 7816 7822 7845 7847
subst 7821 7823 7804 7833 7848
* 1 519
s 7850
= 2348 7851
+ 283 17
s 7853
= 1 7818
addS 283 17
law 7856
refl 7815
law 7858
subst 7855 7815 7854 7857 7859
= 563 193
+ 561 112
= 1 7862
refl 7853
law 7864
subst 7863 7853 127 1072 7865
refl 561
law 7867
subst 7861 127 7853 7866 7868
subst 5239 7854 7815 7860 7869
refl 2319
law 7871
subst 7852 561 7815 7870 7872
subst 7814 7817 7804 7849 7873
subst 7813 2319 7804 7874 7872
refl 7806
law 7876
subst 7812 7804 2319 7875 7877
+ 7786 7797
s 7879
+ 7788 7800
s 7881
= 7882 193
= 1 7808
* 7807 1
* 3242 1
* 758 1
+ 7886 7887
= 7885 7888
+ 1494 5
* 7890 1
* 1494 1
+ 7892 59
= 7891 7893
all 7894
spec 80 1297 1072
spec 7895 513 7896
spec 7889 7777 7897
refl 7805
law 7899
subst 7884 7805 7879 7898 7900
refl 7880
law 7902
subst 7883 7879 7805 7901 7903
addS 7786 7797
law 7905
subst 7803 7880 7806 7904 7906
subst 7803 7806 7782 7878 7907
+ 7788 193
= 7795 7909
= 1 7800
= 7800 1
* 168 7775
* 512 7776
* 7913 7914
* 519 7767
* 1 7916
= 7917 7793
* 283 7766
= 1 7919
= 7919 1
* 168 5
* 283 7922
* 283 17
* 561 7924
= 7925 571
refl 7923
law 7927
subst 7926 7922 512 1072 7928
+ 7422 5702
+ 5726 7930
+ 5 7931
= 1 7925
= 7925 1
+ 5 5726
* 5871 7935
* 5208 5709
= 7937 1
+ 7935 7930
+ 5709 1
+ 17 7114
= 7940 7941
spec 4965 5726 4966
spec 7942 7930 7943
* 51 7935
* 112 7935
+ 7945 7946
* 51 5709
* 127 5709
+ 7948 7949
= 7950 1
+ 7935 7946
+ 5709 7949
= 7953 7940
= 7949 1
+ 5702 7422
+ 1 5727
= 7082 7957
spec 15 5702 1072
spec 7958 7422 7959
* 112 5726
+ 148 7961
* 127 5704
+ 146 7963
= 7964 1
+ 5702 7961
+ 5727 7963
= 7967 7082
= 7963 1
* 5 348
* 17 5697
= 7971 70
refl 7970
law 7973
subst 7972 348 5704 6125 7974
* 5702 17
* 5727 1
* 17 5573
= 7977 7978
spec 7150 112 7151
spec 7979 17 7980
* 148 17
* 146 112
= 7983 6220
refl 7982
law 7985
subst 7984 148 5702 6461 7986
= 1 7983
* 146 1
* 127 70
= 7989 7990
spec 6436 5 6437
spec 7991 17 7992
subst 7988 7982 7961 7993 7986
subst 7969 7982 7976 7987 7994
subst 7969 7976 7970 7981 7995
subst 7969 7970 7422 7975 7996
refl 7966
law 7998
subst 7968 7961 7422 7997 7999
+ 1 7963
= 7964 8001
refl 7962
law 8003
subst 8002 148 5702 6461 8004
subst 7965 7966 7956 8000 8005
* 127 25
+ 146 5573
= 8007 8008
* 364 8
+ 5575 5224
= 8010 8011
all 8012
spec 74 112 1072
spec 8013 5 8014
spec 8009 5726 8015
subst 7955 7962 7956 8006 8016
subst 7955 7956 7930 7960 8017
refl 7952
law 8019
subst 7954 7946 7930 8018 8020
+ 1 7949
= 7950 8022
= 7948 1
* 51 5726
+ 5535 8025
+ 4584 6507
= 8027 1
+ 5 8025
+ 17 6507
= 8030 25
spec 56 5726 1072
refl 8029
law 8033
subst 8031 8025 5726 8032 8034
+ 1 6507
= 8027 8036
refl 8026
law 8038
subst 8037 5535 5 6521 8039
subst 8028 8029 7935 8035 8040
spec 6528 5726 6534
subst 8024 8026 7935 8041 8042
refl 7947
law 8044
subst 8023 7945 7935 8043 8045
subst 7951 7952 7939 8021 8046
spec 6629 7935 6630
subst 7938 7947 7939 8047 8048
subst 7938 7939 7932 7944 8049
* 5871 7922
* 5208 7924
= 8052 6627
= 7924 1
* 7646 5
* 5871 17
= 8056 1
+ 5535 69
+ 4584 348
= 8059 1
+ 5 69
+ 17 348
= 8062 25
refl 8061
law 8064
subst 8063 69 5726 7323 8065
= 8059 7447
refl 8058
law 8068
subst 8067 5535 5 6521 8069
subst 8060 8061 7935 8066 8070
= 6608 6611
spec 5231 17 5232
spec 8072 5 8073
subst 8057 8058 7935 8071 8074
= 7924 7050
= 283 1
spec 2815 51 2816
= 1 6079
= 6079 1
= 6084 193
add0 17
law 8082
refl 7670
law 8084
subst 8081 7669 17 8083 8085
addS 17 0
law 8087
subst 8080 7670 168 8086 8088
refl 7664
law 8090
subst 8079 7664 168 8089 8091
subst 8077 7664 7646 8078 8092
refl 7922
law 8094
subst 8076 168 7646 8093 8095
subst 8054 8055 7935 8075 8096
refl 8051
law 8098
subst 8053 7922 7935 8097 8099
* 1 7924
= 7925 8101
subst 8102 283 5871 6097 7928
subst 7934 8051 7936 8100 8103
subst 7934 7936 7932 8050 8104
subst 7933 7923 7932 8105 7928
+ 5 5702
* 7646 8107
+ 17 5727
* 5871 8109
= 8110 1
+ 5726 7422
+ 8107 8112
+ 5704 7521
+ 8109 8114
= 8115 1
+ 5702 8112
+ 5 8117
+ 5727 8114
+ 17 8119
= 8120 25
= 8119 1
+ 5726 7956
+ 5727 7521
+ 5704 8124
= 8125 7114
refl 8123
law 8127
subst 8126 7956 7930 7960 8128
+ 5727 7114
+ 5704 7082
= 8130 8131
+ 5842 8
+ 5842 1
+ 5 8134
= 8133 8135
all 8136
spec 34 5702 1072
spec 8137 5726 8138
spec 8132 7422 8139
subst 8122 8123 7931 8129 8140
refl 8118
law 8142
subst 8121 8117 7931 8141 8143
+ 8109 1
+ 17 7082
= 8145 8146
spec 4965 5702 4966
spec 8147 8112 8148
subst 8116 8118 7932 8144 8149
* 51 8107
* 17 8107
+ 8151 8152
* 51 8109
* 112 8109
+ 8154 8155
= 8156 1
+ 8107 8152
+ 8109 8155
= 8159 8145
= 8155 1
+ 69 7557
* 112 5727
+ 348 8163
= 8164 1
+ 5726 7557
+ 5704 8163
= 8167 7114
= 8163 1
* 5726 112
spec 7188 112 7189
* 348 127
= 8172 5565
refl 7567
law 8174
subst 8173 69 5726 7323 8175
= 1 8172
spec 7465 112 7466
subst 8177 7567 7557 8178 8175
subst 8169 7567 8170 8176 8179
subst 8169 8170 7422 8171 8180
refl 8166
law 8182
subst 8168 7557 7422 8181 8183
+ 1 8163
= 8164 8185
refl 8162
law 8187
subst 8186 69 5726 7323 8188
subst 8165 8166 8112 8184 8189
* 112 25
+ 348 238
= 8191 8192
spec 5930 5 5931
spec 8193 5702 8194
subst 8161 8162 8112 8190 8195
refl 8158
law 8197
subst 8160 8152 8112 8196 8198
+ 1 8155
= 8156 8200
= 8154 1
+ 5535 7225
* 51 5727
+ 4584 8204
= 8205 1
+ 5 7225
+ 17 8204
= 8208 25
spec 56 5702 1072
refl 8207
law 8211
subst 8209 7225 5702 8210 8212
+ 1 8204
= 8205 8214
refl 8203
law 8216
subst 8215 5535 5 6521 8217
subst 8206 8207 8107 8213 8218
spec 6528 5702 6534
subst 8202 8203 8107 8219 8220
refl 8153
law 8222
subst 8201 8151 8107 8221 8223
subst 8157 8158 8113 8199 8224
spec 8072 8107 8073
subst 8111 8153 8113 8225 8226
subst 8111 8113 7932 8150 8227
* 7646 7775
* 5871 7766
= 8230 6608
= 7766 1
* 5871 5
* 5208 17
= 8234 1
+ 5535 148
+ 4584 146
= 8237 1
+ 5 148
+ 17 146
= 8240 25
refl 8239
law 8242
subst 8241 148 5702 6461 8243
+ 1 146
= 8237 8245
refl 8236
law 8247
subst 8246 5535 5 6521 8248
subst 8238 8239 8107 8244 8249
spec 6629 5 6630
subst 8235 8236 8107 8250 8251
= 7766 7050
refl 7775
law 8254
subst 8253 283 5871 6097 8255
subst 8232 8233 8107 8252 8256
refl 8229
law 8258
subst 8231 7775 8107 8257 8259
* 1 7766
= 7919 8261
refl 7913
law 8263
subst 8262 168 7646 8093 8264
subst 7921 8229 8108 8260 8265
subst 7921 8108 7932 8228 8266
subst 7921 7932 7923 8106 8267
subst 7921 7923 1296 7929 8268
subst 7920 7913 1296 8269 8264
* 3241 1
= 8271 7793
= 1 7916
= 7916 1
* 512 283
* 8275 1296
* 519 561
* 8277 3241
* 1 3241
= 8278 8279
* 519 1
= 8281 7850
spec 66 512 1072
spec 8282 283 8283
refl 8276
law 8285
subst 8280 8275 1296 8284 8286
= 1 8278
* 8277 1
* 519 571
= 8289 8290
* 690 5
* 8292 1
* 690 59
= 8293 8294
all 8295
spec 86 512 1072
spec 8296 283 8297
spec 8291 1296 8298
subst 8288 8276 7914 8299 8286
subst 8274 8276 7735 8287 8300
refl 7914
law 8302
subst 8273 7914 7735 8301 8303
refl 7736
law 8305
subst 8272 7735 7914 8304 8306
subst 7918 1296 7913 8270 8307
* 7766 1
* 758 8309
* 7919 8281
= 8310 8311
* 1097 59
* 690 1
* 568 8314
= 8313 8315
all 8316
* 3803 59
* 2489 70
= 8318 8319
all 8320
all 8321
spec 354 168 1072
spec 8322 512 8323
spec 8317 7775 8324
spec 8312 7776 8325
subst 7912 7915 7736 8308 8326
refl 7797
law 8328
subst 7911 7797 7736 8327 8329
refl 7791
law 8331
subst 7910 7736 7797 8330 8332
subst 7796 7799 7782 7908 8333
+ 7788 1
= 7789 8335
refl 7787
law 8337
subst 8336 7734 7737 1072 8338
subst 7790 7791 7782 8334 8339
+ 7768 1
* 3242 8341
+ 7788 7886
= 8342 8343
* 1494 8
+ 7757 7892
= 8345 8346
all 8347
spec 74 1297 1072
spec 8348 7777 8349
spec 8344 1 8350
subst 7785 7787 7782 8340 8351
mp 7783 7784 8352
intro 8353
mp 7774 7779 8354
intro 8355
mp 7765 1072 8356
intro 8357
gen 8358
mp 7740 7756 8359
intro 8360
dne 8361
mp 7733 1072 8362
intro 8363
gen 8364
mp 7625 7724 8365
intro 8366
dne 8367
mp 7622 1072 8368
intro 8369
gen 8370
mp 378 1072 8371
intro 8372
dne 8373
intro 8374
intro 8375
intro 8376
intro 8377
gen 8378
gen 8379
gen 8380
gen 8381
mp 401 7612 8382
intro 8383
* 5697 69
= 8385 1
* 112 83
* 112 69
* 127 8388
= 8389 1
* 112 6032
* 146 148
= 1 8392
spec 7991 70 7992
refl 350
law 8395
subst 8393 350 8391 8394 8396
= 8389 5573
= 8388 1
* 17 148
= 1 8400
= 8400 1
= 8400 70
refl 6032
law 8404
subst 8403 70 7050 7174 8405
subst 8402 7555 7418 7576 8406
subst 8401 6032 7418 8407 8405
* 17 64
= 7961 1
* 1 69
= 7970 59
refl 8411
law 8413
subst 8412 69 5726 7323 8414
* 7050 5
spec 7166 5 7167
* 70 5
= 7982 7050
refl 8418
law 8420
subst 8419 70 7050 7174 8421
= 1 7982
spec 7149 5 7179
subst 8423 8418 8409 8424 8421
subst 8410 8418 8416 8422 8425
subst 8410 8416 8411 8417 8426
subst 8410 8411 7418 8415 8427
= 8388 238
refl 83
law 8430
subst 8429 59 64 7142 8431
subst 8399 8409 7418 8428 8432
subst 8399 7418 6032 8408 8433
refl 8387
law 8435
subst 8398 83 6032 8434 8436
subst 8390 8391 350 8397 8437
spec 6435 59 6438
subst 8386 8387 350 8438 8439
gen 8440
gen 8441
gen 8442
gen 8443
mp 355 8384 8444
intro 8445
spec 337 1 1072
mp 229 8447 1072
* 168 1
* 17 7047
s 8450
= 8449 8451
imp 8452 89
all 8453
imp 8454 89
s 59
* 6 8456
= 8457 341
spec 8453 8456 1072
s 64
* 193 8460
* 1 1
* 1 8462
s 8463
= 8461 8464
subst 839 5 193 1072 1252
s 6
* 6 5
s 8468
* 8467 8469
= 8470 1
+ 8462 8463
+ 8462 8472
+ 8462 8473
+ 1 8474
+ 1 8475
+ 1 8476
+ 51 8477
+ 51 8478
* 193 193
* 193 8480
s 8481
* 6 6
* 6 8483
s 8484
= 1 8485
= 8485 1
+ 8478 51
+ 339 340
+ 339 8489
+ 339 8490
+ 5 8491
+ 5 8492
+ 5 8493
+ 51 8494
+ 8495 51
= 8496 1
+ 8477 51
+ 51 8498
+ 8494 51
+ 51 8500
= 8501 216
= 8500 1
+ 51 8476
+ 1 8504
spec 6564 8476 6566
+ 8476 51
+ 1 8507
+ 8493 51
+ 5 8509
= 8510 8
= 8509 1
+ 51 8475
+ 1 8513
spec 6564 8475 6566
+ 8475 51
+ 1 8516
+ 8492 51
+ 5 8518
= 8519 8
= 8518 1
+ 51 8474
+ 1 8522
spec 6564 8474 6566
+ 8474 51
+ 1 8525
+ 8491 51
+ 5 8527
= 8528 8
= 8527 1
+ 51 8473
+ 8462 8531
+ 339 216
+ 339 1
+ 51 8534
= 8533 8535
+ 7047 8
+ 7047 1
+ 5 8538
= 8537 8539
all 8540
spec 34 8462 1072
spec 8541 51 8542
spec 8536 8473 8543
+ 8473 51
+ 8462 8545
+ 8490 51
+ 339 8547
= 8548 8534
= 8547 1
+ 51 8472
+ 8462 8551
spec 8536 8472 8543
+ 8472 51
+ 8462 8554
+ 8489 51
+ 339 8556
= 8557 8534
= 8556 1
+ 51 8463
+ 8462 8560
spec 8536 8463 8543
+ 8463 51
+ 8462 8563
+ 340 51
+ 339 8565
= 8566 8534
+ 340 1
+ 1 340
= 8568 8569
spec 15 8463 1072
spec 8570 51 8571
refl 8564
law 8573
subst 8567 8563 8560 8572 8574
+ 8489 1
+ 339 8568
= 8576 8577
+ 7047 5
+ 8579 1
= 8580 8537
all 8581
spec 23 8462 1072
spec 8582 8463 8583
spec 8578 51 8584
subst 8559 8564 8561 8575 8585
subst 8559 8561 8551 8562 8586
refl 8555
law 8588
subst 8558 8554 8551 8587 8589
+ 8490 1
+ 339 8576
= 8591 8592
spec 8582 8472 8583
spec 8593 51 8594
subst 8550 8555 8552 8590 8595
subst 8550 8552 8531 8553 8596
refl 8546
law 8598
subst 8549 8545 8531 8597 8599
+ 8491 1
+ 339 8591
= 8601 8602
spec 8582 8473 8583
spec 8603 51 8604
subst 8530 8546 8532 8600 8605
subst 8530 8532 8522 8544 8606
refl 8526
law 8608
subst 8529 8525 8522 8607 8609
+ 8492 1
+ 5 8601
= 8611 8612
spec 22 8474 5008
spec 8613 51 8614
subst 8521 8526 8523 8610 8615
subst 8521 8523 8513 8524 8616
refl 8517
law 8618
subst 8520 8516 8513 8617 8619
+ 8493 1
+ 5 8611
= 8621 8622
spec 22 8475 5008
spec 8623 51 8624
subst 8512 8517 8514 8620 8625
subst 8512 8514 8504 8515 8626
refl 8508
law 8628
subst 8511 8507 8504 8627 8629
+ 8494 1
+ 5 8621
= 8631 8632
spec 22 8476 5008
spec 8633 51 8634
subst 8503 8508 8505 8630 8635
subst 8503 8505 8478 8506 8636
refl 8499
law 8638
subst 8502 8498 8478 8637 8639
+ 8495 1
+ 51 8631
= 8641 8642
spec 7097 8477 7098
spec 8643 51 8644
subst 8497 8499 8479 8640 8645
s 8478
= 1 8496
+ 8478 0
s 8649
+ 8495 0
s 8651
= 8652 193
add0 8478
law 8654
refl 8650
law 8656
subst 8653 8649 8478 8655 8657
addS 8478 0
law 8659
subst 8497 8650 8647 8658 8660
refl 8488
law 8662
subst 8648 8488 8647 8661 8663
= 8485 193
= 8484 1
+ 1 8462
+ 1 8667
+ 51 8668
* 216 8669
+ 5 339
+ 5 8671
+ 51 8672
* 5227 8673
= 8674 1
+ 1 8473
+ 8669 8676
+ 5 8490
+ 8673 8678
= 8679 1
+ 8668 8676
+ 51 8681
+ 8672 8678
+ 51 8683
= 8684 216
= 8683 1
+ 8667 8676
+ 1 8687
+ 8671 8678
+ 5 8689
= 8690 8
= 8689 1
+ 8462 8676
+ 1 8693
+ 339 8678
+ 5 8695
= 8696 8
+ 339 8
+ 5 8534
= 8698 8699
spec 8541 1 8542
spec 8700 8473 8701
refl 8694
law 8703
subst 8697 8693 8475 8702 8704
+ 8671 1
= 8706 8699
spec 22 8462 5008
spec 8707 8676 8708
subst 8692 8694 8476 8705 8709
refl 8688
law 8711
subst 8691 8687 8476 8710 8712
+ 8672 1
+ 5 8706
= 8714 8715
spec 22 8667 5008
spec 8716 8676 8717
subst 8686 8688 8477 8713 8718
refl 8682
law 8720
subst 8685 8681 8477 8719 8721
+ 8673 1
+ 51 8714
= 8723 8724
spec 7097 8668 7098
spec 8725 8676 8726
subst 8680 8682 8478 8722 8727
* 51 8669
* 1 8669
+ 8729 8730
* 51 8673
* 5 8673
+ 8732 8733
= 8734 1
+ 8669 8730
+ 8673 8733
= 8737 8723
= 8733 1
* 1 8668
+ 52 8740
* 5 8672
+ 5059 8742
= 8743 1
+ 1 8740
+ 5 8742
= 8746 8
= 8742 1
* 1 8667
+ 8462 8749
* 5 8671
+ 339 8751
= 8752 8534
* 5 8
+ 339 59
= 8754 8755
spec 73 1 5113
spec 8756 8462 8757
refl 8750
law 8759
subst 8753 8749 8472 8758 8760
spec 8756 8667 8757
subst 8748 8750 8473 8761 8762
refl 8745
law 8764
subst 8747 8740 8473 8763 8765
+ 1 8742
= 8743 8767
refl 8741
law 8769
subst 8768 52 1 5121 8770
subst 8744 8745 8676 8766 8771
spec 5128 8668 5129
subst 8739 8741 8676 8772 8773
refl 8736
law 8775
subst 8738 8730 8676 8774 8776
+ 1 8733
= 8734 8778
= 8732 1
* 51 8668
+ 7222 8781
* 51 8672
+ 7222 8783
= 8784 1
+ 51 8781
+ 51 8783
= 8787 216
= 8783 1
* 51 8667
+ 55 8790
* 51 8671
+ 5535 8792
= 8793 1
+ 1 8790
+ 5 8792
= 8796 8
= 8792 1
* 51 8462
+ 55 8799
* 51 339
+ 5535 8801
= 8802 1
+ 1 8799
+ 5 8801
= 8805 8
spec 56 8462 1072
refl 8804
law 8808
subst 8806 8799 8462 8807 8809
+ 1 8801
= 8802 8811
refl 8800
law 8813
subst 8812 55 1 5632 8814
subst 8803 8804 8667 8810 8815
spec 6532 1 6533
spec 6531 8462 8817
subst 8798 8800 8667 8816 8818
refl 8795
law 8820
subst 8797 8790 8667 8819 8821
+ 1 8792
= 8793 8823
refl 8791
law 8825
subst 8824 55 1 5632 8826
subst 8794 8795 8668 8822 8827
spec 6531 8667 8817
subst 8789 8791 8668 8828 8829
refl 8786
law 8831
subst 8788 8781 8668 8830 8832
+ 1 8783
= 8784 8834
refl 8782
law 8836
subst 8835 7222 51 7237 8837
subst 8785 8786 8669 8833 8838
spec 7244 8668 7245
subst 8780 8782 8669 8839 8840
refl 8731
law 8842
subst 8779 8729 8669 8841 8843
subst 8735 8736 8677 8777 8844
spec 5231 1 5232
spec 5230 8669 8846
subst 8675 8731 8677 8845 8847
subst 8675 8677 8478 8728 8848
* 216 8480
* 5227 8483
= 8851 5228
= 8483 1
* 216 216
* 5227 5227
= 8855 1
+ 216 8667
spec 7096 8667 7690
* 1 216
+ 7242 8859
* 51 5227
* 5 5227
+ 8861 8862
= 8863 1
+ 216 8859
+ 5227 8862
= 8866 7095
= 8862 1
+ 52 8462
+ 5059 339
+ 1 339
= 8870 8871
refl 8869
law 8873
subst 8872 52 1 5121 8874
spec 5128 1 5129
subst 8868 8869 8667 8875 8876
refl 8865
law 8878
subst 8867 8859 8667 8877 8879
+ 1 8862
= 8863 8881
= 8861 1
+ 7222 5535
= 8884 1
+ 51 55
+ 51 5535
= 8887 216
refl 8886
law 8889
subst 8888 55 1 5632 8890
+ 1 5535
= 8884 8892
refl 7243
law 8894
subst 8893 7222 51 7237 8895
subst 8885 8886 216 8891 8896
spec 7244 1 7245
subst 8883 7243 216 8897 8898
refl 8860
law 8900
subst 8882 7242 216 8899 8901
subst 8864 8865 8857 8880 8902
spec 5230 216 8846
subst 8856 8860 8857 8903 8904
subst 8856 8857 8669 8858 8905
* 216 193
* 5227 6
= 8908 5228
refl 8907
law 8910
subst 8909 193 216 7713 8911
* 1 6
= 8483 8913
refl 8480
law 8915
subst 8914 193 216 7713 8916
subst 8853 8907 8854 8912 8917
subst 8853 8854 8669 8906 8918
refl 8850
law 8920
subst 8852 8480 8669 8919 8921
* 1 8483
= 8484 8923
refl 8481
law 8925
subst 8924 193 216 7713 8926
subst 8666 8850 8670 8922 8927
subst 8666 8670 8478 8849 8928
refl 8482
law 8930
subst 8665 8481 8478 8929 8931
subst 8487 8647 8488 8664 8932
subst 8487 8488 8479 8646 8933
subst 8486 8482 8479 8934 8931
+ 51 216
+ 51 8667
* 8936 8937
+ 51 5227
+ 51 8671
* 8939 8940
= 8941 1
+ 1 8676
+ 51 8943
+ 8937 8944
+ 5 8678
+ 51 8946
+ 8940 8947
= 8948 1
+ 8667 8944
+ 51 8950
+ 8671 8947
+ 51 8952
= 8953 216
= 8952 1
+ 8462 8944
+ 1 8956
+ 339 8947
+ 5 8958
= 8959 8
= 8958 1
+ 8462 8943
+ 51 8962
+ 339 8946
+ 51 8964
= 8965 216
= 8964 1
spec 8700 8676 8701
subst 8967 8694 8476 8705 8968
refl 8963
law 8970
subst 8966 8962 8476 8969 8971
spec 8536 8943 8543
subst 8961 8963 8504 8972 8973
refl 8957
law 8975
subst 8960 8956 8504 8974 8976
spec 8707 8944 8708
subst 8955 8957 8505 8977 8978
subst 8955 8505 8478 8506 8979
refl 8951
law 8981
subst 8954 8950 8478 8980 8982
+ 8940 1
+ 51 8706
= 8984 8985
spec 7097 8667 7098
spec 8986 8944 8987
subst 8949 8951 8479 8983 8988
* 51 8937
* 216 8937
+ 8990 8991
* 51 8940
* 5227 8940
+ 8993 8994
= 8995 1
+ 8937 8991
+ 8940 8994
= 8998 8984
= 8994 1
+ 1 8472
+ 8937 9001
+ 5 8489
+ 8940 9003
= 9004 1
+ 8667 9001
+ 51 9006
+ 8671 9003
+ 51 9008
= 9009 216
= 9008 1
+ 8462 9001
+ 1 9012
+ 339 9003
+ 5 9014
= 9015 8
spec 8700 8472 8701
refl 9013
law 9018
subst 9016 9012 8676 9017 9019
spec 8707 9001 8708
subst 9011 9013 8943 9020 9021
refl 9007
law 9023
subst 9010 9006 8943 9022 9024
spec 8986 9001 8987
subst 9005 9007 8944 9025 9026
* 1 8937
+ 8990 9028
* 5 8940
+ 8993 9030
= 9031 1
+ 8937 9028
+ 8940 9030
= 9034 8984
= 9030 1
+ 52 8749
+ 5059 8751
= 9038 1
+ 1 8749
+ 5 8751
= 9041 8
refl 9040
law 9043
subst 9042 8749 8472 8758 9044
+ 1 8751
= 9038 9046
refl 9037
law 9048
subst 9047 52 1 5121 9049
subst 9039 9040 9001 9045 9050
spec 5128 8667 5129
subst 9036 9037 9001 9051 9052
refl 9033
law 9054
subst 9035 9028 9001 9053 9055
+ 1 9030
= 9031 9057
= 8993 1
+ 7222 8790
+ 7222 8792
= 9061 1
+ 51 8790
+ 51 8792
= 9064 216
refl 9063
law 9066
subst 9065 8790 8667 8819 9067
= 9061 8823
refl 9060
law 9070
subst 9069 7222 51 7237 9071
subst 9062 9063 8937 9068 9072
spec 7244 8667 7245
subst 9059 9060 8937 9073 9074
refl 9029
law 9076
subst 9058 8990 8937 9075 9077
subst 9032 9033 9002 9056 9078
spec 5230 8937 8846
subst 9000 9029 9002 9079 9080
subst 9000 9002 8944 9027 9081
refl 8997
law 9083
subst 8999 8991 8944 9082 9084
+ 1 8994
= 8995 9086
refl 8992
law 9088
subst 9087 8990 8937 9075 9089
subst 8996 8997 8945 9085 9090
* 8939 1
+ 55 5228
= 9092 9093
spec 5231 216 5232
spec 9094 8937 9095
subst 8942 8992 8945 9091 9096
subst 8942 8945 8479 8989 9097
* 193 1
s 9099
* 8936 9100
* 8939 8469
= 9102 9092
= 8469 1
+ 8667 51
+ 8671 51
= 9106 1
+ 51 8462
+ 1 9108
spec 6564 8462 6566
+ 8462 51
+ 1 9111
+ 339 51
+ 5 9113
= 9114 8
= 8534 8871
spec 15 8462 1072
spec 9116 51 9117
refl 9112
law 9119
subst 9115 9111 9108 9118 9120
spec 8707 51 8708
subst 9107 9112 9109 9121 9122
subst 9107 9109 8937 9110 9123
s 8667
= 1 9106
+ 8667 0
s 9127
+ 8671 0
s 9129
= 9130 193
add0 8667
law 9132
refl 9128
law 9134
subst 9131 9127 8667 9133 9135
addS 8667 0
law 9137
subst 9107 9128 9125 9136 9138
refl 9105
law 9140
subst 9126 9105 9125 9139 9141
= 8469 193
= 8468 1
* 216 1
* 5227 5
= 9146 1
+ 55 8462
+ 5535 339
= 9149 8871
refl 9148
law 9151
subst 9150 55 1 5632 9152
spec 5230 1 8846
subst 9147 9148 8667 9153 9154
= 8468 64
refl 9099
law 9157
subst 9156 193 216 7713 9158
subst 9144 9145 8667 9155 9159
refl 9100
law 9161
subst 9143 9099 8667 9160 9162
subst 9104 9125 9105 9142 9163
subst 9104 9105 8937 9124 9164
refl 9101
law 9166
subst 9103 9100 8937 9165 9167
* 1 8469
= 8470 9169
s 193
= 8467 1
+ 216 51
+ 5227 51
= 9174 1
+ 51 7694
+ 51 7662
= 9177 216
refl 9176
law 9179
subst 9178 7694 216 7696 9180
spec 7096 51 7690
subst 9175 9176 8936 9181 9182
s 216
= 1 9174
+ 216 0
s 9186
+ 5227 0
s 9188
= 9189 193
add0 216
law 9191
refl 9187
law 9193
subst 9190 9186 216 9192 9194
addS 216 0
law 9196
subst 9175 9187 9184 9195 9197
refl 9173
law 9199
subst 9185 9173 9184 9198 9200
= 8467 193
refl 9171
law 9203
subst 9202 193 216 7713 9204
subst 9172 9184 9173 9201 9205
subst 9172 9173 8936 9183 9206
* 9171 9100
refl 9208
law 9209
subst 9170 9171 8936 9207 9210
subst 8471 9101 8938 9168 9211
subst 8471 8938 8479 9098 9212
subst 8471 8479 8482 8935 9213
subst 8465 193 5 8466 9214
mp 8458 8459 9215
intro 9216
mp 8455 1072 9217
intro 9218
gen 9219
mp 196 8448 9220
intro 9221
dne 9222
intro 9223
gen 9224
mp 347 8446 9225
intro 9226
spec 198 1 1072
= 0 1
imp 9229 89
imp 229 9230
spec 189 0 1072
spec 9231 1 9232
mp 229 9233 1072
subst 842 1 0 1072 1236
mp 9229 9234 9235
intro 9236
mp 192 9228 9237
intro 9238
gen 9239
mp 338 9227 9240
intro 9241
imp 316 89
all 9243
= 3599 17
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 616 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
* 193 5
spec 300 9255 1072
spec 9254 17 9256
imp 624 89
all 9258
imp 9259 89
spec 9258 1 1072
imp 3606 624
* 381 1
+ 9263 5
= 9264 512
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 1806 9269
imp 9270 89
imp 9271 1815
all 9272
= 309 519
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 307 9278
imp 9279 89
= 519 318
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 307 9285
imp 9286 89
imp 9280 9287
all 9288
all 9289
spec 329 112 1072
spec 9290 17 9291
spec 9273 5 9292
spec 9262 1 9293
mp 316 9294 1072
mp 325 9261 9295
intro 9296
mp 9260 1072 9297
intro 9298
gen 9299
mp 9244 9257 9300
intro 9301
dne 9302
gen 9303
gen 9304
gen 9305
mp 336 9242 9306
intro 9307
mp 315 1072 3745
intro 9309
dne 9310
mp 307 1072 9311
mp 313 1072 1072
intro 9313
intro 9314
mp 315 1072 9315
intro 9316
dne 9317
spec 464 1 1072
= 1 3758
subst 9320 309 127 1072 3768
subst 2112 309 318 3769 9321
mp 319 9319 9322
intro 9323
mp 466 1072 9324
intro 9325
gen 9326
mp 312 9318 9327
intro 9328
dne 9329
mp 322 9312 9330
intro 9331
intro 9332
gen 9333
gen 9334
gen 9335
gen 9336
mp 330 9308 9337
intro 9338
= 289 168
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 287 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 299 9349
all 9350
+ 8449 5
= 9352 0
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 1273 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
ind 299
+ 58 0
= 9364 0
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 220 9369
imp 9370 89
spec 9360 0 1072
mp 220 1072 7627
* 193 0
+ 9374 0
= 9375 0
spec 9366 0 1072
* 6 0
+ 9378 0
= 9379 1
mul0 193
law 9381
add0 9374
law 9383
subst 9380 9374 0 9382 9384
mp 9376 9377 9385
intro 9386
mp 9368 9373 9387
intro 9388
mp 9371 9372 9389
intro 9390
mp 9362 9363 9391
+ 571 5
= 9393 283
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 1522 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
mp 293 1072 1072
intro 9404
intro 9405
mp 295 1072 9406
intro 9407
dne 9408
+ 3807 5
= 9410 561
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 6808 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
= 6 283
imp 9421 89
s 168
+ 9423 1
= 9424 561
imp 9425 89
all 9426
imp 9427 89
+ 571 168
= 9429 283
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
spec 9418 6 1072
imp 7661 89
s 283
+ 9439 1
= 9440 5
imp 9441 89
all 9442
imp 9443 89
imp 9438 9444
imp 1396 9445
spec 210 6 1072
spec 9446 283 9447
mp 3010 9448 1072
mp 9422 9449 1072
mp 9428 1072 9450
+ 288 6
= 9452 168
spec 9431 1 1072
+ 568 168
= 9455 1
s 289
s 3790
= 9458 193
refl 9457
law 9460
subst 9459 289 17 1072 9461
addS 288 5
law 9463
subst 9456 9457 168 9462 9464
mp 9453 9454 9465
intro 9466
mp 9433 9451 9467
intro 9468
mp 9436 9437 9469
intro 9470
mp 9420 1072 9471
intro 9472
+ 571 0
= 9474 283
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 4573 9479
imp 9480 89
spec 9418 0 1072
spec 220 112 1072
mp 4573 1072 9483
* 283 193
+ 9485 0
= 9486 168
spec 9476 193 1072
+ 4238 0
= 9489 1
+ 288 283
= 4078 1
+ 64 1
+ 64 168
= 9493 9494
= 1 561
= 1 168
refl 6
law 9498
subst 9497 6 283 1072 9499
refl 283
law 9501
subst 9496 283 6 9500 9502
+ 58 6
refl 9504
law 9505
subst 9495 6 283 9503 9506
subst 9492 9452 168 9465 9507
mulS 283 1
law 9509
add0 9485
law 9511
subst 9490 9485 9491 9510 9512
subst 9490 9491 168 9508 9513
mp 9487 9488 9514
intro 9515
mp 9478 9484 9516
intro 9517
mp 9481 9482 9518
intro 9519
mp 9420 1072 9520
intro 9521
mp 9422 9473 9522
intro 9523
dne 9524
mp 9420 1072 9525
intro 9526
gen 9527
mp 292 9409 9528
intro 9529
dne 9530
intro 9531
mp 295 1072 3967
intro 9533
dne 9534
mp 287 9532 9535
mp 9403 1072 9536
intro 9537
gen 9538
mp 298 1072 9539
intro 9540
dne 9541
intro 9542
gen 9543
mp 9351 9392 9544
gen 9545
mp 301 9339 9546
intro 9547
= 8 283
imp 9549 89
all 9550
imp 9551 89
imp 9552 268
imp 229 9553
all 9554
imp 9555 272
imp 9556 89
imp 9557 89
imp 229 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 280 9563
all 9564
= 8 0
imp 9566 89
all 9567
imp 9568 89
imp 9569 268
imp 229 9570
all 9571
imp 9572 200
imp 9573 89
imp 9574 89
imp 229 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
ind 280
= 59 168
imp 9582 89
all 9583
imp 9584 89
imp 9569 9585
imp 229 9586
all 9587
imp 102 89
imp 9588 9589
imp 9590 89
imp 9591 89
imp 220 9592
imp 9593 89
spec 9578 193 1072
= 216 0
imp 9596 89
all 9597
imp 9598 89
spec 181 0 1072
imp 108 229
imp 225 9601
all 9602
spec 125 51 1072
spec 9603 1 9604
spec 9602 0 9605
mp 229 9606 1072
mp 9569 9607 1072
mp 9599 9600 9608
intro 9609
dne 9610
intro 9611
intro 9612
gen 9613
mp 9588 1072 9614
mp 102 9615 3581
intro 9616
mp 9591 9373 9617
intro 9618
mp 9594 9595 9619
intro 9620
mp 9580 9581 9621
= 8 561
imp 9623 89
all 9624
imp 9625 89
imp 9626 268
imp 229 9627
all 9628
imp 635 89
imp 9629 9630
imp 9631 89
imp 9632 89
imp 229 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
* 5 168
= 216 9639
imp 9640 89
all 9641
imp 9642 89
* 17 283
= 59 9644
imp 9645 89
all 9646
imp 9647 89
imp 9552 9648
imp 229 9649
all 9650
= 113 9639
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9651 9656
imp 9657 89
imp 9658 89
imp 9643 9659
imp 9660 89
spec 9636 8913 1072
= 216 168
imp 9663 89
all 9664
imp 9665 89
spec 236 1 1072
spec 235 6 9667
mp 229 9668 1072
spec 220 5 1072
mp 9666 9669 9670
mp 9643 1072 9671
imp 9497 89
= 70 112
imp 9674 89
all 9675
imp 9676 89
= 70 148
imp 9678 89
all 9679
imp 9680 89
imp 9677 9681
spec 249 1 1072
spec 248 5 9683
spec 9682 168 9684
imp 363 416
imp 229 9686
spec 9687 1 1072
mp 229 9688 1072
spec 251 17 6929
spec 209 168 4345
mp 9552 9691 1072
mp 9673 9692 1072
mp 287 9690 9693
mp 264 9689 9694
mp 268 9685 9695
mp 9648 1072 9696
intro 9697
= 64 9639
spec 9646 5 1072
= 7050 9644
subst 842 1 168 1072 1236
* 1 283
= 288 9703
spec 66 168 1072
spec 9704 5 9705
subst 9701 168 1 9702 9706
mp 9699 9700 9707
intro 9708
mp 9648 1072 9709
intro 9710
mp 9673 9698 9711
intro 9712
dne 9713
intro 9714
intro 9715
gen 9716
mp 9651 1072 9717
= 8 9639
imp 9719 89
all 9720
imp 9721 89
spec 2807 1 2808
spec 4512 8913 9723
mp 121 9724 1072
spec 259 1 1072
spec 258 6 9726
mp 9666 9727 9670
mp 9722 9725 9728
mp 9655 9718 9729
intro 9730
mp 9658 9672 9731
intro 9732
mp 9661 9662 9733
intro 9734
intro 9735
mp 121 1072 1072
intro 9737
intro 9738
mp 273 1072 9739
intro 9740
dne 9741
mp 121 9736 9742
intro 9743
mp 271 1072 1072
intro 9745
intro 9746
mp 273 1072 9747
intro 9748
dne 9749
mp 271 9744 9750
intro 9751
mp 274 1072 1072
intro 9753
intro 9754
mp 276 1072 9755
intro 9756
dne 9757
mp 274 9752 9758
intro 9759
mp 276 1072 2967
intro 9761
dne 9762
mp 229 9760 9763
intro 9764
mp 277 9765 1072
mp 9638 1072 9766
intro 9767
gen 9768
mp 279 1072 9769
intro 9770
dne 9771
intro 9772
gen 9773
mp 9565 9622 9774
gen 9775
mp 282 9548 9776
intro 9777
+ 5062 1
= 9779 69
imp 9780 89
all 9781
imp 9782 89
= 25 5062
imp 9784 89
all 9785
imp 9786 89
= 113 5916
imp 9788 89
all 9789
imp 9790 89
+ 5916 1
= 9792 5
imp 9793 89
all 9794
imp 9795 89
imp 9796 121
imp 9791 9797
spec 4513 5059 4514
spec 9798 59 9799
= 5 5059
spec 4352 5059 4353
= 1 5062
refl 5059
law 9804
subst 9803 5059 5 5085 9805
mp 9801 9802 9806
mp 9787 9800 9807
= 9792 148
imp 9809 89
all 9810
imp 9811 89
imp 229 9812
imp 6739 9813
= 147 5927
imp 9815 89
all 9816
imp 9817 89
imp 108 9818
imp 4565 9819
all 9820
= 2526 112
imp 9822 89
all 9823
imp 9824 89
* 364 17
+ 9826 1
= 9827 148
imp 9828 89
all 9829
imp 9830 89
imp 108 9831
imp 9825 9832
all 9833
all 9834
spec 157 5 1072
spec 9835 5 9836
spec 9821 51 9837
spec 9814 1 9838
mp 3002 9839 3004
mp 229 9840 1072
mp 9783 9808 9841
intro 9842
gen 9843
gen 9844
mp 260 9778 9845
intro 9846
+ 7664 1
= 9848 7662
imp 9849 89
all 9850
imp 9851 89
= 5794 18
imp 9853 89
all 9854
imp 9855 89
imp 9856 4510
all 9857
spec 166 5 1072
spec 9858 1 9859
spec 164 51 9860
= 169 7662
imp 9862 89
all 9863
imp 9864 89
= 9848 168
imp 9866 89
all 9867
imp 9868 89
+ 6079 1
= 9870 283
imp 9871 89
all 9872
imp 9873 89
= 9870 5
imp 9875 89
all 9876
imp 9877 89
imp 1396 9878
imp 9874 9879
+ 5240 1
= 9881 17
imp 9882 89
all 9883
imp 9884 89
= 9881 5
imp 9886 89
all 9887
imp 9888 89
imp 108 9889
imp 9885 9890
all 9891
spec 125 7662 1072
spec 9892 6 9893
spec 9880 7694 9894
= 7662 6
imp 7666 9878
spec 110 7662 1072
spec 9897 6 9898
subst 9497 6 5227 7683 9499
subst 7666 5227 6 9900 7663
mp 9896 9899 9901
mp 9869 9895 9902
= 7 7662
imp 9904 89
all 9905
imp 9906 89
= 665 168
imp 9908 89
all 9909
imp 9910 89
imp 186 1396
imp 9911 9912
spec 1409 193 1410
spec 9913 7694 9914
mp 173 9915 1072
= 193 7694
imp 7693 186
spec 110 193 1072
spec 9918 7694 9919
subst 7697 7694 216 7696 7711
subst 7693 216 7694 9921 7713
mp 9917 9920 9922
mp 9907 9916 9923
mp 9865 9903 9924
mp 9852 9861 9925
intro 9926
gen 9927
gen 9928
mp 253 9847 9929
intro 9930
= 5573 348
imp 9932 89
all 9933
imp 9934 89
* 112 64
= 9936 69
spec 9933 64 1072
* 127 5726
= 9939 1
* 238 5
* 5927 17
= 9942 7050
refl 9941
law 9944
subst 9943 238 17 1072 9945
= 1 9942
spec 6436 1 6437
spec 5962 5 9948
subst 9947 9941 9936 9949 9945
subst 9940 9941 69 9946 9950
mp 9937 9938 9951
intro 9952
mp 9935 1072 9953
intro 9954
gen 9955
mp 241 1072 9956
intro 9957
dne 9958
intro 9959
gen 9960
gen 9961
gen 9962
mp 250 9931 9963
intro 9964
+ 7222 1
= 9966 69
imp 9967 89
all 9968
imp 9969 89
= 216 7222
imp 9971 89
all 9972
imp 9973 89
= 9966 5
imp 9975 89
all 9976
imp 9977 89
imp 9978 229
imp 9974 9979
spec 9603 7222 9604
spec 9980 59 9981
= 51 7222
= 51 1
imp 9984 229
spec 110 51 1072
spec 9985 7222 9986
= 1 7222
refl 7222
law 9989
subst 9988 7222 51 7237 9990
mp 9983 9987 9991
mp 9974 9982 9992
= 9966 148
imp 9994 89
all 9995
imp 9996 89
imp 229 9997
imp 493 9998
= 4585 5927
imp 10000 89
all 10001
imp 10002 89
imp 108 10003
imp 359 10004
all 10005
spec 4600 5 4601
spec 10006 51 10007
spec 9999 1 10008
mp 225 10009 1072
mp 229 10010 1072
mp 9970 9993 10011
intro 10012
intro 10013
gen 10014
gen 10015
mp 237 9965 10016
intro 10017
imp 97 220
spec 175 0 1072
spec 10019 1 10020
mp 97 10021 6703
gen 10022
mp 221 10018 10023
intro 10024
spec 1409 1 1410
spec 1442 5 10026
spec 2007 1 2008
mp 108 10028 1072
mp 187 10029 1072
mp 186 10027 10030
mp 204 10031 1072
mp 1383 1384 10032
intro 10033
dne 10034
intro 10035
intro 10036
gen 10037
gen 10038
mp 215 10025 10039
intro 10040
mp 192 9228 1072
= 562 112
imp 10043 89
all 10044
imp 10045 89
spec 10044 1 1072
+ 561 5
= 10048 1
= 1 133
refl 135
law 10051
subst 10050 135 17 1072 10052
subst 4876 17 135 10053 4883
= 10048 128
+ 51 2814
+ 112 193
+ 127 6
= 1 10058
= 10058 1
+ 112 216
+ 127 5227
= 10062 1
+ 51 113
+ 51 2616
= 10065 216
spec 5465 1 5466
refl 10064
law 10068
subst 10066 113 2814 10067 10069
+ 127 216
+ 51 128
= 10071 10072
spec 5477 51 5478
spec 10073 1 10074
subst 10063 10064 10056 10070 10075
= 10058 128
refl 10057
law 10078
subst 10077 193 216 7713 10079
subst 10060 10061 10056 10076 10080
subst 10059 10057 10056 10081 10079
+ 5871 1
+ 5208 5
= 10084 1
+ 5208 1
= 10086 10072
spec 7097 112 7098
spec 10087 1 10088
subst 10085 10064 10056 10070 10089
= 10048 13
refl 665
law 10092
subst 10091 283 5871 6097 10093
subst 10049 10083 10056 10090 10094
subst 10049 10056 10057 10082 10095
subst 10055 193 5 8466 10096
subst 10049 135 17 10054 10097
mp 1437 10047 10098
intro 10099
mp 10046 1072 10100
intro 10101
gen 10102
mp 196 10042 10103
intro 10104
dne 10105
mp 1440 1072 10106
intro 10107
= 112 1
= 112 113
= 1 6083
refl 7669
law 10112
subst 10111 7669 17 8083 10113
subst 10110 0 1 9235 10114
subst 10109 25 5 1072 10115
mp 37 1072 10116
intro 10117
dne 10118
mp 1440 1072 10119
intro 10120
mp 192 10108 10121
intro 10122
dne 10123
mp 1440 1072 10124
intro 10125
gen 10126
mp 107 1072 10127
intro 10128
dne 10129
intro 10130
intro 10131
gen 10132
gen 10133
mp 211 10041 10134
intro 10135
imp 186 89
= 8 168
imp 10138 89
all 10139
imp 10140 89
imp 10137 10141
all 10142
imp 206 10143
all 10144
imp 97 89
imp 10146 9569
all 10147
ind 206
mp 97 1072 6703
intro 10150
dne 10151
intro 10152
gen 10153
mp 10148 10149 10154
= 25 283
imp 10156 89
all 10157
imp 10158 89
spec 175 1 1072
spec 174 17 10160
imp 9630 363
spec 10162 1 1072
= 562 6
imp 10164 89
all 10165
imp 10166 89
imp 635 10167
spec 175 17 1072
spec 10168 1 10169
mp 121 10170 1072
subst 1406 193 5 8466 10171
mp 1440 1072 10172
intro 10173
mp 272 10163 10174
mp 264 10161 10175
subst 9626 193 5 8466 10176
mp 10159 1072 10177
intro 10178
gen 10179
mp 196 10042 10180
intro 10181
dne 10182
mp 10141 1072 10183
intro 10184
spec 97 6 1072
subst 9552 0 1 9235 10186
mp 10141 1072 10187
intro 10188
mp 192 10185 10189
intro 10190
dne 10191
intro 10192
gen 10193
intro 10194
gen 10195
mp 10145 10155 10196
mp 207 10136 10197
intro 10198
= 193 0
imp 10200 89
= 6 193
imp 10202 89
all 10203
imp 10204 89
imp 10201 10205
imp 198 10206
all 10207
= 0 0
imp 10209 89
= 0 193
imp 10211 89
all 10212
imp 10213 89
imp 10210 10214
ind 198
refl 0
law 10217
mp 10209 1072 10218
intro 10219
dne 10220
intro 10221
mp 10215 10216 10222
= 193 193
spec 10203 1 1072
refl 193
law 10226
mp 10224 10225 10227
intro 10228
intro 10229
intro 10230
gen 10231
mp 10208 10223 10232
mp 199 10199 10233
intro 10234
mp 186 10027 1072
spec 110 1 1072
spec 109 5 10237
subst 839 5 1 1072 1252
mp 842 10238 10239
mp 204 10236 10240
mp 1383 1384 10241
intro 10242
intro 10243
gen 10244
gen 10245
mp 190 10235 10246
intro 10247
nz 1
law 10249
+ 5 193
= 10251 7667
+ 1 6
= 10253 7699
= 6 0
imp 10254 10255
+ 1 168
= 10257 13
= 168 5
imp 10258 10259
all 10260
spec 46 193 1072
spec 10261 0 10262
spec 10256 5 10263
+ 17 6
= 10265 1
= 1 7669
refl 7667
law 10268
subst 10267 7667 5 7673 10269
subst 7645 5 7667 10270 1072
+ 17 5227
= 10272 1
+ 17 216
= 10274 7655
spec 5318 51 5319
spec 10275 1 10276
subst 10273 6563 7642 7653 10277
= 10265 25
refl 10251
law 10280
subst 10279 193 216 7713 10281
subst 10266 6562 7642 10278 10282
subst 10266 7642 7 7688 10283
subst 10266 7 7667 10271 10284
mp 10252 10264 10285
mp 10200 10250 10286
mp 89 1072 10287
intro 10288
gen 10289
mp 179 1072 10290
intro 10291
dne 10292
intro 10293
gen 10294
mp 182 10248 10295
intro 10296
spec 9909 1 1072
+ 283 5
= 10299 193
= 1 135
refl 25
law 10302
subst 10301 25 5 1072 10303
subst 839 5 25 10304 1252
= 10299 1
+ 51 42
s 25
s 135
= 1 10309
= 10309 1
+ 42 51
+ 5 112
+ 10313 51
= 10314 1
+ 1 7646
spec 6564 17 6566
+ 1 7664
+ 5 6079
= 10319 8
refl 10318
law 10321
subst 10320 7664 7646 8078 10322
+ 10313 1
= 10324 5316
spec 22 17 5008
spec 10325 51 10326
subst 10315 10318 10316 10323 10327
subst 10315 10316 10307 10317 10328
s 42
= 1 10314
+ 42 0
s 10332
+ 10313 0
s 10334
= 10335 193
add0 42
law 10337
refl 10333
law 10339
subst 10336 10332 42 10338 10340
addS 42 0
law 10342
subst 10315 10333 10330 10341 10343
refl 10312
law 10345
subst 10331 10312 10330 10344 10346
= 10309 193
spec 2815 1 2816
refl 10308
law 10350
subst 10348 25 42 10349 10351
subst 10311 10330 10312 10347 10352
subst 10311 10312 10307 10329 10353
subst 10310 10308 10307 10354 10351
+ 5871 5
= 10356 1
+ 51 135
= 10358 216
refl 7655
law 10360
subst 10359 25 42 10349 10361
= 10083 10064
spec 7097 17 7098
spec 10363 1 10364
subst 10357 7655 10307 10362 10365
= 10299 13
refl 169
law 10368
subst 10367 168 7646 8093 10369
subst 10306 7654 10307 10366 10370
subst 10306 10307 10308 10355 10371
subst 10300 25 5 10305 10372
mp 170 10298 10373
intro 10374
mp 9911 1072 10375
intro 10376
gen 10377
mp 107 1072 10378
intro 10379
dne 10380
intro 10381
gen 10382
gen 10383
mp 176 10297 10384
intro 10385
spec 130 1 1072
+ 113 5
= 10388 18
= 5794 113
= 2616 112
imp 10390 10391
= 2459 8
= 2458 5
imp 10393 10394
all 10395
spec 40 113 1072
spec 10396 17 10397
spec 10392 5 10398
+ 2616 17
= 10400 1
+ 1 10313
+ 133 5
= 1 10403
= 10403 1
+ 17 127
+ 10406 5
= 10407 1
+ 5 2814
spec 32 112 5334
+ 17 2616
= 10411 25
refl 5316
law 10413
subst 10412 113 2814 10067 10414
+ 10406 1
+ 17 128
= 10416 10417
spec 4965 112 4966
spec 10418 1 10419
subst 10408 5316 10409 10415 10420
subst 10408 10409 10402 10410 10421
= 10403 13
spec 5465 5 5466
refl 159
law 10425
subst 10423 135 10313 10424 10426
subst 10405 10324 10402 10422 10427
subst 10404 159 10402 10428 10426
+ 2814 5
+ 5 127
+ 10431 17
= 10432 1
+ 1 135
+ 5 133
= 10435 8
refl 10434
law 10437
subst 10436 135 10313 10424 10438
+ 10431 1
= 10440 5486
spec 22 112 5008
spec 10441 5 10442
subst 10433 10434 10402 10439 10443
= 10400 42
refl 10388
law 10446
subst 10445 113 2814 10067 10447
subst 10401 10430 10402 10444 10448
subst 10401 10402 159 10429 10449
subst 10401 159 18 1072 10450
mp 10389 10399 10451
mp 114 10387 10452
intro 10453
mp 132 1072 10454
intro 10455
gen 10456
mp 162 1072 10457
intro 10458
dne 10459
intro 10460
gen 10461
gen 10462
gen 10463
mp 167 10386 10464
intro 10465
* 364 112
+ 10467 1
= 10468 146
imp 10469 89
all 10470
imp 10471 89
* 512 127
+ 10473 1
= 10474 10467
imp 10475 89
all 10476
imp 10477 89
+ 5702 5573
+ 10467 10479
= 10480 146
spec 10476 10479 1072
+ 5727 64
+ 10473 10483
= 10484 6220
= 1 4846
refl 475
law 10487
subst 10486 475 127 1072 10488
subst 773 127 475 10489 3761
* 4846 5
+ 5727 10491
+ 10473 10492
* 4846 1
= 10493 10494
= 1 2616
refl 113
law 10497
subst 10496 113 17 1072 10498
subst 4876 17 113 10499 4883
= 10493 1
+ 5702 5842
+ 4889 10502
+ 64 10503
* 475 113
* 4846 2616
= 1 10506
= 10506 1
+ 5 364
* 10509 2814
+ 17 512
* 10511 10431
= 10512 1
+ 64 5702
+ 4889 5842
+ 10514 10515
+ 5726 5727
* 127 512
+ 4908 10518
+ 10517 10519
= 10520 1
+ 5702 10515
+ 64 10522
+ 5727 10519
+ 5726 10524
= 10525 5745
+ 5727 4935
+ 4908 7082
= 10527 10528
spec 8137 4889 8138
spec 10529 5842 10530
refl 10523
law 10532
subst 10526 10522 10503 10531 10533
+ 10517 1
+ 5726 7082
= 10535 10536
spec 5862 5702 5863
spec 10537 10515 10538
subst 10521 10523 10504 10534 10539
* 5 2814
* 364 2814
+ 10541 10542
* 17 10431
* 512 10431
+ 10544 10545
= 10546 1
+ 10514 10542
+ 10517 10545
= 10549 10535
= 10545 1
+ 5224 10467
+ 5546 10473
= 10553 1
+ 4889 10467
+ 4908 10473
= 10556 4935
spec 5553 112 5554
refl 10555
law 10559
subst 10557 10467 5842 10558 10560
+ 1 10473
= 10553 10562
refl 10552
law 10564
subst 10563 5224 4889 5555 10565
subst 10554 10555 10515 10561 10566
* 512 8
+ 5546 5552
= 10568 10569
* 519 8
* 519 5
+ 10572 8281
= 10571 10573
all 10574
spec 74 364 1072
spec 10575 1 10576
spec 10570 112 10577
subst 10551 10552 10515 10567 10578
refl 10548
law 10580
subst 10550 10542 10515 10579 10581
+ 1 10545
= 10546 10583
= 10544 1
+ 59 5702
+ 69 5727
= 10587 7957
refl 10586
law 10589
subst 10588 59 64 7142 10590
spec 5076 1 5077
spec 72 112 10592
subst 10585 10586 10514 10591 10593
refl 10543
law 10595
subst 10584 10541 10514 10594 10596
subst 10547 10548 10516 10582 10597
* 10511 1
+ 70 5552
= 10599 10600
* 135 1
+ 238 59
= 10602 10603
all 10604
spec 80 5 1072
spec 10605 364 10606
spec 10601 2814 10607
subst 10513 10543 10516 10598 10608
subst 10513 10516 10504 10540 10609
* 10509 113
* 10511 2616
= 10612 10599
refl 10611
law 10614
subst 10613 113 2814 10067 10615
* 1 2616
= 10506 10617
spec 5170 5 5171
refl 10505
law 10620
subst 10618 475 10509 10619 10621
subst 10508 10611 10510 10616 10622
subst 10508 10510 10504 10610 10623
subst 10507 10505 10504 10624 10621
+ 4889 5702
+ 64 10626
+ 5842 10627
+ 4908 5727
+ 5726 10629
+ 10518 10630
= 10631 1
+ 5842 10626
+ 64 10633
+ 10518 10629
+ 5726 10635
= 10636 5745
= 10635 1
+ 5842 5702
+ 4889 10639
+ 10518 5727
+ 4908 10641
= 10642 4935
+ 10518 1
+ 1 10518
= 10644 10645
spec 15 5842 1072
spec 10646 5702 10647
refl 10640
law 10649
subst 10643 10639 10502 10648 10650
+ 10518 4935
+ 4908 10644
= 10652 10653
* 364 519
+ 10655 8
+ 10655 1
+ 5 10657
= 10656 10658
all 10659
spec 34 5842 1072
spec 10660 4889 10661
spec 10654 5702 10662
subst 10638 10640 10503 10651 10663
refl 10634
law 10665
subst 10637 10633 10503 10664 10666
+ 10518 5745
+ 5726 10644
= 10668 10669
spec 10660 64 10661
spec 10670 10626 10671
subst 10632 10634 10504 10667 10672
* 475 1
+ 5702 10674
+ 5842 10675
+ 10518 10492
= 10677 10644
= 10492 1
+ 64 4889
+ 5702 10680
+ 5726 4908
+ 5727 10682
= 10683 1
+ 5702 4889
+ 64 10685
+ 5727 4908
+ 5726 10687
= 10688 5745
spec 7958 4889 7959
refl 10686
law 10691
subst 10689 10685 10626 10690 10692
+ 5727 5745
= 10694 10536
spec 8137 64 8138
spec 10695 4889 10696
subst 10684 10686 10627 10693 10697
= 10492 7082
= 10491 1
* 10509 1
* 10511 5
= 10702 1
+ 59 5224
+ 69 5546
= 10705 1
+ 64 5224
+ 5726 5546
= 10708 5745
refl 10707
law 10710
subst 10709 5224 4889 5555 10711
= 10705 5559
refl 10704
law 10714
subst 10713 59 64 7142 10715
subst 10706 10707 10680 10712 10716
spec 10601 1 10607
subst 10703 10704 10680 10717 10718
= 10491 64
refl 10674
law 10721
subst 10720 475 10509 10619 10722
subst 10700 10701 10680 10719 10723
refl 10675
law 10725
subst 10699 10674 10680 10724 10726
subst 10679 10681 10627 10698 10727
refl 10676
law 10729
subst 10678 10675 10627 10728 10730
+ 1 10492
= 10493 10732
+ 10467 10675
refl 10734
law 10735
subst 10733 10467 5842 10558 10736
subst 10501 10676 10628 10731 10737
subst 10501 10628 10504 10673 10738
subst 10501 10504 10505 10625 10739
subst 10495 113 17 10500 10740
subst 10485 475 127 10490 10741
mp 10481 10482 10742
intro 10743
mp 10478 1072 10744
intro 10745
gen 10746
mp 116 1072 10747
intro 10748
dne 10749
mp 10472 1072 10750
intro 10751
gen 10752
mp 131 1072 10753
intro 10754
dne 10755
intro 10756
intro 10757
gen 10758
gen 10759
gen 10760
gen 10761
mp 158 10466 10762
intro 10763
+ 364 112
+ 10765 1
= 10766 133
imp 10767 89
all 10768
imp 10769 89
+ 512 127
+ 10771 1
= 10772 10765
imp 10773 89
all 10774
imp 10775 89
+ 10765 8
= 10777 133
spec 10774 8 1072
+ 10771 18
= 10780 2814
+ 4846 1
= 10780 10782
= 10780 1
+ 112 364
+ 5 10785
+ 1 10786
+ 475 113
+ 4846 2616
= 1 10789
= 10789 1
+ 10509 2814
+ 10511 10431
= 10793 1
+ 1 10785
+ 5 10795
spec 32 10785 5334
+ 364 2814
+ 5 10798
+ 512 10431
+ 17 10800
= 10801 25
= 10800 1
+ 1 10765
+ 5 10771
= 10805 8
spec 5170 112 5171
refl 10804
law 10808
subst 10806 10765 10785 10807 10809
+ 512 8
+ 5 2538
= 10811 10812
+ 519 8
+ 5 2553
= 10814 10815
all 10816
spec 34 364 1072
spec 10817 1 10818
spec 10813 112 10819
subst 10803 10804 10795 10810 10820
refl 10799
law 10822
subst 10802 10798 10795 10821 10823
+ 10511 1
+ 17 2538
= 10825 10826
spec 4965 364 4966
spec 10827 2814 10828
subst 10794 10799 10796 10824 10829
subst 10794 10796 10787 10797 10830
+ 10509 113
+ 10511 2616
= 10833 10825
refl 10832
law 10835
subst 10834 113 2814 10067 10836
+ 1 2616
= 10789 10838
refl 10788
law 10840
subst 10839 475 10509 10619 10841
subst 10791 10832 10792 10837 10842
subst 10791 10792 10787 10831 10843
subst 10790 10788 10787 10844 10841
+ 10785 13
+ 127 512
+ 10847 5017
= 10848 1
+ 1 10509
+ 112 10850
+ 5 10511
+ 127 10852
= 10853 1
+ 112 10509
+ 1 10855
+ 127 10511
+ 5 10857
= 10858 8
+ 127 25
= 10860 10417
spec 5477 5 5478
spec 10861 364 10862
refl 10856
law 10864
subst 10859 10855 10786 10863 10865
spec 5487 10509 5488
subst 10854 10856 10787 10866 10867
+ 364 13
+ 112 10869
+ 512 5017
+ 127 10871
= 10872 128
= 10871 1
+ 1 475
+ 5 4846
= 10876 8
refl 10875
law 10878
subst 10877 475 10509 10619 10879
spec 10813 5 10819
subst 10874 10875 10850 10880 10881
refl 10870
law 10883
subst 10873 10869 10850 10882 10884
+ 10847 1
+ 127 2538
= 10886 10887
+ 475 1
= 10889 5474
all 10890
spec 23 112 1072
spec 10891 364 10892
spec 10888 13 10893
subst 10849 10870 10851 10885 10894
subst 10849 10851 10787 10868 10895
+ 10785 8
+ 10847 18
= 10898 10886
refl 10897
law 10900
subst 10899 8 13 5276 10901
+ 1 18
= 10780 10903
refl 10777
law 10905
subst 10904 10765 10785 10807 10906
subst 10784 10897 10846 10902 10907
subst 10784 10846 10787 10896 10908
subst 10784 10787 10788 10845 10909
subst 10783 113 17 10500 10910
subst 10781 475 127 10490 10911
mp 10778 10779 10912
intro 10913
mp 10776 1072 10914
intro 10915
gen 10916
mp 116 1072 10917
intro 10918
dne 10919
mp 10770 1072 10920
intro 10921
gen 10922
mp 131 1072 10923
intro 10924
dne 10925
intro 10926
intro 10927
gen 10928
gen 10929
gen 10930
gen 10931
mp 145 10764 10932
intro 10933
= 5485 17
spec 9823 8 1072
+ 364 18
= 10937 1
= 10937 13
= 1 2458
subst 10940 2616 112 1072 2623
refl 112
law 10942
subst 1120 112 2616 10941 10943
+ 1 10431
+ 2458 5
= 1 10946
= 10946 1
+ 2811 5
= 10949 1
+ 5 3792
spec 32 127 5334
+ 17 475
= 10953 25
spec 5241 1 5242
refl 5486
law 10956
subst 10954 128 3792 10955 10957
+ 2811 1
+ 17 2526
= 10959 10960
spec 4965 127 4966
spec 10961 1 10962
subst 10950 5486 10951 10958 10963
subst 10950 10951 10945 10952 10964
= 10946 13
spec 5241 5 5242
refl 5794
law 10968
subst 10966 2616 10431 10967 10969
subst 10948 10440 10945 10965 10970
subst 10947 5794 10945 10971 10969
+ 127 13
+ 364 5017
= 10974 1
+ 5 2458
= 10976 8
refl 10838
law 10978
subst 10977 2616 10431 10967 10979
all 10813
spec 34 127 1072
spec 10981 1 10982
spec 5476 5 10983
subst 10975 10838 10945 10980 10984
= 10937 2526
refl 5485
law 10987
subst 10986 8 13 5276 10988
subst 10938 10973 10945 10985 10989
subst 10938 10945 5794 10972 10990
subst 10939 2616 112 10944 10991
subst 10938 113 17 10500 10992
mp 10935 10936 10993
intro 10994
mp 9825 1072 10995
intro 10996
gen 10997
mp 116 1072 10998
intro 10999
dne 11000
mp 4510 1072 11001
intro 11002
gen 11003
mp 116 1072 11004
intro 11005
dne 11006
intro 11007
intro 11008
gen 11009
gen 11010
gen 11011
mp 126 10934 11012
intro 11013
= 7667 1
spec 106 0 1072
= 7669 1
subst 11017 5 1 1072 7673
mp 11015 11016 11018
intro 11019
intro 11020
gen 11021
gen 11022
mp 111 11014 11023
intro 11024
= 7694 193
spec 100 51 1072
= 1 6
subst 11028 193 216 7713 10227
subst 7698 216 193 11029 7696
mp 11026 11027 11030
intro 11031
gen 11032
mp 103 11025 11033
intro 11034
spec 95 1 1072
spec 3 1 1072
mp 3 11036 11037
intro 11038
gen 11039
mp 98 11035 11040
intro 11041
= 7699 1
spec 90 0 1072
mp 11043 11044 7703
intro 11045
gen 11046
mp 93 11042 11047
intro 11048
* 69 193
* 5 193
* 17 11051
= 11050 11052
imp 84 11053
all 11054
* 59 0
* 1 0
* 5 11057
= 11056 11058
ind 84
* 69 0
= 11061 1
* 5 0
* 17 0
= 11064 70
= 1 11063
mul0 1
law 11067
refl 11057
law 11069
subst 11066 11057 0 11068 11070
refl 11063
law 11072
subst 11065 0 11057 11071 11073
= 1 11064
mul0 5
law 11076
subst 11075 11063 0 11077 11073
subst 9229 11063 11058 11074 11078
mul0 59
law 11080
subst 11062 0 11058 11079 11081
mp 11059 11060 11082
* 348 6
= 11084 1
+ 82 69
* 348 5
+ 11087 348
= 11088 1
+ 83 69
+ 8388 348
= 11091 1
+ 59 5
* 17 11093
+ 69 17
* 112 11095
= 11096 238
* 17 6
= 1 11098
mulS 5 1
law 11100
refl 11051
law 11102
subst 11099 11051 11093 11101 11103
refl 11094
law 11105
subst 11097 11093 11051 11104 11106
= 1 11096
+ 69 1
* 112 11109
+ 8388 238
= 11110 11111
spec 5930 59 5931
spec 11112 5 11113
subst 11108 11094 11090 11114 11106
subst 11092 11094 11052 11107 11115
= 11088 7447
refl 11086
law 11118
subst 11117 82 83 1072 11119
subst 11089 11090 11052 11116 11120
mulS 69 1
law 11122
subst 11085 11086 11052 11121 11123
intro 11124
gen 11125
mp 11055 11083 11126
gen 11127
gen 11128
mp 87 11049 11129
intro 11130
+ 112 17
* 11132 5
= 11133 1
* 1 18
* 5 11132
= 11136 1
+ 7050 64
+ 5702 5726
= 11139 1
+ 70 64
+ 148 5726
+ 148 1
= 11142 11143
spec 66 1 1072
spec 65 5 11145
refl 11141
law 11147
subst 11144 64 59 11146 11148
+ 1 5726
= 11139 11150
spec 65 17 11145
refl 11138
law 11153
subst 11151 7050 70 11152 11154
subst 11140 11141 77 11149 11155
* 5 113
+ 5702 59
= 11157 11158
spec 73 17 5113
spec 11159 5 11160
subst 11137 11138 77 11156 11161
* 11132 1
* 1 11132
= 11163 11164
spec 66 18 1072
spec 11165 1 11166
subst 11134 11135 77 11162 11167
gen 11168
gen 11169
gen 11170
mp 81 11131 11171
intro 11172
* 17 10251
* 17 193
+ 69 11175
= 11174 11176
imp 72 11177
all 11178
* 5 7699
+ 59 11063
= 11180 11181
ind 72
* 17 7667
= 11184 1
= 69 1
+ 59 0
+ 69 0
= 11188 11109
refl 11187
law 11190
subst 11189 0 11063 11078 11191
= 1 11188
add0 59
law 11194
subst 11193 11187 59 11195 11191
subst 11186 11187 11181 11192 11196
= 11184 70
refl 11180
law 11199
subst 11198 7699 1 7703 11200
subst 11185 59 11181 11197 11201
mp 11182 11183 11202
* 112 10265
= 11204 1
* 17 9
s 18
* 112 11207
= 11208 1
+ 68 17
* 112 18
+ 11211 112
= 11212 1
+ 71 17
+ 348 148
+ 11215 112
= 11216 1
+ 70 17
+ 69 11218
+ 148 112
+ 348 11220
+ 348 1
= 11221 11222
* 112 6
= 1 11224
mulS 17 1
law 11226
refl 11175
law 11228
subst 11225 11175 11218 11227 11229
refl 11219
law 11231
subst 11223 11218 11175 11230 11232
+ 11215 1
+ 348 11143
= 11234 11235
+ 5697 5
+ 11237 1
+ 5697 8
= 11238 11239
all 11240
spec 23 69 1072
spec 11241 70 11242
spec 11236 17 11243
subst 11217 11219 11176 11233 11244
= 11212 2814
refl 11210
law 11247
subst 11246 68 71 1072 11248
subst 11213 11214 11176 11245 11249
mulS 17 8
law 11251
subst 11209 11210 11176 11250 11252
= 11204 238
addS 5 1
law 11255
refl 11174
law 11257
subst 11254 10251 9 11256 11258
subst 11205 11206 11176 11253 11259
intro 11260
gen 11261
mp 11179 11203 11262
gen 11263
gen 11264
mp 75 11173 11265
intro 11266
= 11051 9255
imp 65 11268
all 11269
= 11057 48
ind 65
= 11063 1
* 0 5
= 1 11274
spec 49 1 1072
refl 48
law 11277
subst 11275 48 0 11276 11278
subst 11273 0 48 11279 11068
mp 11271 11272 11280
= 11098 1
= 11095 1
+ 64 5
* 6 17
= 1 11285
spec 62 1 1072
spec 61 5 11287
refl 9255
law 11289
subst 11286 9255 11284 11288 11290
= 11095 42
refl 11093
law 11293
subst 11292 59 64 1072 11294
subst 11283 11284 9255 11291 11295
subst 11282 11093 9255 11296 11101
intro 11297
gen 11298
mp 11270 11281 11299
gen 11300
mp 67 11267 11301
intro 11302
* 6 193
+ 11051 193
= 11304 11305
imp 61 11306
all 11307
+ 11057 0
= 9374 11309
ind 61
= 9378 1
+ 11063 0
= 1 11313
add0 11057
law 11315
refl 11309
law 11317
subst 11314 11309 11057 11316 11318
subst 9229 11057 11309 11319 11071
subst 11312 0 11309 11320 9382
mp 11310 11311 11321
* 168 6
= 11323 1
+ 7922 168
= 11325 1
+ 60 6
+ 69 5
+ 11328 168
= 11329 1
+ 60 5
s 11331
+ 11328 17
s 11333
= 11334 1
+ 11093 1
s 11336
+ 11095 5
s 11338
= 11339 1
+ 11093 193
+ 11095 6
= 11342 10253
refl 11341
law 11344
subst 11343 11093 11051 11104 11345
= 1 11342
addS 11093 1
law 11348
subst 11347 11341 11337 11349 11345
subst 11340 11341 11305 11346 11350
= 11334 193
+ 11328 1
+ 11109 5
= 11353 11354
+ 445 1
+ 11222 5
= 11356 11357
all 11358
spec 29 59 1072
spec 11359 1 11360
spec 11355 5 11361
refl 11332
law 11363
subst 11352 11331 11336 11362 11364
subst 11335 11337 11305 11351 11365
addS 60 5
law 11367
subst 11330 11332 11305 11366 11368
= 11325 10257
subst 11370 58 60 1072 9506
subst 11326 11327 11305 11369 11371
mulS 6 1
law 11373
subst 11324 9504 11305 11372 11374
intro 11375
gen 11376
mp 11308 11322 11377
gen 11378
mp 63 11303 11379
intro 11380
* 51 193
= 11382 193
imp 56 11383
all 11384
* 51 0
= 11386 0
ind 56
mul0 51
law 11389
mp 11387 11388 11390
* 51 6
= 11392 1
+ 55 51
+ 5535 51
= 11395 1
+ 55 0
s 11397
+ 5535 0
s 11399
= 11400 1
s 55
s 5535
= 11403 193
refl 11402
law 11405
subst 11404 55 1 1072 11406
= 11400 193
add0 55
law 11409
refl 11398
law 11411
subst 11408 11397 55 11410 11412
subst 11401 11402 193 11407 11413
addS 55 0
law 11415
subst 11396 11398 193 11414 11416
mulS 51 1
law 11418
subst 11393 11394 193 11417 11419
intro 11420
gen 11421
mp 11385 11391 11422
mp 57 11381 11423
intro 11424
= 5059 1
+ 11057 1
+ 11063 5
= 11428 1
= 11428 13
refl 11427
law 11431
subst 11430 11057 0 11068 11432
subst 11429 2 1 11037 11433
mulS 1 0
law 11435
subst 11426 11427 1 11434 11436
gen 11437
mp 54 11425 11438
intro 11439
* 0 193
= 11441 0
imp 49 11442
all 11443
* 0 0
= 11445 0
ind 49
mul0 0
law 11448
mp 11446 11447 11449
* 0 6
= 11451 1
+ 48 0
+ 11274 0
= 11454 1
add0 48
law 11456
subst 11455 48 0 1072 11457
mulS 0 1
law 11459
subst 11452 11453 0 11458 11460
intro 11461
gen 11462
mp 11444 11450 11463
mp 50 11440 11464
intro 11465
= 113 25
imp 11467 1221
= 128 8
= 127 5
imp 11469 11470
all 11471
spec 40 17 1072
spec 11472 5 11473
spec 11468 1 11474
= 135 1
= 10313 1
spec 14 5 7695
subst 11477 13 8 11478 1072
subst 11476 42 8 11479 10349
mp 36 11475 11480
intro 11481
gen 11482
gen 11483
gen 11484
mp 47 11466 11485
intro 11486
+ 17 193
= 11488 10251
imp 11489 37
imp 38 11490
all 11491
= 7667 7699
imp 11493 104
ind 38
subst 11017 7699 1 7703 1072
subst 2004 7667 1 11496 10270
intro 11497
mp 11494 11495 11498
= 10308 9
inj 25 8
law 11501
+ 112 6
= 11503 1
subst 11504 10251 9 11256 1072
= 1 11503
addS 17 1
law 11507
refl 11488
law 11509
subst 11506 11488 10308 11508 11510
subst 10311 11488 9 11505 11511
mp 11500 11502 11512
mp 36 1072 11513
intro 11514
intro 11515
gen 11516
mp 11492 11499 11517
gen 11518
gen 11519
mp 41 11487 11520
intro 11521
+ 112 18
= 11523 1
+ 11132 5
= 11525 1
+ 5017 1
+ 17 112
+ 11528 1
= 11529 5772
spec 4965 17 4966
spec 11530 1 11531
= 11525 13
spec 2815 5 2816
refl 19
law 11535
subst 11533 18 5017 11534 11536
subst 11526 11527 31 11532 11537
= 1 11525
+ 11132 1
= 11540 5771
spec 5796 5 5797
spec 11541 1 11542
subst 11539 19 20 11543 11536
subst 11524 19 31 11538 11544
gen 11545
gen 11546
gen 11547
mp 35 11522 11548
intro 11549
+ 17 13
+ 135 17
= 1 11552
spec 5796 1 5797
spec 4964 5 11554
refl 26
law 11556
subst 11553 26 11551 11555 11557
= 11523 113
refl 20
law 11560
subst 11559 8 13 5276 11561
subst 11524 11551 26 11558 11562
subst 11526 20 26 11563 11543
gen 11564
gen 11565
gen 11566
mp 30 11550 11567
intro 11568
+ 18 193
+ 17 10251
= 11570 11571
imp 21 11572
all 11573
+ 8 0
+ 5 7699
= 11575 11576
ind 21
+ 18 0
= 11579 1
= 18 25
= 1 7667
refl 7699
law 11583
subst 11582 7699 1 7703 11584
refl 8
law 11586
subst 11581 1 7699 11585 11587
add0 8
law 11589
subst 11580 8 11576 11588 11590
mp 11577 11578 11591
+ 11132 6
= 11593 1
s 19
s 11525
= 11596 1
s 20
s 11523
= 11599 1
+ 17 9
+ 112 11207
= 11602 113
= 1 10265
subst 11604 10251 9 11256 10281
refl 11601
law 11606
subst 11603 9 10251 11605 11607
= 1 11602
addS 17 8
law 11610
subst 11609 11601 11598 11611 11607
subst 11600 11601 11571 11608 11612
= 11596 193
refl 11595
law 11615
subst 11614 19 20 1072 11616
subst 11597 11598 11571 11613 11617
addS 18 1
law 11619
subst 11594 11595 11571 11618 11620
intro 11621
gen 11622
mp 11574 11592 11623
gen 11624
gen 11625
mp 24 11569 11626
intro 11627
= 10251 7637
imp 14 11629
all 11630
= 7699 2
ind 14
+ 0 5
= 1 11634
refl 2
law 11636
subst 11635 2 1 11037 11637
subst 11015 1 2 11638 7703
mp 11632 11633 11639
= 11207 1
s 13
= 1 7640
spec 11 1 1072
spec 10 5 11644
subst 11643 7637 11642 11645 7715
= 11207 193
refl 9
law 11648
subst 11647 8 13 1072 11649
subst 11641 11642 7637 11646 11650
subst 10266 9 7637 11651 11256
intro 11652
gen 11653
mp 11631 11640 11654
gen 11655
mp 16 11628 11656
intro 11657
+ 6 193
s 10251
= 11659 11660
imp 10 11661
all 11662
+ 193 0
= 11664 7700
ind 10
+ 6 0
= 11667 1
subst 10202 1 7699 11585 10227
add0 193
law 11670
subst 11668 193 7700 11669 11671
mp 11665 11666 11672
+ 168 6
= 11674 1
s 7
s 7643
= 11677 1
s 9
s 11207
= 11680 193
refl 11679
law 11682
subst 11681 9 10251 11605 11683
= 11677 193
refl 11676
law 11686
subst 11685 7 9 1072 11687
subst 11678 11679 11660 11684 11688
addS 6 1
law 11690
subst 11675 11676 11660 11689 11691
intro 11692
gen 11693
mp 11663 11673 11694
gen 11695
mp 12 11658 11696
intro 11697
+ 0 193
= 11699 193
imp 3 11700
all 11701
+ 0 0
= 11703 0
ind 3
add0 0
law 11706
mp 11704 11705 11707
+ 0 6
= 11709 1
s 2
s 11634
= 11712 193
refl 11711
law 11714
subst 11713 2 1 1072 11715
addS 0 1
law 11717
subst 11710 11711 193 11716 11718
intro 11719
gen 11720
mp 11702 11708 11721
mp 4 11698 11722"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((n9 = n2) → (n8 = n3)) → ((((n9 = n2) → False) → (n8 = n9)) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ (((n9 = n2) → (n8 = n3)) ∧ (((n9 = n2) → False) → (n8 = n9)))))))))))))))) :=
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
