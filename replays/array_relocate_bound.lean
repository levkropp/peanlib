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
  peanis_table% "v n3
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n1
= 15 9
imp 16 5
= 15 0
= 1 9
imp 18 19
imp 18 5
= 1 15
imp 21 22
imp 23 5
imp 20 24
imp 25 5
s 15
+ 27 1
= 28 3
imp 29 5
all 30
imp 31 5
imp 26 32
imp 17 33
imp 14 34
imp 8 35
all 36
all 37
all 38
all 39"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 1 0
bot
imp 76 77
s 1
= 5 79
imp 80 77
all 81
imp 82 77
imp 78 83
all 84
= 25 5
imp 86 77
all 87
imp 88 77
= 5 1
imp 90 77
s 17
+ 92 1
= 93 5
imp 94 77
all 95
imp 96 77
imp 91 97
imp 89 98
all 99
all 100
v n3
= 5 102
imp 103 77
v n4
= 7 105
imp 106 77
all 107
imp 108 77
hyp
v n5
= 7 111
imp 112 77
all 113
imp 114 77
= 1 5
= 1 17
imp 103 117
imp 104 116
imp 119 77
imp 118 120
mp 119 110 110
intro 122
intro 123
mp 121 110 124
intro 125
dne 126
mp 104 127 110
refl 1
law 129
subst 116 1 5 128 130
= 25 105
imp 132 77
all 133
imp 134 77
+ 102 1
= 136 5
imp 137 77
all 138
imp 139 77
= 17 1
imp 141 77
s 102
+ 143 1
= 144 5
imp 145 77
all 146
imp 147 77
imp 142 148
imp 140 149
spec 100 5 110
spec 150 102 151
mp 135 152 110
mp 104 153 110
subst 115 5 1 131 154
mp 109 110 155
intro 156
mp 118 110 110
intro 158
intro 159
mp 121 110 160
intro 161
dne 162
mp 103 163 110
subst 116 1 17 164 130
= 17 102
imp 166 77
= 136 105
imp 168 77
all 169
imp 170 77
+ 105 1
= 172 5
imp 173 77
all 174
imp 175 77
= 102 1
imp 177 77
s 105
+ 179 1
= 180 5
imp 181 77
all 182
imp 183 77
imp 178 184
imp 176 185
spec 100 17 110
spec 186 102 187
mp 171 188 110
= 5 17
= 1 102
refl 17
law 192
subst 191 17 102 110 193
subst 141 102 17 194 110
mp 190 110 195
intro 196
mp 167 189 197
subst 115 17 1 165 198
mp 109 110 199
intro 200
mp 104 157 201
intro 202
dne 203
intro 204
intro 205
intro 206
intro 207
gen 208
gen 209
gen 210
gen 211
intro 212
= 144 17
imp 214 77
all 215
imp 216 77
spec 84 1 110
mp 78 218 110
= 180 102
imp 220 77
all 221
imp 222 77
spec 221 1 110
+ 179 5
= 225 1
+ 102 5
+ 105 17
= 1 228
refl 227
law 230
subst 229 227 17 110 231
subst 191 17 227 232 193
= 225 172
refl 5
law 235
subst 117 5 79 110 236
+ 1 102
+ 39 238
+ 102 79
+ 105 6
= 1 241
= 241 1
+ 39 1
+ 102 244
+ 39 5
+ 105 246
= 247 1
+ 39 136
+ 105 5
+ 39 250
= 251 244
+ 1 105
= 172 253
spec 15 102 110
spec 254 1 255
refl 249
law 257
subst 252 136 238 256 258
+ 105 244
+ 39 172
= 260 261
+ 111 8
+ 111 1
+ 5 264
= 263 265
all 266
spec 34 102 110
spec 267 39 268
spec 262 1 269
subst 248 249 239 259 270
= 241 172
= 6 1
+ 1 39
spec 15 1 110
spec 14 39 275
+ 5 39
= 1 277
= 277 1
+ 1 0
s 280
+ 5 0
s 282
= 283 79
add0 1
law 285
refl 281
law 287
subst 284 280 1 286 288
addS 1 0
law 290
subst 279 281 79 289 291
refl 274
law 293
subst 278 274 79 292 294
subst 273 274 244 276 295
refl 240
law 297
subst 272 79 244 296 298
subst 243 245 239 271 299
subst 242 240 239 300 298
+ 39 102
+ 302 1
+ 39 105
+ 304 5
= 305 1
+ 304 1
= 307 261
+ 246 1
+ 39 8
= 309 310
all 311
spec 23 39 110
spec 312 102 313
spec 308 1 314
subst 306 249 239 259 315
= 225 13
= 179 1
+ 102 39
spec 254 39 255
+ 105 39
= 1 321
= 321 1
+ 102 0
s 324
+ 105 0
s 326
= 327 79
add0 102
law 329
refl 325
law 331
subst 328 324 102 330 332
addS 102 0
law 334
subst 323 325 143 333 335
refl 319
law 337
subst 322 319 143 336 338
subst 318 319 302 320 339
refl 144
law 341
subst 317 143 302 340 342
subst 226 303 239 316 343
subst 226 239 240 301 344
subst 234 79 5 237 345
subst 226 227 17 233 346
mp 214 224 347
intro 348
mp 223 110 349
intro 350
gen 351
mp 82 219 352
intro 353
dne 354
mp 217 110 355
intro 356
= 17 5
= 102 136
subst 116 1 0 110 130
= 1 324
+ 17 0
add0 17
law 363
refl 362
law 365
subst 361 362 17 364 366
subst 359 0 1 360 367
subst 177 25 5 110 368
mp 358 110 369
intro 370
dne 371
mp 217 110 372
intro 373
mp 78 357 374
intro 375
dne 376
mp 217 110 377
intro 378
gen 379
mp 88 110 380
intro 381
dne 382
intro 383
intro 384
gen 385
gen 386
mp 101 213 387
intro 388
= 79 0
imp 390 77
= 6 79
imp 392 77
all 393
imp 394 77
imp 391 395
imp 84 396
all 397
= 0 0
imp 399 77
= 0 79
imp 401 77
all 402
imp 403 77
imp 400 404
ind 84
refl 0
law 407
mp 399 110 408
intro 409
dne 410
intro 411
mp 405 406 412
= 79 79
spec 393 1 110
refl 79
law 416
mp 414 415 417
intro 418
intro 419
intro 420
gen 421
mp 398 413 422
mp 85 389 423
intro 424
* 57 79
* 5 79
* 17 427
= 426 428
imp 72 429
all 430
* 47 0
* 1 0
* 5 433
= 432 434
ind 72
* 57 0
= 437 1
= 0 1
* 5 0
* 17 0
= 441 58
= 1 440
mul0 1
law 444
refl 433
law 446
subst 443 433 0 445 447
refl 440
law 449
subst 442 0 433 448 450
= 1 441
mul0 5
law 453
subst 452 440 0 454 450
subst 439 440 434 451 455
mul0 47
law 457
subst 438 0 434 456 458
mp 435 436 459
* 102 17
* 461 6
= 462 1
+ 70 57
* 461 5
+ 465 461
= 466 1
+ 71 57
* 102 57
+ 469 461
= 470 1
+ 47 5
* 17 472
+ 57 17
* 102 474
* 102 1
= 475 476
* 17 6
= 1 478
mulS 5 1
law 480
refl 427
law 482
subst 479 427 472 481 483
refl 473
law 485
subst 477 472 427 484 486
= 1 475
+ 57 1
* 102 489
+ 469 476
= 490 491
* 105 8
* 105 5
* 105 1
+ 494 495
= 493 496
all 497
spec 62 17 110
spec 498 47 499
spec 492 5 500
subst 488 473 468 501 486
subst 471 473 428 487 502
+ 1 461
= 466 504
refl 464
law 506
subst 505 70 71 110 507
subst 467 468 428 503 508
mulS 57 1
law 510
subst 463 464 428 509 511
intro 512
gen 513
mp 431 460 514
gen 515
gen 516
mp 75 425 517
intro 518
+ 102 17
* 520 5
= 521 1
* 1 18
* 5 520
= 524 1
* 1 17
+ 526 52
* 5 102
* 5 17
+ 528 529
= 530 1
+ 58 52
* 102 5
+ 533 529
+ 533 1
= 534 535
spec 54 1 110
spec 53 5 537
refl 532
law 539
subst 536 52 47 538 540
+ 1 529
= 530 542
spec 53 17 537
refl 527
law 545
subst 543 526 58 544 546
subst 531 532 65 541 547
* 5 136
+ 528 47
= 549 550
spec 62 1 110
spec 61 17 552
spec 551 5 553
subst 525 527 65 548 554
* 520 1
* 1 520
= 556 557
spec 54 18 110
spec 558 1 559
subst 522 523 65 555 560
gen 561
gen 562
gen 563
mp 69 519 564
intro 565
+ 5 79
* 17 567
* 17 79
+ 57 569
= 568 570
imp 60 571
all 572
* 5 280
+ 47 440
= 574 575
ind 60
* 17 282
= 578 1
= 57 1
+ 47 0
+ 57 0
= 582 489
refl 581
law 584
subst 583 0 440 455 585
= 1 582
add0 47
law 588
subst 587 581 47 589 585
subst 580 581 575 586 590
= 578 58
refl 574
law 593
subst 592 280 1 286 594
subst 579 47 575 591 595
mp 576 577 596
+ 17 6
* 102 598
= 599 1
* 17 9
s 18
* 102 602
= 603 1
+ 56 17
* 102 18
+ 606 102
= 607 1
+ 59 17
+ 461 533
+ 610 102
= 611 1
+ 58 17
+ 57 613
+ 533 102
+ 461 615
+ 461 1
= 616 617
* 102 6
= 1 619
mulS 17 1
law 621
refl 569
law 623
subst 620 569 613 622 624
refl 614
law 626
subst 618 613 569 625 627
+ 610 1
+ 461 535
= 629 630
* 105 102
+ 632 5
+ 633 1
+ 632 8
= 634 635
all 636
spec 23 57 110
spec 637 58 638
spec 631 17 639
subst 612 614 570 628 640
= 607 238
refl 605
law 643
subst 642 56 59 110 644
subst 608 609 570 641 645
mulS 17 8
law 647
subst 604 605 570 646 648
= 599 476
addS 5 1
law 651
refl 568
law 653
subst 650 567 9 652 654
subst 600 601 570 649 655
intro 656
gen 657
mp 573 597 658
gen 659
gen 660
mp 63 566 661
intro 662
* 79 5
= 427 664
imp 53 665
all 666
= 433 36
ind 53
= 440 1
* 0 5
= 1 671
spec 37 1 110
refl 36
law 674
subst 672 36 0 673 675
subst 670 0 36 676 445
mp 668 669 677
= 478 1
= 474 1
+ 52 5
* 6 17
= 1 682
spec 50 1 110
spec 49 5 684
refl 664
law 686
subst 683 664 681 685 687
+ 1 17
= 474 689
refl 472
law 691
subst 690 47 52 110 692
subst 680 681 664 688 693
subst 679 472 664 694 481
intro 695
gen 696
mp 667 678 697
gen 698
mp 55 663 699
intro 700
* 6 79
+ 427 79
= 702 703
imp 49 704
all 705
* 79 0
+ 433 0
= 707 708
ind 49
* 6 0
= 711 1
+ 440 0
= 1 713
add0 433
law 715
refl 708
law 717
subst 714 708 433 716 718
subst 439 433 708 719 448
mul0 79
law 721
subst 712 0 708 720 722
mp 709 710 723
* 92 6
= 725 1
+ 46 6
* 92 5
+ 728 92
= 729 1
+ 48 6
+ 57 5
+ 732 92
= 733 1
+ 48 5
s 735
+ 732 17
s 737
= 738 1
+ 472 1
s 740
+ 474 5
s 742
= 743 1
+ 472 79
+ 474 6
+ 1 6
= 746 747
refl 745
law 749
subst 748 472 427 484 750
= 1 746
addS 472 1
law 753
subst 752 745 741 754 750
subst 744 745 703 751 755
= 738 79
+ 732 1
+ 489 5
= 758 759
+ 461 5
+ 761 1
+ 617 5
= 762 763
all 764
spec 29 47 110
spec 765 1 766
spec 760 5 767
refl 736
law 769
subst 757 735 740 768 770
subst 739 741 703 756 771
addS 48 5
law 773
subst 734 736 703 772 774
+ 1 92
= 729 776
refl 727
law 778
subst 777 46 48 110 779
subst 730 731 703 775 780
mulS 6 1
law 782
subst 726 727 703 781 783
intro 784
gen 785
mp 706 724 786
gen 787
mp 51 701 788
intro 789
* 39 79
= 791 79
imp 44 792
all 793
* 39 0
= 795 0
ind 44
mul0 39
law 798
mp 796 797 799
* 39 6
= 801 1
+ 43 39
* 39 5
+ 804 39
= 805 1
+ 43 0
s 807
+ 804 0
s 809
= 810 1
s 43
s 804
= 813 79
refl 812
law 815
subst 814 43 1 110 816
= 810 79
add0 43
law 819
refl 808
law 821
subst 818 807 43 820 822
subst 811 812 79 817 823
addS 43 0
law 825
subst 806 808 79 824 826
mulS 39 1
law 828
subst 802 803 79 827 829
intro 830
gen 831
mp 794 800 832
mp 45 790 833
intro 834
* 5 39
= 836 1
+ 433 1
+ 440 5
= 839 1
spec 3 1 110
= 839 13
refl 838
law 843
subst 842 433 0 445 844
subst 840 2 1 841 845
mulS 1 0
law 847
subst 837 838 1 846 848
gen 849
mp 42 835 850
intro 851
* 0 79
= 853 0
imp 37 854
all 855
* 0 0
= 857 0
ind 37
mul0 0
law 860
mp 858 859 861
* 0 6
= 863 1
+ 36 0
+ 671 0
= 866 1
add0 36
law 868
subst 867 36 0 110 869
mulS 0 1
law 871
subst 864 865 0 870 872
intro 873
gen 874
mp 856 862 875
mp 38 852 876
intro 877
+ 102 18
= 879 1
+ 520 5
= 881 1
+ 5 17
+ 883 1
+ 17 102
+ 885 1
+ 17 136
= 886 887
+ 227 1
+ 102 8
= 889 890
all 891
spec 23 5 110
spec 892 17 893
spec 888 1 894
= 881 13
= 136 238
spec 15 17 110
spec 897 5 898
refl 19
law 900
subst 896 18 883 899 901
subst 882 884 31 895 902
= 1 881
+ 520 1
+ 102 25
= 905 906
+ 250 1
+ 105 8
= 908 909
all 910
spec 23 17 110
spec 911 5 912
spec 907 1 913
subst 904 19 20 914 901
subst 880 19 31 903 915
gen 916
gen 917
gen 918
mp 35 878 919
intro 920
+ 17 13
+ 227 17
= 1 923
spec 911 1 912
spec 891 5 925
refl 26
law 927
subst 924 26 922 926 928
= 879 136
= 25 689
spec 15 5 110
spec 931 1 932
refl 20
law 934
subst 930 8 13 933 935
subst 880 922 26 929 936
subst 882 20 26 937 914
gen 938
gen 939
gen 940
mp 30 921 941
intro 942
+ 18 79
+ 17 567
= 944 945
imp 21 946
all 947
+ 8 0
+ 5 280
= 949 950
ind 21
+ 18 0
= 953 1
= 18 25
= 1 282
refl 280
law 957
subst 956 280 1 286 958
refl 8
law 960
subst 955 1 280 959 961
add0 8
law 963
subst 954 8 950 962 964
mp 951 952 965
+ 520 6
= 967 1
s 19
s 881
= 970 1
s 20
s 879
= 973 1
+ 17 9
+ 102 602
= 976 136
= 1 598
refl 567
law 979
subst 978 567 9 652 980
refl 975
law 982
subst 977 9 567 981 983
= 1 976
addS 17 8
law 986
subst 985 975 972 987 983
subst 974 975 945 984 988
= 970 79
refl 969
law 991
subst 990 19 20 110 992
subst 971 972 945 989 993
addS 18 1
law 995
subst 968 969 945 994 996
intro 997
gen 998
mp 948 966 999
gen 1000
gen 1001
mp 24 943 1002
intro 1003
+ 79 5
= 567 1005
imp 14 1006
all 1007
= 280 2
ind 14
= 282 1
+ 0 5
= 1 1012
refl 2
law 1014
subst 1013 2 1 841 1015
subst 1011 1 2 1016 286
mp 1009 1010 1017
= 598 1
= 602 1
s 13
+ 6 17
= 1 1022
spec 11 1 110
spec 10 5 1024
refl 1005
law 1026
subst 1023 1005 1021 1025 1027
= 602 79
refl 9
law 1030
subst 1029 8 13 110 1031
subst 1020 1021 1005 1028 1032
subst 1019 9 1005 1033 652
intro 1034
gen 1035
mp 1008 1018 1036
gen 1037
mp 16 1004 1038
intro 1039
+ 6 79
s 567
= 1041 1042
imp 10 1043
all 1044
+ 79 0
= 1046 281
ind 10
+ 6 0
= 1049 1
subst 392 1 280 959 417
add0 79
law 1052
subst 1050 79 281 1051 1053
mp 1047 1048 1054
+ 92 6
= 1056 1
s 7
+ 92 5
s 1059
= 1060 1
s 9
s 602
= 1063 79
refl 1062
law 1065
subst 1064 9 567 981 1066
= 1060 79
refl 1058
law 1069
subst 1068 7 9 110 1070
subst 1061 1062 1042 1067 1071
addS 6 1
law 1073
subst 1057 1058 1042 1072 1074
intro 1075
gen 1076
mp 1045 1055 1077
gen 1078
mp 12 1040 1079
intro 1080
+ 0 79
= 1082 79
imp 3 1083
all 1084
+ 0 0
= 1086 0
ind 3
add0 0
law 1089
mp 1087 1088 1090
+ 0 6
= 1092 1
s 2
s 1012
= 1095 79
refl 1094
law 1097
subst 1096 2 1 110 1098
addS 0 1
law 1100
subst 1093 1094 79 1099 1101
intro 1102
gen 1103
mp 1085 1091 1104
mp 4 1081 1105"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (((n2 = n1) → False) → (((((n2 = n0) → (n3 = n1)) → ((((n2 = n0) → False) → (n3 = n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((∃ n4 : Nat, ((n2 + n4) = n0)) → (((n2 = n1) → False) → ((((n2 = n0) → (n3 = n1)) ∧ (((n2 = n0) → False) → (n3 = n2))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)))))))))) :=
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
