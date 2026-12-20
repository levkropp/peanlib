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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
v n7
* 11 12
s 13
= 3 14
imp 15 6
all 16
imp 17 6
v n8
* 2 14
+ 20 0
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
v n5
= 2 29
v n4
= 0 31
imp 30 32
imp 30 6
= 0 2
imp 34 35
imp 36 6
imp 33 37
imp 38 6
imp 39 6
imp 28 40
imp 41 6
imp 42 6
all 43
imp 44 6
imp 45 6
all 46
imp 47 6
imp 9 48
all 49
s 4
+ 51 2
= 52 29
imp 53 6
all 54
imp 55 6
* 51 10
s 57
= 3 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 0
= 31 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
v n9
* 11 72
s 73
= 3 74
imp 75 6
all 76
imp 77 6
v n10
* 2 74
+ 80 0
= 79 81
imp 82 6
all 83
imp 84 6
imp 85 6
imp 78 86
imp 87 6
= 2 12
v n6
= 0 90
imp 89 91
imp 89 6
imp 93 35
imp 94 6
imp 92 95
imp 96 6
imp 97 6
imp 88 98
imp 99 6
imp 100 6
all 101
imp 102 6
imp 71 103
imp 56 104
all 105
all 106
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 50 113
all 114
all 115
all 116
all 117
all 118"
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
= 7 168
imp 833 89
all 834
imp 835 89
imp 836 789
all 837
= 169 563
imp 839 89
all 840
imp 841 89
imp 842 822
all 843
all 844
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 838 851
imp 832 852
all 853
= 7 0
imp 855 89
all 856
imp 857 89
* 283 512
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 519 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 1 127
= 5 112
imp 874 875
imp 874 89
imp 877 104
imp 878 89
imp 876 879
imp 880 89
imp 881 89
imp 873 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 858 890
all 891
= 169 0
imp 893 89
all 894
imp 895 89
* 283 690
s 897
= 7 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 5
= 723 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
= 1 512
= 5 364
imp 912 913
imp 912 89
imp 915 104
imp 916 89
imp 914 917
imp 918 89
imp 919 89
imp 911 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 325 925
imp 896 926
all 927
all 928
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 892 935
ind 832
= 0 318
imp 938 89
all 939
imp 940 89
imp 941 89
imp 307 942
imp 943 89
imp 944 786
imp 896 945
all 946
all 947
imp 948 89
all 949
imp 950 89
hyp
spec 933 0 952
* 168 0
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 0 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 887
imp 896 969
all 970
all 971
spec 949 0 952
= 169 17
imp 974 89
all 975
imp 976 89
spec 181 5 952
= 2 17
imp 979 89
all 980
imp 981 89
= 665 0
imp 983 89
all 984
imp 985 89
= 665 5
imp 987 89
all 988
imp 989 89
imp 97 990
imp 986 991
= 562 17
imp 993 89
all 994
imp 995 89
= 562 5
imp 997 89
all 998
imp 999 89
imp 108 1000
imp 996 1001
all 1002
spec 125 6 952
spec 1003 0 1004
spec 992 5 1005
mp 896 1006 952
spec 97 5 952
mp 982 1007 1008
mp 977 978 1009
intro 1010
dne 1011
intro 1012
intro 1013
gen 1014
gen 1015
mp 972 973 1016
intro 1017
mp 951 953 1018
intro 1019
intro 1020
mp 936 937 1021
imp 925 89
all 1023
imp 1024 89
imp 287 1025
spec 1026 1 952
= 25 168
imp 1028 89
all 1029
imp 1030 89
imp 121 186
imp 740 1032
= 665 17
imp 1034 89
all 1035
imp 1036 89
imp 108 990
imp 1037 1038
all 1039
spec 125 193 952
spec 1040 5 1041
spec 1033 6 1042
mp 379 1043 952
spec 102 5 952
mp 1031 1044 1045
mp 836 1027 1046
intro 1047
gen 1048
mp 791 952 1049
s 512
= 169 1051
imp 1052 89
all 1053
imp 1054 89
* 283 798
s 1056
= 7 1057
imp 1058 89
all 1059
imp 1060 89
v n11
* 1 1057
+ 1063 5
= 1062 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1061 1069
imp 1070 89
= 1 690
= 5 519
imp 1072 1073
imp 1072 89
imp 1075 104
imp 1076 89
imp 1074 1077
imp 1078 89
imp 1079 89
imp 1071 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 325 1085
imp 1055 1086
all 1087
all 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
s 519
= 169 1096
imp 1097 89
all 1098
imp 1099 89
* 283 1062
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
v n12
* 1 1102
+ 1108 5
= 1107 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1106 1114
imp 1115 89
= 1 723
= 5 690
imp 1117 1118
imp 1117 89
imp 1120 104
imp 1121 89
imp 1119 1122
imp 1123 89
imp 1124 89
imp 1116 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 325 1130
imp 1100 1131
all 1132
all 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
* 563 690
s 1141
= 7 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 5
= 723 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 920
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
= 665 283
imp 1163 89
all 1164
imp 1165 89
= 7 561
imp 1167 89
all 1168
imp 1169 89
imp 821 89
all 1171
imp 1172 89
imp 1170 1173
spec 1174 17 952
spec 92 168 952
mp 1166 1175 1176
s 690
= 169 1178
imp 1179 89
all 1180
imp 1181 89
* 283 1107
s 1183
= 7 1184
imp 1185 89
all 1186
imp 1187 89
v n13
* 1 1184
+ 1190 5
= 1189 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1188 1196
imp 1197 89
= 1 798
= 5 723
imp 1199 1200
imp 1199 89
imp 1202 104
imp 1203 89
imp 1201 1204
imp 1205 89
imp 1206 89
imp 1198 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 325 1212
imp 1182 1213
all 1214
all 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
* 1051 5
s 1223
= 665 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 112
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
= 169 690
imp 1238 89
all 1239
imp 1240 89
imp 528 325
imp 1241 1242
all 1243
all 1244
imp 1245 89
imp 1237 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
* 1096 5
s 1254
= 665 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 112
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
= 169 723
imp 1269 89
all 1270
imp 1271 89
imp 1272 700
all 1273
all 1274
imp 1275 89
imp 1268 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 732 325
imp 683 1285
all 1286
all 1287
imp 1288 89
imp 679 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
= 798 692
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 689 1303
imp 1304 89
imp 1305 325
imp 683 1306
all 1307
all 1308
imp 1309 89
imp 679 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
all 1318
all 1319
spec 715 17 952
spec 1320 5 1321
spec 1298 112 1322
spec 1284 1 1323
s 723
= 169 1325
imp 1326 89
all 1327
imp 1328 89
* 283 1189
s 1330
= 7 1331
imp 1332 89
all 1333
imp 1334 89
v n14
* 1 1331
+ 1337 5
= 1336 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1335 1343
imp 1344 89
= 1 1062
= 5 798
imp 1346 1347
imp 1346 89
imp 1349 104
imp 1350 89
imp 1348 1351
imp 1352 89
imp 1353 89
imp 1345 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 325 1359
imp 1329 1360
all 1361
all 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
s 798
= 169 1370
imp 1371 89
all 1372
imp 1373 89
* 283 1336
s 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
v n15
* 1 1376
+ 1382 5
= 1381 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1380 1388
imp 1389 89
= 1 1107
= 5 1062
imp 1391 1392
imp 1391 89
imp 1394 104
imp 1395 89
imp 1393 1396
imp 1397 89
imp 1398 89
imp 1390 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 325 1404
imp 1374 1405
all 1406
all 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 364 318
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 307 1419
imp 1420 89
imp 1421 1359
imp 1329 1422
all 1423
all 1424
imp 1425 89
all 1426
imp 1427 89
spec 1412 5 952
spec 1426 1 952
imp 1073 89
= 665 723
imp 1432 89
all 1433
imp 1434 89
* 561 1189
s 1436
= 7 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 5
= 1336 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 1354
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 772 1455
imp 1435 1456
= 169 798
imp 1458 89
all 1459
imp 1460 89
imp 732 1404
imp 1461 1462
all 1463
spec 1464 5 952
spec 1457 1 1465
mp 1241 1466 952
= 7 381
imp 1468 89
all 1469
imp 1470 89
* 1 381
+ 1472 5
= 512 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
imp 732 1480
imp 1461 1481
all 1482
all 1483
= 169 1062
imp 1485 89
all 1486
imp 1487 89
* 168 723
s 1489
= 7 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 5
= 798 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 528
imp 1488 1504
all 1505
all 1506
imp 624 772
imp 1435 1508
imp 1507 1509
= 169 1107
imp 1511 89
all 1512
imp 1513 89
* 168 798
s 1515
= 7 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 5
= 1062 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 699
imp 1514 1530
all 1531
all 1532
imp 1480 732
imp 1461 1534
imp 1533 1535
all 1536
* 168 1062
s 1538
= 7 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 5
= 1107 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 732
imp 511 1553
all 1554
all 1555
imp 528 1503
imp 740 1557
imp 1556 1558
all 1559
all 1560
* 168 1107
s 1562
= 7 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 5
= 1189 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
= 798 521
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 518 1581
imp 1582 89
imp 1576 1583
imp 511 1584
all 1585
all 1586
= 690 643
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 641 1592
imp 1593 89
imp 1594 1529
imp 740 1595
imp 1587 1596
all 1597
all 1598
all 1599
* 168 1189
s 1601
= 7 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 5
= 1336 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 528
imp 511 1616
all 1617
all 1618
imp 747 1552
imp 740 1620
imp 1619 1621
all 1622
all 1623
all 1624
all 1625
= 1381 725
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 722 1631
imp 1632 89
imp 1633 528
imp 511 1634
all 1635
all 1636
= 1189 521
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 518 1642
imp 1643 89
imp 747 1644
imp 740 1645
imp 1637 1646
all 1647
all 1648
all 1649
all 1650
all 1651
spec 756 512 952
spec 1652 364 1653
spec 1626 112 1654
spec 1600 17 1655
spec 1561 519 1656
spec 1537 5 1657
spec 1510 1 1658
mp 1484 1659 952
mp 1241 1660 952
mp 325 1661 952
mp 528 1467 1662
intro 1663
= 25 690
imp 1665 89
all 1666
imp 1667 89
= 17 1
imp 1669 89
imp 1670 990
imp 121 1671
spec 210 5 952
spec 1672 519 1673
= 665 6
imp 1675 89
all 1676
imp 1677 89
imp 1678 121
spec 252 5 952
spec 1679 519 1680
mp 1182 1681 952
mp 1668 1674 1682
mp 1431 1683 952
mp 1241 1664 1684
mp 1212 952 1685
intro 1686
= 17 798
imp 1346 1688
imp 1349 1669
imp 1690 89
imp 1689 1691
imp 1692 89
imp 1693 89
imp 1615 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 1 17
refl 5
law 1701
subst 1700 5 519 952 1702
* 1370 1189
s 1704
= 7 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 5
= 1336 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 1354
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
* 1178 112
s 1724
= 7 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 5
= 127 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
+ 563 1
= 1739 1725
imp 1740 89
all 1741
imp 1742 89
+ 1730 364
= 127 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
+ 1051 1
* 1325 127
s 1753
= 1752 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 512
= 364 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
= 7 1754
imp 1768 89
all 1769
imp 1770 89
+ 1759 5
= 364 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
= 364 1
imp 1779 1780
imp 1767 1781
* 1370 364
s 1783
= 169 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 17
= 512 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
= 7 1784
imp 1798 89
all 1799
imp 1800 89
+ 1789 5
= 512 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 1809 104
imp 1797 1810
all 1811
= 169 860
imp 1813 89
all 1814
imp 1815 89
+ 865 17
= 519 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 873 104
imp 1824 1825
all 1826
all 1827
= 690 462
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 460 1833
imp 1834 89
= 690 617
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 616 1840
imp 1841 89
imp 1842 104
imp 1835 1843
all 1844
all 1845
all 1846
spec 630 112 952
spec 1847 17 1848
spec 1828 519 1849
spec 1812 127 1850
spec 1782 1 1851
mp 1751 1852 952
= 169 425
imp 1854 89
all 1855
imp 1856 89
* 1 425
+ 1858 17
= 364 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
subst 1866 5 519 952 952
mp 1738 1853 1867
subst 1723 127 1 1868 952
subst 1699 519 5 1703 1869
mp 1212 952 1870
intro 1871
mp 1431 1687 1872
intro 1873
dne 1874
intro 1875
intro 1876
gen 1877
gen 1878
mp 1216 1430 1879
intro 1880
mp 1428 1429 1881
intro 1882
intro 1883
mp 1245 952 952
intro 1885
intro 1886
mp 1247 952 1887
intro 1888
dne 1889
mp 1245 1884 1890
intro 1891
mp 1237 952 952
intro 1893
intro 1894
mp 1247 952 1895
intro 1896
dne 1897
mp 1237 1892 1898
intro 1899
mp 1248 1900 952
mp 1414 952 1901
intro 1902
gen 1903
mp 1250 952 1904
intro 1905
dne 1906
mp 1369 952 1907
intro 1908
gen 1909
mp 1253 1324 1910
intro 1911
dne 1912
mp 1222 952 1913
intro 1914
gen 1915
mp 1162 1177 1916
intro 1917
dne 1918
mp 1140 952 1919
intro 1920
gen 1921
mp 827 952 1922
intro 1923
dne 1924
mp 1095 952 1925
intro 1926
gen 1927
mp 830 1050 1928
intro 1929
dne 1930
intro 1931
intro 1932
gen 1933
mp 854 1022 1934
gen 1935
gen 1936
gen 1937
gen 1938
intro 1939
imp 772 89
all 1941
imp 732 89
all 1943
imp 1944 89
= 798 318
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 307 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
all 1955
spec 335 512 952
spec 1956 364 1957
spec 1945 5 1958
= 169 759
imp 1960 89
all 1961
imp 1962 89
+ 764 17
= 690 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
* 561 690
s 1972
= 7 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 5
= 723 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
= 169 384
imp 1987 89
all 1988
imp 1989 89
* 1 384
+ 1991 17
= 512 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
= 7 384
imp 2000 89
all 2001
imp 2002 89
+ 1991 5
= 512 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
* 561 512
s 2012
= 169 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 17
= 519 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
= 7 2013
imp 2027 89
all 2028
imp 2029 89
+ 2018 5
= 519 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 104
imp 2026 2039
* 563 519
s 2041
= 169 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 17
= 690 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
= 7 2042
imp 2056 89
all 2057
imp 2058 89
+ 2047 5
= 690 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 104
imp 2055 2068
all 2069
= 169 898
imp 2071 89
all 2072
imp 2073 89
+ 903 17
= 723 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 911 104
imp 2082 2083
all 2084
all 2085
= 798 462
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 460 2091
imp 2092 89
= 798 617
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 616 2098
imp 2099 89
imp 2100 104
imp 2093 2101
all 2102
all 2103
all 2104
spec 630 364 952
spec 2105 127 2106
spec 2086 17 2107
spec 2070 1 2108
spec 2040 5 2109
= 665 127
imp 2111 89
all 2112
imp 2113 89
= 562 364
imp 2115 89
all 2116
imp 2117 89
imp 1986 2038
imp 2118 2119
imp 1503 699
imp 683 2121
all 2122
spec 2123 17 952
spec 2120 1 2124
mp 2114 2125 952
mp 772 2126 952
mp 2011 2110 2127
mp 1999 2128 952
subst 1986 1 5 2129 952
mp 1971 952 2130
intro 2131
gen 2132
mp 1942 1959 2133
intro 2134
dne 2135
intro 2136
intro 2137
intro 2138
gen 2139
gen 2140
gen 2141
gen 2142
gen 2143
gen 2144
gen 2145
mp 757 1940 2146
intro 2147
imp 363 268
imp 229 2149
all 2150
+ 364 17
+ 2152 1
= 2153 5
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 89
imp 229 2161
imp 2162 89
imp 2163 89
all 2164
+ 512 112
+ 2166 1
= 2167 5
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 271 2172
imp 2173 89
imp 2174 89
imp 229 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
spec 281 113 952
spec 2180 5 2181
* 563 5
s 2183
= 562 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 127
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
= 169 519
imp 2198 89
all 2199
imp 2200 89
imp 2201 1285
all 2202
all 2203
imp 2204 89
imp 2197 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 699 650
imp 683 2214
all 2215
all 2216
imp 2217 89
all 2218
+ 364 1
= 2220 5
imp 2221 89
all 2222
imp 2223 89
= 8 364
imp 2225 89
all 2226
imp 2227 89
imp 2228 268
imp 229 2229
all 2230
+ 512 1
= 2232 5
imp 2233 89
all 2234
imp 2235 89
imp 732 650
imp 2201 2237
all 2238
all 2239
imp 2240 89
all 2241
imp 2242 89
imp 2236 2243
imp 2231 2244
imp 229 2245
+ 519 1
= 2247 5
imp 2248 89
all 2249
imp 2250 89
imp 1503 650
imp 511 2252
all 2253
all 2254
imp 2255 89
all 2256
imp 2257 89
imp 2251 2258
imp 271 2259
imp 229 2260
all 2261
+ 690 1
= 2263 5
imp 2264 89
all 2265
imp 2266 89
= 1062 521
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 518 2272
imp 2273 89
imp 2274 650
imp 511 2275
all 2276
all 2277
imp 2278 89
all 2279
imp 2280 89
imp 2267 2281
imp 271 2282
imp 229 2283
all 2284
all 2285
spec 663 127 952
spec 2286 112 2287
spec 2262 17 2288
spec 2246 1 2289
mp 229 2290 952
mp 2151 2291 952
= 2220 2152
imp 2293 89
all 2294
imp 2295 89
= 2232 2166
imp 2297 89
all 2298
imp 2299 89
imp 2171 2236
imp 2300 2301
= 2247 17
imp 2303 89
all 2304
imp 2305 89
imp 108 2251
imp 2306 2307
all 2308
+ 127 5
spec 125 127 952
spec 2309 2310 2311
spec 2302 1 2312
= 2310 2310
spec 2294 5 952
refl 2310
law 2316
mp 2314 2315 2317
intro 2318
mp 2296 2313 2319
mp 2157 2320 952
mp 2224 2292 2321
= 1739 1224
imp 2323 89
all 2324
imp 2325 89
+ 1229 364
= 17 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
imp 1503 325
imp 1241 2335
all 2336
all 2337
imp 2338 89
imp 2334 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
* 563 112
s 2348
= 562 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 127
= 5 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
= 127 1473
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 1471 2367
imp 2368 89
= 112 1473
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 1471 2374
imp 2375 89
imp 2369 2376
imp 2201 2377
all 2378
all 2379
imp 2380 89
imp 2362 2381
imp 2382 89
imp 2383 89
all 2384
imp 2228 416
imp 229 2386
all 2387
= 8 512
imp 2389 89
all 2390
imp 2391 89
imp 2392 497
imp 229 2393
all 2394
* 1051 127
s 2396
= 169 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 17
= 5 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
= 364 521
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 518 2415
imp 2416 89
imp 2417 535
imp 1241 2418
all 2419
all 2420
imp 2421 89
imp 2410 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 264 2427
imp 2395 2428
imp 493 2429
imp 264 368
imp 229 2431
all 2432
= 5 1992
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 1990 2438
imp 2439 89
= 512 692
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 689 2445
imp 2446 89
= 112 692
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 689 2452
imp 2453 89
imp 2447 2454
imp 511 2455
all 2456
all 2457
imp 2458 89
imp 2440 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 363 2464
imp 2433 2465
imp 359 2466
all 2467
spec 551 1 952
spec 550 5 2469
spec 2468 112 2470
spec 2430 17 2471
mp 225 2472 952
mp 2388 2473 952
= 2167 17
imp 2475 89
all 2476
imp 2477 89
= 113 2166
imp 2479 89
all 2480
imp 2481 89
+ 519 127
= 128 2483
imp 2484 89
all 2485
imp 2486 89
+ 2483 1
= 2488 5
imp 2489 89
all 2490
imp 2491 89
imp 2492 635
imp 2487 2493
= 2220 17
imp 2495 89
all 2496
imp 2497 89
imp 108 2224
imp 2498 2499
all 2500
spec 125 17 952
spec 2501 2152 2502
spec 2494 5 2503
+ 17 364
= 2505 2152
spec 2480 364 952
+ 1 112
= 113 2508
spec 15 17 952
spec 2509 364 2510
mp 2506 2507 2511
intro 2512
mp 2482 2504 2513
mp 2478 2514 952
mp 117 2474 2515
= 1752 1255
imp 2517 89
all 2518
imp 2519 89
+ 1260 512
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2520 2526
imp 2527 89
imp 1529 325
imp 1272 2529
all 2530
all 2531
imp 2532 89
imp 2528 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
spec 2539 1 952
imp 732 2376
imp 2201 2543
all 2544
all 2545
imp 2546 89
imp 2362 2547
imp 2548 89
spec 2342 17 952
mp 2362 952 952
= 665 690
imp 2552 89
all 2553
imp 2554 89
= 364 866
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 864 2560
imp 2561 89
= 127 866
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 864 2567
imp 2568 89
imp 2562 2569
imp 2555 2570
= 364 692
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 689 2576
imp 2577 89
imp 2447 2578
imp 1272 2579
all 2580
spec 2581 5 952
spec 2571 1 2582
mp 2201 2583 952
imp 807 2562
imp 2555 2585
imp 1529 2447
imp 1272 2587
all 2588
spec 2589 5 952
spec 2586 1 2590
mp 2201 2591 952
mp 732 2592 952
mp 2369 2584 2593
intro 2594
intro 2595
gen 2596
gen 2597
mp 2546 2551 2598
intro 2599
mp 2549 2550 2600
intro 2601
mp 2344 2542 2602
intro 2603
intro 2604
mp 2380 952 952
intro 2606
intro 2607
mp 2382 952 2608
intro 2609
dne 2610
mp 2380 2605 2611
intro 2612
intro 2551
intro 2614
mp 2382 952 2615
intro 2616
dne 2617
mp 2362 2613 2618
intro 2619
mp 2383 2620 952
mp 2541 952 2621
intro 2622
gen 2623
mp 2385 2516 2624
intro 2625
dne 2626
mp 2347 952 2627
intro 2628
gen 2629
mp 2219 2322 2630
intro 2631
dne 2632
intro 2633
mp 2157 952 952
intro 2635
intro 2636
mp 2159 952 2637
intro 2638
dne 2639
mp 2157 2634 2640
intro 2641
mp 2151 952 952
intro 2643
intro 2644
mp 2159 952 2645
intro 2646
dne 2647
mp 2151 2642 2648
intro 2649
mp 2160 952 952
intro 2651
intro 2652
mp 2162 952 2653
intro 2654
dne 2655
mp 2160 2650 2656
intro 2657
mp 229 952 952
intro 2659
intro 2660
mp 2162 952 2661
intro 2662
dne 2663
mp 229 2658 2664
intro 2665
mp 2163 2666 952
mp 2213 952 2667
intro 2668
gen 2669
mp 2165 2182 2670
intro 2671
dne 2672
gen 2673
gen 2674
gen 2675
gen 2676
mp 716 2148 2677
intro 2678
= 169 127
imp 2680 89
all 2681
imp 2682 89
imp 699 2376
imp 2683 2684
all 2685
all 2686
imp 2687 89
all 2688
imp 2689 89
imp 264 2690
all 2691
= 25 17
imp 2693 89
all 2694
imp 2695 89
spec 2691 5 952
spec 92 5 952
mp 2696 2697 2698
intro 2699
= 169 561
imp 2701 89
all 2702
imp 2703 89
imp 2704 2684
all 2705
all 2706
imp 2707 89
all 2708
imp 2709 89
imp 423 2710
imp 2691 2711
all 2712
imp 896 651
all 2714
all 2715
imp 2716 89
all 2717
imp 2718 89
imp 982 2719
ind 2691
imp 1480 944
imp 896 2722
all 2723
all 2724
spec 2717 0 952
mp 2725 2726 1016
intro 2727
intro 2728
mp 2720 2721 2729
mp 264 952 952
imp 732 535
imp 842 2732
all 2733
all 2734
imp 2735 89
all 2736
imp 2737 89
imp 873 89
all 2739
imp 699 89
all 2741
imp 2742 89
= 723 318
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 307 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
all 2753
spec 335 364 952
spec 2754 127 2755
spec 2743 5 2756
imp 1503 2454
imp 1055 2758
all 2759
all 2760
imp 2761 89
all 2762
imp 2763 89
* 561 364
s 2765
= 169 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 17
= 5 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2578 2454
imp 683 2780
all 2781
all 2782
imp 2783 89
imp 2779 2784
imp 2785 89
imp 2786 89
all 2787
= 216 364
imp 2789 89
all 2790
imp 2791 89
= 59 512
imp 2793 89
all 2794
imp 2795 89
imp 2228 2796
imp 229 2797
all 2798
* 563 512
s 2800
= 169 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 17
= 5 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
= 512 725
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 722 2819
imp 2820 89
= 112 725
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 722 2826
imp 2827 89
imp 2821 2828
imp 2201 2829
all 2830
all 2831
imp 2832 89
imp 2814 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2228 2838
imp 2799 2839
imp 2792 2840
= 216 512
imp 2842 89
all 2843
imp 2844 89
= 59 519
imp 2846 89
all 2847
imp 2848 89
imp 264 2849
imp 229 2850
all 2851
= 5 1964
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 1963 2857
imp 2858 89
= 519 1496
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 1494 2864
imp 2865 89
= 112 1496
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 1494 2871
imp 2872 89
imp 2866 2873
imp 511 2874
all 2875
all 2876
imp 2877 89
imp 2859 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2392 2883
imp 2852 2884
imp 2845 2885
all 2886
= 690 521
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 518 2892
imp 2893 89
imp 2894 535
imp 511 2895
all 2896
all 2897
imp 2898 89
imp 507 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 264 2904
imp 500 2905
imp 493 2906
all 2907
all 2908
spec 551 5 952
spec 2909 112 2910
spec 2887 17 2911
spec 2841 1 2912
mp 359 2913 952
= 8 519
imp 2915 89
all 2916
imp 2917 89
imp 2918 2796
imp 229 2919
spec 2920 1 952
mp 229 2921 952
= 128 512
imp 2923 89
all 2924
imp 2925 89
= 25 364
imp 2927 89
all 2928
imp 2929 89
imp 2224 108
imp 2930 2931
spec 125 1 952
spec 124 112 2933
spec 2932 364 2934
mp 363 2935 952
mp 2926 2936 952
mp 2392 2922 2937
intro 2938
intro 2939
gen 2940
mp 371 2914 2941
= 2247 127
imp 2943 89
all 2944
imp 2945 89
imp 2267 108
imp 1668 2947
spec 124 512 2933
spec 2948 112 2949
* 561 519
s 2951
= 7 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 5
= 690 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
= 8 690
imp 2966 89
all 2967
imp 2968 89
imp 2965 2969
= 8 723
imp 2971 89
all 2972
imp 2973 89
imp 732 2974
all 2975
= 8 798
imp 2977 89
all 2978
imp 2979 89
imp 1952 2980
all 2981
all 2982
spec 556 512 952
spec 2983 364 2984
spec 2976 17 2985
spec 2970 1 2986
mp 873 2987 952
mp 2918 2950 2988
mp 2946 2989 952
mp 363 2942 2990
imp 1529 2828
imp 1100 2992
all 2993
all 2994
imp 2995 89
all 2996
imp 2997 89
spec 2996 1 952
imp 913 89
= 665 519
imp 3001 89
all 3002
imp 3003 89
= 512 904
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 902 3009
imp 3010 89
= 127 904
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 902 3016
imp 3017 89
imp 3011 3018
imp 3004 3019
= 364 1496
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 1494 3025
imp 3026 89
imp 2866 3027
imp 1241 3028
all 3029
spec 3030 5 952
spec 3020 1 3031
mp 683 3032 952
imp 1071 3011
imp 3004 3034
imp 1552 2866
imp 1241 3036
all 3037
spec 3038 5 952
spec 3035 1 3039
mp 683 3040 952
mp 1503 3041 952
mp 2578 3033 3042
intro 3043
= 25 512
imp 3045 89
all 3046
imp 3047 89
spec 1672 364 1673
spec 1679 364 1680
mp 1055 3050 952
mp 3048 3049 3051
mp 3000 3052 952
mp 683 3044 3053
mp 2454 952 3054
intro 3055
* 6 690
s 3057
= 169 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 17
= 127 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
subst 1700 5 364 952 1702
* 1051 723
s 3073
= 7 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 5
= 798 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
* 1096 690
s 3088
= 7 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 5
= 127 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
= 562 3074
imp 3103 89
all 3104
imp 3105 89
+ 3079 127
= 798 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
* 1096 798
s 3115
= 1739 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 364
= 1062 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
= 7 3116
imp 3130 89
all 3131
imp 3132 89
+ 3121 5
= 1062 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
= 127 1
imp 3141 3142
imp 3129 3143
* 1178 1062
s 3145
= 169 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 17
= 1107 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
= 7 3146
imp 3160 89
all 3161
imp 3162 89
+ 3151 5
= 1107 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 104
imp 3159 3172
all 3173
= 169 1184
imp 3175 89
all 3176
imp 3177 89
+ 1190 17
= 1189 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 1198 104
imp 3186 3187
all 3188
all 3189
= 1336 462
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 460 3195
imp 3196 89
= 1336 617
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 616 3202
imp 3203 89
imp 3204 104
imp 3197 3205
all 3206
all 3207
all 3208
spec 630 723 952
spec 3209 690 3210
spec 3190 364 3211
spec 3174 112 3212
spec 3144 1 3213
mp 3114 3214 952
mp 3087 3215 952
subst 3102 112 1 3216 952
intro 3217
* 6 798
s 3219
= 169 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 17
= 1062 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
refl 364
law 3234
subst 912 364 5 3072 3235
subst 3233 5 364 3236 952
mp 3087 3218 3237
subst 3071 364 5 3072 3238
mp 2454 952 3239
intro 3240
mp 3000 3056 3241
intro 3242
dne 3243
intro 3244
intro 3245
gen 3246
gen 3247
mp 2761 2999 3248
intro 3249
intro 3250
mp 2783 952 952
intro 3252
intro 3253
mp 2785 952 3254
intro 3255
dne 3256
mp 2783 3251 3257
intro 3258
mp 2779 952 952
intro 3260
intro 3261
mp 2785 952 3262
intro 3263
dne 3264
mp 2779 3259 3265
intro 3266
mp 2786 3267 952
mp 2998 952 3268
intro 3269
gen 3270
mp 2788 2991 3271
intro 3272
dne 3273
mp 2764 952 3274
intro 3275
gen 3276
mp 2740 2757 3277
intro 3278
dne 3279
mp 2738 952 3280
intro 3281
gen 3282
mp 2689 2731 3283
intro 3284
dne 3285
intro 3286
imp 186 108
imp 1031 3288
spec 124 193 2933
spec 3289 17 3290
spec 102 1 952
mp 102 3291 3292
mp 423 3293 952
mp 264 3287 3294
intro 3295
intro 3296
gen 3297
mp 2713 2730 3298
mp 2692 2700 3299
intro 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 664 2679 3307
intro 3308
+ 470 5
= 3310 364
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 616 3315
imp 3316 89
+ 470 17
= 3318 364
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 460 3323
imp 3324 89
= 665 2766
imp 3326 89
all 3327
imp 3328 89
* 2766 1
+ 3330 112
= 3331 512
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
= 7 2766
imp 3339 89
all 3340
imp 3341 89
+ 3330 5
= 3343 512
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
imp 3350 1669
imp 3338 3351
* 2801 1
+ 3353 17
= 3354 519
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 2805 3359
imp 3360 89
= 7 2801
imp 3362 89
all 3363
imp 3364 89
+ 3353 5
= 3366 519
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 104
imp 3361 3374
all 3375
= 587 690
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 586 3381
imp 3382 89
= 289 690
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 287 3388
imp 3389 89
imp 3390 104
imp 3383 3391
all 3392
all 3393
spec 606 127 952
spec 3394 302 3395
spec 3376 5 3396
spec 3352 1 3397
+ 2771 5
= 512 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3342 3404
imp 3405 89
imp 3406 3350
* 514 1
+ 3408 5
= 3409 519
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 518 3414
imp 3415 89
imp 528 3416
all 3417
= 690 318
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 307 3423
imp 3424 89
= 309 690
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 307 3430
imp 3431 89
imp 3425 3432
all 3433
all 3434
spec 611 127 952
spec 3435 112 3436
spec 3418 17 3437
spec 3407 5 3438
mp 469 3439 952
mp 3325 3398 3440
spec 3407 1 3438
mp 624 3442 952
mp 3317 3441 3443
intro 3444
intro 3445
gen 3446
gen 3447
gen 3448
gen 3449
gen 3450
mp 631 3309 3451
intro 3452
mp 307 952 952
intro 3454
intro 3455
mp 324 952 3456
intro 3457
dne 3458
mp 307 952 3459
mp 322 952 952
intro 3461
intro 3462
mp 324 952 3463
intro 3464
dne 3465
spec 3320 1 952
* 428 5
+ 3468 17
= 3469 1
refl 127
law 3471
subst 773 127 318 952 3472
= 3469 42
= 470 461
spec 66 303 952
spec 3475 1 3476
refl 309
law 3478
subst 3474 308 317 3477 3479
subst 3470 318 127 3473 3480
mp 310 3467 3481
intro 3482
mp 3322 952 3483
intro 3484
gen 3485
mp 321 3466 3486
intro 3487
dne 3488
mp 313 3460 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 612 3453 3496
intro 3497
imp 573 89
all 3499
= 112 17
+ 568 17
= 569 3502
+ 1 127
= 3504 2508
= 127 112
imp 3505 3506
+ 1 364
= 3508 13
= 364 5
imp 3509 3510
all 3511
spec 46 112 952
spec 3512 17 3513
spec 3507 568 3514
* 563 17
+ 3516 127
= 3517 1
= 512 1
* 563 1
+ 3520 112
+ 3516 112
= 3521 3522
= 1 5
imp 264 1669
imp 121 3525
spec 214 5 952
spec 3526 1 3527
= 665 563
imp 3529 89
all 3530
imp 3531 89
= 562 1051
imp 3533 89
all 3534
imp 3535 89
+ 2183 112
= 3537 512
+ 3520 127
= 3539 512
imp 3540 204
imp 3538 3541
imp 3536 3542
= 1739 1096
imp 3544 89
all 3545
imp 3546 89
+ 1223 127
= 3548 519
* 1051 1
+ 3550 364
= 3551 519
imp 3552 204
imp 3549 3553
imp 3547 3554
all 3555
= 1752 1178
imp 3557 89
all 3558
imp 3559 89
+ 1254 364
= 3561 690
* 1096 1
+ 3563 17
= 3564 690
imp 3565 204
imp 3562 3566
imp 3560 3567
all 3568
all 3569
= 562 1325
imp 3571 89
all 3572
imp 3573 89
* 1178 5
+ 3575 112
= 3576 723
* 1178 1
+ 3578 17
= 3579 723
imp 3580 204
imp 3577 3581
imp 3574 3582
all 3583
all 3584
all 3585
= 569 798
= 572 798
imp 3588 204
imp 3587 3589
imp 567 3590
all 3591
all 3592
all 3593
all 3594
spec 581 364 952
spec 3595 127 3596
spec 3586 17 3597
spec 3570 112 3598
spec 3556 1 3599
spec 3543 5 3600
mp 3532 3601 952
mp 573 3602 952
mp 570 3603 952
mp 108 3528 3604
= 1739 1051
imp 3606 89
all 3607
imp 3608 89
= 3517 512
= 3521 512
imp 3611 264
imp 3610 3612
imp 3609 3613
= 1752 1096
imp 3615 89
all 3616
imp 3617 89
+ 1223 364
= 3619 519
+ 3550 127
= 3621 519
imp 3622 204
imp 3620 3623
imp 3618 3624
all 3625
+ 1096 1
= 3627 1178
imp 3628 89
all 3629
imp 3630 89
+ 1254 512
= 3632 690
imp 3633 3566
imp 3631 3634
all 3635
all 3636
spec 3586 112 3597
spec 3637 17 3638
spec 3626 5 3639
spec 3614 1 3640
mp 567 3641 952
mp 570 3642 952
mp 573 3643 952
mp 204 3605 3644
subst 1700 5 1 3645 1702
refl 1
law 3647
subst 3524 1 5 3646 3648
refl 3502
law 3650
subst 3523 5 1 3649 3651
= 1 3537
refl 572
law 3654
subst 3653 572 364 952 3655
subst 3519 572 3502 3652 3656
subst 3518 364 3502 3657 952
mp 3503 3515 3658
mp 3501 952 3659
intro 3660
gen 3661
mp 3500 952 3662
intro 3663
dne 3664
mp 37 952 3665
intro 3666
gen 3667
mp 590 952 3668
intro 3669
dne 3670
intro 3671
mp 598 952 952
intro 3673
intro 3674
mp 600 952 3675
intro 3676
dne 3677
mp 598 3672 3678
intro 3679
mp 287 952 952
intro 3681
intro 3682
mp 600 952 3683
intro 3684
dne 3685
mp 287 3680 3686
intro 3687
mp 601 3688 952
intro 3689
mp 591 952 952
intro 3691
intro 3692
mp 593 952 3693
intro 3694
dne 3695
mp 591 3690 3696
intro 3697
mp 586 952 952
intro 3699
intro 3700
mp 593 952 3701
intro 3702
dne 3703
mp 586 3698 3704
intro 3705
mp 594 3706 952
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 607 3498 3713
intro 3714
s 3517
+ 3716 1
= 3717 3517
imp 3718 89
all 3719
imp 3720 89
spec 181 569 952
+ 3537 1
= 3723 3517
imp 3724 89
all 3725
imp 3726 89
= 3717 3537
imp 3728 89
all 3729
imp 3730 89
* 1051 112
+ 3732 364
s 3733
+ 3734 1
* 1051 17
+ 3736 127
= 3735 3737
imp 3738 89
all 3739
imp 3740 89
+ 3737 1
= 3742 5
imp 3743 89
all 3744
imp 3745 89
= 3735 5
imp 3747 89
all 3748
imp 3749 89
imp 3746 3750
imp 3741 3751
* 1096 127
+ 3753 512
s 3754
+ 3755 1
= 3756 17
imp 3757 89
all 3758
imp 3759 89
= 3756 5
imp 3761 89
all 3762
imp 3763 89
imp 108 3764
imp 3760 3765
all 3766
s 569
spec 125 3768 952
spec 3767 572 3769
spec 3752 569 3770
+ 3516 563
+ 3772 1
= 3773 3537
imp 3774 89
all 3775
imp 3776 89
= 3717 3772
imp 3778 89
all 3779
imp 3780 89
+ 3732 1051
= 3735 3782
imp 3783 89
all 3784
imp 3785 89
+ 3782 1
= 3787 5
imp 3788 89
all 3789
imp 3790 89
imp 3791 3750
imp 3786 3792
+ 568 561
spec 3767 3794 3769
spec 3793 572 3795
+ 3516 561
+ 3797 1
= 3798 3772
imp 3799 89
all 3800
imp 3801 89
= 3717 3797
imp 3803 89
all 3804
imp 3805 89
+ 3732 563
= 3735 3807
imp 3808 89
all 3809
imp 3810 89
+ 3807 1
= 3812 5
imp 3813 89
all 3814
imp 3815 89
imp 3816 3750
imp 3811 3817
+ 568 283
spec 3767 3819 3769
spec 3818 3794 3820
= 3768 3819
= 3716 1
imp 3823 3750
spec 110 3768 952
spec 3824 3819 3825
= 1 3797
addS 568 112
law 3828
refl 3819
law 3830
subst 3827 3819 3768 3829 3831
mp 3822 3826 3832
mp 3806 3821 3833
+ 3516 1
= 3835 3516
imp 3836 89
all 3837
imp 3838 89
+ 3732 1
= 3840 3732
imp 3841 89
all 3842
imp 3843 89
= 1739 5
imp 3845 89
all 3846
imp 3847 89
+ 3732 5
= 3812 3849
imp 3850 89
all 3851
imp 3852 89
imp 3848 3853
imp 3844 3854
+ 3753 1
= 3856 3753
imp 3857 89
all 3858
imp 3859 89
+ 3753 17
+ 3861 1
+ 3753 5
= 3862 3863
imp 3864 89
all 3865
imp 3866 89
imp 108 3867
imp 3860 3868
all 3869
* 1178 364
+ 3871 1
= 3872 112
imp 3873 89
all 3874
imp 3875 89
+ 3871 17
+ 3877 1
= 3878 135
imp 3879 89
all 3880
imp 3881 89
imp 108 3882
imp 3876 3883
all 3884
all 3885
spec 144 568 952
spec 3886 568 3887
spec 3870 283 3888
spec 3855 561 3889
spec 92 568 952
mp 3839 3890 3891
mp 567 3892 952
mp 3802 3834 3893
mp 3781 3796 3894
+ 2183 1
= 3896 3537
imp 3897 89
all 3898
imp 3899 89
= 3773 2183
imp 3901 89
all 3902
imp 3903 89
= 3787 3736
imp 3905 89
all 3906
imp 3907 89
+ 3736 1
= 3909 5
imp 3910 89
all 3911
imp 3912 89
imp 3913 3791
imp 3908 3914
+ 3753 1096
+ 3916 1
= 3917 17
imp 3918 89
all 3919
imp 3920 89
= 3917 5
imp 3922 89
all 3923
imp 3924 89
imp 108 3925
imp 3921 3926
all 3927
spec 125 3794 952
spec 3928 571 3929
spec 3915 572 3930
* 563 168
+ 3932 1
= 3933 2183
imp 3934 89
all 3935
imp 3936 89
= 3773 3932
imp 3938 89
all 3939
imp 3940 89
* 1051 283
= 3787 3942
imp 3943 89
all 3944
imp 3945 89
+ 3942 1
= 3947 5
imp 3948 89
all 3949
imp 3950 89
imp 3951 3791
imp 3946 3952
* 561 6
spec 3928 3954 3929
spec 3953 571 3955
= 3794 3954
= 3772 1
imp 3958 3791
spec 110 3794 952
spec 3959 3954 3960
= 1 3932
mulS 561 5
law 3963
refl 3954
law 3965
subst 3962 3954 3794 3964 3966
mp 3957 3961 3967
mp 3941 3956 3968
= 1739 563
imp 3970 89
all 3971
imp 3972 89
= 1752 1051
imp 3974 89
all 3975
imp 3976 89
= 3947 1223
imp 3978 89
all 3979
imp 3980 89
imp 990 3981
imp 3977 3982
= 3627 1096
imp 3984 89
all 3985
imp 3986 89
* 1096 17
+ 3988 1
= 3989 1254
imp 3990 89
all 3991
imp 3992 89
imp 108 3993
imp 3987 3994
all 3995
+ 1178 1
= 3997 112
imp 3998 89
all 3999
imp 4000 89
* 1178 17
+ 4002 1
= 4003 148
imp 4004 89
all 4005
imp 4006 89
imp 108 4007
imp 4001 4008
all 4009
all 4010
spec 157 561 952
spec 4011 561 4012
spec 3996 6 4013
spec 3983 1 4014
spec 92 561 952
mp 3973 4015 4016
mp 186 4017 952
mp 3937 3969 4018
mp 3904 3931 4019
= 572 572
spec 3898 17 952
mp 4021 4022 3655
intro 4023
mp 3900 4020 4024
mp 3777 3895 4025
mp 3731 3771 4026
= 572 569
= 3537 1
imp 4029 3746
spec 110 572 952
spec 4030 569 4031
= 1 3517
refl 569
law 4034
subst 4033 569 364 952 4035
subst 4029 364 569 4036 952
mp 4028 4032 4037
mp 3727 4027 4038
mp 3721 3722 4039
intro 4040
imp 204 89
spec 559 1 952
spec 558 5 4043
mp 4042 4044 952
mp 186 4041 4045
intro 4046
dne 4047
intro 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
gen 4056
mp 582 3715 4057
intro 4058
imp 3524 89
spec 210 1 952
spec 209 5 4061
imp 272 264
spec 206 5 952
spec 4063 1 4064
mp 200 4065 952
mp 204 4062 4066
imp 1669 121
spec 110 5 952
spec 4068 1 4069
subst 3524 1 5 952 3648
mp 104 4070 4071
mp 108 952 4072
intro 4073
mp 4060 4067 4074
intro 4075
gen 4076
gen 4077
mp 560 4059 4078
intro 4079
+ 5 317
= 4081 127
spec 2928 317 952
* 5 428
+ 17 4084
= 4085 1
= 25 42
spec 15 5 952
spec 4087 317 4088
subst 4086 318 127 3473 4089
mp 4082 4083 4090
intro 4091
mp 2930 952 4092
intro 4093
gen 4094
mp 321 3466 4095
intro 4096
dne 4097
intro 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 557 4080 4103
intro 4104
= 7 127
imp 4106 89
all 4107
imp 4108 89
* 6 364
s 4110
* 4111 1
* 2766 17
s 4113
= 4112 4114
imp 4115 89
all 4116
imp 4117 89
imp 4109 4118
all 4119
imp 4120 89
all 4121
imp 204 368
imp 229 4123
all 4124
* 6 512
s 4126
* 4127 1
* 860 17
s 4129
= 4128 4130
imp 4131 89
all 4132
imp 4133 89
imp 423 4134
all 4135
imp 4136 89
all 4137
imp 4138 89
imp 4125 4139
imp 359 4140
spec 442 17 952
spec 4141 5 4142
mp 493 4143 952
mp 500 4144 952
+ 2771 112
= 5 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 3329 4151
imp 4152 89
imp 699 2454
imp 683 4154
all 4155
all 4156
imp 4157 89
imp 4153 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
s 3468
* 427 364
+ 4165 17
* 4164 4166
+ 364 4167
= 4168 462
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 460 4173
imp 4174 89
* 2801 112
s 4176
* 2800 519
+ 4178 127
* 4177 4179
+ 519 4180
= 4181 521
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 518 4186
imp 4187 89
imp 528 4188
imp 511 4189
all 4190
all 4191
imp 4192 89
imp 4175 4193
imp 4194 89
s 308
* 302 127
+ 4197 5
* 4196 4198
+ 127 4199
spec 4161 4200 952
= 25 427
imp 4202 89
all 4203
imp 4204 89
imp 121 1678
spec 175 5 952
spec 4206 302 4207
= 128 427
imp 4209 89
all 4210
imp 4211 89
= 25 127
imp 4213 89
all 4214
imp 4215 89
= 113 364
imp 4217 89
all 4218
imp 4219 89
imp 2224 121
imp 4220 4221
= 128 17
imp 4223 89
all 4224
imp 4225 89
imp 108 635
imp 4226 4227
all 4228
spec 125 5 952
spec 4229 112 4230
spec 4222 302 4231
mp 4216 4232 952
* 51 127
+ 4234 1
= 4235 427
imp 4236 89
all 4237
imp 4238 89
= 128 4234
imp 4240 89
all 4241
imp 4242 89
* 51 364
= 2220 4244
imp 4245 89
all 4246
imp 4247 89
+ 4244 1
= 4249 5
imp 4250 89
all 4251
imp 4252 89
imp 4253 2224
imp 4248 4254
= 2232 17
imp 4256 89
all 4257
imp 4258 89
imp 108 2236
imp 4259 4260
all 4261
* 51 112
spec 125 112 952
spec 4262 4263 4264
spec 4255 302 4265
= 112 4263
imp 3142 2224
spec 110 112 952
spec 4268 4263 4269
= 1 4234
spec 56 112 952
refl 4263
law 4273
subst 4271 4263 112 4272 4274
mp 4267 4270 4275
mp 4243 4266 4276
= 128 127
imp 4278 89
all 4279
imp 4280 89
= 216 283
imp 4282 89
all 4283
imp 4284 89
= 216 561
imp 4286 89
all 4287
imp 4288 89
= 4249 568
imp 4290 89
all 4291
imp 4292 89
imp 2224 4293
imp 4289 4294
= 216 563
imp 4296 89
all 4297
imp 4298 89
* 51 17
+ 4300 1
= 4301 2183
imp 4302 89
all 4303
imp 4304 89
imp 108 4305
imp 4299 4306
all 4307
= 4301 148
imp 4309 89
all 4310
imp 4311 89
imp 108 4312
imp 493 4313
all 4314
all 4315
spec 157 51 952
spec 4316 168 4317
spec 4308 112 4318
spec 4295 112 4319
spec 220 17 952
mp 4285 4320 4321
spec 92 112 952
mp 4281 4322 4323
mp 4239 4277 4324
mp 4212 4233 4325
mp 4205 4208 4326
mp 460 952 4327
* 1 4198
+ 4329 127
* 4330 303
+ 4331 5
= 4200 4332
spec 4170 4330 952
s 470
* 4335 4166
+ 364 4336
* 1 4166
+ 4338 364
* 4339 428
+ 4340 17
= 4337 4341
s 3330
* 2765 512
+ 4344 5
* 4343 4345
+ 512 4346
* 1 4345
+ 4348 512
* 4349 2766
+ 4350 5
= 4347 4351
all 4352
s 3353
* 2800 17
+ 4355 5
* 4354 4356
+ 17 4357
* 1 4356
+ 4359 17
* 4360 2801
+ 4361 5
= 4358 4362
all 4363
all 4364
spec 455 302 952
spec 4365 127 4366
spec 4353 5 4367
spec 4342 1 4368
mp 4333 4334 4369
intro 4370
mp 4172 4328 4371
intro 4372
mp 4175 952 4373
= 3408 4180
imp 4375 89
all 4376
imp 4377 89
* 759 1
= 4379 5
imp 4380 89
all 4381
imp 4382 89
+ 690 5
= 4384 1964
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 1963 4389
imp 4390 89
imp 4383 4391
imp 1971 4392
+ 4344 112
* 4114 4394
= 169 1973
imp 4396 89
all 4397
imp 4398 89
+ 1978 17
= 723 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
* 1973 1
= 4408 5
imp 4409 89
all 4410
imp 4411 89
+ 723 5
= 4413 4400
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4399 4418
imp 4419 89
imp 4412 4420
imp 4407 4421
all 4422
= 169 793
imp 4424 89
all 4425
imp 4426 89
+ 799 17
= 798 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4427 4433
imp 4434 89
* 793 1
= 4436 5
imp 4437 89
all 4438
imp 4439 89
+ 798 5
= 4441 4428
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4427 4446
imp 4447 89
imp 4440 4448
imp 4435 4449
all 4450
all 4451
= 1062 462
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 460 4457
imp 4458 89
+ 1062 5
= 4460 462
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 460 4465
imp 4466 89
imp 474 4467
imp 4459 4468
all 4469
all 4470
all 4471
spec 488 512 952
spec 4472 364 4473
spec 4452 5 4474
spec 4423 1 4475
spec 4393 4395 4476
mp 528 4477 952
= 3408 4177
imp 4479 89
all 4480
imp 4481 89
* 1051 519
s 4483
* 4484 127
s 4485
= 4379 4486
imp 4487 89
all 4488
imp 4489 89
* 4486 5
= 4379 4491
imp 4492 89
all 4493
imp 4494 89
imp 4490 4495
= 4408 17
imp 4497 89
all 4498
imp 4499 89
= 4408 69
imp 4501 89
all 4502
imp 4503 89
imp 4500 4504
all 4505
spec 249 4111 952
spec 4506 4114 4507
spec 4496 4394 4508
= 7 512
imp 4510 89
all 4511
imp 4512 89
* 6 519
s 4514
* 4515 1
= 4516 4486
imp 4517 89
all 4518
imp 4519 89
imp 4513 4520
spec 4521 5 952
mp 511 4522 952
mp 4482 4509 4523
mp 4378 4478 4524
intro 4525
intro 4526
gen 4527
gen 4528
mp 4192 4374 4529
intro 4530
mp 4195 4201 4531
intro 4532
mp 4163 952 4533
intro 4534
gen 4535
mp 4122 4145 4536
intro 4537
dne 4538
intro 4539
intro 4540
intro 4541
gen 4542
gen 4543
gen 4544
gen 4545
mp 552 4105 4546
intro 4547
mp 460 952 952
intro 4549
intro 4550
mp 468 952 4551
intro 4552
dne 4553
mp 460 952 4554
mp 466 952 952
intro 4556
intro 4557
mp 468 952 4558
intro 4559
dne 4560
+ 512 17
= 4562 4146
imp 4563 89
all 4564
imp 4565 89
= 3330 17
imp 4567 89
all 4568
+ 519 112
+ 2806 127
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
* 8 2766
+ 4576 112
= 4562 4577
spec 4573 8 952
* 18 2801
+ 4580 127
= 2508 4581
* 5 2766
+ 4583 112
refl 512
law 4585
subst 808 512 4584 952 4586
* 17 2801
+ 4588 127
+ 4589 1
= 4590 4581
= 1 112
* 2801 5
= 1 4593
refl 3330
law 4595
subst 4594 3330 17 952 4596
refl 17
law 4598
subst 4592 17 3330 4597 4599
+ 4589 4593
= 4601 1
* 127 364
* 1 4603
* 1 364
* 5 4603
* 5 364
+ 4607 112
+ 4606 4608
+ 5 4609
+ 4605 4610
+ 4604 4611
+ 1 4612
= 1 4581
= 4581 1
+ 4606 4607
+ 5 4616
+ 4605 4617
+ 4604 4618
+ 1 4619
+ 4620 112
* 364 512
* 5 4622
* 5 512
* 17 4622
* 17 512
+ 4625 4626
+ 17 4627
+ 4624 4628
+ 4623 4629
+ 5 4630
+ 4631 127
= 4632 1
+ 4619 112
+ 1 4634
+ 4630 127
+ 5 4636
= 4637 8
= 4636 1
+ 4618 112
+ 4604 4640
+ 4629 127
+ 4623 4642
+ 4623 1
= 4643 4644
= 4642 1
+ 4617 112
+ 4605 4647
+ 4628 127
+ 4624 4649
+ 4624 1
= 4650 4651
= 4649 1
+ 4616 112
+ 5 4654
+ 4627 127
+ 17 4656
= 4657 25
+ 4627 1
+ 4626 1
+ 4625 4660
= 4659 4661
* 512 519
* 112 4663
+ 4664 5
+ 4665 1
+ 4664 8
= 4666 4667
all 4668
spec 23 4606 952
spec 4669 4607 4670
spec 4662 112 4671
refl 4655
law 4673
subst 4658 4654 4609 4672 4674
+ 4628 1
+ 17 4659
= 4676 4677
+ 112 8
= 159 4679
all 4680
spec 23 5 952
spec 4681 4616 4682
spec 4678 112 4683
subst 4653 4655 4610 4675 4684
refl 4648
law 4686
subst 4652 4647 4610 4685 4687
+ 4629 1
+ 4624 4676
= 4689 4690
* 17 519
+ 4692 5
+ 4693 1
+ 4692 8
= 4694 4695
all 4696
spec 23 4605 952
spec 4697 4617 4698
spec 4691 112 4699
subst 4646 4648 4611 4688 4700
refl 4641
law 4702
subst 4645 4640 4611 4701 4703
+ 4630 1
+ 4623 4689
= 4705 4706
* 17 4663
+ 4708 5
+ 4709 1
+ 4708 8
= 4710 4711
all 4712
spec 23 4604 952
spec 4713 4618 4714
spec 4707 112 4715
subst 4639 4641 4612 4704 4716
refl 4635
law 4718
subst 4638 4634 4612 4717 4719
+ 4631 1
+ 5 4705
= 4721 4722
spec 23 1 952
spec 22 4619 4724
spec 4723 112 4725
subst 4633 4635 4613 4720 4726
= 4581 3504
= 4580 1
+ 4603 364
+ 51 4730
* 13 4731
+ 5 17
+ 4622 512
+ 51 4734
* 4733 4735
= 4736 1
+ 4604 4605
+ 1 4738
+ 4739 4617
+ 4623 4624
+ 5 4741
+ 4742 4628
= 4743 1
+ 4738 4617
+ 1 4745
+ 4741 4628
+ 5 4747
= 4748 8
+ 4741 1
+ 4623 4651
= 4750 4751
spec 4713 4605 4714
spec 4752 4617 4753
refl 4746
law 4755
subst 4749 4745 4619 4754 4756
+ 4742 1
+ 5 4750
= 4758 4759
spec 22 4738 4724
spec 4760 4617 4761
subst 4744 4746 4620 4757 4762
* 1 4731
* 5 4731
+ 4764 4765
* 5 4735
* 17 4735
+ 4767 4768
= 4769 1
+ 4739 4765
+ 4742 4768
= 4772 4758
= 4768 1
* 5 51
* 5 4730
+ 4775 4776
* 17 51
* 17 4734
+ 4778 4779
= 4780 1
+ 5 4776
+ 17 4779
= 4783 25
+ 4622 1
* 17 4785
+ 4625 70
= 4786 4787
* 112 8
+ 148 238
= 4789 4790
all 4791
spec 74 5 952
spec 4792 4603 4793
spec 4788 364 4794
refl 4782
law 4796
subst 4784 4776 4616 4795 4797
+ 1 4779
= 4780 4799
spec 53 5 952
refl 4777
law 4802
subst 4800 4775 5 4801 4803
subst 4781 4782 4617 4798 4804
* 17 216
+ 4778 70
= 4806 4807
spec 4792 51 4793
spec 4808 4730 4809
subst 4774 4777 4617 4805 4810
refl 4771
law 4812
subst 4773 4765 4617 4811 4813
+ 1 4768
= 4769 4815
= 4767 1
* 1 4730
+ 52 4818
* 5 4734
+ 4775 4820
= 4821 1
+ 1 4818
+ 5 4820
= 4824 8
* 5 4785
+ 4623 59
= 4826 4827
spec 74 1 952
spec 73 4603 4829
spec 4828 364 4830
refl 4823
law 4832
subst 4825 4818 4738 4831 4833
+ 1 4820
= 4821 4835
spec 53 1 952
refl 4819
law 4838
subst 4836 52 1 4837 4839
subst 4822 4823 4739 4834 4840
* 5 216
+ 4775 59
= 4842 4843
spec 73 51 4829
spec 4844 4730 4845
subst 4817 4819 4739 4841 4846
refl 4766
law 4848
subst 4816 4764 4739 4847 4849
subst 4770 4771 4740 4814 4850
* 4733 1
+ 59 70
= 4852 4853
spec 80 1 952
spec 79 5 4855
spec 4854 4731 4856
subst 4737 4766 4740 4851 4857
subst 4737 4740 4620 4763 4858
* 13 2766
* 4733 2801
= 4861 4852
= 2801 1
+ 4730 51
+ 4734 51
= 4865 1
+ 51 364
+ 4603 4867
+ 4622 216
+ 51 4785
= 4869 4870
+ 4663 8
+ 4663 1
+ 5 4873
= 4872 4874
all 4875
spec 34 4603 952
spec 4876 51 4877
spec 4871 364 4878
+ 364 51
+ 4603 4880
+ 512 51
+ 4622 4882
= 4883 4785
+ 1 512
= 2232 4885
spec 15 364 952
spec 4886 51 4887
refl 4881
law 4889
subst 4884 4880 4867 4888 4890
+ 4734 1
+ 4622 2232
= 4892 4893
+ 4663 5
+ 4895 1
= 4896 4872
all 4897
spec 23 4603 952
spec 4898 364 4899
spec 4894 51 4900
subst 4866 4881 4868 4891 4901
subst 4866 4868 4731 4879 4902
s 4730
= 1 4865
+ 4730 0
s 4906
+ 4734 0
s 4908
= 4909 193
add0 4730
law 4911
refl 4907
law 4913
subst 4910 4906 4730 4912 4914
addS 4730 0
law 4916
subst 4866 4907 4904 4915 4917
refl 4864
law 4919
subst 4905 4864 4904 4918 4920
= 2801 193
= 2800 1
+ 51 127
* 4924 364
* 4867 512
= 4926 1
+ 364 4603
spec 4886 4603 4887
+ 4244 4603
* 51 512
+ 4931 4622
+ 1 4622
= 4932 4933
spec 56 364 952
refl 4930
law 4936
subst 4934 4244 364 4935 4937
* 4867 1
* 364 1
+ 55 4940
= 4939 4941
+ 51 5
* 4943 1
+ 55 59
= 4944 4945
all 4946
spec 80 51 952
spec 4947 127 4948
spec 4942 364 4949
subst 4927 4930 4928 4938 4950
subst 4927 4928 4730 4929 4951
* 1 512
= 2800 4953
= 563 1
+ 127 51
= 2220 3508
spec 15 127 952
spec 4957 51 4958
= 1 4880
= 4880 1
+ 127 0
s 4962
+ 364 0
s 4964
= 4965 193
add0 127
law 4967
refl 4963
law 4969
subst 4966 4962 127 4968 4970
addS 127 0
law 4972
subst 4961 4963 561 4971 4973
refl 4956
law 4975
subst 4960 4956 561 4974 4976
subst 4955 4956 4924 4959 4977
refl 2765
law 4979
subst 4954 561 4924 4978 4980
subst 4923 4925 4730 4952 4981
refl 2766
law 4983
subst 4922 2765 4730 4982 4984
subst 4863 4904 4864 4921 4985
subst 4863 4864 4731 4903 4986
refl 4860
law 4988
subst 4862 2766 4731 4987 4989
= 4580 2806
spec 4087 1 4088
refl 4576
law 4993
subst 4991 8 13 4992 4994
subst 4729 4860 4732 4990 4995
subst 4729 4732 4620 4859 4996
refl 4577
law 4998
subst 4728 4576 4620 4997 4999
subst 4615 4621 4613 4727 5000
subst 4614 4577 4613 5001 4999
+ 4610 4739
+ 4626 127
+ 4625 5004
+ 17 5005
+ 5006 4742
= 5007 1
+ 4605 4609
+ 4604 5009
+ 1 5010
+ 5 5011
+ 4624 5005
+ 4623 5013
+ 5 5014
+ 17 5015
= 5016 1
+ 5 5010
+ 1 5018
+ 17 5014
+ 5 5020
= 5021 8
= 5020 1
+ 5 5009
+ 4604 5024
+ 17 5013
+ 4623 5026
= 5027 4644
+ 17 4651
+ 4624 25
= 5029 5030
+ 5 113
= 4679 5032
all 5033
spec 34 5 952
spec 5034 4605 5035
spec 5031 4609 5036
refl 5025
law 5038
subst 5028 5024 4611 5037 5039
+ 17 4644
+ 4623 25
= 5041 5042
spec 5034 4604 5035
spec 5043 5009 5044
subst 5023 5025 4612 5040 5045
refl 5019
law 5047
subst 5022 5018 4612 5046 5048
spec 5034 1 5035
spec 32 5010 5050
subst 5017 5019 4613 5049 5051
+ 4609 4739
+ 5 5053
+ 5005 4742
+ 17 5055
= 5056 25
= 5055 1
+ 4605 4608
+ 4604 5059
+ 1 5060
+ 4606 5061
+ 4624 5004
+ 4623 5063
+ 5 5064
+ 4625 5065
= 5066 1
+ 4606 5060
+ 1 5068
+ 4625 5064
+ 5 5070
= 5071 8
= 5070 1
+ 4606 5059
+ 4604 5074
+ 4625 5063
+ 4623 5076
= 5077 4644
+ 4625 4651
+ 4625 1
+ 4624 5080
= 5079 5081
+ 4664 1
+ 5 5083
= 4667 5084
all 5085
spec 34 4606 952
spec 5086 4605 5087
spec 5082 4608 5088
refl 5075
law 5090
subst 5078 5074 5009 5089 5091
+ 4625 4644
+ 4623 5080
= 5093 5094
spec 5086 4604 5087
spec 5095 5059 5096
subst 5073 5075 5010 5092 5097
refl 5069
law 5099
subst 5072 5068 5010 5098 5100
+ 4625 8
+ 5 5080
= 5102 5103
spec 5086 1 5087
spec 5104 5060 5105
subst 5067 5069 5011 5101 5106
+ 4608 4739
+ 4606 5108
+ 5004 4742
+ 4625 5110
= 5111 5080
= 5110 1
+ 4605 112
+ 4604 5114
+ 1 5115
+ 4607 5116
+ 4624 127
+ 4623 5118
+ 5 5119
+ 4626 5120
= 5121 1
+ 4607 5115
+ 1 5123
+ 4626 5119
+ 5 5125
= 5126 8
= 5125 1
+ 4607 5114
+ 4604 5129
+ 4626 5118
+ 4623 5131
= 5132 4644
+ 4626 4651
+ 4624 4660
= 5134 5135
* 112 519
+ 5137 8
+ 5137 1
+ 5 5139
= 5138 5140
all 5141
spec 34 4607 952
spec 5142 4605 5143
spec 5136 112 5144
refl 5130
law 5146
subst 5133 5129 5059 5145 5147
+ 4626 4644
+ 4623 4660
= 5149 5150
spec 5142 4604 5143
spec 5151 5114 5152
subst 5128 5130 5060 5148 5153
refl 5124
law 5155
subst 5127 5123 5060 5154 5156
+ 4626 8
+ 5 4660
= 5158 5159
spec 5142 1 5143
spec 5160 5115 5161
subst 5122 5124 5061 5157 5162
+ 112 4739
+ 4607 5164
+ 127 4742
+ 4626 5166
= 5167 4660
= 5166 1
+ 112 4738
+ 1 5170
+ 127 4741
+ 5 5172
= 5173 8
= 5172 1
+ 112 4605
+ 4604 5176
+ 127 4624
+ 4623 5178
= 5179 4644
= 128 3504
spec 15 112 952
spec 5181 4605 5182
refl 5177
law 5184
subst 5180 5176 5114 5183 5185
+ 127 4644
+ 4623 128
= 5187 5188
+ 364 8
+ 5 2220
= 5190 5191
all 5192
spec 34 112 952
spec 5193 4604 5194
spec 5189 4605 5195
subst 5175 5177 5115 5186 5196
refl 5171
law 5198
subst 5174 5170 5115 5197 5199
+ 127 8
+ 5 128
= 5201 5202
spec 5193 1 5194
spec 5203 4738 5204
subst 5169 5171 5116 5200 5205
refl 5165
law 5207
subst 5168 5164 5116 5206 5208
+ 5004 1
+ 4626 128
= 5210 5211
+ 5137 5
+ 5213 1
= 5214 5138
all 5215
spec 23 4607 952
spec 5216 112 5217
spec 5212 4739 5218
subst 5113 5165 5117 5209 5219
subst 5113 5117 5061 5163 5220
refl 5109
law 5222
subst 5112 5108 5061 5221 5223
+ 5005 1
+ 4625 5210
= 5225 5226
spec 4669 4608 4670
spec 5227 4739 5228
subst 5058 5109 5062 5224 5229
subst 5058 5062 5011 5107 5230
refl 5054
law 5232
subst 5057 5053 5011 5231 5233
+ 5006 1
+ 17 5225
= 5235 5236
spec 4681 4609 4682
spec 5237 4739 5238
subst 5008 5054 5012 5234 5239
subst 5008 5012 4613 5052 5240
+ 4610 3330
+ 5006 4593
= 5243 5235
= 4593 1
* 4731 1
* 4735 5
= 5247 1
* 4730 1
+ 55 5249
* 51 5
* 4734 5
+ 5251 5252
= 5253 1
+ 1 5249
+ 5 5252
= 5256 8
= 5252 1
* 4603 1
+ 5259 4940
* 4622 5
* 512 5
+ 5261 5262
= 5263 1
+ 4604 4940
+ 4623 5262
= 5266 4644
* 512 1
= 5268 4953
spec 66 364 952
spec 5269 1 5270
refl 5265
law 5272
subst 5267 4940 4605 5271 5273
+ 1 5262
= 5263 5275
= 5261 1
* 127 4605
* 364 4624
= 5279 1
* 1 127
* 5281 364
* 4607 1
* 5 4940
= 5283 5284
spec 86 1 952
spec 85 127 5286
spec 5285 364 5287
* 127 1
* 5289 364
* 364 5
* 5291 512
= 5292 4953
= 4940 4605
spec 66 127 952
spec 5294 1 5295
refl 5290
law 5297
subst 5293 5289 5281 5296 5298
= 1 5292
* 5291 1
* 364 59
= 5301 5302
* 5262 1
* 512 59
= 5304 5305
all 5306
spec 86 127 952
spec 5307 1 5308
spec 5303 364 5309
subst 5300 5290 5278 5310 5298
subst 5280 5290 5282 5299 5311
subst 5280 5282 4604 5288 5312
* 127 4940
* 364 5262
= 5315 4940
refl 5314
law 5317
subst 5316 4940 4605 5271 5318
* 4622 1
* 364 5268
= 5320 5321
spec 5307 364 5308
spec 5322 1 5323
subst 5277 5314 5278 5319 5324
subst 5277 5278 4604 5313 5325
refl 5260
law 5327
subst 5276 5259 4604 5326 5328
subst 5264 5265 4738 5274 5329
* 4734 1
+ 5320 5268
= 5331 5332
* 4895 1
* 4663 1
+ 5335 59
= 5334 5336
all 5337
spec 80 4603 952
spec 5338 364 5339
spec 5333 1 5340
subst 5258 5260 4738 5330 5341
refl 5255
law 5343
subst 5257 5249 4738 5342 5344
+ 1 5252
= 5253 5346
spec 56 1 952
refl 5250
law 5349
subst 5347 55 1 5348 5350
subst 5254 5255 4739 5345 5351
* 4735 1
+ 55 5331
= 5353 5354
spec 4947 4730 4948
spec 5355 1 5356
subst 5248 5250 4739 5352 5357
= 4593 64
subst 5359 2766 4731 4987 4596
subst 5245 5246 4739 5358 5360
refl 5242
law 5362
subst 5244 3330 4739 5361 5363
+ 1 4593
= 4601 5365
= 4589 1
= 4589 3504
= 4588 1
= 4588 70
refl 4583
law 5371
subst 5370 2766 4731 4987 5372
subst 5369 4765 4617 4811 5373
refl 4584
law 5375
subst 5368 4583 4617 5374 5376
subst 5367 4647 4610 4685 5377
+ 4584 3330
refl 5379
law 5380
subst 5366 4584 4610 5378 5381
subst 4602 5242 5003 5364 5382
subst 4602 5003 4613 5241 5383
subst 4602 4613 4577 5002 5384
subst 4591 3330 17 4600 5385
subst 4582 4584 512 4587 5386
mp 4578 4579 5387
intro 5388
mp 4575 952 5389
intro 5390
gen 5391
mp 4569 952 5392
intro 5393
dne 5394
mp 4566 952 5395
intro 5396
gen 5397
mp 465 4561 5398
intro 5399
dne 5400
mp 479 4555 5401
intro 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
gen 5408
gen 5409
mp 489 4548 5410
intro 5411
* 127 112
+ 5413 17
* 666 5414
+ 112 5415
= 5416 1
* 5 112
* 1 5418
* 17 112
* 1 5420
* 112 112
* 17 5422
* 1 5423
+ 17 5420
+ 5 5425
+ 5424 5426
+ 5421 5427
+ 5419 5428
+ 64 5429
* 5 5414
+ 5431 112
* 5432 561
+ 5433 17
= 1 5434
= 5434 1
+ 5424 5425
+ 5421 5437
+ 5419 5438
+ 64 5439
+ 5440 5
* 5 17
* 17 127
* 5 5443
* 112 127
* 5 5445
* 127 127
* 112 5447
* 5 5448
+ 112 5445
+ 5449 5450
+ 5446 5451
+ 5444 5452
+ 5442 5453
+ 5454 17
= 5455 1
+ 5439 5
+ 64 5457
+ 5453 17
+ 5442 5459
+ 5442 1
= 5460 5461
= 5459 1
+ 5438 5
+ 5419 5464
+ 5452 17
+ 5444 5466
+ 5444 1
= 5467 5468
= 5466 1
+ 5437 5
+ 5421 5471
+ 5451 17
+ 5446 5473
+ 5446 1
= 5474 5475
= 5473 1
+ 5425 5
+ 5424 5478
+ 5450 17
+ 5449 5480
+ 5449 1
= 5481 5482
= 5480 1
+ 5 5420
+ 17 5485
+ 112 25
+ 17 113
= 5487 5488
all 5203
spec 34 17 952
spec 5490 5 5491
spec 5489 5420 5492
+ 5420 5
+ 17 5494
+ 5445 17
+ 112 5496
= 5497 113
+ 5445 1
+ 1 5445
= 5499 5500
spec 15 5420 952
spec 5501 5 5502
refl 5495
law 5504
subst 5498 5494 5485 5503 5505
+ 5450 1
+ 112 5499
= 5507 5508
+ 2310 1
= 5510 5201
all 5511
spec 23 17 952
spec 5512 5420 5513
spec 5509 5 5514
subst 5484 5495 5486 5506 5515
subst 5484 5486 5426 5493 5516
refl 5479
law 5518
subst 5483 5478 5426 5517 5519
+ 5451 1
+ 5449 5507
= 5521 5522
* 364 364
* 127 5524
* 17 5525
+ 5526 5
+ 5527 1
+ 5526 8
= 5528 5529
all 5530
spec 23 5424 952
spec 5531 5425 5532
spec 5523 5 5533
subst 5477 5479 5427 5520 5534
refl 5472
law 5536
subst 5476 5471 5427 5535 5537
+ 5452 1
+ 5446 5521
= 5539 5540
* 17 4603
+ 5542 5
+ 5543 1
+ 5542 8
= 5544 5545
all 5546
spec 23 5421 952
spec 5547 5437 5548
spec 5541 5 5549
subst 5470 5472 5428 5538 5550
refl 5465
law 5552
subst 5469 5464 5428 5551 5553
+ 5453 1
+ 5444 5539
= 5555 5556
* 112 364
* 17 5558
+ 5559 5
+ 5560 1
+ 5559 8
= 5561 5562
all 5563
spec 23 5419 952
spec 5564 5438 5565
spec 5557 5 5566
subst 5463 5465 5429 5554 5567
refl 5458
law 5569
subst 5462 5457 5429 5568 5570
+ 5454 1
+ 5442 5555
= 5572 5573
+ 5494 1
+ 5420 8
= 5575 5576
all 5577
spec 23 64 952
spec 5578 5439 5579
spec 5574 5 5580
subst 5456 5458 5430 5571 5581
= 5434 42
= 5433 1
+ 5421 17
+ 64 5585
+ 51 112
* 5586 5587
+ 5446 112
+ 5442 5589
* 5590 4924
= 5591 1
+ 64 5419
+ 5593 5438
+ 5442 5444
+ 5595 1
+ 5442 5468
= 5596 5597
spec 5578 5419 5579
spec 5598 5438 5599
* 64 5587
* 5585 5587
+ 5601 5602
* 5442 4924
* 5589 4924
+ 5604 5605
= 5606 1
+ 5593 5602
+ 5595 5605
= 5609 5596
= 5605 1
+ 5421 5424
+ 5612 5425
+ 5446 5449
+ 5614 1
+ 5446 5482
= 5615 5616
spec 5547 5424 5548
spec 5617 5425 5618
* 5421 5587
* 17 5587
+ 5620 5621
* 5446 4924
* 112 4924
+ 5623 5624
= 5625 1
+ 5612 5621
+ 5614 5624
= 5628 5615
= 5624 1
+ 4778 5420
* 112 51
+ 5632 5445
= 5633 5500
spec 53 17 952
refl 5631
law 5636
subst 5634 4778 17 5635 5637
* 112 216
+ 5632 238
= 5639 5640
* 127 8
* 127 5
+ 5643 5289
= 5642 5644
all 5645
spec 74 17 952
spec 5646 51 5647
spec 5641 112 5648
subst 5630 5631 5425 5638 5649
refl 5627
law 5651
subst 5629 5621 5425 5650 5652
+ 1 5624
= 5625 5654
= 5623 1
* 5421 51
* 5421 112
+ 5657 5658
* 5446 51
* 5446 127
+ 5660 5661
= 5662 1
+ 5421 5658
+ 5446 5661
= 5665 5475
= 5661 1
* 5420 112
* 1 5668
* 5445 127
* 5 5670
= 5671 59
* 5445 1
* 112 5289
= 5673 5674
* 5643 1
* 127 59
= 5676 5677
all 5678
spec 86 17 952
spec 5679 112 5680
spec 5675 112 5681
refl 5669
law 5683
subst 5672 5668 5423 5682 5684
* 5446 1
* 5 5673
= 5686 5687
spec 85 5420 5286
spec 5688 112 5689
subst 5667 5669 5424 5685 5690
refl 5664
law 5692
subst 5666 5658 5424 5691 5693
+ 1 5661
= 5662 5695
spec 53 5421 952
refl 5659
law 5698
subst 5696 5657 5421 5697 5699
subst 5663 5664 5612 5694 5700
* 5446 216
+ 5660 5686
= 5702 5703
* 5542 8
* 5542 5
* 5542 1
+ 5706 5707
= 5705 5708
all 5709
spec 74 5421 952
spec 5710 51 5711
spec 5704 112 5712
subst 5656 5659 5612 5701 5713
refl 5622
law 5715
subst 5655 5620 5612 5714 5716
subst 5626 5627 5613 5653 5717
* 5589 1
+ 5686 238
= 5719 5720
* 5543 1
+ 5707 59
= 5722 5723
all 5724
spec 80 5421 952
spec 5725 17 5726
spec 5721 5587 5727
subst 5611 5622 5613 5718 5728
subst 5611 5613 5438 5619 5729
refl 5608
law 5731
subst 5610 5602 5438 5730 5732
+ 1 5605
= 5606 5734
= 5604 1
* 64 51
* 64 112
+ 5737 5738
* 5442 51
* 5442 127
+ 5740 5741
= 5742 1
+ 64 5738
+ 5442 5741
= 5745 5461
* 5442 1
* 5 70
= 5747 5748
spec 85 5 5286
spec 5749 112 5750
refl 5744
law 5752
subst 5746 5738 5419 5751 5753
+ 1 5741
= 5742 5755
spec 53 64 952
refl 5739
law 5758
subst 5756 5737 64 5757 5759
subst 5743 5744 5593 5754 5760
* 5442 216
+ 5740 5747
= 5762 5763
* 5420 8
* 5420 5
* 5420 1
+ 5766 5767
= 5765 5768
all 5769
spec 74 64 952
spec 5770 51 5771
spec 5764 112 5772
subst 5736 5739 5593 5761 5773
refl 5603
law 5775
subst 5735 5601 5593 5774 5776
subst 5607 5608 5594 5733 5777
* 5590 1
+ 5747 5719
= 5779 5780
* 5494 1
+ 5767 59
= 5782 5783
all 5784
spec 80 64 952
spec 5785 5585 5786
spec 5781 5587 5787
subst 5592 5603 5594 5778 5788
subst 5592 5594 5440 5600 5789
* 5586 283
* 5590 561
= 5792 5779
= 561 1
+ 112 51
spec 5181 51 5182
= 1 4956
= 4956 1
+ 112 0
s 5799
= 4963 193
add0 112
law 5802
refl 5800
law 5804
subst 5801 5799 112 5803 5805
addS 112 0
law 5807
subst 5798 5800 283 5806 5808
refl 5795
law 5810
subst 5797 5795 283 5809 5811
subst 5794 5795 5587 5796 5812
refl 5791
law 5814
subst 5793 283 5587 5813 5815
* 1 561
= 5433 5817
= 5432 1
+ 64 5421
+ 5820 17
+ 5442 5446
+ 5822 1
+ 5442 5475
= 5823 5824
spec 5578 5421 5579
spec 5825 17 5826
= 5432 2508
= 5431 1
* 1 5485
* 5 25
+ 5442 59
= 5831 5832
spec 73 5 4829
spec 5833 5420 5834
= 5431 59
= 5414 1
= 5414 42
= 5289 5281
spec 66 112 952
spec 5839 17 5840
refl 445
law 5842
subst 5838 348 5420 5841 5843
subst 5837 5494 5485 5503 5844
refl 448
law 5846
subst 5836 445 5485 5845 5847
subst 5829 5830 5820 5835 5848
refl 449
law 5850
subst 5828 448 5820 5849 5851
subst 5819 5821 5586 5827 5852
refl 450
law 5854
subst 5818 449 5586 5853 5855
subst 5584 5791 5588 5816 5856
subst 5584 5588 5440 5790 5857
refl 451
law 5859
subst 5583 450 5440 5858 5860
subst 5436 5441 5430 5582 5861
subst 5435 451 5430 5862 5860
+ 5424 5485
+ 5421 5864
+ 5419 5865
+ 64 5866
+ 17 5867
+ 17 5445
+ 5449 5869
+ 5446 5870
+ 5444 5871
+ 5442 5872
+ 112 5873
= 5874 1
+ 17 5866
+ 64 5876
+ 112 5872
+ 5442 5878
= 5879 5461
= 5878 1
+ 17 5865
+ 5419 5882
+ 112 5871
+ 5444 5884
= 5885 5468
= 5884 1
+ 17 5864
+ 5421 5888
+ 112 5870
+ 5446 5890
= 5891 5475
= 5890 1
+ 5424 5486
+ 112 5869
+ 5449 5895
= 5896 5482
refl 5894
law 5898
subst 5897 5486 5426 5493 5899
+ 112 5482
+ 5449 113
= 5901 5902
spec 5490 5424 5491
spec 5903 5485 5904
subst 5893 5894 5427 5900 5905
refl 5889
law 5907
subst 5892 5888 5427 5906 5908
+ 112 5475
+ 5446 113
= 5910 5911
spec 5490 5421 5491
spec 5912 5864 5913
subst 5887 5889 5428 5909 5914
refl 5883
law 5916
subst 5886 5882 5428 5915 5917
+ 112 5468
+ 5444 113
= 5919 5920
spec 5490 5419 5491
spec 5921 5865 5922
subst 5881 5883 5429 5918 5923
refl 5877
law 5925
subst 5880 5876 5429 5924 5926
+ 112 5461
+ 5442 113
= 5928 5929
spec 5490 64 5491
spec 5930 5866 5931
subst 5875 5877 5430 5927 5932
= 5416 113
= 5415 1
* 1 112
+ 1 5936
+ 51 5937
* 5938 5485
* 5 127
+ 5 5940
+ 51 5941
* 5942 5869
= 5943 1
+ 5419 5612
+ 64 5945
+ 5485 5946
+ 5444 5614
+ 5442 5948
+ 5869 5949
= 5950 1
+ 5424 5420
+ 5421 5952
+ 5419 5953
+ 64 5954
+ 5 5955
+ 5449 5445
+ 5446 5957
+ 5444 5958
+ 5442 5959
+ 17 5960
= 5961 1
+ 5 5954
+ 64 5963
+ 17 5959
+ 5442 5965
= 5966 5461
= 5965 1
+ 5 5953
+ 5419 5969
+ 17 5958
+ 5444 5971
= 5972 5468
= 5971 1
+ 5 5952
+ 5421 5975
+ 17 5957
+ 5446 5977
= 5978 5475
+ 17 5482
+ 5449 25
= 5980 5981
spec 5034 5424 5035
spec 5982 5420 5983
refl 5976
law 5985
subst 5979 5975 5864 5984 5986
+ 17 5475
+ 5446 25
= 5988 5989
spec 5034 5421 5035
spec 5990 5952 5991
subst 5974 5976 5865 5987 5992
refl 5970
law 5994
subst 5973 5969 5865 5993 5995
+ 17 5468
+ 5444 25
= 5997 5998
spec 5034 5419 5035
spec 5999 5953 6000
subst 5968 5970 5866 5996 6001
refl 5964
law 6003
subst 5967 5963 5866 6002 6004
+ 17 5461
+ 5442 25
= 6006 6007
spec 5034 64 5035
spec 6008 5954 6009
subst 5962 5964 5867 6005 6010
+ 5420 5946
+ 5 6012
+ 5445 5949
+ 17 6014
= 6015 25
= 6014 1
+ 5420 5945
+ 64 6018
+ 5445 5948
+ 5442 6020
= 6021 5461
= 6020 1
+ 5420 5612
+ 5419 6024
+ 5445 5614
+ 5444 6026
= 6027 5468
= 6026 1
+ 5420 5424
+ 5421 6030
+ 5445 5449
+ 5446 6032
= 6033 5475
spec 5501 5424 5502
refl 6031
law 6036
subst 6034 6030 5952 6035 6037
+ 5445 5475
+ 5446 5499
= 6039 6040
+ 4603 8
+ 4603 1
+ 5 6043
= 6042 6044
all 6045
spec 34 5420 952
spec 6046 5421 6047
spec 6041 5424 6048
subst 6029 6031 5953 6038 6049
refl 6025
law 6051
subst 6028 6024 5953 6050 6052
+ 5445 5468
+ 5444 5499
= 6054 6055
spec 6046 5419 6047
spec 6056 5612 6057
subst 6023 6025 5954 6053 6058
refl 6019
law 6060
subst 6022 6018 5954 6059 6061
+ 5445 5461
+ 5442 5499
= 6063 6064
spec 6046 64 6047
spec 6065 5945 6066
subst 6017 6019 5955 6062 6067
refl 6013
law 6069
subst 6016 6012 5955 6068 6070
+ 5869 1
+ 17 5499
= 6072 6073
spec 4681 5420 4682
spec 6074 5946 6075
subst 5951 6013 5956 6071 6076
subst 5951 5956 5867 6011 6077
* 51 5485
* 5937 5485
+ 6079 6080
* 51 5869
* 5941 5869
+ 6082 6083
= 6084 1
+ 5485 6080
+ 5869 6083
= 6087 6072
= 6083 1
+ 5419 5424
+ 5820 6090
+ 5444 5449
+ 5822 6092
= 6093 1
+ 5421 6090
+ 64 6095
+ 5446 6092
+ 5442 6097
= 6098 5461
+ 5446 5468
+ 5444 5475
= 6100 6101
+ 5542 1
+ 5 6103
= 5545 6104
all 6105
spec 34 5421 952
spec 6106 5419 6107
spec 6102 5424 6108
refl 6096
law 6110
subst 6099 6095 5945 6109 6111
spec 5825 6090 5826
subst 6094 6096 5946 6112 6113
* 5936 5485
+ 5830 6115
* 5 5869
* 5940 5869
+ 6117 6118
= 6119 1
+ 5820 6115
+ 5822 6118
= 6122 5823
= 6118 1
* 5936 5
* 5936 5420
+ 6125 6126
* 5940 17
* 5940 5445
+ 6128 6129
= 6130 1
+ 5419 6126
+ 5444 6129
= 6133 5468
= 6129 1
* 112 5420
* 1 6136
* 127 5445
* 5 6138
= 6139 59
= 6138 1
* 348 112
* 5413 127
= 6143 5281
refl 6142
law 6145
subst 6144 348 5420 5841 6146
= 1 6143
* 5413 1
* 127 238
= 6149 6150
all 5303
spec 86 112 952
spec 6152 17 6153
spec 6151 112 6154
subst 6148 6142 6136 6155 6146
subst 6141 6142 5668 6147 6156
subst 6141 5668 5423 5682 6157
refl 6137
law 6159
subst 6140 6136 5423 6158 6160
* 5940 1
* 5 5289
= 6162 6163
spec 85 112 5286
spec 6164 5420 6165
subst 6135 6137 5424 6161 6166
refl 6132
law 6168
subst 6134 6126 5424 6167 6169
+ 1 6129
= 6130 6171
= 6128 1
* 1 148
* 5 146
= 6175 59
spec 5839 5 5840
refl 6174
law 6178
subst 6176 148 5418 6177 6179
spec 6164 5 6165
subst 6173 6174 5419 6180 6181
refl 6127
law 6183
subst 6172 6125 5419 6182 6184
subst 6131 6132 6090 6170 6185
* 5940 25
+ 6128 6162
= 6187 6188
* 17 364
* 6190 8
* 6190 5
* 6190 1
+ 6192 6193
= 6191 6194
all 6195
spec 74 5936 952
spec 6196 5 6197
spec 6189 5420 6198
subst 6124 6127 6090 6186 6199
refl 6121
law 6201
subst 6123 6115 6090 6200 6202
+ 1 6118
= 6119 6204
refl 6116
law 6206
subst 6205 5830 5820 5835 6207
subst 6120 6121 6091 6203 6208
* 5941 1
+ 59 6162
= 6210 6211
spec 79 5936 4855
spec 6212 5485 6213
subst 6089 6116 6091 6209 6214
subst 6089 6091 5946 6114 6215
refl 6086
law 6217
subst 6088 6080 5946 6216 6218
+ 1 6083
= 6084 6220
= 6082 1
* 51 5420
+ 5251 6223
* 51 5445
+ 4300 6225
= 6226 1
+ 5 6223
+ 17 6225
= 6229 25
spec 56 5420 952
refl 6228
law 6232
subst 6230 6223 5420 6231 6233
+ 1 6225
= 6226 6235
spec 56 5 952
refl 6224
law 6238
subst 6236 5251 5 6237 6239
subst 6227 6228 5485 6234 6240
* 51 25
+ 4300 55
= 6242 6243
* 51 8
+ 5251 55
= 6245 6246
all 6247
spec 74 51 952
spec 6248 5 6249
spec 6244 5420 6250
subst 6222 6224 5485 6241 6251
refl 6081
law 6253
subst 6221 6079 5485 6252 6254
subst 6085 6086 5947 6219 6255
* 5942 1
+ 55 6210
= 6257 6258
spec 4947 5937 4948
spec 6259 5485 6260
subst 5944 6081 5947 6256 6261
subst 5944 5947 5867 6078 6262
* 5938 445
* 5942 5414
= 6265 6257
refl 6264
law 6267
subst 6266 445 5485 5845 6268
* 1 5414
= 5415 6270
= 666 1
+ 5937 51
+ 5941 51
= 6274 1
+ 51 5936
+ 1 6276
+ 5 216
+ 51 8
= 6278 6279
spec 34 1 952
spec 33 51 6281
spec 6280 5936 6282
+ 5936 51
+ 1 6284
+ 5940 51
+ 5 6286
= 6287 8
+ 5940 1
+ 1 5940
= 6289 6290
spec 15 5936 952
spec 6291 51 6292
refl 6285
law 6294
subst 6288 6284 6276 6293 6295
+ 5941 1
+ 5 6289
= 6297 6298
spec 22 5936 4724
spec 6299 51 6300
subst 6275 6285 6277 6296 6301
subst 6275 6277 5938 6283 6302
s 5937
= 1 6274
+ 5937 0
s 6306
+ 5941 0
s 6308
= 6309 193
add0 5937
law 6311
refl 6307
law 6313
subst 6310 6306 5937 6312 6314
addS 5937 0
law 6316
subst 6275 6307 6304 6315 6317
refl 6273
law 6319
subst 6305 6273 6304 6318 6320
= 666 193
= 568 1
* 5587 1
* 4924 5
= 6325 1
+ 55 238
+ 5251 5643
= 6328 1
+ 1 238
+ 5 5643
= 6331 8
spec 5839 1 5840
refl 6330
law 6334
subst 6332 238 5936 6333 6335
+ 1 5643
= 6328 6337
refl 6327
law 6339
subst 6338 55 1 5348 6340
subst 6329 6330 5937 6336 6341
* 4924 1
+ 55 5289
= 6343 6344
spec 4947 112 4948
spec 6345 1 6346
subst 6326 6327 5937 6342 6347
= 568 64
refl 288
law 6350
subst 6349 283 5587 5813 6351
subst 6323 6324 5937 6348 6352
refl 444
law 6354
subst 6322 288 5937 6353 6355
subst 6272 6304 6273 6321 6356
subst 6272 6273 5938 6303 6357
refl 446
law 6359
subst 6271 444 5938 6358 6360
subst 5935 6264 5939 6269 6361
subst 5935 5939 5867 6263 6362
refl 447
law 6364
subst 5934 446 5867 6363 6365
subst 5417 5868 5430 5933 6366
subst 5417 5430 451 5863 6367
gen 6368
gen 6369
gen 6370
gen 6371
mp 456 5412 6372
intro 6373
imp 423 4118
all 6375
imp 6376 89
all 6377
imp 6378 89
imp 204 6379
all 6380
spec 6380 1 952
spec 92 1 952
mp 92 6382 6383
intro 6384
imp 287 4118
all 6386
imp 6387 89
all 6388
imp 6389 89
imp 379 6390
imp 6380 6391
all 6392
imp 858 434
all 6394
imp 6395 89
all 6396
imp 6397 89
imp 97 6398
ind 6380
* 6 112
s 6401
* 6402 1
* 303 0
s 6404
= 6403 6405
imp 6406 89
all 6407
imp 6408 89
imp 858 6409
all 6410
spec 6396 0 952
spec 181 1 952
imp 97 186
imp 896 6414
spec 1040 0 1041
spec 6415 1 6416
mp 858 6417 952
spec 97 1 952
mp 97 6418 6419
mp 180 6413 6420
intro 6421
dne 6422
intro 6423
gen 6424
mp 6411 6412 6425
intro 6426
intro 6427
mp 6399 6400 6428
spec 3289 5 3290
mp 102 6430 3292
mp 379 6431 952
mp 204 952 6432
* 2801 17
s 6434
= 4128 6435
imp 6436 89
all 6437
imp 6438 89
imp 1170 6439
all 6440
imp 6441 89
all 6442
imp 6443 89
* 384 5
= 6445 4343
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
= 113 112
imp 6452 89
all 6453
imp 6454 89
* 514 5
= 6456 4354
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 4109 6463
imp 4281 6464
imp 2799 6465
imp 2792 6466
imp 2392 2849
imp 229 6468
all 6469
* 685 5
s 4379
= 6471 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 379 6479
imp 2930 6480
imp 6470 6481
imp 2845 6482
all 6483
= 216 519
imp 6485 89
all 6486
imp 6487 89
= 59 690
imp 6489 89
all 6490
imp 6491 89
imp 363 6492
imp 229 6493
all 6494
* 718 5
* 898 1
s 6497
= 6496 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 379 6505
imp 375 6506
imp 6495 6507
imp 6488 6508
all 6509
all 6510
spec 400 112 952
spec 6511 17 6512
spec 6484 17 6513
spec 6467 5 6514
mp 359 6515 952
mp 371 6516 952
spec 92 17 952
mp 6455 6517 6518
mp 740 6519 952
= 7 563
imp 6521 89
all 6522
imp 6523 89
* 4484 17
s 6525
= 4516 6526
imp 6527 89
all 6528
imp 6529 89
imp 6524 6530
all 6531
imp 6532 89
all 6533
imp 6534 89
= 7 1051
imp 6536 89
all 6537
imp 6538 89
* 3058 1
* 3089 17
s 6541
= 6540 6542
imp 6543 89
all 6544
imp 6545 89
imp 6539 6546
all 6547
imp 6548 89
all 6549
imp 6550 89
* 127 6526
+ 6552 17
* 4484 6553
s 6554
= 4516 6555
imp 6556 89
all 6557
imp 6558 89
imp 6524 6559
all 6560
* 17 4343
+ 6562 1
spec 6549 6563 952
* 718 1
= 6565 5
imp 6566 89
all 6567
imp 6568 89
s 4593
* 4177 6570
* 112 6570
+ 6572 5
* 2801 6573
s 6574
= 1 6555
* 4484 1
s 6577
* 127 6578
+ 6579 1
* 4484 6580
s 6581
* 4486 6578
= 6582 6583
* 3089 1
s 6585
* 5 6586
+ 6587 1
* 3089 6588
s 6589
* 3089 5
s 6591
* 6592 6586
= 6590 6593
all 6594
spec 411 2801 952
spec 6595 112 6596
spec 6584 5 6597
refl 6575
law 6599
subst 6576 6575 6571 6598 6600
* 4486 6526
= 4516 6602
imp 6603 89
all 6604
imp 6605 89
* 3089 364
s 6607
= 6565 6608
imp 6609 89
all 6610
imp 6611 89
* 6608 5
= 6565 6613
imp 6614 89
all 6615
imp 6616 89
imp 6612 6617
= 4436 17
imp 6619 89
all 6620
imp 6621 89
= 4436 69
imp 6623 89
all 6624
imp 6625 89
imp 6622 6626
all 6627
* 193 512
s 6629
spec 249 6630 952
spec 6628 4177 6631
spec 6618 6570 6632
= 7 364
imp 6634 89
all 6635
imp 6636 89
= 6540 6608
imp 6638 89
all 6639
imp 6640 89
imp 4513 6641
spec 6642 1 952
spec 209 127 4061
spec 252 1 952
spec 251 127 6645
mp 6524 6646 952
mp 2228 6644 6647
mp 877 6648 952
mp 6637 6643 6649
mp 4520 6633 6650
mp 6606 952 6651
intro 6652
* 3089 112
s 6654
* 6608 6655
= 6540 6656
imp 6657 89
all 6658
imp 6659 89
subst 3524 1 127 952 3648
* 1051 690
s 6662
* 6663 1
= 6664 5
imp 6665 89
all 6666
imp 6667 89
* 6570 4177
= 1 6602
* 4486 1
* 1 4486
= 6671 6672
spec 66 4177 952
spec 6673 6570 6674
refl 6571
law 6676
subst 6670 6571 6669 6675 6677
* 2042 1
= 6679 6526
imp 6680 89
all 6681
imp 6682 89
= 6664 6655
imp 6684 89
all 6685
imp 6686 89
* 6655 5
= 6664 6688
imp 6689 89
all 6690
imp 6691 89
imp 6687 6692
* 1096 723
s 6694
* 6695 1
= 6696 17
imp 6697 89
all 6698
imp 6699 89
= 6696 69
imp 6701 89
all 6702
imp 6703 89
imp 6700 6704
all 6705
spec 249 2013 952
spec 6706 6570 6707
spec 6693 4177 6708
* 2013 17
= 6710 6570
spec 6681 17 952
mp 6711 6712 952
intro 6713
mp 6683 6709 6714
subst 6668 6669 6571 6678 6715
subst 6660 127 1 6661 6716
mp 6606 952 6717
intro 6718
mp 877 6653 6719
intro 6720
dne 6721
subst 6569 6571 6575 6601 6722
intro 6723
gen 6724
mp 6561 6564 6725
intro 6726
mp 6551 952 6727
intro 6728
gen 6729
mp 6448 952 6730
intro 6731
dne 6732
mp 6535 952 6733
intro 6734
gen 6735
mp 6451 6520 6736
intro 6737
dne 6738
mp 6444 952 6739
intro 6740
gen 6741
mp 6378 6433 6742
intro 6743
dne 6744
intro 6745
intro 6746
gen 6747
mp 6393 6429 6748
mp 6381 6385 6749
intro 6750
intro 6751
gen 6752
gen 6753
mp 443 6374 6754
intro 6755
s 148
* 17 6757
+ 6758 5
* 112 6759
s 6760
= 6761 1
* 17 17
* 5 6763
* 1 6764
* 1 17
+ 6766 5442
+ 6765 6767
+ 51 6768
s 348
* 6770 6757
= 1 6771
= 6771 1
+ 51 5442
+ 51 6766
* 6774 6775
+ 51 5420
+ 51 5418
* 6777 6778
= 6779 1
+ 6765 5442
+ 6775 6781
* 5 5423
+ 6783 5420
+ 6778 6784
= 6785 1
+ 6766 6781
+ 51 6787
+ 5418 6784
+ 51 6789
= 6790 216
+ 6783 1
+ 5418 6792
+ 5418 1
+ 6783 6794
= 6793 6795
+ 5443 8
+ 5443 1
+ 5 6798
= 6797 6799
all 6800
spec 34 6766 952
spec 6801 6765 6802
spec 6796 5442 6803
refl 6788
law 6805
subst 6791 6787 6768 6804 6806
+ 6778 1
+ 51 6794
= 6808 6809
+ 4943 1
= 6811 6279
all 6812
spec 23 51 952
spec 6813 6766 6814
spec 6810 6781 6815
subst 6786 6788 6769 6807 6816
* 51 6775
* 5442 6775
+ 6818 6819
* 51 6778
* 5420 6778
+ 6821 6822
= 6823 1
+ 6775 6819
+ 6778 6822
= 6826 6808
= 6822 1
+ 5442 6765
+ 5420 1
+ 1 5420
= 6830 6831
spec 15 5442 952
spec 6832 6765 6833
* 5442 6766
+ 5740 6835
* 5420 51
* 5420 5418
+ 6837 6838
= 6839 1
+ 5442 6835
+ 5420 6838
= 6842 6830
= 6838 1
* 1 6763
* 5 6845
* 5 5422
* 17 6847
= 6848 1
* 64 6763
spec 5749 6763 5750
* 59 6763
* 69 5422
* 1 5422
= 6853 6854
= 70 6766
spec 66 5 952
spec 6856 1 6857
refl 6852
law 6859
subst 6855 59 64 6858 6860
= 1 6853
* 148 1
* 112 59
= 6863 6864
all 6865
spec 86 5 952
spec 6866 1 6867
spec 84 6763 6868
subst 6862 6852 6846 6869 6860
subst 6849 6852 6850 6861 6870
subst 6849 6850 6765 6851 6871
* 17 6766
* 5 6873
* 112 5418
* 17 6875
= 6876 70
= 6875 1
* 6766 17
* 5418 1
* 5 238
= 6880 6881
spec 85 17 5286
spec 6882 17 6883
* 70 17
* 148 112
= 6886 5936
= 238 5936
spec 66 17 952
spec 6888 1 6889
refl 6885
law 6891
subst 6887 70 6766 6890 6892
= 1 6886
spec 5679 1 5680
spec 6865 17 6895
subst 6894 6885 6873 6896 6892
subst 6878 6885 6879 6893 6897
subst 6878 6879 6845 6884 6898
refl 6874
law 6900
subst 6877 6873 6845 6899 6901
* 17 238
= 5767 6903
spec 6866 17 6867
spec 6904 6766 6905
subst 6844 6874 6846 6902 6906
subst 6844 6846 6765 6872 6907
refl 6841
law 6909
subst 6843 6835 6765 6908 6910
+ 1 6838
= 6839 6912
spec 53 5442 952
refl 6836
law 6915
subst 6913 5740 5442 6914 6916
subst 6840 6841 6829 6911 6917
* 5420 216
+ 6837 5767
= 6919 6920
* 5445 8
* 5445 5
+ 6923 5673
= 6922 6924
all 6925
spec 74 5442 952
spec 6926 51 6927
spec 6921 6766 6928
subst 6828 6836 6829 6918 6929
subst 6828 6829 6781 6834 6930
refl 6825
law 6932
subst 6827 6819 6781 6931 6933
+ 1 6822
= 6823 6935
= 6821 1
* 51 51
* 51 6766
+ 6938 6939
* 51 5418
+ 6938 6941
= 6942 1
+ 51 6939
+ 51 6941
= 6945 216
spec 56 6766 952
refl 6944
law 6948
subst 6946 6939 6766 6947 6949
+ 1 6941
= 6942 6951
spec 56 51 952
refl 6940
law 6954
subst 6952 6938 51 6953 6955
subst 6943 6944 6775 6950 6956
* 51 216
+ 6938 55
= 6958 6959
spec 6248 51 6249
spec 6960 6766 6961
subst 6937 6940 6775 6957 6962
refl 6820
law 6964
subst 6936 6818 6775 6963 6965
subst 6824 6825 6782 6934 6966
* 6777 1
+ 55 5767
= 6968 6969
spec 4947 5442 4948
spec 6970 6775 6971
subst 6780 6820 6782 6967 6972
subst 6780 6782 6769 6817 6973
* 6774 402
* 6777 6757
= 6976 6968
= 6757 1
+ 6766 51
+ 1 5418
= 6794 6980
spec 15 6766 952
spec 6981 51 6982
s 6766
+ 5418 51
= 1 6985
= 6985 1
+ 6766 0
s 6988
+ 5418 0
s 6990
= 6991 193
add0 6766
law 6993
refl 6989
law 6995
subst 6992 6988 6766 6994 6996
addS 6766 0
law 6998
subst 6987 6989 6984 6997 6999
refl 6979
law 7001
subst 6986 6979 6984 7000 7002
= 6757 193
refl 402
law 7005
subst 7004 70 6766 6890 7006
subst 6978 6984 6979 7003 7007
subst 6978 6979 6775 6983 7008
refl 6975
law 7010
subst 6977 402 6775 7009 7011
* 1 6757
= 6771 7013
= 6770 1
+ 5442 51
spec 6832 51 6833
s 5442
+ 5420 51
= 1 7019
= 7019 1
+ 5442 0
s 7022
+ 5420 0
s 7024
= 7025 193
add0 5442
law 7027
refl 7023
law 7029
subst 7026 7022 5442 7028 7030
addS 5442 0
law 7032
subst 7021 7023 7018 7031 7033
refl 7016
law 7035
subst 7020 7016 7018 7034 7036
= 6770 193
spec 6888 5 6889
refl 407
law 7040
subst 7038 69 5442 7039 7041
subst 7015 7018 7016 7037 7042
subst 7015 7016 6774 7017 7043
refl 408
law 7045
subst 7014 407 6774 7044 7046
subst 6773 6975 6776 7012 7047
subst 6773 6776 6769 6974 7048
subst 6772 408 6769 7049 7046
+ 6768 51
+ 5418 5420
+ 6783 7052
+ 7053 51
= 7054 1
+ 51 6767
+ 6765 7056
+ 6783 216
+ 51 6792
= 7058 7059
* 17 5448
+ 7061 8
+ 7061 1
+ 5 7063
= 7062 7064
all 7065
spec 34 6765 952
spec 7066 51 7067
spec 7060 6767 7068
+ 6767 51
+ 6765 7070
+ 7052 51
+ 6783 7072
= 7073 6792
= 7072 1
+ 6766 6774
+ 5418 216
= 7077 6809
spec 6801 51 6802
spec 7078 5442 7079
+ 6766 7016
+ 5418 7019
= 7082 6794
refl 7081
law 7084
subst 7083 7016 6774 7017 7085
+ 7052 1
+ 5418 6830
= 7087 7088
+ 5443 5
+ 7090 1
= 7091 6797
all 7092
spec 23 6766 952
spec 7093 5442 7094
spec 7089 51 7095
subst 7075 7081 7076 7086 7096
subst 7075 7076 7056 7080 7097
refl 7071
law 7099
subst 7074 7070 7056 7098 7100
+ 7053 1
+ 6783 7087
= 7102 7103
+ 7061 5
+ 7105 1
= 7106 7062
all 7107
spec 23 6765 952
spec 7108 6767 7109
spec 7104 51 7110
subst 7055 7071 7057 7101 7111
subst 7055 7057 6769 7069 7112
s 6768
= 1 7054
+ 6768 0
s 7116
+ 7053 0
s 7118
= 7119 193
add0 6768
law 7121
refl 7117
law 7123
subst 7120 7116 6768 7122 7124
addS 6768 0
law 7126
subst 7055 7117 7114 7125 7127
refl 7051
law 7129
subst 7115 7051 7114 7128 7130
= 6761 193
= 6760 1
* 1 5442
+ 7134 5
+ 1 7135
* 17 7136
* 5 5420
+ 7138 17
+ 5 7139
* 112 7140
= 7141 1
* 17 7135
+ 70 7143
* 112 7139
+ 148 7145
= 7146 1
+ 6766 7143
+ 5418 7145
= 7149 6794
= 7145 1
* 17 7134
+ 7152 69
* 112 7138
+ 7154 348
= 7155 1
+ 6765 69
+ 6783 348
= 7158 6792
refl 7157
law 7160
subst 7159 69 5442 7039 7161
+ 1 348
= 7155 7163
= 7154 1
* 17 5442
* 1 7166
* 5 6136
= 7168 59
= 6136 1
* 5442 17
spec 6904 17 6905
* 69 17
= 6142 5936
refl 7173
law 7175
subst 7174 69 5442 7039 7176
= 1 6142
* 348 1
* 112 70
= 7179 7180
spec 5679 5 5680
spec 7181 17 7182
subst 7178 7173 7166 7183 7176
subst 7170 7173 7171 7177 7184
subst 7170 7171 6764 7172 7185
refl 7167
law 7187
subst 7169 7166 6764 7186 7188
* 6766 5442
spec 6882 5442 6883
* 70 5442
* 148 5420
= 7193 5421
refl 7192
law 7195
subst 7194 70 6766 6890 7196
= 1 7193
spec 6865 5442 6895
subst 7198 7192 7152 7199 7196
subst 7165 7192 7190 7197 7200
subst 7165 7190 7167 7191 7201
subst 7165 7167 6765 7189 7202
refl 7153
law 7204
subst 7164 7152 6765 7203 7205
subst 7156 7157 6781 7162 7206
+ 7138 1
* 112 7208
+ 7154 238
= 7209 7210
spec 5646 7134 5647
spec 7211 5 7212
subst 7151 7153 6781 7207 7213
refl 7148
law 7215
subst 7150 7143 6781 7214 7216
+ 1 7145
= 7146 7218
refl 7144
law 7220
subst 7219 70 6766 6890 7221
subst 7147 7148 6787 7217 7222
spec 5646 1 5647
spec 4791 7135 7224
subst 7142 7144 6787 7223 7225
subst 7142 6787 6768 6804 7226
= 6760 238
= 6759 1
+ 7135 1
+ 7139 5
= 7231 1
+ 7134 13
+ 7138 8
+ 5 7208
= 7234 7235
* 17 5445
+ 7237 8
+ 7237 1
+ 5 7239
= 7238 7240
all 7241
spec 34 7134 952
spec 7242 1 7243
spec 7236 5 7244
+ 7134 8
+ 7138 18
= 7247 7208
refl 7246
law 7249
subst 7248 8 13 4992 7250
+ 7139 1
+ 7138 25
= 7252 7253
+ 7237 5
+ 7255 1
= 7256 7238
all 7257
spec 23 7134 952
spec 7258 5 7259
spec 7254 1 7260
subst 7232 7246 7233 7251 7261
subst 7232 7233 7136 7245 7262
= 6759 13
= 6758 1
* 5 6775
* 17 6778
= 7267 1
+ 5 7134
spec 4087 7134 4088
* 5 6766
+ 4775 7271
* 17 5418
+ 4778 7273
= 7274 1
+ 5 7271
+ 17 7273
= 7277 25
= 7273 1
* 64 17
spec 5749 17 5750
* 59 17
* 69 112
= 7283 5936
refl 7282
law 7285
subst 7284 59 64 6858 7286
= 1 7283
spec 84 17 6868
subst 7288 7282 7271 7289 7286
subst 7279 7282 7280 7287 7290
subst 7279 7280 7134 7281 7291
refl 7276
law 7293
subst 7278 7271 7134 7292 7294
+ 1 7273
= 7274 7296
refl 7272
law 7298
subst 7297 4775 5 4801 7299
subst 7275 7276 7269 7295 7300
spec 4808 6766 4809
subst 7268 7272 7269 7301 7302
subst 7268 7269 7135 7270 7303
= 6758 70
refl 403
law 7306
subst 7305 402 6775 7009 7307
subst 7265 7266 7135 7304 7308
refl 404
law 7310
subst 7264 403 7135 7309 7311
subst 7229 7230 7136 7263 7312
refl 405
law 7314
subst 7228 404 7136 7313 7315
subst 7133 7137 6768 7227 7316
refl 406
law 7318
subst 7132 405 6768 7317 7319
subst 6762 7114 7051 7131 7320
subst 6762 7051 6769 7113 7321
subst 6762 6769 408 7050 7322
gen 7323
gen 7324
gen 7325
mp 412 6756 7326
intro 7327
* 860 5
* 2013 1
s 7330
= 7329 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
= 58 364
imp 7339 89
all 7340
spec 2798 193 952
spec 220 1 952
mp 220 7342 7343
= 113 127
imp 7345 89
all 7346
imp 7347 89
imp 635 186
imp 2683 7349
spec 1040 17 1041
spec 7350 112 7351
+ 193 5
= 7353 17
spec 421 5 952
+ 6 17
= 7356 1
+ 51 13
+ 168 5
= 1 7359
= 7359 1
+ 51 17
+ 7362 5
= 7363 1
+ 51 18
= 7365 216
refl 6279
law 7367
subst 7366 8 13 4992 7368
+ 7362 1
+ 51 25
= 7370 7371
spec 6813 5 6814
spec 7372 1 7373
subst 7364 6279 7358 7369 7374
= 7359 13
= 168 1
+ 5 51
spec 4087 51 4088
+ 17 51
= 1 7380
= 7380 1
+ 5 0
s 7383
+ 17 0
s 7385
= 7386 193
add0 5
law 7388
refl 7384
law 7390
subst 7387 7383 5 7389 7391
addS 5 0
law 7393
subst 7382 7384 6 7392 7394
refl 7378
law 7396
subst 7381 7378 6 7395 7397
subst 7377 7378 4943 7379 7398
refl 7
law 7400
subst 7376 6 4943 7399 7401
subst 7361 6811 7358 7375 7402
subst 7360 7 7358 7403 7401
+ 216 5
spec 6813 1 6814
spec 6812 5 7406
= 7356 42
= 6 1
+ 1 51
spec 15 1 952
spec 14 51 7411
= 1 7378
= 7378 1
+ 1 0
s 7415
= 7384 193
add0 1
law 7418
refl 7416
law 7420
subst 7417 7415 1 7419 7421
addS 1 0
law 7423
subst 7414 7416 193 7422 7424
refl 7410
law 7426
subst 7413 7410 193 7425 7427
subst 7409 7410 216 7412 7428
refl 7353
law 7430
subst 7408 193 216 7429 7431
subst 7357 7405 7358 7407 7432
subst 7357 7358 7 7404 7433
subst 7357 7 17 952 7434
mp 7354 7355 7435
intro 7436
mp 423 7352 7437
mp 7348 7438 952
mp 4109 7344 7439
* 2952 5
s 6679
= 7441 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
* 860 1
* 859 859
* 859 7451
s 7452
= 7450 7453
imp 7454 89
all 7455
= 216 859
imp 7457 89
all 7458
imp 7459 89
spec 346 380 952
= 216 568
imp 7462 89
all 7463
imp 7464 89
imp 229 7465
imp 4289 7466
spec 236 168 952
spec 7467 364 7468
mp 4285 7469 4321
mp 2845 7470 952
mp 7460 7461 7471
* 1142 5
s 6664
= 7473 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
* 561 17
* 561 2951
* 7482 7483
+ 7484 5
* 2952 7485
= 7486 7442
imp 7487 89
all 7488
imp 7489 89
* 283 5
* 283 859
* 7491 7492
+ 7493 1
spec 7479 7494 952
* 860 7494
* 2013 7493
s 7497
= 7496 7498
spec 7488 7493 952
= 7486 1
* 860 7493
+ 7502 7450
* 2952 7484
+ 7504 7441
= 7505 1
+ 7502 7453
* 2951 2951
* 2951 7508
s 7509
+ 7504 7510
= 7511 1
* 513 7493
s 7513
+ 7502 7514
* 758 7484
s 7516
+ 7504 7517
= 7518 1
+ 860 513
* 7520 7493
s 7521
+ 2952 758
* 7523 7484
s 7524
* 1 7484
s 7526
= 7525 7527
= 1 2042
= 2042 1
+ 283 168
* 7531 512
s 7532
+ 561 283
* 7534 519
s 7535
= 7536 1
+ 859 513
s 7538
= 1 7523
+ 2952 1
+ 2951 1
s 7542
= 7541 7543
spec 11 859 952
spec 7544 513 7545
refl 7520
law 7547
subst 7540 7520 7539 7546 7548
= 7536 193
* 7534 1
+ 571 288
= 7551 7552
+ 563 5
* 7554 1
+ 3520 59
= 7555 7556
all 7557
spec 80 283 952
spec 7558 168 7559
spec 7553 512 7560
refl 7533
law 7562
subst 7550 7532 7538 7561 7563
subst 7537 7539 7520 7549 7564
* 1 519
s 7566
= 2042 7567
+ 283 17
s 7569
= 1 7534
addS 283 17
law 7572
refl 7531
law 7574
subst 7571 7531 7570 7573 7575
= 563 193
+ 561 112
= 1 7578
refl 7569
law 7580
subst 7579 7569 127 952 7581
refl 561
law 7583
subst 7577 127 7569 7582 7584
subst 4955 7570 7531 7576 7585
refl 2013
law 7587
subst 7568 561 7531 7586 7588
subst 7530 7533 7520 7565 7589
subst 7529 2013 7520 7590 7588
refl 7522
law 7592
subst 7528 7520 2013 7591 7593
+ 7502 7513
s 7595
+ 7504 7516
s 7597
= 7598 193
= 1 7524
* 7523 1
* 2952 1
* 758 1
+ 7602 7603
= 7601 7604
+ 1142 5
* 7606 1
* 1142 1
+ 7608 59
= 7607 7609
all 7610
spec 80 860 952
spec 7611 513 7612
spec 7605 7493 7613
refl 7521
law 7615
subst 7600 7521 7595 7614 7616
refl 7596
law 7618
subst 7599 7595 7521 7617 7619
addS 7502 7513
law 7621
subst 7519 7596 7522 7620 7622
subst 7519 7522 7498 7594 7623
+ 7504 193
= 7511 7625
= 1 7516
= 7516 1
* 168 7491
* 512 7492
* 7629 7630
* 519 7483
* 1 7632
= 7633 7509
* 283 7482
= 1 7635
= 7635 1
* 168 5
* 283 7638
* 283 17
* 561 7640
= 7641 571
refl 7639
law 7643
subst 7642 7638 512 952 7644
+ 7138 5418
+ 5442 7646
+ 5 7647
= 1 7641
= 7641 1
+ 5 5442
* 5587 7651
* 4924 5425
= 7653 1
+ 7651 7646
+ 5425 1
+ 17 6830
= 7656 7657
spec 4681 5442 4682
spec 7658 7646 7659
* 51 7651
* 112 7651
+ 7661 7662
* 51 5425
* 127 5425
+ 7664 7665
= 7666 1
+ 7651 7662
+ 5425 7665
= 7669 7656
= 7665 1
+ 5418 7138
+ 1 5443
= 6798 7673
spec 15 5418 952
spec 7674 7138 7675
* 112 5442
+ 148 7677
* 127 5420
+ 146 7679
= 7680 1
+ 5418 7677
+ 5443 7679
= 7683 6798
= 7679 1
* 5 348
* 17 5413
= 7687 70
refl 7686
law 7689
subst 7688 348 5420 5841 7690
* 5418 17
* 5443 1
* 17 5289
= 7693 7694
spec 6866 112 6867
spec 7695 17 7696
* 148 17
* 146 112
= 7699 5936
refl 7698
law 7701
subst 7700 148 5418 6177 7702
= 1 7699
* 146 1
* 127 70
= 7705 7706
spec 6152 5 6153
spec 7707 17 7708
subst 7704 7698 7677 7709 7702
subst 7685 7698 7692 7703 7710
subst 7685 7692 7686 7697 7711
subst 7685 7686 7138 7691 7712
refl 7682
law 7714
subst 7684 7677 7138 7713 7715
+ 1 7679
= 7680 7717
refl 7678
law 7719
subst 7718 148 5418 6177 7720
subst 7681 7682 7672 7716 7721
* 127 25
+ 146 5289
= 7723 7724
* 364 8
+ 5291 4940
= 7726 7727
all 7728
spec 74 112 952
spec 7729 5 7730
spec 7725 5442 7731
subst 7671 7678 7672 7722 7732
subst 7671 7672 7646 7676 7733
refl 7668
law 7735
subst 7670 7662 7646 7734 7736
+ 1 7665
= 7666 7738
= 7664 1
* 51 5442
+ 5251 7741
+ 4300 6223
= 7743 1
+ 5 7741
+ 17 6223
= 7746 25
spec 56 5442 952
refl 7745
law 7749
subst 7747 7741 5442 7748 7750
+ 1 6223
= 7743 7752
refl 7742
law 7754
subst 7753 5251 5 6237 7755
subst 7744 7745 7651 7751 7756
spec 6244 5442 6250
subst 7740 7742 7651 7757 7758
refl 7663
law 7760
subst 7739 7661 7651 7759 7761
subst 7667 7668 7655 7737 7762
spec 6345 7651 6346
subst 7654 7663 7655 7763 7764
subst 7654 7655 7648 7660 7765
* 5587 7638
* 4924 7640
= 7768 6343
= 7640 1
* 7362 5
* 5587 17
= 7772 1
+ 5251 69
+ 4300 348
= 7775 1
+ 5 69
+ 17 348
= 7778 25
refl 7777
law 7780
subst 7779 69 5442 7039 7781
= 7775 7163
refl 7774
law 7784
subst 7783 5251 5 6237 7785
subst 7776 7777 7651 7782 7786
= 6324 6327
spec 4947 17 4948
spec 7788 5 7789
subst 7773 7774 7651 7787 7790
= 7640 6766
= 283 1
spec 2509 51 2510
= 1 5795
= 5795 1
= 5800 193
add0 17
law 7798
refl 7386
law 7800
subst 7797 7385 17 7799 7801
addS 17 0
law 7803
subst 7796 7386 168 7802 7804
refl 7380
law 7806
subst 7795 7380 168 7805 7807
subst 7793 7380 7362 7794 7808
refl 7638
law 7810
subst 7792 168 7362 7809 7811
subst 7770 7771 7651 7791 7812
refl 7767
law 7814
subst 7769 7638 7651 7813 7815
* 1 7640
= 7641 7817
subst 7818 283 5587 5813 7644
subst 7650 7767 7652 7816 7819
subst 7650 7652 7648 7766 7820
subst 7649 7639 7648 7821 7644
+ 5 5418
* 7362 7823
+ 17 5443
* 5587 7825
= 7826 1
+ 5442 7138
+ 7823 7828
+ 5420 7237
+ 7825 7830
= 7831 1
+ 5418 7828
+ 5 7833
+ 5443 7830
+ 17 7835
= 7836 25
= 7835 1
+ 5442 7672
+ 5443 7237
+ 5420 7840
= 7841 6830
refl 7839
law 7843
subst 7842 7672 7646 7676 7844
+ 5443 6830
+ 5420 6798
= 7846 7847
+ 5558 8
+ 5558 1
+ 5 7850
= 7849 7851
all 7852
spec 34 5418 952
spec 7853 5442 7854
spec 7848 7138 7855
subst 7838 7839 7647 7845 7856
refl 7834
law 7858
subst 7837 7833 7647 7857 7859
+ 7825 1
+ 17 6798
= 7861 7862
spec 4681 5418 4682
spec 7863 7828 7864
subst 7832 7834 7648 7860 7865
* 51 7823
* 17 7823
+ 7867 7868
* 51 7825
* 112 7825
+ 7870 7871
= 7872 1
+ 7823 7868
+ 7825 7871
= 7875 7861
= 7871 1
+ 69 7273
* 112 5443
+ 348 7879
= 7880 1
+ 5442 7273
+ 5420 7879
= 7883 6830
= 7879 1
* 5442 112
spec 6904 112 6905
* 348 127
= 7888 5281
refl 7283
law 7890
subst 7889 69 5442 7039 7891
= 1 7888
spec 7181 112 7182
subst 7893 7283 7273 7894 7891
subst 7885 7283 7886 7892 7895
subst 7885 7886 7138 7887 7896
refl 7882
law 7898
subst 7884 7273 7138 7897 7899
+ 1 7879
= 7880 7901
refl 7878
law 7903
subst 7902 69 5442 7039 7904
subst 7881 7882 7828 7900 7905
* 112 25
+ 348 238
= 7907 7908
spec 5646 5 5647
spec 7909 5418 7910
subst 7877 7878 7828 7906 7911
refl 7874
law 7913
subst 7876 7868 7828 7912 7914
+ 1 7871
= 7872 7916
= 7870 1
+ 5251 6941
* 51 5443
+ 4300 7920
= 7921 1
+ 5 6941
+ 17 7920
= 7924 25
spec 56 5418 952
refl 7923
law 7927
subst 7925 6941 5418 7926 7928
+ 1 7920
= 7921 7930
refl 7919
law 7932
subst 7931 5251 5 6237 7933
subst 7922 7923 7823 7929 7934
spec 6244 5418 6250
subst 7918 7919 7823 7935 7936
refl 7869
law 7938
subst 7917 7867 7823 7937 7939
subst 7873 7874 7829 7915 7940
spec 7788 7823 7789
subst 7827 7869 7829 7941 7942
subst 7827 7829 7648 7866 7943
* 7362 7491
* 5587 7482
= 7946 6324
= 7482 1
* 5587 5
* 4924 17
= 7950 1
+ 5251 148
+ 4300 146
= 7953 1
+ 5 148
+ 17 146
= 7956 25
refl 7955
law 7958
subst 7957 148 5418 6177 7959
+ 1 146
= 7953 7961
refl 7952
law 7963
subst 7962 5251 5 6237 7964
subst 7954 7955 7823 7960 7965
spec 6345 5 6346
subst 7951 7952 7823 7966 7967
= 7482 6766
refl 7491
law 7970
subst 7969 283 5587 5813 7971
subst 7948 7949 7823 7968 7972
refl 7945
law 7974
subst 7947 7491 7823 7973 7975
* 1 7482
= 7635 7977
refl 7629
law 7979
subst 7978 168 7362 7809 7980
subst 7637 7945 7824 7976 7981
subst 7637 7824 7648 7944 7982
subst 7637 7648 7639 7822 7983
subst 7637 7639 859 7645 7984
subst 7636 7629 859 7985 7980
* 2951 1
= 7987 7509
= 1 7632
= 7632 1
* 512 283
* 7991 859
* 519 561
* 7993 2951
* 1 2951
= 7994 7995
* 519 1
= 7997 7566
spec 66 512 952
spec 7998 283 7999
refl 7992
law 8001
subst 7996 7991 859 8000 8002
= 1 7994
* 7993 1
* 519 571
= 8005 8006
* 690 5
* 8008 1
* 690 59
= 8009 8010
all 8011
spec 86 512 952
spec 8012 283 8013
spec 8007 859 8014
subst 8004 7992 7630 8015 8002
subst 7990 7992 7451 8003 8016
refl 7630
law 8018
subst 7989 7630 7451 8017 8019
refl 7452
law 8021
subst 7988 7451 7630 8020 8022
subst 7634 859 7629 7986 8023
* 7482 1
* 758 8025
* 7635 7997
= 8026 8027
* 1972 59
* 690 1
* 568 8030
= 8029 8031
all 8032
* 3516 59
* 2183 70
= 8034 8035
all 8036
all 8037
spec 354 168 952
spec 8038 512 8039
spec 8033 7491 8040
spec 8028 7492 8041
subst 7628 7631 7452 8024 8042
refl 7513
law 8044
subst 7627 7513 7452 8043 8045
refl 7507
law 8047
subst 7626 7452 7513 8046 8048
subst 7512 7515 7498 7624 8049
+ 7504 1
= 7505 8051
refl 7503
law 8053
subst 8052 7450 7453 952 8054
subst 7506 7507 7498 8050 8055
+ 7484 1
* 2952 8057
+ 7504 7602
= 8058 8059
* 1142 8
+ 7473 7608
= 8061 8062
all 8063
spec 74 860 952
spec 8064 7493 8065
spec 8060 1 8066
subst 7501 7503 7498 8056 8067
mp 7499 7500 8068
intro 8069
mp 7490 7495 8070
intro 8071
mp 7481 952 8072
intro 8073
gen 8074
mp 7456 7472 8075
intro 8076
dne 8077
mp 7449 952 8078
intro 8079
gen 8080
mp 7341 7440 8081
intro 8082
dne 8083
mp 7338 952 8084
intro 8085
gen 8086
mp 378 952 8087
intro 8088
dne 8089
intro 8090
intro 8091
intro 8092
intro 8093
gen 8094
gen 8095
gen 8096
gen 8097
mp 401 7328 8098
intro 8099
* 5413 69
= 8101 1
* 112 83
* 112 69
* 127 8104
= 8105 1
* 112 5748
* 146 148
= 1 8108
spec 7707 70 7708
refl 350
law 8111
subst 8109 350 8107 8110 8112
= 8105 5289
= 8104 1
* 17 148
= 1 8116
= 8116 1
= 8116 70
refl 5748
law 8120
subst 8119 70 6766 6890 8121
subst 8118 7271 7134 7292 8122
subst 8117 5748 7134 8123 8121
* 17 64
= 7677 1
* 1 69
= 7686 59
refl 8127
law 8129
subst 8128 69 5442 7039 8130
* 6766 5
spec 6882 5 6883
* 70 5
= 7698 6766
refl 8134
law 8136
subst 8135 70 6766 6890 8137
= 1 7698
spec 6865 5 6895
subst 8139 8134 8125 8140 8137
subst 8126 8134 8132 8138 8141
subst 8126 8132 8127 8133 8142
subst 8126 8127 7134 8131 8143
= 8104 238
refl 83
law 8146
subst 8145 59 64 6858 8147
subst 8115 8125 7134 8144 8148
subst 8115 7134 5748 8124 8149
refl 8103
law 8151
subst 8114 83 5748 8150 8152
subst 8106 8107 350 8113 8153
spec 6151 59 6154
subst 8102 8103 350 8154 8155
gen 8156
gen 8157
gen 8158
gen 8159
mp 355 8100 8160
intro 8161
spec 337 1 952
mp 229 8163 952
* 168 1
* 17 6763
s 8166
= 8165 8167
imp 8168 89
all 8169
imp 8170 89
s 59
* 6 8172
= 8173 341
spec 8169 8172 952
s 64
* 193 8176
* 1 1
* 1 8178
s 8179
= 8177 8180
subst 1700 5 193 952 1702
s 6
* 6 5
s 8184
* 8183 8185
= 8186 1
+ 8178 8179
+ 8178 8188
+ 8178 8189
+ 1 8190
+ 1 8191
+ 1 8192
+ 51 8193
+ 51 8194
* 193 193
* 193 8196
s 8197
* 6 6
* 6 8199
s 8200
= 1 8201
= 8201 1
+ 8194 51
+ 339 340
+ 339 8205
+ 339 8206
+ 5 8207
+ 5 8208
+ 5 8209
+ 51 8210
+ 8211 51
= 8212 1
+ 8193 51
+ 51 8214
+ 8210 51
+ 51 8216
= 8217 216
= 8216 1
+ 51 8192
+ 1 8220
spec 6280 8192 6282
+ 8192 51
+ 1 8223
+ 8209 51
+ 5 8225
= 8226 8
= 8225 1
+ 51 8191
+ 1 8229
spec 6280 8191 6282
+ 8191 51
+ 1 8232
+ 8208 51
+ 5 8234
= 8235 8
= 8234 1
+ 51 8190
+ 1 8238
spec 6280 8190 6282
+ 8190 51
+ 1 8241
+ 8207 51
+ 5 8243
= 8244 8
= 8243 1
+ 51 8189
+ 8178 8247
+ 339 216
+ 339 1
+ 51 8250
= 8249 8251
+ 6763 8
+ 6763 1
+ 5 8254
= 8253 8255
all 8256
spec 34 8178 952
spec 8257 51 8258
spec 8252 8189 8259
+ 8189 51
+ 8178 8261
+ 8206 51
+ 339 8263
= 8264 8250
= 8263 1
+ 51 8188
+ 8178 8267
spec 8252 8188 8259
+ 8188 51
+ 8178 8270
+ 8205 51
+ 339 8272
= 8273 8250
= 8272 1
+ 51 8179
+ 8178 8276
spec 8252 8179 8259
+ 8179 51
+ 8178 8279
+ 340 51
+ 339 8281
= 8282 8250
+ 340 1
+ 1 340
= 8284 8285
spec 15 8179 952
spec 8286 51 8287
refl 8280
law 8289
subst 8283 8279 8276 8288 8290
+ 8205 1
+ 339 8284
= 8292 8293
+ 6763 5
+ 8295 1
= 8296 8253
all 8297
spec 23 8178 952
spec 8298 8179 8299
spec 8294 51 8300
subst 8275 8280 8277 8291 8301
subst 8275 8277 8267 8278 8302
refl 8271
law 8304
subst 8274 8270 8267 8303 8305
+ 8206 1
+ 339 8292
= 8307 8308
spec 8298 8188 8299
spec 8309 51 8310
subst 8266 8271 8268 8306 8311
subst 8266 8268 8247 8269 8312
refl 8262
law 8314
subst 8265 8261 8247 8313 8315
+ 8207 1
+ 339 8307
= 8317 8318
spec 8298 8189 8299
spec 8319 51 8320
subst 8246 8262 8248 8316 8321
subst 8246 8248 8238 8260 8322
refl 8242
law 8324
subst 8245 8241 8238 8323 8325
+ 8208 1
+ 5 8317
= 8327 8328
spec 22 8190 4724
spec 8329 51 8330
subst 8237 8242 8239 8326 8331
subst 8237 8239 8229 8240 8332
refl 8233
law 8334
subst 8236 8232 8229 8333 8335
+ 8209 1
+ 5 8327
= 8337 8338
spec 22 8191 4724
spec 8339 51 8340
subst 8228 8233 8230 8336 8341
subst 8228 8230 8220 8231 8342
refl 8224
law 8344
subst 8227 8223 8220 8343 8345
+ 8210 1
+ 5 8337
= 8347 8348
spec 22 8192 4724
spec 8349 51 8350
subst 8219 8224 8221 8346 8351
subst 8219 8221 8194 8222 8352
refl 8215
law 8354
subst 8218 8214 8194 8353 8355
+ 8211 1
+ 51 8347
= 8357 8358
spec 6813 8193 6814
spec 8359 51 8360
subst 8213 8215 8195 8356 8361
s 8194
= 1 8212
+ 8194 0
s 8365
+ 8211 0
s 8367
= 8368 193
add0 8194
law 8370
refl 8366
law 8372
subst 8369 8365 8194 8371 8373
addS 8194 0
law 8375
subst 8213 8366 8363 8374 8376
refl 8204
law 8378
subst 8364 8204 8363 8377 8379
= 8201 193
= 8200 1
+ 1 8178
+ 1 8383
+ 51 8384
* 216 8385
+ 5 339
+ 5 8387
+ 51 8388
* 4943 8389
= 8390 1
+ 1 8189
+ 8385 8392
+ 5 8206
+ 8389 8394
= 8395 1
+ 8384 8392
+ 51 8397
+ 8388 8394
+ 51 8399
= 8400 216
= 8399 1
+ 8383 8392
+ 1 8403
+ 8387 8394
+ 5 8405
= 8406 8
= 8405 1
+ 8178 8392
+ 1 8409
+ 339 8394
+ 5 8411
= 8412 8
+ 339 8
+ 5 8250
= 8414 8415
spec 8257 1 8258
spec 8416 8189 8417
refl 8410
law 8419
subst 8413 8409 8191 8418 8420
+ 8387 1
= 8422 8415
spec 22 8178 4724
spec 8423 8392 8424
subst 8408 8410 8192 8421 8425
refl 8404
law 8427
subst 8407 8403 8192 8426 8428
+ 8388 1
+ 5 8422
= 8430 8431
spec 22 8383 4724
spec 8432 8392 8433
subst 8402 8404 8193 8429 8434
refl 8398
law 8436
subst 8401 8397 8193 8435 8437
+ 8389 1
+ 51 8430
= 8439 8440
spec 6813 8384 6814
spec 8441 8392 8442
subst 8396 8398 8194 8438 8443
* 51 8385
* 1 8385
+ 8445 8446
* 51 8389
* 5 8389
+ 8448 8449
= 8450 1
+ 8385 8446
+ 8389 8449
= 8453 8439
= 8449 1
* 1 8384
+ 52 8456
* 5 8388
+ 4775 8458
= 8459 1
+ 1 8456
+ 5 8458
= 8462 8
= 8458 1
* 1 8383
+ 8178 8465
* 5 8387
+ 339 8467
= 8468 8250
* 5 8
+ 339 59
= 8470 8471
spec 73 1 4829
spec 8472 8178 8473
refl 8466
law 8475
subst 8469 8465 8188 8474 8476
spec 8472 8383 8473
subst 8464 8466 8189 8477 8478
refl 8461
law 8480
subst 8463 8456 8189 8479 8481
+ 1 8458
= 8459 8483
refl 8457
law 8485
subst 8484 52 1 4837 8486
subst 8460 8461 8392 8482 8487
spec 4844 8384 4845
subst 8455 8457 8392 8488 8489
refl 8452
law 8491
subst 8454 8446 8392 8490 8492
+ 1 8449
= 8450 8494
= 8448 1
* 51 8384
+ 6938 8497
* 51 8388
+ 6938 8499
= 8500 1
+ 51 8497
+ 51 8499
= 8503 216
= 8499 1
* 51 8383
+ 55 8506
* 51 8387
+ 5251 8508
= 8509 1
+ 1 8506
+ 5 8508
= 8512 8
= 8508 1
* 51 8178
+ 55 8515
* 51 339
+ 5251 8517
= 8518 1
+ 1 8515
+ 5 8517
= 8521 8
spec 56 8178 952
refl 8520
law 8524
subst 8522 8515 8178 8523 8525
+ 1 8517
= 8518 8527
refl 8516
law 8529
subst 8528 55 1 5348 8530
subst 8519 8520 8383 8526 8531
spec 6248 1 6249
spec 6247 8178 8533
subst 8514 8516 8383 8532 8534
refl 8511
law 8536
subst 8513 8506 8383 8535 8537
+ 1 8508
= 8509 8539
refl 8507
law 8541
subst 8540 55 1 5348 8542
subst 8510 8511 8384 8538 8543
spec 6247 8383 8533
subst 8505 8507 8384 8544 8545
refl 8502
law 8547
subst 8504 8497 8384 8546 8548
+ 1 8499
= 8500 8550
refl 8498
law 8552
subst 8551 6938 51 6953 8553
subst 8501 8502 8385 8549 8554
spec 6960 8384 6961
subst 8496 8498 8385 8555 8556
refl 8447
law 8558
subst 8495 8445 8385 8557 8559
subst 8451 8452 8393 8493 8560
spec 4947 1 4948
spec 4946 8385 8562
subst 8391 8447 8393 8561 8563
subst 8391 8393 8194 8444 8564
* 216 8196
* 4943 8199
= 8567 4944
= 8199 1
* 216 216
* 4943 4943
= 8571 1
+ 216 8383
spec 6812 8383 7406
* 1 216
+ 6958 8575
* 51 4943
* 5 4943
+ 8577 8578
= 8579 1
+ 216 8575
+ 4943 8578
= 8582 6811
= 8578 1
+ 52 8178
+ 4775 339
+ 1 339
= 8586 8587
refl 8585
law 8589
subst 8588 52 1 4837 8590
spec 4844 1 4845
subst 8584 8585 8383 8591 8592
refl 8581
law 8594
subst 8583 8575 8383 8593 8595
+ 1 8578
= 8579 8597
= 8577 1
+ 6938 5251
= 8600 1
+ 51 55
+ 51 5251
= 8603 216
refl 8602
law 8605
subst 8604 55 1 5348 8606
+ 1 5251
= 8600 8608
refl 6959
law 8610
subst 8609 6938 51 6953 8611
subst 8601 8602 216 8607 8612
spec 6960 1 6961
subst 8599 6959 216 8613 8614
refl 8576
law 8616
subst 8598 6958 216 8615 8617
subst 8580 8581 8573 8596 8618
spec 4946 216 8562
subst 8572 8576 8573 8619 8620
subst 8572 8573 8385 8574 8621
* 216 193
* 4943 6
= 8624 4944
refl 8623
law 8626
subst 8625 193 216 7429 8627
* 1 6
= 8199 8629
refl 8196
law 8631
subst 8630 193 216 7429 8632
subst 8569 8623 8570 8628 8633
subst 8569 8570 8385 8622 8634
refl 8566
law 8636
subst 8568 8196 8385 8635 8637
* 1 8199
= 8200 8639
refl 8197
law 8641
subst 8640 193 216 7429 8642
subst 8382 8566 8386 8638 8643
subst 8382 8386 8194 8565 8644
refl 8198
law 8646
subst 8381 8197 8194 8645 8647
subst 8203 8363 8204 8380 8648
subst 8203 8204 8195 8362 8649
subst 8202 8198 8195 8650 8647
+ 51 216
+ 51 8383
* 8652 8653
+ 51 4943
+ 51 8387
* 8655 8656
= 8657 1
+ 1 8392
+ 51 8659
+ 8653 8660
+ 5 8394
+ 51 8662
+ 8656 8663
= 8664 1
+ 8383 8660
+ 51 8666
+ 8387 8663
+ 51 8668
= 8669 216
= 8668 1
+ 8178 8660
+ 1 8672
+ 339 8663
+ 5 8674
= 8675 8
= 8674 1
+ 8178 8659
+ 51 8678
+ 339 8662
+ 51 8680
= 8681 216
= 8680 1
spec 8416 8392 8417
subst 8683 8410 8192 8421 8684
refl 8679
law 8686
subst 8682 8678 8192 8685 8687
spec 8252 8659 8259
subst 8677 8679 8220 8688 8689
refl 8673
law 8691
subst 8676 8672 8220 8690 8692
spec 8423 8660 8424
subst 8671 8673 8221 8693 8694
subst 8671 8221 8194 8222 8695
refl 8667
law 8697
subst 8670 8666 8194 8696 8698
+ 8656 1
+ 51 8422
= 8700 8701
spec 6813 8383 6814
spec 8702 8660 8703
subst 8665 8667 8195 8699 8704
* 51 8653
* 216 8653
+ 8706 8707
* 51 8656
* 4943 8656
+ 8709 8710
= 8711 1
+ 8653 8707
+ 8656 8710
= 8714 8700
= 8710 1
+ 1 8188
+ 8653 8717
+ 5 8205
+ 8656 8719
= 8720 1
+ 8383 8717
+ 51 8722
+ 8387 8719
+ 51 8724
= 8725 216
= 8724 1
+ 8178 8717
+ 1 8728
+ 339 8719
+ 5 8730
= 8731 8
spec 8416 8188 8417
refl 8729
law 8734
subst 8732 8728 8392 8733 8735
spec 8423 8717 8424
subst 8727 8729 8659 8736 8737
refl 8723
law 8739
subst 8726 8722 8659 8738 8740
spec 8702 8717 8703
subst 8721 8723 8660 8741 8742
* 1 8653
+ 8706 8744
* 5 8656
+ 8709 8746
= 8747 1
+ 8653 8744
+ 8656 8746
= 8750 8700
= 8746 1
+ 52 8465
+ 4775 8467
= 8754 1
+ 1 8465
+ 5 8467
= 8757 8
refl 8756
law 8759
subst 8758 8465 8188 8474 8760
+ 1 8467
= 8754 8762
refl 8753
law 8764
subst 8763 52 1 4837 8765
subst 8755 8756 8717 8761 8766
spec 4844 8383 4845
subst 8752 8753 8717 8767 8768
refl 8749
law 8770
subst 8751 8744 8717 8769 8771
+ 1 8746
= 8747 8773
= 8709 1
+ 6938 8506
+ 6938 8508
= 8777 1
+ 51 8506
+ 51 8508
= 8780 216
refl 8779
law 8782
subst 8781 8506 8383 8535 8783
= 8777 8539
refl 8776
law 8786
subst 8785 6938 51 6953 8787
subst 8778 8779 8653 8784 8788
spec 6960 8383 6961
subst 8775 8776 8653 8789 8790
refl 8745
law 8792
subst 8774 8706 8653 8791 8793
subst 8748 8749 8718 8772 8794
spec 4946 8653 8562
subst 8716 8745 8718 8795 8796
subst 8716 8718 8660 8743 8797
refl 8713
law 8799
subst 8715 8707 8660 8798 8800
+ 1 8710
= 8711 8802
refl 8708
law 8804
subst 8803 8706 8653 8791 8805
subst 8712 8713 8661 8801 8806
* 8655 1
+ 55 4944
= 8808 8809
spec 4947 216 4948
spec 8810 8653 8811
subst 8658 8708 8661 8807 8812
subst 8658 8661 8195 8705 8813
* 193 1
s 8815
* 8652 8816
* 8655 8185
= 8818 8808
= 8185 1
+ 8383 51
+ 8387 51
= 8822 1
+ 51 8178
+ 1 8824
spec 6280 8178 6282
+ 8178 51
+ 1 8827
+ 339 51
+ 5 8829
= 8830 8
= 8250 8587
spec 15 8178 952
spec 8832 51 8833
refl 8828
law 8835
subst 8831 8827 8824 8834 8836
spec 8423 51 8424
subst 8823 8828 8825 8837 8838
subst 8823 8825 8653 8826 8839
s 8383
= 1 8822
+ 8383 0
s 8843
+ 8387 0
s 8845
= 8846 193
add0 8383
law 8848
refl 8844
law 8850
subst 8847 8843 8383 8849 8851
addS 8383 0
law 8853
subst 8823 8844 8841 8852 8854
refl 8821
law 8856
subst 8842 8821 8841 8855 8857
= 8185 193
= 8184 1
* 216 1
* 4943 5
= 8862 1
+ 55 8178
+ 5251 339
= 8865 8587
refl 8864
law 8867
subst 8866 55 1 5348 8868
spec 4946 1 8562
subst 8863 8864 8383 8869 8870
= 8184 64
refl 8815
law 8873
subst 8872 193 216 7429 8874
subst 8860 8861 8383 8871 8875
refl 8816
law 8877
subst 8859 8815 8383 8876 8878
subst 8820 8841 8821 8858 8879
subst 8820 8821 8653 8840 8880
refl 8817
law 8882
subst 8819 8816 8653 8881 8883
* 1 8185
= 8186 8885
s 193
= 8183 1
+ 216 51
+ 4943 51
= 8890 1
+ 51 7410
+ 51 7378
= 8893 216
refl 8892
law 8895
subst 8894 7410 216 7412 8896
spec 6812 51 7406
subst 8891 8892 8652 8897 8898
s 216
= 1 8890
+ 216 0
s 8902
+ 4943 0
s 8904
= 8905 193
add0 216
law 8907
refl 8903
law 8909
subst 8906 8902 216 8908 8910
addS 216 0
law 8912
subst 8891 8903 8900 8911 8913
refl 8889
law 8915
subst 8901 8889 8900 8914 8916
= 8183 193
refl 8887
law 8919
subst 8918 193 216 7429 8920
subst 8888 8900 8889 8917 8921
subst 8888 8889 8652 8899 8922
* 8887 8816
refl 8924
law 8925
subst 8886 8887 8652 8923 8926
subst 8187 8817 8654 8884 8927
subst 8187 8654 8195 8814 8928
subst 8187 8195 8198 8651 8929
subst 8181 193 5 8182 8930
mp 8174 8175 8931
intro 8932
mp 8171 952 8933
intro 8934
gen 8935
mp 196 8164 8936
intro 8937
dne 8938
intro 8939
gen 8940
mp 347 8162 8941
intro 8942
spec 198 1 952
= 0 1
imp 8945 89
imp 229 8946
spec 189 0 952
spec 8947 1 8948
mp 229 8949 952
subst 3524 1 0 952 3648
mp 8945 8950 8951
intro 8952
mp 192 8944 8953
intro 8954
gen 8955
mp 338 8943 8956
intro 8957
imp 316 89
all 8959
= 3310 17
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 616 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
* 193 5
spec 300 8971 952
spec 8970 17 8972
imp 624 89
all 8974
imp 8975 89
spec 8974 1 952
imp 3317 624
* 381 1
+ 8979 5
= 8980 512
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 1471 8985
imp 8986 89
imp 8987 1480
all 8988
= 309 519
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 307 8994
imp 8995 89
= 519 318
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 307 9001
imp 9002 89
imp 8996 9003
all 9004
all 9005
spec 329 112 952
spec 9006 17 9007
spec 8989 5 9008
spec 8978 1 9009
mp 316 9010 952
mp 325 8977 9011
intro 9012
mp 8976 952 9013
intro 9014
gen 9015
mp 8960 8973 9016
intro 9017
dne 9018
gen 9019
gen 9020
gen 9021
mp 336 8958 9022
intro 9023
mp 315 952 3456
intro 9025
dne 9026
mp 307 952 9027
mp 313 952 952
intro 9029
intro 9030
mp 315 952 9031
intro 9032
dne 9033
spec 464 1 952
= 1 3469
subst 9036 309 127 952 3479
subst 1780 309 318 3480 9037
mp 319 9035 9038
intro 9039
mp 466 952 9040
intro 9041
gen 9042
mp 312 9034 9043
intro 9044
dne 9045
mp 322 9028 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
gen 9052
mp 330 9024 9053
intro 9054
= 289 168
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 287 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 299 9065
all 9066
+ 8165 5
= 9068 0
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 836 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
ind 299
+ 58 0
= 9080 0
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 220 9085
imp 9086 89
spec 9076 0 952
mp 220 952 7343
* 193 0
+ 9090 0
= 9091 0
spec 9082 0 952
* 6 0
+ 9094 0
= 9095 1
mul0 193
law 9097
add0 9090
law 9099
subst 9096 9090 0 9098 9100
mp 9092 9093 9101
intro 9102
mp 9084 9089 9103
intro 9104
mp 9087 9088 9105
intro 9106
mp 9078 9079 9107
+ 571 5
= 9109 283
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 1170 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
mp 293 952 952
intro 9120
intro 9121
mp 295 952 9122
intro 9123
dne 9124
+ 3520 5
= 9126 561
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 6524 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
= 6 283
imp 9137 89
s 168
+ 9139 1
= 9140 561
imp 9141 89
all 9142
imp 9143 89
+ 571 168
= 9145 283
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9144 9150
imp 9151 89
spec 9134 6 952
imp 7377 89
s 283
+ 9155 1
= 9156 5
imp 9157 89
all 9158
imp 9159 89
imp 9154 9160
imp 990 9161
spec 210 6 952
spec 9162 283 9163
mp 2704 9164 952
mp 9138 9165 952
mp 9144 952 9166
+ 288 6
= 9168 168
spec 9147 1 952
+ 568 168
= 9171 1
s 289
s 3502
= 9174 193
refl 9173
law 9176
subst 9175 289 17 952 9177
addS 288 5
law 9179
subst 9172 9173 168 9178 9180
mp 9169 9170 9181
intro 9182
mp 9149 9167 9183
intro 9184
mp 9152 9153 9185
intro 9186
mp 9136 952 9187
intro 9188
+ 571 0
= 9190 283
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 4289 9195
imp 9196 89
spec 9134 0 952
spec 220 112 952
mp 4289 952 9199
* 283 193
+ 9201 0
= 9202 168
spec 9192 193 952
+ 3954 0
= 9205 1
+ 288 283
= 3794 1
+ 64 1
+ 64 168
= 9209 9210
= 1 561
= 1 168
refl 6
law 9214
subst 9213 6 283 952 9215
refl 283
law 9217
subst 9212 283 6 9216 9218
+ 58 6
refl 9220
law 9221
subst 9211 6 283 9219 9222
subst 9208 9168 168 9181 9223
mulS 283 1
law 9225
add0 9201
law 9227
subst 9206 9201 9207 9226 9228
subst 9206 9207 168 9224 9229
mp 9203 9204 9230
intro 9231
mp 9194 9200 9232
intro 9233
mp 9197 9198 9234
intro 9235
mp 9136 952 9236
intro 9237
mp 9138 9189 9238
intro 9239
dne 9240
mp 9136 952 9241
intro 9242
gen 9243
mp 292 9125 9244
intro 9245
dne 9246
intro 9247
mp 295 952 3683
intro 9249
dne 9250
mp 287 9248 9251
mp 9119 952 9252
intro 9253
gen 9254
mp 298 952 9255
intro 9256
dne 9257
intro 9258
gen 9259
mp 9067 9108 9260
gen 9261
mp 301 9055 9262
intro 9263
= 8 283
imp 9265 89
all 9266
imp 9267 89
imp 9268 268
imp 229 9269
all 9270
imp 9271 272
imp 9272 89
imp 9273 89
imp 229 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 280 9279
all 9280
= 8 0
imp 9282 89
all 9283
imp 9284 89
imp 9285 268
imp 229 9286
all 9287
imp 9288 200
imp 9289 89
imp 9290 89
imp 229 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
ind 280
= 59 168
imp 9298 89
all 9299
imp 9300 89
imp 9285 9301
imp 229 9302
all 9303
imp 102 89
imp 9304 9305
imp 9306 89
imp 9307 89
imp 220 9308
imp 9309 89
spec 9294 193 952
= 216 0
imp 9312 89
all 9313
imp 9314 89
spec 181 0 952
imp 108 229
imp 225 9317
all 9318
spec 125 51 952
spec 9319 1 9320
spec 9318 0 9321
mp 229 9322 952
mp 9285 9323 952
mp 9315 9316 9324
intro 9325
dne 9326
intro 9327
intro 9328
gen 9329
mp 9304 952 9330
mp 102 9331 3292
intro 9332
mp 9307 9089 9333
intro 9334
mp 9310 9311 9335
intro 9336
mp 9296 9297 9337
= 8 561
imp 9339 89
all 9340
imp 9341 89
imp 9342 268
imp 229 9343
all 9344
imp 635 89
imp 9345 9346
imp 9347 89
imp 9348 89
imp 229 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
* 5 168
= 216 9355
imp 9356 89
all 9357
imp 9358 89
* 17 283
= 59 9360
imp 9361 89
all 9362
imp 9363 89
imp 9268 9364
imp 229 9365
all 9366
= 113 9355
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9367 9372
imp 9373 89
imp 9374 89
imp 9359 9375
imp 9376 89
spec 9352 8629 952
= 216 168
imp 9379 89
all 9380
imp 9381 89
spec 236 1 952
spec 235 6 9383
mp 229 9384 952
spec 220 5 952
mp 9382 9385 9386
mp 9359 952 9387
imp 9213 89
= 70 112
imp 9390 89
all 9391
imp 9392 89
= 70 148
imp 9394 89
all 9395
imp 9396 89
imp 9393 9397
spec 249 1 952
spec 248 5 9399
spec 9398 168 9400
imp 363 416
imp 229 9402
spec 9403 1 952
mp 229 9404 952
spec 251 17 6645
spec 209 168 4061
mp 9268 9407 952
mp 9389 9408 952
mp 287 9406 9409
mp 264 9405 9410
mp 268 9401 9411
mp 9364 952 9412
intro 9413
= 64 9355
spec 9362 5 952
= 6766 9360
subst 3524 1 168 952 3648
* 1 283
= 288 9419
spec 66 168 952
spec 9420 5 9421
subst 9417 168 1 9418 9422
mp 9415 9416 9423
intro 9424
mp 9364 952 9425
intro 9426
mp 9389 9414 9427
intro 9428
dne 9429
intro 9430
intro 9431
gen 9432
mp 9367 952 9433
= 8 9355
imp 9435 89
all 9436
imp 9437 89
spec 2501 1 2502
spec 4228 8629 9439
mp 121 9440 952
spec 259 1 952
spec 258 6 9442
mp 9382 9443 9386
mp 9438 9441 9444
mp 9371 9434 9445
intro 9446
mp 9374 9388 9447
intro 9448
mp 9377 9378 9449
intro 9450
intro 9451
mp 121 952 952
intro 9453
intro 9454
mp 273 952 9455
intro 9456
dne 9457
mp 121 9452 9458
intro 9459
mp 271 952 952
intro 9461
intro 9462
mp 273 952 9463
intro 9464
dne 9465
mp 271 9460 9466
intro 9467
mp 274 952 952
intro 9469
intro 9470
mp 276 952 9471
intro 9472
dne 9473
mp 274 9468 9474
intro 9475
mp 276 952 2661
intro 9477
dne 9478
mp 229 9476 9479
intro 9480
mp 277 9481 952
mp 9354 952 9482
intro 9483
gen 9484
mp 279 952 9485
intro 9486
dne 9487
intro 9488
gen 9489
mp 9281 9338 9490
gen 9491
mp 282 9264 9492
intro 9493
+ 4778 1
= 9495 69
imp 9496 89
all 9497
imp 9498 89
= 25 4778
imp 9500 89
all 9501
imp 9502 89
= 113 5632
imp 9504 89
all 9505
imp 9506 89
+ 5632 1
= 9508 5
imp 9509 89
all 9510
imp 9511 89
imp 9512 121
imp 9507 9513
spec 4229 4775 4230
spec 9514 59 9515
= 5 4775
spec 4068 4775 4069
= 1 4778
refl 4775
law 9520
subst 9519 4775 5 4801 9521
mp 9517 9518 9522
mp 9503 9516 9523
= 9508 148
imp 9525 89
all 9526
imp 9527 89
imp 229 9528
imp 6455 9529
= 147 5643
imp 9531 89
all 9532
imp 9533 89
imp 108 9534
imp 4281 9535
all 9536
= 2220 112
imp 9538 89
all 9539
imp 9540 89
* 364 17
+ 9542 1
= 9543 148
imp 9544 89
all 9545
imp 9546 89
imp 108 9547
imp 9541 9548
all 9549
all 9550
spec 157 5 952
spec 9551 5 9552
spec 9537 51 9553
spec 9530 1 9554
mp 2696 9555 2698
mp 229 9556 952
mp 9499 9524 9557
intro 9558
gen 9559
gen 9560
mp 260 9494 9561
intro 9562
+ 7380 1
= 9564 7378
imp 9565 89
all 9566
imp 9567 89
= 5510 18
imp 9569 89
all 9570
imp 9571 89
imp 9572 4226
all 9573
spec 166 5 952
spec 9574 1 9575
spec 164 51 9576
= 169 7378
imp 9578 89
all 9579
imp 9580 89
= 9564 168
imp 9582 89
all 9583
imp 9584 89
+ 5795 1
= 9586 283
imp 9587 89
all 9588
imp 9589 89
= 9586 5
imp 9591 89
all 9592
imp 9593 89
imp 990 9594
imp 9590 9595
+ 4956 1
= 9597 17
imp 9598 89
all 9599
imp 9600 89
= 9597 5
imp 9602 89
all 9603
imp 9604 89
imp 108 9605
imp 9601 9606
all 9607
spec 125 7378 952
spec 9608 6 9609
spec 9596 7410 9610
= 7378 6
imp 7382 9594
spec 110 7378 952
spec 9613 6 9614
subst 9213 6 4943 7399 9215
subst 7382 4943 6 9616 7379
mp 9612 9615 9617
mp 9585 9611 9618
= 7 7378
imp 9620 89
all 9621
imp 9622 89
= 665 168
imp 9624 89
all 9625
imp 9626 89
imp 186 990
imp 9627 9628
spec 1003 193 1004
spec 9629 7410 9630
mp 173 9631 952
= 193 7410
imp 7409 186
spec 110 193 952
spec 9634 7410 9635
subst 7413 7410 216 7412 7427
subst 7409 216 7410 9637 7429
mp 9633 9636 9638
mp 9623 9632 9639
mp 9581 9619 9640
mp 9568 9577 9641
intro 9642
gen 9643
gen 9644
mp 253 9563 9645
intro 9646
= 5289 348
imp 9648 89
all 9649
imp 9650 89
* 112 64
= 9652 69
spec 9649 64 952
* 127 5442
= 9655 1
* 238 5
* 5643 17
= 9658 6766
refl 9657
law 9660
subst 9659 238 17 952 9661
= 1 9658
spec 6152 1 6153
spec 5678 5 9664
subst 9663 9657 9652 9665 9661
subst 9656 9657 69 9662 9666
mp 9653 9654 9667
intro 9668
mp 9651 952 9669
intro 9670
gen 9671
mp 241 952 9672
intro 9673
dne 9674
intro 9675
gen 9676
gen 9677
gen 9678
mp 250 9647 9679
intro 9680
+ 6938 1
= 9682 69
imp 9683 89
all 9684
imp 9685 89
= 216 6938
imp 9687 89
all 9688
imp 9689 89
= 9682 5
imp 9691 89
all 9692
imp 9693 89
imp 9694 229
imp 9690 9695
spec 9319 6938 9320
spec 9696 59 9697
= 51 6938
= 51 1
imp 9700 229
spec 110 51 952
spec 9701 6938 9702
= 1 6938
refl 6938
law 9705
subst 9704 6938 51 6953 9706
mp 9699 9703 9707
mp 9690 9698 9708
= 9682 148
imp 9710 89
all 9711
imp 9712 89
imp 229 9713
imp 493 9714
= 4301 5643
imp 9716 89
all 9717
imp 9718 89
imp 108 9719
imp 359 9720
all 9721
spec 4316 5 4317
spec 9722 51 9723
spec 9715 1 9724
mp 225 9725 952
mp 229 9726 952
mp 9686 9709 9727
intro 9728
intro 9729
gen 9730
gen 9731
mp 237 9681 9732
intro 9733
imp 97 220
spec 175 0 952
spec 9735 1 9736
mp 97 9737 6419
gen 9738
mp 221 9734 9739
intro 9740
spec 1003 1 1004
spec 1039 5 9742
spec 1672 1 1673
mp 108 9744 952
mp 187 9745 952
mp 186 9743 9746
mp 204 9747 952
mp 977 978 9748
intro 9749
dne 9750
intro 9751
intro 9752
gen 9753
gen 9754
mp 215 9741 9755
intro 9756
mp 192 8944 952
= 562 112
imp 9759 89
all 9760
imp 9761 89
spec 9760 1 952
+ 561 5
= 9764 1
= 1 133
refl 135
law 9767
subst 9766 135 17 952 9768
subst 4592 17 135 9769 4599
= 9764 128
+ 51 2508
+ 112 193
+ 127 6
= 1 9774
= 9774 1
+ 112 216
+ 127 4943
= 9778 1
+ 51 113
+ 51 2310
= 9781 216
spec 5181 1 5182
refl 9780
law 9784
subst 9782 113 2508 9783 9785
+ 127 216
+ 51 128
= 9787 9788
spec 5193 51 5194
spec 9789 1 9790
subst 9779 9780 9772 9786 9791
= 9774 128
refl 9773
law 9794
subst 9793 193 216 7429 9795
subst 9776 9777 9772 9792 9796
subst 9775 9773 9772 9797 9795
+ 5587 1
+ 4924 5
= 9800 1
+ 4924 1
= 9802 9788
spec 6813 112 6814
spec 9803 1 9804
subst 9801 9780 9772 9786 9805
= 9764 13
refl 665
law 9808
subst 9807 283 5587 5813 9809
subst 9765 9799 9772 9806 9810
subst 9765 9772 9773 9798 9811
subst 9771 193 5 8182 9812
subst 9765 135 17 9770 9813
mp 1034 9763 9814
intro 9815
mp 9762 952 9816
intro 9817
gen 9818
mp 196 9758 9819
intro 9820
dne 9821
mp 1037 952 9822
intro 9823
= 112 1
= 112 113
= 1 5799
refl 7385
law 9828
subst 9827 7385 17 7799 9829
subst 9826 0 1 8951 9830
subst 9825 25 5 952 9831
mp 37 952 9832
intro 9833
dne 9834
mp 1037 952 9835
intro 9836
mp 192 9824 9837
intro 9838
dne 9839
mp 1037 952 9840
intro 9841
gen 9842
mp 107 952 9843
intro 9844
dne 9845
intro 9846
intro 9847
gen 9848
gen 9849
mp 211 9757 9850
intro 9851
imp 186 89
= 8 168
imp 9854 89
all 9855
imp 9856 89
imp 9853 9857
all 9858
imp 206 9859
all 9860
imp 97 89
imp 9862 9285
all 9863
ind 206
mp 97 952 6419
intro 9866
dne 9867
intro 9868
gen 9869
mp 9864 9865 9870
= 25 283
imp 9872 89
all 9873
imp 9874 89
spec 175 1 952
spec 174 17 9876
imp 9346 363
spec 9878 1 952
= 562 6
imp 9880 89
all 9881
imp 9882 89
imp 635 9883
spec 175 17 952
spec 9884 1 9885
mp 121 9886 952
subst 1000 193 5 8182 9887
mp 1037 952 9888
intro 9889
mp 272 9879 9890
mp 264 9877 9891
subst 9342 193 5 8182 9892
mp 9875 952 9893
intro 9894
gen 9895
mp 196 9758 9896
intro 9897
dne 9898
mp 9857 952 9899
intro 9900
spec 97 6 952
subst 9268 0 1 8951 9902
mp 9857 952 9903
intro 9904
mp 192 9901 9905
intro 9906
dne 9907
intro 9908
gen 9909
intro 9910
gen 9911
mp 9861 9871 9912
mp 207 9852 9913
intro 9914
= 193 0
imp 9916 89
= 6 193
imp 9918 89
all 9919
imp 9920 89
imp 9917 9921
imp 198 9922
all 9923
= 0 0
imp 9925 89
= 0 193
imp 9927 89
all 9928
imp 9929 89
imp 9926 9930
ind 198
refl 0
law 9933
mp 9925 952 9934
intro 9935
dne 9936
intro 9937
mp 9931 9932 9938
= 193 193
spec 9919 1 952
refl 193
law 9942
mp 9940 9941 9943
intro 9944
intro 9945
intro 9946
gen 9947
mp 9924 9939 9948
mp 199 9915 9949
intro 9950
mp 186 9743 952
spec 110 1 952
spec 109 5 9953
subst 1700 5 1 952 1702
mp 3524 9954 9955
mp 204 9952 9956
mp 977 978 9957
intro 9958
intro 9959
gen 9960
gen 9961
mp 190 9951 9962
intro 9963
nz 1
law 9965
+ 5 193
= 9967 7383
+ 1 6
= 9969 7415
= 6 0
imp 9970 9971
+ 1 168
= 9973 13
= 168 5
imp 9974 9975
all 9976
spec 46 193 952
spec 9977 0 9978
spec 9972 5 9979
+ 17 6
= 9981 1
= 1 7385
refl 7383
law 9984
subst 9983 7383 5 7389 9985
subst 7361 5 7383 9986 952
+ 17 4943
= 9988 1
+ 17 216
= 9990 7371
spec 5034 51 5035
spec 9991 1 9992
subst 9989 6279 7358 7369 9993
= 9981 25
refl 9967
law 9996
subst 9995 193 216 7429 9997
subst 9982 6278 7358 9994 9998
subst 9982 7358 7 7404 9999
subst 9982 7 7383 9987 10000
mp 9968 9980 10001
mp 9916 9966 10002
mp 89 952 10003
intro 10004
gen 10005
mp 179 952 10006
intro 10007
dne 10008
intro 10009
gen 10010
mp 182 9964 10011
intro 10012
spec 9625 1 952
+ 283 5
= 10015 193
= 1 135
refl 25
law 10018
subst 10017 25 5 952 10019
subst 1700 5 25 10020 1702
= 10015 1
+ 51 42
s 25
s 135
= 1 10025
= 10025 1
+ 42 51
+ 5 112
+ 10029 51
= 10030 1
+ 1 7362
spec 6280 17 6282
+ 1 7380
+ 5 5795
= 10035 8
refl 10034
law 10037
subst 10036 7380 7362 7794 10038
+ 10029 1
= 10040 5032
spec 22 17 4724
spec 10041 51 10042
subst 10031 10034 10032 10039 10043
subst 10031 10032 10023 10033 10044
s 42
= 1 10030
+ 42 0
s 10048
+ 10029 0
s 10050
= 10051 193
add0 42
law 10053
refl 10049
law 10055
subst 10052 10048 42 10054 10056
addS 42 0
law 10058
subst 10031 10049 10046 10057 10059
refl 10028
law 10061
subst 10047 10028 10046 10060 10062
= 10025 193
spec 2509 1 2510
refl 10024
law 10066
subst 10064 25 42 10065 10067
subst 10027 10046 10028 10063 10068
subst 10027 10028 10023 10045 10069
subst 10026 10024 10023 10070 10067
+ 5587 5
= 10072 1
+ 51 135
= 10074 216
refl 7371
law 10076
subst 10075 25 42 10065 10077
= 9799 9780
spec 6813 17 6814
spec 10079 1 10080
subst 10073 7371 10023 10078 10081
= 10015 13
refl 169
law 10084
subst 10083 168 7362 7809 10085
subst 10022 7370 10023 10082 10086
subst 10022 10023 10024 10071 10087
subst 10016 25 5 10021 10088
mp 170 10014 10089
intro 10090
mp 9627 952 10091
intro 10092
gen 10093
mp 107 952 10094
intro 10095
dne 10096
intro 10097
gen 10098
gen 10099
mp 176 10013 10100
intro 10101
spec 130 1 952
+ 113 5
= 10104 18
= 5510 113
= 2310 112
imp 10106 10107
= 2153 8
= 2152 5
imp 10109 10110
all 10111
spec 40 113 952
spec 10112 17 10113
spec 10108 5 10114
+ 2310 17
= 10116 1
+ 1 10029
+ 133 5
= 1 10119
= 10119 1
+ 17 127
+ 10122 5
= 10123 1
+ 5 2508
spec 32 112 5050
+ 17 2310
= 10127 25
refl 5032
law 10129
subst 10128 113 2508 9783 10130
+ 10122 1
+ 17 128
= 10132 10133
spec 4681 112 4682
spec 10134 1 10135
subst 10124 5032 10125 10131 10136
subst 10124 10125 10118 10126 10137
= 10119 13
spec 5181 5 5182
refl 159
law 10141
subst 10139 135 10029 10140 10142
subst 10121 10040 10118 10138 10143
subst 10120 159 10118 10144 10142
+ 2508 5
+ 5 127
+ 10147 17
= 10148 1
+ 1 135
+ 5 133
= 10151 8
refl 10150
law 10153
subst 10152 135 10029 10140 10154
+ 10147 1
= 10156 5202
spec 22 112 4724
spec 10157 5 10158
subst 10149 10150 10118 10155 10159
= 10116 42
refl 10104
law 10162
subst 10161 113 2508 9783 10163
subst 10117 10146 10118 10160 10164
subst 10117 10118 159 10145 10165
subst 10117 159 18 952 10166
mp 10105 10115 10167
mp 114 10103 10168
intro 10169
mp 132 952 10170
intro 10171
gen 10172
mp 162 952 10173
intro 10174
dne 10175
intro 10176
gen 10177
gen 10178
gen 10179
mp 167 10102 10180
intro 10181
* 364 112
+ 10183 1
= 10184 146
imp 10185 89
all 10186
imp 10187 89
* 512 127
+ 10189 1
= 10190 10183
imp 10191 89
all 10192
imp 10193 89
+ 5418 5289
+ 10183 10195
= 10196 146
spec 10192 10195 952
+ 5443 64
+ 10189 10199
= 10200 5936
= 1 4562
refl 475
law 10203
subst 10202 475 127 952 10204
subst 773 127 475 10205 3472
* 4562 5
+ 5443 10207
+ 10189 10208
* 4562 1
= 10209 10210
= 1 2310
refl 113
law 10213
subst 10212 113 17 952 10214
subst 4592 17 113 10215 4599
= 10209 1
+ 5418 5558
+ 4605 10218
+ 64 10219
* 475 113
* 4562 2310
= 1 10222
= 10222 1
+ 5 364
* 10225 2508
+ 17 512
* 10227 10147
= 10228 1
+ 64 5418
+ 4605 5558
+ 10230 10231
+ 5442 5443
* 127 512
+ 4624 10234
+ 10233 10235
= 10236 1
+ 5418 10231
+ 64 10238
+ 5443 10235
+ 5442 10240
= 10241 5461
+ 5443 4651
+ 4624 6798
= 10243 10244
spec 7853 4605 7854
spec 10245 5558 10246
refl 10239
law 10248
subst 10242 10238 10219 10247 10249
+ 10233 1
+ 5442 6798
= 10251 10252
spec 5578 5418 5579
spec 10253 10231 10254
subst 10237 10239 10220 10250 10255
* 5 2508
* 364 2508
+ 10257 10258
* 17 10147
* 512 10147
+ 10260 10261
= 10262 1
+ 10230 10258
+ 10233 10261
= 10265 10251
= 10261 1
+ 4940 10183
+ 5262 10189
= 10269 1
+ 4605 10183
+ 4624 10189
= 10272 4651
spec 5269 112 5270
refl 10271
law 10275
subst 10273 10183 5558 10274 10276
+ 1 10189
= 10269 10278
refl 10268
law 10280
subst 10279 4940 4605 5271 10281
subst 10270 10271 10231 10277 10282
* 512 8
+ 5262 5268
= 10284 10285
* 519 8
* 519 5
+ 10288 7997
= 10287 10289
all 10290
spec 74 364 952
spec 10291 1 10292
spec 10286 112 10293
subst 10267 10268 10231 10283 10294
refl 10264
law 10296
subst 10266 10258 10231 10295 10297
+ 1 10261
= 10262 10299
= 10260 1
+ 59 5418
+ 69 5443
= 10303 7673
refl 10302
law 10305
subst 10304 59 64 6858 10306
spec 4792 1 4793
spec 72 112 10308
subst 10301 10302 10230 10307 10309
refl 10259
law 10311
subst 10300 10257 10230 10310 10312
subst 10263 10264 10232 10298 10313
* 10227 1
+ 70 5268
= 10315 10316
* 135 1
+ 238 59
= 10318 10319
all 10320
spec 80 5 952
spec 10321 364 10322
spec 10317 2508 10323
subst 10229 10259 10232 10314 10324
subst 10229 10232 10220 10256 10325
* 10225 113
* 10227 2310
= 10328 10315
refl 10327
law 10330
subst 10329 113 2508 9783 10331
* 1 2310
= 10222 10333
spec 4886 5 4887
refl 10221
law 10336
subst 10334 475 10225 10335 10337
subst 10224 10327 10226 10332 10338
subst 10224 10226 10220 10326 10339
subst 10223 10221 10220 10340 10337
+ 4605 5418
+ 64 10342
+ 5558 10343
+ 4624 5443
+ 5442 10345
+ 10234 10346
= 10347 1
+ 5558 10342
+ 64 10349
+ 10234 10345
+ 5442 10351
= 10352 5461
= 10351 1
+ 5558 5418
+ 4605 10355
+ 10234 5443
+ 4624 10357
= 10358 4651
+ 10234 1
+ 1 10234
= 10360 10361
spec 15 5558 952
spec 10362 5418 10363
refl 10356
law 10365
subst 10359 10355 10218 10364 10366
+ 10234 4651
+ 4624 10360
= 10368 10369
* 364 519
+ 10371 8
+ 10371 1
+ 5 10373
= 10372 10374
all 10375
spec 34 5558 952
spec 10376 4605 10377
spec 10370 5418 10378
subst 10354 10356 10219 10367 10379
refl 10350
law 10381
subst 10353 10349 10219 10380 10382
+ 10234 5461
+ 5442 10360
= 10384 10385
spec 10376 64 10377
spec 10386 10342 10387
subst 10348 10350 10220 10383 10388
* 475 1
+ 5418 10390
+ 5558 10391
+ 10234 10208
= 10393 10360
= 10208 1
+ 64 4605
+ 5418 10396
+ 5442 4624
+ 5443 10398
= 10399 1
+ 5418 4605
+ 64 10401
+ 5443 4624
+ 5442 10403
= 10404 5461
spec 7674 4605 7675
refl 10402
law 10407
subst 10405 10401 10342 10406 10408
+ 5443 5461
= 10410 10252
spec 7853 64 7854
spec 10411 4605 10412
subst 10400 10402 10343 10409 10413
= 10208 6798
= 10207 1
* 10225 1
* 10227 5
= 10418 1
+ 59 4940
+ 69 5262
= 10421 1
+ 64 4940
+ 5442 5262
= 10424 5461
refl 10423
law 10426
subst 10425 4940 4605 5271 10427
= 10421 5275
refl 10420
law 10430
subst 10429 59 64 6858 10431
subst 10422 10423 10396 10428 10432
spec 10317 1 10323
subst 10419 10420 10396 10433 10434
= 10207 64
refl 10390
law 10437
subst 10436 475 10225 10335 10438
subst 10416 10417 10396 10435 10439
refl 10391
law 10441
subst 10415 10390 10396 10440 10442
subst 10395 10397 10343 10414 10443
refl 10392
law 10445
subst 10394 10391 10343 10444 10446
+ 1 10208
= 10209 10448
+ 10183 10391
refl 10450
law 10451
subst 10449 10183 5558 10274 10452
subst 10217 10392 10344 10447 10453
subst 10217 10344 10220 10389 10454
subst 10217 10220 10221 10341 10455
subst 10211 113 17 10216 10456
subst 10201 475 127 10206 10457
mp 10197 10198 10458
intro 10459
mp 10194 952 10460
intro 10461
gen 10462
mp 116 952 10463
intro 10464
dne 10465
mp 10188 952 10466
intro 10467
gen 10468
mp 131 952 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
gen 10475
gen 10476
gen 10477
mp 158 10182 10478
intro 10479
+ 364 112
+ 10481 1
= 10482 133
imp 10483 89
all 10484
imp 10485 89
+ 512 127
+ 10487 1
= 10488 10481
imp 10489 89
all 10490
imp 10491 89
+ 10481 8
= 10493 133
spec 10490 8 952
+ 10487 18
= 10496 2508
+ 4562 1
= 10496 10498
= 10496 1
+ 112 364
+ 5 10501
+ 1 10502
+ 475 113
+ 4562 2310
= 1 10505
= 10505 1
+ 10225 2508
+ 10227 10147
= 10509 1
+ 1 10501
+ 5 10511
spec 32 10501 5050
+ 364 2508
+ 5 10514
+ 512 10147
+ 17 10516
= 10517 25
= 10516 1
+ 1 10481
+ 5 10487
= 10521 8
spec 4886 112 4887
refl 10520
law 10524
subst 10522 10481 10501 10523 10525
+ 512 8
+ 5 2232
= 10527 10528
+ 519 8
+ 5 2247
= 10530 10531
all 10532
spec 34 364 952
spec 10533 1 10534
spec 10529 112 10535
subst 10519 10520 10511 10526 10536
refl 10515
law 10538
subst 10518 10514 10511 10537 10539
+ 10227 1
+ 17 2232
= 10541 10542
spec 4681 364 4682
spec 10543 2508 10544
subst 10510 10515 10512 10540 10545
subst 10510 10512 10503 10513 10546
+ 10225 113
+ 10227 2310
= 10549 10541
refl 10548
law 10551
subst 10550 113 2508 9783 10552
+ 1 2310
= 10505 10554
refl 10504
law 10556
subst 10555 475 10225 10335 10557
subst 10507 10548 10508 10553 10558
subst 10507 10508 10503 10547 10559
subst 10506 10504 10503 10560 10557
+ 10501 13
+ 127 512
+ 10563 4733
= 10564 1
+ 1 10225
+ 112 10566
+ 5 10227
+ 127 10568
= 10569 1
+ 112 10225
+ 1 10571
+ 127 10227
+ 5 10573
= 10574 8
+ 127 25
= 10576 10133
spec 5193 5 5194
spec 10577 364 10578
refl 10572
law 10580
subst 10575 10571 10502 10579 10581
spec 5203 10225 5204
subst 10570 10572 10503 10582 10583
+ 364 13
+ 112 10585
+ 512 4733
+ 127 10587
= 10588 128
= 10587 1
+ 1 475
+ 5 4562
= 10592 8
refl 10591
law 10594
subst 10593 475 10225 10335 10595
spec 10529 5 10535
subst 10590 10591 10566 10596 10597
refl 10586
law 10599
subst 10589 10585 10566 10598 10600
+ 10563 1
+ 127 2232
= 10602 10603
+ 475 1
= 10605 5190
all 10606
spec 23 112 952
spec 10607 364 10608
spec 10604 13 10609
subst 10565 10586 10567 10601 10610
subst 10565 10567 10503 10584 10611
+ 10501 8
+ 10563 18
= 10614 10602
refl 10613
law 10616
subst 10615 8 13 4992 10617
+ 1 18
= 10496 10619
refl 10493
law 10621
subst 10620 10481 10501 10523 10622
subst 10500 10613 10562 10618 10623
subst 10500 10562 10503 10612 10624
subst 10500 10503 10504 10561 10625
subst 10499 113 17 10216 10626
subst 10497 475 127 10206 10627
mp 10494 10495 10628
intro 10629
mp 10492 952 10630
intro 10631
gen 10632
mp 116 952 10633
intro 10634
dne 10635
mp 10486 952 10636
intro 10637
gen 10638
mp 131 952 10639
intro 10640
dne 10641
intro 10642
intro 10643
gen 10644
gen 10645
gen 10646
gen 10647
mp 145 10480 10648
intro 10649
= 5201 17
spec 9539 8 952
+ 364 18
= 10653 1
= 10653 13
= 1 2152
subst 10656 2310 112 952 2317
refl 112
law 10658
subst 874 112 2310 10657 10659
+ 1 10147
+ 2152 5
= 1 10662
= 10662 1
+ 2505 5
= 10665 1
+ 5 3504
spec 32 127 5050
+ 17 475
= 10669 25
spec 4957 1 4958
refl 5202
law 10672
subst 10670 128 3504 10671 10673
+ 2505 1
+ 17 2220
= 10675 10676
spec 4681 127 4682
spec 10677 1 10678
subst 10666 5202 10667 10674 10679
subst 10666 10667 10661 10668 10680
= 10662 13
spec 4957 5 4958
refl 5510
law 10684
subst 10682 2310 10147 10683 10685
subst 10664 10156 10661 10681 10686
subst 10663 5510 10661 10687 10685
+ 127 13
+ 364 4733
= 10690 1
+ 5 2152
= 10692 8
refl 10554
law 10694
subst 10693 2310 10147 10683 10695
all 10529
spec 34 127 952
spec 10697 1 10698
spec 5192 5 10699
subst 10691 10554 10661 10696 10700
= 10653 2220
refl 5201
law 10703
subst 10702 8 13 4992 10704
subst 10654 10689 10661 10701 10705
subst 10654 10661 5510 10688 10706
subst 10655 2310 112 10660 10707
subst 10654 113 17 10216 10708
mp 10651 10652 10709
intro 10710
mp 9541 952 10711
intro 10712
gen 10713
mp 116 952 10714
intro 10715
dne 10716
mp 4226 952 10717
intro 10718
gen 10719
mp 116 952 10720
intro 10721
dne 10722
intro 10723
intro 10724
gen 10725
gen 10726
gen 10727
mp 126 10650 10728
intro 10729
= 7383 1
spec 106 0 952
= 7385 1
subst 10733 5 1 952 7389
mp 10731 10732 10734
intro 10735
intro 10736
gen 10737
gen 10738
mp 111 10730 10739
intro 10740
= 7410 193
spec 100 51 952
= 1 6
subst 10744 193 216 7429 9943
subst 7414 216 193 10745 7412
mp 10742 10743 10746
intro 10747
gen 10748
mp 103 10741 10749
intro 10750
spec 95 1 952
spec 3 1 952
mp 3 10752 10753
intro 10754
gen 10755
mp 98 10751 10756
intro 10757
= 7415 1
spec 90 0 952
mp 10759 10760 7419
intro 10761
gen 10762
mp 93 10758 10763
intro 10764
* 69 193
* 5 193
* 17 10767
= 10766 10768
imp 84 10769
all 10770
* 59 0
* 1 0
* 5 10773
= 10772 10774
ind 84
* 69 0
= 10777 1
* 5 0
* 17 0
= 10780 70
= 1 10779
mul0 1
law 10783
refl 10773
law 10785
subst 10782 10773 0 10784 10786
refl 10779
law 10788
subst 10781 0 10773 10787 10789
= 1 10780
mul0 5
law 10792
subst 10791 10779 0 10793 10789
subst 8945 10779 10774 10790 10794
mul0 59
law 10796
subst 10778 0 10774 10795 10797
mp 10775 10776 10798
* 348 6
= 10800 1
+ 82 69
* 348 5
+ 10803 348
= 10804 1
+ 83 69
+ 8104 348
= 10807 1
+ 59 5
* 17 10809
+ 69 17
* 112 10811
= 10812 238
* 17 6
= 1 10814
mulS 5 1
law 10816
refl 10767
law 10818
subst 10815 10767 10809 10817 10819
refl 10810
law 10821
subst 10813 10809 10767 10820 10822
= 1 10812
+ 69 1
* 112 10825
+ 8104 238
= 10826 10827
spec 5646 59 5647
spec 10828 5 10829
subst 10824 10810 10806 10830 10822
subst 10808 10810 10768 10823 10831
= 10804 7163
refl 10802
law 10834
subst 10833 82 83 952 10835
subst 10805 10806 10768 10832 10836
mulS 69 1
law 10838
subst 10801 10802 10768 10837 10839
intro 10840
gen 10841
mp 10771 10799 10842
gen 10843
gen 10844
mp 87 10765 10845
intro 10846
+ 112 17
* 10848 5
= 10849 1
* 1 18
* 5 10848
= 10852 1
+ 6766 64
+ 5418 5442
= 10855 1
+ 70 64
+ 148 5442
+ 148 1
= 10858 10859
spec 66 1 952
spec 65 5 10861
refl 10857
law 10863
subst 10860 64 59 10862 10864
+ 1 5442
= 10855 10866
spec 65 17 10861
refl 10854
law 10869
subst 10867 6766 70 10868 10870
subst 10856 10857 77 10865 10871
* 5 113
+ 5418 59
= 10873 10874
spec 73 17 4829
spec 10875 5 10876
subst 10853 10854 77 10872 10877
* 10848 1
* 1 10848
= 10879 10880
spec 66 18 952
spec 10881 1 10882
subst 10850 10851 77 10878 10883
gen 10884
gen 10885
gen 10886
mp 81 10847 10887
intro 10888
* 17 9967
* 17 193
+ 69 10891
= 10890 10892
imp 72 10893
all 10894
* 5 7415
+ 59 10779
= 10896 10897
ind 72
* 17 7383
= 10900 1
= 69 1
+ 59 0
+ 69 0
= 10904 10825
refl 10903
law 10906
subst 10905 0 10779 10794 10907
= 1 10904
add0 59
law 10910
subst 10909 10903 59 10911 10907
subst 10902 10903 10897 10908 10912
= 10900 70
refl 10896
law 10915
subst 10914 7415 1 7419 10916
subst 10901 59 10897 10913 10917
mp 10898 10899 10918
* 112 9981
= 10920 1
* 17 9
s 18
* 112 10923
= 10924 1
+ 68 17
* 112 18
+ 10927 112
= 10928 1
+ 71 17
+ 348 148
+ 10931 112
= 10932 1
+ 70 17
+ 69 10934
+ 148 112
+ 348 10936
+ 348 1
= 10937 10938
* 112 6
= 1 10940
mulS 17 1
law 10942
refl 10891
law 10944
subst 10941 10891 10934 10943 10945
refl 10935
law 10947
subst 10939 10934 10891 10946 10948
+ 10931 1
+ 348 10859
= 10950 10951
+ 5413 5
+ 10953 1
+ 5413 8
= 10954 10955
all 10956
spec 23 69 952
spec 10957 70 10958
spec 10952 17 10959
subst 10933 10935 10892 10949 10960
= 10928 2508
refl 10926
law 10963
subst 10962 68 71 952 10964
subst 10929 10930 10892 10961 10965
mulS 17 8
law 10967
subst 10925 10926 10892 10966 10968
= 10920 238
addS 5 1
law 10971
refl 10890
law 10973
subst 10970 9967 9 10972 10974
subst 10921 10922 10892 10969 10975
intro 10976
gen 10977
mp 10895 10919 10978
gen 10979
gen 10980
mp 75 10889 10981
intro 10982
= 10767 8971
imp 65 10984
all 10985
= 10773 48
ind 65
= 10779 1
* 0 5
= 1 10990
spec 49 1 952
refl 48
law 10993
subst 10991 48 0 10992 10994
subst 10989 0 48 10995 10784
mp 10987 10988 10996
= 10814 1
= 10811 1
+ 64 5
* 6 17
= 1 11001
spec 62 1 952
spec 61 5 11003
refl 8971
law 11005
subst 11002 8971 11000 11004 11006
= 10811 42
refl 10809
law 11009
subst 11008 59 64 952 11010
subst 10999 11000 8971 11007 11011
subst 10998 10809 8971 11012 10817
intro 11013
gen 11014
mp 10986 10997 11015
gen 11016
mp 67 10983 11017
intro 11018
* 6 193
+ 10767 193
= 11020 11021
imp 61 11022
all 11023
+ 10773 0
= 9090 11025
ind 61
= 9094 1
+ 10779 0
= 1 11029
add0 10773
law 11031
refl 11025
law 11033
subst 11030 11025 10773 11032 11034
subst 8945 10773 11025 11035 10787
subst 11028 0 11025 11036 9098
mp 11026 11027 11037
* 168 6
= 11039 1
+ 7638 168
= 11041 1
+ 60 6
+ 69 5
+ 11044 168
= 11045 1
+ 60 5
s 11047
+ 11044 17
s 11049
= 11050 1
+ 10809 1
s 11052
+ 10811 5
s 11054
= 11055 1
+ 10809 193
+ 10811 6
= 11058 9969
refl 11057
law 11060
subst 11059 10809 10767 10820 11061
= 1 11058
addS 10809 1
law 11064
subst 11063 11057 11053 11065 11061
subst 11056 11057 11021 11062 11066
= 11050 193
+ 11044 1
+ 10825 5
= 11069 11070
+ 445 1
+ 10938 5
= 11072 11073
all 11074
spec 29 59 952
spec 11075 1 11076
spec 11071 5 11077
refl 11048
law 11079
subst 11068 11047 11052 11078 11080
subst 11051 11053 11021 11067 11081
addS 60 5
law 11083
subst 11046 11048 11021 11082 11084
= 11041 9973
subst 11086 58 60 952 9222
subst 11042 11043 11021 11085 11087
mulS 6 1
law 11089
subst 11040 9220 11021 11088 11090
intro 11091
gen 11092
mp 11024 11038 11093
gen 11094
mp 63 11019 11095
intro 11096
* 51 193
= 11098 193
imp 56 11099
all 11100
* 51 0
= 11102 0
ind 56
mul0 51
law 11105
mp 11103 11104 11106
* 51 6
= 11108 1
+ 55 51
+ 5251 51
= 11111 1
+ 55 0
s 11113
+ 5251 0
s 11115
= 11116 1
s 55
s 5251
= 11119 193
refl 11118
law 11121
subst 11120 55 1 952 11122
= 11116 193
add0 55
law 11125
refl 11114
law 11127
subst 11124 11113 55 11126 11128
subst 11117 11118 193 11123 11129
addS 55 0
law 11131
subst 11112 11114 193 11130 11132
mulS 51 1
law 11134
subst 11109 11110 193 11133 11135
intro 11136
gen 11137
mp 11101 11107 11138
mp 57 11097 11139
intro 11140
= 4775 1
+ 10773 1
+ 10779 5
= 11144 1
= 11144 13
refl 11143
law 11147
subst 11146 10773 0 10784 11148
subst 11145 2 1 10753 11149
mulS 1 0
law 11151
subst 11142 11143 1 11150 11152
gen 11153
mp 54 11141 11154
intro 11155
* 0 193
= 11157 0
imp 49 11158
all 11159
* 0 0
= 11161 0
ind 49
mul0 0
law 11164
mp 11162 11163 11165
* 0 6
= 11167 1
+ 48 0
+ 10990 0
= 11170 1
add0 48
law 11172
subst 11171 48 0 952 11173
mulS 0 1
law 11175
subst 11168 11169 0 11174 11176
intro 11177
gen 11178
mp 11160 11166 11179
mp 50 11156 11180
intro 11181
= 113 25
imp 11183 3501
= 128 8
= 127 5
imp 11185 11186
all 11187
spec 40 17 952
spec 11188 5 11189
spec 11184 1 11190
= 135 1
= 10029 1
spec 14 5 7411
subst 11193 13 8 11194 952
subst 11192 42 8 11195 10065
mp 36 11191 11196
intro 11197
gen 11198
gen 11199
gen 11200
mp 47 11182 11201
intro 11202
+ 17 193
= 11204 9967
imp 11205 37
imp 38 11206
all 11207
= 7383 7415
imp 11209 104
ind 38
subst 10733 7415 1 7419 952
subst 1669 7383 1 11212 9986
intro 11213
mp 11210 11211 11214
= 10024 9
inj 25 8
law 11217
+ 112 6
= 11219 1
subst 11220 9967 9 10972 952
= 1 11219
addS 17 1
law 11223
refl 11204
law 11225
subst 11222 11204 10024 11224 11226
subst 10027 11204 9 11221 11227
mp 11216 11218 11228
mp 36 952 11229
intro 11230
intro 11231
gen 11232
mp 11208 11215 11233
gen 11234
gen 11235
mp 41 11203 11236
intro 11237
+ 112 18
= 11239 1
+ 10848 5
= 11241 1
+ 4733 1
+ 17 112
+ 11244 1
= 11245 5488
spec 4681 17 4682
spec 11246 1 11247
= 11241 13
spec 2509 5 2510
refl 19
law 11251
subst 11249 18 4733 11250 11252
subst 11242 11243 31 11248 11253
= 1 11241
+ 10848 1
= 11256 5487
spec 5512 5 5513
spec 11257 1 11258
subst 11255 19 20 11259 11252
subst 11240 19 31 11254 11260
gen 11261
gen 11262
gen 11263
mp 35 11238 11264
intro 11265
+ 17 13
+ 135 17
= 1 11268
spec 5512 1 5513
spec 4680 5 11270
refl 26
law 11272
subst 11269 26 11267 11271 11273
= 11239 113
refl 20
law 11276
subst 11275 8 13 4992 11277
subst 11240 11267 26 11274 11278
subst 11242 20 26 11279 11259
gen 11280
gen 11281
gen 11282
mp 30 11266 11283
intro 11284
+ 18 193
+ 17 9967
= 11286 11287
imp 21 11288
all 11289
+ 8 0
+ 5 7415
= 11291 11292
ind 21
+ 18 0
= 11295 1
= 18 25
= 1 7383
refl 7415
law 11299
subst 11298 7415 1 7419 11300
refl 8
law 11302
subst 11297 1 7415 11301 11303
add0 8
law 11305
subst 11296 8 11292 11304 11306
mp 11293 11294 11307
+ 10848 6
= 11309 1
s 19
s 11241
= 11312 1
s 20
s 11239
= 11315 1
+ 17 9
+ 112 10923
= 11318 113
= 1 9981
subst 11320 9967 9 10972 9997
refl 11317
law 11322
subst 11319 9 9967 11321 11323
= 1 11318
addS 17 8
law 11326
subst 11325 11317 11314 11327 11323
subst 11316 11317 11287 11324 11328
= 11312 193
refl 11311
law 11331
subst 11330 19 20 952 11332
subst 11313 11314 11287 11329 11333
addS 18 1
law 11335
subst 11310 11311 11287 11334 11336
intro 11337
gen 11338
mp 11290 11308 11339
gen 11340
gen 11341
mp 24 11285 11342
intro 11343
= 9967 7353
imp 14 11345
all 11346
= 7415 2
ind 14
+ 0 5
= 1 11350
refl 2
law 11352
subst 11351 2 1 10753 11353
subst 10731 1 2 11354 7419
mp 11348 11349 11355
= 10923 1
s 13
= 1 7356
spec 11 1 952
spec 10 5 11360
subst 11359 7353 11358 11361 7431
= 10923 193
refl 9
law 11364
subst 11363 8 13 952 11365
subst 11357 11358 7353 11362 11366
subst 9982 9 7353 11367 10972
intro 11368
gen 11369
mp 11347 11356 11370
gen 11371
mp 16 11344 11372
intro 11373
+ 6 193
s 9967
= 11375 11376
imp 10 11377
all 11378
+ 193 0
= 11380 7416
ind 10
+ 6 0
= 11383 1
subst 9918 1 7415 11301 9943
add0 193
law 11386
subst 11384 193 7416 11385 11387
mp 11381 11382 11388
+ 168 6
= 11390 1
s 7
s 7359
= 11393 1
s 9
s 10923
= 11396 193
refl 11395
law 11398
subst 11397 9 9967 11321 11399
= 11393 193
refl 11392
law 11402
subst 11401 7 9 952 11403
subst 11394 11395 11376 11400 11404
addS 6 1
law 11406
subst 11391 11392 11376 11405 11407
intro 11408
gen 11409
mp 11379 11389 11410
gen 11411
mp 12 11374 11412
intro 11413
+ 0 193
= 11415 193
imp 3 11416
all 11417
+ 0 0
= 11419 0
ind 3
add0 0
law 11422
mp 11420 11421 11423
+ 0 6
= 11425 1
s 2
s 11350
= 11428 193
refl 11427
law 11430
subst 11429 2 1 952 11431
addS 0 1
law 11433
subst 11426 11427 193 11432 11434
intro 11435
gen 11436
mp 11418 11424 11437
mp 4 11414 11438"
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
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n7 = n2) → (n6 = n3)) → ((((n7 = n2) → False) → (n6 = n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((n9 = n2) → (n8 = n3)) → ((((n9 = n2) → False) → (n8 = n9)) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) ∧ (((n7 = n2) → (n6 = n3)) ∧ (((n7 = n2) → False) → (n6 = n7)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) ∧ (((n9 = n2) → (n8 = n3)) ∧ (((n9 = n2) → False) → (n8 = n9))))))))))))))))) :=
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
