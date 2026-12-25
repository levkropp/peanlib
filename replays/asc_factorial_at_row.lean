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
s 13
+ 23 3
v n9
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 1 3
v n6
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
v n5
+ 104 110
= 103 111
imp 109 112
+ 105 3
= 114 1
imp 115 9
all 116
imp 117 9
= 3 0
imp 118 119
imp 120 9
imp 113 121
imp 122 9
= 31 104
imp 124 9
all 125
imp 126 9
= 5 0
imp 127 128
+ 104 3
= 130 5
imp 131 9
all 132
imp 133 9
+ 25 32
= 135 39
s 110
+ 137 3
= 138 77
imp 139 9
all 140
imp 141 9
+ 82 110
= 13 143
imp 144 9
all 145
imp 146 9
imp 147 9
imp 142 148
imp 149 9
imp 150 9
imp 71 151
imp 152 9
imp 153 9
imp 22 154
imp 155 9
imp 156 9
all 157
imp 158 9
imp 159 9
all 160
imp 161 9
v n14
= 24 163
imp 164 9
all 165
imp 166 9
imp 167 68
all 168
all 169
v n12
s 171
* 172 5
s 173
= 73 174
imp 175 9
all 176
imp 177 9
* 3 174
+ 179 39
= 13 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 187 9
imp 170 188
imp 189 9
imp 190 9
imp 22 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
v n8
= 24 200
imp 201 9
all 202
imp 203 9
imp 204 68
all 205
all 206
s 32
+ 208 3
s 104
* 210 5
s 211
= 209 212
imp 213 9
all 214
imp 215 9
* 3 212
+ 217 32
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 216 223
imp 224 9
imp 225 9
imp 207 226
imp 227 9
imp 228 9
imp 22 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 234 9
all 235
imp 236 9
* 5 3
* 238 110
= 239 13
imp 240 9
imp 237 241
imp 242 9
imp 243 9
imp 199 244
imp 245 9
imp 246 9
imp 162 247
imp 248 9
imp 249 9
imp 136 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 134 264
imp 265 9
imp 129 266
imp 267 9
imp 268 9
imp 123 269
imp 270 9
imp 271 9
all 272
imp 273 9
= 32 238
imp 275 9
imp 274 276
imp 277 9
imp 278 9
imp 102 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
+ 39 32
= 103 288
imp 289 9
all 290
imp 291 9
+ 32 13
= 103 293
imp 292 294
+ 288 3
= 296 1
imp 297 9
all 298
imp 299 9
imp 300 119
imp 301 9
imp 295 302
imp 303 9
= 209 110
imp 305 9
all 306
imp 307 9
imp 308 119
+ 110 3
= 310 32
imp 311 9
all 312
imp 313 9
+ 200 32
= 315 104
v n11
= 24 317
imp 318 9
all 319
imp 320 9
imp 321 68
all 322
all 323
s 25
* 325 5
s 326
= 138 327
imp 328 9
all 329
imp 330 9
* 3 327
+ 332 110
= 13 333
imp 334 9
all 335
imp 336 9
imp 337 9
imp 331 338
imp 339 9
imp 340 9
imp 324 341
imp 342 9
imp 343 9
imp 22 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
v n13
= 24 353
imp 354 9
all 355
imp 356 9
imp 357 68
all 358
all 359
s 317
* 361 5
s 362
= 73 363
imp 364 9
all 365
imp 366 9
* 3 363
+ 368 39
= 13 369
imp 370 9
all 371
imp 372 9
imp 373 9
imp 367 374
imp 375 9
imp 376 9
imp 360 377
imp 378 9
imp 379 9
imp 22 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 9
all 386
imp 387 9
* 238 39
= 389 13
imp 390 9
imp 237 391
imp 392 9
imp 393 9
imp 388 394
imp 395 9
imp 396 9
imp 352 397
imp 398 9
imp 399 9
imp 316 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
imp 408 9
all 409
imp 410 9
imp 411 9
all 412
imp 413 9
imp 314 414
imp 415 9
imp 309 416
imp 417 9
imp 418 276
imp 419 9
imp 420 9
imp 102 421
imp 422 9
imp 423 9
all 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 304 429
imp 287 430
all 431
all 432
all 433
all 434"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
imp 446 201
imp 117 191
imp 891 89
imp 890 892
imp 893 89
imp 894 89
all 895
imp 896 89
all 897
all 898
= 0 0
imp 186 900
+ 127 112
= 902 435
v n10
= 169 904
imp 905 89
all 906
imp 907 89
imp 908 286
all 909
all 910
+ 634 1
s 761
* 913 5
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 435
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 911 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 794
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
s 590
* 948 5
s 949
= 633 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 947 964
imp 965 89
imp 966 89
imp 247 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 169 761
imp 976 89
all 977
imp 978 89
imp 979 286
all 980
all 981
* 844 5
s 983
= 736 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
* 59 0
= 1010 17
imp 1011 89
imp 1009 1012
imp 1013 89
imp 1014 89
imp 975 1015
imp 1016 89
imp 1017 89
imp 940 1018
imp 1019 89
imp 1020 89
imp 903 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 204 1035
imp 1036 89
imp 901 1037
imp 1038 89
imp 186 1039
all 1040
all 1041
+ 435 112
= 1043 583
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 286
all 1050
all 1051
s 794
* 1053 5
s 1054
= 912 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 435
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 247 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 633 915
imp 1081 89
all 1082
imp 1083 89
+ 920 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 911 1093
imp 1094 89
imp 1095 89
imp 247 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 948 1
= 1107 583
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 583 1
= 1114 590
imp 1115 89
all 1116
imp 1117 89
+ 794 112
= 1119 904
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 286
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 912 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 435
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 286
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 633 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 247 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 761
= 1195 17
imp 1196 89
imp 1009 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 1009 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 912 950
imp 1245 89
all 1246
imp 1247 89
+ 955 435
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 947 1257
imp 1258 89
imp 1259 89
imp 247 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 633 234
imp 1269 89
all 1270
imp 1271 89
+ 239 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 289 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 1009 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 736 234
imp 1328 89
all 1329
imp 1330 89
+ 239 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 289 1340
imp 1341 89
imp 1342 89
imp 247 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 736 857
imp 1355 89
all 1356
imp 1357 89
+ 862 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 851 1367
imp 1368 89
imp 1369 89
imp 247 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 590
imp 1379 89
all 1380
imp 1381 89
imp 1382 286
all 1383
all 1384
* 634 5
s 1386
= 736 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 247 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 633 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 247 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 1009 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 369 17
= 1465 127
= 912 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 435
imp 1473 89
all 1474
imp 1475 89
+ 590 112
= 1477 761
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 286
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 912 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 435
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 247 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 286
all 1518
all 1519
s 904
* 1521 5
s 1522
= 633 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 247 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 435
= 1549 17
imp 1550 89
imp 1009 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 912 632
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 633 435
imp 1584 89
all 1585
imp 1586 89
+ 948 112
= 1588 761
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 286
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 633 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 247 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 1009 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 634
+ 1653 1
= 1654 632
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 913
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 286
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 912 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 435
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 247 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 435 127
* 59 1696
= 1697 17
imp 1698 89
imp 1009 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 638 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 843 315
all 1735
all 1736
= 736 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 446 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 633 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 583 112
= 1781 590
= 912 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 435
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 247 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 633 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 247 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 902 127
imp 975 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 633 369
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 736 127
imp 1918 89
all 1919
imp 1920 89
+ 844 112
= 1922 590
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 286
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 633 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 247 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 855 1
= 1983 369
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 736 632
imp 1989 89
all 1990
imp 1991 89
= 1922 948
= 912 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 435
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 247 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 302 902
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 302 2057
imp 2056 2058
+ 902 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 494 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 18 112
imp 1780 2103
imp 132 1471
imp 2105 89
imp 2104 2106
imp 2107 89
imp 1780 443
imp 132 191
imp 2110 89
imp 2109 2111
imp 2112 89
imp 2113 104
imp 2108 2114
all 2115
all 2116
all 2117
all 2118
= 302 1696
imp 2120 89
all 2121
imp 2122 89
imp 2123 2053
+ 1696 1
= 2125 51
imp 2126 89
all 2127
imp 2128 89
imp 2129 191
imp 2130 89
imp 2124 2131
imp 2132 89
= 7 127
imp 2134 89
all 2135
imp 2136 89
= 17 0
imp 2137 2138
= 1477 127
* 59 583
= 2141 17
imp 2142 89
imp 1009 2143
imp 2144 89
imp 2145 89
imp 1548 2146
imp 2147 89
imp 2148 89
imp 1268 2149
imp 2150 89
imp 2151 89
imp 2140 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 706 2166
imp 2167 89
imp 2139 2168
imp 2169 89
imp 2170 89
imp 2133 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2068 2091
imp 2176 2177
all 2178
all 2179
all 2180
all 2181
imp 2137 1471
imp 1268 1557
imp 2184 89
imp 2185 89
imp 2140 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 706 2200
imp 2201 89
imp 2183 2202
imp 2203 89
imp 2204 89
imp 2133 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 104
imp 2176 2211
all 2212
all 2213
all 2214
all 2215
+ 761 590
= 302 2217
imp 2218 89
all 2219
imp 2220 89
+ 590 583
= 302 2222
imp 2221 2223
+ 2217 1
= 2225 51
imp 2226 89
all 2227
imp 2228 89
imp 2229 191
imp 2230 89
imp 2224 2231
imp 2232 89
= 7 590
imp 2234 89
all 2235
imp 2236 89
imp 2237 1471
+ 590 1
= 2239 5
imp 2240 89
all 2241
imp 2242 89
+ 904 112
= 2244 127
= 633 1132
imp 2246 89
all 2247
imp 2248 89
+ 1137 127
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 89
imp 1128 2258
imp 2259 89
imp 2260 89
imp 247 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 1554
imp 2270 89
imp 2271 89
imp 1268 2272
imp 2273 89
imp 2274 89
imp 2245 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2243 2289
imp 2290 89
imp 2238 2291
imp 2292 89
imp 2293 89
imp 2233 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
= 127 59
imp 2300 89
imp 2299 2301
imp 2302 89
imp 2303 89
imp 1104 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 633 984
imp 2313 89
all 2314
imp 2315 89
+ 989 127
= 17 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 2324 89
imp 982 2325
imp 2326 89
imp 2327 89
imp 247 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
+ 583 435
= 302 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 2120
+ 2337 1
= 2343 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 191
imp 2348 89
imp 2342 2349
imp 2350 89
= 7 435
imp 2352 89
all 2353
imp 2354 89
imp 2355 1471
+ 435 1
= 2357 5
imp 2358 89
all 2359
imp 2360 89
+ 761 112
= 2362 127
= 633 1488
imp 2364 89
all 2365
imp 2366 89
+ 1493 127
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
imp 1485 2376
imp 2377 89
imp 2378 89
imp 247 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 1554
imp 2388 89
imp 2389 89
imp 1268 2390
imp 2391 89
imp 2392 89
imp 2363 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2361 2407
imp 2408 89
imp 2356 2409
imp 2410 89
imp 2411 89
imp 2351 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 17 59
imp 2417 2418
imp 2336 2419
imp 2312 2420
all 2421
all 2422
all 2423
all 2424
all 2425
imp 1009 89
all 2427
hyp
spec 888 17 2429
= 633 583
imp 2431 89
all 2432
imp 2433 89
imp 2434 191
= 1114 127
imp 2436 89
all 2437
imp 2438 89
= 1119 590
imp 1194 1628
imp 2441 89
imp 2442 89
imp 1806 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2439 2460
imp 2461 89
imp 2435 2462
imp 2463 89
imp 2464 2301
imp 2465 89
imp 2466 89
imp 1104 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2223 89
all 2476
imp 2477 89
imp 2478 2338
+ 2222 1
= 2480 51
imp 2481 89
all 2482
imp 2483 89
imp 2484 191
imp 2485 89
imp 2479 2486
imp 2487 89
= 7 583
imp 2489 89
all 2490
imp 2491 89
imp 2492 1471
= 1114 5
imp 2494 89
all 2495
imp 2496 89
= 1119 127
imp 1194 1554
imp 2499 89
imp 2500 89
imp 1268 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2497 2518
imp 2519 89
imp 2493 2520
imp 2521 89
imp 2522 89
imp 2488 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
= 302 2362
imp 2531 89
all 2532
imp 2533 89
+ 590 17
= 302 2535
imp 2534 2536
+ 2362 1
= 2538 51
imp 2539 89
all 2540
imp 2541 89
imp 2542 191
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 2092
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
spec 2101 127 2429
spec 2554 112 2555
= 912 590
imp 2557 89
all 2558
imp 2559 89
imp 2560 191
= 2239 435
imp 2562 89
all 2563
imp 2564 89
= 2244 761
imp 2269 1628
imp 2567 89
imp 2568 89
imp 1513 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2565 2586
imp 2587 89
imp 2561 2588
imp 2589 89
= 435 59
imp 2591 89
imp 2590 2592
imp 2593 89
imp 2594 89
imp 1830 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
= 127 70
imp 2604 89
imp 2464 2605
imp 2606 89
imp 2607 89
imp 940 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
spec 2601 5 2429
= 736 435
imp 2615 89
all 2616
imp 2617 89
imp 2618 191
= 2357 112
imp 2620 89
all 2621
imp 2622 89
= 2362 583
imp 2387 1628
imp 2625 89
imp 2626 89
imp 1080 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2623 2644
imp 2645 89
imp 2619 2646
imp 2647 89
= 112 59
imp 2649 89
imp 2648 2650
imp 2651 89
imp 2652 89
imp 975 2653
imp 2654 89
spec 2611 1 2429
mp 975 2429 2429
+ 51 17
= 2658 1696
imp 2341 2659
imp 2347 2138
imp 2661 89
imp 2660 2662
imp 2663 89
imp 2237 2138
imp 2269 2146
imp 2666 89
imp 2667 89
imp 1268 2668
imp 2669 89
imp 2670 89
imp 2245 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2243 2685
imp 2686 89
imp 2665 2687
imp 2688 89
imp 2689 89
imp 2233 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2488 2522
imp 2695 2696
+ 794 761
= 302 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 2218
+ 2698 1
= 2704 51
imp 2705 89
all 2706
imp 2707 89
imp 2708 191
imp 2709 89
imp 2703 2710
imp 2711 89
= 7 761
imp 2713 89
all 2714
imp 2715 89
imp 2716 2138
+ 761 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
+ 1045 112
= 2723 127
v n16
= 169 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 286
all 2730
all 2731
s 1158
* 2733 5
s 2734
= 633 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 127
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 89
imp 2732 2749
imp 2750 89
imp 2751 89
imp 247 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 2146
imp 2761 89
imp 2762 89
imp 1268 2763
imp 2764 89
imp 2765 89
imp 2724 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2722 2780
imp 2781 89
imp 2717 2782
imp 2783 89
imp 2784 89
imp 2712 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2233 2293
imp 2790 2791
all 2792
+ 904 127
= 302 2794
imp 2795 89
all 2796
imp 2797 89
= 302 1119
imp 2798 2799
+ 2794 1
= 2801 51
imp 2802 89
all 2803
imp 2804 89
imp 2805 191
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 2171
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2799 89
all 2815
imp 2816 89
+ 761 17
= 302 2818
imp 2817 2819
+ 1119 1
= 2821 51
imp 2822 89
all 2823
imp 2824 89
imp 2825 191
imp 2826 89
imp 2820 2827
imp 2828 89
imp 2829 2091
imp 2814 2830
all 2831
all 2832
spec 2181 435 2429
spec 2833 127 2834
spec 2793 1 2835
spec 2697 17 2836
mp 2528 2837 2429
mp 2664 2838 2429
mp 2648 2429 2839
imp 2716 1471
imp 2760 1554
imp 2842 89
imp 2843 89
imp 1268 2844
imp 2845 89
imp 2846 89
imp 2724 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2722 2861
imp 2862 89
imp 2841 2863
imp 2864 89
imp 2865 89
imp 2712 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 2592
imp 2872 89
imp 2873 89
imp 1830 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
+ 904 794
= 302 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 2699
+ 2883 1
= 2889 51
imp 2890 89
all 2891
imp 2892 89
imp 2893 191
imp 2894 89
imp 2888 2895
imp 2896 89
= 7 794
imp 2898 89
all 2899
imp 2900 89
imp 2901 1471
+ 794 1
= 2903 5
imp 2904 89
all 2905
imp 2906 89
+ 1166 112
= 2908 127
v n17
= 169 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 286
all 2915
all 2916
s 1121
* 2918 5
s 2919
= 633 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 127
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 2933 89
imp 2917 2934
imp 2935 89
imp 2936 89
imp 247 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 1554
imp 2946 89
imp 2947 89
imp 1268 2948
imp 2949 89
imp 2950 89
imp 2909 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2907 2965
imp 2966 89
imp 2902 2967
imp 2968 89
imp 2969 89
imp 2897 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
= 583 59
imp 2976 89
imp 2975 2977
imp 2978 89
imp 2979 89
imp 1548 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2299 2604
imp 940 2989
imp 2988 2990
+ 1045 904
= 302 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 2884
+ 2992 1
= 2998 51
imp 2999 89
all 3000
imp 3001 89
imp 3002 191
imp 3003 89
imp 2997 3004
imp 3005 89
= 7 904
imp 3007 89
all 3008
imp 3009 89
imp 3010 1471
+ 904 1
= 3012 5
imp 3013 89
all 3014
imp 3015 89
+ 1129 112
= 3017 127
v n18
= 169 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 286
all 3024
all 3025
s 2725
* 3027 5
s 3028
= 633 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 127
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
imp 3042 89
imp 3026 3043
imp 3044 89
imp 3045 89
imp 247 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 1554
imp 3055 89
imp 3056 89
imp 1268 3057
imp 3058 89
imp 3059 89
imp 3018 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3016 3074
imp 3075 89
imp 3011 3076
imp 3077 89
imp 3078 89
imp 3006 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
= 590 59
imp 3085 89
imp 3084 3086
imp 3087 89
imp 3088 89
imp 2387 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 2871 2591
imp 1830 3098
imp 3097 3099
all 3100
+ 1166 1045
= 302 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 2993
+ 3102 1
= 3108 51
imp 3109 89
all 3110
imp 3111 89
imp 3112 191
imp 3113 89
imp 3107 3114
imp 3115 89
= 7 1045
imp 3117 89
all 3118
imp 3119 89
imp 3120 1471
+ 1045 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
+ 1158 112
= 3127 127
v n19
= 169 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 286
all 3134
all 3135
s 2910
* 3137 5
s 3138
= 633 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 127
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 89
imp 3136 3153
imp 3154 89
imp 3155 89
imp 247 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 1554
imp 3165 89
imp 3166 89
imp 1268 3167
imp 3168 89
imp 3169 89
imp 3128 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3126 3184
imp 3185 89
imp 3121 3186
imp 3187 89
imp 3188 89
imp 3116 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 2301
imp 3195 89
imp 3196 89
imp 1194 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 2975 2418
imp 1548 3206
imp 3205 3207
all 3208
all 3209
+ 1129 590
= 302 3211
imp 3212 89
all 3213
imp 3214 89
+ 1166 583
= 302 3216
imp 3215 3217
+ 3211 1
= 3219 51
imp 3220 89
all 3221
imp 3222 89
imp 3223 191
imp 3224 89
imp 3218 3225
imp 3226 89
imp 3227 2294
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 2301
imp 3233 89
imp 3234 89
imp 1104 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
+ 1045 435
= 302 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 2795
+ 3244 1
= 3250 51
imp 3251 89
all 3252
imp 3253 89
imp 3254 191
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 2412
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 2418
imp 2336 3264
imp 3243 3265
all 3266
all 3267
all 3268
spec 2425 435 2429
spec 3269 127 3270
spec 3210 112 3271
spec 3101 5 3272
spec 2991 1 3273
mp 2882 3274 2429
mp 975 3275 2429
mp 2528 3276 2429
mp 2649 2840 3277
intro 3278
mp 2652 2657 3279
intro 3280
mp 2655 2656 3281
intro 3282
mp 2613 2614 3283
intro 3284
mp 2603 2429 3285
intro 3286
gen 3287
mp 2530 2556 3288
intro 3289
dne 3290
mp 2475 2429 3291
intro 3292
gen 3293
mp 2428 2430 3294
intro 3295
dne 3296
intro 3297
intro 3298
gen 3299
gen 3300
gen 3301
gen 3302
intro 3303
= 112 69
= 127 419
= 435 1
* 127 112
= 64 3308
= 1 17
+ 844 1
= 3311 915
imp 3312 89
all 3313
imp 3314 89
+ 920 583
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3315 3321
imp 3322 89
imp 3323 89
imp 911 3324
imp 3325 89
imp 3326 89
imp 247 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
= 736 1055
imp 3336 89
all 3337
imp 3338 89
+ 1060 112
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 3347 89
imp 1052 3348
imp 3349 89
imp 3350 89
imp 247 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
= 17 1
imp 3359 3360
imp 1080 3361
= 736 1523
imp 3363 89
all 3364
imp 3365 89
+ 1528 112
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 89
imp 1520 3375
imp 3376 89
imp 3377 89
imp 247 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 104
imp 1548 3387
all 3388
spec 1451 435 2429
spec 3389 5 3390
spec 3362 112 3391
mp 1104 3392 2429
mp 3335 3393 2429
refl 5
law 3395
subst 3310 5 112 3394 3396
* 127 1
= 3398 3308
= 1 5
= 112 0
imp 2237 3401
* 59 590
= 3403 17
imp 3404 89
imp 1009 3405
imp 3406 89
imp 3407 89
imp 2269 3408
imp 3409 89
imp 3410 89
imp 1268 3411
imp 3412 89
imp 3413 89
imp 2245 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 2243 3428
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 2233 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2871 104
imp 2790 3439
imp 2901 2138
imp 2945 2146
imp 3442 89
imp 3443 89
imp 1268 3444
imp 3445 89
imp 3446 89
imp 2909 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 2907 3461
imp 3462 89
imp 3441 3463
imp 3464 89
imp 3465 89
imp 2897 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 2975 104
imp 3471 3472
all 3473
+ 1045 127
= 302 3475
imp 3476 89
all 3477
imp 3478 89
= 302 2244
imp 3479 3480
+ 3475 1
= 3482 51
imp 3483 89
all 3484
imp 3485 89
imp 3486 191
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3490 2171
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3490 2205
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 104
imp 3495 3501
all 3502
all 3503
spec 2215 583 2429
spec 3504 435 3505
spec 3474 1 3506
spec 3440 17 3507
mp 2299 3508 2429
mp 3438 3509 2429
refl 1
law 3511
subst 3400 1 17 3510 3512
refl 419
law 3514
subst 3399 17 1 3513 3515
subst 3309 112 5 3397 3516
subst 3307 59 419 3517 2429
intro 3518
mp 2300 2429 2429
intro 3520
intro 3521
mp 2302 2429 3522
intro 3523
dne 3524
mp 2300 3519 3525
intro 3526
mp 2299 2429 2429
intro 3528
intro 3529
mp 2302 2429 3530
intro 3531
dne 3532
mp 2299 3527 3533
intro 3534
mp 2303 2429 2429
intro 3536
intro 3537
mp 2305 2429 3538
intro 3539
dne 3540
mp 2303 3535 3541
intro 3542
mp 1104 2429 2429
intro 3544
intro 3545
mp 2305 2429 3546
intro 3547
dne 3548
mp 1104 3543 3549
intro 3550
mp 2306 3551 2429
mp 3306 2429 3552
intro 3553
gen 3554
mp 2308 2429 3555
intro 3556
dne 3557
mp 3305 2429 3558
intro 3559
gen 3560
mp 2311 2429 3561
intro 3562
dne 3563
intro 3564
intro 3565
intro 3566
gen 3567
gen 3568
gen 3569
gen 3570
gen 3571
mp 2426 3304 3572
intro 3573
imp 582 3401
= 2357 17
imp 3576 89
all 3577
imp 3578 89
= 2362 435
imp 2387 3408
imp 3581 89
imp 3582 89
imp 940 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3579 3600
imp 3601 89
imp 3575 3602
imp 3603 89
imp 582 191
imp 940 2627
imp 3606 89
imp 3607 89
imp 3580 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3579 3622
imp 3623 89
imp 3605 3624
imp 3625 89
= 112 1
imp 3626 3627
imp 3604 3628
= 736 583
imp 3630 89
all 3631
imp 3632 89
imp 3633 1471
= 1114 112
imp 3635 89
all 3636
imp 3637 89
= 1119 583
imp 1080 2501
imp 3640 89
imp 3641 89
imp 3639 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3638 3656
imp 3657 89
imp 3634 3658
imp 3659 89
imp 3633 191
imp 1080 2443
imp 3662 89
imp 3663 89
imp 3639 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3638 3678
imp 3679 89
imp 3661 3680
imp 3681 89
imp 3682 104
imp 3660 3683
all 3684
spec 1884 1 2429
spec 1883 112 3686
spec 3685 17 3687
spec 3629 5 3688
mp 2170 3689 2429
imp 2355 2138
imp 2387 2146
imp 3692 89
imp 3693 89
imp 1268 3694
imp 3695 89
imp 3696 89
imp 2363 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 2361 3711
imp 3712 89
imp 3691 3713
imp 3714 89
imp 3715 89
imp 2351 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 2492 3401
imp 1194 3408
imp 3723 89
imp 3724 89
imp 1268 3725
imp 3726 89
imp 3727 89
imp 2498 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 2497 3742
imp 3743 89
imp 3722 3744
imp 3745 89
imp 3746 89
imp 2488 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 2351 3715
imp 3752 3753
all 2697
+ 794 127
= 302 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 2531
+ 3756 1
= 3762 51
imp 3763 89
all 3764
imp 3765 89
imp 3766 191
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 2171
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 2546 2091
imp 3775 3776
all 3777
all 3778
spec 2181 127 2429
spec 3779 112 3780
spec 3755 5 3781
spec 3754 1 3782
mp 3721 3783 2429
mp 2133 3784 2429
mp 2204 3690 3785
intro 3786
mp 2170 2429 2429
intro 3788
intro 3789
mp 2172 2429 3790
intro 3791
dne 3792
mp 2170 3787 3793
intro 3794
mp 2133 2429 2429
intro 3796
intro 3797
mp 2172 2429 3798
intro 3799
dne 3800
mp 2133 3795 3801
intro 3802
mp 2173 3803 2429
mp 37 2429 3804
intro 3805
gen 3806
mp 2175 2429 3807
intro 3808
dne 3809
intro 3810
intro 3811
gen 3812
gen 3813
gen 3814
gen 3815
mp 2216 3574 3816
intro 3817
= 169 127
imp 3819 89
all 3820
imp 3821 89
imp 3822 2138
= 128 17
imp 3824 89
all 3825
imp 3826 89
= 1477 435
imp 940 2149
imp 3829 89
imp 3830 89
imp 3828 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3827 3845
imp 3846 89
imp 3823 3847
imp 3848 89
imp 2355 3401
imp 1268 3583
imp 3851 89
imp 3852 89
imp 2363 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 2361 3867
imp 3868 89
imp 3850 3869
imp 3870 89
+ 51 5
= 3872 902
imp 2123 3873
imp 2129 1471
imp 3875 89
imp 3874 3876
imp 3877 89
= 3872 1696
imp 2341 3879
imp 2347 1471
imp 3881 89
imp 3880 3882
imp 3883 89
imp 2351 104
imp 3884 3885
= 3872 2337
imp 2478 3887
imp 2484 1471
imp 3889 89
imp 3888 3890
imp 3891 89
imp 2488 104
imp 3892 3893
all 3894
= 113 2217
imp 3896 89
all 3897
imp 3898 89
= 18 2222
imp 3899 3900
= 2225 112
imp 3902 89
all 3903
imp 3904 89
imp 3905 1471
imp 3906 89
imp 3901 3907
imp 3908 89
= 25 2222
imp 3899 3910
imp 3905 191
imp 3912 89
imp 3911 3913
imp 3914 89
imp 3915 104
imp 3909 3916
all 3917
all 3918
spec 2118 902 2429
spec 3919 51 3920
spec 3895 1 3921
spec 3886 5 3922
mp 2133 3923 2429
mp 3878 3924 2429
subst 3871 1 5 3925 2429
intro 3926
mp 2170 3927 3793
intro 3928
mp 2133 3929 3801
intro 3930
mp 2173 3931 2429
mp 3849 2429 3932
intro 3933
gen 3934
mp 2175 2429 3935
intro 3936
dne 3937
intro 3938
intro 3939
gen 3940
gen 3941
gen 3942
gen 3943
mp 2182 3818 3944
intro 3945
imp 132 89
= 18 25
+ 1 112
= 3949 13
= 112 5
imp 3950 3951
all 3952
spec 46 5 2429
spec 3953 1 3954
spec 44 17 3955
= 2057 1
= 1 135
mp 2109 2429 2429
intro 3959
intro 3960
mp 2112 2429 3961
intro 3962
dne 3963
imp 2361 89
= 8 435
imp 3966 89
all 3967
imp 3968 89
imp 3965 3969
spec 206 112 2429
spec 3970 17 3971
mp 3947 3972 2429
mp 1780 3964 3973
refl 25
law 3975
subst 3958 25 112 3974 3976
mp 2104 2429 2429
intro 3978
intro 3979
mp 2107 2429 3980
intro 3981
dne 3982
mp 1780 3983 3973
subst 3957 112 25 3977 3984
mp 3948 3956 3985
mp 104 2429 3986
intro 3987
mp 2110 2429 2429
intro 3989
intro 3990
mp 2112 2429 3991
intro 3992
dne 3993
mp 132 3994 2429
subst 3400 1 0 3995 3512
mp 2105 2429 2429
intro 3997
intro 3998
mp 2107 2429 3999
intro 4000
dne 4001
mp 132 4002 2429
subst 3360 0 1 3996 4003
mp 104 2429 4004
intro 4005
mp 3947 3988 4006
intro 4007
dne 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
gen 4014
mp 2119 3946 4015
intro 4016
imp 2058 89
all 4018
imp 4019 89
= 302 18
imp 4020 4021
+ 2057 1
= 4023 51
imp 4024 89
all 4025
imp 4026 89
imp 4027 191
imp 4028 89
imp 4022 4029
imp 4030 89
imp 4031 89
all 4032
= 25 902
imp 4034 89
all 4035
imp 4036 89
= 8 2057
imp 4037 4038
= 2060 17
imp 4040 89
all 4041
imp 4042 89
imp 4043 191
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
spec 898 8 2429
spec 4050 51 4051
imp 2210 89
all 4053
imp 4054 89
imp 811 191
= 1781 435
imp 940 1858
imp 4058 89
imp 4059 89
imp 4057 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 117 4074
imp 4075 89
imp 4056 4076
imp 4077 89
imp 4078 89
all 4079
spec 2051 1 2429
spec 2050 5 4081
imp 2417 89
all 4083
imp 4084 89
spec 4083 1 2429
= 3872 2057
imp 2056 4087
imp 2064 1471
imp 4089 89
imp 4088 4090
imp 4091 89
imp 4092 4079
imp 4093 89
spec 2208 5 2429
mp 4092 2429 2429
mp 4078 4096 2429
intro 4097
mp 4094 4095 4098
intro 4099
mp 2210 4086 4100
intro 4101
mp 4085 2429 4102
intro 4103
gen 4104
mp 4080 4082 4105
intro 4106
dne 4107
mp 4055 2429 4108
intro 4109
gen 4110
mp 4033 4052 4111
intro 4112
dne 4113
gen 4114
gen 4115
mp 2102 4017 4116
intro 4117
s 369
+ 4119 1
= 4120 17
imp 4121 89
all 4122
imp 4123 89
imp 4124 191
= 25 369
imp 4126 89
all 4127
imp 4128 89
= 1043 844
= 912 1933
imp 4131 89
all 4132
imp 4133 89
+ 1938 435
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4134 4140
imp 4141 89
imp 4142 89
imp 1930 4143
imp 4144 89
imp 4145 89
imp 247 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 1745
imp 4155 89
imp 4156 89
imp 4130 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4129 4171
imp 4172 89
imp 4125 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
all 4178
imp 2051 4179
all 4180
imp 311 191
= 25 0
imp 4183 89
all 4184
imp 4185 89
= 1043 0
= 912 234
imp 4188 89
all 4189
imp 4190 89
+ 239 435
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4191 4197
imp 4198 89
imp 4199 89
imp 289 4200
imp 4201 89
imp 4202 89
imp 247 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 1745
imp 4212 89
imp 4213 89
imp 4187 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4186 4228
imp 4229 89
imp 4182 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
all 4235
ind 2051
imp 315 900
imp 216 89
all 4239
imp 4240 89
= 902 0
imp 4211 1018
imp 4243 89
imp 4244 89
imp 4242 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4241 4259
imp 4260 89
imp 4238 4261
imp 4262 89
spec 4233 0 2429
imp 315 4263
spec 1041 0 2429
spec 4265 1 4266
= 0 1
imp 4268 89
imp 4269 315
imp 97 4270
spec 210 0 2429
spec 4271 1 4272
spec 97 1 2429
mp 97 4273 4274
refl 0
law 4276
subst 191 0 1 2429 4277
mp 191 2429 4278
intro 4279
mp 4269 4275 4280
mp 315 4267 4281
mp 4263 4264 4282
intro 4283
mp 4235 2429 4284
intro 4285
imp 315 1241
imp 4211 1890
imp 4288 89
imp 4289 89
imp 4242 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4241 4304
imp 4305 89
imp 4287 4306
imp 4307 89
spec 4233 51 2429
subst 3400 1 0 2429 3512
spec 1322 0 2429
subst 4308 0 1 4310 4311
mp 4308 4309 4312
intro 4313
mp 4235 2429 4314
intro 4315
mp 192 4286 4316
intro 4317
dne 4318
gen 4319
mp 4236 4237 4320
spec 198 1 2429
mp 192 4322 2429
= 1983 112
imp 4324 89
all 4325
imp 4326 89
imp 4327 191
= 113 632
imp 4329 89
all 4330
imp 4331 89
= 1781 948
imp 2017 1858
imp 4334 89
imp 4335 89
imp 4333 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4332 4350
imp 4351 89
imp 4328 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
= 633 17
imp 4358 89
all 4359
imp 4360 89
imp 4361 191
= 25 127
imp 4363 89
all 4364
imp 4365 89
= 1043 590
imp 1806 1745
imp 4368 89
imp 4369 89
imp 4367 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4366 4384
imp 4385 89
imp 4362 4386
imp 4387 89
imp 4388 89
all 4389
= 912 17
imp 4391 89
all 4392
imp 4393 89
imp 4394 191
= 25 435
imp 4396 89
all 4397
imp 4398 89
= 1043 761
imp 1513 1745
imp 4401 89
imp 4402 89
imp 4400 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4399 4417
imp 4418 89
imp 4395 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
spec 4424 1 2429
= 1654 127
imp 4426 89
all 4427
imp 4428 89
imp 4429 191
= 128 634
imp 4431 89
all 4432
imp 4433 89
= 1477 913
imp 1548 1628
imp 4436 89
imp 4437 89
imp 1695 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4434 4455
imp 4456 89
imp 4430 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 912 369
imp 4463 89
all 4464
imp 4465 89
imp 4466 191
= 1922 761
imp 1513 1961
imp 4469 89
imp 4470 89
imp 4468 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 2618 4485
imp 4486 89
imp 4467 4487
imp 4488 89
imp 4489 89
all 4490
= 3311 17
imp 4492 89
all 4493
imp 4494 89
imp 4495 191
= 25 583
imp 4497 89
all 4498
imp 4499 89
= 1043 794
= 912 1169
imp 4502 89
all 4503
imp 4504 89
+ 1174 435
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 1165 4514
imp 4515 89
imp 4516 89
imp 247 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 1745
imp 4526 89
imp 4527 89
imp 4501 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4500 4542
imp 4543 89
imp 4496 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
spec 4549 6 2429
s 844
+ 4551 1
= 4552 435
imp 4553 89
all 4554
imp 4555 89
imp 4556 191
= 2357 844
imp 4558 89
all 4559
imp 4560 89
= 2362 1053
= 169 2733
imp 4563 89
all 4564
imp 4565 89
imp 4566 286
all 4567
all 4568
s 1167
* 4570 5
s 4571
= 912 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 435
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4569 4586
imp 4587 89
imp 4588 89
imp 247 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 2627
imp 4598 89
imp 4599 89
imp 4562 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4561 4614
imp 4615 89
imp 4557 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4429 216
imp 1548 1702
imp 4623 89
imp 4624 89
imp 1695 4625
imp 4626 89
imp 4627 89
imp 4435 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4434 4642
imp 4643 89
imp 4622 4644
imp 4645 89
spec 4619 8 2429
= 4552 5
imp 4648 89
all 4649
imp 4650 89
= 18 0
imp 4651 4652
= 8 844
imp 4654 89
all 4655
imp 4656 89
= 902 1053
* 59 2337
= 4659 17
imp 4660 89
imp 1009 4661
imp 4662 89
imp 4663 89
imp 975 4664
imp 4665 89
imp 4666 89
imp 4597 4667
imp 4668 89
imp 4669 89
imp 4658 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4657 4684
imp 4685 89
imp 4653 4686
imp 4687 89
= 1 127
refl 112
law 4690
subst 4689 112 168 2429 4691
= 912 112
imp 4693 89
all 4694
imp 4695 89
imp 4696 1471
= 113 435
imp 4698 89
all 4699
imp 4700 89
= 1781 761
imp 1513 1833
imp 4703 89
imp 4704 89
imp 4702 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4701 4719
imp 4720 89
imp 4697 4721
imp 4722 89
= 3311 127
imp 4724 89
all 4725
imp 4726 89
imp 4727 2138
= 128 583
imp 4729 89
all 4730
imp 4731 89
= 1477 794
imp 4525 2149
imp 4734 89
imp 4735 89
imp 4733 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4732 4750
imp 4751 89
imp 4728 4752
imp 4753 89
= 3311 632
imp 4755 89
all 4756
imp 4757 89
imp 4758 191
= 1588 794
imp 4525 1631
imp 4761 89
imp 4762 89
imp 4760 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 2434 4777
imp 4778 89
imp 4759 4779
imp 4780 89
= 4552 632
imp 4782 89
all 4783
imp 4784 89
imp 4785 4183
= 633 844
imp 4787 89
all 4788
imp 4789 89
= 1588 1053
+ 583 127
* 59 4792
= 4793 17
imp 4794 89
imp 1009 4795
imp 4796 89
imp 4797 89
imp 1624 4798
imp 4799 89
imp 4800 89
imp 4597 4801
imp 4802 89
imp 4803 89
imp 4791 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4790 4818
imp 4819 89
imp 4786 4820
imp 4821 89
imp 4781 4822
imp 4754 4823
= 1107 435
imp 4825 89
all 4826
imp 4827 89
imp 4828 1471
= 2357 590
imp 4830 89
all 4831
imp 4832 89
= 2362 904
imp 1157 2390
imp 4835 89
imp 4836 89
imp 4834 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4833 4851
imp 4852 89
imp 4829 4853
imp 4854 89
= 1107 634
imp 4856 89
all 4857
imp 4858 89
imp 4859 191
+ 913 112
= 4861 904
= 633 1670
imp 4863 89
all 4864
imp 4865 89
+ 1675 127
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 89
imp 1667 4875
imp 4876 89
imp 4877 89
imp 247 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 1628
imp 4887 89
imp 4888 89
imp 1157 4889
imp 4890 89
imp 4891 89
imp 4862 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 2560 4906
imp 4907 89
imp 4860 4908
imp 4909 89
s 948
+ 4911 1
= 4912 634
imp 4913 89
all 4914
imp 4915 89
imp 4916 216
= 912 948
imp 4918 89
all 4919
imp 4920 89
= 4861 1521
= 169 2918
imp 4923 89
all 4924
imp 4925 89
imp 4926 286
all 4927
all 4928
s 1130
* 4930 5
s 4931
= 912 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 435
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
imp 4945 89
imp 4929 4946
imp 4947 89
imp 4948 89
imp 247 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4886 1702
imp 4958 89
imp 4959 89
imp 4957 4960
imp 4961 89
imp 4962 89
imp 4922 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4921 4977
imp 4978 89
imp 4917 4979
imp 4980 89
imp 4910 4981
imp 4855 4982
all 4983
+ 913 1
= 4985 112
imp 4986 89
all 4987
imp 4988 89
imp 4989 1471
= 113 761
imp 4991 89
all 4992
imp 4993 89
= 1781 1045
= 912 2735
imp 4996 89
all 4997
imp 4998 89
+ 2740 435
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 2732 5008
imp 5009 89
imp 5010 89
imp 247 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 1833
imp 5020 89
imp 5021 89
imp 4995 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 4994 5036
imp 5037 89
imp 4990 5038
imp 5039 89
= 4985 369
imp 5041 89
all 5042
imp 5043 89
imp 5044 191
= 736 761
imp 5046 89
all 5047
imp 5048 89
= 1922 1045
imp 5019 1961
imp 5051 89
imp 5052 89
imp 5050 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5049 5067
imp 5068 89
imp 5045 5069
imp 5070 89
s 913
+ 5072 1
= 5073 369
imp 5074 89
all 5075
imp 5076 89
imp 5077 216
= 736 913
imp 5079 89
all 5080
imp 5081 89
= 1922 1486
= 169 3027
imp 5084 89
all 5085
imp 5086 89
imp 5087 286
all 5088
all 5089
s 2733
* 5091 5
s 5092
= 912 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 435
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5090 5107
imp 5108 89
imp 5109 89
imp 247 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 2020
imp 5119 89
imp 5120 89
imp 5083 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5082 5135
imp 5136 89
imp 5078 5137
imp 5138 89
imp 5071 5139
imp 5040 5140
all 5141
all 5142
spec 2046 127 2429
spec 5143 17 5144
spec 4984 5 5145
spec 4824 1 5146
mp 4723 5147 2429
mp 4489 5148 2429
subst 4688 168 112 4692 5149
mp 4646 4647 5150
intro 5151
mp 4621 2429 5152
intro 5153
gen 5154
mp 4491 4550 5155
intro 5156
dne 5157
mp 4462 2429 5158
intro 5159
gen 5160
mp 4390 4425 5161
intro 5162
dne 5163
mp 4357 2429 5164
intro 5165
gen 5166
mp 196 4323 5167
intro 5168
dne 5169
mp 4178 2429 5170
intro 5171
+ 270 1
= 5173 5
imp 5174 89
all 5175
imp 5176 89
imp 5177 1241
= 8 168
imp 5179 89
all 5180
imp 5181 89
= 902 634
= 169 1521
imp 5184 89
all 5185
imp 5186 89
imp 5187 286
all 5188
all 5189
* 5072 5
s 5191
= 912 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 435
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5190 5206
imp 5207 89
imp 5208 89
imp 247 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 1890
imp 5218 89
imp 5219 89
imp 5183 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5182 5234
imp 5235 89
imp 5178 5236
imp 5237 89
spec 4176 51 2429
= 4120 5
imp 5240 89
all 5241
imp 5242 89
imp 5243 1241
= 8 369
imp 5245 89
all 5246
imp 5247 89
= 902 844
imp 4154 1890
imp 5250 89
imp 5251 89
imp 5249 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5248 5266
imp 5267 89
imp 5244 5268
imp 5269 89
spec 1322 6 2429
subst 5270 0 1 4310 5271
mp 5238 5239 5272
intro 5273
mp 4178 2429 5274
intro 5275
mp 192 5172 5276
intro 5277
dne 5278
gen 5279
intro 5280
gen 5281
mp 4181 4321 5282
mp 2052 4118 5283
intro 5284
imp 1775 89
= 112 17
imp 5287 89
= 17 112
imp 5289 89
imp 3627 89
= 633 5
imp 5292 89
all 5293
imp 5294 89
imp 5291 5295
imp 706 5296
spec 210 17 2429
spec 5297 112 5298
= 912 5
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5304 3969
spec 1326 112 2429
spec 5305 17 5306
mp 5286 5307 2429
mp 1780 5299 5308
= 1 112
refl 17
law 5311
subst 5310 17 112 2429 5312
mp 5287 2429 5313
intro 5314
mp 5290 5309 5315
imp 1658 4652
imp 1624 4664
imp 5318 89
imp 5319 89
imp 1695 5320
imp 5321 89
imp 5322 89
imp 1660 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 638 5337
imp 5338 89
imp 5317 5339
imp 5340 89
imp 1582 1471
imp 1624 1554
imp 5343 89
imp 5344 89
imp 1513 5345
imp 5346 89
imp 5347 89
imp 1589 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 1587 5362
imp 5363 89
imp 5342 5364
imp 5365 89
imp 1470 2138
imp 1513 2149
imp 5368 89
imp 5369 89
imp 1478 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 1476 5384
imp 5385 89
imp 5367 5386
imp 5387 89
+ 632 5
= 5389 435
= 3311 435
imp 5391 89
all 5392
imp 5393 89
imp 5394 3401
= 2357 583
imp 5396 89
all 5397
imp 5398 89
= 2362 794
imp 4525 3583
imp 5401 89
imp 5402 89
imp 5400 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5399 5417
imp 5418 89
imp 5395 5419
imp 5420 89
= 3311 634
imp 5422 89
all 5423
imp 5424 89
imp 5425 191
= 912 583
imp 5427 89
all 5428
imp 5429 89
= 4861 794
imp 4525 4889
imp 5432 89
imp 5433 89
imp 5431 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5430 5448
imp 5449 89
imp 5426 5450
imp 5451 89
= 4552 634
imp 5453 89
all 5454
imp 5455 89
= 113 0
imp 5456 5457
= 912 844
imp 5459 89
all 5460
imp 5461 89
= 4861 1053
+ 590 127
* 59 5464
= 5465 17
imp 5466 89
imp 1009 5467
imp 5468 89
imp 5469 89
imp 4886 5470
imp 5471 89
imp 5472 89
imp 4597 5473
imp 5474 89
imp 5475 89
imp 5463 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5462 5490
imp 5491 89
imp 5458 5492
imp 5493 89
imp 5452 5494
imp 5421 5495
imp 5390 5496
+ 634 17
= 5498 583
imp 1111 1471
imp 1157 2501
imp 5501 89
imp 5502 89
imp 1120 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 1118 5517
imp 5518 89
imp 5500 5519
imp 5520 89
= 1107 844
imp 5522 89
all 5523
imp 5524 89
imp 5525 191
= 3311 590
imp 5527 89
all 5528
imp 5529 89
+ 1053 112
= 5531 904
= 633 4572
imp 5533 89
all 5534
imp 5535 89
+ 4577 127
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 4569 5545
imp 5546 89
imp 5547 89
imp 247 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 1628
imp 5557 89
imp 5558 89
imp 1157 5559
imp 5560 89
imp 5561 89
imp 5532 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5530 5576
imp 5577 89
imp 5526 5578
imp 5579 89
= 4912 844
imp 5581 89
all 5582
imp 5583 89
imp 5584 216
= 3311 948
imp 5586 89
all 5587
imp 5588 89
= 5531 1521
imp 5556 1702
imp 5591 89
imp 5592 89
imp 4957 5593
imp 5594 89
imp 5595 89
imp 5590 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5589 5610
imp 5611 89
imp 5585 5612
imp 5613 89
imp 5580 5614
imp 5521 5615
imp 5499 5616
all 5617
+ 844 17
= 5619 590
= 4985 590
imp 5621 89
all 5622
imp 5623 89
imp 5624 1471
= 2239 761
imp 5626 89
all 5627
imp 5628 89
= 2244 1045
imp 5019 2272
imp 5631 89
imp 5632 89
imp 5630 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5629 5647
imp 5648 89
imp 5625 5649
imp 5650 89
= 4985 948
imp 5652 89
all 5653
imp 5654 89
imp 5655 191
= 1107 761
imp 5657 89
all 5658
imp 5659 89
+ 1521 112
= 5661 1045
= 633 4932
imp 5663 89
all 5664
imp 5665 89
+ 4937 127
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 89
imp 4929 5675
imp 5676 89
imp 5677 89
imp 247 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 1628
imp 5687 89
imp 5688 89
imp 5019 5689
imp 5690 89
imp 5691 89
imp 5662 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5660 5706
imp 5707 89
imp 5656 5708
imp 5709 89
= 5073 948
imp 5711 89
all 5712
imp 5713 89
imp 5714 216
= 1107 913
imp 5716 89
all 5717
imp 5718 89
= 5661 1486
imp 5686 1702
imp 5721 89
imp 5722 89
imp 5118 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5719 5740
imp 5741 89
imp 5715 5742
imp 5743 89
imp 5710 5744
imp 5651 5745
imp 5620 5746
all 5747
all 5748
= 1465 761
+ 1053 1
= 5751 127
imp 5752 89
all 5753
imp 5754 89
imp 5755 1471
= 128 794
imp 5757 89
all 5758
imp 5759 89
= 1477 1166
= 912 2920
imp 5762 89
all 5763
imp 5764 89
+ 2925 435
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 2917 5774
imp 5775 89
imp 5776 89
imp 247 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 1557
imp 5786 89
imp 5787 89
imp 5761 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5760 5802
imp 5803 89
imp 5756 5804
imp 5805 89
= 5751 632
imp 5807 89
all 5808
imp 5809 89
imp 5810 191
= 633 794
imp 5812 89
all 5813
imp 5814 89
= 1588 1166
imp 5785 1631
imp 5817 89
imp 5818 89
imp 5816 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5815 5833
imp 5834 89
imp 5811 5835
imp 5836 89
+ 1931 1
= 5838 632
imp 5839 89
all 5840
imp 5841 89
imp 5842 216
= 633 1053
imp 5844 89
all 5845
imp 5846 89
= 1588 1167
= 169 3137
imp 5849 89
all 5850
imp 5851 89
imp 5852 286
all 5853
all 5854
s 2918
* 5856 5
s 5857
= 912 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 435
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 5855 5872
imp 5873 89
imp 5874 89
imp 247 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 1705
imp 5884 89
imp 5885 89
imp 5848 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5847 5900
imp 5901 89
imp 5843 5902
imp 5903 89
imp 5837 5904
imp 5806 5905
imp 5750 5906
all 5907
all 5908
all 5909
spec 1733 127 2429
spec 5910 112 5911
spec 5749 1 5912
spec 5618 17 5913
spec 5497 5 5914
mp 1918 5915 2429
mp 5388 5916 2429
mp 5366 5917 2429
mp 5341 2429 5918
intro 5919
gen 5920
mp 1920 5316 5921
intro 5922
dne 5923
mp 2041 2429 5924
intro 5925
imp 1658 191
imp 1695 1631
imp 5928 89
imp 5929 89
imp 1660 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 638 5944
imp 5945 89
imp 5927 5946
imp 5947 89
= 1 18
= 13 51
= 736 112
imp 5951 89
all 5952
imp 5953 89
imp 5954 1241
= 113 112
imp 5956 89
all 5957
imp 5958 89
= 1781 583
imp 1830 1298
imp 5961 89
imp 5962 89
imp 1080 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5959 5980
imp 5981 89
imp 5955 5982
imp 5983 89
imp 5954 1471
imp 1080 1833
imp 5986 89
imp 5987 89
imp 5960 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5959 6002
imp 6003 89
imp 5985 6004
imp 6005 89
= 633 127
imp 6007 89
all 6008
imp 6009 89
imp 6010 2138
= 128 127
imp 6012 89
all 6013
imp 6014 89
= 1477 590
imp 1806 2149
imp 6017 89
imp 6018 89
imp 6016 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6015 6033
imp 6034 89
imp 6011 6035
imp 6036 89
imp 6010 191
imp 1806 4438
imp 6039 89
imp 6040 89
imp 6016 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6015 6055
imp 6056 89
imp 6038 6057
imp 6058 89
imp 6059 3360
imp 6037 6060
= 912 435
imp 6062 89
all 6063
imp 6064 89
imp 6065 1471
= 2357 435
imp 6067 89
all 6068
imp 6069 89
= 2362 761
imp 1513 2390
imp 6072 89
imp 6073 89
imp 6071 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6070 6088
imp 6089 89
imp 6066 6090
imp 6091 89
imp 6065 191
imp 1513 2627
imp 6094 89
imp 6095 89
imp 6071 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6070 6110
imp 6111 89
imp 6093 6112
imp 6113 89
imp 6114 104
imp 6092 6115
all 6116
= 3311 112
imp 6118 89
all 6119
imp 6120 89
imp 6121 1471
= 113 583
imp 6123 89
all 6124
imp 6125 89
= 1781 794
imp 4525 1833
imp 6128 89
imp 6129 89
imp 6127 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6126 6144
imp 6145 89
imp 6122 6146
imp 6147 89
imp 6121 191
imp 4525 1858
imp 6150 89
imp 6151 89
imp 6127 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6126 6166
imp 6167 89
imp 6149 6168
imp 6169 89
imp 6170 104
imp 6148 6171
all 6172
all 6173
spec 1884 17 2429
spec 6174 17 6175
spec 6117 5 6176
spec 6061 51 6177
subst 2170 112 17 2429 2429
mp 6006 6178 6179
spec 1911 17 2429
mp 5984 6180 6181
subst 3310 5 51 6182 3396
= 302 51
imp 1652 191
imp 1582 6185
imp 4546 191
imp 4495 6187
all 6188
spec 1770 112 2429
spec 6189 168 6190
spec 6186 1 6191
= 7 632
imp 6193 89
all 6194
imp 6195 89
subst 4689 112 17 2429 4691
spec 92 168 2429
subst 6196 17 112 6197 6198
mp 1916 6192 6199
mp 1982 6200 2429
subst 3400 1 0 6201 3512
add0 51
law 6203
subst 6184 0 1 6202 6204
subst 5950 51 5 6183 6205
refl 8
law 6207
subst 5949 8 51 6206 6208
imp 6196 1241
= 1588 127
imp 1624 1298
imp 6212 89
imp 6213 89
imp 1268 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 5295 6231
imp 6232 89
imp 6210 6233
imp 6234 89
= 369 193
refl 168
law 6237
subst 6236 17 112 6197 6238
spec 1911 168 2429
subst 6235 168 369 6239 6240
subst 5948 51 8 6209 6241
mp 2041 2429 6242
intro 6243
mp 5288 5926 6244
intro 6245
dne 6246
mp 2041 2429 6247
intro 6248
= 13 0
imp 1470 191
imp 1513 4438
imp 6252 89
imp 6253 89
imp 1478 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 1476 6268
imp 6269 89
imp 6251 6270
imp 6271 89
imp 6272 191
imp 1470 6273
spec 6189 17 6190
spec 6274 5 6275
mp 1775 6276 2429
mp 1854 6277 2429
subst 3310 5 0 6278 3396
= 2 0
= 113 369
imp 6281 89
all 6282
imp 6283 89
imp 706 5303
imp 1470 6285
= 3311 5
imp 6287 89
all 6288
imp 6289 89
imp 108 6290
imp 4495 6291
all 6292
spec 125 369 2429
spec 6293 17 6294
spec 6286 168 6295
mp 1775 6296 2429
spec 102 17 2429
mp 6284 6297 6298
mp 1916 6192 6299
mp 1982 6300 2429
subst 3400 1 0 6301 3512
add0 0
law 6303
subst 6280 0 1 6302 6304
subst 6250 0 5 6279 6305
subst 5949 8 0 6306 6208
= 1654 5
imp 6308 89
all 6309
imp 6310 89
imp 6311 900
= 8 634
imp 6313 89
all 6314
imp 6315 89
= 902 913
imp 1695 1018
imp 6318 89
imp 6319 89
imp 6317 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6316 6334
imp 6335 89
imp 6312 6336
imp 6337 89
imp 6311 6338
spec 1041 369 2429
spec 6339 168 6340
= 1654 6
imp 6342 89
all 6343
imp 6344 89
imp 5303 6345
spec 175 369 2429
spec 6346 17 6347
mp 1775 6348 2429
mp 1987 6341 6349
subst 5948 0 8 6307 6350
mp 2041 2429 6351
intro 6352
mp 5286 6249 6353
intro 6354
dne 6355
intro 6356
intro 6357
gen 6358
gen 6359
gen 6360
gen 6361
mp 2047 5285 6362
intro 6363
spec 888 1 2429
= 169 17
imp 6366 89
all 6367
imp 6368 89
imp 6369 1241
= 25 17
imp 6371 89
all 6372
imp 6373 89
= 1043 435
imp 1104 1298
imp 6376 89
imp 6377 89
imp 940 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6374 6395
imp 6396 89
imp 6370 6397
imp 6398 89
* 52 51
= 6400 1
+ 5 0
= 6402 5
+ 17 0
= 6404 17
= 1293 5
imp 6406 5984
imp 1351 6407
imp 1447 6408
imp 1447 6409
imp 6405 6410
+ 112 0
= 6412 112
= 912 984
imp 6414 89
all 6415
imp 6416 89
+ 989 435
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 6425 89
imp 982 6426
imp 6427 89
imp 6428 89
imp 247 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6010 1241
imp 1548 1298
imp 6439 89
imp 6440 89
imp 1806 6441
imp 6442 89
imp 6443 89
imp 6016 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6015 6458
imp 6459 89
imp 6438 6460
imp 6461 89
imp 1294 6462
imp 1351 6463
imp 2336 6464
imp 6437 6465
imp 6413 6466
all 6467
+ 127 0
= 6469 127
imp 6065 1241
imp 2387 1298
imp 6472 89
imp 6473 89
imp 1513 6474
imp 6475 89
imp 6476 89
imp 6071 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6070 6491
imp 6492 89
imp 6471 6493
imp 6494 89
imp 1294 6495
imp 1351 6496
imp 975 6497
imp 1268 6498
imp 6470 6499
all 6500
all 6501
= 3311 583
imp 6503 89
all 6504
imp 6505 89
imp 6506 1241
= 1114 583
imp 6508 89
all 6509
imp 6510 89
= 1119 794
imp 1194 1298
imp 6513 89
imp 6514 89
imp 4525 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6511 6532
imp 6533 89
imp 6507 6534
imp 6535 89
imp 1294 6536
imp 1009 6537
imp 1104 6538
imp 940 6539
imp 6375 6540
all 6541
all 6542
all 6543
= 1107 590
imp 6545 89
all 6546
imp 6547 89
imp 6548 1112
= 2239 590
imp 6550 89
all 6551
imp 6552 89
= 2244 904
imp 2269 1200
imp 6555 89
imp 6556 89
imp 1157 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6553 6574
imp 6575 89
imp 6549 6576
imp 6577 89
imp 1106 6578
imp 1009 6579
imp 1830 6580
imp 1080 6581
imp 5960 6582
all 6583
all 6584
all 6585
all 6586
= 4985 583
imp 6588 89
all 6589
imp 6590 89
imp 6591 1112
= 1114 761
imp 6593 89
all 6594
imp 6595 89
= 1119 1045
imp 5019 1203
imp 6598 89
imp 6599 89
imp 6597 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6596 6614
imp 6615 89
imp 6592 6616
imp 6617 89
imp 1106 6618
imp 1009 6619
imp 1104 6620
imp 1806 6621
imp 4367 6622
all 6623
all 6624
all 6625
all 6626
all 6627
spec 1235 5 2429
spec 6628 5 6629
spec 6587 51 6630
spec 6544 0 6631
spec 6502 1 6632
spec 6468 1 6633
spec 6411 51 6634
add0 5
law 6636
mp 6403 6635 6637
mp 843 6638 2429
mp 843 6639 2429
mp 301 6640 2429
* 5 51
* 6642 51
= 6643 1
spec 53 1 2429
= 6643 52
refl 6400
law 6647
subst 6646 52 1 6645 6648
subst 6644 52 1 6645 6649
mp 6401 6641 6650
mp 6399 2429 6651
intro 6652
gen 6653
mp 887 6365 6654
intro 6655
dne 6656
gen 6657
mp 1912 6364 6658
intro 6659
= 736 915
imp 6661 89
all 6662
imp 6663 89
+ 920 112
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 89
imp 911 6673
imp 6674 89
imp 6675 89
imp 247 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
spec 888 127 2429
= 127 112
= 435 127
= 69 193
imp 6690 89
all 6691
= 59 0
imp 6693 89
spec 198 59 2429
= 0 59
imp 315 4269
spec 189 0 2429
spec 6697 59 6698
= 302 148
imp 6700 89
all 6701
imp 6702 89
imp 315 6703
imp 564 6704
spec 322 5 2429
spec 6705 1 6706
imp 3386 315
spec 1736 583 2429
spec 6708 5 6709
mp 1830 6710 2429
mp 311 6707 6711
= 736 950
imp 6713 89
all 6714
imp 6715 89
+ 955 112
= 17 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
imp 6724 89
imp 947 6725
imp 6726 89
imp 6727 89
imp 247 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 315
spec 1736 112 2429
spec 6737 1 6738
mp 1009 6739 2429
mp 315 6712 6740
mp 319 6699 6741
= 1 69
refl 59
law 6744
subst 6743 59 0 2429 6745
mp 6696 6742 6746
intro 6747
mp 6694 6695 6748
= 583 435
* 583 193
* 435 193
= 6751 6752
* 590 193
= 6754 6751
= 590 583
imp 6755 6756
* 761 193
= 6758 221
= 761 5
imp 6759 6760
all 6761
spec 229 583 2429
spec 6762 435 6763
spec 6757 1 6764
* 590 1
* 583 1
= 6766 6767
* 590 419
= 6769 1
* 69 583
* 435 69
* 419 590
= 6773 1
= 127 1
* 69 435
* 419 583
= 6777 1
* 17 435
* 5 6779
* 583 419
= 1 6781
= 6781 1
* 5 17
* 435 6784
* 17 112
* 583 6786
= 6787 1
* 435 17
* 5 6789
* 583 112
* 17 6791
= 6792 70
* 1 583
= 6767 6794
spec 66 435 2429
spec 6795 17 6796
refl 6790
law 6798
subst 6793 6789 6779 6797 6799
* 5 435
* 6801 17
* 17 583
* 6803 1
* 17 6767
= 6804 6805
* 148 1
* 112 59
= 6807 6808
all 6809
spec 86 5 2429
spec 6810 435 6811
spec 6806 17 6812
* 435 5
* 6814 17
* 583 17
* 6816 112
* 1 112
= 6817 6818
spec 6795 5 6796
refl 6815
law 6821
subst 6819 6814 6801 6820 6822
= 1 6817
* 6816 1
* 583 70
= 6825 6826
* 590 5
* 6828 1
* 590 59
= 6829 6830
all 6831
spec 86 435 2429
spec 6832 5 6833
spec 6827 17 6834
subst 6824 6815 6785 6835 6822
subst 6788 6815 6802 6823 6836
subst 6788 6802 6790 6813 6837
subst 6788 6790 6780 6800 6838
= 6781 6767
= 324 6818
spec 66 17 2429
spec 6841 5 6842
refl 6772
law 6844
subst 6840 69 6784 6843 6845
subst 6783 6785 6780 6839 6846
subst 6782 6772 6780 6847 6845
* 6784 435
* 6786 1
* 17 324
= 6850 6851
spec 6810 17 6811
spec 6852 435 6853
= 6777 6794
refl 6776
law 6856
subst 6855 69 6784 6843 6857
subst 6778 6849 6780 6854 6858
subst 6778 6780 6772 6848 6859
= 1 6777
= 3311 1488
imp 6862 89
all 6863
imp 6864 89
+ 1493 583
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 1485 6874
imp 6875 89
imp 6876 89
imp 247 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
= 5464 761
= 5751 761
imp 6887 89
all 6888
imp 6889 89
= 435 0
imp 6890 6891
= 2718 794
imp 6893 89
all 6894
imp 6895 89
= 2723 1166
* 59 794
= 6898 17
imp 6899 89
imp 1009 6900
imp 6901 89
imp 6902 89
imp 2760 6903
imp 6904 89
imp 6905 89
imp 5785 6906
imp 6907 89
imp 6908 89
imp 6897 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6896 6923
imp 6924 89
imp 6892 6925
imp 6926 89
+ 1521 1
= 6928 794
imp 6929 89
all 6930
imp 6931 89
= 583 0
imp 6932 6933
= 2903 904
imp 6935 89
all 6936
imp 6937 89
= 2908 1129
= 912 3029
imp 6940 89
all 6941
imp 6942 89
+ 3034 435
= 17 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 3026 6952
imp 6953 89
imp 6954 89
imp 247 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
* 59 904
= 6964 17
imp 6965 89
imp 1009 6966
imp 6967 89
imp 6968 89
imp 2945 6969
imp 6970 89
imp 6971 89
imp 6963 6972
imp 6973 89
imp 6974 89
imp 6939 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6938 6989
imp 6990 89
imp 6934 6991
imp 6992 89
+ 761 435
= 6994 794
= 1107 1169
imp 6996 89
all 6997
imp 6998 89
+ 1174 590
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
imp 7007 89
imp 1165 7008
imp 7009 89
imp 7010 89
imp 247 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
* 324 583
= 7020 127
imp 6684 7021
imp 6885 7022
imp 7019 7023
imp 6995 7024
imp 6993 7025
+ 1486 1
= 7027 904
imp 7028 89
all 7029
imp 7030 89
= 590 0
imp 7031 7032
= 3012 1045
imp 7034 89
all 7035
imp 7036 89
= 3017 1158
= 912 3139
imp 7039 89
all 7040
imp 7041 89
+ 3144 435
= 17 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7042 7048
imp 7049 89
imp 7050 89
imp 3136 7051
imp 7052 89
imp 7053 89
imp 247 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
* 59 1045
= 7063 17
imp 7064 89
imp 1009 7065
imp 7066 89
imp 7067 89
imp 3054 7068
imp 7069 89
imp 7070 89
imp 7062 7071
imp 7072 89
imp 7073 89
imp 7038 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7037 7088
imp 7089 89
imp 7033 7090
imp 7091 89
+ 794 583
= 7093 904
= 4985 1132
imp 7095 89
all 7096
imp 7097 89
+ 1137 761
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 89
imp 1128 7107
imp 7108 89
imp 7109 89
imp 247 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
= 3403 435
imp 3359 7119
imp 1194 7120
imp 7118 7121
imp 7094 7122
imp 7092 7123
all 7124
+ 1167 1
= 7126 1045
imp 7127 89
all 7128
imp 7129 89
= 761 0
imp 7130 7131
= 3122 1166
imp 7133 89
all 7134
imp 7135 89
= 3127 1121
v n20
= 169 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 286
all 7143
all 7144
s 3019
* 7146 5
s 7147
= 912 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 435
= 17 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
imp 7161 89
imp 7145 7162
imp 7163 89
imp 7164 89
imp 247 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
* 59 1166
= 7174 17
imp 7175 89
imp 1009 7176
imp 7177 89
imp 7178 89
imp 3164 7179
imp 7180 89
imp 7181 89
imp 7173 7182
imp 7183 89
imp 7184 89
imp 7137 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7136 7199
imp 7200 89
imp 7132 7201
imp 7202 89
+ 904 590
= 7204 1045
imp 3386 1196
imp 2269 7206
imp 5019 7207
imp 7205 7208
imp 7203 7209
all 7210
all 7211
+ 1130 1
= 7213 1166
imp 7214 89
all 7215
imp 7216 89
= 794 0
imp 7217 7218
+ 1166 1
= 7220 1129
imp 7221 89
all 7222
imp 7223 89
+ 1121 112
= 7225 2725
v n21
= 169 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 286
all 7232
all 7233
s 3129
* 7235 5
s 7236
= 912 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 435
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
imp 7250 89
imp 7234 7251
imp 7252 89
imp 7253 89
imp 247 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
= 633 7148
imp 7263 89
all 7264
imp 7265 89
+ 7153 127
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
imp 7274 89
imp 7145 7275
imp 7276 89
imp 7277 89
imp 247 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
* 59 1129
= 7287 17
imp 7288 89
imp 1009 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
imp 7262 7295
imp 7296 89
imp 7297 89
imp 7226 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7224 7312
imp 7313 89
imp 7219 7314
imp 7315 89
imp 1009 6899
imp 2760 7317
imp 5785 7318
imp 6897 7319
imp 7316 7320
all 7321
all 7322
all 7323
+ 2733 1
= 7325 1129
imp 7326 89
all 7327
imp 7328 89
imp 7329 1112
+ 1129 1
= 7331 1158
imp 7332 89
all 7333
imp 7334 89
+ 2725 112
= 7336 2910
v n22
= 169 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 286
all 7343
all 7344
s 7138
* 7346 5
s 7347
= 912 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 435
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
imp 7361 89
imp 7345 7362
imp 7363 89
imp 7364 89
imp 247 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
= 633 7237
imp 7374 89
all 7375
imp 7376 89
+ 7242 127
= 17 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7377 7383
imp 7384 89
imp 7385 89
imp 7234 7386
imp 7387 89
imp 7388 89
imp 247 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 1200
imp 7398 89
imp 7399 89
imp 7373 7400
imp 7401 89
imp 7402 89
imp 7337 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7335 7417
imp 7418 89
imp 7330 7419
imp 7420 89
imp 2945 1453
imp 6963 7422
imp 6939 7423
imp 7421 7424
all 7425
all 7426
all 7427
all 7428
+ 2918 1
= 7430 583
imp 7431 89
all 7432
imp 7433 89
imp 7434 1112
= 1114 1121
imp 7436 89
all 7437
imp 7438 89
= 1119 3019
v n23
= 169 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 286
all 7446
all 7447
s 7227
* 7449 5
s 7450
= 912 7451
imp 7452 89
all 7453
imp 7454 89
* 1 7451
+ 7456 435
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
imp 7464 89
imp 7448 7465
imp 7466 89
imp 7467 89
imp 247 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 1203
imp 7477 89
imp 7478 89
imp 7440 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7439 7493
imp 7494 89
imp 7435 7495
imp 7496 89
= 1043 1158
imp 7062 1454
imp 7498 7499
imp 7497 7500
all 7501
all 7502
all 7503
all 7504
all 7505
spec 1463 761 2429
spec 7506 590 7507
spec 7429 435 7508
spec 7324 127 7509
spec 7212 112 7510
spec 7125 17 7511
spec 7026 5 7512
mp 6927 7513 2429
mp 6886 7514 2429
mp 6885 7515 2429
mp 1806 7516 2429
mp 975 7517 2429
subst 6861 6776 112 7518 6857
subst 6775 6776 6772 6860 7519
imp 6890 6933
imp 2760 6969
imp 7522 89
imp 7523 89
imp 5785 7524
imp 7525 89
imp 7526 89
imp 6897 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 6896 7541
imp 7542 89
imp 7521 7543
imp 7544 89
imp 6932 7032
imp 2945 7068
imp 7547 89
imp 7548 89
imp 6963 7549
imp 7550 89
imp 7551 89
imp 6939 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 6938 7566
imp 7567 89
imp 7546 7568
imp 7569 89
* 324 590
= 7571 127
imp 6684 7572
imp 6885 7573
imp 7019 7574
imp 6995 7575
imp 7570 7576
imp 7031 7131
imp 3054 7179
imp 7579 89
imp 7580 89
imp 7062 7581
imp 7582 89
imp 7583 89
imp 7038 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7037 7598
imp 7599 89
imp 7578 7600
imp 7601 89
= 1195 435
imp 3359 7603
imp 1194 7604
imp 7118 7605
imp 7094 7606
imp 7602 7607
all 7608
imp 7130 7218
imp 3164 7292
imp 7611 89
imp 7612 89
imp 7173 7613
imp 7614 89
imp 7615 89
imp 7137 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7136 7630
imp 7631 89
imp 7610 7632
imp 7633 89
imp 3386 6899
imp 2269 7635
imp 5019 7636
imp 7205 7637
imp 7634 7638
all 7639
all 7640
= 904 0
imp 7217 7642
* 59 1158
= 7644 17
imp 7645 89
imp 1009 7646
imp 7647 89
imp 7648 89
imp 7286 7649
imp 7650 89
imp 7651 89
imp 7262 7652
imp 7653 89
imp 7654 89
imp 7226 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7224 7669
imp 7670 89
imp 7643 7671
imp 7672 89
imp 1009 6965
imp 2760 7674
imp 5785 7675
imp 6897 7676
imp 7673 7677
all 7678
all 7679
all 7680
spec 7429 583 7508
spec 7681 127 7682
spec 7641 112 7683
spec 7609 17 7684
spec 7577 5 7685
mp 7545 7686 2429
mp 6886 7687 2429
mp 6885 7688 2429
mp 1806 7689 2429
mp 975 7690 2429
subst 6774 112 6772 7520 7691
* 5 6803
= 1 6773
* 6784 583
spec 6852 583 6853
* 1 590
= 6773 7697
refl 6771
law 7699
subst 7698 69 6784 6843 7700
subst 6774 7695 7693 7696 7701
subst 7694 6771 7693 7702 7700
* 583 6784
* 590 6786
= 7705 1
* 5 6816
* 590 112
* 17 7708
= 7709 70
= 6766 7697
spec 66 583 2429
spec 7711 17 7712
refl 7707
law 7714
subst 7710 6816 6803 7713 7715
* 5 583
* 7717 17
* 17 590
* 7719 1
* 17 6766
= 7720 7721
spec 6810 583 6811
spec 7722 17 7723
* 583 5
* 7725 17
* 590 17
* 7727 112
= 7728 6818
spec 7711 5 7712
refl 7726
law 7731
subst 7729 7725 7717 7730 7732
= 1 7728
* 7727 1
* 590 70
= 7735 7736
* 761 5
* 7738 1
* 761 59
= 7739 7740
all 7741
spec 86 583 2429
spec 7742 5 7743
spec 7737 17 7744
subst 7734 7726 7704 7745 7732
subst 7706 7726 7718 7733 7746
subst 7706 7718 7707 7724 7747
subst 7706 7707 7693 7716 7748
= 6769 6766
* 583 69
refl 7751
law 7752
subst 7750 69 6784 6843 7753
subst 6770 7704 7693 7749 7754
subst 6770 7693 6771 7703 7755
subst 6770 6771 6772 7692 7756
subst 6768 69 193 2429 7757
mp 6753 6765 7758
mp 6750 2429 7759
intro 7760
gen 7761
mp 6692 6749 7762
intro 7763
dne 7764
mp 6689 2429 7765
intro 7766
gen 7767
mp 2428 2430 7768
intro 7769
dne 7770
mp 6688 2429 7771
intro 7772
gen 7773
mp 6686 6687 7774
intro 7775
dne 7776
mp 5287 2429 7777
intro 7778
gen 7779
mp 6686 6687 7780
intro 7781
dne 7782
mp 37 2429 7783
intro 7784
gen 7785
mp 1779 5308 7786
intro 7787
dne 7788
mp 104 2429 7789
intro 7790
spec 6274 1 6275
mp 1775 7792 2429
mp 1879 7793 2429
subst 3400 1 0 7794 3512
subst 3360 0 1 7795 6278
mp 104 2429 7796
intro 7797
mp 5286 7791 7798
intro 7799
dne 7800
intro 7801
intro 7802
gen 7803
gen 7804
gen 7805
gen 7806
mp 1885 6660 7807
intro 7808
mp 1742 2429 2429
intro 7810
intro 7811
mp 1765 2429 7812
intro 7813
dne 7814
mp 1741 7815 2429
intro 7816
intro 7817
gen 7818
gen 7819
gen 7820
mp 1771 7809 7821
intro 7822
imp 1378 315
all 7824
imp 1736 7825
all 7826
imp 1351 315
all 7828
ind 1736
spec 1353 1 2429
mp 1351 7831 2429
subst 3400 1 51 7832 3512
spec 306 0 2429
subst 315 51 1 7833 7834
intro 7835
gen 7836
mp 7829 7830 7837
= 169 948
imp 7839 89
all 7840
imp 7841 89
imp 7842 286
all 7843
all 7844
* 1653 5
s 7846
= 736 7847
imp 7848 89
all 7849
imp 7850 89
* 1 7847
+ 7852 112
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
imp 7860 89
imp 7845 7861
imp 7862 89
imp 7863 89
imp 247 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 5 374
imp 7873 89
imp 1009 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7872 7879
spec 1422 5 2429
spec 7880 1 7881
mp 1378 7882 2429
subst 3310 5 1413 2429 3396
= 302 369
imp 7885 89
all 7886
imp 7887 89
= 302 632
imp 7889 89
all 7890
imp 7891 89
= 302 639
imp 7893 89
all 7894
imp 7895 89
imp 315 7896
imp 7892 7897
spec 322 168 2429
spec 7898 1 7899
spec 306 17 2429
mp 7888 7900 7901
imp 1009 315
spec 7903 1 2429
mp 1412 7904 2429
mp 315 7902 7905
subst 315 1413 5 7884 7906
intro 7907
mp 1414 2429 2429
intro 7909
intro 7910
mp 1416 2429 7911
intro 7912
dne 7913
mp 1414 7908 7914
intro 7915
mp 1412 2429 2429
intro 7917
intro 7918
mp 1416 2429 7919
intro 7920
dne 7921
mp 1412 7916 7922
intro 7923
mp 1417 7924 2429
mp 311 2429 7925
intro 7926
gen 7927
mp 1419 7883 7928
intro 7929
dne 7930
intro 7931
gen 7932
intro 7933
gen 7934
mp 7827 7838 7935
mp 1737 7823 7936
intro 7937
imp 5456 4652
imp 4886 4664
imp 7940 89
imp 7941 89
imp 4597 7942
imp 7943 89
imp 7944 89
imp 5463 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 5462 7959
imp 7960 89
imp 7939 7961
imp 7962 89
= 2057 0
imp 5584 7964
* 59 2222
= 7966 17
imp 7967 89
imp 1009 7968
imp 7969 89
imp 7970 89
imp 5556 7971
imp 7972 89
imp 7973 89
imp 4957 7974
imp 7975 89
imp 7976 89
imp 5590 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 5589 7991
imp 7992 89
imp 7965 7993
imp 7994 89
imp 5714 4242
* 59 2217
= 7997 17
imp 7998 89
imp 1009 7999
imp 8000 89
imp 8001 89
imp 5686 8002
imp 8003 89
imp 8004 89
imp 5118 8005
imp 8006 89
imp 8007 89
imp 5720 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 5719 8022
imp 8023 89
imp 7996 8024
imp 8025 89
* 634 1
* 983 8027
* 8028 902
* 948 17
= 8029 8030
* 913 112
s 8032
+ 8033 1
= 8034 5192
imp 8035 89
all 8036
imp 8037 89
+ 5197 8032
= 17 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
imp 8046 89
imp 5190 8047
imp 8048 89
imp 8049 89
imp 247 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
* 1053 127
s 8059
+ 8060 1
= 8061 1933
imp 8062 89
all 8063
imp 8064 89
+ 1938 8059
= 17 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 89
imp 1930 8074
imp 8075 89
imp 8076 89
imp 247 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
* 1521 435
s 8086
+ 8087 1
= 8088 1599
imp 8089 89
all 8090
imp 8091 89
+ 1604 8086
= 17 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 8100 89
imp 1596 8101
imp 8102 89
imp 8103 89
imp 247 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
+ 844 634
= 8113 948
+ 948 844
= 8115 913
* 1486 583
s 8117
+ 8118 1
= 8119 1670
imp 8120 89
all 8121
imp 8122 89
+ 1675 8117
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 89
imp 1667 8132
imp 8133 89
imp 8134 89
imp 247 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
= 736 1933
imp 8144 89
all 8145
imp 8146 89
+ 1938 112
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
imp 1930 8156
imp 8157 89
imp 8158 89
imp 247 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
* 8030 1
* 8168 1696
= 8169 8032
= 5838 913
imp 8171 89
all 8172
imp 8173 89
= 1696 0
imp 8174 8175
= 4985 1053
imp 8177 89
all 8178
imp 8179 89
+ 1486 112
= 8181 1167
= 633 5093
imp 8183 89
all 8184
imp 8185 89
+ 5098 127
= 17 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 89
imp 5090 8195
imp 8196 89
imp 8197 89
imp 247 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
* 59 2698
= 8207 17
imp 8208 89
imp 1009 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 8214 89
imp 5883 8215
imp 8216 89
imp 8217 89
imp 8182 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8180 8232
imp 8233 89
imp 8176 8234
imp 8235 89
imp 8170 8236
imp 8167 8237
imp 8112 8238
imp 8143 8239
imp 8116 8240
+ 913 948
= 8242 1053
* 1167 590
s 8244
+ 8245 1
= 8246 4572
imp 8247 89
all 8248
imp 8249 89
+ 4577 8244
= 17 8251
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 8250 8256
imp 8257 89
imp 8258 89
imp 4569 8259
imp 8260 89
imp 8261 89
imp 247 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
= 736 1599
imp 8271 89
all 8272
imp 8273 89
+ 1604 112
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 1596 8283
imp 8284 89
imp 8285 89
imp 247 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
= 4659 8059
+ 1597 1
= 8296 1053
imp 8297 89
all 8298
imp 8299 89
= 2337 0
imp 8300 8301
= 5751 1521
imp 8303 89
all 8304
imp 8305 89
+ 1167 112
= 8307 1130
= 169 7146
imp 8309 89
all 8310
imp 8311 89
imp 8312 286
all 8313
all 8314
s 3027
* 8316 5
s 8317
= 912 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 435
= 17 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
imp 8331 89
imp 8315 8332
imp 8333 89
imp 8334 89
imp 247 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
= 633 5858
imp 8344 89
all 8345
imp 8346 89
+ 5863 127
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
imp 8355 89
imp 5855 8356
imp 8357 89
imp 8358 89
imp 247 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
* 59 2883
= 8368 17
imp 8369 89
imp 1009 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 89
imp 8343 8376
imp 8377 89
imp 8378 89
imp 8308 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8306 8393
imp 8394 89
imp 8302 8395
imp 8396 89
imp 8295 8397
imp 8294 8398
imp 4886 8399
imp 8270 8400
imp 8243 8401
all 8402
+ 1053 913
= 8404 1521
= 736 1670
imp 8406 89
all 8407
imp 8408 89
+ 1675 112
= 17 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
imp 8417 89
imp 1667 8418
imp 8419 89
imp 8420 89
imp 247 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
+ 1668 1
= 8430 1521
imp 8431 89
all 8432
imp 8433 89
= 2222 0
imp 8434 8435
= 6928 1486
imp 8437 89
all 8438
imp 8439 89
+ 1130 112
= 8441 2733
= 169 7235
imp 8443 89
all 8444
imp 8445 89
imp 8446 286
all 8447
all 8448
s 3137
* 8450 5
s 8451
= 912 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 435
= 17 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8465 89
imp 8449 8466
imp 8467 89
imp 8468 89
imp 247 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
= 633 8318
imp 8478 89
all 8479
imp 8480 89
+ 8323 127
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8481 8487
imp 8488 89
imp 8489 89
imp 8315 8490
imp 8491 89
imp 8492 89
imp 247 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
* 59 2992
= 8502 17
imp 8503 89
imp 1009 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 8509 89
imp 8477 8510
imp 8511 89
imp 8512 89
imp 8442 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8440 8527
imp 8528 89
imp 8436 8529
imp 8530 89
imp 7967 8531
imp 8429 8532
imp 5556 8533
imp 4957 8534
imp 8405 8535
all 8536
all 8537
+ 4570 1
= 8539 1486
imp 8540 89
all 8541
imp 8542 89
= 2217 0
imp 8543 8544
= 7027 1167
imp 8546 89
all 8547
imp 8548 89
+ 2733 112
= 8550 2918
= 169 7346
imp 8552 89
all 8553
imp 8554 89
imp 8555 286
all 8556
all 8557
s 7146
* 8559 5
s 8560
= 912 8561
imp 8562 89
all 8563
imp 8564 89
* 1 8561
+ 8566 435
= 17 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
imp 8574 89
imp 8558 8575
imp 8576 89
imp 8577 89
imp 247 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
= 633 8452
imp 8587 89
all 8588
imp 8589 89
+ 8457 127
= 17 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8590 8596
imp 8597 89
imp 8598 89
imp 8449 8599
imp 8600 89
imp 8601 89
imp 247 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
* 59 3102
= 8611 17
imp 8612 89
imp 1009 8613
imp 8614 89
imp 8615 89
imp 8610 8616
imp 8617 89
imp 8618 89
imp 8586 8619
imp 8620 89
imp 8621 89
imp 8551 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8549 8636
imp 8637 89
imp 8545 8638
imp 8639 89
imp 7998 8640
imp 1009 8641
imp 5686 8642
imp 5118 8643
imp 5720 8644
all 8645
all 8646
all 8647
+ 4930 1
= 8649 1167
imp 8650 89
all 8651
imp 8652 89
imp 8653 1112
= 7126 1130
imp 8655 89
all 8656
imp 8657 89
+ 2918 112
= 8659 3027
= 169 7449
imp 8661 89
all 8662
imp 8663 89
imp 8664 286
all 8665
all 8666
s 7235
* 8668 5
s 8669
= 912 8670
imp 8671 89
all 8672
imp 8673 89
* 1 8670
+ 8675 435
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8674 8681
imp 8682 89
imp 8683 89
imp 8667 8684
imp 8685 89
imp 8686 89
imp 247 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
= 633 8561
imp 8696 89
all 8697
imp 8698 89
+ 8566 127
= 17 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
imp 8707 89
imp 8558 8708
imp 8709 89
imp 8710 89
imp 247 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 1200
imp 8720 89
imp 8721 89
imp 8695 8722
imp 8723 89
imp 8724 89
imp 8660 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8658 8739
imp 8740 89
imp 8654 8741
imp 8742 89
imp 1106 8743
imp 1009 8744
imp 8206 8745
imp 5883 8746
imp 8182 8747
all 8748
all 8749
all 8750
all 8751
= 1043 1130
+ 5091 1
= 8754 583
imp 8755 89
all 8756
imp 8757 89
imp 8758 1112
= 1114 2733
imp 8760 89
all 8761
imp 8762 89
= 1119 3137
s 7338
= 169 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 286
all 8770
all 8771
s 7346
* 8773 5
s 8774
= 912 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 435
= 17 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
imp 8788 89
imp 8772 8789
imp 8790 89
imp 8791 89
imp 247 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 1203
imp 8801 89
imp 8802 89
imp 8764 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8763 8817
imp 8818 89
imp 8759 8819
imp 8820 89
imp 1106 8821
imp 1009 8822
imp 1104 8823
imp 8343 8824
imp 8753 8825
all 8826
all 8827
all 8828
all 8829
all 8830
spec 1235 948 2429
spec 8831 844 8832
spec 8752 902 8833
spec 8648 634 8834
spec 8538 8030 8835
spec 8403 983 8836
spec 8241 8027 8837
= 8115 1
+ 844 435
s 8840
+ 948 583
s 8842
= 8843 193
refl 8841
law 8845
subst 8844 8840 590 2429 8846
+ 435 583
+ 51 8848
+ 51 8849
= 1 8843
= 8843 1
+ 8849 51
+ 583 590
+ 51 8854
+ 8855 51
= 8856 1
+ 8848 51
+ 51 8858
+ 8854 51
+ 51 8860
= 8861 302
= 8860 1
+ 51 583
+ 435 8864
+ 583 302
+ 51 1114
= 8866 8867
+ 590 8
+ 5 2239
= 8869 8870
all 8871
spec 34 435 2429
spec 8872 51 8873
spec 8868 583 8874
+ 583 51
+ 435 8876
+ 590 51
+ 583 8878
= 8879 1114
+ 1 590
= 2239 8881
spec 15 583 2429
spec 8882 51 8883
refl 8877
law 8885
subst 8880 8876 8864 8884 8886
+ 8854 1
+ 583 2239
= 8888 8889
+ 590 5
+ 8891 1
= 8892 8869
all 8893
spec 23 435 2429
spec 8894 583 8895
spec 8890 51 8896
subst 8863 8877 8865 8887 8897
subst 8863 8865 8849 8875 8898
refl 8859
law 8900
subst 8862 8858 8849 8899 8901
+ 8855 1
+ 51 8888
= 8903 8904
+ 3872 1
+ 51 8
= 8906 8907
all 8908
spec 23 51 2429
spec 8909 8848 8910
spec 8905 51 8911
subst 8857 8859 8850 8902 8912
s 8849
= 1 8856
+ 8849 0
s 8916
+ 8855 0
s 8918
= 8919 193
add0 8849
law 8921
refl 8917
law 8923
subst 8920 8916 8849 8922 8924
addS 8849 0
law 8926
subst 8857 8917 8914 8925 8927
refl 8853
law 8929
subst 8915 8853 8914 8928 8930
= 8842 1
+ 8864 435
+ 51 590
+ 8934 583
= 8935 1
+ 51 2337
+ 51 2222
= 8938 302
spec 8882 435 8883
refl 8937
law 8941
subst 8939 2337 8848 8940 8942
+ 8934 1
+ 51 2239
= 8944 8945
spec 8909 583 8910
spec 8946 435 8947
subst 8936 8937 8849 8943 8948
+ 1 583
= 8842 8950
= 948 1
= 1 8878
= 8878 1
+ 583 0
s 8955
+ 590 0
s 8957
= 8958 193
add0 583
law 8960
refl 8956
law 8962
subst 8959 8955 583 8961 8963
addS 583 0
law 8965
subst 8954 8956 844 8964 8966
refl 8876
law 8968
subst 8953 8876 844 8967 8969
subst 8952 8876 8864 8884 8970
refl 8840
law 8972
subst 8951 844 8864 8971 8973
subst 8932 8933 8849 8949 8974
subst 8844 8840 8849 8975 8846
subst 8852 8914 8853 8931 8976
subst 8852 8853 8850 8913 8977
subst 8851 8841 8850 8978 8846
+ 51 435
+ 8864 8980
+ 8934 8864
= 8982 1
+ 583 8980
+ 51 8984
+ 590 8864
+ 51 8986
= 8987 302
= 8986 1
+ 590 302
= 8990 8945
+ 761 8
+ 5 2718
= 8992 8993
all 8994
spec 34 583 2429
spec 8995 51 8996
spec 8991 435 8997
subst 8989 8937 8849 8943 8998
refl 8985
law 9000
subst 8988 8984 8849 8999 9001
spec 8946 8980 8947
subst 8983 8985 8850 9002 9003
+ 8864 634
+ 8934 844
= 9006 8944
= 844 1
+ 435 51
= 1114 8950
spec 15 435 2429
spec 9010 51 9011
= 1 8876
= 8876 1
+ 435 0
s 9015
= 8956 193
add0 435
law 9018
refl 9016
law 9020
subst 9017 9015 435 9019 9021
addS 435 0
law 9023
subst 9014 9016 634 9022 9024
refl 9009
law 9026
subst 9013 9009 634 9025 9027
subst 9008 9009 8980 9012 9028
refl 9005
law 9030
subst 9007 634 8980 9029 9031
+ 1 844
= 8115 9033
refl 8113
law 9035
subst 9034 844 8864 8971 9036
subst 8839 9005 8981 9032 9037
subst 8839 8981 8850 9004 9038
subst 8839 8850 8841 8979 9039
subst 8839 8841 948 8847 9040
mp 8114 8838 9041
= 736 1488
imp 9043 89
all 9044
imp 9045 89
+ 1493 112
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
imp 9054 89
imp 1485 9055
imp 9056 89
imp 9057 89
imp 247 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
* 1486 112
s 9067
+ 9068 1
= 9069 1670
imp 9070 89
all 9071
imp 9072 89
+ 1675 9067
= 17 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9073 9079
imp 9080 89
imp 9081 89
imp 1667 9082
imp 9083 89
imp 9084 89
imp 247 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9066 9093
spec 884 590 2429
spec 9094 17 9095
mp 1806 9096 2429
mp 8112 9042 9097
* 1521 112
s 9099
+ 9100 1
= 9101 1599
imp 9102 89
all 9103
imp 9104 89
+ 1604 9099
= 17 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 89
imp 1596 9114
imp 9115 89
imp 9116 89
imp 247 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 3386 9125
spec 884 583 2429
spec 9126 5 9127
mp 1830 9128 2429
mp 8085 9098 9129
* 1053 112
s 9131
+ 9132 1
= 9133 1933
imp 9134 89
all 9135
imp 9136 89
+ 1938 9131
= 17 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9137 9143
imp 9144 89
imp 9145 89
imp 1930 9146
imp 9147 89
imp 9148 89
imp 247 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 3359 9157
spec 884 435 2429
spec 9158 1 9159
mp 6684 9160 2429
mp 8058 9130 9161
* 8030 983
* 9163 1696
= 9164 1
* 5 8027
* 9166 127
* 844 9167
* 983 1
* 9169 112
* 634 9170
+ 9168 9171
* 17 983
* 9173 435
* 948 9174
* 8030 5
* 9176 127
* 844 9177
+ 9175 9178
= 9179 1
* 844 17
* 634 17
+ 9181 9182
* 948 112
* 844 112
+ 9184 9185
* 193 112
= 9186 9187
= 1 761
= 1 8842
subst 9190 8840 590 2429 8973
refl 590
law 9192
subst 9189 590 8840 9191 9193
= 9186 1
+ 6779 6803
+ 17 9196
+ 17 9197
* 8841 17
* 8843 112
= 1 9200
= 9200 1
* 8850 17
+ 51 8855
* 9204 112
= 9205 1
* 51 17
* 8849 17
+ 9207 9208
* 51 112
* 8855 112
+ 9210 9211
= 9212 1
+ 17 9208
+ 112 9211
= 9215 113
= 9211 1
* 8848 17
+ 9207 9218
* 8854 112
+ 9210 9220
= 9221 1
+ 17 9218
+ 112 9220
= 9224 113
= 9220 1
+ 6789 6816
+ 6791 7708
= 9228 1
+ 6779 6816
* 112 583
+ 9231 7708
+ 9231 1
= 9232 9233
refl 9230
law 9235
subst 9234 6816 6803 7713 9236
+ 1 7708
= 9228 9238
refl 9227
law 9240
subst 9239 6789 6779 6797 9241
subst 9229 9230 9196 9237 9242
* 8854 1
+ 6767 6766
= 9244 9245
* 8891 1
+ 6766 59
= 9247 9248
all 9249
spec 80 435 2429
spec 9250 583 9251
spec 9246 17 9252
subst 9226 9227 9196 9243 9253
refl 9223
law 9255
subst 9225 9218 9196 9254 9256
+ 1 9220
= 9221 9258
spec 56 17 2429
refl 9219
law 9261
subst 9259 9207 17 9260 9262
subst 9222 9223 9197 9257 9263
* 8855 1
+ 55 9244
= 9265 9266
* 3872 1
+ 55 59
= 9268 9269
all 9270
spec 80 51 2429
spec 9271 8848 9272
spec 9267 17 9273
subst 9217 9219 9197 9264 9274
refl 9214
law 9276
subst 9216 9208 9197 9275 9277
+ 1 9211
= 9212 9279
refl 9209
law 9281
subst 9280 9207 17 9260 9282
subst 9213 9214 9198 9278 9283
* 9204 1
+ 55 9265
= 9285 9286
spec 9271 8849 9272
spec 9287 17 9288
subst 9206 9209 9198 9284 9289
= 9200 6818
refl 9199
law 9292
subst 9291 8841 8850 8978 9293
subst 9202 9203 9198 9290 9294
subst 9201 9199 9198 9295 9293
+ 17 6803
+ 17 6779
+ 9297 9298
* 112 590
+ 112 9300
+ 112 9231
+ 9301 9302
= 9303 1
+ 6803 9298
+ 17 9305
+ 9300 9302
+ 112 9307
= 9308 113
= 9307 1
+ 6803 6779
+ 17 9311
+ 9300 9231
+ 112 9313
= 9314 113
+ 9300 1
+ 1 9300
= 9316 9317
spec 15 6803 2429
spec 9318 6779 9319
refl 9312
law 9321
subst 9315 9311 9196 9320 9322
+ 9300 113
+ 112 9316
= 9324 9325
* 127 761
+ 9327 8
+ 9327 1
+ 5 9329
= 9328 9330
all 9331
spec 34 6803 2429
spec 9332 17 9333
spec 9326 6779 9334
subst 9310 9312 9197 9323 9335
refl 9306
law 9337
subst 9309 9305 9197 9336 9338
+ 9301 1
= 9340 9325
+ 127 5
+ 9342 1
+ 127 8
= 9343 9344
all 9345
spec 23 17 2429
spec 9346 6803 9347
spec 9341 9298 9348
subst 9304 9306 9198 9339 9349
+ 9297 9182
+ 9301 9185
= 9352 9340
= 9185 1
* 8980 17
* 8864 112
= 9356 1
+ 9207 6789
+ 9210 6791
= 9359 1
+ 17 6789
+ 112 6791
= 9362 113
refl 9361
law 9364
subst 9363 6789 6779 6797 9365
+ 1 6791
= 9359 9367
refl 9358
law 9369
subst 9368 9207 17 9260 9370
subst 9360 9361 9298 9366 9371
* 8864 1
+ 55 6767
= 9373 9374
spec 9271 435 9272
spec 9375 17 9376
subst 9357 9358 9298 9372 9377
= 9185 6818
refl 9182
law 9380
subst 9379 634 8980 9029 9381
subst 9354 9355 9298 9378 9382
refl 9351
law 9384
subst 9353 9182 9298 9383 9385
+ 1 9185
= 9186 9387
= 9184 1
* 8864 17
* 8934 112
= 9391 1
+ 9207 6816
+ 9210 7708
= 9394 1
+ 17 6816
+ 112 7708
= 9397 113
refl 9396
law 9399
subst 9398 6816 6803 7713 9400
= 9394 9238
refl 9393
law 9403
subst 9402 9207 17 9260 9404
subst 9395 9396 9297 9401 9405
* 8934 1
+ 55 6766
= 9407 9408
spec 9271 583 9272
spec 9409 17 9410
subst 9392 9393 9297 9406 9411
= 9184 6818
refl 9181
law 9414
subst 9413 844 8864 8971 9415
subst 9389 9390 9297 9412 9416
refl 9183
law 9418
subst 9388 9181 9297 9417 9419
subst 9195 9351 9299 9386 9420
subst 9195 9299 9198 9350 9421
subst 9195 9198 9199 9296 9422
subst 9188 8840 590 9194 9423
* 948 1
+ 9425 9178
= 9426 9186
= 1 9174
+ 583 634
= 9429 590
imp 5624 1112
imp 5019 6557
imp 9432 89
imp 9433 89
imp 5630 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 5629 9448
imp 9449 89
imp 9431 9450
imp 9451 89
+ 590 844
= 9453 761
* 70 435
= 9455 112
imp 8167 9456
imp 1806 9457
imp 6885 9458
imp 9454 9459
imp 6927 9460
+ 761 948
= 9462 794
= 2141 127
imp 8294 9464
imp 2387 9465
imp 7019 9466
imp 9463 9467
imp 6993 9468
all 9469
+ 794 913
= 9471 904
imp 8429 3404
imp 1194 9473
imp 1157 9474
imp 9472 9475
imp 7092 9476
all 9477
all 9478
imp 1009 1196
imp 2269 9480
imp 5019 9481
imp 5630 9482
imp 7203 9483
all 9484
all 9485
all 9486
imp 7217 1112
imp 7286 1200
imp 9489 89
imp 9490 89
imp 7262 9491
imp 9492 89
imp 9493 89
imp 7226 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 7224 9508
imp 9509 89
imp 9488 9510
imp 9511 89
imp 2760 1453
imp 5785 9513
imp 6897 9514
imp 9512 9515
all 9516
all 9517
all 9518
all 9519
= 7325 583
imp 9521 89
all 9522
imp 9523 89
imp 9524 1112
= 1114 1158
imp 9526 89
all 9527
imp 9528 89
= 1119 2910
imp 7373 1203
imp 9531 89
imp 9532 89
imp 9530 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9529 9547
imp 9548 89
imp 9525 9549
imp 9550 89
= 1043 1129
imp 6963 1454
imp 9552 9553
imp 9551 9554
all 9555
all 9556
all 9557
all 9558
all 9559
spec 1463 590 2429
spec 9560 583 9561
spec 9520 127 9562
spec 9487 634 9563
spec 9479 17 9564
spec 9470 5 9565
spec 9461 8027 9566
mp 9452 9567 2429
= 9453 1
subst 9190 8840 8849 8975 8973
= 9453 2239
refl 9429
law 9572
subst 9571 634 8980 9029 9573
subst 9569 8984 8849 8999 9574
subst 9569 8849 8840 9570 9575
subst 9569 8840 590 2429 9576
mp 9430 9568 9577
mp 1806 9578 2429
mp 1830 9579 2429
mp 8058 9580 9161
refl 9167
law 9582
subst 9428 9167 17 9581 9583
* 844 1
+ 9184 9585
= 9586 9186
= 1 9177
= 8840 590
imp 5655 3401
imp 5686 3408
imp 9591 89
imp 9592 89
imp 5019 9593
imp 9594 89
imp 9595 89
imp 5662 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 5660 9610
imp 9611 89
imp 9590 9612
imp 9613 89
= 5751 913
imp 9615 89
all 9616
imp 9617 89
imp 9618 1112
= 4985 794
imp 9620 89
all 9621
imp 9622 89
= 8181 1166
imp 8206 1200
imp 9625 89
imp 9626 89
imp 5785 9627
imp 9628 89
imp 9629 89
imp 9624 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9623 9644
imp 9645 89
imp 9619 9646
imp 9647 89
= 8842 761
* 8168 127
= 9650 112
imp 3359 9651
imp 8112 9652
imp 6885 9653
imp 9649 9654
imp 9648 9655
= 6928 1053
imp 9657 89
all 9658
imp 9659 89
imp 9660 6891
= 5751 904
imp 9662 89
all 9663
imp 9664 89
= 8307 1129
imp 8367 6903
imp 9667 89
imp 9668 89
imp 6963 9669
imp 9670 89
imp 9671 89
imp 9666 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9665 9686
imp 9687 89
imp 9661 9688
imp 9689 89
+ 913 590
= 9691 794
= 1549 127
imp 3386 9693
imp 4886 9694
imp 7019 9695
imp 9692 9696
imp 9690 9697
all 9698
= 7027 1521
imp 9700 89
all 9701
imp 9702 89
imp 9703 6933
= 6928 1045
imp 9705 89
all 9706
imp 9707 89
= 8441 1158
imp 8501 6969
imp 9710 89
imp 9711 89
imp 7062 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9708 9729
imp 9730 89
imp 9704 9731
imp 9732 89
+ 1053 761
= 9734 904
imp 9066 2142
imp 5556 9736
imp 1157 9737
imp 9735 9738
imp 9733 9739
all 9740
all 9741
= 7126 1486
imp 9743 89
all 9744
imp 9745 89
imp 9746 7032
= 7027 1166
imp 9748 89
all 9749
imp 9750 89
= 8550 1121
imp 8610 7068
imp 9753 89
imp 9754 89
imp 7173 9755
imp 9756 89
imp 9757 89
imp 9752 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9751 9772
imp 9773 89
imp 9747 9774
imp 9775 89
imp 1009 3404
imp 5686 9777
imp 5019 9778
imp 5662 9779
imp 9776 9780
all 9781
all 9782
all 9783
= 7213 1167
imp 9785 89
all 9786
imp 9787 89
imp 9788 1112
= 7126 1129
imp 9790 89
all 9791
imp 9792 89
= 8659 2725
imp 7262 8722
imp 9795 89
imp 9796 89
imp 9794 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9793 9811
imp 9812 89
imp 9789 9813
imp 9814 89
imp 8206 1453
imp 5785 9816
imp 9624 9817
imp 9815 9818
all 9819
all 9820
all 9821
all 9822
spec 9560 844 9561
spec 9823 112 9824
spec 9784 435 9825
spec 9742 17 9826
spec 9699 983 9827
spec 9656 1 9828
mp 9614 9829 2429
mp 9589 9830 2429
mp 1806 9831 2429
mp 8085 9832 9129
mp 6684 9833 2429
refl 9170
law 9835
subst 9588 9170 17 9834 9836
subst 9587 17 9170 9837 9419
subst 9427 17 9167 9584 9838
subst 9180 9183 8030 9424 9839
* 5 112
* 1 9841
* 112 435
* 5 9843
* 1 9844
* 435 583
* 112 9846
* 5 9847
* 1 9848
* 5 9231
* 1 9850
* 5 127
* 1 9852
* 127 435
* 5 9854
* 1 9855
* 127 9846
* 5 9857
* 1 9858
* 127 583
* 5 9860
* 1 9861
+ 9859 9862
+ 9856 9863
+ 9853 9864
+ 9851 9865
+ 9849 9866
+ 9845 9867
+ 9842 9868
= 1 9179
+ 9849 9851
+ 9845 9871
+ 9842 9872
+ 9865 9873
* 17 9846
* 5 9875
* 583 590
* 435 9877
* 17 9878
* 5 9879
* 435 590
* 17 9881
* 5 9882
+ 9880 9883
+ 9876 9884
+ 6780 9885
* 17 127
* 5 9887
* 17 9860
* 5 9889
* 127 9877
* 17 9891
* 5 9892
* 127 590
* 17 9894
* 5 9895
+ 9893 9896
+ 9890 9897
+ 9888 9898
+ 9886 9899
= 9900 1
+ 9851 9864
+ 9849 9902
+ 9845 9903
+ 9842 9904
+ 9853 9905
+ 9896 9885
+ 9893 9907
+ 9890 9908
+ 9888 9909
+ 6780 9910
= 9911 1
+ 9853 9904
+ 9842 9913
+ 6780 9909
+ 9888 9915
+ 9888 1
= 9916 9917
= 9915 1
+ 9853 9903
+ 9845 9920
+ 6780 9908
+ 9890 9922
+ 9890 1
= 9923 9924
= 9922 1
+ 9853 9902
+ 9849 9927
+ 6780 9907
+ 9893 9929
+ 9893 1
= 9930 9931
+ 9896 1
+ 6780 9933
+ 6780 1
+ 9896 9935
= 9934 9936
* 17 9231
+ 9938 8
+ 9938 1
+ 5 9940
= 9939 9941
all 9942
spec 34 9853 2429
spec 9943 9851 9944
spec 9937 9864 9945
refl 9928
law 9947
subst 9932 9927 9866 9946 9948
+ 6780 9931
+ 9893 9935
= 9950 9951
spec 9943 9849 9944
spec 9952 9902 9953
subst 9926 9928 9867 9949 9954
refl 9921
law 9956
subst 9925 9920 9867 9955 9957
+ 6780 9924
+ 9890 9935
= 9959 9960
spec 9943 9845 9944
spec 9961 9903 9962
subst 9919 9921 9868 9958 9963
refl 9914
law 9965
subst 9918 9913 9868 9964 9966
+ 6780 9917
+ 9888 9935
= 9968 9969
spec 9943 9842 9944
spec 9970 9904 9971
subst 9912 9914 9869 9967 9972
+ 9864 9873
+ 9853 9974
+ 9885 9899
+ 6780 9976
= 9977 9935
= 9976 1
+ 9851 9863
+ 9849 9980
+ 9845 9981
+ 9842 9982
+ 9856 9983
+ 9896 9884
+ 9893 9985
+ 9890 9986
+ 9888 9987
+ 9876 9988
= 9989 1
+ 9856 9982
+ 9842 9991
+ 9876 9987
+ 9888 9993
= 9994 9917
= 9993 1
+ 9856 9981
+ 9845 9997
+ 9876 9986
+ 9890 9999
= 10000 9924
= 9999 1
+ 9856 9980
+ 9849 10003
+ 9876 9985
+ 9893 10005
= 10006 9931
+ 9876 9933
+ 9876 1
+ 9896 10009
= 10008 10010
* 112 9877
* 17 10012
+ 10013 8
+ 10013 1
+ 5 10015
= 10014 10016
all 10017
spec 34 9856 2429
spec 10018 9851 10019
spec 10011 9863 10020
refl 10004
law 10022
subst 10007 10003 9902 10021 10023
+ 9876 9931
+ 9893 10009
= 10025 10026
spec 10018 9849 10019
spec 10027 9980 10028
subst 10002 10004 9903 10024 10029
refl 9998
law 10031
subst 10001 9997 9903 10030 10032
+ 9876 9924
+ 9890 10009
= 10034 10035
spec 10018 9845 10019
spec 10036 9981 10037
subst 9996 9998 9904 10033 10038
refl 9992
law 10040
subst 9995 9991 9904 10039 10041
+ 9876 9917
+ 9888 10009
= 10043 10044
spec 10018 9842 10019
spec 10045 9982 10046
subst 9990 9992 9905 10042 10047
+ 9863 9873
+ 9856 10049
+ 9884 9899
+ 9876 10051
= 10052 10009
= 10051 1
+ 9851 9862
+ 9849 10055
+ 9845 10056
+ 9842 10057
+ 9859 10058
+ 9896 9883
+ 9893 10060
+ 9890 10061
+ 9888 10062
+ 9880 10063
= 10064 1
+ 9859 10057
+ 9842 10066
+ 9880 10062
+ 9888 10068
= 10069 9917
= 10068 1
+ 9859 10056
+ 9845 10072
+ 9880 10061
+ 9890 10074
= 10075 9924
= 10074 1
+ 9859 10055
+ 9849 10078
+ 9880 10060
+ 9893 10080
= 10081 9931
+ 9880 9933
+ 9880 1
+ 9896 10084
= 10083 10085
* 590 761
* 583 10087
* 112 10088
* 17 10089
+ 10090 8
+ 10090 1
+ 5 10092
= 10091 10093
all 10094
spec 34 9859 2429
spec 10095 9851 10096
spec 10086 9862 10097
refl 10079
law 10099
subst 10082 10078 9980 10098 10100
+ 9880 9931
+ 9893 10084
= 10102 10103
spec 10095 9849 10096
spec 10104 10055 10105
subst 10077 10079 9981 10101 10106
refl 10073
law 10108
subst 10076 10072 9981 10107 10109
+ 9880 9924
+ 9890 10084
= 10111 10112
spec 10095 9845 10096
spec 10113 10056 10114
subst 10071 10073 9982 10110 10115
refl 10067
law 10117
subst 10070 10066 9982 10116 10118
+ 9880 9917
+ 9888 10084
= 10120 10121
spec 10095 9842 10096
spec 10122 10057 10123
subst 10065 10067 9983 10119 10124
+ 9862 9873
+ 9859 10126
+ 9883 9899
+ 9880 10128
= 10129 10084
= 10128 1
+ 9862 9872
+ 9842 10132
+ 9883 9898
+ 9888 10134
= 10135 9917
= 10134 1
+ 9862 9871
+ 9845 10138
+ 9883 9897
+ 9890 10140
= 10141 9924
= 10140 1
+ 9862 9851
+ 9849 10144
+ 9883 9896
+ 9893 10146
= 10147 9931
+ 9883 1
+ 1 9883
= 10149 10150
spec 15 9862 2429
spec 10151 9851 10152
refl 10145
law 10154
subst 10148 10144 10055 10153 10155
+ 9883 9931
+ 9893 10149
= 10157 10158
* 583 761
* 112 10160
* 17 10161
+ 10162 8
+ 10162 1
+ 5 10164
= 10163 10165
all 10166
spec 34 9862 2429
spec 10167 9849 10168
spec 10159 9851 10169
subst 10143 10145 10056 10156 10170
refl 10139
law 10172
subst 10142 10138 10056 10171 10173
+ 9883 9924
+ 9890 10149
= 10175 10176
spec 10167 9845 10168
spec 10177 9871 10178
subst 10137 10139 10057 10174 10179
refl 10133
law 10181
subst 10136 10132 10057 10180 10182
+ 9883 9917
+ 9888 10149
= 10184 10185
spec 10167 9842 10168
spec 10186 9872 10187
subst 10131 10133 10058 10183 10188
refl 10127
law 10190
subst 10130 10126 10058 10189 10191
+ 9884 1
+ 9880 10149
= 10193 10194
+ 10090 5
+ 10196 1
= 10197 10091
all 10198
spec 23 9859 2429
spec 10199 9862 10200
spec 10195 9873 10201
subst 10054 10127 10059 10192 10202
subst 10054 10059 9983 10125 10203
refl 10050
law 10205
subst 10053 10049 9983 10204 10206
+ 9885 1
+ 9876 10193
= 10208 10209
+ 10013 5
+ 10211 1
= 10212 10014
all 10213
spec 23 9856 2429
spec 10214 9863 10215
spec 10210 9873 10216
subst 9979 10050 9984 10207 10217
subst 9979 9984 9905 10048 10218
refl 9975
law 10220
subst 9978 9974 9905 10219 10221
+ 9886 1
+ 6780 10208
= 10223 10224
+ 9938 5
+ 10226 1
= 10227 9939
all 10228
spec 23 9853 2429
spec 10229 9864 10230
spec 10225 9873 10231
subst 9901 9975 9906 10222 10232
subst 9901 9906 9869 9973 10233
+ 9865 9171
+ 9886 9178
= 10236 10223
= 9178 1
+ 9842 9851
* 8980 10239
+ 9888 9896
* 8864 10241
= 10242 1
+ 9845 9849
+ 10239 10244
+ 9890 9893
+ 10241 10246
= 10247 1
+ 9851 10244
+ 9842 10249
+ 9896 10246
+ 9888 10251
= 10252 9917
= 10251 1
+ 9851 9849
+ 9845 10255
+ 9896 9893
+ 9890 10257
= 10258 9924
+ 1 9896
= 9933 10260
spec 15 9851 2429
spec 10261 9849 10262
refl 10256
law 10264
subst 10259 10255 9871 10263 10265
+ 9896 9924
+ 9890 9933
= 10267 10268
* 435 761
* 112 10270
* 17 10271
+ 10272 8
+ 10272 1
+ 5 10274
= 10273 10275
all 10276
spec 34 9851 2429
spec 10277 9845 10278
spec 10269 9849 10279
subst 10254 10256 9872 10266 10280
refl 10250
law 10282
subst 10253 10249 9872 10281 10283
+ 10241 1
+ 9888 9933
= 10285 10286
* 17 9843
+ 10288 5
+ 10289 1
+ 10288 8
= 10290 10291
all 10292
spec 23 9842 2429
spec 10293 9851 10294
spec 10287 10244 10295
subst 10248 10250 9873 10284 10296
* 51 10239
* 435 10239
+ 10298 10299
* 51 10241
* 583 10241
+ 10301 10302
= 10303 1
+ 10239 10299
+ 10241 10302
= 10306 10285
= 10302 1
* 435 9842
* 435 9851
+ 10309 10310
* 583 9888
* 583 9896
+ 10312 10313
= 10314 1
+ 9845 10310
+ 9890 10313
= 10317 9924
= 10313 1
* 435 9850
* 1 10320
* 583 9895
* 5 10322
= 10323 59
= 10322 1
* 435 9231
* 5 10326
* 583 9894
* 17 10328
= 10329 70
= 10328 1
* 9843 583
* 9860 1
* 127 6767
= 10333 10334
* 6814 1
* 435 59
= 10336 10337
all 10338
spec 86 112 2429
spec 10339 435 10340
spec 10335 583 10341
* 435 112
* 10343 583
* 583 127
* 10345 590
= 10346 7697
spec 6795 112 6796
refl 10344
law 10349
subst 10347 10343 9843 10348 10350
= 1 10346
* 10345 1
* 583 3398
= 10353 10354
spec 6832 112 6833
spec 10355 583 10356
subst 10352 10344 10326 10357 10350
subst 10331 10344 10332 10351 10358
subst 10331 10332 9847 10342 10359
refl 10327
law 10361
subst 10330 10326 9847 10360 10362
* 6801 9231
spec 6806 9231 6812
* 6814 9231
* 6816 9894
* 1 9894
= 10367 10368
refl 10366
law 10370
subst 10369 6814 6801 6820 10371
= 1 10367
spec 6827 9231 6834
subst 10373 10366 10320 10374 10371
subst 10325 10366 10364 10372 10375
subst 10325 10364 10327 10365 10376
subst 10325 10327 9848 10363 10377
refl 10321
law 10379
subst 10324 10320 9848 10378 10380
* 1 435
* 10382 9850
* 7717 1
* 5 6767
= 10384 10385
spec 86 1 2429
spec 85 435 10387
spec 10386 9850 10388
* 435 1
* 10390 9850
* 7725 9895
* 1 9895
= 10392 10393
spec 6795 1 6796
refl 10391
law 10396
subst 10394 10390 10382 10395 10397
= 1 10392
* 7725 1
* 583 59
= 10400 10401
spec 6832 1 6833
spec 10402 9850 10403
subst 10399 10391 10310 10404 10397
subst 10319 10391 10383 10398 10405
subst 10319 10383 10321 10389 10406
subst 10319 10321 9849 10381 10407
refl 10316
law 10409
subst 10318 10310 9849 10408 10410
+ 1 10313
= 10314 10412
= 10312 1
* 435 9841
* 1 10415
* 583 9887
* 5 10417
= 10418 59
= 10417 1
* 5 10343
* 17 10345
= 10422 70
refl 10421
law 10424
subst 10423 10343 9843 10348 10425
* 6801 112
spec 6806 112 6812
* 6814 112
* 6816 127
* 1 127
= 10430 10431
refl 10429
law 10433
subst 10432 6814 6801 6820 10434
= 1 10430
spec 6827 112 6834
subst 10436 10429 10415 10437 10434
subst 10420 10429 10427 10435 10438
subst 10420 10427 10421 10428 10439
subst 10420 10421 9844 10426 10440
refl 10416
law 10442
subst 10419 10415 9844 10441 10443
* 10382 9841
spec 10386 9841 10388
* 10390 9841
* 7725 9887
* 1 9887
= 10448 10449
refl 10447
law 10451
subst 10450 10390 10382 10395 10452
= 1 10448
spec 10402 9841 10403
subst 10454 10447 10309 10455 10452
subst 10414 10447 10445 10453 10456
subst 10414 10445 10416 10446 10457
subst 10414 10416 9845 10444 10458
refl 10311
law 10460
subst 10413 10309 9845 10459 10461
subst 10315 10316 10244 10411 10462
* 583 9917
+ 10312 6767
= 10464 10465
* 590 8
+ 6828 6766
= 10467 10468
all 10469
spec 74 435 2429
spec 10470 9842 10471
spec 10466 9851 10472
subst 10308 10311 10244 10463 10473
refl 10305
law 10475
subst 10307 10299 10244 10474 10476
+ 1 10302
= 10303 10478
= 10301 1
* 51 9842
* 51 9851
+ 10481 10482
* 51 9888
* 51 9896
+ 10484 10485
= 10486 1
+ 9842 10482
+ 9888 10485
= 10489 9917
spec 56 9851 2429
refl 10488
law 10492
subst 10490 10482 9851 10491 10493
+ 1 10485
= 10486 10495
spec 56 9842 2429
refl 10483
law 10498
subst 10496 10481 9842 10497 10499
subst 10487 10488 10239 10494 10500
* 51 9917
+ 10484 55
= 10502 10503
* 51 8
+ 233 55
= 10505 10506
all 10507
spec 74 51 2429
spec 10508 9842 10509
spec 10504 9851 10510
subst 10480 10483 10239 10501 10511
refl 10300
law 10513
subst 10479 10298 10239 10512 10514
subst 10304 10305 10245 10477 10515
spec 9375 10239 9376
subst 10243 10300 10245 10516 10517
subst 10243 10245 9873 10297 10518
* 8980 9170
* 8864 9177
= 10521 9373
= 9177 1
* 1 7717
+ 64 10524
* 10525 112
* 5 7719
+ 6784 10527
* 10528 127
= 10529 1
* 64 112
* 10524 112
+ 10531 10532
* 6784 127
* 10527 127
+ 10534 10535
= 10536 1
+ 9842 10532
+ 9888 10535
= 10539 9917
= 10535 1
* 7717 112
* 1 10542
* 7719 127
* 5 10544
= 10545 59
= 10544 1
* 5 6791
* 590 127
* 17 10549
= 10550 70
spec 7711 112 7712
refl 10548
law 10553
subst 10551 6791 9231 10552 10554
spec 7722 112 7723
subst 10547 10548 9850 10555 10556
refl 10543
law 10558
subst 10546 10542 9850 10557 10559
* 10527 1
* 5 7720
= 10561 10562
spec 85 7717 10387
spec 10563 112 10564
subst 10541 10543 9851 10560 10565
refl 10538
law 10567
subst 10540 10532 9851 10566 10568
+ 1 10535
= 10536 10570
* 6784 1
* 5 70
= 10572 10573
spec 85 5 10387
spec 10574 112 10575
refl 10533
law 10577
subst 10571 10531 9842 10576 10578
subst 10537 10538 10239 10569 10579
* 10528 1
+ 10572 10561
= 10581 10582
+ 6786 5
* 10584 1
+ 6850 59
= 10585 10586
all 10587
spec 80 64 2429
spec 10588 10524 10589
spec 10583 112 10590
subst 10530 10533 10239 10580 10591
= 9177 10431
= 9176 1
+ 5 7717
* 10595 1
+ 17 7719
* 10597 5
= 10598 1
+ 59 10384
* 7719 5
+ 69 10601
= 10602 1
+ 64 10384
+ 6784 10601
+ 6784 1
= 10605 10606
= 10601 1
* 5 6794
* 5 590
* 17 10610
= 10611 1
* 64 583
spec 10574 583 10575
* 69 590
= 10615 7697
* 1 17
= 70 10617
spec 66 5 2429
spec 10618 1 10619
refl 2141
law 10621
subst 10616 59 64 10620 10622
= 1 10615
spec 6810 1 6811
spec 84 583 10625
subst 10624 2141 10609 10626 10622
subst 10612 2141 10613 10623 10627
subst 10612 10613 10524 10614 10628
* 17 6828
= 10630 70
spec 7711 1 7712
refl 10385
law 10633
subst 10631 6767 6794 10632 10634
spec 7722 1 7723
subst 10608 10385 10609 10635 10636
subst 10608 10609 10524 10629 10637
refl 10604
law 10639
subst 10607 10384 10524 10638 10640
+ 1 10601
= 10602 10642
refl 10600
law 10644
subst 10643 59 64 10620 10645
subst 10603 10604 10525 10641 10646
* 10597 1
+ 70 7720
= 10648 10649
* 135 1
+ 324 59
= 10651 10652
all 10653
spec 80 5 2429
spec 10654 7717 10655
spec 10650 1 10656
subst 10599 10600 10525 10647 10657
= 9176 64
= 8030 1
* 8864 5
* 8934 17
= 10662 1
+ 233 7725
+ 9207 7727
= 10665 1
+ 5 7725
+ 17 7727
= 10668 25
refl 10667
law 10670
subst 10669 7725 7717 7730 10671
+ 1 7727
= 10665 10673
spec 56 5 2429
refl 10664
law 10676
subst 10674 233 5 10675 10677
subst 10666 10667 10595 10672 10678
spec 9409 5 9410
subst 10663 10664 10595 10679 10680
= 8030 10617
refl 983
law 10683
subst 10682 844 8864 8971 10684
subst 10660 10661 10595 10681 10685
refl 9169
law 10687
subst 10659 983 10595 10686 10688
subst 10594 10596 10525 10658 10689
subst 10593 9169 10525 10690 9836
subst 10523 10526 10239 10592 10691
refl 10520
law 10693
subst 10522 9170 10239 10692 10694
* 1 9177
= 9178 10696
refl 9171
law 10698
subst 10697 634 8980 9029 10699
subst 10238 10520 10240 10695 10700
subst 10238 10240 9873 10519 10701
refl 10235
law 10703
subst 10237 9171 9873 10702 10704
+ 1 9178
= 9179 10706
= 9175 1
+ 9853 9856
* 8864 10709
+ 6780 9876
* 8934 10711
= 10712 1
+ 10709 9863
+ 10711 1
+ 6780 10009
= 10715 10716
spec 10229 9856 10230
spec 10717 9863 10718
* 51 10709
* 583 10709
+ 10720 10721
* 51 10711
* 590 10711
+ 10723 10724
= 10725 1
+ 10709 10721
+ 10711 10724
= 10728 10715
= 10724 1
+ 9862 9859
spec 10151 9859 10152
* 583 9853
* 583 9856
+ 10733 10734
* 590 6780
* 590 9876
+ 10736 10737
= 10738 1
+ 9862 10734
+ 9883 10737
= 10741 10149
= 10737 1
* 583 9855
* 1 10744
* 590 9875
* 5 10746
= 10747 59
= 10746 1
* 583 9854
* 5 10750
* 590 9846
* 17 10752
= 10753 70
= 10752 1
* 583 435
* 127 10756
* 590 583
* 435 10758
= 10759 10390
spec 7711 435 7712
refl 10757
law 10762
subst 10760 10756 9846 10761 10763
* 9860 435
* 9881 1
* 435 6766
= 10766 10767
all 10402
spec 86 127 2429
spec 10769 583 10770
spec 10768 435 10771
* 10345 435
* 590 435
* 10774 583
= 10775 6794
spec 7711 127 7712
refl 10773
law 10778
subst 10776 10345 9860 10777 10779
= 1 10775
* 10774 1
* 590 10390
= 10782 10783
spec 7742 127 7743
spec 10784 435 10785
subst 10781 10773 10750 10786 10779
subst 10755 10773 10765 10780 10787
subst 10755 10765 10757 10772 10788
subst 10755 10757 9857 10764 10789
refl 10751
law 10791
subst 10754 10750 9857 10790 10792
* 7717 9854
spec 7722 9854 7723
* 7725 9854
* 7727 9846
* 1 9846
= 10797 10798
refl 10796
law 10800
subst 10799 7725 7717 7730 10801
= 1 10797
spec 7737 9854 7744
subst 10803 10796 10744 10804 10801
subst 10749 10796 10794 10802 10805
subst 10749 10794 10751 10795 10806
subst 10749 10751 9858 10793 10807
refl 10745
law 10809
subst 10748 10744 9858 10808 10810
* 6794 9855
* 10610 1
* 5 6766
= 10813 10814
spec 85 583 10387
spec 10815 9855 10816
* 6767 9855
* 6828 9875
* 1 9875
= 10819 10820
refl 10818
law 10822
subst 10821 6767 6794 10632 10823
= 1 10819
spec 7742 1 7743
spec 6831 9855 10826
subst 10825 10818 10734 10827 10823
subst 10743 10818 10812 10824 10828
subst 10743 10812 10745 10817 10829
subst 10743 10745 9859 10811 10830
refl 10740
law 10832
subst 10742 10734 9859 10831 10833
+ 1 10737
= 10738 10835
= 10736 1
* 583 9852
* 1 10838
* 590 6779
* 5 10840
= 10841 59
= 10840 1
* 5 10345
* 17 10774
= 10845 70
refl 10844
law 10847
subst 10846 10345 9860 10777 10848
* 7717 127
spec 7722 127 7723
* 7725 127
* 7727 435
= 10853 10382
refl 10852
law 10855
subst 10854 7725 7717 7730 10856
= 1 10853
spec 7737 127 7744
subst 10858 10852 10838 10859 10856
subst 10843 10852 10850 10857 10860
subst 10843 10850 10844 10851 10861
subst 10843 10844 9861 10849 10862
refl 10839
law 10864
subst 10842 10838 9861 10863 10865
* 6794 9852
spec 10815 9852 10816
* 6767 9852
* 6828 6779
* 1 6779
= 10870 10871
refl 10869
law 10873
subst 10872 6767 6794 10632 10874
= 1 10870
spec 6831 9852 10826
subst 10876 10869 10733 10877 10874
subst 10837 10869 10867 10875 10878
subst 10837 10867 10839 10868 10879
subst 10837 10839 9862 10866 10880
refl 10735
law 10882
subst 10836 10733 9862 10881 10883
subst 10739 10740 10731 10834 10884
* 590 9935
+ 10736 6766
= 10886 10887
* 761 8
* 761 1
+ 7738 10890
= 10889 10891
all 10892
spec 74 583 2429
spec 10893 9853 10894
spec 10888 9856 10895
subst 10730 10735 10731 10885 10896
subst 10730 10731 9863 10732 10897
refl 10727
law 10899
subst 10729 10721 9863 10898 10900
+ 1 10724
= 10725 10902
= 10723 1
* 51 9853
* 51 9856
+ 10905 10906
* 51 6780
* 51 9876
+ 10908 10909
= 10910 1
+ 9853 10906
+ 6780 10909
= 10913 9935
spec 56 9856 2429
refl 10912
law 10916
subst 10914 10906 9856 10915 10917
+ 1 10909
= 10910 10919
spec 56 9853 2429
refl 10907
law 10922
subst 10920 10905 9853 10921 10923
subst 10911 10912 10709 10918 10924
* 51 9935
+ 10908 55
= 10926 10927
spec 10508 9853 10509
spec 10928 9856 10929
subst 10904 10907 10709 10925 10930
refl 10722
law 10932
subst 10903 10720 10709 10931 10933
subst 10726 10727 10714 10901 10934
spec 9409 10709 9410
subst 10713 10722 10714 10935 10936
subst 10713 10714 9865 10719 10937
* 8864 9167
* 8934 9174
= 10940 9407
= 9174 1
* 1 6801
+ 64 10943
* 10944 127
+ 6784 7693
* 10946 435
= 10947 1
* 64 127
* 10943 127
+ 10949 10950
* 7693 435
+ 6849 10952
= 10953 1
+ 9853 10950
+ 6780 10952
= 10956 9935
= 10952 1
* 6801 127
* 1 10959
* 6803 435
* 5 10961
= 10962 59
= 10961 1
* 435 127
* 5 10965
* 17 10756
= 10967 70
spec 6795 127 6796
refl 10966
law 10970
subst 10968 10965 9854 10969 10971
spec 6806 127 6812
subst 10964 10966 9855 10972 10973
refl 10960
law 10975
subst 10963 10959 9855 10974 10976
* 7693 1
* 5 6804
= 10978 10979
spec 85 6801 10387
spec 10980 127 10981
subst 10958 10960 9856 10977 10982
refl 10955
law 10984
subst 10957 10950 9856 10983 10985
+ 1 10952
= 10953 10987
spec 10574 127 10575
refl 10951
law 10990
subst 10988 10949 9853 10989 10991
subst 10954 10955 10709 10986 10992
* 10946 1
+ 10572 10978
= 10994 10995
spec 10588 10943 10589
spec 10996 127 10997
subst 10948 10951 10709 10993 10998
= 9174 10382
= 9173 1
+ 1 10382
* 5 11002
* 17 10595
= 11004 1
* 5 10382
+ 59 11006
* 17 7717
+ 69 11008
= 11009 1
+ 64 11006
+ 6784 11008
= 11012 10606
= 11008 1
* 64 435
spec 10574 435 10575
= 6771 6794
refl 1549
law 11018
subst 11017 59 64 10620 11019
= 1 6771
spec 84 435 10625
subst 11021 1549 11006 11022 11019
subst 11014 1549 11015 11020 11023
subst 11014 11015 10943 11016 11024
refl 11011
law 11026
subst 11013 11006 10943 11025 11027
+ 1 11008
= 11009 11029
refl 11007
law 11031
subst 11030 59 64 10620 11032
subst 11010 11011 10944 11028 11033
* 112 8
+ 148 324
= 11035 11036
all 11037
spec 74 5 2429
spec 11038 1 11039
spec 72 10382 11040
subst 11005 11007 10944 11034 11041
= 9173 70
= 983 1
* 8980 1
= 10661 1
+ 55 10390
= 10664 1
+ 1 10390
= 10667 8
refl 11049
law 11051
subst 11050 10390 10382 10395 11052
+ 1 7725
= 10664 11054
spec 56 1 2429
refl 11047
law 11057
subst 11055 55 1 11056 11058
subst 11048 11049 11002 11053 11059
spec 9375 1 9376
subst 11046 11047 11002 11060 11061
= 983 64
refl 8027
law 11064
subst 11063 634 8980 9029 11065
subst 11044 11045 11002 11062 11066
refl 9166
law 11068
subst 11043 8027 11002 11067 11069
subst 11001 11003 10944 11042 11070
subst 11000 9166 10944 11071 9583
subst 10942 10945 10709 10999 11072
refl 10939
law 11074
subst 10941 9167 10709 11073 11075
* 1 9174
= 9175 11077
refl 9168
law 11079
subst 11078 844 8864 8971 11080
subst 10708 10939 10710 11076 11081
subst 10708 10710 9865 10938 11082
refl 9172
law 11084
subst 10707 9168 9865 11083 11085
subst 9180 10235 9874 10705 11086
subst 9180 9874 9869 10234 11087
subst 9870 9172 9869 11088 11085
* 5 9846
* 1 11090
+ 11091 10524
+ 10943 11092
+ 64 11093
+ 112 127
* 11094 11095
* 17 9877
* 5 11097
+ 11098 10527
+ 7693 11099
+ 6784 11100
+ 127 435
* 11101 11102
= 11103 1
+ 9842 9853
+ 11105 9904
+ 9888 6780
+ 11107 9909
= 11108 1
+ 11107 1
= 11110 9969
spec 10293 9853 10294
spec 11111 9904 11112
subst 11109 9914 9869 9967 11113
* 64 11095
* 11093 11095
+ 11115 11116
* 6784 11102
* 11100 11102
+ 11118 11119
= 11120 1
+ 11105 11116
+ 11107 11119
= 11123 11110
= 11119 1
+ 9845 9856
+ 11126 9981
+ 9890 9876
+ 11128 9986
= 11129 1
+ 11128 1
= 11131 10035
* 112 9881
* 17 11133
+ 11134 5
+ 11135 1
+ 11134 8
= 11136 11137
all 11138
spec 23 9845 2429
spec 11139 9856 11140
spec 11132 9981 11141
subst 11130 9998 9904 10033 11142
* 10943 11095
* 11092 11095
+ 11144 11145
* 7693 11102
* 11099 11102
+ 11147 11148
= 11149 1
+ 11126 11145
+ 11128 11148
= 11152 11131
= 11148 1
+ 9849 9859
+ 11155 10055
+ 9893 9880
+ 11157 10060
= 11158 1
+ 11157 1
= 11160 10103
* 435 10087
* 112 11162
* 17 11163
+ 11164 5
+ 11165 1
+ 11164 8
= 11166 11167
all 11168
spec 23 9849 2429
spec 11169 9859 11170
spec 11161 10055 11171
subst 11159 10079 9981 10101 11172
* 11091 11095
* 10524 11095
+ 11174 11175
* 11098 11102
* 10527 11102
+ 11177 11178
= 11179 1
+ 11155 11175
+ 11157 11178
= 11182 11160
= 11178 1
* 10524 127
+ 10532 11185
* 10527 435
+ 10535 11187
= 11188 1
+ 9851 11185
+ 9896 11187
= 11191 9933
= 11187 1
* 1 10850
* 7719 435
* 5 11195
= 11196 59
= 11195 1
subst 11198 10844 9861 10849 10851
refl 11194
law 11200
subst 11197 10850 9861 11199 11201
spec 10563 127 10564
subst 11193 11194 9862 11202 11203
refl 11190
law 11205
subst 11192 11185 9862 11204 11206
+ 1 11187
= 11188 11208
refl 11186
law 11210
subst 11209 10532 9851 10566 11211
subst 11189 11190 10055 11207 11212
* 10527 128
+ 10535 10561
= 11214 11215
* 112 761
* 17 11217
* 11218 8
* 11218 5
* 11218 1
+ 11220 11221
= 11219 11222
all 11223
spec 74 10524 2429
spec 11224 112 11225
spec 11216 127 11226
subst 11184 11186 10055 11213 11227
refl 11181
law 11229
subst 11183 11175 10055 11228 11230
+ 1 11178
= 11179 11232
= 11177 1
* 11091 112
* 11091 127
+ 11235 11236
* 11098 127
* 11098 435
+ 11238 11239
= 11240 1
+ 9849 11236
+ 9893 11239
= 11243 9931
= 11239 1
* 11090 127
* 1 11246
* 11097 435
* 5 11248
= 11249 59
= 11248 1
* 9846 127
* 5 11252
* 9877 435
* 17 11254
= 11255 70
= 11254 1
* 435 9860
* 583 9881
= 11259 1
* 9854 583
* 9846 1
* 435 6767
= 11262 11263
spec 10769 435 10770
spec 11264 583 11265
* 10965 583
* 10756 590
= 11268 7697
refl 11267
law 11270
subst 11269 10965 9854 10969 11271
= 1 11268
* 10756 1
* 583 10390
= 11274 11275
spec 6832 127 6833
spec 11276 583 11277
subst 11273 11267 11258 11278 11271
subst 11260 11267 11261 11272 11279
subst 11260 11261 9857 11266 11280
* 435 10345
* 583 10774
= 11283 6767
refl 11282
law 11285
subst 11284 10345 9860 10777 11286
* 9877 1
* 583 6766
= 11288 11289
spec 6832 583 6833
spec 11290 127 11291
subst 11257 11282 11258 11287 11292
subst 11257 11258 9857 11281 11293
refl 11253
law 11295
subst 11256 11252 9857 11294 11296
* 11097 1
* 17 11288
= 11298 11299
spec 6810 9846 6811
spec 11300 127 11301
subst 11251 11253 9858 11297 11302
refl 11247
law 11304
subst 11250 11246 9858 11303 11305
* 11098 1
* 5 11298
= 11307 11308
spec 85 11090 10387
spec 11309 127 11310
subst 11245 11247 9859 11306 11311
refl 11242
law 11313
subst 11244 11236 9859 11312 11314
+ 1 11239
= 11240 11316
= 11238 1
* 11090 112
* 1 11319
* 11097 127
* 5 11321
= 11322 59
= 11321 1
* 9846 112
* 5 11325
* 9877 127
* 17 11327
= 11328 70
= 11327 1
* 435 6791
* 583 10549
= 11332 6767
refl 11331
law 11334
subst 11333 6791 9231 10552 11335
spec 11290 112 11291
subst 11330 11331 10326 11336 11337
subst 11330 10326 9847 10360 11338
refl 11326
law 11340
subst 11329 11325 9847 11339 11341
spec 11300 112 11301
subst 11324 11326 9848 11342 11343
refl 11320
law 11345
subst 11323 11319 9848 11344 11346
spec 11309 112 11310
subst 11318 11320 9849 11347 11348
refl 11237
law 11350
subst 11317 11235 9849 11349 11351
subst 11241 11242 11155 11315 11352
* 11098 128
+ 11238 11307
= 11354 11355
* 112 10087
* 17 11357
* 11358 8
* 11358 5
* 11358 1
+ 11360 11361
= 11359 11362
all 11363
spec 74 11091 2429
spec 11364 112 11365
spec 11356 127 11366
subst 11234 11237 11155 11353 11367
refl 11176
law 11369
subst 11233 11174 11155 11368 11370
subst 11180 11181 11156 11231 11371
* 11099 1
+ 11307 10561
= 11373 11374
+ 11358 5
* 11376 1
+ 11361 59
= 11377 11378
all 11379
spec 80 11091 2429
spec 11380 10524 11381
spec 11375 11095 11382
subst 11154 11176 11156 11372 11383
subst 11154 11156 9981 11173 11384
refl 11151
law 11386
subst 11153 11145 9981 11385 11387
+ 1 11148
= 11149 11389
= 11147 1
* 10943 112
+ 11392 10950
* 7693 127
+ 11394 10952
= 11395 1
+ 9845 10950
+ 9890 10952
= 11398 9924
refl 11397
law 11400
subst 11399 10950 9856 10983 11401
= 11395 10987
= 11394 1
* 1 10427
* 6803 127
* 5 11406
= 11407 59
= 11406 1
subst 11409 10421 9844 10426 10428
refl 11405
law 11411
subst 11408 10427 9844 11410 11412
spec 10980 112 10981
subst 11404 11405 9845 11413 11414
refl 11393
law 11416
subst 11403 11392 9845 11415 11417
subst 11396 11397 11126 11402 11418
* 7693 128
+ 11394 10978
= 11420 11421
* 17 9300
* 11423 8
* 11423 5
* 11423 1
+ 11425 11426
= 11424 11427
all 11428
spec 74 10943 2429
spec 11429 112 11430
spec 11422 127 11431
subst 11391 11393 11126 11419 11432
refl 11146
law 11434
subst 11390 11144 11126 11433 11435
subst 11150 11151 11127 11388 11436
* 11100 1
+ 10978 11373
= 11438 11439
+ 11423 5
* 11441 1
+ 11426 59
= 11442 11443
all 11444
spec 80 10943 2429
spec 11445 11092 11446
spec 11440 11095 11447
subst 11125 11146 11127 11437 11448
subst 11125 11127 9904 11143 11449
refl 11122
law 11451
subst 11124 11116 9904 11450 11452
+ 1 11119
= 11120 11454
= 11118 1
+ 10531 10949
+ 10534 6849
= 11458 1
+ 9842 10949
+ 9888 6849
= 11461 9917
refl 11460
law 11463
subst 11462 10949 9853 10989 11464
+ 1 6849
= 11458 11466
refl 11457
law 11468
subst 11467 10531 9842 10576 11469
subst 11459 11460 11105 11465 11470
* 6784 128
+ 10534 10572
= 11472 11473
* 6786 8
* 6786 5
+ 11476 6850
= 11475 11477
all 11478
spec 74 64 2429
spec 11479 112 11480
spec 11474 127 11481
subst 11456 11457 11105 11471 11482
refl 11117
law 11484
subst 11455 11115 11105 11483 11485
subst 11121 11122 11106 11453 11486
* 11101 1
+ 10572 11438
= 11488 11489
spec 10588 11093 10589
spec 11490 11095 11491
subst 11104 11117 11106 11487 11492
subst 11104 11106 9869 11114 11493
* 11094 902
* 11101 1696
= 11496 11488
+ 1 435
= 2357 11498
spec 15 127 2429
spec 11499 112 11500
refl 11495
law 11502
subst 11497 902 11095 11501 11503
* 1 1696
= 9164 11505
= 9163 1
* 10595 11002
* 10597 10595
= 11509 1
+ 10944 11092
+ 10946 1
+ 7693 1
+ 6784 11513
= 11512 11514
+ 10584 1
+ 6786 8
= 11516 11517
all 11518
spec 23 64 2429
spec 11519 10943 11520
spec 11515 11092 11521
* 7717 11002
+ 11003 11523
* 7719 10595
+ 11004 11525
= 11526 1
+ 10944 11523
+ 10946 11525
= 11529 11512
= 11525 1
+ 10524 11091
+ 10527 1
+ 1 10527
= 11533 11534
spec 15 10524 2429
spec 11535 11091 11536
* 7717 10382
+ 10384 11538
* 7719 7717
+ 10601 11540
= 11541 1
+ 10524 11538
+ 10527 11540
= 11544 11533
= 11540 1
* 5 10798
* 5 9877
* 17 11548
= 11549 1
* 64 9846
spec 10574 9846 10575
* 59 9846
* 69 9877
* 1 9877
= 11554 11555
refl 11553
law 11557
subst 11556 59 64 10620 11558
= 1 11554
spec 84 9846 10625
subst 11560 11553 11547 11561 11558
subst 11550 11553 11551 11559 11562
subst 11550 11551 11091 11552 11563
* 583 10382
* 5 11565
* 590 7717
* 17 11567
= 11568 70
= 11567 1
* 1 10756
* 5 10758
= 11572 59
refl 11571
law 11574
subst 11573 10756 9846 10761 11575
* 6794 435
spec 10815 435 10816
* 6767 435
* 6828 583
= 11580 6794
refl 11579
law 11582
subst 11581 6767 6794 10632 11583
= 1 11580
spec 6831 435 10826
subst 11585 11579 11565 11586 11583
subst 11570 11579 11577 11584 11587
subst 11570 11577 11571 11578 11588
subst 11570 11571 10798 11576 11589
refl 11566
law 11591
subst 11569 11565 10798 11590 11592
spec 7722 10382 7723
subst 11546 11566 11547 11593 11594
subst 11546 11547 11091 11564 11595
refl 11543
law 11597
subst 11545 11538 11091 11596 11598
+ 1 11540
= 11541 11600
refl 11539
law 11602
subst 11601 10384 10524 10638 11603
subst 11542 11543 11532 11599 11604
* 7719 8
+ 10601 7720
= 11606 11607
* 11217 8
* 11217 5
* 11217 1
+ 11610 11611
= 11609 11612
all 11613
spec 74 7717 2429
spec 11614 1 11615
spec 11608 10382 11616
subst 11531 11539 11532 11605 11617
subst 11531 11532 11092 11537 11618
refl 11528
law 11620
subst 11530 11523 11092 11619 11621
+ 1 11525
= 11526 11623
refl 11524
law 11625
subst 11624 11003 10944 11042 11626
subst 11527 11528 11511 11622 11627
spec 10650 11002 10656
subst 11510 11524 11511 11628 11629
subst 11510 11511 11094 11522 11630
* 10595 8027
* 10597 983
= 11633 10648
refl 11632
law 11635
subst 11634 8027 11002 11067 11636
* 1 983
= 9163 11638
refl 8028
law 11640
subst 11639 983 10595 10686 11641
subst 11507 11632 11508 11637 11642
subst 11507 11508 11094 11631 11643
refl 8029
law 11645
subst 11506 8028 11094 11644 11646
subst 9165 11495 11096 11504 11647
subst 9165 11096 9869 11494 11648
subst 9165 9869 9172 11089 11649
subst 9165 9172 8030 9840 11650
mp 8031 9162 11651
mp 8026 2429 11652
intro 11653
gen 11654
mp 6686 6687 11655
intro 11656
dne 11657
mp 7995 2429 11658
intro 11659
gen 11660
mp 6686 6687 11661
intro 11662
dne 11663
mp 7963 2429 11664
intro 11665
gen 11666
mp 6686 6687 11667
intro 11668
dne 11669
intro 11670
intro 11671
intro 11672
gen 11673
gen 11674
gen 11675
gen 11676
gen 11677
mp 1734 7938 11678
intro 11679
mp 1221 2429 2429
intro 11681
intro 11682
mp 1223 2429 11683
intro 11684
dne 11685
spec 1116 112 2429
mp 1044 11687 2429
intro 11688
mp 1118 11686 11689
= 6776 112
= 6777 127
* 3308 590
= 11693 435
* 10965 761
= 11695 583
* 10756 794
= 11697 1
= 1 590
= 5751 1132
imp 11700 89
all 11701
imp 11702 89
+ 1137 794
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11711 89
imp 1128 11712
imp 11713 89
imp 11714 89
imp 247 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
= 6928 2735
imp 11724 89
all 11725
imp 11726 89
+ 2740 904
= 17 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11727 11733
imp 11734 89
imp 11735 89
imp 2732 11736
imp 11737 89
imp 11738 89
imp 247 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
= 736 2735
imp 11748 89
all 11749
imp 11750 89
+ 2740 112
= 17 11752
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11751 11757
imp 11758 89
imp 11759 89
imp 2732 11760
imp 11761 89
imp 11762 89
imp 247 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
= 590 1
imp 11771 11772
imp 11747 11773
= 736 2920
imp 11775 89
all 11776
imp 11777 89
+ 2925 112
= 17 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11778 11784
imp 11785 89
imp 11786 89
imp 2917 11787
imp 11788 89
imp 11789 89
imp 247 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 104
imp 2945 11799
all 11800
spec 1451 904 2429
spec 11801 583 11802
spec 11774 17 11803
mp 11723 11804 2429
mp 1157 11805 2429
refl 583
law 11807
subst 11699 583 17 11806 11808
* 10382 794
= 11810 112
= 1 583
= 4985 1169
imp 11813 89
all 11814
imp 11815 89
+ 1174 761
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 11824 89
imp 1165 11825
imp 11826 89
imp 11827 89
imp 247 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
= 736 1132
imp 11837 89
all 11838
imp 11839 89
+ 1137 112
= 17 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 11848 89
imp 1128 11849
imp 11850 89
imp 11851 89
imp 247 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
= 583 1
imp 11860 11861
imp 11723 11862
imp 11771 104
imp 2760 11864
all 11865
spec 1451 794 2429
spec 11866 435 11867
spec 11863 5 11868
mp 11836 11869 2429
mp 1194 11870 2429
refl 435
law 11872
subst 11812 435 5 11871 11873
* 70 794
= 11875 112
= 1 435
= 1107 1523
imp 11878 89
all 11879
imp 11880 89
+ 1528 590
= 17 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
imp 11889 89
imp 1520 11890
imp 11891 89
imp 11892 89
imp 247 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
= 4985 1488
imp 11902 89
all 11903
imp 11904 89
+ 1493 761
= 17 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11905 11911
imp 11912 89
imp 11913 89
imp 1485 11914
imp 11915 89
imp 11916 89
imp 247 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 9066 3307
imp 11925 11926
= 736 1169
imp 11928 89
all 11929
imp 11930 89
+ 1174 112
= 17 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11931 11937
imp 11938 89
imp 11939 89
imp 1165 11940
imp 11941 89
imp 11942 89
imp 247 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 104
imp 1194 11952
all 11953
spec 1451 590 2429
spec 11954 127 11955
spec 11927 1 11956
mp 11901 11957 2429
imp 582 286
all 11959
all 11960
* 369 5
s 11962
= 633 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 127
= 17 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
imp 11976 89
imp 11961 11977
imp 11978 89
imp 11979 89
imp 247 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
+ 794 590
= 1119 11989
+ 1 127
+ 1 761
= 11991 11992
= 127 761
imp 11993 11994
= 11498 13
= 435 5
imp 11996 11997
all 11998
spec 46 112 2429
spec 11999 590 12000
spec 11995 794 12001
= 2794 1
+ 904 761
= 1 12004
refl 11989
law 12006
subst 12005 11989 904 2429 12007
subst 12003 904 11989 12008 2429
mp 11990 12002 12009
subst 11988 112 590 12010 2429
mp 3386 11958 12011
refl 127
law 12013
subst 11877 127 1 12012 12014
subst 11876 1 127 12015 2429
subst 11811 5 435 11874 12016
subst 11698 17 583 11809 12017
intro 12018
mp 1196 2429 2429
intro 12020
intro 12021
mp 1198 2429 12022
intro 12023
dne 12024
mp 1196 12019 12025
intro 12026
mp 1009 2429 2429
intro 12028
intro 12029
mp 1198 2429 12030
intro 12031
dne 12032
mp 1009 12027 12033
intro 12034
mp 1199 2429 2429
intro 12036
intro 12037
mp 1201 2429 12038
intro 12039
dne 12040
mp 1199 12035 12041
intro 12042
mp 1194 2429 2429
intro 12044
intro 12045
mp 1201 2429 12046
intro 12047
dne 12048
mp 1194 12043 12049
intro 12050
mp 1202 2429 2429
intro 12052
intro 12053
mp 1204 2429 12054
intro 12055
dne 12056
mp 1202 12051 12057
intro 12058
mp 1157 2429 2429
intro 12060
intro 12061
mp 1204 2429 12062
intro 12063
dne 12064
mp 1157 12059 12065
intro 12066
mp 1205 2429 2429
intro 12068
intro 12069
mp 1207 2429 12070
intro 12071
dne 12072
mp 1205 12067 12073
intro 12074
mp 1120 2429 2429
intro 12076
intro 12077
mp 1207 2429 12078
intro 12079
dne 12080
mp 1120 12075 12081
intro 12082
mp 1208 12083 2429
mp 11696 2429 12084
intro 12085
gen 12086
mp 1210 2429 12087
intro 12088
dne 12089
mp 11694 2429 12090
intro 12091
gen 12092
mp 1213 2429 12093
intro 12094
dne 12095
mp 11692 2429 12096
intro 12097
gen 12098
mp 1216 2429 12099
intro 12100
dne 12101
mp 11691 2429 12102
intro 12103
gen 12104
mp 1219 11690 12105
intro 12106
dne 12107
intro 12108
intro 12109
intro 12110
intro 12111
intro 12112
gen 12113
gen 12114
gen 12115
gen 12116
gen 12117
gen 12118
gen 12119
mp 1464 11680 12120
intro 12121
= 633 7847
imp 12123 89
all 12124
imp 12125 89
+ 7852 127
= 17 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 7845 12135
imp 12136 89
imp 12137 89
imp 247 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 7872 104
imp 12146 12147
all 12148
all 12149
imp 1451 12150
all 12151
imp 1351 104
imp 1292 12153
all 12154
all 12155
ind 1451
spec 1353 5 2429
mp 1292 12158 2429
subst 3360 51 1 7833 12159
intro 12160
intro 12161
gen 12162
gen 12163
mp 12156 12157 12164
= 17 374
imp 12166 89
imp 1009 12167
imp 12168 89
imp 12169 89
all 12170
= 169 913
imp 12172 89
all 12173
imp 12174 89
imp 12175 286
all 12176
all 12177
* 4551 5
s 12179
= 736 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 112
= 17 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
imp 12193 89
imp 12178 12194
imp 12195 89
imp 12196 89
imp 247 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
= 5 642
imp 12206 89
imp 6736 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12205 12212
spec 1422 17 2429
spec 12213 5 12214
mp 12146 12215 2429
= 17 642
imp 12217 89
imp 6736 12218
imp 12219 89
imp 12220 89
all 12221
= 633 12180
imp 12223 89
all 12224
imp 12225 89
+ 12185 127
= 17 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12226 12232
imp 12233 89
imp 12234 89
imp 12178 12235
imp 12236 89
imp 12237 89
imp 247 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
= 169 1053
imp 12247 89
all 12248
imp 12249 89
imp 12250 286
all 12251
all 12252
* 4911 5
s 12254
= 736 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 112
= 17 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
imp 12268 89
imp 12253 12269
imp 12270 89
imp 12271 89
imp 247 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
= 5 8027
imp 12281 89
imp 6684 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12280 12287
spec 1422 112 2429
spec 12288 5 12289
mp 12246 12290 2429
= 9182 1
mp 12217 2429 2429
intro 12293
intro 12294
mp 12219 2429 12295
intro 12296
dne 12297
subst 5310 17 642 12298 5312
= 9182 8027
imp 6684 3360
imp 940 12301
imp 3359 104
imp 1830 12303
all 12304
spec 12305 5 2429
spec 12302 1 12306
= 112 639
imp 12308 89
imp 975 12309
intro 2657
intro 12311
mp 12310 2429 12312
intro 12313
dne 12314
mp 975 12307 12315
mp 6736 2429 2429
intro 12317
intro 12318
mp 12219 2429 12319
intro 12320
dne 12321
mp 6736 12316 12322
refl 639
law 12324
subst 12300 5 1 12323 12325
subst 12292 642 17 12299 12326
mp 12308 2429 2429
intro 12328
intro 12329
mp 12310 2429 12330
intro 12331
dne 12332
subst 6775 639 17 12327 12333
mp 5287 2429 12334
intro 12335
gen 12336
mp 12222 12291 12337
intro 12338
dne 12339
mp 37 2429 12340
intro 12341
gen 12342
mp 12171 12216 12343
intro 12344
dne 12345
intro 12346
intro 12347
gen 12348
gen 12349
intro 12350
gen 12351
mp 12152 12165 12352
mp 1452 12122 12353
intro 12354
imp 12171 89
= 112 642
imp 12357 89
imp 6736 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
s 9182
= 7 12364
imp 12365 89
all 12366
imp 12367 89
* 1 12364
+ 12369 5
= 112 12370
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 12368 12375
imp 12376 89
imp 12377 89
all 12378
= 435 259
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 257 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
all 12389
spec 406 5 2429
spec 12390 1 12391
spec 404 112 12392
= 127 8027
imp 12394 89
imp 6684 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
spec 12398 1 2429
= 127 240
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 238 12406
imp 12407 89
= 583 259
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 257 12413
imp 12414 89
= 583 278
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 276 12420
imp 12421 89
imp 12415 12422
imp 979 12423
all 12424
all 12425
= 169 984
imp 12427 89
all 12428
imp 12429 89
+ 989 17
= 127 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 12438 89
imp 12426 12439
imp 12440 89
imp 12441 89
imp 12408 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
spec 6734 17 2429
s 9207
= 232 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 51
= 112 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
* 270 127
s 12463
= 269 12464
imp 12465 89
all 12466
imp 12467 89
* 1 12464
+ 12469 267
= 435 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
imp 818 12477
imp 1382 12478
all 12479
all 12480
imp 12481 12378
imp 12482 89
imp 12483 89
imp 12462 12484
imp 12485 89
spec 12445 5 2429
mp 12462 2429 2429
= 7 455
imp 12489 89
all 12490
imp 12491 89
* 1 455
+ 12493 5
= 583 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12492 12499
imp 12500 89
+ 11963 1
* 4119 435
s 12503
= 12502 12504
imp 12505 89
all 12506
imp 12507 89
* 1 12504
+ 12509 11962
= 583 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
imp 12501 12517
imp 5082 12518
* 270 583
s 12520
= 269 12521
imp 12522 89
all 12523
imp 12524 89
* 1 12521
+ 12526 267
= 590 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12525 12532
imp 12533 89
imp 599 12534
imp 12250 12535
all 12536
spec 12537 5 2429
spec 12519 1 12538
= 2239 948
imp 12540 89
all 12541
imp 12542 89
= 736 5
imp 12544 89
all 12545
imp 12546 89
imp 2722 12547
imp 5049 12548
imp 108 5295
imp 4361 12550
all 12551
spec 125 6 2429
spec 12552 583 12553
spec 12549 844 12554
mp 1382 12555 2429
spec 102 583 2429
mp 12543 12556 12557
mp 7842 12539 12558
mp 818 12559 2429
intro 12560
intro 12561
gen 12562
gen 12563
mp 12481 2429 12564
mp 12377 12565 2429
intro 12566
mp 12483 12488 12567
intro 12568
mp 12486 12487 12569
intro 12570
mp 12447 12448 12571
intro 12572
mp 6736 2429 12573
+ 1387 1
* 1653 17
s 12576
= 12575 12577
imp 12578 89
all 12579
imp 12580 89
* 1 12577
+ 12582 1386
= 112 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12581 12588
imp 12589 89
= 633 12577
imp 12591 89
all 12592
imp 12593 89
+ 12582 127
= 112 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
* 4551 112
s 12603
= 912 12604
imp 12605 89
all 12606
imp 12607 89
* 1 12604
+ 12609 435
= 127 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12608 12615
imp 12616 89
= 7 12604
imp 12618 89
all 12619
imp 12620 89
+ 12609 5
= 127 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 6775
imp 12617 12630
* 4911 127
s 12632
= 169 12633
imp 12634 89
all 12635
imp 12636 89
* 1 12633
+ 12638 17
= 435 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 12637 12644
imp 12645 89
= 7 12633
imp 12647 89
all 12648
imp 12649 89
+ 12638 5
= 435 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12650 12656
imp 12657 89
imp 12658 104
imp 12646 12659
all 12660
= 169 455
imp 12662 89
all 12663
imp 12664 89
+ 12493 17
= 583 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12665 12671
imp 12672 89
imp 12501 104
imp 12673 12674
all 12675
all 12676
= 590 533
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 531 12682
imp 12683 89
= 590 688
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 687 12689
imp 12690 89
imp 12691 104
imp 12684 12692
all 12693
all 12694
all 12695
spec 701 17 2429
spec 12696 5 12697
spec 12677 632 12698
spec 12661 112 12699
spec 12631 642 12700
mp 12602 12701 2429
= 912 634
imp 12703 89
all 12704
imp 12705 89
= 3311 844
imp 12707 89
all 12708
imp 12709 89
s 9185
= 7 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 5
= 127 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
+ 984 1
= 12725 12604
imp 12726 89
all 12727
imp 12728 89
+ 12609 983
= 127 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 12729 12735
imp 12736 89
imp 12724 12737
imp 12710 12738
imp 7842 12478
all 12740
spec 12741 127 2429
spec 12739 1 12742
spec 92 632 2429
mp 12706 12743 12744
mp 12377 12745 2429
mp 12590 12702 12746
mp 12357 12574 12747
intro 12748
mp 12360 12401 12749
intro 12750
mp 12400 2429 12751
intro 12752
gen 12753
mp 12379 12393 12754
intro 12755
dne 12756
intro 12757
mp 1366 2429 2429
intro 12759
intro 12760
mp 1368 2429 12761
intro 12762
dne 12763
mp 1366 12758 12764
intro 12765
mp 851 2429 2429
intro 12767
intro 12768
mp 1368 2429 12769
intro 12770
dne 12771
mp 851 12766 12772
intro 12773
mp 1369 2429 2429
intro 12775
intro 12776
mp 1371 2429 12777
intro 12778
dne 12779
mp 1369 12774 12780
intro 12781
mp 247 2429 2429
intro 12783
intro 12784
mp 1371 2429 12785
intro 12786
dne 12787
mp 247 12782 12788
intro 12789
mp 1372 12790 2429
mp 12363 2429 12791
intro 12792
gen 12793
mp 1374 2429 12794
intro 12795
dne 12796
mp 12356 2429 12797
intro 12798
gen 12799
mp 1377 2429 12800
intro 12801
dne 12802
intro 12803
gen 12804
gen 12805
mp 1423 12355 12806
intro 12807
= 5 51
= 17 51
= 633 12449
imp 12811 89
all 12812
imp 12813 89
+ 12454 127
= 112 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12814 12820
imp 12821 89
= 7 12449
imp 12823 89
all 12824
imp 12825 89
+ 12454 5
= 112 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12826 12832
imp 12833 89
imp 12834 3627
imp 12822 12835
s 9210
= 169 12837
imp 12838 89
all 12839
imp 12840 89
* 1 12837
+ 12842 17
= 127 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12841 12848
imp 12849 89
= 7 12837
imp 12851 89
all 12852
imp 12853 89
+ 12842 5
= 127 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12862 104
imp 12850 12863
all 12864
= 583 533
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 531 12870
imp 12871 89
= 583 688
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 687 12877
imp 12878 89
imp 12879 104
imp 12872 12880
all 12881
all 12882
all 12883
spec 701 5 2429
spec 12884 1 12885
spec 699 0 12886
spec 12865 17 12887
spec 12836 51 12888
mp 1339 12889 2429
mp 247 12890 2429
intro 12891
mp 1339 2429 2429
intro 12893
intro 12894
mp 1341 2429 12895
intro 12896
dne 12897
mp 1339 12892 12898
intro 12899
mp 289 2429 2429
intro 12901
intro 12902
mp 1341 2429 12903
intro 12904
dne 12905
mp 289 12900 12906
intro 12907
mp 1342 2429 2429
intro 12909
intro 12910
mp 1344 2429 12911
intro 12912
dne 12913
mp 1342 12908 12914
intro 12915
mp 1344 2429 12785
intro 12917
dne 12918
mp 247 12916 12919
intro 12920
mp 1345 12921 2429
mp 12810 2429 12922
intro 12923
gen 12924
mp 1347 2429 12925
intro 12926
dne 12927
mp 12809 2429 12928
intro 12929
gen 12930
mp 1350 2429 12931
intro 12932
dne 12933
intro 12934
gen 12935
mp 1354 12808 12936
intro 12937
imp 204 89
spec 630 1 2429
spec 629 5 12940
mp 12939 12941 2429
mp 186 2429 12942
intro 12943
dne 12944
intro 12945
gen 12946
gen 12947
mp 1327 12938 12948
intro 12949
imp 251 1241
= 2 17
imp 12952 89
all 12953
imp 12954 89
= 1243 435
imp 940 1301
imp 12957 89
imp 12958 89
imp 12956 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12955 12973
imp 12974 89
imp 12951 12975
imp 12976 89
* 55 51
= 12978 1
+ 0 5
= 12980 5
+ 0 17
= 12982 17
= 12978 5
= 736 0
imp 12985 89
all 12986
imp 12987 89
imp 12988 1241
= 2 112
imp 12990 89
all 12991
imp 12992 89
= 1243 583
imp 1080 1301
imp 12995 89
imp 12996 89
imp 12994 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 12993 13011
imp 13012 89
imp 12989 13013
imp 13014 89
imp 12984 13015
imp 1412 13016
imp 301 13017
imp 1447 13018
imp 12983 13019
= 1243 112
= 633 0
imp 13022 89
all 13023
imp 13024 89
imp 13025 1241
= 2 127
imp 13027 89
all 13028
imp 13029 89
= 1243 590
imp 1806 1301
imp 13032 89
imp 13033 89
imp 13031 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13030 13048
imp 13049 89
imp 13026 13050
imp 13051 89
imp 1294 13052
imp 1009 13053
imp 1292 13054
imp 6437 13055
imp 13021 13056
all 13057
+ 0 127
= 13059 127
= 912 0
imp 13061 89
all 13062
imp 13063 89
imp 13064 1241
= 2 435
imp 13066 89
all 13067
imp 13068 89
= 1243 761
imp 1513 1301
imp 13071 89
imp 13072 89
imp 13070 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13069 13087
imp 13088 89
imp 13065 13089
imp 13090 89
imp 1294 13091
imp 6736 13092
imp 1292 13093
imp 1268 13094
imp 13060 13095
all 13096
all 13097
= 3311 0
imp 13099 89
all 13100
imp 13101 89
imp 13102 1241
= 2 583
imp 13104 89
all 13105
imp 13106 89
= 1243 794
imp 4525 1301
imp 13109 89
imp 13110 89
imp 13108 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13107 13125
imp 13126 89
imp 13103 13127
imp 13128 89
imp 1294 13129
imp 1009 13130
imp 1292 13131
imp 940 13132
imp 12956 13133
all 13134
all 13135
all 13136
= 1107 0
imp 13138 89
all 13139
imp 13140 89
imp 13141 1112
= 2 590
imp 13143 89
all 13144
imp 13145 89
= 1243 904
imp 1292 1200
imp 13148 89
imp 13149 89
imp 1157 13150
imp 13151 89
imp 13152 89
imp 13147 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13146 13167
imp 13168 89
imp 13142 13169
imp 13170 89
imp 1106 13171
imp 1009 13172
imp 1292 13173
imp 1080 13174
imp 12994 13175
all 13176
all 13177
all 13178
all 13179
spec 6628 0 6629
spec 13180 51 13181
spec 13137 5 13182
spec 13098 1 13183
spec 13058 51 13184
spec 13020 1 13185
spec 3 5 2429
mp 12981 13186 13187
mp 843 13188 2429
mp 301 13189 2429
mp 843 13190 2429
* 233 51
= 13192 1
= 13192 52
refl 12978
law 13195
subst 13194 55 1 11056 13196
subst 13193 52 1 6645 13197
mp 12979 13191 13198
mp 12977 2429 13199
intro 13200
gen 13201
mp 887 6365 13202
intro 13203
dne 13204
gen 13205
mp 1323 12950 13206
intro 13207
spec 181 583 2429
= 4985 5
imp 13210 89
all 13211
imp 13212 89
imp 2243 13213
imp 5624 13214
= 5751 17
imp 13216 89
all 13217
imp 13218 89
= 5751 5
imp 13220 89
all 13221
imp 13222 89
imp 108 13223
imp 13219 13224
all 13225
spec 125 844 2429
spec 13226 435 13227
spec 13215 583 13228
mp 1111 13229 2429
mp 1118 13230 11689
mp 6548 13209 13231
intro 13232
dne 13233
intro 13234
mp 1113 2429 13235
+ 761 583
= 13237 794
imp 3359 3405
imp 13239 89
imp 13240 89
imp 2387 13241
imp 13242 89
imp 13243 89
imp 4525 13244
imp 13245 89
imp 13246 89
imp 13238 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
spec 1218 112 2429
+ 590 435
= 13260 761
= 1107 1488
imp 13262 89
all 13263
imp 13264 89
+ 1493 590
= 17 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13265 13271
imp 13272 89
imp 13273 89
imp 1485 13274
imp 13275 89
imp 13276 89
imp 247 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 9464 89
imp 6684 13286
imp 13287 89
imp 13288 89
imp 1548 13289
imp 13290 89
imp 13291 89
imp 13285 13292
imp 13293 89
imp 13294 89
imp 13261 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
spec 13256 17 2429
= 4792 590
= 3311 1523
imp 13306 89
all 13307
imp 13308 89
+ 1528 583
= 17 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13309 13315
imp 13316 89
imp 13317 89
imp 1520 13318
imp 13319 89
imp 13320 89
imp 247 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 9456 89
imp 6736 13330
imp 13331 89
imp 13332 89
imp 1080 13333
imp 13334 89
imp 13335 89
imp 13329 13336
imp 13337 89
imp 13338 89
imp 13305 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
spec 13301 5 2429
spec 13342 1 2429
mp 1044 2429 2429
mp 1080 2429 2429
mp 1106 12028 2429
intro 13349
mp 1627 3544 13350
intro 13351
mp 1744 13348 13352
intro 13353
mp 1747 13347 13354
intro 13355
mp 1750 13346 13356
intro 13357
mp 13344 13345 13358
intro 13359
mp 13303 13304 13360
intro 13361
mp 13258 13259 13362
intro 13363
intro 13364
mp 1221 13236 13365
intro 13366
intro 13367
intro 13368
intro 13369
intro 13370
intro 13371
gen 13372
gen 13373
gen 13374
gen 13375
gen 13376
gen 13377
gen 13378
mp 1236 13208 13379
intro 13380
intro 4277
mp 901 2429 13382
spec 181 5 2429
imp 108 12547
imp 1741 13385
spec 12552 1 12553
spec 13386 5 13387
mp 186 13388 2429
mp 204 13389 2429
mp 6369 13384 13390
intro 13391
dne 13392
intro 13393
mp 1036 13383 13394
intro 13395
intro 13396
gen 13397
gen 13398
mp 1042 13381 13399
intro 13400
imp 358 350
spec 206 5 2429
spec 13402 1 13403
mp 200 13404 2429
imp 2113 89
all 13406
imp 13407 89
spec 13406 1 2429
intro 2429
mp 890 2429 13410
mp 117 2429 2429
intro 13412
dne 13413
intro 13414
mp 891 13411 13415
intro 13416
mp 894 13409 13417
intro 13418
mp 13408 2429 13419
intro 13420
gen 13421
mp 203 13405 13422
intro 13423
dne 13424
mp 897 2429 13425
intro 13426
+ 1 0
= 13428 5
imp 204 13429
imp 108 900
imp 13431 89
imp 13430 13432
imp 13433 89
spec 895 0 2429
= 6402 1
spec 214 1 2429
spec 213 5 13437
mp 204 13438 2429
mp 108 13439 2429
add0 1
law 13441
subst 13436 1 5 13440 13442
intro 13443
mp 13430 2429 13444
mp 13431 13445 13382
intro 13446
mp 13434 13435 13447
intro 13448
mp 897 2429 13449
intro 13450
mp 200 13427 13451
intro 13452
dne 13453
gen 13454
gen 13455
mp 899 13401 13456
intro 13457
imp 1378 89
all 13459
imp 13460 89
imp 888 13461
all 13462
imp 1351 89
all 13464
imp 13465 89
ind 888
spec 13464 51 2429
mp 301 13468 2429
intro 13469
mp 13466 13467 13470
imp 7872 89
all 13472
imp 13473 89
spec 13472 58 2429
* 634 112
s 13476
+ 13477 1
= 13478 7847
imp 13479 89
all 13480
imp 13481 89
+ 7852 13476
= 17 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13482 13488
imp 13489 89
imp 13490 89
imp 7845 13491
imp 13492 89
imp 13493 89
imp 247 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 1412 13502
spec 884 5 2429
spec 13503 1 13504
mp 843 13505 2429
mp 882 13475 13506
intro 13507
mp 13474 2429 13508
intro 13509
gen 13510
mp 887 2429 13511
intro 13512
dne 13513
intro 13514
gen 13515
mp 13463 13471 13516
mp 889 13458 13517
intro 13518
* 634 127
s 13520
+ 13521 1
= 13522 7847
imp 13523 89
all 13524
imp 13525 89
+ 7852 13520
= 17 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 13526 13532
imp 13533 89
imp 13534 89
imp 7845 13535
imp 13536 89
imp 13537 89
imp 247 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
* 844 435
s 13547
+ 13548 1
= 13549 12180
imp 13550 89
all 13551
imp 13552 89
+ 12185 13547
= 17 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13553 13559
imp 13560 89
imp 13561 89
imp 12178 13562
imp 13563 89
imp 13564 89
imp 247 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
= 7 452
imp 13574 89
all 13575
imp 13576 89
* 1 452
+ 13578 5
= 583 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
imp 13586 266
imp 12175 13587
all 13588
all 13589
imp 13590 89
imp 13561 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
all 13597
imp 599 266
imp 12250 13599
all 13600
all 13601
imp 13602 89
imp 12268 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
* 369 17
= 794 763
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 760 13617
imp 13618 89
imp 13619 266
imp 754 13620
all 13621
all 13622
imp 13623 89
imp 750 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
all 13632
all 13633
spec 786 5 2429
spec 13634 1 13635
spec 784 369 13636
spec 13611 13612 13637
* 948 583
s 13639
+ 13640 1
= 13641 12255
imp 13642 89
all 13643
imp 13644 89
+ 12260 13639
= 17 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13645 13651
imp 13652 89
imp 13653 89
imp 12253 13654
imp 13655 89
imp 13656 89
imp 247 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
* 913 590
s 13666
+ 13667 1
= 13668 5192
imp 13669 89
all 13670
imp 13671 89
+ 5197 13666
= 17 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 89
imp 5190 13681
imp 13682 89
imp 13683 89
imp 247 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
= 112 240
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 238 13697
imp 13698 89
= 435 278
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 276 13704
imp 13705 89
imp 12386 13706
imp 12250 13707
all 13708
all 13709
= 112 13646
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13645 13715
imp 13716 89
imp 13717 89
imp 13710 13718
imp 13719 89
imp 13720 89
imp 13699 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
spec 13690 5 2429
spec 13724 1 2429
= 232 12837
imp 13729 89
all 13730
imp 13731 89
+ 12842 51
= 127 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13732 13738
imp 13739 89
= 302 844
imp 13741 89
all 13742
imp 13743 89
= 302 948
imp 13745 89
all 13746
imp 13747 89
* 51 127
s 13749
= 7 13750
imp 13751 89
all 13752
imp 13753 89
* 1 13750
+ 13755 5
= 435 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13754 13761
imp 13762 89
imp 13763 12834
imp 13748 13764
spec 13589 0 2429
spec 13765 51 13766
spec 306 435 2429
mp 13744 13767 13768
mp 13740 13769 2429
mp 247 2429 13770
= 5 590
imp 13772 89
* 270 435
s 13774
= 269 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 267
= 583 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
= 5173 913
imp 13789 89
all 13790
imp 13791 89
= 4120 1053
imp 13793 89
all 13794
imp 13795 89
* 4119 583
s 13797
= 7 13798
imp 13799 89
all 13800
imp 13801 89
* 1 13798
+ 13803 5
= 590 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13802 13809
imp 13810 89
* 4119 127
s 13812
= 7 13813
imp 13814 89
all 13815
imp 13816 89
* 1 13813
+ 13818 5
= 435 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13817 13824
imp 13825 89
imp 13811 13826
imp 13796 13827
imp 770 13586
imp 5187 13829
all 13830
spec 13831 6 2429
spec 13828 58 13832
= 4120 6
imp 13834 89
all 13835
imp 13836 89
imp 12547 13837
spec 175 6 2429
spec 13838 590 13839
mp 979 13840 2429
mp 13792 13833 13841
= 736 794
imp 13843 89
all 13844
imp 13845 89
* 369 583
s 13847
= 7 13848
imp 13849 89
all 13850
imp 13851 89
* 1 13848
+ 13853 5
= 590 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13852 13859
imp 13860 89
= 12502 13798
imp 13862 89
all 13863
imp 13864 89
+ 13803 11962
= 590 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
imp 13861 13873
imp 13846 13874
* 270 590
s 13876
= 269 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 267
= 761 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 770 13890
imp 908 13891
all 13892
spec 13893 5 2429
spec 13875 1 13894
mp 979 13895 2429
all 13831
imp 1927 804
all 13898
all 13899
= 736 1053
imp 13901 89
all 13902
imp 13903 89
imp 695 13861
imp 13904 13905
imp 13900 13906
* 168 794
s 13908
= 7 13909
imp 13910 89
all 13911
imp 13912 89
* 1 13909
+ 13914 5
= 904 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13913 13920
imp 13921 89
imp 13922 770
imp 1593 13923
all 13924
all 13925
imp 13586 770
imp 5187 13927
imp 13926 13928
all 13929
* 168 904
s 13931
= 7 13932
imp 13933 89
all 13934
imp 13935 89
* 1 13932
+ 13937 5
= 1045 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13936 13943
imp 13944 89
imp 13945 803
imp 582 13946
all 13947
all 13948
imp 599 803
imp 811 13950
imp 13949 13951
all 13952
all 13953
* 168 1045
s 13955
= 7 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 5
= 1166 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
= 904 592
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 589 13974
imp 13975 89
imp 13969 13976
imp 582 13977
all 13978
all 13979
= 761 714
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 712 13985
imp 13986 89
imp 13987 13922
imp 811 13988
imp 13980 13989
all 13990
all 13991
all 13992
* 168 1166
s 13994
= 7 13995
imp 13996 89
all 13997
imp 13998 89
* 1 13995
+ 14000 5
= 1129 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13999 14006
imp 14007 89
imp 14008 599
imp 582 14009
all 14010
all 14011
imp 818 13945
imp 811 14013
imp 14012 14014
all 14015
all 14016
all 14017
all 14018
= 1158 796
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 793 14024
imp 14025 89
imp 14026 599
imp 582 14027
all 14028
all 14029
= 1166 592
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 589 14035
imp 14036 89
imp 818 14037
imp 811 14038
imp 14030 14039
all 14040
all 14041
all 14042
all 14043
all 14044
spec 827 435 2429
spec 14045 127 14046
spec 14019 112 14047
spec 13993 17 14048
spec 13954 948 14049
spec 13930 5 14050
spec 13907 1 14051
mp 13897 14052 2429
mp 12175 14053 2429
mp 266 14054 2429
mp 13586 13896 14055
mp 13788 13842 14056
intro 14057
= 25 761
imp 14059 89
all 14060
imp 14061 89
imp 3360 89
imp 14063 12547
imp 121 14064
spec 210 5 2429
spec 14065 590 14066
= 736 6
imp 14068 89
all 14069
imp 14070 89
imp 14071 121
spec 338 5 2429
spec 14072 590 14073
mp 12175 14074 2429
mp 14062 14067 14075
mp 13773 14076 2429
mp 979 14058 14077
mp 285 2429 14078
intro 14079
* 6 17
s 14081
+ 14082 1
s 6
* 14084 127
s 14085
= 14083 14086
imp 14087 89
all 14088
imp 14089 89
* 1 14086
+ 14091 14081
= 435 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14090 14097
imp 14098 89
subst 3310 5 590 2429 3396
+ 1055 1
* 1931 127
s 14102
= 14101 14103
imp 14104 89
all 14105
imp 14106 89
* 1 14103
+ 14108 1054
= 435 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14107 14114
imp 14115 89
= 7 8033
imp 14117 89
all 14118
imp 14119 89
* 1 8033
+ 14121 5
= 127 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
= 1107 8033
imp 14130 89
all 14131
imp 14132 89
+ 14121 590
= 127 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14133 14139
imp 14140 89
= 4985 8060
imp 14142 89
all 14143
imp 14144 89
* 1 8060
+ 14146 761
= 435 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 14145 14152
imp 14153 89
= 7 8060
imp 14155 89
all 14156
imp 14157 89
+ 14146 5
= 435 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14158 14164
imp 14165 89
imp 14166 11772
imp 14154 14167
= 169 8087
imp 14169 89
all 14170
imp 14171 89
* 1 8087
+ 14173 17
= 583 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14172 14179
imp 14180 89
= 7 8087
imp 14182 89
all 14183
imp 14184 89
+ 14173 5
= 583 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14185 14191
imp 14192 89
imp 14193 104
imp 14181 14194
all 14195
= 169 13848
imp 14197 89
all 14198
imp 14199 89
+ 13853 17
= 590 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
imp 13861 104
imp 14208 14209
all 14210
all 14211
= 761 533
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 531 14217
imp 14218 89
= 761 688
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 687 14224
imp 14225 89
imp 14226 104
imp 14219 14227
all 14228
all 14229
all 14230
spec 701 112 2429
spec 14231 17 14232
spec 14212 590 14233
spec 14196 583 14234
spec 14168 1 14235
* 913 435
s 14237
= 1107 14238
imp 14239 89
all 14240
imp 14241 89
* 1 14238
+ 14243 590
= 583 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14242 14249
imp 14250 89
= 4985 913
imp 14252 89
all 14253
imp 14254 89
= 5751 1053
imp 14256 89
all 14257
imp 14258 89
* 1053 583
s 14260
= 7 14261
imp 14262 89
all 14263
imp 14264 89
* 1 14261
+ 14266 5
= 590 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14265 14272
imp 14273 89
imp 14274 14166
imp 14259 14275
spec 13831 590 2429
spec 14276 583 14277
spec 92 948 2429
mp 14255 14278 14279
mp 14251 14280 2429
mp 14141 14236 14281
= 169 496
imp 14283 89
all 14284
imp 14285 89
* 1 496
+ 14287 17
= 435 14288
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 14286 14293
imp 14294 89
subst 14295 5 590 2429 2429
mp 14129 14282 14296
subst 14116 583 1 14297 2429
subst 14099 590 5 14100 14298
mp 285 2429 14299
intro 14300
mp 13773 14080 14301
intro 14302
dne 14303
intro 14304
intro 14305
gen 14306
gen 14307
mp 12178 2429 14308
mp 13561 14309 2429
intro 14310
mp 13564 13771 14311
intro 14312
mp 13567 13728 14313
intro 14314
mp 13726 13727 14315
intro 14316
intro 14317
mp 13590 2429 2429
intro 14319
intro 14320
mp 13592 2429 14321
intro 14322
dne 14323
mp 13590 14318 14324
intro 14325
mp 13561 2429 2429
intro 14327
intro 14328
mp 13592 2429 14329
intro 14330
dne 14331
mp 13561 14326 14332
intro 14333
mp 13593 14334 2429
mp 13692 2429 14335
intro 14336
gen 14337
mp 13595 2429 14338
intro 14339
dne 14340
mp 13665 2429 14341
intro 14342
gen 14343
mp 13598 13638 14344
intro 14345
dne 14346
intro 14347
mp 750 2429 2429
intro 14349
intro 14350
mp 833 2429 14351
intro 14352
dne 14353
mp 750 14348 14354
intro 14355
mp 831 2429 2429
intro 14357
intro 14358
mp 833 2429 14359
intro 14360
dne 14361
mp 831 14356 14362
intro 14363
mp 834 2429 2429
intro 14365
intro 14366
mp 836 2429 14367
intro 14368
dne 14369
mp 834 14364 14370
intro 14371
mp 836 2429 12785
intro 14373
dne 14374
mp 247 14372 14375
intro 14376
mp 837 14377 2429
mp 13573 2429 14378
intro 14379
gen 14380
mp 839 2429 14381
intro 14382
dne 14383
mp 13546 2429 14384
intro 14385
gen 14386
mp 842 2429 14387
intro 14388
dne 14389
intro 14390
gen 14391
gen 14392
mp 885 13519 14393
intro 14394
* 369 590
s 14396
= 7 14397
imp 14398 89
all 14399
imp 14400 89
* 1 14397
+ 14402 5
= 761 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 14401 14408
imp 14409 89
imp 14410 89
all 14411
imp 803 89
all 14413
imp 14414 89
= 904 259
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 257 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
all 14425
spec 406 583 2429
spec 14426 435 14427
spec 14415 5 14428
= 169 14397
imp 14430 89
all 14431
imp 14432 89
+ 14402 17
= 761 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
* 632 761
s 14442
= 7 14443
imp 14444 89
all 14445
imp 14446 89
* 1 14443
+ 14448 5
= 794 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14447 14454
imp 14455 89
* 632 583
s 14457
= 169 14458
imp 14459 89
all 14460
imp 14461 89
* 1 14458
+ 14463 17
= 590 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14462 14469
imp 14470 89
= 7 14458
imp 14472 89
all 14473
imp 14474 89
+ 14463 5
= 590 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14483 104
imp 14471 14484
* 634 590
s 14486
= 169 14487
imp 14488 89
all 14489
imp 14490 89
* 1 14487
+ 14492 17
= 761 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14491 14498
imp 14499 89
= 7 14487
imp 14501 89
all 14502
imp 14503 89
+ 14492 5
= 761 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14504 14510
imp 14511 89
imp 14512 104
imp 14500 14513
all 14514
* 369 761
s 14516
= 169 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 17
= 794 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
= 7 14517
imp 14531 89
all 14532
imp 14533 89
+ 14522 5
= 794 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14534 14540
imp 14541 89
imp 14542 104
imp 14530 14543
all 14544
all 14545
= 904 533
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 531 14551
imp 14552 89
= 904 688
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 687 14558
imp 14559 89
imp 14560 104
imp 14553 14561
all 14562
all 14563
all 14564
spec 701 435 2429
spec 14565 127 14566
spec 14546 17 14567
spec 14515 1 14568
spec 14485 5 14569
imp 14456 14483
imp 1587 14571
imp 754 13923
all 14573
spec 14574 17 2429
spec 14572 1 14575
mp 1921 14576 2429
mp 14410 14577 2429
mp 12501 14570 14578
mp 12673 14579 2429
subst 14456 1 5 14580 2429
mp 14441 2429 14581
intro 14582
gen 14583
mp 14412 14429 14584
intro 14585
dne 14586
intro 14587
intro 14588
intro 14589
gen 14590
gen 14591
gen 14592
gen 14593
gen 14594
gen 14595
gen 14596
mp 828 14395 14597
intro 14598
imp 434 354
imp 315 14600
all 14601
+ 435 17
+ 14603 1
= 14604 5
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14602 14609
imp 14610 89
imp 14611 89
imp 315 14612
imp 14613 89
imp 14614 89
all 14615
+ 1781 1
= 14617 5
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 357 14622
imp 14623 89
imp 14624 89
imp 315 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
spec 367 113 2429
spec 14630 5 14631
imp 803 266
imp 1382 14633
all 14634
all 14635
imp 14636 89
imp 1435 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 770 721
imp 754 14646
all 14647
all 14648
imp 14649 89
all 14650
imp 3969 354
imp 315 14652
all 14653
imp 803 721
imp 1382 14655
all 14656
all 14657
imp 14658 89
all 14659
imp 14660 89
imp 2497 14661
imp 14654 14662
imp 315 14663
imp 13922 721
imp 582 14665
all 14666
all 14667
imp 14668 89
all 14669
imp 14670 89
imp 2243 14671
imp 357 14672
imp 315 14673
all 14674
= 1045 592
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 589 14680
imp 14681 89
imp 14682 721
imp 582 14683
all 14684
all 14685
imp 14686 89
all 14687
imp 14688 89
imp 2722 14689
imp 357 14690
imp 315 14691
all 14692
all 14693
spec 734 127 2429
spec 14694 112 14695
spec 14675 17 14696
spec 14664 1 14697
mp 315 14698 2429
mp 14602 14699 2429
= 2357 14603
imp 14701 89
all 14702
imp 14703 89
= 1114 1781
imp 14705 89
all 14706
imp 14707 89
imp 14621 2497
imp 14708 14709
= 2239 17
imp 14711 89
all 14712
imp 14713 89
imp 108 2243
imp 14714 14715
all 14716
spec 125 127 2429
spec 14717 9342 14718
spec 14710 1 14719
= 9342 9342
spec 14702 5 2429
refl 9342
law 14723
mp 14721 14722 14724
intro 14725
mp 14704 14720 14726
mp 14608 14727 2429
mp 2361 14700 14728
imp 13922 266
imp 979 14730
all 14731
all 14732
imp 14733 89
imp 6425 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
= 633 13477
imp 14743 89
all 14744
imp 14745 89
* 1 13477
+ 14747 127
= 5 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14746 14753
imp 14754 89
= 127 13579
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 13577 14760
imp 14761 89
= 112 13579
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 13577 14767
imp 14768 89
imp 14762 14769
imp 1382 14770
all 14771
all 14772
imp 14773 89
imp 14755 14774
imp 14775 89
imp 14776 89
all 14777
imp 3969 487
imp 315 14779
all 14780
= 8 583
imp 14782 89
all 14783
imp 14784 89
imp 14785 568
imp 315 14786
all 14787
* 844 127
s 14789
= 169 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 17
= 5 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
= 435 592
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 589 14808
imp 14809 89
imp 14810 606
imp 979 14811
all 14812
all 14813
imp 14814 89
imp 14803 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 350 14820
imp 14788 14821
imp 564 14822
imp 350 439
imp 315 14824
all 14825
= 5 12666
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 12665 14831
imp 14832 89
= 583 763
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 760 14838
imp 14839 89
= 112 763
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 760 14845
imp 14846 89
imp 14840 14847
imp 582 14848
all 14849
all 14850
imp 14851 89
imp 14833 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 434 14857
imp 14826 14858
imp 430 14859
all 14860
spec 622 1 2429
spec 621 5 14862
spec 14861 112 14863
spec 14823 17 14864
mp 311 14865 2429
mp 14781 14866 2429
= 14617 17
imp 14868 89
all 14869
imp 14870 89
= 113 1781
imp 14872 89
all 14873
imp 14874 89
= 128 5464
imp 14876 89
all 14877
imp 14878 89
+ 5464 1
= 14880 5
imp 14881 89
all 14882
imp 14883 89
imp 14884 706
imp 14879 14885
imp 108 2361
imp 3579 14887
all 14888
spec 125 17 2429
spec 14889 14603 14890
spec 14886 5 14891
+ 17 435
= 14893 14603
spec 14873 435 2429
= 113 3949
spec 15 17 2429
spec 14896 435 14897
mp 14894 14895 14898
intro 14899
mp 14875 14892 14900
mp 14871 14901 2429
mp 117 14867 14902
= 3311 950
imp 14904 89
all 14905
imp 14906 89
+ 955 583
= 17 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 14907 14913
imp 14914 89
imp 13945 266
imp 944 14916
all 14917
all 14918
imp 14919 89
imp 14915 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
spec 14926 1 2429
imp 803 14769
imp 1382 14930
all 14931
all 14932
imp 14933 89
imp 14755 14934
imp 14935 89
spec 14737 17 2429
mp 14755 2429 2429
= 435 13854
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 13852 14943
imp 14944 89
= 127 13854
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 13852 14950
imp 14951 89
imp 14945 14952
imp 5049 14953
= 435 763
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 760 14959
imp 14960 89
imp 14840 14961
imp 944 14962
all 14963
spec 14964 5 2429
spec 14954 1 14965
mp 1382 14966 2429
* 369 794
s 14968
= 7 14969
imp 14970 89
all 14971
imp 14972 89
* 1 14969
+ 14974 5
= 904 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14973 14980
imp 14981 89
imp 14982 14945
imp 5049 14983
imp 13945 14840
imp 944 14985
all 14986
spec 14987 5 2429
spec 14984 1 14988
mp 1382 14989 2429
mp 803 14990 2429
mp 14762 14967 14991
intro 14992
intro 14993
gen 14994
gen 14995
mp 14933 14938 14996
intro 14997
mp 14936 14937 14998
intro 14999
mp 14739 14929 15000
intro 15001
intro 15002
mp 14773 2429 2429
intro 15004
intro 15005
mp 14775 2429 15006
intro 15007
dne 15008
mp 14773 15003 15009
intro 15010
intro 14938
intro 15012
mp 14775 2429 15013
intro 15014
dne 15015
mp 14755 15011 15016
intro 15017
mp 14776 15018 2429
mp 14928 2429 15019
intro 15020
gen 15021
mp 14778 14903 15022
intro 15023
dne 15024
mp 14742 2429 15025
intro 15026
gen 15027
mp 14651 14729 15028
intro 15029
dne 15030
intro 15031
mp 14608 2429 2429
intro 15033
intro 15034
mp 14610 2429 15035
intro 15036
dne 15037
mp 14608 15032 15038
intro 15039
mp 14602 2429 2429
intro 15041
intro 15042
mp 14610 2429 15043
intro 15044
dne 15045
mp 14602 15040 15046
intro 15047
mp 14611 2429 2429
intro 15049
intro 15050
mp 14613 2429 15051
intro 15052
dne 15053
mp 14611 15048 15054
intro 15055
mp 315 2429 2429
intro 15057
intro 15058
mp 14613 2429 15059
intro 15060
dne 15061
mp 315 15056 15062
intro 15063
mp 14614 15064 2429
mp 14645 2429 15065
intro 15066
gen 15067
mp 14616 14632 15068
intro 15069
dne 15070
gen 15071
gen 15072
gen 15073
gen 15074
mp 787 14599 15075
intro 15076
imp 770 14769
imp 3822 15078
all 15079
all 15080
imp 15081 89
all 15082
imp 15083 89
imp 350 15084
all 15085
spec 15085 5 2429
spec 92 5 2429
mp 6374 15087 15088
intro 15089
= 169 632
imp 15091 89
all 15092
imp 15093 89
imp 15094 15078
all 15095
all 15096
imp 15097 89
all 15098
imp 15099 89
imp 494 15100
imp 15085 15101
all 15102
imp 251 722
all 15104
all 15105
imp 15106 89
all 15107
imp 15108 89
imp 12955 15109
ind 15085
= 0 259
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 257 15116
imp 15117 89
imp 13586 15118
imp 251 15119
all 15120
all 15121
spec 15107 0 2429
imp 97 12547
imp 12988 15124
spec 12552 0 12553
spec 15125 5 15126
mp 251 15127 2429
spec 97 5 2429
mp 12955 15128 15129
mp 6369 13384 15130
intro 15131
dne 15132
intro 15133
intro 15134
gen 15135
gen 15136
mp 15122 15123 15137
intro 15138
intro 15139
mp 15110 15111 15140
mp 350 2429 2429
= 169 634
imp 15143 89
all 15144
imp 15145 89
imp 803 606
imp 15146 15147
all 15148
all 15149
imp 15150 89
all 15151
imp 15152 89
imp 13861 89
all 15154
imp 770 89
all 15156
imp 15157 89
= 794 259
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 257 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
all 15168
spec 406 435 2429
spec 15169 127 15170
spec 15158 5 15171
imp 13922 14847
imp 848 15173
all 15174
all 15175
imp 15176 89
all 15177
imp 15178 89
* 632 435
s 15180
= 169 15181
imp 15182 89
all 15183
imp 15184 89
* 1 15181
+ 15186 17
= 5 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15185 15192
imp 15193 89
imp 14961 14847
imp 754 15195
all 15196
all 15197
imp 15198 89
imp 15194 15199
imp 15200 89
imp 15201 89
all 15202
= 302 435
imp 15204 89
all 15205
imp 15206 89
= 59 583
imp 15208 89
all 15209
imp 15210 89
imp 3969 15211
imp 315 15212
all 15213
* 634 583
s 15215
= 169 15216
imp 15217 89
all 15218
imp 15219 89
* 1 15216
+ 15221 17
= 5 15222
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 15220 15227
imp 15228 89
= 583 796
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 793 15234
imp 15235 89
= 112 796
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 793 15241
imp 15242 89
imp 15236 15243
imp 1382 15244
all 15245
all 15246
imp 15247 89
imp 15229 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 3969 15253
imp 15214 15254
imp 15207 15255
= 302 583
imp 15257 89
all 15258
imp 15259 89
= 59 590
imp 15261 89
all 15262
imp 15263 89
imp 350 15264
imp 315 15265
all 15266
= 5 14434
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 14433 15272
imp 15273 89
= 590 13915
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 13913 15279
imp 15280 89
= 112 13915
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 13913 15286
imp 15287 89
imp 15281 15288
imp 582 15289
all 15290
all 15291
imp 15292 89
imp 15274 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 14785 15298
imp 15267 15299
imp 15260 15300
all 15301
= 761 592
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 589 15307
imp 15308 89
imp 15309 606
imp 582 15310
all 15311
all 15312
imp 15313 89
imp 578 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 350 15319
imp 571 15320
imp 564 15321
all 15322
all 15323
spec 622 5 2429
spec 15324 112 15325
spec 15302 17 15326
spec 15256 1 15327
mp 430 15328 2429
= 8 590
imp 15330 89
all 15331
imp 15332 89
imp 15333 15211
imp 315 15334
spec 15335 1 2429
mp 315 15336 2429
imp 2361 108
imp 4399 15338
spec 125 1 2429
spec 124 112 15340
spec 15339 435 15341
mp 434 15342 2429
mp 4732 15343 2429
mp 14785 15337 15344
intro 15345
intro 15346
gen 15347
mp 442 15329 15348
= 2239 127
imp 15350 89
all 15351
imp 15352 89
imp 2722 108
imp 14062 15354
spec 124 583 15340
spec 15355 112 15356
* 632 590
s 15358
= 7 15359
imp 15360 89
all 15361
imp 15362 89
* 1 15359
+ 15364 5
= 761 15365
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 15363 15370
imp 15371 89
= 8 761
imp 15373 89
all 15374
imp 15375 89
imp 15372 15376
= 8 794
imp 15378 89
all 15379
imp 15380 89
imp 803 15381
all 15382
= 8 904
imp 15384 89
all 15385
imp 15386 89
imp 14422 15387
all 15388
all 15389
spec 627 583 2429
spec 15390 435 15391
spec 15383 17 15392
spec 15377 1 15393
mp 13861 15394 2429
mp 15333 15357 15395
mp 15353 15396 2429
mp 434 15349 15397
imp 13945 15243
imp 7842 15399
all 15400
all 15401
imp 15402 89
all 15403
imp 15404 89
spec 15403 1 2429
= 5 435
imp 15407 89
= 736 590
imp 15409 89
all 15410
imp 15411 89
= 583 14535
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 14534 15417
imp 15418 89
= 127 14535
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 14534 15424
imp 15425 89
imp 15419 15426
imp 15412 15427
= 435 13915
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 13913 15433
imp 15434 89
imp 15281 15435
imp 979 15436
all 15437
spec 15438 5 2429
spec 15428 1 15439
mp 754 15440 2429
* 369 904
s 15442
= 7 15443
imp 15444 89
all 15445
imp 15446 89
* 1 15443
+ 15448 5
= 1045 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15447 15454
imp 15455 89
imp 15456 15419
imp 15412 15457
imp 13969 15281
imp 979 15459
all 15460
spec 15461 5 2429
spec 15458 1 15462
mp 754 15463 2429
mp 13922 15464 2429
mp 14961 15441 15465
intro 15466
spec 14065 435 14066
spec 14072 435 14073
mp 848 15469 2429
mp 4500 15468 15470
mp 15408 15471 2429
mp 754 15467 15472
mp 14847 2429 15473
intro 15474
* 6 761
s 15476
= 169 15477
imp 15478 89
all 15479
imp 15480 89
* 1 15477
+ 15482 17
= 127 15483
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15481 15488
imp 15489 89
subst 3310 5 435 2429 3396
* 844 794
s 15492
= 7 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 5
= 904 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
* 948 761
s 15507
= 7 15508
imp 15509 89
all 15510
imp 15511 89
* 1 15508
+ 15513 5
= 127 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15512 15519
imp 15520 89
= 633 15493
imp 15522 89
all 15523
imp 15524 89
+ 15498 127
= 904 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 15525 15531
imp 15532 89
* 948 904
s 15534
= 912 15535
imp 15536 89
all 15537
imp 15538 89
* 1 15535
+ 15540 435
= 1045 15541
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
imp 15539 15546
imp 15547 89
= 7 15535
imp 15549 89
all 15550
imp 15551 89
+ 15540 5
= 1045 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15552 15558
imp 15559 89
imp 15560 6775
imp 15548 15561
* 913 1045
s 15563
= 169 15564
imp 15565 89
all 15566
imp 15567 89
* 1 15564
+ 15569 17
= 1166 15570
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 15568 15575
imp 15576 89
= 7 15564
imp 15578 89
all 15579
imp 15580 89
+ 15569 5
= 1166 15582
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 15581 15587
imp 15588 89
imp 15589 104
imp 15577 15590
all 15591
* 369 1166
s 15593
= 169 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 17
= 1129 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
= 7 15594
imp 15608 89
all 15609
imp 15610 89
+ 15599 5
= 1129 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
imp 15619 104
imp 15607 15620
all 15621
all 15622
= 1158 533
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 531 15628
imp 15629 89
= 1158 688
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 687 15635
imp 15636 89
imp 15637 104
imp 15630 15638
all 15639
all 15640
all 15641
spec 701 794 2429
spec 15642 761 15643
spec 15623 435 15644
spec 15592 112 15645
spec 15562 1 15646
mp 15533 15647 2429
mp 15506 15648 2429
subst 15521 112 1 15649 2429
intro 15650
* 6 904
s 15652
= 169 15653
imp 15654 89
all 15655
imp 15656 89
* 1 15653
+ 15658 17
= 1045 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15657 15664
imp 15665 89
subst 11812 435 5 15491 11873
subst 15666 5 435 15667 2429
mp 15506 15651 15668
subst 15490 435 5 15491 15669
mp 14847 2429 15670
intro 15671
mp 15408 15475 15672
intro 15673
dne 15674
intro 15675
intro 15676
gen 15677
gen 15678
mp 15176 15406 15679
intro 15680
intro 15681
mp 15198 2429 2429
intro 15683
intro 15684
mp 15200 2429 15685
intro 15686
dne 15687
mp 15198 15682 15688
intro 15689
mp 15194 2429 2429
intro 15691
intro 15692
mp 15200 2429 15693
intro 15694
dne 15695
mp 15194 15690 15696
intro 15697
mp 15201 15698 2429
mp 15405 2429 15699
intro 15700
gen 15701
mp 15203 15398 15702
intro 15703
dne 15704
mp 15179 2429 15705
intro 15706
gen 15707
mp 15155 15172 15708
intro 15709
dne 15710
mp 15153 2429 15711
intro 15712
gen 15713
mp 15083 15142 15714
intro 15715
dne 15716
intro 15717
= 25 168
imp 15719 89
all 15720
imp 15721 89
imp 186 108
imp 15722 15723
spec 124 193 15340
spec 15724 17 15725
spec 102 1 2429
mp 102 15726 15727
mp 494 15728 2429
mp 350 15718 15729
intro 15730
intro 15731
gen 15732
mp 15103 15141 15733
mp 15086 15090 15734
intro 15735
intro 15736
intro 15737
gen 15738
gen 15739
gen 15740
gen 15741
mp 735 15077 15742
intro 15743
+ 541 5
= 15745 435
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 687 15750
imp 15751 89
+ 541 17
= 15753 435
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 531 15758
imp 15759 89
= 736 15181
imp 15761 89
all 15762
imp 15763 89
* 15181 1
+ 15765 112
= 15766 583
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
imp 15764 15771
imp 15772 89
= 7 15181
imp 15774 89
all 15775
imp 15776 89
+ 15765 5
= 15778 583
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15777 15783
imp 15784 89
imp 15785 3360
imp 15773 15786
* 15216 1
+ 15788 17
= 15789 590
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15220 15794
imp 15795 89
= 7 15216
imp 15797 89
all 15798
imp 15799 89
+ 15788 5
= 15801 590
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15800 15806
imp 15807 89
imp 15808 104
imp 15796 15809
all 15810
= 658 761
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 657 15816
imp 15817 89
= 375 761
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 373 15823
imp 15824 89
imp 15825 104
imp 15818 15826
all 15827
all 15828
spec 677 127 2429
spec 15829 252 15830
spec 15811 5 15831
spec 15787 1 15832
+ 15186 5
= 583 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15777 15839
imp 15840 89
imp 15841 15785
* 585 1
+ 15843 5
= 15844 590
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 589 15849
imp 15850 89
imp 599 15851
all 15852
= 761 259
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 257 15858
imp 15859 89
= 389 761
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 257 15865
imp 15866 89
imp 15860 15867
all 15868
all 15869
spec 682 127 2429
spec 15870 112 15871
spec 15853 17 15872
spec 15842 5 15873
mp 540 15874 2429
mp 15760 15833 15875
spec 15842 1 15873
mp 695 15877 2429
mp 15752 15876 15878
intro 15879
intro 15880
gen 15881
gen 15882
gen 15883
gen 15884
gen 15885
mp 702 15744 15886
intro 15887
mp 257 2429 2429
intro 15889
intro 15890
mp 265 2429 15891
intro 15892
dne 15893
mp 257 2429 15894
mp 263 2429 2429
intro 15896
intro 15897
mp 265 2429 15898
intro 15899
dne 15900
spec 15755 1 2429
* 499 5
+ 15903 17
= 15904 1
subst 11877 127 259 2429 12014
= 15904 42
= 541 532
spec 66 253 2429
spec 15908 1 15909
refl 389
law 15911
subst 15907 388 258 15910 15912
subst 15905 259 127 15906 15913
mp 390 15902 15914
intro 15915
mp 15757 2429 15916
intro 15917
gen 15918
mp 262 15901 15919
intro 15920
dne 15921
mp 393 15895 15922
intro 15923
intro 15924
gen 15925
gen 15926
gen 15927
gen 15928
mp 683 15888 15929
intro 15930
imp 644 89
all 15932
+ 639 17
= 640 15934
= 11991 3949
imp 15936 6688
spec 11999 17 12000
spec 15937 639 15938
+ 9182 127
= 15940 1
+ 8027 112
+ 9182 112
= 15942 15943
imp 350 3360
imp 121 15945
spec 214 5 2429
spec 15946 1 15947
= 736 634
imp 15949 89
all 15950
imp 15951 89
+ 1386 112
= 15953 583
+ 8027 127
= 15955 583
imp 15956 204
imp 15954 15957
imp 4790 15958
+ 983 127
= 15960 590
+ 9585 435
= 15962 590
imp 15963 204
imp 15961 15964
imp 4921 15965
all 15966
= 3311 913
imp 15968 89
all 15969
imp 15970 89
+ 949 435
= 15972 761
+ 9425 17
= 15974 761
imp 15975 204
imp 15973 15976
imp 15971 15977
all 15978
all 15979
+ 914 112
= 15981 794
* 913 1
+ 15983 17
= 15984 794
imp 15985 204
imp 15982 15986
imp 5847 15987
all 15988
all 15989
all 15990
= 640 904
= 643 904
imp 15993 204
imp 15992 15994
imp 638 15995
all 15996
all 15997
all 15998
all 15999
spec 652 435 2429
spec 16000 127 16001
spec 15991 17 16002
spec 15980 112 16003
spec 15967 1 16004
spec 15959 5 16005
mp 15952 16006 2429
mp 644 16007 2429
mp 641 16008 2429
mp 108 15948 16009
= 15940 583
= 15942 583
imp 16012 350
imp 16011 16013
imp 5462 16014
+ 983 435
= 16016 590
+ 9585 127
= 16018 590
imp 16019 204
imp 16017 16020
imp 5589 16021
all 16022
+ 949 583
= 16024 761
imp 16025 15976
imp 5719 16026
all 16027
all 16028
spec 15991 112 16002
spec 16029 17 16030
spec 16023 5 16031
spec 16015 1 16032
mp 638 16033 2429
mp 641 16034 2429
mp 644 16035 2429
mp 204 16010 16036
subst 3310 5 1 16037 3396
subst 3400 1 5 16038 3512
refl 15934
law 16040
subst 15944 5 1 16039 16041
= 1 15953
refl 643
law 16044
subst 16043 643 435 2429 16045
subst 11861 643 15934 16042 16046
subst 15941 435 15934 16047 2429
mp 15935 15939 16048
mp 5287 2429 16049
intro 16050
gen 16051
mp 15933 2429 16052
intro 16053
dne 16054
mp 37 2429 16055
intro 16056
gen 16057
mp 661 2429 16058
intro 16059
dne 16060
intro 16061
mp 669 2429 2429
intro 16063
intro 16064
mp 671 2429 16065
intro 16066
dne 16067
mp 669 16062 16068
intro 16069
mp 373 2429 2429
intro 16071
intro 16072
mp 671 2429 16073
intro 16074
dne 16075
mp 373 16070 16076
intro 16077
mp 672 16078 2429
intro 16079
mp 662 2429 2429
intro 16081
intro 16082
mp 664 2429 16083
intro 16084
dne 16085
mp 662 16080 16086
intro 16087
mp 657 2429 2429
intro 16089
intro 16090
mp 664 2429 16091
intro 16092
dne 16093
mp 657 16088 16094
intro 16095
mp 665 16096 2429
intro 16097
intro 16098
gen 16099
gen 16100
gen 16101
gen 16102
mp 678 15931 16103
intro 16104
s 15940
+ 16106 1
= 16107 15940
imp 16108 89
all 16109
imp 16110 89
spec 181 640 2429
+ 15953 1
= 16113 15940
imp 16114 89
all 16115
imp 16116 89
= 16107 15953
imp 16118 89
all 16119
imp 16120 89
+ 9185 435
s 16122
+ 16123 1
+ 9181 127
= 16124 16125
imp 16126 89
all 16127
imp 16128 89
+ 16125 1
= 16130 5
imp 16131 89
all 16132
imp 16133 89
= 16124 5
imp 16135 89
all 16136
imp 16137 89
imp 16134 16138
imp 16129 16139
* 948 127
+ 16141 583
s 16142
+ 16143 1
= 16144 17
imp 16145 89
all 16146
imp 16147 89
= 16144 5
imp 16149 89
all 16150
imp 16151 89
imp 108 16152
imp 16148 16153
all 16154
s 640
spec 125 16156 2429
spec 16155 643 16157
spec 16140 640 16158
+ 9182 634
+ 16160 1
= 16161 15953
imp 16162 89
all 16163
imp 16164 89
= 16107 16160
imp 16166 89
all 16167
imp 16168 89
+ 9185 844
= 16124 16170
imp 16171 89
all 16172
imp 16173 89
+ 16170 1
= 16175 5
imp 16176 89
all 16177
imp 16178 89
imp 16179 16138
imp 16174 16180
+ 639 632
spec 16155 16182 16157
spec 16181 643 16183
+ 9182 632
+ 16185 1
= 16186 16160
imp 16187 89
all 16188
imp 16189 89
= 16107 16185
imp 16191 89
all 16192
imp 16193 89
+ 9185 634
= 16124 16195
imp 16196 89
all 16197
imp 16198 89
+ 16195 1
= 16200 5
imp 16201 89
all 16202
imp 16203 89
imp 16204 16138
imp 16199 16205
+ 639 369
spec 16155 16207 16157
spec 16206 16182 16208
= 16156 16207
= 16106 1
imp 16211 16138
spec 110 16156 2429
spec 16212 16207 16213
= 1 16185
addS 639 112
law 16216
refl 16207
law 16218
subst 16215 16207 16156 16217 16219
mp 16210 16214 16220
mp 16194 16209 16221
+ 9182 1
= 16223 9182
imp 16224 89
all 16225
imp 16226 89
+ 9185 1
= 16228 9185
imp 16229 89
all 16230
imp 16231 89
+ 9185 5
= 16200 16233
imp 16234 89
all 16235
imp 16236 89
imp 5303 16237
imp 16232 16238
+ 16141 1
= 16240 16141
imp 16241 89
all 16242
imp 16243 89
+ 16141 17
+ 16245 1
+ 16141 5
= 16246 16247
imp 16248 89
all 16249
imp 16250 89
imp 108 16251
imp 16244 16252
all 16253
+ 14237 1
= 16255 112
imp 16256 89
all 16257
imp 16258 89
+ 14237 17
+ 16260 1
= 16261 135
imp 16262 89
all 16263
imp 16264 89
imp 108 16265
imp 16259 16266
all 16267
all 16268
spec 144 639 2429
spec 16269 639 16270
spec 16254 369 16271
spec 16239 632 16272
spec 92 639 2429
mp 16227 16273 16274
mp 638 16275 2429
mp 16190 16222 16276
mp 16169 16184 16277
+ 1386 1
= 16279 15953
imp 16280 89
all 16281
imp 16282 89
= 16161 1386
imp 16284 89
all 16285
imp 16286 89
= 16175 9181
imp 16288 89
all 16289
imp 16290 89
+ 9181 1
= 16292 5
imp 16293 89
all 16294
imp 16295 89
imp 16296 16179
imp 16291 16297
+ 16141 948
+ 16299 1
= 16300 17
imp 16301 89
all 16302
imp 16303 89
= 16300 5
imp 16305 89
all 16306
imp 16307 89
imp 108 16308
imp 16304 16309
all 16310
spec 125 16182 2429
spec 16311 642 16312
spec 16298 643 16313
* 634 168
+ 16315 1
= 16316 1386
imp 16317 89
all 16318
imp 16319 89
= 16161 16315
imp 16321 89
all 16322
imp 16323 89
* 844 369
= 16175 16325
imp 16326 89
all 16327
imp 16328 89
+ 16325 1
= 16330 5
imp 16331 89
all 16332
imp 16333 89
imp 16334 16179
imp 16329 16335
* 632 6
spec 16311 16337 16312
spec 16336 642 16338
= 16182 16337
= 16160 1
imp 16341 16179
spec 110 16182 2429
spec 16342 16337 16343
= 1 16315
mulS 632 5
law 16346
refl 16337
law 16348
subst 16345 16337 16182 16347 16349
mp 16340 16344 16350
mp 16324 16339 16351
= 16330 983
imp 16353 89
all 16354
imp 16355 89
imp 12547 16356
imp 12710 16357
= 1107 948
imp 16359 89
all 16360
imp 16361 89
+ 8030 1
= 16363 949
imp 16364 89
all 16365
imp 16366 89
imp 108 16367
imp 16362 16368
all 16369
* 913 17
+ 16371 1
= 16372 148
imp 16373 89
all 16374
imp 16375 89
imp 108 16376
imp 4989 16377
all 16378
all 16379
spec 157 632 2429
spec 16380 632 16381
spec 16370 6 16382
spec 16358 1 16383
mp 12706 16384 12744
mp 186 16385 2429
mp 16320 16352 16386
mp 16287 16314 16387
= 643 643
spec 16281 17 2429
mp 16389 16390 16045
intro 16391
mp 16283 16388 16392
mp 16165 16278 16393
mp 16121 16159 16394
= 643 640
= 15953 1
imp 16397 16134
spec 110 643 2429
spec 16398 640 16399
= 1 15940
refl 640
law 16402
subst 16401 640 435 2429 16403
subst 16397 435 640 16404 2429
mp 16396 16400 16405
mp 16117 16395 16406
mp 16111 16112 16407
intro 16408
mp 186 16409 12942
intro 16410
dne 16411
intro 16412
intro 16413
intro 16414
gen 16415
gen 16416
gen 16417
gen 16418
gen 16419
gen 16420
mp 653 16105 16421
intro 16422
imp 3400 89
spec 210 1 2429
spec 209 5 16425
mp 204 16426 13405
imp 3360 121
spec 110 5 2429
spec 16428 1 16429
subst 3400 1 5 2429 3512
mp 104 16430 16431
mp 108 2429 16432
intro 16433
mp 16424 16427 16434
intro 16435
gen 16436
gen 16437
mp 631 16423 16438
intro 16439
+ 5 258
= 16441 127
spec 4397 258 2429
* 5 499
+ 17 16444
= 16445 1
= 25 42
spec 15 5 2429
spec 16447 258 16448
subst 16446 259 127 15906 16449
mp 16442 16443 16450
intro 16451
mp 4399 2429 16452
intro 16453
gen 16454
mp 262 15901 16455
intro 16456
dne 16457
intro 16458
gen 16459
gen 16460
gen 16461
gen 16462
mp 628 16440 16463
intro 16464
* 6 435
s 16466
* 16467 1
* 15181 17
s 16469
= 16468 16470
imp 16471 89
all 16472
imp 16473 89
imp 2137 16474
all 16475
imp 16476 89
all 16477
imp 204 439
imp 315 16479
all 16480
* 6 583
s 16482
* 16483 1
* 13848 17
s 16485
= 16484 16486
imp 16487 89
all 16488
imp 16489 89
imp 494 16490
all 16491
imp 16492 89
all 16493
imp 16494 89
imp 16481 16495
imp 430 16496
spec 513 17 2429
spec 16497 5 16498
mp 564 16499 2429
mp 571 16500 2429
+ 15186 112
= 5 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 15764 16507
imp 16508 89
imp 770 14847
imp 754 16510
all 16511
all 16512
imp 16513 89
imp 16509 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
s 15903
* 498 435
+ 16521 17
* 16520 16522
+ 435 16523
= 16524 533
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 531 16529
imp 16530 89
* 15216 112
s 16532
* 15215 590
+ 16534 127
* 16533 16535
+ 590 16536
= 16537 592
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 589 16542
imp 16543 89
imp 599 16544
imp 582 16545
all 16546
all 16547
imp 16548 89
imp 16531 16549
imp 16550 89
s 388
* 252 127
+ 16553 5
* 16552 16554
+ 127 16555
spec 16517 16556 2429
= 25 498
imp 16558 89
all 16559
imp 16560 89
imp 121 14071
spec 175 5 2429
spec 16562 252 16563
= 128 498
imp 16565 89
all 16566
imp 16567 89
imp 2361 121
imp 4701 16569
imp 108 706
imp 3827 16571
all 16572
spec 125 5 2429
spec 16573 112 16574
spec 16570 252 16575
mp 4366 16576 2429
+ 13749 1
= 16578 498
imp 16579 89
all 16580
imp 16581 89
= 128 13749
imp 16583 89
all 16584
imp 16585 89
* 51 435
= 2357 16587
imp 16588 89
all 16589
imp 16590 89
+ 16587 1
= 16592 5
imp 16593 89
all 16594
imp 16595 89
imp 16596 2361
imp 16591 16597
= 1114 17
imp 16599 89
all 16600
imp 16601 89
imp 108 2497
imp 16602 16603
all 16604
spec 125 112 2429
spec 16605 9210 16606
spec 16598 252 16607
= 112 9210
imp 6775 2361
spec 110 112 2429
spec 16610 9210 16611
= 1 13749
spec 56 112 2429
refl 9210
law 16615
subst 16613 9210 112 16614 16616
mp 16609 16612 16617
mp 16586 16608 16618
= 16592 639
imp 16620 89
all 16621
imp 16622 89
imp 2361 16623
imp 7892 16624
= 302 634
imp 16626 89
all 16627
imp 16628 89
+ 9207 1
= 16630 1386
imp 16631 89
all 16632
imp 16633 89
imp 108 16634
imp 16629 16635
all 16636
= 16630 148
imp 16638 89
all 16639
imp 16640 89
imp 108 16641
imp 564 16642
all 16643
all 16644
spec 157 51 2429
spec 16645 168 16646
spec 16637 112 16647
spec 16625 112 16648
mp 7888 16649 7901
spec 92 112 2429
mp 6015 16650 16651
mp 16582 16619 16652
mp 16568 16577 16653
mp 16561 16564 16654
mp 531 2429 16655
* 1 16554
+ 16657 127
* 16658 253
+ 16659 5
= 16556 16660
spec 16526 16658 2429
s 541
* 16663 16522
+ 435 16664
* 1 16522
+ 16666 435
* 16667 499
+ 16668 17
= 16665 16669
s 15765
* 15180 583
+ 16672 5
* 16671 16673
+ 583 16674
* 1 16673
+ 16676 583
* 16677 15181
+ 16678 5
= 16675 16679
all 16680
s 15788
* 15215 17
+ 16683 5
* 16682 16684
+ 17 16685
* 1 16684
+ 16687 17
* 16688 15216
+ 16689 5
= 16686 16690
all 16691
all 16692
spec 526 252 2429
spec 16693 127 16694
spec 16681 5 16695
spec 16670 1 16696
mp 16661 16662 16697
intro 16698
mp 16528 16656 16699
intro 16700
mp 16531 2429 16701
= 15843 16536
imp 16703 89
all 16704
imp 16705 89
* 14397 1
= 16707 5
imp 16708 89
all 16709
imp 16710 89
+ 761 5
= 16712 14434
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 14433 16717
imp 16718 89
imp 16711 16719
imp 14441 16720
+ 16672 112
* 16470 16722
= 169 14443
imp 16724 89
all 16725
imp 16726 89
+ 14448 17
= 794 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16727 16733
imp 16734 89
* 14443 1
= 16736 5
imp 16737 89
all 16738
imp 16739 89
+ 794 5
= 16741 16728
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16727 16746
imp 16747 89
imp 16740 16748
imp 16735 16749
all 16750
= 169 14969
imp 16752 89
all 16753
imp 16754 89
+ 14974 17
= 904 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16755 16761
imp 16762 89
* 14969 1
= 16764 5
imp 16765 89
all 16766
imp 16767 89
+ 904 5
= 16769 16756
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16755 16774
imp 16775 89
imp 16768 16776
imp 16763 16777
all 16778
all 16779
= 1045 533
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 531 16785
imp 16786 89
+ 1045 5
= 16788 533
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 531 16793
imp 16794 89
imp 545 16795
imp 16787 16796
all 16797
all 16798
all 16799
spec 559 583 2429
spec 16800 435 16801
spec 16780 5 16802
spec 16751 1 16803
spec 16721 16723 16804
mp 599 16805 2429
= 15843 16533
imp 16807 89
all 16808
imp 16809 89
* 844 590
s 16811
* 16812 127
s 16813
= 16707 16814
imp 16815 89
all 16816
imp 16817 89
* 16814 5
= 16707 16819
imp 16820 89
all 16821
imp 16822 89
imp 16818 16823
= 16736 17
imp 16825 89
all 16826
imp 16827 89
= 16736 69
imp 16829 89
all 16830
imp 16831 89
imp 16828 16832
all 16833
spec 335 16467 2429
spec 16834 16470 16835
spec 16824 16722 16836
* 6 590
s 16838
* 16839 1
= 16840 16814
imp 16841 89
all 16842
imp 16843 89
imp 2492 16844
spec 16845 5 2429
mp 582 16846 2429
mp 16810 16837 16847
mp 16706 16806 16848
intro 16849
intro 16850
gen 16851
gen 16852
mp 16548 16702 16853
intro 16854
mp 16551 16557 16855
intro 16856
mp 16519 2429 16857
intro 16858
gen 16859
mp 16478 16501 16860
intro 16861
dne 16862
intro 16863
intro 16864
intro 16865
gen 16866
gen 16867
gen 16868
gen 16869
mp 623 16465 16870
intro 16871
mp 531 2429 2429
intro 16873
intro 16874
mp 539 2429 16875
intro 16876
dne 16877
mp 531 2429 16878
mp 537 2429 2429
intro 16880
intro 16881
mp 539 2429 16882
intro 16883
dne 16884
+ 583 17
= 16886 16502
imp 16887 89
all 16888
imp 16889 89
= 15765 17
imp 16891 89
all 16892
+ 15221 127
= 1477 16894
imp 16895 89
all 16896
imp 16897 89
* 8 15181
+ 16899 112
= 16886 16900
spec 16896 8 2429
* 18 15216
+ 16903 127
= 3949 16904
* 5 15181
+ 16906 112
subst 11699 583 16907 2429 11808
* 17 15216
+ 16909 127
+ 16910 1
= 16911 16904
* 15216 5
= 1 16913
refl 15765
law 16915
subst 16914 15765 17 2429 16916
subst 5310 17 15765 16917 5312
+ 16910 16913
= 16919 1
* 1 9854
+ 6801 112
+ 9855 16922
+ 5 16923
+ 10382 16924
+ 16921 16925
+ 1 16926
= 1 16904
= 16904 1
+ 9855 6801
+ 5 16930
+ 10382 16931
+ 16921 16932
+ 1 16933
+ 16934 112
+ 9875 6803
+ 17 16936
+ 7717 16937
+ 11090 16938
+ 5 16939
+ 16940 127
= 16941 1
+ 16933 112
+ 1 16943
+ 16939 127
+ 5 16945
= 16946 8
= 16945 1
+ 16932 112
+ 16921 16949
+ 16938 127
+ 11090 16951
+ 11090 1
= 16952 16953
= 16951 1
+ 16931 112
+ 10382 16956
+ 16937 127
+ 7717 16958
+ 7717 1
= 16959 16960
= 16958 1
+ 16930 112
+ 5 16963
+ 16936 127
+ 17 16965
= 16966 25
+ 16936 1
+ 6803 1
+ 9875 16969
= 16968 16970
+ 10012 5
+ 16972 1
+ 10012 8
= 16973 16974
all 16975
spec 23 9855 2429
spec 16976 6801 16977
spec 16971 112 16978
refl 16964
law 16980
subst 16967 16963 16923 16979 16981
+ 16937 1
+ 17 16968
= 16983 16984
+ 112 8
= 159 16986
all 16987
spec 23 5 2429
spec 16988 16930 16989
spec 16985 112 16990
subst 16962 16964 16924 16982 16991
refl 16957
law 16993
subst 16961 16956 16924 16992 16994
+ 16938 1
+ 7717 16983
= 16996 16997
+ 7719 5
+ 16999 1
+ 7719 8
= 17000 17001
all 17002
spec 23 10382 2429
spec 17003 16931 17004
spec 16998 112 17005
subst 16955 16957 16925 16995 17006
refl 16950
law 17008
subst 16954 16949 16925 17007 17009
+ 16939 1
+ 11090 16996
= 17011 17012
+ 11097 5
+ 17014 1
+ 11097 8
= 17015 17016
all 17017
spec 23 16921 2429
spec 17018 16932 17019
spec 17013 112 17020
subst 16948 16950 16926 17010 17021
refl 16944
law 17023
subst 16947 16943 16926 17022 17024
+ 16940 1
+ 5 17011
= 17026 17027
spec 23 1 2429
spec 22 16933 17029
spec 17028 112 17030
subst 16942 16944 16927 17025 17031
= 16904 11991
= 16903 1
+ 9854 435
+ 51 17035
* 13 17036
+ 5 17
+ 9846 583
+ 51 17039
* 17038 17040
= 17041 1
+ 16921 10382
+ 1 17043
+ 17044 16931
+ 11090 7717
+ 5 17046
+ 17047 16937
= 17048 1
+ 17043 16931
+ 1 17050
+ 17046 16937
+ 5 17052
= 17053 8
+ 17046 1
+ 11090 16960
= 17055 17056
spec 17018 10382 17019
spec 17057 16931 17058
refl 17051
law 17060
subst 17054 17050 16933 17059 17061
+ 17047 1
+ 5 17055
= 17063 17064
spec 22 17043 17029
spec 17065 16931 17066
subst 17049 17051 16934 17062 17067
* 1 17036
* 5 17036
+ 17069 17070
* 5 17040
* 17 17040
+ 17072 17073
= 17074 1
+ 17044 17070
+ 17047 17073
= 17077 17063
= 17073 1
* 5 17035
+ 6642 17080
* 17 51
* 17 17039
+ 17082 17083
= 17084 1
+ 5 17080
+ 17 17083
= 17087 25
+ 9846 1
* 17 17089
+ 9875 70
= 17090 17091
spec 11038 9854 11039
spec 17092 435 17093
refl 17086
law 17095
subst 17088 17080 16930 17094 17096
+ 1 17083
= 17084 17098
spec 53 5 2429
refl 17081
law 17101
subst 17099 6642 5 17100 17102
subst 17085 17086 16931 17097 17103
* 17 302
+ 17082 70
= 17105 17106
spec 11038 51 11039
spec 17107 17035 17108
subst 17079 17081 16931 17104 17109
refl 17076
law 17111
subst 17078 17070 16931 17110 17112
+ 1 17073
= 17074 17114
= 17072 1
* 1 17035
+ 52 17117
* 5 17039
+ 6642 17119
= 17120 1
+ 1 17117
+ 5 17119
= 17123 8
* 5 17089
+ 11090 59
= 17125 17126
spec 74 1 2429
spec 73 9854 17128
spec 17127 435 17129
refl 17122
law 17131
subst 17124 17117 17043 17130 17132
+ 1 17119
= 17120 17134
refl 17118
law 17136
subst 17135 52 1 6645 17137
subst 17121 17122 17044 17133 17138
* 5 302
+ 6642 59
= 17140 17141
spec 73 51 17128
spec 17142 17035 17143
subst 17116 17118 17044 17139 17144
refl 17071
law 17146
subst 17115 17069 17044 17145 17147
subst 17075 17076 17045 17113 17148
* 17038 1
+ 59 70
= 17150 17151
spec 80 1 2429
spec 79 5 17153
spec 17152 17036 17154
subst 17042 17071 17045 17149 17155
subst 17042 17045 16934 17068 17156
* 13 15181
* 17038 15216
= 17159 17150
= 15216 1
+ 17035 51
+ 17039 51
= 17163 1
+ 9854 8980
+ 9846 302
+ 51 17089
= 17166 17167
+ 9877 8
+ 9877 1
+ 5 17170
= 17169 17171
all 17172
spec 34 9854 2429
spec 17173 51 17174
spec 17168 435 17175
+ 9854 9009
+ 9846 8876
= 17178 17089
refl 17177
law 17180
subst 17179 9009 8980 9012 17181
+ 17039 1
+ 9846 1114
= 17183 17184
+ 9877 5
+ 17186 1
= 17187 17169
all 17188
spec 23 9854 2429
spec 17189 435 17190
spec 17185 51 17191
subst 17164 17177 17165 17182 17192
subst 17164 17165 17036 17176 17193
s 17035
= 1 17163
+ 17035 0
s 17197
+ 17039 0
s 17199
= 17200 193
add0 17035
law 17202
refl 17198
law 17204
subst 17201 17197 17035 17203 17205
addS 17035 0
law 17207
subst 17164 17198 17195 17206 17208
refl 17162
law 17210
subst 17196 17162 17195 17209 17211
= 15216 193
= 15215 1
+ 51 127
* 17215 435
* 8980 583
= 17217 1
+ 435 9854
spec 9010 9854 9011
+ 16587 9854
* 51 583
+ 17222 9846
+ 1 9846
= 17223 17224
spec 56 435 2429
refl 17221
law 17227
subst 17225 16587 435 17226 17228
= 11045 11047
spec 9271 127 9272
spec 17230 435 17231
subst 17218 17221 17219 17229 17232
subst 17218 17219 17035 17220 17233
= 15215 6794
= 634 1
+ 127 51
spec 11499 51 11500
= 1 9009
= 9009 1
s 6469
= 9016 193
add0 127
law 17243
refl 17241
law 17245
subst 17242 6469 127 17244 17246
addS 127 0
law 17248
subst 17240 17241 632 17247 17249
refl 17237
law 17251
subst 17239 17237 632 17250 17252
subst 17236 17237 17215 17238 17253
refl 15180
law 17255
subst 17235 632 17215 17254 17256
subst 17214 17216 17035 17234 17257
refl 15181
law 17259
subst 17213 15180 17035 17258 17260
subst 17161 17195 17162 17212 17261
subst 17161 17162 17036 17194 17262
refl 17158
law 17264
subst 17160 15181 17036 17263 17265
= 16903 15221
spec 16447 1 16448
refl 16899
law 17269
subst 17267 8 13 17268 17270
subst 17034 17158 17037 17266 17271
subst 17034 17037 16934 17157 17272
refl 16900
law 17274
subst 17033 16899 16934 17273 17275
subst 16929 16935 16927 17032 17276
subst 16928 16900 16927 17277 17275
+ 16924 17044
+ 6803 127
+ 9875 17280
+ 17 17281
+ 17282 17047
= 17283 1
+ 10382 16923
+ 16921 17285
+ 1 17286
+ 5 17287
+ 7717 17281
+ 11090 17289
+ 5 17290
+ 17 17291
= 17292 1
+ 5 17286
+ 1 17294
+ 17 17290
+ 5 17296
= 17297 8
= 17296 1
+ 5 17285
+ 16921 17300
+ 17 17289
+ 11090 17302
= 17303 16953
+ 17 16960
+ 7717 25
= 17305 17306
+ 5 113
= 16986 17308
all 17309
spec 34 5 2429
spec 17310 10382 17311
spec 17307 16923 17312
refl 17301
law 17314
subst 17304 17300 16925 17313 17315
+ 17 16953
+ 11090 25
= 17317 17318
spec 17310 16921 17311
spec 17319 17285 17320
subst 17299 17301 16926 17316 17321
refl 17295
law 17323
subst 17298 17294 16926 17322 17324
spec 17310 1 17311
spec 32 17286 17326
subst 17293 17295 16927 17325 17327
+ 16923 17044
+ 5 17329
+ 17281 17047
+ 17 17331
= 17332 25
= 17331 1
+ 10382 16922
+ 16921 17335
+ 1 17336
+ 9855 17337
+ 7717 17280
+ 11090 17339
+ 5 17340
+ 9875 17341
= 17342 1
+ 9855 17336
+ 1 17344
+ 9875 17340
+ 5 17346
= 17347 8
= 17346 1
+ 9855 17335
+ 16921 17350
+ 9875 17339
+ 11090 17352
= 17353 16953
+ 9875 16960
+ 9875 1
+ 7717 17356
= 17355 17357
+ 10012 1
+ 5 17359
= 16974 17360
all 17361
spec 34 9855 2429
spec 17362 10382 17363
spec 17358 16922 17364
refl 17351
law 17366
subst 17354 17350 17285 17365 17367
+ 9875 16953
+ 11090 17356
= 17369 17370
spec 17362 16921 17363
spec 17371 17335 17372
subst 17349 17351 17286 17368 17373
refl 17345
law 17375
subst 17348 17344 17286 17374 17376
+ 9875 8
+ 5 17356
= 17378 17379
spec 17362 1 17363
spec 17380 17336 17381
subst 17343 17345 17287 17377 17382
+ 16922 17044
+ 9855 17384
+ 17280 17047
+ 9875 17386
= 17387 17356
= 17386 1
+ 10382 112
+ 16921 17390
+ 1 17391
+ 6801 17392
+ 7717 127
+ 11090 17394
+ 5 17395
+ 6803 17396
= 17397 1
+ 6801 17391
+ 1 17399
+ 6803 17395
+ 5 17401
= 17402 8
= 17401 1
+ 6801 17390
+ 16921 17405
+ 6803 17394
+ 11090 17407
= 17408 16953
+ 6803 16960
+ 7717 16969
= 17410 17411
+ 9300 8
+ 5 9316
= 17413 17414
all 17415
spec 34 6801 2429
spec 17416 10382 17417
spec 17412 112 17418
refl 17406
law 17420
subst 17409 17405 17335 17419 17421
+ 6803 16953
+ 11090 16969
= 17423 17424
spec 17416 16921 17417
spec 17425 17390 17426
subst 17404 17406 17336 17422 17427
refl 17400
law 17429
subst 17403 17399 17336 17428 17430
+ 6803 8
+ 5 16969
= 17432 17433
spec 17416 1 17417
spec 17434 17391 17435
subst 17398 17400 17337 17431 17436
+ 112 17044
+ 6801 17438
+ 127 17047
+ 6803 17440
= 17441 16969
= 17440 1
+ 112 17043
+ 1 17444
+ 127 17046
+ 5 17446
= 17447 8
= 17446 1
+ 112 10382
+ 16921 17450
+ 127 7717
+ 11090 17452
= 17453 16953
= 128 11991
spec 15 112 2429
spec 17455 10382 17456
refl 17451
law 17458
subst 17454 17450 17390 17457 17459
+ 127 16953
+ 11090 128
= 17461 17462
+ 435 8
+ 5 2357
= 17464 17465
all 17466
spec 34 112 2429
spec 17467 16921 17468
spec 17463 10382 17469
subst 17449 17451 17391 17460 17470
refl 17445
law 17472
subst 17448 17444 17391 17471 17473
+ 5 128
= 9344 17475
spec 17467 1 17468
spec 17476 17043 17477
subst 17443 17445 17392 17474 17478
refl 17439
law 17480
subst 17442 17438 17392 17479 17481
+ 17280 1
+ 6803 128
= 17483 17484
+ 9300 5
+ 17486 1
= 17487 17413
all 17488
spec 23 6801 2429
spec 17489 112 17490
spec 17485 17044 17491
subst 17389 17439 17393 17482 17492
subst 17389 17393 17337 17437 17493
refl 17385
law 17495
subst 17388 17384 17337 17494 17496
+ 17281 1
+ 9875 17483
= 17498 17499
spec 16976 16922 16977
spec 17500 17044 17501
subst 17334 17385 17338 17497 17502
subst 17334 17338 17287 17383 17503
refl 17330
law 17505
subst 17333 17329 17287 17504 17506
+ 17282 1
+ 17 17498
= 17508 17509
spec 16988 16923 16989
spec 17510 17044 17511
subst 17284 17330 17288 17507 17512
subst 17284 17288 16927 17328 17513
+ 16924 15765
+ 17282 16913
= 17516 17508
= 16913 1
* 17036 1
* 17040 5
= 17520 1
* 17035 1
+ 55 17522
* 17039 5
+ 233 17524
= 17525 1
+ 1 17522
+ 5 17524
= 17528 8
= 17524 1
* 9854 1
+ 17531 10390
* 9846 5
+ 17533 7725
= 17534 1
+ 16921 10390
+ 11090 7725
= 17537 16953
refl 17536
law 17539
subst 17538 10390 10382 10395 17540
= 17534 11054
= 17533 1
* 127 10382
* 435 7717
= 17545 1
* 10431 435
* 6801 1
* 5 10390
= 17548 17549
spec 85 127 10387
spec 17550 435 17551
* 3398 435
* 6814 583
= 17554 6794
= 10390 10382
spec 66 127 2429
spec 17556 1 17557
refl 17553
law 17559
subst 17555 3398 10431 17558 17560
= 1 17554
spec 10769 1 10770
spec 10338 435 17563
subst 17562 17553 17544 17564 17560
subst 17546 17553 17547 17561 17565
subst 17546 17547 16921 17552 17566
* 127 10390
* 435 7725
= 17569 10390
refl 17568
law 17571
subst 17570 10390 10382 10395 17572
spec 11264 1 11265
subst 17543 17568 17544 17573 17574
subst 17543 17544 16921 17567 17575
refl 17532
law 17577
subst 17542 17531 16921 17576 17578
subst 17535 17536 17043 17541 17579
* 17039 1
+ 11262 6767
= 17581 17582
* 17186 1
+ 11288 59
= 17584 17585
all 17586
spec 80 9854 2429
spec 17587 435 17588
spec 17583 1 17589
subst 17530 17532 17043 17580 17590
refl 17527
law 17592
subst 17529 17522 17043 17591 17593
+ 1 17524
= 17525 17595
refl 17523
law 17597
subst 17596 55 1 11056 17598
subst 17526 17527 17044 17594 17599
* 17040 1
+ 55 17581
= 17601 17602
spec 9271 17035 9272
spec 17603 1 17604
subst 17521 17523 17044 17600 17605
= 16913 64
subst 17607 15181 17036 17263 16916
subst 17518 17519 17044 17606 17608
refl 17515
law 17610
subst 17517 15765 17044 17609 17611
+ 1 16913
= 16919 17613
= 16910 1
= 16910 11991
= 16909 1
= 16909 70
refl 16906
law 17619
subst 17618 15181 17036 17263 17620
subst 17617 17070 16931 17110 17621
refl 16907
law 17623
subst 17616 16906 16931 17622 17624
subst 17615 16956 16924 16992 17625
+ 16907 15765
refl 17627
law 17628
subst 17614 16907 16924 17626 17629
subst 16920 17515 17279 17612 17630
subst 16920 17279 16927 17514 17631
subst 16920 16927 16900 17278 17632
subst 16912 15765 17 16918 17633
subst 16905 16907 583 16908 17634
mp 16901 16902 17635
intro 17636
mp 16898 2429 17637
intro 17638
gen 17639
mp 16893 2429 17640
intro 17641
dne 17642
mp 16890 2429 17643
intro 17644
gen 17645
mp 536 16885 17646
intro 17647
dne 17648
mp 550 16879 17649
intro 17650
intro 17651
intro 17652
gen 17653
gen 17654
gen 17655
gen 17656
gen 17657
mp 560 16872 17658
intro 17659
+ 3308 17
* 737 17661
+ 112 17662
= 17663 1
* 1 6786
* 112 112
* 17 17666
* 1 17667
+ 17 6786
+ 5 17669
+ 17668 17670
+ 17665 17671
+ 9842 17672
+ 64 17673
* 5 17661
+ 17675 112
* 17676 632
+ 17677 17
= 1 17678
= 17678 1
+ 17668 17669
+ 17665 17681
+ 9842 17682
+ 64 17683
+ 17684 5
* 112 127
* 5 17686
* 127 127
* 112 17688
* 5 17689
+ 112 17686
+ 17690 17691
+ 17687 17692
+ 9888 17693
+ 6784 17694
+ 17695 17
= 17696 1
+ 17683 5
+ 64 17698
+ 17694 17
+ 6784 17700
= 17701 10606
= 17700 1
+ 17682 5
+ 9842 17704
+ 17693 17
+ 9888 17706
= 17707 9917
= 17706 1
+ 17681 5
+ 17665 17710
+ 17692 17
+ 17687 17712
+ 17687 1
= 17713 17714
= 17712 1
+ 17669 5
+ 17668 17717
+ 17691 17
+ 17690 17719
+ 17690 1
= 17720 17721
= 17719 1
+ 5 6786
+ 17 17724
+ 112 25
+ 17 113
= 17726 17727
all 17476
spec 34 17 2429
spec 17729 5 17730
spec 17728 6786 17731
+ 17 10584
+ 17686 17
+ 112 17734
= 17735 113
+ 17686 1
+ 1 17686
= 17737 17738
spec 15 6786 2429
spec 17739 5 17740
refl 17733
law 17742
subst 17736 10584 17724 17741 17743
+ 17691 1
+ 112 17737
= 17745 17746
spec 9346 6786 9347
spec 17747 5 17748
subst 17723 17733 17725 17744 17749
subst 17723 17725 17670 17732 17750
refl 17718
law 17752
subst 17722 17717 17670 17751 17753
+ 17692 1
+ 17690 17745
= 17755 17756
* 435 435
* 127 17758
* 17 17759
+ 17760 5
+ 17761 1
+ 17760 8
= 17762 17763
all 17764
spec 23 17668 2429
spec 17765 17669 17766
spec 17757 5 17767
subst 17716 17718 17671 17754 17768
refl 17711
law 17770
subst 17715 17710 17671 17769 17771
+ 17693 1
+ 17687 17755
= 17773 17774
* 17 9854
+ 17776 5
+ 17777 1
+ 17776 8
= 17778 17779
all 17780
spec 23 17665 2429
spec 17781 17681 17782
spec 17775 5 17783
subst 17709 17711 17672 17772 17784
refl 17705
law 17786
subst 17708 17704 17672 17785 17787
+ 17694 1
+ 9888 17773
= 17789 17790
spec 10293 17682 10294
spec 17791 5 17792
subst 17703 17705 17673 17788 17793
refl 17699
law 17795
subst 17702 17698 17673 17794 17796
+ 17695 1
+ 6784 17789
= 17798 17799
spec 11519 17683 11520
spec 17800 5 17801
subst 17697 17699 17674 17797 17802
= 17678 42
= 17677 1
+ 17665 17
+ 64 17806
+ 51 112
* 17807 17808
+ 17687 112
+ 6784 17810
* 17811 17215
= 17812 1
+ 64 9842
+ 17814 17682
+ 6784 9888
+ 17816 1
+ 6784 9917
= 17817 17818
spec 11519 9842 11520
spec 17819 17682 17820
* 64 17808
* 17806 17808
+ 17822 17823
* 6784 17215
* 17810 17215
+ 17825 17826
= 17827 1
+ 17814 17823
+ 17816 17826
= 17830 17817
= 17826 1
+ 17665 17668
+ 17833 17669
+ 17687 17690
+ 17835 1
+ 17687 17721
= 17836 17837
spec 17781 17668 17782
spec 17838 17669 17839
* 17665 17808
* 17 17808
+ 17841 17842
* 17687 17215
* 112 17215
+ 17844 17845
= 17846 1
+ 17833 17842
+ 17835 17845
= 17849 17836
= 17845 1
+ 17082 6786
* 112 51
+ 17853 17686
= 17854 17738
spec 53 17 2429
refl 17852
law 17857
subst 17855 17082 17 17856 17858
* 112 302
+ 17853 324
= 17860 17861
* 127 8
* 127 5
+ 17864 3398
= 17863 17865
all 17866
spec 74 17 2429
spec 17867 51 17868
spec 17862 112 17869
subst 17851 17852 17669 17859 17870
refl 17848
law 17872
subst 17850 17842 17669 17871 17873
+ 1 17845
= 17846 17875
= 17844 1
* 17665 51
* 17665 112
+ 17878 17879
* 17687 51
* 17687 127
+ 17881 17882
= 17883 1
+ 17665 17879
+ 17687 17882
= 17886 17714
= 17882 1
* 6786 112
* 1 17889
* 17686 127
* 5 17891
= 17892 59
* 17686 1
* 112 3398
= 17894 17895
* 17864 1
* 127 59
= 17897 17898
all 17899
spec 86 17 2429
spec 17900 112 17901
spec 17896 112 17902
refl 17890
law 17904
subst 17893 17889 17667 17903 17905
* 17687 1
* 5 17894
= 17907 17908
spec 85 6786 10387
spec 17909 112 17910
subst 17888 17890 17668 17906 17911
refl 17885
law 17913
subst 17887 17879 17668 17912 17914
+ 1 17882
= 17883 17916
spec 53 17665 2429
refl 17880
law 17919
subst 17917 17878 17665 17918 17920
subst 17884 17885 17833 17915 17921
* 17687 302
+ 17881 17907
= 17923 17924
* 17776 8
* 17776 5
* 17776 1
+ 17927 17928
= 17926 17929
all 17930
spec 74 17665 2429
spec 17931 51 17932
spec 17925 112 17933
subst 17877 17880 17833 17922 17934
refl 17843
law 17936
subst 17876 17841 17833 17935 17937
subst 17847 17848 17834 17874 17938
* 17810 1
+ 17907 324
= 17940 17941
* 17777 1
+ 17928 59
= 17943 17944
all 17945
spec 80 17665 2429
spec 17946 17 17947
spec 17942 17808 17948
subst 17832 17843 17834 17939 17949
subst 17832 17834 17682 17840 17950
refl 17829
law 17952
subst 17831 17823 17682 17951 17953
+ 1 17826
= 17827 17955
= 17825 1
* 64 51
+ 17958 10531
* 6784 51
+ 17960 10534
= 17961 1
+ 64 10531
+ 6784 10534
= 17964 10606
refl 17963
law 17966
subst 17965 10531 9842 10576 17967
+ 1 10534
= 17961 17969
spec 53 64 2429
refl 17959
law 17972
subst 17970 17958 64 17971 17973
subst 17962 17963 17814 17968 17974
* 6784 302
+ 17960 10572
= 17976 17977
spec 11479 51 11480
spec 17978 112 17979
subst 17957 17959 17814 17975 17980
refl 17824
law 17982
subst 17956 17822 17814 17981 17983
subst 17828 17829 17815 17954 17984
* 17811 1
+ 10572 17940
= 17986 17987
spec 10588 17806 10589
spec 17988 17808 17989
subst 17813 17824 17815 17985 17990
subst 17813 17815 17684 17821 17991
* 17807 369
* 17811 632
= 17994 17986
= 632 1
+ 112 51
spec 17455 51 17456
= 1 17237
= 17237 1
s 6412
= 17241 193
add0 112
law 18003
refl 18001
law 18005
subst 18002 6412 112 18004 18006
addS 112 0
law 18008
subst 18000 18001 369 18007 18009
refl 17997
law 18011
subst 17999 17997 369 18010 18012
subst 17996 17997 17808 17998 18013
refl 17993
law 18015
subst 17995 369 17808 18014 18016
* 1 632
= 17677 18018
= 17676 1
+ 64 17665
+ 18021 17
+ 6784 17687
+ 18023 1
+ 6784 17714
= 18024 18025
spec 11519 17665 11520
spec 18026 17 18027
= 17676 3949
= 17675 1
* 1 17724
* 5 25
+ 6784 59
= 18032 18033
spec 73 5 17128
spec 18034 6786 18035
= 17675 59
= 17661 1
= 17661 42
= 3398 10431
spec 66 112 2429
spec 18040 17 18041
refl 516
law 18043
subst 18039 419 6786 18042 18044
subst 18038 10584 17724 17741 18045
refl 519
law 18047
subst 18037 516 17724 18046 18048
subst 18030 18031 18021 18036 18049
refl 520
law 18051
subst 18029 519 18021 18050 18052
subst 18020 18022 17807 18028 18053
refl 521
law 18055
subst 18019 520 17807 18054 18056
subst 17805 17993 17809 18017 18057
subst 17805 17809 17684 17992 18058
refl 522
law 18060
subst 17804 521 17684 18059 18061
subst 17680 17685 17674 17803 18062
subst 17679 522 17674 18063 18061
+ 17668 17724
+ 17665 18065
+ 9842 18066
+ 64 18067
+ 17 18068
+ 17 17686
+ 17690 18070
+ 17687 18071
+ 9888 18072
+ 6784 18073
+ 112 18074
= 18075 1
+ 17 18067
+ 64 18077
+ 112 18073
+ 6784 18079
= 18080 10606
= 18079 1
+ 17 18066
+ 9842 18083
+ 112 18072
+ 9888 18085
= 18086 9917
= 18085 1
+ 17 18065
+ 17665 18089
+ 112 18071
+ 17687 18091
= 18092 17714
= 18091 1
+ 17668 17725
+ 112 18070
+ 17690 18096
= 18097 17721
refl 18095
law 18099
subst 18098 17725 17670 17732 18100
+ 112 17721
+ 17690 113
= 18102 18103
spec 17729 17668 17730
spec 18104 17724 18105
subst 18094 18095 17671 18101 18106
refl 18090
law 18108
subst 18093 18089 17671 18107 18109
+ 112 17714
+ 17687 113
= 18111 18112
spec 17729 17665 17730
spec 18113 18065 18114
subst 18088 18090 17672 18110 18115
refl 18084
law 18117
subst 18087 18083 17672 18116 18118
+ 112 9917
+ 9888 113
= 18120 18121
spec 17729 9842 17730
spec 18122 18066 18123
subst 18082 18084 17673 18119 18124
refl 18078
law 18126
subst 18081 18077 17673 18125 18127
+ 112 10606
+ 6784 113
= 18129 18130
spec 17729 64 17730
spec 18131 18067 18132
subst 18076 18078 17674 18128 18133
= 17663 113
= 17662 1
+ 1 6818
+ 51 18137
* 18138 17724
+ 5 9852
+ 51 18140
* 18141 18070
= 18142 1
+ 9842 17833
+ 64 18144
+ 17724 18145
+ 9888 17835
+ 6784 18147
+ 18070 18148
= 18149 1
+ 17668 6786
+ 17665 18151
+ 9842 18152
+ 64 18153
+ 5 18154
+ 17690 17686
+ 17687 18156
+ 9888 18157
+ 6784 18158
+ 17 18159
= 18160 1
+ 5 18153
+ 64 18162
+ 17 18158
+ 6784 18164
= 18165 10606
= 18164 1
+ 5 18152
+ 9842 18168
+ 17 18157
+ 9888 18170
= 18171 9917
= 18170 1
+ 5 18151
+ 17665 18174
+ 17 18156
+ 17687 18176
= 18177 17714
+ 17 17721
+ 17690 25
= 18179 18180
spec 17310 17668 17311
spec 18181 6786 18182
refl 18175
law 18184
subst 18178 18174 18065 18183 18185
+ 17 17714
+ 17687 25
= 18187 18188
spec 17310 17665 17311
spec 18189 18151 18190
subst 18173 18175 18066 18186 18191
refl 18169
law 18193
subst 18172 18168 18066 18192 18194
+ 17 9917
+ 9888 25
= 18196 18197
spec 17310 9842 17311
spec 18198 18152 18199
subst 18167 18169 18067 18195 18200
refl 18163
law 18202
subst 18166 18162 18067 18201 18203
+ 17 10606
+ 6784 25
= 18205 18206
spec 17310 64 17311
spec 18207 18153 18208
subst 18161 18163 18068 18204 18209
+ 6786 18145
+ 5 18211
+ 17686 18148
+ 17 18213
= 18214 25
= 18213 1
+ 6786 18144
+ 64 18217
+ 17686 18147
+ 6784 18219
= 18220 10606
= 18219 1
+ 6786 17833
+ 9842 18223
+ 17686 17835
+ 9888 18225
= 18226 9917
= 18225 1
+ 6786 17668
+ 17665 18229
+ 17686 17690
+ 17687 18231
= 18232 17714
spec 17739 17668 17740
refl 18230
law 18235
subst 18233 18229 18151 18234 18236
+ 17686 17714
+ 17687 17737
= 18238 18239
+ 9854 8
+ 9854 1
+ 5 18242
= 18241 18243
all 18244
spec 34 6786 2429
spec 18245 17665 18246
spec 18240 17668 18247
subst 18228 18230 18152 18237 18248
refl 18224
law 18250
subst 18227 18223 18152 18249 18251
+ 17686 9917
+ 9888 17737
= 18253 18254
spec 18245 9842 18246
spec 18255 17833 18256
subst 18222 18224 18153 18252 18257
refl 18218
law 18259
subst 18221 18217 18153 18258 18260
+ 17686 10606
+ 6784 17737
= 18262 18263
spec 18245 64 18246
spec 18264 18144 18265
subst 18216 18218 18154 18261 18266
refl 18212
law 18268
subst 18215 18211 18154 18267 18269
+ 18070 1
+ 17 17737
= 18271 18272
spec 16988 6786 16989
spec 18273 18145 18274
subst 18150 18212 18155 18270 18275
subst 18150 18155 18068 18210 18276
* 51 17724
* 18137 17724
+ 18278 18279
* 51 18070
* 18140 18070
+ 18281 18282
= 18283 1
+ 17724 18279
+ 18070 18282
= 18286 18271
= 18282 1
+ 9842 17668
+ 18021 18289
+ 9888 17690
+ 18023 18291
= 18292 1
+ 17665 18289
+ 64 18294
+ 17687 18291
+ 6784 18296
= 18297 10606
+ 17687 9917
+ 9888 17714
= 18299 18300
+ 17776 1
+ 5 18302
= 17779 18303
all 18304
spec 34 17665 2429
spec 18305 9842 18306
spec 18301 17668 18307
refl 18295
law 18309
subst 18298 18294 18144 18308 18310
spec 18026 18289 18027
subst 18293 18295 18145 18311 18312
* 6818 17724
+ 18031 18314
* 5 18070
* 9852 18070
+ 18316 18317
= 18318 1
+ 18021 18314
+ 18023 18317
= 18321 18024
= 18317 1
* 6818 5
* 6818 6786
+ 18324 18325
* 9852 17
* 9852 17686
+ 18327 18328
= 18329 1
+ 9842 18325
+ 9888 18328
= 18332 9917
= 18328 1
* 112 6786
* 1 18335
* 127 17686
* 5 18337
= 18338 59
= 18337 1
* 419 112
* 3308 127
= 18342 10431
refl 18341
law 18344
subst 18343 419 6786 18042 18345
= 1 18342
* 3308 1
* 127 324
= 18348 18349
spec 10339 17 10340
spec 18350 112 18351
subst 18347 18341 18335 18352 18345
subst 18340 18341 17889 18346 18353
subst 18340 17889 17667 17903 18354
refl 18336
law 18356
subst 18339 18335 17667 18355 18357
* 9852 1
* 5 3398
= 18359 18360
spec 85 112 10387
spec 18361 6786 18362
subst 18334 18336 17668 18358 18363
refl 18331
law 18365
subst 18333 18325 17668 18364 18366
+ 1 18328
= 18329 18368
= 18327 1
* 1 148
* 5 146
= 18372 59
spec 18040 5 18041
refl 18371
law 18375
subst 18373 148 9841 18374 18376
spec 18361 5 18362
subst 18370 18371 9842 18377 18378
refl 18326
law 18380
subst 18369 18324 9842 18379 18381
subst 18330 18331 18289 18367 18382
* 9852 25
+ 18327 18359
= 18384 18385
* 6779 8
* 6779 5
* 6779 1
+ 18388 18389
= 18387 18390
all 18391
spec 74 6818 2429
spec 18392 5 18393
spec 18386 6786 18394
subst 18323 18326 18289 18383 18395
refl 18320
law 18397
subst 18322 18314 18289 18396 18398
+ 1 18317
= 18318 18400
refl 18315
law 18402
subst 18401 18031 18021 18036 18403
subst 18319 18320 18290 18399 18404
* 18140 1
+ 59 18359
= 18406 18407
spec 79 6818 17153
spec 18408 17724 18409
subst 18288 18315 18290 18405 18410
subst 18288 18290 18145 18313 18411
refl 18285
law 18413
subst 18287 18279 18145 18412 18414
+ 1 18282
= 18283 18416
= 18281 1
* 51 6786
+ 233 18419
* 51 17686
+ 9207 18421
= 18422 1
+ 5 18419
+ 17 18421
= 18425 25
spec 56 6786 2429
refl 18424
law 18428
subst 18426 18419 6786 18427 18429
+ 1 18421
= 18422 18431
refl 18420
law 18433
subst 18432 233 5 10675 18434
subst 18423 18424 17724 18430 18435
* 51 25
+ 9207 55
= 18437 18438
spec 10508 5 10509
spec 18439 6786 18440
subst 18418 18420 17724 18436 18441
refl 18280
law 18443
subst 18417 18278 17724 18442 18444
subst 18284 18285 18146 18415 18445
* 18141 1
+ 55 18406
= 18447 18448
spec 9271 18137 9272
spec 18449 17724 18450
subst 18143 18280 18146 18446 18451
subst 18143 18146 18068 18277 18452
* 18138 516
* 18141 17661
= 18455 18447
refl 18454
law 18457
subst 18456 516 17724 18046 18458
* 1 17661
= 17662 18460
= 737 1
+ 18137 51
+ 18140 51
= 18464 1
+ 51 6818
+ 1 18466
+ 5 302
= 18468 8907
spec 34 1 2429
spec 33 51 18470
spec 18469 6818 18471
+ 6818 51
+ 1 18473
+ 9852 51
+ 5 18475
= 18476 8
+ 9852 1
+ 1 9852
= 18478 18479
spec 15 6818 2429
spec 18480 51 18481
refl 18474
law 18483
subst 18477 18473 18466 18482 18484
+ 18140 1
+ 5 18478
= 18486 18487
spec 22 6818 17029
spec 18488 51 18489
subst 18465 18474 18467 18485 18490
subst 18465 18467 18138 18472 18491
s 18137
= 1 18464
+ 18137 0
s 18495
+ 18140 0
s 18497
= 18498 193
add0 18137
law 18500
refl 18496
law 18502
subst 18499 18495 18137 18501 18503
addS 18137 0
law 18505
subst 18465 18496 18493 18504 18506
refl 18463
law 18508
subst 18494 18463 18493 18507 18509
= 737 193
= 639 1
* 17808 1
* 17215 5
= 18514 1
+ 55 324
+ 233 17864
= 18517 1
+ 1 324
+ 5 17864
= 18520 8
spec 18040 1 18041
refl 18519
law 18523
subst 18521 324 6818 18522 18524
+ 1 17864
= 18517 18526
refl 18516
law 18528
subst 18527 55 1 11056 18529
subst 18518 18519 18137 18525 18530
* 17215 1
+ 55 3398
= 18532 18533
spec 9271 112 9272
spec 18534 1 18535
subst 18515 18516 18137 18531 18536
= 639 64
refl 374
law 18539
subst 18538 369 17808 18014 18540
subst 18512 18513 18137 18537 18541
refl 515
law 18543
subst 18511 374 18137 18542 18544
subst 18462 18493 18463 18510 18545
subst 18462 18463 18138 18492 18546
refl 517
law 18548
subst 18461 515 18138 18547 18549
subst 18136 18454 18139 18459 18550
subst 18136 18139 18068 18453 18551
refl 518
law 18553
subst 18135 517 18068 18552 18554
subst 17664 18069 17674 18134 18555
subst 17664 17674 522 18064 18556
gen 18557
gen 18558
gen 18559
gen 18560
mp 527 17660 18561
intro 18562
imp 494 16474
all 18564
imp 18565 89
all 18566
imp 18567 89
imp 204 18568
all 18569
spec 18569 1 2429
spec 92 1 2429
mp 92 18571 18572
intro 18573
imp 373 16474
all 18575
imp 18576 89
all 18577
imp 18578 89
imp 450 18579
imp 18569 18580
all 18581
imp 1240 505
all 18583
imp 18584 89
all 18585
imp 18586 89
imp 97 18587
ind 18569
* 6 112
s 18590
* 18591 1
* 253 0
s 18593
= 18592 18594
imp 18595 89
all 18596
imp 18597 89
imp 1240 18598
all 18599
spec 18585 0 2429
spec 181 1 2429
imp 97 186
imp 251 18603
all 13386
spec 125 193 2429
spec 18605 0 18606
spec 18604 1 18607
mp 1240 18608 2429
mp 97 18609 4274
mp 180 18602 18610
intro 18611
dne 18612
intro 18613
gen 18614
mp 18600 18601 18615
intro 18616
intro 18617
mp 18588 18589 18618
spec 15724 5 15725
mp 102 18620 15727
mp 450 18621 2429
mp 204 2429 18622
* 15216 17
s 18624
= 16484 18625
imp 18626 89
all 18627
imp 18628 89
imp 6196 18629
all 18630
imp 18631 89
all 18632
imp 18633 89
* 455 5
= 18635 16671
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
* 585 5
= 18642 16682
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 2137 18649
imp 6015 18650
imp 15214 18651
imp 15207 18652
imp 14785 15264
imp 315 18654
all 18655
* 756 5
s 16707
= 18657 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 450 18665
imp 4399 18666
imp 18656 18667
imp 15260 18668
all 18669
= 302 590
imp 18671 89
all 18672
imp 18673 89
= 59 761
imp 18675 89
all 18676
imp 18677 89
imp 434 18678
imp 315 18679
all 18680
* 789 5
* 14517 1
s 18683
= 18682 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 450 18691
imp 446 18692
imp 18681 18693
imp 18674 18694
all 18695
all 18696
spec 471 112 2429
spec 18697 17 18698
spec 18670 17 18699
spec 18653 5 18700
mp 430 18701 2429
mp 442 18702 2429
spec 92 17 2429
mp 5959 18703 18704
mp 811 18705 2429
= 7 634
imp 18707 89
all 18708
imp 18709 89
* 16812 17
s 18711
= 16840 18712
imp 18713 89
all 18714
imp 18715 89
imp 18710 18716
all 18717
imp 18718 89
all 18719
imp 18720 89
= 7 844
imp 18722 89
all 18723
imp 18724 89
* 15477 1
* 15508 17
s 18727
= 18726 18728
imp 18729 89
all 18730
imp 18731 89
imp 18725 18732
all 18733
imp 18734 89
all 18735
imp 18736 89
* 127 18712
+ 18738 17
* 16812 18739
s 18740
= 16840 18741
imp 18742 89
all 18743
imp 18744 89
imp 18710 18745
all 18746
* 17 16671
+ 18748 1
spec 18735 18749 2429
* 789 1
= 18751 5
imp 18752 89
all 18753
imp 18754 89
s 16913
* 16533 18756
* 112 18756
+ 18758 5
* 15216 18759
s 18760
= 1 18741
* 16812 1
s 18763
* 127 18764
+ 18765 1
* 16812 18766
s 18767
* 16814 18764
= 18768 18769
* 15508 1
s 18771
* 5 18772
+ 18773 1
* 15508 18774
s 18775
* 15508 5
s 18777
* 18778 18772
= 18776 18779
all 18780
spec 482 15216 2429
spec 18781 112 18782
spec 18770 5 18783
refl 18761
law 18785
subst 18762 18761 18757 18784 18786
imp 4689 89
* 16814 18712
= 16840 18789
imp 18790 89
all 18791
imp 18792 89
* 15508 435
s 18794
= 18751 18795
imp 18796 89
all 18797
imp 18798 89
* 18795 5
= 18751 18800
imp 18801 89
all 18802
imp 18803 89
imp 18799 18804
= 16764 17
imp 18806 89
all 18807
imp 18808 89
= 16764 69
imp 18810 89
all 18811
imp 18812 89
imp 18809 18813
all 18814
* 193 583
s 18816
spec 335 18817 2429
spec 18815 16533 18818
spec 18805 18756 18819
= 18726 18795
imp 18821 89
all 18822
imp 18823 89
imp 2492 18824
spec 18825 1 2429
spec 209 127 16425
spec 338 1 2429
spec 337 127 18828
mp 18710 18829 2429
mp 3969 18827 18830
mp 18788 18831 2429
mp 2355 18826 18832
mp 16844 18820 18833
mp 18793 2429 18834
intro 18835
* 15508 112
s 18837
* 18795 18838
= 18726 18839
imp 18840 89
all 18841
imp 18842 89
subst 3400 1 127 2429 3512
* 844 761
s 18845
* 18846 1
= 18847 5
imp 18848 89
all 18849
imp 18850 89
* 18756 16533
= 1 18789
* 16814 1
* 1 16814
= 18854 18855
spec 66 16533 2429
spec 18856 18756 18857
refl 18757
law 18859
subst 18853 18757 18852 18858 18860
* 14487 1
= 18862 18712
imp 18863 89
all 18864
imp 18865 89
= 18847 18838
imp 18867 89
all 18868
imp 18869 89
* 18838 5
= 18847 18871
imp 18872 89
all 18873
imp 18874 89
imp 18870 18875
* 948 794
s 18877
* 18878 1
= 18879 17
imp 18880 89
all 18881
imp 18882 89
= 18879 69
imp 18884 89
all 18885
imp 18886 89
imp 18883 18887
all 18888
spec 335 14458 2429
spec 18889 18756 18890
spec 18876 16533 18891
* 14458 17
= 18893 18756
spec 18864 17 2429
mp 18894 18895 2429
intro 18896
mp 18866 18892 18897
subst 18851 18852 18757 18861 18898
subst 18843 127 1 18844 18899
mp 18793 2429 18900
intro 18901
mp 18788 18836 18902
intro 18903
dne 18904
subst 18755 18757 18761 18787 18905
intro 18906
gen 18907
mp 18747 18750 18908
intro 18909
mp 18737 2429 18910
intro 18911
gen 18912
mp 18638 2429 18913
intro 18914
dne 18915
mp 18721 2429 18916
intro 18917
gen 18918
mp 18641 18706 18919
intro 18920
dne 18921
mp 18634 2429 18922
intro 18923
gen 18924
mp 18567 18623 18925
intro 18926
dne 18927
intro 18928
intro 18929
gen 18930
mp 18582 18619 18931
mp 18570 18574 18932
intro 18933
intro 18934
gen 18935
gen 18936
mp 514 18563 18937
intro 18938
s 148
* 17 18940
+ 18941 5
* 112 18942
s 18943
= 18944 1
* 17 17
* 5 18946
* 1 18947
+ 10617 6784
+ 18948 18949
+ 51 18950
s 419
* 18952 18940
= 1 18953
= 18953 1
+ 51 6784
+ 51 10617
* 18956 18957
+ 51 6786
+ 51 9841
* 18959 18960
= 18961 1
+ 18948 6784
+ 18957 18963
* 5 17667
+ 18965 6786
+ 18960 18966
= 18967 1
+ 10617 18963
+ 51 18969
+ 9841 18966
+ 51 18971
= 18972 302
+ 18965 1
+ 9841 18974
+ 9841 1
+ 18965 18976
= 18975 18977
+ 9887 8
+ 9887 1
+ 5 18980
= 18979 18981
all 18982
spec 34 10617 2429
spec 18983 18948 18984
spec 18978 6784 18985
refl 18970
law 18987
subst 18973 18969 18950 18986 18988
+ 18960 1
+ 51 18976
= 18990 18991
spec 8909 10617 8910
spec 18992 18963 18993
subst 18968 18970 18951 18989 18994
* 51 18957
* 6784 18957
+ 18996 18997
* 51 18960
* 6786 18960
+ 18999 19000
= 19001 1
+ 18957 18997
+ 18960 19000
= 19004 18990
= 19000 1
+ 6784 18948
+ 6786 1
+ 1 6786
= 19008 19009
spec 15 6784 2429
spec 19010 18948 19011
* 6784 10617
+ 17960 19013
* 6786 51
* 6786 9841
+ 19015 19016
= 19017 1
+ 6784 19013
+ 6786 19016
= 19020 19008
= 19016 1
* 1 18946
* 5 19023
* 5 17666
* 17 19025
= 19026 1
* 64 18946
spec 10574 18946 10575
* 59 18946
* 69 17666
* 1 17666
= 19031 19032
refl 19030
law 19034
subst 19033 59 64 10620 19035
= 1 19031
spec 84 18946 10625
subst 19037 19030 19024 19038 19035
subst 19027 19030 19028 19036 19039
subst 19027 19028 18948 19029 19040
* 17 10617
* 5 19042
* 112 9841
* 17 19044
= 19045 70
= 19044 1
* 10617 17
* 9841 1
* 5 324
= 19049 19050
spec 85 17 10387
spec 19051 17 19052
* 70 17
* 148 112
= 19055 6818
spec 6841 1 6842
refl 19054
law 19058
subst 19056 70 10617 19057 19059
= 1 19055
spec 17900 1 17901
spec 6809 17 19062
subst 19061 19054 19042 19063 19059
subst 19047 19054 19048 19060 19064
subst 19047 19048 19023 19053 19065
refl 19043
law 19067
subst 19046 19042 19023 19066 19068
spec 6852 10617 6853
subst 19022 19043 19024 19069 19070
subst 19022 19024 18948 19041 19071
refl 19019
law 19073
subst 19021 19013 18948 19072 19074
+ 1 19016
= 19017 19076
spec 53 6784 2429
refl 19014
law 19079
subst 19077 17960 6784 19078 19080
subst 19018 19019 19007 19075 19081
* 6786 302
+ 19015 6850
= 19083 19084
* 17686 8
* 17686 5
+ 19087 17894
= 19086 19088
all 19089
spec 74 6784 2429
spec 19090 51 19091
spec 19085 10617 19092
subst 19006 19014 19007 19082 19093
subst 19006 19007 18963 19012 19094
refl 19003
law 19096
subst 19005 18997 18963 19095 19097
+ 1 19000
= 19001 19099
= 18999 1
* 51 51
* 51 10617
+ 19102 19103
* 51 9841
+ 19102 19105
= 19106 1
+ 51 19103
+ 51 19105
= 19109 302
spec 56 10617 2429
refl 19108
law 19112
subst 19110 19103 10617 19111 19113
+ 1 19105
= 19106 19115
spec 56 51 2429
refl 19104
law 19118
subst 19116 19102 51 19117 19119
subst 19107 19108 18957 19114 19120
* 51 302
+ 19102 55
= 19122 19123
spec 10508 51 10509
spec 19124 10617 19125
subst 19101 19104 18957 19121 19126
refl 18998
law 19128
subst 19100 18996 18957 19127 19129
subst 19002 19003 18964 19098 19130
* 18959 1
+ 55 6850
= 19132 19133
spec 9271 6784 9272
spec 19134 18957 19135
subst 18962 18998 18964 19131 19136
subst 18962 18964 18951 18995 19137
* 18956 473
* 18959 18940
= 19140 19132
= 18940 1
+ 10617 51
+ 1 9841
= 18976 19144
spec 15 10617 2429
spec 19145 51 19146
s 10617
+ 9841 51
= 1 19149
= 19149 1
+ 10617 0
s 19152
+ 9841 0
s 19154
= 19155 193
add0 10617
law 19157
refl 19153
law 19159
subst 19156 19152 10617 19158 19160
addS 10617 0
law 19162
subst 19151 19153 19148 19161 19163
refl 19143
law 19165
subst 19150 19143 19148 19164 19166
= 18940 193
refl 473
law 19169
subst 19168 70 10617 19057 19170
subst 19142 19148 19143 19167 19171
subst 19142 19143 18957 19147 19172
refl 19139
law 19174
subst 19141 473 18957 19173 19175
* 1 18940
= 18953 19177
= 18952 1
+ 6784 51
spec 19010 51 19011
s 6784
+ 6786 51
= 1 19183
= 19183 1
+ 6784 0
s 19186
+ 6786 0
s 19188
= 19189 193
add0 6784
law 19191
refl 19187
law 19193
subst 19190 19186 6784 19192 19194
addS 6784 0
law 19196
subst 19185 19187 19182 19195 19197
refl 19180
law 19199
subst 19184 19180 19182 19198 19200
= 18952 193
refl 478
law 19203
subst 19202 69 6784 6843 19204
subst 19179 19182 19180 19201 19205
subst 19179 19180 18956 19181 19206
refl 479
law 19208
subst 19178 478 18956 19207 19209
subst 18955 19139 18958 19176 19210
subst 18955 18958 18951 19138 19211
subst 18954 479 18951 19212 19209
+ 18950 51
+ 9841 6786
+ 18965 19215
+ 19216 51
= 19217 1
+ 51 18949
+ 18948 19219
+ 18965 302
+ 51 18974
= 19221 19222
* 17 17689
+ 19224 8
+ 19224 1
+ 5 19226
= 19225 19227
all 19228
spec 34 18948 2429
spec 19229 51 19230
spec 19223 18949 19231
+ 18949 51
+ 18948 19233
+ 19215 51
+ 18965 19235
= 19236 18974
= 19235 1
+ 10617 18956
+ 9841 302
= 19240 18991
spec 18983 51 18984
spec 19241 6784 19242
+ 10617 19180
+ 9841 19183
= 19245 18976
refl 19244
law 19247
subst 19246 19180 18956 19181 19248
+ 19215 1
+ 9841 19008
= 19250 19251
+ 9887 5
+ 19253 1
= 19254 18979
all 19255
spec 23 10617 2429
spec 19256 6784 19257
spec 19252 51 19258
subst 19238 19244 19239 19249 19259
subst 19238 19239 19219 19243 19260
refl 19234
law 19262
subst 19237 19233 19219 19261 19263
+ 19216 1
+ 18965 19250
= 19265 19266
+ 19224 5
+ 19268 1
= 19269 19225
all 19270
spec 23 18948 2429
spec 19271 18949 19272
spec 19267 51 19273
subst 19218 19234 19220 19264 19274
subst 19218 19220 18951 19232 19275
s 18950
= 1 19217
+ 18950 0
s 19279
+ 19216 0
s 19281
= 19282 193
add0 18950
law 19284
refl 19280
law 19286
subst 19283 19279 18950 19285 19287
addS 18950 0
law 19289
subst 19218 19280 19277 19288 19290
refl 19214
law 19292
subst 19278 19214 19277 19291 19293
= 18944 193
= 18943 1
* 1 6784
+ 19297 5
+ 1 19298
* 17 19299
* 5 6786
+ 19301 17
+ 5 19302
* 112 19303
= 19304 1
* 17 19298
+ 70 19306
* 112 19302
+ 148 19308
= 19309 1
+ 10617 19306
+ 9841 19308
= 19312 18976
= 19308 1
* 17 19297
+ 19315 69
* 112 19301
+ 19317 419
= 19318 1
+ 18948 69
+ 18965 419
= 19321 18974
refl 19320
law 19323
subst 19322 69 6784 6843 19324
+ 1 419
= 19318 19326
= 19317 1
* 17 6784
* 1 19329
* 5 18335
= 19331 59
= 18335 1
* 6784 17
spec 6852 17 6853
* 69 17
= 18341 6818
refl 19336
law 19338
subst 19337 69 6784 6843 19339
= 1 18341
* 419 1
* 112 70
= 19342 19343
spec 17900 5 17901
spec 19344 17 19345
subst 19341 19336 19329 19346 19339
subst 19333 19336 19334 19340 19347
subst 19333 19334 18947 19335 19348
refl 19330
law 19350
subst 19332 19329 18947 19349 19351
* 10617 6784
spec 19051 6784 19052
* 70 6784
* 148 6786
= 19356 17665
refl 19355
law 19358
subst 19357 70 10617 19057 19359
= 1 19356
spec 6809 6784 19062
subst 19361 19355 19315 19362 19359
subst 19328 19355 19353 19360 19363
subst 19328 19353 19330 19354 19364
subst 19328 19330 18948 19352 19365
refl 19316
law 19367
subst 19327 19315 18948 19366 19368
subst 19319 19320 18963 19325 19369
+ 19301 1
* 112 19371
+ 19317 324
= 19372 19373
spec 17867 19297 17868
spec 19374 5 19375
subst 19314 19316 18963 19370 19376
refl 19311
law 19378
subst 19313 19306 18963 19377 19379
+ 1 19308
= 19309 19381
refl 19307
law 19383
subst 19382 70 10617 19057 19384
subst 19310 19311 18969 19380 19385
spec 17867 1 17868
spec 11037 19298 19387
subst 19305 19307 18969 19386 19388
subst 19305 18969 18950 18986 19389
= 18943 324
= 18942 1
+ 19298 1
+ 19302 5
= 19394 1
+ 19297 13
+ 19301 8
+ 5 19371
= 19397 19398
* 17 17686
+ 19400 8
+ 19400 1
+ 5 19402
= 19401 19403
all 19404
spec 34 19297 2429
spec 19405 1 19406
spec 19399 5 19407
+ 19297 8
+ 19301 18
= 19410 19371
refl 19409
law 19412
subst 19411 8 13 17268 19413
+ 19302 1
+ 19301 25
= 19415 19416
+ 19400 5
+ 19418 1
= 19419 19401
all 19420
spec 23 19297 2429
spec 19421 5 19422
spec 19417 1 19423
subst 19395 19409 19396 19414 19424
subst 19395 19396 19299 19408 19425
= 18942 13
= 18941 1
* 5 18957
* 17 18960
= 19430 1
+ 5 19297
spec 16447 19297 16448
* 5 10617
+ 6642 19434
* 17 9841
+ 17082 19436
= 19437 1
+ 5 19434
+ 17 19436
= 19440 25
= 19436 1
* 64 17
spec 10574 17 10575
* 59 17
* 69 112
= 19446 6818
refl 19445
law 19448
subst 19447 59 64 10620 19449
= 1 19446
spec 84 17 10625
subst 19451 19445 19434 19452 19449
subst 19442 19445 19443 19450 19453
subst 19442 19443 19297 19444 19454
refl 19439
law 19456
subst 19441 19434 19297 19455 19457
+ 1 19436
= 19437 19459
refl 19435
law 19461
subst 19460 6642 5 17100 19462
subst 19438 19439 19432 19458 19463
spec 17107 10617 17108
subst 19431 19435 19432 19464 19465
subst 19431 19432 19298 19433 19466
= 18941 70
refl 474
law 19469
subst 19468 473 18957 19173 19470
subst 19428 19429 19298 19467 19471
refl 475
law 19473
subst 19427 474 19298 19472 19474
subst 19392 19393 19299 19426 19475
refl 476
law 19477
subst 19391 475 19299 19476 19478
subst 19296 19300 18950 19390 19479
refl 477
law 19481
subst 19295 476 18950 19480 19482
subst 18945 19277 19214 19294 19483
subst 18945 19214 18951 19276 19484
subst 18945 18951 479 19213 19485
gen 19486
gen 19487
gen 19488
mp 483 18939 19489
intro 19490
* 13848 5
* 14458 1
s 19493
= 19492 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
= 58 435
imp 19502 89
all 19503
spec 15213 193 2429
spec 306 1 2429
mp 306 19505 19506
imp 706 186
imp 3822 19508
spec 18605 17 18606
spec 19509 112 19510
+ 193 5
= 19512 17
spec 492 5 2429
+ 6 17
= 19515 1
+ 51 13
+ 168 5
= 1 19518
= 19518 1
+ 2658 5
= 19521 1
+ 51 18
= 19523 302
refl 8907
law 19525
subst 19524 8 13 17268 19526
+ 2658 1
+ 51 25
= 19528 19529
spec 8909 5 8910
spec 19530 1 19531
subst 19522 8907 19517 19527 19532
= 19518 13
= 168 1
+ 5 51
spec 16447 51 16448
+ 17 51
= 1 19538
= 19538 1
s 6402
s 6404
= 19542 193
refl 19541
law 19544
subst 19543 6402 5 6637 19545
addS 5 0
law 19547
subst 19540 19541 6 19546 19548
refl 19536
law 19550
subst 19539 19536 6 19549 19551
subst 19535 19536 3872 19537 19552
refl 7
law 19554
subst 19534 6 3872 19553 19555
subst 19520 8906 19517 19533 19556
subst 19519 7 19517 19557 19555
+ 302 5
spec 8909 1 8910
spec 8908 5 19560
= 19515 42
= 6 1
+ 1 51
spec 15 1 2429
spec 14 51 19565
= 1 19536
= 19536 1
s 13428
= 19541 193
refl 19569
law 19571
subst 19570 13428 1 13442 19572
addS 1 0
law 19574
subst 19568 19569 193 19573 19575
refl 19564
law 19577
subst 19567 19564 193 19576 19578
subst 19563 19564 302 19566 19579
refl 19512
law 19581
subst 19562 193 302 19580 19582
subst 19516 19559 19517 19561 19583
subst 19516 19517 7 19558 19584
subst 19516 7 17 2429 19585
mp 19513 19514 19586
intro 19587
mp 494 19511 19588
mp 1780 19589 2429
mp 2137 19507 19590
* 15359 5
s 18862
= 19592 19593
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
* 13848 1
* 13847 13847
* 13847 19602
s 19603
= 19601 19604
imp 19605 89
all 19606
= 302 13847
imp 19608 89
all 19609
imp 19610 89
spec 417 451 2429
spec 7898 435 7899
mp 7888 19613 7901
mp 15260 19614 2429
mp 19611 19612 19615
* 634 761
s 19617
* 19618 5
s 18847
= 19619 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
* 632 17
* 632 15358
* 19628 19629
+ 19630 5
* 15359 19631
= 19632 19593
imp 19633 89
all 19634
imp 19635 89
* 369 13847
* 11962 19637
+ 19638 1
spec 19625 19639 2429
* 13848 19639
* 14458 19638
s 19642
= 19641 19643
spec 19634 19638 2429
= 19632 1
* 13848 19638
+ 19647 19601
* 15359 19630
+ 19649 19592
= 19650 1
+ 19647 19604
* 15358 15358
* 15358 19653
s 19654
+ 19649 19655
= 19656 1
* 584 19638
s 19658
+ 19647 19659
* 14396 19630
s 19661
+ 19649 19662
= 19663 1
+ 13848 584
* 19665 19638
s 19666
+ 15359 14396
* 19668 19630
s 19669
* 1 19630
s 19671
= 19670 19672
= 1 14487
= 14487 1
+ 369 168
* 19676 583
s 19677
+ 632 369
* 19679 590
s 19680
= 19681 1
+ 13847 584
s 19683
= 1 19668
+ 15359 1
+ 15358 1
s 19687
= 19686 19688
spec 11 13847 2429
spec 19689 584 19690
refl 19665
law 19692
subst 19685 19665 19684 19691 19693
= 19681 193
* 19679 1
+ 642 374
= 19696 19697
+ 634 5
* 19699 1
+ 8027 59
= 19700 19701
all 19702
spec 80 369 2429
spec 19703 168 19704
spec 19698 583 19705
refl 19678
law 19707
subst 19695 19677 19683 19706 19708
subst 19682 19684 19665 19694 19709
s 7697
= 14487 19711
s 1465
= 1 19679
addS 369 17
law 19715
refl 19676
law 19717
subst 19714 19676 19713 19716 19718
= 634 193
+ 632 112
= 1 19721
refl 1465
law 19723
subst 19722 1465 127 2429 19724
refl 632
law 19726
subst 19720 127 1465 19725 19727
subst 17236 19713 19676 19719 19728
refl 14458
law 19730
subst 19712 632 19676 19729 19731
subst 19675 19678 19665 19710 19732
subst 19674 14458 19665 19733 19731
refl 19667
law 19735
subst 19673 19665 14458 19734 19736
+ 19647 19658
s 19738
+ 19649 19661
s 19740
= 19741 193
= 1 19669
* 19668 1
* 15359 1
* 14396 1
+ 19745 19746
= 19744 19747
+ 19618 5
* 19749 1
* 19618 1
+ 19751 59
= 19750 19752
all 19753
spec 80 13848 2429
spec 19754 584 19755
spec 19748 19638 19756
refl 19666
law 19758
subst 19743 19666 19738 19757 19759
refl 19739
law 19761
subst 19742 19738 19666 19760 19762
addS 19647 19658
law 19764
subst 19664 19739 19667 19763 19765
subst 19664 19667 19643 19737 19766
+ 19649 193
= 19656 19768
= 1 19661
= 19661 1
* 168 11962
* 583 19637
* 19772 19773
* 590 19629
* 1 19775
= 19776 19654
* 369 19628
= 1 19778
= 19778 1
* 369 267
* 632 13612
= 19782 642
refl 19781
law 19784
subst 19783 267 583 2429 19785
+ 19301 9841
+ 6784 19787
+ 5 19788
= 1 19782
= 19782 1
+ 5 6784
* 17808 19792
* 17215 17669
= 19794 1
+ 19792 19787
+ 17669 1
+ 17 19008
= 19797 19798
spec 16988 6784 16989
spec 19799 19787 19800
* 51 19792
* 112 19792
+ 19802 19803
* 51 17669
* 127 17669
+ 19805 19806
= 19807 1
+ 19792 19803
+ 17669 19806
= 19810 19797
= 19806 1
+ 9841 19301
+ 1 9887
= 18980 19814
spec 15 9841 2429
spec 19815 19301 19816
* 112 6784
+ 148 19818
* 127 6786
+ 146 19820
= 19821 1
+ 9841 19818
+ 9887 19820
= 19824 18980
= 19820 1
* 5 419
* 17 3308
= 19828 70
refl 19827
law 19830
subst 19829 419 6786 18042 19831
* 9841 17
* 9887 1
* 17 3398
= 19834 19835
spec 6810 112 6811
spec 19836 17 19837
* 148 17
* 146 112
= 19840 6818
refl 19839
law 19842
subst 19841 148 9841 18374 19843
= 1 19840
* 146 1
* 127 70
= 19846 19847
spec 10339 5 10340
spec 19848 17 19849
subst 19845 19839 19818 19850 19843
subst 19826 19839 19833 19844 19851
subst 19826 19833 19827 19838 19852
subst 19826 19827 19301 19832 19853
refl 19823
law 19855
subst 19825 19818 19301 19854 19856
+ 1 19820
= 19821 19858
refl 19819
law 19860
subst 19859 148 9841 18374 19861
subst 19822 19823 19813 19857 19862
* 127 25
+ 146 3398
= 19864 19865
* 435 8
+ 6814 10390
= 19867 19868
all 19869
spec 74 112 2429
spec 19870 5 19871
spec 19866 6784 19872
subst 19812 19819 19813 19863 19873
subst 19812 19813 19787 19817 19874
refl 19809
law 19876
subst 19811 19803 19787 19875 19877
+ 1 19806
= 19807 19879
= 19805 1
* 51 6784
+ 233 19882
+ 9207 18419
= 19884 1
+ 5 19882
+ 17 18419
= 19887 25
spec 56 6784 2429
refl 19886
law 19890
subst 19888 19882 6784 19889 19891
+ 1 18419
= 19884 19893
refl 19883
law 19895
subst 19894 233 5 10675 19896
subst 19885 19886 19792 19892 19897
spec 18439 6784 18440
subst 19881 19883 19792 19898 19899
refl 19804
law 19901
subst 19880 19802 19792 19900 19902
subst 19808 19809 19796 19878 19903
spec 18534 19792 18535
subst 19795 19804 19796 19904 19905
subst 19795 19796 19789 19801 19906
* 17808 267
* 17215 13612
= 19909 18532
= 13612 1
* 2658 5
* 17808 17
= 19913 1
+ 233 69
+ 9207 419
= 19916 1
+ 5 69
+ 17 419
= 19919 25
refl 19918
law 19921
subst 19920 69 6784 6843 19922
= 19916 19326
refl 19915
law 19925
subst 19924 233 5 10675 19926
subst 19917 19918 19792 19923 19927
= 18513 18516
spec 9271 17 9272
spec 19929 5 19930
subst 19914 19915 19792 19928 19931
= 13612 10617
= 369 1
spec 14896 51 14897
= 1 17997
= 17997 1
= 18001 193
add0 17
law 19939
refl 19542
law 19941
subst 19938 6404 17 19940 19942
addS 17 0
law 19944
subst 19937 19542 168 19943 19945
refl 19538
law 19947
subst 19936 19538 168 19946 19948
subst 19934 19538 2658 19935 19949
refl 267
law 19951
subst 19933 168 2658 19950 19952
subst 19911 19912 19792 19932 19953
refl 19908
law 19955
subst 19910 267 19792 19954 19956
* 1 13612
= 19782 19958
subst 19959 369 17808 18014 19785
subst 19791 19908 19793 19957 19960
subst 19791 19793 19789 19907 19961
subst 19790 19781 19789 19962 19785
+ 5 9841
* 2658 19964
+ 17 9887
* 17808 19966
= 19967 1
+ 6784 19301
+ 19964 19969
+ 6786 19400
+ 19966 19971
= 19972 1
+ 9841 19969
+ 5 19974
+ 9887 19971
+ 17 19976
= 19977 25
= 19976 1
+ 6784 19813
+ 9887 19400
+ 6786 19981
= 19982 19008
refl 19980
law 19984
subst 19983 19813 19787 19817 19985
+ 9887 19008
+ 6786 18980
= 19987 19988
+ 9843 8
+ 9843 1
+ 5 19991
= 19990 19992
all 19993
spec 34 9841 2429
spec 19994 6784 19995
spec 19989 19301 19996
subst 19979 19980 19788 19986 19997
refl 19975
law 19999
subst 19978 19974 19788 19998 20000
+ 19966 1
+ 17 18980
= 20002 20003
spec 16988 9841 16989
spec 20004 19969 20005
subst 19973 19975 19789 20001 20006
* 51 19964
* 17 19964
+ 20008 20009
* 51 19966
* 112 19966
+ 20011 20012
= 20013 1
+ 19964 20009
+ 19966 20012
= 20016 20002
= 20012 1
+ 69 19436
* 112 9887
+ 419 20020
= 20021 1
+ 6784 19436
+ 6786 20020
= 20024 19008
= 20020 1
* 6784 112
spec 6852 112 6853
* 419 127
= 20029 10431
refl 19446
law 20031
subst 20030 69 6784 6843 20032
= 1 20029
spec 19344 112 19345
subst 20034 19446 19436 20035 20032
subst 20026 19446 20027 20033 20036
subst 20026 20027 19301 20028 20037
refl 20023
law 20039
subst 20025 19436 19301 20038 20040
+ 1 20020
= 20021 20042
refl 20019
law 20044
subst 20043 69 6784 6843 20045
subst 20022 20023 19969 20041 20046
* 112 25
+ 419 324
= 20048 20049
spec 17867 5 17868
spec 20050 9841 20051
subst 20018 20019 19969 20047 20052
refl 20015
law 20054
subst 20017 20009 19969 20053 20055
+ 1 20012
= 20013 20057
= 20011 1
+ 233 19105
* 51 9887
+ 9207 20061
= 20062 1
+ 5 19105
+ 17 20061
= 20065 25
spec 56 9841 2429
refl 20064
law 20068
subst 20066 19105 9841 20067 20069
+ 1 20061
= 20062 20071
refl 20060
law 20073
subst 20072 233 5 10675 20074
subst 20063 20064 19964 20070 20075
spec 18439 9841 18440
subst 20059 20060 19964 20076 20077
refl 20010
law 20079
subst 20058 20008 19964 20078 20080
subst 20014 20015 19970 20056 20081
spec 19929 19964 19930
subst 19968 20010 19970 20082 20083
subst 19968 19970 19789 20007 20084
* 2658 11962
* 17808 19628
= 20087 18513
= 19628 1
* 17808 5
* 17215 17
= 20091 1
+ 233 148
+ 9207 146
= 20094 1
+ 5 148
+ 17 146
= 20097 25
refl 20096
law 20099
subst 20098 148 9841 18374 20100
+ 1 146
= 20094 20102
refl 20093
law 20104
subst 20103 233 5 10675 20105
subst 20095 20096 19964 20101 20106
spec 18534 5 18535
subst 20092 20093 19964 20107 20108
= 19628 10617
refl 11962
law 20111
subst 20110 369 17808 18014 20112
subst 20089 20090 19964 20109 20113
refl 20086
law 20115
subst 20088 11962 19964 20114 20116
* 1 19628
= 19778 20118
refl 19772
law 20120
subst 20119 168 2658 19950 20121
subst 19780 20086 19965 20117 20122
subst 19780 19965 19789 20085 20123
subst 19780 19789 19781 19963 20124
subst 19780 19781 13847 19786 20125
subst 19779 19772 13847 20126 20121
* 15358 1
= 20128 19654
= 1 19775
= 19775 1
* 583 369
* 20132 13847
* 590 632
* 20134 15358
* 1 15358
= 20135 20136
spec 7711 369 7712
refl 20133
law 20139
subst 20137 20132 13847 20138 20140
= 1 20135
* 20134 1
* 590 642
= 20143 20144
spec 7742 369 7743
spec 20145 13847 20146
subst 20142 20133 19773 20147 20140
subst 20131 20133 19602 20141 20148
refl 19773
law 20150
subst 20130 19773 19602 20149 20151
refl 19603
law 20153
subst 20129 19602 19773 20152 20154
subst 19777 13847 19772 20127 20155
* 19628 1
* 14396 20157
* 19778 6766
= 20158 20159
* 14442 59
* 639 10890
= 20161 20162
all 20163
* 9182 59
* 1386 70
= 20165 20166
all 20167
all 20168
spec 425 168 2429
spec 20169 583 20170
spec 20164 11962 20171
spec 20160 19637 20172
subst 19771 19774 19603 20156 20173
refl 19658
law 20175
subst 19770 19658 19603 20174 20176
refl 19652
law 20178
subst 19769 19603 19658 20177 20179
subst 19657 19660 19643 19767 20180
+ 19649 1
= 19650 20182
refl 19648
law 20184
subst 20183 19601 19604 2429 20185
subst 19651 19652 19643 20181 20186
+ 19630 1
* 15359 20188
+ 19649 19745
= 20189 20190
* 19618 8
+ 19619 19751
= 20192 20193
all 20194
spec 74 13848 2429
spec 20195 19638 20196
spec 20191 1 20197
subst 19646 19648 19643 20187 20198
mp 19644 19645 20199
intro 20200
mp 19636 19640 20201
intro 20202
mp 19627 2429 20203
intro 20204
gen 20205
mp 19607 19616 20206
intro 20207
dne 20208
mp 19600 2429 20209
intro 20210
gen 20211
mp 19504 19591 20212
intro 20213
dne 20214
mp 19501 2429 20215
intro 20216
gen 20217
mp 449 2429 20218
intro 20219
dne 20220
intro 20221
intro 20222
intro 20223
intro 20224
gen 20225
gen 20226
gen 20227
gen 20228
mp 472 19491 20229
intro 20230
* 3308 69
= 20232 1
* 112 83
* 112 69
* 127 20235
= 20236 1
* 112 10573
* 146 148
= 1 20239
spec 19848 70 19849
refl 421
law 20242
subst 20240 421 20238 20241 20243
= 20236 3398
= 20235 1
* 17 148
= 1 20247
= 20247 1
= 20247 70
refl 10573
law 20251
subst 20250 70 10617 19057 20252
subst 20249 19434 19297 19455 20253
subst 20248 10573 19297 20254 20252
* 17 64
= 19818 1
* 1 69
= 19827 59
refl 20258
law 20260
subst 20259 69 6784 6843 20261
* 10617 5
spec 19051 5 19052
* 70 5
= 19839 10617
refl 20265
law 20267
subst 20266 70 10617 19057 20268
= 1 19839
spec 6809 5 19062
subst 20270 20265 20256 20271 20268
subst 20257 20265 20263 20269 20272
subst 20257 20263 20258 20264 20273
subst 20257 20258 19297 20262 20274
= 20235 324
refl 83
law 20277
subst 20276 59 64 10620 20278
subst 20246 20256 19297 20275 20279
subst 20246 19297 10573 20255 20280
refl 20234
law 20282
subst 20245 83 10573 20281 20283
subst 20237 20238 421 20244 20284
spec 18350 59 18351
subst 20233 20234 421 20285 20286
gen 20287
gen 20288
gen 20289
gen 20290
mp 426 20231 20291
intro 20292
spec 408 1 2429
mp 315 20294 2429
* 17 18946
s 20296
= 1413 20297
imp 20298 89
all 20299
imp 20300 89
s 59
* 6 20302
= 20303 412
spec 20299 20302 2429
s 64
* 193 20306
* 1 1
* 1 20308
s 20309
= 20307 20310
subst 3310 5 193 2429 3396
* 6 5
s 20313
* 14084 20314
= 20315 1
+ 20308 20309
+ 20308 20317
+ 20308 20318
+ 1 20319
+ 1 20320
+ 1 20321
+ 51 20322
+ 51 20323
* 193 193
* 193 20325
s 20326
* 6 6
* 6 20328
s 20329
= 1 20330
= 20330 1
+ 20323 51
+ 410 411
+ 410 20334
+ 410 20335
+ 5 20336
+ 5 20337
+ 5 20338
+ 51 20339
+ 20340 51
= 20341 1
+ 20322 51
+ 51 20343
+ 20339 51
+ 51 20345
= 20346 302
= 20345 1
+ 51 20321
+ 1 20349
spec 18469 20321 18471
+ 20321 51
+ 1 20352
+ 20338 51
+ 5 20354
= 20355 8
= 20354 1
+ 51 20320
+ 1 20358
spec 18469 20320 18471
+ 20320 51
+ 1 20361
+ 20337 51
+ 5 20363
= 20364 8
= 20363 1
+ 51 20319
+ 1 20367
spec 18469 20319 18471
+ 20319 51
+ 1 20370
+ 20336 51
+ 5 20372
= 20373 8
= 20372 1
+ 51 20318
+ 20308 20376
+ 410 302
+ 410 1
+ 51 20379
= 20378 20380
+ 18946 8
+ 18946 1
+ 5 20383
= 20382 20384
all 20385
spec 34 20308 2429
spec 20386 51 20387
spec 20381 20318 20388
+ 20318 51
+ 20308 20390
+ 20335 51
+ 410 20392
= 20393 20379
= 20392 1
+ 51 20317
+ 20308 20396
spec 20381 20317 20388
+ 20317 51
+ 20308 20399
+ 20334 51
+ 410 20401
= 20402 20379
= 20401 1
+ 51 20309
+ 20308 20405
spec 20381 20309 20388
+ 20309 51
+ 20308 20408
+ 411 51
+ 410 20410
= 20411 20379
+ 411 1
+ 1 411
= 20413 20414
spec 15 20309 2429
spec 20415 51 20416
refl 20409
law 20418
subst 20412 20408 20405 20417 20419
+ 20334 1
+ 410 20413
= 20421 20422
+ 18946 5
+ 20424 1
= 20425 20382
all 20426
spec 23 20308 2429
spec 20427 20309 20428
spec 20423 51 20429
subst 20404 20409 20406 20420 20430
subst 20404 20406 20396 20407 20431
refl 20400
law 20433
subst 20403 20399 20396 20432 20434
+ 20335 1
+ 410 20421
= 20436 20437
spec 20427 20317 20428
spec 20438 51 20439
subst 20395 20400 20397 20435 20440
subst 20395 20397 20376 20398 20441
refl 20391
law 20443
subst 20394 20390 20376 20442 20444
+ 20336 1
+ 410 20436
= 20446 20447
spec 20427 20318 20428
spec 20448 51 20449
subst 20375 20391 20377 20445 20450
subst 20375 20377 20367 20389 20451
refl 20371
law 20453
subst 20374 20370 20367 20452 20454
+ 20337 1
+ 5 20446
= 20456 20457
spec 22 20319 17029
spec 20458 51 20459
subst 20366 20371 20368 20455 20460
subst 20366 20368 20358 20369 20461
refl 20362
law 20463
subst 20365 20361 20358 20462 20464
+ 20338 1
+ 5 20456
= 20466 20467
spec 22 20320 17029
spec 20468 51 20469
subst 20357 20362 20359 20465 20470
subst 20357 20359 20349 20360 20471
refl 20353
law 20473
subst 20356 20352 20349 20472 20474
+ 20339 1
+ 5 20466
= 20476 20477
spec 22 20321 17029
spec 20478 51 20479
subst 20348 20353 20350 20475 20480
subst 20348 20350 20323 20351 20481
refl 20344
law 20483
subst 20347 20343 20323 20482 20484
+ 20340 1
+ 51 20476
= 20486 20487
spec 8909 20322 8910
spec 20488 51 20489
subst 20342 20344 20324 20485 20490
s 20323
= 1 20341
+ 20323 0
s 20494
+ 20340 0
s 20496
= 20497 193
add0 20323
law 20499
refl 20495
law 20501
subst 20498 20494 20323 20500 20502
addS 20323 0
law 20504
subst 20342 20495 20492 20503 20505
refl 20333
law 20507
subst 20493 20333 20492 20506 20508
= 20330 193
= 20329 1
+ 1 20308
+ 1 20512
+ 51 20513
* 302 20514
+ 5 410
+ 5 20516
+ 51 20517
* 3872 20518
= 20519 1
+ 1 20318
+ 20514 20521
+ 5 20335
+ 20518 20523
= 20524 1
+ 20513 20521
+ 51 20526
+ 20517 20523
+ 51 20528
= 20529 302
= 20528 1
+ 20512 20521
+ 1 20532
+ 20516 20523
+ 5 20534
= 20535 8
= 20534 1
+ 20308 20521
+ 1 20538
+ 410 20523
+ 5 20540
= 20541 8
+ 410 8
+ 5 20379
= 20543 20544
spec 20386 1 20387
spec 20545 20318 20546
refl 20539
law 20548
subst 20542 20538 20320 20547 20549
+ 20516 1
= 20551 20544
spec 22 20308 17029
spec 20552 20521 20553
subst 20537 20539 20321 20550 20554
refl 20533
law 20556
subst 20536 20532 20321 20555 20557
+ 20517 1
+ 5 20551
= 20559 20560
spec 22 20512 17029
spec 20561 20521 20562
subst 20531 20533 20322 20558 20563
refl 20527
law 20565
subst 20530 20526 20322 20564 20566
+ 20518 1
+ 51 20559
= 20568 20569
spec 8909 20513 8910
spec 20570 20521 20571
subst 20525 20527 20323 20567 20572
* 51 20514
* 1 20514
+ 20574 20575
* 51 20518
* 5 20518
+ 20577 20578
= 20579 1
+ 20514 20575
+ 20518 20578
= 20582 20568
= 20578 1
* 1 20513
+ 52 20585
* 5 20517
+ 6642 20587
= 20588 1
+ 1 20585
+ 5 20587
= 20591 8
= 20587 1
* 1 20512
+ 20308 20594
* 5 20516
+ 410 20596
= 20597 20379
* 5 8
+ 410 59
= 20599 20600
spec 73 1 17128
spec 20601 20308 20602
refl 20595
law 20604
subst 20598 20594 20317 20603 20605
spec 20601 20512 20602
subst 20593 20595 20318 20606 20607
refl 20590
law 20609
subst 20592 20585 20318 20608 20610
+ 1 20587
= 20588 20612
refl 20586
law 20614
subst 20613 52 1 6645 20615
subst 20589 20590 20521 20611 20616
spec 17142 20513 17143
subst 20584 20586 20521 20617 20618
refl 20581
law 20620
subst 20583 20575 20521 20619 20621
+ 1 20578
= 20579 20623
= 20577 1
* 51 20513
+ 19102 20626
* 51 20517
+ 19102 20628
= 20629 1
+ 51 20626
+ 51 20628
= 20632 302
= 20628 1
* 51 20512
+ 55 20635
* 51 20516
+ 233 20637
= 20638 1
+ 1 20635
+ 5 20637
= 20641 8
= 20637 1
* 51 20308
+ 55 20644
* 51 410
+ 233 20646
= 20647 1
+ 1 20644
+ 5 20646
= 20650 8
spec 56 20308 2429
refl 20649
law 20653
subst 20651 20644 20308 20652 20654
+ 1 20646
= 20647 20656
refl 20645
law 20658
subst 20657 55 1 11056 20659
subst 20648 20649 20512 20655 20660
spec 10508 1 10509
spec 10507 20308 20662
subst 20643 20645 20512 20661 20663
refl 20640
law 20665
subst 20642 20635 20512 20664 20666
+ 1 20637
= 20638 20668
refl 20636
law 20670
subst 20669 55 1 11056 20671
subst 20639 20640 20513 20667 20672
spec 10507 20512 20662
subst 20634 20636 20513 20673 20674
refl 20631
law 20676
subst 20633 20626 20513 20675 20677
+ 1 20628
= 20629 20679
refl 20627
law 20681
subst 20680 19102 51 19117 20682
subst 20630 20631 20514 20678 20683
spec 19124 20513 19125
subst 20625 20627 20514 20684 20685
refl 20576
law 20687
subst 20624 20574 20514 20686 20688
subst 20580 20581 20522 20622 20689
spec 9271 1 9272
spec 9270 20514 20691
subst 20520 20576 20522 20690 20692
subst 20520 20522 20323 20573 20693
* 302 20325
* 3872 20328
= 20696 9268
= 20328 1
* 302 302
* 3872 3872
= 20700 1
+ 302 20512
spec 8908 20512 19560
* 1 302
+ 19122 20704
* 51 3872
* 5 3872
+ 20706 20707
= 20708 1
+ 302 20704
+ 3872 20707
= 20711 8906
= 20707 1
+ 52 20308
+ 6642 410
+ 1 410
= 20715 20716
refl 20714
law 20718
subst 20717 52 1 6645 20719
spec 17142 1 17143
subst 20713 20714 20512 20720 20721
refl 20710
law 20723
subst 20712 20704 20512 20722 20724
+ 1 20707
= 20708 20726
= 20706 1
+ 19102 233
= 20729 1
+ 51 55
+ 51 233
= 20732 302
refl 20731
law 20734
subst 20733 55 1 11056 20735
+ 1 233
= 20729 20737
refl 19123
law 20739
subst 20738 19102 51 19117 20740
subst 20730 20731 302 20736 20741
spec 19124 1 19125
subst 20728 19123 302 20742 20743
refl 20705
law 20745
subst 20727 19122 302 20744 20746
subst 20709 20710 20702 20725 20747
spec 9270 302 20691
subst 20701 20705 20702 20748 20749
subst 20701 20702 20514 20703 20750
* 302 193
* 3872 6
= 20753 9268
refl 20752
law 20755
subst 20754 193 302 19580 20756
* 1 6
= 20328 20758
refl 20325
law 20760
subst 20759 193 302 19580 20761
subst 20698 20752 20699 20757 20762
subst 20698 20699 20514 20751 20763
refl 20695
law 20765
subst 20697 20325 20514 20764 20766
* 1 20328
= 20329 20768
refl 20326
law 20770
subst 20769 193 302 19580 20771
subst 20511 20695 20515 20767 20772
subst 20511 20515 20323 20694 20773
refl 20327
law 20775
subst 20510 20326 20323 20774 20776
subst 20332 20492 20333 20509 20777
subst 20332 20333 20324 20491 20778
subst 20331 20327 20324 20779 20776
+ 51 302
+ 51 20512
* 20781 20782
+ 51 3872
+ 51 20516
* 20784 20785
= 20786 1
+ 1 20521
+ 51 20788
+ 20782 20789
+ 5 20523
+ 51 20791
+ 20785 20792
= 20793 1
+ 20512 20789
+ 51 20795
+ 20516 20792
+ 51 20797
= 20798 302
= 20797 1
+ 20308 20789
+ 1 20801
+ 410 20792
+ 5 20803
= 20804 8
= 20803 1
+ 20308 20788
+ 51 20807
+ 410 20791
+ 51 20809
= 20810 302
= 20809 1
spec 20545 20521 20546
subst 20812 20539 20321 20550 20813
refl 20808
law 20815
subst 20811 20807 20321 20814 20816
spec 20381 20788 20388
subst 20806 20808 20349 20817 20818
refl 20802
law 20820
subst 20805 20801 20349 20819 20821
spec 20552 20789 20553
subst 20800 20802 20350 20822 20823
subst 20800 20350 20323 20351 20824
refl 20796
law 20826
subst 20799 20795 20323 20825 20827
+ 20785 1
+ 51 20551
= 20829 20830
spec 8909 20512 8910
spec 20831 20789 20832
subst 20794 20796 20324 20828 20833
* 51 20782
* 302 20782
+ 20835 20836
* 51 20785
* 3872 20785
+ 20838 20839
= 20840 1
+ 20782 20836
+ 20785 20839
= 20843 20829
= 20839 1
+ 1 20317
+ 20782 20846
+ 5 20334
+ 20785 20848
= 20849 1
+ 20512 20846
+ 51 20851
+ 20516 20848
+ 51 20853
= 20854 302
= 20853 1
+ 20308 20846
+ 1 20857
+ 410 20848
+ 5 20859
= 20860 8
spec 20545 20317 20546
refl 20858
law 20863
subst 20861 20857 20521 20862 20864
spec 20552 20846 20553
subst 20856 20858 20788 20865 20866
refl 20852
law 20868
subst 20855 20851 20788 20867 20869
spec 20831 20846 20832
subst 20850 20852 20789 20870 20871
* 1 20782
+ 20835 20873
* 5 20785
+ 20838 20875
= 20876 1
+ 20782 20873
+ 20785 20875
= 20879 20829
= 20875 1
+ 52 20594
+ 6642 20596
= 20883 1
+ 1 20594
+ 5 20596
= 20886 8
refl 20885
law 20888
subst 20887 20594 20317 20603 20889
+ 1 20596
= 20883 20891
refl 20882
law 20893
subst 20892 52 1 6645 20894
subst 20884 20885 20846 20890 20895
spec 17142 20512 17143
subst 20881 20882 20846 20896 20897
refl 20878
law 20899
subst 20880 20873 20846 20898 20900
+ 1 20875
= 20876 20902
= 20838 1
+ 19102 20635
+ 19102 20637
= 20906 1
+ 51 20635
+ 51 20637
= 20909 302
refl 20908
law 20911
subst 20910 20635 20512 20664 20912
= 20906 20668
refl 20905
law 20915
subst 20914 19102 51 19117 20916
subst 20907 20908 20782 20913 20917
spec 19124 20512 19125
subst 20904 20905 20782 20918 20919
refl 20874
law 20921
subst 20903 20835 20782 20920 20922
subst 20877 20878 20847 20901 20923
spec 9270 20782 20691
subst 20845 20874 20847 20924 20925
subst 20845 20847 20789 20872 20926
refl 20842
law 20928
subst 20844 20836 20789 20927 20929
+ 1 20839
= 20840 20931
refl 20837
law 20933
subst 20932 20835 20782 20920 20934
subst 20841 20842 20790 20930 20935
* 20784 1
+ 55 9268
= 20937 20938
spec 9271 302 9272
spec 20939 20782 20940
subst 20787 20837 20790 20936 20941
subst 20787 20790 20324 20834 20942
* 193 1
s 20944
* 20781 20945
* 20784 20314
= 20947 20937
= 20314 1
+ 20512 51
+ 20516 51
= 20951 1
+ 51 20308
+ 1 20953
spec 18469 20308 18471
+ 20308 51
+ 1 20956
+ 410 51
+ 5 20958
= 20959 8
= 20379 20716
spec 15 20308 2429
spec 20961 51 20962
refl 20957
law 20964
subst 20960 20956 20953 20963 20965
spec 20552 51 20553
subst 20952 20957 20954 20966 20967
subst 20952 20954 20782 20955 20968
s 20512
= 1 20951
+ 20512 0
s 20972
+ 20516 0
s 20974
= 20975 193
add0 20512
law 20977
refl 20973
law 20979
subst 20976 20972 20512 20978 20980
addS 20512 0
law 20982
subst 20952 20973 20970 20981 20983
refl 20950
law 20985
subst 20971 20950 20970 20984 20986
= 20314 193
= 20313 1
* 302 1
* 3872 5
= 20991 1
+ 55 20308
+ 233 410
= 20994 20716
refl 20993
law 20996
subst 20995 55 1 11056 20997
spec 9270 1 20691
subst 20992 20993 20512 20998 20999
= 20313 64
refl 20944
law 21002
subst 21001 193 302 19580 21003
subst 20989 20990 20512 21000 21004
refl 20945
law 21006
subst 20988 20944 20512 21005 21007
subst 20949 20970 20950 20987 21008
subst 20949 20950 20782 20969 21009
refl 20946
law 21011
subst 20948 20945 20782 21010 21012
* 1 20314
= 20315 21014
s 193
= 14084 1
+ 302 51
+ 3872 51
= 21019 1
+ 51 19564
+ 51 19536
= 21022 302
refl 21021
law 21024
subst 21023 19564 302 19566 21025
spec 8908 51 19560
subst 21020 21021 20781 21026 21027
s 302
= 1 21019
+ 302 0
s 21031
+ 3872 0
s 21033
= 21034 193
add0 302
law 21036
refl 21032
law 21038
subst 21035 21031 302 21037 21039
addS 302 0
law 21041
subst 21020 21032 21029 21040 21042
refl 21018
law 21044
subst 21030 21018 21029 21043 21045
= 14084 193
refl 21016
law 21048
subst 21047 193 302 19580 21049
subst 21017 21029 21018 21046 21050
subst 21017 21018 20781 21028 21051
* 21016 20945
refl 21053
law 21054
subst 21015 21016 20781 21052 21055
subst 20316 20946 20783 21013 21056
subst 20316 20783 20324 20943 21057
subst 20316 20324 20327 20780 21058
subst 20311 193 5 20312 21059
mp 20304 20305 21060
intro 21061
mp 20301 2429 21062
intro 21063
gen 21064
mp 196 20295 21065
intro 21066
dne 21067
intro 21068
gen 21069
mp 418 20293 21070
intro 21071
spec 6697 1 6698
mp 315 21073 2429
mp 4268 21074 4310
intro 21075
mp 192 4322 21076
intro 21077
gen 21078
mp 409 21072 21079
intro 21080
imp 396 89
all 21082
= 15745 17
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 687 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
* 193 5
spec 386 21094 2429
spec 21093 17 21095
imp 695 89
all 21097
imp 21098 89
spec 21097 1 2429
imp 15752 695
* 452 1
+ 21102 5
= 21103 583
imp 21104 89
all 21105
imp 21106 89
imp 21107 89
imp 13577 21108
imp 21109 89
imp 21110 13586
all 21111
= 389 590
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 257 21117
imp 21118 89
= 590 259
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 257 21124
imp 21125 89
imp 21119 21126
all 21127
all 21128
spec 400 112 2429
spec 21129 17 21130
spec 21112 5 21131
spec 21101 1 21132
mp 396 21133 2429
mp 266 21100 21134
intro 21135
mp 21099 2429 21136
intro 21137
gen 21138
mp 21083 21096 21139
intro 21140
dne 21141
gen 21142
gen 21143
gen 21144
mp 407 21081 21145
intro 21146
mp 395 2429 15891
intro 21148
dne 21149
mp 257 2429 21150
mp 393 2429 2429
intro 21152
intro 21153
mp 395 2429 21154
intro 21155
dne 21156
spec 535 1 2429
= 1 15904
subst 21159 389 127 2429 15912
subst 3307 389 259 15913 21160
mp 260 21158 21161
intro 21162
mp 537 2429 21163
intro 21164
gen 21165
mp 392 21157 21166
intro 21167
dne 21168
mp 263 21151 21169
intro 21170
intro 21171
gen 21172
gen 21173
gen 21174
gen 21175
mp 401 21147 21176
intro 21177
= 375 168
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 373 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
imp 385 21188
all 21189
= 7 168
imp 21191 89
all 21192
imp 21193 89
+ 1413 5
= 21195 0
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21194 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
ind 385
+ 58 0
= 21207 0
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 306 21212
imp 21213 89
spec 21203 0 2429
mp 306 2429 19506
* 193 0
+ 21217 0
= 21218 0
spec 21209 0 2429
* 6 0
+ 21221 0
= 21222 1
mul0 193
law 21224
add0 21217
law 21226
subst 21223 21217 0 21225 21227
mp 21219 21220 21228
intro 21229
mp 21211 21216 21230
intro 21231
mp 21214 21215 21232
intro 21233
mp 21205 21206 21234
+ 642 5
= 21236 369
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 6196 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
mp 379 2429 2429
intro 21247
intro 21248
mp 381 2429 21249
intro 21250
dne 21251
+ 8027 5
= 21253 632
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
imp 18710 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
= 6 369
imp 21264 89
= 5173 632
imp 21266 89
all 21267
imp 21268 89
+ 642 168
= 21270 369
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
imp 21269 21275
imp 21276 89
spec 21261 6 2429
imp 19535 89
imp 21279 5243
imp 12547 21280
spec 210 6 2429
spec 21281 369 21282
mp 15094 21283 2429
mp 21265 21284 2429
mp 21269 2429 21285
+ 374 6
= 21287 168
spec 21272 1 2429
+ 639 168
= 21290 1
s 375
s 15934
= 21293 193
refl 21292
law 21295
subst 21294 375 17 2429 21296
addS 374 5
law 21298
subst 21291 21292 168 21297 21299
mp 21288 21289 21300
intro 21301
mp 21274 21286 21302
intro 21303
mp 21277 21278 21304
intro 21305
mp 21263 2429 21306
intro 21307
+ 642 0
= 21309 369
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 7892 21314
imp 21315 89
spec 21261 0 2429
spec 306 112 2429
mp 7892 2429 21318
* 369 193
+ 21320 0
= 21321 168
spec 21311 193 2429
+ 16337 0
= 21324 1
+ 374 369
= 16182 1
+ 64 1
+ 64 168
= 21328 21329
= 1 632
= 1 168
refl 6
law 21333
subst 21332 6 369 2429 21334
refl 369
law 21336
subst 21331 369 6 21335 21337
+ 58 6
refl 21339
law 21340
subst 21330 6 369 21338 21341
subst 21327 21287 168 21300 21342
mulS 369 1
law 21344
add0 21320
law 21346
subst 21325 21320 21326 21345 21347
subst 21325 21326 168 21343 21348
mp 21322 21323 21349
intro 21350
mp 21313 21319 21351
intro 21352
mp 21316 21317 21353
intro 21354
mp 21263 2429 21355
intro 21356
mp 21265 21308 21357
intro 21358
dne 21359
mp 21263 2429 21360
intro 21361
gen 21362
mp 378 21252 21363
intro 21364
dne 21365
intro 21366
mp 381 2429 16073
intro 21368
dne 21369
mp 373 21367 21370
mp 21246 2429 21371
intro 21372
gen 21373
mp 384 2429 21374
intro 21375
dne 21376
intro 21377
gen 21378
mp 21190 21235 21379
gen 21380
mp 387 21178 21381
intro 21382
imp 5248 354
imp 315 21384
all 21385
imp 21386 358
imp 21387 89
imp 21388 89
imp 315 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 366 21394
all 21395
imp 4241 354
imp 315 21397
all 21398
imp 21399 200
imp 21400 89
imp 21401 89
imp 315 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
ind 366
= 59 168
imp 21409 89
all 21410
imp 21411 89
imp 4241 21412
imp 315 21413
all 21414
imp 102 89
imp 21415 21416
imp 21417 89
imp 21418 89
imp 306 21419
imp 21420 89
spec 21405 193 2429
= 302 0
imp 21423 89
all 21424
imp 21425 89
spec 181 0 2429
imp 108 315
imp 311 21428
all 21429
spec 125 51 2429
spec 21430 1 21431
spec 21429 0 21432
mp 315 21433 2429
mp 4241 21434 2429
mp 21426 21427 21435
intro 21436
dne 21437
intro 21438
intro 21439
gen 21440
mp 21415 2429 21441
mp 102 21442 15727
intro 21443
mp 21418 21216 21444
intro 21445
mp 21421 21422 21446
intro 21447
mp 21407 21408 21448
= 8 632
imp 21450 89
all 21451
imp 21452 89
imp 21453 354
imp 315 21454
all 21455
imp 706 89
imp 21456 21457
imp 21458 89
imp 21459 89
imp 315 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
* 5 168
= 302 21466
imp 21467 89
all 21468
imp 21469 89
* 17 369
= 59 21471
imp 21472 89
all 21473
imp 21474 89
imp 5248 21475
imp 315 21476
all 21477
= 113 21466
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 21478 21483
imp 21484 89
imp 21485 89
imp 21470 21486
imp 21487 89
spec 21463 20758 2429
= 302 168
imp 21490 89
all 21491
imp 21492 89
spec 322 1 2429
spec 321 6 21494
mp 315 21495 2429
spec 306 5 2429
mp 21493 21496 21497
mp 21470 2429 21498
imp 21332 89
= 70 112
imp 21501 89
all 21502
imp 21503 89
= 70 148
imp 21505 89
all 21506
imp 21507 89
imp 21504 21508
spec 335 1 2429
spec 334 5 21510
spec 21509 168 21511
imp 434 487
imp 315 21513
spec 21514 1 2429
mp 315 21515 2429
spec 337 17 18828
spec 209 168 16425
mp 5248 21518 2429
mp 21500 21519 2429
mp 373 21517 21520
mp 350 21516 21521
mp 354 21512 21522
mp 21475 2429 21523
intro 21524
= 64 21466
spec 21473 5 2429
= 10617 21471
subst 3400 1 168 2429 3512
* 1 369
= 374 21530
spec 66 168 2429
spec 21531 5 21532
subst 21528 168 1 21529 21533
mp 21526 21527 21534
intro 21535
mp 21475 2429 21536
intro 21537
mp 21500 21525 21538
intro 21539
dne 21540
intro 21541
intro 21542
gen 21543
mp 21478 2429 21544
= 8 21466
imp 21546 89
all 21547
imp 21548 89
spec 14889 1 14890
spec 16572 20758 21550
mp 121 21551 2429
spec 345 1 2429
spec 344 6 21553
mp 21493 21554 21497
mp 21549 21552 21555
mp 21482 21545 21556
intro 21557
mp 21485 21499 21558
intro 21559
mp 21488 21489 21560
intro 21561
intro 21562
mp 121 2429 2429
intro 21564
intro 21565
mp 359 2429 21566
intro 21567
dne 21568
mp 121 21563 21569
intro 21570
mp 357 2429 2429
intro 21572
intro 21573
mp 359 2429 21574
intro 21575
dne 21576
mp 357 21571 21577
intro 21578
mp 360 2429 2429
intro 21580
intro 21581
mp 362 2429 21582
intro 21583
dne 21584
mp 360 21579 21585
intro 21586
mp 362 2429 15059
intro 21588
dne 21589
mp 315 21587 21590
intro 21591
mp 363 21592 2429
mp 21465 2429 21593
intro 21594
gen 21595
mp 365 2429 21596
intro 21597
dne 21598
intro 21599
gen 21600
mp 21396 21449 21601
gen 21602
mp 368 21383 21603
intro 21604
+ 17082 1
= 21606 69
imp 21607 89
all 21608
imp 21609 89
= 25 17082
imp 21611 89
all 21612
imp 21613 89
= 113 17853
imp 21615 89
all 21616
imp 21617 89
+ 17853 1
= 21619 5
imp 21620 89
all 21621
imp 21622 89
imp 21623 121
imp 21618 21624
spec 16573 6642 16574
spec 21625 59 21626
= 5 6642
spec 16428 6642 16429
= 1 17082
refl 6642
law 21631
subst 21630 6642 5 17100 21632
mp 21628 21629 21633
mp 21614 21627 21634
= 21619 148
imp 21636 89
all 21637
imp 21638 89
imp 315 21639
imp 5959 21640
= 147 17864
imp 21642 89
all 21643
imp 21644 89
imp 108 21645
imp 6015 21646
all 21647
+ 6789 1
= 21649 148
imp 21650 89
all 21651
imp 21652 89
imp 108 21653
imp 2623 21654
all 21655
all 21656
spec 157 5 2429
spec 21657 5 21658
spec 21648 51 21659
spec 21641 1 21660
mp 6374 21661 15088
mp 315 21662 2429
mp 21610 21635 21663
intro 21664
gen 21665
gen 21666
mp 346 21605 21667
intro 21668
+ 19538 1
= 21670 19536
imp 21671 89
all 21672
imp 21673 89
= 9343 18
imp 21675 89
all 21676
imp 21677 89
imp 21678 3827
all 21679
spec 166 5 2429
spec 21680 1 21681
spec 164 51 21682
= 169 19536
imp 21684 89
all 21685
imp 21686 89
= 21670 168
imp 21688 89
all 21689
imp 21690 89
+ 17997 1
= 21692 369
imp 21693 89
all 21694
imp 21695 89
= 21692 5
imp 21697 89
all 21698
imp 21699 89
imp 12547 21700
imp 21696 21701
+ 17237 1
= 21703 17
imp 21704 89
all 21705
imp 21706 89
= 21703 5
imp 21708 89
all 21709
imp 21710 89
imp 108 21711
imp 21707 21712
all 21713
spec 125 19536 2429
spec 21714 6 21715
spec 21702 19564 21716
= 19536 6
imp 19540 21700
spec 110 19536 2429
spec 21719 6 21720
subst 21332 6 3872 19553 21334
subst 19540 3872 6 21722 19537
mp 21718 21721 21723
mp 21691 21717 21724
= 7 19536
imp 21726 89
all 21727
imp 21728 89
= 736 168
imp 21730 89
all 21731
imp 21732 89
imp 186 12547
imp 21733 21734
spec 12552 193 12553
spec 21735 19564 21736
mp 173 21737 2429
= 193 19564
imp 19563 186
spec 110 193 2429
spec 21740 19564 21741
subst 19567 19564 302 19566 19578
subst 19563 302 19564 21743 19580
mp 21739 21742 21744
mp 21729 21738 21745
mp 21687 21725 21746
mp 21674 21683 21747
intro 21748
gen 21749
gen 21750
mp 339 21669 21751
intro 21752
= 3398 419
imp 21754 89
all 21755
imp 21756 89
* 112 64
= 21758 69
spec 21755 64 2429
* 127 6784
= 21761 1
* 324 5
* 17864 17
= 21764 10617
refl 21763
law 21766
subst 21765 324 17 2429 21767
= 1 21764
spec 10339 1 10340
spec 17899 5 21770
subst 21769 21763 21758 21771 21767
subst 21762 21763 69 21768 21772
mp 21759 21760 21773
intro 21774
mp 21757 2429 21775
intro 21776
gen 21777
mp 327 2429 21778
intro 21779
dne 21780
intro 21781
gen 21782
gen 21783
gen 21784
mp 336 21753 21785
intro 21786
+ 19102 1
= 21788 69
imp 21789 89
all 21790
imp 21791 89
= 302 19102
imp 21793 89
all 21794
imp 21795 89
= 21788 5
imp 21797 89
all 21798
imp 21799 89
imp 21800 315
imp 21796 21801
spec 21430 19102 21431
spec 21802 59 21803
= 51 19102
= 51 1
imp 21806 315
spec 110 51 2429
spec 21807 19102 21808
= 1 19102
refl 19102
law 21811
subst 21810 19102 51 19117 21812
mp 21805 21809 21813
mp 21796 21804 21814
= 21788 148
imp 21816 89
all 21817
imp 21818 89
imp 315 21819
imp 564 21820
= 16630 17864
imp 21822 89
all 21823
imp 21824 89
imp 108 21825
imp 430 21826
all 21827
spec 16645 5 16646
spec 21828 51 21829
spec 21821 1 21830
mp 311 21831 2429
mp 315 21832 2429
mp 21792 21815 21833
intro 21834
intro 21835
gen 21836
gen 21837
mp 323 21787 21838
intro 21839
imp 97 306
spec 175 0 2429
spec 21841 1 21842
mp 97 21843 4274
gen 21844
mp 307 21840 21845
intro 21846
= 51 240
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
imp 238 21852
imp 21853 89
= 51 259
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 257 21859
imp 21860 89
= 51 278
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
imp 276 21866
imp 21867 89
imp 21861 21868
imp 251 21869
all 21870
all 21871
imp 21854 89
imp 21872 21873
imp 21874 89
imp 21875 89
imp 21854 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
spec 299 51 2429
s 19102
= 232 21883
imp 21884 89
all 21885
imp 21886 89
* 1 21883
+ 21888 51
= 51 21889
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 21887 21894
imp 21895 89
* 168 51
s 21897
= 7 21898
imp 21899 89
all 21900
imp 21901 89
* 1 21898
+ 21903 5
= 51 21904
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
imp 21902 21909
imp 21910 89
* 270 51
s 21912
= 269 21913
imp 21914 89
all 21915
imp 21916 89
* 1 21913
+ 21918 267
= 51 21919
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 21917 21924
imp 21925 89
imp 21911 21926
imp 251 21927
all 21928
all 21929
imp 21896 89
imp 21930 21931
imp 21932 89
imp 21933 89
imp 21896 21934
imp 21935 89
spec 21879 51 2429
+ 231 0
= 21938 21883
spec 21885 0 2429
= 21938 1
+ 51 51
= 1 21883
= 21883 1
= 1 21942
= 21942 1
+ 51 0
s 21947
= 21948 193
refl 21948
law 21950
subst 21949 21947 51 6204 21951
addS 51 0
law 21953
subst 21946 21948 231 21952 21954
refl 21942
law 21956
subst 21945 21942 231 21955 21957
= 21883 193
refl 21883
law 21960
subst 21959 19102 51 19117 21961
subst 21944 231 21942 21958 21962
subst 21943 21883 21942 21963 21961
+ 21942 0
add0 21942
law 21966
= 21938 13428
refl 21938
law 21969
subst 21968 231 21942 21958 21970
subst 21941 21965 21942 21967 21971
subst 21941 21942 21883 21964 21972
mp 21939 21940 21973
intro 21974
mp 21887 2429 21975
* 0 21883
+ 21977 51
= 51 21978
spec 21891 0 2429
= 1 21978
= 21978 1
+ 0 51
spec 3 51 2429
= 21978 19564
= 21977 1
* 0 21942
spec 49 21942 2429
= 21977 48
refl 21977
law 21990
subst 21989 21883 21942 21963 21991
subst 21986 21987 0 21988 21992
refl 21978
law 21994
subst 21985 21977 0 21993 21995
subst 21982 21983 51 21984 21996
subst 21981 21978 51 21997 21995
mp 21979 21980 21998
intro 21999
mp 21893 21976 22000
intro 22001
mp 21896 2429 22002
mp 21930 2429 15137
mp 21896 22004 22002
intro 22005
mp 21933 22003 22006
intro 22007
mp 21936 21937 22008
intro 22009
mp 21881 21882 22010
intro 22011
mp 301 21847 22012
intro 22013
imp 117 89
= 221 220
* 112 193
= 220 22017
imp 22018 5289
imp 1780 22019
= 22017 221
imp 22021 3951
imp 3827 22022
all 22023
spec 226 5 2429
spec 22024 17 22025
spec 22020 1 22026
imp 21457 434
spec 206 17 2429
spec 22028 5 22029
mp 22015 22030 2429
mp 446 22027 22031
* 112 6
= 1 22033
refl 220
law 22035
subst 22034 220 221 2429 22036
mp 22016 22032 22037
subst 3310 5 17 22038 3396
mp 37 2429 22039
intro 22040
= 22017 220
imp 22042 5287
imp 132 22043
* 127 193
= 22045 221
= 127 5
imp 22046 22047
imp 3579 22048
all 22049
spec 226 17 2429
spec 22050 5 22051
spec 22044 1 22052
mp 117 22053 2429
mp 222 22054 2429
mp 37 2429 22055
intro 22056
mp 22015 22041 22057
intro 22058
dne 22059
intro 22060
gen 22061
gen 22062
gen 22063
mp 230 22014 22064
intro 22065
= 20758 0
= 127 128
= 1 6469
refl 6412
law 22070
subst 22069 6412 112 18004 22071
subst 22068 0 1 4310 22072
subst 6775 113 17 2429 22073
intro 22074
= 21328 0
= 10606 0
imp 22077 191
spec 218 64 2429
spec 22078 1 22079
+ 6784 5
= 22081 1
= 1 21466
mulS 1 5
law 22084
refl 20758
law 22086
subst 22083 20758 21328 22085 22087
subst 22082 20758 0 2429 22088
mp 22076 22080 22089
mp 191 22075 22090
intro 22091
+ 22033 20758
+ 22033 0
= 22093 22094
+ 1 21466
= 22096 13428
= 21466 0
imp 22097 22098
+ 1 21471
= 22100 13
= 21471 5
imp 22101 22102
all 22103
spec 46 20758 2429
spec 22104 0 22105
spec 22099 22033 22106
* 127 168
+ 22108 21466
= 22109 1
* 113 6
* 9342 168
= 22112 1
* 17 6
* 112 168
= 22115 1
+ 22108 0
= 1 22117
add0 22033
law 22119
refl 22094
law 22121
subst 22118 22094 22033 22120 22122
= 1 22108
refl 22033
law 22125
subst 22124 22033 22114 2429 22126
subst 22116 22033 22094 22123 22127
* 1 168
= 22112 22129
refl 22111
law 22131
subst 22130 113 17 2429 22132
subst 22113 22114 22094 22128 22133
+ 9841 112
+ 64 22135
+ 1 22136
= 1 22112
* 3949 3872
+ 5 127
* 22140 2658
= 22141 1
+ 1 64
+ 22143 22135
+ 19792 1
+ 5 10606
= 22145 22146
spec 22 64 17029
spec 22147 22135 22148
* 1 3872
* 112 3872
+ 22150 22151
* 5 2658
* 127 2658
+ 22153 22154
= 22155 1
+ 22143 22151
+ 19792 22154
= 22158 22145
= 22154 1
+ 112 9841
spec 17455 9841 17456
+ 17853 148
* 127 51
+ 22164 146
= 22165 1
+ 112 148
+ 127 146
= 22168 128
refl 22167
law 22170
subst 22169 148 9841 18374 22171
= 22165 20102
spec 53 112 2429
refl 22163
law 22175
subst 22173 17853 112 22174 22176
subst 22166 22167 22161 22172 22177
* 127 302
+ 22164 3398
= 22179 22180
spec 19870 51 19871
spec 22181 5 22182
subst 22160 22163 22161 22178 22183
subst 22160 22161 22135 22162 22184
refl 22157
law 22186
subst 22159 22151 22135 22185 22187
+ 1 22154
= 22155 22189
= 22153 1
+ 52 64
+ 6642 6784
+ 1 6784
= 22193 22194
refl 22192
law 22196
subst 22195 52 1 6645 22197
spec 17142 5 17143
subst 22191 22192 22143 22198 22199
refl 22152
law 22201
subst 22190 22150 22143 22200 22202
subst 22156 22157 22144 22188 22203
* 22140 1
+ 59 3398
= 22205 22206
spec 79 112 17153
spec 22207 3872 22208
subst 22142 22152 22144 22204 22209
subst 22142 22144 22137 22149 22210
* 3949 6
* 22140 168
= 22213 22205
refl 22212
law 22215
subst 22214 6 3872 19553 22216
spec 17455 1 17456
subst 22130 113 3949 22218 22132
subst 22113 22212 22139 22217 22219
subst 22113 22139 22137 22211 22220
subst 22138 22111 22137 22221 22132
+ 22135 22143
+ 9887 127
+ 22224 19792
= 22225 1
+ 64 112
+ 1 22227
+ 9841 22228
+ 6784 127
+ 5 22230
+ 9887 22231
= 22232 1
+ 9841 22227
+ 1 22234
+ 9887 22230
+ 5 22236
= 22237 8
+ 9887 10606
+ 6784 18980
= 22239 22240
spec 19994 64 19995
spec 22241 112 22242
refl 22235
law 22244
subst 22238 22234 22136 22243 22245
spec 19994 1 19995
spec 18982 22227 22247
subst 22233 22235 22137 22246 22248
+ 112 22143
+ 9841 22250
+ 127 19792
+ 9887 22252
= 22253 18980
= 22252 1
+ 112 64
+ 1 22256
+ 127 6784
+ 5 22258
= 22259 8
spec 17455 64 17456
refl 22257
law 22262
subst 22260 22256 22227 22261 22263
spec 17476 64 17477
subst 22255 22257 22228 22264 22265
refl 22251
law 22267
subst 22254 22250 22228 22266 22268
+ 22224 1
+ 9887 128
= 22270 22271
+ 9843 5
+ 22273 1
= 22274 19990
all 22275
spec 23 9841 2429
spec 22276 112 22277
spec 22272 22143 22278
subst 22226 22251 22229 22269 22279
subst 22226 22229 22137 22249 22280
+ 22135 20758
+ 22224 21466
= 22283 22270
= 21466 1
= 21466 59
subst 22286 6 3872 19553 22087
subst 22285 22150 22143 22200 22287
refl 22282
law 22289
subst 22284 20758 22143 22288 22290
= 22109 22096
= 22108 1
= 22108 3398
subst 22294 6 3872 19553 22126
subst 22293 22151 22135 22185 22295
refl 22093
law 22297
subst 22292 22033 22135 22296 22298
subst 22110 22282 22223 22291 22299
subst 22110 22223 22137 22281 22300
subst 22110 22137 22111 22222 22301
subst 22110 22111 22094 22134 22302
mp 22095 22107 22303
mp 22067 22092 22304
mp 5287 2429 22305
intro 22306
gen 22307
mp 116 2429 22308
intro 22309
dne 22310
intro 22311
intro 22312
gen 22313
gen 22314
gen 22315
mp 227 22066 22316
intro 22317
+ 5 193
= 22319 0
= 193 0
imp 22320 22321
imp 217 22322
all 22323
= 13428 0
imp 22325 900
ind 217
mp 22326 22327 13382
= 9 0
nz 8
law 22330
s 18
= 22332 1
+ 17 6
= 1 22334
addS 5 1
law 22336
refl 22319
law 22338
subst 22335 22319 9 22337 22339
subst 22333 22319 0 2429 22340
mp 22329 22331 22341
intro 22342
dne 22343
intro 22344
intro 22345
gen 22346
mp 22324 22328 22347
gen 22348
mp 219 22318 22349
intro 22350
spec 14065 1 14066
mp 108 22352 2429
mp 187 22353 2429
mp 186 13388 22354
mp 204 22355 2429
mp 6369 13384 22356
intro 22357
dne 22358
intro 22359
intro 22360
gen 22361
gen 22362
mp 215 22351 22363
intro 22364
spec 1773 1 2429
= 5389 1
= 1 133
refl 135
law 22369
subst 22368 135 17 2429 22370
subst 5310 17 135 22371 5312
= 5389 128
+ 51 3949
+ 112 193
+ 127 6
= 1 22376
= 22376 1
+ 112 302
+ 127 3872
= 22380 1
+ 51 113
+ 51 9342
= 22383 302
refl 22382
law 22385
subst 22384 113 3949 22218 22386
+ 127 302
+ 51 128
= 22388 22389
spec 17467 51 17468
spec 22390 1 22391
subst 22381 22382 22374 22387 22392
= 22376 128
refl 22375
law 22395
subst 22394 193 302 19580 22396
subst 22378 22379 22374 22393 22397
subst 22377 22375 22374 22398 22396
+ 17808 1
+ 17215 5
= 22401 1
+ 17215 1
= 22403 22389
spec 8909 112 8910
spec 22404 1 22405
subst 22402 22382 22374 22387 22406
= 5389 13
refl 736
law 22409
subst 22408 369 17808 18014 22410
subst 22367 22400 22374 22407 22411
subst 22367 22374 22375 22399 22412
subst 22373 193 5 20312 22413
subst 22367 135 17 22372 22414
mp 1738 22366 22415
intro 22416
mp 1775 2429 22417
intro 22418
gen 22419
mp 196 4323 22420
intro 22421
dne 22422
mp 1741 2429 22423
intro 22424
= 112 113
= 1 6412
refl 6404
law 22428
subst 22427 6404 17 19940 22429
subst 22426 0 1 4310 22430
subst 3627 25 5 2429 22431
mp 37 2429 22432
intro 22433
dne 22434
mp 1741 2429 22435
intro 22436
mp 192 22425 22437
intro 22438
dne 22439
mp 1741 2429 22440
intro 22441
gen 22442
mp 107 2429 22443
intro 22444
dne 22445
intro 22446
intro 22447
gen 22448
gen 22449
mp 211 22365 22450
intro 22451
imp 1324 5182
all 22453
imp 206 22454
all 22455
imp 97 89
imp 22457 4241
all 22458
ind 206
mp 97 2429 4274
intro 22461
dne 22462
intro 22463
gen 22464
mp 22459 22460 22465
spec 175 1 2429
spec 174 17 22467
spec 22028 1 2429
= 633 6
imp 22470 89
all 22471
imp 22472 89
imp 706 22473
spec 175 17 2429
spec 22474 1 22475
mp 121 22476 2429
subst 5295 193 5 20312 22477
mp 1741 2429 22478
intro 22479
mp 358 22469 22480
mp 350 22468 22481
subst 21453 193 5 20312 22482
mp 4129 2429 22483
intro 22484
gen 22485
mp 196 4323 22486
intro 22487
dne 22488
mp 5182 2429 22489
intro 22490
spec 97 6 2429
subst 5248 0 1 4310 22492
mp 5182 2429 22493
intro 22494
mp 192 22491 22495
intro 22496
dne 22497
intro 22498
gen 22499
intro 22500
gen 22501
mp 22456 22466 22502
mp 207 22452 22503
intro 22504
imp 22321 89
= 6 193
imp 22507 89
all 22508
imp 22509 89
imp 22506 22510
imp 198 22511
all 22512
imp 900 89
= 0 193
imp 22515 89
all 22516
imp 22517 89
imp 22514 22518
ind 198
mp 900 2429 4277
intro 22521
dne 22522
intro 22523
mp 22519 22520 22524
= 193 193
spec 22508 1 2429
refl 193
law 22528
mp 22526 22527 22529
intro 22530
intro 22531
intro 22532
gen 22533
mp 22513 22525 22534
mp 199 22505 22535
intro 22536
spec 110 1 2429
spec 109 5 22538
subst 3310 5 1 2429 3396
mp 3400 22539 22540
mp 204 13389 22541
mp 6369 13384 22542
intro 22543
intro 22544
gen 22545
gen 22546
mp 190 22537 22547
intro 22548
nz 1
law 22550
= 22319 6402
+ 1 6
= 22553 13428
= 6 0
imp 22554 22555
+ 1 168
= 22557 13
= 168 5
imp 22558 22559
all 22560
spec 46 193 2429
spec 22561 0 22562
spec 22556 5 22563
= 22334 1
= 1 6404
refl 6402
law 22567
subst 22566 6402 5 6637 22568
subst 19520 5 6402 22569 2429
+ 17 3872
= 22571 1
+ 17 302
= 22573 19529
spec 17310 51 17311
spec 22574 1 22575
subst 22572 8907 19517 19527 22576
= 22334 25
subst 22578 193 302 19580 22339
subst 22565 18468 19517 22577 22579
subst 22565 19517 7 19558 22580
subst 22565 7 6402 22570 22581
mp 22552 22564 22582
mp 22321 22551 22583
mp 89 2429 22584
intro 22585
gen 22586
mp 179 2429 22587
intro 22588
dne 22589
intro 22590
gen 22591
mp 182 22549 22592
intro 22593
spec 21731 1 2429
+ 369 5
= 22596 193
subst 3958 25 5 2429 3976
subst 3310 5 25 22598 3396
= 22596 1
+ 51 42
s 25
s 135
= 1 22603
= 22603 1
+ 42 51
+ 5 112
+ 22607 51
= 22608 1
+ 1 2658
spec 18469 17 18471
+ 1 19538
+ 5 17997
= 22613 8
refl 22612
law 22615
subst 22614 19538 2658 19935 22616
+ 22607 1
= 22618 17308
spec 22 17 17029
spec 22619 51 22620
subst 22609 22612 22610 22617 22621
subst 22609 22610 22601 22611 22622
s 42
= 1 22608
+ 42 0
s 22626
+ 22607 0
s 22628
= 22629 193
add0 42
law 22631
refl 22627
law 22633
subst 22630 22626 42 22632 22634
addS 42 0
law 22636
subst 22609 22627 22624 22635 22637
refl 22606
law 22639
subst 22625 22606 22624 22638 22640
= 22603 193
spec 14896 1 14897
refl 22602
law 22644
subst 22642 25 42 22643 22645
subst 22605 22624 22606 22641 22646
subst 22605 22606 22601 22623 22647
subst 22604 22602 22601 22648 22645
+ 17808 5
= 22650 1
+ 51 135
= 22652 302
refl 19529
law 22654
subst 22653 25 42 22643 22655
= 22400 22382
spec 8909 17 8910
spec 22657 1 22658
subst 22651 19529 22601 22656 22659
= 22596 13
refl 169
law 22662
subst 22661 168 2658 19950 22663
subst 22600 19528 22601 22660 22664
subst 22600 22601 22602 22649 22665
subst 22597 25 5 22599 22666
mp 170 22595 22667
intro 22668
mp 21733 2429 22669
intro 22670
gen 22671
mp 107 2429 22672
intro 22673
dne 22674
intro 22675
gen 22676
gen 22677
mp 176 22594 22678
intro 22679
spec 130 1 2429
+ 113 5
= 22682 18
= 9343 113
= 9342 112
imp 22684 22685
= 14604 8
= 14603 5
imp 22687 22688
all 22689
spec 40 113 2429
spec 22690 17 22691
spec 22686 5 22692
+ 9342 17
= 22694 1
+ 1 22607
+ 133 5
= 1 22697
= 22697 1
+ 17 127
+ 22700 5
= 22701 1
+ 5 3949
spec 32 112 17326
+ 17 9342
= 22705 25
refl 17308
law 22707
subst 22706 113 3949 22218 22708
+ 22700 1
+ 17 128
= 22710 22711
spec 16988 112 16989
spec 22712 1 22713
subst 22702 17308 22703 22709 22714
subst 22702 22703 22696 22704 22715
= 22697 13
spec 17455 5 17456
refl 159
law 22719
subst 22717 135 22607 22718 22720
subst 22699 22618 22696 22716 22721
subst 22698 159 22696 22722 22720
+ 3949 5
+ 22140 17
= 22725 1
+ 1 135
+ 5 133
= 22728 8
refl 22727
law 22730
subst 22729 135 22607 22718 22731
+ 22140 1
= 22733 17475
spec 22 112 17029
spec 22734 5 22735
subst 22726 22727 22696 22732 22736
= 22694 42
refl 22682
law 22739
subst 22738 113 3949 22218 22740
subst 22695 22724 22696 22737 22741
subst 22695 22696 159 22723 22742
subst 22695 159 18 2429 22743
mp 22683 22693 22744
mp 114 22681 22745
intro 22746
mp 132 2429 22747
intro 22748
gen 22749
mp 162 2429 22750
intro 22751
dne 22752
intro 22753
gen 22754
gen 22755
gen 22756
mp 167 22680 22757
intro 22758
+ 10343 1
= 22760 146
imp 22761 89
all 22762
imp 22763 89
+ 10345 1
= 22765 10343
imp 22766 89
all 22767
imp 22768 89
+ 9841 3398
+ 10343 22770
= 22771 146
spec 22767 22770 2429
+ 9887 64
+ 10345 22774
= 22775 6818
= 1 16886
refl 546
law 22778
subst 22777 546 127 2429 22779
subst 11877 127 546 22780 12014
* 16886 5
+ 9887 22782
+ 10345 22783
* 16886 1
= 22784 22785
= 1 9342
refl 113
law 22788
subst 22787 113 17 2429 22789
subst 5310 17 113 22790 5312
= 22784 1
+ 9841 9843
+ 10382 22793
+ 64 22794
* 546 113
* 16886 9342
= 1 22797
= 22797 1
+ 5 435
* 22800 3949
+ 17 583
* 22802 22140
= 22803 1
+ 64 9841
+ 10382 9843
+ 22805 22806
+ 6784 9887
+ 7717 9860
+ 22808 22809
= 22810 1
+ 9841 22806
+ 64 22812
+ 9887 22809
+ 6784 22814
= 22815 10606
+ 9887 16960
+ 7717 18980
= 22817 22818
spec 19994 10382 19995
spec 22819 9843 22820
refl 22813
law 22822
subst 22816 22812 22794 22821 22823
+ 22808 1
= 22825 22240
spec 11519 9841 11520
spec 22826 22806 22827
subst 22811 22813 22795 22824 22828
* 5 3949
* 435 3949
+ 22830 22831
* 17 22140
* 583 22140
+ 22833 22834
= 22835 1
+ 22805 22831
+ 22808 22834
= 22838 22825
= 22834 1
+ 10390 10343
+ 7725 10345
= 22842 1
+ 10382 10343
+ 7717 10345
= 22845 16960
refl 22844
law 22847
subst 22846 10343 9843 10348 22848
+ 1 10345
= 22842 22850
refl 22841
law 22852
subst 22851 10390 10382 10395 22853
subst 22843 22844 22806 22849 22854
* 583 8
+ 7725 6767
= 22856 22857
spec 10470 1 10471
spec 22858 112 22859
subst 22840 22841 22806 22855 22860
refl 22837
law 22862
subst 22839 22831 22806 22861 22863
+ 1 22834
= 22835 22865
= 22833 1
+ 59 9841
+ 69 9887
= 22869 19814
refl 22868
law 22871
subst 22870 59 64 10620 22872
spec 72 112 11040
subst 22867 22868 22805 22873 22874
refl 22832
law 22876
subst 22866 22830 22805 22875 22877
subst 22836 22837 22807 22864 22878
* 22802 1
+ 70 6767
= 22880 22881
spec 10654 435 10655
spec 22882 3949 22883
subst 22804 22832 22807 22879 22884
subst 22804 22807 22795 22829 22885
* 22800 113
* 22802 9342
= 22888 22880
refl 22887
law 22890
subst 22889 113 3949 22218 22891
* 1 9342
= 22797 22893
spec 9010 5 9011
refl 22796
law 22896
subst 22894 546 22800 22895 22897
subst 22799 22887 22801 22892 22898
subst 22799 22801 22795 22886 22899
subst 22798 22796 22795 22900 22897
+ 10382 9841
+ 64 22902
+ 9843 22903
+ 7717 9887
+ 6784 22905
+ 9860 22906
= 22907 1
+ 9843 22902
+ 64 22909
+ 9860 22905
+ 6784 22911
= 22912 10606
= 22911 1
+ 9843 9841
+ 10382 22915
+ 9860 9887
+ 7717 22917
= 22918 16960
+ 9860 1
+ 1 9860
= 22920 22921
spec 15 9843 2429
spec 22922 9841 22923
refl 22916
law 22925
subst 22919 22915 22793 22924 22926
+ 9860 16960
+ 7717 22920
= 22928 22929
+ 9881 8
+ 9881 1
+ 5 22932
= 22931 22933
all 22934
spec 34 9843 2429
spec 22935 10382 22936
spec 22930 9841 22937
subst 22914 22916 22794 22927 22938
refl 22910
law 22940
subst 22913 22909 22794 22939 22941
+ 9860 10606
+ 6784 22920
= 22943 22944
spec 22935 64 22936
spec 22945 22902 22946
subst 22908 22910 22795 22942 22947
* 546 1
+ 9841 22949
+ 9843 22950
+ 9860 22783
= 22952 22920
= 22783 1
+ 64 10382
+ 9841 22955
+ 6784 7717
+ 9887 22957
= 22958 1
+ 9841 10382
+ 64 22960
+ 9887 7717
+ 6784 22962
= 22963 10606
spec 19815 10382 19816
refl 22961
law 22966
subst 22964 22960 22902 22965 22967
spec 22241 10382 22242
subst 22959 22961 22903 22968 22969
= 22783 18980
= 22782 1
* 22800 1
* 22802 5
= 22974 1
+ 59 10390
+ 69 7725
= 22977 1
+ 64 10390
+ 6784 7725
= 22980 10606
refl 22979
law 22982
subst 22981 10390 10382 10395 22983
= 22977 11054
refl 22976
law 22986
subst 22985 59 64 10620 22987
subst 22978 22979 22955 22984 22988
spec 22882 1 22883
subst 22975 22976 22955 22989 22990
= 22782 64
refl 22949
law 22993
subst 22992 546 22800 22895 22994
subst 22972 22973 22955 22991 22995
refl 22950
law 22997
subst 22971 22949 22955 22996 22998
subst 22954 22956 22903 22970 22999
refl 22951
law 23001
subst 22953 22950 22903 23000 23002
+ 1 22783
= 22784 23004
+ 10343 22950
refl 23006
law 23007
subst 23005 10343 9843 10348 23008
subst 22792 22951 22904 23003 23009
subst 22792 22904 22795 22948 23010
subst 22792 22795 22796 22901 23011
subst 22786 113 17 22791 23012
subst 22776 546 127 22781 23013
mp 22772 22773 23014
intro 23015
mp 22769 2429 23016
intro 23017
gen 23018
mp 116 2429 23019
intro 23020
dne 23021
mp 22764 2429 23022
intro 23023
gen 23024
mp 131 2429 23025
intro 23026
dne 23027
intro 23028
intro 23029
gen 23030
gen 23031
gen 23032
gen 23033
mp 158 22759 23034
intro 23035
+ 1043 1
= 23037 133
imp 23038 89
all 23039
imp 23040 89
+ 4792 1
= 23042 1043
imp 23043 89
all 23044
imp 23045 89
+ 1043 8
= 23047 133
spec 23044 8 2429
+ 4792 18
= 23050 3949
+ 16886 1
= 23050 23052
= 23050 1
+ 112 435
+ 5 23055
+ 1 23056
+ 546 113
+ 16886 9342
= 1 23059
= 23059 1
+ 22800 3949
+ 22802 22140
= 23063 1
+ 1 23055
+ 5 23065
spec 32 23055 17326
+ 435 3949
+ 5 23068
+ 583 22140
+ 17 23070
= 23071 25
= 23070 1
+ 1 1043
+ 5 4792
= 23075 8
spec 9010 112 9011
refl 23074
law 23078
subst 23076 1043 23055 23077 23079
+ 583 8
+ 5 1114
= 23081 23082
spec 8872 1 8873
spec 23083 112 23084
subst 23073 23074 23065 23080 23085
refl 23069
law 23087
subst 23072 23068 23065 23086 23088
+ 22802 1
+ 17 1114
= 23090 23091
spec 16988 435 16989
spec 23092 3949 23093
subst 23064 23069 23066 23089 23094
subst 23064 23066 23057 23067 23095
+ 22800 113
+ 22802 9342
= 23098 23090
refl 23097
law 23100
subst 23099 113 3949 22218 23101
+ 1 9342
= 23059 23103
refl 23058
law 23105
subst 23104 546 22800 22895 23106
subst 23061 23097 23062 23102 23107
subst 23061 23062 23057 23096 23108
subst 23060 23058 23057 23109 23106
+ 23055 13
+ 127 583
+ 23112 17038
= 23113 1
+ 1 22800
+ 112 23115
+ 5 22802
+ 127 23117
= 23118 1
+ 112 22800
+ 1 23120
+ 127 22802
+ 5 23122
= 23123 8
+ 127 25
= 23125 22711
spec 17467 5 17468
spec 23126 435 23127
refl 23121
law 23129
subst 23124 23120 23056 23128 23130
spec 17476 22800 17477
subst 23119 23121 23057 23131 23132
+ 435 13
+ 112 23134
+ 583 17038
+ 127 23136
= 23137 128
= 23136 1
+ 1 546
+ 5 16886
= 23141 8
refl 23140
law 23143
subst 23142 546 22800 22895 23144
spec 23083 5 23084
subst 23139 23140 23115 23145 23146
refl 23135
law 23148
subst 23138 23134 23115 23147 23149
+ 23112 1
+ 127 1114
= 23151 23152
+ 546 1
= 23154 17464
all 23155
spec 23 112 2429
spec 23156 435 23157
spec 23153 13 23158
subst 23114 23135 23116 23150 23159
subst 23114 23116 23057 23133 23160
+ 23055 8
+ 23112 18
= 23163 23151
refl 23162
law 23165
subst 23164 8 13 17268 23166
+ 1 18
= 23050 23168
refl 23047
law 23170
subst 23169 1043 23055 23077 23171
subst 23054 23162 23111 23167 23172
subst 23054 23111 23057 23161 23173
subst 23054 23057 23058 23110 23174
subst 23053 113 17 22791 23175
subst 23051 546 127 22781 23176
mp 23048 23049 23177
intro 23178
mp 23046 2429 23179
intro 23180
gen 23181
mp 116 2429 23182
intro 23183
dne 23184
mp 23041 2429 23185
intro 23186
gen 23187
mp 131 2429 23188
intro 23189
dne 23190
intro 23191
intro 23192
gen 23193
gen 23194
gen 23195
gen 23196
mp 145 23036 23197
intro 23198
= 9344 17
spec 2621 8 2429
+ 435 18
= 23202 1
= 23202 13
= 1 14603
subst 23205 9342 112 2429 14724
subst 4689 112 9342 23206 4691
+ 1 22140
+ 14603 5
= 1 23209
= 23209 1
+ 14893 5
= 23212 1
+ 5 11991
spec 32 127 17326
+ 17 546
= 23216 25
spec 11499 1 11500
refl 17475
law 23219
subst 23217 128 11991 23218 23220
+ 14893 1
+ 17 2357
= 23222 23223
spec 16988 127 16989
spec 23224 1 23225
subst 23213 17475 23214 23221 23226
subst 23213 23214 23208 23215 23227
= 23209 13
spec 11499 5 11500
refl 9343
law 23231
subst 23229 9342 22140 23230 23232
subst 23211 22733 23208 23228 23233
subst 23210 9343 23208 23234 23232
+ 127 13
+ 435 17038
= 23237 1
+ 5 14603
= 23239 8
refl 23103
law 23241
subst 23240 9342 22140 23230 23242
all 23083
spec 34 127 2429
spec 23244 1 23245
spec 17466 5 23246
subst 23238 23103 23208 23243 23247
= 23202 2357
refl 9344
law 23250
subst 23249 8 13 17268 23251
subst 23203 23236 23208 23248 23252
subst 23203 23208 9343 23235 23253
subst 23204 9342 112 23207 23254
subst 23203 113 17 22791 23255
mp 23200 23201 23256
intro 23257
mp 2623 2429 23258
intro 23259
gen 23260
mp 116 2429 23261
intro 23262
dne 23263
mp 3827 2429 23264
intro 23265
gen 23266
mp 116 2429 23267
intro 23268
dne 23269
intro 23270
intro 23271
gen 23272
gen 23273
gen 23274
mp 126 23199 23275
intro 23276
spec 106 0 2429
= 6404 1
subst 23279 5 1 2429 6637
mp 13436 23278 23280
intro 23281
intro 23282
gen 23283
gen 23284
mp 111 23277 23285
intro 23286
= 19564 193
spec 100 51 2429
= 1 6
subst 23290 193 302 19580 22529
subst 19568 302 193 23291 19566
mp 23288 23289 23292
intro 23293
gen 23294
mp 103 23287 23295
intro 23296
spec 95 1 2429
spec 3 1 2429
mp 3 23298 23299
intro 23300
gen 23301
mp 98 23297 23302
intro 23303
= 13428 1
spec 90 0 2429
mp 23305 23306 13442
intro 23307
gen 23308
mp 93 23304 23309
intro 23310
* 69 193
* 17 221
= 23312 23313
imp 84 23314
all 23315
* 1 0
* 5 23317
= 1010 23318
ind 84
* 69 0
= 23321 1
* 5 0
* 17 0
= 23324 70
= 1 23323
mul0 1
law 23327
refl 23317
law 23329
subst 23326 23317 0 23328 23330
refl 23323
law 23332
subst 23325 0 23317 23331 23333
= 1 23324
mul0 5
law 23336
subst 23335 23323 0 23337 23333
subst 4268 23323 23318 23334 23338
mul0 59
law 23340
subst 23322 0 23318 23339 23341
mp 23319 23320 23342
* 419 6
= 23344 1
+ 82 69
* 419 5
+ 23347 419
= 23348 1
+ 83 69
+ 20235 419
= 23351 1
+ 59 5
* 17 23353
+ 69 17
* 112 23355
= 23356 324
= 1 22114
mulS 5 1
law 23359
refl 221
law 23361
subst 23358 221 23353 23360 23362
refl 23354
law 23364
subst 23357 23353 221 23363 23365
= 1 23356
+ 69 1
* 112 23368
+ 20235 324
= 23369 23370
spec 17867 59 17868
spec 23371 5 23372
subst 23367 23354 23350 23373 23365
subst 23352 23354 23313 23366 23374
= 23348 19326
refl 23346
law 23377
subst 23376 82 83 2429 23378
subst 23349 23350 23313 23375 23379
mulS 69 1
law 23381
subst 23345 23346 23313 23380 23382
intro 23383
gen 23384
mp 23316 23343 23385
gen 23386
gen 23387
mp 87 23311 23388
intro 23389
* 2057 5
= 23391 1
* 1 18
* 5 2057
= 23394 1
+ 10617 64
+ 9841 6784
= 23397 1
+ 70 64
+ 148 6784
+ 148 1
= 23400 23401
spec 66 1 2429
spec 65 5 23403
refl 23399
law 23405
subst 23402 64 59 23404 23406
= 23397 22194
spec 65 17 23403
refl 23396
law 23410
subst 23408 10617 70 23409 23411
subst 23398 23399 77 23407 23412
* 5 113
+ 9841 59
= 23414 23415
spec 73 17 17128
spec 23416 5 23417
subst 23395 23396 77 23413 23418
* 2057 1
* 1 2057
= 23420 23421
spec 66 18 2429
spec 23422 1 23423
subst 23392 23393 77 23419 23424
gen 23425
gen 23426
gen 23427
mp 81 23390 23428
intro 23429
* 17 22319
+ 69 220
= 23431 23432
imp 72 23433
all 23434
* 5 13428
+ 59 23323
= 23436 23437
ind 72
* 17 6402
= 23440 1
= 69 1
+ 59 0
+ 69 0
= 23444 23368
refl 23443
law 23446
subst 23445 0 23323 23338 23447
= 1 23444
add0 59
law 23450
subst 23449 23443 59 23451 23447
subst 23442 23443 23437 23448 23452
= 23440 70
refl 23436
law 23455
subst 23454 13428 1 13442 23456
subst 23441 59 23437 23453 23457
mp 23438 23439 23458
* 112 22334
= 23460 1
* 17 9
* 112 22332
= 23463 1
+ 68 17
* 112 18
+ 23466 112
= 23467 1
+ 71 17
+ 419 148
+ 23470 112
= 23471 1
+ 70 17
+ 69 23473
+ 148 112
+ 419 23475
+ 419 1
= 23476 23477
mulS 17 1
law 23479
subst 22034 220 23473 23480 22036
refl 23474
law 23482
subst 23478 23473 220 23481 23483
+ 23470 1
+ 419 23401
= 23485 23486
+ 3308 5
+ 23488 1
+ 3308 8
= 23489 23490
all 23491
spec 23 69 2429
spec 23492 70 23493
spec 23487 17 23494
subst 23472 23474 23432 23484 23495
= 23467 3949
refl 23465
law 23498
subst 23497 68 71 2429 23499
subst 23468 23469 23432 23496 23500
mulS 17 8
law 23502
subst 23464 23465 23432 23501 23503
= 23460 324
refl 23431
law 23506
subst 23505 22319 9 22337 23507
subst 23461 23462 23432 23504 23508
intro 23509
gen 23510
mp 23435 23459 23511
gen 23512
gen 23513
mp 75 23430 23514
intro 23515
= 221 21094
imp 65 23517
all 23518
= 23317 48
ind 65
= 23323 1
* 0 5
= 1 23523
spec 49 1 2429
refl 48
law 23526
subst 23524 48 0 23525 23527
subst 23522 0 48 23528 23328
mp 23520 23521 23529
= 22114 1
= 23355 1
+ 64 5
= 1 14081
spec 62 1 2429
spec 61 5 23535
refl 21094
law 23537
subst 23534 21094 23533 23536 23538
= 23355 42
refl 23353
law 23541
subst 23540 59 64 2429 23542
subst 23532 23533 21094 23539 23543
subst 23531 23353 21094 23544 23360
intro 23545
gen 23546
mp 23519 23530 23547
gen 23548
mp 67 23516 23549
intro 23550
* 6 193
+ 221 193
= 23552 23553
imp 61 23554
all 23555
+ 23317 0
= 21217 23557
ind 61
= 21221 1
+ 23323 0
= 1 23561
add0 23317
law 23563
refl 23557
law 23565
subst 23562 23557 23317 23564 23566
subst 4268 23317 23557 23567 23331
subst 23560 0 23557 23568 21225
mp 23558 23559 23569
* 168 6
= 23571 1
+ 267 168
= 23573 1
+ 60 6
+ 69 5
+ 23576 168
= 23577 1
+ 60 5
s 23579
+ 23576 17
s 23581
= 23582 1
+ 23353 1
s 23584
+ 23355 5
s 23586
= 23587 1
+ 23353 193
+ 23355 6
= 23590 22553
refl 23589
law 23592
subst 23591 23353 221 23363 23593
= 1 23590
addS 23353 1
law 23596
subst 23595 23589 23585 23597 23593
subst 23588 23589 23553 23594 23598
= 23582 193
+ 23576 1
+ 23368 5
= 23601 23602
+ 516 1
+ 23477 5
= 23604 23605
all 23606
spec 29 59 2429
spec 23607 1 23608
spec 23603 5 23609
refl 23580
law 23611
subst 23600 23579 23584 23610 23612
subst 23583 23585 23553 23599 23613
addS 60 5
law 23615
subst 23578 23580 23553 23614 23616
= 23573 22557
subst 23618 58 60 2429 21341
subst 23574 23575 23553 23617 23619
mulS 6 1
law 23621
subst 23572 21339 23553 23620 23622
intro 23623
gen 23624
mp 23556 23570 23625
gen 23626
mp 63 23551 23627
intro 23628
* 51 193
= 23630 193
imp 56 23631
all 23632
* 51 0
= 23634 0
ind 56
mul0 51
law 23637
mp 23635 23636 23638
* 51 6
= 23640 1
+ 55 51
+ 233 51
= 23643 1
+ 55 0
s 23645
+ 233 0
s 23647
= 23648 1
s 55
= 234 193
refl 23650
law 23652
subst 23651 55 1 2429 23653
= 23648 193
add0 55
law 23656
refl 23646
law 23658
subst 23655 23645 55 23657 23659
subst 23649 23650 193 23654 23660
addS 55 0
law 23662
subst 23644 23646 193 23661 23663
mulS 51 1
law 23665
subst 23641 23642 193 23664 23666
intro 23667
gen 23668
mp 23633 23639 23669
mp 57 23629 23670
intro 23671
= 6642 1
+ 23317 1
+ 23323 5
= 23675 1
= 23675 13
refl 23674
law 23678
subst 23677 23317 0 23328 23679
subst 23676 2 1 23299 23680
mulS 1 0
law 23682
subst 23673 23674 1 23681 23683
gen 23684
mp 54 23672 23685
intro 23686
* 0 193
= 23688 0
imp 49 23689
all 23690
* 0 0
= 23692 0
ind 49
mul0 0
law 23695
mp 23693 23694 23696
* 0 6
= 23698 1
+ 48 0
+ 23523 0
= 23701 1
add0 48
law 23703
subst 23702 48 0 2429 23704
mulS 0 1
law 23706
subst 23699 23700 0 23705 23707
intro 23708
gen 23709
mp 23691 23697 23710
mp 50 23687 23711
intro 23712
= 113 25
imp 23714 5287
= 128 8
imp 23716 22047
all 23717
spec 40 17 2429
spec 23718 5 23719
spec 23715 1 23720
= 135 1
= 22607 1
spec 14 5 19565
subst 23723 13 8 23724 2429
subst 23722 42 8 23725 22643
mp 36 23721 23726
intro 23727
gen 23728
gen 23729
gen 23730
mp 47 23713 23731
intro 23732
+ 17 193
= 23734 22319
imp 23735 37
imp 38 23736
all 23737
= 6402 13428
imp 23739 104
ind 38
subst 23279 13428 1 13442 2429
subst 3360 6402 1 23742 22569
intro 23743
mp 23740 23741 23744
= 22602 9
inj 25 8
law 23747
+ 112 6
= 23749 1
subst 23750 22319 9 22337 2429
= 1 23749
addS 17 1
law 23753
refl 23734
law 23755
subst 23752 23734 22602 23754 23756
subst 22605 23734 9 23751 23757
mp 23746 23748 23758
mp 36 2429 23759
intro 23760
intro 23761
gen 23762
mp 23738 23745 23763
gen 23764
gen 23765
mp 41 23733 23766
intro 23767
+ 112 18
= 23769 1
+ 2057 5
= 23771 1
+ 17038 1
+ 17 112
+ 23774 1
= 23775 17727
spec 16988 17 16989
spec 23776 1 23777
= 23771 13
spec 14896 5 14897
refl 19
law 23781
subst 23779 18 17038 23780 23782
subst 23772 23773 31 23778 23783
= 1 23771
= 4023 17726
spec 9346 5 9347
spec 23786 1 23787
subst 23785 19 20 23788 23782
subst 23770 19 31 23784 23789
gen 23790
gen 23791
gen 23792
mp 35 23768 23793
intro 23794
+ 17 13
+ 135 17
= 1 23797
spec 9346 1 9347
spec 16987 5 23799
refl 26
law 23801
subst 23798 26 23796 23800 23802
= 23769 113
refl 20
law 23805
subst 23804 8 13 17268 23806
subst 23770 23796 26 23803 23807
subst 23772 20 26 23808 23788
gen 23809
gen 23810
gen 23811
mp 30 23795 23812
intro 23813
+ 18 193
+ 17 22319
= 23815 23816
imp 21 23817
all 23818
+ 8 0
+ 5 13428
= 23820 23821
ind 21
+ 18 0
= 23824 1
= 1 6402
refl 13428
law 23827
subst 23826 13428 1 13442 23828
subst 3948 1 13428 23829 6208
add0 8
law 23831
subst 23825 8 23821 23830 23832
mp 23822 23823 23833
+ 2057 6
= 23835 1
s 19
s 23771
= 23838 1
s 20
s 23769
= 23841 1
+ 17 9
+ 112 22332
= 23844 113
refl 23843
law 23846
subst 23845 9 22319 22340 23847
= 1 23844
addS 17 8
law 23850
subst 23849 23843 23840 23851 23847
subst 23842 23843 23816 23848 23852
= 23838 193
refl 23837
law 23855
subst 23854 19 20 2429 23856
subst 23839 23840 23816 23853 23857
addS 18 1
law 23859
subst 23836 23837 23816 23858 23860
intro 23861
gen 23862
mp 23819 23834 23863
gen 23864
gen 23865
mp 24 23814 23866
intro 23867
= 22319 19512
imp 14 23869
all 23870
= 13428 2
ind 14
= 1 12980
refl 2
law 23875
subst 23874 2 1 23299 23876
subst 13436 1 2 23877 13442
mp 23872 23873 23878
s 13
= 1 19515
spec 11 1 2429
spec 10 5 23882
subst 23881 19512 23880 23883 19582
= 22332 193
refl 9
law 23886
subst 23885 8 13 2429 23887
subst 22333 23880 19512 23884 23888
subst 22565 9 19512 23889 22337
intro 23890
gen 23891
mp 23871 23879 23892
gen 23893
mp 16 23868 23894
intro 23895
+ 6 193
s 22319
= 23897 23898
imp 10 23899
all 23900
+ 193 0
= 23902 19569
ind 10
+ 6 0
= 23905 1
subst 22507 1 13428 23829 22529
add0 193
law 23908
subst 23906 193 19569 23907 23909
mp 23903 23904 23910
+ 168 6
= 23912 1
s 7
s 19518
= 23915 1
s 9
s 22332
= 23918 193
refl 23917
law 23920
subst 23919 9 22319 22340 23921
= 23915 193
refl 23914
law 23924
subst 23923 7 9 2429 23925
subst 23916 23917 23898 23922 23926
addS 6 1
law 23928
subst 23913 23914 23898 23927 23929
intro 23930
gen 23931
mp 23901 23911 23932
gen 23933
mp 12 23896 23934
intro 23935
+ 0 193
= 23937 193
imp 3 23938
all 23939
+ 0 0
= 23941 0
ind 3
mp 23942 23943 6304
+ 0 6
= 23945 1
s 2
s 12980
= 23948 193
refl 23947
law 23950
subst 23949 2 1 2429 23951
addS 0 1
law 23953
subst 23946 23947 193 23952 23954
intro 23955
gen 23956
mp 23940 23944 23957
mp 4 23936 23958"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 + n1))) → ((((∀ n4 : Nat, ((((n0 + n1) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n3) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + n1))) → (((Nat.succ 0) + n3) = (n0 + n1))) ∧ ((∃ n4 : Nat, (((n0 + n1) + n4) = (Nat.succ 0))) → (n3 = 0))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n3)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n3) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))))))))) :=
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
