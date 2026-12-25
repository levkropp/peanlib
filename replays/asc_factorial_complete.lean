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
v n0
+ 1 2
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
+ 1 10
v n6
= 11 12
imp 9 13
+ 4 2
= 15 1
imp 16 6
all 17
imp 18 6
= 10 0
imp 19 20
imp 21 6
imp 14 22
imp 23 6
s 1
+ 25 2
v n1
* 1 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
v n2
* 2 29
+ 35 1
= 34 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 33 41
imp 42 6
s 34
+ 44 2
v n9
= 45 46
imp 47 6
all 48
imp 49 6
s 27
+ 51 2
v n3
* 44 53
s 54
= 52 55
imp 56 6
all 57
imp 58 6
* 2 55
+ 60 27
= 10 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 59 66
imp 67 6
* 44 27
s 69
+ 70 2
s 44
* 72 53
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 2 74
+ 79 69
= 10 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 68 87
imp 50 88
all 89
all 90
s 12
+ 92 2
s 4
* 94 27
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 12
= 34 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 91 110
imp 111 6
imp 112 6
imp 43 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
v n12
= 45 122
imp 123 6
all 124
imp 125 6
imp 126 88
all 127
all 128
s 10
+ 130 2
v n10
s 132
* 133 27
s 134
= 131 135
imp 136 6
all 137
imp 138 6
* 2 135
+ 140 10
= 34 141
imp 142 6
all 143
imp 144 6
imp 145 6
imp 139 146
imp 147 6
imp 148 6
imp 129 149
imp 150 6
imp 151 6
imp 43 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 157 6
all 158
imp 159 6
+ 132 46
= 3 161
imp 162 6
all 163
imp 164 6
v n8
+ 46 166
= 3 167
imp 165 168
+ 161 2
= 170 1
imp 171 6
all 172
imp 173 6
= 2 0
imp 174 175
imp 176 6
imp 169 177
imp 178 6
= 52 46
imp 180 6
all 181
imp 182 6
= 27 0
imp 183 184
+ 46 2
= 186 27
imp 187 6
all 188
imp 189 6
+ 122 53
= 191 10
v n5
s 193
+ 194 2
= 195 96
imp 196 6
all 197
imp 198 6
+ 101 193
= 34 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 199 205
imp 206 6
imp 207 6
imp 91 208
imp 209 6
imp 210 6
imp 43 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
v n17
= 45 220
imp 221 6
all 222
imp 223 6
imp 224 88
all 225
all 226
v n15
s 228
* 229 27
s 230
= 131 231
imp 232 6
all 233
imp 234 6
* 2 231
+ 236 10
= 34 237
imp 238 6
all 239
imp 240 6
imp 241 6
imp 235 242
imp 243 6
imp 244 6
imp 227 245
imp 246 6
imp 247 6
imp 43 248
imp 249 6
imp 250 6
all 251
imp 252 6
imp 253 6
all 254
imp 255 6
= 45 166
imp 257 6
all 258
imp 259 6
imp 260 88
all 261
all 262
s 53
+ 264 2
* 92 27
s 266
= 265 267
imp 268 6
all 269
imp 270 6
* 2 267
+ 272 53
= 34 273
imp 274 6
all 275
imp 276 6
imp 277 6
imp 271 278
imp 279 6
imp 280 6
imp 263 281
imp 282 6
imp 283 6
imp 43 284
imp 285 6
imp 286 6
all 287
imp 288 6
imp 289 6
all 290
imp 291 6
* 27 2
* 293 193
= 294 34
imp 295 6
imp 292 296
imp 297 6
imp 298 6
imp 256 299
imp 300 6
imp 301 6
imp 219 302
imp 303 6
imp 304 6
imp 192 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 190 319
imp 320 6
imp 185 321
imp 322 6
imp 323 6
imp 179 324
imp 325 6
imp 326 6
all 327
imp 328 6
= 10 293
imp 330 6
imp 329 331
imp 332 6
imp 333 6
imp 160 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 339 6
all 340
imp 341 6
+ 4 12
= 3 343
imp 344 6
all 345
imp 346 6
+ 1 27
+ 12 193
= 348 349
imp 347 350
+ 343 2
= 352 1
imp 353 6
all 354
imp 355 6
imp 356 184
imp 357 6
imp 351 358
imp 359 6
= 45 12
imp 361 6
all 362
imp 363 6
imp 364 88
all 365
all 366
* 130 27
s 368
= 265 369
imp 370 6
all 371
imp 372 6
* 2 369
+ 374 53
= 34 375
imp 376 6
all 377
imp 378 6
imp 379 6
imp 373 380
imp 381 6
imp 382 6
imp 367 383
imp 384 6
imp 385 6
imp 43 386
imp 387 6
imp 388 6
all 389
imp 390 6
imp 391 6
all 392
imp 393 6
* 53 34
= 395 2
imp 394 396
imp 360 397
imp 342 398
imp 121 399
imp 24 400
imp 9 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408"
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
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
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
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
+ 435 1
= 2139 583
imp 2140 89
all 2141
imp 2142 89
imp 2143 893
= 1104 435
imp 2145 89
all 2146
imp 2147 89
= 112 0
imp 2148 2149
imp 2150 89
imp 2144 2151
imp 2152 89
= 902 974
imp 2154 89
all 2155
imp 2156 89
+ 979 435
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 89
imp 972 2166
imp 2167 89
imp 2168 89
imp 247 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
+ 903 1
= 2178 590
imp 2179 89
all 2180
imp 2181 89
imp 2182 191
+ 590 1
= 2184 761
imp 2185 89
all 2186
imp 2187 89
+ 894 112
= 2189 1035
v n16
= 169 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 286
all 2196
all 2197
s 1148
* 2199 5
s 2200
= 902 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 435
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 247 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 633 1122
imp 2227 89
all 2228
imp 2229 89
+ 1127 127
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 1118 2239
imp 2240 89
imp 2241 89
imp 247 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1618
imp 2251 89
imp 2252 89
imp 2226 2253
imp 2254 89
imp 2255 89
imp 2190 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2188 2270
imp 2271 89
imp 2183 2272
imp 2273 89
= 112 59
imp 2275 89
imp 2274 2276
imp 2277 89
imp 2278 89
imp 1820 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 736 905
imp 2288 89
all 2289
imp 2290 89
+ 910 112
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 901 2300
imp 2301 89
imp 2302 89
imp 247 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 69 1
imp 2311 2312
imp 2287 2313
imp 2177 2314
imp 2153 2315
imp 2143 2316
all 2317
all 2318
all 2319
all 2320
all 2321
all 2322
imp 446 201
imp 117 191
imp 2325 89
imp 2324 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
all 2331
all 2332
imp 201 2328
all 2334
all 2335
all 2336
= 302 892
imp 2338 89
all 2339
imp 2340 89
+ 112 17
= 302 2342
imp 2341 2343
+ 892 1
= 2345 51
imp 2346 89
all 2347
imp 2348 89
imp 2349 191
imp 2350 89
imp 2344 2351
imp 2352 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2356 89
imp 2357 89
imp 2355 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 121 2372
imp 2373 89
imp 2354 2374
imp 2375 89
imp 2376 89
imp 2353 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
all 2385
all 2386
= 18 112
imp 1770 2388
imp 132 1461
imp 2390 89
imp 2389 2391
imp 2392 89
imp 1770 443
imp 132 191
imp 2395 89
imp 2394 2396
imp 2397 89
imp 2398 104
imp 2393 2399
all 2400
all 2401
all 2402
all 2403
= 302 1686
imp 2405 89
all 2406
imp 2407 89
imp 2408 2338
+ 1686 1
= 2410 51
imp 2411 89
all 2412
imp 2413 89
imp 2414 191
imp 2415 89
imp 2409 2416
imp 2417 89
= 7 127
imp 2419 89
all 2420
imp 2421 89
= 17 0
imp 2422 2423
= 1467 127
* 59 583
= 2426 17
imp 2427 89
imp 999 2428
imp 2429 89
imp 2430 89
imp 1538 2431
imp 2432 89
imp 2433 89
imp 1258 2434
imp 2435 89
imp 2436 89
imp 2425 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 706 2451
imp 2452 89
imp 2424 2453
imp 2454 89
imp 2455 89
imp 2418 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2353 2376
imp 2461 2462
all 2463
all 2464
all 2465
all 2466
imp 2422 1461
imp 1258 1547
imp 2469 89
imp 2470 89
imp 2425 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 706 2485
imp 2486 89
imp 2468 2487
imp 2488 89
imp 2489 89
imp 2418 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 104
imp 2461 2496
all 2497
all 2498
all 2499
all 2500
+ 761 590
= 302 2502
imp 2503 89
all 2504
imp 2505 89
+ 590 583
= 302 2507
imp 2506 2508
+ 2502 1
= 2510 51
imp 2511 89
all 2512
imp 2513 89
imp 2514 191
imp 2515 89
imp 2509 2516
imp 2517 89
= 7 590
imp 2519 89
all 2520
imp 2521 89
imp 2522 1461
= 2184 5
imp 2524 89
all 2525
imp 2526 89
= 2189 127
imp 2250 1544
imp 2529 89
imp 2530 89
imp 1258 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2527 2548
imp 2549 89
imp 2523 2550
imp 2551 89
imp 2552 89
imp 2518 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 2069
imp 2559 89
imp 2560 89
imp 1094 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
+ 583 435
= 302 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 2405
+ 2570 1
= 2576 51
imp 2577 89
all 2578
imp 2579 89
imp 2580 191
imp 2581 89
imp 2575 2582
imp 2583 89
= 7 435
imp 2585 89
all 2586
imp 2587 89
imp 2588 1461
= 2139 5
imp 2590 89
all 2591
imp 2592 89
+ 761 112
= 2594 127
= 633 1478
imp 2596 89
all 2597
imp 2598 89
+ 1483 127
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 1475 2608
imp 2609 89
imp 2610 89
imp 247 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 1544
imp 2620 89
imp 2621 89
imp 1258 2622
imp 2623 89
imp 2624 89
imp 2595 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2593 2639
imp 2640 89
imp 2589 2641
imp 2642 89
imp 2643 89
imp 2584 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 2130
imp 2104 2650
imp 2569 2651
all 2652
all 2653
all 2654
all 2655
all 2656
imp 2508 89
all 2658
imp 2659 89
imp 2660 2571
+ 2507 1
= 2662 51
imp 2663 89
all 2664
imp 2665 89
imp 2666 191
imp 2667 89
imp 2661 2668
imp 2669 89
= 7 583
imp 2671 89
all 2672
imp 2673 89
imp 2674 1461
= 1104 5
imp 2676 89
all 2677
imp 2678 89
= 1109 127
imp 1184 1544
imp 2681 89
imp 2682 89
imp 1258 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2679 2700
imp 2701 89
imp 2675 2702
imp 2703 89
imp 2704 89
imp 2670 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 2276
imp 2711 89
imp 2712 89
imp 965 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 736 435
imp 2722 89
all 2723
imp 2724 89
imp 2725 191
= 2139 112
imp 2727 89
all 2728
imp 2729 89
= 2594 583
imp 2619 1618
imp 2732 89
imp 2733 89
imp 1070 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2730 2751
imp 2752 89
imp 2726 2753
imp 2754 89
imp 2755 2276
imp 2756 89
imp 2757 89
imp 965 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2353 2766
imp 2721 2767
all 2768
all 2769
all 2770
all 2771
+ 761 51
+ 2773 590
= 302 2774
imp 2775 89
all 2776
imp 2777 89
+ 590 51
+ 2779 583
= 302 2780
imp 2778 2781
+ 2774 1
= 2783 51
imp 2784 89
all 2785
imp 2786 89
imp 2787 191
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 2553
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 2276
imp 2797 89
imp 2798 89
imp 1094 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
+ 794 761
= 169 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 286
all 2813
all 2814
s 2507
* 2816 5
s 2817
= 736 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 112
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 2815 2832
imp 2833 89
imp 2834 89
imp 247 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 2312
imp 2807 2844
imp 1258 2845
all 2846
all 2847
all 2848
all 2849
all 2850
+ 794 894
= 169 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 286
all 2857
all 2858
+ 590 761
s 2860
* 2861 5
s 2862
= 736 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 112
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2859 2877
imp 2878 89
imp 2879 89
imp 247 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
+ 2773 794
= 302 2889
imp 2890 89
all 2891
imp 2892 89
+ 2779 761
= 302 2894
imp 2893 2895
+ 2889 1
= 2897 51
imp 2898 89
all 2899
imp 2900 89
imp 2901 191
imp 2902 89
imp 2896 2903
imp 2904 89
= 7 794
imp 2906 89
all 2907
imp 2908 89
imp 2909 1461
+ 794 1
= 2911 5
imp 2912 89
all 2913
imp 2914 89
+ 1156 112
= 2916 127
v n17
= 169 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 286
all 2923
all 2924
s 1111
* 2926 5
s 2927
= 633 2928
imp 2929 89
all 2930
imp 2931 89
* 1 2928
+ 2933 127
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2932 2939
imp 2940 89
imp 2941 89
imp 2925 2942
imp 2943 89
imp 2944 89
imp 247 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 1544
imp 2954 89
imp 2955 89
imp 1258 2956
imp 2957 89
imp 2958 89
imp 2917 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2915 2973
imp 2974 89
imp 2910 2975
imp 2976 89
imp 2977 89
imp 2905 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 2069
imp 2984 89
imp 2985 89
imp 1538 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 844 1
= 2995 940
imp 2996 89
all 2997
imp 2998 89
+ 945 583
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2999 3005
imp 3006 89
imp 3007 89
imp 937 3008
imp 3009 89
imp 3010 89
imp 247 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
= 1097 905
imp 3020 89
all 3021
imp 3022 89
+ 910 590
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 901 3032
imp 3033 89
imp 3034 89
imp 247 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
+ 794 51
+ 3044 894
= 302 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 2890
+ 3045 1
= 3051 51
imp 3052 89
all 3053
imp 3054 89
imp 3055 191
imp 3056 89
imp 3050 3057
imp 3058 89
= 7 894
imp 3060 89
all 3061
imp 3062 89
imp 3063 1461
+ 894 1
= 3065 5
imp 3066 89
all 3067
imp 3068 89
+ 1119 112
= 3070 127
v n18
= 169 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 286
all 3077
all 3078
s 2191
* 3080 5
s 3081
= 633 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 127
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3079 3096
imp 3097 89
imp 3098 89
imp 247 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 1544
imp 3108 89
imp 3109 89
imp 1258 3110
imp 3111 89
imp 3112 89
imp 3071 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3069 3127
imp 3128 89
imp 3064 3129
imp 3130 89
imp 3131 89
imp 3059 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
= 435 59
imp 3138 89
imp 3137 3139
imp 3140 89
imp 3141 89
imp 2619 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
+ 894 1035
= 169 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 286
all 3156
all 3157
+ 761 794
s 3159
* 3160 5
s 3161
= 736 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 112
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3158 3176
imp 3177 89
imp 3178 89
imp 247 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
* 127 112
= 3188 1
imp 3187 3189
imp 3150 3190
imp 3043 3191
= 2178 1045
imp 3193 89
all 3194
imp 3195 89
+ 1050 761
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
imp 3204 89
imp 1042 3205
imp 3206 89
imp 3207 89
imp 247 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
+ 894 51
+ 3217 1035
= 302 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 3046
+ 3218 1
= 3224 51
imp 3225 89
all 3226
imp 3227 89
imp 3228 191
imp 3229 89
imp 3223 3230
imp 3231 89
= 7 1035
imp 3233 89
all 3234
imp 3235 89
imp 3236 1461
+ 1035 1
= 3238 5
imp 3239 89
all 3240
imp 3241 89
+ 1148 112
= 3243 127
v n19
= 169 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 286
all 3250
all 3251
s 2918
* 3253 5
s 3254
= 633 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 127
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 3268 89
imp 3252 3269
imp 3270 89
imp 3271 89
imp 247 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 1544
imp 3281 89
imp 3282 89
imp 1258 3283
imp 3284 89
imp 3285 89
imp 3244 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3242 3300
imp 3301 89
imp 3237 3302
imp 3303 89
imp 3304 89
imp 3232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 2276
imp 3311 89
imp 3312 89
imp 1184 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
+ 1035 1156
= 169 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 286
all 3327
all 3328
s 2852
* 3330 5
s 3331
= 736 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 112
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3329 3346
imp 3347 89
imp 3348 89
imp 247 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
* 435 5
= 3358 1
imp 3357 3359
imp 3321 3360
imp 3216 3361
all 3362
+ 1035 51
+ 3364 1156
= 302 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 3219
+ 3365 1
= 3371 51
imp 3372 89
all 3373
imp 3374 89
imp 3375 191
imp 3376 89
imp 3370 3377
imp 3378 89
= 7 1156
imp 3380 89
all 3381
imp 3382 89
imp 3383 1461
+ 1156 1
= 3385 5
imp 3386 89
all 3387
imp 3388 89
+ 1111 112
= 3390 127
v n20
= 169 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 286
all 3397
all 3398
s 3072
* 3400 5
s 3401
= 633 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 127
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3399 3416
imp 3417 89
imp 3418 89
imp 247 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 1544
imp 3428 89
imp 3429 89
imp 1258 3430
imp 3431 89
imp 3432 89
imp 3391 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3389 3447
imp 3448 89
imp 3384 3449
imp 3450 89
imp 3451 89
imp 3379 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 2276
imp 3458 89
imp 3459 89
imp 2250 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1156 1119
= 169 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 286
all 3474
all 3475
s 3151
* 3477 5
s 3478
= 736 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 112
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 89
imp 3476 3493
imp 3494 89
imp 3495 89
imp 247 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 2312
imp 3468 3505
imp 1796 3506
all 3507
all 3508
+ 1156 51
+ 3510 590
= 302 3511
imp 3512 89
all 3513
imp 3514 89
+ 3364 583
= 302 3516
imp 3515 3517
+ 3511 1
= 3519 51
imp 3520 89
all 3521
imp 3522 89
imp 3523 191
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 2553
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 2276
imp 3533 89
imp 3534 89
imp 1094 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
+ 1119 761
= 169 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 286
all 3549
all 3550
+ 1035 583
s 3552
* 3553 5
s 3554
= 736 3555
imp 3556 89
all 3557
imp 3558 89
* 1 3555
+ 3560 112
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3559 3566
imp 3567 89
imp 3568 89
imp 3551 3569
imp 3570 89
imp 3571 89
imp 247 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 2312
imp 3543 3581
imp 1503 3582
all 3583
all 3584
all 3585
hyp
spec 2850 127 3587
spec 3586 435 3588
spec 3509 112 3589
spec 3363 17 3590
spec 3192 1 3591
mp 3019 3592 3587
+ 127 894
= 302 3594
imp 3595 89
all 3596
imp 3597 89
+ 112 794
= 302 3599
imp 3598 3600
+ 3594 1
= 3602 51
imp 3603 89
all 3604
imp 3605 89
imp 3606 191
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 3132
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 3139
imp 3616 89
imp 3617 89
imp 2619 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
+ 127 51
+ 435 51
= 1 3628
= 3628 1
+ 51 127
= 302 590
imp 3632 89
all 3633
imp 3634 89
= 3631 583
imp 3635 3636
= 2184 51
imp 3638 89
all 3639
imp 3640 89
imp 3641 1102
imp 3642 89
imp 3637 3643
mp 3637 3587 3587
intro 3645
intro 3646
mp 3644 3587 3647
intro 3648
dne 3649
mp 3635 3650 3587
+ 1 435
= 2139 3652
spec 15 127 3587
spec 3653 51 3654
subst 3630 3631 583 3651 3655
refl 3627
law 3657
subst 3629 3627 583 3656 3658
subst 3626 583 3627 3659 3587
mp 2994 3593 3660
imp 582 286
all 3662
all 3663
* 369 5
s 3665
= 633 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 127
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 89
imp 3664 3680
imp 3681 89
imp 3682 89
imp 247 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 127 435
+ 435 583
= 1 3693
+ 51 3692
+ 51 5
= 3695 3696
+ 1 3693
= 3698 42
= 3693 17
imp 3699 3700
+ 583 590
+ 1 3702
= 3703 13
= 3702 5
imp 3704 3705
all 3706
spec 46 3692 3587
spec 3707 5 3708
spec 3701 51 3709
+ 51 3693
= 3711 1
+ 51 17
= 1 3713
= 3696 2570
imp 2660 3715
imp 2666 1461
imp 3717 89
imp 3716 3718
mp 3716 3587 3587
intro 3720
intro 3721
mp 3719 3587 3722
intro 3723
dne 3724
= 2184 2507
imp 3726 89
all 3727
imp 3728 89
= 302 761
imp 3730 89
all 3731
imp 3732 89
+ 761 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
imp 3738 315
imp 3733 3739
imp 108 315
imp 311 3741
all 3742
spec 125 51 3587
spec 3743 583 3744
spec 3740 2570 3745
mp 3635 3746 3587
= 2570 2570
spec 3727 435 3587
refl 2570
law 3750
mp 3748 3749 3751
intro 3752
mp 3729 3747 3753
mp 2660 3725 3754
refl 3696
law 3756
subst 3714 3696 2570 3755 3757
+ 1 583
= 3711 3759
= 1 590
+ 51 435
= 1 3762
refl 3631
law 3764
subst 3763 3631 583 3651 3765
refl 583
law 3767
subst 3761 583 3631 3766 3768
+ 3762 583
= 1 3770
+ 3631 435
+ 3762 1
+ 51 2139
= 3773 3774
+ 3696 1
+ 51 8
= 3776 3777
all 3778
spec 23 51 3587
spec 3779 127 3780
spec 3775 435 3781
refl 3772
law 3783
subst 3771 3772 3695 3782 3784
subst 3760 3631 583 3769 3785
subst 3712 2570 3696 3758 3786
mp 3697 3710 3787
refl 3692
law 3789
subst 3694 3692 5 3788 3790
subst 3691 5 3692 3791 3587
mp 2888 3661 3792
intro 3793
intro 3794
intro 3795
intro 3796
intro 3797
intro 3798
gen 3799
gen 3800
gen 3801
gen 3802
gen 3803
gen 3804
gen 3805
intro 3806
+ 2816 1
= 3808 583
imp 3809 89
all 3810
imp 3811 89
imp 3812 191
= 1104 2507
imp 3814 89
all 3815
imp 3816 89
+ 894 794
= 1109 3818
+ 1111 1148
= 169 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 286
all 3825
all 3826
+ 1119 1156
s 3828
* 3829 5
s 3830
= 902 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 435
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3844 89
imp 3827 3845
imp 3846 89
imp 3847 89
imp 247 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 2046
imp 3857 89
imp 3858 89
imp 3819 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3817 3873
imp 3874 89
imp 3813 3875
imp 3876 89
imp 3877 2276
imp 3878 89
imp 3879 89
imp 1094 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
= 128 1686
imp 3889 89
all 3890
imp 3891 89
+ 112 127
= 3893 892
imp 3892 3894
= 2410 127
imp 3896 89
all 3897
imp 3898 89
imp 3899 1102
imp 3900 89
imp 3895 3901
imp 3902 89
= 2139 2570
imp 3904 89
all 3905
imp 3906 89
= 3692 1686
imp 3907 3908
= 2576 435
imp 3910 89
all 3911
imp 3912 89
= 435 0
imp 3913 3914
imp 3915 89
imp 3909 3916
imp 3917 89
= 2995 905
imp 3919 89
all 3920
imp 3921 89
+ 910 583
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 3930 89
imp 901 3931
imp 3932 89
imp 3933 89
imp 247 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
s 2502
+ 3943 1
= 3944 590
imp 3945 89
all 3946
imp 3947 89
imp 3948 191
= 2184 2502
imp 3950 89
all 3951
imp 3952 89
+ 1035 894
= 2189 3954
+ 2191 1111
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 286
all 3961
all 3962
+ 1148 1119
s 3964
* 3965 5
s 3966
= 902 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 435
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3963 3981
imp 3982 89
imp 3983 89
imp 247 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 2253
imp 3993 89
imp 3994 89
imp 3955 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3953 4009
imp 4010 89
imp 3949 4011
imp 4012 89
imp 4013 2069
imp 4014 89
imp 4015 89
imp 1820 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
= 169 3818
imp 4025 89
all 4026
imp 4027 89
imp 4028 286
all 4029
all 4030
* 3943 5
s 4032
= 736 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 112
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4046 89
imp 4031 4047
imp 4048 89
imp 4049 89
imp 247 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
= 419 1
imp 4058 4059
imp 4024 4060
imp 3942 4061
imp 3918 4062
imp 3907 4063
= 3693 2570
imp 3817 4065
= 2662 583
imp 4067 89
all 4068
imp 4069 89
= 583 0
imp 4070 4071
imp 4072 89
imp 4066 4073
imp 4074 89
= 1097 1045
imp 4076 89
all 4077
imp 4078 89
+ 1050 590
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 1042 4088
imp 4089 89
imp 4090 89
imp 247 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
s 2808
+ 4100 1
= 4101 761
imp 4102 89
all 4103
imp 4104 89
imp 4105 191
= 3734 2808
imp 4107 89
all 4108
imp 4109 89
+ 1035 112
+ 1156 1035
= 4111 4112
+ 2918 2191
= 169 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 286
all 4119
all 4120
s 3820
* 4122 5
s 4123
= 902 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 435
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4121 4138
imp 4139 89
imp 4140 89
imp 247 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 633 2201
imp 4150 89
all 4151
imp 4152 89
+ 2206 127
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 2198 4162
imp 4163 89
imp 4164 89
imp 247 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 1618
imp 4174 89
imp 4175 89
imp 4149 4176
imp 4177 89
imp 4178 89
imp 4113 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4110 4193
imp 4194 89
imp 4106 4195
imp 4196 89
imp 4197 2276
imp 4198 89
imp 4199 89
imp 1538 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
= 169 3954
imp 4209 89
all 4210
imp 4211 89
imp 4212 286
all 4213
all 4214
* 4100 5
s 4216
= 736 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 112
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 89
imp 4215 4231
imp 4232 89
imp 4233 89
imp 247 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
* 127 5
= 4243 1
imp 4242 4244
imp 4208 4245
imp 4099 4246
imp 4075 4247
imp 3817 4248
all 4249
= 3702 2507
imp 3953 4251
= 2510 590
imp 4253 89
all 4254
imp 4255 89
= 590 0
imp 4256 4257
imp 4258 89
imp 4252 4259
imp 4260 89
s 3818
+ 4262 1
= 4263 794
imp 4264 89
all 4265
imp 4266 89
imp 4267 191
= 2911 3818
imp 4269 89
all 4270
imp 4271 89
= 2916 3828
+ 3072 2918
= 169 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 286
all 4279
all 4280
s 3956
* 4282 5
s 4283
= 902 4284
imp 4285 89
all 4286
imp 4287 89
* 1 4284
+ 4289 435
= 17 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4288 4295
imp 4296 89
imp 4297 89
imp 4281 4298
imp 4299 89
imp 4300 89
imp 247 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 2953 1618
imp 4310 89
imp 4311 89
imp 4309 4312
imp 4313 89
imp 4314 89
imp 4273 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4272 4329
imp 4330 89
imp 4268 4331
imp 4332 89
imp 4333 2276
imp 4334 89
imp 4335 89
imp 2619 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
= 169 4112
imp 4345 89
all 4346
imp 4347 89
imp 4348 286
all 4349
all 4350
* 4262 5
s 4352
= 736 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 112
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 89
imp 4351 4367
imp 4368 89
imp 4369 89
imp 247 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 2312
imp 4344 4379
imp 1796 4380
imp 4261 4381
imp 3953 4382
all 4383
all 4384
= 1467 2502
imp 4110 4386
+ 2808 1
= 4388 761
imp 4389 89
all 4390
imp 4391 89
imp 4392 2149
imp 4393 89
imp 4387 4394
imp 4395 89
s 3954
+ 4397 1
= 4398 894
imp 4399 89
all 4400
imp 4401 89
imp 4402 191
= 3065 3954
imp 4404 89
all 4405
imp 4406 89
= 3070 3964
+ 3245 3072
= 169 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 286
all 4414
all 4415
s 4114
* 4417 5
s 4418
= 902 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 435
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4432 89
imp 4416 4433
imp 4434 89
imp 4435 89
imp 247 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 3107 1618
imp 4445 89
imp 4446 89
imp 4444 4447
imp 4448 89
imp 4449 89
imp 4408 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4407 4464
imp 4465 89
imp 4403 4466
imp 4467 89
imp 4468 2276
imp 4469 89
imp 4470 89
imp 1184 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 169 3828
imp 4480 89
all 4481
imp 4482 89
imp 4483 286
all 4484
all 4485
* 4397 5
s 4487
= 736 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 112
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 89
imp 4486 4502
imp 4503 89
imp 4504 89
imp 247 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 2312
imp 4479 4514
imp 2177 4515
imp 4396 4516
imp 4110 4517
all 4518
all 4519
all 4520
= 2139 3818
imp 4522 89
all 4523
imp 4524 89
= 892 2808
imp 4525 4526
+ 3818 1
= 4528 435
imp 4529 89
all 4530
imp 4531 89
imp 4532 2149
imp 4533 89
imp 4527 4534
imp 4535 89
s 4112
+ 4537 1
= 4538 590
imp 4539 89
all 4540
imp 4541 89
imp 4542 191
= 2184 4112
imp 4544 89
all 4545
imp 4546 89
= 2189 3820
+ 3392 3245
= 169 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 286
all 4554
all 4555
s 4274
* 4557 5
s 4558
= 902 4559
imp 4560 89
all 4561
imp 4562 89
* 1 4559
+ 4564 435
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4563 4570
imp 4571 89
imp 4572 89
imp 4556 4573
imp 4574 89
imp 4575 89
imp 247 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 2253
imp 4585 89
imp 4586 89
imp 4548 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4547 4601
imp 4602 89
imp 4543 4603
imp 4604 89
imp 4605 2276
imp 4606 89
imp 4607 89
imp 1820 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
= 169 3964
imp 4617 89
all 4618
imp 4619 89
imp 4620 286
all 4621
all 4622
* 4537 5
s 4624
= 736 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 112
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
imp 4638 89
imp 4623 4639
imp 4640 89
imp 4641 89
imp 247 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 2312
imp 4616 4651
imp 2177 4652
imp 4536 4653
imp 4525 4654
all 4655
all 4656
all 4657
all 4658
spec 2322 892 3587
spec 4659 112 4660
spec 4521 127 4661
spec 4385 17 4662
spec 4250 5 4663
spec 4064 1 4664
spec 3890 127 3587
= 1 1686
spec 3653 112 3654
refl 892
law 4669
subst 4667 892 3893 4668 4670
mp 3894 4666 4671
intro 4672
mp 3892 4665 4673
imp 3907 3889
imp 3913 191
imp 4676 89
imp 4675 4677
imp 4678 89
imp 3889 4679
= 8 2570
= 25 2507
imp 4682 89
all 4683
imp 4684 89
imp 4685 4681
= 2662 17
imp 4687 89
all 4688
imp 4689 89
imp 4690 191
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4681 4694
all 4695
spec 2336 892 3587
spec 4696 112 4697
spec 4680 127 4698
mp 3894 4699 4671
mp 3903 4674 4700
mp 1258 4701 3587
+ 3628 127
= 302 4703
imp 4704 89
all 4705
imp 4706 89
+ 51 892
+ 3627 112
= 4708 4709
imp 4707 4710
+ 4703 1
= 4712 51
imp 4713 89
all 4714
imp 4715 89
= 892 0
imp 4716 4717
imp 4718 89
imp 4711 4719
imp 4720 89
+ 3044 761
= 302 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 2775
+ 4722 1
= 4728 51
imp 4729 89
all 4730
imp 4731 89
imp 4732 191
imp 4733 89
imp 4727 4734
imp 4735 89
= 7 761
imp 4737 89
all 4738
imp 4739 89
imp 4740 1461
= 4111 127
imp 4173 1544
imp 4743 89
imp 4744 89
imp 1258 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 3738 4762
imp 4763 89
imp 4741 4764
imp 4765 89
imp 4766 89
imp 4736 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 2069
imp 4773 89
imp 4774 89
imp 1820 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
+ 583 51
+ 4784 435
= 302 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 4704
+ 4785 1
= 4791 51
imp 4792 89
all 4793
imp 4794 89
imp 4795 191
imp 4796 89
imp 4790 4797
imp 4798 89
= 736 590
imp 4800 89
all 4801
imp 4802 89
imp 4803 191
= 2184 112
imp 4805 89
all 4806
imp 4807 89
= 2189 583
imp 1070 2253
imp 4810 89
imp 4811 89
imp 4809 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4808 4826
imp 4827 89
imp 4804 4828
imp 4829 89
imp 4830 2069
imp 4831 89
imp 4832 89
imp 1820 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4799 4841
imp 4783 4842
+ 3217 794
= 302 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 4723
+ 4844 1
= 4850 51
imp 4851 89
all 4852
imp 4853 89
imp 4854 191
imp 4855 89
imp 4849 4856
imp 4857 89
imp 4858 2978
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 2276
imp 4864 89
imp 4865 89
imp 1538 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 2781 89
all 4875
imp 4876 89
imp 4877 4786
+ 2780 1
= 4879 51
imp 4880 89
all 4881
imp 4882 89
imp 4883 191
imp 4884 89
imp 4878 4885
imp 4886 89
= 736 761
imp 4888 89
all 4889
imp 4890 89
imp 4891 191
= 3734 112
imp 4893 89
all 4894
imp 4895 89
= 4111 583
imp 1070 4176
imp 4898 89
imp 4899 89
imp 4897 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4896 4914
imp 4915 89
imp 4892 4916
imp 4917 89
imp 4918 2276
imp 4919 89
imp 4920 89
imp 1538 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4887 4929
imp 4874 4930
all 4931
imp 3517 89
all 4933
imp 4934 89
+ 3217 435
= 302 4936
imp 4935 4937
+ 3516 1
= 4939 51
imp 4940 89
all 4941
imp 4942 89
imp 4943 191
imp 4944 89
imp 4938 4945
imp 4946 89
imp 4947 2705
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 2276
imp 4953 89
imp 4954 89
imp 965 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
+ 2773 112
= 302 4964
imp 4965 89
all 4966
imp 4967 89
+ 2779 17
= 302 4969
imp 4968 4970
+ 4964 1
= 4972 51
imp 4973 89
all 4974
imp 4975 89
imp 4976 191
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 2766
imp 4963 4981
all 4982
all 4983
spec 2771 3627 3587
spec 4984 112 4985
spec 4932 5 4986
spec 4843 892 4987
mp 2807 4988 3587
imp 4704 4799
= 8 4785
= 25 2780
imp 4992 89
all 4993
imp 4994 89
imp 4995 4991
= 4879 17
imp 4997 89
all 4998
imp 4999 89
imp 5000 191
imp 5001 89
imp 4996 5002
imp 5003 89
imp 4991 5004
all 5005
spec 2336 4709 3587
spec 5006 51 5007
spec 4990 892 5008
+ 51 1686
= 5010 1
+ 51 3893
= 1 4703
= 4703 1
+ 3631 112
+ 3762 127
= 5016 1
= 5010 302
refl 4708
law 5019
subst 5018 892 3893 4668 5020
spec 3775 112 3781
subst 5017 4708 5012 5021 5022
+ 1 127
= 4703 5024
refl 4709
law 5026
subst 5025 3627 3631 3655 5027
subst 5014 5015 5012 5023 5028
subst 5013 4709 5012 5029 5027
subst 5011 5012 4709 5030 5021
mp 4710 5009 5031
mp 4721 4989 5032
mp 3888 4702 5033
mp 2843 5034 3587
intro 5035
intro 5036
intro 5037
gen 5038
gen 5039
gen 5040
gen 5041
gen 5042
mp 2851 3807 5043
intro 5044
imp 999 89
all 5046
spec 888 17 3587
= 633 583
imp 5049 89
all 5050
imp 5051 89
imp 5052 191
= 1104 127
imp 5054 89
all 5055
imp 5056 89
= 1109 590
imp 1796 2046
imp 5059 89
imp 5060 89
imp 5058 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5057 5075
imp 5076 89
imp 5053 5077
imp 5078 89
imp 5079 2069
imp 5080 89
imp 5081 89
imp 1094 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 2710 89
all 5091
= 302 2594
imp 5093 89
all 5094
imp 5095 89
+ 590 17
= 302 5097
imp 5096 5098
+ 2594 1
= 5100 51
imp 5101 89
all 5102
imp 5103 89
imp 5104 191
imp 5105 89
imp 5099 5106
imp 5107 89
imp 5108 2377
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
spec 2386 127 3587
spec 5116 112 5117
= 902 590
imp 5119 89
all 5120
imp 5121 89
imp 5122 191
= 2184 435
imp 5124 89
all 5125
imp 5126 89
= 2189 761
imp 1503 2253
imp 5129 89
imp 5130 89
imp 5128 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5127 5145
imp 5146 89
imp 5123 5147
imp 5148 89
imp 5149 3139
imp 5150 89
imp 5151 89
imp 1820 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
= 127 70
imp 5161 89
imp 5079 5162
imp 5163 89
imp 5164 89
imp 930 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
spec 5158 5 3587
spec 5168 1 3587
mp 965 3587 3587
= 3713 1686
imp 2574 5174
imp 2580 2423
imp 5176 89
imp 5175 5177
imp 5178 89
imp 2522 2423
imp 2250 2431
imp 5181 89
imp 5182 89
imp 1258 5183
imp 5184 89
imp 5185 89
imp 2528 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 2527 5200
imp 5201 89
imp 5180 5202
imp 5203 89
imp 5204 89
imp 2518 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 2670 2704
imp 5210 5211
= 302 2808
imp 5213 89
all 5214
imp 5215 89
imp 5216 2503
= 4388 51
imp 5218 89
all 5219
imp 5220 89
imp 5221 191
imp 5222 89
imp 5217 5223
imp 5224 89
imp 4740 2423
imp 4173 2431
imp 5227 89
imp 5228 89
imp 1258 5229
imp 5230 89
imp 5231 89
imp 4742 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 3738 5246
imp 5247 89
imp 5226 5248
imp 5249 89
imp 5250 89
imp 5225 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 2518 2552
imp 5256 5257
all 5258
+ 894 127
= 302 5260
imp 5261 89
all 5262
imp 5263 89
= 302 1109
imp 5264 5265
+ 5260 1
= 5267 51
imp 5268 89
all 5269
imp 5270 89
imp 5271 191
imp 5272 89
imp 5266 5273
imp 5274 89
imp 5275 2456
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5265 89
all 5281
imp 5282 89
+ 761 17
= 302 5284
imp 5283 5285
+ 1109 1
= 5287 51
imp 5288 89
all 5289
imp 5290 89
imp 5291 191
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 2376
imp 5280 5296
all 5297
all 5298
spec 2466 435 3587
spec 5299 127 5300
spec 5259 1 5301
spec 5212 17 5302
mp 2710 5303 3587
mp 5179 5304 3587
mp 2755 3587 5305
imp 5225 4767
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 3139
imp 5312 89
imp 5313 89
imp 1820 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
= 302 3818
imp 5323 89
all 5324
imp 5325 89
imp 5326 5213
= 4528 51
imp 5328 89
all 5329
imp 5330 89
imp 5331 191
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 2978
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
= 583 59
imp 5341 89
imp 5340 5342
imp 5343 89
imp 5344 89
imp 1538 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 2558 5161
imp 930 5354
imp 5353 5355
= 302 3954
imp 5357 89
all 5358
imp 5359 89
imp 5360 5323
+ 3954 1
= 5362 51
imp 5363 89
all 5364
imp 5365 89
imp 5366 191
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 3132
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
= 590 59
imp 5376 89
imp 5375 5377
imp 5378 89
imp 5379 89
imp 2619 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5311 3138
imp 1820 5389
imp 5388 5390
all 5391
= 302 4112
imp 5393 89
all 5394
imp 5395 89
imp 5396 5357
+ 4112 1
= 5398 51
imp 5399 89
all 5400
imp 5401 89
imp 5402 191
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 3305
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 2069
imp 5412 89
imp 5413 89
imp 1184 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5340 2130
imp 1538 5423
imp 5422 5424
all 5425
all 5426
+ 1119 590
= 302 5428
imp 5429 89
all 5430
imp 5431 89
+ 1156 583
= 302 5433
imp 5432 5434
+ 5428 1
= 5436 51
imp 5437 89
all 5438
imp 5439 89
imp 5440 191
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 2553
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 2069
imp 5450 89
imp 5451 89
imp 1094 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
+ 1035 435
= 302 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 5261
+ 5461 1
= 5467 51
imp 5468 89
all 5469
imp 5470 89
imp 5471 191
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 2644
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 2130
imp 2104 5481
imp 5460 5482
all 5483
all 5484
all 5485
spec 2656 435 3587
spec 5486 127 5487
spec 5427 112 5488
spec 5392 5 5489
spec 5356 1 5490
mp 5322 5491 3587
mp 965 5492 3587
mp 2710 5493 3587
mp 2275 5306 5494
intro 5495
mp 2757 5173 5496
intro 5497
mp 2760 5172 5498
intro 5499
mp 5170 5171 5500
intro 5501
mp 5160 3587 5502
intro 5503
gen 5504
mp 5092 5118 5505
intro 5506
dne 5507
mp 5090 3587 5508
intro 5509
gen 5510
mp 5047 5048 5511
intro 5512
dne 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
mp 2772 5045 5520
intro 5521
= 112 69
= 127 419
= 435 1
= 64 3188
= 1 17
= 736 1045
imp 5528 89
all 5529
imp 5530 89
+ 1050 112
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
imp 1042 5540
imp 5541 89
imp 5542 89
imp 247 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 17 1
imp 5551 5552
imp 1070 5553
= 736 1513
imp 5555 89
all 5556
imp 5557 89
+ 1518 112
= 17 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5566 89
imp 1510 5567
imp 5568 89
imp 5569 89
imp 247 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 104
imp 1538 5579
all 5580
spec 1441 435 3587
spec 5581 5 5582
spec 5554 112 5583
mp 1094 5584 3587
mp 3942 5585 3587
refl 5
law 5587
subst 5527 5 112 5586 5588
* 127 1
= 5590 3188
= 1 5
imp 2522 2149
* 59 590
= 5594 17
imp 5595 89
imp 999 5596
imp 5597 89
imp 5598 89
imp 2250 5599
imp 5600 89
imp 5601 89
imp 1258 5602
imp 5603 89
imp 5604 89
imp 2528 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 2527 5619
imp 5620 89
imp 5593 5621
imp 5622 89
imp 5623 89
imp 2518 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5311 104
imp 5256 5630
imp 2909 2423
imp 2953 2431
imp 5633 89
imp 5634 89
imp 1258 5635
imp 5636 89
imp 5637 89
imp 2917 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 2915 5652
imp 5653 89
imp 5632 5654
imp 5655 89
imp 5656 89
imp 5335 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5340 104
imp 5662 5663
all 5664
+ 1035 127
= 302 5666
imp 5667 89
all 5668
imp 5669 89
= 302 2189
imp 5670 5671
+ 5666 1
= 5673 51
imp 5674 89
all 5675
imp 5676 89
imp 5677 191
imp 5678 89
imp 5672 5679
imp 5680 89
imp 5681 2456
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5681 2490
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 104
imp 5686 5692
all 5693
all 5694
spec 2500 583 3587
spec 5695 435 5696
spec 5665 1 5697
spec 5631 17 5698
mp 2558 5699 3587
mp 5629 5700 3587
refl 1
law 5702
subst 5592 1 17 5701 5703
refl 419
law 5705
subst 5591 17 1 5704 5706
subst 5526 112 5 5589 5707
subst 5525 59 419 5708 3587
intro 5709
mp 2068 3587 3587
intro 5711
intro 5712
mp 2559 3587 5713
intro 5714
dne 5715
mp 2068 5710 5716
intro 5717
mp 2558 3587 3587
intro 5719
intro 5720
mp 2559 3587 5721
intro 5722
dne 5723
mp 2558 5718 5724
intro 5725
mp 2560 3587 3587
intro 5727
intro 5728
mp 2562 3587 5729
intro 5730
dne 5731
mp 2560 5726 5732
intro 5733
mp 1094 3587 3587
intro 5735
intro 5736
mp 2562 3587 5737
intro 5738
dne 5739
mp 1094 5734 5740
intro 5741
mp 2563 5742 3587
mp 5524 3587 5743
intro 5744
gen 5745
mp 2565 3587 5746
intro 5747
dne 5748
mp 5523 3587 5749
intro 5750
gen 5751
mp 2568 3587 5752
intro 5753
dne 5754
intro 5755
intro 5756
intro 5757
gen 5758
gen 5759
gen 5760
gen 5761
gen 5762
mp 2657 5522 5763
intro 5764
imp 582 2149
= 2139 17
imp 5767 89
all 5768
imp 5769 89
= 2594 435
imp 2619 5599
imp 5772 89
imp 5773 89
imp 930 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5770 5791
imp 5792 89
imp 5766 5793
imp 5794 89
imp 582 191
imp 930 2734
imp 5797 89
imp 5798 89
imp 5771 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5770 5813
imp 5814 89
imp 5796 5815
imp 5816 89
= 112 1
imp 5817 5818
imp 5795 5819
= 736 583
imp 5821 89
all 5822
imp 5823 89
imp 5824 1461
= 1104 112
imp 5826 89
all 5827
imp 5828 89
= 1109 583
imp 1070 2683
imp 5831 89
imp 5832 89
imp 5830 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5829 5847
imp 5848 89
imp 5825 5849
imp 5850 89
imp 5824 191
imp 1070 2046
imp 5853 89
imp 5854 89
imp 5830 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5829 5869
imp 5870 89
imp 5852 5871
imp 5872 89
imp 5873 104
imp 5851 5874
all 5875
spec 1874 1 3587
spec 1873 112 5877
spec 5876 17 5878
spec 5820 5 5879
mp 2455 5880 3587
imp 2588 2423
imp 2619 2431
imp 5883 89
imp 5884 89
imp 1258 5885
imp 5886 89
imp 5887 89
imp 2595 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 2593 5902
imp 5903 89
imp 5882 5904
imp 5905 89
imp 5906 89
imp 2584 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 2674 2149
imp 1184 5599
imp 5914 89
imp 5915 89
imp 1258 5916
imp 5917 89
imp 5918 89
imp 2680 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 2679 5933
imp 5934 89
imp 5913 5935
imp 5936 89
imp 5937 89
imp 2670 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 2584 5906
imp 5943 5944
all 5212
+ 794 127
= 302 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 5093
+ 5947 1
= 5953 51
imp 5954 89
all 5955
imp 5956 89
imp 5957 191
imp 5958 89
imp 5952 5959
imp 5960 89
imp 5961 2456
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5108 2376
imp 5966 5967
all 5968
all 5969
spec 2466 127 3587
spec 5970 112 5971
spec 5946 5 5972
spec 5945 1 5973
mp 5912 5974 3587
mp 2418 5975 3587
mp 2489 5881 5976
intro 5977
mp 2455 3587 3587
intro 5979
intro 5980
mp 2457 3587 5981
intro 5982
dne 5983
mp 2455 5978 5984
intro 5985
mp 2418 3587 3587
intro 5987
intro 5988
mp 2457 3587 5989
intro 5990
dne 5991
mp 2418 5986 5992
intro 5993
mp 2458 5994 3587
mp 37 3587 5995
intro 5996
gen 5997
mp 2460 3587 5998
intro 5999
dne 6000
intro 6001
intro 6002
gen 6003
gen 6004
gen 6005
gen 6006
mp 2501 5765 6007
intro 6008
= 169 127
imp 6010 89
all 6011
imp 6012 89
imp 6013 2423
= 128 17
imp 6015 89
all 6016
imp 6017 89
= 1467 435
imp 930 2434
imp 6020 89
imp 6021 89
imp 6019 6022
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
imp 6033 89
all 6034
imp 6035 89
imp 6018 6036
imp 6037 89
imp 6014 6038
imp 6039 89
imp 2588 2149
imp 1258 5774
imp 6042 89
imp 6043 89
imp 2595 6044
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
imp 6055 89
all 6056
imp 6057 89
imp 2593 6058
imp 6059 89
imp 6041 6060
imp 6061 89
= 3696 892
imp 2408 6063
imp 2414 1461
imp 6065 89
imp 6064 6066
imp 6067 89
= 3696 1686
imp 2574 6069
imp 2580 1461
imp 6071 89
imp 6070 6072
imp 6073 89
imp 2584 104
imp 6074 6075
imp 3719 89
imp 2670 104
imp 6077 6078
all 6079
= 113 2502
imp 6081 89
all 6082
imp 6083 89
= 18 2507
imp 6084 6085
= 2510 112
imp 6087 89
all 6088
imp 6089 89
imp 6090 1461
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6084 4682
imp 6090 191
imp 6096 89
imp 6095 6097
imp 6098 89
imp 6099 104
imp 6094 6100
all 6101
all 6102
spec 2403 892 3587
spec 6103 51 6104
spec 6080 1 6105
spec 6076 5 6106
mp 2418 6107 3587
mp 6068 6108 3587
subst 6062 1 5 6109 3587
intro 6110
mp 2455 6111 5984
intro 6112
mp 2418 6113 5992
intro 6114
mp 2458 6115 3587
mp 6040 3587 6116
intro 6117
gen 6118
mp 2460 3587 6119
intro 6120
dne 6121
intro 6122
intro 6123
gen 6124
gen 6125
gen 6126
gen 6127
mp 2467 6009 6128
intro 6129
imp 132 89
= 18 25
+ 1 112
= 6133 13
= 112 5
imp 6134 6135
all 6136
spec 46 5 3587
spec 6137 1 6138
spec 44 17 6139
= 2342 1
= 1 135
mp 2394 3587 3587
intro 6143
intro 6144
mp 2397 3587 6145
intro 6146
dne 6147
imp 2593 89
= 8 435
imp 6150 89
all 6151
imp 6152 89
imp 6149 6153
spec 206 112 3587
spec 6154 17 6155
mp 6131 6156 3587
mp 1770 6148 6157
refl 25
law 6159
subst 6142 25 112 6158 6160
mp 2389 3587 3587
intro 6162
intro 6163
mp 2392 3587 6164
intro 6165
dne 6166
mp 1770 6167 6157
subst 6141 112 25 6161 6168
mp 6132 6140 6169
mp 104 3587 6170
intro 6171
mp 2395 3587 3587
intro 6173
intro 6174
mp 2397 3587 6175
intro 6176
dne 6177
mp 132 6178 3587
subst 5592 1 0 6179 5703
mp 2390 3587 3587
intro 6181
intro 6182
mp 2392 3587 6183
intro 6184
dne 6185
mp 132 6186 3587
subst 5552 0 1 6180 6187
mp 104 3587 6188
intro 6189
mp 6131 6172 6190
intro 6191
dne 6192
intro 6193
intro 6194
gen 6195
gen 6196
gen 6197
gen 6198
mp 2404 6130 6199
intro 6200
imp 2343 89
all 6202
imp 6203 89
= 302 18
imp 6204 6205
+ 2342 1
= 6207 51
imp 6208 89
all 6209
imp 6210 89
imp 6211 191
imp 6212 89
imp 6206 6213
imp 6214 89
imp 6215 89
all 6216
= 25 892
imp 6218 89
all 6219
imp 6220 89
= 8 2342
imp 6221 6222
= 2345 17
imp 6224 89
all 6225
imp 6226 89
imp 6227 191
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
spec 2332 8 3587
spec 6234 51 6235
imp 2495 89
all 6237
imp 6238 89
imp 811 191
= 1771 435
imp 930 1848
imp 6242 89
imp 6243 89
imp 6241 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 117 6258
imp 6259 89
imp 6240 6260
imp 6261 89
imp 6262 89
all 6263
spec 2041 1 3587
spec 2040 5 6265
imp 2649 89
all 6267
imp 6268 89
spec 6267 1 3587
= 3696 2342
imp 2341 6271
imp 2349 1461
imp 6273 89
imp 6272 6274
imp 6275 89
imp 6276 6263
imp 6277 89
spec 2493 5 3587
mp 6276 3587 3587
mp 6262 6280 3587
intro 6281
mp 6278 6279 6282
intro 6283
mp 2495 6270 6284
intro 6285
mp 6269 3587 6286
intro 6287
gen 6288
mp 6264 6266 6289
intro 6290
dne 6291
mp 6239 3587 6292
intro 6293
gen 6294
mp 6217 6236 6295
intro 6296
dne 6297
gen 6298
gen 6299
mp 2387 6201 6300
intro 6301
imp 2398 89
all 6303
= 25 435
imp 6305 89
all 6306
imp 6307 89
imp 6308 431
imp 5770 191
imp 6310 89
imp 6309 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
spec 2332 17 3587
spec 6316 5 6317
imp 1466 1767
= 2139 127
imp 6320 89
all 6321
imp 6322 89
imp 6323 191
imp 6324 89
imp 6319 6325
imp 6326 89
= 25 18
= 13 42
= 5 17
imp 6329 6330
spec 46 1 3587
spec 45 5 6332
spec 6331 17 6333
= 135 1
= 1 2342
refl 18
law 6337
subst 6336 18 112 3587 6338
spec 1768 5 3587
mp 2388 6340 3587
intro 6341
mp 1770 6148 6342
subst 6335 112 18 6339 6343
mp 6328 6334 6344
subst 6327 1 5 6345 3587
mp 2393 3587 6346
intro 6347
gen 6348
mp 6304 6318 6349
intro 6350
dne 6351
intro 6352
gen 6353
gen 6354
gen 6355
mp 2337 6302 6356
intro 6357
imp 358 350
spec 206 5 3587
spec 6359 1 6360
mp 200 6361 3587
imp 6304 89
spec 6303 1 3587
intro 3587
mp 2324 3587 6365
mp 117 3587 3587
intro 6367
dne 6368
intro 6369
mp 2325 6366 6370
intro 6371
mp 2328 6364 6372
intro 6373
mp 6363 3587 6374
intro 6375
gen 6376
mp 203 6362 6377
intro 6378
dne 6379
mp 2331 3587 6380
intro 6381
+ 1 0
= 6383 5
imp 204 6384
imp 108 890
imp 6386 89
imp 6385 6387
imp 6388 89
spec 2329 0 3587
+ 5 0
= 6391 1
spec 214 1 3587
spec 213 5 6393
mp 204 6394 3587
mp 108 6395 3587
add0 1
law 6397
subst 6392 1 5 6396 6398
intro 6399
mp 6385 3587 6400
refl 0
law 6402
intro 6403
mp 6386 6401 6404
intro 6405
mp 6389 6390 6406
intro 6407
mp 2331 3587 6408
intro 6409
mp 200 6382 6410
intro 6411
dne 6412
gen 6413
gen 6414
mp 2333 6358 6415
intro 6416
imp 2311 89
all 6418
spec 888 127 3587
= 419 5
imp 2274 89
all 6422
+ 1043 1
= 6424 17
imp 6425 89
all 6426
imp 6427 89
imp 6428 191
= 25 794
imp 6430 89
all 6431
imp 6432 89
= 1033 1156
= 902 2928
imp 6435 89
all 6436
imp 6437 89
+ 2933 435
= 17 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 89
imp 2925 6447
imp 6448 89
imp 6449 89
imp 247 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 1735
imp 6459 89
imp 6460 89
imp 6434 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6433 6475
imp 6476 89
imp 6429 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
spec 2041 583 3587
spec 6482 435 6483
= 3188 17
* 435 127
= 6486 1
* 5 127
* 6488 1
= 2570 590
= 6424 761
imp 6491 89
all 6492
imp 6493 89
imp 6494 1461
= 3734 794
imp 6496 89
all 6497
imp 6498 89
= 4111 1156
imp 6458 4745
imp 6501 89
imp 6502 89
imp 6500 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6499 6517
imp 6518 89
imp 6495 6519
imp 6520 89
= 2507 761
= 2995 1478
imp 6523 89
all 6524
imp 6525 89
+ 1483 583
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6534 89
imp 1475 6535
imp 6536 89
imp 6537 89
imp 247 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
* 70 5
= 6547 112
imp 5551 6548
imp 1796 6549
imp 6546 6550
imp 6522 6551
imp 6521 6552
+ 1511 1
= 6554 794
imp 6555 89
all 6556
imp 6557 89
imp 6558 2423
= 2911 894
imp 6560 89
all 6561
imp 6562 89
= 2916 1119
= 902 3082
imp 6565 89
all 6566
imp 6567 89
+ 3087 435
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
imp 3079 6577
imp 6578 89
imp 6579 89
imp 247 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 5635
imp 6589 89
imp 6590 89
imp 6564 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6563 6605
imp 6606 89
imp 6559 6607
imp 6608 89
= 2502 794
= 1097 1159
imp 6611 89
all 6612
imp 6613 89
+ 1164 590
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 1155 6623
imp 6624 89
imp 6625 89
imp 247 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
* 59 17
= 6635 127
imp 5578 6636
imp 2619 6637
imp 6634 6638
imp 6610 6639
imp 6609 6640
all 6641
+ 1476 1
= 6643 894
imp 6644 89
all 6645
imp 6646 89
imp 6647 2149
= 3065 1035
imp 6649 89
all 6650
imp 6651 89
= 3070 1148
= 902 3255
imp 6654 89
all 6655
imp 6656 89
+ 3260 435
= 17 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6657 6663
imp 6664 89
imp 6665 89
imp 3252 6666
imp 6667 89
imp 6668 89
imp 247 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 3107 5599
imp 6678 89
imp 6679 89
imp 6677 6680
imp 6681 89
imp 6682 89
imp 6653 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6652 6697
imp 6698 89
imp 6648 6699
imp 6700 89
= 2808 894
= 736 1478
imp 6703 89
all 6704
imp 6705 89
+ 1483 112
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 1475 6715
imp 6716 89
imp 6717 89
imp 247 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
* 59 112
= 6727 17
imp 6726 6728
imp 1184 6729
imp 1147 6730
imp 6702 6731
imp 6701 6732
all 6733
all 6734
+ 1157 1
= 6736 1035
imp 6737 89
all 6738
imp 6739 89
imp 6740 1102
= 3238 1156
imp 6742 89
all 6743
imp 6744 89
= 3243 1111
= 902 3402
imp 6747 89
all 6748
imp 6749 89
+ 3407 435
= 17 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
imp 6758 89
imp 3399 6759
imp 6760 89
imp 6761 89
imp 247 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 3280 1190
imp 6771 89
imp 6772 89
imp 6770 6773
imp 6774 89
imp 6775 89
imp 6746 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6745 6790
imp 6791 89
imp 6741 6792
imp 6793 89
imp 2250 1443
imp 2226 6795
imp 2190 6796
imp 6794 6797
all 6798
all 6799
all 6800
+ 1120 1
= 6802 1156
imp 6803 89
all 6804
imp 6805 89
imp 6806 1102
= 3385 1119
imp 6808 89
all 6809
imp 6810 89
= 3390 2191
v n21
= 169 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 286
all 6818
all 6819
s 3245
* 6821 5
s 6822
= 902 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 435
= 17 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
imp 6836 89
imp 6820 6837
imp 6838 89
imp 6839 89
imp 247 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 3427 1190
imp 6849 89
imp 6850 89
imp 6848 6851
imp 6852 89
imp 6853 89
imp 6812 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6811 6868
imp 6869 89
imp 6807 6870
imp 6871 89
imp 4173 1443
imp 6458 6873
imp 6500 6874
imp 6872 6875
all 6876
all 6877
all 6878
all 6879
+ 2199 1
= 6881 583
imp 6882 89
all 6883
imp 6884 89
imp 6885 1102
= 1104 1148
imp 6887 89
all 6888
imp 6889 89
= 1109 2918
v n22
= 169 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 286
all 6897
all 6898
s 3392
* 6900 5
s 6901
= 902 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 435
= 17 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
imp 6915 89
imp 6899 6916
imp 6917 89
imp 6918 89
imp 247 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 1193
imp 6928 89
imp 6929 89
imp 6891 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6890 6944
imp 6945 89
imp 6886 6946
imp 6947 89
= 1033 1119
imp 6588 1444
imp 6949 6950
imp 6948 6951
all 6952
all 6953
all 6954
all 6955
all 6956
spec 1453 590 3587
spec 6957 583 6958
spec 6880 1 6959
spec 6801 435 6960
spec 6735 17 6961
spec 6642 5 6962
spec 6553 127 6963
mp 2274 6964 3587
imp 2188 6490
= 3734 590
imp 6967 89
all 6968
imp 6969 89
imp 6970 3914
imp 6971 89
imp 6966 6972
mp 6966 3587 3587
intro 6974
intro 6975
mp 6973 3587 6976
intro 6977
dne 6978
mp 2188 6979 3587
mp 6490 6965 6980
mp 1796 6981 3587
mp 1820 6982 3587
mp 3043 6983 3587
* 435 1
* 17 435
* 6986 5
= 6985 6987
= 1 127
imp 6558 191
imp 6588 4312
imp 6991 89
imp 6992 89
imp 6564 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 6563 7007
imp 7008 89
imp 6990 7009
imp 7010 89
imp 7011 3139
imp 7012 89
imp 7013 89
imp 2619 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 6647 191
imp 6677 4447
imp 7024 89
imp 7025 89
imp 6653 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 6652 7040
imp 7041 89
imp 7023 7042
imp 7043 89
imp 7044 5342
imp 7045 89
imp 7046 89
imp 1184 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 6494 191
imp 6458 4176
imp 7057 89
imp 7058 89
imp 6500 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 6499 7073
imp 7074 89
imp 7056 7075
imp 7076 89
imp 7077 5161
imp 1796 7078
imp 7055 7079
imp 6740 191
imp 3280 1618
imp 7082 89
imp 7083 89
imp 6770 7084
imp 7085 89
imp 7086 89
imp 6746 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 6745 7101
imp 7102 89
imp 7081 7103
imp 7104 89
imp 7105 5377
imp 7106 89
imp 7107 89
imp 2250 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7011 3138
imp 2619 7117
imp 7116 7118
all 7119
imp 6806 191
imp 3427 1618
imp 7122 89
imp 7123 89
imp 6848 7124
imp 7125 89
imp 7126 89
imp 6812 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 6811 7141
imp 7142 89
imp 7121 7143
imp 7144 89
imp 7145 2069
imp 7146 89
imp 7147 89
imp 4173 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7044 2130
imp 1184 7157
imp 7156 7158
all 7159
all 7160
imp 6885 191
imp 6927 2046
imp 7163 89
imp 7164 89
imp 6891 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 6890 7179
imp 7180 89
imp 7162 7181
imp 7182 89
imp 7183 2069
imp 7184 89
imp 7185 89
imp 1094 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
= 6736 127
imp 7195 89
all 7196
imp 7197 89
imp 7198 191
= 128 1156
imp 7200 89
all 7201
imp 7202 89
= 1467 1111
imp 6770 2108
imp 7205 89
imp 7206 89
imp 7204 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7203 7221
imp 7222 89
imp 7199 7223
imp 7224 89
imp 7225 2130
imp 2104 7226
imp 7194 7227
all 7228
all 7229
all 7230
spec 2137 590 3587
spec 7231 583 7232
spec 7161 112 7233
spec 7120 5 7234
spec 7080 1 7235
mp 7022 7236 3587
mp 1820 7237 3587
mp 2274 7238 3587
refl 112
law 7240
subst 6989 112 59 7239 7241
* 435 69
= 7243 1
* 1 6488
= 1 6987
= 6987 1
* 1 127
* 5 7248
* 5 435
* 17 7250
= 7251 1
* 64 127
* 5 17
* 7254 1
* 5 70
= 7255 7256
spec 86 1 3587
spec 85 5 7258
spec 7257 127 7259
* 69 435
* 1 435
= 7261 7262
* 1 17
= 70 7264
spec 66 5 3587
spec 7265 1 7266
refl 1095
law 7268
subst 7263 59 64 7267 7269
= 1 7261
* 148 1
* 112 59
= 7272 7273
all 7274
spec 86 5 3587
spec 7275 1 7276
spec 84 127 7277
subst 7271 1095 7249 7278 7269
subst 7252 1095 7253 7270 7279
subst 7252 7253 7245 7260 7280
* 5 5590
* 17 3358
= 7283 70
= 6985 7262
spec 66 127 3587
spec 7285 1 7286
refl 7282
law 7288
subst 7284 5590 7248 7287 7289
* 6986 1
* 17 6985
= 7291 7292
spec 7275 127 7276
spec 7293 1 7294
subst 7247 7282 7249 7290 7295
subst 7247 7249 7245 7281 7296
refl 6489
law 7298
subst 7246 6489 7245 7297 7299
* 127 64
* 435 7254
= 7302 1
* 1 4243
* 435 17
* 5 7305
= 7306 59
spec 7285 5 7286
refl 7304
law 7309
subst 7307 4243 6488 7308 7310
* 7248 5
* 7250 1
* 5 6985
= 7313 7314
spec 85 127 7258
spec 7315 5 7316
* 5590 5
* 3358 17
= 7319 7264
refl 7318
law 7321
subst 7320 5590 7248 7287 7322
= 1 7319
* 3358 1
* 435 59
= 7325 7326
* 583 5
* 7328 1
* 583 59
= 7329 7330
all 7331
spec 86 127 3587
spec 7332 1 7333
spec 7327 5 7334
subst 7324 7318 7301 7335 7322
subst 7303 7318 7312 7323 7336
subst 7303 7312 7304 7317 7337
subst 7303 7304 7245 7311 7338
= 7243 6985
* 127 59
refl 7341
law 7342
subst 7340 59 64 7267 7343
subst 7244 7301 7245 7339 7344
subst 7244 7245 6489 7300 7345
subst 6988 59 112 7242 7346
subst 6487 6489 17 6984 7347
mp 6485 3587 7348
intro 7349
gen 7350
mp 6423 6484 7351
intro 7352
dne 7353
mp 6421 3587 7354
intro 7355
gen 7356
mp 6419 6420 7357
intro 7358
dne 7359
intro 7360
intro 7361
intro 7362
intro 7363
intro 7364
gen 7365
gen 7366
gen 7367
gen 7368
gen 7369
gen 7370
mp 2323 6417 7371
intro 7372
imp 1101 2423
imp 1184 2431
imp 7375 89
imp 7376 89
imp 1147 7377
imp 7378 89
imp 7379 89
imp 1110 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 1108 7394
imp 7395 89
imp 7374 7396
imp 7397 89
imp 2182 1461
imp 2226 2531
imp 7400 89
imp 7401 89
imp 2190 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 2188 7416
imp 7417 89
imp 7399 7418
imp 7419 89
imp 2274 104
imp 7420 7421
imp 7077 104
imp 6521 7423
all 7424
= 6554 112
imp 7426 89
all 7427
imp 7428 89
imp 7429 1461
= 113 894
imp 7431 89
all 7432
imp 7433 89
= 1771 1119
imp 6588 1823
imp 7436 89
imp 7437 89
imp 7435 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7434 7452
imp 7453 89
imp 7430 7454
imp 7455 89
imp 7429 191
imp 6588 1848
imp 7458 89
imp 7459 89
imp 7435 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7434 7474
imp 7475 89
imp 7457 7476
imp 7477 89
imp 7478 104
imp 7456 7479
all 7480
all 7481
spec 1874 583 3587
spec 7482 435 7483
spec 7425 1 7484
spec 7422 17 7485
mp 2067 7486 3587
mp 7398 7487 3587
subst 5592 1 17 7488 5703
subst 5591 17 1 7489 5706
subst 5526 112 5 5589 7490
subst 5525 59 419 7491 3587
intro 7492
mp 2070 3587 5713
intro 7494
dne 7495
mp 2068 7493 7496
intro 7497
mp 2067 3587 3587
intro 7499
intro 7500
mp 2070 3587 7501
intro 7502
dne 7503
mp 2067 7498 7504
intro 7505
mp 2071 3587 3587
intro 7507
intro 7508
mp 2073 3587 7509
intro 7510
dne 7511
mp 2071 7506 7512
intro 7513
mp 2073 3587 5737
intro 7515
dne 7516
mp 1094 7514 7517
intro 7518
mp 2074 7519 3587
mp 5524 3587 7520
intro 7521
gen 7522
mp 2076 3587 7523
intro 7524
dne 7525
mp 5523 3587 7526
intro 7527
gen 7528
mp 2079 3587 7529
intro 7530
dne 7531
intro 7532
intro 7533
intro 7534
gen 7535
gen 7536
gen 7537
gen 7538
gen 7539
mp 2138 7373 7540
intro 7541
s 369
+ 7543 1
= 7544 17
imp 7545 89
all 7546
imp 7547 89
imp 7548 191
= 25 369
imp 7550 89
all 7551
imp 7552 89
= 1033 844
= 902 1923
imp 7555 89
all 7556
imp 7557 89
+ 1928 435
= 17 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 7566 89
imp 1920 7567
imp 7568 89
imp 7569 89
imp 247 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 1735
imp 7579 89
imp 7580 89
imp 7554 7581
imp 7582 89
imp 7583 89
all 7584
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
imp 7553 7595
imp 7596 89
imp 7549 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
all 7602
imp 2041 7603
all 7604
imp 311 191
= 25 0
imp 7607 89
all 7608
imp 7609 89
= 1033 0
= 902 234
imp 7612 89
all 7613
imp 7614 89
+ 239 435
= 17 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 89
imp 289 7624
imp 7625 89
imp 7626 89
imp 247 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 1735
imp 7636 89
imp 7637 89
imp 7611 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7610 7652
imp 7653 89
imp 7606 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
all 7659
ind 2041
imp 315 890
imp 216 89
all 7663
imp 7664 89
imp 7635 1008
imp 7666 89
imp 7667 89
imp 4717 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7665 7682
imp 7683 89
imp 7662 7684
imp 7685 89
spec 7657 0 3587
imp 315 7686
spec 1031 0 3587
spec 7688 1 7689
= 0 1
imp 7691 89
imp 7692 315
imp 97 7693
spec 210 0 3587
spec 7694 1 7695
spec 97 1 3587
mp 97 7696 7697
subst 191 0 1 3587 6403
mp 191 3587 7699
intro 7700
mp 7692 7698 7701
mp 315 7690 7702
mp 7686 7687 7703
intro 7704
mp 7659 3587 7705
intro 7706
imp 315 1231
imp 7635 1880
imp 7709 89
imp 7710 89
imp 4717 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7665 7725
imp 7726 89
imp 7708 7727
imp 7728 89
spec 7657 51 3587
subst 5592 1 0 3587 5703
spec 1312 0 3587
subst 7729 0 1 7731 7732
mp 7729 7730 7733
intro 7734
mp 7659 3587 7735
intro 7736
mp 192 7707 7737
intro 7738
dne 7739
gen 7740
mp 7660 7661 7741
spec 198 1 3587
mp 192 7743 3587
= 1973 112
imp 7745 89
all 7746
imp 7747 89
imp 7748 191
= 113 632
imp 7750 89
all 7751
imp 7752 89
= 1771 938
imp 2007 1848
imp 7755 89
imp 7756 89
imp 7754 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7753 7771
imp 7772 89
imp 7749 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
= 633 17
imp 7779 89
all 7780
imp 7781 89
imp 7782 191
= 25 127
imp 7784 89
all 7785
imp 7786 89
= 1033 590
imp 1796 1735
imp 7789 89
imp 7790 89
imp 7788 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7787 7805
imp 7806 89
imp 7783 7807
imp 7808 89
imp 7809 89
all 7810
= 902 17
imp 7812 89
all 7813
imp 7814 89
imp 7815 191
= 1033 761
imp 1503 1735
imp 7818 89
imp 7819 89
imp 7817 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 6308 7834
imp 7835 89
imp 7816 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
spec 7841 1 3587
= 1644 127
imp 7843 89
all 7844
imp 7845 89
imp 7846 191
= 128 634
imp 7848 89
all 7849
imp 7850 89
= 1467 903
imp 1685 2108
imp 7853 89
imp 7854 89
imp 7852 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7851 7869
imp 7870 89
imp 7847 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
= 902 369
imp 7877 89
all 7878
imp 7879 89
imp 7880 191
= 1912 761
imp 1503 1951
imp 7883 89
imp 7884 89
imp 7882 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 2725 7899
imp 7900 89
imp 7881 7901
imp 7902 89
imp 7903 89
all 7904
= 2995 17
imp 7906 89
all 7907
imp 7908 89
imp 7909 191
= 25 583
imp 7911 89
all 7912
imp 7913 89
= 1033 794
= 902 1159
imp 7916 89
all 7917
imp 7918 89
+ 1164 435
= 17 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 89
imp 1155 7928
imp 7929 89
imp 7930 89
imp 247 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 1735
imp 7940 89
imp 7941 89
imp 7915 7942
imp 7943 89
imp 7944 89
all 7945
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
imp 7914 7956
imp 7957 89
imp 7910 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
spec 7963 6 3587
s 844
+ 7965 1
= 7966 435
imp 7967 89
all 7968
imp 7969 89
imp 7970 191
= 2139 844
imp 7972 89
all 7973
imp 7974 89
= 2594 1043
= 169 2199
imp 7977 89
all 7978
imp 7979 89
imp 7980 286
all 7981
all 7982
s 1157
* 7984 5
s 7985
= 902 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 435
= 17 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 7999 89
imp 7983 8000
imp 8001 89
imp 8002 89
imp 247 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 2734
imp 8012 89
imp 8013 89
imp 7976 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 7975 8028
imp 8029 89
imp 7971 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 7846 216
imp 1538 1692
imp 8037 89
imp 8038 89
imp 1685 8039
imp 8040 89
imp 8041 89
imp 7852 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 7851 8056
imp 8057 89
imp 8036 8058
imp 8059 89
spec 8033 8 3587
= 7966 5
imp 8062 89
all 8063
imp 8064 89
= 18 0
imp 8065 8066
= 8 844
imp 8068 89
all 8069
imp 8070 89
= 892 1043
* 59 2570
= 8073 17
imp 8074 89
imp 999 8075
imp 8076 89
imp 8077 89
imp 965 8078
imp 8079 89
imp 8080 89
imp 8011 8081
imp 8082 89
imp 8083 89
imp 8072 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8071 8098
imp 8099 89
imp 8067 8100
imp 8101 89
subst 6989 112 168 3587 7241
= 902 112
imp 8104 89
all 8105
imp 8106 89
imp 8107 1461
= 113 435
imp 8109 89
all 8110
imp 8111 89
= 1771 761
imp 1503 1823
imp 8114 89
imp 8115 89
imp 8113 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8112 8130
imp 8131 89
imp 8108 8132
imp 8133 89
= 2995 127
imp 8135 89
all 8136
imp 8137 89
imp 8138 2423
= 128 583
imp 8140 89
all 8141
imp 8142 89
= 1467 794
imp 7939 2434
imp 8145 89
imp 8146 89
imp 8144 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8143 8161
imp 8162 89
imp 8139 8163
imp 8164 89
= 2995 632
imp 8166 89
all 8167
imp 8168 89
imp 8169 191
= 1578 794
imp 7939 1621
imp 8172 89
imp 8173 89
imp 8171 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 5052 8188
imp 8189 89
imp 8170 8190
imp 8191 89
= 7966 632
imp 8193 89
all 8194
imp 8195 89
imp 8196 7607
= 633 844
imp 8198 89
all 8199
imp 8200 89
= 1578 1043
+ 583 127
* 59 8203
= 8204 17
imp 8205 89
imp 999 8206
imp 8207 89
imp 8208 89
imp 1614 8209
imp 8210 89
imp 8211 89
imp 8011 8212
imp 8213 89
imp 8214 89
imp 8202 8215
imp 8216 89
imp 8217 89
all 8218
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
imp 8201 8229
imp 8230 89
imp 8197 8231
imp 8232 89
imp 8192 8233
imp 8165 8234
= 1097 435
imp 8236 89
all 8237
imp 8238 89
imp 8239 1461
= 2139 590
imp 8241 89
all 8242
imp 8243 89
= 2594 894
imp 1147 2622
imp 8246 89
imp 8247 89
imp 8245 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8244 8262
imp 8263 89
imp 8240 8264
imp 8265 89
= 1097 634
imp 8267 89
all 8268
imp 8269 89
imp 8270 191
+ 903 112
= 8272 894
= 633 1660
imp 8274 89
all 8275
imp 8276 89
+ 1665 127
= 17 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 8285 89
imp 1657 8286
imp 8287 89
imp 8288 89
imp 247 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 1618
imp 8298 89
imp 8299 89
imp 1147 8300
imp 8301 89
imp 8302 89
imp 8273 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 5122 8317
imp 8318 89
imp 8271 8319
imp 8320 89
s 938
+ 8322 1
= 8323 634
imp 8324 89
all 8325
imp 8326 89
imp 8327 216
= 902 938
imp 8329 89
all 8330
imp 8331 89
= 8272 1511
= 169 2926
imp 8334 89
all 8335
imp 8336 89
imp 8337 286
all 8338
all 8339
s 1120
* 8341 5
s 8342
= 902 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 435
= 17 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
imp 8356 89
imp 8340 8357
imp 8358 89
imp 8359 89
imp 247 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8297 1692
imp 8369 89
imp 8370 89
imp 8368 8371
imp 8372 89
imp 8373 89
imp 8333 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8332 8388
imp 8389 89
imp 8328 8390
imp 8391 89
imp 8321 8392
imp 8266 8393
all 8394
= 2178 112
imp 8396 89
all 8397
imp 8398 89
imp 8399 1461
= 113 761
imp 8401 89
all 8402
imp 8403 89
= 1771 1035
imp 2226 1823
imp 8406 89
imp 8407 89
imp 8405 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8404 8422
imp 8423 89
imp 8400 8424
imp 8425 89
= 2178 369
imp 8427 89
all 8428
imp 8429 89
imp 8430 191
= 1912 1035
imp 2226 1951
imp 8433 89
imp 8434 89
imp 8432 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 4891 8449
imp 8450 89
imp 8431 8451
imp 8452 89
s 903
+ 8454 1
= 8455 369
imp 8456 89
all 8457
imp 8458 89
imp 8459 216
= 736 903
imp 8461 89
all 8462
imp 8463 89
= 1912 1476
= 169 3080
imp 8466 89
all 8467
imp 8468 89
imp 8469 286
all 8470
all 8471
s 2199
* 8473 5
s 8474
= 902 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 435
= 17 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
imp 8488 89
imp 8472 8489
imp 8490 89
imp 8491 89
imp 247 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 2010
imp 8501 89
imp 8502 89
imp 8465 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8464 8517
imp 8518 89
imp 8460 8519
imp 8520 89
imp 8453 8521
imp 8426 8522
all 8523
all 8524
spec 2036 127 3587
spec 8525 17 8526
spec 8395 5 8527
spec 8235 1 8528
mp 8134 8529 3587
mp 7903 8530 3587
subst 8102 168 112 8103 8531
mp 8060 8061 8532
intro 8533
mp 8035 3587 8534
intro 8535
gen 8536
mp 7905 7964 8537
intro 8538
dne 8539
mp 7876 3587 8540
intro 8541
gen 8542
mp 7811 7842 8543
intro 8544
dne 8545
mp 7778 3587 8546
intro 8547
gen 8548
mp 196 7744 8549
intro 8550
dne 8551
mp 7602 3587 8552
intro 8553
+ 270 1
= 8555 5
imp 8556 89
all 8557
imp 8558 89
imp 8559 1231
= 8 168
imp 8561 89
all 8562
imp 8563 89
= 892 634
= 169 1511
imp 8566 89
all 8567
imp 8568 89
imp 8569 286
all 8570
all 8571
* 8454 5
s 8573
= 902 8574
imp 8575 89
all 8576
imp 8577 89
* 1 8574
+ 8579 435
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8578 8585
imp 8586 89
imp 8587 89
imp 8572 8588
imp 8589 89
imp 8590 89
imp 247 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 1880
imp 8600 89
imp 8601 89
imp 8565 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8564 8616
imp 8617 89
imp 8560 8618
imp 8619 89
spec 7600 51 3587
= 7544 5
imp 8622 89
all 8623
imp 8624 89
imp 8625 1231
= 8 369
imp 8627 89
all 8628
imp 8629 89
= 892 844
imp 7578 1880
imp 8632 89
imp 8633 89
imp 8631 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8630 8648
imp 8649 89
imp 8626 8650
imp 8651 89
spec 1312 6 3587
subst 8652 0 1 7731 8653
mp 8620 8621 8654
intro 8655
mp 7602 3587 8656
intro 8657
mp 192 8554 8658
intro 8659
dne 8660
gen 8661
intro 8662
gen 8663
mp 7605 7742 8664
mp 2042 7542 8665
intro 8666
imp 1765 89
= 112 17
imp 8669 89
= 17 112
imp 8671 89
imp 5818 89
= 633 5
imp 8674 89
all 8675
imp 8676 89
imp 8673 8677
imp 706 8678
spec 210 17 3587
spec 8679 112 8680
= 902 5
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8686 6153
spec 1316 112 3587
spec 8687 17 8688
mp 8668 8689 3587
mp 1770 8681 8690
= 1 112
refl 17
law 8693
subst 8692 17 112 3587 8694
mp 8669 3587 8695
intro 8696
mp 8672 8691 8697
imp 1648 8066
imp 1614 8078
imp 8700 89
imp 8701 89
imp 1685 8702
imp 8703 89
imp 8704 89
imp 1650 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 638 8719
imp 8720 89
imp 8699 8721
imp 8722 89
imp 1572 1461
imp 1614 1544
imp 8725 89
imp 8726 89
imp 1503 8727
imp 8728 89
imp 8729 89
imp 1579 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 1577 8744
imp 8745 89
imp 8724 8746
imp 8747 89
imp 1460 2423
imp 1503 2434
imp 8750 89
imp 8751 89
imp 1468 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 1466 8766
imp 8767 89
imp 8749 8768
imp 8769 89
+ 632 5
= 8771 435
= 2995 435
imp 8773 89
all 8774
imp 8775 89
imp 8776 2149
= 2594 794
imp 7939 5774
imp 8779 89
imp 8780 89
imp 8778 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 2143 8795
imp 8796 89
imp 8777 8797
imp 8798 89
= 2995 634
imp 8800 89
all 8801
imp 8802 89
imp 8803 191
= 902 583
imp 8805 89
all 8806
imp 8807 89
= 8272 794
imp 7939 8300
imp 8810 89
imp 8811 89
imp 8809 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8808 8826
imp 8827 89
imp 8804 8828
imp 8829 89
= 7966 634
imp 8831 89
all 8832
imp 8833 89
= 113 0
imp 8834 8835
= 902 844
imp 8837 89
all 8838
imp 8839 89
= 8272 1043
+ 590 127
* 59 8842
= 8843 17
imp 8844 89
imp 999 8845
imp 8846 89
imp 8847 89
imp 8297 8848
imp 8849 89
imp 8850 89
imp 8011 8851
imp 8852 89
imp 8853 89
imp 8841 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8840 8868
imp 8869 89
imp 8836 8870
imp 8871 89
imp 8830 8872
imp 8799 8873
imp 8772 8874
+ 634 17
= 8876 583
imp 1101 1461
imp 1147 2683
imp 8879 89
imp 8880 89
imp 1110 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 1108 8895
imp 8896 89
imp 8878 8897
imp 8898 89
= 1097 844
imp 8900 89
all 8901
imp 8902 89
imp 8903 191
= 2995 590
imp 8905 89
all 8906
imp 8907 89
+ 1043 112
= 8909 894
= 633 7986
imp 8911 89
all 8912
imp 8913 89
+ 7991 127
= 17 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 8922 89
imp 7983 8923
imp 8924 89
imp 8925 89
imp 247 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 1618
imp 8935 89
imp 8936 89
imp 1147 8937
imp 8938 89
imp 8939 89
imp 8910 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8908 8954
imp 8955 89
imp 8904 8956
imp 8957 89
= 8323 844
imp 8959 89
all 8960
imp 8961 89
imp 8962 216
= 2995 938
imp 8964 89
all 8965
imp 8966 89
= 8909 1511
imp 8934 1692
imp 8969 89
imp 8970 89
imp 8368 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8967 8988
imp 8989 89
imp 8963 8990
imp 8991 89
imp 8958 8992
imp 8899 8993
imp 8877 8994
all 8995
+ 844 17
= 8997 590
= 2178 938
imp 8999 89
all 9000
imp 9001 89
imp 9002 191
= 1097 761
imp 9004 89
all 9005
imp 9006 89
+ 1511 112
= 9008 1035
= 633 8343
imp 9010 89
all 9011
imp 9012 89
+ 8348 127
= 17 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
imp 9021 89
imp 8340 9022
imp 9023 89
imp 9024 89
imp 247 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 1618
imp 9034 89
imp 9035 89
imp 2226 9036
imp 9037 89
imp 9038 89
imp 9009 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9007 9053
imp 9054 89
imp 9003 9055
imp 9056 89
= 8455 938
imp 9058 89
all 9059
imp 9060 89
imp 9061 216
= 1097 903
imp 9063 89
all 9064
imp 9065 89
= 9008 1476
imp 9033 1692
imp 9068 89
imp 9069 89
imp 8500 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9066 9087
imp 9088 89
imp 9062 9089
imp 9090 89
imp 9057 9091
imp 7420 9092
imp 8998 9093
all 9094
all 9095
= 1455 761
= 6424 127
imp 9098 89
all 9099
imp 9100 89
imp 9101 1461
= 128 794
imp 9103 89
all 9104
imp 9105 89
= 1467 1156
imp 6458 1547
imp 9108 89
imp 9109 89
imp 9107 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9106 9124
imp 9125 89
imp 9102 9126
imp 9127 89
= 6424 632
imp 9129 89
all 9130
imp 9131 89
imp 9132 191
= 633 794
imp 9134 89
all 9135
imp 9136 89
= 1578 1156
imp 6458 1621
imp 9139 89
imp 9140 89
imp 9138 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9137 9155
imp 9156 89
imp 9133 9157
imp 9158 89
+ 1921 1
= 9160 632
imp 9161 89
all 9162
imp 9163 89
imp 9164 216
= 633 1043
imp 9166 89
all 9167
imp 9168 89
= 1578 1157
= 169 3253
imp 9171 89
all 9172
imp 9173 89
imp 9174 286
all 9175
all 9176
s 2926
* 9178 5
s 9179
= 902 9180
imp 9181 89
all 9182
imp 9183 89
* 1 9180
+ 9185 435
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9184 9191
imp 9192 89
imp 9193 89
imp 9177 9194
imp 9195 89
imp 9196 89
imp 247 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 1695
imp 9206 89
imp 9207 89
imp 9170 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9169 9222
imp 9223 89
imp 9165 9224
imp 9225 89
imp 9159 9226
imp 9128 9227
imp 9097 9228
all 9229
all 9230
all 9231
spec 1723 127 3587
spec 9232 112 9233
spec 9096 1 9234
spec 8996 17 9235
spec 8875 5 9236
mp 1908 9237 3587
mp 8770 9238 3587
mp 8748 9239 3587
mp 8723 3587 9240
intro 9241
gen 9242
mp 1910 8698 9243
intro 9244
dne 9245
mp 2031 3587 9246
intro 9247
imp 1648 191
imp 1685 1621
imp 9250 89
imp 9251 89
imp 1650 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 638 9266
imp 9267 89
imp 9249 9268
imp 9269 89
= 1 18
= 13 51
= 736 112
imp 9273 89
all 9274
imp 9275 89
imp 9276 1231
= 113 112
imp 9278 89
all 9279
imp 9280 89
= 1771 583
imp 1820 1288
imp 9283 89
imp 9284 89
imp 1070 9285
imp 9286 89
imp 9287 89
imp 9282 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9281 9302
imp 9303 89
imp 9277 9304
imp 9305 89
imp 9276 1461
imp 1070 1823
imp 9308 89
imp 9309 89
imp 9282 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9281 9324
imp 9325 89
imp 9307 9326
imp 9327 89
= 633 127
imp 9329 89
all 9330
imp 9331 89
imp 9332 2423
= 128 127
imp 9334 89
all 9335
imp 9336 89
= 1467 590
imp 1796 2434
imp 9339 89
imp 9340 89
imp 9338 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9337 9355
imp 9356 89
imp 9333 9357
imp 9358 89
imp 9332 191
imp 1796 2108
imp 9361 89
imp 9362 89
imp 9338 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9337 9377
imp 9378 89
imp 9360 9379
imp 9380 89
imp 9381 5552
imp 9359 9382
= 902 435
imp 9384 89
all 9385
imp 9386 89
imp 9387 1461
= 2139 435
imp 9389 89
all 9390
imp 9391 89
= 2594 761
imp 1503 2622
imp 9394 89
imp 9395 89
imp 9393 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9392 9410
imp 9411 89
imp 9388 9412
imp 9413 89
imp 9387 191
imp 1503 2734
imp 9416 89
imp 9417 89
imp 9393 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9392 9432
imp 9433 89
imp 9415 9434
imp 9435 89
imp 9436 104
imp 9414 9437
all 9438
= 2995 112
imp 9440 89
all 9441
imp 9442 89
imp 9443 1461
= 113 583
imp 9445 89
all 9446
imp 9447 89
= 1771 794
imp 7939 1823
imp 9450 89
imp 9451 89
imp 9449 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9448 9466
imp 9467 89
imp 9444 9468
imp 9469 89
imp 9443 191
imp 7939 1848
imp 9472 89
imp 9473 89
imp 9449 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9448 9488
imp 9489 89
imp 9471 9490
imp 9491 89
imp 9492 104
imp 9470 9493
all 9494
all 9495
spec 1874 17 3587
spec 9496 17 9497
spec 9439 5 9498
spec 9383 51 9499
subst 2455 112 17 3587 3587
mp 9328 9500 9501
spec 1901 17 3587
mp 9306 9502 9503
subst 5527 5 51 9504 5588
= 302 51
imp 1642 191
imp 1572 9507
imp 7960 191
imp 7909 9509
all 9510
spec 1760 112 3587
spec 9511 168 9512
spec 9508 1 9513
= 7 632
imp 9515 89
all 9516
imp 9517 89
subst 6989 112 17 3587 7241
spec 92 168 3587
subst 9518 17 112 9519 9520
mp 1906 9514 9521
mp 1972 9522 3587
subst 5592 1 0 9523 5703
add0 51
law 9525
subst 9506 0 1 9524 9526
subst 9272 51 5 9505 9527
refl 8
law 9529
subst 9271 8 51 9528 9530
imp 9518 1231
= 1578 127
imp 1614 1288
imp 9534 89
imp 9535 89
imp 1258 9536
imp 9537 89
imp 9538 89
imp 9533 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 8677 9553
imp 9554 89
imp 9532 9555
imp 9556 89
= 369 193
refl 168
law 9559
subst 9558 17 112 9519 9560
spec 1901 168 3587
subst 9557 168 369 9561 9562
subst 9270 51 8 9531 9563
mp 2031 3587 9564
intro 9565
mp 8670 9248 9566
intro 9567
dne 9568
mp 2031 3587 9569
intro 9570
= 13 0
imp 2129 191
imp 1460 9573
spec 9511 17 9512
spec 9574 5 9575
mp 1765 9576 3587
mp 1844 9577 3587
subst 5527 5 0 9578 5588
= 2 0
= 113 369
imp 9581 89
all 9582
imp 9583 89
imp 706 8685
imp 1460 9585
= 2995 5
imp 9587 89
all 9588
imp 9589 89
imp 108 9590
imp 7909 9591
all 9592
spec 125 369 3587
spec 9593 17 9594
spec 9586 168 9595
mp 1765 9596 3587
spec 102 17 3587
mp 9584 9597 9598
mp 1906 9514 9599
mp 1972 9600 3587
subst 5592 1 0 9601 5703
add0 0
law 9603
subst 9580 0 1 9602 9604
subst 9572 0 5 9579 9605
subst 9271 8 0 9606 9530
= 1644 5
imp 9608 89
all 9609
imp 9610 89
imp 9611 890
= 8 634
imp 9613 89
all 9614
imp 9615 89
= 892 903
imp 1685 1008
imp 9618 89
imp 9619 89
imp 9617 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9616 9634
imp 9635 89
imp 9612 9636
imp 9637 89
imp 9611 9638
spec 1031 369 3587
spec 9639 168 9640
= 1644 6
imp 9642 89
all 9643
imp 9644 89
imp 8685 9645
spec 175 369 3587
spec 9646 17 9647
mp 1765 9648 3587
mp 1977 9641 9649
subst 9270 0 8 9607 9650
mp 2031 3587 9651
intro 9652
mp 8668 9571 9653
intro 9654
dne 9655
intro 9656
intro 9657
gen 9658
gen 9659
gen 9660
gen 9661
mp 2037 8667 9662
intro 9663
spec 888 1 3587
= 169 17
imp 9666 89
all 9667
imp 9668 89
imp 9669 1231
= 25 17
imp 9671 89
all 9672
imp 9673 89
= 1033 435
imp 1094 1288
imp 9676 89
imp 9677 89
imp 930 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9674 9695
imp 9696 89
imp 9670 9697
imp 9698 89
* 52 51
= 9700 1
= 6391 5
+ 17 0
= 9703 17
= 1283 5
imp 9705 9306
imp 1341 9706
imp 1437 9707
imp 1437 9708
imp 9704 9709
+ 112 0
= 9711 112
imp 9332 1231
imp 1538 1288
imp 9714 89
imp 9715 89
imp 1796 9716
imp 9717 89
imp 9718 89
imp 9338 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9337 9733
imp 9734 89
imp 9713 9735
imp 9736 89
imp 1284 9737
imp 1341 9738
imp 2104 9739
imp 2177 9740
imp 9712 9741
all 9742
+ 127 0
= 9744 127
imp 9387 1231
imp 2619 1288
imp 9747 89
imp 9748 89
imp 1503 9749
imp 9750 89
imp 9751 89
imp 9393 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9392 9766
imp 9767 89
imp 9746 9768
imp 9769 89
imp 1284 9770
imp 1341 9771
imp 965 9772
imp 1258 9773
imp 9745 9774
all 9775
all 9776
= 2995 583
imp 9778 89
all 9779
imp 9780 89
imp 9781 1231
= 1104 583
imp 9783 89
all 9784
imp 9785 89
= 1109 794
imp 1184 1288
imp 9788 89
imp 9789 89
imp 7939 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9786 9807
imp 9808 89
imp 9782 9809
imp 9810 89
imp 1284 9811
imp 999 9812
imp 1094 9813
imp 930 9814
imp 9675 9815
all 9816
all 9817
all 9818
= 1097 590
imp 9820 89
all 9821
imp 9822 89
imp 9823 1102
= 2184 590
imp 9825 89
all 9826
imp 9827 89
= 2189 894
imp 2250 1190
imp 9830 89
imp 9831 89
imp 1147 9832
imp 9833 89
imp 9834 89
imp 9829 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9828 9849
imp 9850 89
imp 9824 9851
imp 9852 89
imp 1096 9853
imp 999 9854
imp 1820 9855
imp 1070 9856
imp 9282 9857
all 9858
all 9859
all 9860
all 9861
= 2178 583
imp 9863 89
all 9864
imp 9865 89
imp 9866 1102
= 1104 761
imp 9868 89
all 9869
imp 9870 89
= 1109 1035
imp 2226 1193
imp 9873 89
imp 9874 89
imp 9872 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9871 9889
imp 9890 89
imp 9867 9891
imp 9892 89
imp 1096 9893
imp 999 9894
imp 1094 9895
imp 1796 9896
imp 7788 9897
all 9898
all 9899
all 9900
all 9901
all 9902
spec 1225 5 3587
spec 9903 5 9904
spec 9862 51 9905
spec 9819 0 9906
spec 9777 1 9907
spec 9743 1 9908
spec 9710 51 9909
add0 5
law 9911
mp 9702 9910 9912
mp 843 9913 3587
mp 843 9914 3587
mp 301 9915 3587
* 5 51
* 9917 51
= 9918 1
spec 53 1 3587
= 9918 52
refl 9700
law 9922
subst 9921 52 1 9920 9923
subst 9919 52 1 9920 9924
mp 9701 9916 9925
mp 9699 3587 9926
intro 9927
gen 9928
mp 887 9665 9929
intro 9930
dne 9931
gen 9932
mp 1902 9664 9933
intro 9934
= 127 112
= 435 127
= 69 193
imp 9938 89
all 9939
= 59 0
imp 9941 89
spec 198 59 3587
= 0 59
imp 315 7692
spec 189 0 3587
spec 9945 59 9946
= 302 148
imp 9948 89
all 9949
imp 9950 89
imp 315 9951
imp 564 9952
spec 322 5 3587
spec 9953 1 9954
imp 5578 315
spec 1726 583 3587
spec 9956 5 9957
mp 1820 9958 3587
mp 311 9955 9959
= 736 940
imp 9961 89
all 9962
imp 9963 89
+ 945 112
= 17 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9964 9970
imp 9971 89
imp 9972 89
imp 937 9973
imp 9974 89
imp 9975 89
imp 247 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 315
spec 1726 112 3587
spec 9985 1 9986
mp 999 9987 3587
mp 315 9960 9988
mp 319 9947 9989
= 1 69
refl 59
law 9992
subst 9991 59 0 3587 9993
mp 9944 9990 9994
intro 9995
mp 9942 9943 9996
= 583 435
* 583 193
* 435 193
= 9999 10000
* 590 193
= 10002 9999
= 590 583
imp 10003 10004
* 761 193
= 10006 221
= 761 5
imp 10007 10008
all 10009
spec 229 583 3587
spec 10010 435 10011
spec 10005 1 10012
* 590 1
* 583 1
= 10014 10015
* 590 419
= 10017 1
* 69 583
* 419 590
= 10020 1
= 127 1
* 419 583
= 10023 1
* 5 6986
* 583 419
= 1 10026
= 10026 1
* 17 112
* 583 10029
= 10030 1
* 583 112
* 17 10032
= 10033 70
* 1 583
= 10015 10035
spec 66 435 3587
spec 10036 17 10037
refl 7306
law 10039
subst 10034 7305 6986 10038 10040
* 7250 17
* 17 583
* 10043 1
* 17 10015
= 10044 10045
spec 7275 435 7276
spec 10046 17 10047
* 583 17
* 10049 112
* 1 112
= 10050 10051
spec 10036 5 10037
refl 7319
law 10054
subst 10052 3358 7250 10053 10055
= 1 10050
* 10049 1
* 583 70
= 10058 10059
* 590 5
* 10061 1
* 590 59
= 10062 10063
all 10064
spec 86 435 3587
spec 10065 5 10066
spec 10060 17 10067
subst 10057 7319 7302 10068 10055
subst 10031 7319 10042 10056 10069
subst 10031 10042 7306 10048 10070
subst 10031 7306 10025 10041 10071
= 10026 10015
= 324 10051
spec 66 17 3587
spec 10074 5 10075
refl 7243
law 10077
subst 10073 69 7254 10076 10078
subst 10028 7302 10025 10072 10079
subst 10027 7243 10025 10080 10078
* 7254 435
* 10029 1
* 17 324
= 10083 10084
spec 7275 17 7276
spec 10085 435 10086
= 10023 10035
refl 7261
law 10089
subst 10088 69 7254 10076 10090
subst 10024 10082 10025 10087 10091
subst 10024 10025 7243 10081 10092
= 1 10023
= 8842 761
imp 6494 3914
* 59 794
= 10097 17
imp 10098 89
imp 999 10099
imp 10100 89
imp 10101 89
imp 4173 10102
imp 10103 89
imp 10104 89
imp 6458 10105
imp 10106 89
imp 10107 89
imp 6500 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 6499 10122
imp 10123 89
imp 10096 10124
imp 10125 89
imp 6558 4071
* 59 894
= 10128 17
imp 10129 89
imp 999 10130
imp 10131 89
imp 10132 89
imp 2953 10133
imp 10134 89
imp 10135 89
imp 6588 10136
imp 10137 89
imp 10138 89
imp 6564 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 6563 10153
imp 10154 89
imp 10127 10155
imp 10156 89
+ 761 435
= 10158 794
* 324 583
= 10160 127
imp 2311 10161
imp 6546 10162
imp 6634 10163
imp 10159 10164
imp 10157 10165
imp 6647 4257
* 59 1035
= 10168 17
imp 10169 89
imp 999 10170
imp 10171 89
imp 10172 89
imp 3107 10173
imp 10174 89
imp 10175 89
imp 6677 10176
imp 10177 89
imp 10178 89
imp 6653 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 6652 10193
imp 10194 89
imp 10167 10195
imp 10196 89
+ 794 583
= 10198 894
= 2178 1122
imp 10200 89
all 10201
imp 10202 89
+ 1127 761
= 17 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
imp 1118 10212
imp 10213 89
imp 10214 89
imp 247 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
= 5594 435
imp 5551 10224
imp 1184 10225
imp 10223 10226
imp 10199 10227
imp 10197 10228
all 10229
= 761 0
imp 6740 10231
* 59 1156
= 10233 17
imp 10234 89
imp 999 10235
imp 10236 89
imp 10237 89
imp 3280 10238
imp 10239 89
imp 10240 89
imp 6770 10241
imp 10242 89
imp 10243 89
imp 6746 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 6745 10258
imp 10259 89
imp 10232 10260
imp 10261 89
+ 894 590
= 10263 1035
imp 5578 1186
imp 2250 10265
imp 2226 10266
imp 10264 10267
imp 10262 10268
all 10269
all 10270
= 794 0
imp 6806 10272
* 59 1119
= 10274 17
imp 10275 89
imp 999 10276
imp 10277 89
imp 10278 89
imp 3427 10279
imp 10280 89
imp 10281 89
imp 6848 10282
imp 10283 89
imp 10284 89
imp 6812 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 6811 10299
imp 10300 89
imp 10273 10301
imp 10302 89
imp 999 10098
imp 4173 10304
imp 6458 10305
imp 6500 10306
imp 10303 10307
all 10308
all 10309
all 10310
= 6881 1119
imp 10312 89
all 10313
imp 10314 89
imp 10315 1102
+ 1119 1
= 10317 1148
imp 10318 89
all 10319
imp 10320 89
+ 2191 112
= 10322 2918
= 633 6823
imp 10324 89
all 10325
imp 10326 89
+ 6828 127
= 17 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10327 10333
imp 10334 89
imp 10335 89
imp 6820 10336
imp 10337 89
imp 10338 89
imp 247 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 1190
imp 10348 89
imp 10349 89
imp 6927 10350
imp 10351 89
imp 10352 89
imp 10323 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10321 10367
imp 10368 89
imp 10316 10369
imp 10370 89
imp 2953 1443
imp 6588 10372
imp 6564 10373
imp 10371 10374
all 10375
all 10376
all 10377
all 10378
+ 2926 1
= 10380 583
imp 10381 89
all 10382
imp 10383 89
imp 10384 1102
= 1104 1111
imp 10386 89
all 10387
imp 10388 89
= 1109 3072
v n23
= 169 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 286
all 10396
all 10397
s 6813
* 10399 5
s 10400
= 902 10401
imp 10402 89
all 10403
imp 10404 89
* 1 10401
+ 10406 435
= 17 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
imp 10414 89
imp 10398 10415
imp 10416 89
imp 10417 89
imp 247 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 1193
imp 10427 89
imp 10428 89
imp 10390 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10389 10443
imp 10444 89
imp 10385 10445
imp 10446 89
= 1033 1148
imp 6677 1444
imp 10448 10449
imp 10447 10450
all 10451
all 10452
all 10453
all 10454
all 10455
spec 1453 761 3587
spec 10456 590 10457
spec 10379 435 10458
spec 10311 127 10459
spec 10271 112 10460
spec 10230 17 10461
spec 10166 5 10462
mp 10126 10463 3587
mp 10095 10464 3587
mp 6546 10465 3587
mp 1796 10466 3587
mp 965 10467 3587
subst 10094 7261 112 10468 10090
subst 10022 7261 7243 10093 10469
imp 6494 4071
imp 4173 10133
imp 10472 89
imp 10473 89
imp 6458 10474
imp 10475 89
imp 10476 89
imp 6500 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 6499 10491
imp 10492 89
imp 10471 10493
imp 10494 89
imp 6558 4257
imp 2953 10173
imp 10497 89
imp 10498 89
imp 6588 10499
imp 10500 89
imp 10501 89
imp 6564 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 6563 10516
imp 10517 89
imp 10496 10518
imp 10519 89
* 324 590
= 10521 127
imp 2311 10522
imp 6546 10523
imp 6634 10524
imp 10159 10525
imp 10520 10526
imp 6647 10231
imp 3107 10238
imp 10529 89
imp 10530 89
imp 6677 10531
imp 10532 89
imp 10533 89
imp 6653 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 6652 10548
imp 10549 89
imp 10528 10550
imp 10551 89
= 1185 435
imp 5551 10553
imp 1184 10554
imp 10223 10555
imp 10199 10556
imp 10552 10557
all 10558
imp 6740 10272
imp 3280 10279
imp 10561 89
imp 10562 89
imp 6770 10563
imp 10564 89
imp 10565 89
imp 6746 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 6745 10580
imp 10581 89
imp 10560 10582
imp 10583 89
imp 5578 10098
imp 2250 10585
imp 2226 10586
imp 10264 10587
imp 10584 10588
all 10589
all 10590
= 894 0
imp 6806 10592
* 59 1148
= 10594 17
imp 10595 89
imp 999 10596
imp 10597 89
imp 10598 89
imp 3427 10599
imp 10600 89
imp 10601 89
imp 6848 10602
imp 10603 89
imp 10604 89
imp 6812 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 6811 10619
imp 10620 89
imp 10593 10621
imp 10622 89
imp 999 10129
imp 4173 10624
imp 6458 10625
imp 6500 10626
imp 10623 10627
all 10628
all 10629
all 10630
spec 10379 583 10458
spec 10631 127 10632
spec 10591 112 10633
spec 10559 17 10634
spec 10527 5 10635
mp 10495 10636 3587
mp 10095 10637 3587
mp 6546 10638 3587
mp 1796 10639 3587
mp 965 10640 3587
subst 10021 112 7243 10470 10641
* 5 10043
= 1 10020
* 7254 583
spec 10085 583 10086
* 1 590
= 10020 10647
refl 10019
law 10649
subst 10648 69 7254 10076 10650
subst 10021 10645 10643 10646 10651
subst 10644 10019 10643 10652 10650
* 583 7254
* 590 10029
= 10655 1
* 5 10049
* 590 112
* 17 10658
= 10659 70
= 10014 10647
spec 66 583 3587
spec 10661 17 10662
refl 10657
law 10664
subst 10660 10049 10043 10663 10665
* 5 583
* 10667 17
* 17 590
* 10669 1
* 17 10014
= 10670 10671
spec 7275 583 7276
spec 10672 17 10673
* 7328 17
* 590 17
* 10676 112
= 10677 10051
spec 10661 5 10662
refl 10675
law 10680
subst 10678 7328 10667 10679 10681
= 1 10677
* 10676 1
* 590 70
= 10684 10685
* 761 5
* 10687 1
* 761 59
= 10688 10689
all 10690
spec 86 583 3587
spec 10691 5 10692
spec 10686 17 10693
subst 10683 10675 10654 10694 10681
subst 10656 10675 10668 10682 10695
subst 10656 10668 10657 10674 10696
subst 10656 10657 10643 10666 10697
= 10017 10014
* 583 69
refl 10700
law 10701
subst 10699 69 7254 10076 10702
subst 10018 10654 10643 10698 10703
subst 10018 10643 10019 10653 10704
subst 10018 10019 7243 10642 10705
subst 10016 69 193 3587 10706
mp 10001 10013 10707
mp 9998 3587 10708
intro 10709
gen 10710
mp 9940 9997 10711
intro 10712
dne 10713
mp 9937 3587 10714
intro 10715
gen 10716
mp 5047 5048 10717
intro 10718
dne 10719
mp 9936 3587 10720
intro 10721
gen 10722
mp 6419 6420 10723
intro 10724
dne 10725
mp 8669 3587 10726
intro 10727
gen 10728
mp 6419 6420 10729
intro 10730
dne 10731
mp 37 3587 10732
intro 10733
gen 10734
mp 1769 8690 10735
intro 10736
dne 10737
mp 104 3587 10738
intro 10739
spec 9574 1 9575
mp 1765 10741 3587
mp 1869 10742 3587
subst 5592 1 0 10743 5703
subst 5552 0 1 10744 9578
mp 104 3587 10745
intro 10746
mp 8668 10740 10747
intro 10748
dne 10749
intro 10750
intro 10751
gen 10752
gen 10753
gen 10754
gen 10755
mp 1875 9935 10756
intro 10757
mp 1732 3587 3587
intro 10759
intro 10760
mp 1755 3587 10761
intro 10762
dne 10763
mp 1731 10764 3587
intro 10765
intro 10766
gen 10767
gen 10768
gen 10769
mp 1761 10758 10770
intro 10771
imp 1368 315
all 10773
imp 1726 10774
all 10775
imp 1341 315
all 10777
ind 1726
spec 1343 1 3587
mp 1341 10780 3587
subst 5592 1 51 10781 5703
spec 306 0 3587
subst 315 51 1 10782 10783
intro 10784
gen 10785
mp 10778 10779 10786
= 169 938
imp 10788 89
all 10789
imp 10790 89
imp 10791 286
all 10792
all 10793
* 1643 5
s 10795
= 736 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 112
= 17 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
imp 10809 89
imp 10794 10810
imp 10811 89
imp 10812 89
imp 247 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
= 5 374
imp 10822 89
imp 999 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10821 10828
spec 1412 5 3587
spec 10829 1 10830
mp 1368 10831 3587
subst 5527 5 1403 3587 5588
= 302 369
imp 10834 89
all 10835
imp 10836 89
= 302 632
imp 10838 89
all 10839
imp 10840 89
= 302 639
imp 10842 89
all 10843
imp 10844 89
imp 315 10845
imp 10841 10846
spec 322 168 3587
spec 10847 1 10848
spec 306 17 3587
mp 10837 10849 10850
imp 999 315
spec 10852 1 3587
mp 1402 10853 3587
mp 315 10851 10854
subst 315 1403 5 10833 10855
intro 10856
mp 1404 3587 3587
intro 10858
intro 10859
mp 1406 3587 10860
intro 10861
dne 10862
mp 1404 10857 10863
intro 10864
mp 1402 3587 3587
intro 10866
intro 10867
mp 1406 3587 10868
intro 10869
dne 10870
mp 1402 10865 10871
intro 10872
mp 1407 10873 3587
mp 311 3587 10874
intro 10875
gen 10876
mp 1409 10832 10877
intro 10878
dne 10879
intro 10880
gen 10881
intro 10882
gen 10883
mp 10776 10787 10884
mp 1727 10772 10885
intro 10886
imp 8834 8066
imp 8297 8078
imp 10889 89
imp 10890 89
imp 8011 10891
imp 10892 89
imp 10893 89
imp 8841 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 8840 10908
imp 10909 89
imp 10888 10910
imp 10911 89
= 2342 0
imp 8962 10913
* 59 2507
= 10915 17
imp 10916 89
imp 999 10917
imp 10918 89
imp 10919 89
imp 8934 10920
imp 10921 89
imp 10922 89
imp 8368 10923
imp 10924 89
imp 10925 89
imp 8968 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 8967 10940
imp 10941 89
imp 10914 10942
imp 10943 89
imp 9061 4717
* 59 2502
= 10946 17
imp 10947 89
imp 999 10948
imp 10949 89
imp 10950 89
imp 9033 10951
imp 10952 89
imp 10953 89
imp 8500 10954
imp 10955 89
imp 10956 89
imp 9067 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 9066 10971
imp 10972 89
imp 10945 10973
imp 10974 89
* 634 1
* 973 10976
* 10977 892
* 938 17
= 10978 10979
* 903 112
s 10981
+ 10982 1
= 10983 8574
imp 10984 89
all 10985
imp 10986 89
+ 8579 10981
= 17 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 10995 89
imp 8572 10996
imp 10997 89
imp 10998 89
imp 247 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
* 1043 127
s 11008
+ 11009 1
= 11010 1923
imp 11011 89
all 11012
imp 11013 89
+ 1928 11008
= 17 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11014 11020
imp 11021 89
imp 11022 89
imp 1920 11023
imp 11024 89
imp 11025 89
imp 247 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
* 1511 435
s 11035
+ 11036 1
= 11037 1589
imp 11038 89
all 11039
imp 11040 89
+ 1594 11035
= 17 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 89
imp 1586 11050
imp 11051 89
imp 11052 89
imp 247 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
+ 844 634
= 11062 938
+ 938 844
= 11064 903
* 1476 583
s 11066
+ 11067 1
= 11068 1660
imp 11069 89
all 11070
imp 11071 89
+ 1665 11066
= 17 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 1657 11081
imp 11082 89
imp 11083 89
imp 247 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
= 736 1923
imp 11093 89
all 11094
imp 11095 89
+ 1928 112
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 89
imp 1920 11105
imp 11106 89
imp 11107 89
imp 247 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
* 10979 1
* 11117 1686
= 11118 10981
= 9160 903
imp 11120 89
all 11121
imp 11122 89
= 1686 0
imp 11123 11124
= 2178 1043
imp 11126 89
all 11127
imp 11128 89
+ 1476 112
= 11130 1157
= 633 8475
imp 11132 89
all 11133
imp 11134 89
+ 8480 127
= 17 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11135 11141
imp 11142 89
imp 11143 89
imp 8472 11144
imp 11145 89
imp 11146 89
imp 247 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
* 59 2808
= 11156 17
imp 11157 89
imp 999 11158
imp 11159 89
imp 11160 89
imp 11155 11161
imp 11162 89
imp 11163 89
imp 9205 11164
imp 11165 89
imp 11166 89
imp 11131 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11129 11181
imp 11182 89
imp 11125 11183
imp 11184 89
imp 11119 11185
imp 11116 11186
imp 11061 11187
imp 11092 11188
imp 11065 11189
+ 903 938
= 11191 1043
* 1157 590
s 11193
+ 11194 1
= 11195 7986
imp 11196 89
all 11197
imp 11198 89
+ 7991 11193
= 17 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11199 11205
imp 11206 89
imp 11207 89
imp 7983 11208
imp 11209 89
imp 11210 89
imp 247 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
= 736 1589
imp 11220 89
all 11221
imp 11222 89
+ 1594 112
= 17 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11231 89
imp 1586 11232
imp 11233 89
imp 11234 89
imp 247 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
= 8073 11008
+ 1587 1
= 11245 1043
imp 11246 89
all 11247
imp 11248 89
= 2570 0
imp 11249 11250
= 6424 1511
imp 11252 89
all 11253
imp 11254 89
+ 1157 112
= 11256 1120
= 169 3400
imp 11258 89
all 11259
imp 11260 89
imp 11261 286
all 11262
all 11263
s 3080
* 11265 5
s 11266
= 902 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 435
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11264 11281
imp 11282 89
imp 11283 89
imp 247 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
= 633 9180
imp 11293 89
all 11294
imp 11295 89
+ 9185 127
= 17 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11296 11302
imp 11303 89
imp 11304 89
imp 9177 11305
imp 11306 89
imp 11307 89
imp 247 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
* 59 3818
= 11317 17
imp 11318 89
imp 999 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
imp 11324 89
imp 11292 11325
imp 11326 89
imp 11327 89
imp 11257 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11255 11342
imp 11343 89
imp 11251 11344
imp 11345 89
imp 11244 11346
imp 11243 11347
imp 8297 11348
imp 11219 11349
imp 11192 11350
all 11351
+ 1043 903
= 11353 1511
= 736 1660
imp 11355 89
all 11356
imp 11357 89
+ 1665 112
= 17 11359
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 11358 11364
imp 11365 89
imp 11366 89
imp 1657 11367
imp 11368 89
imp 11369 89
imp 247 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
+ 1658 1
= 11379 1511
imp 11380 89
all 11381
imp 11382 89
= 2507 0
imp 11383 11384
= 6554 1476
imp 11386 89
all 11387
imp 11388 89
+ 1120 112
= 11390 2199
= 169 6821
imp 11392 89
all 11393
imp 11394 89
imp 11395 286
all 11396
all 11397
s 3253
* 11399 5
s 11400
= 902 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 435
= 17 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
imp 11414 89
imp 11398 11415
imp 11416 89
imp 11417 89
imp 247 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
= 633 11267
imp 11427 89
all 11428
imp 11429 89
+ 11272 127
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11430 11436
imp 11437 89
imp 11438 89
imp 11264 11439
imp 11440 89
imp 11441 89
imp 247 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
* 59 3954
= 11451 17
imp 11452 89
imp 999 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 89
imp 11426 11459
imp 11460 89
imp 11461 89
imp 11391 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11389 11476
imp 11477 89
imp 11385 11478
imp 11479 89
imp 10916 11480
imp 11378 11481
imp 8934 11482
imp 8368 11483
imp 11354 11484
all 11485
all 11486
+ 7984 1
= 11488 1476
imp 11489 89
all 11490
imp 11491 89
= 2502 0
imp 11492 11493
= 6643 1157
imp 11495 89
all 11496
imp 11497 89
+ 2199 112
= 11499 2926
= 169 6900
imp 11501 89
all 11502
imp 11503 89
imp 11504 286
all 11505
all 11506
s 3400
* 11508 5
s 11509
= 902 11510
imp 11511 89
all 11512
imp 11513 89
* 1 11510
+ 11515 435
= 17 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 11514 11521
imp 11522 89
imp 11523 89
imp 11507 11524
imp 11525 89
imp 11526 89
imp 247 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
= 633 11401
imp 11536 89
all 11537
imp 11538 89
+ 11406 127
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
imp 11547 89
imp 11398 11548
imp 11549 89
imp 11550 89
imp 247 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
* 59 4112
= 11560 17
imp 11561 89
imp 999 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 89
imp 11535 11568
imp 11569 89
imp 11570 89
imp 11500 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11498 11585
imp 11586 89
imp 11494 11587
imp 11588 89
imp 10947 11589
imp 999 11590
imp 9033 11591
imp 8500 11592
imp 9067 11593
all 11594
all 11595
all 11596
+ 8341 1
= 11598 1157
imp 11599 89
all 11600
imp 11601 89
imp 11602 1102
= 6736 1120
imp 11604 89
all 11605
imp 11606 89
+ 2926 112
= 11608 3080
= 169 10399
imp 11610 89
all 11611
imp 11612 89
imp 11613 286
all 11614
all 11615
s 6821
* 11617 5
s 11618
= 902 11619
imp 11620 89
all 11621
imp 11622 89
* 1 11619
+ 11624 435
= 17 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 11623 11630
imp 11631 89
imp 11632 89
imp 11616 11633
imp 11634 89
imp 11635 89
imp 247 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
= 633 11510
imp 11645 89
all 11646
imp 11647 89
+ 11515 127
= 17 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
imp 11656 89
imp 11507 11657
imp 11658 89
imp 11659 89
imp 247 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 1190
imp 11669 89
imp 11670 89
imp 11644 11671
imp 11672 89
imp 11673 89
imp 11609 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11607 11688
imp 11689 89
imp 11603 11690
imp 11691 89
imp 1096 11692
imp 999 11693
imp 11155 11694
imp 9205 11695
imp 11131 11696
all 11697
all 11698
all 11699
all 11700
= 1033 1120
+ 8473 1
= 11703 583
imp 11704 89
all 11705
imp 11706 89
imp 11707 1102
= 1104 2199
imp 11709 89
all 11710
imp 11711 89
= 1109 3253
s 6892
= 169 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 286
all 11719
all 11720
s 6900
* 11722 5
s 11723
= 902 11724
imp 11725 89
all 11726
imp 11727 89
* 1 11724
+ 11729 435
= 17 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11728 11735
imp 11736 89
imp 11737 89
imp 11721 11738
imp 11739 89
imp 11740 89
imp 247 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 1193
imp 11750 89
imp 11751 89
imp 11713 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11712 11766
imp 11767 89
imp 11708 11768
imp 11769 89
imp 1096 11770
imp 999 11771
imp 1094 11772
imp 11292 11773
imp 11702 11774
all 11775
all 11776
all 11777
all 11778
all 11779
spec 1225 938 3587
spec 11780 844 11781
spec 11701 892 11782
spec 11597 634 11783
spec 11487 10979 11784
spec 11352 973 11785
spec 11190 10976 11786
= 11064 1
+ 844 435
s 11789
+ 938 583
s 11791
= 11792 193
refl 11790
law 11794
subst 11793 11789 590 3587 11795
+ 51 3711
= 1 11792
= 11792 1
+ 3711 51
+ 51 3702
+ 11801 51
= 11802 1
+ 3693 51
+ 51 11804
+ 3702 51
+ 51 11806
= 11807 302
= 11806 1
+ 51 583
+ 435 11810
+ 583 302
+ 51 1104
= 11812 11813
+ 590 8
+ 5 2184
= 11815 11816
all 11817
spec 34 435 3587
spec 11818 51 11819
spec 11814 583 11820
+ 435 4784
+ 583 2779
= 11823 1104
+ 1 590
= 2184 11825
spec 15 583 3587
spec 11826 51 11827
refl 11822
law 11829
subst 11824 4784 11810 11828 11830
+ 3702 1
+ 583 2184
= 11832 11833
+ 590 5
+ 11835 1
= 11836 11815
all 11837
spec 23 435 3587
spec 11838 583 11839
spec 11834 51 11840
subst 11809 11822 11811 11831 11841
subst 11809 11811 3711 11821 11842
refl 11805
law 11844
subst 11808 11804 3711 11843 11845
+ 11801 1
+ 51 11832
= 11847 11848
spec 3779 3693 3780
spec 11849 51 11850
subst 11803 11805 11797 11846 11851
s 3711
= 1 11802
+ 3711 0
s 11855
+ 11801 0
s 11857
= 11858 193
add0 3711
law 11860
refl 11856
law 11862
subst 11859 11855 3711 11861 11863
addS 3711 0
law 11865
subst 11803 11856 11853 11864 11866
refl 11800
law 11868
subst 11854 11800 11853 11867 11869
= 11791 1
+ 11810 435
+ 51 590
+ 11873 583
= 11874 1
+ 51 2570
+ 51 2507
= 11877 302
spec 11826 435 11827
refl 11876
law 11880
subst 11878 2570 3693 11879 11881
+ 11873 1
+ 51 2184
= 11883 11884
spec 3779 583 3780
spec 11885 435 11886
subst 11875 11876 3711 11882 11887
= 11791 3759
= 938 1
= 1 2779
= 2779 1
+ 583 0
s 11893
+ 590 0
s 11895
= 11896 193
add0 583
law 11898
refl 11894
law 11900
subst 11897 11893 583 11899 11901
addS 583 0
law 11903
subst 11892 11894 844 11902 11904
refl 4784
law 11906
subst 11891 4784 844 11905 11907
subst 11890 4784 11810 11828 11908
refl 11789
law 11910
subst 11889 844 11810 11909 11911
subst 11871 11872 3711 11888 11912
subst 11793 11789 3711 11913 11795
subst 11799 11853 11800 11870 11914
subst 11799 11800 11797 11852 11915
subst 11798 11790 11797 11916 11795
+ 11810 3762
+ 11873 11810
= 11919 1
+ 583 3762
+ 51 11921
+ 590 11810
+ 51 11923
= 11924 302
= 11923 1
+ 590 302
= 11927 11884
+ 761 8
+ 5 3734
= 11929 11930
all 11931
spec 34 583 3587
spec 11932 51 11933
spec 11928 435 11934
subst 11926 11876 3711 11882 11935
refl 11922
law 11937
subst 11925 11921 3711 11936 11938
spec 11885 3762 11886
subst 11920 11922 11797 11939 11940
+ 11810 634
+ 11873 844
= 11943 11883
= 844 1
= 1104 3759
spec 15 435 3587
spec 11946 51 11947
= 1 4784
= 4784 1
+ 435 0
s 11951
= 11894 193
add0 435
law 11954
refl 11952
law 11956
subst 11953 11951 435 11955 11957
addS 435 0
law 11959
subst 11950 11952 634 11958 11960
refl 3628
law 11962
subst 11949 3628 634 11961 11963
subst 11945 3628 3762 11948 11964
refl 11942
law 11966
subst 11944 634 3762 11965 11967
+ 1 844
= 11064 11969
refl 11062
law 11971
subst 11970 844 11810 11909 11972
subst 11788 11942 11918 11968 11973
subst 11788 11918 11797 11941 11974
subst 11788 11797 11790 11917 11975
subst 11788 11790 938 11796 11976
mp 11063 11787 11977
* 1476 112
s 11979
+ 11980 1
= 11981 1660
imp 11982 89
all 11983
imp 11984 89
+ 1665 11979
= 17 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11985 11991
imp 11992 89
imp 11993 89
imp 1657 11994
imp 11995 89
imp 11996 89
imp 247 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 6726 12005
spec 884 590 3587
spec 12006 17 12007
mp 1796 12008 3587
mp 11061 11978 12009
* 1511 112
s 12011
+ 12012 1
= 12013 1589
imp 12014 89
all 12015
imp 12016 89
+ 1594 12011
= 17 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 12017 12023
imp 12024 89
imp 12025 89
imp 1586 12026
imp 12027 89
imp 12028 89
imp 247 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 5578 12037
spec 884 583 3587
spec 12038 5 12039
mp 1820 12040 3587
mp 11034 12010 12041
* 1043 112
s 12043
+ 12044 1
= 12045 1923
imp 12046 89
all 12047
imp 12048 89
+ 1928 12043
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 1920 12058
imp 12059 89
imp 12060 89
imp 247 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 5551 12069
spec 884 435 3587
spec 12070 1 12071
mp 2311 12072 3587
mp 11007 12042 12073
* 10979 973
* 12075 1686
= 12076 1
* 5 10976
* 12078 127
* 844 12079
* 973 1
* 12081 112
* 634 12082
+ 12080 12083
* 17 973
* 12085 435
* 938 12086
* 10979 5
* 12088 127
* 844 12089
+ 12087 12090
= 12091 1
* 844 17
* 634 17
+ 12093 12094
* 938 112
* 844 112
+ 12096 12097
* 193 112
= 12098 12099
= 1 761
= 1 11791
subst 12102 11789 590 3587 11911
refl 590
law 12104
subst 12101 590 11789 12103 12105
= 12098 1
+ 6986 10043
+ 17 12108
+ 17 12109
* 11790 17
* 11792 112
= 1 12112
= 12112 1
* 11797 17
+ 51 11801
* 12116 112
= 12117 1
* 51 17
* 3711 17
+ 12119 12120
* 51 112
* 11801 112
+ 12122 12123
= 12124 1
+ 17 12120
+ 112 12123
= 12127 113
= 12123 1
* 3693 17
+ 12119 12130
* 3702 112
+ 12122 12132
= 12133 1
+ 17 12130
+ 112 12132
= 12136 113
= 12132 1
+ 7305 10049
+ 10032 10658
= 12140 1
+ 6986 10049
* 112 583
+ 12143 10658
+ 12143 1
= 12144 12145
refl 12142
law 12147
subst 12146 10049 10043 10663 12148
+ 1 10658
= 12140 12150
refl 12139
law 12152
subst 12151 7305 6986 10038 12153
subst 12141 12142 12108 12149 12154
* 3702 1
+ 10015 10014
= 12156 12157
* 11835 1
+ 10014 59
= 12159 12160
all 12161
spec 80 435 3587
spec 12162 583 12163
spec 12158 17 12164
subst 12138 12139 12108 12155 12165
refl 12135
law 12167
subst 12137 12130 12108 12166 12168
+ 1 12132
= 12133 12170
spec 56 17 3587
refl 12131
law 12173
subst 12171 12119 17 12172 12174
subst 12134 12135 12109 12169 12175
* 11801 1
+ 55 12156
= 12177 12178
* 3696 1
+ 55 59
= 12180 12181
all 12182
spec 80 51 3587
spec 12183 3693 12184
spec 12179 17 12185
subst 12129 12131 12109 12176 12186
refl 12126
law 12188
subst 12128 12120 12109 12187 12189
+ 1 12123
= 12124 12191
refl 12121
law 12193
subst 12192 12119 17 12172 12194
subst 12125 12126 12110 12190 12195
* 12116 1
+ 55 12177
= 12197 12198
spec 12183 3711 12184
spec 12199 17 12200
subst 12118 12121 12110 12196 12201
= 12112 10051
refl 12111
law 12204
subst 12203 11790 11797 11916 12205
subst 12114 12115 12110 12202 12206
subst 12113 12111 12110 12207 12205
+ 17 10043
+ 17 6986
+ 12209 12210
* 112 590
+ 112 12212
+ 112 12143
+ 12213 12214
= 12215 1
+ 10043 12210
+ 17 12217
+ 12212 12214
+ 112 12219
= 12220 113
= 12219 1
+ 10043 6986
+ 17 12223
+ 12212 12143
+ 112 12225
= 12226 113
+ 12212 1
+ 1 12212
= 12228 12229
spec 15 10043 3587
spec 12230 6986 12231
refl 12224
law 12233
subst 12227 12223 12108 12232 12234
+ 12212 113
+ 112 12228
= 12236 12237
* 127 761
+ 12239 8
+ 12239 1
+ 5 12241
= 12240 12242
all 12243
spec 34 10043 3587
spec 12244 17 12245
spec 12238 6986 12246
subst 12222 12224 12109 12235 12247
refl 12218
law 12249
subst 12221 12217 12109 12248 12250
+ 12213 1
= 12252 12237
+ 127 5
+ 12254 1
+ 127 8
= 12255 12256
all 12257
spec 23 17 3587
spec 12258 10043 12259
spec 12253 12210 12260
subst 12216 12218 12110 12251 12261
+ 12209 12094
+ 12213 12097
= 12264 12252
= 12097 1
* 3762 17
* 11810 112
= 12268 1
+ 12119 7305
+ 12122 10032
= 12271 1
+ 17 7305
+ 112 10032
= 12274 113
refl 12273
law 12276
subst 12275 7305 6986 10038 12277
+ 1 10032
= 12271 12279
refl 12270
law 12281
subst 12280 12119 17 12172 12282
subst 12272 12273 12210 12278 12283
* 11810 1
+ 55 10015
= 12285 12286
spec 12183 435 12184
spec 12287 17 12288
subst 12269 12270 12210 12284 12289
= 12097 10051
refl 12094
law 12292
subst 12291 634 3762 11965 12293
subst 12266 12267 12210 12290 12294
refl 12263
law 12296
subst 12265 12094 12210 12295 12297
+ 1 12097
= 12098 12299
= 12096 1
* 11810 17
* 11873 112
= 12303 1
+ 12119 10049
+ 12122 10658
= 12306 1
+ 17 10049
+ 112 10658
= 12309 113
refl 12308
law 12311
subst 12310 10049 10043 10663 12312
= 12306 12150
refl 12305
law 12315
subst 12314 12119 17 12172 12316
subst 12307 12308 12209 12313 12317
* 11873 1
+ 55 10014
= 12319 12320
spec 12183 583 12184
spec 12321 17 12322
subst 12304 12305 12209 12318 12323
= 12096 10051
refl 12093
law 12326
subst 12325 844 11810 11909 12327
subst 12301 12302 12209 12324 12328
refl 12095
law 12330
subst 12300 12093 12209 12329 12331
subst 12107 12263 12211 12298 12332
subst 12107 12211 12110 12262 12333
subst 12107 12110 12111 12208 12334
subst 12100 11789 590 12106 12335
* 938 1
+ 12337 12090
= 12338 12098
= 1 12086
+ 583 634
= 12341 590
imp 2182 1102
imp 2226 9832
imp 12344 89
imp 12345 89
imp 2190 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 2188 12360
imp 12361 89
imp 12343 12362
imp 12363 89
+ 590 844
= 12365 761
* 70 435
= 12367 112
imp 11116 12368
imp 1796 12369
imp 6546 12370
imp 12366 12371
imp 10126 12372
+ 761 938
= 12374 794
= 2426 127
imp 11243 12376
imp 2619 12377
imp 6634 12378
imp 12375 12379
imp 10157 12380
all 12381
+ 794 903
= 12383 894
imp 11378 5595
imp 1184 12385
imp 1147 12386
imp 12384 12387
imp 10197 12388
all 12389
all 12390
imp 999 1186
imp 2250 12392
imp 2226 12393
imp 2190 12394
imp 10262 12395
all 12396
all 12397
all 12398
spec 6880 127 6959
spec 12399 634 12400
spec 12391 17 12401
spec 12382 5 12402
spec 12373 10976 12403
mp 12364 12404 3587
= 12365 1
subst 12102 11789 3711 11913 11911
= 12365 2184
refl 12341
law 12409
subst 12408 634 3762 11965 12410
subst 12406 11921 3711 11936 12411
subst 12406 3711 11789 12407 12412
subst 12406 11789 590 3587 12413
mp 12342 12405 12414
mp 1796 12415 3587
mp 1820 12416 3587
mp 11007 12417 12073
refl 12079
law 12419
subst 12340 12079 17 12418 12420
* 844 1
+ 12096 12422
= 12423 12098
= 1 12089
= 11789 590
imp 9002 2149
imp 9033 5599
imp 12428 89
imp 12429 89
imp 2226 12430
imp 12431 89
imp 12432 89
imp 9009 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 9007 12447
imp 12448 89
imp 12427 12449
imp 12450 89
= 6424 903
imp 12452 89
all 12453
imp 12454 89
imp 12455 1102
= 2178 794
imp 12457 89
all 12458
imp 12459 89
= 11130 1156
imp 11155 1190
imp 12462 89
imp 12463 89
imp 6458 12464
imp 12465 89
imp 12466 89
imp 12461 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12460 12481
imp 12482 89
imp 12456 12483
imp 12484 89
= 11791 761
* 11117 127
= 12487 112
imp 5551 12488
imp 11061 12489
imp 6546 12490
imp 12486 12491
imp 12485 12492
= 6554 1043
imp 12494 89
all 12495
imp 12496 89
imp 12497 3914
= 6424 894
imp 12499 89
all 12500
imp 12501 89
= 11256 1119
imp 11316 10102
imp 12504 89
imp 12505 89
imp 6588 12506
imp 12507 89
imp 12508 89
imp 12503 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12502 12523
imp 12524 89
imp 12498 12525
imp 12526 89
+ 903 590
= 12528 794
= 1539 127
imp 5578 12530
imp 8297 12531
imp 6634 12532
imp 12529 12533
imp 12527 12534
all 12535
= 6643 1511
imp 12537 89
all 12538
imp 12539 89
imp 12540 4071
= 6554 1035
imp 12542 89
all 12543
imp 12544 89
= 11390 1148
imp 11450 10133
imp 12547 89
imp 12548 89
imp 6677 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12545 12566
imp 12567 89
imp 12541 12568
imp 12569 89
+ 1043 761
= 12571 894
imp 6726 2427
imp 8934 12573
imp 1147 12574
imp 12572 12575
imp 12570 12576
all 12577
all 12578
= 6736 1476
imp 12580 89
all 12581
imp 12582 89
imp 12583 4257
= 6643 1156
imp 12585 89
all 12586
imp 12587 89
= 11499 1111
imp 11559 10173
imp 12590 89
imp 12591 89
imp 6770 12592
imp 12593 89
imp 12594 89
imp 12589 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12588 12609
imp 12610 89
imp 12584 12611
imp 12612 89
imp 999 5595
imp 9033 12614
imp 2226 12615
imp 9009 12616
imp 12613 12617
all 12618
all 12619
all 12620
= 6802 1157
imp 12622 89
all 12623
imp 12624 89
imp 12625 1102
= 6736 1119
imp 12627 89
all 12628
imp 12629 89
= 11608 2191
imp 6848 11671
imp 12632 89
imp 12633 89
imp 12631 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12630 12648
imp 12649 89
imp 12626 12650
imp 12651 89
imp 11155 1443
imp 6458 12653
imp 12461 12654
imp 12652 12655
all 12656
all 12657
all 12658
all 12659
spec 6957 844 6958
spec 12660 112 12661
spec 12621 435 12662
spec 12579 17 12663
spec 12536 973 12664
spec 12493 1 12665
mp 12451 12666 3587
mp 12426 12667 3587
mp 1796 12668 3587
mp 11034 12669 12041
mp 2311 12670 3587
refl 12082
law 12672
subst 12425 12082 17 12671 12673
subst 12424 17 12082 12674 12331
subst 12339 17 12079 12421 12675
subst 12092 12095 10979 12336 12676
* 5 112
* 1 12678
* 112 435
* 5 12680
* 1 12681
* 435 583
* 112 12683
* 5 12684
* 1 12685
* 5 12143
* 1 12687
* 127 435
* 5 12689
* 1 12690
* 127 12683
* 5 12692
* 1 12693
* 127 583
* 5 12695
* 1 12696
+ 12694 12697
+ 12691 12698
+ 7245 12699
+ 12688 12700
+ 12686 12701
+ 12682 12702
+ 12679 12703
= 1 12091
+ 12686 12688
+ 12682 12706
+ 12679 12707
+ 12700 12708
* 17 12683
* 5 12710
* 583 590
* 435 12712
* 17 12713
* 5 12714
* 435 590
* 17 12716
* 5 12717
+ 12715 12718
+ 12711 12719
+ 10025 12720
* 17 127
* 5 12722
* 17 12695
* 5 12724
* 127 12712
* 17 12726
* 5 12727
* 127 590
* 17 12729
* 5 12730
+ 12728 12731
+ 12725 12732
+ 12723 12733
+ 12721 12734
= 12735 1
+ 12688 12699
+ 12686 12737
+ 12682 12738
+ 12679 12739
+ 7245 12740
+ 12731 12720
+ 12728 12742
+ 12725 12743
+ 12723 12744
+ 10025 12745
= 12746 1
+ 7245 12739
+ 12679 12748
+ 10025 12744
+ 12723 12750
+ 12723 1
= 12751 12752
= 12750 1
+ 7245 12738
+ 12682 12755
+ 10025 12743
+ 12725 12757
+ 12725 1
= 12758 12759
= 12757 1
+ 7245 12737
+ 12686 12762
+ 10025 12742
+ 12728 12764
+ 12728 1
= 12765 12766
+ 12731 1
+ 10025 12768
+ 10025 1
+ 12731 12770
= 12769 12771
* 17 12143
+ 12773 8
+ 12773 1
+ 5 12775
= 12774 12776
all 12777
spec 34 7245 3587
spec 12778 12688 12779
spec 12772 12699 12780
refl 12763
law 12782
subst 12767 12762 12701 12781 12783
+ 10025 12766
+ 12728 12770
= 12785 12786
spec 12778 12686 12779
spec 12787 12737 12788
subst 12761 12763 12702 12784 12789
refl 12756
law 12791
subst 12760 12755 12702 12790 12792
+ 10025 12759
+ 12725 12770
= 12794 12795
spec 12778 12682 12779
spec 12796 12738 12797
subst 12754 12756 12703 12793 12798
refl 12749
law 12800
subst 12753 12748 12703 12799 12801
+ 10025 12752
+ 12723 12770
= 12803 12804
spec 12778 12679 12779
spec 12805 12739 12806
subst 12747 12749 12704 12802 12807
+ 12699 12708
+ 7245 12809
+ 12720 12734
+ 10025 12811
= 12812 12770
= 12811 1
+ 12688 12698
+ 12686 12815
+ 12682 12816
+ 12679 12817
+ 12691 12818
+ 12731 12719
+ 12728 12820
+ 12725 12821
+ 12723 12822
+ 12711 12823
= 12824 1
+ 12691 12817
+ 12679 12826
+ 12711 12822
+ 12723 12828
= 12829 12752
= 12828 1
+ 12691 12816
+ 12682 12832
+ 12711 12821
+ 12725 12834
= 12835 12759
= 12834 1
+ 12691 12815
+ 12686 12838
+ 12711 12820
+ 12728 12840
= 12841 12766
+ 12711 12768
+ 12711 1
+ 12731 12844
= 12843 12845
* 112 12712
* 17 12847
+ 12848 8
+ 12848 1
+ 5 12850
= 12849 12851
all 12852
spec 34 12691 3587
spec 12853 12688 12854
spec 12846 12698 12855
refl 12839
law 12857
subst 12842 12838 12737 12856 12858
+ 12711 12766
+ 12728 12844
= 12860 12861
spec 12853 12686 12854
spec 12862 12815 12863
subst 12837 12839 12738 12859 12864
refl 12833
law 12866
subst 12836 12832 12738 12865 12867
+ 12711 12759
+ 12725 12844
= 12869 12870
spec 12853 12682 12854
spec 12871 12816 12872
subst 12831 12833 12739 12868 12873
refl 12827
law 12875
subst 12830 12826 12739 12874 12876
+ 12711 12752
+ 12723 12844
= 12878 12879
spec 12853 12679 12854
spec 12880 12817 12881
subst 12825 12827 12740 12877 12882
+ 12698 12708
+ 12691 12884
+ 12719 12734
+ 12711 12886
= 12887 12844
= 12886 1
+ 12688 12697
+ 12686 12890
+ 12682 12891
+ 12679 12892
+ 12694 12893
+ 12731 12718
+ 12728 12895
+ 12725 12896
+ 12723 12897
+ 12715 12898
= 12899 1
+ 12694 12892
+ 12679 12901
+ 12715 12897
+ 12723 12903
= 12904 12752
= 12903 1
+ 12694 12891
+ 12682 12907
+ 12715 12896
+ 12725 12909
= 12910 12759
= 12909 1
+ 12694 12890
+ 12686 12913
+ 12715 12895
+ 12728 12915
= 12916 12766
+ 12715 12768
+ 12715 1
+ 12731 12919
= 12918 12920
* 590 761
* 583 12922
* 112 12923
* 17 12924
+ 12925 8
+ 12925 1
+ 5 12927
= 12926 12928
all 12929
spec 34 12694 3587
spec 12930 12688 12931
spec 12921 12697 12932
refl 12914
law 12934
subst 12917 12913 12815 12933 12935
+ 12715 12766
+ 12728 12919
= 12937 12938
spec 12930 12686 12931
spec 12939 12890 12940
subst 12912 12914 12816 12936 12941
refl 12908
law 12943
subst 12911 12907 12816 12942 12944
+ 12715 12759
+ 12725 12919
= 12946 12947
spec 12930 12682 12931
spec 12948 12891 12949
subst 12906 12908 12817 12945 12950
refl 12902
law 12952
subst 12905 12901 12817 12951 12953
+ 12715 12752
+ 12723 12919
= 12955 12956
spec 12930 12679 12931
spec 12957 12892 12958
subst 12900 12902 12818 12954 12959
+ 12697 12708
+ 12694 12961
+ 12718 12734
+ 12715 12963
= 12964 12919
= 12963 1
+ 12697 12707
+ 12679 12967
+ 12718 12733
+ 12723 12969
= 12970 12752
= 12969 1
+ 12697 12706
+ 12682 12973
+ 12718 12732
+ 12725 12975
= 12976 12759
= 12975 1
+ 12697 12688
+ 12686 12979
+ 12718 12731
+ 12728 12981
= 12982 12766
+ 12718 1
+ 1 12718
= 12984 12985
spec 15 12697 3587
spec 12986 12688 12987
refl 12980
law 12989
subst 12983 12979 12890 12988 12990
+ 12718 12766
+ 12728 12984
= 12992 12993
* 583 761
* 112 12995
* 17 12996
+ 12997 8
+ 12997 1
+ 5 12999
= 12998 13000
all 13001
spec 34 12697 3587
spec 13002 12686 13003
spec 12994 12688 13004
subst 12978 12980 12891 12991 13005
refl 12974
law 13007
subst 12977 12973 12891 13006 13008
+ 12718 12759
+ 12725 12984
= 13010 13011
spec 13002 12682 13003
spec 13012 12706 13013
subst 12972 12974 12892 13009 13014
refl 12968
law 13016
subst 12971 12967 12892 13015 13017
+ 12718 12752
+ 12723 12984
= 13019 13020
spec 13002 12679 13003
spec 13021 12707 13022
subst 12966 12968 12893 13018 13023
refl 12962
law 13025
subst 12965 12961 12893 13024 13026
+ 12719 1
+ 12715 12984
= 13028 13029
+ 12925 5
+ 13031 1
= 13032 12926
all 13033
spec 23 12694 3587
spec 13034 12697 13035
spec 13030 12708 13036
subst 12889 12962 12894 13027 13037
subst 12889 12894 12818 12960 13038
refl 12885
law 13040
subst 12888 12884 12818 13039 13041
+ 12720 1
+ 12711 13028
= 13043 13044
+ 12848 5
+ 13046 1
= 13047 12849
all 13048
spec 23 12691 3587
spec 13049 12698 13050
spec 13045 12708 13051
subst 12814 12885 12819 13042 13052
subst 12814 12819 12740 12883 13053
refl 12810
law 13055
subst 12813 12809 12740 13054 13056
+ 12721 1
+ 10025 13043
= 13058 13059
+ 12773 5
+ 13061 1
= 13062 12774
all 13063
spec 23 7245 3587
spec 13064 12699 13065
spec 13060 12708 13066
subst 12736 12810 12741 13057 13067
subst 12736 12741 12704 12808 13068
+ 12700 12083
+ 12721 12090
= 13071 13058
= 12090 1
+ 12679 12688
* 3762 13074
+ 12723 12731
* 11810 13076
= 13077 1
+ 12682 12686
+ 13074 13079
+ 12725 12728
+ 13076 13081
= 13082 1
+ 12688 13079
+ 12679 13084
+ 12731 13081
+ 12723 13086
= 13087 12752
= 13086 1
+ 12688 12686
+ 12682 13090
+ 12731 12728
+ 12725 13092
= 13093 12759
+ 1 12731
= 12768 13095
spec 15 12688 3587
spec 13096 12686 13097
refl 13091
law 13099
subst 13094 13090 12706 13098 13100
+ 12731 12759
+ 12725 12768
= 13102 13103
* 435 761
* 112 13105
* 17 13106
+ 13107 8
+ 13107 1
+ 5 13109
= 13108 13110
all 13111
spec 34 12688 3587
spec 13112 12682 13113
spec 13104 12686 13114
subst 13089 13091 12707 13101 13115
refl 13085
law 13117
subst 13088 13084 12707 13116 13118
+ 13076 1
+ 12723 12768
= 13120 13121
* 17 12680
+ 13123 5
+ 13124 1
+ 13123 8
= 13125 13126
all 13127
spec 23 12679 3587
spec 13128 12688 13129
spec 13122 13079 13130
subst 13083 13085 12708 13119 13131
* 51 13074
* 435 13074
+ 13133 13134
* 51 13076
* 583 13076
+ 13136 13137
= 13138 1
+ 13074 13134
+ 13076 13137
= 13141 13120
= 13137 1
* 435 12679
* 435 12688
+ 13144 13145
* 583 12723
* 583 12731
+ 13147 13148
= 13149 1
+ 12682 13145
+ 12725 13148
= 13152 12759
= 13148 1
* 435 12687
* 1 13155
* 583 12730
* 5 13157
= 13158 59
= 13157 1
* 435 12143
* 5 13161
* 583 12729
* 17 13163
= 13164 70
= 13163 1
* 12680 583
* 12695 1
* 127 10015
= 13168 13169
all 7327
spec 86 112 3587
spec 13171 435 13172
spec 13170 583 13173
* 435 112
* 13175 583
* 583 127
* 13177 590
= 13178 10647
spec 10036 112 10037
refl 13176
law 13181
subst 13179 13175 12680 13180 13182
= 1 13178
* 13177 1
* 583 5590
= 13185 13186
spec 10065 112 10066
spec 13187 583 13188
subst 13184 13176 13161 13189 13182
subst 13166 13176 13167 13183 13190
subst 13166 13167 12684 13174 13191
refl 13162
law 13193
subst 13165 13161 12684 13192 13194
* 7250 12143
spec 10046 12143 10047
* 3358 12143
* 10049 12729
* 1 12729
= 13199 13200
refl 13198
law 13202
subst 13201 3358 7250 10053 13203
= 1 13199
spec 10060 12143 10067
subst 13205 13198 13155 13206 13203
subst 13160 13198 13196 13204 13207
subst 13160 13196 13162 13197 13208
subst 13160 13162 12685 13195 13209
refl 13156
law 13211
subst 13159 13155 12685 13210 13212
* 7262 12687
* 10667 1
* 5 10015
= 13215 13216
spec 85 435 7258
spec 13217 12687 13218
* 6985 12687
* 7328 12730
* 1 12730
= 13221 13222
spec 10036 1 10037
refl 13220
law 13225
subst 13223 6985 7262 13224 13226
= 1 13221
spec 10065 1 10066
spec 7331 12687 13229
subst 13228 13220 13145 13230 13226
subst 13154 13220 13214 13227 13231
subst 13154 13214 13156 13219 13232
subst 13154 13156 12686 13213 13233
refl 13151
law 13235
subst 13153 13145 12686 13234 13236
+ 1 13148
= 13149 13238
= 13147 1
* 435 12678
* 1 13241
* 583 12722
* 5 13243
= 13244 59
= 13243 1
* 5 13175
* 17 13177
= 13248 70
refl 13247
law 13250
subst 13249 13175 12680 13180 13251
* 7250 112
spec 10046 112 10047
* 3358 112
* 10049 127
= 13256 7248
refl 13255
law 13258
subst 13257 3358 7250 10053 13259
= 1 13256
spec 10060 112 10067
subst 13261 13255 13241 13262 13259
subst 13246 13255 13253 13260 13263
subst 13246 13253 13247 13254 13264
subst 13246 13247 12681 13252 13265
refl 13242
law 13267
subst 13245 13241 12681 13266 13268
* 7262 12678
spec 13217 12678 13218
* 6985 12678
* 7328 12722
* 1 12722
= 13273 13274
refl 13272
law 13276
subst 13275 6985 7262 13224 13277
= 1 13273
spec 7331 12678 13229
subst 13279 13272 13144 13280 13277
subst 13240 13272 13270 13278 13281
subst 13240 13270 13242 13271 13282
subst 13240 13242 12682 13269 13283
refl 13146
law 13285
subst 13239 13144 12682 13284 13286
subst 13150 13151 13079 13237 13287
* 583 12752
+ 13147 10015
= 13289 13290
* 590 8
+ 10061 10014
= 13292 13293
all 13294
spec 74 435 3587
spec 13295 12679 13296
spec 13291 12688 13297
subst 13143 13146 13079 13288 13298
refl 13140
law 13300
subst 13142 13134 13079 13299 13301
+ 1 13137
= 13138 13303
= 13136 1
* 51 12679
* 51 12688
+ 13306 13307
* 51 12723
* 51 12731
+ 13309 13310
= 13311 1
+ 12679 13307
+ 12723 13310
= 13314 12752
spec 56 12688 3587
refl 13313
law 13317
subst 13315 13307 12688 13316 13318
+ 1 13310
= 13311 13320
spec 56 12679 3587
refl 13308
law 13323
subst 13321 13306 12679 13322 13324
subst 13312 13313 13074 13319 13325
* 51 12752
+ 13309 55
= 13327 13328
* 51 8
+ 233 55
= 13330 13331
all 13332
spec 74 51 3587
spec 13333 12679 13334
spec 13329 12688 13335
subst 13305 13308 13074 13326 13336
refl 13135
law 13338
subst 13304 13133 13074 13337 13339
subst 13139 13140 13080 13302 13340
spec 12287 13074 12288
subst 13078 13135 13080 13341 13342
subst 13078 13080 12708 13132 13343
* 3762 12082
* 11810 12089
= 13346 12285
= 12089 1
* 1 10667
+ 64 13349
* 13350 112
* 5 10669
+ 7254 13352
* 13353 127
= 13354 1
* 64 112
* 13349 112
+ 13356 13357
* 7254 127
* 13352 127
+ 13359 13360
= 13361 1
+ 12679 13357
+ 12723 13360
= 13364 12752
= 13360 1
* 10667 112
* 1 13367
* 10669 127
* 5 13369
= 13370 59
= 13369 1
* 5 10032
* 590 127
* 17 13374
= 13375 70
spec 10661 112 10662
refl 13373
law 13378
subst 13376 10032 12143 13377 13379
spec 10672 112 10673
subst 13372 13373 12687 13380 13381
refl 13368
law 13383
subst 13371 13367 12687 13382 13384
* 13352 1
* 5 10670
= 13386 13387
spec 85 10667 7258
spec 13388 112 13389
subst 13366 13368 12688 13385 13390
refl 13363
law 13392
subst 13365 13357 12688 13391 13393
+ 1 13360
= 13361 13395
spec 7257 112 7259
refl 13358
law 13398
subst 13396 13356 12679 13397 13399
subst 13362 13363 13074 13394 13400
* 13353 1
+ 7255 13386
= 13402 13403
+ 10029 5
* 13405 1
+ 10083 59
= 13406 13407
all 13408
spec 80 64 3587
spec 13409 13349 13410
spec 13404 112 13411
subst 13355 13358 13074 13401 13412
= 12089 7248
= 12088 1
+ 5 10667
* 13416 1
+ 17 10669
* 13418 5
= 13419 1
+ 59 13215
* 10669 5
+ 69 13422
= 13423 1
+ 64 13215
+ 7254 13422
+ 7254 1
= 13426 13427
= 13422 1
* 5 10035
* 5 590
* 17 13431
= 13432 1
* 64 583
spec 7257 583 7259
* 69 590
= 13436 10647
refl 2426
law 13438
subst 13437 59 64 7267 13439
= 1 13436
spec 84 583 7277
subst 13441 2426 13430 13442 13439
subst 13433 2426 13434 13440 13443
subst 13433 13434 13349 13435 13444
* 17 10061
= 13446 70
spec 10661 1 10662
refl 13216
law 13449
subst 13447 10015 10035 13448 13450
spec 10672 1 10673
subst 13429 13216 13430 13451 13452
subst 13429 13430 13349 13445 13453
refl 13425
law 13455
subst 13428 13215 13349 13454 13456
+ 1 13422
= 13423 13458
refl 13421
law 13460
subst 13459 59 64 7267 13461
subst 13424 13425 13350 13457 13462
* 13418 1
+ 70 10670
= 13464 13465
* 135 1
+ 324 59
= 13467 13468
all 13469
spec 80 5 3587
spec 13470 10667 13471
spec 13466 1 13472
subst 13420 13421 13350 13463 13473
= 12088 64
= 10979 1
* 11810 5
* 11873 17
= 13478 1
+ 233 7328
+ 12119 10676
= 13481 1
+ 5 7328
+ 17 10676
= 13484 25
refl 13483
law 13486
subst 13485 7328 10667 10679 13487
+ 1 10676
= 13481 13489
spec 56 5 3587
refl 13480
law 13492
subst 13490 233 5 13491 13493
subst 13482 13483 13416 13488 13494
spec 12321 5 12322
subst 13479 13480 13416 13495 13496
= 10979 7264
refl 973
law 13499
subst 13498 844 11810 11909 13500
subst 13476 13477 13416 13497 13501
refl 12081
law 13503
subst 13475 973 13416 13502 13504
subst 13415 13417 13350 13474 13505
subst 13414 12081 13350 13506 12673
subst 13348 13351 13074 13413 13507
refl 13345
law 13509
subst 13347 12082 13074 13508 13510
* 1 12089
= 12090 13512
refl 12083
law 13514
subst 13513 634 3762 11965 13515
subst 13073 13345 13075 13511 13516
subst 13073 13075 12708 13344 13517
refl 13070
law 13519
subst 13072 12083 12708 13518 13520
+ 1 12090
= 12091 13522
= 12087 1
+ 7245 12691
* 11810 13525
+ 10025 12711
* 11873 13527
= 13528 1
+ 13525 12698
+ 13527 1
+ 10025 12844
= 13531 13532
spec 13064 12691 13065
spec 13533 12698 13534
* 51 13525
* 583 13525
+ 13536 13537
* 51 13527
* 590 13527
+ 13539 13540
= 13541 1
+ 13525 13537
+ 13527 13540
= 13544 13531
= 13540 1
+ 12697 12694
spec 12986 12694 12987
* 583 7245
* 583 12691
+ 13549 13550
* 590 10025
* 590 12711
+ 13552 13553
= 13554 1
+ 12697 13550
+ 12718 13553
= 13557 12984
= 13553 1
* 583 12690
* 1 13560
* 590 12710
* 5 13562
= 13563 59
= 13562 1
* 583 12689
* 5 13566
* 590 12683
* 17 13568
= 13569 70
= 13568 1
* 583 435
* 127 13572
* 590 583
* 435 13574
= 13575 6985
spec 10661 435 10662
refl 13573
law 13578
subst 13576 13572 12683 13577 13579
* 12695 435
* 12716 1
* 435 10014
= 13582 13583
spec 7332 583 7333
spec 13584 435 13585
* 13177 435
* 590 435
* 13588 583
= 13589 10035
spec 10661 127 10662
refl 13587
law 13592
subst 13590 13177 12695 13591 13593
= 1 13589
* 13588 1
* 590 6985
= 13596 13597
spec 10691 127 10692
spec 13598 435 13599
subst 13595 13587 13566 13600 13593
subst 13571 13587 13581 13594 13601
subst 13571 13581 13573 13586 13602
subst 13571 13573 12692 13580 13603
refl 13567
law 13605
subst 13570 13566 12692 13604 13606
* 10667 12689
spec 10672 12689 10673
* 7328 12689
* 10676 12683
* 1 12683
= 13611 13612
refl 13610
law 13614
subst 13613 7328 10667 10679 13615
= 1 13611
spec 10686 12689 10693
subst 13617 13610 13560 13618 13615
subst 13565 13610 13608 13616 13619
subst 13565 13608 13567 13609 13620
subst 13565 13567 12693 13607 13621
refl 13561
law 13623
subst 13564 13560 12693 13622 13624
* 10035 12690
* 13431 1
* 5 10014
= 13627 13628
spec 85 583 7258
spec 13629 12690 13630
* 10015 12690
* 10061 12710
* 1 12710
= 13633 13634
refl 13632
law 13636
subst 13635 10015 10035 13448 13637
= 1 13633
spec 10691 1 10692
spec 10064 12690 13640
subst 13639 13632 13550 13641 13637
subst 13559 13632 13626 13638 13642
subst 13559 13626 13561 13631 13643
subst 13559 13561 12694 13625 13644
refl 13556
law 13646
subst 13558 13550 12694 13645 13647
+ 1 13553
= 13554 13649
= 13552 1
* 583 6488
* 1 13652
* 590 6986
* 5 13654
= 13655 59
= 13654 1
* 5 13177
* 17 13588
= 13659 70
refl 13658
law 13661
subst 13660 13177 12695 13591 13662
* 10667 127
spec 10672 127 10673
* 7328 127
* 10676 435
= 13667 7262
refl 13666
law 13669
subst 13668 7328 10667 10679 13670
= 1 13667
spec 10686 127 10693
subst 13672 13666 13652 13673 13670
subst 13657 13666 13664 13671 13674
subst 13657 13664 13658 13665 13675
subst 13657 13658 12696 13663 13676
refl 13653
law 13678
subst 13656 13652 12696 13677 13679
* 10035 6488
spec 13629 6488 13630
* 10015 6488
* 10061 6986
* 1 6986
= 13684 13685
refl 13683
law 13687
subst 13686 10015 10035 13448 13688
= 1 13684
spec 10064 6488 13640
subst 13690 13683 13549 13691 13688
subst 13651 13683 13681 13689 13692
subst 13651 13681 13653 13682 13693
subst 13651 13653 12697 13680 13694
refl 13551
law 13696
subst 13650 13549 12697 13695 13697
subst 13555 13556 13547 13648 13698
* 590 12770
+ 13552 10014
= 13700 13701
* 761 8
* 761 1
+ 10687 13704
= 13703 13705
all 13706
spec 74 583 3587
spec 13707 7245 13708
spec 13702 12691 13709
subst 13546 13551 13547 13699 13710
subst 13546 13547 12698 13548 13711
refl 13543
law 13713
subst 13545 13537 12698 13712 13714
+ 1 13540
= 13541 13716
= 13539 1
* 51 7245
* 51 12691
+ 13719 13720
* 51 10025
* 51 12711
+ 13722 13723
= 13724 1
+ 7245 13720
+ 10025 13723
= 13727 12770
spec 56 12691 3587
refl 13726
law 13730
subst 13728 13720 12691 13729 13731
+ 1 13723
= 13724 13733
spec 56 7245 3587
refl 13721
law 13736
subst 13734 13719 7245 13735 13737
subst 13725 13726 13525 13732 13738
* 51 12770
+ 13722 55
= 13740 13741
spec 13333 7245 13334
spec 13742 12691 13743
subst 13718 13721 13525 13739 13744
refl 13538
law 13746
subst 13717 13536 13525 13745 13747
subst 13542 13543 13530 13715 13748
spec 12321 13525 12322
subst 13529 13538 13530 13749 13750
subst 13529 13530 12700 13535 13751
* 11810 12079
* 11873 12086
= 13754 12319
= 12086 1
* 1 7250
+ 64 13757
* 13758 127
+ 7254 10643
* 13760 435
= 13761 1
* 13757 127
+ 7253 13763
* 10643 435
+ 10082 13765
= 13766 1
+ 7245 13763
+ 10025 13765
= 13769 12770
= 13765 1
* 7250 127
* 1 13772
* 10043 435
* 5 13774
= 13775 59
= 13774 1
* 5 6486
* 17 13572
= 13779 70
spec 10036 127 10037
refl 13778
law 13782
subst 13780 6486 12689 13781 13783
spec 10046 127 10047
subst 13777 13778 12690 13784 13785
refl 13773
law 13787
subst 13776 13772 12690 13786 13788
* 10643 1
* 5 10044
= 13790 13791
spec 85 7250 7258
spec 13792 127 13793
subst 13771 13773 12691 13789 13794
refl 13768
law 13796
subst 13770 13763 12691 13795 13797
+ 1 13765
= 13766 13799
refl 13764
law 13801
subst 13800 7253 7245 7260 13802
subst 13767 13768 13525 13798 13803
* 13760 1
+ 7255 13790
= 13805 13806
spec 13409 13757 13410
spec 13807 127 13808
subst 13762 13764 13525 13804 13809
= 12086 7262
= 12085 1
+ 1 7262
* 5 13813
* 17 13416
= 13815 1
* 5 7262
+ 59 13817
* 17 10667
+ 69 13819
= 13820 1
+ 64 13817
+ 7254 13819
= 13823 13427
= 13819 1
* 64 435
spec 7257 435 7259
= 10019 10035
refl 1539
law 13829
subst 13828 59 64 7267 13830
= 1 10019
spec 84 435 7277
subst 13832 1539 13817 13833 13830
subst 13825 1539 13826 13831 13834
subst 13825 13826 13757 13827 13835
refl 13822
law 13837
subst 13824 13817 13757 13836 13838
+ 1 13819
= 13820 13840
refl 13818
law 13842
subst 13841 59 64 7267 13843
subst 13821 13822 13758 13839 13844
* 112 8
+ 148 324
= 13846 13847
all 13848
spec 74 5 3587
spec 13849 1 13850
spec 72 7262 13851
subst 13816 13818 13758 13845 13852
= 12085 70
= 973 1
* 3762 1
= 13477 1
+ 55 6985
= 13480 1
+ 1 6985
= 13483 8
refl 13860
law 13862
subst 13861 6985 7262 13224 13863
+ 1 7328
= 13480 13865
spec 56 1 3587
refl 13858
law 13868
subst 13866 55 1 13867 13869
subst 13859 13860 13813 13864 13870
spec 12287 1 12288
subst 13857 13858 13813 13871 13872
= 973 64
refl 10976
law 13875
subst 13874 634 3762 11965 13876
subst 13855 13856 13813 13873 13877
refl 12078
law 13879
subst 13854 10976 13813 13878 13880
subst 13812 13814 13758 13853 13881
subst 13811 12078 13758 13882 12420
subst 13756 13759 13525 13810 13883
refl 13753
law 13885
subst 13755 12079 13525 13884 13886
* 1 12086
= 12087 13888
refl 12080
law 13890
subst 13889 844 11810 11909 13891
subst 13524 13753 13526 13887 13892
subst 13524 13526 12700 13752 13893
refl 12084
law 13895
subst 13523 12080 12700 13894 13896
subst 12092 13070 12709 13521 13897
subst 12092 12709 12704 13069 13898
subst 12705 12084 12704 13899 13896
* 5 12683
* 1 13901
+ 13902 13349
+ 13757 13903
+ 64 13904
* 13905 3893
* 17 12712
* 5 13907
+ 13908 13352
+ 10643 13909
+ 7254 13910
* 13911 3692
= 13912 1
+ 12679 7245
+ 13914 12739
+ 12723 10025
+ 13916 12744
= 13917 1
+ 13916 1
= 13919 12804
spec 13128 7245 13129
spec 13920 12739 13921
subst 13918 12749 12704 12802 13922
* 64 3893
* 13904 3893
+ 13924 13925
* 7254 3692
* 13910 3692
+ 13927 13928
= 13929 1
+ 13914 13925
+ 13916 13928
= 13932 13919
= 13928 1
+ 12682 12691
+ 13935 12816
+ 12725 12711
+ 13937 12821
= 13938 1
+ 13937 1
= 13940 12870
* 112 12716
* 17 13942
+ 13943 5
+ 13944 1
+ 13943 8
= 13945 13946
all 13947
spec 23 12682 3587
spec 13948 12691 13949
spec 13941 12816 13950
subst 13939 12833 12739 12868 13951
* 13757 3893
* 13903 3893
+ 13953 13954
* 10643 3692
* 13909 3692
+ 13956 13957
= 13958 1
+ 13935 13954
+ 13937 13957
= 13961 13940
= 13957 1
+ 12686 12694
+ 13964 12890
+ 12728 12715
+ 13966 12895
= 13967 1
+ 13966 1
= 13969 12938
* 435 12922
* 112 13971
* 17 13972
+ 13973 5
+ 13974 1
+ 13973 8
= 13975 13976
all 13977
spec 23 12686 3587
spec 13978 12694 13979
spec 13970 12890 13980
subst 13968 12914 12816 12936 13981
* 13902 3893
* 13349 3893
+ 13983 13984
* 13908 3692
* 13352 3692
+ 13986 13987
= 13988 1
+ 13964 13984
+ 13966 13987
= 13991 13969
= 13987 1
* 13349 127
+ 13357 13994
* 13352 435
+ 13360 13996
= 13997 1
+ 12688 13994
+ 12731 13996
= 14000 12768
= 13996 1
* 1 13664
* 10669 435
* 5 14004
= 14005 59
= 14004 1
subst 14007 13658 12696 13663 13665
refl 14003
law 14009
subst 14006 13664 12696 14008 14010
spec 13388 127 13389
subst 14002 14003 12697 14011 14012
refl 13999
law 14014
subst 14001 13994 12697 14013 14015
+ 1 13996
= 13997 14017
refl 13995
law 14019
subst 14018 13357 12688 13391 14020
subst 13998 13999 12890 14016 14021
* 13352 128
+ 13360 13386
= 14023 14024
* 112 761
* 17 14026
* 14027 8
* 14027 5
* 14027 1
+ 14029 14030
= 14028 14031
all 14032
spec 74 13349 3587
spec 14033 112 14034
spec 14025 127 14035
subst 13993 13995 12890 14022 14036
refl 13990
law 14038
subst 13992 13984 12890 14037 14039
+ 1 13987
= 13988 14041
= 13986 1
* 13902 112
* 13902 127
+ 14044 14045
* 13908 127
* 13908 435
+ 14047 14048
= 14049 1
+ 12686 14045
+ 12728 14048
= 14052 12766
= 14048 1
* 13901 127
* 1 14055
* 13907 435
* 5 14057
= 14058 59
= 14057 1
* 12683 127
* 5 14061
* 12712 435
* 17 14063
= 14064 70
= 14063 1
* 435 12695
* 583 12716
= 14068 1
* 12689 583
* 12683 1
* 435 10015
= 14071 14072
spec 7332 435 7333
spec 14073 583 14074
* 6486 583
* 13572 590
= 14077 10647
refl 14076
law 14079
subst 14078 6486 12689 13781 14080
= 1 14077
* 13572 1
* 583 6985
= 14083 14084
spec 10065 127 10066
spec 14085 583 14086
subst 14082 14076 14067 14087 14080
subst 14069 14076 14070 14081 14088
subst 14069 14070 12692 14075 14089
* 435 13177
* 583 13588
= 14092 10015
refl 14091
law 14094
subst 14093 13177 12695 13591 14095
* 12712 1
* 583 10014
= 14097 14098
spec 10065 583 10066
spec 14099 127 14100
subst 14066 14091 14067 14096 14101
subst 14066 14067 12692 14090 14102
refl 14062
law 14104
subst 14065 14061 12692 14103 14105
* 13907 1
* 17 14097
= 14107 14108
spec 7275 12683 7276
spec 14109 127 14110
subst 14060 14062 12693 14106 14111
refl 14056
law 14113
subst 14059 14055 12693 14112 14114
* 13908 1
* 5 14107
= 14116 14117
spec 85 13901 7258
spec 14118 127 14119
subst 14054 14056 12694 14115 14120
refl 14051
law 14122
subst 14053 14045 12694 14121 14123
+ 1 14048
= 14049 14125
= 14047 1
* 13901 112
* 1 14128
* 13907 127
* 5 14130
= 14131 59
= 14130 1
* 12683 112
* 5 14134
* 12712 127
* 17 14136
= 14137 70
= 14136 1
* 435 10032
* 583 13374
= 14141 10015
refl 14140
law 14143
subst 14142 10032 12143 13377 14144
spec 14099 112 14100
subst 14139 14140 13161 14145 14146
subst 14139 13161 12684 13192 14147
refl 14135
law 14149
subst 14138 14134 12684 14148 14150
spec 14109 112 14110
subst 14133 14135 12685 14151 14152
refl 14129
law 14154
subst 14132 14128 12685 14153 14155
spec 14118 112 14119
subst 14127 14129 12686 14156 14157
refl 14046
law 14159
subst 14126 14044 12686 14158 14160
subst 14050 14051 13964 14124 14161
* 13908 128
+ 14047 14116
= 14163 14164
* 112 12922
* 17 14166
* 14167 8
* 14167 5
* 14167 1
+ 14169 14170
= 14168 14171
all 14172
spec 74 13902 3587
spec 14173 112 14174
spec 14165 127 14175
subst 14043 14046 13964 14162 14176
refl 13985
law 14178
subst 14042 13983 13964 14177 14179
subst 13989 13990 13965 14040 14180
* 13909 1
+ 14116 13386
= 14182 14183
+ 14167 5
* 14185 1
+ 14170 59
= 14186 14187
all 14188
spec 80 13902 3587
spec 14189 13349 14190
spec 14184 3893 14191
subst 13963 13985 13965 14181 14192
subst 13963 13965 12816 13982 14193
refl 13960
law 14195
subst 13962 13954 12816 14194 14196
+ 1 13957
= 13958 14198
= 13956 1
* 13757 112
+ 14201 13763
* 10643 127
+ 14203 13765
= 14204 1
+ 12682 13763
+ 12725 13765
= 14207 12759
refl 14206
law 14209
subst 14208 13763 12691 13795 14210
= 14204 13799
= 14203 1
* 1 13253
* 10043 127
* 5 14215
= 14216 59
= 14215 1
subst 14218 13247 12681 13252 13254
refl 14214
law 14220
subst 14217 13253 12681 14219 14221
spec 13792 112 13793
subst 14213 14214 12682 14222 14223
refl 14202
law 14225
subst 14212 14201 12682 14224 14226
subst 14205 14206 13935 14211 14227
* 10643 128
+ 14203 13790
= 14229 14230
* 17 12212
* 14232 8
* 14232 5
* 14232 1
+ 14234 14235
= 14233 14236
all 14237
spec 74 13757 3587
spec 14238 112 14239
spec 14231 127 14240
subst 14200 14202 13935 14228 14241
refl 13955
law 14243
subst 14199 13953 13935 14242 14244
subst 13959 13960 13936 14197 14245
* 13910 1
+ 13790 14182
= 14247 14248
+ 14232 5
* 14250 1
+ 14235 59
= 14251 14252
all 14253
spec 80 13757 3587
spec 14254 13903 14255
spec 14249 3893 14256
subst 13934 13955 13936 14246 14257
subst 13934 13936 12739 13952 14258
refl 13931
law 14260
subst 13933 13925 12739 14259 14261
+ 1 13928
= 13929 14263
= 13927 1
+ 13356 7253
+ 13359 10082
= 14267 1
+ 12679 7253
+ 12723 10082
= 14270 12752
refl 14269
law 14272
subst 14271 7253 7245 7260 14273
+ 1 10082
= 14267 14275
refl 14266
law 14277
subst 14276 13356 12679 13397 14278
subst 14268 14269 13914 14274 14279
* 7254 128
+ 13359 7255
= 14281 14282
* 10029 8
* 10029 5
+ 14285 10083
= 14284 14286
all 14287
spec 74 64 3587
spec 14288 112 14289
spec 14283 127 14290
subst 14265 14266 13914 14280 14291
refl 13926
law 14293
subst 14264 13924 13914 14292 14294
subst 13930 13931 13915 14262 14295
* 13911 1
+ 7255 14247
= 14297 14298
spec 13409 13904 13410
spec 14299 3893 14300
subst 13913 13926 13915 14296 14301
subst 13913 13915 12704 13923 14302
* 13905 892
* 13911 1686
= 14305 14297
refl 14304
law 14307
subst 14306 892 3893 4668 14308
* 1 1686
= 12076 14310
= 12075 1
* 13416 13813
* 13418 13416
= 14314 1
+ 13758 13903
+ 13760 1
+ 10643 1
+ 7254 14318
= 14317 14319
+ 13405 1
+ 10029 8
= 14321 14322
all 14323
spec 23 64 3587
spec 14324 13757 14325
spec 14320 13903 14326
* 10667 13813
+ 13814 14328
* 10669 13416
+ 13815 14330
= 14331 1
+ 13758 14328
+ 13760 14330
= 14334 14317
= 14330 1
+ 13349 13902
+ 13352 1
+ 1 13352
= 14338 14339
spec 15 13349 3587
spec 14340 13902 14341
* 10667 7262
+ 13215 14343
* 10669 10667
+ 13422 14345
= 14346 1
+ 13349 14343
+ 13352 14345
= 14349 14338
= 14345 1
* 5 13612
* 5 12712
* 17 14353
= 14354 1
* 64 12683
spec 7257 12683 7259
* 59 12683
* 69 12712
* 1 12712
= 14359 14360
refl 14358
law 14362
subst 14361 59 64 7267 14363
= 1 14359
spec 84 12683 7277
subst 14365 14358 14352 14366 14363
subst 14355 14358 14356 14364 14367
subst 14355 14356 13902 14357 14368
* 583 7262
* 5 14370
* 590 10667
* 17 14372
= 14373 70
= 14372 1
* 1 13572
* 5 13574
= 14377 59
refl 14376
law 14379
subst 14378 13572 12683 13577 14380
* 10035 435
spec 13629 435 13630
* 10015 435
* 10061 583
= 14385 10035
refl 14384
law 14387
subst 14386 10015 10035 13448 14388
= 1 14385
spec 10064 435 13640
subst 14390 14384 14370 14391 14388
subst 14375 14384 14382 14389 14392
subst 14375 14382 14376 14383 14393
subst 14375 14376 13612 14381 14394
refl 14371
law 14396
subst 14374 14370 13612 14395 14397
spec 10672 7262 10673
subst 14351 14371 14352 14398 14399
subst 14351 14352 13902 14369 14400
refl 14348
law 14402
subst 14350 14343 13902 14401 14403
+ 1 14345
= 14346 14405
refl 14344
law 14407
subst 14406 13215 13349 13454 14408
subst 14347 14348 14337 14404 14409
* 10669 8
+ 13422 10670
= 14411 14412
* 14026 8
* 14026 5
* 14026 1
+ 14415 14416
= 14414 14417
all 14418
spec 74 10667 3587
spec 14419 1 14420
spec 14413 7262 14421
subst 14336 14344 14337 14410 14422
subst 14336 14337 13903 14342 14423
refl 14333
law 14425
subst 14335 14328 13903 14424 14426
+ 1 14330
= 14331 14428
refl 14329
law 14430
subst 14429 13814 13758 13853 14431
subst 14332 14333 14316 14427 14432
spec 13466 13813 13472
subst 14315 14329 14316 14433 14434
subst 14315 14316 13905 14327 14435
* 13416 10976
* 13418 973
= 14438 13464
refl 14437
law 14440
subst 14439 10976 13813 13878 14441
* 1 973
= 12075 14443
refl 10977
law 14445
subst 14444 973 13416 13502 14446
subst 14312 14437 14313 14442 14447
subst 14312 14313 13905 14436 14448
refl 10978
law 14450
subst 14311 10977 13905 14449 14451
subst 12077 14304 13906 14309 14452
subst 12077 13906 12704 14303 14453
subst 12077 12704 12084 13900 14454
subst 12077 12084 10979 12677 14455
mp 10980 12074 14456
mp 10975 3587 14457
intro 14458
gen 14459
mp 6419 6420 14460
intro 14461
dne 14462
mp 10944 3587 14463
intro 14464
gen 14465
mp 6419 6420 14466
intro 14467
dne 14468
mp 10912 3587 14469
intro 14470
gen 14471
mp 6419 6420 14472
intro 14473
dne 14474
intro 14475
intro 14476
intro 14477
gen 14478
gen 14479
gen 14480
gen 14481
gen 14482
mp 1724 10887 14483
intro 14484
mp 1211 3587 3587
intro 14486
intro 14487
mp 1213 3587 14488
intro 14489
dne 14490
spec 1106 112 3587
mp 1034 14492 3587
intro 14493
mp 1108 14491 14494
= 7261 112
= 10023 127
* 3188 590
= 14498 435
* 6486 761
= 14500 583
* 13572 794
= 14502 1
= 6424 1122
imp 14504 89
all 14505
imp 14506 89
+ 1127 794
= 17 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14507 14513
imp 14514 89
imp 14515 89
imp 1118 14516
imp 14517 89
imp 14518 89
imp 247 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
= 6554 2201
imp 14528 89
all 14529
imp 14530 89
+ 2206 894
= 17 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
imp 14539 89
imp 2198 14540
imp 14541 89
imp 14542 89
imp 247 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
= 736 2201
imp 14552 89
all 14553
imp 14554 89
+ 2206 112
= 17 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14555 14561
imp 14562 89
imp 14563 89
imp 2198 14564
imp 14565 89
imp 14566 89
imp 247 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
= 590 1
imp 14575 14576
imp 14551 14577
= 736 2928
imp 14579 89
all 14580
imp 14581 89
+ 2933 112
= 17 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14582 14588
imp 14589 89
imp 14590 89
imp 2925 14591
imp 14592 89
imp 14593 89
imp 247 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 104
imp 2953 14603
all 14604
spec 1441 894 3587
spec 14605 583 14606
spec 14578 17 14607
mp 14527 14608 3587
mp 1147 14609 3587
subst 3761 583 17 14610 3768
* 7262 794
= 14612 112
= 1 583
= 2178 1159
imp 14615 89
all 14616
imp 14617 89
+ 1164 761
= 17 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14618 14624
imp 14625 89
imp 14626 89
imp 1155 14627
imp 14628 89
imp 14629 89
imp 247 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
= 736 1122
imp 14639 89
all 14640
imp 14641 89
+ 1127 112
= 17 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14642 14648
imp 14649 89
imp 14650 89
imp 1118 14651
imp 14652 89
imp 14653 89
imp 247 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
= 583 1
imp 14662 14663
imp 14527 14664
imp 14575 104
imp 4173 14666
all 14667
spec 1441 794 3587
spec 14668 435 14669
spec 14665 5 14670
mp 14638 14671 3587
mp 1184 14672 3587
refl 435
law 14674
subst 14614 435 5 14673 14675
* 70 794
= 14677 112
= 1 435
= 1097 1513
imp 14680 89
all 14681
imp 14682 89
+ 1518 590
= 17 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 14683 14689
imp 14690 89
imp 14691 89
imp 1510 14692
imp 14693 89
imp 14694 89
imp 247 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
= 2178 1478
imp 14704 89
all 14705
imp 14706 89
+ 1483 761
= 17 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14707 14713
imp 14714 89
imp 14715 89
imp 1475 14716
imp 14717 89
imp 14718 89
imp 247 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 6726 5525
imp 14727 14728
= 736 1159
imp 14730 89
all 14731
imp 14732 89
+ 1164 112
= 17 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14733 14739
imp 14740 89
imp 14741 89
imp 1155 14742
imp 14743 89
imp 14744 89
imp 247 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 104
imp 1184 14754
all 14755
spec 1441 590 3587
spec 14756 127 14757
spec 14729 1 14758
mp 14703 14759 3587
+ 794 590
= 1109 14761
+ 1 761
= 5024 14763
= 127 761
imp 14764 14765
= 3652 13
= 435 5
imp 14767 14768
all 14769
spec 46 112 3587
spec 14770 590 14771
spec 14766 794 14772
= 5260 1
+ 894 761
= 1 14775
refl 14761
law 14777
subst 14776 14761 894 3587 14778
subst 14774 894 14761 14779 3587
mp 14762 14773 14780
subst 3691 112 590 14781 3587
mp 5578 14760 14782
refl 127
law 14784
subst 14679 127 1 14783 14785
subst 14678 1 127 14786 3587
subst 14613 5 435 14676 14787
subst 14503 17 583 14611 14788
intro 14789
mp 1186 3587 3587
intro 14791
intro 14792
mp 1188 3587 14793
intro 14794
dne 14795
mp 1186 14790 14796
intro 14797
mp 999 3587 3587
intro 14799
intro 14800
mp 1188 3587 14801
intro 14802
dne 14803
mp 999 14798 14804
intro 14805
mp 1189 3587 3587
intro 14807
intro 14808
mp 1191 3587 14809
intro 14810
dne 14811
mp 1189 14806 14812
intro 14813
mp 1184 3587 3587
intro 14815
intro 14816
mp 1191 3587 14817
intro 14818
dne 14819
mp 1184 14814 14820
intro 14821
mp 1192 3587 3587
intro 14823
intro 14824
mp 1194 3587 14825
intro 14826
dne 14827
mp 1192 14822 14828
intro 14829
mp 1147 3587 3587
intro 14831
intro 14832
mp 1194 3587 14833
intro 14834
dne 14835
mp 1147 14830 14836
intro 14837
mp 1195 3587 3587
intro 14839
intro 14840
mp 1197 3587 14841
intro 14842
dne 14843
mp 1195 14838 14844
intro 14845
mp 1110 3587 3587
intro 14847
intro 14848
mp 1197 3587 14849
intro 14850
dne 14851
mp 1110 14846 14852
intro 14853
mp 1198 14854 3587
mp 14501 3587 14855
intro 14856
gen 14857
mp 1200 3587 14858
intro 14859
dne 14860
mp 14499 3587 14861
intro 14862
gen 14863
mp 1203 3587 14864
intro 14865
dne 14866
mp 14497 3587 14867
intro 14868
gen 14869
mp 1206 3587 14870
intro 14871
dne 14872
mp 14496 3587 14873
intro 14874
gen 14875
mp 1209 14495 14876
intro 14877
dne 14878
intro 14879
intro 14880
intro 14881
intro 14882
intro 14883
gen 14884
gen 14885
gen 14886
gen 14887
gen 14888
gen 14889
gen 14890
mp 1454 14485 14891
intro 14892
= 633 10796
imp 14894 89
all 14895
imp 14896 89
+ 10801 127
= 17 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14897 14903
imp 14904 89
imp 14905 89
imp 10794 14906
imp 14907 89
imp 14908 89
imp 247 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 10821 104
imp 14917 14918
all 14919
all 14920
imp 1441 14921
all 14922
imp 1341 104
imp 1282 14924
all 14925
all 14926
ind 1441
spec 1343 5 3587
mp 1282 14929 3587
subst 5552 51 1 10782 14930
intro 14931
intro 14932
gen 14933
gen 14934
mp 14927 14928 14935
= 17 374
imp 14937 89
imp 999 14938
imp 14939 89
imp 14940 89
all 14941
= 169 903
imp 14943 89
all 14944
imp 14945 89
imp 14946 286
all 14947
all 14948
* 7965 5
s 14950
= 736 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 112
= 17 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
imp 14964 89
imp 14949 14965
imp 14966 89
imp 14967 89
imp 247 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
= 5 642
imp 14977 89
imp 9984 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14976 14983
spec 1412 17 3587
spec 14984 5 14985
mp 14917 14986 3587
= 17 642
imp 14988 89
imp 9984 14989
imp 14990 89
imp 14991 89
all 14992
= 633 14951
imp 14994 89
all 14995
imp 14996 89
+ 14956 127
= 17 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
imp 15005 89
imp 14949 15006
imp 15007 89
imp 15008 89
imp 247 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
= 169 1043
imp 15018 89
all 15019
imp 15020 89
imp 15021 286
all 15022
all 15023
* 8322 5
s 15025
= 736 15026
imp 15027 89
all 15028
imp 15029 89
* 1 15026
+ 15031 112
= 17 15032
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
imp 15030 15037
imp 15038 89
imp 15039 89
imp 15024 15040
imp 15041 89
imp 15042 89
imp 247 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
= 5 10976
imp 15052 89
imp 2311 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15051 15058
spec 1412 112 3587
spec 15059 5 15060
mp 15017 15061 3587
= 12094 1
mp 14988 3587 3587
intro 15064
intro 15065
mp 14990 3587 15066
intro 15067
dne 15068
subst 8692 17 642 15069 8694
= 12094 10976
imp 2311 5552
imp 930 15072
imp 5551 104
imp 1820 15074
all 15075
spec 15076 5 3587
spec 15073 1 15077
= 112 639
imp 15079 89
imp 965 15080
intro 5173
intro 15082
mp 15081 3587 15083
intro 15084
dne 15085
mp 965 15078 15086
mp 9984 3587 3587
intro 15088
intro 15089
mp 14990 3587 15090
intro 15091
dne 15092
mp 9984 15087 15093
refl 639
law 15095
subst 15071 5 1 15094 15096
subst 15063 642 17 15070 15097
mp 15079 3587 3587
intro 15099
intro 15100
mp 15081 3587 15101
intro 15102
dne 15103
subst 10022 639 17 15098 15104
mp 8669 3587 15105
intro 15106
gen 15107
mp 14993 15062 15108
intro 15109
dne 15110
mp 37 3587 15111
intro 15112
gen 15113
mp 14942 14987 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
gen 15120
intro 15121
gen 15122
mp 14923 14936 15123
mp 1442 14893 15124
intro 15125
imp 14942 89
= 112 642
imp 15128 89
imp 9984 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
s 12094
= 7 15135
imp 15136 89
all 15137
imp 15138 89
* 1 15135
+ 15140 5
= 112 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15139 15146
imp 15147 89
imp 15148 89
all 15149
= 435 259
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 257 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
all 15160
spec 406 5 3587
spec 15161 1 15162
spec 404 112 15163
= 127 10976
imp 15165 89
imp 2311 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
spec 15169 1 3587
= 127 240
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 238 15177
imp 15178 89
= 583 259
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 257 15184
imp 15185 89
= 583 278
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 276 15191
imp 15192 89
imp 15186 15193
imp 969 15194
all 15195
all 15196
= 169 974
imp 15198 89
all 15199
imp 15200 89
+ 979 17
= 127 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15201 15207
imp 15208 89
imp 15209 89
imp 15197 15210
imp 15211 89
imp 15212 89
imp 15179 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
spec 9982 17 3587
s 12119
= 232 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 51
= 112 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
* 270 127
s 15234
= 269 15235
imp 15236 89
all 15237
imp 15238 89
* 1 15235
+ 15240 267
= 435 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 15239 15246
imp 15247 89
imp 818 15248
imp 1372 15249
all 15250
all 15251
imp 15252 15149
imp 15253 89
imp 15254 89
imp 15233 15255
imp 15256 89
spec 15216 5 3587
mp 15233 3587 3587
= 7 455
imp 15260 89
all 15261
imp 15262 89
* 1 455
+ 15264 5
= 583 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15263 15270
imp 15271 89
+ 3666 1
* 7543 435
s 15274
= 15273 15275
imp 15276 89
all 15277
imp 15278 89
* 1 15275
+ 15280 3665
= 583 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 15279 15286
imp 15287 89
imp 15272 15288
imp 8464 15289
* 270 583
s 15291
= 269 15292
imp 15293 89
all 15294
imp 15295 89
* 1 15292
+ 15297 267
= 590 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15296 15303
imp 15304 89
imp 599 15305
imp 15021 15306
all 15307
spec 15308 5 3587
spec 15290 1 15309
= 2184 938
imp 15311 89
all 15312
imp 15313 89
= 736 5
imp 15315 89
all 15316
imp 15317 89
imp 3738 15318
imp 4891 15319
imp 108 8677
imp 7782 15321
all 15322
spec 125 6 3587
spec 15323 583 15324
spec 15320 844 15325
mp 1372 15326 3587
spec 102 583 3587
mp 15314 15327 15328
mp 10791 15310 15329
mp 818 15330 3587
intro 15331
intro 15332
gen 15333
gen 15334
mp 15252 3587 15335
mp 15148 15336 3587
intro 15337
mp 15254 15259 15338
intro 15339
mp 15257 15258 15340
intro 15341
mp 15218 15219 15342
intro 15343
mp 9984 3587 15344
+ 1377 1
* 1643 17
s 15347
= 15346 15348
imp 15349 89
all 15350
imp 15351 89
* 1 15348
+ 15353 1376
= 112 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15352 15359
imp 15360 89
= 633 15348
imp 15362 89
all 15363
imp 15364 89
+ 15353 127
= 112 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
imp 15365 15371
imp 15372 89
* 7965 112
s 15374
= 902 15375
imp 15376 89
all 15377
imp 15378 89
* 1 15375
+ 15380 435
= 127 15381
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 15379 15386
imp 15387 89
= 7 15375
imp 15389 89
all 15390
imp 15391 89
+ 15380 5
= 127 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15392 15398
imp 15399 89
imp 15400 10022
imp 15388 15401
* 8322 127
s 15403
= 169 15404
imp 15405 89
all 15406
imp 15407 89
* 1 15404
+ 15409 17
= 435 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15408 15415
imp 15416 89
= 7 15404
imp 15418 89
all 15419
imp 15420 89
+ 15409 5
= 435 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 15429 104
imp 15417 15430
all 15431
= 169 455
imp 15433 89
all 15434
imp 15435 89
+ 15264 17
= 583 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 15436 15442
imp 15443 89
imp 15272 104
imp 15444 15445
all 15446
all 15447
= 590 533
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 531 15453
imp 15454 89
= 590 688
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 687 15460
imp 15461 89
imp 15462 104
imp 15455 15463
all 15464
all 15465
all 15466
spec 701 17 3587
spec 15467 5 15468
spec 15448 632 15469
spec 15432 112 15470
spec 15402 642 15471
mp 15373 15472 3587
= 902 634
imp 15474 89
all 15475
imp 15476 89
= 2995 844
imp 15478 89
all 15479
imp 15480 89
s 12097
= 7 15482
imp 15483 89
all 15484
imp 15485 89
* 1 15482
+ 15487 5
= 127 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
+ 974 1
= 15496 15375
imp 15497 89
all 15498
imp 15499 89
+ 15380 973
= 127 15501
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15500 15506
imp 15507 89
imp 15495 15508
imp 15481 15509
imp 10791 15249
all 15511
spec 15512 127 3587
spec 15510 1 15513
spec 92 632 3587
mp 15477 15514 15515
mp 15148 15516 3587
mp 15361 15473 15517
mp 15128 15345 15518
intro 15519
mp 15131 15172 15520
intro 15521
mp 15171 3587 15522
intro 15523
gen 15524
mp 15150 15164 15525
intro 15526
dne 15527
intro 15528
mp 1356 3587 3587
intro 15530
intro 15531
mp 1358 3587 15532
intro 15533
dne 15534
mp 1356 15529 15535
intro 15536
mp 851 3587 3587
intro 15538
intro 15539
mp 1358 3587 15540
intro 15541
dne 15542
mp 851 15537 15543
intro 15544
mp 1359 3587 3587
intro 15546
intro 15547
mp 1361 3587 15548
intro 15549
dne 15550
mp 1359 15545 15551
intro 15552
mp 247 3587 3587
intro 15554
intro 15555
mp 1361 3587 15556
intro 15557
dne 15558
mp 247 15553 15559
intro 15560
mp 1362 15561 3587
mp 15134 3587 15562
intro 15563
gen 15564
mp 1364 3587 15565
intro 15566
dne 15567
mp 15127 3587 15568
intro 15569
gen 15570
mp 1367 3587 15571
intro 15572
dne 15573
intro 15574
gen 15575
gen 15576
mp 1413 15126 15577
intro 15578
= 5 51
= 17 51
= 633 15220
imp 15582 89
all 15583
imp 15584 89
+ 15225 127
= 112 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15585 15591
imp 15592 89
= 7 15220
imp 15594 89
all 15595
imp 15596 89
+ 15225 5
= 112 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 5818
imp 15593 15606
s 12122
= 169 15608
imp 15609 89
all 15610
imp 15611 89
* 1 15608
+ 15613 17
= 127 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 15612 15619
imp 15620 89
= 7 15608
imp 15622 89
all 15623
imp 15624 89
+ 15613 5
= 127 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15625 15631
imp 15632 89
imp 15633 104
imp 15621 15634
all 15635
= 583 533
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 531 15641
imp 15642 89
= 583 688
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
imp 687 15648
imp 15649 89
imp 15650 104
imp 15643 15651
all 15652
all 15653
all 15654
spec 701 5 3587
spec 15655 1 15656
spec 699 0 15657
spec 15636 17 15658
spec 15607 51 15659
mp 1329 15660 3587
mp 247 15661 3587
intro 15662
mp 1329 3587 3587
intro 15664
intro 15665
mp 1331 3587 15666
intro 15667
dne 15668
mp 1329 15663 15669
intro 15670
mp 289 3587 3587
intro 15672
intro 15673
mp 1331 3587 15674
intro 15675
dne 15676
mp 289 15671 15677
intro 15678
mp 1332 3587 3587
intro 15680
intro 15681
mp 1334 3587 15682
intro 15683
dne 15684
mp 1332 15679 15685
intro 15686
mp 1334 3587 15556
intro 15688
dne 15689
mp 247 15687 15690
intro 15691
mp 1335 15692 3587
mp 15581 3587 15693
intro 15694
gen 15695
mp 1337 3587 15696
intro 15697
dne 15698
mp 15580 3587 15699
intro 15700
gen 15701
mp 1340 3587 15702
intro 15703
dne 15704
intro 15705
gen 15706
mp 1344 15579 15707
intro 15708
imp 204 89
spec 630 1 3587
spec 629 5 15711
mp 15710 15712 3587
mp 186 3587 15713
intro 15714
dne 15715
intro 15716
gen 15717
gen 15718
mp 1317 15709 15719
intro 15720
imp 251 1231
= 2 17
imp 15723 89
all 15724
imp 15725 89
= 1233 435
imp 930 1291
imp 15728 89
imp 15729 89
imp 15727 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15726 15744
imp 15745 89
imp 15722 15746
imp 15747 89
* 55 51
= 15749 1
+ 0 5
= 15751 5
+ 0 17
= 15753 17
= 15749 5
= 736 0
imp 15756 89
all 15757
imp 15758 89
imp 15759 1231
= 2 112
imp 15761 89
all 15762
imp 15763 89
= 1233 583
imp 1070 1291
imp 15766 89
imp 15767 89
imp 15765 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15764 15782
imp 15783 89
imp 15760 15784
imp 15785 89
imp 15755 15786
imp 1402 15787
imp 301 15788
imp 1437 15789
imp 15754 15790
= 1233 112
= 633 0
imp 15793 89
all 15794
imp 15795 89
imp 15796 1231
= 2 127
imp 15798 89
all 15799
imp 15800 89
= 1233 590
imp 1796 1291
imp 15803 89
imp 15804 89
imp 15802 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15801 15819
imp 15820 89
imp 15797 15821
imp 15822 89
imp 1284 15823
imp 999 15824
imp 1282 15825
imp 2177 15826
imp 15792 15827
all 15828
+ 0 127
= 15830 127
= 902 0
imp 15832 89
all 15833
imp 15834 89
imp 15835 1231
= 2 435
imp 15837 89
all 15838
imp 15839 89
= 1233 761
imp 1503 1291
imp 15842 89
imp 15843 89
imp 15841 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15840 15858
imp 15859 89
imp 15836 15860
imp 15861 89
imp 1284 15862
imp 9984 15863
imp 1282 15864
imp 1258 15865
imp 15831 15866
all 15867
all 15868
= 2995 0
imp 15870 89
all 15871
imp 15872 89
imp 15873 1231
= 2 583
imp 15875 89
all 15876
imp 15877 89
= 1233 794
imp 7939 1291
imp 15880 89
imp 15881 89
imp 15879 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15878 15896
imp 15897 89
imp 15874 15898
imp 15899 89
imp 1284 15900
imp 999 15901
imp 1282 15902
imp 930 15903
imp 15727 15904
all 15905
all 15906
all 15907
= 1097 0
imp 15909 89
all 15910
imp 15911 89
imp 15912 1102
= 2 590
imp 15914 89
all 15915
imp 15916 89
= 1233 894
imp 1282 1190
imp 15919 89
imp 15920 89
imp 1147 15921
imp 15922 89
imp 15923 89
imp 15918 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15917 15938
imp 15939 89
imp 15913 15940
imp 15941 89
imp 1096 15942
imp 999 15943
imp 1282 15944
imp 1070 15945
imp 15765 15946
all 15947
all 15948
all 15949
all 15950
spec 9903 0 9904
spec 15951 51 15952
spec 15908 5 15953
spec 15869 1 15954
spec 15829 51 15955
spec 15791 1 15956
spec 3 5 3587
mp 15752 15957 15958
mp 843 15959 3587
mp 301 15960 3587
mp 843 15961 3587
* 233 51
= 15963 1
= 15963 52
refl 15749
law 15966
subst 15965 55 1 13867 15967
subst 15964 52 1 9920 15968
mp 15750 15962 15969
mp 15748 3587 15970
intro 15971
gen 15972
mp 887 9665 15973
intro 15974
dne 15975
gen 15976
mp 1313 15721 15977
intro 15978
spec 181 583 3587
= 2178 5
imp 15981 89
all 15982
imp 15983 89
imp 2527 15984
imp 2182 15985
= 6424 5
imp 15987 89
all 15988
imp 15989 89
imp 108 15990
imp 6428 15991
all 15992
spec 125 844 3587
spec 15993 435 15994
spec 15986 583 15995
mp 1101 15996 3587
mp 1108 15997 14494
mp 9823 15980 15998
intro 15999
dne 16000
intro 16001
mp 1103 3587 16002
+ 761 583
= 16004 794
imp 5551 5596
imp 16006 89
imp 16007 89
imp 2619 16008
imp 16009 89
imp 16010 89
imp 7939 16011
imp 16012 89
imp 16013 89
imp 16005 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
spec 1208 112 3587
+ 590 435
= 16027 761
= 1097 1478
imp 16029 89
all 16030
imp 16031 89
+ 1483 590
= 17 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16032 16038
imp 16039 89
imp 16040 89
imp 1475 16041
imp 16042 89
imp 16043 89
imp 247 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 12376 89
imp 2311 16053
imp 16054 89
imp 16055 89
imp 1538 16056
imp 16057 89
imp 16058 89
imp 16052 16059
imp 16060 89
imp 16061 89
imp 16028 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
spec 16023 17 3587
= 8203 590
= 2995 1513
imp 16073 89
all 16074
imp 16075 89
+ 1518 583
= 17 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16076 16082
imp 16083 89
imp 16084 89
imp 1510 16085
imp 16086 89
imp 16087 89
imp 247 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 12368 89
imp 9984 16097
imp 16098 89
imp 16099 89
imp 1070 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
imp 16105 89
imp 16072 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
spec 16068 5 3587
spec 16109 1 3587
mp 1034 3587 3587
mp 1070 3587 3587
mp 1096 14799 3587
intro 16116
mp 1617 5735 16117
intro 16118
mp 1734 16115 16119
intro 16120
mp 1737 16114 16121
intro 16122
mp 1740 16113 16123
intro 16124
mp 16111 16112 16125
intro 16126
mp 16070 16071 16127
intro 16128
mp 16025 16026 16129
intro 16130
intro 16131
mp 1211 16003 16132
intro 16133
intro 16134
intro 16135
intro 16136
intro 16137
intro 16138
gen 16139
gen 16140
gen 16141
gen 16142
gen 16143
gen 16144
gen 16145
mp 1226 15979 16146
intro 16147
mp 891 3587 6404
spec 181 5 3587
imp 108 15318
imp 1731 16151
spec 15323 1 15324
spec 16152 5 16153
mp 186 16154 3587
mp 204 16155 3587
mp 9669 16150 16156
intro 16157
dne 16158
intro 16159
mp 1026 16149 16160
intro 16161
intro 16162
gen 16163
gen 16164
mp 1032 16148 16165
intro 16166
imp 1368 89
all 16168
imp 16169 89
imp 888 16170
all 16171
imp 1341 89
all 16173
imp 16174 89
ind 888
spec 16173 51 3587
mp 301 16177 3587
intro 16178
mp 16175 16176 16179
imp 10821 89
all 16181
imp 16182 89
spec 16181 58 3587
* 634 112
s 16185
+ 16186 1
= 16187 10796
imp 16188 89
all 16189
imp 16190 89
+ 10801 16185
= 17 16192
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
imp 16191 16197
imp 16198 89
imp 16199 89
imp 10794 16200
imp 16201 89
imp 16202 89
imp 247 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 1402 16211
spec 884 5 3587
spec 16212 1 16213
mp 843 16214 3587
mp 882 16184 16215
intro 16216
mp 16183 3587 16217
intro 16218
gen 16219
mp 887 3587 16220
intro 16221
dne 16222
intro 16223
gen 16224
mp 16172 16180 16225
mp 889 16167 16226
intro 16227
* 634 127
s 16229
+ 16230 1
= 16231 10796
imp 16232 89
all 16233
imp 16234 89
+ 10801 16229
= 17 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 16235 16241
imp 16242 89
imp 16243 89
imp 10794 16244
imp 16245 89
imp 16246 89
imp 247 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
* 844 435
s 16256
+ 16257 1
= 16258 14951
imp 16259 89
all 16260
imp 16261 89
+ 14956 16256
= 17 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 16262 16268
imp 16269 89
imp 16270 89
imp 14949 16271
imp 16272 89
imp 16273 89
imp 247 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
= 7 452
imp 16283 89
all 16284
imp 16285 89
* 1 452
+ 16287 5
= 583 16288
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 16286 16293
imp 16294 89
imp 16295 266
imp 14946 16296
all 16297
all 16298
imp 16299 89
imp 16270 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 599 266
imp 15021 16308
all 16309
all 16310
imp 16311 89
imp 15039 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
* 369 17
= 794 763
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 760 16326
imp 16327 89
imp 16328 266
imp 754 16329
all 16330
all 16331
imp 16332 89
imp 750 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
all 16341
all 16342
spec 786 5 3587
spec 16343 1 16344
spec 784 369 16345
spec 16320 16321 16346
* 938 583
s 16348
+ 16349 1
= 16350 15026
imp 16351 89
all 16352
imp 16353 89
+ 15031 16348
= 17 16355
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 16354 16360
imp 16361 89
imp 16362 89
imp 15024 16363
imp 16364 89
imp 16365 89
imp 247 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
* 903 590
s 16375
+ 16376 1
= 16377 8574
imp 16378 89
all 16379
imp 16380 89
+ 8579 16375
= 17 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16381 16387
imp 16388 89
imp 16389 89
imp 8572 16390
imp 16391 89
imp 16392 89
imp 247 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
= 112 240
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
imp 238 16406
imp 16407 89
= 435 278
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 276 16413
imp 16414 89
imp 15157 16415
imp 15021 16416
all 16417
all 16418
= 112 16355
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16354 16424
imp 16425 89
imp 16426 89
imp 16419 16427
imp 16428 89
imp 16429 89
imp 16408 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
spec 16399 5 3587
spec 16433 1 3587
= 232 15608
imp 16438 89
all 16439
imp 16440 89
+ 15613 51
= 127 16442
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 16441 16447
imp 16448 89
= 302 844
imp 16450 89
all 16451
imp 16452 89
= 302 938
imp 16454 89
all 16455
imp 16456 89
* 51 127
s 16458
= 7 16459
imp 16460 89
all 16461
imp 16462 89
* 1 16459
+ 16464 5
= 435 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
imp 16472 15605
imp 16457 16473
spec 16298 0 3587
spec 16474 51 16475
spec 306 435 3587
mp 16453 16476 16477
mp 16449 16478 3587
mp 247 3587 16479
= 5 590
imp 16481 89
* 270 435
s 16483
= 269 16484
imp 16485 89
all 16486
imp 16487 89
* 1 16484
+ 16489 267
= 583 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16488 16495
imp 16496 89
= 8555 903
imp 16498 89
all 16499
imp 16500 89
= 7544 1043
imp 16502 89
all 16503
imp 16504 89
* 7543 583
s 16506
= 7 16507
imp 16508 89
all 16509
imp 16510 89
* 1 16507
+ 16512 5
= 590 16513
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 16511 16518
imp 16519 89
* 7543 127
s 16521
= 7 16522
imp 16523 89
all 16524
imp 16525 89
* 1 16522
+ 16527 5
= 435 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16526 16533
imp 16534 89
imp 16520 16535
imp 16505 16536
imp 770 16295
imp 8569 16538
all 16539
spec 16540 6 3587
spec 16537 58 16541
= 7544 6
imp 16543 89
all 16544
imp 16545 89
imp 15318 16546
spec 175 6 3587
spec 16547 590 16548
mp 969 16549 3587
mp 16501 16542 16550
= 736 794
imp 16552 89
all 16553
imp 16554 89
* 369 583
s 16556
= 7 16557
imp 16558 89
all 16559
imp 16560 89
* 1 16557
+ 16562 5
= 590 16563
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 16561 16568
imp 16569 89
= 15273 16507
imp 16571 89
all 16572
imp 16573 89
+ 16512 3665
= 590 16575
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 16574 16580
imp 16581 89
imp 16570 16582
imp 16555 16583
* 270 590
s 16585
= 269 16586
imp 16587 89
all 16588
imp 16589 89
* 1 16586
+ 16591 267
= 761 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16590 16597
imp 16598 89
imp 770 16599
imp 898 16600
all 16601
spec 16602 5 3587
spec 16584 1 16603
mp 969 16604 3587
all 16540
imp 1917 804
all 16607
all 16608
= 736 1043
imp 16610 89
all 16611
imp 16612 89
imp 695 16570
imp 16613 16614
imp 16609 16615
* 168 794
s 16617
= 7 16618
imp 16619 89
all 16620
imp 16621 89
* 1 16618
+ 16623 5
= 894 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16622 16629
imp 16630 89
imp 16631 770
imp 1583 16632
all 16633
all 16634
imp 16295 770
imp 8569 16636
imp 16635 16637
all 16638
* 168 894
s 16640
= 7 16641
imp 16642 89
all 16643
imp 16644 89
* 1 16641
+ 16646 5
= 1035 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16645 16652
imp 16653 89
imp 16654 803
imp 582 16655
all 16656
all 16657
imp 599 803
imp 811 16659
imp 16658 16660
all 16661
all 16662
* 168 1035
s 16664
= 7 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 5
= 1156 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
= 894 592
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 589 16683
imp 16684 89
imp 16678 16685
imp 582 16686
all 16687
all 16688
= 761 714
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 712 16694
imp 16695 89
imp 16696 16631
imp 811 16697
imp 16689 16698
all 16699
all 16700
all 16701
* 168 1156
s 16703
= 7 16704
imp 16705 89
all 16706
imp 16707 89
* 1 16704
+ 16709 5
= 1119 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 16708 16715
imp 16716 89
imp 16717 599
imp 582 16718
all 16719
all 16720
imp 818 16654
imp 811 16722
imp 16721 16723
all 16724
all 16725
all 16726
all 16727
= 1148 796
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 793 16733
imp 16734 89
imp 16735 599
imp 582 16736
all 16737
all 16738
= 1156 592
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 589 16744
imp 16745 89
imp 818 16746
imp 811 16747
imp 16739 16748
all 16749
all 16750
all 16751
all 16752
all 16753
spec 827 435 3587
spec 16754 127 16755
spec 16728 112 16756
spec 16702 17 16757
spec 16663 938 16758
spec 16639 5 16759
spec 16616 1 16760
mp 16606 16761 3587
mp 14946 16762 3587
mp 266 16763 3587
mp 16295 16605 16764
mp 16497 16551 16765
intro 16766
= 25 761
imp 16768 89
all 16769
imp 16770 89
imp 5552 89
imp 16772 15318
imp 121 16773
spec 210 5 3587
spec 16774 590 16775
= 736 6
imp 16777 89
all 16778
imp 16779 89
imp 16780 121
spec 338 5 3587
spec 16781 590 16782
mp 14946 16783 3587
mp 16771 16776 16784
mp 16482 16785 3587
mp 969 16767 16786
mp 285 3587 16787
intro 16788
* 6 17
s 16790
+ 16791 1
s 6
* 16793 127
s 16794
= 16792 16795
imp 16796 89
all 16797
imp 16798 89
* 1 16795
+ 16800 16790
= 435 16801
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 16799 16806
imp 16807 89
subst 5527 5 590 3587 5588
+ 1045 1
* 1921 127
s 16811
= 16810 16812
imp 16813 89
all 16814
imp 16815 89
* 1 16812
+ 16817 1044
= 435 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16816 16823
imp 16824 89
= 7 10982
imp 16826 89
all 16827
imp 16828 89
* 1 10982
+ 16830 5
= 127 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16829 16836
imp 16837 89
= 1097 10982
imp 16839 89
all 16840
imp 16841 89
+ 16830 590
= 127 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 16842 16848
imp 16849 89
= 2178 11009
imp 16851 89
all 16852
imp 16853 89
* 1 11009
+ 16855 761
= 435 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 16854 16861
imp 16862 89
= 7 11009
imp 16864 89
all 16865
imp 16866 89
+ 16855 5
= 435 16868
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 16867 16873
imp 16874 89
imp 16875 14576
imp 16863 16876
= 169 11036
imp 16878 89
all 16879
imp 16880 89
* 1 11036
+ 16882 17
= 583 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16881 16888
imp 16889 89
= 7 11036
imp 16891 89
all 16892
imp 16893 89
+ 16882 5
= 583 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16894 16900
imp 16901 89
imp 16902 104
imp 16890 16903
all 16904
= 169 16557
imp 16906 89
all 16907
imp 16908 89
+ 16562 17
= 590 16910
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
imp 16909 16915
imp 16916 89
imp 16570 104
imp 16917 16918
all 16919
all 16920
= 761 533
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 531 16926
imp 16927 89
= 761 688
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 687 16933
imp 16934 89
imp 16935 104
imp 16928 16936
all 16937
all 16938
all 16939
spec 701 112 3587
spec 16940 17 16941
spec 16921 590 16942
spec 16905 583 16943
spec 16877 1 16944
* 903 435
s 16946
= 1097 16947
imp 16948 89
all 16949
imp 16950 89
* 1 16947
+ 16952 590
= 583 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16951 16958
imp 16959 89
= 2178 903
imp 16961 89
all 16962
imp 16963 89
= 6424 1043
imp 16965 89
all 16966
imp 16967 89
* 1043 583
s 16969
= 7 16970
imp 16971 89
all 16972
imp 16973 89
* 1 16970
+ 16975 5
= 590 16976
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 16974 16981
imp 16982 89
imp 16983 16875
imp 16968 16984
spec 16540 590 3587
spec 16985 583 16986
spec 92 938 3587
mp 16964 16987 16988
mp 16960 16989 3587
mp 16850 16945 16990
= 169 496
imp 16992 89
all 16993
imp 16994 89
* 1 496
+ 16996 17
= 435 16997
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 16995 17002
imp 17003 89
subst 17004 5 590 3587 3587
mp 16838 16991 17005
subst 16825 583 1 17006 3587
subst 16808 590 5 16809 17007
mp 285 3587 17008
intro 17009
mp 16482 16789 17010
intro 17011
dne 17012
intro 17013
intro 17014
gen 17015
gen 17016
mp 14949 3587 17017
mp 16270 17018 3587
intro 17019
mp 16273 16480 17020
intro 17021
mp 16276 16437 17022
intro 17023
mp 16435 16436 17024
intro 17025
intro 17026
mp 16299 3587 3587
intro 17028
intro 17029
mp 16301 3587 17030
intro 17031
dne 17032
mp 16299 17027 17033
intro 17034
mp 16270 3587 3587
intro 17036
intro 17037
mp 16301 3587 17038
intro 17039
dne 17040
mp 16270 17035 17041
intro 17042
mp 16302 17043 3587
mp 16401 3587 17044
intro 17045
gen 17046
mp 16304 3587 17047
intro 17048
dne 17049
mp 16374 3587 17050
intro 17051
gen 17052
mp 16307 16347 17053
intro 17054
dne 17055
intro 17056
mp 750 3587 3587
intro 17058
intro 17059
mp 833 3587 17060
intro 17061
dne 17062
mp 750 17057 17063
intro 17064
mp 831 3587 3587
intro 17066
intro 17067
mp 833 3587 17068
intro 17069
dne 17070
mp 831 17065 17071
intro 17072
mp 834 3587 3587
intro 17074
intro 17075
mp 836 3587 17076
intro 17077
dne 17078
mp 834 17073 17079
intro 17080
mp 836 3587 15556
intro 17082
dne 17083
mp 247 17081 17084
intro 17085
mp 837 17086 3587
mp 16282 3587 17087
intro 17088
gen 17089
mp 839 3587 17090
intro 17091
dne 17092
mp 16255 3587 17093
intro 17094
gen 17095
mp 842 3587 17096
intro 17097
dne 17098
intro 17099
gen 17100
gen 17101
mp 885 16228 17102
intro 17103
* 369 590
s 17105
= 7 17106
imp 17107 89
all 17108
imp 17109 89
* 1 17106
+ 17111 5
= 761 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
imp 17119 89
all 17120
imp 803 89
all 17122
imp 17123 89
= 894 259
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 257 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
all 17134
spec 406 583 3587
spec 17135 435 17136
spec 17124 5 17137
= 169 17106
imp 17139 89
all 17140
imp 17141 89
+ 17111 17
= 761 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17142 17148
imp 17149 89
* 632 761
s 17151
= 7 17152
imp 17153 89
all 17154
imp 17155 89
* 1 17152
+ 17157 5
= 794 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17156 17163
imp 17164 89
* 632 583
s 17166
= 169 17167
imp 17168 89
all 17169
imp 17170 89
* 1 17167
+ 17172 17
= 590 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17171 17178
imp 17179 89
= 7 17167
imp 17181 89
all 17182
imp 17183 89
+ 17172 5
= 590 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 104
imp 17180 17193
* 634 590
s 17195
= 169 17196
imp 17197 89
all 17198
imp 17199 89
* 1 17196
+ 17201 17
= 761 17202
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 17200 17207
imp 17208 89
= 7 17196
imp 17210 89
all 17211
imp 17212 89
+ 17201 5
= 761 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17213 17219
imp 17220 89
imp 17221 104
imp 17209 17222
all 17223
* 369 761
s 17225
= 169 17226
imp 17227 89
all 17228
imp 17229 89
* 1 17226
+ 17231 17
= 794 17232
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 17230 17237
imp 17238 89
= 7 17226
imp 17240 89
all 17241
imp 17242 89
+ 17231 5
= 794 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17243 17249
imp 17250 89
imp 17251 104
imp 17239 17252
all 17253
all 17254
= 894 533
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 531 17260
imp 17261 89
= 894 688
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 687 17267
imp 17268 89
imp 17269 104
imp 17262 17270
all 17271
all 17272
all 17273
spec 701 435 3587
spec 17274 127 17275
spec 17255 17 17276
spec 17224 1 17277
spec 17194 5 17278
imp 17165 17192
imp 1577 17280
imp 754 16632
all 17282
spec 17283 17 3587
spec 17281 1 17284
mp 1911 17285 3587
mp 17119 17286 3587
mp 15272 17279 17287
mp 15444 17288 3587
subst 17165 1 5 17289 3587
mp 17150 3587 17290
intro 17291
gen 17292
mp 17121 17138 17293
intro 17294
dne 17295
intro 17296
intro 17297
intro 17298
gen 17299
gen 17300
gen 17301
gen 17302
gen 17303
gen 17304
gen 17305
mp 828 17104 17306
intro 17307
imp 434 354
imp 315 17309
all 17310
+ 435 17
+ 17312 1
= 17313 5
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
imp 17320 89
imp 315 17321
imp 17322 89
imp 17323 89
all 17324
+ 1771 1
= 17326 5
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 357 17331
imp 17332 89
imp 17333 89
imp 315 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
spec 367 113 3587
spec 17339 5 17340
imp 803 266
imp 1372 17342
all 17343
all 17344
imp 17345 89
imp 1425 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 770 721
imp 754 17355
all 17356
all 17357
imp 17358 89
all 17359
imp 6153 354
imp 315 17361
all 17362
imp 803 721
imp 1372 17364
all 17365
all 17366
imp 17367 89
all 17368
imp 17369 89
imp 2679 17370
imp 17363 17371
imp 315 17372
imp 16631 721
imp 582 17374
all 17375
all 17376
imp 17377 89
all 17378
imp 17379 89
imp 2527 17380
imp 357 17381
imp 315 17382
all 17383
= 1035 592
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 589 17389
imp 17390 89
imp 17391 721
imp 582 17392
all 17393
all 17394
imp 17395 89
all 17396
imp 17397 89
imp 3738 17398
imp 357 17399
imp 315 17400
all 17401
all 17402
spec 734 127 3587
spec 17403 112 17404
spec 17384 17 17405
spec 17373 1 17406
mp 315 17407 3587
mp 17311 17408 3587
= 2139 17312
imp 17410 89
all 17411
imp 17412 89
= 1104 1771
imp 17414 89
all 17415
imp 17416 89
imp 17330 2679
imp 17417 17418
= 2184 17
imp 17420 89
all 17421
imp 17422 89
imp 108 2527
imp 17423 17424
all 17425
spec 125 127 3587
spec 17426 12254 17427
spec 17419 1 17428
= 12254 12254
spec 17411 5 3587
refl 12254
law 17432
mp 17430 17431 17433
intro 17434
mp 17413 17429 17435
mp 17317 17436 3587
mp 2593 17409 17437
imp 16631 266
imp 969 17439
all 17440
all 17441
imp 17442 89
imp 2165 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
= 633 16186
imp 17452 89
all 17453
imp 17454 89
* 1 16186
+ 17456 127
= 5 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17455 17462
imp 17463 89
= 127 16288
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 16286 17469
imp 17470 89
= 112 16288
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 16286 17476
imp 17477 89
imp 17471 17478
imp 1372 17479
all 17480
all 17481
imp 17482 89
imp 17464 17483
imp 17484 89
imp 17485 89
all 17486
imp 6153 487
imp 315 17488
all 17489
= 8 583
imp 17491 89
all 17492
imp 17493 89
imp 17494 568
imp 315 17495
all 17496
* 844 127
s 17498
= 169 17499
imp 17500 89
all 17501
imp 17502 89
* 1 17499
+ 17504 17
= 5 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17503 17510
imp 17511 89
= 435 592
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 589 17517
imp 17518 89
imp 17519 606
imp 969 17520
all 17521
all 17522
imp 17523 89
imp 17512 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 350 17529
imp 17497 17530
imp 564 17531
imp 350 439
imp 315 17533
all 17534
= 5 15437
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 15436 17540
imp 17541 89
= 583 763
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 760 17547
imp 17548 89
= 112 763
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 760 17554
imp 17555 89
imp 17549 17556
imp 582 17557
all 17558
all 17559
imp 17560 89
imp 17542 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 434 17566
imp 17535 17567
imp 430 17568
all 17569
spec 622 1 3587
spec 621 5 17571
spec 17570 112 17572
spec 17532 17 17573
mp 311 17574 3587
mp 17490 17575 3587
= 17326 17
imp 17577 89
all 17578
imp 17579 89
= 113 1771
imp 17581 89
all 17582
imp 17583 89
= 128 8842
imp 17585 89
all 17586
imp 17587 89
+ 8842 1
= 17589 5
imp 17590 89
all 17591
imp 17592 89
imp 17593 706
imp 17588 17594
imp 108 2593
imp 5770 17596
all 17597
spec 125 17 3587
spec 17598 17312 17599
spec 17595 5 17600
+ 17 435
= 17602 17312
spec 17582 435 3587
= 113 6133
spec 15 17 3587
spec 17605 435 17606
mp 17603 17604 17607
intro 17608
mp 17584 17601 17609
mp 17580 17610 3587
mp 117 17576 17611
imp 16654 266
imp 934 17613
all 17614
all 17615
imp 17616 89
imp 3007 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
spec 17623 1 3587
imp 803 17478
imp 1372 17627
all 17628
all 17629
imp 17630 89
imp 17464 17631
imp 17632 89
spec 17446 17 3587
mp 17464 3587 3587
= 435 16563
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
imp 16561 17640
imp 17641 89
= 127 16563
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 16561 17647
imp 17648 89
imp 17642 17649
imp 4891 17650
= 435 763
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
imp 760 17656
imp 17657 89
imp 17549 17658
imp 934 17659
all 17660
spec 17661 5 3587
spec 17651 1 17662
mp 1372 17663 3587
* 369 794
s 17665
= 7 17666
imp 17667 89
all 17668
imp 17669 89
* 1 17666
+ 17671 5
= 894 17672
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
imp 17670 17677
imp 17678 89
imp 17679 17642
imp 4891 17680
imp 16654 17549
imp 934 17682
all 17683
spec 17684 5 3587
spec 17681 1 17685
mp 1372 17686 3587
mp 803 17687 3587
mp 17471 17664 17688
intro 17689
intro 17690
gen 17691
gen 17692
mp 17630 17635 17693
intro 17694
mp 17633 17634 17695
intro 17696
mp 17448 17626 17697
intro 17698
intro 17699
mp 17482 3587 3587
intro 17701
intro 17702
mp 17484 3587 17703
intro 17704
dne 17705
mp 17482 17700 17706
intro 17707
intro 17635
intro 17709
mp 17484 3587 17710
intro 17711
dne 17712
mp 17464 17708 17713
intro 17714
mp 17485 17715 3587
mp 17625 3587 17716
intro 17717
gen 17718
mp 17487 17612 17719
intro 17720
dne 17721
mp 17451 3587 17722
intro 17723
gen 17724
mp 17360 17438 17725
intro 17726
dne 17727
intro 17728
mp 17317 3587 3587
intro 17730
intro 17731
mp 17319 3587 17732
intro 17733
dne 17734
mp 17317 17729 17735
intro 17736
mp 17311 3587 3587
intro 17738
intro 17739
mp 17319 3587 17740
intro 17741
dne 17742
mp 17311 17737 17743
intro 17744
mp 17320 3587 3587
intro 17746
intro 17747
mp 17322 3587 17748
intro 17749
dne 17750
mp 17320 17745 17751
intro 17752
mp 315 3587 3587
intro 17754
intro 17755
mp 17322 3587 17756
intro 17757
dne 17758
mp 315 17753 17759
intro 17760
mp 17323 17761 3587
mp 17354 3587 17762
intro 17763
gen 17764
mp 17325 17341 17765
intro 17766
dne 17767
gen 17768
gen 17769
gen 17770
gen 17771
mp 787 17308 17772
intro 17773
imp 770 17478
imp 6013 17775
all 17776
all 17777
imp 17778 89
all 17779
imp 17780 89
imp 350 17781
all 17782
spec 17782 5 3587
spec 92 5 3587
mp 9674 17784 17785
intro 17786
= 169 632
imp 17788 89
all 17789
imp 17790 89
imp 17791 17775
all 17792
all 17793
imp 17794 89
all 17795
imp 17796 89
imp 494 17797
imp 17782 17798
all 17799
imp 251 722
all 17801
all 17802
imp 17803 89
all 17804
imp 17805 89
imp 15726 17806
ind 17782
= 0 259
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 257 17813
imp 17814 89
imp 16295 17815
imp 251 17816
all 17817
all 17818
spec 17804 0 3587
imp 97 15318
imp 15759 17821
spec 15323 0 15324
spec 17822 5 17823
mp 251 17824 3587
spec 97 5 3587
mp 15726 17825 17826
mp 9669 16150 17827
intro 17828
dne 17829
intro 17830
intro 17831
gen 17832
gen 17833
mp 17819 17820 17834
intro 17835
intro 17836
mp 17807 17808 17837
mp 350 3587 3587
= 169 634
imp 17840 89
all 17841
imp 17842 89
imp 803 606
imp 17843 17844
all 17845
all 17846
imp 17847 89
all 17848
imp 17849 89
imp 16570 89
all 17851
imp 770 89
all 17853
imp 17854 89
= 794 259
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 257 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
all 17865
spec 406 435 3587
spec 17866 127 17867
spec 17855 5 17868
imp 16631 17556
imp 848 17870
all 17871
all 17872
imp 17873 89
all 17874
imp 17875 89
* 632 435
s 17877
= 169 17878
imp 17879 89
all 17880
imp 17881 89
* 1 17878
+ 17883 17
= 5 17884
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
imp 17882 17889
imp 17890 89
imp 17658 17556
imp 754 17892
all 17893
all 17894
imp 17895 89
imp 17891 17896
imp 17897 89
imp 17898 89
all 17899
= 302 435
imp 17901 89
all 17902
imp 17903 89
= 59 583
imp 17905 89
all 17906
imp 17907 89
imp 6153 17908
imp 315 17909
all 17910
* 634 583
s 17912
= 169 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 17
= 5 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
= 583 796
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 793 17931
imp 17932 89
= 112 796
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 793 17938
imp 17939 89
imp 17933 17940
imp 1372 17941
all 17942
all 17943
imp 17944 89
imp 17926 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 6153 17950
imp 17911 17951
imp 17904 17952
= 302 583
imp 17954 89
all 17955
imp 17956 89
= 59 590
imp 17958 89
all 17959
imp 17960 89
imp 350 17961
imp 315 17962
all 17963
= 5 17143
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
imp 17142 17969
imp 17970 89
= 590 16624
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 16622 17976
imp 17977 89
= 112 16624
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 16622 17983
imp 17984 89
imp 17978 17985
imp 582 17986
all 17987
all 17988
imp 17989 89
imp 17971 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17494 17995
imp 17964 17996
imp 17957 17997
all 17998
= 761 592
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 589 18004
imp 18005 89
imp 18006 606
imp 582 18007
all 18008
all 18009
imp 18010 89
imp 578 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 350 18016
imp 571 18017
imp 564 18018
all 18019
all 18020
spec 622 5 3587
spec 18021 112 18022
spec 17999 17 18023
spec 17953 1 18024
mp 430 18025 3587
= 8 590
imp 18027 89
all 18028
imp 18029 89
imp 18030 17908
imp 315 18031
spec 18032 1 3587
mp 315 18033 3587
imp 2593 108
imp 6308 18035
spec 125 1 3587
spec 124 112 18037
spec 18036 435 18038
mp 434 18039 3587
mp 8143 18040 3587
mp 17494 18034 18041
intro 18042
intro 18043
gen 18044
mp 442 18026 18045
= 2184 127
imp 18047 89
all 18048
imp 18049 89
imp 3738 108
imp 16771 18051
spec 124 583 18037
spec 18052 112 18053
* 632 590
s 18055
= 7 18056
imp 18057 89
all 18058
imp 18059 89
* 1 18056
+ 18061 5
= 761 18062
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
imp 18060 18067
imp 18068 89
= 8 761
imp 18070 89
all 18071
imp 18072 89
imp 18069 18073
= 8 794
imp 18075 89
all 18076
imp 18077 89
imp 803 18078
all 18079
= 8 894
imp 18081 89
all 18082
imp 18083 89
imp 17131 18084
all 18085
all 18086
spec 627 583 3587
spec 18087 435 18088
spec 18080 17 18089
spec 18074 1 18090
mp 16570 18091 3587
mp 18030 18054 18092
mp 18050 18093 3587
mp 434 18046 18094
imp 16654 17940
imp 10791 18096
all 18097
all 18098
imp 18099 89
all 18100
imp 18101 89
spec 18100 1 3587
= 5 435
imp 18104 89
= 583 17244
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 17243 18110
imp 18111 89
= 127 17244
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 17243 18117
imp 18118 89
imp 18112 18119
imp 4803 18120
= 435 16624
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 16622 18126
imp 18127 89
imp 17978 18128
imp 969 18129
all 18130
spec 18131 5 3587
spec 18121 1 18132
mp 754 18133 3587
* 369 894
s 18135
= 7 18136
imp 18137 89
all 18138
imp 18139 89
* 1 18136
+ 18141 5
= 1035 18142
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 18140 18147
imp 18148 89
imp 18149 18112
imp 4803 18150
imp 16678 17978
imp 969 18152
all 18153
spec 18154 5 3587
spec 18151 1 18155
mp 754 18156 3587
mp 16631 18157 3587
mp 17658 18134 18158
intro 18159
spec 16774 435 16775
spec 16781 435 16782
mp 848 18162 3587
mp 7914 18161 18163
mp 18105 18164 3587
mp 754 18160 18165
mp 17556 3587 18166
intro 18167
* 6 761
s 18169
= 169 18170
imp 18171 89
all 18172
imp 18173 89
* 1 18170
+ 18175 17
= 127 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 18174 18181
imp 18182 89
subst 5527 5 435 3587 5588
* 844 794
s 18185
= 7 18186
imp 18187 89
all 18188
imp 18189 89
* 1 18186
+ 18191 5
= 894 18192
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 18190 18197
imp 18198 89
* 938 761
s 18200
= 7 18201
imp 18202 89
all 18203
imp 18204 89
* 1 18201
+ 18206 5
= 127 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 18205 18212
imp 18213 89
= 633 18186
imp 18215 89
all 18216
imp 18217 89
+ 18191 127
= 894 18219
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 18218 18224
imp 18225 89
* 938 894
s 18227
= 902 18228
imp 18229 89
all 18230
imp 18231 89
* 1 18228
+ 18233 435
= 1035 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 18232 18239
imp 18240 89
= 7 18228
imp 18242 89
all 18243
imp 18244 89
+ 18233 5
= 1035 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18245 18251
imp 18252 89
imp 18253 10022
imp 18241 18254
* 903 1035
s 18256
= 169 18257
imp 18258 89
all 18259
imp 18260 89
* 1 18257
+ 18262 17
= 1156 18263
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
imp 18261 18268
imp 18269 89
= 7 18257
imp 18271 89
all 18272
imp 18273 89
+ 18262 5
= 1156 18275
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 18274 18280
imp 18281 89
imp 18282 104
imp 18270 18283
all 18284
* 369 1156
s 18286
= 169 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 17
= 1119 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
= 7 18287
imp 18301 89
all 18302
imp 18303 89
+ 18292 5
= 1119 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 18304 18310
imp 18311 89
imp 18312 104
imp 18300 18313
all 18314
all 18315
= 1148 533
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 531 18321
imp 18322 89
= 1148 688
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 687 18328
imp 18329 89
imp 18330 104
imp 18323 18331
all 18332
all 18333
all 18334
spec 701 794 3587
spec 18335 761 18336
spec 18316 435 18337
spec 18285 112 18338
spec 18255 1 18339
mp 18226 18340 3587
mp 18199 18341 3587
subst 18214 112 1 18342 3587
intro 18343
* 6 894
s 18345
= 169 18346
imp 18347 89
all 18348
imp 18349 89
* 1 18346
+ 18351 17
= 1035 18352
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
imp 18350 18357
imp 18358 89
subst 14614 435 5 18184 14675
subst 18359 5 435 18360 3587
mp 18199 18344 18361
subst 18183 435 5 18184 18362
mp 17556 3587 18363
intro 18364
mp 18105 18168 18365
intro 18366
dne 18367
intro 18368
intro 18369
gen 18370
gen 18371
mp 17873 18103 18372
intro 18373
intro 18374
mp 17895 3587 3587
intro 18376
intro 18377
mp 17897 3587 18378
intro 18379
dne 18380
mp 17895 18375 18381
intro 18382
mp 17891 3587 3587
intro 18384
intro 18385
mp 17897 3587 18386
intro 18387
dne 18388
mp 17891 18383 18389
intro 18390
mp 17898 18391 3587
mp 18102 3587 18392
intro 18393
gen 18394
mp 17900 18095 18395
intro 18396
dne 18397
mp 17876 3587 18398
intro 18399
gen 18400
mp 17852 17869 18401
intro 18402
dne 18403
mp 17850 3587 18404
intro 18405
gen 18406
mp 17780 17839 18407
intro 18408
dne 18409
intro 18410
= 25 168
imp 18412 89
all 18413
imp 18414 89
imp 186 108
imp 18415 18416
spec 124 193 18037
spec 18417 17 18418
spec 102 1 3587
mp 102 18419 18420
mp 494 18421 3587
mp 350 18411 18422
intro 18423
intro 18424
gen 18425
mp 17800 17838 18426
mp 17783 17787 18427
intro 18428
intro 18429
intro 18430
gen 18431
gen 18432
gen 18433
gen 18434
mp 735 17774 18435
intro 18436
+ 541 5
= 18438 435
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 687 18443
imp 18444 89
+ 541 17
= 18446 435
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 531 18451
imp 18452 89
= 736 17878
imp 18454 89
all 18455
imp 18456 89
* 17878 1
+ 18458 112
= 18459 583
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
= 7 17878
imp 18467 89
all 18468
imp 18469 89
+ 18458 5
= 18471 583
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18470 18476
imp 18477 89
imp 18478 5552
imp 18466 18479
* 17913 1
+ 18481 17
= 18482 590
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 17917 18487
imp 18488 89
= 7 17913
imp 18490 89
all 18491
imp 18492 89
+ 18481 5
= 18494 590
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18493 18499
imp 18500 89
imp 18501 104
imp 18489 18502
all 18503
= 658 761
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 657 18509
imp 18510 89
= 375 761
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 373 18516
imp 18517 89
imp 18518 104
imp 18511 18519
all 18520
all 18521
spec 677 127 3587
spec 18522 252 18523
spec 18504 5 18524
spec 18480 1 18525
+ 17883 5
= 583 18527
imp 18528 89
all 18529
imp 18530 89
imp 18531 89
imp 18470 18532
imp 18533 89
imp 18534 18478
* 585 1
+ 18536 5
= 18537 590
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 589 18542
imp 18543 89
imp 599 18544
all 18545
= 761 259
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 257 18551
imp 18552 89
= 389 761
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 257 18558
imp 18559 89
imp 18553 18560
all 18561
all 18562
spec 682 127 3587
spec 18563 112 18564
spec 18546 17 18565
spec 18535 5 18566
mp 540 18567 3587
mp 18453 18526 18568
spec 18535 1 18566
mp 695 18570 3587
mp 18445 18569 18571
intro 18572
intro 18573
gen 18574
gen 18575
gen 18576
gen 18577
gen 18578
mp 702 18437 18579
intro 18580
mp 257 3587 3587
intro 18582
intro 18583
mp 265 3587 18584
intro 18585
dne 18586
mp 257 3587 18587
mp 263 3587 3587
intro 18589
intro 18590
mp 265 3587 18591
intro 18592
dne 18593
spec 18448 1 3587
* 499 5
+ 18596 17
= 18597 1
subst 14679 127 259 3587 14785
= 18597 42
= 541 532
spec 66 253 3587
spec 18601 1 18602
refl 389
law 18604
subst 18600 388 258 18603 18605
subst 18598 259 127 18599 18606
mp 390 18595 18607
intro 18608
mp 18450 3587 18609
intro 18610
gen 18611
mp 262 18594 18612
intro 18613
dne 18614
mp 393 18588 18615
intro 18616
intro 18617
gen 18618
gen 18619
gen 18620
gen 18621
mp 683 18581 18622
intro 18623
imp 644 89
all 18625
+ 639 17
= 640 18627
= 5024 6133
imp 18629 9936
spec 14770 17 14771
spec 18630 639 18631
+ 12094 127
= 18633 1
+ 10976 112
+ 12094 112
= 18635 18636
imp 350 5552
imp 121 18638
spec 214 5 3587
spec 18639 1 18640
= 736 634
imp 18642 89
all 18643
imp 18644 89
+ 1376 112
= 18646 583
+ 10976 127
= 18648 583
imp 18649 204
imp 18647 18650
imp 8201 18651
+ 973 127
= 18653 590
+ 12422 435
= 18655 590
imp 18656 204
imp 18654 18657
imp 8332 18658
all 18659
= 2995 903
imp 18661 89
all 18662
imp 18663 89
+ 939 435
= 18665 761
+ 12337 17
= 18667 761
imp 18668 204
imp 18666 18669
imp 18664 18670
all 18671
all 18672
+ 904 112
= 18674 794
* 903 1
+ 18676 17
= 18677 794
imp 18678 204
imp 18675 18679
imp 9169 18680
all 18681
all 18682
all 18683
= 640 894
= 643 894
imp 18686 204
imp 18685 18687
imp 638 18688
all 18689
all 18690
all 18691
all 18692
spec 652 435 3587
spec 18693 127 18694
spec 18684 17 18695
spec 18673 112 18696
spec 18660 1 18697
spec 18652 5 18698
mp 18645 18699 3587
mp 644 18700 3587
mp 641 18701 3587
mp 108 18641 18702
= 18633 583
= 18635 583
imp 18705 350
imp 18704 18706
imp 8840 18707
+ 973 435
= 18709 590
+ 12422 127
= 18711 590
imp 18712 204
imp 18710 18713
imp 8967 18714
all 18715
+ 939 583
= 18717 761
imp 18718 18669
imp 9066 18719
all 18720
all 18721
spec 18684 112 18695
spec 18722 17 18723
spec 18716 5 18724
spec 18708 1 18725
mp 638 18726 3587
mp 641 18727 3587
mp 644 18728 3587
mp 204 18703 18729
subst 5527 5 1 18730 5588
subst 5592 1 5 18731 5703
refl 18627
law 18733
subst 18637 5 1 18732 18734
= 1 18646
refl 643
law 18737
subst 18736 643 435 3587 18738
subst 14663 643 18627 18735 18739
subst 18634 435 18627 18740 3587
mp 18628 18632 18741
mp 8669 3587 18742
intro 18743
gen 18744
mp 18626 3587 18745
intro 18746
dne 18747
mp 37 3587 18748
intro 18749
gen 18750
mp 661 3587 18751
intro 18752
dne 18753
intro 18754
mp 669 3587 3587
intro 18756
intro 18757
mp 671 3587 18758
intro 18759
dne 18760
mp 669 18755 18761
intro 18762
mp 373 3587 3587
intro 18764
intro 18765
mp 671 3587 18766
intro 18767
dne 18768
mp 373 18763 18769
intro 18770
mp 672 18771 3587
intro 18772
mp 662 3587 3587
intro 18774
intro 18775
mp 664 3587 18776
intro 18777
dne 18778
mp 662 18773 18779
intro 18780
mp 657 3587 3587
intro 18782
intro 18783
mp 664 3587 18784
intro 18785
dne 18786
mp 657 18781 18787
intro 18788
mp 665 18789 3587
intro 18790
intro 18791
gen 18792
gen 18793
gen 18794
gen 18795
mp 678 18624 18796
intro 18797
s 18633
+ 18799 1
= 18800 18633
imp 18801 89
all 18802
imp 18803 89
spec 181 640 3587
+ 18646 1
= 18806 18633
imp 18807 89
all 18808
imp 18809 89
= 18800 18646
imp 18811 89
all 18812
imp 18813 89
+ 12097 435
s 18815
+ 18816 1
+ 12093 127
= 18817 18818
imp 18819 89
all 18820
imp 18821 89
+ 18818 1
= 18823 5
imp 18824 89
all 18825
imp 18826 89
= 18817 5
imp 18828 89
all 18829
imp 18830 89
imp 18827 18831
imp 18822 18832
* 938 127
+ 18834 583
s 18835
+ 18836 1
= 18837 17
imp 18838 89
all 18839
imp 18840 89
= 18837 5
imp 18842 89
all 18843
imp 18844 89
imp 108 18845
imp 18841 18846
all 18847
s 640
spec 125 18849 3587
spec 18848 643 18850
spec 18833 640 18851
+ 12094 634
+ 18853 1
= 18854 18646
imp 18855 89
all 18856
imp 18857 89
= 18800 18853
imp 18859 89
all 18860
imp 18861 89
+ 12097 844
= 18817 18863
imp 18864 89
all 18865
imp 18866 89
+ 18863 1
= 18868 5
imp 18869 89
all 18870
imp 18871 89
imp 18872 18831
imp 18867 18873
+ 639 632
spec 18848 18875 18850
spec 18874 643 18876
+ 12094 632
+ 18878 1
= 18879 18853
imp 18880 89
all 18881
imp 18882 89
= 18800 18878
imp 18884 89
all 18885
imp 18886 89
+ 12097 634
= 18817 18888
imp 18889 89
all 18890
imp 18891 89
+ 18888 1
= 18893 5
imp 18894 89
all 18895
imp 18896 89
imp 18897 18831
imp 18892 18898
+ 639 369
spec 18848 18900 18850
spec 18899 18875 18901
= 18849 18900
= 18799 1
imp 18904 18831
spec 110 18849 3587
spec 18905 18900 18906
= 1 18878
addS 639 112
law 18909
refl 18900
law 18911
subst 18908 18900 18849 18910 18912
mp 18903 18907 18913
mp 18887 18902 18914
+ 12094 1
= 18916 12094
imp 18917 89
all 18918
imp 18919 89
+ 12097 1
= 18921 12097
imp 18922 89
all 18923
imp 18924 89
+ 12097 5
= 18893 18926
imp 18927 89
all 18928
imp 18929 89
imp 8685 18930
imp 18925 18931
+ 18834 1
= 18933 18834
imp 18934 89
all 18935
imp 18936 89
+ 18834 17
+ 18938 1
+ 18834 5
= 18939 18940
imp 18941 89
all 18942
imp 18943 89
imp 108 18944
imp 18937 18945
all 18946
+ 16946 1
= 18948 112
imp 18949 89
all 18950
imp 18951 89
+ 16946 17
+ 18953 1
= 18954 135
imp 18955 89
all 18956
imp 18957 89
imp 108 18958
imp 18952 18959
all 18960
all 18961
spec 144 639 3587
spec 18962 639 18963
spec 18947 369 18964
spec 18932 632 18965
spec 92 639 3587
mp 18920 18966 18967
mp 638 18968 3587
mp 18883 18915 18969
mp 18862 18877 18970
+ 1376 1
= 18972 18646
imp 18973 89
all 18974
imp 18975 89
= 18854 1376
imp 18977 89
all 18978
imp 18979 89
= 18868 12093
imp 18981 89
all 18982
imp 18983 89
+ 12093 1
= 18985 5
imp 18986 89
all 18987
imp 18988 89
imp 18989 18872
imp 18984 18990
+ 18834 938
+ 18992 1
= 18993 17
imp 18994 89
all 18995
imp 18996 89
= 18993 5
imp 18998 89
all 18999
imp 19000 89
imp 108 19001
imp 18997 19002
all 19003
spec 125 18875 3587
spec 19004 642 19005
spec 18991 643 19006
* 634 168
+ 19008 1
= 19009 1376
imp 19010 89
all 19011
imp 19012 89
= 18854 19008
imp 19014 89
all 19015
imp 19016 89
* 844 369
= 18868 19018
imp 19019 89
all 19020
imp 19021 89
+ 19018 1
= 19023 5
imp 19024 89
all 19025
imp 19026 89
imp 19027 18872
imp 19022 19028
* 632 6
spec 19004 19030 19005
spec 19029 642 19031
= 18875 19030
= 18853 1
imp 19034 18872
spec 110 18875 3587
spec 19035 19030 19036
= 1 19008
mulS 632 5
law 19039
refl 19030
law 19041
subst 19038 19030 18875 19040 19042
mp 19033 19037 19043
mp 19017 19032 19044
= 19023 973
imp 19046 89
all 19047
imp 19048 89
imp 15318 19049
imp 15481 19050
= 1097 938
imp 19052 89
all 19053
imp 19054 89
+ 10979 1
= 19056 939
imp 19057 89
all 19058
imp 19059 89
imp 108 19060
imp 19055 19061
all 19062
* 903 17
+ 19064 1
= 19065 148
imp 19066 89
all 19067
imp 19068 89
imp 108 19069
imp 8399 19070
all 19071
all 19072
spec 157 632 3587
spec 19073 632 19074
spec 19063 6 19075
spec 19051 1 19076
mp 15477 19077 15515
mp 186 19078 3587
mp 19013 19045 19079
mp 18980 19007 19080
= 643 643
spec 18974 17 3587
mp 19082 19083 18738
intro 19084
mp 18976 19081 19085
mp 18858 18971 19086
mp 18814 18852 19087
= 643 640
= 18646 1
imp 19090 18827
spec 110 643 3587
spec 19091 640 19092
= 1 18633
refl 640
law 19095
subst 19094 640 435 3587 19096
subst 19090 435 640 19097 3587
mp 19089 19093 19098
mp 18810 19088 19099
mp 18804 18805 19100
intro 19101
mp 186 19102 15713
intro 19103
dne 19104
intro 19105
intro 19106
intro 19107
gen 19108
gen 19109
gen 19110
gen 19111
gen 19112
gen 19113
mp 653 18798 19114
intro 19115
imp 5592 89
spec 210 1 3587
spec 209 5 19118
mp 204 19119 6362
imp 5552 121
spec 110 5 3587
spec 19121 1 19122
subst 5592 1 5 3587 5703
mp 104 19123 19124
mp 108 3587 19125
intro 19126
mp 19117 19120 19127
intro 19128
gen 19129
gen 19130
mp 631 19116 19131
intro 19132
+ 5 258
= 19134 127
spec 6306 258 3587
* 5 499
+ 17 19137
= 19138 1
= 25 42
spec 15 5 3587
spec 19140 258 19141
subst 19139 259 127 18599 19142
mp 19135 19136 19143
intro 19144
mp 6308 3587 19145
intro 19146
gen 19147
mp 262 18594 19148
intro 19149
dne 19150
intro 19151
gen 19152
gen 19153
gen 19154
gen 19155
mp 628 19133 19156
intro 19157
* 6 435
s 19159
* 19160 1
* 17878 17
s 19162
= 19161 19163
imp 19164 89
all 19165
imp 19166 89
imp 2422 19167
all 19168
imp 19169 89
all 19170
imp 204 439
imp 315 19172
all 19173
* 6 583
s 19175
* 19176 1
* 16557 17
s 19178
= 19177 19179
imp 19180 89
all 19181
imp 19182 89
imp 494 19183
all 19184
imp 19185 89
all 19186
imp 19187 89
imp 19174 19188
imp 430 19189
spec 513 17 3587
spec 19190 5 19191
mp 564 19192 3587
mp 571 19193 3587
+ 17883 112
= 5 19195
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
imp 18457 19200
imp 19201 89
imp 770 17556
imp 754 19203
all 19204
all 19205
imp 19206 89
imp 19202 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
s 18596
* 498 435
+ 19214 17
* 19213 19215
+ 435 19216
= 19217 533
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
imp 531 19222
imp 19223 89
* 17913 112
s 19225
* 17912 590
+ 19227 127
* 19226 19228
+ 590 19229
= 19230 592
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 589 19235
imp 19236 89
imp 599 19237
imp 582 19238
all 19239
all 19240
imp 19241 89
imp 19224 19242
imp 19243 89
s 388
* 252 127
+ 19246 5
* 19245 19247
+ 127 19248
spec 19210 19249 3587
= 25 498
imp 19251 89
all 19252
imp 19253 89
imp 121 16780
spec 175 5 3587
spec 19255 252 19256
= 128 498
imp 19258 89
all 19259
imp 19260 89
imp 2593 121
imp 8112 19262
imp 108 706
imp 6018 19264
all 19265
spec 125 5 3587
spec 19266 112 19267
spec 19263 252 19268
mp 7787 19269 3587
+ 16458 1
= 19271 498
imp 19272 89
all 19273
imp 19274 89
= 128 16458
imp 19276 89
all 19277
imp 19278 89
* 51 435
= 2139 19280
imp 19281 89
all 19282
imp 19283 89
+ 19280 1
= 19285 5
imp 19286 89
all 19287
imp 19288 89
imp 19289 2593
imp 19284 19290
= 1104 17
imp 19292 89
all 19293
imp 19294 89
imp 108 2679
imp 19295 19296
all 19297
spec 125 112 3587
spec 19298 12122 19299
spec 19291 252 19300
= 112 12122
imp 10022 2593
spec 110 112 3587
spec 19303 12122 19304
= 1 16458
spec 56 112 3587
refl 12122
law 19308
subst 19306 12122 112 19307 19309
mp 19302 19305 19310
mp 19279 19301 19311
= 19285 639
imp 19313 89
all 19314
imp 19315 89
imp 2593 19316
imp 10841 19317
= 302 634
imp 19319 89
all 19320
imp 19321 89
+ 12119 1
= 19323 1376
imp 19324 89
all 19325
imp 19326 89
imp 108 19327
imp 19322 19328
all 19329
= 19323 148
imp 19331 89
all 19332
imp 19333 89
imp 108 19334
imp 564 19335
all 19336
all 19337
spec 157 51 3587
spec 19338 168 19339
spec 19330 112 19340
spec 19318 112 19341
mp 10837 19342 10850
spec 92 112 3587
mp 9337 19343 19344
mp 19275 19312 19345
mp 19261 19270 19346
mp 19254 19257 19347
mp 531 3587 19348
* 1 19247
+ 19350 127
* 19351 253
+ 19352 5
= 19249 19353
spec 19219 19351 3587
s 541
* 19356 19215
+ 435 19357
* 1 19215
+ 19359 435
* 19360 499
+ 19361 17
= 19358 19362
s 18458
* 17877 583
+ 19365 5
* 19364 19366
+ 583 19367
* 1 19366
+ 19369 583
* 19370 17878
+ 19371 5
= 19368 19372
all 19373
s 18481
* 17912 17
+ 19376 5
* 19375 19377
+ 17 19378
* 1 19377
+ 19380 17
* 19381 17913
+ 19382 5
= 19379 19383
all 19384
all 19385
spec 526 252 3587
spec 19386 127 19387
spec 19374 5 19388
spec 19363 1 19389
mp 19354 19355 19390
intro 19391
mp 19221 19349 19392
intro 19393
mp 19224 3587 19394
= 18536 19229
imp 19396 89
all 19397
imp 19398 89
* 17106 1
= 19400 5
imp 19401 89
all 19402
imp 19403 89
+ 761 5
= 19405 17143
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 17142 19410
imp 19411 89
imp 19404 19412
imp 17150 19413
+ 19365 112
* 19163 19415
= 169 17152
imp 19417 89
all 19418
imp 19419 89
+ 17157 17
= 794 19421
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 19420 19426
imp 19427 89
* 17152 1
= 19429 5
imp 19430 89
all 19431
imp 19432 89
+ 794 5
= 19434 19421
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
imp 19420 19439
imp 19440 89
imp 19433 19441
imp 19428 19442
all 19443
= 169 17666
imp 19445 89
all 19446
imp 19447 89
+ 17671 17
= 894 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19448 19454
imp 19455 89
* 17666 1
= 19457 5
imp 19458 89
all 19459
imp 19460 89
+ 894 5
= 19462 19449
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 19448 19467
imp 19468 89
imp 19461 19469
imp 19456 19470
all 19471
all 19472
= 1035 533
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 531 19478
imp 19479 89
+ 1035 5
= 19481 533
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 531 19486
imp 19487 89
imp 545 19488
imp 19480 19489
all 19490
all 19491
all 19492
spec 559 583 3587
spec 19493 435 19494
spec 19473 5 19495
spec 19444 1 19496
spec 19414 19416 19497
mp 599 19498 3587
= 18536 19226
imp 19500 89
all 19501
imp 19502 89
* 844 590
s 19504
* 19505 127
s 19506
= 19400 19507
imp 19508 89
all 19509
imp 19510 89
* 19507 5
= 19400 19512
imp 19513 89
all 19514
imp 19515 89
imp 19511 19516
= 19429 17
imp 19518 89
all 19519
imp 19520 89
= 19429 69
imp 19522 89
all 19523
imp 19524 89
imp 19521 19525
all 19526
spec 335 19160 3587
spec 19527 19163 19528
spec 19517 19415 19529
* 6 590
s 19531
* 19532 1
= 19533 19507
imp 19534 89
all 19535
imp 19536 89
imp 2674 19537
spec 19538 5 3587
mp 582 19539 3587
mp 19503 19530 19540
mp 19399 19499 19541
intro 19542
intro 19543
gen 19544
gen 19545
mp 19241 19395 19546
intro 19547
mp 19244 19250 19548
intro 19549
mp 19212 3587 19550
intro 19551
gen 19552
mp 19171 19194 19553
intro 19554
dne 19555
intro 19556
intro 19557
intro 19558
gen 19559
gen 19560
gen 19561
gen 19562
mp 623 19158 19563
intro 19564
mp 531 3587 3587
intro 19566
intro 19567
mp 539 3587 19568
intro 19569
dne 19570
mp 531 3587 19571
mp 537 3587 3587
intro 19573
intro 19574
mp 539 3587 19575
intro 19576
dne 19577
+ 583 17
= 19579 19195
imp 19580 89
all 19581
imp 19582 89
= 18458 17
imp 19584 89
all 19585
+ 17918 127
= 1467 19587
imp 19588 89
all 19589
imp 19590 89
* 8 17878
+ 19592 112
= 19579 19593
spec 19589 8 3587
* 18 17913
+ 19596 127
= 6133 19597
* 5 17878
+ 19599 112
subst 3761 583 19600 3587 3768
* 17 17913
+ 19602 127
+ 19603 1
= 19604 19597
* 17913 5
= 1 19606
refl 18458
law 19608
subst 19607 18458 17 3587 19609
subst 8692 17 18458 19610 8694
+ 19603 19606
= 19612 1
* 1 12689
+ 7250 112
+ 12690 19615
+ 5 19616
+ 7262 19617
+ 19614 19618
+ 1 19619
= 1 19597
= 19597 1
+ 12690 7250
+ 5 19623
+ 7262 19624
+ 19614 19625
+ 1 19626
+ 19627 112
+ 12710 10043
+ 17 19629
+ 10667 19630
+ 13901 19631
+ 5 19632
+ 19633 127
= 19634 1
+ 19626 112
+ 1 19636
+ 19632 127
+ 5 19638
= 19639 8
= 19638 1
+ 19625 112
+ 19614 19642
+ 19631 127
+ 13901 19644
+ 13901 1
= 19645 19646
= 19644 1
+ 19624 112
+ 7262 19649
+ 19630 127
+ 10667 19651
+ 10667 1
= 19652 19653
= 19651 1
+ 19623 112
+ 5 19656
+ 19629 127
+ 17 19658
= 19659 25
+ 19629 1
+ 10043 1
+ 12710 19662
= 19661 19663
+ 12847 5
+ 19665 1
+ 12847 8
= 19666 19667
all 19668
spec 23 12690 3587
spec 19669 7250 19670
spec 19664 112 19671
refl 19657
law 19673
subst 19660 19656 19616 19672 19674
+ 19630 1
+ 17 19661
= 19676 19677
+ 112 8
= 159 19679
all 19680
spec 23 5 3587
spec 19681 19623 19682
spec 19678 112 19683
subst 19655 19657 19617 19675 19684
refl 19650
law 19686
subst 19654 19649 19617 19685 19687
+ 19631 1
+ 10667 19676
= 19689 19690
+ 10669 5
+ 19692 1
+ 10669 8
= 19693 19694
all 19695
spec 23 7262 3587
spec 19696 19624 19697
spec 19691 112 19698
subst 19648 19650 19618 19688 19699
refl 19643
law 19701
subst 19647 19642 19618 19700 19702
+ 19632 1
+ 13901 19689
= 19704 19705
+ 13907 5
+ 19707 1
+ 13907 8
= 19708 19709
all 19710
spec 23 19614 3587
spec 19711 19625 19712
spec 19706 112 19713
subst 19641 19643 19619 19703 19714
refl 19637
law 19716
subst 19640 19636 19619 19715 19717
+ 19633 1
+ 5 19704
= 19719 19720
spec 23 1 3587
spec 22 19626 19722
spec 19721 112 19723
subst 19635 19637 19620 19718 19724
= 19597 5024
= 19596 1
+ 12689 435
+ 51 19728
* 13 19729
+ 5 17
+ 12683 583
+ 51 19732
* 19731 19733
= 19734 1
+ 19614 7262
+ 1 19736
+ 19737 19624
+ 13901 10667
+ 5 19739
+ 19740 19630
= 19741 1
+ 19736 19624
+ 1 19743
+ 19739 19630
+ 5 19745
= 19746 8
+ 19739 1
+ 13901 19653
= 19748 19749
spec 19711 7262 19712
spec 19750 19624 19751
refl 19744
law 19753
subst 19747 19743 19626 19752 19754
+ 19740 1
+ 5 19748
= 19756 19757
spec 22 19736 19722
spec 19758 19624 19759
subst 19742 19744 19627 19755 19760
* 1 19729
* 5 19729
+ 19762 19763
* 5 19733
* 17 19733
+ 19765 19766
= 19767 1
+ 19737 19763
+ 19740 19766
= 19770 19756
= 19766 1
* 5 19728
+ 9917 19773
* 17 51
* 17 19732
+ 19775 19776
= 19777 1
+ 5 19773
+ 17 19776
= 19780 25
+ 12683 1
* 17 19782
+ 12710 70
= 19783 19784
spec 13849 12689 13850
spec 19785 435 19786
refl 19779
law 19788
subst 19781 19773 19623 19787 19789
+ 1 19776
= 19777 19791
spec 53 5 3587
refl 19774
law 19794
subst 19792 9917 5 19793 19795
subst 19778 19779 19624 19790 19796
* 17 302
+ 19775 70
= 19798 19799
spec 13849 51 13850
spec 19800 19728 19801
subst 19772 19774 19624 19797 19802
refl 19769
law 19804
subst 19771 19763 19624 19803 19805
+ 1 19766
= 19767 19807
= 19765 1
* 1 19728
+ 52 19810
* 5 19732
+ 9917 19812
= 19813 1
+ 1 19810
+ 5 19812
= 19816 8
* 5 19782
+ 13901 59
= 19818 19819
spec 74 1 3587
spec 73 12689 19821
spec 19820 435 19822
refl 19815
law 19824
subst 19817 19810 19736 19823 19825
+ 1 19812
= 19813 19827
refl 19811
law 19829
subst 19828 52 1 9920 19830
subst 19814 19815 19737 19826 19831
* 5 302
+ 9917 59
= 19833 19834
spec 73 51 19821
spec 19835 19728 19836
subst 19809 19811 19737 19832 19837
refl 19764
law 19839
subst 19808 19762 19737 19838 19840
subst 19768 19769 19738 19806 19841
* 19731 1
+ 59 70
= 19843 19844
spec 80 1 3587
spec 79 5 19846
spec 19845 19729 19847
subst 19735 19764 19738 19842 19848
subst 19735 19738 19627 19761 19849
* 13 17878
* 19731 17913
= 19852 19843
= 17913 1
+ 19728 51
+ 19732 51
= 19856 1
+ 12689 3762
+ 12683 302
+ 51 19782
= 19859 19860
+ 12712 8
+ 12712 1
+ 5 19863
= 19862 19864
all 19865
spec 34 12689 3587
spec 19866 51 19867
spec 19861 435 19868
+ 12689 3628
+ 12683 4784
= 19871 19782
refl 19870
law 19873
subst 19872 3628 3762 11948 19874
+ 19732 1
+ 12683 1104
= 19876 19877
+ 12712 5
+ 19879 1
= 19880 19862
all 19881
spec 23 12689 3587
spec 19882 435 19883
spec 19878 51 19884
subst 19857 19870 19858 19875 19885
subst 19857 19858 19729 19869 19886
s 19728
= 1 19856
+ 19728 0
s 19890
+ 19732 0
s 19892
= 19893 193
add0 19728
law 19895
refl 19891
law 19897
subst 19894 19890 19728 19896 19898
addS 19728 0
law 19900
subst 19857 19891 19888 19899 19901
refl 19855
law 19903
subst 19889 19855 19888 19902 19904
= 17913 193
= 17912 1
* 3631 435
* 3762 583
= 19909 1
+ 435 12689
spec 11946 12689 11947
+ 19280 12689
* 51 583
+ 19914 12683
+ 1 12683
= 19915 19916
spec 56 435 3587
refl 19913
law 19919
subst 19917 19280 435 19918 19920
= 13856 13858
spec 12183 127 12184
spec 19922 435 19923
subst 19910 19913 19911 19921 19924
subst 19910 19911 19728 19912 19925
= 17912 10035
= 634 1
s 9744
= 11952 193
add0 127
law 19931
refl 19929
law 19933
subst 19930 9744 127 19932 19934
addS 127 0
law 19936
subst 3630 19929 632 19935 19937
subst 3629 3627 632 19938 3658
subst 19928 3627 3631 3655 19939
refl 17877
law 19941
subst 19927 632 3631 19940 19942
subst 19907 19908 19728 19926 19943
refl 17878
law 19945
subst 19906 17877 19728 19944 19946
subst 19854 19888 19855 19905 19947
subst 19854 19855 19729 19887 19948
refl 19851
law 19950
subst 19853 17878 19729 19949 19951
= 19596 17918
spec 19140 1 19141
refl 19592
law 19955
subst 19953 8 13 19954 19956
subst 19727 19851 19730 19952 19957
subst 19727 19730 19627 19850 19958
refl 19593
law 19960
subst 19726 19592 19627 19959 19961
subst 19622 19628 19620 19725 19962
subst 19621 19593 19620 19963 19961
+ 19617 19737
+ 10043 127
+ 12710 19966
+ 17 19967
+ 19968 19740
= 19969 1
+ 7262 19616
+ 19614 19971
+ 1 19972
+ 5 19973
+ 10667 19967
+ 13901 19975
+ 5 19976
+ 17 19977
= 19978 1
+ 5 19972
+ 1 19980
+ 17 19976
+ 5 19982
= 19983 8
= 19982 1
+ 5 19971
+ 19614 19986
+ 17 19975
+ 13901 19988
= 19989 19646
+ 17 19653
+ 10667 25
= 19991 19992
+ 5 113
= 19679 19994
all 19995
spec 34 5 3587
spec 19996 7262 19997
spec 19993 19616 19998
refl 19987
law 20000
subst 19990 19986 19618 19999 20001
+ 17 19646
+ 13901 25
= 20003 20004
spec 19996 19614 19997
spec 20005 19971 20006
subst 19985 19987 19619 20002 20007
refl 19981
law 20009
subst 19984 19980 19619 20008 20010
spec 19996 1 19997
spec 32 19972 20012
subst 19979 19981 19620 20011 20013
+ 19616 19737
+ 5 20015
+ 19967 19740
+ 17 20017
= 20018 25
= 20017 1
+ 7262 19615
+ 19614 20021
+ 1 20022
+ 12690 20023
+ 10667 19966
+ 13901 20025
+ 5 20026
+ 12710 20027
= 20028 1
+ 12690 20022
+ 1 20030
+ 12710 20026
+ 5 20032
= 20033 8
= 20032 1
+ 12690 20021
+ 19614 20036
+ 12710 20025
+ 13901 20038
= 20039 19646
+ 12710 19653
+ 12710 1
+ 10667 20042
= 20041 20043
+ 12847 1
+ 5 20045
= 19667 20046
all 20047
spec 34 12690 3587
spec 20048 7262 20049
spec 20044 19615 20050
refl 20037
law 20052
subst 20040 20036 19971 20051 20053
+ 12710 19646
+ 13901 20042
= 20055 20056
spec 20048 19614 20049
spec 20057 20021 20058
subst 20035 20037 19972 20054 20059
refl 20031
law 20061
subst 20034 20030 19972 20060 20062
+ 12710 8
+ 5 20042
= 20064 20065
spec 20048 1 20049
spec 20066 20022 20067
subst 20029 20031 19973 20063 20068
+ 19615 19737
+ 12690 20070
+ 19966 19740
+ 12710 20072
= 20073 20042
= 20072 1
+ 7262 112
+ 19614 20076
+ 1 20077
+ 7250 20078
+ 10667 127
+ 13901 20080
+ 5 20081
+ 10043 20082
= 20083 1
+ 7250 20077
+ 1 20085
+ 10043 20081
+ 5 20087
= 20088 8
= 20087 1
+ 7250 20076
+ 19614 20091
+ 10043 20080
+ 13901 20093
= 20094 19646
+ 10043 19653
+ 10667 19662
= 20096 20097
+ 12212 8
+ 5 12228
= 20099 20100
all 20101
spec 34 7250 3587
spec 20102 7262 20103
spec 20098 112 20104
refl 20092
law 20106
subst 20095 20091 20021 20105 20107
+ 10043 19646
+ 13901 19662
= 20109 20110
spec 20102 19614 20103
spec 20111 20076 20112
subst 20090 20092 20022 20108 20113
refl 20086
law 20115
subst 20089 20085 20022 20114 20116
+ 10043 8
+ 5 19662
= 20118 20119
spec 20102 1 20103
spec 20120 20077 20121
subst 20084 20086 20023 20117 20122
+ 112 19737
+ 7250 20124
+ 127 19740
+ 10043 20126
= 20127 19662
= 20126 1
+ 112 19736
+ 1 20130
+ 127 19739
+ 5 20132
= 20133 8
= 20132 1
+ 112 7262
+ 19614 20136
+ 127 10667
+ 13901 20138
= 20139 19646
= 128 5024
spec 15 112 3587
spec 20141 7262 20142
refl 20137
law 20144
subst 20140 20136 20076 20143 20145
+ 127 19646
+ 13901 128
= 20147 20148
+ 435 8
+ 5 2139
= 20150 20151
all 20152
spec 34 112 3587
spec 20153 19614 20154
spec 20149 7262 20155
subst 20135 20137 20077 20146 20156
refl 20131
law 20158
subst 20134 20130 20077 20157 20159
+ 5 128
= 12256 20161
spec 20153 1 20154
spec 20162 19736 20163
subst 20129 20131 20078 20160 20164
refl 20125
law 20166
subst 20128 20124 20078 20165 20167
+ 19966 1
+ 10043 128
= 20169 20170
+ 12212 5
+ 20172 1
= 20173 20099
all 20174
spec 23 7250 3587
spec 20175 112 20176
spec 20171 19737 20177
subst 20075 20125 20079 20168 20178
subst 20075 20079 20023 20123 20179
refl 20071
law 20181
subst 20074 20070 20023 20180 20182
+ 19967 1
+ 12710 20169
= 20184 20185
spec 19669 19615 19670
spec 20186 19737 20187
subst 20020 20071 20024 20183 20188
subst 20020 20024 19973 20069 20189
refl 20016
law 20191
subst 20019 20015 19973 20190 20192
+ 19968 1
+ 17 20184
= 20194 20195
spec 19681 19616 19682
spec 20196 19737 20197
subst 19970 20016 19974 20193 20198
subst 19970 19974 19620 20014 20199
+ 19617 18458
+ 19968 19606
= 20202 20194
= 19606 1
* 19729 1
* 19733 5
= 20206 1
* 19728 1
+ 55 20208
* 19732 5
+ 233 20210
= 20211 1
+ 1 20208
+ 5 20210
= 20214 8
= 20210 1
* 12689 1
+ 20217 6985
* 12683 5
+ 20219 7328
= 20220 1
+ 19614 6985
+ 13901 7328
= 20223 19646
refl 20222
law 20225
subst 20224 6985 7262 13224 20226
= 20220 13865
= 20219 1
* 127 7262
* 435 10667
= 20231 1
* 7248 435
spec 7315 435 7316
* 5590 435
* 3358 583
= 20236 10035
refl 20235
law 20238
subst 20237 5590 7248 7287 20239
= 1 20236
spec 7327 435 7334
subst 20241 20235 20230 20242 20239
subst 20232 20235 20233 20240 20243
subst 20232 20233 19614 20234 20244
* 127 6985
* 435 7328
= 20247 6985
refl 20246
law 20249
subst 20248 6985 7262 13224 20250
spec 14073 1 14074
subst 20229 20246 20230 20251 20252
subst 20229 20230 19614 20245 20253
refl 20218
law 20255
subst 20228 20217 19614 20254 20256
subst 20221 20222 19736 20227 20257
* 19732 1
+ 14071 10015
= 20259 20260
* 19879 1
+ 14097 59
= 20262 20263
all 20264
spec 80 12689 3587
spec 20265 435 20266
spec 20261 1 20267
subst 20216 20218 19736 20258 20268
refl 20213
law 20270
subst 20215 20208 19736 20269 20271
+ 1 20210
= 20211 20273
refl 20209
law 20275
subst 20274 55 1 13867 20276
subst 20212 20213 19737 20272 20277
* 19733 1
+ 55 20259
= 20279 20280
spec 12183 19728 12184
spec 20281 1 20282
subst 20207 20209 19737 20278 20283
= 19606 64
subst 20285 17878 19729 19949 19609
subst 20204 20205 19737 20284 20286
refl 20201
law 20288
subst 20203 18458 19737 20287 20289
+ 1 19606
= 19612 20291
= 19603 1
= 19603 5024
= 19602 1
= 19602 70
refl 19599
law 20297
subst 20296 17878 19729 19949 20298
subst 20295 19763 19624 19803 20299
refl 19600
law 20301
subst 20294 19599 19624 20300 20302
subst 20293 19649 19617 19685 20303
+ 19600 18458
refl 20305
law 20306
subst 20292 19600 19617 20304 20307
subst 19613 20201 19965 20290 20308
subst 19613 19965 19620 20200 20309
subst 19613 19620 19593 19964 20310
subst 19605 18458 17 19611 20311
subst 19598 19600 583 19601 20312
mp 19594 19595 20313
intro 20314
mp 19591 3587 20315
intro 20316
gen 20317
mp 19586 3587 20318
intro 20319
dne 20320
mp 19583 3587 20321
intro 20322
gen 20323
mp 536 19578 20324
intro 20325
dne 20326
mp 550 19572 20327
intro 20328
intro 20329
intro 20330
gen 20331
gen 20332
gen 20333
gen 20334
gen 20335
mp 560 19565 20336
intro 20337
+ 3188 17
* 737 20339
+ 112 20340
= 20341 1
* 1 10029
* 112 112
* 17 20344
* 1 20345
+ 17 10029
+ 5 20347
+ 20346 20348
+ 20343 20349
+ 12679 20350
+ 64 20351
* 5 20339
+ 20353 112
* 20354 632
+ 20355 17
= 1 20356
= 20356 1
+ 20346 20347
+ 20343 20359
+ 12679 20360
+ 64 20361
+ 20362 5
* 112 127
* 5 20364
* 127 127
* 112 20366
* 5 20367
+ 112 20364
+ 20368 20369
+ 20365 20370
+ 12723 20371
+ 7254 20372
+ 20373 17
= 20374 1
+ 20361 5
+ 64 20376
+ 20372 17
+ 7254 20378
= 20379 13427
= 20378 1
+ 20360 5
+ 12679 20382
+ 20371 17
+ 12723 20384
= 20385 12752
= 20384 1
+ 20359 5
+ 20343 20388
+ 20370 17
+ 20365 20390
+ 20365 1
= 20391 20392
= 20390 1
+ 20347 5
+ 20346 20395
+ 20369 17
+ 20368 20397
+ 20368 1
= 20398 20399
= 20397 1
+ 5 10029
+ 17 20402
+ 112 25
+ 17 113
= 20404 20405
all 20162
spec 34 17 3587
spec 20407 5 20408
spec 20406 10029 20409
+ 17 13405
+ 20364 17
+ 112 20412
= 20413 113
+ 20364 1
+ 1 20364
= 20415 20416
spec 15 10029 3587
spec 20417 5 20418
refl 20411
law 20420
subst 20414 13405 20402 20419 20421
+ 20369 1
+ 112 20415
= 20423 20424
spec 12258 10029 12259
spec 20425 5 20426
subst 20401 20411 20403 20422 20427
subst 20401 20403 20348 20410 20428
refl 20396
law 20430
subst 20400 20395 20348 20429 20431
+ 20370 1
+ 20368 20423
= 20433 20434
* 435 435
* 127 20436
* 17 20437
+ 20438 5
+ 20439 1
+ 20438 8
= 20440 20441
all 20442
spec 23 20346 3587
spec 20443 20347 20444
spec 20435 5 20445
subst 20394 20396 20349 20432 20446
refl 20389
law 20448
subst 20393 20388 20349 20447 20449
+ 20371 1
+ 20365 20433
= 20451 20452
* 17 12689
+ 20454 5
+ 20455 1
+ 20454 8
= 20456 20457
all 20458
spec 23 20343 3587
spec 20459 20359 20460
spec 20453 5 20461
subst 20387 20389 20350 20450 20462
refl 20383
law 20464
subst 20386 20382 20350 20463 20465
+ 20372 1
+ 12723 20451
= 20467 20468
spec 13128 20360 13129
spec 20469 5 20470
subst 20381 20383 20351 20466 20471
refl 20377
law 20473
subst 20380 20376 20351 20472 20474
+ 20373 1
+ 7254 20467
= 20476 20477
spec 14324 20361 14325
spec 20478 5 20479
subst 20375 20377 20352 20475 20480
= 20356 42
= 20355 1
+ 20343 17
+ 64 20484
+ 51 112
* 20485 20486
+ 20365 112
+ 7254 20488
* 20489 3631
= 20490 1
+ 64 12679
+ 20492 20360
+ 7254 12723
+ 20494 1
+ 7254 12752
= 20495 20496
spec 14324 12679 14325
spec 20497 20360 20498
* 64 20486
* 20484 20486
+ 20500 20501
* 7254 3631
* 20488 3631
+ 20503 20504
= 20505 1
+ 20492 20501
+ 20494 20504
= 20508 20495
= 20504 1
+ 20343 20346
+ 20511 20347
+ 20365 20368
+ 20513 1
+ 20365 20399
= 20514 20515
spec 20459 20346 20460
spec 20516 20347 20517
* 20343 20486
* 17 20486
+ 20519 20520
* 20365 3631
* 112 3631
+ 20522 20523
= 20524 1
+ 20511 20520
+ 20513 20523
= 20527 20514
= 20523 1
+ 19775 10029
* 112 51
+ 20531 20364
= 20532 20416
spec 53 17 3587
refl 20530
law 20535
subst 20533 19775 17 20534 20536
* 112 302
+ 20531 324
= 20538 20539
* 127 8
+ 4243 5590
= 20541 20542
all 20543
spec 74 17 3587
spec 20544 51 20545
spec 20540 112 20546
subst 20529 20530 20347 20537 20547
refl 20526
law 20549
subst 20528 20520 20347 20548 20550
+ 1 20523
= 20524 20552
= 20522 1
* 20343 51
* 20343 112
+ 20555 20556
* 20365 51
* 20365 127
+ 20558 20559
= 20560 1
+ 20343 20556
+ 20365 20559
= 20563 20392
= 20559 1
* 10029 112
* 1 20566
* 20364 127
* 5 20568
= 20569 59
* 20364 1
* 112 5590
= 20571 20572
* 4243 1
= 20574 7341
all 20575
spec 86 17 3587
spec 20576 112 20577
spec 20573 112 20578
refl 20567
law 20580
subst 20570 20566 20345 20579 20581
* 20365 1
* 5 20571
= 20583 20584
spec 85 10029 7258
spec 20585 112 20586
subst 20565 20567 20346 20582 20587
refl 20562
law 20589
subst 20564 20556 20346 20588 20590
+ 1 20559
= 20560 20592
spec 53 20343 3587
refl 20557
law 20595
subst 20593 20555 20343 20594 20596
subst 20561 20562 20511 20591 20597
* 20365 302
+ 20558 20583
= 20599 20600
* 20454 8
* 20454 5
* 20454 1
+ 20603 20604
= 20602 20605
all 20606
spec 74 20343 3587
spec 20607 51 20608
spec 20601 112 20609
subst 20554 20557 20511 20598 20610
refl 20521
law 20612
subst 20553 20519 20511 20611 20613
subst 20525 20526 20512 20551 20614
* 20488 1
+ 20583 324
= 20616 20617
* 20455 1
+ 20604 59
= 20619 20620
all 20621
spec 80 20343 3587
spec 20622 17 20623
spec 20618 20486 20624
subst 20510 20521 20512 20615 20625
subst 20510 20512 20360 20518 20626
refl 20507
law 20628
subst 20509 20501 20360 20627 20629
+ 1 20504
= 20505 20631
= 20503 1
* 64 51
+ 20634 13356
* 7254 51
+ 20636 13359
= 20637 1
+ 64 13356
+ 7254 13359
= 20640 13427
refl 20639
law 20642
subst 20641 13356 12679 13397 20643
+ 1 13359
= 20637 20645
spec 53 64 3587
refl 20635
law 20648
subst 20646 20634 64 20647 20649
subst 20638 20639 20492 20644 20650
* 7254 302
+ 20636 7255
= 20652 20653
spec 14288 51 14289
spec 20654 112 20655
subst 20633 20635 20492 20651 20656
refl 20502
law 20658
subst 20632 20500 20492 20657 20659
subst 20506 20507 20493 20630 20660
* 20489 1
+ 7255 20616
= 20662 20663
spec 13409 20484 13410
spec 20664 20486 20665
subst 20491 20502 20493 20661 20666
subst 20491 20493 20362 20499 20667
* 20485 369
* 20489 632
= 20670 20662
= 632 1
+ 112 51
spec 20141 51 20142
= 1 3627
= 3627 1
s 9711
= 19929 193
add0 112
law 20679
refl 20677
law 20681
subst 20678 9711 112 20680 20682
addS 112 0
law 20684
subst 20676 20677 369 20683 20685
refl 20673
law 20687
subst 20675 20673 369 20686 20688
subst 20672 20673 20486 20674 20689
refl 20669
law 20691
subst 20671 369 20486 20690 20692
* 1 632
= 20355 20694
= 20354 1
+ 64 20343
+ 20697 17
+ 7254 20365
+ 20699 1
+ 7254 20392
= 20700 20701
spec 14324 20343 14325
spec 20702 17 20703
= 20354 6133
= 20353 1
* 1 20402
* 5 25
+ 7254 59
= 20708 20709
spec 73 5 19821
spec 20710 10029 20711
= 20353 59
= 20339 1
= 20339 42
= 5590 7248
spec 66 112 3587
spec 20716 17 20717
refl 516
law 20719
subst 20715 419 10029 20718 20720
subst 20714 13405 20402 20419 20721
refl 519
law 20723
subst 20713 516 20402 20722 20724
subst 20706 20707 20697 20712 20725
refl 520
law 20727
subst 20705 519 20697 20726 20728
subst 20696 20698 20485 20704 20729
refl 521
law 20731
subst 20695 520 20485 20730 20732
subst 20483 20669 20487 20693 20733
subst 20483 20487 20362 20668 20734
refl 522
law 20736
subst 20482 521 20362 20735 20737
subst 20358 20363 20352 20481 20738
subst 20357 522 20352 20739 20737
+ 20346 20402
+ 20343 20741
+ 12679 20742
+ 64 20743
+ 17 20744
+ 17 20364
+ 20368 20746
+ 20365 20747
+ 12723 20748
+ 7254 20749
+ 112 20750
= 20751 1
+ 17 20743
+ 64 20753
+ 112 20749
+ 7254 20755
= 20756 13427
= 20755 1
+ 17 20742
+ 12679 20759
+ 112 20748
+ 12723 20761
= 20762 12752
= 20761 1
+ 17 20741
+ 20343 20765
+ 112 20747
+ 20365 20767
= 20768 20392
= 20767 1
+ 20346 20403
+ 112 20746
+ 20368 20772
= 20773 20399
refl 20771
law 20775
subst 20774 20403 20348 20410 20776
+ 112 20399
+ 20368 113
= 20778 20779
spec 20407 20346 20408
spec 20780 20402 20781
subst 20770 20771 20349 20777 20782
refl 20766
law 20784
subst 20769 20765 20349 20783 20785
+ 112 20392
+ 20365 113
= 20787 20788
spec 20407 20343 20408
spec 20789 20741 20790
subst 20764 20766 20350 20786 20791
refl 20760
law 20793
subst 20763 20759 20350 20792 20794
+ 112 12752
+ 12723 113
= 20796 20797
spec 20407 12679 20408
spec 20798 20742 20799
subst 20758 20760 20351 20795 20800
refl 20754
law 20802
subst 20757 20753 20351 20801 20803
+ 112 13427
+ 7254 113
= 20805 20806
spec 20407 64 20408
spec 20807 20743 20808
subst 20752 20754 20352 20804 20809
= 20341 113
= 20340 1
+ 1 10051
+ 51 20813
* 20814 20402
+ 5 6488
+ 51 20816
* 20817 20746
= 20818 1
+ 12679 20511
+ 64 20820
+ 20402 20821
+ 12723 20513
+ 7254 20823
+ 20746 20824
= 20825 1
+ 20346 10029
+ 20343 20827
+ 12679 20828
+ 64 20829
+ 5 20830
+ 20368 20364
+ 20365 20832
+ 12723 20833
+ 7254 20834
+ 17 20835
= 20836 1
+ 5 20829
+ 64 20838
+ 17 20834
+ 7254 20840
= 20841 13427
= 20840 1
+ 5 20828
+ 12679 20844
+ 17 20833
+ 12723 20846
= 20847 12752
= 20846 1
+ 5 20827
+ 20343 20850
+ 17 20832
+ 20365 20852
= 20853 20392
+ 17 20399
+ 20368 25
= 20855 20856
spec 19996 20346 19997
spec 20857 10029 20858
refl 20851
law 20860
subst 20854 20850 20741 20859 20861
+ 17 20392
+ 20365 25
= 20863 20864
spec 19996 20343 19997
spec 20865 20827 20866
subst 20849 20851 20742 20862 20867
refl 20845
law 20869
subst 20848 20844 20742 20868 20870
+ 17 12752
+ 12723 25
= 20872 20873
spec 19996 12679 19997
spec 20874 20828 20875
subst 20843 20845 20743 20871 20876
refl 20839
law 20878
subst 20842 20838 20743 20877 20879
+ 17 13427
+ 7254 25
= 20881 20882
spec 19996 64 19997
spec 20883 20829 20884
subst 20837 20839 20744 20880 20885
+ 10029 20821
+ 5 20887
+ 20364 20824
+ 17 20889
= 20890 25
= 20889 1
+ 10029 20820
+ 64 20893
+ 20364 20823
+ 7254 20895
= 20896 13427
= 20895 1
+ 10029 20511
+ 12679 20899
+ 20364 20513
+ 12723 20901
= 20902 12752
= 20901 1
+ 10029 20346
+ 20343 20905
+ 20364 20368
+ 20365 20907
= 20908 20392
spec 20417 20346 20418
refl 20906
law 20911
subst 20909 20905 20827 20910 20912
+ 20364 20392
+ 20365 20415
= 20914 20915
+ 12689 8
+ 12689 1
+ 5 20918
= 20917 20919
all 20920
spec 34 10029 3587
spec 20921 20343 20922
spec 20916 20346 20923
subst 20904 20906 20828 20913 20924
refl 20900
law 20926
subst 20903 20899 20828 20925 20927
+ 20364 12752
+ 12723 20415
= 20929 20930
spec 20921 12679 20922
spec 20931 20511 20932
subst 20898 20900 20829 20928 20933
refl 20894
law 20935
subst 20897 20893 20829 20934 20936
+ 20364 13427
+ 7254 20415
= 20938 20939
spec 20921 64 20922
spec 20940 20820 20941
subst 20892 20894 20830 20937 20942
refl 20888
law 20944
subst 20891 20887 20830 20943 20945
+ 20746 1
+ 17 20415
= 20947 20948
spec 19681 10029 19682
spec 20949 20821 20950
subst 20826 20888 20831 20946 20951
subst 20826 20831 20744 20886 20952
* 51 20402
* 20813 20402
+ 20954 20955
* 51 20746
* 20816 20746
+ 20957 20958
= 20959 1
+ 20402 20955
+ 20746 20958
= 20962 20947
= 20958 1
+ 12679 20346
+ 20697 20965
+ 12723 20368
+ 20699 20967
= 20968 1
+ 20343 20965
+ 64 20970
+ 20365 20967
+ 7254 20972
= 20973 13427
+ 20365 12752
+ 12723 20392
= 20975 20976
+ 20454 1
+ 5 20978
= 20457 20979
all 20980
spec 34 20343 3587
spec 20981 12679 20982
spec 20977 20346 20983
refl 20971
law 20985
subst 20974 20970 20820 20984 20986
spec 20702 20965 20703
subst 20969 20971 20821 20987 20988
* 10051 20402
+ 20707 20990
* 5 20746
* 6488 20746
+ 20992 20993
= 20994 1
+ 20697 20990
+ 20699 20993
= 20997 20700
= 20993 1
* 10051 5
* 10051 10029
+ 21000 21001
* 6488 17
* 6488 20364
+ 21003 21004
= 21005 1
+ 12679 21001
+ 12723 21004
= 21008 12752
= 21004 1
* 112 10029
* 1 21011
* 127 20364
* 5 21013
= 21014 59
= 21013 1
* 419 112
* 3188 127
= 21018 7248
refl 21017
law 21020
subst 21019 419 10029 20718 21021
= 1 21018
* 3188 1
* 127 324
= 21024 21025
spec 13171 17 13172
spec 21026 112 21027
subst 21023 21017 21011 21028 21021
subst 21016 21017 20566 21022 21029
subst 21016 20566 20345 20579 21030
refl 21012
law 21032
subst 21015 21011 20345 21031 21033
= 6489 7282
spec 85 112 7258
spec 21035 10029 21036
subst 21010 21012 20346 21034 21037
refl 21007
law 21039
subst 21009 21001 20346 21038 21040
+ 1 21004
= 21005 21042
= 21003 1
* 1 148
* 5 146
= 21046 59
spec 20716 5 20717
refl 21045
law 21049
subst 21047 148 12678 21048 21050
spec 21035 5 21036
subst 21044 21045 12679 21051 21052
refl 21002
law 21054
subst 21043 21000 12679 21053 21055
subst 21006 21007 20965 21041 21056
* 6488 25
+ 21003 6489
= 21058 21059
* 6986 8
+ 6987 7291
= 21061 21062
all 21063
spec 74 10051 3587
spec 21064 5 21065
spec 21060 10029 21066
subst 20999 21002 20965 21057 21067
refl 20996
law 21069
subst 20998 20990 20965 21068 21070
+ 1 20993
= 20994 21072
refl 20991
law 21074
subst 21073 20707 20697 20712 21075
subst 20995 20996 20966 21071 21076
* 20816 1
+ 59 6489
= 21078 21079
spec 79 10051 19846
spec 21080 20402 21081
subst 20964 20991 20966 21077 21082
subst 20964 20966 20821 20989 21083
refl 20961
law 21085
subst 20963 20955 20821 21084 21086
+ 1 20958
= 20959 21088
= 20957 1
* 51 10029
+ 233 21091
* 51 20364
+ 12119 21093
= 21094 1
+ 5 21091
+ 17 21093
= 21097 25
spec 56 10029 3587
refl 21096
law 21100
subst 21098 21091 10029 21099 21101
+ 1 21093
= 21094 21103
refl 21092
law 21105
subst 21104 233 5 13491 21106
subst 21095 21096 20402 21102 21107
* 51 25
+ 12119 55
= 21109 21110
spec 13333 5 13334
spec 21111 10029 21112
subst 21090 21092 20402 21108 21113
refl 20956
law 21115
subst 21089 20954 20402 21114 21116
subst 20960 20961 20822 21087 21117
* 20817 1
+ 55 21078
= 21119 21120
spec 12183 20813 12184
spec 21121 20402 21122
subst 20819 20956 20822 21118 21123
subst 20819 20822 20744 20953 21124
* 20814 516
* 20817 20339
= 21127 21119
refl 21126
law 21129
subst 21128 516 20402 20722 21130
* 1 20339
= 20340 21132
= 737 1
+ 20813 51
+ 20816 51
= 21136 1
+ 51 10051
+ 1 21138
+ 5 302
= 21140 3777
spec 34 1 3587
spec 33 51 21142
spec 21141 10051 21143
+ 10051 51
+ 1 21145
+ 6488 51
+ 5 21147
= 21148 8
+ 6488 1
+ 1 6488
= 21150 21151
spec 15 10051 3587
spec 21152 51 21153
refl 21146
law 21155
subst 21149 21145 21138 21154 21156
+ 20816 1
+ 5 21150
= 21158 21159
spec 22 10051 19722
spec 21160 51 21161
subst 21137 21146 21139 21157 21162
subst 21137 21139 20814 21144 21163
s 20813
= 1 21136
+ 20813 0
s 21167
+ 20816 0
s 21169
= 21170 193
add0 20813
law 21172
refl 21168
law 21174
subst 21171 21167 20813 21173 21175
addS 20813 0
law 21177
subst 21137 21168 21165 21176 21178
refl 21135
law 21180
subst 21166 21135 21165 21179 21181
= 737 193
= 639 1
* 20486 1
* 3631 5
= 21186 1
+ 55 324
+ 233 4243
= 21189 1
+ 1 324
+ 5 4243
= 21192 8
spec 20716 1 20717
refl 21191
law 21195
subst 21193 324 10051 21194 21196
+ 1 4243
= 21189 21198
refl 21188
law 21200
subst 21199 55 1 13867 21201
subst 21190 21191 20813 21197 21202
* 3631 1
+ 55 5590
= 21204 21205
spec 12183 112 12184
spec 21206 1 21207
subst 21187 21188 20813 21203 21208
= 639 64
refl 374
law 21211
subst 21210 369 20486 20690 21212
subst 21184 21185 20813 21209 21213
refl 515
law 21215
subst 21183 374 20813 21214 21216
subst 21134 21165 21135 21182 21217
subst 21134 21135 20814 21164 21218
refl 517
law 21220
subst 21133 515 20814 21219 21221
subst 20812 21126 20815 21131 21222
subst 20812 20815 20744 21125 21223
refl 518
law 21225
subst 20811 517 20744 21224 21226
subst 20342 20745 20352 20810 21227
subst 20342 20352 522 20740 21228
gen 21229
gen 21230
gen 21231
gen 21232
mp 527 20338 21233
intro 21234
imp 494 19167
all 21236
imp 21237 89
all 21238
imp 21239 89
imp 204 21240
all 21241
spec 21241 1 3587
spec 92 1 3587
mp 92 21243 21244
intro 21245
imp 373 19167
all 21247
imp 21248 89
all 21249
imp 21250 89
imp 450 21251
imp 21241 21252
all 21253
imp 1230 505
all 21255
imp 21256 89
all 21257
imp 21258 89
imp 97 21259
ind 21241
* 6 112
s 21262
* 21263 1
* 253 0
s 21265
= 21264 21266
imp 21267 89
all 21268
imp 21269 89
imp 1230 21270
all 21271
spec 21257 0 3587
spec 181 1 3587
imp 97 186
imp 251 21275
all 16152
spec 125 193 3587
spec 21277 0 21278
spec 21276 1 21279
mp 1230 21280 3587
mp 97 21281 7697
mp 180 21274 21282
intro 21283
dne 21284
intro 21285
gen 21286
mp 21272 21273 21287
intro 21288
intro 21289
mp 21260 21261 21290
spec 18417 5 18418
mp 102 21292 18420
mp 450 21293 3587
mp 204 3587 21294
* 17913 17
s 21296
= 19177 21297
imp 21298 89
all 21299
imp 21300 89
imp 9518 21301
all 21302
imp 21303 89
all 21304
imp 21305 89
* 455 5
= 21307 19364
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
* 585 5
= 21314 19375
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 2422 21321
imp 9337 21322
imp 17911 21323
imp 17904 21324
imp 17494 17961
imp 315 21326
all 21327
* 756 5
s 19400
= 21329 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 450 21337
imp 6308 21338
imp 21328 21339
imp 17957 21340
all 21341
= 59 761
imp 21343 89
all 21344
imp 21345 89
imp 434 21346
imp 315 21347
all 21348
* 789 5
* 17226 1
s 21351
= 21350 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
all 21357
imp 21358 89
imp 450 21359
imp 446 21360
imp 21349 21361
imp 3635 21362
all 21363
all 21364
spec 471 112 3587
spec 21365 17 21366
spec 21342 17 21367
spec 21325 5 21368
mp 430 21369 3587
mp 442 21370 3587
spec 92 17 3587
mp 9281 21371 21372
mp 811 21373 3587
= 7 634
imp 21375 89
all 21376
imp 21377 89
* 19505 17
s 21379
= 19533 21380
imp 21381 89
all 21382
imp 21383 89
imp 21378 21384
all 21385
imp 21386 89
all 21387
imp 21388 89
= 7 844
imp 21390 89
all 21391
imp 21392 89
* 18170 1
* 18201 17
s 21395
= 21394 21396
imp 21397 89
all 21398
imp 21399 89
imp 21393 21400
all 21401
imp 21402 89
all 21403
imp 21404 89
* 127 21380
+ 21406 17
* 19505 21407
s 21408
= 19533 21409
imp 21410 89
all 21411
imp 21412 89
imp 21378 21413
all 21414
* 17 19364
+ 21416 1
spec 21403 21417 3587
* 789 1
= 21419 5
imp 21420 89
all 21421
imp 21422 89
s 19606
* 19226 21424
* 112 21424
+ 21426 5
* 17913 21427
s 21428
= 1 21409
* 19505 1
s 21431
* 127 21432
+ 21433 1
* 19505 21434
s 21435
* 19507 21432
= 21436 21437
* 18201 1
s 21439
* 5 21440
+ 21441 1
* 18201 21442
s 21443
* 18201 5
s 21445
* 21446 21440
= 21444 21447
all 21448
spec 482 17913 3587
spec 21449 112 21450
spec 21438 5 21451
refl 21429
law 21453
subst 21430 21429 21425 21452 21454
imp 6989 89
* 19507 21380
= 19533 21457
imp 21458 89
all 21459
imp 21460 89
* 18201 435
s 21462
= 21419 21463
imp 21464 89
all 21465
imp 21466 89
* 21463 5
= 21419 21468
imp 21469 89
all 21470
imp 21471 89
imp 21467 21472
= 19457 17
imp 21474 89
all 21475
imp 21476 89
= 19457 69
imp 21478 89
all 21479
imp 21480 89
imp 21477 21481
all 21482
* 193 583
s 21484
spec 335 21485 3587
spec 21483 19226 21486
spec 21473 21424 21487
= 21394 21463
imp 21489 89
all 21490
imp 21491 89
imp 2674 21492
spec 21493 1 3587
spec 209 127 19118
spec 338 1 3587
spec 337 127 21496
mp 21378 21497 3587
mp 6153 21495 21498
mp 21456 21499 3587
mp 2588 21494 21500
mp 19537 21488 21501
mp 21461 3587 21502
intro 21503
* 18201 112
s 21505
* 21463 21506
= 21394 21507
imp 21508 89
all 21509
imp 21510 89
subst 5592 1 127 3587 5703
* 844 761
s 21513
* 21514 1
= 21515 5
imp 21516 89
all 21517
imp 21518 89
* 21424 19226
= 1 21457
* 19507 1
* 1 19507
= 21522 21523
spec 66 19226 3587
spec 21524 21424 21525
refl 21425
law 21527
subst 21521 21425 21520 21526 21528
* 17196 1
= 21530 21380
imp 21531 89
all 21532
imp 21533 89
= 21515 21506
imp 21535 89
all 21536
imp 21537 89
* 21506 5
= 21515 21539
imp 21540 89
all 21541
imp 21542 89
imp 21538 21543
* 938 794
s 21545
* 21546 1
= 21547 17
imp 21548 89
all 21549
imp 21550 89
= 21547 69
imp 21552 89
all 21553
imp 21554 89
imp 21551 21555
all 21556
spec 335 17167 3587
spec 21557 21424 21558
spec 21544 19226 21559
* 17167 17
= 21561 21424
spec 21532 17 3587
mp 21562 21563 3587
intro 21564
mp 21534 21560 21565
subst 21519 21520 21425 21529 21566
subst 21511 127 1 21512 21567
mp 21461 3587 21568
intro 21569
mp 21456 21504 21570
intro 21571
dne 21572
subst 21423 21425 21429 21455 21573
intro 21574
gen 21575
mp 21415 21418 21576
intro 21577
mp 21405 3587 21578
intro 21579
gen 21580
mp 21310 3587 21581
intro 21582
dne 21583
mp 21389 3587 21584
intro 21585
gen 21586
mp 21313 21374 21587
intro 21588
dne 21589
mp 21306 3587 21590
intro 21591
gen 21592
mp 21239 21295 21593
intro 21594
dne 21595
intro 21596
intro 21597
gen 21598
mp 21254 21291 21599
mp 21242 21246 21600
intro 21601
intro 21602
gen 21603
gen 21604
mp 514 21235 21605
intro 21606
s 148
* 17 21608
+ 21609 5
* 112 21610
s 21611
= 21612 1
* 17 17
* 5 21614
* 1 21615
+ 7264 7254
+ 21616 21617
+ 51 21618
s 419
* 21620 21608
= 1 21621
= 21621 1
+ 51 7254
+ 51 7264
* 21624 21625
+ 51 10029
+ 51 12678
* 21627 21628
= 21629 1
+ 21616 7254
+ 21625 21631
* 5 20345
+ 21633 10029
+ 21628 21634
= 21635 1
+ 7264 21631
+ 51 21637
+ 12678 21634
+ 51 21639
= 21640 302
+ 21633 1
+ 12678 21642
+ 12678 1
+ 21633 21644
= 21643 21645
+ 12722 8
+ 12722 1
+ 5 21648
= 21647 21649
all 21650
spec 34 7264 3587
spec 21651 21616 21652
spec 21646 7254 21653
refl 21638
law 21655
subst 21641 21637 21618 21654 21656
+ 21628 1
+ 51 21644
= 21658 21659
spec 3779 7264 3780
spec 21660 21631 21661
subst 21636 21638 21619 21657 21662
* 51 21625
* 7254 21625
+ 21664 21665
* 51 21628
* 10029 21628
+ 21667 21668
= 21669 1
+ 21625 21665
+ 21628 21668
= 21672 21658
= 21668 1
+ 7254 21616
+ 10029 1
+ 1 10029
= 21676 21677
spec 15 7254 3587
spec 21678 21616 21679
* 7254 7264
+ 20636 21681
* 10029 51
* 10029 12678
+ 21683 21684
= 21685 1
+ 7254 21681
+ 10029 21684
= 21688 21676
= 21684 1
* 1 21614
* 5 21691
* 5 20344
* 17 21693
= 21694 1
* 64 21614
spec 7257 21614 7259
* 59 21614
* 69 20344
* 1 20344
= 21699 21700
refl 21698
law 21702
subst 21701 59 64 7267 21703
= 1 21699
spec 84 21614 7277
subst 21705 21698 21692 21706 21703
subst 21695 21698 21696 21704 21707
subst 21695 21696 21616 21697 21708
* 17 7264
* 5 21710
* 112 12678
* 17 21712
= 21713 70
= 21712 1
* 7264 17
* 12678 1
* 5 324
= 21717 21718
spec 85 17 7258
spec 21719 17 21720
* 70 17
* 148 112
= 21723 10051
spec 10074 1 10075
refl 21722
law 21726
subst 21724 70 7264 21725 21727
= 1 21723
spec 20576 1 20577
spec 7274 17 21730
subst 21729 21722 21710 21731 21727
subst 21715 21722 21716 21728 21732
subst 21715 21716 21691 21721 21733
refl 21711
law 21735
subst 21714 21710 21691 21734 21736
spec 10085 7264 10086
subst 21690 21711 21692 21737 21738
subst 21690 21692 21616 21709 21739
refl 21687
law 21741
subst 21689 21681 21616 21740 21742
+ 1 21684
= 21685 21744
spec 53 7254 3587
refl 21682
law 21747
subst 21745 20636 7254 21746 21748
subst 21686 21687 21675 21743 21749
* 10029 302
+ 21683 10083
= 21751 21752
* 20364 8
* 20364 5
+ 21755 20571
= 21754 21756
all 21757
spec 74 7254 3587
spec 21758 51 21759
spec 21753 7264 21760
subst 21674 21682 21675 21750 21761
subst 21674 21675 21631 21680 21762
refl 21671
law 21764
subst 21673 21665 21631 21763 21765
+ 1 21668
= 21669 21767
= 21667 1
* 51 51
* 51 7264
+ 21770 21771
* 51 12678
+ 21770 21773
= 21774 1
+ 51 21771
+ 51 21773
= 21777 302
spec 56 7264 3587
refl 21776
law 21780
subst 21778 21771 7264 21779 21781
+ 1 21773
= 21774 21783
spec 56 51 3587
refl 21772
law 21786
subst 21784 21770 51 21785 21787
subst 21775 21776 21625 21782 21788
* 51 302
+ 21770 55
= 21790 21791
spec 13333 51 13334
spec 21792 7264 21793
subst 21769 21772 21625 21789 21794
refl 21666
law 21796
subst 21768 21664 21625 21795 21797
subst 21670 21671 21632 21766 21798
* 21627 1
+ 55 10083
= 21800 21801
spec 12183 7254 12184
spec 21802 21625 21803
subst 21630 21666 21632 21799 21804
subst 21630 21632 21619 21663 21805
* 21624 473
* 21627 21608
= 21808 21800
= 21608 1
+ 7264 51
+ 1 12678
= 21644 21812
spec 15 7264 3587
spec 21813 51 21814
s 7264
+ 12678 51
= 1 21817
= 21817 1
+ 7264 0
s 21820
+ 12678 0
s 21822
= 21823 193
add0 7264
law 21825
refl 21821
law 21827
subst 21824 21820 7264 21826 21828
addS 7264 0
law 21830
subst 21819 21821 21816 21829 21831
refl 21811
law 21833
subst 21818 21811 21816 21832 21834
= 21608 193
refl 473
law 21837
subst 21836 70 7264 21725 21838
subst 21810 21816 21811 21835 21839
subst 21810 21811 21625 21815 21840
refl 21807
law 21842
subst 21809 473 21625 21841 21843
* 1 21608
= 21621 21845
= 21620 1
+ 7254 51
spec 21678 51 21679
s 7254
+ 10029 51
= 1 21851
= 21851 1
+ 7254 0
s 21854
+ 10029 0
s 21856
= 21857 193
add0 7254
law 21859
refl 21855
law 21861
subst 21858 21854 7254 21860 21862
addS 7254 0
law 21864
subst 21853 21855 21850 21863 21865
refl 21848
law 21867
subst 21852 21848 21850 21866 21868
= 21620 193
refl 478
law 21871
subst 21870 69 7254 10076 21872
subst 21847 21850 21848 21869 21873
subst 21847 21848 21624 21849 21874
refl 479
law 21876
subst 21846 478 21624 21875 21877
subst 21623 21807 21626 21844 21878
subst 21623 21626 21619 21806 21879
subst 21622 479 21619 21880 21877
+ 21618 51
+ 12678 10029
+ 21633 21883
+ 21884 51
= 21885 1
+ 51 21617
+ 21616 21887
+ 21633 302
+ 51 21642
= 21889 21890
* 17 20367
+ 21892 8
+ 21892 1
+ 5 21894
= 21893 21895
all 21896
spec 34 21616 3587
spec 21897 51 21898
spec 21891 21617 21899
+ 21617 51
+ 21616 21901
+ 21883 51
+ 21633 21903
= 21904 21642
= 21903 1
+ 7264 21624
+ 12678 302
= 21908 21659
spec 21651 51 21652
spec 21909 7254 21910
+ 7264 21848
+ 12678 21851
= 21913 21644
refl 21912
law 21915
subst 21914 21848 21624 21849 21916
+ 21883 1
+ 12678 21676
= 21918 21919
+ 12722 5
+ 21921 1
= 21922 21647
all 21923
spec 23 7264 3587
spec 21924 7254 21925
spec 21920 51 21926
subst 21906 21912 21907 21917 21927
subst 21906 21907 21887 21911 21928
refl 21902
law 21930
subst 21905 21901 21887 21929 21931
+ 21884 1
+ 21633 21918
= 21933 21934
+ 21892 5
+ 21936 1
= 21937 21893
all 21938
spec 23 21616 3587
spec 21939 21617 21940
spec 21935 51 21941
subst 21886 21902 21888 21932 21942
subst 21886 21888 21619 21900 21943
s 21618
= 1 21885
+ 21618 0
s 21947
+ 21884 0
s 21949
= 21950 193
add0 21618
law 21952
refl 21948
law 21954
subst 21951 21947 21618 21953 21955
addS 21618 0
law 21957
subst 21886 21948 21945 21956 21958
refl 21882
law 21960
subst 21946 21882 21945 21959 21961
= 21612 193
= 21611 1
* 1 7254
+ 21965 5
+ 1 21966
* 17 21967
* 5 10029
+ 21969 17
+ 5 21970
* 112 21971
= 21972 1
* 17 21966
+ 70 21974
* 112 21970
+ 148 21976
= 21977 1
+ 7264 21974
+ 12678 21976
= 21980 21644
= 21976 1
* 17 21965
+ 21983 69
* 112 21969
+ 21985 419
= 21986 1
+ 21616 69
+ 21633 419
= 21989 21642
refl 21988
law 21991
subst 21990 69 7254 10076 21992
+ 1 419
= 21986 21994
= 21985 1
* 17 7254
* 1 21997
* 5 21011
= 21999 59
= 21011 1
* 7254 17
spec 10085 17 10086
* 69 17
= 21017 10051
refl 22004
law 22006
subst 22005 69 7254 10076 22007
= 1 21017
* 419 1
* 112 70
= 22010 22011
spec 20576 5 20577
spec 22012 17 22013
subst 22009 22004 21997 22014 22007
subst 22001 22004 22002 22008 22015
subst 22001 22002 21615 22003 22016
refl 21998
law 22018
subst 22000 21997 21615 22017 22019
* 7264 7254
spec 21719 7254 21720
* 70 7254
* 148 10029
= 22024 20343
refl 22023
law 22026
subst 22025 70 7264 21725 22027
= 1 22024
spec 7274 7254 21730
subst 22029 22023 21983 22030 22027
subst 21996 22023 22021 22028 22031
subst 21996 22021 21998 22022 22032
subst 21996 21998 21616 22020 22033
refl 21984
law 22035
subst 21995 21983 21616 22034 22036
subst 21987 21988 21631 21993 22037
+ 21969 1
* 112 22039
+ 21985 324
= 22040 22041
spec 20544 21965 20545
spec 22042 5 22043
subst 21982 21984 21631 22038 22044
refl 21979
law 22046
subst 21981 21974 21631 22045 22047
+ 1 21976
= 21977 22049
refl 21975
law 22051
subst 22050 70 7264 21725 22052
subst 21978 21979 21637 22048 22053
spec 20544 1 20545
spec 13848 21966 22055
subst 21973 21975 21637 22054 22056
subst 21973 21637 21618 21654 22057
= 21611 324
= 21610 1
+ 21966 1
+ 21970 5
= 22062 1
+ 21965 13
+ 21969 8
+ 5 22039
= 22065 22066
* 17 20364
+ 22068 8
+ 22068 1
+ 5 22070
= 22069 22071
all 22072
spec 34 21965 3587
spec 22073 1 22074
spec 22067 5 22075
+ 21965 8
+ 21969 18
= 22078 22039
refl 22077
law 22080
subst 22079 8 13 19954 22081
+ 21970 1
+ 21969 25
= 22083 22084
+ 22068 5
+ 22086 1
= 22087 22069
all 22088
spec 23 21965 3587
spec 22089 5 22090
spec 22085 1 22091
subst 22063 22077 22064 22082 22092
subst 22063 22064 21967 22076 22093
= 21610 13
= 21609 1
* 5 21625
* 17 21628
= 22098 1
+ 5 21965
spec 19140 21965 19141
* 5 7264
+ 9917 22102
* 17 12678
+ 19775 22104
= 22105 1
+ 5 22102
+ 17 22104
= 22108 25
= 22104 1
* 64 17
spec 7257 17 7259
* 69 112
= 22113 10051
refl 6635
law 22115
subst 22114 59 64 7267 22116
= 1 22113
spec 84 17 7277
subst 22118 6635 22102 22119 22116
subst 22110 6635 22111 22117 22120
subst 22110 22111 21965 22112 22121
refl 22107
law 22123
subst 22109 22102 21965 22122 22124
+ 1 22104
= 22105 22126
refl 22103
law 22128
subst 22127 9917 5 19793 22129
subst 22106 22107 22100 22125 22130
spec 19800 7264 19801
subst 22099 22103 22100 22131 22132
subst 22099 22100 21966 22101 22133
= 21609 70
refl 474
law 22136
subst 22135 473 21625 21841 22137
subst 22096 22097 21966 22134 22138
refl 475
law 22140
subst 22095 474 21966 22139 22141
subst 22060 22061 21967 22094 22142
refl 476
law 22144
subst 22059 475 21967 22143 22145
subst 21964 21968 21618 22058 22146
refl 477
law 22148
subst 21963 476 21618 22147 22149
subst 21613 21945 21882 21962 22150
subst 21613 21882 21619 21944 22151
subst 21613 21619 479 21881 22152
gen 22153
gen 22154
gen 22155
mp 483 21607 22156
intro 22157
* 16557 5
* 17167 1
s 22160
= 22159 22161
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
= 58 435
imp 22169 89
all 22170
spec 17910 193 3587
spec 306 1 3587
mp 306 22172 22173
imp 706 186
imp 6013 22175
spec 21277 17 21278
spec 22176 112 22177
+ 193 5
= 22179 17
spec 492 5 3587
+ 6 17
= 22182 1
+ 51 13
+ 168 5
= 1 22185
= 22185 1
+ 3713 5
= 22188 1
+ 51 18
= 22190 302
refl 3777
law 22192
subst 22191 8 13 19954 22193
+ 3713 1
+ 51 25
= 22195 22196
spec 3779 5 3780
spec 22197 1 22198
subst 22189 3777 22184 22194 22199
= 22185 13
= 168 1
+ 5 51
spec 19140 51 19141
+ 17 51
= 1 22205
= 22205 1
s 6391
s 9703
= 22209 193
refl 22208
law 22211
subst 22210 6391 5 9912 22212
addS 5 0
law 22214
subst 22207 22208 6 22213 22215
refl 22203
law 22217
subst 22206 22203 6 22216 22218
subst 22202 22203 3696 22204 22219
refl 7
law 22221
subst 22201 6 3696 22220 22222
subst 22187 3776 22184 22200 22223
subst 22186 7 22184 22224 22222
+ 302 5
spec 3779 1 3780
spec 3778 5 22227
= 22182 42
= 6 1
+ 1 51
spec 15 1 3587
spec 14 51 22232
= 1 22203
= 22203 1
s 6383
= 22208 193
refl 22236
law 22238
subst 22237 6383 1 6398 22239
addS 1 0
law 22241
subst 22235 22236 193 22240 22242
refl 22231
law 22244
subst 22234 22231 193 22243 22245
subst 22230 22231 302 22233 22246
refl 22179
law 22248
subst 22229 193 302 22247 22249
subst 22183 22226 22184 22228 22250
subst 22183 22184 7 22225 22251
subst 22183 7 17 3587 22252
mp 22180 22181 22253
intro 22254
mp 494 22178 22255
mp 1770 22256 3587
mp 2422 22174 22257
* 18056 5
s 21530
= 22259 22260
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
* 16557 1
* 16556 16556
* 16556 22269
s 22270
= 22268 22271
imp 22272 89
all 22273
= 302 16556
imp 22275 89
all 22276
imp 22277 89
spec 417 451 3587
spec 10847 435 10848
mp 10837 22280 10850
mp 17957 22281 3587
mp 22278 22279 22282
* 634 761
s 22284
* 22285 5
s 21515
= 22286 22287
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
* 632 17
* 632 18055
* 22295 22296
+ 22297 5
* 18056 22298
= 22299 22260
imp 22300 89
all 22301
imp 22302 89
* 369 16556
* 3665 22304
+ 22305 1
spec 22292 22306 3587
* 16557 22306
* 17167 22305
s 22309
= 22308 22310
spec 22301 22305 3587
= 22299 1
* 16557 22305
+ 22314 22268
* 18056 22297
+ 22316 22259
= 22317 1
+ 22314 22271
* 18055 18055
* 18055 22320
s 22321
+ 22316 22322
= 22323 1
* 584 22305
s 22325
+ 22314 22326
* 17105 22297
s 22328
+ 22316 22329
= 22330 1
+ 16557 584
* 22332 22305
s 22333
+ 18056 17105
* 22335 22297
s 22336
* 1 22297
s 22338
= 22337 22339
= 1 17196
= 17196 1
+ 369 168
* 22343 583
s 22344
+ 632 369
* 22346 590
s 22347
= 22348 1
+ 16556 584
s 22350
= 1 22335
+ 18056 1
+ 18055 1
s 22354
= 22353 22355
spec 11 16556 3587
spec 22356 584 22357
refl 22332
law 22359
subst 22352 22332 22351 22358 22360
= 22348 193
* 22346 1
+ 642 374
= 22363 22364
+ 634 5
* 22366 1
+ 10976 59
= 22367 22368
all 22369
spec 80 369 3587
spec 22370 168 22371
spec 22365 583 22372
refl 22345
law 22374
subst 22362 22344 22350 22373 22375
subst 22349 22351 22332 22361 22376
s 10647
= 17196 22378
s 1455
= 1 22346
addS 369 17
law 22382
refl 22343
law 22384
subst 22381 22343 22380 22383 22385
= 634 193
+ 632 112
= 1 22388
refl 1455
law 22390
subst 22389 1455 127 3587 22391
refl 632
law 22393
subst 22387 127 1455 22392 22394
subst 19928 22380 22343 22386 22395
refl 17167
law 22397
subst 22379 632 22343 22396 22398
subst 22342 22345 22332 22377 22399
subst 22341 17167 22332 22400 22398
refl 22334
law 22402
subst 22340 22332 17167 22401 22403
+ 22314 22325
s 22405
+ 22316 22328
s 22407
= 22408 193
= 1 22336
* 22335 1
* 18056 1
* 17105 1
+ 22412 22413
= 22411 22414
+ 22285 5
* 22416 1
* 22285 1
+ 22418 59
= 22417 22419
all 22420
spec 80 16557 3587
spec 22421 584 22422
spec 22415 22305 22423
refl 22333
law 22425
subst 22410 22333 22405 22424 22426
refl 22406
law 22428
subst 22409 22405 22333 22427 22429
addS 22314 22325
law 22431
subst 22331 22406 22334 22430 22432
subst 22331 22334 22310 22404 22433
+ 22316 193
= 22323 22435
= 1 22328
= 22328 1
* 168 3665
* 583 22304
* 22439 22440
* 590 22296
* 1 22442
= 22443 22321
* 369 22295
= 1 22445
= 22445 1
* 369 267
* 632 16321
= 22449 642
refl 22448
law 22451
subst 22450 267 583 3587 22452
+ 21969 12678
+ 7254 22454
+ 5 22455
= 1 22449
= 22449 1
+ 5 7254
* 20486 22459
* 3631 20347
= 22461 1
+ 22459 22454
+ 20347 1
+ 17 21676
= 22464 22465
spec 19681 7254 19682
spec 22466 22454 22467
* 51 22459
* 112 22459
+ 22469 22470
* 51 20347
* 127 20347
+ 22472 22473
= 22474 1
+ 22459 22470
+ 20347 22473
= 22477 22464
= 22473 1
+ 12678 21969
+ 1 12722
= 21648 22481
spec 15 12678 3587
spec 22482 21969 22483
* 112 7254
+ 148 22485
* 127 10029
+ 146 22487
= 22488 1
+ 12678 22485
+ 12722 22487
= 22491 21648
= 22487 1
* 5 419
* 17 3188
= 22495 70
refl 22494
law 22497
subst 22496 419 10029 20718 22498
* 12678 17
* 12722 1
* 17 5590
= 22501 22502
spec 7275 112 7276
spec 22503 17 22504
* 148 17
* 146 112
= 22507 10051
refl 22506
law 22509
subst 22508 148 12678 21048 22510
= 1 22507
* 146 1
* 127 70
= 22513 22514
spec 13171 5 13172
spec 22515 17 22516
subst 22512 22506 22485 22517 22510
subst 22493 22506 22500 22511 22518
subst 22493 22500 22494 22505 22519
subst 22493 22494 21969 22499 22520
refl 22490
law 22522
subst 22492 22485 21969 22521 22523
+ 1 22487
= 22488 22525
refl 22486
law 22527
subst 22526 148 12678 21048 22528
subst 22489 22490 22480 22524 22529
* 127 25
+ 146 5590
= 22531 22532
* 435 8
+ 3358 6985
= 22534 22535
all 22536
spec 74 112 3587
spec 22537 5 22538
spec 22533 7254 22539
subst 22479 22486 22480 22530 22540
subst 22479 22480 22454 22484 22541
refl 22476
law 22543
subst 22478 22470 22454 22542 22544
+ 1 22473
= 22474 22546
= 22472 1
* 51 7254
+ 233 22549
+ 12119 21091
= 22551 1
+ 5 22549
+ 17 21091
= 22554 25
spec 56 7254 3587
refl 22553
law 22557
subst 22555 22549 7254 22556 22558
+ 1 21091
= 22551 22560
refl 22550
law 22562
subst 22561 233 5 13491 22563
subst 22552 22553 22459 22559 22564
spec 21111 7254 21112
subst 22548 22550 22459 22565 22566
refl 22471
law 22568
subst 22547 22469 22459 22567 22569
subst 22475 22476 22463 22545 22570
spec 21206 22459 21207
subst 22462 22471 22463 22571 22572
subst 22462 22463 22456 22468 22573
* 20486 267
* 3631 16321
= 22576 21204
= 16321 1
* 3713 5
* 20486 17
= 22580 1
+ 233 69
+ 12119 419
= 22583 1
+ 5 69
+ 17 419
= 22586 25
refl 22585
law 22588
subst 22587 69 7254 10076 22589
= 22583 21994
refl 22582
law 22592
subst 22591 233 5 13491 22593
subst 22584 22585 22459 22590 22594
= 21185 21188
spec 12183 17 12184
spec 22596 5 22597
subst 22581 22582 22459 22595 22598
= 16321 7264
= 369 1
spec 17605 51 17606
= 1 20673
= 20673 1
= 20677 193
add0 17
law 22606
refl 22209
law 22608
subst 22605 9703 17 22607 22609
addS 17 0
law 22611
subst 22604 22209 168 22610 22612
refl 22205
law 22614
subst 22603 22205 168 22613 22615
subst 22601 22205 3713 22602 22616
refl 267
law 22618
subst 22600 168 3713 22617 22619
subst 22578 22579 22459 22599 22620
refl 22575
law 22622
subst 22577 267 22459 22621 22623
* 1 16321
= 22449 22625
subst 22626 369 20486 20690 22452
subst 22458 22575 22460 22624 22627
subst 22458 22460 22456 22574 22628
subst 22457 22448 22456 22629 22452
+ 5 12678
* 3713 22631
+ 17 12722
* 20486 22633
= 22634 1
+ 7254 21969
+ 22631 22636
+ 10029 22068
+ 22633 22638
= 22639 1
+ 12678 22636
+ 5 22641
+ 12722 22638
+ 17 22643
= 22644 25
= 22643 1
+ 7254 22480
+ 12722 22068
+ 10029 22648
= 22649 21676
refl 22647
law 22651
subst 22650 22480 22454 22484 22652
+ 12722 21676
+ 10029 21648
= 22654 22655
+ 12680 8
+ 12680 1
+ 5 22658
= 22657 22659
all 22660
spec 34 12678 3587
spec 22661 7254 22662
spec 22656 21969 22663
subst 22646 22647 22455 22653 22664
refl 22642
law 22666
subst 22645 22641 22455 22665 22667
+ 22633 1
+ 17 21648
= 22669 22670
spec 19681 12678 19682
spec 22671 22636 22672
subst 22640 22642 22456 22668 22673
* 51 22631
* 17 22631
+ 22675 22676
* 51 22633
* 112 22633
+ 22678 22679
= 22680 1
+ 22631 22676
+ 22633 22679
= 22683 22669
= 22679 1
+ 69 22104
* 112 12722
+ 419 22687
= 22688 1
+ 7254 22104
+ 10029 22687
= 22691 21676
= 22687 1
* 7254 112
spec 10085 112 10086
* 419 127
= 22696 7248
refl 22113
law 22698
subst 22697 69 7254 10076 22699
= 1 22696
spec 22012 112 22013
subst 22701 22113 22104 22702 22699
subst 22693 22113 22694 22700 22703
subst 22693 22694 21969 22695 22704
refl 22690
law 22706
subst 22692 22104 21969 22705 22707
+ 1 22687
= 22688 22709
refl 22686
law 22711
subst 22710 69 7254 10076 22712
subst 22689 22690 22636 22708 22713
* 112 25
+ 419 324
= 22715 22716
spec 20544 5 20545
spec 22717 12678 22718
subst 22685 22686 22636 22714 22719
refl 22682
law 22721
subst 22684 22676 22636 22720 22722
+ 1 22679
= 22680 22724
= 22678 1
+ 233 21773
* 51 12722
+ 12119 22728
= 22729 1
+ 5 21773
+ 17 22728
= 22732 25
spec 56 12678 3587
refl 22731
law 22735
subst 22733 21773 12678 22734 22736
+ 1 22728
= 22729 22738
refl 22727
law 22740
subst 22739 233 5 13491 22741
subst 22730 22731 22631 22737 22742
spec 21111 12678 21112
subst 22726 22727 22631 22743 22744
refl 22677
law 22746
subst 22725 22675 22631 22745 22747
subst 22681 22682 22637 22723 22748
spec 22596 22631 22597
subst 22635 22677 22637 22749 22750
subst 22635 22637 22456 22674 22751
* 3713 3665
* 20486 22295
= 22754 21185
= 22295 1
* 20486 5
* 3631 17
= 22758 1
+ 233 148
+ 12119 146
= 22761 1
+ 5 148
+ 17 146
= 22764 25
refl 22763
law 22766
subst 22765 148 12678 21048 22767
+ 1 146
= 22761 22769
refl 22760
law 22771
subst 22770 233 5 13491 22772
subst 22762 22763 22631 22768 22773
spec 21206 5 21207
subst 22759 22760 22631 22774 22775
= 22295 7264
refl 3665
law 22778
subst 22777 369 20486 20690 22779
subst 22756 22757 22631 22776 22780
refl 22753
law 22782
subst 22755 3665 22631 22781 22783
* 1 22295
= 22445 22785
refl 22439
law 22787
subst 22786 168 3713 22617 22788
subst 22447 22753 22632 22784 22789
subst 22447 22632 22456 22752 22790
subst 22447 22456 22448 22630 22791
subst 22447 22448 16556 22453 22792
subst 22446 22439 16556 22793 22788
* 18055 1
= 22795 22321
= 1 22442
= 22442 1
* 583 369
* 22799 16556
* 590 632
* 22801 18055
* 1 18055
= 22802 22803
spec 10661 369 10662
refl 22800
law 22806
subst 22804 22799 16556 22805 22807
= 1 22802
* 22801 1
* 590 642
= 22810 22811
spec 10691 369 10692
spec 22812 16556 22813
subst 22809 22800 22440 22814 22807
subst 22798 22800 22269 22808 22815
refl 22440
law 22817
subst 22797 22440 22269 22816 22818
refl 22270
law 22820
subst 22796 22269 22440 22819 22821
subst 22444 16556 22439 22794 22822
* 22295 1
* 17105 22824
* 22445 10014
= 22825 22826
* 17151 59
* 639 13704
= 22828 22829
all 22830
* 12094 59
* 1376 70
= 22832 22833
all 22834
all 22835
spec 425 168 3587
spec 22836 583 22837
spec 22831 3665 22838
spec 22827 22304 22839
subst 22438 22441 22270 22823 22840
refl 22325
law 22842
subst 22437 22325 22270 22841 22843
refl 22319
law 22845
subst 22436 22270 22325 22844 22846
subst 22324 22327 22310 22434 22847
+ 22316 1
= 22317 22849
refl 22315
law 22851
subst 22850 22268 22271 3587 22852
subst 22318 22319 22310 22848 22853
+ 22297 1
* 18056 22855
+ 22316 22412
= 22856 22857
* 22285 8
+ 22286 22418
= 22859 22860
all 22861
spec 74 16557 3587
spec 22862 22305 22863
spec 22858 1 22864
subst 22313 22315 22310 22854 22865
mp 22311 22312 22866
intro 22867
mp 22303 22307 22868
intro 22869
mp 22294 3587 22870
intro 22871
gen 22872
mp 22274 22283 22873
intro 22874
dne 22875
mp 22267 3587 22876
intro 22877
gen 22878
mp 22171 22258 22879
intro 22880
dne 22881
mp 22168 3587 22882
intro 22883
gen 22884
mp 449 3587 22885
intro 22886
dne 22887
intro 22888
intro 22889
intro 22890
intro 22891
gen 22892
gen 22893
gen 22894
gen 22895
mp 472 22158 22896
intro 22897
* 3188 69
= 22899 1
* 112 83
* 112 69
* 127 22902
= 22903 1
* 112 7256
* 146 148
= 1 22906
spec 22515 70 22516
refl 421
law 22909
subst 22907 421 22905 22908 22910
= 22903 5590
= 22902 1
* 17 148
= 1 22914
= 22914 1
= 22914 70
refl 7256
law 22918
subst 22917 70 7264 21725 22919
subst 22916 22102 21965 22122 22920
subst 22915 7256 21965 22921 22919
* 17 64
= 22485 1
* 1 69
= 22494 59
refl 22925
law 22927
subst 22926 69 7254 10076 22928
* 7264 5
spec 21719 5 21720
= 22506 7264
refl 6547
law 22933
subst 22932 70 7264 21725 22934
= 1 22506
spec 7274 5 21730
subst 22936 6547 22923 22937 22934
subst 22924 6547 22930 22935 22938
subst 22924 22930 22925 22931 22939
subst 22924 22925 21965 22929 22940
= 22902 324
refl 83
law 22943
subst 22942 59 64 7267 22944
subst 22913 22923 21965 22941 22945
subst 22913 21965 7256 22922 22946
refl 22901
law 22948
subst 22912 83 7256 22947 22949
subst 22904 22905 421 22911 22950
spec 21026 59 21027
subst 22900 22901 421 22951 22952
gen 22953
gen 22954
gen 22955
gen 22956
mp 426 22898 22957
intro 22958
spec 408 1 3587
mp 315 22960 3587
* 17 21614
s 22962
= 1403 22963
imp 22964 89
all 22965
imp 22966 89
s 59
* 6 22968
= 22969 412
spec 22965 22968 3587
s 64
* 193 22972
* 1 1
* 1 22974
s 22975
= 22973 22976
subst 5527 5 193 3587 5588
* 6 5
s 22979
* 16793 22980
= 22981 1
+ 22974 22975
+ 22974 22983
+ 22974 22984
+ 1 22985
+ 1 22986
+ 1 22987
+ 51 22988
+ 51 22989
* 193 193
* 193 22991
s 22992
* 6 6
* 6 22994
s 22995
= 1 22996
= 22996 1
+ 22989 51
+ 410 411
+ 410 23000
+ 410 23001
+ 5 23002
+ 5 23003
+ 5 23004
+ 51 23005
+ 23006 51
= 23007 1
+ 22988 51
+ 51 23009
+ 23005 51
+ 51 23011
= 23012 302
= 23011 1
+ 51 22987
+ 1 23015
spec 21141 22987 21143
+ 22987 51
+ 1 23018
+ 23004 51
+ 5 23020
= 23021 8
= 23020 1
+ 51 22986
+ 1 23024
spec 21141 22986 21143
+ 22986 51
+ 1 23027
+ 23003 51
+ 5 23029
= 23030 8
= 23029 1
+ 51 22985
+ 1 23033
spec 21141 22985 21143
+ 22985 51
+ 1 23036
+ 23002 51
+ 5 23038
= 23039 8
= 23038 1
+ 51 22984
+ 22974 23042
+ 410 302
+ 410 1
+ 51 23045
= 23044 23046
+ 21614 8
+ 21614 1
+ 5 23049
= 23048 23050
all 23051
spec 34 22974 3587
spec 23052 51 23053
spec 23047 22984 23054
+ 22984 51
+ 22974 23056
+ 23001 51
+ 410 23058
= 23059 23045
= 23058 1
+ 51 22983
+ 22974 23062
spec 23047 22983 23054
+ 22983 51
+ 22974 23065
+ 23000 51
+ 410 23067
= 23068 23045
= 23067 1
+ 51 22975
+ 22974 23071
spec 23047 22975 23054
+ 22975 51
+ 22974 23074
+ 411 51
+ 410 23076
= 23077 23045
+ 411 1
+ 1 411
= 23079 23080
spec 15 22975 3587
spec 23081 51 23082
refl 23075
law 23084
subst 23078 23074 23071 23083 23085
+ 23000 1
+ 410 23079
= 23087 23088
+ 21614 5
+ 23090 1
= 23091 23048
all 23092
spec 23 22974 3587
spec 23093 22975 23094
spec 23089 51 23095
subst 23070 23075 23072 23086 23096
subst 23070 23072 23062 23073 23097
refl 23066
law 23099
subst 23069 23065 23062 23098 23100
+ 23001 1
+ 410 23087
= 23102 23103
spec 23093 22983 23094
spec 23104 51 23105
subst 23061 23066 23063 23101 23106
subst 23061 23063 23042 23064 23107
refl 23057
law 23109
subst 23060 23056 23042 23108 23110
+ 23002 1
+ 410 23102
= 23112 23113
spec 23093 22984 23094
spec 23114 51 23115
subst 23041 23057 23043 23111 23116
subst 23041 23043 23033 23055 23117
refl 23037
law 23119
subst 23040 23036 23033 23118 23120
+ 23003 1
+ 5 23112
= 23122 23123
spec 22 22985 19722
spec 23124 51 23125
subst 23032 23037 23034 23121 23126
subst 23032 23034 23024 23035 23127
refl 23028
law 23129
subst 23031 23027 23024 23128 23130
+ 23004 1
+ 5 23122
= 23132 23133
spec 22 22986 19722
spec 23134 51 23135
subst 23023 23028 23025 23131 23136
subst 23023 23025 23015 23026 23137
refl 23019
law 23139
subst 23022 23018 23015 23138 23140
+ 23005 1
+ 5 23132
= 23142 23143
spec 22 22987 19722
spec 23144 51 23145
subst 23014 23019 23016 23141 23146
subst 23014 23016 22989 23017 23147
refl 23010
law 23149
subst 23013 23009 22989 23148 23150
+ 23006 1
+ 51 23142
= 23152 23153
spec 3779 22988 3780
spec 23154 51 23155
subst 23008 23010 22990 23151 23156
s 22989
= 1 23007
+ 22989 0
s 23160
+ 23006 0
s 23162
= 23163 193
add0 22989
law 23165
refl 23161
law 23167
subst 23164 23160 22989 23166 23168
addS 22989 0
law 23170
subst 23008 23161 23158 23169 23171
refl 22999
law 23173
subst 23159 22999 23158 23172 23174
= 22996 193
= 22995 1
+ 1 22974
+ 1 23178
+ 51 23179
* 302 23180
+ 5 410
+ 5 23182
+ 51 23183
* 3696 23184
= 23185 1
+ 1 22984
+ 23180 23187
+ 5 23001
+ 23184 23189
= 23190 1
+ 23179 23187
+ 51 23192
+ 23183 23189
+ 51 23194
= 23195 302
= 23194 1
+ 23178 23187
+ 1 23198
+ 23182 23189
+ 5 23200
= 23201 8
= 23200 1
+ 22974 23187
+ 1 23204
+ 410 23189
+ 5 23206
= 23207 8
+ 410 8
+ 5 23045
= 23209 23210
spec 23052 1 23053
spec 23211 22984 23212
refl 23205
law 23214
subst 23208 23204 22986 23213 23215
+ 23182 1
= 23217 23210
spec 22 22974 19722
spec 23218 23187 23219
subst 23203 23205 22987 23216 23220
refl 23199
law 23222
subst 23202 23198 22987 23221 23223
+ 23183 1
+ 5 23217
= 23225 23226
spec 22 23178 19722
spec 23227 23187 23228
subst 23197 23199 22988 23224 23229
refl 23193
law 23231
subst 23196 23192 22988 23230 23232
+ 23184 1
+ 51 23225
= 23234 23235
spec 3779 23179 3780
spec 23236 23187 23237
subst 23191 23193 22989 23233 23238
* 51 23180
* 1 23180
+ 23240 23241
* 51 23184
* 5 23184
+ 23243 23244
= 23245 1
+ 23180 23241
+ 23184 23244
= 23248 23234
= 23244 1
* 1 23179
+ 52 23251
* 5 23183
+ 9917 23253
= 23254 1
+ 1 23251
+ 5 23253
= 23257 8
= 23253 1
* 1 23178
+ 22974 23260
* 5 23182
+ 410 23262
= 23263 23045
* 5 8
+ 410 59
= 23265 23266
spec 73 1 19821
spec 23267 22974 23268
refl 23261
law 23270
subst 23264 23260 22983 23269 23271
spec 23267 23178 23268
subst 23259 23261 22984 23272 23273
refl 23256
law 23275
subst 23258 23251 22984 23274 23276
+ 1 23253
= 23254 23278
refl 23252
law 23280
subst 23279 52 1 9920 23281
subst 23255 23256 23187 23277 23282
spec 19835 23179 19836
subst 23250 23252 23187 23283 23284
refl 23247
law 23286
subst 23249 23241 23187 23285 23287
+ 1 23244
= 23245 23289
= 23243 1
* 51 23179
+ 21770 23292
* 51 23183
+ 21770 23294
= 23295 1
+ 51 23292
+ 51 23294
= 23298 302
= 23294 1
* 51 23178
+ 55 23301
* 51 23182
+ 233 23303
= 23304 1
+ 1 23301
+ 5 23303
= 23307 8
= 23303 1
* 51 22974
+ 55 23310
* 51 410
+ 233 23312
= 23313 1
+ 1 23310
+ 5 23312
= 23316 8
spec 56 22974 3587
refl 23315
law 23319
subst 23317 23310 22974 23318 23320
+ 1 23312
= 23313 23322
refl 23311
law 23324
subst 23323 55 1 13867 23325
subst 23314 23315 23178 23321 23326
spec 13333 1 13334
spec 13332 22974 23328
subst 23309 23311 23178 23327 23329
refl 23306
law 23331
subst 23308 23301 23178 23330 23332
+ 1 23303
= 23304 23334
refl 23302
law 23336
subst 23335 55 1 13867 23337
subst 23305 23306 23179 23333 23338
spec 13332 23178 23328
subst 23300 23302 23179 23339 23340
refl 23297
law 23342
subst 23299 23292 23179 23341 23343
+ 1 23294
= 23295 23345
refl 23293
law 23347
subst 23346 21770 51 21785 23348
subst 23296 23297 23180 23344 23349
spec 21792 23179 21793
subst 23291 23293 23180 23350 23351
refl 23242
law 23353
subst 23290 23240 23180 23352 23354
subst 23246 23247 23188 23288 23355
spec 12183 1 12184
spec 12182 23180 23357
subst 23186 23242 23188 23356 23358
subst 23186 23188 22989 23239 23359
* 302 22991
* 3696 22994
= 23362 12180
= 22994 1
* 302 302
* 3696 3696
= 23366 1
+ 302 23178
spec 3778 23178 22227
* 1 302
+ 21790 23370
* 51 3696
* 5 3696
+ 23372 23373
= 23374 1
+ 302 23370
+ 3696 23373
= 23377 3776
= 23373 1
+ 52 22974
+ 9917 410
+ 1 410
= 23381 23382
refl 23380
law 23384
subst 23383 52 1 9920 23385
spec 19835 1 19836
subst 23379 23380 23178 23386 23387
refl 23376
law 23389
subst 23378 23370 23178 23388 23390
+ 1 23373
= 23374 23392
= 23372 1
+ 21770 233
= 23395 1
+ 51 55
+ 51 233
= 23398 302
refl 23397
law 23400
subst 23399 55 1 13867 23401
+ 1 233
= 23395 23403
refl 21791
law 23405
subst 23404 21770 51 21785 23406
subst 23396 23397 302 23402 23407
spec 21792 1 21793
subst 23394 21791 302 23408 23409
refl 23371
law 23411
subst 23393 21790 302 23410 23412
subst 23375 23376 23368 23391 23413
spec 12182 302 23357
subst 23367 23371 23368 23414 23415
subst 23367 23368 23180 23369 23416
* 302 193
* 3696 6
= 23419 12180
refl 23418
law 23421
subst 23420 193 302 22247 23422
* 1 6
= 22994 23424
refl 22991
law 23426
subst 23425 193 302 22247 23427
subst 23364 23418 23365 23423 23428
subst 23364 23365 23180 23417 23429
refl 23361
law 23431
subst 23363 22991 23180 23430 23432
* 1 22994
= 22995 23434
refl 22992
law 23436
subst 23435 193 302 22247 23437
subst 23177 23361 23181 23433 23438
subst 23177 23181 22989 23360 23439
refl 22993
law 23441
subst 23176 22992 22989 23440 23442
subst 22998 23158 22999 23175 23443
subst 22998 22999 22990 23157 23444
subst 22997 22993 22990 23445 23442
+ 51 302
+ 51 23178
* 23447 23448
+ 51 3696
+ 51 23182
* 23450 23451
= 23452 1
+ 1 23187
+ 51 23454
+ 23448 23455
+ 5 23189
+ 51 23457
+ 23451 23458
= 23459 1
+ 23178 23455
+ 51 23461
+ 23182 23458
+ 51 23463
= 23464 302
= 23463 1
+ 22974 23455
+ 1 23467
+ 410 23458
+ 5 23469
= 23470 8
= 23469 1
+ 22974 23454
+ 51 23473
+ 410 23457
+ 51 23475
= 23476 302
= 23475 1
spec 23211 23187 23212
subst 23478 23205 22987 23216 23479
refl 23474
law 23481
subst 23477 23473 22987 23480 23482
spec 23047 23454 23054
subst 23472 23474 23015 23483 23484
refl 23468
law 23486
subst 23471 23467 23015 23485 23487
spec 23218 23455 23219
subst 23466 23468 23016 23488 23489
subst 23466 23016 22989 23017 23490
refl 23462
law 23492
subst 23465 23461 22989 23491 23493
+ 23451 1
+ 51 23217
= 23495 23496
spec 3779 23178 3780
spec 23497 23455 23498
subst 23460 23462 22990 23494 23499
* 51 23448
* 302 23448
+ 23501 23502
* 51 23451
* 3696 23451
+ 23504 23505
= 23506 1
+ 23448 23502
+ 23451 23505
= 23509 23495
= 23505 1
+ 1 22983
+ 23448 23512
+ 5 23000
+ 23451 23514
= 23515 1
+ 23178 23512
+ 51 23517
+ 23182 23514
+ 51 23519
= 23520 302
= 23519 1
+ 22974 23512
+ 1 23523
+ 410 23514
+ 5 23525
= 23526 8
spec 23211 22983 23212
refl 23524
law 23529
subst 23527 23523 23187 23528 23530
spec 23218 23512 23219
subst 23522 23524 23454 23531 23532
refl 23518
law 23534
subst 23521 23517 23454 23533 23535
spec 23497 23512 23498
subst 23516 23518 23455 23536 23537
* 1 23448
+ 23501 23539
* 5 23451
+ 23504 23541
= 23542 1
+ 23448 23539
+ 23451 23541
= 23545 23495
= 23541 1
+ 52 23260
+ 9917 23262
= 23549 1
+ 1 23260
+ 5 23262
= 23552 8
refl 23551
law 23554
subst 23553 23260 22983 23269 23555
+ 1 23262
= 23549 23557
refl 23548
law 23559
subst 23558 52 1 9920 23560
subst 23550 23551 23512 23556 23561
spec 19835 23178 19836
subst 23547 23548 23512 23562 23563
refl 23544
law 23565
subst 23546 23539 23512 23564 23566
+ 1 23541
= 23542 23568
= 23504 1
+ 21770 23301
+ 21770 23303
= 23572 1
+ 51 23301
+ 51 23303
= 23575 302
refl 23574
law 23577
subst 23576 23301 23178 23330 23578
= 23572 23334
refl 23571
law 23581
subst 23580 21770 51 21785 23582
subst 23573 23574 23448 23579 23583
spec 21792 23178 21793
subst 23570 23571 23448 23584 23585
refl 23540
law 23587
subst 23569 23501 23448 23586 23588
subst 23543 23544 23513 23567 23589
spec 12182 23448 23357
subst 23511 23540 23513 23590 23591
subst 23511 23513 23455 23538 23592
refl 23508
law 23594
subst 23510 23502 23455 23593 23595
+ 1 23505
= 23506 23597
refl 23503
law 23599
subst 23598 23501 23448 23586 23600
subst 23507 23508 23456 23596 23601
* 23450 1
+ 55 12180
= 23603 23604
spec 12183 302 12184
spec 23605 23448 23606
subst 23453 23503 23456 23602 23607
subst 23453 23456 22990 23500 23608
* 193 1
s 23610
* 23447 23611
* 23450 22980
= 23613 23603
= 22980 1
+ 23178 51
+ 23182 51
= 23617 1
+ 51 22974
+ 1 23619
spec 21141 22974 21143
+ 22974 51
+ 1 23622
+ 410 51
+ 5 23624
= 23625 8
= 23045 23382
spec 15 22974 3587
spec 23627 51 23628
refl 23623
law 23630
subst 23626 23622 23619 23629 23631
spec 23218 51 23219
subst 23618 23623 23620 23632 23633
subst 23618 23620 23448 23621 23634
s 23178
= 1 23617
+ 23178 0
s 23638
+ 23182 0
s 23640
= 23641 193
add0 23178
law 23643
refl 23639
law 23645
subst 23642 23638 23178 23644 23646
addS 23178 0
law 23648
subst 23618 23639 23636 23647 23649
refl 23616
law 23651
subst 23637 23616 23636 23650 23652
= 22980 193
= 22979 1
* 302 1
* 3696 5
= 23657 1
+ 55 22974
+ 233 410
= 23660 23382
refl 23659
law 23662
subst 23661 55 1 13867 23663
spec 12182 1 23357
subst 23658 23659 23178 23664 23665
= 22979 64
refl 23610
law 23668
subst 23667 193 302 22247 23669
subst 23655 23656 23178 23666 23670
refl 23611
law 23672
subst 23654 23610 23178 23671 23673
subst 23615 23636 23616 23653 23674
subst 23615 23616 23448 23635 23675
refl 23612
law 23677
subst 23614 23611 23448 23676 23678
* 1 22980
= 22981 23680
s 193
= 16793 1
+ 302 51
+ 3696 51
= 23685 1
+ 51 22231
+ 51 22203
= 23688 302
refl 23687
law 23690
subst 23689 22231 302 22233 23691
spec 3778 51 22227
subst 23686 23687 23447 23692 23693
s 302
= 1 23685
+ 302 0
s 23697
+ 3696 0
s 23699
= 23700 193
add0 302
law 23702
refl 23698
law 23704
subst 23701 23697 302 23703 23705
addS 302 0
law 23707
subst 23686 23698 23695 23706 23708
refl 23684
law 23710
subst 23696 23684 23695 23709 23711
= 16793 193
refl 23682
law 23714
subst 23713 193 302 22247 23715
subst 23683 23695 23684 23712 23716
subst 23683 23684 23447 23694 23717
* 23682 23611
refl 23719
law 23720
subst 23681 23682 23447 23718 23721
subst 22982 23612 23449 23679 23722
subst 22982 23449 22990 23609 23723
subst 22982 22990 22993 23446 23724
subst 22977 193 5 22978 23725
mp 22970 22971 23726
intro 23727
mp 22967 3587 23728
intro 23729
gen 23730
mp 196 22961 23731
intro 23732
dne 23733
intro 23734
gen 23735
mp 418 22959 23736
intro 23737
spec 9945 1 9946
mp 315 23739 3587
mp 7691 23740 7731
intro 23741
mp 192 7743 23742
intro 23743
gen 23744
mp 409 23738 23745
intro 23746
imp 396 89
all 23748
= 18438 17
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
imp 687 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
* 193 5
spec 386 23760 3587
spec 23759 17 23761
imp 695 89
all 23763
imp 23764 89
spec 23763 1 3587
imp 18445 695
* 452 1
+ 23768 5
= 23769 583
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
imp 16286 23774
imp 23775 89
imp 23776 16295
all 23777
= 389 590
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
imp 257 23783
imp 23784 89
= 590 259
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
imp 257 23790
imp 23791 89
imp 23785 23792
all 23793
all 23794
spec 400 112 3587
spec 23795 17 23796
spec 23778 5 23797
spec 23767 1 23798
mp 396 23799 3587
mp 266 23766 23800
intro 23801
mp 23765 3587 23802
intro 23803
gen 23804
mp 23749 23762 23805
intro 23806
dne 23807
gen 23808
gen 23809
gen 23810
mp 407 23747 23811
intro 23812
mp 395 3587 18584
intro 23814
dne 23815
mp 257 3587 23816
mp 393 3587 3587
intro 23818
intro 23819
mp 395 3587 23820
intro 23821
dne 23822
spec 535 1 3587
= 1 18597
subst 23825 389 127 3587 18605
subst 5525 389 259 18606 23826
mp 260 23824 23827
intro 23828
mp 537 3587 23829
intro 23830
gen 23831
mp 392 23823 23832
intro 23833
dne 23834
mp 263 23817 23835
intro 23836
intro 23837
gen 23838
gen 23839
gen 23840
gen 23841
mp 401 23813 23842
intro 23843
= 375 168
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 373 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 385 23854
all 23855
= 7 168
imp 23857 89
all 23858
imp 23859 89
+ 1403 5
= 23861 0
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
imp 23860 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
ind 385
+ 58 0
= 23873 0
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 306 23878
imp 23879 89
spec 23869 0 3587
mp 306 3587 22173
* 193 0
+ 23883 0
= 23884 0
spec 23875 0 3587
* 6 0
+ 23887 0
= 23888 1
mul0 193
law 23890
add0 23883
law 23892
subst 23889 23883 0 23891 23893
mp 23885 23886 23894
intro 23895
mp 23877 23882 23896
intro 23897
mp 23880 23881 23898
intro 23899
mp 23871 23872 23900
+ 642 5
= 23902 369
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
imp 9518 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
mp 379 3587 3587
intro 23913
intro 23914
mp 381 3587 23915
intro 23916
dne 23917
+ 10976 5
= 23919 632
imp 23920 89
all 23921
imp 23922 89
imp 23923 89
imp 21378 23924
imp 23925 89
imp 23926 89
all 23927
imp 23928 89
= 6 369
imp 23930 89
= 8555 632
imp 23932 89
all 23933
imp 23934 89
+ 642 168
= 23936 369
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 23935 23941
imp 23942 89
spec 23927 6 3587
imp 22202 89
imp 23945 8625
imp 15318 23946
spec 210 6 3587
spec 23947 369 23948
mp 17791 23949 3587
mp 23931 23950 3587
mp 23935 3587 23951
+ 374 6
= 23953 168
spec 23938 1 3587
+ 639 168
= 23956 1
s 375
s 18627
= 23959 193
refl 23958
law 23961
subst 23960 375 17 3587 23962
addS 374 5
law 23964
subst 23957 23958 168 23963 23965
mp 23954 23955 23966
intro 23967
mp 23940 23952 23968
intro 23969
mp 23943 23944 23970
intro 23971
mp 23929 3587 23972
intro 23973
+ 642 0
= 23975 369
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 10841 23980
imp 23981 89
spec 23927 0 3587
spec 306 112 3587
mp 10841 3587 23984
* 369 193
+ 23986 0
= 23987 168
spec 23977 193 3587
+ 19030 0
= 23990 1
+ 374 369
= 18875 1
+ 64 1
+ 64 168
= 23994 23995
= 1 632
= 1 168
refl 6
law 23999
subst 23998 6 369 3587 24000
refl 369
law 24002
subst 23997 369 6 24001 24003
+ 58 6
refl 24005
law 24006
subst 23996 6 369 24004 24007
subst 23993 23953 168 23966 24008
mulS 369 1
law 24010
add0 23986
law 24012
subst 23991 23986 23992 24011 24013
subst 23991 23992 168 24009 24014
mp 23988 23989 24015
intro 24016
mp 23979 23985 24017
intro 24018
mp 23982 23983 24019
intro 24020
mp 23929 3587 24021
intro 24022
mp 23931 23974 24023
intro 24024
dne 24025
mp 23929 3587 24026
intro 24027
gen 24028
mp 378 23918 24029
intro 24030
dne 24031
intro 24032
mp 381 3587 18766
intro 24034
dne 24035
mp 373 24033 24036
mp 23912 3587 24037
intro 24038
gen 24039
mp 384 3587 24040
intro 24041
dne 24042
intro 24043
gen 24044
mp 23856 23901 24045
gen 24046
mp 387 23844 24047
intro 24048
imp 8630 354
imp 315 24050
all 24051
imp 24052 358
imp 24053 89
imp 24054 89
imp 315 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 366 24060
all 24061
imp 7665 354
imp 315 24063
all 24064
imp 24065 200
imp 24066 89
imp 24067 89
imp 315 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
ind 366
= 59 168
imp 24075 89
all 24076
imp 24077 89
imp 7665 24078
imp 315 24079
all 24080
imp 102 89
imp 24081 24082
imp 24083 89
imp 24084 89
imp 306 24085
imp 24086 89
spec 24071 193 3587
= 302 0
imp 24089 89
all 24090
imp 24091 89
spec 181 0 3587
spec 3743 1 3744
spec 3742 0 24094
mp 315 24095 3587
mp 7665 24096 3587
mp 24092 24093 24097
intro 24098
dne 24099
intro 24100
intro 24101
gen 24102
mp 24081 3587 24103
mp 102 24104 18420
intro 24105
mp 24084 23882 24106
intro 24107
mp 24087 24088 24108
intro 24109
mp 24073 24074 24110
= 8 632
imp 24112 89
all 24113
imp 24114 89
imp 24115 354
imp 315 24116
all 24117
imp 706 89
imp 24118 24119
imp 24120 89
imp 24121 89
imp 315 24122
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
* 5 168
= 302 24128
imp 24129 89
all 24130
imp 24131 89
* 17 369
= 59 24133
imp 24134 89
all 24135
imp 24136 89
imp 8630 24137
imp 315 24138
all 24139
= 113 24128
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24140 24145
imp 24146 89
imp 24147 89
imp 24132 24148
imp 24149 89
spec 24125 23424 3587
= 302 168
imp 24152 89
all 24153
imp 24154 89
spec 322 1 3587
spec 321 6 24156
mp 315 24157 3587
spec 306 5 3587
mp 24155 24158 24159
mp 24132 3587 24160
imp 23998 89
= 70 112
imp 24163 89
all 24164
imp 24165 89
= 70 148
imp 24167 89
all 24168
imp 24169 89
imp 24166 24170
spec 335 1 3587
spec 334 5 24172
spec 24171 168 24173
imp 434 487
imp 315 24175
spec 24176 1 3587
mp 315 24177 3587
spec 337 17 21496
spec 209 168 19118
mp 8630 24180 3587
mp 24162 24181 3587
mp 373 24179 24182
mp 350 24178 24183
mp 354 24174 24184
mp 24137 3587 24185
intro 24186
= 64 24128
spec 24135 5 3587
= 7264 24133
subst 5592 1 168 3587 5703
* 1 369
= 374 24192
spec 66 168 3587
spec 24193 5 24194
subst 24190 168 1 24191 24195
mp 24188 24189 24196
intro 24197
mp 24137 3587 24198
intro 24199
mp 24162 24187 24200
intro 24201
dne 24202
intro 24203
intro 24204
gen 24205
mp 24140 3587 24206
= 8 24128
imp 24208 89
all 24209
imp 24210 89
spec 17598 1 17599
spec 19265 23424 24212
mp 121 24213 3587
spec 345 1 3587
spec 344 6 24215
mp 24155 24216 24159
mp 24211 24214 24217
mp 24144 24207 24218
intro 24219
mp 24147 24161 24220
intro 24221
mp 24150 24151 24222
intro 24223
intro 24224
mp 121 3587 3587
intro 24226
intro 24227
mp 359 3587 24228
intro 24229
dne 24230
mp 121 24225 24231
intro 24232
mp 357 3587 3587
intro 24234
intro 24235
mp 359 3587 24236
intro 24237
dne 24238
mp 357 24233 24239
intro 24240
mp 360 3587 3587
intro 24242
intro 24243
mp 362 3587 24244
intro 24245
dne 24246
mp 360 24241 24247
intro 24248
mp 362 3587 17756
intro 24250
dne 24251
mp 315 24249 24252
intro 24253
mp 363 24254 3587
mp 24127 3587 24255
intro 24256
gen 24257
mp 365 3587 24258
intro 24259
dne 24260
intro 24261
gen 24262
mp 24062 24111 24263
gen 24264
mp 368 24049 24265
intro 24266
+ 19775 1
= 24268 69
imp 24269 89
all 24270
imp 24271 89
= 25 19775
imp 24273 89
all 24274
imp 24275 89
= 113 20531
imp 24277 89
all 24278
imp 24279 89
+ 20531 1
= 24281 5
imp 24282 89
all 24283
imp 24284 89
imp 24285 121
imp 24280 24286
spec 19266 9917 19267
spec 24287 59 24288
= 5 9917
spec 19121 9917 19122
= 1 19775
refl 9917
law 24293
subst 24292 9917 5 19793 24294
mp 24290 24291 24295
mp 24276 24289 24296
= 24281 148
imp 24298 89
all 24299
imp 24300 89
imp 315 24301
imp 9281 24302
= 147 4243
imp 24304 89
all 24305
imp 24306 89
imp 108 24307
imp 9337 24308
all 24309
+ 7305 1
= 24311 148
imp 24312 89
all 24313
imp 24314 89
imp 108 24315
imp 2730 24316
all 24317
all 24318
spec 157 5 3587
spec 24319 5 24320
spec 24310 51 24321
spec 24303 1 24322
mp 9674 24323 17785
mp 315 24324 3587
mp 24272 24297 24325
intro 24326
gen 24327
gen 24328
mp 346 24267 24329
intro 24330
+ 22205 1
= 24332 22203
imp 24333 89
all 24334
imp 24335 89
= 12255 18
imp 24337 89
all 24338
imp 24339 89
imp 24340 6018
all 24341
spec 166 5 3587
spec 24342 1 24343
spec 164 51 24344
= 169 22203
imp 24346 89
all 24347
imp 24348 89
= 24332 168
imp 24350 89
all 24351
imp 24352 89
+ 20673 1
= 24354 369
imp 24355 89
all 24356
imp 24357 89
= 24354 5
imp 24359 89
all 24360
imp 24361 89
imp 15318 24362
imp 24358 24363
+ 3627 1
= 24365 17
imp 24366 89
all 24367
imp 24368 89
= 24365 5
imp 24370 89
all 24371
imp 24372 89
imp 108 24373
imp 24369 24374
all 24375
spec 125 22203 3587
spec 24376 6 24377
spec 24364 22231 24378
= 22203 6
imp 22207 24362
spec 110 22203 3587
spec 24381 6 24382
subst 23998 6 3696 22220 24000
subst 22207 3696 6 24384 22204
mp 24380 24383 24385
mp 24353 24379 24386
= 7 22203
imp 24388 89
all 24389
imp 24390 89
= 736 168
imp 24392 89
all 24393
imp 24394 89
imp 186 15318
imp 24395 24396
spec 15323 193 15324
spec 24397 22231 24398
mp 173 24399 3587
= 193 22231
imp 22230 186
spec 110 193 3587
spec 24402 22231 24403
subst 22234 22231 302 22233 22245
subst 22230 302 22231 24405 22247
mp 24401 24404 24406
mp 24391 24400 24407
mp 24349 24387 24408
mp 24336 24345 24409
intro 24410
gen 24411
gen 24412
mp 339 24331 24413
intro 24414
= 5590 419
imp 24416 89
all 24417
imp 24418 89
* 112 64
= 24420 69
spec 24417 64 3587
* 127 7254
= 24423 1
* 324 5
* 4243 17
= 24426 7264
refl 24425
law 24428
subst 24427 324 17 3587 24429
= 1 24426
spec 13171 1 13172
spec 20575 5 24432
subst 24431 24425 24420 24433 24429
subst 24424 24425 69 24430 24434
mp 24421 24422 24435
intro 24436
mp 24419 3587 24437
intro 24438
gen 24439
mp 327 3587 24440
intro 24441
dne 24442
intro 24443
gen 24444
gen 24445
gen 24446
mp 336 24415 24447
intro 24448
+ 21770 1
= 24450 69
imp 24451 89
all 24452
imp 24453 89
= 302 21770
imp 24455 89
all 24456
imp 24457 89
= 24450 5
imp 24459 89
all 24460
imp 24461 89
imp 24462 315
imp 24458 24463
spec 3743 21770 3744
spec 24464 59 24465
= 51 21770
= 51 1
imp 24468 315
spec 110 51 3587
spec 24469 21770 24470
= 1 21770
refl 21770
law 24473
subst 24472 21770 51 21785 24474
mp 24467 24471 24475
mp 24458 24466 24476
= 24450 148
imp 24478 89
all 24479
imp 24480 89
imp 315 24481
imp 564 24482
= 19323 4243
imp 24484 89
all 24485
imp 24486 89
imp 108 24487
imp 430 24488
all 24489
spec 19338 5 19339
spec 24490 51 24491
spec 24483 1 24492
mp 311 24493 3587
mp 315 24494 3587
mp 24454 24477 24495
intro 24496
intro 24497
gen 24498
gen 24499
mp 323 24449 24500
intro 24501
imp 97 306
spec 175 0 3587
spec 24503 1 24504
mp 97 24505 7697
gen 24506
mp 307 24502 24507
intro 24508
= 51 240
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
imp 238 24514
imp 24515 89
= 51 259
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
imp 257 24521
imp 24522 89
= 51 278
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 276 24528
imp 24529 89
imp 24523 24530
imp 251 24531
all 24532
all 24533
imp 24516 89
imp 24534 24535
imp 24536 89
imp 24537 89
imp 24516 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
spec 299 51 3587
s 21770
= 232 24545
imp 24546 89
all 24547
imp 24548 89
* 1 24545
+ 24550 51
= 51 24551
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
imp 24549 24556
imp 24557 89
* 168 51
s 24559
= 7 24560
imp 24561 89
all 24562
imp 24563 89
* 1 24560
+ 24565 5
= 51 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
imp 24564 24571
imp 24572 89
* 270 51
s 24574
= 269 24575
imp 24576 89
all 24577
imp 24578 89
* 1 24575
+ 24580 267
= 51 24581
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 24579 24586
imp 24587 89
imp 24573 24588
imp 251 24589
all 24590
all 24591
imp 24558 89
imp 24592 24593
imp 24594 89
imp 24595 89
imp 24558 24596
imp 24597 89
spec 24541 51 3587
+ 231 0
= 24600 24545
spec 24547 0 3587
= 24600 1
+ 51 51
= 1 24545
= 24545 1
= 1 24604
= 24604 1
+ 51 0
s 24609
= 24610 193
refl 24610
law 24612
subst 24611 24609 51 9526 24613
addS 51 0
law 24615
subst 24608 24610 231 24614 24616
refl 24604
law 24618
subst 24607 24604 231 24617 24619
= 24545 193
refl 24545
law 24622
subst 24621 21770 51 21785 24623
subst 24606 231 24604 24620 24624
subst 24605 24545 24604 24625 24623
+ 24604 0
add0 24604
law 24628
= 24600 6383
refl 24600
law 24631
subst 24630 231 24604 24620 24632
subst 24603 24627 24604 24629 24633
subst 24603 24604 24545 24626 24634
mp 24601 24602 24635
intro 24636
mp 24549 3587 24637
* 0 24545
+ 24639 51
= 51 24640
spec 24553 0 3587
= 1 24640
= 24640 1
+ 0 51
spec 3 51 3587
= 24640 22231
= 24639 1
* 0 24604
spec 49 24604 3587
= 24639 48
refl 24639
law 24652
subst 24651 24545 24604 24625 24653
subst 24648 24649 0 24650 24654
refl 24640
law 24656
subst 24647 24639 0 24655 24657
subst 24644 24645 51 24646 24658
subst 24643 24640 51 24659 24657
mp 24641 24642 24660
intro 24661
mp 24555 24638 24662
intro 24663
mp 24558 3587 24664
mp 24592 3587 17834
mp 24558 24666 24664
intro 24667
mp 24595 24665 24668
intro 24669
mp 24598 24599 24670
intro 24671
mp 24543 24544 24672
intro 24673
mp 301 24509 24674
intro 24675
imp 117 89
= 221 220
* 112 193
= 220 24679
imp 24680 8671
imp 1770 24681
= 24679 221
imp 24683 6135
imp 6018 24684
all 24685
spec 226 5 3587
spec 24686 17 24687
spec 24682 1 24688
imp 24119 434
spec 206 17 3587
spec 24690 5 24691
mp 24677 24692 3587
mp 446 24689 24693
* 112 6
= 1 24695
refl 220
law 24697
subst 24696 220 221 3587 24698
mp 24678 24694 24699
subst 5527 5 17 24700 5588
mp 37 3587 24701
intro 24702
= 24679 220
imp 24704 8669
imp 132 24705
* 127 193
= 24707 221
= 127 5
imp 24708 24709
imp 5770 24710
all 24711
spec 226 17 3587
spec 24712 5 24713
spec 24706 1 24714
mp 117 24715 3587
mp 222 24716 3587
mp 37 3587 24717
intro 24718
mp 24677 24703 24719
intro 24720
dne 24721
intro 24722
gen 24723
gen 24724
gen 24725
mp 230 24676 24726
intro 24727
= 23424 0
= 127 128
= 1 9744
refl 9711
law 24732
subst 24731 9711 112 20680 24733
subst 24730 0 1 7731 24734
subst 10022 113 17 3587 24735
intro 24736
= 23994 0
= 13427 0
imp 24739 191
spec 218 64 3587
spec 24740 1 24741
+ 7254 5
= 24743 1
= 1 24128
mulS 1 5
law 24746
refl 23424
law 24748
subst 24745 23424 23994 24747 24749
subst 24744 23424 0 3587 24750
mp 24738 24742 24751
mp 191 24737 24752
intro 24753
+ 24695 23424
+ 24695 0
= 24755 24756
+ 1 24128
= 24758 6383
= 24128 0
imp 24759 24760
+ 1 24133
= 24762 13
= 24133 5
imp 24763 24764
all 24765
spec 46 23424 3587
spec 24766 0 24767
spec 24761 24695 24768
* 127 168
+ 24770 24128
= 24771 1
* 113 6
* 12254 168
= 24774 1
* 17 6
* 112 168
= 24777 1
+ 24770 0
= 1 24779
add0 24695
law 24781
refl 24756
law 24783
subst 24780 24756 24695 24782 24784
= 1 24770
refl 24695
law 24787
subst 24786 24695 24776 3587 24788
subst 24778 24695 24756 24785 24789
* 1 168
= 24774 24791
refl 24773
law 24793
subst 24792 113 17 3587 24794
subst 24775 24776 24756 24790 24795
+ 12678 112
+ 64 24797
+ 1 24798
= 1 24774
* 6133 3696
+ 5 127
* 24802 3713
= 24803 1
+ 1 64
+ 24805 24797
+ 22459 1
+ 5 13427
= 24807 24808
spec 22 64 19722
spec 24809 24797 24810
* 1 3696
* 112 3696
+ 24812 24813
* 5 3713
* 127 3713
+ 24815 24816
= 24817 1
+ 24805 24813
+ 22459 24816
= 24820 24807
= 24816 1
+ 112 12678
spec 20141 12678 20142
+ 20531 148
* 127 51
+ 24826 146
= 24827 1
+ 112 148
+ 127 146
= 24830 128
refl 24829
law 24832
subst 24831 148 12678 21048 24833
= 24827 22769
spec 53 112 3587
refl 24825
law 24837
subst 24835 20531 112 24836 24838
subst 24828 24829 24823 24834 24839
* 127 302
+ 24826 5590
= 24841 24842
spec 22537 51 22538
spec 24843 5 24844
subst 24822 24825 24823 24840 24845
subst 24822 24823 24797 24824 24846
refl 24819
law 24848
subst 24821 24813 24797 24847 24849
+ 1 24816
= 24817 24851
= 24815 1
+ 52 64
+ 9917 7254
+ 1 7254
= 24855 24856
refl 24854
law 24858
subst 24857 52 1 9920 24859
spec 19835 5 19836
subst 24853 24854 24805 24860 24861
refl 24814
law 24863
subst 24852 24812 24805 24862 24864
subst 24818 24819 24806 24850 24865
* 24802 1
+ 59 5590
= 24867 24868
spec 79 112 19846
spec 24869 3696 24870
subst 24804 24814 24806 24866 24871
subst 24804 24806 24799 24811 24872
* 6133 6
* 24802 168
= 24875 24867
refl 24874
law 24877
subst 24876 6 3696 22220 24878
spec 20141 1 20142
subst 24792 113 6133 24880 24794
subst 24775 24874 24801 24879 24881
subst 24775 24801 24799 24873 24882
subst 24800 24773 24799 24883 24794
+ 24797 24805
+ 12722 127
+ 24886 22459
= 24887 1
+ 64 112
+ 1 24889
+ 12678 24890
+ 7254 127
+ 5 24892
+ 12722 24893
= 24894 1
+ 12678 24889
+ 1 24896
+ 12722 24892
+ 5 24898
= 24899 8
+ 12722 13427
+ 7254 21648
= 24901 24902
spec 22661 64 22662
spec 24903 112 24904
refl 24897
law 24906
subst 24900 24896 24798 24905 24907
spec 22661 1 22662
spec 21650 24889 24909
subst 24895 24897 24799 24908 24910
+ 112 24805
+ 12678 24912
+ 127 22459
+ 12722 24914
= 24915 21648
= 24914 1
+ 112 64
+ 1 24918
+ 127 7254
+ 5 24920
= 24921 8
spec 20141 64 20142
refl 24919
law 24924
subst 24922 24918 24889 24923 24925
spec 20162 64 20163
subst 24917 24919 24890 24926 24927
refl 24913
law 24929
subst 24916 24912 24890 24928 24930
+ 24886 1
+ 12722 128
= 24932 24933
+ 12680 5
+ 24935 1
= 24936 22657
all 24937
spec 23 12678 3587
spec 24938 112 24939
spec 24934 24805 24940
subst 24888 24913 24891 24931 24941
subst 24888 24891 24799 24911 24942
+ 24797 23424
+ 24886 24128
= 24945 24932
= 24128 1
= 24128 59
subst 24948 6 3696 22220 24749
subst 24947 24812 24805 24862 24949
refl 24944
law 24951
subst 24946 23424 24805 24950 24952
= 24771 24758
= 24770 1
= 24770 5590
subst 24956 6 3696 22220 24788
subst 24955 24813 24797 24847 24957
refl 24755
law 24959
subst 24954 24695 24797 24958 24960
subst 24772 24944 24885 24953 24961
subst 24772 24885 24799 24943 24962
subst 24772 24799 24773 24884 24963
subst 24772 24773 24756 24796 24964
mp 24757 24769 24965
mp 24729 24754 24966
mp 8669 3587 24967
intro 24968
gen 24969
mp 116 3587 24970
intro 24971
dne 24972
intro 24973
intro 24974
gen 24975
gen 24976
gen 24977
mp 227 24728 24978
intro 24979
+ 5 193
= 24981 0
= 193 0
imp 24982 24983
imp 217 24984
all 24985
= 6383 0
imp 24987 890
ind 217
mp 24988 24989 6404
= 9 0
nz 8
law 24992
s 18
= 24994 1
+ 17 6
= 1 24996
addS 5 1
law 24998
refl 24981
law 25000
subst 24997 24981 9 24999 25001
subst 24995 24981 0 3587 25002
mp 24991 24993 25003
intro 25004
dne 25005
intro 25006
intro 25007
gen 25008
mp 24986 24990 25009
gen 25010
mp 219 24980 25011
intro 25012
spec 16774 1 16775
mp 108 25014 3587
mp 187 25015 3587
mp 186 16154 25016
mp 204 25017 3587
mp 9669 16150 25018
intro 25019
dne 25020
intro 25021
intro 25022
gen 25023
gen 25024
mp 215 25013 25025
intro 25026
spec 1763 1 3587
= 8771 1
= 1 133
refl 135
law 25031
subst 25030 135 17 3587 25032
subst 8692 17 135 25033 8694
= 8771 128
+ 51 6133
+ 112 193
+ 127 6
= 1 25038
= 25038 1
+ 112 302
+ 127 3696
= 25042 1
+ 51 113
+ 51 12254
= 25045 302
refl 25044
law 25047
subst 25046 113 6133 24880 25048
+ 127 302
+ 51 128
= 25050 25051
spec 20153 51 20154
spec 25052 1 25053
subst 25043 25044 25036 25049 25054
= 25038 128
refl 25037
law 25057
subst 25056 193 302 22247 25058
subst 25040 25041 25036 25055 25059
subst 25039 25037 25036 25060 25058
+ 20486 1
+ 3631 5
= 25063 1
+ 3631 1
= 25065 25051
spec 3779 112 3780
spec 25066 1 25067
subst 25064 25044 25036 25049 25068
= 8771 13
refl 736
law 25071
subst 25070 369 20486 20690 25072
subst 25029 25062 25036 25069 25073
subst 25029 25036 25037 25061 25074
subst 25035 193 5 22978 25075
subst 25029 135 17 25034 25076
mp 1728 25028 25077
intro 25078
mp 1765 3587 25079
intro 25080
gen 25081
mp 196 7744 25082
intro 25083
dne 25084
mp 1731 3587 25085
intro 25086
= 112 113
= 1 9711
refl 9703
law 25090
subst 25089 9703 17 22607 25091
subst 25088 0 1 7731 25092
subst 5818 25 5 3587 25093
mp 37 3587 25094
intro 25095
dne 25096
mp 1731 3587 25097
intro 25098
mp 192 25087 25099
intro 25100
dne 25101
mp 1731 3587 25102
intro 25103
gen 25104
mp 107 3587 25105
intro 25106
dne 25107
intro 25108
intro 25109
gen 25110
gen 25111
mp 211 25027 25112
intro 25113
imp 1314 8564
all 25115
imp 206 25116
all 25117
imp 97 89
imp 25119 7665
all 25120
ind 206
mp 97 3587 7697
intro 25123
dne 25124
intro 25125
gen 25126
mp 25121 25122 25127
spec 175 1 3587
spec 174 17 25129
spec 24690 1 3587
= 633 6
imp 25132 89
all 25133
imp 25134 89
imp 706 25135
spec 175 17 3587
spec 25136 1 25137
mp 121 25138 3587
subst 8677 193 5 22978 25139
mp 1731 3587 25140
intro 25141
mp 358 25131 25142
mp 350 25130 25143
subst 24115 193 5 22978 25144
mp 7553 3587 25145
intro 25146
gen 25147
mp 196 7744 25148
intro 25149
dne 25150
mp 8564 3587 25151
intro 25152
spec 97 6 3587
subst 8630 0 1 7731 25154
mp 8564 3587 25155
intro 25156
mp 192 25153 25157
intro 25158
dne 25159
intro 25160
gen 25161
intro 25162
gen 25163
mp 25118 25128 25164
mp 207 25114 25165
intro 25166
imp 24983 89
= 6 193
imp 25169 89
all 25170
imp 25171 89
imp 25168 25172
imp 198 25173
all 25174
imp 890 89
= 0 193
imp 25177 89
all 25178
imp 25179 89
imp 25176 25180
ind 198
mp 890 3587 6403
intro 25183
dne 25184
intro 25185
mp 25181 25182 25186
= 193 193
spec 25170 1 3587
refl 193
law 25190
mp 25188 25189 25191
intro 25192
intro 25193
intro 25194
gen 25195
mp 25175 25187 25196
mp 199 25167 25197
intro 25198
spec 110 1 3587
spec 109 5 25200
subst 5527 5 1 3587 5588
mp 5592 25201 25202
mp 204 16155 25203
mp 9669 16150 25204
intro 25205
intro 25206
gen 25207
gen 25208
mp 190 25199 25209
intro 25210
nz 1
law 25212
= 24981 6391
+ 1 6
= 25215 6383
= 6 0
imp 25216 25217
+ 1 168
= 25219 13
= 168 5
imp 25220 25221
all 25222
spec 46 193 3587
spec 25223 0 25224
spec 25218 5 25225
= 24996 1
= 1 9703
refl 6391
law 25229
subst 25228 6391 5 9912 25230
subst 22187 5 6391 25231 3587
+ 17 3696
= 25233 1
+ 17 302
= 25235 22196
spec 19996 51 19997
spec 25236 1 25237
subst 25234 3777 22184 22194 25238
= 24996 25
subst 25240 193 302 22247 25001
subst 25227 21140 22184 25239 25241
subst 25227 22184 7 22225 25242
subst 25227 7 6391 25232 25243
mp 25214 25226 25244
mp 24983 25213 25245
mp 89 3587 25246
intro 25247
gen 25248
mp 179 3587 25249
intro 25250
dne 25251
intro 25252
gen 25253
mp 182 25211 25254
intro 25255
spec 24393 1 3587
+ 369 5
= 25258 193
subst 6142 25 5 3587 6160
subst 5527 5 25 25260 5588
= 25258 1
+ 51 42
s 25
s 135
= 1 25265
= 25265 1
+ 42 51
+ 5 112
+ 25269 51
= 25270 1
+ 1 3713
spec 21141 17 21143
+ 1 22205
+ 5 20673
= 25275 8
refl 25274
law 25277
subst 25276 22205 3713 22602 25278
+ 25269 1
= 25280 19994
spec 22 17 19722
spec 25281 51 25282
subst 25271 25274 25272 25279 25283
subst 25271 25272 25263 25273 25284
s 42
= 1 25270
+ 42 0
s 25288
+ 25269 0
s 25290
= 25291 193
add0 42
law 25293
refl 25289
law 25295
subst 25292 25288 42 25294 25296
addS 42 0
law 25298
subst 25271 25289 25286 25297 25299
refl 25268
law 25301
subst 25287 25268 25286 25300 25302
= 25265 193
spec 17605 1 17606
refl 25264
law 25306
subst 25304 25 42 25305 25307
subst 25267 25286 25268 25303 25308
subst 25267 25268 25263 25285 25309
subst 25266 25264 25263 25310 25307
+ 20486 5
= 25312 1
+ 51 135
= 25314 302
refl 22196
law 25316
subst 25315 25 42 25305 25317
= 25062 25044
spec 3779 17 3780
spec 25319 1 25320
subst 25313 22196 25263 25318 25321
= 25258 13
refl 169
law 25324
subst 25323 168 3713 22617 25325
subst 25262 22195 25263 25322 25326
subst 25262 25263 25264 25311 25327
subst 25259 25 5 25261 25328
mp 170 25257 25329
intro 25330
mp 24395 3587 25331
intro 25332
gen 25333
mp 107 3587 25334
intro 25335
dne 25336
intro 25337
gen 25338
gen 25339
mp 176 25256 25340
intro 25341
spec 130 1 3587
+ 113 5
= 25344 18
= 12255 113
= 12254 112
imp 25346 25347
= 17313 8
= 17312 5
imp 25349 25350
all 25351
spec 40 113 3587
spec 25352 17 25353
spec 25348 5 25354
+ 12254 17
= 25356 1
+ 1 25269
+ 133 5
= 1 25359
= 25359 1
+ 17 127
+ 25362 5
= 25363 1
+ 5 6133
spec 32 112 20012
+ 17 12254
= 25367 25
refl 19994
law 25369
subst 25368 113 6133 24880 25370
+ 25362 1
+ 17 128
= 25372 25373
spec 19681 112 19682
spec 25374 1 25375
subst 25364 19994 25365 25371 25376
subst 25364 25365 25358 25366 25377
= 25359 13
spec 20141 5 20142
refl 159
law 25381
subst 25379 135 25269 25380 25382
subst 25361 25280 25358 25378 25383
subst 25360 159 25358 25384 25382
+ 6133 5
+ 24802 17
= 25387 1
+ 1 135
+ 5 133
= 25390 8
refl 25389
law 25392
subst 25391 135 25269 25380 25393
+ 24802 1
= 25395 20161
spec 22 112 19722
spec 25396 5 25397
subst 25388 25389 25358 25394 25398
= 25356 42
refl 25344
law 25401
subst 25400 113 6133 24880 25402
subst 25357 25386 25358 25399 25403
subst 25357 25358 159 25385 25404
subst 25357 159 18 3587 25405
mp 25345 25355 25406
mp 114 25343 25407
intro 25408
mp 132 3587 25409
intro 25410
gen 25411
mp 162 3587 25412
intro 25413
dne 25414
intro 25415
gen 25416
gen 25417
gen 25418
mp 167 25342 25419
intro 25420
+ 13175 1
= 25422 146
imp 25423 89
all 25424
imp 25425 89
+ 13177 1
= 25427 13175
imp 25428 89
all 25429
imp 25430 89
+ 12678 5590
+ 13175 25432
= 25433 146
spec 25429 25432 3587
+ 12722 64
+ 13177 25436
= 25437 10051
= 1 19579
refl 546
law 25440
subst 25439 546 127 3587 25441
subst 14679 127 546 25442 14785
* 19579 5
+ 12722 25444
+ 13177 25445
* 19579 1
= 25446 25447
= 1 12254
refl 113
law 25450
subst 25449 113 17 3587 25451
subst 8692 17 113 25452 8694
= 25446 1
+ 12678 12680
+ 7262 25455
+ 64 25456
* 546 113
* 19579 12254
= 1 25459
= 25459 1
+ 5 435
* 25462 6133
+ 17 583
* 25464 24802
= 25465 1
+ 64 12678
+ 7262 12680
+ 25467 25468
+ 7254 12722
+ 10667 12695
+ 25470 25471
= 25472 1
+ 12678 25468
+ 64 25474
+ 12722 25471
+ 7254 25476
= 25477 13427
+ 12722 19653
+ 10667 21648
= 25479 25480
spec 22661 7262 22662
spec 25481 12680 25482
refl 25475
law 25484
subst 25478 25474 25456 25483 25485
+ 25470 1
= 25487 24902
spec 14324 12678 14325
spec 25488 25468 25489
subst 25473 25475 25457 25486 25490
* 5 6133
* 435 6133
+ 25492 25493
* 17 24802
* 583 24802
+ 25495 25496
= 25497 1
+ 25467 25493
+ 25470 25496
= 25500 25487
= 25496 1
+ 6985 13175
+ 7328 13177
= 25504 1
+ 7262 13175
+ 10667 13177
= 25507 19653
refl 25506
law 25509
subst 25508 13175 12680 13180 25510
+ 1 13177
= 25504 25512
refl 25503
law 25514
subst 25513 6985 7262 13224 25515
subst 25505 25506 25468 25511 25516
* 583 8
+ 7328 10015
= 25518 25519
spec 13295 1 13296
spec 25520 112 25521
subst 25502 25503 25468 25517 25522
refl 25499
law 25524
subst 25501 25493 25468 25523 25525
+ 1 25496
= 25497 25527
= 25495 1
+ 59 12678
+ 69 12722
= 25531 22481
refl 25530
law 25533
subst 25532 59 64 7267 25534
spec 72 112 13851
subst 25529 25530 25467 25535 25536
refl 25494
law 25538
subst 25528 25492 25467 25537 25539
subst 25498 25499 25469 25526 25540
* 25464 1
+ 70 10015
= 25542 25543
spec 13470 435 13471
spec 25544 6133 25545
subst 25466 25494 25469 25541 25546
subst 25466 25469 25457 25491 25547
* 25462 113
* 25464 12254
= 25550 25542
refl 25549
law 25552
subst 25551 113 6133 24880 25553
* 1 12254
= 25459 25555
spec 11946 5 11947
refl 25458
law 25558
subst 25556 546 25462 25557 25559
subst 25461 25549 25463 25554 25560
subst 25461 25463 25457 25548 25561
subst 25460 25458 25457 25562 25559
+ 7262 12678
+ 64 25564
+ 12680 25565
+ 10667 12722
+ 7254 25567
+ 12695 25568
= 25569 1
+ 12680 25564
+ 64 25571
+ 12695 25567
+ 7254 25573
= 25574 13427
= 25573 1
+ 12680 12678
+ 7262 25577
+ 12695 12722
+ 10667 25579
= 25580 19653
+ 12695 1
+ 1 12695
= 25582 25583
spec 15 12680 3587
spec 25584 12678 25585
refl 25578
law 25587
subst 25581 25577 25455 25586 25588
+ 12695 19653
+ 10667 25582
= 25590 25591
+ 12716 8
+ 12716 1
+ 5 25594
= 25593 25595
all 25596
spec 34 12680 3587
spec 25597 7262 25598
spec 25592 12678 25599
subst 25576 25578 25456 25589 25600
refl 25572
law 25602
subst 25575 25571 25456 25601 25603
+ 12695 13427
+ 7254 25582
= 25605 25606
spec 25597 64 25598
spec 25607 25564 25608
subst 25570 25572 25457 25604 25609
* 546 1
+ 12678 25611
+ 12680 25612
+ 12695 25445
= 25614 25582
= 25445 1
+ 64 7262
+ 12678 25617
+ 7254 10667
+ 12722 25619
= 25620 1
+ 12678 7262
+ 64 25622
+ 12722 10667
+ 7254 25624
= 25625 13427
spec 22482 7262 22483
refl 25623
law 25628
subst 25626 25622 25564 25627 25629
spec 24903 7262 24904
subst 25621 25623 25565 25630 25631
= 25445 21648
= 25444 1
* 25462 1
* 25464 5
= 25636 1
+ 59 6985
+ 69 7328
= 25639 1
+ 64 6985
+ 7254 7328
= 25642 13427
refl 25641
law 25644
subst 25643 6985 7262 13224 25645
= 25639 13865
refl 25638
law 25648
subst 25647 59 64 7267 25649
subst 25640 25641 25617 25646 25650
spec 25544 1 25545
subst 25637 25638 25617 25651 25652
= 25444 64
refl 25611
law 25655
subst 25654 546 25462 25557 25656
subst 25634 25635 25617 25653 25657
refl 25612
law 25659
subst 25633 25611 25617 25658 25660
subst 25616 25618 25565 25632 25661
refl 25613
law 25663
subst 25615 25612 25565 25662 25664
+ 1 25445
= 25446 25666
+ 13175 25612
refl 25668
law 25669
subst 25667 13175 12680 13180 25670
subst 25454 25613 25566 25665 25671
subst 25454 25566 25457 25610 25672
subst 25454 25457 25458 25563 25673
subst 25448 113 17 25453 25674
subst 25438 546 127 25443 25675
mp 25434 25435 25676
intro 25677
mp 25431 3587 25678
intro 25679
gen 25680
mp 116 3587 25681
intro 25682
dne 25683
mp 25426 3587 25684
intro 25685
gen 25686
mp 131 3587 25687
intro 25688
dne 25689
intro 25690
intro 25691
gen 25692
gen 25693
gen 25694
gen 25695
mp 158 25421 25696
intro 25697
+ 1033 1
= 25699 133
imp 25700 89
all 25701
imp 25702 89
+ 8203 1
= 25704 1033
imp 25705 89
all 25706
imp 25707 89
+ 1033 8
= 25709 133
spec 25706 8 3587
+ 8203 18
= 25712 6133
+ 19579 1
= 25712 25714
= 25712 1
+ 112 435
+ 5 25717
+ 1 25718
+ 546 113
+ 19579 12254
= 1 25721
= 25721 1
+ 25462 6133
+ 25464 24802
= 25725 1
+ 1 25717
+ 5 25727
spec 32 25717 20012
+ 435 6133
+ 5 25730
+ 583 24802
+ 17 25732
= 25733 25
= 25732 1
+ 1 1033
+ 5 8203
= 25737 8
spec 11946 112 11947
refl 25736
law 25740
subst 25738 1033 25717 25739 25741
+ 583 8
+ 5 1104
= 25743 25744
spec 11818 1 11819
spec 25745 112 25746
subst 25735 25736 25727 25742 25747
refl 25731
law 25749
subst 25734 25730 25727 25748 25750
+ 25464 1
+ 17 1104
= 25752 25753
spec 19681 435 19682
spec 25754 6133 25755
subst 25726 25731 25728 25751 25756
subst 25726 25728 25719 25729 25757
+ 25462 113
+ 25464 12254
= 25760 25752
refl 25759
law 25762
subst 25761 113 6133 24880 25763
+ 1 12254
= 25721 25765
refl 25720
law 25767
subst 25766 546 25462 25557 25768
subst 25723 25759 25724 25764 25769
subst 25723 25724 25719 25758 25770
subst 25722 25720 25719 25771 25768
+ 25717 13
+ 127 583
+ 25774 19731
= 25775 1
+ 1 25462
+ 112 25777
+ 5 25464
+ 127 25779
= 25780 1
+ 112 25462
+ 1 25782
+ 127 25464
+ 5 25784
= 25785 8
+ 127 25
= 25787 25373
spec 20153 5 20154
spec 25788 435 25789
refl 25783
law 25791
subst 25786 25782 25718 25790 25792
spec 20162 25462 20163
subst 25781 25783 25719 25793 25794
+ 435 13
+ 112 25796
+ 583 19731
+ 127 25798
= 25799 128
= 25798 1
+ 1 546
+ 5 19579
= 25803 8
refl 25802
law 25805
subst 25804 546 25462 25557 25806
spec 25745 5 25746
subst 25801 25802 25777 25807 25808
refl 25797
law 25810
subst 25800 25796 25777 25809 25811
+ 25774 1
+ 127 1104
= 25813 25814
+ 546 1
= 25816 20150
all 25817
spec 23 112 3587
spec 25818 435 25819
spec 25815 13 25820
subst 25776 25797 25778 25812 25821
subst 25776 25778 25719 25795 25822
+ 25717 8
+ 25774 18
= 25825 25813
refl 25824
law 25827
subst 25826 8 13 19954 25828
+ 1 18
= 25712 25830
refl 25709
law 25832
subst 25831 1033 25717 25739 25833
subst 25716 25824 25773 25829 25834
subst 25716 25773 25719 25823 25835
subst 25716 25719 25720 25772 25836
subst 25715 113 17 25453 25837
subst 25713 546 127 25443 25838
mp 25710 25711 25839
intro 25840
mp 25708 3587 25841
intro 25842
gen 25843
mp 116 3587 25844
intro 25845
dne 25846
mp 25703 3587 25847
intro 25848
gen 25849
mp 131 3587 25850
intro 25851
dne 25852
intro 25853
intro 25854
gen 25855
gen 25856
gen 25857
gen 25858
mp 145 25698 25859
intro 25860
= 12256 17
spec 2728 8 3587
+ 435 18
= 25864 1
= 25864 13
= 1 17312
subst 25867 12254 112 3587 17433
subst 6989 112 12254 25868 7241
+ 1 24802
+ 17312 5
= 1 25871
= 25871 1
+ 17602 5
= 25874 1
+ 5 5024
spec 32 127 20012
+ 17 546
= 25878 25
spec 3653 1 3654
refl 20161
law 25881
subst 25879 128 5024 25880 25882
+ 17602 1
+ 17 2139
= 25884 25885
spec 19681 127 19682
spec 25886 1 25887
subst 25875 20161 25876 25883 25888
subst 25875 25876 25870 25877 25889
= 25871 13
spec 3653 5 3654
refl 12255
law 25893
subst 25891 12254 24802 25892 25894
subst 25873 25395 25870 25890 25895
subst 25872 12255 25870 25896 25894
+ 127 13
+ 435 19731
= 25899 1
+ 5 17312
= 25901 8
refl 25765
law 25903
subst 25902 12254 24802 25892 25904
all 25745
spec 34 127 3587
spec 25906 1 25907
spec 20152 5 25908
subst 25900 25765 25870 25905 25909
= 25864 2139
refl 12256
law 25912
subst 25911 8 13 19954 25913
subst 25865 25898 25870 25910 25914
subst 25865 25870 12255 25897 25915
subst 25866 12254 112 25869 25916
subst 25865 113 17 25453 25917
mp 25862 25863 25918
intro 25919
mp 2730 3587 25920
intro 25921
gen 25922
mp 116 3587 25923
intro 25924
dne 25925
mp 6018 3587 25926
intro 25927
gen 25928
mp 116 3587 25929
intro 25930
dne 25931
intro 25932
intro 25933
gen 25934
gen 25935
gen 25936
mp 126 25861 25937
intro 25938
spec 106 0 3587
= 9703 1
subst 25941 5 1 3587 9912
mp 6392 25940 25942
intro 25943
intro 25944
gen 25945
gen 25946
mp 111 25939 25947
intro 25948
= 22231 193
spec 100 51 3587
= 1 6
subst 25952 193 302 22247 25191
subst 22235 302 193 25953 22233
mp 25950 25951 25954
intro 25955
gen 25956
mp 103 25949 25957
intro 25958
spec 95 1 3587
spec 3 1 3587
mp 3 25960 25961
intro 25962
gen 25963
mp 98 25959 25964
intro 25965
= 6383 1
spec 90 0 3587
mp 25967 25968 6398
intro 25969
gen 25970
mp 93 25966 25971
intro 25972
* 69 193
* 17 221
= 25974 25975
imp 84 25976
all 25977
* 1 0
* 5 25979
= 1000 25980
ind 84
* 69 0
= 25983 1
* 5 0
* 17 0
= 25986 70
= 1 25985
mul0 1
law 25989
refl 25979
law 25991
subst 25988 25979 0 25990 25992
refl 25985
law 25994
subst 25987 0 25979 25993 25995
= 1 25986
mul0 5
law 25998
subst 25997 25985 0 25999 25995
subst 7691 25985 25980 25996 26000
mul0 59
law 26002
subst 25984 0 25980 26001 26003
mp 25981 25982 26004
* 419 6
= 26006 1
+ 82 69
* 419 5
+ 26009 419
= 26010 1
+ 83 69
+ 22902 419
= 26013 1
+ 59 5
* 17 26015
+ 69 17
* 112 26017
= 26018 324
= 1 24776
mulS 5 1
law 26021
refl 221
law 26023
subst 26020 221 26015 26022 26024
refl 26016
law 26026
subst 26019 26015 221 26025 26027
= 1 26018
+ 69 1
* 112 26030
+ 22902 324
= 26031 26032
spec 20544 59 20545
spec 26033 5 26034
subst 26029 26016 26012 26035 26027
subst 26014 26016 25975 26028 26036
= 26010 21994
refl 26008
law 26039
subst 26038 82 83 3587 26040
subst 26011 26012 25975 26037 26041
mulS 69 1
law 26043
subst 26007 26008 25975 26042 26044
intro 26045
gen 26046
mp 25978 26005 26047
gen 26048
gen 26049
mp 87 25973 26050
intro 26051
* 2342 5
= 26053 1
* 1 18
* 5 2342
= 26056 1
+ 7264 64
+ 12678 7254
= 26059 1
+ 70 64
+ 148 7254
+ 148 1
= 26062 26063
spec 66 1 3587
spec 65 5 26065
refl 26061
law 26067
subst 26064 64 59 26066 26068
= 26059 24856
spec 65 17 26065
refl 26058
law 26072
subst 26070 7264 70 26071 26073
subst 26060 26061 77 26069 26074
* 5 113
+ 12678 59
= 26076 26077
spec 73 17 19821
spec 26078 5 26079
subst 26057 26058 77 26075 26080
* 2342 1
* 1 2342
= 26082 26083
spec 66 18 3587
spec 26084 1 26085
subst 26054 26055 77 26081 26086
gen 26087
gen 26088
gen 26089
mp 81 26052 26090
intro 26091
* 17 24981
+ 69 220
= 26093 26094
imp 72 26095
all 26096
* 5 6383
+ 59 25985
= 26098 26099
ind 72
* 17 6391
= 26102 1
+ 59 0
+ 69 0
= 26105 26030
refl 26104
law 26107
subst 26106 0 25985 26000 26108
= 1 26105
add0 59
law 26111
subst 26110 26104 59 26112 26108
subst 2312 26104 26099 26109 26113
= 26102 70
refl 26098
law 26116
subst 26115 6383 1 6398 26117
subst 26103 59 26099 26114 26118
mp 26100 26101 26119
* 112 24996
= 26121 1
* 17 9
* 112 24994
= 26124 1
+ 68 17
* 112 18
+ 26127 112
= 26128 1
+ 71 17
+ 419 148
+ 26131 112
= 26132 1
+ 70 17
+ 69 26134
+ 148 112
+ 419 26136
+ 419 1
= 26137 26138
mulS 17 1
law 26140
subst 24696 220 26134 26141 24698
refl 26135
law 26143
subst 26139 26134 220 26142 26144
+ 26131 1
+ 419 26063
= 26146 26147
+ 3188 5
+ 26149 1
+ 3188 8
= 26150 26151
all 26152
spec 23 69 3587
spec 26153 70 26154
spec 26148 17 26155
subst 26133 26135 26094 26145 26156
= 26128 6133
refl 26126
law 26159
subst 26158 68 71 3587 26160
subst 26129 26130 26094 26157 26161
mulS 17 8
law 26163
subst 26125 26126 26094 26162 26164
= 26121 324
refl 26093
law 26167
subst 26166 24981 9 24999 26168
subst 26122 26123 26094 26165 26169
intro 26170
gen 26171
mp 26097 26120 26172
gen 26173
gen 26174
mp 75 26092 26175
intro 26176
= 221 23760
imp 65 26178
all 26179
= 25979 48
ind 65
= 25985 1
* 0 5
= 1 26184
spec 49 1 3587
refl 48
law 26187
subst 26185 48 0 26186 26188
subst 26183 0 48 26189 25990
mp 26181 26182 26190
= 24776 1
= 26017 1
+ 64 5
= 1 16790
spec 62 1 3587
spec 61 5 26196
refl 23760
law 26198
subst 26195 23760 26194 26197 26199
= 26017 42
refl 26015
law 26202
subst 26201 59 64 3587 26203
subst 26193 26194 23760 26200 26204
subst 26192 26015 23760 26205 26022
intro 26206
gen 26207
mp 26180 26191 26208
gen 26209
mp 67 26177 26210
intro 26211
* 6 193
+ 221 193
= 26213 26214
imp 61 26215
all 26216
+ 25979 0
= 23883 26218
ind 61
= 23887 1
+ 25985 0
= 1 26222
add0 25979
law 26224
refl 26218
law 26226
subst 26223 26218 25979 26225 26227
subst 7691 25979 26218 26228 25993
subst 26221 0 26218 26229 23891
mp 26219 26220 26230
* 168 6
= 26232 1
+ 267 168
= 26234 1
+ 60 6
+ 69 5
+ 26237 168
= 26238 1
+ 60 5
s 26240
+ 26237 17
s 26242
= 26243 1
+ 26015 1
s 26245
+ 26017 5
s 26247
= 26248 1
+ 26015 193
+ 26017 6
= 26251 25215
refl 26250
law 26253
subst 26252 26015 221 26025 26254
= 1 26251
addS 26015 1
law 26257
subst 26256 26250 26246 26258 26254
subst 26249 26250 26214 26255 26259
= 26243 193
+ 26237 1
+ 26030 5
= 26262 26263
+ 516 1
+ 26138 5
= 26265 26266
all 26267
spec 29 59 3587
spec 26268 1 26269
spec 26264 5 26270
refl 26241
law 26272
subst 26261 26240 26245 26271 26273
subst 26244 26246 26214 26260 26274
addS 60 5
law 26276
subst 26239 26241 26214 26275 26277
= 26234 25219
subst 26279 58 60 3587 24007
subst 26235 26236 26214 26278 26280
mulS 6 1
law 26282
subst 26233 24005 26214 26281 26283
intro 26284
gen 26285
mp 26217 26231 26286
gen 26287
mp 63 26212 26288
intro 26289
* 51 193
= 26291 193
imp 56 26292
all 26293
* 51 0
= 26295 0
ind 56
mul0 51
law 26298
mp 26296 26297 26299
* 51 6
= 26301 1
+ 55 51
+ 233 51
= 26304 1
+ 55 0
s 26306
+ 233 0
s 26308
= 26309 1
s 55
= 234 193
refl 26311
law 26313
subst 26312 55 1 3587 26314
= 26309 193
add0 55
law 26317
refl 26307
law 26319
subst 26316 26306 55 26318 26320
subst 26310 26311 193 26315 26321
addS 55 0
law 26323
subst 26305 26307 193 26322 26324
mulS 51 1
law 26326
subst 26302 26303 193 26325 26327
intro 26328
gen 26329
mp 26294 26300 26330
mp 57 26290 26331
intro 26332
= 9917 1
+ 25979 1
+ 25985 5
= 26336 1
= 26336 13
refl 26335
law 26339
subst 26338 25979 0 25990 26340
subst 26337 2 1 25961 26341
mulS 1 0
law 26343
subst 26334 26335 1 26342 26344
gen 26345
mp 54 26333 26346
intro 26347
* 0 193
= 26349 0
imp 49 26350
all 26351
* 0 0
= 26353 0
ind 49
mul0 0
law 26356
mp 26354 26355 26357
* 0 6
= 26359 1
+ 48 0
+ 26184 0
= 26362 1
add0 48
law 26364
subst 26363 48 0 3587 26365
mulS 0 1
law 26367
subst 26360 26361 0 26366 26368
intro 26369
gen 26370
mp 26352 26358 26371
mp 50 26348 26372
intro 26373
= 113 25
imp 26375 8669
= 128 8
imp 26377 24709
all 26378
spec 40 17 3587
spec 26379 5 26380
spec 26376 1 26381
= 25269 1
spec 14 5 22232
subst 26383 13 8 26384 3587
subst 6335 42 8 26385 25305
mp 36 26382 26386
intro 26387
gen 26388
gen 26389
gen 26390
mp 47 26374 26391
intro 26392
+ 17 193
= 26394 24981
imp 26395 37
imp 38 26396
all 26397
= 6391 6383
imp 26399 104
ind 38
subst 25941 6383 1 6398 3587
subst 5552 6391 1 26402 25231
intro 26403
mp 26400 26401 26404
= 25264 9
inj 25 8
law 26407
+ 112 6
= 26409 1
subst 26410 24981 9 24999 3587
= 1 26409
addS 17 1
law 26413
refl 26394
law 26415
subst 26412 26394 25264 26414 26416
subst 25267 26394 9 26411 26417
mp 26406 26408 26418
mp 36 3587 26419
intro 26420
intro 26421
gen 26422
mp 26398 26405 26423
gen 26424
gen 26425
mp 41 26393 26426
intro 26427
+ 112 18
= 26429 1
+ 2342 5
= 26431 1
+ 19731 1
+ 17 112
+ 26434 1
= 26435 20405
spec 19681 17 19682
spec 26436 1 26437
= 26431 13
spec 17605 5 17606
refl 19
law 26441
subst 26439 18 19731 26440 26442
subst 26432 26433 31 26438 26443
= 1 26431
= 6207 20404
spec 12258 5 12259
spec 26446 1 26447
subst 26445 19 20 26448 26442
subst 26430 19 31 26444 26449
gen 26450
gen 26451
gen 26452
mp 35 26428 26453
intro 26454
+ 17 13
+ 135 17
= 1 26457
spec 12258 1 12259
spec 19680 5 26459
refl 26
law 26461
subst 26458 26 26456 26460 26462
= 26429 113
refl 20
law 26465
subst 26464 8 13 19954 26466
subst 26430 26456 26 26463 26467
subst 26432 20 26 26468 26448
gen 26469
gen 26470
gen 26471
mp 30 26455 26472
intro 26473
+ 18 193
+ 17 24981
= 26475 26476
imp 21 26477
all 26478
+ 8 0
+ 5 6383
= 26480 26481
ind 21
+ 18 0
= 26484 1
= 1 6391
refl 6383
law 26487
subst 26486 6383 1 6398 26488
subst 6132 1 6383 26489 9530
add0 8
law 26491
subst 26485 8 26481 26490 26492
mp 26482 26483 26493
+ 2342 6
= 26495 1
s 19
s 26431
= 26498 1
s 20
s 26429
= 26501 1
+ 17 9
+ 112 24994
= 26504 113
refl 26503
law 26506
subst 26505 9 24981 25002 26507
= 1 26504
addS 17 8
law 26510
subst 26509 26503 26500 26511 26507
subst 26502 26503 26476 26508 26512
= 26498 193
refl 26497
law 26515
subst 26514 19 20 3587 26516
subst 26499 26500 26476 26513 26517
addS 18 1
law 26519
subst 26496 26497 26476 26518 26520
intro 26521
gen 26522
mp 26479 26494 26523
gen 26524
gen 26525
mp 24 26474 26526
intro 26527
= 24981 22179
imp 14 26529
all 26530
= 6383 2
ind 14
= 1 15751
refl 2
law 26535
subst 26534 2 1 25961 26536
subst 6392 1 2 26537 6398
mp 26532 26533 26538
s 13
= 1 22182
spec 11 1 3587
spec 10 5 26542
subst 26541 22179 26540 26543 22249
= 24994 193
refl 9
law 26546
subst 26545 8 13 3587 26547
subst 24995 26540 22179 26544 26548
subst 25227 9 22179 26549 24999
intro 26550
gen 26551
mp 26531 26539 26552
gen 26553
mp 16 26528 26554
intro 26555
+ 6 193
s 24981
= 26557 26558
imp 10 26559
all 26560
+ 193 0
= 26562 22236
ind 10
+ 6 0
= 26565 1
subst 25169 1 6383 26489 25191
add0 193
law 26568
subst 26566 193 22236 26567 26569
mp 26563 26564 26570
+ 168 6
= 26572 1
s 7
s 22185
= 26575 1
s 9
s 24994
= 26578 193
refl 26577
law 26580
subst 26579 9 24981 25002 26581
= 26575 193
refl 26574
law 26584
subst 26583 7 9 3587 26585
subst 26576 26577 26558 26582 26586
addS 6 1
law 26588
subst 26573 26574 26558 26587 26589
intro 26590
gen 26591
mp 26561 26571 26592
gen 26593
mp 12 26556 26594
intro 26595
+ 0 193
= 26597 193
imp 3 26598
all 26599
+ 0 0
= 26601 0
ind 3
mp 26602 26603 9604
+ 0 6
= 26605 1
s 2
s 15751
= 26608 193
refl 26607
law 26610
subst 26609 2 1 3587 26611
addS 0 1
law 26613
subst 26606 26607 193 26612 26614
intro 26615
gen 26616
mp 26600 26604 26617
mp 4 26596 26618"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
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
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 10 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n9) = (n0 + n1))) → ((((∀ n10 : Nat, ((((n0 + n1) + n10) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = n9) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = (n0 + n1))) → (((Nat.succ 0) + n9) = (n0 + n1))) ∧ ((∃ n10 : Nat, (((n0 + n1) + n10) = (Nat.succ 0))) → (n9 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = n1)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = n9)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = n9) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))))) ∧ (n4 = (n7 * n8)))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n5 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((n3 * n4) = n6)))))))))))))) :=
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
