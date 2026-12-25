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
v n8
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
v n6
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
v n5
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
+ 104 39
= 103 110
imp 109 111
+ 105 3
= 113 1
imp 114 9
all 115
imp 116 9
= 3 0
imp 117 118
imp 119 9
imp 112 120
imp 121 9
= 31 104
imp 123 9
all 124
imp 125 9
= 5 0
imp 126 127
+ 104 3
= 129 5
imp 130 9
all 131
imp 132 9
+ 25 32
= 134 39
v n9
= 24 136
imp 137 9
all 138
imp 139 9
imp 140 68
all 141
all 142
s 104
+ 144 3
v n7
s 146
* 147 5
s 148
= 145 149
imp 150 9
all 151
imp 152 9
* 3 149
+ 154 104
= 13 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 153 160
imp 161 9
imp 162 9
imp 143 163
imp 164 9
imp 165 9
imp 22 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
v n13
= 24 175
imp 176 9
all 177
imp 178 9
imp 179 68
all 180
all 181
v n11
s 183
* 184 5
s 185
= 73 186
imp 187 9
all 188
imp 189 9
* 3 186
+ 191 39
= 13 192
imp 193 9
all 194
imp 195 9
imp 196 9
imp 190 197
imp 198 9
imp 199 9
imp 182 200
imp 201 9
imp 202 9
imp 22 203
imp 204 9
imp 205 9
all 206
imp 207 9
imp 208 9
all 209
imp 210 9
s 32
+ 212 3
= 213 77
imp 214 9
all 215
imp 216 9
+ 82 32
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 217 223
imp 224 9
imp 225 9
imp 71 226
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
* 238 104
= 239 13
imp 240 9
imp 237 241
imp 242 9
imp 243 9
imp 211 244
imp 245 9
imp 246 9
imp 174 247
imp 248 9
imp 249 9
imp 135 250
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
imp 133 264
imp 265 9
imp 128 266
imp 267 9
imp 268 9
imp 122 269
imp 270 9
imp 271 9
all 272
imp 273 9
= 13 238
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
= 73 149
imp 288 9
all 289
imp 290 9
+ 154 39
= 13 292
imp 293 9
all 294
imp 295 9
imp 296 9
imp 291 297
imp 298 9
imp 299 9
imp 143 300
imp 301 9
imp 302 9
imp 22 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 308 9
all 309
imp 310 9
+ 136 25
+ 312 74
= 103 313
imp 314 9
all 315
imp 316 9
+ 25 146
+ 318 104
= 103 319
imp 317 320
+ 313 3
= 322 1
imp 323 9
all 324
imp 325 9
imp 326 118
imp 327 9
imp 321 328
imp 329 9
= 31 74
imp 331 9
all 332
imp 333 9
imp 334 127
+ 74 3
= 336 5
imp 337 9
all 338
imp 339 9
+ 136 32
= 341 39
v n14
= 24 343
imp 344 9
all 345
imp 346 9
imp 347 68
all 348
all 349
v n12
s 351
* 352 5
s 353
= 73 354
imp 355 9
all 356
imp 357 9
* 3 354
+ 359 39
= 13 360
imp 361 9
all 362
imp 363 9
imp 364 9
imp 358 365
imp 366 9
imp 367 9
imp 350 368
imp 369 9
imp 370 9
imp 22 371
imp 372 9
imp 373 9
all 374
imp 375 9
imp 376 9
all 377
imp 378 9
imp 379 244
imp 380 9
imp 381 9
imp 174 382
imp 383 9
imp 384 9
imp 342 385
imp 386 9
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 340 399
imp 400 9
imp 335 401
imp 402 9
imp 403 9
imp 330 404
imp 405 9
imp 406 9
all 407
imp 408 9
= 32 238
imp 410 9
imp 409 411
imp 412 9
imp 413 9
imp 311 414
imp 415 9
imp 416 9
all 417
imp 418 9
imp 419 9
all 420
imp 421 9
+ 183 136
= 24 423
imp 424 9
all 425
imp 426 9
imp 427 68
all 428
all 429
+ 136 146
s 431
* 432 5
s 433
= 73 434
imp 435 9
all 436
imp 437 9
* 3 434
+ 439 39
= 13 440
imp 441 9
all 442
imp 443 9
imp 444 9
imp 438 445
imp 446 9
imp 447 9
imp 430 448
imp 449 9
imp 450 9
imp 22 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
+ 25 74
+ 136 460
= 103 461
imp 462 9
all 463
imp 464 9
+ 146 104
+ 25 466
= 103 467
imp 465 468
+ 461 3
= 470 1
imp 471 9
all 472
imp 473 9
imp 474 118
imp 475 9
imp 469 476
imp 477 9
= 31 460
imp 479 9
all 480
imp 481 9
imp 482 127
+ 460 3
= 484 5
imp 485 9
all 486
imp 487 9
+ 423 32
= 489 39
v n16
+ 491 343
= 24 492
imp 493 9
all 494
imp 495 9
imp 496 68
all 497
all 498
+ 343 351
s 500
* 501 5
s 502
= 73 503
imp 504 9
all 505
imp 506 9
* 3 503
+ 508 39
= 13 509
imp 510 9
all 511
imp 512 9
imp 513 9
imp 507 514
imp 515 9
imp 516 9
imp 499 517
imp 518 9
imp 519 9
imp 22 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 525 9
all 526
imp 527 9
imp 528 244
imp 529 9
imp 530 9
imp 174 531
imp 532 9
imp 533 9
imp 490 534
imp 535 9
imp 536 9
all 537
imp 538 9
imp 539 9
all 540
imp 541 9
imp 542 9
all 543
imp 544 9
imp 545 9
all 546
imp 547 9
imp 488 548
imp 549 9
imp 483 550
imp 551 9
imp 552 9
imp 478 553
imp 554 9
imp 555 9
all 556
imp 557 9
imp 558 276
imp 559 9
imp 560 9
imp 459 561
imp 562 9
imp 563 9
all 564
imp 565 9
imp 566 9
all 567
imp 568 9
* 32 5
= 570 3
imp 569 571
imp 422 572
all 573
all 574
all 575
imp 287 576
all 577
all 578
all 579"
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
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 7 17
imp 245 89
all 246
imp 247 89
imp 200 248
all 249
all 250
s 127
+ 252 1
v n5
s 254
= 253 255
imp 256 89
all 257
imp 258 89
* 252 5
+ 260 112
= 261 254
* 252 1
+ 263 17
= 264 254
imp 265 204
imp 262 266
imp 259 267
all 268
all 269
all 270
all 271
all 272
all 273
s 112
= 169 275
imp 276 89
all 277
imp 278 89
* 275 1
+ 280 17
= 281 127
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
= 7 275
imp 289 89
all 290
imp 291 89
+ 280 5
= 293 127
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 300 104
imp 288 301
all 302
all 303
all 304
all 305
* 168 112
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 5
= 127 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 308 1
+ 322 5
= 323 127
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
* 275 127
s 336
= 169 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 17
= 254 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 7 337
imp 351 89
all 352
imp 353 89
+ 342 5
= 254 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 354 360
imp 361 89
imp 362 104
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 51
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 169 0
imp 387 89
all 388
imp 389 89
* 168 5
s 391
+ 392 1
s 168
* 394 112
s 395
= 393 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 391
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
imp 321 409
imp 390 410
all 411
all 412
+ 275 1
= 414 373
imp 415 89
all 416
imp 417 89
+ 378 112
= 17 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 426 89
imp 413 427
imp 428 89
imp 429 89
imp 386 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
= 1 51
imp 438 439
all 440
+ 51 1
= 442 6
imp 443 89
all 444
imp 445 89
all 446
= 293 17
imp 448 89
all 449
imp 450 89
imp 451 89
imp 292 452
imp 453 89
imp 454 89
all 455
imp 456 89
all 457
all 458
imp 330 321
all 460
all 461
all 462
all 463
imp 321 89
all 465
imp 466 89
all 467
all 468
all 469
v n6
s 471
= 169 472
imp 473 89
all 474
imp 475 89
imp 476 410
all 477
all 478
s 252
* 480 5
s 481
= 414 482
imp 483 89
all 484
imp 485 89
* 1 482
+ 487 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 486 493
imp 494 89
imp 495 89
imp 479 496
imp 497 89
imp 498 89
imp 386 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
v n7
= 169 508
imp 509 89
all 510
imp 511 89
imp 512 410
all 513
all 514
* 255 5
s 516
= 414 517
imp 518 89
all 519
imp 520 89
* 1 517
+ 522 112
= 17 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
imp 530 89
imp 515 531
imp 532 89
imp 533 89
imp 386 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
* 168 1
= 5 543
imp 544 89
imp 542 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 507 550
all 551
all 552
= 253 517
imp 554 89
all 555
imp 556 89
+ 522 127
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 557 563
imp 564 89
imp 565 89
imp 515 566
imp 567 89
imp 568 89
imp 386 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 542 104
imp 577 578
all 579
all 580
all 581
imp 186 89
imp 583 204
all 584
all 585
imp 386 89
imp 413 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 442 17
imp 599 89
all 600
imp 601 89
= 442 5
imp 603 89
all 604
imp 605 89
= 442 69
imp 607 89
all 608
imp 609 89
imp 606 610
imp 602 611
all 612
all 613
* 112 1
= 615 17
imp 616 89
all 617
imp 618 89
= 615 69
imp 620 89
all 621
imp 622 89
imp 619 623
all 624
all 625
all 626
imp 173 108
all 628
all 629
= 25 69
imp 631 89
all 632
imp 633 89
imp 606 634
all 635
all 636
= 8 112
imp 638 89
all 639
imp 640 89
= 59 17
imp 642 89
all 643
imp 644 89
imp 641 645
imp 606 646
all 647
imp 121 89
imp 648 649
imp 650 89
imp 651 89
imp 606 652
imp 653 89
imp 654 89
all 655
imp 656 89
all 657
all 658
imp 606 197
all 660
* 5 5
* 5 662
s 663
= 58 664
imp 665 89
all 666
imp 667 89
imp 606 668
all 669
* 112 17
* 671 59
* 148 70
= 672 673
all 674
all 675
all 676
all 677
= 442 127
imp 679 89
all 680
imp 681 89
= 8 127
imp 683 89
all 684
imp 685 89
= 59 254
imp 687 89
all 688
imp 689 89
imp 686 690
imp 606 691
all 692
* 168 254
s 694
* 695 5
* 275 254
s 697
* 698 1
s 699
= 696 700
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 248 707
imp 234 708
imp 693 709
imp 682 710
all 711
all 712
all 713
all 714
s 70
* 5 716
+ 717 1
* 17 718
s 719
s 69
* 721 716
= 720 722
all 723
all 724
all 725
= 59 112
imp 727 89
all 728
imp 729 89
imp 204 730
imp 606 731
all 732
= 7 112
imp 734 89
all 735
imp 736 89
* 6 127
s 738
* 739 1
* 337 17
s 741
= 740 742
imp 743 89
all 744
imp 745 89
imp 737 746
all 747
imp 748 89
all 749
imp 750 89
imp 733 751
imp 602 752
all 753
all 754
s 280
+ 671 5
* 756 757
+ 17 758
* 1 757
+ 760 17
* 761 275
+ 762 5
= 759 763
all 764
all 765
all 766
all 767
* 337 1
= 769 5
imp 770 89
all 771
imp 772 89
+ 254 5
= 774 343
imp 775 89
all 776
imp 777 89
imp 778 89
imp 341 779
imp 780 89
imp 773 781
imp 350 782
all 783
all 784
all 785
all 786
all 787
= 442 112
imp 789 89
all 790
imp 791 89
= 59 127
imp 793 89
all 794
imp 795 89
imp 641 796
imp 606 797
all 798
= 5 343
imp 800 89
all 801
imp 802 89
imp 803 89
imp 341 804
imp 805 89
= 169 254
imp 807 89
all 808
imp 809 89
* 168 471
s 811
= 7 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 5
= 508 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
= 112 818
imp 826 89
all 827
imp 828 89
imp 829 89
imp 816 830
imp 831 89
imp 825 832
imp 810 833
all 834
all 835
imp 836 89
imp 806 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 641 842
imp 799 843
imp 792 844
all 845
all 846
all 847
all 848
imp 321 686
all 850
all 851
all 852
all 853
= 128 5
imp 855 89
all 856
imp 857 89
* 168 127
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 112 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
imp 825 873
imp 810 874
all 875
all 876
imp 877 89
all 878
imp 879 89
imp 858 880
imp 648 881
imp 606 882
all 883
all 884
all 885
all 886
s 260
= 414 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 169 471
imp 902 89
all 903
imp 904 89
* 168 508
s 906
= 7 907
imp 908 89
all 909
imp 910 89
v n8
* 1 907
+ 913 5
= 912 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 911 919
imp 920 89
imp 921 321
imp 905 922
all 923
all 924
imp 925 89
imp 901 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
all 935
all 936
all 937
* 168 912
s 939
= 7 940
imp 941 89
all 942
imp 943 89
v n9
* 1 940
+ 946 5
= 945 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 944 952
imp 953 89
imp 954 825
imp 810 955
all 956
all 957
= 169 112
imp 959 89
all 960
imp 961 89
= 254 866
imp 963 89
all 964
imp 965 89
imp 966 89
imp 864 967
imp 968 89
imp 969 825
imp 962 970
imp 958 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
imp 905 410
all 980
all 981
imp 901 89
imp 982 983
imp 984 89
imp 985 89
imp 386 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
* 252 112
s 995
+ 996 1
= 997 482
imp 998 89
all 999
imp 1000 89
+ 487 995
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 1009 89
imp 479 1010
imp 1011 89
imp 1012 89
imp 386 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 994 1021
all 1022
all 1023
imp 994 89
all 1025
imp 1026 89
all 1027
imp 994 606
all 1029
all 1030
s 508
+ 1032 1
= 1033 471
imp 1034 89
all 1035
imp 1036 89
= 127 0
imp 1037 1038
+ 471 1
= 1040 508
imp 1041 89
all 1042
imp 1043 89
+ 945 112
v n10
= 1045 1046
v n15
= 169 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 410
all 1053
all 1054
+ 255 1
v n13
s 1057
* 1058 5
s 1059
= 1056 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 254
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1055 1074
imp 1075 89
imp 1076 89
imp 386 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
v n14
= 169 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 410
all 1091
all 1092
v n12
s 1094
* 1095 5
s 1096
= 253 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 127
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 89
imp 1093 1111
imp 1112 89
imp 1113 89
imp 386 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
= 169 912
imp 1123 89
all 1124
imp 1125 89
imp 1126 410
all 1127
all 1128
* 472 5
s 1130
= 414 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 112
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 386 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
* 59 912
= 1157 17
imp 1158 89
imp 1156 1159
imp 1160 89
imp 1161 89
imp 1122 1162
imp 1163 89
imp 1164 89
imp 1085 1165
imp 1166 89
imp 1167 89
imp 1047 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1044 1182
imp 1183 89
imp 1039 1184
imp 1185 89
+ 254 112
= 1187 471
v n11
= 169 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 410
all 1194
all 1195
s 945
* 1197 5
s 1198
= 1056 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 254
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 89
imp 1196 1213
imp 1214 89
imp 1215 89
imp 386 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 169 1046
imp 1225 89
all 1226
imp 1227 89
imp 1228 410
all 1229
all 1230
s 912
* 1232 5
s 1233
= 253 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1247 89
imp 1231 1248
imp 1249 89
imp 1250 89
imp 386 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
* 59 127
= 1260 17
imp 1156 1261
imp 1259 1262
imp 1224 1263
imp 1188 1264
imp 1186 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
= 414 17
imp 1274 89
all 1275
imp 1276 89
imp 1277 191
imp 1261 89
imp 1156 1279
imp 1280 89
imp 1281 89
imp 1259 1282
imp 1283 89
imp 1284 89
imp 1224 1285
imp 1286 89
imp 1287 89
imp 1188 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 234 1302
imp 1303 89
imp 1278 1304
imp 1305 89
imp 1306 191
imp 1277 1307
all 1308
all 1309
all 1310
= 253 112
imp 1312 89
all 1313
imp 1314 89
= 5 0
imp 1315 1316
= 113 127
imp 1318 89
all 1319
imp 1320 89
+ 471 112
= 1322 508
= 169 1094
imp 1324 89
all 1325
imp 1326 89
imp 1327 410
all 1328
all 1329
s 1046
* 1331 5
s 1332
= 1056 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 254
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1330 1347
imp 1348 89
imp 1349 89
imp 386 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 253 1199
imp 1359 89
all 1360
imp 1361 89
+ 1204 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1196 1371
imp 1372 89
imp 1373 89
imp 386 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 254
= 1383 17
imp 1384 89
imp 1156 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1323 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1321 1408
imp 1409 89
imp 1317 1410
imp 1411 89
imp 1315 191
imp 1382 1282
imp 1414 89
imp 1415 89
imp 1358 1416
imp 1417 89
imp 1418 89
imp 1323 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1321 1433
imp 1434 89
imp 1413 1435
imp 1436 89
imp 1437 104
imp 1412 1438
all 1439
all 1440
all 1441
all 1442
imp 1037 191
imp 1122 1282
imp 1445 89
imp 1446 89
imp 1085 1447
imp 1448 89
imp 1449 89
imp 1047 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1044 1464
imp 1465 89
imp 1444 1466
imp 1467 89
= 127 59
imp 1469 89
imp 1468 1470
imp 1471 89
imp 1472 89
imp 1259 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 253 1131
imp 1482 89
all 1483
imp 1484 89
+ 1136 127
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
imp 1493 89
imp 1129 1494
imp 1495 89
imp 1496 89
imp 386 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
= 1056 127
imp 1506 89
all 1507
imp 1508 89
imp 1509 191
= 128 254
imp 1511 89
all 1512
imp 1513 89
+ 508 112
= 1515 912
= 169 1057
imp 1517 89
all 1518
imp 1519 89
imp 1520 410
all 1521
all 1522
s 1189
* 1524 5
s 1525
= 1056 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 254
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1523 1540
imp 1541 89
imp 1542 89
imp 386 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
= 253 1333
imp 1552 89
all 1553
imp 1554 89
+ 1338 127
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1330 1564
imp 1565 89
imp 1566 89
imp 386 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 1282
imp 1576 89
imp 1577 89
imp 1551 1578
imp 1579 89
imp 1580 89
imp 1516 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1514 1595
imp 1596 89
imp 1510 1597
imp 1598 89
= 17 59
imp 1599 1600
imp 1505 1601
imp 1481 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1261 1186
imp 1156 1609
imp 1259 1610
imp 1224 1611
imp 1188 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 7 0
imp 1621 89
all 1622
imp 1623 89
= 51 0
imp 1624 1625
+ 0 112
= 1627 127
= 169 945
imp 1629 89
all 1630
imp 1631 89
imp 1632 410
all 1633
all 1634
* 1032 5
s 1636
= 1056 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 254
= 17 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
imp 1650 89
imp 1635 1651
imp 1652 89
imp 1653 89
imp 386 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 253 373
imp 1663 89
all 1664
imp 1665 89
+ 378 127
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 413 1675
imp 1676 89
imp 1677 89
imp 386 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
* 59 51
= 1687 17
imp 1688 89
imp 1156 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1662 1695
imp 1696 89
imp 1697 89
imp 1628 1698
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
imp 97 1712
imp 1713 89
imp 1626 1714
imp 1715 89
all 1716
= 253 0
imp 1718 89
all 1719
imp 1720 89
imp 1721 191
= 2 127
imp 1723 89
all 1724
imp 1725 89
= 1627 508
imp 1686 1282
imp 1728 89
imp 1729 89
imp 1358 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1726 1747
imp 1748 89
imp 1722 1749
imp 1750 89
imp 1600 89
imp 1751 1752
imp 1753 89
imp 1754 89
imp 1686 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 439
all 1764
all 1765
= 0 0
imp 186 1767
+ 127 112
= 1769 254
= 1056 1234
imp 1771 89
all 1772
imp 1773 89
+ 1239 254
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1231 1783
imp 1784 89
imp 1785 89
imp 386 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 253 1637
imp 1795 89
all 1796
imp 1797 89
+ 1642 127
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1806 89
imp 1635 1807
imp 1808 89
imp 1809 89
imp 386 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
* 59 0
= 1819 17
imp 1820 89
imp 1156 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 89
imp 1794 1827
imp 1828 89
imp 1829 89
imp 1770 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 204 1844
imp 1845 89
imp 1768 1846
imp 1847 89
imp 186 1848
all 1849
all 1850
+ 275 17
= 1852 127
imp 1509 1316
imp 1575 1388
imp 1855 89
imp 1856 89
imp 1551 1857
imp 1858 89
imp 1859 89
imp 1516 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1514 1874
imp 1875 89
imp 1854 1876
imp 1877 89
= 1056 252
imp 1879 89
all 1880
imp 1881 89
imp 1882 191
= 253 254
imp 1884 89
all 1885
imp 1886 89
+ 1032 112
= 1888 912
= 169 1095
imp 1890 89
all 1891
imp 1892 89
imp 1893 410
all 1894
all 1895
s 1331
* 1897 5
s 1898
= 253 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1896 1913
imp 1914 89
imp 1915 89
imp 386 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 1282
imp 1925 89
imp 1926 89
imp 1551 1927
imp 1928 89
imp 1929 89
imp 1889 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1887 1944
imp 1945 89
imp 1883 1946
imp 1947 89
s 255
+ 1949 1
= 1950 252
imp 1951 89
all 1952
imp 1953 89
imp 1954 216
= 1888 1232
= 169 1058
imp 1957 89
all 1958
imp 1959 89
imp 1960 410
all 1961
all 1962
s 1524
* 1964 5
s 1965
= 1056 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 254
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 89
imp 1963 1980
imp 1981 89
imp 1982 89
imp 386 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
+ 254 127
* 59 1992
= 1993 17
imp 1994 89
imp 1156 1995
imp 1996 89
imp 1997 89
imp 1924 1998
imp 1999 89
imp 2000 89
imp 1991 2001
imp 2002 89
imp 2003 89
imp 1956 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 259 2018
imp 2019 89
imp 1955 2020
imp 2021 89
imp 1948 2022
imp 1878 2023
imp 1853 2024
all 2025
all 2026
all 2027
all 2028
all 2029
imp 180 1625
= 1769 127
imp 1818 1692
imp 2033 89
imp 2034 89
imp 1662 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 92 2052
imp 2053 89
imp 2031 2054
imp 2055 89
all 2056
= 253 275
imp 2058 89
all 2059
imp 2060 89
imp 2061 191
= 414 127
imp 2063 89
all 2064
imp 2065 89
+ 472 112
= 2067 508
= 169 1524
imp 2069 89
all 2070
imp 2071 89
imp 2072 410
all 2073
all 2074
s 1197
* 2076 5
s 2077
= 253 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 127
= 17 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
imp 2091 89
imp 2075 2092
imp 2093 89
imp 2094 89
imp 386 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 1282
imp 2104 89
imp 2105 89
imp 1358 2106
imp 2107 89
imp 2108 89
imp 2068 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2066 2123
imp 2124 89
imp 2062 2125
imp 2126 89
+ 480 1
= 2128 275
imp 2129 89
all 2130
imp 2131 89
imp 2132 216
= 414 252
imp 2134 89
all 2135
imp 2136 89
= 2067 1032
= 1056 1899
imp 2139 89
all 2140
imp 2141 89
+ 1904 254
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 89
imp 1896 2151
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2103 1998
imp 2163 89
imp 2164 89
imp 2162 2165
imp 2166 89
imp 2167 89
imp 2138 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2133 2184
imp 2185 89
imp 2127 2186
imp 1412 2187
all 2188
all 2189
all 2190
all 2191
imp 1306 89
all 2193
imp 2194 89
all 2195
all 2196
= 442 1769
imp 2198 89
all 2199
imp 2200 89
+ 112 17
= 442 2202
imp 2201 2203
+ 1769 1
= 2205 51
imp 2206 89
all 2207
imp 2208 89
imp 2209 191
imp 2210 89
imp 2204 2211
imp 2212 89
imp 737 1316
= 1322 127
imp 1662 1391
imp 2216 89
imp 2217 89
imp 2215 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 121 2232
imp 2233 89
imp 2214 2234
imp 2235 89
imp 2236 89
imp 2213 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
all 2245
all 2246
= 18 112
imp 1321 2248
imp 132 1316
imp 2250 89
imp 2249 2251
imp 2252 89
imp 1321 231
imp 132 191
imp 2255 89
imp 2254 2256
imp 2257 89
imp 2258 104
imp 2253 2259
all 2260
all 2261
all 2262
all 2263
= 442 1992
imp 2265 89
all 2266
imp 2267 89
imp 2268 2198
+ 1992 1
= 2270 51
imp 2271 89
all 2272
imp 2273 89
imp 2274 191
imp 2275 89
imp 2269 2276
imp 2277 89
= 7 127
imp 2279 89
all 2280
imp 2281 89
= 17 0
imp 2282 2283
= 1515 127
* 59 471
= 2286 17
imp 2287 89
imp 1156 2288
imp 2289 89
imp 2290 89
imp 1575 2291
imp 2292 89
imp 2293 89
imp 1662 2294
imp 2295 89
imp 2296 89
imp 2285 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 858 2311
imp 2312 89
imp 2284 2313
imp 2314 89
imp 2315 89
imp 2278 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2213 2236
imp 2321 2322
all 2323
all 2324
all 2325
all 2326
imp 2282 1316
imp 1662 1857
imp 2329 89
imp 2330 89
imp 2285 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 858 2345
imp 2346 89
imp 2328 2347
imp 2348 89
imp 2349 89
imp 2278 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 104
imp 2321 2356
all 2357
all 2358
all 2359
all 2360
+ 912 508
= 442 2362
imp 2363 89
all 2364
imp 2365 89
+ 508 471
= 442 2367
imp 2366 2368
+ 2362 1
= 2370 51
imp 2371 89
all 2372
imp 2373 89
imp 2374 191
imp 2375 89
imp 2369 2376
imp 2377 89
= 7 508
imp 2379 89
all 2380
imp 2381 89
imp 2382 1316
+ 508 1
= 2384 5
imp 2385 89
all 2386
imp 2387 89
+ 1046 112
= 2389 127
= 253 1060
imp 2391 89
all 2392
imp 2393 89
+ 1065 127
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 89
imp 1055 2403
imp 2404 89
imp 2405 89
imp 386 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 1388
imp 2415 89
imp 2416 89
imp 1662 2417
imp 2418 89
imp 2419 89
imp 2390 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2388 2434
imp 2435 89
imp 2383 2436
imp 2437 89
imp 2438 89
imp 2378 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1470
imp 2445 89
imp 2446 89
imp 1259 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 471 254
= 442 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 2265
+ 2456 1
= 2462 51
imp 2463 89
all 2464
imp 2465 89
imp 2466 191
imp 2467 89
imp 2461 2468
imp 2469 89
= 7 254
imp 2471 89
all 2472
imp 2473 89
imp 2474 1316
+ 254 1
= 2476 5
imp 2477 89
all 2478
imp 2479 89
+ 912 112
= 2481 127
= 253 1526
imp 2483 89
all 2484
imp 2485 89
+ 1531 127
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 1523 2495
imp 2496 89
imp 2497 89
imp 386 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 1388
imp 2507 89
imp 2508 89
imp 1662 2509
imp 2510 89
imp 2511 89
imp 2482 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2480 2526
imp 2527 89
imp 2475 2528
imp 2529 89
imp 2530 89
imp 2470 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 1600
imp 1505 2537
imp 2455 2538
all 2539
all 2540
all 2541
all 2542
all 2543
imp 2368 89
all 2545
imp 2546 89
imp 2547 2457
+ 2367 1
= 2549 51
imp 2550 89
all 2551
imp 2552 89
imp 2553 191
imp 2554 89
imp 2548 2555
imp 2556 89
= 7 471
imp 2558 89
all 2559
imp 2560 89
imp 2561 1316
= 1040 5
imp 2563 89
all 2564
imp 2565 89
= 1045 127
imp 1122 1388
imp 2568 89
imp 2569 89
imp 1662 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2566 2587
imp 2588 89
imp 2562 2589
imp 2590 89
imp 2591 89
imp 2557 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 112 59
imp 2598 89
imp 2597 2599
imp 2600 89
imp 2601 89
imp 1818 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 414 254
imp 2611 89
all 2612
imp 2613 89
imp 2614 191
= 2476 112
imp 2616 89
all 2617
imp 2618 89
= 2481 471
imp 2506 1282
imp 2621 89
imp 2622 89
imp 1224 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2619 2640
imp 2641 89
imp 2615 2642
imp 2643 89
imp 2644 2599
imp 2645 89
imp 2646 89
imp 1818 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2213 2655
imp 2610 2656
all 2657
all 2658
all 2659
all 2660
+ 254 0
= 442 2662
imp 2663 89
all 2664
imp 2665 89
+ 127 0
= 442 2667
imp 2666 2668
+ 2662 1
= 2670 51
imp 2671 89
all 2672
imp 2673 89
imp 2674 191
imp 2675 89
imp 2669 2676
imp 2677 89
imp 1624 1316
imp 1686 1388
imp 2680 89
imp 2681 89
imp 1662 2682
imp 2683 89
imp 2684 89
imp 1628 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 97 2699
imp 2700 89
imp 2679 2701
imp 2702 89
imp 2703 89
imp 2678 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 1752
imp 2710 89
imp 2711 89
imp 1686 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 439
all 2721
all 2722
imp 2597 1752
imp 2724 89
imp 2725 89
imp 1818 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 104
imp 2610 2735
all 2736
all 2737
all 2738
all 2739
imp 2536 1752
imp 2741 89
imp 2742 89
imp 1505 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
all 2754
all 2755
imp 2132 191
imp 2162 2106
imp 2758 89
imp 2759 89
imp 2138 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2137 2774
imp 2775 89
imp 2757 2776
imp 2777 89
* 275 5
* 1 168
= 2779 2780
imp 2778 2781
imp 1412 2782
all 2783
all 2784
all 2785
all 2786
+ 127 51
s 2788
+ 2789 1
+ 112 51
= 2790 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 191
+ 2791 1
= 2797 2788
imp 2798 89
all 2799
imp 2800 89
+ 471 51
+ 2802 112
+ 508 51
= 2803 2804
+ 1094 51
= 169 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 410
all 2811
all 2812
+ 1046 51
s 2814
* 2815 5
s 2816
= 1056 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 254
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2833 89
imp 386 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
+ 1189 51
= 169 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 410
all 2848
all 2849
+ 945 51
s 2851
* 2852 5
s 2853
= 253 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 127
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2867 89
imp 2850 2868
imp 2869 89
imp 2870 89
imp 386 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 1282
imp 2880 89
imp 2881 89
imp 2842 2882
imp 2883 89
imp 2884 89
imp 2805 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2801 2899
imp 2900 89
imp 2796 2901
imp 2902 89
* 2791 5
+ 17 51
* 1 2905
= 2904 2906
imp 2903 2907
imp 1412 2908
all 2909
all 2910
all 2911
all 2912
= 169 2851
imp 2914 89
all 2915
imp 2916 89
imp 2917 410
all 2918
all 2919
s 2804
* 2921 5
s 2922
= 253 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 386 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
s 2802
+ 2949 1
+ 254 51
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 191
+ 2951 1
= 2957 2802
imp 2958 89
all 2959
imp 2960 89
+ 912 51
+ 2962 112
= 2963 2851
+ 1086 51
= 169 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 410
all 2970
all 2971
s 2806
* 2973 5
s 2974
= 1056 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 254
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2972 2989
imp 2990 89
imp 2991 89
imp 386 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
+ 1057 51
= 169 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 410
all 3006
all 3007
s 2843
* 3009 5
s 3010
= 253 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 127
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3008 3025
imp 3026 89
imp 3027 89
imp 386 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 1282
imp 3037 89
imp 3038 89
imp 3000 3039
imp 3040 89
imp 3041 89
imp 2964 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2961 3056
imp 3057 89
imp 2956 3058
imp 3059 89
imp 3060 2599
imp 3061 89
imp 3062 89
imp 2948 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
+ 472 1
= 3072 254
imp 3073 89
all 3074
imp 3075 89
imp 3076 191
= 2476 471
imp 3078 89
all 3079
imp 3080 89
= 2481 945
= 1056 1097
imp 3083 89
all 3084
imp 3085 89
+ 1102 254
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 1093 3095
imp 3096 89
imp 3097 89
imp 386 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 2623
imp 3107 89
imp 3108 89
imp 3082 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3081 3123
imp 3124 89
imp 3077 3125
imp 3126 89
imp 3127 1752
imp 3128 89
imp 3129 89
imp 1818 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
* 2791 1
= 5 3139
imp 3138 3140
imp 3071 3141
all 3142
all 3143
all 3144
all 3145
imp 201 239
all 3147
all 3148
all 3149
imp 1599 1752
imp 3151 89
imp 3152 89
imp 1505 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 191
imp 1277 3162
all 3163
all 3164
all 3165
= 169 1197
imp 3167 89
all 3168
imp 3169 89
imp 3170 410
all 3171
all 3172
s 1032
* 3174 5
s 3175
= 253 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 386 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
+ 508 472
= 442 3202
imp 3203 89
all 3204
imp 3205 89
+ 471 255
= 442 3207
imp 3206 3208
+ 3202 1
= 3210 51
imp 3211 89
all 3212
imp 3213 89
imp 3214 191
imp 3215 89
imp 3209 3216
imp 3217 89
= 7 472
imp 3219 89
all 3220
imp 3221 89
imp 3222 1316
= 3072 5
imp 3224 89
all 3225
imp 3226 89
+ 1197 112
= 3228 127
s 1086
= 169 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 410
all 3235
all 3236
s 1095
* 3238 5
s 3239
= 253 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 127
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 386 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 1388
imp 3266 89
imp 3267 89
imp 1662 3268
imp 3269 89
imp 3270 89
imp 3229 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3227 3285
imp 3286 89
imp 3223 3287
imp 3288 89
imp 3289 89
imp 3218 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 2599
imp 3296 89
imp 3297 89
imp 3201 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
* 2202 1
= 5 3307
imp 2734 3308
imp 3306 3309
all 3310
all 3311
all 3312
all 3313
+ 945 912
+ 3315 471
= 442 3316
imp 3317 89
all 3318
imp 3319 89
+ 2362 254
= 442 3321
imp 3320 3322
+ 3316 1
= 3324 51
imp 3325 89
all 3326
imp 3327 89
imp 3328 191
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 2592
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 2599
imp 3338 89
imp 3339 89
imp 1818 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
+ 1189 945
= 169 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 410
all 3354
all 3355
+ 945 508
s 3357
* 3358 5
s 3359
= 253 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 127
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3356 3374
imp 3375 89
imp 3376 89
imp 386 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 912 471
+ 945 3386
= 442 3387
imp 3388 89
all 3389
imp 3390 89
+ 508 254
+ 912 3392
= 442 3393
imp 3391 3394
+ 3387 1
= 3396 51
imp 3397 89
all 3398
imp 3399 89
imp 3400 191
imp 3401 89
imp 3395 3402
imp 3403 89
= 7 3386
imp 3405 89
all 3406
imp 3407 89
imp 3408 1316
+ 3386 1
= 3410 5
imp 3411 89
all 3412
imp 3413 89
+ 3349 112
= 3415 127
v n16
+ 3417 1086
= 169 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 410
all 3423
all 3424
+ 1086 1094
s 3426
* 3427 5
s 3428
= 253 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3425 3443
imp 3444 89
imp 3445 89
imp 386 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 1388
imp 3455 89
imp 3456 89
imp 1662 3457
imp 3458 89
imp 3459 89
imp 3416 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3414 3474
imp 3475 89
imp 3409 3476
imp 3477 89
imp 3478 89
imp 3404 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 1752
imp 3485 89
imp 3486 89
imp 3385 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 148 1
imp 3495 3496
imp 3348 3497
all 3498
all 3499
+ 3315 472
= 442 3501
imp 3502 89
all 3503
imp 3504 89
+ 2362 255
= 442 3506
imp 3505 3507
+ 3501 1
= 3509 51
imp 3510 89
all 3511
imp 3512 89
imp 3513 191
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 3290
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 2599
imp 3523 89
imp 3524 89
imp 3201 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
+ 1189 1197
= 169 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 410
all 3539
all 3540
+ 945 1032
s 3542
* 3543 5
s 3544
= 253 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 127
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
imp 3558 89
imp 3541 3559
imp 3560 89
imp 3561 89
imp 386 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
+ 912 472
+ 945 3571
= 442 3572
imp 3573 89
all 3574
imp 3575 89
+ 508 255
+ 912 3577
= 442 3578
imp 3576 3579
+ 3572 1
= 3581 51
imp 3582 89
all 3583
imp 3584 89
imp 3585 191
imp 3586 89
imp 3580 3587
imp 3588 89
= 7 3571
imp 3590 89
all 3591
imp 3592 89
imp 3593 1316
+ 3571 1
= 3595 5
imp 3596 89
all 3597
imp 3598 89
+ 3534 112
= 3600 127
+ 3417 3230
= 169 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 410
all 3607
all 3608
+ 1086 1095
s 3610
* 3611 5
s 3612
= 253 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 127
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3609 3627
imp 3628 89
imp 3629 89
imp 386 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 1388
imp 3639 89
imp 3640 89
imp 1662 3641
imp 3642 89
imp 3643 89
imp 3601 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3599 3658
imp 3659 89
imp 3594 3660
imp 3661 89
imp 3662 89
imp 3589 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 1752
imp 3669 89
imp 3670 89
imp 3570 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 3496
imp 3533 3680
all 3681
all 3682
imp 3500 3683
all 3684
+ 2362 0
= 442 3686
imp 3687 89
all 3688
imp 3689 89
+ 2367 0
= 442 3691
imp 3690 3692
+ 3686 1
= 3694 51
imp 3695 89
all 3696
imp 3697 89
imp 3698 191
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 2704
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 2599
imp 3708 89
imp 3709 89
imp 1686 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
+ 1046 0
= 169 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 410
all 3724
all 3725
+ 912 0
s 3727
* 3728 5
s 3729
= 253 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 127
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3726 3744
imp 3745 89
imp 3746 89
imp 386 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
+ 508 0
+ 912 3756
= 442 3757
imp 3758 89
all 3759
imp 3760 89
+ 471 0
+ 508 3762
= 442 3763
imp 3761 3764
+ 3757 1
= 3766 51
imp 3767 89
all 3768
imp 3769 89
imp 3770 191
imp 3771 89
imp 3765 3772
imp 3773 89
= 7 3756
imp 3775 89
all 3776
imp 3777 89
imp 3778 1316
+ 3756 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
+ 3719 112
= 3785 127
+ 1048 0
= 169 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 410
all 3792
all 3793
+ 1057 0
s 3795
* 3796 5
s 3797
= 253 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 127
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3794 3812
imp 3813 89
imp 3814 89
imp 386 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 1388
imp 3824 89
imp 3825 89
imp 1662 3826
imp 3827 89
imp 3828 89
imp 3786 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3784 3843
imp 3844 89
imp 3779 3845
imp 3846 89
imp 3847 89
imp 3774 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 1752
imp 3854 89
imp 3855 89
imp 3755 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
= 69 1
imp 3864 3865
imp 3718 3866
all 3867
all 3868
ind 3500
= 671 1
imp 2444 1752
imp 3872 89
imp 3873 89
imp 1259 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
= 442 3315
imp 3883 89
all 3884
imp 3885 89
imp 3886 2363
+ 3315 1
= 3888 51
imp 3889 89
all 3890
imp 3891 89
imp 3892 191
imp 3893 89
imp 3887 3894
imp 3895 89
= 7 912
imp 3897 89
all 3898
imp 3899 89
imp 3900 1316
+ 912 1
= 3902 5
imp 3903 89
all 3904
imp 3905 89
+ 1189 112
= 3907 127
= 169 3417
imp 3909 89
all 3910
imp 3911 89
imp 3912 410
all 3913
all 3914
* 3230 5
s 3916
= 253 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 127
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3930 89
imp 3915 3931
imp 3932 89
imp 3933 89
imp 386 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 1388
imp 3943 89
imp 3944 89
imp 1662 3945
imp 3946 89
imp 3947 89
imp 3908 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3906 3962
imp 3963 89
imp 3901 3964
imp 3965 89
imp 3966 89
imp 3896 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
= 254 59
imp 3973 89
imp 3972 3974
imp 3975 89
imp 3976 89
imp 1382 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3972 1752
imp 3986 89
imp 3987 89
imp 1382 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
= 112 1
imp 3996 3997
imp 3985 3998
+ 1046 945
= 442 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 3883
+ 4000 1
= 4006 51
imp 4007 89
all 4008
imp 4009 89
imp 4010 191
imp 4011 89
imp 4005 4012
imp 4013 89
= 7 945
imp 4015 89
all 4016
imp 4017 89
imp 4018 1316
+ 945 1
= 4020 5
imp 4021 89
all 4022
imp 4023 89
+ 1094 112
= 4025 127
v n17
= 169 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 410
all 4032
all 4033
s 1048
* 4035 5
s 4036
= 253 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 127
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 89
imp 4034 4051
imp 4052 89
imp 4053 89
imp 386 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 1388
imp 4063 89
imp 4064 89
imp 1662 4065
imp 4066 89
imp 4067 89
imp 4026 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4024 4082
imp 4083 89
imp 4019 4084
imp 4085 89
imp 4086 89
imp 4014 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 2599
imp 4093 89
imp 4094 89
imp 1575 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4092 1752
imp 4104 89
imp 4105 89
imp 1575 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 104
imp 4103 4115
all 4116
+ 1189 471
= 442 4118
imp 4119 89
all 4120
imp 4121 89
+ 1046 254
= 442 4123
imp 4122 4124
+ 4118 1
= 4126 51
imp 4127 89
all 4128
imp 4129 89
imp 4130 191
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 2592
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 2599
imp 4140 89
imp 4141 89
imp 1818 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4139 1752
imp 4151 89
imp 4152 89
imp 1818 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 104
imp 4150 4162
all 4163
all 4164
hyp
spec 2739 127 4166
spec 4165 112 4167
spec 4117 17 4168
spec 3999 1 4169
mp 2455 4170 4166
+ 945 127
= 442 4172
imp 4173 89
all 4174
imp 4175 89
= 442 2481
imp 4176 4177
+ 4172 1
= 4179 51
imp 4180 89
all 4181
imp 4182 89
imp 4183 191
imp 4184 89
imp 4178 4185
imp 4186 89
imp 4187 2350
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 2599
imp 4193 89
imp 4194 89
imp 577 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
+ 112 0
add0 112
law 4205
subst 4203 4204 112 4206 4166
mp 3882 4171 4207
= 615 112
= 1 17
+ 3315 0
= 442 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 3687
+ 4211 1
= 4217 51
imp 4218 89
all 4219
imp 4220 89
imp 4221 191
imp 4222 89
imp 4216 4223
imp 4224 89
imp 4225 2704
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 1752
imp 4231 89
imp 4232 89
imp 1686 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 439
spec 2722 1769 4166
spec 4242 5 4243
mp 3718 4244 4166
refl 5
law 4246
subst 4210 5 51 4245 4247
spec 53 17 4166
subst 4209 51 5 4248 4249
subst 3871 17 1 4208 4250
intro 4251
intro 4252
gen 4253
gen 4254
mp 3869 3870 4255
+ 4000 508
= 442 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 3317
+ 4257 1
= 4263 51
imp 4264 89
all 4265
imp 4266 89
imp 4267 191
imp 4268 89
imp 4262 4269
imp 4270 89
imp 4271 2439
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 1752
imp 4277 89
imp 4278 89
imp 1259 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
+ 1189 1046
+ 4290 254
= 442 4291
imp 4292 89
all 4293
imp 4294 89
+ 4000 127
= 442 4296
imp 4295 4297
+ 4291 1
= 4299 51
imp 4300 89
all 4301
imp 4302 89
imp 4303 191
imp 4304 89
imp 4298 4305
imp 4306 89
imp 4307 2531
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 1752
imp 4313 89
imp 4314 89
imp 1505 4315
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
spec 2755 1992 4166
spec 4326 17 4327
= 146 5
+ 1057 1189
= 169 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 410
all 4335
all 4336
s 3349
* 4338 5
s 4339
= 253 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 127
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
imp 4353 89
imp 4337 4354
imp 4355 89
imp 4356 89
imp 386 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
+ 1046 912
+ 1189 4366
= 442 4367
imp 4368 89
all 4369
imp 4370 89
+ 1046 3357
= 442 4372
imp 4371 4373
+ 4367 1
= 4375 51
imp 4376 89
all 4377
imp 4378 89
imp 4379 191
imp 4380 89
imp 4374 4381
imp 4382 89
= 7 4366
imp 4384 89
all 4385
imp 4386 89
imp 4387 1316
+ 4366 1
= 4389 5
imp 4390 89
all 4391
imp 4392 89
+ 4330 112
= 4394 127
v n18
+ 4396 3417
= 169 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 410
all 4402
all 4403
s 3418
* 4405 5
s 4406
= 253 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 127
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4404 4421
imp 4422 89
imp 4423 89
imp 386 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 1388
imp 4433 89
imp 4434 89
imp 1662 4435
imp 4436 89
imp 4437 89
imp 4395 4438
imp 4439 89
imp 4440 89
all 4441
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
imp 4393 4452
imp 4453 89
imp 4388 4454
imp 4455 89
imp 4456 89
imp 4383 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 1752
imp 4463 89
imp 4464 89
imp 4365 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
+ 1094 254
= 442 4476
imp 4477 89
all 4478
imp 4479 89
+ 1189 127
= 442 4481
imp 4480 4482
+ 4476 1
= 4484 51
imp 4485 89
all 4486
imp 4487 89
imp 4488 191
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 2531
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 1752
imp 4498 89
imp 4499 89
imp 1505 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
spec 2755 471 4166
spec 4511 1187 4512
* 254 112
= 4514 17
* 471 127
= 4516 1
+ 471 127
+ 508 4518
* 254 5
* 4519 4520
* 471 17
* 3393 4522
= 4523 1
* 4519 1
= 1 112
s 4330
= 169 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 410
all 4532
all 4533
s 4338
* 4535 5
s 4536
= 253 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 127
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
imp 4534 4551
imp 4552 89
imp 4553 89
imp 386 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
s 4366
+ 1189 4563
= 442 4564
imp 4565 89
all 4566
imp 4567 89
+ 1046 3358
= 442 4569
imp 4568 4570
+ 4564 1
= 4572 51
imp 4573 89
all 4574
imp 4575 89
imp 4576 191
imp 4577 89
imp 4571 4578
imp 4579 89
= 7 4563
imp 4581 89
all 4582
imp 4583 89
imp 4584 1316
+ 4563 1
= 4586 5
imp 4587 89
all 4588
imp 4589 89
+ 4527 112
= 4591 127
s 4397
= 169 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 410
all 4598
all 4599
s 4405
* 4601 5
s 4602
= 253 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 127
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 89
imp 4600 4617
imp 4618 89
imp 4619 89
imp 386 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 1388
imp 4629 89
imp 4630 89
imp 1662 4631
imp 4632 89
imp 4633 89
imp 4592 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4590 4648
imp 4649 89
imp 4585 4650
imp 4651 89
imp 4652 89
imp 4580 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 1470
imp 4659 89
imp 4660 89
imp 4562 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
= 169 3427
imp 4670 89
all 4671
imp 4672 89
imp 4673 410
all 4674
all 4675
+ 1094 1046
s 4677
s 4678
* 4679 5
s 4680
= 253 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 127
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 89
imp 4676 4695
imp 4696 89
imp 4697 89
imp 386 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
+ 1094 4338
= 442 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 4565
+ 4707 1
= 4713 51
imp 4714 89
all 4715
imp 4716 89
imp 4717 191
imp 4718 89
imp 4712 4719
imp 4720 89
= 7 4338
imp 4722 89
all 4723
imp 4724 89
imp 4725 1316
+ 4338 1
= 4727 5
imp 4728 89
all 4729
imp 4730 89
+ 3427 112
= 4732 127
v n19
+ 4734 4027
s 4735
= 169 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 410
all 4741
all 4742
+ 4027 1048
s 4744
s 4745
* 4746 5
s 4747
= 253 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 127
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
imp 4761 89
imp 4743 4762
imp 4763 89
imp 4764 89
imp 386 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 1388
imp 4774 89
imp 4775 89
imp 1662 4776
imp 4777 89
imp 4778 89
imp 4733 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4731 4793
imp 4794 89
imp 4726 4795
imp 4796 89
imp 4797 89
imp 4721 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 3974
imp 4804 89
imp 4805 89
imp 4706 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
= 169 3426
imp 4815 89
all 4816
imp 4817 89
imp 4818 410
all 4819
all 4820
* 4678 5
s 4822
= 253 4823
imp 4824 89
all 4825
imp 4826 89
* 1 4823
+ 4828 127
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4827 4834
imp 4835 89
imp 4836 89
imp 4821 4837
imp 4838 89
imp 4839 89
imp 386 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
+ 1094 3349
= 442 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 4368
+ 4849 1
= 4855 51
imp 4856 89
all 4857
imp 4858 89
imp 4859 191
imp 4860 89
imp 4854 4861
imp 4862 89
= 7 3349
imp 4864 89
all 4865
imp 4866 89
imp 4867 1316
+ 3349 1
= 4869 5
imp 4870 89
all 4871
imp 4872 89
+ 3426 112
= 4874 127
= 169 4735
imp 4876 89
all 4877
imp 4878 89
imp 4879 410
all 4880
all 4881
* 4745 5
s 4883
= 253 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 127
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 4897 89
imp 4882 4898
imp 4899 89
imp 4900 89
imp 386 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 1388
imp 4910 89
imp 4911 89
imp 1662 4912
imp 4913 89
imp 4914 89
imp 4875 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4873 4929
imp 4930 89
imp 4868 4931
imp 4932 89
imp 4933 89
imp 4863 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 1752
imp 4940 89
imp 4941 89
imp 4848 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
* 3393 1
= 112 4951
imp 4950 4952
imp 4814 4953
+ 1048 1057
s 4955
= 169 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 410
all 4961
all 4962
s 4527
* 4964 5
s 4965
= 253 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 127
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4979 89
imp 4963 4980
imp 4981 89
imp 4982 89
imp 386 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
+ 1057 4678
= 442 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 4708
+ 4992 1
= 4998 51
imp 4999 89
all 5000
imp 5001 89
imp 5002 191
imp 5003 89
imp 4997 5004
imp 5005 89
= 7 4678
imp 5007 89
all 5008
imp 5009 89
imp 5010 1316
+ 4678 1
= 5012 5
imp 5013 89
all 5014
imp 5015 89
+ 4956 112
= 5017 127
v n20
+ 5019 4396
s 5020
= 169 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 410
all 5026
all 5027
s 4593
* 5029 5
s 5030
= 253 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 127
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 89
imp 5028 5045
imp 5046 89
imp 5047 89
imp 386 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 1388
imp 5057 89
imp 5058 89
imp 1662 5059
imp 5060 89
imp 5061 89
imp 5018 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5016 5076
imp 5077 89
imp 5011 5078
imp 5079 89
imp 5080 89
imp 5006 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 2599
imp 5087 89
imp 5088 89
imp 4991 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
= 169 4955
imp 5098 89
all 5099
imp 5100 89
imp 5101 410
all 5102
all 5103
* 4527 5
s 5105
= 253 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 127
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 89
imp 5104 5120
imp 5121 89
imp 5122 89
imp 386 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
+ 1057 4677
= 442 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 4850
+ 5132 1
= 5138 51
imp 5139 89
all 5140
imp 5141 89
imp 5142 191
imp 5143 89
imp 5137 5144
imp 5145 89
= 7 4677
imp 5147 89
all 5148
imp 5149 89
imp 5150 1316
+ 4677 1
= 5152 5
imp 5153 89
all 5154
imp 5155 89
+ 4955 112
= 5157 127
= 169 5020
imp 5159 89
all 5160
imp 5161 89
imp 5162 410
all 5163
all 5164
* 4593 5
s 5166
= 253 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 127
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5165 5181
imp 5182 89
imp 5183 89
imp 386 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 1388
imp 5193 89
imp 5194 89
imp 1662 5195
imp 5196 89
imp 5197 89
imp 5158 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5156 5212
imp 5213 89
imp 5151 5214
imp 5215 89
imp 5216 89
imp 5146 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 1752
imp 5223 89
imp 5224 89
imp 5131 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
* 3387 1
= 5 5234
imp 5233 5235
imp 5097 5236
all 5237
+ 1086 472
= 442 5239
imp 5240 89
all 5241
imp 5242 89
+ 1057 255
= 442 5244
imp 5243 5245
+ 5239 1
= 5247 51
imp 5248 89
all 5249
imp 5250 89
imp 5251 191
imp 5252 89
imp 5246 5253
imp 5254 89
imp 5255 3290
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 2599
imp 5261 89
imp 5262 89
imp 3201 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
+ 1086 471
= 442 5272
imp 5273 89
all 5274
imp 5275 89
+ 1057 254
= 442 5277
imp 5276 5278
+ 5272 1
= 5280 51
imp 5281 89
all 5282
imp 5283 89
imp 5284 191
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 2592
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 1752
imp 5294 89
imp 5295 89
imp 1818 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
+ 1046 17
* 5305 1
= 5 5306
imp 5304 5307
imp 5271 5308
all 5309
all 5310
spec 3313 508 4166
spec 5311 4518 5312
spec 5238 17 5313
spec 4954 1 5314
+ 1094 127
= 442 5316
imp 5317 89
all 5318
imp 5319 89
= 442 3907
imp 5320 5321
+ 5316 1
= 5323 51
imp 5324 89
all 5325
imp 5326 89
imp 5327 191
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 2350
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 3974
imp 5337 89
imp 5338 89
imp 577 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 471 252
s 4518
= 3577 1
+ 127 471
+ 51 5351
s 3392
= 1 5353
= 5353 1
+ 5351 51
+ 254 508
+ 5357 51
= 5358 1
+ 51 471
+ 127 5360
+ 254 442
+ 51 2476
= 5362 5363
+ 471 8
+ 5 1040
= 5365 5366
all 5367
spec 34 127 4166
spec 5368 51 5369
spec 5364 471 5370
+ 127 2802
+ 254 2804
= 5373 2476
+ 1 508
= 2384 5375
spec 15 471 4166
spec 5376 51 5377
refl 5372
law 5379
subst 5374 2802 5360 5378 5380
+ 5357 1
+ 254 2384
= 5382 5383
+ 471 5
+ 5385 1
= 5386 5365
all 5387
spec 23 127 4166
spec 5388 471 5389
spec 5384 51 5390
subst 5359 5372 5361 5381 5391
subst 5359 5361 5352 5371 5392
s 5351
= 1 5358
+ 5351 0
s 5396
+ 5357 0
s 5398
= 5399 193
add0 5351
law 5401
refl 5397
law 5403
subst 5400 5396 5351 5402 5404
addS 5351 0
law 5406
subst 5359 5397 5394 5405 5407
refl 5356
law 5409
subst 5395 5356 5394 5408 5410
= 5353 193
spec 5376 127 5377
refl 5349
law 5414
subst 5412 4518 5351 5413 5415
subst 5355 5394 5356 5411 5416
subst 5355 5356 5352 5393 5417
subst 5354 5349 5352 5418 5415
+ 51 127
+ 471 5420
+ 51 254
+ 508 5422
= 5423 1
+ 51 4518
+ 51 3392
= 5426 442
refl 5425
law 5428
subst 5427 4518 5351 5413 5429
+ 508 442
+ 51 2384
= 5431 5432
+ 912 8
+ 5 3902
= 5434 5435
all 5436
spec 34 471 4166
spec 5437 51 5438
spec 5433 127 5439
subst 5424 5425 5352 5430 5440
= 3577 2384
= 255 1
+ 1 254
= 2476 5444
spec 15 127 4166
spec 5445 51 5446
= 1 2951
= 2951 1
s 2667
s 2662
= 5451 193
add0 127
law 5453
refl 5450
law 5455
subst 5452 2667 127 5454 5456
addS 127 0
law 5458
subst 5449 5450 252 5457 5459
refl 2788
law 5461
subst 5448 2788 252 5460 5462
subst 5443 2788 5420 5447 5463
refl 5348
law 5465
subst 5442 252 5420 5464 5466
subst 5350 5421 5352 5441 5467
subst 5350 5352 5349 5419 5468
subst 5347 5348 5349 5469 4166
mp 4669 5315 5470
mp 4473 5471 4166
refl 17
law 5473
subst 4526 17 4525 5472 5474
* 3393 5
= 4951 5476
= 1 4522
+ 4290 912
= 442 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 4258
+ 5479 1
= 5485 51
imp 5486 89
all 5487
imp 5488 89
imp 5489 191
imp 5490 89
imp 5484 5491
imp 5492 89
imp 5493 3967
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 2599
imp 5499 89
imp 5500 89
imp 1382 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
+ 1094 1189
+ 5510 945
= 442 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 5480
+ 5511 1
= 5517 51
imp 5518 89
all 5519
imp 5520 89
imp 5521 191
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5525 4087
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 1470
imp 5531 89
imp 5532 89
imp 1575 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
= 4522 1
imp 4950 5542
imp 5541 5543
+ 1057 1094
+ 5545 1046
= 442 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 5512
+ 5546 1
= 5552 51
imp 5553 89
all 5554
imp 5555 89
imp 5556 191
imp 5557 89
imp 5551 5558
imp 5559 89
= 7 1046
imp 5561 89
all 5562
imp 5563 89
imp 5564 1316
+ 1046 1
= 5566 5
imp 5567 89
all 5568
imp 5569 89
+ 1057 112
= 5571 127
= 169 4396
imp 5573 89
all 5574
imp 5575 89
imp 5576 410
all 5577
all 5578
s 3417
* 5580 5
s 5581
= 253 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 127
= 17 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
imp 5595 89
imp 5579 5596
imp 5597 89
imp 5598 89
imp 386 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 1388
imp 5608 89
imp 5609 89
imp 1662 5610
imp 5611 89
imp 5612 89
imp 5572 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5570 5627
imp 5628 89
imp 5565 5629
imp 5630 89
imp 5631 89
imp 5560 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 2599
imp 5638 89
imp 5639 89
imp 2506 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
* 508 5
= 5649 1
imp 5233 5650
imp 5648 5651
all 5652
spec 5653 5 4166
spec 5544 1 5654
mp 5509 5655 4166
mp 4473 5656 4166
refl 4520
law 5658
subst 5478 4520 1 5657 5659
refl 4525
law 5661
subst 5477 1 4520 5660 5662
subst 4524 4525 17 5475 5663
* 471 1
= 5665 4523
+ 2367 127
* 5667 5
= 1 127
+ 4290 1232
= 442 5670
imp 5671 89
all 5672
imp 5673 89
+ 4000 1032
= 442 5675
imp 5674 5676
+ 5670 1
= 5678 51
imp 5679 89
all 5680
imp 5681 89
imp 5682 191
imp 5683 89
imp 5677 5684
imp 5685 89
= 7 1232
imp 5687 89
all 5688
imp 5689 89
imp 5690 1316
+ 1232 1
= 5692 5
imp 5693 89
all 5694
imp 5695 89
+ 1524 112
= 5697 127
= 169 5580
imp 5699 89
all 5700
imp 5701 89
imp 5702 410
all 5703
all 5704
s 3230
* 5706 5
s 5707
= 253 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 127
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5705 5722
imp 5723 89
imp 5724 89
imp 386 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 1388
imp 5734 89
imp 5735 89
imp 1662 5736
imp 5737 89
imp 5738 89
imp 5698 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5696 5753
imp 5754 89
imp 5691 5755
imp 5756 89
imp 5757 89
imp 5686 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 3974
imp 5764 89
imp 5765 89
imp 2103 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
+ 5510 1197
= 442 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 5671
+ 5775 1
= 5781 51
imp 5782 89
all 5783
imp 5784 89
imp 5785 191
imp 5786 89
imp 5780 5787
imp 5788 89
= 7 1197
imp 5790 89
all 5791
imp 5792 89
imp 5793 1316
+ 1197 1
= 5795 5
imp 5796 89
all 5797
imp 5798 89
+ 1095 112
= 5800 127
s 4027
= 169 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 410
all 5807
all 5808
s 4035
* 5810 5
s 5811
= 253 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 127
= 17 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
imp 5825 89
imp 5809 5826
imp 5827 89
imp 5828 89
imp 386 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 1388
imp 5838 89
imp 5839 89
imp 1662 5840
imp 5841 89
imp 5842 89
imp 5801 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5799 5857
imp 5858 89
imp 5794 5859
imp 5860 89
imp 5861 89
imp 5789 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
= 471 59
imp 5868 89
imp 5867 5869
imp 5870 89
imp 5871 89
imp 1924 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5530 1752
imp 5881 89
imp 5882 89
imp 1575 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
* 3321 1
= 127 5892
imp 5891 5893
imp 5880 5894
= 253 1966
imp 5896 89
all 5897
imp 5898 89
+ 1971 127
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 1963 5908
imp 5909 89
imp 5910 89
imp 386 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
+ 5545 1331
= 442 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 5776
+ 5920 1
= 5926 51
imp 5927 89
all 5928
imp 5929 89
imp 5930 191
imp 5931 89
imp 5925 5932
imp 5933 89
= 7 1331
imp 5935 89
all 5936
imp 5937 89
imp 5938 1316
+ 1331 1
= 5940 5
imp 5941 89
all 5942
imp 5943 89
+ 1058 112
= 5945 127
s 4396
= 169 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 410
all 5952
all 5953
s 5580
* 5955 5
s 5956
= 253 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 127
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
imp 5970 89
imp 5954 5971
imp 5972 89
imp 5973 89
imp 386 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 1388
imp 5983 89
imp 5984 89
imp 1662 5985
imp 5986 89
imp 5987 89
imp 5946 5988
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
imp 5944 6002
imp 6003 89
imp 5939 6004
imp 6005 89
imp 6006 89
imp 5934 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 2599
imp 6013 89
imp 6014 89
imp 5919 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5637 1752
imp 6024 89
imp 6025 89
imp 2506 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
* 3316 1
= 5 6035
imp 6034 6036
imp 6023 6037
all 6038
+ 1086 1057
+ 6040 472
= 442 6041
imp 6042 89
all 6043
imp 6044 89
+ 5545 255
= 442 6046
imp 6045 6047
+ 6041 1
= 6049 51
imp 6050 89
all 6051
imp 6052 89
imp 6053 191
imp 6054 89
imp 6048 6055
imp 6056 89
imp 6057 3290
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 2599
imp 6063 89
imp 6064 89
imp 3201 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
+ 6040 471
= 442 6074
imp 6075 89
all 6076
imp 6077 89
+ 5545 254
= 442 6079
imp 6078 6080
+ 6074 1
= 6082 51
imp 6083 89
all 6084
imp 6085 89
imp 6086 191
imp 6087 89
imp 6081 6088
imp 6089 89
imp 6090 2592
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 1752
imp 6096 89
imp 6097 89
imp 1818 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
+ 4000 17
* 6107 1
= 5 6108
imp 6106 6109
imp 6073 6110
all 6111
all 6112
spec 3313 2367 4166
spec 6113 127 6114
spec 6039 112 6115
spec 5895 5 6116
mp 5774 6117 4166
mp 5509 6118 4166
refl 112
law 6120
subst 5669 112 5668 6119 6121
* 3321 17
* 471 6123
= 6124 1
* 127 254
* 5 6126
* 254 471
* 5 6128
* 254 508
* 5 6130
+ 6129 6131
+ 6127 6132
= 1 4523
+ 471 508
+ 127 6135
* 5 254
* 6136 6137
+ 508 912
+ 254 6139
* 17 471
* 6140 6141
= 6142 1
* 127 6137
* 6135 6137
+ 6144 6145
* 254 6141
* 6139 6141
+ 6147 6148
= 6149 1
+ 6127 6145
* 17 6128
+ 6152 6148
+ 6152 1
= 6153 6154
= 6148 1
* 471 6137
* 508 6137
+ 6157 6158
* 508 6141
* 912 6141
+ 6160 6161
= 6162 1
+ 6129 6158
* 471 508
* 17 6165
+ 6166 6161
+ 6166 1
= 6167 6168
= 6161 1
* 508 254
* 5 6171
* 912 471
* 17 6173
= 6174 70
* 912 1
* 1 912
= 6176 6177
spec 66 508 4166
spec 6178 254 6179
refl 6172
law 6181
subst 6175 6171 6130 6180 6182
* 5 508
* 6184 254
* 17 912
* 6186 1
* 17 6176
= 6187 6188
* 148 1
* 112 59
= 6190 6191
all 6192
spec 86 5 4166
spec 6193 508 6194
spec 6189 254 6195
* 5649 254
* 912 17
* 6198 471
* 1 471
= 6199 6200
spec 6178 5 6179
refl 6197
law 6203
subst 6201 5649 6184 6202 6204
= 1 6199
* 6198 1
* 912 70
= 6207 6208
* 945 5
* 6210 1
* 945 59
= 6211 6212
all 6213
spec 86 508 4166
spec 6214 5 6215
spec 6209 254 6216
subst 6206 6197 6158 6217 6204
subst 6170 6197 6185 6205 6218
subst 6170 6185 6172 6196 6219
subst 6170 6172 6131 6183 6220
refl 6164
law 6222
subst 6169 6158 6131 6221 6223
+ 1 6161
= 6162 6225
= 6160 1
* 471 254
* 5 6228
* 508 471
* 17 6230
= 6231 70
* 508 1
* 1 508
= 6233 6234
spec 66 471 4166
spec 6235 254 6236
refl 6229
law 6238
subst 6232 6228 6128 6237 6239
* 5 471
* 6241 254
* 17 508
* 6243 1
* 17 6233
= 6244 6245
spec 6193 471 6194
spec 6246 254 6247
* 471 5
* 6249 254
* 508 17
* 6251 471
= 6252 6200
spec 6235 5 6236
refl 6250
law 6255
subst 6253 6249 6241 6254 6256
= 1 6252
* 6251 1
* 508 70
= 6259 6260
* 912 5
* 6262 1
* 912 59
= 6263 6264
all 6265
spec 86 471 4166
spec 6266 5 6267
spec 6261 254 6268
subst 6258 6250 6157 6269 6256
subst 6227 6250 6242 6257 6270
subst 6227 6242 6229 6248 6271
subst 6227 6229 6129 6240 6272
refl 6159
law 6274
subst 6226 6157 6129 6273 6275
subst 6163 6164 6132 6224 6276
* 6139 1
+ 6233 6176
= 6278 6279
+ 912 5
* 6281 1
+ 6176 59
= 6282 6283
all 6284
spec 80 471 4166
spec 6285 508 6286
spec 6280 6137 6287
subst 6156 6159 6132 6277 6288
refl 6151
law 6290
subst 6155 6145 6132 6289 6291
+ 1 6148
= 6149 6293
= 6147 1
* 5 127
* 6296 254
* 17 254
* 6298 1
* 254 1
* 17 6300
= 6299 6301
spec 6193 127 6194
spec 6302 254 6303
* 127 5
* 6305 254
* 254 17
* 6307 471
= 6308 6200
* 1 254
= 6300 6310
spec 66 127 4166
spec 6311 5 6312
refl 6306
law 6314
subst 6309 6305 6296 6313 6315
= 1 6308
* 6307 1
* 254 70
= 6318 6319
* 6249 1
* 471 59
= 6321 6322
all 6323
spec 86 127 4166
spec 6324 5 6325
spec 6320 254 6326
subst 6317 6306 6144 6327 6315
subst 6295 6306 6297 6316 6328
subst 6295 6297 6127 6304 6329
refl 6146
law 6331
subst 6294 6144 6127 6330 6332
subst 6150 6151 6133 6292 6333
* 6140 1
+ 6300 6278
= 6335 6336
* 5385 1
+ 5665 59
= 6338 6339
all 6340
spec 80 127 4166
spec 6341 6135 6342
spec 6337 6137 6343
subst 6143 6146 6133 6334 6344
* 6136 4520
* 6140 4522
= 6347 6335
= 5665 6200
spec 66 254 4166
spec 6349 5 6350
refl 6346
law 6352
subst 6348 4520 6137 6351 6353
* 1 4522
= 4523 6355
= 3393 1
+ 508 5351
+ 912 5357
= 6359 1
+ 127 2367
+ 254 2362
= 6362 2476
+ 1 912
= 3902 6364
spec 15 508 4166
spec 6365 471 6366
refl 6361
law 6368
subst 6363 2367 6135 6367 6369
+ 912 2476
+ 254 3902
= 6371 6372
+ 945 8
+ 5 4020
= 6374 6375
all 6376
spec 34 508 4166
spec 6377 127 6378
spec 6373 471 6379
subst 6360 6361 6136 6370 6380
= 3393 3902
refl 4519
law 6383
subst 6382 4518 5351 5413 6384
subst 6357 6358 6136 6381 6385
refl 4521
law 6387
subst 6356 4519 6136 6386 6388
subst 4524 6346 6138 6354 6389
subst 4524 6138 6133 6345 6390
subst 6134 4521 6133 6391 6388
+ 6241 6184
+ 6296 6393
* 254 6394
+ 6243 6186
+ 6298 6396
* 471 6397
= 6398 1
* 254 6296
* 254 6393
+ 6400 6401
* 471 6298
* 471 6396
+ 6403 6404
= 6405 1
+ 6127 6401
+ 6152 6404
= 6408 6154
= 6404 1
* 254 6241
* 254 6184
+ 6411 6412
* 471 6243
* 471 6186
+ 6414 6415
= 6416 1
+ 6129 6412
+ 6166 6415
= 6419 6168
= 6415 1
* 6137 508
* 6141 1
* 17 5665
= 6423 6424
spec 6193 254 6194
spec 6425 508 6426
* 4520 508
* 4522 912
= 6429 6177
refl 6428
law 6431
subst 6430 4520 6137 6351 6432
= 1 6429
* 4522 1
* 471 70
= 6435 6436
* 5649 1
* 508 59
= 6438 6439
all 6440
spec 86 254 4166
spec 6441 5 6442
spec 6437 508 6443
subst 6434 6428 6412 6444 6432
subst 6421 6428 6422 6433 6445
subst 6421 6422 6131 6427 6446
refl 6418
law 6448
subst 6420 6412 6131 6447 6449
+ 1 6415
= 6416 6451
= 6414 1
* 6137 471
spec 6425 471 6426
* 4520 471
* 4522 508
= 6457 6234
refl 6456
law 6459
subst 6458 4520 6137 6351 6460
= 1 6457
spec 6437 471 6443
subst 6462 6456 6411 6463 6460
subst 6453 6456 6454 6461 6464
subst 6453 6454 6129 6455 6465
refl 6413
law 6467
subst 6452 6411 6129 6466 6468
subst 6417 6418 6132 6450 6469
+ 6243 1
* 471 6471
+ 6414 5665
= 6472 6473
* 508 8
+ 5649 6233
= 6475 6476
all 6477
spec 74 254 4166
spec 6478 6241 6479
spec 6474 6184 6480
subst 6410 6413 6132 6470 6481
refl 6407
law 6483
subst 6409 6401 6132 6482 6484
+ 1 6404
= 6405 6486
= 6403 1
* 254 127
* 5 6489
* 17 6228
= 6491 70
spec 6349 127 6350
refl 6490
law 6494
subst 6492 6489 6126 6493 6495
* 6137 127
spec 6425 127 6426
* 4520 127
* 4522 254
= 6500 6310
refl 6499
law 6502
subst 6501 4520 6137 6351 6503
= 1 6500
spec 6437 127 6443
subst 6505 6499 6400 6506 6503
subst 6488 6499 6497 6504 6507
subst 6488 6497 6490 6498 6508
subst 6488 6490 6127 6496 6509
refl 6402
law 6511
subst 6487 6400 6127 6510 6512
subst 6406 6407 6133 6485 6513
+ 6298 1
* 471 6515
+ 6403 5665
= 6516 6517
spec 6478 6296 6479
spec 6518 6393 6519
subst 6399 6402 6133 6514 6520
= 6124 5665
= 6123 1
* 6136 5
* 6140 17
= 6525 1
* 6135 5
+ 6305 6527
* 6139 17
+ 6307 6529
= 6530 1
+ 6296 6527
+ 6298 6529
= 6533 6515
= 6529 1
+ 6249 5649
+ 6251 6198
= 6537 1
+ 6241 5649
+ 6243 6198
= 6540 6471
refl 6539
law 6542
subst 6541 5649 6184 6202 6543
+ 1 6198
= 6537 6545
refl 6536
law 6547
subst 6546 6249 6241 6254 6548
subst 6538 6539 6393 6544 6549
spec 6280 5 6287
subst 6535 6536 6393 6550 6551
refl 6532
law 6553
subst 6534 6527 6393 6552 6554
+ 1 6529
= 6530 6556
refl 6528
law 6558
subst 6557 6305 6296 6313 6559
subst 6531 6532 6394 6555 6560
spec 6337 5 6343
subst 6526 6528 6394 6561 6562
* 1 17
= 6123 6564
= 3321 1
+ 6135 127
+ 6139 254
= 6568 1
+ 127 508
+ 471 6570
+ 508 2476
= 6572 5383
spec 5437 127 5438
spec 6573 508 6574
+ 508 127
+ 471 6576
+ 912 254
+ 508 6578
= 6579 2384
spec 6365 127 6366
refl 6577
law 6582
subst 6580 6576 6570 6581 6583
+ 6139 1
+ 508 3902
= 6585 6586
+ 6281 1
= 6588 5434
all 6589
spec 23 471 4166
spec 6590 508 6591
spec 6587 127 6592
subst 6569 6577 6571 6584 6593
subst 6569 6571 6136 6575 6594
= 3321 5444
refl 5667
law 6597
subst 6596 2367 6135 6367 6598
subst 6566 6567 6136 6595 6599
refl 5668
law 6601
subst 6565 5667 6136 6600 6602
subst 6523 6524 6394 6563 6603
* 254 5668
refl 6605
law 6606
subst 6522 5668 6394 6604 6607
subst 6125 6395 6133 6521 6608
subst 6125 6133 4521 6392 6609
subst 5666 5668 112 6122 6610
subst 4517 4521 17 5664 6611
mp 4515 4166 6612
intro 6613
gen 6614
mp 4475 4513 6615
intro 6616
dne 6617
mp 4329 4166 6618
intro 6619
gen 6620
mp 4289 4328 6621
intro 6622
dne 6623
intro 6624
intro 6625
gen 6626
gen 6627
intro 6628
gen 6629
mp 3685 4256 6630
intro 6631
gen 6632
gen 6633
gen 6634
intro 6635
= 2202 0
imp 6637 89
= 1769 193
imp 6639 89
all 6640
spec 198 2202 4166
mp 6638 6642 4166
* 1769 5
= 17 6644
+ 1 51
* 6646 5
* 1992 17
= 1 6648
+ 5 51
* 6650 17
= 6564 6651
= 1 1992
refl 1769
law 6654
subst 6653 1769 193 4166 6655
* 6 17
= 6657 1
+ 64 5
= 1 6651
= 6651 1
* 442 5
+ 51 5
* 6663 17
= 6664 1
+ 5 64
= 25 42
spec 15 5 4166
spec 6667 64 6668
+ 372 64
* 51 17
* 5 17
+ 6671 6672
+ 1 6672
= 6673 6674
spec 56 5 4166
refl 6670
law 6677
subst 6675 372 5 6676 6678
* 6663 1
+ 55 59
= 6680 6681
all 6682
spec 80 51 4166
spec 6683 1 6684
spec 6682 5 6685
subst 6665 6670 6666 6679 6686
subst 6665 6666 6659 6669 6687
= 6651 6564
spec 15 1 4166
spec 14 51 6690
refl 6647
law 6692
subst 6689 6646 442 6691 6693
subst 6661 6662 6659 6688 6694
subst 6660 6647 6659 6695 6693
= 6657 6564
= 6 1
= 1 6650
= 6650 1
+ 1 0
s 6701
+ 5 0
s 6703
= 6704 193
add0 1
law 6706
refl 6702
law 6708
subst 6705 6701 1 6707 6709
addS 1 0
law 6711
subst 6700 6702 193 6710 6712
refl 6646
law 6714
subst 6699 6646 193 6713 6715
subst 6698 6646 442 6691 6716
* 193 5
refl 6718
law 6719
subst 6697 193 442 6717 6720
subst 6658 6662 6659 6688 6721
subst 6658 6659 6647 6696 6722
subst 6652 193 1769 6656 6723
refl 6644
law 6725
subst 6649 6644 6647 6724 6726
= 414 471
imp 6728 89
all 6729
imp 6730 89
imp 6731 191
= 1040 112
imp 6733 89
all 6734
imp 6735 89
= 1045 471
imp 1224 1447
imp 6738 89
imp 6739 89
imp 6737 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6736 6754
imp 6755 89
imp 6732 6756
imp 6757 89
imp 6758 2599
imp 6759 89
imp 6760 89
imp 1259 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 169 2814
imp 6770 89
all 6771
imp 6772 89
imp 6773 410
all 6774
all 6775
s 2962
* 6777 5
s 6778
= 253 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 127
= 17 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6792 89
imp 6776 6793
imp 6794 89
imp 6795 89
imp 386 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
s 2791
+ 6805 1
= 6806 2802
imp 6807 89
all 6808
imp 6809 89
imp 6810 191
+ 2802 1
= 6812 2791
imp 6813 89
all 6814
imp 6815 89
+ 2851 112
= 6817 2802
= 1056 2854
imp 6819 89
all 6820
imp 6821 89
+ 2859 254
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 2850 6831
imp 6832 89
imp 6833 89
imp 386 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
= 253 2975
imp 6843 89
all 6844
imp 6845 89
+ 2980 127
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 89
imp 2972 6855
imp 6856 89
imp 6857 89
imp 386 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 1282
imp 6867 89
imp 6868 89
imp 6842 6869
imp 6870 89
imp 6871 89
imp 6818 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6816 6886
imp 6887 89
imp 6811 6888
imp 6889 89
imp 6890 1470
imp 6891 89
imp 6892 89
imp 6804 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
= 2790 2804
imp 6902 89
all 6903
imp 6904 89
imp 6905 191
+ 2804 1
= 6907 2788
imp 6908 89
all 6909
imp 6910 89
+ 2814 112
= 6912 2804
+ 1048 51
= 169 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 410
all 6919
all 6920
s 3001
* 6922 5
s 6923
= 253 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 127
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 89
imp 6921 6938
imp 6939 89
imp 6940 89
imp 386 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 1282
imp 6950 89
imp 6951 89
imp 2842 6952
imp 6953 89
imp 6954 89
imp 6913 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6911 6969
imp 6970 89
imp 6906 6971
imp 6972 89
imp 6973 3974
imp 6974 89
imp 6975 89
imp 2879 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 253 508
imp 6985 89
all 6986
imp 6987 89
imp 6988 191
= 2384 127
imp 6990 89
all 6991
imp 6992 89
= 2389 508
imp 2414 1282
imp 6995 89
imp 6996 89
imp 1358 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 6993 7014
imp 7015 89
imp 6989 7016
imp 7017 89
imp 7018 1752
imp 7019 89
imp 7020 89
imp 1382 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
* 6650 1
= 112 7030
imp 7029 7031
imp 6984 7032
= 253 2817
imp 7034 89
all 7035
imp 7036 89
+ 2822 127
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 89
imp 2813 7046
imp 7047 89
imp 7048 89
imp 386 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
s 2951
+ 7058 1
= 7059 2962
imp 7060 89
all 7061
imp 7062 89
imp 7063 191
+ 2962 1
= 7065 2951
imp 7066 89
all 7067
imp 7068 89
+ 2843 112
= 7070 2962
= 1056 3011
imp 7072 89
all 7073
imp 7074 89
+ 3016 254
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
imp 3008 7084
imp 7085 89
imp 7086 89
imp 386 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
+ 3417 51
= 169 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 410
all 7101
all 7102
s 2965
* 7104 5
s 7105
= 253 7106
imp 7107 89
all 7108
imp 7109 89
* 1 7106
+ 7111 127
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7110 7117
imp 7118 89
imp 7119 89
imp 7103 7120
imp 7121 89
imp 7122 89
imp 386 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 1282
imp 7132 89
imp 7133 89
imp 7095 7134
imp 7135 89
imp 7136 89
imp 7071 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7069 7151
imp 7152 89
imp 7064 7153
imp 7154 89
imp 7155 2599
imp 7156 89
imp 7157 89
imp 7057 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
= 1056 912
imp 7167 89
all 7168
imp 7169 89
imp 7170 191
= 3902 254
imp 7172 89
all 7173
imp 7174 89
= 3907 912
imp 3942 1282
imp 7177 89
imp 7178 89
imp 1551 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
imp 7184 89
all 7185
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
imp 7175 7196
imp 7197 89
imp 7171 7198
imp 7199 89
imp 7200 1752
imp 7201 89
imp 7202 89
imp 1575 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
* 2905 1
= 5 7212
imp 7211 7213
imp 7166 7214
all 7215
spec 3145 1 4166
spec 3144 112 7217
spec 7216 17 7218
spec 7033 5 7219
= 414 2804
imp 7221 89
all 7222
imp 7223 89
imp 7224 191
= 6907 112
imp 7226 89
all 7227
imp 7228 89
= 6912 471
imp 1224 6952
imp 7231 89
imp 7232 89
imp 7230 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7229 7247
imp 7248 89
imp 7225 7249
imp 7250 89
imp 7251 3974
imp 7252 89
imp 7253 89
imp 2879 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
subst 6699 6646 442 6691 6715
subst 6698 442 6646 7263 6717
subst 6699 193 1769 6656 7264
s 2362
+ 7266 1
= 7267 112
imp 7268 89
all 7269
imp 7270 89
imp 7271 191
= 113 2362
imp 7273 89
all 7274
imp 7275 89
= 1322 4290
+ 3417 1048
= 169 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 410
all 7283
all 7284
s 6040
* 7286 5
s 7287
= 1056 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 254
= 17 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
imp 7301 89
imp 7285 7302
imp 7303 89
imp 7304 89
imp 386 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 1416
imp 7314 89
imp 7315 89
imp 7277 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7276 7330
imp 7331 89
imp 7272 7332
imp 7333 89
imp 7334 3974
imp 7335 89
imp 7336 89
imp 577 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 252 1
+ 51 112
= 1 2788
+ 1 127
= 128 7349
spec 15 112 4166
spec 7350 51 7351
refl 2791
law 7353
subst 7348 2791 7347 7352 7354
= 2788 1
s 4204
= 5450 193
refl 7357
law 7359
subst 7358 4204 112 4206 7360
addS 112 0
law 7362
subst 7356 7357 275 7361 7363
subst 7348 2791 275 7364 7354
subst 7346 2791 7347 7352 7365
subst 7346 7347 2791 7355 7366
+ 254 252
= 442 7368
imp 7369 89
all 7370
imp 7371 89
+ 51 1769
+ 127 275
= 7373 7374
imp 7372 7375
+ 7368 1
= 7377 51
imp 7378 89
all 7379
imp 7380 89
= 1769 0
imp 7381 7382
imp 7383 89
imp 7376 7384
imp 7385 89
= 169 1331
imp 7387 89
all 7388
imp 7389 89
imp 7390 410
all 7391
all 7392
s 1232
* 7394 5
s 7395
= 253 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 127
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
imp 7409 89
imp 7393 7410
imp 7411 89
imp 7412 89
imp 386 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
+ 912 1032
= 442 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 3203
+ 7422 1
= 7428 51
imp 7429 89
all 7430
imp 7431 89
imp 7432 191
imp 7433 89
imp 7427 7434
imp 7435 89
= 7 1032
imp 7437 89
all 7438
imp 7439 89
imp 7440 1316
= 1033 5
imp 7442 89
all 7443
imp 7444 89
+ 1331 112
= 7446 127
= 169 4035
imp 7448 89
all 7449
imp 7450 89
imp 7451 410
all 7452
all 7453
s 1058
* 7455 5
s 7456
= 253 7457
imp 7458 89
all 7459
imp 7460 89
* 1 7457
+ 7462 127
= 17 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7461 7468
imp 7469 89
imp 7470 89
imp 7454 7471
imp 7472 89
imp 7473 89
imp 386 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 1388
imp 7483 89
imp 7484 89
imp 1662 7485
imp 7486 89
imp 7487 89
imp 7447 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7445 7502
imp 7503 89
imp 7441 7504
imp 7505 89
imp 7506 89
imp 7436 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 1470
imp 7513 89
imp 7514 89
imp 7421 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
+ 945 1232
= 442 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 7423
+ 7524 1
= 7530 51
imp 7531 89
all 7532
imp 7533 89
imp 7534 191
imp 7535 89
imp 7529 7536
imp 7537 89
imp 7538 5758
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 3974
imp 7544 89
imp 7545 89
imp 2103 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 3208 89
all 7555
imp 7556 89
imp 7557 7369
+ 3207 1
= 7559 51
imp 7560 89
all 7561
imp 7562 89
imp 7563 191
imp 7564 89
imp 7558 7565
imp 7566 89
= 414 1032
imp 7568 89
all 7569
imp 7570 89
imp 7571 191
= 1033 112
imp 7573 89
all 7574
imp 7575 89
= 7446 471
imp 7482 1282
imp 7578 89
imp 7579 89
imp 1224 7580
imp 7581 89
imp 7582 89
imp 7577 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7576 7597
imp 7598 89
imp 7572 7599
imp 7600 89
imp 7601 3974
imp 7602 89
imp 7603 89
imp 2103 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7567 7612
imp 7554 7613
+ 1046 1197
= 442 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 7525
+ 7615 1
= 7621 51
imp 7622 89
all 7623
imp 7624 89
imp 7625 191
imp 7626 89
imp 7620 7627
imp 7628 89
imp 7629 5862
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 2599
imp 7635 89
imp 7636 89
imp 1924 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
= 414 1232
imp 7646 89
all 7647
imp 7648 89
imp 7649 191
= 5692 112
imp 7651 89
all 7652
imp 7653 89
= 5697 471
imp 5733 1282
imp 7656 89
imp 7657 89
imp 1224 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7654 7675
imp 7676 89
imp 7650 7677
imp 7678 89
imp 7679 2599
imp 7680 89
imp 7681 89
imp 1924 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 3218 7690
imp 7645 7691
all 7692
imp 4177 89
all 7694
imp 7695 89
+ 508 17
= 442 7697
imp 7696 7698
+ 2481 1
= 7700 51
imp 7701 89
all 7702
imp 7703 89
imp 7704 191
imp 7705 89
imp 7699 7706
imp 7707 89
imp 7708 2655
imp 4150 7709
all 7710
all 7711
spec 2660 127 4166
spec 7712 275 7713
spec 7693 17 7714
spec 7614 1769 7715
mp 7523 7716 4166
imp 7369 7567
= 8 3207
= 25 3202
imp 7720 89
all 7721
imp 7722 89
imp 7723 7719
= 3210 17
imp 7725 89
all 7726
imp 7727 89
imp 7728 191
imp 7729 89
imp 7724 7730
imp 7731 89
imp 7719 7732
all 7733
spec 3149 7374 4166
spec 7734 51 7735
spec 7718 1769 7736
+ 51 1992
= 7738 1
+ 112 127
+ 51 7740
= 1 7368
= 7368 1
+ 127 7347
+ 254 5420
= 7745 1
= 7738 442
spec 5445 112 5446
refl 7373
law 7749
subst 7747 1769 7740 7748 7750
spec 5364 112 5370
subst 7746 7373 7741 7751 7752
= 7368 2476
refl 7374
law 7755
subst 7754 275 7347 7366 7756
subst 7743 7744 7741 7753 7757
subst 7742 7374 7741 7758 7756
subst 7739 7741 7374 7759 7751
mp 7375 7737 7760
mp 7386 7717 7761
subst 7345 275 2791 7367 7762
subst 7262 1769 6646 7265 7763
mp 6901 7220 7764
imp 2444 2599
imp 7766 89
imp 7767 89
imp 1259 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 3972 1470
imp 7777 89
imp 7778 89
imp 1382 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 414 508
imp 7788 89
all 7789
imp 7790 89
imp 7791 191
= 2384 112
imp 7793 89
all 7794
imp 7795 89
= 2389 471
imp 1224 6997
imp 7798 89
imp 7799 89
imp 7797 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7796 7814
imp 7815 89
imp 7792 7816
imp 7817 89
imp 7818 1470
imp 7819 89
imp 7820 89
imp 1382 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 2470 7829
imp 7787 7830
= 414 912
imp 7832 89
all 7833
imp 7834 89
imp 7835 191
= 3902 112
imp 7837 89
all 7838
imp 7839 89
= 3907 471
imp 1224 7179
imp 7842 89
imp 7843 89
imp 7841 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7840 7858
imp 7859 89
imp 7836 7860
imp 7861 89
imp 7862 2599
imp 7863 89
imp 7864 89
imp 1575 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 2557 7873
imp 4103 7874
all 7875
spec 7712 112 7713
spec 7876 5 7877
spec 7831 1 7878
mp 7776 7879 4166
imp 2265 2470
= 8 2456
= 25 2367
imp 7883 89
all 7884
imp 7885 89
imp 7886 7882
= 2549 17
imp 7888 89
all 7889
imp 7890 89
imp 7891 191
imp 7892 89
imp 7887 7893
imp 7894 89
imp 7882 7895
all 7896
spec 3149 1769 4166
spec 7897 51 7898
spec 7881 1 7899
= 6663 1
subst 6653 1769 6646 7265 6655
subst 7901 6646 1769 7902 7263
mp 2198 7900 7903
mp 2278 7880 7904
mp 6769 7765 7905
subst 3997 6647 6644 6727 7906
mp 6645 4166 7907
intro 7908
gen 7909
mp 6641 6643 7910
intro 7911
dne 7912
mp 3308 4166 7913
intro 7914
= 17 1
= 1 6644
= 64 0
= 1 1769
refl 2202
law 7920
subst 7919 2202 0 4166 7921
spec 49 1 4166
subst 7918 0 2202 7922 7923
refl 3307
law 7925
subst 7917 3307 0 7924 7926
s 2456
+ 7928 1
= 7929 255
imp 7930 89
all 7931
imp 7932 89
imp 7933 191
= 1056 2456
imp 7935 89
all 7936
imp 7937 89
+ 1232 112
= 7939 3315
= 169 6040
imp 7941 89
all 7942
imp 7943 89
imp 7944 410
all 7945
all 7946
s 5510
* 7948 5
s 7949
= 1056 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 254
= 17 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
imp 7963 89
imp 7947 7964
imp 7965 89
imp 7966 89
imp 386 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 5919 1282
imp 7976 89
imp 7977 89
imp 7975 7978
imp 7979 89
imp 7980 89
imp 7940 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7938 7995
imp 7996 89
imp 7934 7997
imp 7998 89
imp 7999 2599
imp 8000 89
imp 8001 89
imp 3201 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
s 1769
+ 8011 1
= 8012 275
imp 8013 89
all 8014
imp 8015 89
s 1992
+ 8017 1
= 8018 252
imp 8019 89
all 8020
imp 8021 89
s 2367
+ 8023 1
= 8024 472
imp 8025 89
all 8026
imp 8027 89
imp 8028 191
= 3072 2367
imp 8030 89
all 8031
imp 8032 89
= 3228 4000
+ 1048 1086
= 169 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 410
all 8040
all 8041
s 5545
* 8043 5
s 8044
= 1056 8045
imp 8046 89
all 8047
imp 8048 89
* 1 8045
+ 8050 254
= 17 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8049 8056
imp 8057 89
imp 8058 89
imp 8042 8059
imp 8060 89
imp 8061 89
imp 386 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 3265 1282
imp 8071 89
imp 8072 89
imp 8070 8073
imp 8074 89
imp 8075 89
imp 8034 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8033 8090
imp 8091 89
imp 8029 8092
imp 8093 89
imp 8094 1752
imp 8095 89
imp 8096 89
imp 7421 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 191
imp 8022 8106
= 7929 17
imp 8108 89
all 8109
imp 8110 89
= 7267 127
imp 8112 89
all 8113
imp 8114 89
imp 8115 191
= 128 2362
imp 8117 89
all 8118
imp 8119 89
= 1515 4290
imp 7313 1578
imp 8122 89
imp 8123 89
imp 8121 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8120 8138
imp 8139 89
imp 8116 8140
imp 8141 89
imp 8142 1752
imp 8143 89
imp 8144 89
imp 1505 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 191
imp 8111 8154
all 8155
spec 3165 2202 4166
spec 8156 168 8157
spec 8107 5 8158
= 7 252
imp 8160 89
all 8161
imp 8162 89
spec 446 17 4166
subst 8163 0 2202 7922 8164
mp 8016 8159 8165
= 442 7374
imp 8167 89
all 8168
imp 8169 89
+ 51 2202
+ 112 168
= 8171 8172
imp 8170 8173
+ 7374 1
= 8175 51
imp 8176 89
all 8177
imp 8178 89
imp 8179 6637
imp 8180 89
imp 8174 8181
imp 8182 89
imp 7372 8167
imp 7381 191
imp 8185 89
imp 8184 8186
imp 8187 89
= 414 472
imp 8189 89
all 8190
imp 8191 89
imp 8192 191
= 3072 112
imp 8194 89
all 8195
imp 8196 89
= 3228 471
imp 1224 8073
imp 8199 89
imp 8200 89
imp 8198 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8197 8215
imp 8216 89
imp 8193 8217
imp 8218 89
imp 8219 1470
imp 8220 89
imp 8221 89
imp 7421 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8188 8230
imp 7523 8231
imp 7543 2599
imp 8233 89
imp 8234 89
imp 2103 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 7601 2599
imp 8244 89
imp 8245 89
imp 2103 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 7567 8254
imp 8243 8255
all 8256
+ 1046 471
= 442 8258
imp 8259 89
all 8260
imp 8261 89
+ 945 254
= 442 8263
imp 8262 8264
+ 8258 1
= 8266 51
imp 8267 89
all 8268
imp 8269 89
imp 8270 191
imp 8271 89
imp 8265 8272
imp 8273 89
imp 8274 2592
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 2599
imp 8280 89
imp 8281 89
imp 1818 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
= 442 1515
imp 8291 89
all 8292
imp 8293 89
+ 471 17
= 442 8295
imp 8294 8296
+ 1515 1
= 8298 51
imp 8299 89
all 8300
imp 8301 89
imp 8302 191
imp 8303 89
imp 8297 8304
imp 8305 89
imp 8306 2655
imp 8290 8307
all 8308
all 8309
spec 2660 112 4166
spec 8310 168 8311
spec 8257 5 8312
spec 8232 2202 8313
mp 3306 8314 4166
imp 8167 8188
= 8 7368
= 25 3207
imp 8318 89
all 8319
imp 8320 89
imp 8321 8317
= 7559 17
imp 8323 89
all 8324
imp 8325 89
imp 8326 191
imp 8327 89
imp 8322 8328
imp 8329 89
imp 8317 8330
all 8331
spec 3149 8172 4166
spec 8332 51 8333
spec 8316 2202 8334
= 7373 1
+ 17 112
+ 51 8337
= 1 7374
= 7374 1
+ 51 17
+ 112 8341
= 7744 1
= 7373 442
spec 7350 17 7351
refl 8171
law 8346
subst 8344 2202 8337 8345 8347
+ 127 442
+ 51 128
= 8349 8350
+ 254 8
+ 5 2476
= 8352 8353
all 8354
spec 34 112 4166
spec 8355 51 8356
spec 8351 17 8357
subst 8343 8171 8338 8348 8358
= 7374 128
= 275 1
+ 1 112
= 113 8362
spec 15 17 4166
spec 8363 51 8364
= 1 2791
= 2791 1
+ 17 0
s 8368
= 7357 193
add0 17
law 8371
refl 8369
law 8373
subst 8370 8368 17 8372 8374
addS 17 0
law 8376
subst 8367 8369 168 8375 8377
refl 2905
law 8379
subst 8366 2905 168 8378 8380
subst 8361 2905 8341 8365 8381
refl 8172
law 8383
subst 8360 168 8341 8382 8384
subst 8340 8342 8338 8359 8385
subst 8339 8172 8338 8386 8384
subst 8336 8338 8172 8387 8348
mp 8173 8335 8388
mp 8183 8315 8389
mp 8010 8166 8390
subst 7916 0 3307 7927 8391
mp 3308 4166 8392
intro 8393
mp 6638 7915 8394
intro 8395
dne 8396
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 3314 6636 8403
intro 8404
imp 542 89
all 8406
spec 1027 5 4166
* 1 0
mul0 1
law 8410
imp 1315 1767
imp 1382 1824
imp 8413 89
imp 8414 89
imp 1358 8415
imp 8416 89
imp 8417 89
imp 1323 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 1321 8432
imp 8433 89
imp 8412 8434
imp 8435 89
imp 3127 2599
imp 8437 89
imp 8438 89
imp 1818 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
= 5692 508
imp 8448 89
all 8449
imp 8450 89
imp 8451 191
= 2384 912
imp 8453 89
all 8454
imp 8455 89
= 2389 1189
= 1056 3917
imp 8458 89
all 8459
imp 8460 89
+ 3922 254
= 17 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8461 8467
imp 8468 89
imp 8469 89
imp 3915 8470
imp 8471 89
imp 8472 89
imp 386 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 6997
imp 8482 89
imp 8483 89
imp 8457 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8456 8498
imp 8499 89
imp 8452 8500
imp 8501 89
imp 8502 3974
imp 8503 89
imp 8504 89
imp 1382 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 3127 2598
imp 1818 8514
imp 8513 8515
all 8516
= 5795 912
imp 8518 89
all 8519
imp 8520 89
imp 8521 191
= 3902 945
imp 8523 89
all 8524
imp 8525 89
= 3907 1094
= 1056 4037
imp 8528 89
all 8529
imp 8530 89
+ 4042 254
= 17 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8531 8537
imp 8538 89
imp 8539 89
imp 4034 8540
imp 8541 89
imp 8542 89
imp 386 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 7179
imp 8552 89
imp 8553 89
imp 8527 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8526 8568
imp 8569 89
imp 8522 8570
imp 8571 89
imp 8572 1470
imp 8573 89
imp 8574 89
imp 1575 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 1468 1600
imp 1259 8584
imp 8583 8585
all 8586
all 8587
= 5940 471
imp 8589 89
all 8590
imp 8591 89
imp 8592 191
= 1040 1046
imp 8594 89
all 8595
imp 8596 89
= 1045 1057
= 1056 5582
imp 8599 89
all 8600
imp 8601 89
+ 5587 254
= 17 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8602 8608
imp 8609 89
imp 8610 89
imp 5579 8611
imp 8612 89
imp 8613 89
imp 386 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 1447
imp 8623 89
imp 8624 89
imp 8598 8625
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
imp 8636 89
all 8637
imp 8638 89
imp 8597 8639
imp 8640 89
imp 8593 8641
imp 8642 89
imp 8643 1470
imp 8644 89
imp 8645 89
imp 1259 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
= 5692 127
imp 8655 89
all 8656
imp 8657 89
imp 8658 191
= 128 912
imp 8660 89
all 8661
imp 8662 89
= 1515 1189
imp 8481 1578
imp 8665 89
imp 8666 89
imp 8664 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8663 8681
imp 8682 89
imp 8659 8683
imp 8684 89
imp 8685 1600
imp 1505 8686
imp 8654 8687
all 8688
all 8689
all 8690
spec 1607 112 4166
spec 8691 17 8692
spec 8588 5 8693
spec 8517 1 8694
spec 1603 0 8695
mp 8447 8696 4166
mp 542 8697 4166
= 1056 5
imp 8699 89
all 8700
imp 8701 89
imp 8702 1767
= 8 254
imp 8704 89
all 8705
imp 8706 89
= 1769 912
imp 1551 1827
imp 8709 89
imp 8710 89
imp 8708 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8707 8725
imp 8726 89
imp 8703 8727
imp 8728 89
imp 8702 8729
spec 1850 112 4166
spec 8730 17 8731
mp 1315 8732 4166
mp 8436 8698 8733
subst 7916 8409 0 8411 8734
mp 1316 4166 8735
intro 8736
gen 8737
mp 8407 8408 8738
intro 8739
dne 8740
intro 8741
intro 8742
gen 8743
gen 8744
gen 8745
mp 3166 8405 8746
intro 8747
imp 2258 89
all 8749
= 25 254
imp 8751 89
all 8752
imp 8753 89
imp 8754 683
= 2476 17
imp 8756 89
all 8757
imp 8758 89
imp 8759 191
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
spec 243 17 4166
spec 8766 5 8767
imp 1514 1318
= 2476 127
imp 8770 89
all 8771
imp 8772 89
imp 8773 191
imp 8774 89
imp 8769 8775
imp 8776 89
= 25 18
= 13 42
= 5 17
imp 8779 8780
spec 46 1 4166
spec 45 5 8782
spec 8781 17 8783
= 135 1
= 1 2202
refl 18
law 8787
subst 8786 18 112 4166 8788
mp 2254 4166 4166
intro 8790
intro 8791
mp 2257 4166 8792
intro 8793
dne 8794
spec 1319 5 4166
mp 2248 8796 4166
intro 8797
mp 1321 8795 8798
subst 8785 112 18 8789 8799
mp 8778 8784 8800
subst 8777 1 5 8801 4166
mp 2253 4166 8802
intro 8803
gen 8804
mp 8750 8768 8805
intro 8806
dne 8807
intro 8808
gen 8809
gen 8810
gen 8811
mp 3150 8748 8812
intro 8813
imp 1156 89
all 8815
spec 1027 17 4166
* 2788 5
= 17 8818
imp 3127 89
all 8820
= 1033 17
imp 8822 89
all 8823
imp 8824 89
imp 8825 191
= 25 508
imp 8827 89
all 8828
imp 8829 89
= 1187 1046
imp 1085 1285
imp 8832 89
imp 8833 89
imp 8831 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8830 8848
imp 8849 89
imp 8826 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
spec 2196 127 4166
spec 8855 112 8856
* 2951 17
= 112 8858
+ 2921 1
= 8860 2802
imp 8861 89
all 8862
imp 8863 89
imp 8864 191
= 6812 2804
imp 8866 89
all 8867
imp 8868 89
= 6817 2814
= 1056 6924
imp 8871 89
all 8872
imp 8873 89
+ 6929 254
= 17 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
imp 8882 89
imp 6921 8883
imp 8884 89
imp 8885 89
imp 386 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 6869
imp 8895 89
imp 8896 89
imp 8870 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8869 8911
imp 8912 89
imp 8865 8913
imp 8914 89
imp 8915 89
all 8916
+ 6777 1
= 8918 17
imp 8919 89
all 8920
imp 8921 89
imp 8922 191
= 25 2962
imp 8924 89
all 8925
imp 8926 89
= 1187 2843
= 1056 7106
imp 8929 89
all 8930
imp 8931 89
+ 7111 254
= 17 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
imp 8940 89
imp 7103 8941
imp 8942 89
imp 8943 89
imp 386 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 1285
imp 8953 89
imp 8954 89
imp 8928 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8927 8969
imp 8970 89
imp 8923 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
spec 2196 2951 4166
spec 8976 2788 8977
* 2802 112
= 127 8979
= 254 1
* 255 17
* 8982 1
* 472 112
* 8984 5
= 8985 1
* 1 255
* 17 8987
* 5 472
* 112 8989
= 8990 1
* 5 2802
* 17 8992
* 2804 127
= 1 8994
* 2804 1
* 17 2804
* 112 8997
= 8996 8998
imp 1037 1316
imp 1085 2570
imp 9001 89
imp 9002 89
imp 1047 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 1044 9017
imp 9018 89
imp 9000 9019
imp 9020 89
imp 8572 3974
imp 9022 89
imp 9023 89
imp 1575 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
= 5940 945
imp 9033 89
all 9034
imp 9035 89
imp 9036 191
= 4020 1046
imp 9038 89
all 9039
imp 9040 89
= 4025 1057
imp 4062 1282
imp 9043 89
imp 9044 89
imp 8622 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9041 9062
imp 9063 89
imp 9037 9064
imp 9065 89
imp 9066 5869
imp 9067 89
imp 9068 89
imp 2506 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
= 3072 1199
imp 9078 89
all 9079
imp 9080 89
+ 1204 471
= 17 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 89
imp 1196 9090
imp 9091 89
imp 9092 89
imp 386 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
= 127 615
imp 8502 9102
imp 9101 9103
imp 9077 9104
+ 1524 1
= 9106 1046
imp 9107 89
all 9108
imp 9109 89
imp 9110 191
= 5566 1189
imp 9112 89
all 9113
imp 9114 89
= 5571 1086
= 169 4734
imp 9117 89
all 9118
imp 9119 89
imp 9120 410
all 9121
all 9122
* 5802 5
s 9124
= 1056 9125
imp 9126 89
all 9127
imp 9128 89
* 1 9125
+ 9130 254
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9129 9136
imp 9137 89
imp 9138 89
imp 9123 9139
imp 9140 89
imp 9141 89
imp 386 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 5607 1282
imp 9151 89
imp 9152 89
imp 9150 9153
imp 9154 89
imp 9155 89
imp 9116 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9115 9170
imp 9171 89
imp 9111 9172
imp 9173 89
= 508 59
imp 9175 89
imp 9174 9176
imp 9177 89
imp 9178 89
imp 1122 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 8572 3973
imp 1575 9188
imp 9187 9189
all 9190
+ 1095 1
= 9192 1189
imp 9193 89
all 9194
imp 9195 89
imp 9196 191
+ 1189 1
= 9198 1094
imp 9199 89
all 9200
imp 9201 89
+ 1086 112
= 9203 1048
= 169 5019
imp 9205 89
all 9206
imp 9207 89
imp 9208 410
all 9209
all 9210
* 5947 5
s 9212
= 1056 9213
imp 9214 89
all 9215
imp 9216 89
* 1 9213
+ 9218 254
= 17 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9217 9224
imp 9225 89
imp 9226 89
imp 9211 9227
imp 9228 89
imp 9229 89
imp 386 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
= 253 9125
imp 9239 89
all 9240
imp 9241 89
+ 9130 127
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
imp 9123 9251
imp 9252 89
imp 9253 89
imp 386 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 1282
imp 9263 89
imp 9264 89
imp 9238 9265
imp 9266 89
imp 9267 89
imp 9204 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9202 9282
imp 9283 89
imp 9197 9284
imp 9285 89
imp 9286 1470
imp 9287 89
imp 9288 89
imp 2414 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9066 1600
imp 2506 9298
imp 9297 9299
all 9300
all 9301
+ 1058 1
= 9303 471
imp 9304 89
all 9305
imp 9306 89
imp 9307 191
= 1040 1057
imp 9309 89
all 9310
imp 9311 89
= 1045 3417
v n21
= 169 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 410
all 9319
all 9320
s 4734
* 9322 5
s 9323
= 1056 9324
imp 9325 89
all 9326
imp 9327 89
* 1 9324
+ 9329 254
= 17 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9328 9335
imp 9336 89
imp 9337 89
imp 9321 9338
imp 9339 89
imp 9340 89
imp 386 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 1447
imp 9350 89
imp 9351 89
imp 9313 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9312 9366
imp 9367 89
imp 9308 9368
imp 9369 89
imp 9370 1470
imp 9371 89
imp 9372 89
imp 1259 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
= 9106 127
imp 9382 89
all 9383
imp 9384 89
imp 9385 191
= 128 1189
imp 9387 89
all 9388
imp 9389 89
= 1515 1086
imp 9150 1578
imp 9392 89
imp 9393 89
imp 9391 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9390 9408
imp 9409 89
imp 9386 9410
imp 9411 89
imp 9412 1600
imp 1505 9413
imp 9381 9414
all 9415
all 9416
all 9417
spec 1607 471 4166
spec 9418 254 9419
spec 9302 112 9420
spec 9191 17 9421
spec 9105 5 9422
mp 9032 9423 4166
mp 1794 9424 4166
mp 9021 9425 4166
subst 5669 112 69 9426 6121
* 2804 671
= 9428 1
* 5 6141
+ 6672 9430
= 1 8998
= 8998 1
+ 5 6241
* 17 9434
+ 17 6243
* 112 9436
= 9437 1
* 17 6241
+ 69 9439
* 112 6243
+ 671 9441
= 9442 1
+ 6672 9439
* 17 112
+ 9445 9441
+ 9445 1
= 9446 9447
= 9441 1
* 6672 471
* 9445 1
* 17 615
= 9451 9452
spec 6193 17 6194
spec 9453 471 9454
* 69 471
* 671 508
= 9457 6234
* 1 112
= 615 9459
spec 66 17 4166
spec 9460 5 9461
refl 9456
law 9463
subst 9458 69 6672 9462 9464
= 1 9457
* 671 1
* 112 70
= 9467 9468
* 6305 1
* 127 59
= 9470 9471
all 9472
spec 86 17 4166
spec 9473 5 9474
spec 9469 471 9475
subst 9466 9456 9439 9476 9464
subst 9449 9456 9450 9465 9477
subst 9449 9450 9430 9455 9478
refl 9444
law 9480
subst 9448 9439 9430 9479 9481
+ 1 9441
= 9442 9483
refl 9440
law 9485
subst 9484 69 6672 9462 9486
subst 9443 9444 9431 9482 9487
* 112 25
+ 671 615
= 9489 9490
* 127 8
* 127 1
+ 6305 9493
= 9492 9494
all 9495
spec 74 17 4166
spec 9496 5 9497
spec 9491 6241 9498
subst 9438 9440 9431 9488 9499
= 8998 615
= 8997 1
* 5 5360
+ 51 508
* 17 9504
= 9505 1
* 5 51
+ 9507 6241
* 17 51
+ 9509 6243
+ 1 6243
= 9510 9511
spec 53 5 4166
refl 9508
law 9514
subst 9512 9507 5 9513 9515
* 17 442
+ 9509 70
= 9517 9518
* 112 8
+ 148 615
= 9520 9521
all 9522
spec 74 5 4166
spec 9523 51 9524
spec 9519 471 9525
subst 9506 9508 9434 9516 9526
= 8997 70
refl 8992
law 9529
subst 9528 2802 5360 5378 9530
subst 9502 9503 9434 9527 9531
refl 8993
law 9533
subst 9501 8992 9434 9532 9534
subst 9433 9435 9431 9500 9535
subst 9432 8993 9431 9536 9534
* 5360 6672
* 9504 9445
= 9539 1
* 51 6672
* 471 6672
+ 9541 9542
* 51 9445
* 508 9445
+ 9544 9545
= 9546 1
+ 6672 9542
+ 9445 9545
= 9549 9447
= 9545 1
* 5 4522
* 508 112
* 17 9553
= 9554 70
spec 6235 17 6236
refl 9552
law 9557
subst 9555 4522 6141 9556 9558
* 6241 17
spec 6246 17 6247
* 6249 17
* 6251 112
= 9563 9459
refl 9562
law 9565
subst 9564 6249 6241 6254 9566
= 1 9563
spec 6261 17 6268
subst 9568 9562 9542 9569 9566
subst 9551 9562 9560 9567 9570
subst 9551 9560 9552 9561 9571
subst 9551 9552 9430 9559 9572
refl 9548
law 9574
subst 9550 9542 9430 9573 9575
+ 1 9545
= 9546 9577
spec 56 6672 4166
refl 9543
law 9580
subst 9578 9541 6672 9579 9581
subst 9547 9548 9431 9576 9582
* 9504 1
+ 55 6233
= 9584 9585
spec 6683 471 6684
spec 9586 6672 9587
subst 9540 9543 9431 9583 9588
* 5360 69
* 9504 671
= 9591 9584
refl 9590
law 9593
subst 9592 69 6672 9462 9594
* 1 671
= 9428 9596
* 2802 69
refl 9598
law 9599
subst 9597 2802 5360 5378 9600
subst 9429 9590 9538 9595 9601
subst 9429 9538 9431 9589 9602
subst 9429 9431 8993 9537 9603
subst 8999 69 112 9427 9604
refl 8979
law 9606
subst 8995 8979 8993 9605 9607
= 8990 615
= 8989 1
* 1 2951
= 8992 1
* 2802 5
* 2804 17
= 9614 1
= 1 8997
subst 9616 8992 9434 9532 9530
* 5360 5
* 9504 17
= 9619 1
+ 372 6249
+ 6671 6251
= 9622 1
+ 5 6249
+ 17 6251
= 9625 25
refl 9624
law 9627
subst 9626 6249 6241 6254 9628
+ 1 6251
= 9622 9630
refl 9621
law 9632
subst 9631 372 5 6676 9633
subst 9623 9624 9434 9629 9634
spec 9586 5 9587
subst 9620 9621 9434 9635 9636
= 9614 6564
refl 9613
law 9639
subst 9638 2802 5360 5378 9640
subst 9615 9618 9434 9637 9641
subst 9615 9434 8992 9617 9642
= 1 9614
imp 8451 2283
imp 2414 2291
imp 9646 89
imp 9647 89
imp 8481 9648
imp 9649 89
imp 9650 89
imp 8457 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 8456 9665
imp 9666 89
imp 9645 9667
imp 9668 89
= 8918 2804
imp 9670 89
all 9671
imp 9672 89
imp 9673 191
= 6907 2962
imp 9675 89
all 9676
imp 9677 89
= 6912 2843
imp 8952 6952
imp 9680 89
imp 9681 89
imp 9679 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9678 9696
imp 9697 89
imp 9674 9698
imp 9699 89
* 1 2802
= 9614 9701
imp 9700 9702
imp 9669 9703
imp 8521 1316
imp 8551 3945
imp 9706 89
imp 9707 89
imp 8527 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 8526 9722
imp 9723 89
imp 9705 9724
imp 9725 89
+ 2852 1
= 9727 2962
imp 9728 89
all 9729
imp 9730 89
imp 9731 191
= 7065 2851
imp 9733 89
all 9734
imp 9735 89
= 7070 2806
+ 4027 51
= 169 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 410
all 9743
all 9744
s 6914
* 9746 5
s 9747
= 1056 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 254
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
imp 9761 89
imp 9745 9762
imp 9763 89
imp 9764 89
imp 386 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 7134
imp 9774 89
imp 9775 89
imp 9737 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9736 9790
imp 9791 89
imp 9732 9792
imp 9793 89
* 2962 5
* 1 2804
= 9795 9796
imp 9794 9797
imp 9726 9798
all 9799
= 5940 112
imp 9801 89
all 9802
imp 9803 89
imp 9804 1316
= 113 1046
imp 9806 89
all 9807
imp 9808 89
= 1322 1057
imp 8622 1391
imp 9811 89
imp 9812 89
imp 9810 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9809 9827
imp 9828 89
imp 9805 9829
imp 9830 89
+ 2815 1
= 9832 2791
imp 9833 89
all 9834
imp 9835 89
imp 9836 191
= 2797 2814
imp 9838 89
all 9839
imp 9840 89
= 2803 3001
+ 4396 51
= 169 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 410
all 9848
all 9849
s 7096
* 9851 5
s 9852
= 1056 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 254
= 17 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
imp 9866 89
imp 9850 9867
imp 9868 89
imp 9869 89
imp 386 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 2882
imp 9879 89
imp 9880 89
imp 9842 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9841 9895
imp 9896 89
imp 9837 9897
imp 9898 89
* 2851 5
= 9900 2906
imp 9899 9901
imp 9831 9902
all 9903
all 9904
spec 2912 471 4166
spec 9905 254 9906
spec 9800 5 9907
spec 9704 1 9908
mp 9021 9909 4166
mp 8915 9910 4166
subst 9644 9613 9611 9911 9640
subst 9612 9613 8992 9643 9912
+ 1 6310
= 1 8992
* 1 5422
= 9503 1
+ 52 6310
+ 1 6241
= 9508 9919
spec 53 1 4166
refl 9918
law 9922
subst 9920 52 1 9921 9923
* 5 442
+ 9507 59
= 9925 9926
spec 74 1 4166
spec 73 51 9928
spec 9927 254 9929
subst 9917 9918 9914 9924 9930
= 8992 59
+ 1 471
= 1040 9933
spec 15 254 4166
spec 9934 51 9935
refl 9611
law 9937
subst 9932 2951 5422 9936 9938
subst 9612 9916 9914 9931 9939
subst 9915 9611 9914 9940 9938
= 8989 59
= 472 1
= 1 2802
= 2802 1
s 3762
= 9946 193
add0 254
law 9948
refl 5451
law 9950
subst 9947 2662 254 9949 9951
addS 254 0
law 9953
subst 9945 5451 255 9952 9954
refl 2951
law 9956
subst 9944 2951 255 9955 9957
subst 9943 2951 5422 9936 9958
refl 8987
law 9960
subst 9942 255 5422 9959 9961
subst 9610 9916 9914 9931 9962
subst 9610 9914 9611 9941 9963
subst 9610 9611 8992 9913 9964
refl 8988
law 9966
subst 9609 8987 8992 9965 9967
subst 8991 8993 8979 9608 9968
* 1 6298
+ 6564 9970
= 1 8990
* 17 9914
* 112 9434
= 9974 1
* 17 6310
+ 70 9976
* 112 6241
+ 148 9978
= 9979 1
+ 6564 9976
* 5 112
+ 9982 9978
+ 9982 1
= 9983 9984
= 9978 1
* 6564 254
* 9982 1
* 5 615
= 9988 9989
spec 86 1 4166
spec 85 17 9991
spec 9990 254 9992
* 70 254
* 148 471
= 9995 6200
spec 9460 1 9461
refl 9994
law 9998
subst 9996 70 6564 9997 9999
= 1 9995
spec 9473 1 9474
spec 6192 254 10002
subst 10001 9994 9976 10003 9999
subst 9986 9994 9987 10000 10004
subst 9986 9987 9970 9993 10005
refl 9981
law 10007
subst 9985 9976 9970 10006 10008
+ 1 9978
= 9979 10010
refl 9977
law 10012
subst 10011 70 6564 9997 10013
subst 9980 9981 9971 10009 10014
spec 9496 1 9497
spec 9522 6310 10016
subst 9975 9977 9971 10015 10017
subst 9609 8987 9914 9963 9967
subst 8991 9973 9971 10018 10019
subst 9972 8988 9971 10020 9967
+ 17 6298
* 10022 1
* 112 471
+ 112 10024
* 10025 5
= 10026 1
+ 70 6299
* 10024 5
+ 148 10029
= 10030 1
+ 6564 6299
+ 9982 10029
= 10033 9984
= 10029 1
* 112 6249
= 10036 615
spec 6349 1 6350
refl 6301
law 10039
subst 10037 6300 6310 10038 10040
* 10024 1
* 112 5665
= 10042 10043
spec 9473 254 9474
spec 10044 1 10045
subst 10035 6301 9976 10041 10046
subst 10035 9976 9970 10006 10047
refl 10032
law 10049
subst 10034 6299 9970 10048 10050
+ 1 10029
= 10030 10052
refl 10028
law 10054
subst 10053 70 6564 9997 10055
subst 10031 10032 9971 10051 10056
* 10025 1
+ 615 10042
= 10058 10059
+ 127 5
* 10061 1
+ 9493 59
= 10062 10063
all 10064
spec 80 17 4166
spec 10065 6298 10066
spec 10060 1 10067
subst 10027 10028 9971 10057 10068
= 8985 64
= 8984 1
* 5422 17
* 5360 112
= 10073 1
+ 6671 6307
* 51 112
* 471 112
+ 10076 10077
= 10078 1
+ 17 6307
+ 112 10077
= 10081 113
spec 6349 17 6350
refl 10080
law 10084
subst 10082 6307 6298 10083 10085
+ 1 10077
= 10078 10087
spec 56 17 4166
refl 10075
law 10090
subst 10088 6671 17 10089 10091
subst 10079 10080 10022 10086 10092
* 5360 1
+ 55 5665
= 10094 10095
spec 6683 254 6684
spec 10096 17 10097
subst 10074 10075 10022 10093 10098
= 8984 9459
refl 8982
law 10101
subst 10100 255 5422 9959 10102
subst 10071 10072 10022 10099 10103
refl 8983
law 10105
subst 10070 8982 10022 10104 10106
subst 8986 10023 9971 10069 10107
subst 8986 9971 8988 10021 10108
subst 8986 8988 8979 9969 10109
* 1232 254
s 10111
+ 10112 1
= 10113 6779
imp 10114 89
all 10115
imp 10116 89
+ 6784 10111
= 17 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
imp 10125 89
imp 6776 10126
imp 10127 89
imp 10128 89
imp 386 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 9794 5869
imp 10138 89
imp 10139 89
imp 7057 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
= 9832 2851
imp 10149 89
all 10150
imp 10151 89
imp 10152 191
+ 2851 1
= 10154 2814
imp 10155 89
all 10156
imp 10157 89
+ 2806 112
= 10159 3001
= 253 9748
imp 10161 89
all 10162
imp 10163 89
+ 9753 127
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 89
imp 9745 10173
imp 10174 89
imp 10175 89
imp 386 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 1282
imp 10185 89
imp 10186 89
imp 9878 10187
imp 10188 89
imp 10189 89
imp 10160 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10158 10204
imp 10205 89
imp 10153 10206
imp 10207 89
imp 10208 9176
imp 10209 89
imp 10210 89
imp 3036 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
* 1197 471
s 10220
+ 10221 1
= 10222 2854
imp 10223 89
all 10224
imp 10225 89
+ 2859 10220
= 17 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10226 10232
imp 10233 89
imp 10234 89
imp 2850 10235
imp 10236 89
imp 10237 89
imp 386 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
* 8984 1
= 254 10247
imp 9700 10248
imp 10246 10249
imp 10219 10250
+ 3009 1
= 10252 2814
imp 10253 89
all 10254
imp 10255 89
imp 10256 191
+ 2814 1
= 10258 2843
imp 10259 89
all 10260
imp 10261 89
+ 3001 112
= 10263 2965
+ 4734 51
= 169 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 410
all 10270
all 10271
s 9738
* 10273 5
s 10274
= 1056 10275
imp 10276 89
all 10277
imp 10278 89
* 1 10275
+ 10280 254
= 17 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10279 10286
imp 10287 89
imp 10288 89
imp 10272 10289
imp 10290 89
imp 10291 89
imp 386 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
= 253 9853
imp 10301 89
all 10302
imp 10303 89
+ 9858 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10304 10310
imp 10311 89
imp 10312 89
imp 9850 10313
imp 10314 89
imp 10315 89
imp 386 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 1282
imp 10325 89
imp 10326 89
imp 10300 10327
imp 10328 89
imp 10329 89
imp 10264 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10262 10344
imp 10345 89
imp 10257 10346
imp 10347 89
= 912 59
imp 10349 89
imp 10348 10350
imp 10351 89
imp 10352 89
imp 6866 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 9794 5868
imp 7057 10362
imp 10361 10363
all 10364
+ 2973 1
= 10366 2843
imp 10367 89
all 10368
imp 10369 89
imp 10370 191
+ 2843 1
= 10372 2806
imp 10373 89
all 10374
imp 10375 89
+ 2965 112
= 10377 6914
+ 5019 51
= 169 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 410
all 10384
all 10385
s 9843
* 10387 5
s 10388
= 1056 10389
imp 10390 89
all 10391
imp 10392 89
* 1 10389
+ 10394 254
= 17 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10393 10400
imp 10401 89
imp 10402 89
imp 10386 10403
imp 10404 89
imp 10405 89
imp 386 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
= 253 10275
imp 10415 89
all 10416
imp 10417 89
+ 10280 127
= 17 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
imp 10426 89
imp 10272 10427
imp 10428 89
imp 10429 89
imp 386 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 1282
imp 10439 89
imp 10440 89
imp 10414 10441
imp 10442 89
imp 10443 89
imp 10378 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10376 10458
imp 10459 89
imp 10371 10460
imp 10461 89
imp 10462 1470
imp 10463 89
imp 10464 89
imp 6949 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10208 1600
imp 3036 10474
imp 10473 10475
all 10476
all 10477
+ 6922 1
= 10479 471
imp 10480 89
all 10481
imp 10482 89
imp 10483 191
= 1040 3001
imp 10485 89
all 10486
imp 10487 89
= 1045 7096
+ 9314 51
= 169 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 410
all 10495
all 10496
s 10265
* 10498 5
s 10499
= 1056 10500
imp 10501 89
all 10502
imp 10503 89
* 1 10500
+ 10505 254
= 17 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10504 10511
imp 10512 89
imp 10513 89
imp 10497 10514
imp 10515 89
imp 10516 89
imp 386 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 1447
imp 10526 89
imp 10527 89
imp 10489 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10488 10542
imp 10543 89
imp 10484 10544
imp 10545 89
imp 10546 1470
imp 10547 89
imp 10548 89
imp 1259 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
= 10252 127
imp 10558 89
all 10559
imp 10560 89
imp 10561 191
= 128 2843
imp 10563 89
all 10564
imp 10565 89
= 1515 2965
imp 10300 1578
imp 10568 89
imp 10569 89
imp 10567 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10566 10584
imp 10585 89
imp 10562 10586
imp 10587 89
imp 10588 1600
imp 1505 10589
imp 10557 10590
all 10591
all 10592
all 10593
spec 1607 2802 4166
spec 10594 2951 10595
spec 10478 127 10596
spec 10365 8982 10597
spec 10251 1 10598
mp 10148 10599 4166
imp 810 410
all 10601
all 10602
s 2779
= 10222 10604
imp 10605 89
all 10606
imp 10607 89
* 1 10604
+ 10609 10220
= 17 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10608 10615
imp 10616 89
imp 10617 89
imp 10603 10618
imp 10619 89
imp 10620 89
imp 386 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
subst 9944 2951 5422 9936 9957
subst 9943 5422 2951 10630 9959
= 414 1199
imp 10632 89
all 10633
imp 10634 89
+ 1204 112
= 17 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10635 10641
imp 10642 89
imp 10643 89
imp 1196 10644
imp 10645 89
imp 10646 89
imp 386 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
* 1197 112
s 10656
+ 10657 1
= 10658 2078
imp 10659 89
all 10660
imp 10661 89
+ 2083 10656
= 17 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10670 89
imp 2075 10671
imp 10672 89
imp 10673 89
imp 386 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10655 10682
spec 1023 254 4166
spec 10683 17 10684
mp 1794 10685 4166
subst 10629 255 2951 10631 10686
mp 10137 10600 10687
mp 8915 10688 4166
subst 8981 8983 8979 10110 10689
mp 8980 4166 10690
intro 10691
gen 10692
mp 8917 8978 10693
intro 10694
dne 10695
mp 8859 4166 10696
intro 10697
gen 10698
mp 8821 8857 10699
intro 10700
dne 10701
mp 8819 4166 10702
intro 10703
gen 10704
mp 8816 8817 10705
intro 10706
dne 10707
intro 10708
intro 10709
gen 10710
gen 10711
gen 10712
gen 10713
mp 3146 8814 10714
intro 10715
* 2788 17
= 10717 1
* 252 17
= 10719 1
* 5 275
= 10721 1
+ 1 6564
* 5 2791
= 1 10724
= 10724 1
* 1 8341
* 5 7347
= 10728 1
+ 52 6564
+ 9507 9982
+ 1 9982
= 10731 10732
refl 10730
law 10734
subst 10733 52 1 9921 10735
spec 9927 17 9929
subst 10729 10730 10723 10736 10737
= 10724 59
refl 2906
law 10740
subst 10739 2905 8341 8365 10741
subst 10726 10727 10723 10738 10742
subst 10725 2906 10723 10743 10741
= 10721 59
refl 2780
law 10746
subst 10745 168 8341 8382 10747
subst 10722 10727 10723 10738 10748
subst 10722 10723 2906 10744 10749
imp 1509 2283
imp 1551 2294
imp 10752 89
imp 10753 89
imp 1516 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 1514 10768
imp 10769 89
imp 10751 10770
imp 10771 89
imp 1954 191
imp 1991 1927
imp 10774 89
imp 10775 89
imp 1956 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 259 10790
imp 10791 89
imp 10773 10792
imp 10793 89
* 1 275
= 10719 10795
imp 10794 10796
imp 10772 10797
imp 3076 1316
imp 3106 2509
imp 10800 89
imp 10801 89
imp 3082 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 3081 10816
imp 10817 89
imp 10799 10818
imp 10819 89
s 472
+ 10821 1
= 10822 255
imp 10823 89
all 10824
imp 10825 89
imp 10826 191
= 1056 472
imp 10828 89
all 10829
imp 10830 89
= 7939 1197
= 1056 3240
imp 10833 89
all 10834
imp 10835 89
+ 3245 254
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
imp 10844 89
imp 3237 10845
imp 10846 89
imp 10847 89
imp 386 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 7978
imp 10857 89
imp 10858 89
imp 10832 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10831 10873
imp 10874 89
imp 10827 10875
imp 10876 89
* 1 252
= 516 10878
imp 10877 10879
imp 10820 10880
all 10881
imp 7576 1316
= 113 508
imp 10884 89
all 10885
imp 10886 89
= 1322 1046
imp 1085 1391
imp 10889 89
imp 10890 89
imp 10888 10891
imp 10892 89
imp 10893 89
all 10894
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
imp 10887 10905
imp 10906 89
imp 10883 10907
imp 10908 89
+ 3174 1
= 10910 275
imp 10911 89
all 10912
imp 10913 89
imp 10914 191
= 2067 1331
= 1056 7457
imp 10917 89
all 10918
imp 10919 89
+ 7462 254
= 17 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
imp 10928 89
imp 7454 10929
imp 10930 89
imp 10931 89
imp 386 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 2106
imp 10941 89
imp 10942 89
imp 10916 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 7571 10957
imp 10958 89
imp 10915 10959
imp 10960 89
= 1130 2780
imp 10961 10962
imp 10909 10963
all 10964
all 10965
spec 2786 112 4166
spec 10966 17 10967
spec 10882 5 10968
spec 10798 1 10969
mp 1412 10970 4166
= 1950 5
imp 10972 89
all 10973
imp 10974 89
imp 10975 1316
= 8 255
imp 10977 89
all 10978
imp 10979 89
= 1769 1232
imp 1818 1388
imp 10982 89
imp 10983 89
imp 1991 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 10980 11001
imp 11002 89
imp 10976 11003
imp 11004 89
= 1 275
refl 168
law 11007
subst 11006 168 8341 8382 11008
subst 8367 8341 168 11009 8365
= 7 2788
imp 11011 89
all 11012
imp 11013 89
imp 11014 1316
+ 2788 1
= 11016 5
imp 11017 89
all 11018
imp 11019 89
+ 2804 112
= 11021 127
imp 7057 1388
imp 11023 89
imp 11024 89
imp 1662 11025
imp 11026 89
imp 11027 89
imp 11022 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11020 11042
imp 11043 89
imp 11015 11044
imp 11045 89
= 1 252
refl 275
law 11048
subst 11047 275 7347 7366 11049
subst 7356 7347 275 11050 7352
subst 11046 2791 275 11051 4166
subst 11005 2905 168 11010 11052
mp 2778 10971 11053
subst 10720 2780 2906 10750 11054
+ 5 9982
= 1 10719
* 7347 5
* 5420 17
= 11059 1
+ 372 148
+ 6671 146
= 11062 1
+ 5 148
+ 17 146
= 11065 25
* 1 127
= 9493 11067
spec 66 112 4166
spec 11068 5 11069
refl 11064
law 11071
subst 11066 148 9982 11070 11072
+ 1 146
= 11062 11074
refl 11061
law 11076
subst 11075 372 5 6676 11077
subst 11063 11064 11056 11073 11078
* 5420 1
+ 55 9493
= 11080 11081
spec 6683 112 6684
spec 11082 5 11083
subst 11060 11061 11056 11079 11084
= 10719 6564
refl 2779
law 11087
subst 11086 275 7347 7366 11088
subst 10720 11058 11056 11085 11089
subst 11057 2779 11056 11090 11088
= 10717 6564
refl 2904
law 11093
subst 11092 2791 7347 7352 11094
subst 10718 11058 11056 11085 11095
subst 10718 11056 2779 11091 11096
subst 10718 2779 2906 11055 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
gen 11103
mp 2913 10716 11104
intro 11105
imp 1315 89
imp 8702 89
imp 11108 8707
spec 585 112 4166
spec 11109 17 11110
mp 11107 11111 4166
= 10719 10721
= 414 1234
imp 11114 89
all 11115
imp 11116 89
+ 1239 112
= 17 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11117 11123
imp 11124 89
imp 11125 89
imp 1231 11126
imp 11127 89
imp 11128 89
imp 386 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
spec 1027 127 4166
* 255 112
* 17 252
= 11141 11142
* 472 127
* 112 255
= 11144 11145
* 1032 254
* 127 472
= 11147 11148
= 69 193
imp 11150 89
all 11151
= 59 0
imp 11153 89
spec 198 59 4166
= 0 59
= 0 1
imp 11157 89
imp 606 11158
spec 189 0 4166
spec 11159 59 11160
= 442 148
imp 11162 89
all 11163
imp 11164 89
imp 606 11165
imp 792 11166
spec 613 5 4166
spec 11167 1 11168
= 414 1333
imp 11170 89
all 11171
imp 11172 89
+ 1338 112
= 17 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11173 11179
imp 11180 89
imp 11181 89
imp 1330 11182
imp 11183 89
imp 11184 89
imp 386 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 606
spec 1030 471 4166
spec 11194 5 11195
mp 1382 11196 4166
mp 602 11169 11197
= 414 1637
imp 11199 89
all 11200
imp 11201 89
+ 1642 112
= 17 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 89
imp 1635 11211
imp 11212 89
imp 11213 89
imp 386 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 606
spec 1030 112 4166
spec 11223 1 11224
mp 1156 11225 4166
mp 606 11198 11226
mp 610 11161 11227
= 1 69
refl 59
law 11230
subst 11229 59 0 4166 11231
mp 11156 11228 11232
intro 11233
mp 11154 11155 11234
* 1232 471
* 254 1032
= 11236 11237
* 11236 193
* 11237 193
= 11239 11240
* 1197 508
* 11242 193
* 471 1232
* 11244 193
= 11243 11245
= 11242 11244
imp 11246 11247
* 1331 912
* 11249 193
= 11250 221
= 11249 5
imp 11251 11252
all 11253
spec 229 11236 4166
spec 11254 11237 11255
spec 11248 1 11256
* 11242 1
* 11244 1
= 11258 11259
* 11242 671
= 11261 1
* 1232 9456
* 11237 69
* 1197 9457
= 11265 1
* 1232 112
* 1197 127
= 11268 1
* 1032 17
* 11270 5
* 11271 254
* 11267 17
* 11273 471
= 11274 1
* 5 6298
* 17 6130
* 5 11277
+ 11276 11278
* 11244 671
= 1 11280
= 11280 1
+ 254 6130
* 11283 6672
* 471 912
+ 471 11285
* 11286 9445
= 11287 1
* 254 6672
* 6130 6672
+ 11289 11290
* 471 9445
* 11285 9445
+ 11292 11293
= 11294 1
+ 11276 11290
* 17 10024
+ 11297 11293
+ 11297 1
= 11298 11299
= 11293 1
* 5 6243
* 254 11302
* 112 912
* 17 11304
* 471 11305
= 11306 1
* 254 6243
* 5 11308
* 471 11304
* 17 11310
= 11311 70
= 11310 1
* 6298 508
spec 10044 508 10045
* 6307 508
* 10077 912
= 11317 6177
refl 11316
law 11319
subst 11318 6307 6298 10083 11320
= 1 11317
* 10077 1
* 471 615
= 11323 11324
spec 6441 17 6442
spec 11325 508 11326
subst 11322 11316 11308 11327 11320
subst 11313 11316 11314 11321 11328
subst 11313 11314 11277 11315 11329
refl 11309
law 11331
subst 11312 11308 11277 11330 11332
* 6137 6243
spec 6425 6243 6426
* 4520 6243
* 4522 11304
* 1 11304
= 11337 11338
refl 11336
law 11340
subst 11339 4520 6137 6351 11341
= 1 11337
spec 6437 6243 6443
subst 11343 11336 11303 11344 11341
subst 11307 11336 11334 11342 11345
subst 11307 11334 11309 11335 11346
subst 11307 11309 11278 11333 11347
* 508 6672
* 254 11349
* 912 9445
* 471 11351
= 11352 5665
= 11351 1
* 5 6251
* 912 112
* 17 11356
= 11357 70
spec 6178 17 6179
refl 11355
law 11360
subst 11358 6251 6243 11359 11361
* 6184 17
spec 6189 17 6195
* 5649 17
* 6198 112
= 11366 9459
refl 11365
law 11368
subst 11367 5649 6184 6202 11369
= 1 11366
spec 6209 17 6216
subst 11371 11365 11349 11372 11369
subst 11354 11365 11363 11370 11373
subst 11354 11363 11355 11364 11374
subst 11354 11355 11302 11362 11375
refl 11350
law 11377
subst 11353 11349 11302 11376 11378
* 11285 1
* 471 6176
= 11380 11381
spec 6441 508 6442
spec 11382 6672 11383
subst 11301 11350 11303 11379 11384
subst 11301 11303 11278 11348 11385
refl 11296
law 11387
subst 11300 11290 11278 11386 11388
+ 1 11293
= 11294 11390
= 11292 1
* 5 6307
* 17 10077
= 11394 70
refl 11393
law 11396
subst 11395 6307 6298 10083 11397
* 6137 17
spec 6425 17 6426
* 4520 17
* 4522 112
= 11402 9459
refl 11401
law 11404
subst 11403 4520 6137 6351 11405
= 1 11402
spec 6437 17 6443
subst 11407 11401 11289 11408 11405
subst 11392 11401 11399 11406 11409
subst 11392 11399 11393 11400 11410
subst 11392 11393 11276 11398 11411
refl 11291
law 11413
subst 11391 11289 11276 11412 11414
subst 11295 11296 11279 11389 11415
* 11286 1
+ 5665 11380
= 11417 11418
+ 508 5
* 11420 1
+ 6233 59
= 11421 11422
all 11423
spec 80 254 4166
spec 11424 6130 11425
spec 11419 6672 11426
subst 11288 11291 11279 11416 11427
* 11283 69
* 11286 671
= 11430 11417
refl 11429
law 11432
subst 11431 69 6672 9462 11433
= 11280 9596
= 11244 1
* 254 9504
+ 51 912
* 471 11438
= 11439 1
* 254 51
+ 11441 6130
* 471 51
+ 11443 11285
+ 1 11285
= 11444 11445
spec 53 254 4166
refl 11442
law 11448
subst 11446 11441 254 11447 11449
* 471 442
+ 11443 5665
= 11451 11452
spec 6478 51 6479
spec 11453 508 11454
subst 11440 11442 11283 11450 11455
= 11244 5665
= 1232 1
spec 6365 51 6366
= 1 2962
= 2962 1
s 3756
= 3728 193
add0 508
law 11464
refl 11462
law 11466
subst 11463 3756 508 11465 11467
addS 508 0
law 11469
subst 11461 11462 1032 11468 11470
refl 2804
law 11472
subst 11460 2804 1032 11471 11473
subst 11458 2804 9504 11459 11474
refl 11237
law 11476
subst 11457 1032 9504 11475 11477
subst 11436 11437 11283 11456 11478
refl 11264
law 11480
subst 11435 11237 11283 11479 11481
subst 11282 11429 11284 11434 11482
subst 11282 11284 11279 11428 11483
subst 11281 11264 11279 11484 11481
+ 6672 11302
* 11486 254
+ 9445 11305
* 11488 471
= 11489 1
* 6672 254
* 11302 254
+ 11491 11492
* 9445 471
* 11305 471
+ 11494 11495
= 11496 1
+ 11276 11492
+ 11297 11495
= 11499 11299
= 11495 1
* 6243 254
* 5 11502
* 11304 471
* 17 11504
= 11505 70
= 11504 1
* 17 6171
* 112 6173
= 11509 615
refl 11508
law 11511
subst 11510 6171 6130 6180 11512
* 11304 1
* 112 6176
= 11514 11515
spec 9473 508 9474
spec 11516 254 11517
subst 11507 11508 11277 11513 11518
refl 11503
law 11520
subst 11506 11502 11277 11519 11521
* 11305 1
* 17 11514
= 11523 11524
spec 6193 6243 6194
spec 11525 254 11526
subst 11501 11503 11278 11522 11527
refl 11498
law 11529
subst 11500 11492 11278 11528 11530
+ 1 11495
= 11496 11532
spec 9453 254 9454
refl 11493
law 11535
subst 11533 11491 11276 11534 11536
subst 11497 11498 11279 11531 11537
* 11488 1
+ 9451 11523
= 11539 11540
* 112 127
+ 11542 5
* 11543 1
* 11542 1
+ 11545 59
= 11544 11546
all 11547
spec 80 6672 4166
spec 11548 11302 11549
spec 11541 254 11550
subst 11490 11493 11279 11538 11551
= 11274 6200
= 11273 1
* 9436 5
+ 112 11304
* 11556 17
= 11557 1
* 6243 5
+ 69 11559
* 11304 17
+ 671 11561
= 11562 1
+ 6672 11559
+ 9445 11561
= 11565 9447
= 11561 1
* 17 6184
* 112 6186
= 11569 1
* 6672 508
spec 9453 508 9454
* 69 508
* 671 912
= 11574 6177
refl 11573
law 11576
subst 11575 69 6672 9462 11577
= 1 11574
spec 9469 508 9475
subst 11579 11573 11568 11580 11577
subst 11570 11573 11571 11578 11581
subst 11570 11571 11302 11572 11582
* 17 5649
* 112 6198
= 11585 615
refl 11584
law 11587
subst 11586 5649 6184 6202 11588
spec 11516 5 11517
subst 11567 11584 11568 11589 11590
subst 11567 11568 11302 11583 11591
refl 11564
law 11593
subst 11566 11559 11302 11592 11594
+ 1 11561
= 11562 11596
refl 11560
law 11598
subst 11597 69 6672 9462 11599
subst 11563 11564 11486 11595 11600
* 11556 1
+ 615 11514
= 11602 11603
spec 10065 6243 10066
spec 11604 5 11605
subst 11558 11560 11486 11601 11606
= 11273 6564
= 11267 1
* 11438 112
= 11610 1
+ 10076 11356
= 11612 1
+ 112 11356
= 11614 113
refl 9625
law 11616
subst 11615 6251 6243 11359 11617
+ 1 11356
= 11612 11619
refl 9622
law 11621
subst 11620 6671 17 10089 11622
subst 11613 9625 9436 11618 11623
* 11438 1
+ 55 6176
= 11625 11626
spec 6683 508 6684
spec 11627 17 11628
subst 11611 9622 9436 11624 11629
= 11267 9459
refl 11270
law 11632
subst 11631 1032 9504 11475 11633
subst 11609 9619 9436 11630 11634
refl 11271
law 11636
subst 11608 11270 9436 11635 11637
subst 11554 11555 11486 11607 11638
refl 11272
law 11640
subst 11553 11271 11486 11639 11641
subst 11275 11487 11279 11552 11642
subst 11275 11279 11264 11485 11643
= 1 11274
* 1331 254
s 11646
+ 11647 1
= 11648 1899
imp 11649 89
all 11650
imp 11651 89
+ 1904 11646
= 17 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11652 11658
imp 11659 89
imp 11660 89
imp 1896 11661
imp 11662 89
imp 11663 89
imp 386 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
* 1524 471
s 11673
+ 11674 1
= 11675 1966
imp 11676 89
all 11677
imp 11678 89
+ 1971 11673
= 17 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
imp 11687 89
imp 1963 11688
imp 11689 89
imp 11690 89
imp 386 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
+ 1032 127
= 11700 1232
+ 2076 1
= 11702 1232
imp 11703 89
all 11704
imp 11705 89
= 254 0
imp 11706 11707
= 5692 1197
imp 11709 89
all 11710
imp 11711 89
= 5697 1095
= 1056 5812
imp 11714 89
all 11715
imp 11716 89
+ 5817 254
= 17 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11725 89
imp 5809 11726
imp 11727 89
imp 11728 89
imp 386 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
* 59 945
= 11738 17
imp 11739 89
imp 1156 11740
imp 11741 89
imp 11742 89
imp 5733 11743
imp 11744 89
imp 11745 89
imp 11737 11746
imp 11747 89
imp 11748 89
imp 11713 11749
imp 11750 89
imp 11751 89
all 11752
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
imp 11712 11763
imp 11764 89
imp 11708 11765
imp 11766 89
+ 1897 1
= 11768 1197
imp 11769 89
all 11770
imp 11771 89
= 471 0
imp 11772 11773
= 5795 1331
imp 11775 89
all 11776
imp 11777 89
= 5800 1058
= 1056 5957
imp 11780 89
all 11781
imp 11782 89
+ 5962 254
= 17 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11783 11789
imp 11790 89
imp 11791 89
imp 5954 11792
imp 11793 89
imp 11794 89
imp 386 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
* 59 1046
= 11804 17
imp 11805 89
imp 1156 11806
imp 11807 89
imp 11808 89
imp 5837 11809
imp 11810 89
imp 11811 89
imp 11803 11812
imp 11813 89
imp 11814 89
imp 11779 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11778 11829
imp 11830 89
imp 11774 11831
imp 11832 89
+ 1232 254
= 11834 1197
* 1095 508
s 11836
+ 11837 1
= 11838 3240
imp 11839 89
all 11840
imp 11841 89
+ 3245 11836
= 17 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
imp 11850 89
imp 3237 11851
imp 11852 89
imp 11853 89
imp 386 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
* 11267 1
* 11863 471
= 11864 11268
imp 11137 11865
imp 11699 11866
imp 11862 11867
imp 11835 11868
imp 11833 11869
+ 1964 1
= 11871 1331
imp 11872 89
all 11873
imp 11874 89
= 508 0
imp 11875 11876
= 5940 1524
imp 11878 89
all 11879
imp 11880 89
= 5945 3230
= 169 9322
imp 11883 89
all 11884
imp 11885 89
imp 11886 410
all 11887
all 11888
s 5802
* 11890 5
s 11891
= 1056 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 254
= 17 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
imp 11905 89
imp 11889 11906
imp 11907 89
imp 11908 89
imp 386 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
* 59 1189
= 11918 17
imp 11919 89
imp 1156 11920
imp 11921 89
imp 11922 89
imp 5982 11923
imp 11924 89
imp 11925 89
imp 11917 11926
imp 11927 89
imp 11928 89
imp 11882 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11881 11943
imp 11944 89
imp 11877 11945
imp 11946 89
+ 1197 471
= 11948 1331
* 1058 912
s 11950
+ 11951 1
= 11952 7457
imp 11953 89
all 11954
imp 11955 89
+ 7462 11950
= 17 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 11956 11962
imp 11963 89
imp 11964 89
imp 7454 11965
imp 11966 89
imp 11967 89
imp 386 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
* 59 508
= 11977 11646
imp 10655 11978
imp 3265 11979
imp 11976 11980
imp 11949 11981
imp 11947 11982
all 11983
+ 3238 1
= 11985 1524
imp 11986 89
all 11987
imp 11988 89
= 912 0
imp 11989 11990
= 9106 1095
imp 11992 89
all 11993
imp 11994 89
+ 3230 112
= 11996 4035
s 5019
= 169 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 410
all 12003
all 12004
s 5947
* 12006 5
s 12007
= 1056 12008
imp 12009 89
all 12010
imp 12011 89
* 1 12008
+ 12013 254
= 17 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12012 12019
imp 12020 89
imp 12021 89
imp 12005 12022
imp 12023 89
imp 12024 89
imp 386 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 253 11892
imp 12034 89
all 12035
imp 12036 89
+ 11897 127
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
imp 12045 89
imp 11889 12046
imp 12047 89
imp 12048 89
imp 386 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
* 59 1094
= 12058 17
imp 12059 89
imp 1156 12060
imp 12061 89
imp 12062 89
imp 12057 12063
imp 12064 89
imp 12065 89
imp 12033 12066
imp 12067 89
imp 12068 89
imp 11997 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 11995 12083
imp 12084 89
imp 11991 12085
imp 12086 89
+ 1331 508
= 12088 1524
= 1056 5708
imp 12090 89
all 12091
imp 12092 89
+ 5713 254
= 17 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
imp 12101 89
imp 5705 12102
imp 12103 89
imp 12104 89
imp 386 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 11193 1158
imp 7482 12114
imp 12113 12115
imp 12089 12116
imp 12087 12117
all 12118
all 12119
+ 7455 1
= 12121 1095
imp 12122 89
all 12123
imp 12124 89
= 945 0
imp 12125 12126
= 9192 1058
imp 12128 89
all 12129
imp 12130 89
+ 4035 112
= 12132 5580
s 9314
= 169 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 410
all 12139
all 12140
s 9322
* 12142 5
s 12143
= 1056 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 254
= 17 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
imp 12157 89
imp 12141 12158
imp 12159 89
imp 12160 89
imp 386 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 253 12008
imp 12170 89
all 12171
imp 12172 89
+ 12013 127
= 17 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12173 12179
imp 12180 89
imp 12181 89
imp 12005 12182
imp 12183 89
imp 12184 89
imp 386 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
* 59 1057
= 12194 17
imp 12195 89
imp 1156 12196
imp 12197 89
imp 12198 89
imp 12193 12199
imp 12200 89
imp 12201 89
imp 12169 12202
imp 12203 89
imp 12204 89
imp 12133 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12131 12219
imp 12220 89
imp 12127 12221
imp 12222 89
imp 1156 11739
imp 5733 12224
imp 11737 12225
imp 11713 12226
imp 12223 12227
all 12228
all 12229
all 12230
+ 5706 1
= 12232 1058
imp 12233 89
all 12234
imp 12235 89
imp 12236 1038
= 9303 3230
imp 12238 89
all 12239
imp 12240 89
+ 5580 112
= 12242 5802
v n22
s 12244
= 169 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 410
all 12250
all 12251
s 11998
* 12253 5
s 12254
= 1056 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 254
= 17 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
imp 12268 89
imp 12252 12269
imp 12270 89
imp 12271 89
imp 386 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
= 253 12144
imp 12281 89
all 12282
imp 12283 89
+ 12149 127
= 17 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12284 12290
imp 12291 89
imp 12292 89
imp 12141 12293
imp 12294 89
imp 12295 89
imp 386 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 1162
imp 12305 89
imp 12306 89
imp 12280 12307
imp 12308 89
imp 12309 89
imp 12243 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12241 12324
imp 12325 89
imp 12237 12326
imp 12327 89
imp 5837 1262
imp 11803 12329
imp 11779 12330
imp 12328 12331
all 12332
all 12333
all 12334
all 12335
+ 5810 1
= 12337 471
imp 12338 89
all 12339
imp 12340 89
imp 12341 1038
= 1040 4035
imp 12343 89
all 12344
imp 12345 89
= 1045 5947
v n23
s 12348
= 169 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 410
all 12354
all 12355
s 12134
* 12357 5
s 12358
= 1056 12359
imp 12360 89
all 12361
imp 12362 89
* 1 12359
+ 12364 254
= 17 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12363 12370
imp 12371 89
imp 12372 89
imp 12356 12373
imp 12374 89
imp 12375 89
imp 386 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 1165
imp 12385 89
imp 12386 89
imp 12347 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12346 12401
imp 12402 89
imp 12342 12403
imp 12404 89
= 1187 3230
imp 11917 1263
imp 12406 12407
imp 12405 12408
all 12409
all 12410
all 12411
all 12412
all 12413
spec 1272 1232 4166
spec 12414 1032 12415
spec 12336 254 12416
spec 12231 127 12417
spec 12120 11267 12418
spec 11984 11270 12419
spec 11870 5 12420
mp 11767 12421 4166
= 11834 1
s 6576
s 6578
= 12425 193
refl 12424
law 12427
subst 12426 6576 912 4166 12428
+ 51 6570
= 1 12425
= 12425 1
+ 6570 51
+ 254 912
+ 12434 51
= 12435 1
+ 127 9504
spec 5364 508 5370
+ 127 2804
+ 254 2962
= 12440 2476
refl 12439
law 12442
subst 12441 2804 9504 11459 12443
+ 12434 1
= 12445 6372
spec 5388 508 5389
spec 12446 51 12447
subst 12436 12439 12437 12444 12448
subst 12436 12437 12430 12438 12449
s 6570
= 1 12435
+ 6570 0
s 12453
+ 12434 0
s 12455
= 12456 193
add0 6570
law 12458
refl 12454
law 12460
subst 12457 12453 6570 12459 12461
addS 6570 0
law 12463
subst 12436 12454 12451 12462 12464
refl 12433
law 12466
subst 12452 12433 12451 12465 12467
subst 12426 6576 6570 6581 12428
subst 12432 12451 12433 12468 12469
subst 12432 12433 12430 12450 12470
subst 12431 12424 12430 12471 12428
+ 9504 127
+ 11438 254
= 12474 1
+ 51 6576
+ 51 6578
= 12477 442
refl 12476
law 12479
subst 12478 6576 6570 6581 12480
+ 11438 1
+ 51 3902
= 12482 12483
+ 6663 1
+ 51 8
= 12485 12486
all 12487
spec 23 51 4166
spec 12488 508 12489
spec 12484 127 12490
subst 12475 12476 12430 12481 12491
= 11834 5444
refl 11700
law 12494
subst 12493 1032 9504 11475 12495
subst 12423 12473 12430 12492 12496
subst 12423 12430 12424 12472 12497
subst 12423 12424 1232 12429 12498
mp 11701 12422 12499
= 3072 1526
imp 12501 89
all 12502
imp 12503 89
+ 1531 471
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 89
imp 1523 12513
imp 12514 89
imp 12515 89
imp 386 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
= 414 1097
imp 12525 89
all 12526
imp 12527 89
+ 1102 112
= 17 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
imp 12536 89
imp 1093 12537
imp 12538 89
imp 12539 89
imp 386 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
* 1095 112
s 12549
+ 12550 1
= 12551 3240
imp 12552 89
all 12553
imp 12554 89
+ 3245 12549
= 17 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12555 12561
imp 12562 89
imp 12563 89
imp 3237 12564
imp 12565 89
imp 12566 89
imp 386 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12548 12575
spec 1023 912 4166
spec 12576 112 12577
mp 12524 12578 4166
mp 11699 12500 12579
= 414 1526
imp 12581 89
all 12582
imp 12583 89
+ 1531 112
= 17 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
imp 1523 12593
imp 12594 89
imp 12595 89
imp 386 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
* 1524 112
s 12605
+ 12606 1
= 12607 1966
imp 12608 89
all 12609
imp 12610 89
+ 1971 12605
= 17 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12611 12617
imp 12618 89
imp 12619 89
imp 1963 12620
imp 12621 89
imp 12622 89
imp 386 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12604 12631
spec 1023 508 4166
spec 12632 17 12633
mp 1358 12634 4166
mp 11672 12580 12635
mp 1818 12636 4166
subst 11645 11272 11267 12637 11641
subst 11269 11272 11264 11644 12638
* 1197 1
= 11265 12640
= 6576 912
imp 8521 11773
imp 3942 11809
imp 12644 89
imp 12645 89
imp 8551 12646
imp 12647 89
imp 12648 89
imp 8527 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 8526 12663
imp 12664 89
imp 12643 12665
imp 12666 89
imp 9036 11876
imp 4062 11923
imp 12669 89
imp 12670 89
imp 8622 12671
imp 12672 89
imp 12673 89
imp 9042 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 9041 12688
imp 12689 89
imp 12668 12690
imp 12691 89
= 6578 945
= 1033 1097
imp 12694 89
all 12695
imp 12696 89
+ 1102 508
= 17 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12697 12703
imp 12704 89
imp 12705 89
imp 1093 12706
imp 12707 89
imp 12708 89
imp 386 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
* 615 508
= 12718 127
imp 11137 12719
imp 12524 12720
imp 12717 12721
imp 12693 12722
imp 12692 12723
imp 9110 11990
imp 5607 12063
imp 12726 89
imp 12727 89
imp 9150 12728
imp 12729 89
imp 12730 89
imp 9116 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 9115 12745
imp 12746 89
imp 12725 12747
imp 12748 89
+ 945 471
= 12750 1046
= 5692 1060
imp 12752 89
all 12753
imp 12754 89
+ 1065 912
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 89
imp 1055 12764
imp 12765 89
imp 12766 89
imp 386 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
= 1157 254
imp 10655 12776
imp 1122 12777
imp 12775 12778
imp 12751 12779
imp 12749 12780
all 12781
imp 9196 12126
imp 9262 12199
imp 12784 89
imp 12785 89
imp 9238 12786
imp 12787 89
imp 12788 89
imp 9204 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 9202 12803
imp 12804 89
imp 12783 12805
imp 12806 89
+ 1046 508
= 12808 1189
imp 11193 11739
imp 2414 12810
imp 8481 12811
imp 12809 12812
imp 12807 12813
all 12814
all 12815
= 9303 1094
imp 12817 89
all 12818
imp 12819 89
= 1046 0
imp 12820 12821
+ 1094 1
= 12823 1057
imp 12824 89
all 12825
imp 12826 89
+ 1048 112
= 12828 3417
= 253 9213
imp 12830 89
all 12831
imp 12832 89
+ 9218 127
= 17 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12833 12839
imp 12840 89
imp 12841 89
imp 9211 12842
imp 12843 89
imp 12844 89
imp 386 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
* 59 1086
= 12854 17
imp 12855 89
imp 1156 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 12861 89
imp 9349 12862
imp 12863 89
imp 12864 89
imp 12829 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12827 12879
imp 12880 89
imp 12822 12881
imp 12882 89
imp 1156 11805
imp 3942 12884
imp 8551 12885
imp 8527 12886
imp 12883 12887
all 12888
all 12889
all 12890
+ 3230 1
= 12892 1057
imp 12893 89
all 12894
imp 12895 89
imp 12896 1038
+ 1057 1
= 12898 1086
imp 12899 89
all 12900
imp 12901 89
+ 3417 112
= 12903 4027
= 169 12244
imp 12905 89
all 12906
imp 12907 89
imp 12908 410
all 12909
all 12910
* 11998 5
s 12912
= 1056 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 254
= 17 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 12926 89
imp 12911 12927
imp 12928 89
imp 12929 89
imp 386 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
= 253 9324
imp 12939 89
all 12940
imp 12941 89
+ 9329 127
= 17 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 89
imp 9321 12951
imp 12952 89
imp 12953 89
imp 386 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 1162
imp 12963 89
imp 12964 89
imp 12938 12965
imp 12966 89
imp 12967 89
imp 12904 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12902 12982
imp 12983 89
imp 12897 12984
imp 12985 89
imp 4062 1262
imp 8622 12987
imp 9042 12988
imp 12986 12989
all 12990
all 12991
all 12992
all 12993
+ 4035 1
= 12995 471
imp 12996 89
all 12997
imp 12998 89
imp 12999 1038
= 1040 1048
imp 13001 89
all 13002
imp 13003 89
= 1045 4396
= 169 12348
imp 13006 89
all 13007
imp 13008 89
imp 13009 410
all 13010
all 13011
* 12134 5
s 13013
= 1056 13014
imp 13015 89
all 13016
imp 13017 89
* 1 13014
+ 13019 254
= 17 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13018 13025
imp 13026 89
imp 13027 89
imp 13012 13028
imp 13029 89
imp 13030 89
imp 386 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 1165
imp 13040 89
imp 13041 89
imp 13005 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13004 13056
imp 13057 89
imp 13000 13058
imp 13059 89
= 1187 1086
imp 9150 1263
imp 13061 13062
imp 13060 13063
all 13064
all 13065
all 13066
all 13067
all 13068
spec 1272 912 4166
spec 13069 508 13070
spec 12994 471 13071
spec 12891 127 13072
spec 12816 112 13073
spec 12782 17 13074
spec 12724 5 13075
mp 12667 13076 4166
mp 12642 13077 4166
mp 12524 13078 4166
mp 1358 13079 4166
mp 1818 13080 4166
refl 11263
law 13082
subst 12641 9456 112 13081 13083
subst 11266 11267 11264 12639 13084
* 17 11285
* 5 13086
+ 9430 13087
= 1 11265
* 11438 9430
+ 51 945
* 112 508
* 17 13092
* 13091 13093
= 13094 1
* 51 9430
* 912 9430
+ 13096 13097
* 51 13093
* 945 13093
+ 13099 13100
= 13101 1
+ 9430 13097
+ 13093 13100
+ 13093 1
= 13104 13105
= 13100 1
* 5 6161
* 945 13092
* 17 13109
= 13110 70
= 13109 1
* 945 508
* 112 13113
= 13114 615
* 945 1
* 1 945
= 13116 13117
spec 66 912 4166
spec 13118 471 13119
refl 6174
law 13121
subst 13115 6173 11285 13120 13122
* 6186 471
* 112 945
* 13125 1
* 112 13116
= 13126 13127
spec 9473 912 9474
spec 13128 471 13129
* 945 112
* 13131 508
= 13132 6234
spec 13118 17 13119
refl 6199
law 13135
subst 13133 6198 6186 13134 13136
= 1 13132
* 13131 1
* 945 615
= 13139 13140
* 1046 5
* 13142 1
* 1046 59
= 13143 13144
all 13145
spec 86 912 4166
spec 13146 17 13147
spec 13141 471 13148
subst 13138 6199 6161 13149 13136
subst 13112 6199 13124 13137 13150
subst 13112 13124 6174 13130 13151
subst 13112 6174 13086 13123 13152
refl 13108
law 13154
subst 13111 6161 13086 13153 13155
* 5 912
* 13157 6141
* 17 945
* 13159 1
* 17 13116
= 13160 13161
spec 6193 912 6194
spec 13162 6141 13163
* 6262 6141
* 945 17
* 13166 13092
* 1 13092
= 13167 13168
spec 13118 5 13119
refl 13165
law 13171
subst 13169 6262 13157 13170 13172
= 1 13167
* 13166 1
* 945 70
= 13175 13176
spec 13146 5 13147
spec 13177 6141 13178
subst 13174 13165 13097 13179 13172
subst 13107 13165 13158 13173 13180
subst 13107 13158 13108 13164 13181
subst 13107 13108 13087 13156 13182
refl 13103
law 13184
subst 13106 13097 13087 13183 13185
+ 1 13100
= 13101 13187
spec 56 9430 4166
refl 13098
law 13190
subst 13188 13096 9430 13189 13191
subst 13102 13103 13088 13186 13192
* 13091 1
+ 55 13116
= 13194 13195
spec 6683 912 6684
spec 13196 9430 13197
subst 13095 13098 13088 13193 13198
* 11438 9456
* 13091 9457
= 13201 13194
= 9457 1
subst 13203 9450 9430 9455 9465
refl 13200
law 13205
subst 13202 9456 9430 13204 13206
* 1 9457
= 11265 13208
= 1197 1
+ 1 945
= 4020 13211
spec 15 912 4166
spec 13212 51 13213
= 1 2851
= 2851 1
+ 945 0
s 13217
= 13218 193
add0 912
law 13220
refl 3728
law 13222
subst 13219 3727 912 13221 13223
addS 912 0
law 13225
subst 13216 3728 1232 13224 13226
refl 2962
law 13228
subst 13215 2962 1232 13227 13229
subst 13210 2962 11438 13214 13230
subst 13209 1232 11438 13231 13083
subst 11266 13200 13090 13207 13232
subst 11266 13090 13088 13199 13233
subst 13089 11263 13088 13234 13083
* 11286 6672
* 508 945
+ 508 13237
* 13238 9445
= 13239 1
* 11285 6672
+ 9542 13241
* 13237 9445
+ 9545 13243
= 13244 1
+ 9430 13241
+ 13093 13243
= 13247 13105
= 13243 1
* 5 6186
* 471 13250
* 17 13125
* 508 13252
= 13253 1
* 5 6415
* 508 13125
* 17 13256
= 13257 70
= 13256 1
* 6141 912
* 13092 1
* 112 6233
= 13261 13262
spec 9473 471 9474
spec 13263 912 13264
* 9553 945
= 13266 13117
refl 6429
law 13268
subst 13267 4522 6141 9556 13269
= 1 13266
* 9553 1
* 508 615
= 13272 13273
spec 6266 17 6267
spec 13274 912 13275
subst 13271 6429 6415 13276 13269
subst 13259 6429 13260 13270 13277
subst 13259 13260 13086 13265 13278
refl 13255
law 13280
subst 13258 6415 13086 13279 13281
* 6241 6186
spec 6246 6186 6247
* 6249 6186
* 6251 13125
* 1 13125
= 13286 13287
refl 13285
law 13289
subst 13288 6249 6241 6254 13290
= 1 13286
spec 6261 6186 6268
subst 13292 13285 13251 13293 13290
subst 13254 13285 13283 13291 13294
subst 13254 13283 13255 13284 13295
subst 13254 13255 13087 13282 13296
* 912 6672
* 471 13298
* 945 9445
* 508 13300
= 13301 6233
= 13300 1
* 5 6198
* 17 13131
= 13305 70
refl 13304
law 13307
subst 13306 6198 6186 13134 13308
* 13157 17
spec 13162 17 13163
* 6262 17
* 13166 112
= 13313 9459
refl 13312
law 13315
subst 13314 6262 13157 13170 13316
= 1 13313
spec 13177 17 13178
subst 13318 13312 13298 13319 13316
subst 13303 13312 13310 13317 13320
subst 13303 13310 13304 13311 13321
subst 13303 13304 13250 13309 13322
refl 13299
law 13324
subst 13302 13298 13250 13323 13325
* 13237 1
* 508 13116
= 13327 13328
spec 6266 912 6267
spec 13329 6672 13330
subst 13249 13299 13251 13326 13331
subst 13249 13251 13087 13297 13332
refl 13246
law 13334
subst 13248 13241 13087 13333 13335
+ 1 13243
= 13244 13337
refl 13242
law 13339
subst 13338 9542 9430 9573 13340
subst 13245 13246 13088 13336 13341
* 13238 1
+ 6233 13327
= 13343 13344
spec 6285 11285 6286
spec 13345 6672 13346
subst 13240 13242 13088 13342 13347
* 11286 69
* 13238 671
= 13350 13343
refl 13349
law 13352
subst 13351 69 6672 9462 13353
= 11261 9596
= 11242 1
* 11438 471
* 13091 508
= 13358 1
* 51 471
+ 13360 6173
* 51 508
+ 13362 13113
= 13363 1
+ 471 6173
+ 508 13113
= 13366 2384
refl 13365
law 13368
subst 13367 6173 11285 13120 13369
+ 1 13113
= 13363 13371
spec 56 471 4166
refl 13361
law 13374
subst 13372 13360 471 13373 13375
subst 13364 13365 11286 13370 13376
spec 13196 471 13197
subst 13359 13361 11286 13377 13378
= 11242 6234
refl 11236
law 13381
subst 13380 1232 11438 13231 13382
subst 13356 13357 11286 13379 13383
* 11236 69
refl 13385
law 13386
subst 13355 11236 11286 13384 13387
subst 11262 13349 13236 13354 13388
subst 11262 13236 13088 13348 13389
subst 11262 13088 11263 13235 13390
subst 11262 11263 11264 13085 13391
subst 11260 69 193 4166 13392
mp 11241 11257 13393
mp 11238 4166 13394
intro 13395
gen 13396
mp 11152 11235 13397
intro 13398
dne 13399
mp 11149 4166 13400
intro 13401
gen 13402
mp 8816 8817 13403
intro 13404
dne 13405
mp 11146 4166 13406
intro 13407
gen 13408
mp 11139 11140 13409
intro 13410
dne 13411
mp 11143 4166 13412
intro 13413
gen 13414
mp 11139 11140 13415
intro 13416
dne 13417
mp 11113 4166 13418
intro 13419
gen 13420
mp 1320 11112 13421
intro 13422
dne 13423
mp 2781 4166 13424
intro 13425
= 263 10721
imp 1599 191
imp 1509 13428
= 3072 17
imp 13430 89
all 13431
imp 13432 89
imp 13433 191
= 25 471
imp 13435 89
all 13436
imp 13437 89
= 1187 945
imp 3106 1285
imp 13440 89
imp 13441 89
imp 13439 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13438 13456
imp 13457 89
imp 13434 13458
imp 13459 89
imp 13460 191
imp 13433 13461
all 13462
spec 1310 112 4166
spec 13463 17 13464
spec 13429 5 13465
mp 1315 13466 4166
mp 1412 13467 4166
subst 4210 5 0 13468 4247
* 252 0
= 13470 10795
= 1 5
imp 10794 191
imp 1954 13473
= 10822 17
imp 13475 89
all 13476
imp 13477 89
imp 13478 191
= 25 472
imp 13480 89
all 13481
imp 13482 89
= 1187 1197
imp 10856 1285
imp 13485 89
imp 13486 89
imp 13484 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13483 13501
imp 13502 89
imp 13479 13503
imp 13504 89
imp 13505 191
imp 13478 13506
all 13507
spec 1310 275 4166
spec 13508 168 13509
spec 13474 1 13510
= 1950 6
imp 13512 89
all 13513
imp 13514 89
imp 8702 13515
spec 175 275 4166
spec 13516 17 13517
mp 1315 13518 4166
mp 2132 13511 13519
mp 2778 13520 4166
refl 1
law 13522
subst 13472 1 0 13521 13523
= 13470 1
* 0 168
* 0 275
= 1 13527
= 13527 1
* 0 8341
spec 49 8341 4166
= 13527 48
refl 13526
law 13533
subst 13532 168 8341 8382 13534
subst 13529 13530 0 13531 13535
subst 13528 13526 0 13536 13534
* 7347 0
mul0 7347
law 13539
= 13470 8409
* 275 0
refl 13542
law 13543
subst 13541 275 7347 7366 13544
subst 13525 13538 0 13540 13545
subst 13525 0 13526 13537 13546
subst 13471 0 1 13524 13547
subst 13427 0 5 13469 13548
mp 2781 4166 13549
intro 13550
mp 11107 13426 13551
intro 13552
dne 13553
intro 13554
intro 13555
gen 13556
gen 13557
gen 13558
gen 13559
mp 2787 11106 13560
intro 13561
spec 1027 1 4166
imp 2734 89
all 13564
imp 13565 89
imp 2355 89
all 13567
= 442 1322
imp 13569 89
all 13570
imp 13571 89
+ 254 17
= 442 13573
imp 13572 13574
+ 1322 1
= 13576 51
imp 13577 89
all 13578
imp 13579 89
imp 13580 191
imp 13581 89
imp 13575 13582
imp 13583 89
imp 13584 2237
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
spec 2246 17 4166
spec 13592 5 13593
imp 3882 89
all 13595
imp 13596 89
= 671 59
imp 13598 89
imp 2597 13599
imp 13600 89
imp 13601 89
imp 1818 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
spec 13595 59 4166
= 1056 1131
imp 13612 89
all 13613
imp 13614 89
+ 1136 254
= 17 13616
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13615 13621
imp 13622 89
imp 13623 89
imp 1129 13624
imp 13625 89
imp 13626 89
imp 386 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
= 69 70
imp 13636 89
imp 2536 13637
imp 13638 89
imp 13639 89
imp 13635 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
spec 13608 5 4166
= 59 59
imp 13647 89
imp 2355 13648
imp 13649 89
imp 13650 89
imp 577 13651
imp 13652 89
spec 13643 1 4166
mp 577 4166 4166
mp 2355 4166 4166
mp 13647 13656 11231
intro 13657
mp 13650 13655 13658
intro 13659
mp 13653 13654 13660
intro 13661
mp 13645 13646 13662
intro 13663
mp 13610 13611 13664
intro 13665
mp 13597 4166 13666
intro 13667
gen 13668
mp 13568 13594 13669
intro 13670
dne 13671
mp 13566 4166 13672
intro 13673
gen 13674
mp 1026 13563 13675
intro 13676
dne 13677
gen 13678
gen 13679
mp 2756 13562 13680
intro 13681
imp 2597 89
all 13683
imp 7708 2237
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
spec 2246 127 4166
spec 13692 112 13693
= 112 17
= 127 1
imp 4092 3974
imp 13697 89
imp 13698 89
imp 1575 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
= 112 70
imp 2444 13708
imp 1794 13709
imp 13707 13710
= 442 4290
imp 13712 89
all 13713
imp 13714 89
imp 13715 4001
+ 4290 1
= 13717 51
imp 13718 89
all 13719
imp 13720 89
imp 13721 191
imp 13722 89
imp 13716 13723
imp 13724 89
imp 13725 5632
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 5869
imp 13731 89
imp 13732 89
imp 2506 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 3972 1469
imp 1382 13742
imp 13741 13743
all 13744
= 442 5510
imp 13746 89
all 13747
imp 13748 89
imp 13749 13712
+ 5510 1
= 13751 51
imp 13752 89
all 13753
imp 13754 89
imp 13755 191
imp 13756 89
imp 13750 13757
imp 13758 89
= 7 1189
imp 13760 89
all 13761
imp 13762 89
imp 13763 1316
= 9198 5
imp 13765 89
all 13766
imp 13767 89
= 9203 127
imp 9262 1388
imp 13770 89
imp 13771 89
imp 1662 13772
imp 13773 89
imp 13774 89
imp 13769 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13768 13789
imp 13790 89
imp 13764 13791
imp 13792 89
imp 13793 89
imp 13759 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 1470
imp 13800 89
imp 13801 89
imp 1122 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 4092 1600
imp 1575 13811
imp 13810 13812
all 13813
all 13814
+ 1057 508
= 442 13816
imp 13817 89
all 13818
imp 13819 89
+ 1094 471
= 442 13821
imp 13820 13822
+ 13816 1
= 13824 51
imp 13825 89
all 13826
imp 13827 89
imp 13828 191
imp 13829 89
imp 13823 13830
imp 13831 89
imp 13832 2439
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 1470
imp 13838 89
imp 13839 89
imp 1259 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
+ 1189 254
= 442 13849
imp 13850 89
all 13851
imp 13852 89
+ 1046 127
= 442 13854
imp 13853 13855
+ 13849 1
= 13857 51
imp 13858 89
all 13859
imp 13860 89
imp 13861 191
imp 13862 89
imp 13856 13863
imp 13864 89
imp 13865 2531
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 1600
imp 1505 13871
imp 13848 13872
all 13873
all 13874
all 13875
spec 2543 254 4166
spec 13876 127 13877
spec 13815 17 13878
spec 13745 5 13879
spec 13711 1 13880
mp 7787 13881 4166
mp 1818 13882 4166
mp 2597 13883 4166
subst 4526 17 59 13884 5474
imp 4092 5869
imp 13886 89
imp 13887 89
imp 1575 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
= 127 70
imp 2444 13897
imp 1794 13898
imp 13896 13899
imp 13730 9176
imp 13901 89
imp 13902 89
imp 2506 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 3972 3973
imp 1382 13912
imp 13911 13913
all 13914
spec 13815 112 13878
spec 13915 5 13916
spec 13900 1 13917
mp 3985 13918 4166
mp 1818 13919 4166
mp 2597 13920 4166
subst 13696 59 17 13885 13921
mp 13695 4166 13922
intro 13923
gen 13924
mp 13684 13694 13925
intro 13926
dne 13927
mp 37 4166 13928
intro 13929
gen 13930
mp 8816 8817 13931
intro 13932
dne 13933
intro 13934
intro 13935
gen 13936
gen 13937
gen 13938
gen 13939
mp 2740 13682 13940
intro 13941
imp 792 599
= 113 51
imp 13944 89
all 13945
imp 13946 89
imp 13947 191
imp 13948 89
imp 13943 13949
imp 13950 89
imp 13951 89
all 13952
= 25 127
imp 13954 89
all 13955
imp 13956 89
imp 13957 638
= 128 17
imp 13959 89
all 13960
imp 13961 89
imp 13962 191
imp 13963 89
imp 13958 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
spec 243 5 4166
spec 13969 51 13970
= 5 51
= 414 0
imp 13973 89
all 13974
imp 13975 89
imp 13976 191
= 2 112
imp 13978 89
all 13979
imp 13980 89
= 1627 471
imp 1224 1730
imp 13983 89
imp 13984 89
imp 13982 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13981 13999
imp 14000 89
imp 13977 14001
imp 14002 89
imp 14003 2599
imp 14004 89
imp 14005 89
imp 1686 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
spec 1765 1 4166
spec 1764 5 14015
= 442 4204
imp 14017 89
all 14018
imp 14019 89
= 442 8368
imp 14020 14021
+ 4204 1
= 14023 51
imp 14024 89
all 14025
imp 14026 89
imp 14027 191
imp 14028 89
imp 14022 14029
imp 14030 89
= 442 3762
imp 14032 89
all 14033
imp 14034 89
imp 14035 2663
+ 3762 1
= 14037 51
imp 14038 89
all 14039
imp 14040 89
imp 14041 191
imp 14042 89
imp 14036 14043
imp 14044 89
imp 14045 2704
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 2599
imp 14051 89
imp 14052 89
imp 1686 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
= 442 3756
imp 14062 89
all 14063
imp 14064 89
imp 14065 14032
= 3780 51
imp 14067 89
all 14068
imp 14069 89
imp 14070 191
imp 14071 89
imp 14066 14072
imp 14073 89
imp 14074 2704
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 1470
imp 14080 89
imp 14081 89
imp 1686 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 2668 89
all 14091
imp 14092 89
imp 14093 14017
+ 2667 1
= 14095 51
imp 14096 89
all 14097
imp 14098 89
imp 14099 191
imp 14100 89
imp 14094 14101
imp 14102 89
imp 14003 1470
imp 14104 89
imp 14105 89
imp 1686 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14103 14114
imp 14090 14115
= 442 3727
imp 14117 89
all 14118
imp 14119 89
imp 14120 14062
+ 3727 1
= 14122 51
imp 14123 89
all 14124
imp 14125 89
imp 14126 191
imp 14127 89
imp 14121 14128
imp 14129 89
imp 14130 2704
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 2599
imp 14136 89
imp 14137 89
imp 1686 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 2678 14014
imp 14146 14147
all 14148
= 442 12750
imp 14150 89
all 14151
imp 14152 89
= 442 6578
imp 14153 14154
+ 12750 1
= 14156 51
imp 14157 89
all 14158
imp 14159 89
imp 14160 191
imp 14161 89
imp 14155 14162
imp 14163 89
imp 14164 2592
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 2599
imp 14170 89
imp 14171 89
imp 1818 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 13584 2655
imp 14180 14181
all 14182
all 14183
spec 2660 17 4166
spec 14184 0 14185
spec 14149 5 14186
spec 14116 1 14187
mp 14061 14188 4166
imp 606 7901
= 8 51
imp 14191 89
all 14192
imp 14193 89
imp 14194 1316
imp 14195 89
imp 14190 14196
imp 14197 89
= 1 4204
refl 8368
law 14200
subst 14199 8368 17 8372 14201
subst 14198 17 8368 14202 4166
mp 14031 14189 14203
mp 14014 14016 14204
mp 13972 4166 14205
intro 14206
gen 14207
mp 13953 13971 14208
intro 14209
dne 14210
intro 14211
gen 14212
gen 14213
mp 2723 13942 14214
intro 14215
= 253 471
imp 14217 89
all 14218
imp 14219 89
imp 14220 191
= 1040 127
imp 14222 89
all 14223
imp 14224 89
= 1045 508
imp 1358 1447
imp 14227 89
imp 14228 89
imp 14226 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14225 14243
imp 14244 89
imp 14221 14245
imp 14246 89
imp 14247 1470
imp 14248 89
imp 14249 89
imp 1259 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
= 1056 508
imp 14259 89
all 14260
imp 14261 89
imp 14262 191
= 2384 254
imp 14264 89
all 14265
imp 14266 89
= 2389 912
imp 1551 6997
imp 14269 89
imp 14270 89
imp 14268 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14267 14285
imp 14286 89
imp 14263 14287
imp 14288 89
imp 14289 3974
imp 14290 89
imp 14291 89
imp 1382 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 13897 89
imp 14247 14301
imp 14302 89
imp 14303 89
imp 1794 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
spec 14298 5 4166
spec 14307 1 4166
mp 1818 4166 4166
= 8341 1992
imp 2460 14313
imp 2466 2283
imp 14315 89
imp 14314 14316
imp 14317 89
imp 2382 2283
imp 1662 9648
imp 14320 89
imp 14321 89
imp 2390 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 2388 14336
imp 14337 89
imp 14319 14338
imp 14339 89
imp 14340 89
imp 2378 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 2557 2591
imp 14346 14347
imp 3900 2283
imp 3942 2291
imp 14350 89
imp 14351 89
imp 1662 14352
imp 14353 89
imp 14354 89
imp 3908 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 3906 14369
imp 14370 89
imp 14349 14371
imp 14372 89
imp 14373 89
imp 3896 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 2378 2438
imp 14379 14380
all 14381
imp 13855 89
all 14383
imp 14384 89
= 442 1045
imp 14385 14386
+ 13854 1
= 14388 51
imp 14389 89
all 14390
imp 14391 89
imp 14392 191
imp 14393 89
imp 14387 14394
imp 14395 89
imp 14396 2316
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14386 89
all 14402
imp 14403 89
+ 912 17
= 442 14405
imp 14404 14406
+ 1045 1
= 14408 51
imp 14409 89
all 14410
imp 14411 89
imp 14412 191
imp 14413 89
imp 14407 14414
imp 14415 89
imp 14416 2236
imp 14401 14417
all 14418
all 14419
spec 2326 254 4166
spec 14420 127 14421
spec 14382 1 14422
spec 14348 17 14423
mp 2597 14424 4166
mp 14318 14425 4166
mp 2644 4166 14426
mp 2598 14427 13921
intro 14428
mp 2646 14312 14429
intro 14430
mp 2649 14311 14431
intro 14432
mp 14309 14310 14433
intro 14434
mp 14300 4166 14435
intro 14436
gen 14437
mp 13684 13694 14438
intro 14439
dne 14440
mp 14258 4166 14441
intro 14442
gen 14443
mp 8816 8817 14444
intro 14445
dne 14446
intro 14447
intro 14448
gen 14449
gen 14450
gen 14451
gen 14452
mp 2661 14216 14453
intro 14454
= 112 69
= 127 671
* 127 112
= 64 14458
= 3072 1234
imp 14460 89
all 14461
imp 14462 89
+ 1239 471
= 17 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 89
imp 1231 14472
imp 14473 89
imp 14474 89
imp 386 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 10655 7916
imp 1224 14484
imp 11193 104
imp 1575 14486
all 14487
spec 581 254 4166
spec 14488 5 14489
spec 14485 112 14490
mp 1259 14491 4166
mp 14483 14492 4166
subst 4210 5 112 14493 4247
= 9493 14458
= 112 0
imp 2382 14496
= 11977 17
imp 14498 89
imp 1156 14499
imp 14500 89
imp 14501 89
imp 2414 14502
imp 14503 89
imp 14504 89
imp 1662 14505
imp 14506 89
imp 14507 89
imp 2390 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 2388 14522
imp 14523 89
imp 14497 14524
imp 14525 89
imp 14526 89
imp 2378 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 3972 104
imp 14379 14533
imp 4018 2283
imp 4062 2291
imp 14536 89
imp 14537 89
imp 1662 14538
imp 14539 89
imp 14540 89
imp 4026 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 4024 14555
imp 14556 89
imp 14535 14557
imp 14558 89
imp 14559 89
imp 4014 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 4092 104
imp 14565 14566
all 14567
imp 4482 89
all 14569
imp 14570 89
= 442 2389
imp 14571 14572
+ 4481 1
= 14574 51
imp 14575 89
all 14576
imp 14577 89
imp 14578 191
imp 14579 89
imp 14573 14580
imp 14581 89
imp 14582 2316
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14582 2350
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 104
imp 14587 14593
all 14594
all 14595
spec 2360 471 4166
spec 14596 254 14597
spec 14568 1 14598
spec 14534 17 14599
mp 2444 14600 4166
mp 14532 14601 4166
subst 13472 1 17 14602 13523
refl 671
law 14604
subst 14495 17 1 14603 14605
subst 14459 112 5 14494 14606
subst 8981 59 671 14607 4166
intro 14608
mp 1469 4166 4166
intro 14610
intro 14611
mp 2445 4166 14612
intro 14613
dne 14614
mp 1469 14609 14615
intro 14616
mp 2444 4166 4166
intro 14618
intro 14619
mp 2445 4166 14620
intro 14621
dne 14622
mp 2444 14617 14623
intro 14624
mp 2446 4166 4166
intro 14626
intro 14627
mp 2448 4166 14628
intro 14629
dne 14630
mp 2446 14625 14631
intro 14632
mp 1259 4166 4166
intro 14634
intro 14635
mp 2448 4166 14636
intro 14637
dne 14638
mp 1259 14633 14639
intro 14640
mp 2449 14641 4166
mp 14457 4166 14642
intro 14643
gen 14644
mp 2451 4166 14645
intro 14646
dne 14647
mp 14456 4166 14648
intro 14649
gen 14650
mp 2454 4166 14651
intro 14652
dne 14653
intro 14654
intro 14655
intro 14656
gen 14657
gen 14658
gen 14659
gen 14660
gen 14661
mp 2544 14455 14662
intro 14663
imp 810 14496
= 2481 254
imp 2506 14502
imp 14667 89
imp 14668 89
imp 1794 14669
imp 14670 89
imp 14671 89
imp 14666 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 8759 14686
imp 14687 89
imp 14665 14688
imp 14689 89
imp 810 191
imp 1794 2623
imp 14692 89
imp 14693 89
imp 14666 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 8759 14708
imp 14709 89
imp 14691 14710
imp 14711 89
imp 14712 3997
imp 14690 14713
imp 6731 1316
imp 1224 2570
imp 14716 89
imp 14717 89
imp 6737 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 6736 14732
imp 14733 89
imp 14715 14734
imp 14735 89
imp 6758 104
imp 14736 14737
all 14738
spec 1442 1 4166
spec 1441 112 14740
spec 14739 17 14741
spec 14714 5 14742
mp 2315 14743 4166
imp 2474 2283
imp 2506 2291
imp 14746 89
imp 14747 89
imp 1662 14748
imp 14749 89
imp 14750 89
imp 2482 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 2480 14765
imp 14766 89
imp 14745 14767
imp 14768 89
imp 14769 89
imp 2470 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 2561 14496
imp 1122 14502
imp 14777 89
imp 14778 89
imp 1662 14779
imp 14780 89
imp 14781 89
imp 2567 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 2566 14796
imp 14797 89
imp 14776 14798
imp 14799 89
imp 14800 89
imp 2557 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 2470 14769
imp 14806 14807
all 14348
imp 4187 2316
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 7708 2236
imp 14814 14815
all 14816
all 14817
spec 2326 127 4166
spec 14818 112 14819
spec 14809 5 14820
spec 14808 1 14821
mp 14775 14822 4166
mp 2278 14823 4166
mp 2349 14744 14824
intro 14825
mp 2315 4166 4166
intro 14827
intro 14828
mp 2317 4166 14829
intro 14830
dne 14831
mp 2315 14826 14832
intro 14833
mp 2278 4166 4166
intro 14835
intro 14836
mp 2317 4166 14837
intro 14838
dne 14839
mp 2278 14834 14840
intro 14841
mp 2318 14842 4166
mp 37 4166 14843
intro 14844
gen 14845
mp 2320 4166 14846
intro 14847
dne 14848
intro 14849
intro 14850
gen 14851
gen 14852
gen 14853
gen 14854
mp 2361 14664 14855
intro 14856
= 169 127
imp 14858 89
all 14859
imp 14860 89
imp 14861 2283
= 1515 254
imp 1794 2294
imp 14864 89
imp 14865 89
imp 14863 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 13962 14880
imp 14881 89
imp 14862 14882
imp 14883 89
imp 2474 14496
imp 1662 14669
imp 14886 89
imp 14887 89
imp 2482 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 2480 14902
imp 14903 89
imp 14885 14904
imp 14905 89
= 6663 1769
imp 2268 14907
imp 2274 1316
imp 14909 89
imp 14908 14910
imp 14911 89
= 6663 1992
imp 2460 14913
imp 2466 1316
imp 14915 89
imp 14914 14916
imp 14917 89
imp 2470 104
imp 14918 14919
= 6663 2456
imp 2547 14921
imp 2553 1316
imp 14923 89
imp 14922 14924
imp 14925 89
imp 2557 104
imp 14926 14927
all 14928
= 18 2367
imp 7276 14930
= 2370 112
imp 14932 89
all 14933
imp 14934 89
imp 14935 1316
imp 14936 89
imp 14931 14937
imp 14938 89
imp 7276 7883
imp 14935 191
imp 14941 89
imp 14940 14942
imp 14943 89
imp 14944 104
imp 14939 14945
all 14946
all 14947
spec 2263 1769 4166
spec 14948 51 14949
spec 14929 1 14950
spec 14920 5 14951
mp 2278 14952 4166
mp 14912 14953 4166
subst 14906 1 5 14954 4166
intro 14955
mp 2315 14956 14832
intro 14957
mp 2278 14958 14840
intro 14959
mp 2318 14960 4166
mp 14884 4166 14961
intro 14962
gen 14963
mp 2320 4166 14964
intro 14965
dne 14966
intro 14967
intro 14968
gen 14969
gen 14970
gen 14971
gen 14972
mp 2327 14857 14973
intro 14974
imp 132 89
= 18 25
= 8362 13
= 112 5
imp 14978 14979
all 14980
spec 46 5 4166
spec 14981 1 14982
spec 44 17 14983
= 2202 1
= 1 135
imp 2480 89
imp 14987 8707
spec 206 112 4166
spec 14988 17 14989
mp 14976 14990 4166
mp 1321 8795 14991
refl 25
law 14993
subst 14986 25 112 14992 14994
mp 2249 4166 4166
intro 14996
intro 14997
mp 2252 4166 14998
intro 14999
dne 15000
mp 1321 15001 14991
subst 14985 112 25 14995 15002
mp 14977 14984 15003
mp 104 4166 15004
intro 15005
mp 2255 4166 4166
intro 15007
intro 15008
mp 2257 4166 15009
intro 15010
dne 15011
mp 132 15012 4166
subst 13472 1 0 15013 13523
mp 2250 4166 4166
intro 15015
intro 15016
mp 2252 4166 15017
intro 15018
dne 15019
mp 132 15020 4166
subst 7916 0 1 15014 15021
mp 104 4166 15022
intro 15023
mp 14976 15006 15024
intro 15025
dne 15026
intro 15027
intro 15028
gen 15029
gen 15030
gen 15031
gen 15032
mp 2264 14975 15033
intro 15034
imp 2203 89
all 15036
imp 15037 89
= 442 18
imp 15038 15039
+ 2202 1
= 15041 51
imp 15042 89
all 15043
imp 15044 89
imp 15045 191
imp 15046 89
imp 15040 15047
imp 15048 89
imp 15049 89
all 15050
= 25 1769
imp 15052 89
all 15053
imp 15054 89
= 8 2202
imp 15055 15056
= 2205 17
imp 15058 89
all 15059
imp 15060 89
imp 15061 191
imp 15062 89
imp 15057 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
spec 243 8 4166
spec 15068 51 15069
imp 13568 89
imp 962 191
= 1322 254
imp 1794 1416
imp 15074 89
imp 15075 89
imp 15073 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 117 15090
imp 15091 89
imp 15072 15092
imp 15093 89
imp 15094 89
all 15095
spec 2196 1 4166
spec 2195 5 15097
imp 2536 89
all 15099
imp 15100 89
spec 15099 1 4166
= 6663 2202
imp 2201 15103
imp 2209 1316
imp 15105 89
imp 15104 15106
imp 15107 89
imp 15108 15095
imp 15109 89
spec 2353 5 4166
mp 15108 4166 4166
mp 15094 15112 4166
intro 15113
mp 15110 15111 15114
intro 15115
mp 2355 15102 15116
intro 15117
mp 15101 4166 15118
intro 15119
gen 15120
mp 15096 15098 15121
intro 15122
dne 15123
mp 15071 4166 15124
intro 15125
gen 15126
mp 15051 15070 15127
intro 15128
dne 15129
gen 15130
gen 15131
mp 2247 15035 15132
intro 15133
s 275
+ 15135 1
= 15136 17
imp 15137 89
all 15138
imp 15139 89
imp 15140 191
= 25 275
imp 15142 89
all 15143
imp 15144 89
= 1187 472
= 1056 2078
imp 15147 89
all 15148
imp 15149 89
+ 2083 254
= 17 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15150 15156
imp 15157 89
imp 15158 89
imp 2075 15159
imp 15160 89
imp 15161 89
imp 386 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 1285
imp 15171 89
imp 15172 89
imp 15146 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15145 15187
imp 15188 89
imp 15141 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
all 15194
imp 2196 15195
all 15196
imp 602 191
= 25 0
imp 15199 89
all 15200
imp 15201 89
= 1187 0
= 1056 373
imp 15204 89
all 15205
imp 15206 89
+ 378 254
= 17 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15207 15213
imp 15214 89
imp 15215 89
imp 413 15216
imp 15217 89
imp 15218 89
imp 386 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 1285
imp 15228 89
imp 15229 89
imp 15203 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15202 15244
imp 15245 89
imp 15198 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
all 15251
ind 2196
imp 606 1767
imp 216 89
all 15255
imp 15256 89
imp 15227 1827
imp 15258 89
imp 15259 89
imp 7382 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15257 15274
imp 15275 89
imp 15254 15276
imp 15277 89
spec 15249 0 4166
imp 606 15278
spec 1850 0 4166
spec 15280 1 15281
imp 11158 606
imp 97 15283
spec 210 0 4166
spec 15284 1 15285
spec 97 1 4166
mp 97 15286 15287
refl 0
law 15289
subst 191 0 1 4166 15290
mp 191 4166 15291
intro 15292
mp 11158 15288 15293
mp 606 15282 15294
mp 15278 15279 15295
intro 15296
mp 15251 4166 15297
intro 15298
imp 606 1625
imp 15227 2035
imp 15301 89
imp 15302 89
imp 7382 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15257 15317
imp 15318 89
imp 15300 15319
imp 15320 89
spec 15249 51 4166
subst 13472 1 0 4166 13523
spec 1716 0 4166
subst 15321 0 1 15323 15324
mp 15321 15322 15325
intro 15326
mp 15251 4166 15327
intro 15328
mp 192 15299 15329
intro 15330
dne 15331
gen 15332
mp 15252 15253 15333
spec 198 1 4166
mp 192 15335 4166
= 2128 112
imp 15337 89
all 15338
imp 15339 89
imp 15340 191
= 113 252
imp 15342 89
all 15343
imp 15344 89
= 1322 1032
imp 2162 1416
imp 15347 89
imp 15348 89
imp 15346 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 15345 15363
imp 15364 89
imp 15341 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
= 253 17
imp 15371 89
all 15372
imp 15373 89
imp 15374 191
= 1187 508
imp 1358 1285
imp 15377 89
imp 15378 89
imp 15376 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 13957 15393
imp 15394 89
imp 15375 15395
imp 15396 89
imp 15397 89
all 15398
= 1056 17
imp 15400 89
all 15401
imp 15402 89
imp 15403 191
= 1187 912
imp 1551 1285
imp 15406 89
imp 15407 89
imp 15405 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 8754 15422
imp 15423 89
imp 15404 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
spec 15429 1 4166
= 1950 127
imp 15431 89
all 15432
imp 15433 89
imp 15434 191
= 128 255
imp 15436 89
all 15437
imp 15438 89
= 1515 1232
imp 1991 1578
imp 15441 89
imp 15442 89
imp 15440 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15439 15457
imp 15458 89
imp 15435 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
= 1056 275
imp 15465 89
all 15466
imp 15467 89
imp 15468 191
= 2067 912
imp 1551 2106
imp 15471 89
imp 15472 89
imp 15470 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 2614 15487
imp 15488 89
imp 15469 15489
imp 15490 89
imp 15491 89
all 15492
imp 13460 89
all 15494
imp 15495 89
spec 15496 6 4166
= 10822 254
imp 15498 89
all 15499
imp 15500 89
imp 15501 191
= 2476 472
imp 15503 89
all 15504
imp 15505 89
= 2481 1197
imp 10856 2623
imp 15508 89
imp 15509 89
imp 15507 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15506 15524
imp 15525 89
imp 15502 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15434 216
imp 1575 1998
imp 15533 89
imp 15534 89
imp 1991 15535
imp 15536 89
imp 15537 89
imp 15440 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15439 15552
imp 15553 89
imp 15532 15554
imp 15555 89
spec 15529 8 4166
= 10822 5
imp 15558 89
all 15559
imp 15560 89
= 18 0
imp 15561 15562
= 8 472
imp 15564 89
all 15565
imp 15566 89
= 1769 1197
* 59 2456
= 15569 17
imp 15570 89
imp 1156 15571
imp 15572 89
imp 15573 89
imp 1818 15574
imp 15575 89
imp 15576 89
imp 10856 15577
imp 15578 89
imp 15579 89
imp 15568 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15567 15594
imp 15595 89
imp 15563 15596
imp 15597 89
subst 5669 112 168 4166 6121
= 1056 112
imp 15600 89
all 15601
imp 15602 89
imp 15603 1316
= 113 254
imp 15605 89
all 15606
imp 15607 89
= 1322 912
imp 1551 1391
imp 15610 89
imp 15611 89
imp 15609 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15608 15626
imp 15627 89
imp 15604 15628
imp 15629 89
= 3072 127
imp 15631 89
all 15632
imp 15633 89
imp 15634 2283
= 128 471
imp 15636 89
all 15637
imp 15638 89
= 1515 945
imp 3106 2294
imp 15641 89
imp 15642 89
imp 15640 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15639 15657
imp 15658 89
imp 15635 15659
imp 15660 89
= 3072 252
imp 15662 89
all 15663
imp 15664 89
imp 15665 191
= 1888 945
imp 3106 1927
imp 15668 89
imp 15669 89
imp 15667 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 14220 15684
imp 15685 89
imp 15666 15686
imp 15687 89
= 10822 252
imp 15689 89
all 15690
imp 15691 89
imp 15692 15199
= 253 472
imp 15694 89
all 15695
imp 15696 89
= 1888 1197
* 59 4518
= 15699 17
imp 15700 89
imp 1156 15701
imp 15702 89
imp 15703 89
imp 1924 15704
imp 15705 89
imp 15706 89
imp 10856 15707
imp 15708 89
imp 15709 89
imp 15698 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15697 15724
imp 15725 89
imp 15693 15726
imp 15727 89
imp 15688 15728
imp 15661 15729
= 1033 254
imp 15731 89
all 15732
imp 15733 89
imp 15734 1316
= 2476 508
imp 15736 89
all 15737
imp 15738 89
= 2481 1046
imp 1085 2509
imp 15741 89
imp 15742 89
imp 15740 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15739 15757
imp 15758 89
imp 15735 15759
imp 15760 89
= 1033 255
imp 15762 89
all 15763
imp 15764 89
imp 15765 191
= 7939 1046
imp 1085 7978
imp 15768 89
imp 15769 89
imp 15767 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 14262 15784
imp 15785 89
imp 15766 15786
imp 15787 89
= 10910 255
imp 15789 89
all 15790
imp 15791 89
imp 15792 216
= 1056 1032
imp 15794 89
all 15795
imp 15796 89
= 7939 1331
imp 5919 1998
imp 15799 89
imp 15800 89
imp 10940 15801
imp 15802 89
imp 15803 89
imp 15798 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15797 15818
imp 15819 89
imp 15793 15820
imp 15821 89
imp 15788 15822
imp 15761 15823
all 15824
imp 7654 1316
= 113 912
imp 15827 89
all 15828
imp 15829 89
= 1322 1189
imp 8481 1391
imp 15832 89
imp 15833 89
imp 15831 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15830 15848
imp 15849 89
imp 15826 15850
imp 15851 89
= 5692 275
imp 15853 89
all 15854
imp 15855 89
imp 15856 191
= 2067 1189
imp 8481 2106
imp 15859 89
imp 15860 89
imp 15858 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 7835 15875
imp 15876 89
imp 15857 15877
imp 15878 89
+ 7394 1
= 15880 275
imp 15881 89
all 15882
imp 15883 89
imp 15884 216
= 2067 1524
imp 12113 2165
imp 15887 89
imp 15888 89
imp 15886 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 7649 15903
imp 15904 89
imp 15885 15905
imp 15906 89
imp 15879 15907
imp 15852 15908
all 15909
all 15910
spec 2191 127 4166
spec 15911 17 15912
spec 15825 5 15913
spec 15730 1 15914
mp 15630 15915 4166
mp 15491 15916 4166
subst 15598 168 112 15599 15917
mp 15556 15557 15918
intro 15919
mp 15531 4166 15920
intro 15921
gen 15922
mp 15493 15497 15923
intro 15924
dne 15925
mp 15464 4166 15926
intro 15927
gen 15928
mp 15399 15430 15929
intro 15930
dne 15931
mp 15370 4166 15932
intro 15933
gen 15934
mp 196 15336 15935
intro 15936
dne 15937
mp 15194 4166 15938
intro 15939
+ 394 1
= 15941 5
imp 15942 89
all 15943
imp 15944 89
imp 15945 1625
= 8 168
imp 15947 89
all 15948
imp 15949 89
= 1769 255
= 1056 7396
imp 15952 89
all 15953
imp 15954 89
+ 7401 254
= 17 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15955 15961
imp 15962 89
imp 15963 89
imp 7393 15964
imp 15965 89
imp 15966 89
imp 386 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15975 2035
imp 15976 89
imp 15977 89
imp 15951 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15950 15992
imp 15993 89
imp 15946 15994
imp 15995 89
spec 15192 51 4166
= 15136 5
imp 15998 89
all 15999
imp 16000 89
imp 16001 1625
= 8 275
imp 16003 89
all 16004
imp 16005 89
= 1769 472
imp 15170 2035
imp 16008 89
imp 16009 89
imp 16007 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16006 16024
imp 16025 89
imp 16002 16026
imp 16027 89
spec 1716 6 4166
subst 16028 0 1 15323 16029
mp 15996 15997 16030
intro 16031
mp 15194 4166 16032
intro 16033
mp 192 15940 16034
intro 16035
dne 16036
gen 16037
intro 16038
gen 16039
mp 15197 15334 16040
mp 2197 15134 16041
intro 16042
imp 13695 89
= 17 112
imp 16045 89
imp 3997 89
= 253 5
imp 16048 89
all 16049
imp 16050 89
imp 16047 16051
imp 858 16052
spec 210 17 4166
spec 16053 112 16054
mp 1321 16055 11112
subst 4526 17 112 4166 5474
mp 13695 4166 16057
intro 16058
mp 16046 16056 16059
imp 1954 15562
imp 1924 15574
imp 16062 89
imp 16063 89
imp 1991 16064
imp 16065 89
imp 16066 89
imp 1956 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 259 16081
imp 16082 89
imp 16061 16083
imp 16084 89
imp 1882 1316
imp 1924 1388
imp 16087 89
imp 16088 89
imp 1551 16089
imp 16090 89
imp 16091 89
imp 1889 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 1887 16106
imp 16107 89
imp 16086 16108
imp 16109 89
+ 252 5
= 16111 254
imp 3076 14496
imp 3106 14669
imp 16114 89
imp 16115 89
imp 3082 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 3081 16130
imp 16131 89
imp 16113 16132
imp 16133 89
= 3072 255
imp 16135 89
all 16136
imp 16137 89
imp 16138 191
= 1056 471
imp 16140 89
all 16141
imp 16142 89
= 7939 945
imp 3106 7978
imp 16145 89
imp 16146 89
imp 16144 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16143 16161
imp 16162 89
imp 16139 16163
imp 16164 89
= 113 0
imp 10826 16166
* 59 6576
= 16168 17
imp 16169 89
imp 1156 16170
imp 16171 89
imp 16172 89
imp 5919 16173
imp 16174 89
imp 16175 89
imp 10856 16176
imp 16177 89
imp 16178 89
imp 10832 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 10831 16193
imp 16194 89
imp 16167 16195
imp 16196 89
imp 16165 16197
imp 16134 16198
imp 16112 16199
+ 255 17
= 16201 471
= 1033 472
imp 16203 89
all 16204
imp 16205 89
imp 16206 191
= 3072 508
imp 16208 89
all 16209
imp 16210 89
= 3228 1046
imp 1085 8073
imp 16213 89
imp 16214 89
imp 16212 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16211 16229
imp 16230 89
imp 16207 16231
imp 16232 89
= 10910 472
imp 16234 89
all 16235
imp 16236 89
imp 16237 216
= 3072 1032
imp 16239 89
all 16240
imp 16241 89
= 3228 1331
imp 3265 1998
imp 16244 89
imp 16245 89
imp 10940 16246
imp 16247 89
imp 16248 89
imp 16243 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16242 16263
imp 16264 89
imp 16238 16265
imp 16266 89
imp 16233 16267
imp 9021 16268
imp 16202 16269
all 16270
+ 472 17
= 16272 508
imp 8451 1316
imp 8481 2417
imp 16275 89
imp 16276 89
imp 8457 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 8456 16291
imp 16292 89
imp 16274 16293
imp 16294 89
= 5692 1032
imp 16296 89
all 16297
imp 16298 89
imp 16299 191
= 1033 912
imp 16301 89
all 16302
imp 16303 89
= 7446 1189
imp 8481 7580
imp 16306 89
imp 16307 89
imp 16305 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16304 16322
imp 16323 89
imp 16300 16324
imp 16325 89
= 15880 1032
imp 16327 89
all 16328
imp 16329 89
imp 16330 216
= 1033 1232
imp 16332 89
all 16333
imp 16334 89
= 7446 1524
imp 7482 1998
imp 16337 89
imp 16338 89
imp 12113 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16335 16356
imp 16357 89
imp 16331 16358
imp 16359 89
imp 16326 16360
imp 16295 16361
imp 16273 16362
all 16363
all 16364
= 1852 912
= 5795 127
imp 16367 89
all 16368
imp 16369 89
imp 16370 1316
= 128 945
imp 16372 89
all 16373
imp 16374 89
= 1515 1094
imp 8551 1857
imp 16377 89
imp 16378 89
imp 16376 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16375 16393
imp 16394 89
imp 16371 16395
imp 16396 89
= 5795 252
imp 16398 89
all 16399
imp 16400 89
imp 16401 191
= 253 945
imp 16403 89
all 16404
imp 16405 89
= 1888 1094
imp 8551 1927
imp 16408 89
imp 16409 89
imp 16407 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16406 16424
imp 16425 89
imp 16402 16426
imp 16427 89
= 11702 252
imp 16429 89
all 16430
imp 16431 89
imp 16432 216
= 253 1197
imp 16434 89
all 16435
imp 16436 89
= 1888 1095
imp 11737 2001
imp 16439 89
imp 16440 89
imp 16438 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16437 16455
imp 16456 89
imp 16433 16457
imp 16458 89
imp 16428 16459
imp 16397 16460
imp 16366 16461
all 16462
all 16463
all 16464
spec 2029 127 4166
spec 16465 112 16466
spec 16365 1 16467
spec 16271 17 16468
spec 16200 5 16469
mp 2063 16470 4166
mp 10772 16471 4166
mp 16110 16472 4166
mp 16085 4166 16473
intro 16474
gen 16475
mp 2065 16060 16476
intro 16477
dne 16478
mp 2186 4166 16479
intro 16480
= 1 18
= 13 51
= 414 112
imp 16484 89
all 16485
imp 16486 89
imp 16487 1625
= 113 112
imp 16489 89
all 16490
imp 16491 89
= 1322 471
imp 1382 1692
imp 16494 89
imp 16495 89
imp 1224 16496
imp 16497 89
imp 16498 89
imp 16493 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16492 16513
imp 16514 89
imp 16488 16515
imp 16516 89
imp 16487 1316
imp 1224 1391
imp 16519 89
imp 16520 89
imp 16493 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16492 16535
imp 16536 89
imp 16518 16537
imp 16538 89
= 253 127
imp 16540 89
all 16541
imp 16542 89
imp 16543 2283
= 128 127
imp 16545 89
all 16546
imp 16547 89
= 1515 508
imp 1358 2294
imp 16550 89
imp 16551 89
imp 16549 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16548 16566
imp 16567 89
imp 16544 16568
imp 16569 89
imp 16543 191
imp 1358 1578
imp 16572 89
imp 16573 89
imp 16549 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16548 16588
imp 16589 89
imp 16571 16590
imp 16591 89
imp 16592 7916
imp 16570 16593
= 1056 254
imp 16595 89
all 16596
imp 16597 89
imp 16598 1316
= 2476 254
imp 16600 89
all 16601
imp 16602 89
= 2481 912
imp 1551 2509
imp 16605 89
imp 16606 89
imp 16604 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16603 16621
imp 16622 89
imp 16599 16623
imp 16624 89
imp 16598 191
imp 1551 2623
imp 16627 89
imp 16628 89
imp 16604 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16603 16643
imp 16644 89
imp 16626 16645
imp 16646 89
imp 16647 104
imp 16625 16648
all 16649
imp 8197 1316
= 113 471
imp 16652 89
all 16653
imp 16654 89
= 1322 945
imp 3106 1391
imp 16657 89
imp 16658 89
imp 16656 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
imp 16655 16673
imp 16674 89
imp 16651 16675
imp 16676 89
imp 8197 191
imp 3106 1416
imp 16679 89
imp 16680 89
imp 16656 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16655 16695
imp 16696 89
imp 16678 16697
imp 16698 89
imp 16699 104
imp 16677 16700
all 16701
all 16702
spec 1442 17 4166
spec 16703 17 16704
spec 16650 5 16705
spec 16594 51 16706
subst 2315 112 17 4166 4166
mp 16539 16707 16708
spec 2056 17 4166
mp 16517 16709 16710
subst 4210 5 51 16711 4247
= 442 51
imp 1948 191
imp 1882 16714
spec 13463 168 13464
spec 16715 1 16716
subst 5669 112 17 4166 6121
spec 92 168 4166
subst 8163 17 112 16718 16719
mp 2061 16717 16720
mp 2127 16721 4166
subst 13472 1 0 16722 13523
add0 51
law 16724
subst 16713 0 1 16723 16725
subst 16483 51 5 16712 16726
refl 8
law 16728
subst 16482 8 51 16727 16729
imp 8163 1625
= 1888 127
imp 1924 1692
imp 16733 89
imp 16734 89
imp 1662 16735
imp 16736 89
imp 16737 89
imp 16732 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16051 16752
imp 16753 89
imp 16731 16754
imp 16755 89
= 275 193
subst 16757 17 112 16718 11008
spec 2056 168 4166
subst 16756 168 275 16758 16759
subst 10794 51 8 16730 16760
mp 2186 4166 16761
intro 16762
mp 16044 16481 16763
intro 16764
dne 16765
mp 2186 4166 16766
intro 16767
= 13 0
= 2 0
= 113 275
imp 16771 89
all 16772
imp 16773 89
imp 858 8702
imp 1509 16775
imp 108 3227
imp 13433 16777
all 16778
spec 125 275 4166
spec 16779 17 16780
spec 16776 168 16781
mp 1315 16782 4166
spec 102 17 4166
mp 16774 16783 16784
mp 2061 16717 16785
mp 2127 16786 4166
subst 13472 1 0 16787 13523
add0 0
law 16789
subst 16770 0 1 16788 16790
subst 16769 0 5 13469 16791
subst 16482 8 0 16792 16729
imp 10975 1767
imp 1991 1827
imp 16795 89
imp 16796 89
imp 10981 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 10980 16811
imp 16812 89
imp 16794 16813
imp 16814 89
imp 10975 16815
spec 1850 275 4166
spec 16816 168 16817
mp 2132 16818 13519
subst 10794 0 8 16793 16819
mp 2186 4166 16820
intro 16821
mp 11107 16768 16822
intro 16823
dne 16824
intro 16825
intro 16826
gen 16827
gen 16828
gen 16829
gen 16830
mp 2192 16043 16831
intro 16832
= 169 17
imp 16834 89
all 16835
imp 16836 89
imp 16837 1625
= 25 17
imp 16839 89
all 16840
imp 16841 89
= 1187 254
imp 1259 1692
imp 16844 89
imp 16845 89
imp 1794 16846
imp 16847 89
imp 16848 89
imp 16843 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16842 16863
imp 16864 89
imp 16838 16865
imp 16866 89
* 52 51
= 16868 1
= 6703 5
= 8368 17
= 1687 5
imp 16872 16517
imp 438 16873
imp 577 16874
imp 577 16875
imp 16871 16876
= 4204 112
imp 16543 1625
imp 1575 1692
imp 16880 89
imp 16881 89
imp 1358 16882
imp 16883 89
imp 16884 89
imp 16549 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16548 16899
imp 16900 89
imp 16879 16901
imp 16902 89
imp 1688 16903
imp 438 16904
imp 1505 16905
imp 13635 16906
imp 16878 16907
all 16908
= 2667 127
imp 16598 1625
imp 2506 1692
imp 16912 89
imp 16913 89
imp 1551 16914
imp 16915 89
imp 16916 89
imp 16604 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16603 16931
imp 16932 89
imp 16911 16933
imp 16934 89
imp 1688 16935
imp 438 16936
imp 1818 16937
imp 1662 16938
imp 16910 16939
all 16940
all 16941
= 3072 471
imp 16943 89
all 16944
imp 16945 89
imp 16946 1625
= 1040 471
imp 16948 89
all 16949
imp 16950 89
= 1045 945
imp 1122 1692
imp 16953 89
imp 16954 89
imp 3106 16955
imp 16956 89
imp 16957 89
imp 16952 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16951 16972
imp 16973 89
imp 16947 16974
imp 16975 89
imp 1688 16976
imp 1156 16977
imp 1259 16978
imp 1794 16979
imp 16843 16980
all 16981
all 16982
all 16983
= 1033 508
imp 16985 89
all 16986
imp 16987 89
imp 16988 1038
= 2384 508
imp 16990 89
all 16991
imp 16992 89
= 2389 1046
imp 2414 1162
imp 16995 89
imp 16996 89
imp 1085 16997
imp 16998 89
imp 16999 89
imp 16994 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 16993 17014
imp 17015 89
imp 16989 17016
imp 17017 89
imp 1261 17018
imp 1156 17019
imp 1382 17020
imp 1224 17021
imp 16493 17022
all 17023
all 17024
all 17025
all 17026
= 5692 471
imp 17028 89
all 17029
imp 17030 89
imp 17031 1038
= 1040 912
imp 17033 89
all 17034
imp 17035 89
= 1045 1189
imp 8481 1165
imp 17038 89
imp 17039 89
imp 17037 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17036 17054
imp 17055 89
imp 17032 17056
imp 17057 89
imp 1261 17058
imp 1156 17059
imp 1259 17060
imp 1358 17061
imp 15376 17062
all 17063
all 17064
all 17065
all 17066
all 17067
spec 1619 5 4166
spec 17068 5 17069
spec 17027 51 17070
spec 16984 0 17071
spec 16942 1 17072
spec 16909 1 17073
spec 16877 51 17074
add0 5
law 17076
mp 16870 17075 17077
mp 994 17078 4166
mp 994 17079 4166
mp 598 17080 4166
* 9507 51
= 17082 1
= 17082 52
refl 16868
law 17085
subst 17084 52 1 9921 17086
subst 17083 52 1 9921 17087
mp 16869 17081 17088
mp 16867 4166 17089
intro 17090
gen 17091
mp 1026 13563 17092
intro 17093
dne 17094
gen 17095
mp 2057 16833 17096
intro 17097
imp 10826 15562
imp 5919 15574
imp 17100 89
imp 17101 89
imp 10856 17102
imp 17103 89
imp 17104 89
imp 10832 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 10831 17119
imp 17120 89
imp 17099 17121
imp 17122 89
imp 16237 6637
* 59 2367
= 17125 17
imp 17126 89
imp 1156 17127
imp 17128 89
imp 17129 89
imp 3265 17130
imp 17131 89
imp 17132 89
imp 10940 17133
imp 17134 89
imp 17135 89
imp 16243 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 16242 17150
imp 17151 89
imp 17124 17152
imp 17153 89
imp 16330 7382
* 59 2362
= 17156 17
imp 17157 89
imp 1156 17158
imp 17159 89
imp 17160 89
imp 7482 17161
imp 17162 89
imp 17163 89
imp 12113 17164
imp 17165 89
imp 17166 89
imp 16336 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 16335 17181
imp 17182 89
imp 17155 17183
imp 17184 89
* 255 1
* 1130 17186
* 17187 1769
= 17188 11270
s 11267
+ 17190 1
= 17191 7396
imp 17192 89
all 17193
imp 17194 89
+ 7401 11267
= 17 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
imp 17203 89
imp 7393 17204
imp 17205 89
imp 17206 89
imp 386 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
s 11268
+ 17216 1
= 17217 2078
imp 17218 89
all 17219
imp 17220 89
+ 2083 11268
= 17 17222
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 17221 17227
imp 17228 89
imp 17229 89
imp 2075 17230
imp 17231 89
imp 17232 89
imp 386 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
+ 472 255
= 17242 1032
+ 1032 472
= 17244 1232
= 414 2078
imp 17246 89
all 17247
imp 17248 89
+ 2083 112
= 17 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 17249 17255
imp 17256 89
imp 17257 89
imp 2075 17258
imp 17259 89
imp 17260 89
imp 386 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
* 11270 1
* 17270 1992
= 17271 11267
= 1992 0
imp 11706 17273
* 59 3315
= 17275 17
imp 17276 89
imp 1156 17277
imp 17278 89
imp 17279 89
imp 5733 17280
imp 17281 89
imp 17282 89
imp 11737 17283
imp 17284 89
imp 17285 89
imp 11713 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 11712 17300
imp 17301 89
imp 17274 17302
imp 17303 89
imp 17272 17304
imp 17269 17305
imp 11672 17306
imp 11699 17307
imp 17245 17308
+ 1232 1032
= 17310 1197
= 414 1899
imp 17312 89
all 17313
imp 17314 89
+ 1904 112
= 17 17316
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
imp 17315 17321
imp 17322 89
imp 17323 89
imp 1896 17324
imp 17325 89
imp 17326 89
imp 386 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
= 15569 11268
= 2456 0
imp 11772 17337
* 59 4000
= 17339 17
imp 17340 89
imp 1156 17341
imp 17342 89
imp 17343 89
imp 5837 17344
imp 17345 89
imp 17346 89
imp 11803 17347
imp 17348 89
imp 17349 89
imp 11779 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 11778 17364
imp 17365 89
imp 17338 17366
imp 17367 89
imp 17336 17368
imp 17335 17369
imp 5919 17370
imp 11862 17371
imp 17311 17372
all 17373
+ 1197 1232
= 17375 1331
= 414 1966
imp 17377 89
all 17378
imp 17379 89
+ 1971 112
= 17 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 17388 89
imp 1963 17389
imp 17390 89
imp 17391 89
imp 386 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
= 2367 0
imp 11875 17401
* 59 4290
= 17403 17
imp 17404 89
imp 1156 17405
imp 17406 89
imp 17407 89
imp 5982 17408
imp 17409 89
imp 17410 89
imp 11917 17411
imp 17412 89
imp 17413 89
imp 11882 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 11881 17428
imp 17429 89
imp 17402 17430
imp 17431 89
imp 17126 17432
imp 17400 17433
imp 3265 17434
imp 10940 17435
imp 17376 17436
all 17437
all 17438
= 2362 0
imp 11989 17440
* 59 5510
= 17442 17
imp 17443 89
imp 1156 17444
imp 17445 89
imp 17446 89
imp 12057 17447
imp 17448 89
imp 17449 89
imp 12033 17450
imp 17451 89
imp 17452 89
imp 11997 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 11995 17467
imp 17468 89
imp 17441 17469
imp 17470 89
imp 17157 17471
imp 1156 17472
imp 7482 17473
imp 12113 17474
imp 16336 17475
all 17476
all 17477
all 17478
imp 12125 1038
imp 12193 1162
imp 17481 89
imp 17482 89
imp 12169 17483
imp 17484 89
imp 17485 89
imp 12133 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 12131 17500
imp 17501 89
imp 17480 17502
imp 17503 89
imp 1261 17504
imp 1156 17505
imp 5733 17506
imp 11737 17507
imp 11713 17508
all 17509
all 17510
all 17511
all 17512
= 1187 1058
= 12232 471
imp 17515 89
all 17516
imp 17517 89
imp 17518 1038
= 1040 3230
imp 17520 89
all 17521
imp 17522 89
= 1045 5802
imp 12280 1165
imp 17525 89
imp 17526 89
imp 17524 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17523 17541
imp 17542 89
imp 17519 17543
imp 17544 89
imp 1261 17545
imp 1156 17546
imp 1259 17547
imp 11803 17548
imp 17514 17549
all 17550
all 17551
all 17552
all 17553
all 17554
spec 1619 1032 4166
spec 17555 472 17556
spec 17513 1769 17557
spec 17479 255 17558
spec 17439 11270 17559
spec 17374 1130 17560
spec 17309 17186 17561
= 17244 1
+ 472 254
s 17564
+ 1032 471
s 17566
= 17567 193
refl 17565
law 17569
subst 17568 17564 508 4166 17570
+ 254 471
+ 51 17572
+ 51 17573
= 1 17567
= 17567 1
+ 17573 51
+ 51 6135
+ 17578 51
= 17579 1
+ 17572 51
+ 51 17581
+ 6135 51
+ 51 17583
= 17584 442
= 17583 1
+ 254 5360
+ 471 442
+ 51 1040
= 17588 17589
+ 508 8
+ 5 2384
= 17591 17592
all 17593
spec 34 254 4166
spec 17594 51 17595
spec 17590 471 17596
+ 254 2802
+ 471 2804
= 17599 1040
refl 17598
law 17601
subst 17600 2802 5360 5378 17602
+ 6135 1
+ 471 2384
= 17604 17605
+ 11420 1
= 17607 17591
all 17608
spec 23 254 4166
spec 17609 471 17610
spec 17606 51 17611
subst 17586 17598 17587 17603 17612
subst 17586 17587 17573 17597 17613
refl 17582
law 17615
subst 17585 17581 17573 17614 17616
+ 17578 1
+ 51 17604
= 17618 17619
spec 12488 17572 12489
spec 17620 51 17621
subst 17580 17582 17574 17617 17622
s 17573
= 1 17579
+ 17573 0
s 17626
+ 17578 0
s 17628
= 17629 193
add0 17573
law 17631
refl 17627
law 17633
subst 17630 17626 17573 17632 17634
addS 17573 0
law 17636
subst 17580 17627 17624 17635 17637
refl 17577
law 17639
subst 17625 17577 17624 17638 17640
= 17566 1
+ 5360 254
+ 9504 471
= 17644 1
+ 51 2456
+ 51 2367
= 17647 442
spec 5376 254 5377
refl 17646
law 17650
subst 17648 2456 17572 17649 17651
+ 9504 1
= 17653 5432
spec 12488 471 12489
spec 17654 254 17655
subst 17645 17646 17573 17652 17656
= 17566 9933
= 1032 1
= 1 2804
= 2804 1
= 11462 193
add0 471
law 17663
refl 9946
law 17665
subst 17662 3762 471 17664 17666
addS 471 0
law 17668
subst 17661 9946 472 17667 17669
refl 2802
law 17671
subst 17660 2802 472 17670 17672
subst 17659 2802 5360 5378 17673
refl 17564
law 17675
subst 17658 472 5360 17674 17676
subst 17642 17643 17573 17657 17677
subst 17568 17564 17573 17678 17570
subst 17576 17624 17577 17641 17679
subst 17576 17577 17574 17623 17680
subst 17575 17565 17574 17681 17570
+ 5360 5422
+ 9504 5360
= 17684 1
+ 471 5422
+ 51 17686
+ 508 5360
+ 51 17688
= 17689 442
= 17688 1
spec 5433 254 5439
subst 17691 17646 17573 17652 17692
refl 17687
law 17694
subst 17690 17686 17573 17693 17695
spec 17654 5422 17655
subst 17685 17687 17574 17696 17697
+ 5360 255
+ 9504 472
= 17700 17653
refl 17699
law 17702
subst 17701 255 5422 9959 17703
+ 1 472
= 17244 17705
refl 17242
law 17707
subst 17706 472 5360 17674 17708
subst 17563 17699 17683 17704 17709
subst 17563 17683 17574 17698 17710
subst 17563 17574 17565 17682 17711
subst 17563 17565 1032 17571 17712
mp 17243 17562 17713
mp 11672 17714 12635
* 1331 112
s 17716
+ 17717 1
= 17718 1899
imp 17719 89
all 17720
imp 17721 89
+ 1904 17716
= 17 17723
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 17722 17728
imp 17729 89
imp 17730 89
imp 1896 17731
imp 17732 89
imp 17733 89
imp 386 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 11193 17742
spec 1023 471 4166
spec 17743 5 17744
mp 1382 17745 4166
mp 17241 17715 17746
spec 10683 1 10684
mp 11137 17748 4166
mp 17215 17747 17749
* 11270 1130
* 17751 1992
= 17752 1
* 5 17186
* 17754 127
* 472 17755
* 1130 1
* 17757 112
* 255 17758
+ 17756 17759
* 17 1130
* 17761 254
* 1032 17762
* 11271 127
* 472 17764
+ 17763 17765
= 17766 1
* 472 17
+ 17768 8982
* 1032 112
+ 17770 8984
* 193 112
= 17771 17772
= 1 912
= 1 17566
subst 17775 17564 508 4166 17676
refl 508
law 17777
subst 17774 508 17564 17776 17778
= 17771 1
+ 6298 6141
+ 17 17781
+ 17 17782
* 17565 17
* 17567 112
= 1 17785
= 17785 1
* 17574 17
+ 51 17578
* 17789 112
= 17790 1
* 17573 17
+ 6671 17792
* 17578 112
+ 10076 17794
= 17795 1
+ 17 17792
+ 112 17794
= 17798 113
= 17794 1
* 17572 17
+ 6671 17801
* 6135 112
+ 10076 17803
= 17804 1
+ 17 17801
+ 112 17803
= 17807 113
= 17803 1
+ 6307 4522
+ 10077 9553
= 17811 1
+ 6298 4522
+ 10024 9553
+ 10024 1
= 17814 17815
refl 17813
law 17817
subst 17816 4522 6141 9556 17818
+ 1 9553
= 17811 17820
refl 17810
law 17822
subst 17821 6307 6298 10083 17823
subst 17812 17813 17781 17819 17824
* 6135 1
+ 5665 6233
= 17826 17827
spec 11424 471 11425
spec 17828 17 17829
subst 17809 17810 17781 17825 17830
refl 17806
law 17832
subst 17808 17801 17781 17831 17833
+ 1 17803
= 17804 17835
refl 17802
law 17837
subst 17836 6671 17 10089 17838
subst 17805 17806 17782 17834 17839
* 17578 1
+ 55 17826
= 17841 17842
spec 6683 17572 6684
spec 17843 17 17844
subst 17800 17802 17782 17840 17845
refl 17797
law 17847
subst 17799 17792 17782 17846 17848
+ 1 17794
= 17795 17850
refl 17793
law 17852
subst 17851 6671 17 10089 17853
subst 17796 17797 17783 17849 17854
* 17789 1
+ 55 17841
= 17856 17857
spec 6683 17573 6684
spec 17858 17 17859
subst 17791 17793 17783 17855 17860
= 17785 9459
refl 17784
law 17863
subst 17862 17565 17574 17681 17864
subst 17787 17788 17783 17861 17865
subst 17786 17784 17783 17866 17864
+ 17 6141
+ 17868 10022
+ 112 13092
+ 17870 10025
= 17871 1
+ 6141 10022
+ 17 17873
+ 13092 10025
+ 112 17875
= 17876 113
= 17875 1
+ 6141 6298
+ 17 17879
+ 13092 10024
+ 112 17881
= 17882 113
+ 13092 1
+ 1 13092
= 17884 17885
spec 15 6141 4166
spec 17886 6298 17887
refl 17880
law 17889
subst 17883 17879 17781 17888 17890
+ 13092 113
+ 112 17884
= 17892 17893
* 127 912
+ 17895 8
+ 17895 1
+ 5 17897
= 17896 17898
all 17899
spec 34 6141 4166
spec 17900 17 17901
spec 17894 6298 17902
subst 17878 17880 17782 17891 17903
refl 17874
law 17905
subst 17877 17873 17782 17904 17906
+ 17870 1
= 17908 17893
+ 10061 1
+ 127 8
= 17910 17911
all 17912
spec 23 17 4166
spec 17913 6141 17914
spec 17909 10022 17915
subst 17872 17874 17783 17907 17916
+ 17868 8982
+ 17870 8984
= 17919 17908
refl 17918
law 17921
subst 17920 8982 10022 10104 17922
+ 1 8984
= 17771 17924
= 17770 1
* 5360 17
* 9504 112
= 17928 1
+ 6671 4522
+ 10076 9553
= 17931 1
+ 17 4522
+ 112 9553
= 17934 113
refl 17933
law 17936
subst 17935 4522 6141 9556 17937
= 17931 17820
refl 17930
law 17940
subst 17939 6671 17 10089 17941
subst 17932 17933 17868 17938 17942
spec 9586 17 9587
subst 17929 17930 17868 17943 17944
= 17770 9459
refl 17768
law 17947
subst 17946 472 5360 17674 17948
subst 17926 17927 17868 17945 17949
refl 17769
law 17951
subst 17925 17768 17868 17950 17952
subst 17780 17918 17869 17923 17953
subst 17780 17869 17783 17917 17954
subst 17780 17783 17784 17867 17955
subst 17773 17564 508 17779 17956
* 1032 1
+ 17958 17765
= 17959 17771
= 1 17762
= 3207 508
imp 8451 1038
imp 8481 16997
imp 17964 89
imp 17965 89
imp 8457 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 8456 17980
imp 17981 89
imp 17963 17982
imp 17983 89
imp 8521 11707
imp 3942 11743
imp 17986 89
imp 17987 89
imp 8551 17988
imp 17989 89
imp 17990 89
imp 8527 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 8526 18005
imp 18006 89
imp 17985 18007
imp 18008 89
= 3202 912
= 9994 112
imp 17269 18011
imp 1358 18012
imp 12524 18013
imp 18010 18014
imp 18009 18015
imp 9036 11773
imp 4062 11809
imp 18018 89
imp 18019 89
imp 8622 18020
imp 18021 89
imp 18022 89
imp 9042 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 9041 18037
imp 18038 89
imp 18017 18039
imp 18040 89
= 7422 945
= 2286 127
imp 17335 18043
imp 2506 18044
imp 12717 18045
imp 18042 18046
imp 18041 18047
all 18048
imp 9110 11876
imp 5607 11923
imp 18051 89
imp 18052 89
imp 9150 18053
imp 18054 89
imp 18055 89
imp 9116 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 9115 18070
imp 18071 89
imp 18050 18072
imp 18073 89
= 7524 1046
imp 17400 14498
imp 1122 18076
imp 1085 18077
imp 18075 18078
imp 18074 18079
all 18080
all 18081
imp 9196 11990
imp 9262 12063
imp 18084 89
imp 18085 89
imp 9238 18086
imp 18087 89
imp 18088 89
imp 9204 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 9202 18103
imp 18104 89
imp 18083 18105
imp 18106 89
imp 1156 1158
imp 2414 18108
imp 8481 18109
imp 8457 18110
imp 18107 18111
all 18112
all 18113
all 18114
imp 12820 1038
imp 12853 1162
imp 18117 89
imp 18118 89
imp 9349 18119
imp 18120 89
imp 18121 89
imp 12829 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 12827 18136
imp 18137 89
imp 18116 18138
imp 18139 89
imp 3942 1262
imp 8551 18141
imp 8527 18142
imp 18140 18143
all 18144
all 18145
all 18146
all 18147
= 12892 471
imp 18149 89
all 18150
imp 18151 89
imp 18152 1038
= 1040 1086
imp 18154 89
all 18155
imp 18156 89
= 1045 4027
imp 12938 1165
imp 18159 89
imp 18160 89
imp 18158 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18157 18175
imp 18176 89
imp 18153 18177
imp 18178 89
= 1187 1057
imp 8622 1263
imp 18180 18181
imp 18179 18182
all 18183
all 18184
all 18185
all 18186
all 18187
spec 1272 508 4166
spec 18188 471 18189
spec 18148 127 18190
spec 18115 255 18191
spec 18082 17 18192
spec 18049 5 18193
spec 18016 17186 18194
mp 17984 18195 4166
= 3202 1
subst 17775 17564 17573 17678 17676
= 3202 2384
refl 3207
law 18200
subst 18199 255 5422 9959 18201
subst 18197 17686 17573 17693 18202
subst 18197 17573 17564 18198 18203
subst 18197 17564 508 4166 18204
mp 17962 18196 18205
mp 1358 18206 4166
mp 1382 18207 4166
mp 17215 18208 17749
refl 17755
law 18210
subst 17961 17755 17 18209 18211
* 472 1
+ 17770 18213
= 18214 17771
= 1 17764
= 17564 508
imp 16299 14496
imp 7482 14502
imp 18219 89
imp 18220 89
imp 8481 18221
imp 18222 89
imp 18223 89
imp 16305 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 16304 18238
imp 18239 89
imp 18218 18240
imp 18241 89
= 5795 1232
imp 18243 89
all 18244
imp 18245 89
imp 18246 1038
= 5692 945
imp 18248 89
all 18249
imp 18250 89
= 5697 1094
imp 5733 1162
imp 18253 89
imp 18254 89
imp 8551 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18251 18272
imp 18273 89
imp 18247 18274
imp 18275 89
= 17566 912
* 17270 127
= 18278 112
imp 10655 18279
imp 11672 18280
imp 12524 18281
imp 18277 18282
imp 18276 18283
= 5940 1197
imp 18285 89
all 18286
imp 18287 89
imp 18288 11707
= 5795 1046
imp 18290 89
all 18291
imp 18292 89
= 5800 1057
imp 5837 11743
imp 18295 89
imp 18296 89
imp 8622 18297
imp 18298 89
imp 18299 89
imp 18294 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18293 18314
imp 18315 89
imp 18289 18316
imp 18317 89
+ 1232 508
= 18319 945
= 1383 127
imp 11193 18321
imp 5919 18322
imp 12717 18323
imp 18320 18324
imp 18318 18325
all 18326
= 9106 1331
imp 18328 89
all 18329
imp 18330 89
imp 18331 11773
= 5940 1189
imp 18333 89
all 18334
imp 18335 89
= 5945 1086
imp 5982 11809
imp 18338 89
imp 18339 89
imp 9150 18340
imp 18341 89
imp 18342 89
imp 18337 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18336 18357
imp 18358 89
imp 18332 18359
imp 18360 89
+ 1197 912
= 18362 1046
imp 12604 2287
imp 3265 18364
imp 1085 18365
imp 18363 18366
imp 18361 18367
all 18368
all 18369
= 9192 1524
imp 18371 89
all 18372
imp 18373 89
imp 18374 11876
= 9106 1094
imp 18376 89
all 18377
imp 18378 89
= 11996 1048
imp 12057 11923
imp 18381 89
imp 18382 89
imp 9238 18383
imp 18384 89
imp 18385 89
imp 18380 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18379 18400
imp 18401 89
imp 18375 18402
imp 18403 89
imp 1156 14498
imp 7482 18405
imp 8481 18406
imp 16305 18407
imp 18404 18408
all 18409
all 18410
all 18411
= 9303 1095
imp 18413 89
all 18414
imp 18415 89
imp 18416 1038
= 9192 1057
imp 18418 89
all 18419
imp 18420 89
= 12132 3417
imp 9349 17483
imp 18423 89
imp 18424 89
imp 18422 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18421 18439
imp 18440 89
imp 18417 18441
imp 18442 89
imp 5733 1262
imp 8551 18444
imp 18252 18445
imp 18443 18446
all 18447
all 18448
all 18449
all 18450
spec 18188 472 18189
spec 18451 112 18452
spec 18412 254 18453
spec 18370 17 18454
spec 18327 1130 18455
spec 18284 1 18456
mp 18242 18457 4166
mp 18217 18458 4166
mp 1358 18459 4166
mp 17241 18460 17746
mp 11137 18461 4166
refl 17758
law 18463
subst 18216 17758 17 18462 18464
subst 18215 17 17758 18465 17952
subst 17960 17 17755 18212 18466
subst 17767 17769 11270 17957 18467
* 1 9982
* 112 254
* 5 18470
* 1 18471
* 112 6128
* 5 18473
* 1 18474
* 5 10024
* 1 18476
* 1 6296
* 1 6127
* 127 6128
* 5 18480
* 1 18481
* 127 471
* 5 18483
* 1 18484
+ 18482 18485
+ 18479 18486
+ 18478 18487
+ 18477 18488
+ 18475 18489
+ 18472 18490
+ 18469 18491
= 1 17766
+ 18475 18477
+ 18472 18494
+ 18469 18495
+ 18488 18496
* 5 6152
* 254 6165
* 17 18499
* 5 18500
+ 18501 11278
+ 18498 18502
+ 11276 18503
* 17 127
* 5 18505
* 17 18483
* 5 18507
* 127 6165
* 17 18509
* 5 18510
* 127 508
* 17 18512
* 5 18513
+ 18511 18514
+ 18508 18515
+ 18506 18516
+ 18504 18517
= 18518 1
+ 18477 18487
+ 18475 18520
+ 18472 18521
+ 18469 18522
+ 18478 18523
+ 18514 18503
+ 18511 18525
+ 18508 18526
+ 18506 18527
+ 11276 18528
= 18529 1
+ 18478 18522
+ 18469 18531
+ 11276 18527
+ 18506 18533
+ 18506 1
= 18534 18535
= 18533 1
+ 18478 18521
+ 18472 18538
+ 11276 18526
+ 18508 18540
+ 18508 1
= 18541 18542
= 18540 1
+ 18478 18520
+ 18475 18545
+ 11276 18525
+ 18511 18547
+ 18511 1
= 18548 18549
+ 18514 1
+ 11276 18551
+ 11276 1
+ 18514 18553
= 18552 18554
+ 11297 8
+ 5 11299
= 18556 18557
all 18558
spec 34 18478 4166
spec 18559 18477 18560
spec 18555 18487 18561
refl 18546
law 18563
subst 18550 18545 18489 18562 18564
+ 11276 18549
+ 18511 18553
= 18566 18567
spec 18559 18475 18560
spec 18568 18520 18569
subst 18544 18546 18490 18565 18570
refl 18539
law 18572
subst 18543 18538 18490 18571 18573
+ 11276 18542
+ 18508 18553
= 18575 18576
spec 18559 18472 18560
spec 18577 18521 18578
subst 18537 18539 18491 18574 18579
refl 18532
law 18581
subst 18536 18531 18491 18580 18582
+ 11276 18535
+ 18506 18553
= 18584 18585
spec 18559 18469 18560
spec 18586 18522 18587
subst 18530 18532 18492 18583 18588
+ 18487 18496
+ 18478 18590
+ 18503 18517
+ 11276 18592
= 18593 18553
= 18592 1
+ 18477 18486
+ 18475 18596
+ 18472 18597
+ 18469 18598
+ 18479 18599
+ 18514 18502
+ 18511 18601
+ 18508 18602
+ 18506 18603
+ 18498 18604
= 18605 1
+ 18479 18598
+ 18469 18607
+ 18498 18603
+ 18506 18609
= 18610 18535
= 18609 1
+ 18479 18597
+ 18472 18613
+ 18498 18602
+ 18508 18615
= 18616 18542
= 18615 1
+ 18479 18596
+ 18475 18619
+ 18498 18601
+ 18511 18621
= 18622 18549
+ 18498 18551
+ 18498 1
+ 18514 18625
= 18624 18626
* 112 6165
* 17 18628
+ 18629 8
+ 18629 1
+ 5 18631
= 18630 18632
all 18633
spec 34 18479 4166
spec 18634 18477 18635
spec 18627 18486 18636
refl 18620
law 18638
subst 18623 18619 18520 18637 18639
+ 18498 18549
+ 18511 18625
= 18641 18642
spec 18634 18475 18635
spec 18643 18596 18644
subst 18618 18620 18521 18640 18645
refl 18614
law 18647
subst 18617 18613 18521 18646 18648
+ 18498 18542
+ 18508 18625
= 18650 18651
spec 18634 18472 18635
spec 18652 18597 18653
subst 18612 18614 18522 18649 18654
refl 18608
law 18656
subst 18611 18607 18522 18655 18657
+ 18498 18535
+ 18506 18625
= 18659 18660
spec 18634 18469 18635
spec 18661 18598 18662
subst 18606 18608 18523 18658 18663
+ 18486 18496
+ 18479 18665
+ 18502 18517
+ 18498 18667
= 18668 18625
= 18667 1
+ 18477 18485
+ 18475 18671
+ 18472 18672
+ 18469 18673
+ 18482 18674
+ 18514 11278
+ 18511 18676
+ 18508 18677
+ 18506 18678
+ 18501 18679
= 18680 1
+ 18482 18673
+ 18469 18682
+ 18501 18678
+ 18506 18684
= 18685 18535
= 18684 1
+ 18482 18672
+ 18472 18688
+ 18501 18677
+ 18508 18690
= 18691 18542
= 18690 1
+ 18482 18671
+ 18475 18694
+ 18501 18676
+ 18511 18696
= 18697 18549
+ 18501 18551
+ 18501 1
+ 18514 18700
= 18699 18701
* 508 912
* 471 18703
* 112 18704
* 17 18705
+ 18706 8
+ 18706 1
+ 5 18708
= 18707 18709
all 18710
spec 34 18482 4166
spec 18711 18477 18712
spec 18702 18485 18713
refl 18695
law 18715
subst 18698 18694 18596 18714 18716
+ 18501 18549
+ 18511 18700
= 18718 18719
spec 18711 18475 18712
spec 18720 18671 18721
subst 18693 18695 18597 18717 18722
refl 18689
law 18724
subst 18692 18688 18597 18723 18725
+ 18501 18542
+ 18508 18700
= 18727 18728
spec 18711 18472 18712
spec 18729 18672 18730
subst 18687 18689 18598 18726 18731
refl 18683
law 18733
subst 18686 18682 18598 18732 18734
+ 18501 18535
+ 18506 18700
= 18736 18737
spec 18711 18469 18712
spec 18738 18673 18739
subst 18681 18683 18599 18735 18740
+ 18485 18496
+ 18482 18742
+ 11278 18517
+ 18501 18744
= 18745 18700
= 18744 1
+ 18485 18495
+ 18469 18748
+ 11278 18516
+ 18506 18750
= 18751 18535
= 18750 1
+ 18485 18494
+ 18472 18754
+ 11278 18515
+ 18508 18756
= 18757 18542
= 18756 1
+ 18485 18477
+ 18475 18760
+ 11278 18514
+ 18511 18762
= 18763 18549
+ 11278 1
+ 1 11278
= 18765 18766
spec 15 18485 4166
spec 18767 18477 18768
refl 18761
law 18770
subst 18764 18760 18671 18769 18771
+ 11278 18549
+ 18511 18765
= 18773 18774
* 112 11285
* 17 18776
+ 18777 8
+ 18777 1
+ 5 18779
= 18778 18780
all 18781
spec 34 18485 4166
spec 18782 18475 18783
spec 18775 18477 18784
subst 18759 18761 18672 18772 18785
refl 18755
law 18787
subst 18758 18754 18672 18786 18788
+ 11278 18542
+ 18508 18765
= 18790 18791
spec 18782 18472 18783
spec 18792 18494 18793
subst 18753 18755 18673 18789 18794
refl 18749
law 18796
subst 18752 18748 18673 18795 18797
+ 11278 18535
+ 18506 18765
= 18799 18800
spec 18782 18469 18783
spec 18801 18495 18802
subst 18747 18749 18674 18798 18803
refl 18743
law 18805
subst 18746 18742 18674 18804 18806
+ 18502 1
+ 18501 18765
= 18808 18809
+ 18706 5
+ 18811 1
= 18812 18707
all 18813
spec 23 18482 4166
spec 18814 18485 18815
spec 18810 18496 18816
subst 18670 18743 18675 18807 18817
subst 18670 18675 18599 18741 18818
refl 18666
law 18820
subst 18669 18665 18599 18819 18821
+ 18503 1
+ 18498 18808
= 18823 18824
+ 18629 5
+ 18826 1
= 18827 18630
all 18828
spec 23 18479 4166
spec 18829 18486 18830
spec 18825 18496 18831
subst 18595 18666 18600 18822 18832
subst 18595 18600 18523 18664 18833
refl 18591
law 18835
subst 18594 18590 18523 18834 18836
+ 18504 1
+ 11276 18823
= 18838 18839
+ 11297 5
+ 18841 1
= 18842 18556
all 18843
spec 23 18478 4166
spec 18844 18487 18845
spec 18840 18496 18846
subst 18519 18591 18524 18837 18847
subst 18519 18524 18492 18589 18848
+ 18488 17759
+ 18504 17765
= 18851 18838
= 17765 1
+ 18469 18477
* 5422 18854
+ 18506 18514
* 5360 18856
= 18857 1
+ 18472 18475
+ 18854 18859
+ 18508 18511
+ 18856 18861
= 18862 1
+ 18477 18859
+ 18469 18864
+ 18514 18861
+ 18506 18866
= 18867 18535
= 18866 1
+ 18477 18475
+ 18472 18870
+ 18514 18511
+ 18508 18872
= 18873 18542
+ 1 18514
= 18551 18875
spec 15 18477 4166
spec 18876 18475 18877
refl 18871
law 18879
subst 18874 18870 18494 18878 18880
+ 18514 18542
+ 18508 18551
= 18882 18883
* 254 912
* 112 18885
* 17 18886
+ 18887 8
+ 18887 1
+ 5 18889
= 18888 18890
all 18891
spec 34 18477 4166
spec 18892 18472 18893
spec 18884 18475 18894
subst 18869 18871 18495 18881 18895
refl 18865
law 18897
subst 18868 18864 18495 18896 18898
+ 18856 1
+ 18506 18551
= 18900 18901
* 17 18470
+ 18903 5
+ 18904 1
+ 18903 8
= 18905 18906
all 18907
spec 23 18469 4166
spec 18908 18477 18909
spec 18902 18859 18910
subst 18863 18865 18496 18899 18911
* 51 18854
* 254 18854
+ 18913 18914
* 51 18856
* 471 18856
+ 18916 18917
= 18918 1
+ 18854 18914
+ 18856 18917
= 18921 18900
= 18917 1
* 254 18469
* 254 18477
+ 18924 18925
* 471 18506
* 471 18514
+ 18927 18928
= 18929 1
+ 18472 18925
+ 18508 18928
= 18932 18542
= 18928 1
* 254 18476
* 1 18935
* 471 18513
* 5 18937
= 18938 59
= 18937 1
* 254 10024
* 5 18941
* 471 18512
* 17 18943
= 18944 70
= 18943 1
* 18470 471
* 18483 1
* 127 5665
= 18948 18949
* 4520 1
* 254 59
= 18951 18952
all 18953
spec 86 112 4166
spec 18954 254 18955
spec 18950 471 18956
* 4514 471
* 4516 508
= 18959 6234
spec 6349 112 6350
refl 18958
law 18962
subst 18960 4514 18470 18961 18963
= 1 18959
* 4516 1
* 471 9493
= 18966 18967
spec 6441 112 6442
spec 18968 471 18969
subst 18965 18958 18941 18970 18963
subst 18946 18958 18947 18964 18971
subst 18946 18947 18473 18957 18972
refl 18942
law 18974
subst 18945 18941 18473 18973 18975
* 6137 10024
spec 6425 10024 6426
* 4520 10024
* 4522 18512
* 1 18512
= 18980 18981
refl 18979
law 18983
subst 18982 4520 6137 6351 18984
= 1 18980
spec 6437 10024 6443
subst 18986 18979 18935 18987 18984
subst 18940 18979 18977 18985 18988
subst 18940 18977 18942 18978 18989
subst 18940 18942 18474 18976 18990
refl 18936
law 18992
subst 18939 18935 18474 18991 18993
* 6310 18476
* 6241 1
* 5 5665
= 18996 18997
spec 85 254 9991
spec 18998 18476 18999
* 6300 18476
* 6249 18513
* 1 18513
= 19002 19003
refl 19001
law 19005
subst 19004 6300 6310 10038 19006
= 1 19002
spec 6441 1 6442
spec 6323 18476 19009
subst 19008 19001 18925 19010 19006
subst 18934 19001 18995 19007 19011
subst 18934 18995 18936 19000 19012
subst 18934 18936 18475 18994 19013
refl 18931
law 19015
subst 18933 18925 18475 19014 19016
+ 1 18928
= 18929 19018
= 18927 1
* 254 9982
* 1 19021
* 471 18505
* 5 19023
= 19024 59
= 19023 1
* 5 4514
* 17 4516
= 19028 70
refl 19027
law 19030
subst 19029 4514 18470 18961 19031
* 6137 112
spec 6425 112 6426
* 4520 112
* 4522 127
= 19036 11067
refl 19035
law 19038
subst 19037 4520 6137 6351 19039
= 1 19036
spec 6437 112 6443
subst 19041 19035 19021 19042 19039
subst 19026 19035 19033 19040 19043
subst 19026 19033 19027 19034 19044
subst 19026 19027 18471 19032 19045
refl 19022
law 19047
subst 19025 19021 18471 19046 19048
* 6310 9982
spec 18998 9982 18999
* 6300 9982
* 6249 18505
* 1 18505
= 19053 19054
refl 19052
law 19056
subst 19055 6300 6310 10038 19057
= 1 19053
spec 6323 9982 19009
subst 19059 19052 18924 19060 19057
subst 19020 19052 19050 19058 19061
subst 19020 19050 19022 19051 19062
subst 19020 19022 18472 19049 19063
refl 18926
law 19065
subst 19019 18924 18472 19064 19066
subst 18930 18931 18859 19017 19067
* 471 18535
+ 18927 5665
= 19069 19070
spec 6478 18469 6479
spec 19071 18477 19072
subst 18923 18926 18859 19068 19073
refl 18920
law 19075
subst 18922 18914 18859 19074 19076
+ 1 18917
= 18918 19078
= 18916 1
* 51 18469
* 51 18477
+ 19081 19082
* 51 18506
* 51 18514
+ 19084 19085
= 19086 1
+ 18469 19082
+ 18506 19085
= 19089 18535
spec 56 18477 4166
refl 19088
law 19092
subst 19090 19082 18477 19091 19093
+ 1 19085
= 19086 19095
spec 56 18469 4166
refl 19083
law 19098
subst 19096 19081 18469 19097 19099
subst 19087 19088 18854 19094 19100
* 51 18535
+ 19084 55
= 19102 19103
* 51 8
+ 372 55
= 19105 19106
all 19107
spec 74 51 4166
spec 19108 18469 19109
spec 19104 18477 19110
subst 19080 19083 18854 19101 19111
refl 18915
law 19113
subst 19079 18913 18854 19112 19114
subst 18919 18920 18860 19077 19115
spec 10096 18854 10097
subst 18858 18915 18860 19116 19117
subst 18858 18860 18496 18912 19118
* 5422 17758
* 5360 17764
= 19121 10094
= 17764 1
* 1 6241
+ 64 19124
* 19125 112
* 11486 127
= 19127 1
* 64 112
* 19124 112
+ 19129 19130
* 6672 127
* 11302 127
+ 19132 19133
= 19134 1
+ 18469 19130
+ 18506 19133
= 19137 18535
= 19133 1
* 6241 112
* 1 19140
* 6243 127
* 5 19142
= 19143 59
= 19142 1
* 5 10077
* 508 127
* 17 19147
= 19148 70
spec 6235 112 6236
refl 19146
law 19151
subst 19149 10077 10024 19150 19152
spec 6246 112 6247
subst 19145 19146 18476 19153 19154
refl 19141
law 19156
subst 19144 19140 18476 19155 19157
* 11302 1
* 5 6244
= 19159 19160
spec 85 6241 9991
spec 19161 112 19162
subst 19139 19141 18477 19158 19163
refl 19136
law 19165
subst 19138 19130 18477 19164 19166
+ 1 19133
= 19134 19168
* 6672 1
* 5 70
= 19170 19171
spec 85 5 9991
spec 19172 112 19173
refl 19131
law 19175
subst 19169 19129 18469 19174 19176
subst 19135 19136 18854 19167 19177
* 11486 1
+ 19170 19159
= 19179 19180
+ 9445 5
* 19182 1
+ 9451 59
= 19183 19184
all 19185
spec 80 64 4166
spec 19186 19124 19187
spec 19181 112 19188
subst 19128 19131 18854 19178 19189
= 17764 11067
= 11271 1
* 9434 1
= 11555 1
+ 59 18996
= 11560 1
+ 64 18996
+ 6672 1
= 11564 19198
= 11559 1
* 5 6200
= 11568 1
* 64 471
spec 19172 471 19173
= 11573 6234
= 70 6564
spec 66 5 4166
spec 19206 1 19207
refl 2286
law 19209
subst 19205 59 64 19208 19210
= 1 11573
spec 6193 1 6194
spec 84 471 19213
subst 19212 2286 19201 19214 19210
subst 19202 2286 19203 19211 19215
subst 19202 19203 19124 19204 19216
= 11584 70
spec 6235 1 6236
refl 18997
law 19220
subst 19218 5665 6200 19219 19221
spec 6246 1 6247
subst 19200 18997 19201 19222 19223
subst 19200 19201 19124 19217 19224
refl 19197
law 19226
subst 19199 18996 19124 19225 19227
+ 1 11559
= 11560 19229
refl 19195
law 19231
subst 19230 59 64 19208 19232
subst 19196 19197 19125 19228 19233
* 9436 1
+ 70 6244
= 19235 19236
* 135 1
+ 615 59
= 19238 19239
all 19240
spec 80 5 4166
spec 19241 6241 19242
spec 19237 1 19243
subst 19194 19195 19125 19234 19244
= 11271 64
= 11270 1
= 11270 6564
refl 1130
law 19249
subst 19248 472 5360 17674 19250
subst 19247 9618 9434 9637 19251
refl 17757
law 19253
subst 19246 1130 9434 19252 19254
subst 19192 19193 19125 19245 19255
subst 19191 17757 19125 19256 18464
subst 19123 19126 18854 19190 19257
refl 19120
law 19259
subst 19122 17758 18854 19258 19260
* 1 17764
= 17765 19262
refl 17759
law 19264
subst 19263 255 5422 9959 19265
subst 18853 19120 18855 19261 19266
subst 18853 18855 18496 19119 19267
refl 18850
law 19269
subst 18852 17759 18496 19268 19270
+ 1 17765
= 17766 19272
= 17763 1
+ 18478 18479
* 5360 19275
+ 11276 18498
* 9504 19277
= 19278 1
+ 19275 18486
+ 19277 1
+ 11276 18625
= 19281 19282
spec 18844 18479 18845
spec 19283 18486 19284
* 51 19275
* 471 19275
+ 19286 19287
* 51 19277
* 508 19277
+ 19289 19290
= 19291 1
+ 19275 19287
+ 19277 19290
= 19294 19281
= 19290 1
+ 18485 18482
spec 18767 18482 18768
* 471 18478
* 471 18479
+ 19299 19300
* 508 11276
* 508 18498
+ 19302 19303
= 19304 1
+ 18485 19300
+ 11278 19303
= 19307 18765
= 19303 1
* 471 6127
* 1 19310
* 508 6152
* 5 19312
= 19313 59
= 19312 1
* 471 6126
* 5 19316
* 508 6128
* 17 19318
= 19319 70
= 19318 1
* 127 6228
* 254 6230
= 19323 6300
refl 19322
law 19325
subst 19324 6228 6128 6237 19326
* 18483 254
* 6130 1
* 254 6233
= 19329 19330
spec 6324 471 6325
spec 19331 254 19332
* 4516 254
* 6171 471
= 19335 6200
spec 6235 127 6236
refl 19334
law 19338
subst 19336 4516 18483 19337 19339
= 1 19335
* 6171 1
* 508 6300
= 19342 19343
spec 6266 127 6267
spec 19344 254 19345
subst 19341 19334 19316 19346 19339
subst 19321 19334 19328 19340 19347
subst 19321 19328 19322 19333 19348
subst 19321 19322 18480 19327 19349
refl 19317
law 19351
subst 19320 19316 18480 19350 19352
* 6241 6126
spec 6246 6126 6247
* 6249 6126
* 6251 6128
* 1 6128
= 19357 19358
refl 19356
law 19360
subst 19359 6249 6241 6254 19361
= 1 19357
spec 6261 6126 6268
subst 19363 19356 19310 19364 19361
subst 19315 19356 19354 19362 19365
subst 19315 19354 19317 19355 19366
subst 19315 19317 18481 19353 19367
refl 19311
law 19369
subst 19314 19310 18481 19368 19370
* 6200 6127
* 6184 1
* 5 6233
= 19373 19374
spec 85 471 9991
spec 19375 6127 19376
* 5665 6127
* 5649 6152
* 1 6152
= 19379 19380
refl 19378
law 19382
subst 19381 5665 6200 19219 19383
= 1 19379
spec 6266 1 6267
spec 6440 6127 19386
subst 19385 19378 19300 19387 19383
subst 19309 19378 19372 19384 19388
subst 19309 19372 19311 19377 19389
subst 19309 19311 18482 19371 19390
refl 19306
law 19392
subst 19308 19300 18482 19391 19393
+ 1 19303
= 19304 19395
= 19302 1
* 471 6296
* 1 19398
* 508 6298
* 5 19400
= 19401 59
= 19400 1
* 5 4516
= 11508 70
refl 19404
law 19406
subst 19405 4516 18483 19337 19407
* 6241 127
spec 6246 127 6247
* 6249 127
* 6251 254
= 19412 6310
refl 19411
law 19414
subst 19413 6249 6241 6254 19415
= 1 19412
spec 6261 127 6268
subst 19417 19411 19398 19418 19415
subst 19403 19411 19409 19416 19419
subst 19403 19409 19404 19410 19420
subst 19403 19404 18484 19408 19421
refl 19399
law 19423
subst 19402 19398 18484 19422 19424
* 6200 6296
spec 19375 6296 19376
* 5665 6296
* 5649 6298
= 19429 9970
refl 19428
law 19431
subst 19430 5665 6200 19219 19432
= 1 19429
spec 6440 6296 19386
subst 19434 19428 19299 19435 19432
subst 19397 19428 19426 19433 19436
subst 19397 19426 19399 19427 19437
subst 19397 19399 18485 19425 19438
refl 19301
law 19440
subst 19396 19299 18485 19439 19441
subst 19305 19306 19297 19394 19442
* 508 18553
+ 19302 6233
= 19444 19445
* 912 8
+ 6262 6176
= 19447 19448
all 19449
spec 74 471 4166
spec 19450 18478 19451
spec 19446 18479 19452
subst 19296 19301 19297 19443 19453
subst 19296 19297 18486 19298 19454
refl 19293
law 19456
subst 19295 19287 18486 19455 19457
+ 1 19290
= 19291 19459
= 19289 1
* 51 18478
* 51 18479
+ 19462 19463
* 51 11276
* 51 18498
+ 19465 19466
= 19467 1
+ 18478 19463
+ 11276 19466
= 19470 18553
spec 56 18479 4166
refl 19469
law 19473
subst 19471 19463 18479 19472 19474
+ 1 19466
= 19467 19476
spec 56 18478 4166
refl 19464
law 19479
subst 19477 19462 18478 19478 19480
subst 19468 19469 19275 19475 19481
* 51 18553
+ 19465 55
= 19483 19484
spec 19108 18478 19109
spec 19485 18479 19486
subst 19461 19464 19275 19482 19487
refl 19288
law 19489
subst 19460 19286 19275 19488 19490
subst 19292 19293 19280 19458 19491
spec 9586 19275 9587
subst 19279 19288 19280 19492 19493
subst 19279 19280 18488 19285 19494
* 5360 17755
* 9504 17762
= 19497 9584
= 17762 1
* 1 6137
+ 64 19500
* 19501 127
* 9431 254
= 19503 1
* 64 127
* 19500 127
+ 19505 19506
* 9430 254
+ 11491 19508
= 19509 1
+ 18478 19506
+ 11276 19508
= 19512 18553
= 19508 1
* 1 6497
* 6141 254
* 5 19516
= 19517 59
= 19516 1
subst 19519 6490 6127 6496 6498
refl 19515
law 19521
subst 19518 6497 6127 19520 19522
* 9430 1
* 5 6423
= 19524 19525
spec 85 6137 9991
spec 19526 127 19527
subst 19514 19515 18479 19523 19528
refl 19511
law 19530
subst 19513 19506 18479 19529 19531
+ 1 19508
= 19509 19533
spec 19172 127 19173
refl 19507
law 19536
subst 19534 19505 18478 19535 19537
subst 19510 19511 19275 19532 19538
* 9431 1
+ 19170 19524
= 19540 19541
spec 19186 19500 19187
spec 19542 127 19543
subst 19504 19507 19275 19539 19544
= 17762 6310
= 17761 1
* 5 9914
= 9435 1
* 5 6310
+ 59 19550
= 9440 1
+ 64 19550
= 9444 19198
= 9439 1
* 64 254
spec 19172 254 19173
= 9456 6200
refl 1383
law 19559
subst 19558 59 64 19208 19560
= 1 9456
spec 84 254 19213
subst 19562 1383 19550 19563 19560
subst 19555 1383 19556 19561 19564
subst 19555 19556 19500 19557 19565
refl 19553
law 19567
subst 19554 19550 19500 19566 19568
+ 1 9439
= 9440 19570
refl 19551
law 19572
subst 19571 59 64 19208 19573
subst 19552 19553 19501 19569 19574
spec 9523 1 9524
spec 72 6310 19576
subst 19549 19551 19501 19575 19577
= 17761 70
= 1130 1
* 5422 1
= 9618 1
+ 55 6300
= 9621 1
+ 1 6300
= 9624 8
refl 19585
law 19587
subst 19586 6300 6310 10038 19588
+ 1 6249
= 9621 19590
spec 56 1 4166
refl 19583
law 19593
subst 19591 55 1 19592 19594
subst 19584 19585 9914 19589 19595
spec 10096 1 10097
subst 19582 19583 9914 19596 19597
= 1130 64
refl 17186
law 19600
subst 19599 255 5422 9959 19601
subst 19580 19581 9914 19598 19602
refl 17754
law 19604
subst 19579 17186 9914 19603 19605
subst 19547 19548 19501 19578 19606
subst 19546 17754 19501 19607 18211
subst 19499 19502 19275 19545 19608
refl 19496
law 19610
subst 19498 17755 19275 19609 19611
* 1 17762
= 17763 19613
refl 17756
law 19615
subst 19614 472 5360 17674 19616
subst 19274 19496 19276 19612 19617
subst 19274 19276 18488 19495 19618
refl 17760
law 19620
subst 19273 17756 18488 19619 19621
subst 17767 18850 18497 19271 19622
subst 17767 18497 18492 18849 19623
subst 18493 17760 18492 19624 19621
* 1 6129
+ 19626 19124
+ 19500 19627
+ 64 19628
* 19629 7740
* 5 6166
+ 19631 11302
+ 9430 19632
+ 6672 19633
+ 127 254
* 19634 19635
= 19636 1
+ 18469 18478
+ 19638 18522
+ 18506 11276
+ 19640 18527
= 19641 1
+ 19640 1
= 19643 18585
spec 18908 18478 18909
spec 19644 18522 19645
subst 19642 18532 18492 18583 19646
* 64 7740
* 19628 7740
+ 19648 19649
* 6672 19635
* 19633 19635
+ 19651 19652
= 19653 1
+ 19638 19649
+ 19640 19652
= 19656 19643
= 19652 1
+ 18472 18479
+ 19659 18597
+ 18508 18498
+ 19661 18602
= 19662 1
+ 19661 1
= 19664 18651
* 112 6130
* 17 19666
+ 19667 5
+ 19668 1
+ 19667 8
= 19669 19670
all 19671
spec 23 18472 4166
spec 19672 18479 19673
spec 19665 18597 19674
subst 19663 18614 18522 18649 19675
* 19500 7740
* 19627 7740
+ 19677 19678
* 9430 19635
* 19632 19635
+ 19680 19681
= 19682 1
+ 19659 19678
+ 19661 19681
= 19685 19664
= 19681 1
+ 18475 18482
+ 19688 18671
+ 18511 18501
+ 19690 18676
= 19691 1
+ 19690 1
= 19693 18719
* 254 18703
* 112 19695
* 17 19696
+ 19697 5
+ 19698 1
+ 19697 8
= 19699 19700
all 19701
spec 23 18475 4166
spec 19702 18482 19703
spec 19694 18671 19704
subst 19692 18695 18597 18717 19705
* 19626 7740
* 19124 7740
+ 19707 19708
* 19631 19635
* 11302 19635
+ 19710 19711
= 19712 1
+ 19688 19708
+ 19690 19711
= 19715 19693
= 19711 1
* 19124 127
+ 19130 19718
+ 19133 11492
= 19720 1
+ 18477 19718
+ 18514 11492
= 19723 18551
= 11492 1
* 1 19409
= 11503 59
= 11502 1
subst 19728 19404 18484 19408 19410
refl 19726
law 19730
subst 19727 19409 18484 19729 19731
spec 19161 127 19162
subst 19725 19726 18485 19732 19733
refl 19722
law 19735
subst 19724 19718 18485 19734 19736
+ 1 11492
= 19720 19738
refl 19719
law 19740
subst 19739 19130 18477 19164 19741
subst 19721 19722 18671 19737 19742
* 11302 128
+ 19133 19159
= 19744 19745
* 11305 8
* 11305 5
+ 19748 11523
= 19747 19749
all 19750
spec 74 19124 4166
spec 19751 112 19752
spec 19746 127 19753
subst 19717 19719 18671 19743 19754
refl 19714
law 19756
subst 19716 19708 18671 19755 19757
+ 1 19711
= 19712 19759
= 19710 1
* 19626 112
* 19626 127
+ 19762 19763
* 19631 127
* 19631 254
+ 19765 19766
= 19767 1
+ 18475 19763
+ 18511 19766
= 19770 18549
= 19766 1
* 6129 127
* 1 19773
* 6166 254
* 5 19775
= 19776 59
= 19775 1
* 6128 127
* 5 19779
* 6165 254
* 17 19781
= 19782 70
= 19781 1
* 254 18483
* 471 6130
= 19786 1
* 6126 471
* 6128 1
* 254 5665
= 19789 19790
spec 6324 254 6325
spec 19791 471 19792
* 6489 471
* 6228 508
= 19795 6234
refl 19794
law 19797
subst 19796 6489 6126 6493 19798
= 1 19795
* 6228 1
* 471 6300
= 19801 19802
spec 6441 127 6442
spec 19803 471 19804
subst 19800 19794 19785 19805 19798
subst 19787 19794 19788 19799 19806
subst 19787 19788 18480 19793 19807
* 254 4516
* 471 6171
= 19810 5665
refl 19809
law 19812
subst 19811 4516 18483 19337 19813
* 6165 1
* 471 6233
= 19815 19816
spec 6441 471 6442
spec 19817 127 19818
subst 19784 19809 19785 19814 19819
subst 19784 19785 18480 19808 19820
refl 19780
law 19822
subst 19783 19779 18480 19821 19823
* 6166 1
* 17 19815
= 19825 19826
spec 6193 6128 6194
spec 19827 127 19828
subst 19778 19780 18481 19824 19829
refl 19774
law 19831
subst 19777 19773 18481 19830 19832
* 19631 1
* 5 19825
= 19834 19835
spec 85 6129 9991
spec 19836 127 19837
subst 19772 19774 18482 19833 19838
refl 19769
law 19840
subst 19771 19763 18482 19839 19841
+ 1 19766
= 19767 19843
= 19765 1
* 6129 112
* 1 19846
* 6166 127
* 5 19848
= 19849 59
= 19848 1
* 6128 112
* 5 19852
* 6165 127
* 17 19854
= 19855 70
= 19854 1
* 254 10077
* 471 19147
= 19859 5665
refl 19858
law 19861
subst 19860 10077 10024 19150 19862
spec 19817 112 19818
subst 19857 19858 18941 19863 19864
subst 19857 18941 18473 18973 19865
refl 19853
law 19867
subst 19856 19852 18473 19866 19868
spec 19827 112 19828
subst 19851 19853 18474 19869 19870
refl 19847
law 19872
subst 19850 19846 18474 19871 19873
spec 19836 112 19837
subst 19845 19847 18475 19874 19875
refl 19764
law 19877
subst 19844 19762 18475 19876 19878
subst 19768 19769 19688 19842 19879
* 19631 128
+ 19765 19834
= 19881 19882
* 112 18703
* 17 19884
* 19885 8
* 19885 5
* 19885 1
+ 19887 19888
= 19886 19889
all 19890
spec 74 19626 4166
spec 19891 112 19892
spec 19883 127 19893
subst 19761 19764 19688 19880 19894
refl 19709
law 19896
subst 19760 19707 19688 19895 19897
subst 19713 19714 19689 19758 19898
* 19632 1
+ 19834 19159
= 19900 19901
+ 19885 5
* 19903 1
+ 19888 59
= 19904 19905
all 19906
spec 80 19626 4166
spec 19907 19124 19908
spec 19902 7740 19909
subst 19687 19709 19689 19899 19910
subst 19687 19689 18597 19706 19911
refl 19684
law 19913
subst 19686 19678 18597 19912 19914
+ 1 19681
= 19682 19916
= 19680 1
* 19500 112
+ 19919 19506
* 9430 127
+ 19921 19508
= 19922 1
+ 18472 19506
+ 18508 19508
= 19925 18542
refl 19924
law 19927
subst 19926 19506 18479 19529 19928
= 19922 19533
= 19921 1
* 1 19033
* 6141 127
* 5 19933
= 19934 59
= 19933 1
subst 19936 19027 18471 19032 19034
refl 19932
law 19938
subst 19935 19033 18471 19937 19939
spec 19526 112 19527
subst 19931 19932 18472 19940 19941
refl 19920
law 19943
subst 19930 19919 18472 19942 19944
subst 19923 19924 19659 19929 19945
* 9430 128
+ 19921 19524
= 19947 19948
* 13093 8
* 13093 5
* 13093 1
+ 19951 19952
= 19950 19953
all 19954
spec 74 19500 4166
spec 19955 112 19956
spec 19949 127 19957
subst 19918 19920 19659 19946 19958
refl 19679
law 19960
subst 19917 19677 19659 19959 19961
subst 19683 19684 19660 19915 19962
* 19633 1
+ 19524 19900
= 19964 19965
+ 13093 5
* 19967 1
+ 19952 59
= 19968 19969
all 19970
spec 80 19500 4166
spec 19971 19627 19972
spec 19966 7740 19973
subst 19658 19679 19660 19963 19974
subst 19658 19660 18522 19676 19975
refl 19655
law 19977
subst 19657 19649 18522 19976 19978
+ 1 19652
= 19653 19980
= 19651 1
+ 19129 19505
+ 19132 11491
= 19984 1
+ 18469 19505
+ 18506 11491
= 19987 18535
refl 19986
law 19989
subst 19988 19505 18478 19535 19990
+ 1 11491
= 19984 19992
refl 19983
law 19994
subst 19993 19129 18469 19174 19995
subst 19985 19986 19638 19991 19996
* 6672 128
+ 19132 19170
= 19998 19999
* 9445 8
* 9445 5
+ 20002 9451
= 20001 20003
all 20004
spec 74 64 4166
spec 20005 112 20006
spec 20000 127 20007
subst 19982 19983 19638 19997 20008
refl 19650
law 20010
subst 19981 19648 19638 20009 20011
subst 19654 19655 19639 19979 20012
* 19634 1
+ 19170 19964
= 20014 20015
spec 19186 19628 19187
spec 20016 7740 20017
subst 19637 19650 19639 20013 20018
subst 19637 19639 18492 19647 20019
* 19629 1769
* 19634 1992
= 20022 20014
refl 20021
law 20024
subst 20023 1769 7740 7748 20025
* 1 1992
= 17752 20027
= 17751 1
* 9434 9914
* 9436 9434
= 20031 1
+ 19501 19627
+ 9431 1
+ 9430 1
+ 6672 20035
= 20034 20036
+ 19182 1
+ 9445 8
= 20038 20039
all 20040
spec 23 64 4166
spec 20041 19500 20042
spec 20037 19627 20043
* 6241 9914
+ 19548 20045
* 6243 9434
+ 9435 20047
= 20048 1
+ 19501 20045
+ 9431 20047
= 20051 20034
= 20047 1
+ 19124 19626
+ 11302 1
+ 1 11302
= 20055 20056
spec 15 19124 4166
spec 20057 19626 20058
* 6241 6310
+ 18996 20060
* 6243 6241
+ 11559 20062
= 20063 1
+ 19124 20060
+ 11302 20062
= 20066 20055
= 20062 1
* 5 19358
* 5 6165
* 17 20070
= 20071 1
* 64 6128
spec 19172 6128 19173
* 59 6128
* 69 6165
* 1 6165
= 20076 20077
refl 20075
law 20079
subst 20078 59 64 19208 20080
= 1 20076
spec 84 6128 19213
subst 20082 20075 20069 20083 20080
subst 20072 20075 20073 20081 20084
subst 20072 20073 19626 20074 20085
* 471 6310
* 5 20087
* 508 6241
* 17 20089
= 20090 70
= 20089 1
* 1 6228
* 5 6230
= 20094 59
refl 20093
law 20096
subst 20095 6228 6128 6237 20097
* 6200 254
spec 19375 254 19376
* 5665 254
* 5649 471
= 20102 6200
refl 20101
law 20104
subst 20103 5665 6200 19219 20105
= 1 20102
spec 6440 254 19386
subst 20107 20101 20087 20108 20105
subst 20092 20101 20099 20106 20109
subst 20092 20099 20093 20100 20110
subst 20092 20093 19358 20098 20111
refl 20088
law 20113
subst 20091 20087 19358 20112 20114
spec 6246 6310 6247
subst 20068 20088 20069 20115 20116
subst 20068 20069 19626 20086 20117
refl 20065
law 20119
subst 20067 20060 19626 20118 20120
+ 1 20062
= 20063 20122
refl 20061
law 20124
subst 20123 18996 19124 19225 20125
subst 20064 20065 20054 20121 20126
* 6243 8
+ 11559 6244
= 20128 20129
* 11304 8
* 11304 5
+ 20132 11514
= 20131 20133
all 20134
spec 74 6241 4166
spec 20135 1 20136
spec 20130 6310 20137
subst 20053 20061 20054 20127 20138
subst 20053 20054 19627 20059 20139
refl 20050
law 20141
subst 20052 20045 19627 20140 20142
+ 1 20047
= 20048 20144
refl 20046
law 20146
subst 20145 19548 19501 19578 20147
subst 20049 20050 20033 20143 20148
spec 19237 9914 19243
subst 20032 20046 20033 20149 20150
subst 20032 20033 19629 20044 20151
* 9434 17186
* 9436 1130
= 20154 19235
refl 20153
law 20156
subst 20155 17186 9914 19603 20157
* 1 1130
= 17751 20159
refl 17187
law 20161
subst 20160 1130 9434 19252 20162
subst 20029 20153 20030 20158 20163
subst 20029 20030 19629 20152 20164
refl 17188
law 20166
subst 20028 17187 19629 20165 20167
subst 17753 20021 19630 20026 20168
subst 17753 19630 18492 20020 20169
subst 17753 18492 17760 19625 20170
subst 17753 17760 11270 18468 20171
mp 17189 17750 20172
mp 17185 4166 20173
intro 20174
gen 20175
mp 11139 11140 20176
intro 20177
dne 20178
mp 17154 4166 20179
intro 20180
gen 20181
mp 11139 11140 20182
intro 20183
dne 20184
mp 17123 4166 20185
intro 20186
gen 20187
mp 11139 11140 20188
intro 20189
dne 20190
intro 20191
intro 20192
intro 20193
gen 20194
gen 20195
gen 20196
gen 20197
gen 20198
mp 2030 17098 20199
intro 20200
intro 15290
mp 1768 4166 20202
spec 181 5 4166
= 414 5
imp 20205 89
all 20206
imp 20207 89
imp 108 20208
imp 1277 20209
imp 108 16051
imp 15374 20211
all 20212
spec 125 6 4166
spec 20213 1 20214
spec 20210 5 20215
mp 186 20216 4166
mp 204 20217 4166
mp 16837 20204 20218
intro 20219
dne 20220
intro 20221
mp 1845 20203 20222
intro 20223
intro 20224
gen 20225
gen 20226
mp 1851 20201 20227
intro 20228
* 51 51
spec 56 51 4166
imp 390 1625
= 2 17
imp 20233 89
all 20234
imp 20235 89
= 1627 254
imp 1794 1695
imp 20238 89
imp 20239 89
imp 20237 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20236 20254
imp 20255 89
imp 20232 20256
imp 20257 89
= 1056 0
imp 20259 89
all 20260
imp 20261 89
imp 20262 191
= 2 254
imp 20264 89
all 20265
imp 20266 89
= 1627 912
imp 1551 1730
imp 20269 89
imp 20270 89
imp 20268 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 20267 20285
imp 20286 89
imp 20263 20287
imp 20288 89
imp 20289 2599
imp 20290 89
imp 20291 89
imp 1686 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
= 5 55
imp 14003 20301
imp 598 20302
imp 20300 20303
= 3072 0
imp 20305 89
all 20306
imp 20307 89
imp 20308 191
= 2 471
imp 20310 89
all 20311
imp 20312 89
= 1627 945
imp 3106 1730
imp 20315 89
imp 20316 89
imp 20314 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20313 20331
imp 20332 89
imp 20309 20333
imp 20334 89
imp 20335 1470
imp 20336 89
imp 20337 89
imp 1686 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 1751 1600
imp 1686 20347
imp 20346 20348
all 20349
= 1033 0
imp 20351 89
all 20352
imp 20353 89
imp 20354 191
= 2 508
imp 20356 89
all 20357
imp 20358 89
= 1627 1046
imp 1085 1730
imp 20361 89
imp 20362 89
imp 20360 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 20359 20377
imp 20378 89
imp 20355 20379
imp 20380 89
imp 20381 1470
imp 20382 89
imp 20383 89
imp 1686 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20289 1600
imp 1686 20393
imp 20392 20394
all 20395
all 20396
imp 17031 191
imp 8481 1447
imp 20399 89
imp 20400 89
imp 17037 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
imp 17036 20415
imp 20416 89
imp 20398 20417
imp 20418 89
imp 20419 1470
imp 20420 89
imp 20421 89
imp 1259 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 15634 191
imp 3106 1578
imp 20432 89
imp 20433 89
imp 15640 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 15639 20448
imp 20449 89
imp 20431 20450
imp 20451 89
imp 20452 1600
imp 1505 20453
imp 20430 20454
all 20455
all 20456
all 20457
spec 1607 5 4166
spec 20458 0 20459
spec 20397 1 20460
spec 20350 51 20461
spec 20304 51 20462
mp 1763 20463 4166
mp 598 20464 4166
spec 1716 5 4166
mp 20258 20465 20466
subst 104 20230 51 20231 20467
intro 20468
gen 20469
gen 20470
mp 1766 20229 20471
intro 20472
* 55 51
= 20474 1
+ 0 5
= 20476 5
+ 0 17
= 20478 17
= 20474 5
imp 13976 1625
imp 1224 1695
imp 20482 89
imp 20483 89
imp 13982 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
imp 13981 20498
imp 20499 89
imp 20481 20500
imp 20501 89
imp 20480 20502
imp 542 20503
imp 598 20504
imp 577 20505
imp 20479 20506
= 1627 112
imp 1721 1625
imp 1358 1695
imp 20510 89
imp 20511 89
imp 1727 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 1726 20526
imp 20527 89
imp 20509 20528
imp 20529 89
imp 1688 20530
imp 1156 20531
imp 1686 20532
imp 13635 20533
imp 20508 20534
all 20535
+ 0 127
= 20537 127
imp 20262 1625
imp 1551 1695
imp 20540 89
imp 20541 89
imp 20268 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20267 20556
imp 20557 89
imp 20539 20558
imp 20559 89
imp 1688 20560
imp 11222 20561
imp 1686 20562
imp 1662 20563
imp 20538 20564
all 20565
all 20566
imp 20308 1625
imp 3106 1695
imp 20569 89
imp 20570 89
imp 20314 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 20313 20585
imp 20586 89
imp 20568 20587
imp 20588 89
imp 1688 20589
imp 1156 20590
imp 1686 20591
imp 1794 20592
imp 20237 20593
all 20594
all 20595
all 20596
imp 20354 1038
imp 1686 1162
imp 20599 89
imp 20600 89
imp 1085 20601
imp 20602 89
imp 20603 89
imp 20360 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20359 20618
imp 20619 89
imp 20598 20620
imp 20621 89
imp 1261 20622
imp 1156 20623
imp 1686 20624
imp 1224 20625
imp 13982 20626
all 20627
all 20628
all 20629
all 20630
spec 17068 0 17069
spec 20631 51 20632
spec 20597 5 20633
spec 20567 1 20634
spec 20536 51 20635
spec 20507 1 20636
spec 3 5 4166
mp 20477 20637 20638
mp 994 20639 4166
mp 598 20640 4166
mp 994 20641 4166
* 372 51
= 20643 1
= 20643 52
refl 20474
law 20646
subst 20645 55 1 19592 20647
subst 20644 52 1 9921 20648
mp 20475 20642 20649
mp 20258 4166 20650
intro 20651
gen 20652
mp 1026 13563 20653
intro 20654
dne 20655
gen 20656
mp 1717 20473 20657
intro 20658
spec 181 471 4166
imp 2388 5696
imp 8451 20661
= 5795 17
imp 20663 89
all 20664
imp 20665 89
imp 108 5799
imp 20666 20667
all 20668
spec 125 472 4166
spec 20669 254 20670
spec 20662 471 20671
mp 1037 20672 4166
spec 1042 112 4166
mp 1188 20674 4166
intro 20675
mp 1044 20673 20676
mp 16988 20660 20677
intro 20678
dne 20679
intro 20680
mp 1039 4166 20681
= 3386 945
imp 10655 14499
imp 20684 89
imp 20685 89
imp 2506 20686
imp 20687 89
imp 20688 89
imp 3106 20689
imp 20690 89
imp 20691 89
imp 20683 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
spec 1180 112 4166
= 3392 912
= 1033 1526
imp 20706 89
all 20707
imp 20708 89
+ 1531 508
= 17 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20709 20715
imp 20716 89
imp 20717 89
imp 1523 20718
imp 20719 89
imp 20720 89
imp 386 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 18043 89
imp 11137 20730
imp 20731 89
imp 20732 89
imp 1575 20733
imp 20734 89
imp 20735 89
imp 20729 20736
imp 20737 89
imp 20738 89
imp 20705 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
spec 20701 17 4166
= 4518 508
= 3072 1333
imp 20750 89
all 20751
imp 20752 89
+ 1338 471
= 17 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 20753 20759
imp 20760 89
imp 20761 89
imp 1330 20762
imp 20763 89
imp 20764 89
imp 386 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 18011 89
imp 11222 20774
imp 20775 89
imp 20776 89
imp 1224 20777
imp 20778 89
imp 20779 89
imp 20773 20780
imp 20781 89
imp 20782 89
imp 20749 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
spec 20745 5 4166
spec 20786 1 4166
mp 1188 4166 4166
mp 1224 4166 4166
mp 1156 4166 4166
mp 1261 20793 4166
intro 20794
mp 1281 14634 20795
intro 20796
mp 1284 20792 20797
intro 20798
mp 1287 20791 20799
intro 20800
mp 1290 20790 20801
intro 20802
mp 20788 20789 20803
intro 20804
mp 20747 20748 20805
intro 20806
mp 20703 20704 20807
intro 20808
intro 20809
mp 1183 20682 20810
intro 20811
intro 20812
intro 20813
intro 20814
intro 20815
intro 20816
gen 20817
gen 20818
gen 20819
gen 20820
gen 20821
gen 20822
gen 20823
mp 1620 20659 20824
intro 20825
imp 1037 2283
imp 1122 2291
imp 20828 89
imp 20829 89
imp 1085 20830
imp 20831 89
imp 20832 89
imp 1047 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 1044 20847
imp 20848 89
imp 20827 20849
imp 20850 89
imp 8502 104
imp 16295 20852
imp 8572 104
imp 9726 20854
all 20855
imp 9804 191
imp 8622 1416
imp 20858 89
imp 20859 89
imp 9810 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 9809 20874
imp 20875 89
imp 20857 20876
imp 20877 89
imp 20878 104
imp 9831 20879
all 20880
all 20881
spec 1442 471 4166
spec 20882 254 20883
spec 20856 1 20884
spec 20853 17 20885
mp 1468 20886 4166
mp 20851 20887 4166
subst 13472 1 17 20888 13523
subst 14495 17 1 20889 14605
subst 14459 112 5 14494 20890
subst 8981 59 671 20891 4166
intro 20892
mp 1471 4166 14612
intro 20894
dne 20895
mp 1469 20893 20896
intro 20897
mp 1468 4166 4166
intro 20899
intro 20900
mp 1471 4166 20901
intro 20902
dne 20903
mp 1468 20898 20904
intro 20905
mp 1472 4166 4166
intro 20907
intro 20908
mp 1474 4166 20909
intro 20910
dne 20911
mp 1472 20906 20912
intro 20913
mp 1474 4166 14636
intro 20915
dne 20916
mp 1259 20914 20917
intro 20918
mp 1475 20919 4166
mp 14457 4166 20920
intro 20921
gen 20922
mp 1477 4166 20923
intro 20924
dne 20925
mp 14456 4166 20926
intro 20927
gen 20928
mp 1480 4166 20929
intro 20930
dne 20931
intro 20932
intro 20933
intro 20934
gen 20935
gen 20936
gen 20937
gen 20938
gen 20939
mp 1608 20826 20940
intro 20941
= 127 112
= 254 127
= 471 254
* 471 193
* 254 193
= 20946 20947
* 508 193
= 20949 20946
= 508 471
imp 20950 20951
* 912 193
= 20953 221
= 912 5
imp 20954 20955
all 20956
spec 229 471 4166
spec 20957 254 20958
spec 20952 1 20959
= 6233 5665
* 508 671
= 20962 1
* 254 69
* 69 254
* 671 471
= 20966 1
* 471 671
= 1 20968
= 20968 1
= 20968 5665
refl 20964
law 20972
subst 20971 69 6672 9462 20973
subst 20970 11289 11276 11412 20974
subst 20969 20964 11276 20975 20973
= 20966 6200
refl 20965
law 20978
subst 20977 69 6672 9462 20979
subst 20967 11491 11276 11534 20980
subst 20967 11276 20964 20976 20981
= 1 20966
* 615 471
= 20984 127
imp 11137 20985
imp 12524 20986
imp 12717 20987
imp 12693 20988
imp 18041 20989
= 11977 254
imp 10655 20991
imp 1122 20992
imp 12775 20993
imp 12751 20994
imp 18074 20995
all 20996
imp 2414 12114
imp 8481 20998
imp 12809 20999
imp 18107 21000
all 21001
all 21002
imp 12820 12126
imp 12853 12199
imp 21005 89
imp 21006 89
imp 9349 21007
imp 21008 89
imp 21009 89
imp 12829 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 12827 21024
imp 21025 89
imp 21004 21026
imp 21027 89
imp 3942 12224
imp 8551 21029
imp 8527 21030
imp 21028 21031
all 21032
all 21033
all 21034
spec 12994 254 13071
spec 21035 127 21036
spec 21003 112 21037
spec 20997 17 21038
spec 20990 5 21039
mp 18009 21040 4166
mp 12642 21041 4166
mp 12524 21042 4166
mp 1358 21043 4166
mp 1818 21044 4166
subst 20983 20965 112 21045 20979
subst 13696 20965 20964 20982 21046
subst 13203 112 20964 21047 13081
subst 9466 9456 9430 13204 9464
= 20962 6233
* 471 69
refl 21051
law 21052
subst 21050 69 6672 9462 21053
subst 20963 9542 9430 9573 21054
subst 20963 9430 9456 21049 21055
subst 20963 9456 20964 21048 21056
subst 20961 69 193 4166 21057
mp 20948 20960 21058
mp 20945 4166 21059
intro 21060
gen 21061
mp 11152 11235 21062
intro 21063
dne 21064
mp 20944 4166 21065
intro 21066
gen 21067
mp 8816 8817 21068
intro 21069
dne 21070
mp 20943 4166 21071
intro 21072
gen 21073
mp 11139 11140 21074
intro 21075
dne 21076
mp 13695 4166 21077
intro 21078
gen 21079
mp 11139 11140 21080
intro 21081
dne 21082
mp 37 4166 21083
intro 21084
gen 21085
mp 1320 11112 21086
intro 21087
dne 21088
mp 104 4166 21089
intro 21090
spec 13429 1 13465
mp 1315 21092 4166
mp 1437 21093 4166
subst 13472 1 0 21094 13523
subst 7916 0 1 21095 13468
mp 104 4166 21096
intro 21097
mp 11107 21091 21098
intro 21099
dne 21100
intro 21101
intro 21102
gen 21103
gen 21104
gen 21105
gen 21106
mp 1443 20942 21107
intro 21108
mp 1278 4166 4166
intro 21110
intro 21111
mp 1305 4166 21112
intro 21113
dne 21114
mp 1277 21115 4166
intro 21116
intro 21117
gen 21118
gen 21119
gen 21120
mp 1311 21109 21121
intro 21122
mp 1183 4166 4166
intro 21124
intro 21125
mp 1185 4166 21126
intro 21127
dne 21128
mp 1044 21129 20676
= 20965 112
= 20966 127
* 14458 508
= 21133 254
* 6489 912
= 21135 471
* 6228 945
= 21137 1
= 1 508
= 5795 1060
imp 21140 89
all 21141
imp 21142 89
+ 1065 945
= 17 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
imp 21143 21149
imp 21150 89
imp 21151 89
imp 1055 21152
imp 21153 89
imp 21154 89
imp 386 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
= 5940 3917
imp 21164 89
all 21165
imp 21166 89
+ 3922 1046
= 17 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21167 21173
imp 21174 89
imp 21175 89
imp 3915 21176
imp 21177 89
imp 21178 89
imp 386 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
= 414 3917
imp 21188 89
all 21189
imp 21190 89
+ 3922 112
= 17 21192
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
imp 21191 21197
imp 21198 89
imp 21199 89
imp 3915 21200
imp 21201 89
imp 21202 89
imp 386 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 21208 89
all 21209
imp 21210 89
= 508 1
imp 21211 21212
imp 21187 21213
= 414 4037
imp 21215 89
all 21216
imp 21217 89
+ 4042 112
= 17 21219
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21218 21224
imp 21225 89
imp 21226 89
imp 4034 21227
imp 21228 89
imp 21229 89
imp 386 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21238 104
imp 4062 21239
all 21240
spec 581 1046 4166
spec 21241 471 21242
spec 21214 17 21243
mp 21163 21244 4166
mp 1085 21245 4166
refl 471
law 21247
subst 21139 471 17 21246 21248
* 6310 945
= 21250 112
= 1 471
= 5692 1097
imp 21253 89
all 21254
imp 21255 89
+ 1102 912
= 17 21257
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 21256 21262
imp 21263 89
imp 21264 89
imp 1093 21265
imp 21266 89
imp 21267 89
imp 386 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
= 414 1060
imp 21277 89
all 21278
imp 21279 89
+ 1065 112
= 17 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21280 21286
imp 21287 89
imp 21288 89
imp 1055 21289
imp 21290 89
imp 21291 89
imp 386 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
= 471 1
imp 21300 21301
imp 21163 21302
imp 21211 104
imp 3942 21304
all 21305
spec 581 945 4166
spec 21306 254 21307
spec 21303 5 21308
mp 21276 21309 4166
mp 1122 21310 4166
refl 254
law 21312
subst 21252 254 5 21311 21313
* 70 945
= 21315 112
= 1 254
= 1033 1333
imp 21318 89
all 21319
imp 21320 89
+ 1338 508
= 17 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21321 21327
imp 21328 89
imp 21329 89
imp 1330 21330
imp 21331 89
imp 21332 89
imp 386 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
= 5692 1526
imp 21342 89
all 21343
imp 21344 89
+ 1531 912
= 17 21346
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 21345 21351
imp 21352 89
imp 21353 89
imp 1523 21354
imp 21355 89
imp 21356 89
imp 386 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
imp 12604 8981
imp 21365 21366
imp 12548 104
imp 1122 21368
all 21369
spec 581 508 4166
spec 21370 127 21371
spec 21367 1 21372
mp 21341 21373 4166
= 253 10604
imp 21375 89
all 21376
imp 21377 89
+ 10609 127
= 17 21379
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 21378 21384
imp 21385 89
imp 21386 89
imp 10603 21387
imp 21388 89
imp 21389 89
imp 386 21390
imp 21391 89
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
= 1045 3357
= 7349 6364
= 127 912
imp 21400 21401
= 5444 13
= 254 5
imp 21403 21404
all 21405
spec 46 112 4166
spec 21406 508 21407
spec 21402 945 21408
= 13854 1
= 1 4366
refl 3357
law 21412
subst 21411 3357 1046 4166 21413
subst 21410 1046 3357 21414 4166
mp 21399 21409 21415
subst 21398 112 508 21416 4166
mp 11193 21374 21417
refl 127
law 21419
subst 21317 127 1 21418 21420
subst 21316 1 127 21421 4166
subst 21251 5 254 21314 21422
subst 21138 17 471 21249 21423
intro 21424
mp 1158 4166 4166
intro 21426
intro 21427
mp 1160 4166 21428
intro 21429
dne 21430
mp 1158 21425 21431
intro 21432
intro 20793
intro 21434
mp 1160 4166 21435
intro 21436
dne 21437
mp 1156 21433 21438
intro 21439
mp 1161 4166 4166
intro 21441
intro 21442
mp 1163 4166 21443
intro 21444
dne 21445
mp 1161 21440 21446
intro 21447
mp 1122 4166 4166
intro 21449
intro 21450
mp 1163 4166 21451
intro 21452
dne 21453
mp 1122 21448 21454
intro 21455
mp 1164 4166 4166
intro 21457
intro 21458
mp 1166 4166 21459
intro 21460
dne 21461
mp 1164 21456 21462
intro 21463
mp 1085 4166 4166
intro 21465
intro 21466
mp 1166 4166 21467
intro 21468
dne 21469
mp 1085 21464 21470
intro 21471
mp 1167 4166 4166
intro 21473
intro 21474
mp 1169 4166 21475
intro 21476
dne 21477
mp 1167 21472 21478
intro 21479
mp 1047 4166 4166
intro 21481
intro 21482
mp 1169 4166 21483
intro 21484
dne 21485
mp 1047 21480 21486
intro 21487
mp 1170 21488 4166
mp 21136 4166 21489
intro 21490
gen 21491
mp 1172 4166 21492
intro 21493
dne 21494
mp 21134 4166 21495
intro 21496
gen 21497
mp 1175 4166 21498
intro 21499
dne 21500
mp 21132 4166 21501
intro 21502
gen 21503
mp 1178 4166 21504
intro 21505
dne 21506
mp 21131 4166 21507
intro 21508
gen 21509
mp 1181 21130 21510
intro 21511
dne 21512
intro 21513
intro 21514
intro 21515
intro 21516
intro 21517
gen 21518
gen 21519
gen 21520
gen 21521
gen 21522
gen 21523
gen 21524
mp 1273 21123 21525
intro 21526
imp 507 606
all 21528
imp 1030 21529
all 21530
imp 438 606
all 21532
ind 1030
spec 440 1 4166
mp 438 21535 4166
subst 13472 1 51 21536 13523
spec 446 0 4166
subst 606 51 1 21537 21538
intro 21539
gen 21540
mp 21533 21534 21541
= 169 1032
imp 21543 89
all 21544
imp 21545 89
imp 21546 410
all 21547
all 21548
* 1949 5
s 21550
= 414 21551
imp 21552 89
all 21553
imp 21554 89
* 1 21551
+ 21556 112
= 17 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21555 21562
imp 21563 89
imp 21564 89
imp 21549 21565
imp 21566 89
imp 21567 89
imp 386 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
= 5 280
imp 21577 89
imp 1156 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21576 21583
spec 552 5 4166
spec 21584 1 21585
mp 507 21586 4166
subst 4210 5 543 4166 4247
= 442 275
imp 21589 89
all 21590
imp 21591 89
= 442 252
imp 21593 89
all 21594
imp 21595 89
= 442 260
imp 21597 89
all 21598
imp 21599 89
imp 606 21600
imp 21596 21601
spec 613 168 4166
spec 21602 1 21603
mp 21592 21604 8164
imp 1156 606
spec 21606 1 4166
mp 542 21607 4166
mp 606 21605 21608
subst 606 543 5 21588 21609
intro 21610
mp 544 4166 4166
intro 21612
intro 21613
mp 546 4166 21614
intro 21615
dne 21616
mp 544 21611 21617
intro 21618
mp 542 4166 4166
intro 21620
intro 21621
mp 546 4166 21622
intro 21623
dne 21624
mp 542 21619 21625
intro 21626
mp 547 21627 4166
mp 602 4166 21628
intro 21629
gen 21630
mp 549 21587 21631
intro 21632
dne 21633
intro 21634
gen 21635
intro 21636
gen 21637
mp 21531 21542 21638
mp 1031 21527 21639
intro 21640
imp 507 89
all 21642
imp 21643 89
imp 1027 21644
all 21645
imp 438 89
all 21647
imp 21648 89
ind 1027
spec 21647 51 4166
mp 598 21651 4166
intro 21652
mp 21649 21650 21653
imp 21576 89
all 21655
imp 21656 89
spec 21655 58 4166
s 11141
+ 21659 1
= 21660 21551
imp 21661 89
all 21662
imp 21663 89
+ 21556 11141
= 17 21665
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
imp 21664 21670
imp 21671 89
imp 21672 89
imp 21549 21673
imp 21674 89
imp 21675 89
imp 386 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 542 21684
spec 1023 5 4166
spec 21685 1 21686
mp 994 21687 4166
mp 1021 21658 21688
intro 21689
mp 21657 4166 21690
intro 21691
gen 21692
mp 1026 4166 21693
intro 21694
dne 21695
intro 21696
gen 21697
mp 21646 21654 21698
mp 1028 21641 21699
intro 21700
* 255 127
s 21702
+ 21703 1
= 21704 21551
imp 21705 89
all 21706
imp 21707 89
+ 21556 21702
= 17 21709
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
imp 21708 21714
imp 21715 89
imp 21716 89
imp 21549 21717
imp 21718 89
imp 21719 89
imp 386 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
all 21726
imp 21727 89
= 169 1232
imp 21729 89
all 21730
imp 21731 89
imp 21732 410
all 21733
all 21734
* 472 254
s 21736
+ 21737 1
* 10821 5
s 21739
= 21738 21740
imp 21741 89
all 21742
imp 21743 89
* 1 21740
+ 21745 21736
= 17 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 21744 21751
imp 21752 89
imp 21753 89
imp 21735 21754
imp 21755 89
imp 21756 89
imp 386 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
= 7 695
imp 21766 89
all 21767
imp 21768 89
* 1 695
+ 21770 5
= 471 21771
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21769 21776
imp 21777 89
imp 21778 321
imp 21732 21779
all 21780
all 21781
imp 21782 89
imp 21753 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
all 21789
= 414 3176
imp 21791 89
all 21792
imp 21793 89
+ 3181 112
= 17 21795
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 21794 21800
imp 21801 89
imp 825 321
imp 3170 21803
all 21804
all 21805
imp 21806 89
imp 21802 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
* 275 17
= 945 914
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
imp 911 21821
imp 21822 89
imp 21823 321
imp 905 21824
all 21825
all 21826
imp 21827 89
imp 901 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
all 21836
all 21837
spec 937 5 4166
spec 21838 1 21839
spec 935 275 21840
spec 21815 21816 21841
* 1032 471
s 21843
+ 21844 1
= 21845 3176
imp 21846 89
all 21847
imp 21848 89
+ 3181 21843
= 17 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21849 21855
imp 21856 89
imp 21857 89
imp 3173 21858
imp 21859 89
imp 21860 89
imp 386 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
* 1232 508
s 21870
+ 21871 1
= 21872 7396
imp 21873 89
all 21874
imp 21875 89
+ 7401 21870
= 17 21877
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
imp 21876 21882
imp 21883 89
imp 21884 89
imp 7393 21885
imp 21886 89
imp 21887 89
imp 386 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
= 112 379
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
imp 377 21901
imp 21902 89
= 254 314
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 312 21908
imp 21909 89
= 254 402
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
imp 400 21915
imp 21916 89
imp 21910 21917
imp 3170 21918
all 21919
all 21920
= 112 21850
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21849 21926
imp 21927 89
imp 21928 89
imp 21921 21929
imp 21930 89
imp 21931 89
imp 21903 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
spec 21894 5 4166
spec 21935 1 4166
s 10076
= 371 21940
imp 21941 89
all 21942
imp 21943 89
* 1 21940
+ 21945 51
= 127 21946
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
imp 21944 21951
imp 21952 89
= 442 472
imp 21954 89
all 21955
imp 21956 89
= 442 1032
imp 21958 89
all 21959
imp 21960 89
* 51 127
s 21962
= 7 21963
imp 21964 89
all 21965
imp 21966 89
* 1 21963
+ 21968 5
= 254 21969
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
imp 21967 21974
imp 21975 89
s 6671
= 7 21977
imp 21978 89
all 21979
imp 21980 89
* 1 21977
+ 21982 5
= 112 21983
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
imp 21981 21988
imp 21989 89
imp 21976 21990
imp 21961 21991
spec 21781 0 4166
spec 21992 51 21993
spec 446 254 4166
mp 21957 21994 21995
mp 21953 21996 4166
mp 386 4166 21997
= 5 508
imp 21999 89
* 394 254
s 22001
= 393 22002
imp 22003 89
all 22004
imp 22005 89
* 1 22002
+ 22007 391
= 471 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 22006 22013
imp 22014 89
= 15941 1232
imp 22016 89
all 22017
imp 22018 89
= 15136 1197
imp 22020 89
all 22021
imp 22022 89
* 15135 471
s 22024
= 7 22025
imp 22026 89
all 22027
imp 22028 89
* 1 22025
+ 22030 5
= 508 22031
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
imp 22029 22036
imp 22037 89
* 15135 127
s 22039
= 7 22040
imp 22041 89
all 22042
imp 22043 89
* 1 22040
+ 22045 5
= 254 22046
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 22044 22051
imp 22052 89
imp 22038 22053
imp 22023 22054
imp 921 21778
imp 7390 22056
all 22057
spec 22058 6 4166
spec 22055 58 22059
= 15136 6
imp 22061 89
all 22062
imp 22063 89
imp 20208 22064
spec 175 6 4166
spec 22065 508 22066
mp 1126 22067 4166
mp 22019 22060 22068
= 414 945
imp 22070 89
all 22071
imp 22072 89
* 275 471
s 22074
= 7 22075
imp 22076 89
all 22077
imp 22078 89
* 1 22075
+ 22080 5
= 508 22081
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 22079 22086
imp 22087 89
+ 10604 1
= 22089 22025
imp 22090 89
all 22091
imp 22092 89
+ 22030 2779
= 508 22094
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
imp 22093 22099
imp 22100 89
imp 22088 22101
imp 22073 22102
* 394 508
s 22104
= 393 22105
imp 22106 89
all 22107
imp 22108 89
* 1 22105
+ 22110 391
= 912 22111
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
imp 22109 22116
imp 22117 89
imp 921 22118
imp 1228 22119
all 22120
spec 22121 5 4166
spec 22103 1 22122
mp 1126 22123 4166
all 22058
imp 2072 955
all 22126
all 22127
= 414 1197
imp 22129 89
all 22130
imp 22131 89
imp 362 22088
imp 22132 22133
imp 22128 22134
* 168 945
s 22136
= 7 22137
imp 22138 89
all 22139
imp 22140 89
* 1 22137
+ 22142 5
= 1046 22143
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
imp 22141 22148
imp 22149 89
imp 22150 921
imp 1893 22151
all 22152
all 22153
imp 21778 921
imp 7390 22155
imp 22154 22156
all 22157
* 168 1046
s 22159
= 7 22160
imp 22161 89
all 22162
imp 22163 89
* 1 22160
+ 22165 5
= 1189 22166
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 22164 22171
imp 22172 89
imp 22173 954
imp 810 22174
all 22175
all 22176
imp 825 954
imp 962 22178
imp 22177 22179
all 22180
all 22181
* 168 1189
s 22183
= 7 22184
imp 22185 89
all 22186
imp 22187 89
* 1 22184
+ 22189 5
= 1094 22190
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 22188 22195
imp 22196 89
= 1046 818
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 816 22202
imp 22203 89
imp 22197 22204
imp 810 22205
all 22206
all 22207
= 912 866
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 864 22213
imp 22214 89
imp 22215 22150
imp 962 22216
imp 22208 22217
all 22218
all 22219
all 22220
* 168 1094
s 22222
= 7 22223
imp 22224 89
all 22225
imp 22226 89
* 1 22223
+ 22228 5
= 1057 22229
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
imp 22227 22234
imp 22235 89
imp 22236 825
imp 810 22237
all 22238
all 22239
imp 969 22173
imp 962 22241
imp 22240 22242
all 22243
all 22244
all 22245
all 22246
= 1086 947
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
imp 944 22252
imp 22253 89
imp 22254 825
imp 810 22255
all 22256
all 22257
= 1094 818
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 816 22263
imp 22264 89
imp 969 22265
imp 962 22266
imp 22258 22267
all 22268
all 22269
all 22270
all 22271
all 22272
spec 978 254 4166
spec 22273 127 22274
spec 22247 112 22275
spec 22221 17 22276
spec 22182 1032 22277
spec 22158 5 22278
spec 22135 1 22279
mp 22125 22280 4166
mp 21732 22281 4166
mp 321 22282 4166
mp 21778 22124 22283
mp 22015 22069 22284
intro 22285
= 25 912
imp 22287 89
all 22288
imp 22289 89
imp 7916 89
imp 22291 20208
imp 121 22292
spec 210 5 4166
spec 22293 508 22294
= 414 6
imp 22296 89
all 22297
imp 22298 89
imp 22299 121
spec 629 5 4166
spec 22300 508 22301
mp 21732 22302 4166
mp 22290 22295 22303
mp 22000 22304 4166
mp 1126 22286 22305
mp 409 4166 22306
intro 22307
s 6657
+ 22309 1
s 6
* 22311 127
s 22312
= 22310 22313
imp 22314 89
all 22315
imp 22316 89
* 1 22313
+ 22318 6657
= 254 22319
imp 22320 89
all 22321
imp 22322 89
imp 22323 89
imp 22317 22324
imp 22325 89
subst 4210 5 508 4166 4247
+ 1199 1
* 2076 127
s 22329
= 22328 22330
imp 22331 89
all 22332
imp 22333 89
* 1 22330
+ 22335 1198
= 254 22336
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
imp 22334 22341
imp 22342 89
= 7 17190
imp 22344 89
all 22345
imp 22346 89
* 1 17190
+ 22348 5
= 127 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22347 22354
imp 22355 89
= 1033 17190
imp 22357 89
all 22358
imp 22359 89
+ 22348 508
= 127 22361
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22360 22366
imp 22367 89
= 5692 17216
imp 22369 89
all 22370
imp 22371 89
* 1 17216
+ 22373 912
= 254 22374
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
imp 22372 22379
imp 22380 89
= 7 17216
imp 22382 89
all 22383
imp 22384 89
+ 22373 5
= 254 22386
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
imp 22385 22391
imp 22392 89
imp 22393 21212
imp 22381 22394
= 169 11647
imp 22396 89
all 22397
imp 22398 89
* 1 11647
+ 22400 17
= 471 22401
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 22399 22406
imp 22407 89
= 7 11647
imp 22409 89
all 22410
imp 22411 89
+ 22400 5
= 471 22413
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
imp 22412 22418
imp 22419 89
imp 22420 104
imp 22408 22421
all 22422
= 169 22075
imp 22424 89
all 22425
imp 22426 89
+ 22080 17
= 508 22428
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
imp 22427 22433
imp 22434 89
imp 22088 104
imp 22435 22436
all 22437
all 22438
= 912 343
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 341 22444
imp 22445 89
= 912 355
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 354 22451
imp 22452 89
imp 22453 104
imp 22446 22454
all 22455
all 22456
all 22457
spec 368 112 4166
spec 22458 17 22459
spec 22439 508 22460
spec 22423 471 22461
spec 22395 1 22462
= 1033 10112
imp 22464 89
all 22465
imp 22466 89
* 1 10112
+ 22468 508
= 471 22469
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
imp 22467 22474
imp 22475 89
= 5692 1232
imp 22477 89
all 22478
imp 22479 89
= 5795 1197
imp 22481 89
all 22482
imp 22483 89
= 7 10221
imp 22485 89
all 22486
imp 22487 89
* 1 10221
+ 22489 5
= 508 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22488 22495
imp 22496 89
imp 22497 22393
imp 22484 22498
spec 22058 508 4166
spec 22499 471 22500
spec 92 1032 4166
mp 22480 22501 22502
mp 22476 22503 4166
mp 22368 22463 22504
= 169 739
imp 22506 89
all 22507
imp 22508 89
* 1 739
+ 22510 17
= 254 22511
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22509 22516
imp 22517 89
subst 22518 5 508 4166 4166
mp 22356 22505 22519
subst 22343 471 1 22520 4166
subst 22326 508 5 22327 22521
mp 409 4166 22522
intro 22523
mp 22000 22308 22524
intro 22525
dne 22526
intro 22527
intro 22528
gen 22529
gen 22530
mp 21735 4166 22531
mp 21753 22532 4166
intro 22533
mp 21756 21998 22534
intro 22535
mp 21759 21939 22536
intro 22537
mp 21937 21938 22538
intro 22539
intro 22540
mp 21782 4166 4166
intro 22542
intro 22543
mp 21784 4166 22544
intro 22545
dne 22546
mp 21782 22541 22547
intro 22548
mp 21753 4166 4166
intro 22550
intro 22551
mp 21784 4166 22552
intro 22553
dne 22554
mp 21753 22549 22555
intro 22556
mp 21785 22557 4166
mp 21896 4166 22558
intro 22559
gen 22560
mp 21787 4166 22561
intro 22562
dne 22563
mp 21869 4166 22564
intro 22565
gen 22566
mp 21790 21842 22567
intro 22568
dne 22569
intro 22570
mp 901 4166 4166
intro 22572
intro 22573
mp 984 4166 22574
intro 22575
dne 22576
mp 901 22571 22577
intro 22578
mp 982 4166 4166
intro 22580
intro 22581
mp 984 4166 22582
intro 22583
dne 22584
mp 982 22579 22585
intro 22586
mp 985 4166 4166
intro 22588
intro 22589
mp 987 4166 22590
intro 22591
dne 22592
mp 985 22587 22593
intro 22594
mp 386 4166 4166
intro 22596
intro 22597
mp 987 4166 22598
intro 22599
dne 22600
mp 386 22595 22601
intro 22602
mp 988 22603 4166
mp 21765 4166 22604
intro 22605
gen 22606
mp 990 4166 22607
intro 22608
dne 22609
mp 21728 4166 22610
intro 22611
gen 22612
mp 993 4166 22613
intro 22614
dne 22615
intro 22616
gen 22617
gen 22618
mp 1024 21701 22619
intro 22620
* 275 508
s 22622
= 7 22623
imp 22624 89
all 22625
imp 22626 89
* 1 22623
+ 22628 5
= 912 22629
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
imp 22627 22634
imp 22635 89
imp 22636 89
all 22637
imp 954 89
all 22639
imp 22640 89
= 1046 314
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 312 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
all 22651
spec 469 471 4166
spec 22652 254 22653
spec 22641 5 22654
= 169 22623
imp 22656 89
all 22657
imp 22658 89
+ 22628 17
= 912 22660
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
imp 22659 22665
imp 22666 89
* 252 912
s 22668
= 7 22669
imp 22670 89
all 22671
imp 22672 89
* 1 22669
+ 22674 5
= 945 22675
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
imp 22673 22680
imp 22681 89
= 169 698
imp 22683 89
all 22684
imp 22685 89
* 1 698
+ 22687 17
= 471 22688
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 22686 22693
imp 22694 89
= 7 698
imp 22696 89
all 22697
imp 22698 89
+ 22687 5
= 471 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22699 22705
imp 22706 89
* 252 471
s 22708
= 169 22709
imp 22710 89
all 22711
imp 22712 89
* 1 22709
+ 22714 17
= 508 22715
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 22713 22720
imp 22721 89
= 7 22709
imp 22723 89
all 22724
imp 22725 89
+ 22714 5
= 508 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22726 22732
imp 22733 89
imp 22734 104
imp 22722 22735
* 255 508
s 22737
= 169 22738
imp 22739 89
all 22740
imp 22741 89
* 1 22738
+ 22743 17
= 912 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
imp 22742 22749
imp 22750 89
= 7 22738
imp 22752 89
all 22753
imp 22754 89
+ 22743 5
= 912 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22755 22761
imp 22762 89
imp 22763 104
imp 22751 22764
all 22765
* 275 912
s 22767
= 169 22768
imp 22769 89
all 22770
imp 22771 89
* 1 22768
+ 22773 17
= 945 22774
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
imp 22772 22779
imp 22780 89
= 7 22768
imp 22782 89
all 22783
imp 22784 89
+ 22773 5
= 945 22786
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
imp 22785 22791
imp 22792 89
imp 22793 104
imp 22781 22794
all 22795
all 22796
= 1046 343
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
imp 341 22802
imp 22803 89
= 1046 355
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
imp 354 22809
imp 22810 89
imp 22811 104
imp 22804 22812
all 22813
all 22814
all 22815
spec 368 254 4166
spec 22816 127 22817
spec 22797 17 22818
spec 22766 1 22819
spec 22736 5 22820
imp 22682 22734
imp 1887 22822
imp 905 22151
all 22824
spec 22825 17 4166
spec 22823 1 22826
mp 2066 22827 4166
mp 22636 22828 4166
mp 22707 22821 22829
mp 22695 22830 4166
subst 22682 1 5 22831 4166
mp 22667 4166 22832
intro 22833
gen 22834
mp 22638 22655 22835
intro 22836
dne 22837
intro 22838
intro 22839
intro 22840
gen 22841
gen 22842
gen 22843
gen 22844
gen 22845
gen 22846
gen 22847
mp 979 22621 22848
intro 22849
imp 686 645
imp 606 22851
all 22852
+ 13573 1
= 22854 5
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
imp 22853 22859
imp 22860 89
imp 22861 89
imp 606 22862
imp 22863 89
imp 22864 89
all 22865
= 13576 5
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
imp 648 22871
imp 22872 89
imp 22873 89
imp 606 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
spec 658 113 4166
spec 22879 5 22880
imp 954 321
imp 512 22882
all 22883
all 22884
imp 22885 89
imp 565 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 921 873
imp 905 22895
all 22896
all 22897
imp 22898 89
all 22899
imp 8707 645
imp 606 22901
all 22902
imp 954 873
imp 512 22904
all 22905
all 22906
imp 22907 89
all 22908
imp 22909 89
imp 2566 22910
imp 22903 22911
imp 606 22912
imp 22150 873
imp 810 22914
all 22915
all 22916
imp 22917 89
all 22918
imp 22919 89
imp 2388 22920
imp 648 22921
imp 606 22922
all 22923
= 1189 818
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 816 22929
imp 22930 89
imp 22931 873
imp 810 22932
all 22933
all 22934
imp 22935 89
all 22936
imp 22937 89
imp 3906 22938
imp 648 22939
imp 606 22940
all 22941
all 22942
spec 886 127 4166
spec 22943 112 22944
spec 22924 17 22945
spec 22913 1 22946
mp 606 22947 4166
mp 22853 22948 4166
= 2476 13573
imp 22950 89
all 22951
imp 22952 89
= 1040 1322
imp 22954 89
all 22955
imp 22956 89
imp 22870 2566
imp 22957 22958
= 2384 17
imp 22960 89
all 22961
imp 22962 89
imp 108 2388
imp 22963 22964
all 22965
spec 125 127 4166
spec 22966 10061 22967
spec 22959 1 22968
= 10061 10061
spec 22951 5 4166
refl 10061
law 22972
mp 22970 22971 22973
intro 22974
mp 22953 22969 22975
mp 22858 22976 4166
mp 2480 22949 22977
imp 22150 321
imp 1126 22979
all 22980
all 22981
imp 22982 89
imp 13623 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
= 253 21659
imp 22992 89
all 22993
imp 22994 89
* 1 21659
+ 22996 127
= 5 22997
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
imp 22995 23002
imp 23003 89
= 127 21771
imp 23005 89
all 23006
imp 23007 89
imp 23008 89
imp 21769 23009
imp 23010 89
= 112 21771
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 21769 23016
imp 23017 89
imp 23011 23018
imp 512 23019
all 23020
all 23021
imp 23022 89
imp 23004 23023
imp 23024 89
imp 23025 89
all 23026
imp 8707 730
imp 606 23028
all 23029
= 8 471
imp 23031 89
all 23032
imp 23033 89
imp 23034 796
imp 606 23035
all 23036
s 11144
= 169 23038
imp 23039 89
all 23040
imp 23041 89
* 1 23038
+ 23043 17
= 5 23044
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
imp 23042 23049
imp 23050 89
= 254 818
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 816 23056
imp 23057 89
imp 23058 832
imp 1126 23059
all 23060
all 23061
imp 23062 89
imp 23051 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 641 23068
imp 23037 23069
imp 792 23070
imp 641 690
imp 606 23072
all 23073
= 5 22688
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
imp 22686 23079
imp 23080 89
= 471 914
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
imp 911 23086
imp 23087 89
= 112 914
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
imp 911 23093
imp 23094 89
imp 23088 23095
imp 810 23096
all 23097
all 23098
imp 23099 89
imp 23081 23100
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 686 23105
imp 23074 23106
imp 682 23107
all 23108
spec 848 1 4166
spec 847 5 23110
spec 23109 112 23111
spec 23071 17 23112
mp 602 23113 4166
mp 23030 23114 4166
= 13576 17
imp 23116 89
all 23117
imp 23118 89
= 113 1322
imp 23120 89
all 23121
imp 23122 89
= 128 6576
imp 23124 89
all 23125
imp 23126 89
+ 6576 1
= 23128 5
imp 23129 89
all 23130
imp 23131 89
imp 23132 858
imp 23127 23133
imp 108 2480
imp 8759 23135
all 23136
spec 125 17 4166
spec 23137 13573 23138
spec 23134 5 23139
+ 17 254
= 23141 13573
spec 23121 254 4166
spec 8363 254 8364
mp 23142 23143 23144
intro 23145
mp 23123 23140 23146
mp 23119 23147 4166
mp 117 23115 23148
= 3072 1637
imp 23150 89
all 23151
imp 23152 89
+ 1642 471
= 17 23154
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 23153 23159
imp 23160 89
imp 22173 321
imp 1632 23162
all 23163
all 23164
imp 23165 89
imp 23161 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
spec 23172 1 4166
imp 954 23018
imp 512 23176
all 23177
all 23178
imp 23179 89
imp 23004 23180
imp 23181 89
spec 22986 17 4166
mp 23004 4166 4166
= 254 22081
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
imp 22079 23189
imp 23190 89
= 127 22081
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
imp 22079 23196
imp 23197 89
imp 23191 23198
imp 7835 23199
= 254 914
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 911 23205
imp 23206 89
imp 23088 23207
imp 1632 23208
all 23209
spec 23210 5 4166
spec 23200 1 23211
mp 512 23212 4166
* 275 945
s 23214
= 7 23215
imp 23216 89
all 23217
imp 23218 89
* 1 23215
+ 23220 5
= 1046 23221
imp 23222 89
all 23223
imp 23224 89
imp 23225 89
imp 23219 23226
imp 23227 89
imp 23228 23191
imp 7835 23229
imp 22173 23088
imp 1632 23231
all 23232
spec 23233 5 4166
spec 23230 1 23234
mp 512 23235 4166
mp 954 23236 4166
mp 23011 23213 23237
intro 23238
intro 23239
gen 23240
gen 23241
mp 23179 23184 23242
intro 23243
mp 23182 23183 23244
intro 23245
mp 22988 23175 23246
intro 23247
intro 23248
mp 23022 4166 4166
intro 23250
intro 23251
mp 23024 4166 23252
intro 23253
dne 23254
mp 23022 23249 23255
intro 23256
intro 23184
intro 23258
mp 23024 4166 23259
intro 23260
dne 23261
mp 23004 23257 23262
intro 23263
mp 23025 23264 4166
mp 23174 4166 23265
intro 23266
gen 23267
mp 23027 23149 23268
intro 23269
dne 23270
mp 22991 4166 23271
intro 23272
gen 23273
mp 22900 22978 23274
intro 23275
dne 23276
intro 23277
mp 22858 4166 4166
intro 23279
intro 23280
mp 22860 4166 23281
intro 23282
dne 23283
mp 22858 23278 23284
intro 23285
mp 22853 4166 4166
intro 23287
intro 23288
mp 22860 4166 23289
intro 23290
dne 23291
mp 22853 23286 23292
intro 23293
mp 22861 4166 4166
intro 23295
intro 23296
mp 22863 4166 23297
intro 23298
dne 23299
mp 22861 23294 23300
intro 23301
mp 606 4166 4166
intro 23303
intro 23304
mp 22863 4166 23305
intro 23306
dne 23307
mp 606 23302 23308
intro 23309
mp 22864 23310 4166
mp 22894 4166 23311
intro 23312
gen 23313
mp 22866 22881 23314
intro 23315
dne 23316
gen 23317
gen 23318
gen 23319
gen 23320
mp 938 22850 23321
intro 23322
imp 921 23018
imp 14861 23324
all 23325
all 23326
imp 23327 89
all 23328
imp 23329 89
imp 641 23330
all 23331
spec 23331 5 4166
spec 92 5 4166
mp 16842 23333 23334
intro 23335
= 169 252
imp 23337 89
all 23338
imp 23339 89
imp 23340 23324
all 23341
all 23342
imp 23343 89
all 23344
imp 23345 89
imp 737 23346
imp 23331 23347
all 23348
imp 390 874
all 23350
all 23351
imp 23352 89
all 23353
imp 23354 89
imp 20236 23355
ind 23331
= 0 314
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
imp 312 23362
imp 23363 89
imp 21778 23364
imp 390 23365
all 23366
all 23367
spec 23353 0 4166
imp 97 20208
imp 13976 23370
spec 20213 0 20214
spec 23371 5 23372
mp 390 23373 4166
spec 97 5 4166
mp 20236 23374 23375
mp 16837 20204 23376
intro 23377
dne 23378
intro 23379
intro 23380
gen 23381
gen 23382
mp 23368 23369 23383
intro 23384
intro 23385
mp 23356 23357 23386
mp 641 4166 4166
= 169 255
imp 23389 89
all 23390
imp 23391 89
imp 954 832
imp 23392 23393
all 23394
all 23395
imp 23396 89
all 23397
imp 23398 89
imp 22088 89
all 23400
imp 921 89
all 23402
imp 23403 89
= 945 314
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 312 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
all 23414
spec 469 254 4166
spec 23415 127 23416
spec 23404 5 23417
imp 22150 23095
imp 476 23419
all 23420
all 23421
imp 23422 89
all 23423
imp 23424 89
* 252 254
s 23426
= 169 23427
imp 23428 89
all 23429
imp 23430 89
* 1 23427
+ 23432 17
= 5 23433
imp 23434 89
all 23435
imp 23436 89
imp 23437 89
imp 23431 23438
imp 23439 89
imp 23207 23095
imp 905 23441
all 23442
all 23443
imp 23444 89
imp 23440 23445
imp 23446 89
imp 23447 89
all 23448
= 442 254
imp 23450 89
all 23451
imp 23452 89
= 59 471
imp 23454 89
all 23455
imp 23456 89
imp 8707 23457
imp 606 23458
all 23459
* 255 471
s 23461
= 169 23462
imp 23463 89
all 23464
imp 23465 89
* 1 23462
+ 23467 17
= 5 23468
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
imp 23466 23473
imp 23474 89
= 471 947
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
imp 944 23480
imp 23481 89
= 112 947
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
imp 944 23487
imp 23488 89
imp 23482 23489
imp 512 23490
all 23491
all 23492
imp 23493 89
imp 23475 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 8707 23499
imp 23460 23500
imp 23453 23501
= 442 471
imp 23503 89
all 23504
imp 23505 89
= 59 508
imp 23507 89
all 23508
imp 23509 89
imp 641 23510
imp 606 23511
all 23512
= 5 22660
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
imp 22659 23518
imp 23519 89
= 508 22143
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
imp 22141 23525
imp 23526 89
= 112 22143
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
imp 22141 23532
imp 23533 89
imp 23527 23534
imp 810 23535
all 23536
all 23537
imp 23538 89
imp 23520 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
imp 23034 23544
imp 23513 23545
imp 23506 23546
all 23547
= 912 818
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
imp 816 23553
imp 23554 89
imp 23555 832
imp 810 23556
all 23557
all 23558
imp 23559 89
imp 806 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 641 23565
imp 799 23566
imp 792 23567
all 23568
all 23569
spec 848 5 4166
spec 23570 112 23571
spec 23548 17 23572
spec 23502 1 23573
mp 682 23574 4166
= 8 508
imp 23576 89
all 23577
imp 23578 89
imp 23579 23457
imp 606 23580
spec 23581 1 4166
mp 606 23582 4166
imp 2480 108
imp 8754 23584
spec 125 1 4166
spec 124 112 23586
spec 23585 254 23587
mp 686 23588 4166
mp 15639 23589 4166
mp 23034 23583 23590
intro 23591
intro 23592
gen 23593
mp 693 23575 23594
imp 3906 108
imp 22290 23596
spec 124 471 23586
spec 23597 112 23598
* 252 508
s 23600
= 7 23601
imp 23602 89
all 23603
imp 23604 89
* 1 23601
+ 23606 5
= 912 23607
imp 23608 89
all 23609
imp 23610 89
imp 23611 89
imp 23605 23612
imp 23613 89
= 8 912
imp 23615 89
all 23616
imp 23617 89
imp 23614 23618
= 8 945
imp 23620 89
all 23621
imp 23622 89
imp 954 23623
all 23624
= 8 1046
imp 23626 89
all 23627
imp 23628 89
imp 22648 23629
all 23630
all 23631
spec 853 471 4166
spec 23632 254 23633
spec 23625 17 23634
spec 23619 1 23635
mp 22088 23636 4166
mp 23579 23599 23637
mp 6993 23638 4166
mp 686 23595 23639
imp 22173 23489
imp 21546 23641
all 23642
all 23643
imp 23644 89
all 23645
imp 23646 89
spec 23645 1 4166
= 5 254
imp 23649 89
= 471 22786
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
imp 22785 23655
imp 23656 89
= 127 22786
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 22785 23662
imp 23663 89
imp 23657 23664
imp 7791 23665
= 254 22143
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 22141 23671
imp 23672 89
imp 23527 23673
imp 1126 23674
all 23675
spec 23676 5 4166
spec 23666 1 23677
mp 905 23678 4166
* 275 1046
s 23680
= 7 23681
imp 23682 89
all 23683
imp 23684 89
* 1 23681
+ 23686 5
= 1189 23687
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
imp 23685 23692
imp 23693 89
imp 23694 23657
imp 7791 23695
imp 22197 23527
imp 1126 23697
all 23698
spec 23699 5 4166
spec 23696 1 23700
mp 905 23701 4166
mp 22150 23702 4166
mp 23207 23679 23703
intro 23704
spec 22293 254 22294
spec 22300 254 22301
mp 476 23707 4166
mp 13438 23706 23708
mp 23650 23709 4166
mp 905 23705 23710
mp 23095 4166 23711
intro 23712
* 6 912
s 23714
= 169 23715
imp 23716 89
all 23717
imp 23718 89
* 1 23715
+ 23720 17
= 127 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23719 23726
imp 23727 89
subst 4210 5 254 4166 4247
* 472 945
s 23730
= 7 23731
imp 23732 89
all 23733
imp 23734 89
* 1 23731
+ 23736 5
= 1046 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23735 23742
imp 23743 89
* 1032 912
s 23745
= 7 23746
imp 23747 89
all 23748
imp 23749 89
* 1 23746
+ 23751 5
= 127 23752
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 23750 23757
imp 23758 89
= 253 23731
imp 23760 89
all 23761
imp 23762 89
+ 23736 127
= 1046 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23763 23769
imp 23770 89
* 1032 1046
s 23772
= 1056 23773
imp 23774 89
all 23775
imp 23776 89
* 1 23773
+ 23778 254
= 1189 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23777 23784
imp 23785 89
= 7 23773
imp 23787 89
all 23788
imp 23789 89
+ 23778 5
= 1189 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 23790 23796
imp 23797 89
imp 23798 13696
imp 23786 23799
* 1232 1189
s 23801
= 169 23802
imp 23803 89
all 23804
imp 23805 89
* 1 23802
+ 23807 17
= 1094 23808
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
imp 23806 23813
imp 23814 89
= 7 23802
imp 23816 89
all 23817
imp 23818 89
+ 23807 5
= 1094 23820
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
imp 23819 23825
imp 23826 89
imp 23827 104
imp 23815 23828
all 23829
* 275 1094
s 23831
= 169 23832
imp 23833 89
all 23834
imp 23835 89
* 1 23832
+ 23837 17
= 1057 23838
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 23836 23843
imp 23844 89
= 7 23832
imp 23846 89
all 23847
imp 23848 89
+ 23837 5
= 1057 23850
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
imp 23849 23855
imp 23856 89
imp 23857 104
imp 23845 23858
all 23859
all 23860
= 1086 343
imp 23862 89
all 23863
imp 23864 89
imp 23865 89
imp 341 23866
imp 23867 89
= 1086 355
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 354 23873
imp 23874 89
imp 23875 104
imp 23868 23876
all 23877
all 23878
all 23879
spec 368 945 4166
spec 23880 912 23881
spec 23861 254 23882
spec 23830 112 23883
spec 23800 1 23884
mp 23771 23885 4166
mp 23744 23886 4166
subst 23759 112 1 23887 4166
intro 23888
* 6 1046
s 23890
= 169 23891
imp 23892 89
all 23893
imp 23894 89
* 1 23891
+ 23896 17
= 1189 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23895 23902
imp 23903 89
subst 21252 254 5 23729 21313
subst 23904 5 254 23905 4166
mp 23744 23889 23906
subst 23728 254 5 23729 23907
mp 23095 4166 23908
intro 23909
mp 23650 23713 23910
intro 23911
dne 23912
intro 23913
intro 23914
gen 23915
gen 23916
mp 23422 23648 23917
intro 23918
intro 23919
mp 23444 4166 4166
intro 23921
intro 23922
mp 23446 4166 23923
intro 23924
dne 23925
mp 23444 23920 23926
intro 23927
mp 23440 4166 4166
intro 23929
intro 23930
mp 23446 4166 23931
intro 23932
dne 23933
mp 23440 23928 23934
intro 23935
mp 23447 23936 4166
mp 23647 4166 23937
intro 23938
gen 23939
mp 23449 23640 23940
intro 23941
dne 23942
mp 23425 4166 23943
intro 23944
gen 23945
mp 23401 23418 23946
intro 23947
dne 23948
mp 23399 4166 23949
intro 23950
gen 23951
mp 23329 23388 23952
intro 23953
dne 23954
intro 23955
= 25 168
imp 23957 89
all 23958
imp 23959 89
imp 186 108
imp 23960 23961
spec 124 193 23586
spec 23962 17 23963
spec 102 1 4166
mp 102 23964 23965
mp 737 23966 4166
mp 641 23956 23967
intro 23968
intro 23969
gen 23970
mp 23349 23387 23971
mp 23332 23336 23972
intro 23973
intro 23974
intro 23975
gen 23976
gen 23977
gen 23978
gen 23979
mp 887 23323 23980
intro 23981
mp 318 4166 4166
intro 23983
intro 23984
mp 320 4166 23985
intro 23986
dne 23987
+ 5 313
= 23989 127
spec 8752 313 4166
* 5 337
+ 17 23992
= 23993 1
subst 21317 127 314 4166 21420
spec 6667 313 6668
subst 23994 314 127 23995 23996
mp 23990 23991 23997
intro 23998
mp 8754 4166 23999
intro 24000
gen 24001
mp 317 23988 24002
intro 24003
dne 24004
intro 24005
gen 24006
gen 24007
gen 24008
gen 24009
mp 854 23982 24010
intro 24011
* 6 254
s 24013
* 24014 1
* 23427 17
s 24016
= 24015 24017
imp 24018 89
all 24019
imp 24020 89
imp 2282 24021
all 24022
imp 24023 89
all 24024
imp 204 690
imp 606 24026
all 24027
* 6 471
s 24029
* 24030 1
* 22075 17
s 24032
= 24031 24033
imp 24034 89
all 24035
imp 24036 89
imp 737 24037
all 24038
imp 24039 89
all 24040
imp 24041 89
imp 24028 24042
imp 682 24043
spec 754 17 4166
spec 24044 5 24045
mp 792 24046 4166
mp 799 24047 4166
= 414 23427
imp 24049 89
all 24050
imp 24051 89
+ 23432 112
= 5 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
imp 24052 24058
imp 24059 89
imp 921 23095
imp 905 24061
all 24062
all 24063
imp 24064 89
imp 24060 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
* 337 5
s 24071
* 336 254
+ 24073 17
* 24072 24074
+ 254 24075
= 24076 343
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
imp 341 24081
imp 24082 89
* 23462 112
s 24084
* 23461 508
+ 24086 127
* 24085 24087
+ 508 24088
= 24089 818
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 816 24094
imp 24095 89
imp 825 24096
imp 810 24097
all 24098
all 24099
imp 24100 89
imp 24083 24101
imp 24102 89
s 322
* 307 127
+ 24105 5
* 24104 24106
+ 127 24107
spec 24068 24108 4166
= 25 336
imp 24110 89
all 24111
imp 24112 89
imp 121 22299
spec 175 5 4166
spec 24114 307 24115
= 128 336
imp 24117 89
all 24118
imp 24119 89
imp 2480 121
imp 15608 24121
imp 108 858
imp 13962 24123
all 24124
spec 125 5 4166
spec 24125 112 24126
spec 24122 307 24127
mp 13957 24128 4166
+ 21962 1
= 24130 336
imp 24131 89
all 24132
imp 24133 89
= 128 21962
imp 24135 89
all 24136
imp 24137 89
* 51 254
= 2476 24139
imp 24140 89
all 24141
imp 24142 89
+ 24139 1
= 24144 5
imp 24145 89
all 24146
imp 24147 89
imp 24148 2480
imp 24143 24149
= 1040 17
imp 24151 89
all 24152
imp 24153 89
imp 108 2566
imp 24154 24155
all 24156
spec 125 112 4166
spec 24157 10076 24158
spec 24150 307 24159
= 112 10076
imp 13696 2480
spec 110 112 4166
spec 24162 10076 24163
= 1 21962
spec 56 112 4166
refl 10076
law 24167
subst 24165 10076 112 24166 24168
mp 24161 24164 24169
mp 24138 24160 24170
= 24144 260
imp 24172 89
all 24173
imp 24174 89
imp 2480 24175
imp 21596 24176
= 442 255
imp 24178 89
all 24179
imp 24180 89
+ 6671 1
= 24182 516
imp 24183 89
all 24184
imp 24185 89
imp 108 24186
imp 24181 24187
all 24188
= 24182 148
imp 24190 89
all 24191
imp 24192 89
imp 108 24193
imp 792 24194
all 24195
all 24196
spec 157 51 4166
spec 24197 168 24198
spec 24189 112 24199
spec 24177 112 24200
mp 21592 24201 8164
spec 92 112 4166
mp 16548 24202 24203
mp 24134 24171 24204
mp 24120 24129 24205
mp 24113 24116 24206
mp 341 4166 24207
* 1 24106
+ 24209 127
* 24210 308
+ 24211 5
= 24108 24212
spec 24078 24210 4166
s 769
* 24215 24074
+ 254 24216
* 1 24074
+ 24218 254
* 24219 337
+ 24220 17
= 24217 24221
* 23427 1
s 24223
* 23426 471
+ 24225 5
* 24224 24226
+ 471 24227
* 1 24226
+ 24229 471
* 24230 23427
+ 24231 5
= 24228 24232
all 24233
* 23462 1
s 24235
* 23461 17
+ 24237 5
* 24236 24238
+ 17 24239
* 1 24238
+ 24241 17
* 24242 23462
+ 24243 5
= 24240 24244
all 24245
all 24246
spec 767 307 4166
spec 24247 127 24248
spec 24234 5 24249
spec 24222 1 24250
mp 24213 24214 24251
intro 24252
mp 24080 24208 24253
intro 24254
mp 24083 4166 24255
* 812 1
= 24257 24088
imp 24258 89
all 24259
imp 24260 89
* 22623 1
= 24262 5
imp 24263 89
all 24264
imp 24265 89
= 6281 22660
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
imp 22659 24271
imp 24272 89
imp 24266 24273
imp 22667 24274
+ 24225 112
* 24017 24276
= 169 22669
imp 24278 89
all 24279
imp 24280 89
+ 22674 17
= 945 24282
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 24281 24287
imp 24288 89
* 22669 1
= 24290 5
imp 24291 89
all 24292
imp 24293 89
+ 945 5
= 24295 24282
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24281 24300
imp 24301 89
imp 24294 24302
imp 24289 24303
all 24304
= 169 23215
imp 24306 89
all 24307
imp 24308 89
+ 23220 17
= 1046 24310
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
imp 24309 24315
imp 24316 89
* 23215 1
= 24318 5
imp 24319 89
all 24320
imp 24321 89
+ 1046 5
= 24323 24310
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
imp 24309 24328
imp 24329 89
imp 24322 24330
imp 24317 24331
all 24332
all 24333
= 1189 343
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
imp 341 24339
imp 24340 89
+ 1189 5
= 24342 343
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
imp 341 24347
imp 24348 89
imp 773 24349
imp 24341 24350
all 24351
all 24352
all 24353
spec 787 471 4166
spec 24354 254 24355
spec 24334 5 24356
spec 24305 1 24357
spec 24275 24277 24358
mp 825 24359 4166
= 24257 24085
imp 24361 89
all 24362
imp 24363 89
* 472 508
s 24365
* 24366 127
s 24367
= 24262 24368
imp 24369 89
all 24370
imp 24371 89
* 24368 5
= 24262 24373
imp 24374 89
all 24375
imp 24376 89
imp 24372 24377
= 24290 17
imp 24379 89
all 24380
imp 24381 89
= 24290 69
imp 24383 89
all 24384
imp 24385 89
imp 24382 24386
all 24387
spec 626 24014 4166
spec 24388 24017 24389
spec 24378 24276 24390
* 6 508
s 24392
* 24393 1
= 24394 24368
imp 24395 89
all 24396
imp 24397 89
imp 2561 24398
spec 24399 5 4166
mp 810 24400 4166
mp 24364 24391 24401
mp 24261 24360 24402
intro 24403
intro 24404
gen 24405
gen 24406
mp 24100 24256 24407
intro 24408
mp 24103 24109 24409
intro 24410
mp 24070 4166 24411
intro 24412
gen 24413
mp 24025 24048 24414
intro 24415
dne 24416
intro 24417
intro 24418
intro 24419
gen 24420
gen 24421
gen 24422
gen 24423
mp 849 24012 24424
intro 24425
mp 341 4166 4166
intro 24427
intro 24428
mp 349 4166 24429
intro 24430
dne 24431
mp 341 4166 24432
mp 347 4166 4166
intro 24434
intro 24435
mp 349 4166 24436
intro 24437
dne 24438
= 8295 24053
imp 24440 89
all 24441
imp 24442 89
= 24223 17
imp 24444 89
all 24445
+ 23467 127
= 1515 24447
imp 24448 89
all 24449
imp 24450 89
* 8 23427
+ 24452 112
= 8295 24453
spec 24449 8 4166
* 18 23462
+ 24456 127
= 8362 24457
* 5 23427
+ 24459 112
subst 21139 471 24460 4166 21248
* 17 23462
+ 24462 127
+ 24463 1
= 24464 24457
* 23462 5
= 1 24466
refl 24223
law 24468
subst 24467 24223 17 4166 24469
subst 4526 17 24223 24470 5474
+ 24463 24466
= 24472 1
* 1 6126
+ 6137 112
+ 6127 24475
+ 5 24476
+ 6310 24477
+ 24474 24478
+ 1 24479
= 1 24457
= 24457 1
+ 6127 6137
+ 5 24483
+ 6310 24484
+ 24474 24485
+ 1 24486
+ 24487 112
+ 6152 6141
+ 17 24489
+ 6241 24490
+ 6129 24491
+ 5 24492
+ 24493 127
= 24494 1
+ 24486 112
+ 1 24496
+ 24492 127
+ 5 24498
= 24499 8
= 24498 1
+ 24485 112
+ 24474 24502
+ 24491 127
+ 6129 24504
+ 6129 1
= 24505 24506
= 24504 1
+ 24484 112
+ 6310 24509
+ 24490 127
+ 6241 24511
+ 6241 1
= 24512 24513
= 24511 1
+ 24483 112
+ 5 24516
+ 24489 127
+ 17 24518
= 24519 25
+ 24489 1
+ 6141 1
+ 6152 24522
= 24521 24523
+ 18628 5
+ 24525 1
+ 18628 8
= 24526 24527
all 24528
spec 23 6127 4166
spec 24529 6137 24530
spec 24524 112 24531
refl 24517
law 24533
subst 24520 24516 24476 24532 24534
+ 24490 1
+ 17 24521
= 24536 24537
+ 112 8
= 159 24539
all 24540
spec 23 5 4166
spec 24541 24483 24542
spec 24538 112 24543
subst 24515 24517 24477 24535 24544
refl 24510
law 24546
subst 24514 24509 24477 24545 24547
+ 24491 1
+ 6241 24536
= 24549 24550
+ 6243 5
+ 24552 1
+ 6243 8
= 24553 24554
all 24555
spec 23 6310 4166
spec 24556 24484 24557
spec 24551 112 24558
subst 24508 24510 24478 24548 24559
refl 24503
law 24561
subst 24507 24502 24478 24560 24562
+ 24492 1
+ 6129 24549
= 24564 24565
+ 6166 5
+ 24567 1
+ 6166 8
= 24568 24569
all 24570
spec 23 24474 4166
spec 24571 24485 24572
spec 24566 112 24573
subst 24501 24503 24479 24563 24574
refl 24497
law 24576
subst 24500 24496 24479 24575 24577
+ 24493 1
+ 5 24564
= 24579 24580
spec 23 1 4166
spec 22 24486 24582
spec 24581 112 24583
subst 24495 24497 24480 24578 24584
= 24457 7349
= 24456 1
+ 6126 254
+ 51 24588
* 13 24589
+ 5 17
+ 6128 471
+ 51 24592
* 24591 24593
= 24594 1
+ 24474 6310
+ 1 24596
+ 24597 24484
+ 6129 6241
+ 5 24599
+ 24600 24490
= 24601 1
+ 24596 24484
+ 1 24603
+ 24599 24490
+ 5 24605
= 24606 8
+ 24599 1
+ 6129 24513
= 24608 24609
spec 24571 6310 24572
spec 24610 24484 24611
refl 24604
law 24613
subst 24607 24603 24486 24612 24614
+ 24600 1
+ 5 24608
= 24616 24617
spec 22 24596 24582
spec 24618 24484 24619
subst 24602 24604 24487 24615 24620
* 1 24589
* 5 24589
+ 24622 24623
* 5 24593
* 17 24593
+ 24625 24626
= 24627 1
+ 24597 24623
+ 24600 24626
= 24630 24616
= 24626 1
* 5 24588
+ 9507 24633
* 17 24592
+ 9509 24635
= 24636 1
+ 5 24633
+ 17 24635
= 24639 25
+ 6128 1
* 17 24641
+ 6152 70
= 24642 24643
spec 9523 6126 9524
spec 24644 254 24645
refl 24638
law 24647
subst 24640 24633 24483 24646 24648
+ 1 24635
= 24636 24650
refl 24634
law 24652
subst 24651 9507 5 9513 24653
subst 24637 24638 24484 24649 24654
spec 9519 24588 9525
subst 24632 24634 24484 24655 24656
refl 24629
law 24658
subst 24631 24623 24484 24657 24659
+ 1 24626
= 24627 24661
= 24625 1
* 1 24588
+ 52 24664
* 5 24592
+ 9507 24666
= 24667 1
+ 1 24664
+ 5 24666
= 24670 8
* 5 24641
+ 6129 59
= 24672 24673
spec 73 6126 9928
spec 24674 254 24675
refl 24669
law 24677
subst 24671 24664 24596 24676 24678
+ 1 24666
= 24667 24680
refl 24665
law 24682
subst 24681 52 1 9921 24683
subst 24668 24669 24597 24679 24684
spec 9927 24588 9929
subst 24663 24665 24597 24685 24686
refl 24624
law 24688
subst 24662 24622 24597 24687 24689
subst 24628 24629 24598 24660 24690
* 24591 1
+ 59 70
= 24692 24693
spec 80 1 4166
spec 79 5 24695
spec 24694 24589 24696
subst 24595 24624 24598 24691 24697
subst 24595 24598 24487 24621 24698
* 13 23427
* 24591 23462
= 24701 24692
= 23462 1
+ 24588 51
+ 24592 51
= 24705 1
+ 6126 5422
+ 6128 442
+ 51 24641
= 24708 24709
+ 6165 8
+ 6165 1
+ 5 24712
= 24711 24713
all 24714
spec 34 6126 4166
spec 24715 51 24716
spec 24710 254 24717
+ 6126 2951
+ 6128 2802
= 24720 24641
refl 24719
law 24722
subst 24721 2951 5422 9936 24723
+ 24592 1
+ 6128 1040
= 24725 24726
+ 6165 5
+ 24728 1
= 24729 24711
all 24730
spec 23 6126 4166
spec 24731 254 24732
spec 24727 51 24733
subst 24706 24719 24707 24724 24734
subst 24706 24707 24589 24718 24735
s 24588
= 1 24705
+ 24588 0
s 24739
+ 24592 0
s 24741
= 24742 193
add0 24588
law 24744
refl 24740
law 24746
subst 24743 24739 24588 24745 24747
addS 24588 0
law 24749
subst 24706 24740 24737 24748 24750
refl 24704
law 24752
subst 24738 24704 24737 24751 24753
= 23462 193
= 23461 1
* 5420 254
* 5422 471
= 24758 1
+ 254 6126
spec 9934 6126 9935
+ 24139 6126
+ 13360 6128
+ 1 6128
= 24763 24764
spec 56 254 4166
refl 24762
law 24767
subst 24765 24139 254 24766 24768
= 19581 19583
spec 6683 127 6684
spec 24770 254 24771
subst 24759 24762 24760 24769 24772
subst 24759 24760 24588 24761 24773
= 23461 6200
refl 23426
law 24776
subst 24775 252 5420 5464 24777
subst 24756 24757 24588 24774 24778
refl 23427
law 24780
subst 24755 23426 24588 24779 24781
subst 24703 24737 24704 24754 24782
subst 24703 24704 24589 24736 24783
refl 24700
law 24785
subst 24702 23427 24589 24784 24786
= 24456 23467
spec 6667 1 6668
refl 24452
law 24790
subst 24788 8 13 24789 24791
subst 24587 24700 24590 24787 24792
subst 24587 24590 24487 24699 24793
refl 24453
law 24795
subst 24586 24452 24487 24794 24796
subst 24482 24488 24480 24585 24797
subst 24481 24453 24480 24798 24796
+ 24477 24597
+ 6141 127
+ 6152 24801
+ 17 24802
+ 24803 24600
= 24804 1
+ 6310 24476
+ 24474 24806
+ 1 24807
+ 5 24808
+ 6241 24802
+ 6129 24810
+ 5 24811
+ 17 24812
= 24813 1
+ 5 24807
+ 1 24815
+ 17 24811
+ 5 24817
= 24818 8
= 24817 1
+ 5 24806
+ 24474 24821
+ 17 24810
+ 6129 24823
= 24824 24506
+ 17 24513
+ 6241 25
= 24826 24827
+ 5 113
= 24539 24829
all 24830
spec 34 5 4166
spec 24831 6310 24832
spec 24828 24476 24833
refl 24822
law 24835
subst 24825 24821 24478 24834 24836
+ 17 24506
+ 6129 25
= 24838 24839
spec 24831 24474 24832
spec 24840 24806 24841
subst 24820 24822 24479 24837 24842
refl 24816
law 24844
subst 24819 24815 24479 24843 24845
spec 24831 1 24832
spec 32 24807 24847
subst 24814 24816 24480 24846 24848
+ 24476 24597
+ 5 24850
+ 24802 24600
+ 17 24852
= 24853 25
= 24852 1
+ 6310 24475
+ 24474 24856
+ 1 24857
+ 6127 24858
+ 6241 24801
+ 6129 24860
+ 5 24861
+ 6152 24862
= 24863 1
+ 6127 24857
+ 1 24865
+ 6152 24861
+ 5 24867
= 24868 8
= 24867 1
+ 6127 24856
+ 24474 24871
+ 6152 24860
+ 6129 24873
= 24874 24506
+ 6152 24513
+ 6241 6154
= 24876 24877
+ 18628 1
+ 5 24879
= 24527 24880
all 24881
spec 34 6127 4166
spec 24882 6310 24883
spec 24878 24475 24884
refl 24872
law 24886
subst 24875 24871 24806 24885 24887
+ 6152 24506
+ 6129 6154
= 24889 24890
spec 24882 24474 24883
spec 24891 24856 24892
subst 24870 24872 24807 24888 24893
refl 24866
law 24895
subst 24869 24865 24807 24894 24896
+ 6152 8
+ 5 6154
= 24898 24899
spec 24882 1 24883
spec 24900 24857 24901
subst 24864 24866 24808 24897 24902
+ 24475 24597
+ 6127 24904
+ 24801 24600
+ 6152 24906
= 24907 6154
= 24906 1
+ 6310 112
+ 24474 24910
+ 1 24911
+ 6137 24912
+ 6241 127
+ 6129 24914
+ 5 24915
+ 6141 24916
= 24917 1
+ 6137 24911
+ 1 24919
+ 6141 24915
+ 5 24921
= 24922 8
= 24921 1
+ 6137 24910
+ 24474 24925
+ 6141 24914
+ 6129 24927
= 24928 24506
+ 6141 24513
+ 6241 24522
= 24930 24931
+ 13092 8
+ 5 17884
= 24933 24934
all 24935
spec 34 6137 4166
spec 24936 6310 24937
spec 24932 112 24938
refl 24926
law 24940
subst 24929 24925 24856 24939 24941
+ 6141 24506
+ 6129 24522
= 24943 24944
spec 24936 24474 24937
spec 24945 24910 24946
subst 24924 24926 24857 24942 24947
refl 24920
law 24949
subst 24923 24919 24857 24948 24950
+ 6141 8
+ 5 24522
= 24952 24953
spec 24936 1 24937
spec 24954 24911 24955
subst 24918 24920 24858 24951 24956
+ 112 24597
+ 6137 24958
+ 127 24600
+ 6141 24960
= 24961 24522
= 24960 1
+ 112 24596
+ 1 24964
+ 127 24599
+ 5 24966
= 24967 8
= 24966 1
+ 112 6310
+ 24474 24970
+ 127 6241
+ 6129 24972
= 24973 24506
spec 7350 6310 7351
refl 24971
law 24976
subst 24974 24970 24910 24975 24977
+ 127 24506
+ 6129 128
= 24979 24980
spec 8355 24474 8356
spec 24981 6310 24982
subst 24969 24971 24911 24978 24983
refl 24965
law 24985
subst 24968 24964 24911 24984 24986
+ 5 128
= 17911 24988
spec 8355 1 8356
spec 24989 24596 24990
subst 24963 24965 24912 24987 24991
refl 24959
law 24993
subst 24962 24958 24912 24992 24994
+ 24801 1
+ 6141 128
= 24996 24997
+ 13092 5
+ 24999 1
= 25000 24933
all 25001
spec 23 6137 4166
spec 25002 112 25003
spec 24998 24597 25004
subst 24909 24959 24913 24995 25005
subst 24909 24913 24858 24957 25006
refl 24905
law 25008
subst 24908 24904 24858 25007 25009
+ 24802 1
+ 6152 24996
= 25011 25012
spec 24529 24475 24530
spec 25013 24597 25014
subst 24855 24905 24859 25010 25015
subst 24855 24859 24808 24903 25016
refl 24851
law 25018
subst 24854 24850 24808 25017 25019
+ 24803 1
+ 17 25011
= 25021 25022
spec 24541 24476 24542
spec 25023 24597 25024
subst 24805 24851 24809 25020 25025
subst 24805 24809 24480 24849 25026
+ 24477 24223
+ 24803 24466
= 25029 25021
= 24466 1
* 24589 1
* 24593 5
= 25033 1
* 24588 1
+ 55 25035
* 24592 5
+ 372 25037
= 25038 1
+ 1 25035
+ 5 25037
= 25041 8
= 25037 1
* 6126 1
+ 25044 6300
* 6128 5
+ 25046 6249
= 25047 1
+ 24474 6300
+ 6129 6249
= 25050 24506
refl 25049
law 25052
subst 25051 6300 6310 10038 25053
= 25047 19590
= 25046 1
* 127 6310
= 6411 1
* 11067 254
* 6137 1
* 5 6300
= 25060 25061
spec 85 127 9991
spec 25062 254 25063
* 9493 254
= 6456 6200
spec 6311 1 6312
refl 25065
law 25068
subst 25066 9493 11067 25067 25069
= 1 6456
spec 6324 1 6325
spec 18953 254 25072
subst 25071 25065 25057 25073 25069
subst 25058 25065 25059 25070 25074
subst 25058 25059 24474 25064 25075
* 127 6300
* 254 6249
= 25078 6300
refl 25077
law 25080
subst 25079 6300 6310 10038 25081
spec 19791 1 19792
subst 25056 25077 25057 25082 25083
subst 25056 25057 24474 25076 25084
refl 25045
law 25086
subst 25055 25044 24474 25085 25087
subst 25048 25049 24596 25054 25088
* 24592 1
+ 19789 5665
= 25090 25091
* 24728 1
+ 19815 59
= 25093 25094
all 25095
spec 80 6126 4166
spec 25096 254 25097
spec 25092 1 25098
subst 25043 25045 24596 25089 25099
refl 25040
law 25101
subst 25042 25035 24596 25100 25102
+ 1 25037
= 25038 25104
refl 25036
law 25106
subst 25105 55 1 19592 25107
subst 25039 25040 24597 25103 25108
* 24593 1
+ 55 25090
= 25110 25111
spec 6683 24588 6684
spec 25112 1 25113
subst 25034 25036 24597 25109 25114
= 24466 64
subst 25116 23427 24589 24784 24469
subst 25031 25032 24597 25115 25117
refl 25028
law 25119
subst 25030 24223 24597 25118 25120
+ 1 24466
= 24472 25122
= 24463 1
= 24463 7349
= 24462 1
= 24462 70
refl 24459
law 25128
subst 25127 23427 24589 24784 25129
subst 25126 24623 24484 24657 25130
refl 24460
law 25132
subst 25125 24459 24484 25131 25133
subst 25124 24509 24477 24545 25134
+ 24460 24223
refl 25136
law 25137
subst 25123 24460 24477 25135 25138
subst 24473 25028 24800 25121 25139
subst 24473 24800 24480 25027 25140
subst 24473 24480 24453 24799 25141
subst 24465 24223 17 24471 25142
subst 24458 24460 471 24461 25143
mp 24454 24455 25144
intro 25145
mp 24451 4166 25146
intro 25147
gen 25148
mp 24446 4166 25149
intro 25150
dne 25151
mp 24443 4166 25152
intro 25153
gen 25154
mp 346 24439 25155
intro 25156
dne 25157
mp 778 24433 25158
intro 25159
intro 25160
intro 25161
gen 25162
gen 25163
gen 25164
gen 25165
gen 25166
mp 788 24426 25167
intro 25168
+ 14458 17
* 888 25170
+ 112 25171
= 25172 1
* 1 9445
* 112 112
* 17 25175
* 1 25176
+ 17 9445
+ 5 25178
+ 25177 25179
+ 25174 25180
+ 18469 25181
+ 64 25182
* 5 25170
+ 25184 112
* 25185 252
+ 25186 17
= 1 25187
= 25187 1
+ 25177 25178
+ 25174 25190
+ 18469 25191
+ 64 25192
+ 25193 5
* 5 11542
* 127 127
* 112 25196
* 5 25197
+ 112 11542
+ 25198 25199
+ 25195 25200
+ 18506 25201
+ 6672 25202
+ 25203 17
= 25204 1
+ 25192 5
+ 64 25206
+ 25202 17
+ 6672 25208
= 25209 19198
= 25208 1
+ 25191 5
+ 18469 25212
+ 25201 17
+ 18506 25214
= 25215 18535
= 25214 1
+ 25190 5
+ 25174 25218
+ 25200 17
+ 25195 25220
+ 25195 1
= 25221 25222
= 25220 1
+ 25178 5
+ 25177 25225
+ 25199 17
+ 25198 25227
+ 25198 1
= 25228 25229
= 25227 1
+ 5 9445
+ 17 25232
+ 112 25
+ 17 113
= 25234 25235
all 24989
spec 34 17 4166
spec 25237 5 25238
spec 25236 9445 25239
+ 17 19182
+ 11542 17
+ 112 25242
= 25243 113
+ 11542 1
+ 1 11542
= 25245 25246
spec 15 9445 4166
spec 25247 5 25248
refl 25241
law 25250
subst 25244 19182 25232 25249 25251
+ 25199 1
+ 112 25245
= 25253 25254
spec 17913 9445 17914
spec 25255 5 25256
subst 25231 25241 25233 25252 25257
subst 25231 25233 25179 25240 25258
refl 25226
law 25260
subst 25230 25225 25179 25259 25261
+ 25200 1
+ 25198 25253
= 25263 25264
* 254 254
* 127 25266
* 17 25267
+ 25268 5
+ 25269 1
+ 25268 8
= 25270 25271
all 25272
spec 23 25177 4166
spec 25273 25178 25274
spec 25265 5 25275
subst 25224 25226 25180 25262 25276
refl 25219
law 25278
subst 25223 25218 25180 25277 25279
+ 25201 1
+ 25195 25263
= 25281 25282
* 17 6126
+ 25284 5
+ 25285 1
+ 25284 8
= 25286 25287
all 25288
spec 23 25174 4166
spec 25289 25190 25290
spec 25283 5 25291
subst 25217 25219 25181 25280 25292
refl 25213
law 25294
subst 25216 25212 25181 25293 25295
+ 25202 1
+ 18506 25281
= 25297 25298
spec 18908 25191 18909
spec 25299 5 25300
subst 25211 25213 25182 25296 25301
refl 25207
law 25303
subst 25210 25206 25182 25302 25304
+ 25203 1
+ 6672 25297
= 25306 25307
spec 20041 25192 20042
spec 25308 5 25309
subst 25205 25207 25183 25305 25310
= 25187 42
= 25186 1
+ 25174 17
+ 64 25314
* 25315 7347
+ 25195 112
+ 6672 25317
* 25318 5420
= 25319 1
+ 64 18469
+ 25321 25191
+ 6672 18506
+ 25323 1
+ 6672 18535
= 25324 25325
spec 20041 18469 20042
spec 25326 25191 25327
* 64 7347
* 25314 7347
+ 25329 25330
* 6672 5420
* 25317 5420
+ 25332 25333
= 25334 1
+ 25321 25330
+ 25323 25333
= 25337 25324
= 25333 1
+ 25174 25177
+ 25340 25178
+ 25195 25198
+ 25342 1
+ 25195 25229
= 25343 25344
spec 25289 25177 25290
spec 25345 25178 25346
* 25174 7347
* 17 7347
+ 25348 25349
* 25195 5420
* 112 5420
+ 25351 25352
= 25353 1
+ 25340 25349
+ 25342 25352
= 25356 25343
= 25352 1
+ 9509 9445
* 112 51
+ 25360 11542
= 25361 25246
refl 25359
law 25363
subst 25362 9509 17 4249 25364
* 112 442
+ 25360 615
= 25366 25367
spec 9496 51 9497
spec 25368 112 25369
subst 25358 25359 25178 25365 25370
refl 25355
law 25372
subst 25357 25349 25178 25371 25373
+ 1 25352
= 25353 25375
= 25351 1
* 25174 51
* 25174 112
+ 25378 25379
* 25195 51
* 25195 127
+ 25381 25382
= 25383 1
+ 25174 25379
+ 25195 25382
= 25386 25222
= 25382 1
* 9445 112
* 1 25389
* 11542 127
* 5 25391
= 25392 59
* 112 9493
= 11545 25394
spec 9473 112 9474
spec 25395 112 25396
refl 25390
law 25398
subst 25393 25389 25176 25397 25399
* 25195 1
* 5 11545
= 25401 25402
spec 85 9445 9991
spec 25403 112 25404
subst 25388 25390 25177 25400 25405
refl 25385
law 25407
subst 25387 25379 25177 25406 25408
+ 1 25382
= 25383 25410
spec 53 25174 4166
refl 25380
law 25413
subst 25411 25378 25174 25412 25414
subst 25384 25385 25340 25409 25415
* 25195 442
+ 25381 25401
= 25417 25418
* 25284 8
* 25284 5
* 25284 1
+ 25421 25422
= 25420 25423
all 25424
spec 74 25174 4166
spec 25425 51 25426
spec 25419 112 25427
subst 25377 25380 25340 25416 25428
refl 25350
law 25430
subst 25376 25348 25340 25429 25431
subst 25354 25355 25341 25374 25432
* 25317 1
+ 25401 615
= 25434 25435
* 25285 1
+ 25422 59
= 25437 25438
all 25439
spec 80 25174 4166
spec 25440 17 25441
spec 25436 7347 25442
subst 25339 25350 25341 25433 25443
subst 25339 25341 25191 25347 25444
refl 25336
law 25446
subst 25338 25330 25191 25445 25447
+ 1 25333
= 25334 25449
= 25332 1
* 64 51
+ 25452 19129
* 6672 51
+ 25454 19132
= 25455 1
+ 64 19129
+ 6672 19132
= 25458 19198
refl 25457
law 25460
subst 25459 19129 18469 19174 25461
+ 1 19132
= 25455 25463
spec 53 64 4166
refl 25453
law 25466
subst 25464 25452 64 25465 25467
subst 25456 25457 25321 25462 25468
* 6672 442
+ 25454 19170
= 25470 25471
spec 20005 51 20006
spec 25472 112 25473
subst 25451 25453 25321 25469 25474
refl 25331
law 25476
subst 25450 25329 25321 25475 25477
subst 25335 25336 25322 25448 25478
* 25318 1
+ 19170 25434
= 25480 25481
spec 19186 25314 19187
spec 25482 7347 25483
subst 25320 25331 25322 25479 25484
subst 25320 25322 25193 25328 25485
* 25315 275
* 25318 252
= 25488 25480
refl 25487
law 25490
subst 25489 275 7347 7366 25491
= 25186 10878
= 25185 1
+ 64 25174
+ 25495 17
+ 6672 25195
+ 25497 1
+ 6672 25222
= 25498 25499
spec 20041 25174 20042
spec 25500 17 25501
= 25185 8362
= 25184 1
* 1 25232
* 5 25
+ 6672 59
= 25506 25507
spec 73 5 9928
spec 25508 9445 25509
= 25184 59
= 25170 1
= 25170 42
spec 11068 17 11069
refl 757
law 25515
subst 25513 671 9445 25514 25516
subst 25512 19182 25232 25249 25517
refl 760
law 25519
subst 25511 757 25232 25518 25520
subst 25504 25505 25495 25510 25521
refl 761
law 25523
subst 25503 760 25495 25522 25524
subst 25494 25496 25315 25502 25525
refl 762
law 25527
subst 25493 761 25315 25526 25528
subst 25313 25487 25316 25492 25529
subst 25313 25316 25193 25486 25530
refl 763
law 25532
subst 25312 762 25193 25531 25533
subst 25189 25194 25183 25311 25534
subst 25188 763 25183 25535 25533
+ 25177 25232
+ 25174 25537
+ 18469 25538
+ 64 25539
+ 17 25540
+ 17 11542
+ 25198 25542
+ 25195 25543
+ 18506 25544
+ 6672 25545
+ 112 25546
= 25547 1
+ 17 25539
+ 64 25549
+ 112 25545
+ 6672 25551
= 25552 19198
= 25551 1
+ 17 25538
+ 18469 25555
+ 112 25544
+ 18506 25557
= 25558 18535
= 25557 1
+ 17 25537
+ 25174 25561
+ 112 25543
+ 25195 25563
= 25564 25222
= 25563 1
+ 25177 25233
+ 112 25542
+ 25198 25568
= 25569 25229
refl 25567
law 25571
subst 25570 25233 25179 25240 25572
+ 112 25229
+ 25198 113
= 25574 25575
spec 25237 25177 25238
spec 25576 25232 25577
subst 25566 25567 25180 25573 25578
refl 25562
law 25580
subst 25565 25561 25180 25579 25581
+ 112 25222
+ 25195 113
= 25583 25584
spec 25237 25174 25238
spec 25585 25537 25586
subst 25560 25562 25181 25582 25587
refl 25556
law 25589
subst 25559 25555 25181 25588 25590
+ 112 18535
+ 18506 113
= 25592 25593
spec 25237 18469 25238
spec 25594 25538 25595
subst 25554 25556 25182 25591 25596
refl 25550
law 25598
subst 25553 25549 25182 25597 25599
+ 112 19198
+ 6672 113
= 25601 25602
spec 25237 64 25238
spec 25603 25539 25604
subst 25548 25550 25183 25600 25605
= 25172 113
= 25171 1
+ 1 9459
+ 51 25609
* 25610 25232
+ 5 6296
+ 51 25612
* 25613 25542
= 25614 1
+ 18469 25340
+ 64 25616
+ 25232 25617
+ 18506 25342
+ 6672 25619
+ 25542 25620
= 25621 1
+ 25177 9445
+ 25174 25623
+ 18469 25624
+ 64 25625
+ 5 25626
+ 25198 11542
+ 25195 25628
+ 18506 25629
+ 6672 25630
+ 17 25631
= 25632 1
+ 5 25625
+ 64 25634
+ 17 25630
+ 6672 25636
= 25637 19198
= 25636 1
+ 5 25624
+ 18469 25640
+ 17 25629
+ 18506 25642
= 25643 18535
= 25642 1
+ 5 25623
+ 25174 25646
+ 17 25628
+ 25195 25648
= 25649 25222
+ 17 25229
+ 25198 25
= 25651 25652
spec 24831 25177 24832
spec 25653 9445 25654
refl 25647
law 25656
subst 25650 25646 25537 25655 25657
+ 17 25222
+ 25195 25
= 25659 25660
spec 24831 25174 24832
spec 25661 25623 25662
subst 25645 25647 25538 25658 25663
refl 25641
law 25665
subst 25644 25640 25538 25664 25666
+ 17 18535
+ 18506 25
= 25668 25669
spec 24831 18469 24832
spec 25670 25624 25671
subst 25639 25641 25539 25667 25672
refl 25635
law 25674
subst 25638 25634 25539 25673 25675
+ 17 19198
+ 6672 25
= 25677 25678
spec 24831 64 24832
spec 25679 25625 25680
subst 25633 25635 25540 25676 25681
+ 9445 25617
+ 5 25683
+ 11542 25620
+ 17 25685
= 25686 25
= 25685 1
+ 9445 25616
+ 64 25689
+ 11542 25619
+ 6672 25691
= 25692 19198
= 25691 1
+ 9445 25340
+ 18469 25695
+ 11542 25342
+ 18506 25697
= 25698 18535
= 25697 1
+ 9445 25177
+ 25174 25701
+ 11542 25198
+ 25195 25703
= 25704 25222
spec 25247 25177 25248
refl 25702
law 25707
subst 25705 25701 25623 25706 25708
+ 11542 25222
+ 25195 25245
= 25710 25711
+ 6126 8
+ 6126 1
+ 5 25714
= 25713 25715
all 25716
spec 34 9445 4166
spec 25717 25174 25718
spec 25712 25177 25719
subst 25700 25702 25624 25709 25720
refl 25696
law 25722
subst 25699 25695 25624 25721 25723
+ 11542 18535
+ 18506 25245
= 25725 25726
spec 25717 18469 25718
spec 25727 25340 25728
subst 25694 25696 25625 25724 25729
refl 25690
law 25731
subst 25693 25689 25625 25730 25732
+ 11542 19198
+ 6672 25245
= 25734 25735
spec 25717 64 25718
spec 25736 25616 25737
subst 25688 25690 25626 25733 25738
refl 25684
law 25740
subst 25687 25683 25626 25739 25741
+ 25542 1
+ 17 25245
= 25743 25744
spec 24541 9445 24542
spec 25745 25617 25746
subst 25622 25684 25627 25742 25747
subst 25622 25627 25540 25682 25748
* 51 25232
* 25609 25232
+ 25750 25751
* 51 25542
* 25612 25542
+ 25753 25754
= 25755 1
+ 25232 25751
+ 25542 25754
= 25758 25743
= 25754 1
+ 18469 25177
+ 25495 25761
+ 18506 25198
+ 25497 25763
= 25764 1
+ 25174 25761
+ 64 25766
+ 25195 25763
+ 6672 25768
= 25769 19198
+ 25195 18535
+ 18506 25222
= 25771 25772
+ 25284 1
+ 5 25774
= 25287 25775
all 25776
spec 34 25174 4166
spec 25777 18469 25778
spec 25773 25177 25779
refl 25767
law 25781
subst 25770 25766 25616 25780 25782
spec 25500 25761 25501
subst 25765 25767 25617 25783 25784
* 9459 25232
+ 25505 25786
* 5 25542
* 6296 25542
+ 25788 25789
= 25790 1
+ 25495 25786
+ 25497 25789
= 25793 25498
= 25789 1
* 9459 5
* 9459 9445
+ 25796 25797
* 6296 17
* 6296 11542
+ 25799 25800
= 25801 1
+ 18469 25797
+ 18506 25800
= 25804 18535
= 25800 1
* 112 9445
* 1 25807
* 127 11542
* 5 25809
= 25810 59
= 25809 1
* 671 112
* 14458 127
= 25814 11067
refl 25813
law 25816
subst 25815 671 9445 25514 25817
= 1 25814
* 14458 1
* 127 615
= 25820 25821
spec 18954 17 18955
spec 25822 112 25823
subst 25819 25813 25807 25824 25817
subst 25812 25813 25389 25818 25825
subst 25812 25389 25176 25397 25826
refl 25808
law 25828
subst 25811 25807 25176 25827 25829
* 6296 1
* 5 9493
= 25831 25832
spec 85 112 9991
spec 25833 9445 25834
subst 25806 25808 25177 25830 25835
refl 25803
law 25837
subst 25805 25797 25177 25836 25838
+ 1 25800
= 25801 25840
= 25799 1
* 1 148
* 5 146
= 25844 59
refl 25843
law 25846
subst 25845 148 9982 11070 25847
spec 25833 5 25834
subst 25842 25843 18469 25848 25849
refl 25798
law 25851
subst 25841 25796 18469 25850 25852
subst 25802 25803 25761 25839 25853
* 6296 25
+ 25799 25831
= 25855 25856
* 6298 8
* 6298 5
+ 25859 6299
= 25858 25860
all 25861
spec 74 9459 4166
spec 25862 5 25863
spec 25857 9445 25864
subst 25795 25798 25761 25854 25865
refl 25792
law 25867
subst 25794 25786 25761 25866 25868
+ 1 25789
= 25790 25870
refl 25787
law 25872
subst 25871 25505 25495 25510 25873
subst 25791 25792 25762 25869 25874
* 25612 1
+ 59 25831
= 25876 25877
spec 79 9459 24695
spec 25878 25232 25879
subst 25760 25787 25762 25875 25880
subst 25760 25762 25617 25785 25881
refl 25757
law 25883
subst 25759 25751 25617 25882 25884
+ 1 25754
= 25755 25886
= 25753 1
+ 372 9544
* 51 11542
+ 6671 25890
= 25891 1
+ 5 9544
+ 17 25890
= 25894 25
spec 56 9445 4166
refl 25893
law 25897
subst 25895 9544 9445 25896 25898
+ 1 25890
= 25891 25900
refl 25889
law 25902
subst 25901 372 5 6676 25903
subst 25892 25893 25232 25899 25904
* 51 25
+ 6671 55
= 25906 25907
spec 19108 5 19109
spec 25908 9445 25909
subst 25888 25889 25232 25905 25910
refl 25752
law 25912
subst 25887 25750 25232 25911 25913
subst 25756 25757 25618 25885 25914
* 25613 1
+ 55 25876
= 25916 25917
spec 6683 25609 6684
spec 25918 25232 25919
subst 25615 25752 25618 25915 25920
subst 25615 25618 25540 25749 25921
* 25610 757
* 25613 25170
= 25924 25916
refl 25923
law 25926
subst 25925 757 25232 25518 25927
* 1 25170
= 25171 25929
= 888 1
+ 25609 51
+ 25612 51
= 25933 1
+ 51 9459
+ 1 25935
+ 5 442
= 25937 12486
spec 34 1 4166
spec 33 51 25939
spec 25938 9459 25940
+ 9459 51
+ 1 25942
+ 6296 51
+ 5 25944
= 25945 8
+ 6296 1
+ 1 6296
= 25947 25948
spec 15 9459 4166
spec 25949 51 25950
refl 25943
law 25952
subst 25946 25942 25935 25951 25953
+ 25612 1
+ 5 25947
= 25955 25956
spec 22 9459 24582
spec 25957 51 25958
subst 25934 25943 25936 25954 25959
subst 25934 25936 25610 25941 25960
s 25609
= 1 25933
+ 25609 0
s 25964
+ 25612 0
s 25966
= 25967 193
add0 25609
law 25969
refl 25965
law 25971
subst 25968 25964 25609 25970 25972
addS 25609 0
law 25974
subst 25934 25965 25962 25973 25975
refl 25932
law 25977
subst 25963 25932 25962 25976 25978
= 888 193
= 260 1
* 7347 1
* 5420 5
= 25983 1
+ 55 615
+ 372 6305
= 25986 1
+ 1 615
+ 5 6305
= 25989 8
spec 11068 1 11069
refl 25988
law 25992
subst 25990 615 9459 25991 25993
+ 1 6305
= 25986 25995
refl 25985
law 25997
subst 25996 55 1 19592 25998
subst 25987 25988 25609 25994 25999
spec 11082 1 11083
subst 25984 25985 25609 26000 26001
= 260 64
refl 280
law 26004
subst 26003 275 7347 7366 26005
subst 25981 25982 25609 26002 26006
refl 756
law 26008
subst 25980 280 25609 26007 26009
subst 25931 25962 25932 25979 26010
subst 25931 25932 25610 25961 26011
refl 758
law 26013
subst 25930 756 25610 26012 26014
subst 25608 25923 25611 25928 26015
subst 25608 25611 25540 25922 26016
refl 759
law 26018
subst 25607 758 25540 26017 26019
subst 25173 25541 25183 25606 26020
subst 25173 25183 763 25536 26021
gen 26022
gen 26023
gen 26024
gen 26025
mp 768 25169 26026
intro 26027
imp 737 24021
all 26029
imp 26030 89
all 26031
imp 26032 89
imp 204 26033
all 26034
spec 26034 1 4166
spec 92 1 4166
mp 92 26036 26037
intro 26038
imp 292 24021
all 26040
imp 26041 89
all 26042
imp 26043 89
imp 248 26044
imp 26034 26045
all 26046
imp 1624 746
all 26048
imp 26049 89
all 26050
imp 26051 89
imp 97 26052
ind 26034
* 6 112
s 26055
* 26056 1
* 308 0
s 26058
= 26057 26059
imp 26060 89
all 26061
imp 26062 89
imp 1624 26063
all 26064
spec 26050 0 4166
spec 181 1 4166
imp 97 186
imp 390 26068
all 20210
spec 125 193 4166
spec 26070 0 26071
spec 26069 1 26072
mp 1624 26073 4166
mp 97 26074 15287
mp 180 26067 26075
intro 26076
dne 26077
intro 26078
gen 26079
mp 26065 26066 26080
intro 26081
intro 26082
mp 26053 26054 26083
spec 23962 5 23963
mp 102 26085 23965
mp 248 26086 4166
mp 204 4166 26087
* 23462 17
s 26089
= 24031 26090
imp 26091 89
all 26092
imp 26093 89
imp 8163 26094
all 26095
imp 26096 89
all 26097
imp 26098 89
* 698 5
= 26100 24224
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
all 26105
* 812 5
= 26107 24236
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
all 26112
imp 26113 89
imp 2282 26114
imp 16548 26115
imp 23460 26116
imp 23453 26117
imp 23034 23510
imp 606 26119
all 26120
* 907 5
s 24262
= 26122 26123
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 248 26130
imp 8754 26131
imp 26121 26132
imp 23506 26133
all 26134
= 442 508
imp 26136 89
all 26137
imp 26138 89
= 59 912
imp 26140 89
all 26141
imp 26142 89
imp 686 26143
imp 606 26144
all 26145
* 940 5
* 22768 1
s 26148
= 26147 26149
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
imp 248 26156
imp 234 26157
imp 26146 26158
imp 26139 26159
all 26160
all 26161
spec 714 112 4166
spec 26162 17 26163
spec 26135 17 26164
spec 26118 5 26165
mp 682 26166 4166
mp 693 26167 4166
spec 92 17 4166
mp 16492 26168 26169
mp 962 26170 4166
= 7 255
imp 26172 89
all 26173
imp 26174 89
* 24366 17
s 26176
= 24394 26177
imp 26178 89
all 26179
imp 26180 89
imp 26175 26181
all 26182
imp 26183 89
all 26184
imp 26185 89
* 23715 1
* 23746 17
s 26188
= 26187 26189
imp 26190 89
all 26191
imp 26192 89
imp 3222 26193
all 26194
imp 26195 89
all 26196
imp 26197 89
* 127 26177
+ 26199 17
* 24366 26200
s 26201
= 24394 26202
imp 26203 89
all 26204
imp 26205 89
imp 26175 26206
all 26207
* 17 24224
+ 26209 1
spec 26196 26210 4166
* 940 1
= 26212 5
imp 26213 89
all 26214
imp 26215 89
s 24466
* 24085 26217
* 112 26217
+ 26219 5
* 23462 26220
s 26221
= 1 26202
* 24366 1
s 26224
* 127 26225
+ 26226 1
* 24366 26227
s 26228
* 24368 26225
= 26229 26230
* 23746 1
s 26232
* 5 26233
+ 26234 1
* 23746 26235
s 26236
* 23746 5
s 26238
* 26239 26233
= 26237 26240
all 26241
spec 725 23462 4166
spec 26242 112 26243
spec 26231 5 26244
refl 26222
law 26246
subst 26223 26222 26218 26245 26247
imp 5669 89
* 24368 26177
= 24394 26250
imp 26251 89
all 26252
imp 26253 89
* 23746 254
s 26255
= 26212 26256
imp 26257 89
all 26258
imp 26259 89
* 26256 5
= 26212 26261
imp 26262 89
all 26263
imp 26264 89
imp 26260 26265
= 24318 17
imp 26267 89
all 26268
imp 26269 89
= 24318 69
imp 26271 89
all 26272
imp 26273 89
imp 26270 26274
all 26275
* 193 471
s 26277
spec 626 26278 4166
spec 26276 24085 26279
spec 26266 26217 26280
= 26187 26256
imp 26282 89
all 26283
imp 26284 89
imp 2561 26285
spec 26286 1 4166
spec 210 1 4166
spec 209 127 26288
spec 629 1 4166
spec 628 127 26290
mp 26175 26291 4166
mp 8707 26289 26292
mp 26249 26293 4166
mp 2474 26287 26294
mp 24398 26281 26295
mp 26254 4166 26296
intro 26297
* 23746 112
s 26299
* 26256 26300
= 26187 26301
imp 26302 89
all 26303
imp 26304 89
subst 13472 1 127 4166 13523
* 472 912
s 26307
* 26308 1
= 26309 5
imp 26310 89
all 26311
imp 26312 89
* 26217 24085
= 1 26250
* 24368 1
* 1 24368
= 26316 26317
spec 66 24085 4166
spec 26318 26217 26319
refl 26218
law 26321
subst 26315 26218 26314 26320 26322
* 22738 1
= 26324 26177
imp 26325 89
all 26326
imp 26327 89
= 26309 26300
imp 26329 89
all 26330
imp 26331 89
* 26300 5
= 26309 26333
imp 26334 89
all 26335
imp 26336 89
imp 26332 26337
* 1032 945
s 26339
* 26340 1
= 26341 17
imp 26342 89
all 26343
imp 26344 89
= 26341 69
imp 26346 89
all 26347
imp 26348 89
imp 26345 26349
all 26350
spec 626 22709 4166
spec 26351 26217 26352
spec 26338 24085 26353
* 22709 17
= 26355 26217
spec 26326 17 4166
mp 26356 26357 4166
intro 26358
mp 26328 26354 26359
subst 26313 26314 26218 26323 26360
subst 26305 127 1 26306 26361
mp 26254 4166 26362
intro 26363
mp 26249 26298 26364
intro 26365
dne 26366
subst 26216 26218 26222 26248 26367
intro 26368
gen 26369
mp 26208 26211 26370
intro 26371
mp 26198 4166 26372
intro 26373
gen 26374
mp 26103 4166 26375
intro 26376
dne 26377
mp 26186 4166 26378
intro 26379
gen 26380
mp 26106 26171 26381
intro 26382
dne 26383
mp 26099 4166 26384
intro 26385
gen 26386
mp 26032 26088 26387
intro 26388
dne 26389
intro 26390
intro 26391
gen 26392
mp 26047 26084 26393
mp 26035 26039 26394
intro 26395
intro 26396
gen 26397
gen 26398
mp 755 26028 26399
intro 26400
s 148
* 17 26402
+ 26403 5
* 112 26404
s 26405
= 26406 1
* 17 17
* 5 26408
* 1 26409
+ 6564 6672
+ 26410 26411
+ 51 26412
s 671
* 26414 26402
= 1 26415
= 26415 1
+ 51 6672
+ 51 6564
* 26418 26419
+ 51 9445
+ 51 9982
* 26421 26422
= 26423 1
+ 26410 6672
+ 26419 26425
* 5 25176
+ 26427 9445
+ 26422 26428
= 26429 1
+ 6564 26425
+ 51 26431
+ 9982 26428
+ 51 26433
= 26434 442
+ 26427 1
+ 9982 26436
+ 26427 9984
= 26437 26438
+ 18505 8
+ 18505 1
+ 5 26441
= 26440 26442
all 26443
spec 34 6564 4166
spec 26444 26410 26445
spec 26439 6672 26446
refl 26432
law 26448
subst 26435 26431 26412 26447 26449
+ 26422 1
+ 51 9984
= 26451 26452
spec 12488 6564 12489
spec 26453 26425 26454
subst 26430 26432 26413 26450 26455
* 51 26419
* 6672 26419
+ 26457 26458
* 51 26422
* 9445 26422
+ 26460 26461
= 26462 1
+ 26419 26458
+ 26422 26461
= 26465 26451
= 26461 1
+ 6672 26410
+ 1 9445
= 9447 26469
spec 15 6672 4166
spec 26470 26410 26471
* 6672 6564
+ 25454 26473
* 9445 51
* 9445 9982
+ 26475 26476
= 26477 1
+ 6672 26473
+ 9445 26476
= 26480 9447
= 26476 1
* 1 26408
* 5 26483
* 5 25175
* 17 26485
= 26486 1
* 64 26408
spec 19172 26408 19173
* 59 26408
* 69 25175
* 1 25175
= 26491 26492
refl 26490
law 26494
subst 26493 59 64 19208 26495
= 1 26491
spec 84 26408 19213
subst 26497 26490 26484 26498 26495
subst 26487 26490 26488 26496 26499
subst 26487 26488 26410 26489 26500
* 17 6564
* 5 26502
* 112 9982
* 17 26504
= 26505 70
= 26504 1
* 6564 17
spec 9990 17 9992
* 70 17
* 148 112
= 26511 9459
refl 26510
law 26513
subst 26512 70 6564 9997 26514
= 1 26511
spec 6192 17 10002
subst 26516 26510 26502 26517 26514
subst 26507 26510 26508 26515 26518
subst 26507 26508 26483 26509 26519
refl 26503
law 26521
subst 26506 26502 26483 26520 26522
spec 9453 6564 9454
subst 26482 26503 26484 26523 26524
subst 26482 26484 26410 26501 26525
refl 26479
law 26527
subst 26481 26473 26410 26526 26528
+ 1 26476
= 26477 26530
spec 53 6672 4166
refl 26474
law 26533
subst 26531 25454 6672 26532 26534
subst 26478 26479 26468 26529 26535
* 9445 442
+ 26475 9451
= 26537 26538
* 11542 8
* 11542 5
+ 26541 11545
= 26540 26542
all 26543
spec 74 6672 4166
spec 26544 51 26545
spec 26539 6564 26546
subst 26467 26474 26468 26536 26547
subst 26467 26468 26425 26472 26548
refl 26464
law 26550
subst 26466 26458 26425 26549 26551
+ 1 26461
= 26462 26553
= 26460 1
* 51 6564
+ 20230 26556
* 51 9982
+ 20230 26558
= 26559 1
+ 51 26556
+ 51 26558
= 26562 442
spec 56 6564 4166
refl 26561
law 26565
subst 26563 26556 6564 26564 26566
+ 1 26558
= 26559 26568
refl 26557
law 26570
subst 26569 20230 51 20231 26571
subst 26560 26561 26419 26567 26572
* 51 442
+ 20230 55
= 26574 26575
spec 19108 51 19109
spec 26576 6564 26577
subst 26555 26557 26419 26573 26578
refl 26459
law 26580
subst 26554 26457 26419 26579 26581
subst 26463 26464 26426 26552 26582
* 26421 1
+ 55 9451
= 26584 26585
spec 6683 6672 6684
spec 26586 26419 26587
subst 26424 26459 26426 26583 26588
subst 26424 26426 26413 26456 26589
* 26418 716
* 26421 26402
= 26592 26584
= 26402 1
+ 6564 51
= 9984 10732
spec 15 6564 4166
spec 26596 51 26597
s 6564
+ 9982 51
= 1 26600
= 26600 1
+ 6564 0
s 26603
+ 9982 0
s 26605
= 26606 193
add0 6564
law 26608
refl 26604
law 26610
subst 26607 26603 6564 26609 26611
addS 6564 0
law 26613
subst 26602 26604 26599 26612 26614
refl 26595
law 26616
subst 26601 26595 26599 26615 26617
= 26402 193
refl 716
law 26620
subst 26619 70 6564 9997 26621
subst 26594 26599 26595 26618 26622
subst 26594 26595 26419 26598 26623
refl 26591
law 26625
subst 26593 716 26419 26624 26626
* 1 26402
= 26415 26628
= 26414 1
+ 6672 51
spec 26470 51 26471
s 6672
+ 9445 51
= 1 26634
= 26634 1
+ 6672 0
s 26637
+ 9445 0
s 26639
= 26640 193
add0 6672
law 26642
refl 26638
law 26644
subst 26641 26637 6672 26643 26645
addS 6672 0
law 26647
subst 26636 26638 26633 26646 26648
refl 26631
law 26650
subst 26635 26631 26633 26649 26651
= 26414 193
refl 721
law 26654
subst 26653 69 6672 9462 26655
subst 26630 26633 26631 26652 26656
subst 26630 26631 26418 26632 26657
refl 722
law 26659
subst 26629 721 26418 26658 26660
subst 26417 26591 26420 26627 26661
subst 26417 26420 26413 26590 26662
subst 26416 722 26413 26663 26660
+ 26412 51
+ 9982 9445
+ 26427 26666
+ 26667 51
= 26668 1
+ 51 26411
+ 26410 26670
+ 26427 442
+ 51 26436
= 26672 26673
* 17 25197
+ 26675 8
+ 26675 1
+ 5 26677
= 26676 26678
all 26679
spec 34 26410 4166
spec 26680 51 26681
spec 26674 26411 26682
+ 26411 51
+ 26410 26684
+ 26666 51
+ 26427 26686
= 26687 26436
= 26686 1
+ 6564 26418
+ 9982 442
= 26691 26452
spec 26444 51 26445
spec 26692 6672 26693
+ 6564 26631
+ 9982 26634
= 26696 9984
refl 26695
law 26698
subst 26697 26631 26418 26632 26699
+ 26666 1
+ 9982 9447
= 26701 26702
+ 18505 5
+ 26704 1
= 26705 26440
all 26706
spec 23 6564 4166
spec 26707 6672 26708
spec 26703 51 26709
subst 26689 26695 26690 26700 26710
subst 26689 26690 26670 26694 26711
refl 26685
law 26713
subst 26688 26684 26670 26712 26714
+ 26667 1
+ 26427 26701
= 26716 26717
+ 26675 5
+ 26719 1
= 26720 26676
all 26721
spec 23 26410 4166
spec 26722 26411 26723
spec 26718 51 26724
subst 26669 26685 26671 26715 26725
subst 26669 26671 26413 26683 26726
s 26412
= 1 26668
+ 26412 0
s 26730
+ 26667 0
s 26732
= 26733 193
add0 26412
law 26735
refl 26731
law 26737
subst 26734 26730 26412 26736 26738
addS 26412 0
law 26740
subst 26669 26731 26728 26739 26741
refl 26665
law 26743
subst 26729 26665 26728 26742 26744
= 26406 193
= 26405 1
* 1 6672
+ 26748 5
+ 1 26749
* 17 26750
* 5 9445
+ 26752 17
+ 5 26753
* 112 26754
= 26755 1
* 17 26749
+ 70 26757
* 112 26753
+ 148 26759
= 26760 1
+ 6564 26757
+ 9982 26759
= 26763 9984
= 26759 1
* 17 26748
+ 26766 69
* 112 26752
+ 26768 671
= 26769 1
+ 26410 69
+ 26427 671
= 26772 26436
refl 26771
law 26774
subst 26773 69 6672 9462 26775
+ 1 671
= 26769 26777
= 26768 1
* 17 6672
* 1 26780
* 5 25807
= 26782 59
= 25807 1
* 6672 17
spec 9453 17 9454
* 69 17
= 25813 9459
refl 26787
law 26789
subst 26788 69 6672 9462 26790
= 1 25813
spec 9469 17 9475
subst 26792 26787 26780 26793 26790
subst 26784 26787 26785 26791 26794
subst 26784 26785 26409 26786 26795
refl 26781
law 26797
subst 26783 26780 26409 26796 26798
* 6564 6672
spec 9990 6672 9992
* 70 6672
* 148 9445
= 26803 25174
refl 26802
law 26805
subst 26804 70 6564 9997 26806
= 1 26803
spec 6192 6672 10002
subst 26808 26802 26766 26809 26806
subst 26779 26802 26800 26807 26810
subst 26779 26800 26781 26801 26811
subst 26779 26781 26410 26799 26812
refl 26767
law 26814
subst 26778 26766 26410 26813 26815
subst 26770 26771 26425 26776 26816
+ 26752 1
* 112 26818
+ 26768 615
= 26819 26820
spec 9496 26748 9497
spec 26821 5 26822
subst 26765 26767 26425 26817 26823
refl 26762
law 26825
subst 26764 26757 26425 26824 26826
+ 1 26759
= 26760 26828
refl 26758
law 26830
subst 26829 70 6564 9997 26831
subst 26761 26762 26431 26827 26832
spec 9522 26749 10016
subst 26756 26758 26431 26833 26834
subst 26756 26431 26412 26447 26835
= 26405 615
= 26404 1
+ 26749 1
+ 26753 5
= 26840 1
+ 26748 13
+ 26752 8
+ 5 26818
= 26843 26844
* 17 11542
+ 26846 8
+ 26846 1
+ 5 26848
= 26847 26849
all 26850
spec 34 26748 4166
spec 26851 1 26852
spec 26845 5 26853
+ 26748 8
+ 26752 18
= 26856 26818
refl 26855
law 26858
subst 26857 8 13 24789 26859
+ 26753 1
+ 26752 25
= 26861 26862
+ 26846 5
+ 26864 1
= 26865 26847
all 26866
spec 23 26748 4166
spec 26867 5 26868
spec 26863 1 26869
subst 26841 26855 26842 26860 26870
subst 26841 26842 26750 26854 26871
= 26404 13
= 26403 1
* 5 26419
* 17 26422
= 26876 1
+ 5 26748
spec 6667 26748 6668
* 5 6564
+ 9507 26880
* 17 9982
+ 9509 26882
= 26883 1
+ 5 26880
+ 17 26882
= 26886 25
= 26882 1
* 64 17
spec 19172 17 19173
* 59 17
* 69 112
= 26892 9459
refl 26891
law 26894
subst 26893 59 64 19208 26895
= 1 26892
spec 84 17 19213
subst 26897 26891 26880 26898 26895
subst 26888 26891 26889 26896 26899
subst 26888 26889 26748 26890 26900
refl 26885
law 26902
subst 26887 26880 26748 26901 26903
+ 1 26882
= 26883 26905
refl 26881
law 26907
subst 26906 9507 5 9513 26908
subst 26884 26885 26878 26904 26909
spec 9519 6564 9525
subst 26877 26881 26878 26910 26911
subst 26877 26878 26749 26879 26912
= 26403 70
refl 717
law 26915
subst 26914 716 26419 26624 26916
subst 26874 26875 26749 26913 26917
refl 718
law 26919
subst 26873 717 26749 26918 26920
subst 26838 26839 26750 26872 26921
refl 719
law 26923
subst 26837 718 26750 26922 26924
subst 26747 26751 26412 26836 26925
refl 720
law 26927
subst 26746 719 26412 26926 26928
subst 26407 26728 26665 26745 26929
subst 26407 26665 26413 26727 26930
subst 26407 26413 722 26664 26931
gen 26932
gen 26933
gen 26934
mp 726 26401 26935
intro 26936
* 22075 5
* 22709 1
s 26939
= 26938 26940
imp 26941 89
all 26942
imp 26943 89
imp 26944 89
all 26945
imp 26946 89
= 58 254
imp 26948 89
all 26949
spec 23459 193 4166
spec 446 1 4166
mp 446 26951 26952
imp 858 186
imp 14861 26954
spec 26070 17 26071
spec 26955 112 26956
+ 193 5
= 26958 17
spec 735 5 4166
+ 6 17
= 26961 1
+ 51 13
+ 168 5
= 1 26964
= 26964 1
+ 8341 5
= 26967 1
+ 51 18
= 26969 442
refl 12486
law 26971
subst 26970 8 13 24789 26972
+ 8341 1
+ 51 25
= 26974 26975
spec 12488 5 12489
spec 26976 1 26977
subst 26968 12486 26963 26973 26978
= 26964 13
= 168 1
spec 6667 51 6668
= 1 2905
= 2905 1
= 8369 193
refl 6704
law 26986
subst 26985 6703 5 17077 26987
addS 5 0
law 26989
subst 26984 6704 6 26988 26990
refl 6650
law 26992
subst 26983 6650 6 26991 26993
subst 26981 6650 6663 26982 26994
refl 7
law 26996
subst 26980 6 6663 26995 26997
subst 26966 12485 26963 26979 26998
subst 26965 7 26963 26999 26997
+ 442 5
spec 12488 1 12489
spec 12487 5 27002
= 26961 42
refl 26958
law 27005
subst 27004 193 442 6717 27006
subst 26962 27001 26963 27003 27007
subst 26962 26963 7 27000 27008
subst 26962 7 17 4166 27009
mp 26959 26960 27010
intro 27011
mp 737 26957 27012
mp 1321 27013 4166
mp 2282 26953 27014
* 23601 5
s 26324
= 27016 27017
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
all 27022
imp 27023 89
* 22075 1
* 22074 22074
* 22074 27026
s 27027
= 27025 27028
imp 27029 89
all 27030
= 442 22074
imp 27032 89
all 27033
imp 27034 89
spec 669 694 4166
spec 21602 254 21603
mp 21592 27037 8164
mp 23506 27038 4166
mp 27035 27036 27039
* 255 912
s 27041
* 27042 5
s 26309
= 27043 27044
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
all 27049
imp 27050 89
* 252 23600
* 10719 27052
+ 27053 5
* 23601 27054
= 27055 27017
imp 27056 89
all 27057
imp 27058 89
* 275 22074
* 2779 27060
+ 27061 1
spec 27049 27062 4166
* 22075 27062
* 22709 27061
s 27065
= 27064 27066
spec 27057 27061 4166
= 27055 1
* 22075 27061
+ 27070 27025
* 23601 27053
+ 27072 27016
= 27073 1
+ 27070 27028
* 23600 23600
* 23600 27076
s 27077
+ 27072 27078
= 27079 1
* 811 27061
s 27081
+ 27070 27082
* 22622 27053
s 27084
+ 27072 27085
= 27086 1
+ 22075 811
* 27088 27061
s 27089
+ 23601 22622
* 27091 27053
s 27092
* 1 27053
s 27094
= 27093 27095
= 1 22738
= 22738 1
+ 275 168
* 27099 471
s 27100
+ 252 275
* 27102 508
s 27103
= 27104 1
+ 22074 811
s 27106
= 1 27091
+ 23601 1
+ 23600 1
s 27110
= 27109 27111
spec 11 22074 4166
spec 27112 811 27113
refl 27088
law 27115
subst 27108 27088 27107 27114 27116
= 27104 193
* 27102 1
+ 263 280
= 27119 27120
+ 255 5
* 27122 1
+ 17186 59
= 27123 27124
all 27125
spec 80 275 4166
spec 27126 168 27127
spec 27121 471 27128
refl 27101
law 27130
subst 27118 27100 27106 27129 27131
subst 27105 27107 27088 27117 27132
s 6234
= 22738 27134
s 1852
= 1 27102
addS 275 17
law 27138
refl 27099
law 27140
subst 27137 27099 27136 27139 27141
= 255 193
+ 252 112
= 1 27144
refl 1852
law 27146
subst 27145 1852 127 4166 27147
refl 252
law 27149
subst 27143 127 1852 27148 27150
subst 5443 27136 27099 27142 27151
refl 22709
law 27153
subst 27135 252 27099 27152 27154
subst 27098 27101 27088 27133 27155
subst 27097 22709 27088 27156 27154
refl 27090
law 27158
subst 27096 27088 22709 27157 27159
+ 27070 27081
s 27161
+ 27072 27084
s 27163
= 27164 193
= 1 27092
* 27091 1
* 23601 1
* 22622 1
+ 27168 27169
= 27167 27170
+ 27042 5
* 27172 1
* 27042 1
+ 27174 59
= 27173 27175
all 27176
spec 80 22075 4166
spec 27177 811 27178
spec 27171 27061 27179
refl 27089
law 27181
subst 27166 27089 27161 27180 27182
refl 27162
law 27184
subst 27165 27161 27089 27183 27185
addS 27070 27081
law 27187
subst 27087 27162 27090 27186 27188
subst 27087 27090 27066 27160 27189
+ 27072 193
= 27079 27191
= 1 27084
= 27084 1
* 168 2779
* 471 27060
* 27195 27196
* 508 27052
* 1 27198
= 27199 27077
* 275 10719
= 1 27201
= 27201 1
* 275 391
* 252 21816
= 27205 263
refl 27204
law 27207
subst 27206 391 471 4166 27208
+ 26752 9982
+ 6672 27210
+ 5 27211
= 1 27205
= 27205 1
+ 5 6672
* 7347 27215
* 5420 25178
= 27217 1
+ 27215 27210
+ 25178 1
+ 17 9447
= 27220 27221
spec 24541 6672 24542
spec 27222 27210 27223
* 51 27215
* 112 27215
+ 27225 27226
* 51 25178
* 127 25178
+ 27228 27229
= 27230 1
+ 27215 27226
+ 25178 27229
= 27233 27220
= 27229 1
+ 9982 26752
+ 1 18505
= 26441 27237
spec 15 9982 4166
spec 27238 26752 27239
* 112 6672
+ 148 27241
* 127 9445
+ 146 27243
= 27244 1
+ 9982 27241
+ 18505 27243
= 27247 26441
= 27243 1
* 5 671
* 17 14458
= 27251 70
refl 27250
law 27253
subst 27252 671 9445 25514 27254
* 9982 17
* 18505 1
* 17 9493
= 27257 27258
spec 6193 112 6194
spec 27259 17 27260
* 148 17
* 146 112
= 27263 9459
refl 27262
law 27265
subst 27264 148 9982 11070 27266
= 1 27263
* 146 1
* 127 70
= 27269 27270
spec 18954 5 18955
spec 27271 17 27272
subst 27268 27262 27241 27273 27266
subst 27249 27262 27256 27267 27274
subst 27249 27256 27250 27261 27275
subst 27249 27250 26752 27255 27276
refl 27246
law 27278
subst 27248 27241 26752 27277 27279
+ 1 27243
= 27244 27281
refl 27242
law 27283
subst 27282 148 9982 11070 27284
subst 27245 27246 27236 27280 27285
* 127 25
+ 146 9493
= 27287 27288
* 254 8
+ 4520 6300
= 27290 27291
all 27292
spec 74 112 4166
spec 27293 5 27294
spec 27289 6672 27295
subst 27235 27242 27236 27286 27296
subst 27235 27236 27210 27240 27297
refl 27232
law 27299
subst 27234 27226 27210 27298 27300
+ 1 27229
= 27230 27302
= 27228 1
+ 372 9541
+ 6671 9544
= 27306 1
+ 5 9541
+ 17 9544
= 27309 25
refl 27308
law 27311
subst 27310 9541 6672 9579 27312
+ 1 9544
= 27306 27314
refl 27305
law 27316
subst 27315 372 5 6676 27317
subst 27307 27308 27215 27313 27318
spec 25908 6672 25909
subst 27304 27305 27215 27319 27320
refl 27227
law 27322
subst 27303 27225 27215 27321 27323
subst 27231 27232 27219 27301 27324
spec 11082 27215 11083
subst 27218 27227 27219 27325 27326
subst 27218 27219 27212 27224 27327
* 7347 391
* 5420 21816
= 27330 11080
= 21816 1
* 8341 5
* 7347 17
= 27334 1
+ 372 69
+ 6671 671
= 27337 1
+ 5 69
+ 17 671
= 27340 25
refl 27339
law 27342
subst 27341 69 6672 9462 27343
= 27337 26777
refl 27336
law 27346
subst 27345 372 5 6676 27347
subst 27338 27339 27215 27344 27348
= 25982 25985
spec 6683 17 6684
spec 27350 5 27351
subst 27335 27336 27215 27349 27352
= 21816 6564
refl 391
law 27355
subst 27354 168 8341 8382 27356
subst 27332 27333 27215 27353 27357
refl 27329
law 27359
subst 27331 391 27215 27358 27360
* 1 21816
= 27205 27362
subst 27363 275 7347 7366 27208
subst 27214 27329 27216 27361 27364
subst 27214 27216 27212 27328 27365
subst 27213 27204 27212 27366 27208
* 8341 11056
+ 17 18505
* 7347 27369
= 27370 1
+ 6672 26752
+ 11056 27372
+ 9445 26846
+ 27369 27374
= 27375 1
+ 9982 27372
+ 5 27377
+ 18505 27374
+ 17 27379
= 27380 25
= 27379 1
+ 6672 27236
+ 18505 26846
+ 9445 27384
= 27385 9447
refl 27383
law 27387
subst 27386 27236 27210 27240 27388
+ 18505 9447
+ 9445 26441
= 27390 27391
+ 18470 8
+ 18470 1
+ 5 27394
= 27393 27395
all 27396
spec 34 9982 4166
spec 27397 6672 27398
spec 27392 26752 27399
subst 27382 27383 27211 27389 27400
refl 27378
law 27402
subst 27381 27377 27211 27401 27403
+ 27369 1
+ 17 26441
= 27405 27406
spec 24541 9982 24542
spec 27407 27372 27408
subst 27376 27378 27212 27404 27409
* 51 11056
* 17 11056
+ 27411 27412
* 51 27369
* 112 27369
+ 27414 27415
= 27416 1
+ 11056 27412
+ 27369 27415
= 27419 27405
= 27415 1
+ 69 26882
* 112 18505
+ 671 27423
= 27424 1
+ 6672 26882
+ 9445 27423
= 27427 9447
= 27423 1
* 6672 112
spec 9453 112 9454
* 671 127
= 27432 11067
refl 26892
law 27434
subst 27433 69 6672 9462 27435
= 1 27432
spec 9469 112 9475
subst 27437 26892 26882 27438 27435
subst 27429 26892 27430 27436 27439
subst 27429 27430 26752 27431 27440
refl 27426
law 27442
subst 27428 26882 26752 27441 27443
+ 1 27423
= 27424 27445
refl 27422
law 27447
subst 27446 69 6672 9462 27448
subst 27425 27426 27372 27444 27449
spec 9491 9982 9498
subst 27421 27422 27372 27450 27451
refl 27418
law 27453
subst 27420 27412 27372 27452 27454
+ 1 27415
= 27416 27456
= 27414 1
+ 372 26558
* 51 18505
+ 6671 27460
= 27461 1
+ 5 26558
+ 17 27460
= 27464 25
spec 56 9982 4166
refl 27463
law 27467
subst 27465 26558 9982 27466 27468
+ 1 27460
= 27461 27470
refl 27459
law 27472
subst 27471 372 5 6676 27473
subst 27462 27463 11056 27469 27474
spec 25908 9982 25909
subst 27458 27459 11056 27475 27476
refl 27413
law 27478
subst 27457 27411 11056 27477 27479
subst 27417 27418 27373 27455 27480
spec 27350 11056 27351
subst 27371 27413 27373 27481 27482
subst 27371 27373 27212 27410 27483
* 8341 2779
* 7347 10719
= 27486 25982
refl 27485
law 27488
subst 27487 2779 11056 11090 27489
* 1 10719
= 27201 27491
refl 27195
law 27493
subst 27492 168 8341 8382 27494
subst 27203 27485 27368 27490 27495
subst 27203 27368 27212 27484 27496
subst 27203 27212 27204 27367 27497
subst 27203 27204 22074 27209 27498
subst 27202 27195 22074 27499 27494
* 23600 1
= 27501 27077
= 1 27198
= 27198 1
* 471 275
* 27505 22074
* 508 252
* 27507 23600
* 1 23600
= 27508 27509
spec 6235 275 6236
refl 27506
law 27512
subst 27510 27505 22074 27511 27513
= 1 27508
* 27507 1
* 508 263
= 27516 27517
spec 6266 275 6267
spec 27518 22074 27519
subst 27515 27506 27196 27520 27513
subst 27504 27506 27026 27514 27521
refl 27196
law 27523
subst 27503 27196 27026 27522 27524
refl 27027
law 27526
subst 27502 27026 27196 27525 27527
subst 27200 22074 27195 27500 27528
* 10719 1
* 22622 27530
* 27201 6233
= 27531 27532
* 22668 59
* 260 6176
= 27534 27535
all 27536
* 8982 59
* 516 70
= 27538 27539
all 27540
all 27541
spec 677 168 4166
spec 27542 471 27543
spec 27537 2779 27544
spec 27533 27060 27545
subst 27194 27197 27027 27529 27546
refl 27081
law 27548
subst 27193 27081 27027 27547 27549
refl 27075
law 27551
subst 27192 27027 27081 27550 27552
subst 27080 27083 27066 27190 27553
+ 27072 1
= 27073 27555
refl 27071
law 27557
subst 27556 27025 27028 4166 27558
subst 27074 27075 27066 27554 27559
+ 27053 1
* 23601 27561
+ 27072 27168
= 27562 27563
* 27042 8
+ 27043 27174
= 27565 27566
all 27567
spec 74 22075 4166
spec 27568 27061 27569
spec 27564 1 27570
subst 27069 27071 27066 27560 27571
mp 27067 27068 27572
intro 27573
mp 27059 27063 27574
intro 27575
mp 27051 4166 27576
intro 27577
gen 27578
mp 27031 27040 27579
intro 27580
dne 27581
mp 27024 4166 27582
intro 27583
gen 27584
mp 26950 27015 27585
intro 27586
dne 27587
mp 26947 4166 27588
intro 27589
gen 27590
mp 247 4166 27591
intro 27592
dne 27593
intro 27594
intro 27595
intro 27596
intro 27597
gen 27598
gen 27599
gen 27600
gen 27601
mp 715 26937 27602
intro 27603
* 14458 69
= 27605 1
* 112 83
* 112 69
* 127 27608
= 27609 1
* 112 19171
* 146 148
= 1 27612
spec 27271 70 27272
refl 673
law 27615
subst 27613 673 27611 27614 27616
= 27609 9493
= 27608 1
* 17 148
= 1 27620
= 27620 1
= 27620 70
refl 19171
law 27624
subst 27623 70 6564 9997 27625
subst 27622 26880 26748 26901 27626
subst 27621 19171 26748 27627 27625
* 17 64
= 27241 1
* 1 69
= 27250 59
refl 27631
law 27633
subst 27632 69 6672 9462 27634
* 6564 5
spec 9990 5 9992
* 70 5
= 27262 6564
refl 27638
law 27640
subst 27639 70 6564 9997 27641
= 1 27262
spec 6192 5 10002
subst 27643 27638 27629 27644 27641
subst 27630 27638 27636 27642 27645
subst 27630 27636 27631 27637 27646
subst 27630 27631 26748 27635 27647
= 27608 615
refl 83
law 27650
subst 27649 59 64 19208 27651
subst 27619 27629 26748 27648 27652
subst 27619 26748 19171 27628 27653
refl 27607
law 27655
subst 27618 83 19171 27654 27656
subst 27610 27611 673 27617 27657
spec 25822 59 25823
subst 27606 27607 673 27658 27659
gen 27660
gen 27661
gen 27662
gen 27663
mp 678 27604 27664
intro 27665
spec 660 1 4166
mp 606 27667 4166
* 17 26408
s 27669
= 543 27670
imp 27671 89
all 27672
imp 27673 89
s 59
* 6 27675
= 27676 664
spec 27672 27675 4166
s 64
* 193 27679
* 1 1
* 1 27681
s 27682
= 27680 27683
subst 4210 5 193 4166 4247
* 6 5
s 27686
* 22311 27687
= 27688 1
+ 27681 27682
+ 27681 27690
+ 27681 27691
+ 1 27692
+ 1 27693
+ 1 27694
+ 51 27695
+ 51 27696
* 193 193
* 193 27698
s 27699
* 6 6
* 6 27701
s 27702
= 1 27703
= 27703 1
+ 27696 51
+ 662 663
+ 662 27707
+ 662 27708
+ 5 27709
+ 5 27710
+ 5 27711
+ 51 27712
+ 27713 51
= 27714 1
+ 27695 51
+ 51 27716
+ 27712 51
+ 51 27718
= 27719 442
= 27718 1
+ 51 27694
+ 1 27722
spec 25938 27694 25940
+ 27694 51
+ 1 27725
+ 27711 51
+ 5 27727
= 27728 8
= 27727 1
+ 51 27693
+ 1 27731
spec 25938 27693 25940
+ 27693 51
+ 1 27734
+ 27710 51
+ 5 27736
= 27737 8
= 27736 1
+ 51 27692
+ 1 27740
spec 25938 27692 25940
+ 27692 51
+ 1 27743
+ 27709 51
+ 5 27745
= 27746 8
= 27745 1
+ 51 27691
+ 27681 27749
+ 662 442
+ 662 1
+ 51 27752
= 27751 27753
+ 26408 8
+ 26408 1
+ 5 27756
= 27755 27757
all 27758
spec 34 27681 4166
spec 27759 51 27760
spec 27754 27691 27761
+ 27691 51
+ 27681 27763
+ 27708 51
+ 662 27765
= 27766 27752
= 27765 1
+ 51 27690
+ 27681 27769
spec 27754 27690 27761
+ 27690 51
+ 27681 27772
+ 27707 51
+ 662 27774
= 27775 27752
= 27774 1
+ 51 27682
+ 27681 27778
spec 27754 27682 27761
+ 27682 51
+ 27681 27781
+ 663 51
+ 662 27783
= 27784 27752
+ 663 1
+ 1 663
= 27786 27787
spec 15 27682 4166
spec 27788 51 27789
refl 27782
law 27791
subst 27785 27781 27778 27790 27792
+ 27707 1
+ 662 27786
= 27794 27795
+ 26408 5
+ 27797 1
= 27798 27755
all 27799
spec 23 27681 4166
spec 27800 27682 27801
spec 27796 51 27802
subst 27777 27782 27779 27793 27803
subst 27777 27779 27769 27780 27804
refl 27773
law 27806
subst 27776 27772 27769 27805 27807
+ 27708 1
+ 662 27794
= 27809 27810
spec 27800 27690 27801
spec 27811 51 27812
subst 27768 27773 27770 27808 27813
subst 27768 27770 27749 27771 27814
refl 27764
law 27816
subst 27767 27763 27749 27815 27817
+ 27709 1
+ 662 27809
= 27819 27820
spec 27800 27691 27801
spec 27821 51 27822
subst 27748 27764 27750 27818 27823
subst 27748 27750 27740 27762 27824
refl 27744
law 27826
subst 27747 27743 27740 27825 27827
+ 27710 1
+ 5 27819
= 27829 27830
spec 22 27692 24582
spec 27831 51 27832
subst 27739 27744 27741 27828 27833
subst 27739 27741 27731 27742 27834
refl 27735
law 27836
subst 27738 27734 27731 27835 27837
+ 27711 1
+ 5 27829
= 27839 27840
spec 22 27693 24582
spec 27841 51 27842
subst 27730 27735 27732 27838 27843
subst 27730 27732 27722 27733 27844
refl 27726
law 27846
subst 27729 27725 27722 27845 27847
+ 27712 1
+ 5 27839
= 27849 27850
spec 22 27694 24582
spec 27851 51 27852
subst 27721 27726 27723 27848 27853
subst 27721 27723 27696 27724 27854
refl 27717
law 27856
subst 27720 27716 27696 27855 27857
+ 27713 1
+ 51 27849
= 27859 27860
spec 12488 27695 12489
spec 27861 51 27862
subst 27715 27717 27697 27858 27863
s 27696
= 1 27714
+ 27696 0
s 27867
+ 27713 0
s 27869
= 27870 193
add0 27696
law 27872
refl 27868
law 27874
subst 27871 27867 27696 27873 27875
addS 27696 0
law 27877
subst 27715 27868 27865 27876 27878
refl 27706
law 27880
subst 27866 27706 27865 27879 27881
= 27703 193
= 27702 1
+ 1 27681
+ 1 27885
+ 51 27886
* 442 27887
+ 5 662
+ 5 27889
+ 51 27890
* 6663 27891
= 27892 1
+ 1 27691
+ 27887 27894
+ 5 27708
+ 27891 27896
= 27897 1
+ 27886 27894
+ 51 27899
+ 27890 27896
+ 51 27901
= 27902 442
= 27901 1
+ 27885 27894
+ 1 27905
+ 27889 27896
+ 5 27907
= 27908 8
= 27907 1
+ 27681 27894
+ 1 27911
+ 662 27896
+ 5 27913
= 27914 8
+ 662 8
+ 5 27752
= 27916 27917
spec 27759 1 27760
spec 27918 27691 27919
refl 27912
law 27921
subst 27915 27911 27693 27920 27922
+ 27889 1
= 27924 27917
spec 22 27681 24582
spec 27925 27894 27926
subst 27910 27912 27694 27923 27927
refl 27906
law 27929
subst 27909 27905 27694 27928 27930
+ 27890 1
+ 5 27924
= 27932 27933
spec 22 27885 24582
spec 27934 27894 27935
subst 27904 27906 27695 27931 27936
refl 27900
law 27938
subst 27903 27899 27695 27937 27939
+ 27891 1
+ 51 27932
= 27941 27942
spec 12488 27886 12489
spec 27943 27894 27944
subst 27898 27900 27696 27940 27945
* 51 27887
* 1 27887
+ 27947 27948
* 51 27891
* 5 27891
+ 27950 27951
= 27952 1
+ 27887 27948
+ 27891 27951
= 27955 27941
= 27951 1
* 1 27886
+ 52 27958
* 5 27890
+ 9507 27960
= 27961 1
+ 1 27958
+ 5 27960
= 27964 8
= 27960 1
* 1 27885
+ 27681 27967
* 5 27889
+ 662 27969
= 27970 27752
* 5 8
+ 662 59
= 27972 27973
spec 73 1 9928
spec 27974 27681 27975
refl 27968
law 27977
subst 27971 27967 27690 27976 27978
spec 27974 27885 27975
subst 27966 27968 27691 27979 27980
refl 27963
law 27982
subst 27965 27958 27691 27981 27983
+ 1 27960
= 27961 27985
refl 27959
law 27987
subst 27986 52 1 9921 27988
subst 27962 27963 27894 27984 27989
spec 9927 27886 9929
subst 27957 27959 27894 27990 27991
refl 27954
law 27993
subst 27956 27948 27894 27992 27994
+ 1 27951
= 27952 27996
= 27950 1
* 51 27886
+ 20230 27999
* 51 27890
+ 20230 28001
= 28002 1
+ 51 27999
+ 51 28001
= 28005 442
= 28001 1
* 51 27885
+ 55 28008
* 51 27889
+ 372 28010
= 28011 1
+ 1 28008
+ 5 28010
= 28014 8
= 28010 1
* 51 27681
+ 55 28017
* 51 662
+ 372 28019
= 28020 1
+ 1 28017
+ 5 28019
= 28023 8
spec 56 27681 4166
refl 28022
law 28026
subst 28024 28017 27681 28025 28027
+ 1 28019
= 28020 28029
refl 28018
law 28031
subst 28030 55 1 19592 28032
subst 28021 28022 27885 28028 28033
spec 19108 1 19109
spec 19107 27681 28035
subst 28016 28018 27885 28034 28036
refl 28013
law 28038
subst 28015 28008 27885 28037 28039
+ 1 28010
= 28011 28041
refl 28009
law 28043
subst 28042 55 1 19592 28044
subst 28012 28013 27886 28040 28045
spec 19107 27885 28035
subst 28007 28009 27886 28046 28047
refl 28004
law 28049
subst 28006 27999 27886 28048 28050
+ 1 28001
= 28002 28052
refl 28000
law 28054
subst 28053 20230 51 20231 28055
subst 28003 28004 27887 28051 28056
spec 26576 27886 26577
subst 27998 28000 27887 28057 28058
refl 27949
law 28060
subst 27997 27947 27887 28059 28061
subst 27953 27954 27895 27995 28062
spec 6682 27887 6685
subst 27893 27949 27895 28063 28064
subst 27893 27895 27696 27946 28065
* 442 27698
* 6663 27701
= 28068 6680
= 27701 1
* 442 442
* 6663 6663
= 28072 1
+ 442 27885
spec 12487 27885 27002
* 1 442
+ 26574 28076
* 51 6663
* 5 6663
+ 28078 28079
= 28080 1
+ 442 28076
+ 6663 28079
= 28083 12485
= 28079 1
+ 52 27681
+ 9507 662
+ 1 662
= 28087 28088
refl 28086
law 28090
subst 28089 52 1 9921 28091
spec 9927 1 9929
subst 28085 28086 27885 28092 28093
refl 28082
law 28095
subst 28084 28076 27885 28094 28096
+ 1 28079
= 28080 28098
= 28078 1
+ 20230 372
= 28101 1
+ 51 55
+ 51 372
= 28104 442
refl 28103
law 28106
subst 28105 55 1 19592 28107
+ 1 372
= 28101 28109
refl 26575
law 28111
subst 28110 20230 51 20231 28112
subst 28102 28103 442 28108 28113
spec 26576 1 26577
subst 28100 26575 442 28114 28115
refl 28077
law 28117
subst 28099 26574 442 28116 28118
subst 28081 28082 28074 28097 28119
spec 6682 442 6685
subst 28073 28077 28074 28120 28121
subst 28073 28074 27887 28075 28122
* 442 193
* 6663 6
= 28125 6680
refl 28124
law 28127
subst 28126 193 442 6717 28128
* 1 6
= 27701 28130
refl 27698
law 28132
subst 28131 193 442 6717 28133
subst 28070 28124 28071 28129 28134
subst 28070 28071 27887 28123 28135
refl 28067
law 28137
subst 28069 27698 27887 28136 28138
* 1 27701
= 27702 28140
refl 27699
law 28142
subst 28141 193 442 6717 28143
subst 27884 28067 27888 28139 28144
subst 27884 27888 27696 28066 28145
refl 27700
law 28147
subst 27883 27699 27696 28146 28148
subst 27705 27865 27706 27882 28149
subst 27705 27706 27697 27864 28150
subst 27704 27700 27697 28151 28148
+ 51 442
+ 51 27885
* 28153 28154
+ 51 6663
+ 51 27889
* 28156 28157
= 28158 1
+ 1 27894
+ 51 28160
+ 28154 28161
+ 5 27896
+ 51 28163
+ 28157 28164
= 28165 1
+ 27885 28161
+ 51 28167
+ 27889 28164
+ 51 28169
= 28170 442
= 28169 1
+ 27681 28161
+ 1 28173
+ 662 28164
+ 5 28175
= 28176 8
= 28175 1
+ 27681 28160
+ 51 28179
+ 662 28163
+ 51 28181
= 28182 442
= 28181 1
spec 27918 27894 27919
subst 28184 27912 27694 27923 28185
refl 28180
law 28187
subst 28183 28179 27694 28186 28188
spec 27754 28160 27761
subst 28178 28180 27722 28189 28190
refl 28174
law 28192
subst 28177 28173 27722 28191 28193
spec 27925 28161 27926
subst 28172 28174 27723 28194 28195
subst 28172 27723 27696 27724 28196
refl 28168
law 28198
subst 28171 28167 27696 28197 28199
+ 28157 1
+ 51 27924
= 28201 28202
spec 12488 27885 12489
spec 28203 28161 28204
subst 28166 28168 27697 28200 28205
* 51 28154
* 442 28154
+ 28207 28208
* 51 28157
* 6663 28157
+ 28210 28211
= 28212 1
+ 28154 28208
+ 28157 28211
= 28215 28201
= 28211 1
+ 1 27690
+ 28154 28218
+ 5 27707
+ 28157 28220
= 28221 1
+ 27885 28218
+ 51 28223
+ 27889 28220
+ 51 28225
= 28226 442
= 28225 1
+ 27681 28218
+ 1 28229
+ 662 28220
+ 5 28231
= 28232 8
spec 27918 27690 27919
refl 28230
law 28235
subst 28233 28229 27894 28234 28236
spec 27925 28218 27926
subst 28228 28230 28160 28237 28238
refl 28224
law 28240
subst 28227 28223 28160 28239 28241
spec 28203 28218 28204
subst 28222 28224 28161 28242 28243
* 1 28154
+ 28207 28245
* 5 28157
+ 28210 28247
= 28248 1
+ 28154 28245
+ 28157 28247
= 28251 28201
= 28247 1
+ 52 27967
+ 9507 27969
= 28255 1
+ 1 27967
+ 5 27969
= 28258 8
refl 28257
law 28260
subst 28259 27967 27690 27976 28261
+ 1 27969
= 28255 28263
refl 28254
law 28265
subst 28264 52 1 9921 28266
subst 28256 28257 28218 28262 28267
spec 9927 27885 9929
subst 28253 28254 28218 28268 28269
refl 28250
law 28271
subst 28252 28245 28218 28270 28272
+ 1 28247
= 28248 28274
= 28210 1
+ 20230 28008
+ 20230 28010
= 28278 1
+ 51 28008
+ 51 28010
= 28281 442
refl 28280
law 28283
subst 28282 28008 27885 28037 28284
= 28278 28041
refl 28277
law 28287
subst 28286 20230 51 20231 28288
subst 28279 28280 28154 28285 28289
spec 26576 27885 26577
subst 28276 28277 28154 28290 28291
refl 28246
law 28293
subst 28275 28207 28154 28292 28294
subst 28249 28250 28219 28273 28295
spec 6682 28154 6685
subst 28217 28246 28219 28296 28297
subst 28217 28219 28161 28244 28298
refl 28214
law 28300
subst 28216 28208 28161 28299 28301
+ 1 28211
= 28212 28303
refl 28209
law 28305
subst 28304 28207 28154 28292 28306
subst 28213 28214 28162 28302 28307
* 28156 1
+ 55 6680
= 28309 28310
spec 6683 442 6684
spec 28311 28154 28312
subst 28159 28209 28162 28308 28313
subst 28159 28162 27697 28206 28314
* 193 1
s 28316
* 28153 28317
* 28156 27687
= 28319 28309
= 27687 1
+ 27885 51
+ 27889 51
= 28323 1
+ 51 27681
+ 1 28325
spec 25938 27681 25940
+ 27681 51
+ 1 28328
+ 662 51
+ 5 28330
= 28331 8
= 27752 28088
spec 15 27681 4166
spec 28333 51 28334
refl 28329
law 28336
subst 28332 28328 28325 28335 28337
spec 27925 51 27926
subst 28324 28329 28326 28338 28339
subst 28324 28326 28154 28327 28340
s 27885
= 1 28323
+ 27885 0
s 28344
+ 27889 0
s 28346
= 28347 193
add0 27885
law 28349
refl 28345
law 28351
subst 28348 28344 27885 28350 28352
addS 27885 0
law 28354
subst 28324 28345 28342 28353 28355
refl 28322
law 28357
subst 28343 28322 28342 28356 28358
= 27687 193
= 27686 1
* 442 1
* 6663 5
= 28363 1
+ 55 27681
+ 372 662
= 28366 28088
refl 28365
law 28368
subst 28367 55 1 19592 28369
spec 6682 1 6685
subst 28364 28365 27885 28370 28371
= 27686 64
refl 28316
law 28374
subst 28373 193 442 6717 28375
subst 28361 28362 27885 28372 28376
refl 28317
law 28378
subst 28360 28316 27885 28377 28379
subst 28321 28342 28322 28359 28380
subst 28321 28322 28154 28341 28381
refl 28318
law 28383
subst 28320 28317 28154 28382 28384
* 1 27687
= 27688 28386
s 193
= 22311 1
+ 442 51
+ 6663 51
= 28391 1
+ 51 6646
+ 51 6650
= 28394 442
refl 28393
law 28396
subst 28395 6646 442 6691 28397
spec 12487 51 27002
subst 28392 28393 28153 28398 28399
s 442
= 1 28391
+ 442 0
s 28403
+ 6663 0
s 28405
= 28406 193
add0 442
law 28408
refl 28404
law 28410
subst 28407 28403 442 28409 28411
addS 442 0
law 28413
subst 28392 28404 28401 28412 28414
refl 28390
law 28416
subst 28402 28390 28401 28415 28417
= 22311 193
refl 28388
law 28420
subst 28419 193 442 6717 28421
subst 28389 28401 28390 28418 28422
subst 28389 28390 28153 28400 28423
* 28388 28317
refl 28425
law 28426
subst 28387 28388 28153 28424 28427
subst 27689 28318 28155 28385 28428
subst 27689 28155 27697 28315 28429
subst 27689 27697 27700 28152 28430
subst 27684 193 5 27685 28431
mp 27677 27678 28432
intro 28433
mp 27674 4166 28434
intro 28435
gen 28436
mp 196 27668 28437
intro 28438
dne 28439
intro 28440
gen 28441
mp 670 27666 28442
intro 28443
spec 11159 1 11160
mp 606 28445 4166
mp 11157 28446 15323
intro 28447
mp 192 15335 28448
intro 28449
gen 28450
mp 661 28444 28451
intro 28452
imp 16006 645
imp 606 28454
all 28455
imp 28456 649
imp 28457 89
imp 28458 89
imp 606 28459
imp 28460 89
imp 28461 89
all 28462
imp 28463 89
imp 657 28464
all 28465
imp 15257 645
imp 606 28467
all 28468
imp 28469 200
imp 28470 89
imp 28471 89
imp 606 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
ind 657
= 59 168
imp 28479 89
all 28480
imp 28481 89
imp 15257 28482
imp 606 28483
all 28484
imp 102 89
imp 28485 28486
imp 28487 89
imp 28488 89
imp 446 28489
imp 28490 89
spec 28475 193 4166
mp 446 4166 26952
= 442 0
imp 28494 89
all 28495
imp 28496 89
spec 181 0 4166
imp 108 606
imp 602 28499
all 28500
spec 125 51 4166
spec 28501 1 28502
spec 28500 0 28503
mp 606 28504 4166
mp 15257 28505 4166
mp 28497 28498 28506
intro 28507
dne 28508
intro 28509
intro 28510
gen 28511
mp 28485 4166 28512
mp 102 28513 23965
intro 28514
mp 28488 28493 28515
intro 28516
mp 28491 28492 28517
intro 28518
mp 28477 28478 28519
= 8 252
imp 28521 89
all 28522
imp 28523 89
imp 28524 645
imp 606 28525
all 28526
imp 858 89
imp 28527 28528
imp 28529 89
imp 28530 89
imp 606 28531
imp 28532 89
imp 28533 89
all 28534
imp 28535 89
* 5 168
= 442 28537
imp 28538 89
all 28539
imp 28540 89
* 17 275
= 59 28542
imp 28543 89
all 28544
imp 28545 89
imp 16006 28546
imp 606 28547
all 28548
= 113 28537
imp 28550 89
all 28551
imp 28552 89
imp 28553 89
imp 28549 28554
imp 28555 89
imp 28556 89
imp 28541 28557
imp 28558 89
spec 28534 28130 4166
= 442 168
imp 28561 89
all 28562
imp 28563 89
spec 613 1 4166
spec 612 6 28565
mp 606 28566 4166
spec 446 5 4166
mp 28564 28567 28568
mp 28541 4166 28569
= 1 168
imp 28571 89
= 70 112
imp 28573 89
all 28574
imp 28575 89
= 70 148
imp 28577 89
all 28578
imp 28579 89
imp 28576 28580
spec 626 1 4166
spec 625 5 28582
spec 28581 168 28583
imp 686 730
imp 606 28585
spec 28586 1 4166
mp 606 28587 4166
spec 628 17 26290
spec 209 168 26288
mp 16006 28590 4166
mp 28572 28591 4166
mp 292 28589 28592
mp 641 28588 28593
mp 645 28584 28594
mp 28546 4166 28595
intro 28596
= 64 28537
spec 28544 5 4166
= 6564 28542
subst 13472 1 168 4166 13523
= 280 10795
spec 66 168 4166
spec 28602 5 28603
subst 28600 168 1 28601 28604
mp 28598 28599 28605
intro 28606
mp 28546 4166 28607
intro 28608
mp 28572 28597 28609
intro 28610
dne 28611
intro 28612
intro 28613
gen 28614
mp 28549 4166 28615
= 8 28537
imp 28617 89
all 28618
imp 28619 89
spec 23137 1 23138
spec 24124 28130 28621
mp 121 28622 4166
spec 636 1 4166
spec 635 6 28624
mp 28564 28625 28568
mp 28620 28623 28626
mp 28553 28616 28627
intro 28628
mp 28556 28570 28629
intro 28630
mp 28559 28560 28631
intro 28632
intro 28633
mp 121 4166 4166
intro 28635
intro 28636
mp 650 4166 28637
intro 28638
dne 28639
mp 121 28634 28640
intro 28641
mp 648 4166 4166
intro 28643
intro 28644
mp 650 4166 28645
intro 28646
dne 28647
mp 648 28642 28648
intro 28649
mp 651 4166 4166
intro 28651
intro 28652
mp 653 4166 28653
intro 28654
dne 28655
mp 651 28650 28656
intro 28657
mp 653 4166 23305
intro 28659
dne 28660
mp 606 28658 28661
intro 28662
mp 654 28663 4166
mp 28536 4166 28664
intro 28665
gen 28666
mp 656 4166 28667
intro 28668
dne 28669
intro 28670
gen 28671
mp 28466 28520 28672
gen 28673
mp 659 28453 28674
intro 28675
+ 9509 1
= 28677 69
imp 28678 89
all 28679
imp 28680 89
= 25 9509
imp 28682 89
all 28683
imp 28684 89
= 113 25360
imp 28686 89
all 28687
imp 28688 89
+ 25360 1
= 28690 5
imp 28691 89
all 28692
imp 28693 89
imp 28694 121
imp 28689 28695
spec 24125 9507 24126
spec 28696 59 28697
= 5 9507
imp 7916 121
spec 110 5 4166
spec 28700 9507 28701
= 1 9509
refl 9507
law 28704
subst 28703 9507 5 9513 28705
mp 28699 28702 28706
mp 28685 28698 28707
= 28690 148
imp 28709 89
all 28710
imp 28711 89
imp 606 28712
imp 16492 28713
= 147 6305
imp 28715 89
all 28716
imp 28717 89
imp 108 28718
imp 16548 28719
all 28720
+ 6307 1
= 28722 148
imp 28723 89
all 28724
imp 28725 89
imp 108 28726
imp 2619 28727
all 28728
all 28729
spec 157 5 4166
spec 28730 5 28731
spec 28721 51 28732
spec 28714 1 28733
mp 16842 28734 23334
mp 606 28735 4166
mp 28681 28708 28736
intro 28737
gen 28738
gen 28739
mp 637 28676 28740
intro 28741
+ 2905 1
= 28743 6650
imp 28744 89
all 28745
imp 28746 89
= 17910 18
imp 28748 89
all 28749
imp 28750 89
imp 28751 13962
all 28752
spec 166 5 4166
spec 28753 1 28754
spec 164 51 28755
= 169 6650
imp 28757 89
all 28758
imp 28759 89
= 28743 168
imp 28761 89
all 28762
imp 28763 89
= 2797 275
imp 28765 89
all 28766
imp 28767 89
= 2797 5
imp 28769 89
all 28770
imp 28771 89
imp 20208 28772
imp 28768 28773
= 11016 17
imp 28775 89
all 28776
imp 28777 89
imp 108 11020
imp 28778 28779
all 28780
spec 125 6650 4166
spec 28781 6 28782
spec 28774 6646 28783
= 6650 6
imp 26984 28772
spec 110 6650 4166
spec 28786 6 28787
refl 6
law 28789
subst 28571 6 6663 26995 28790
subst 26984 6663 6 28791 26982
mp 28785 28788 28792
mp 28764 28784 28793
= 7 6650
imp 28795 89
all 28796
imp 28797 89
= 414 168
imp 28799 89
all 28800
imp 28801 89
imp 186 20208
imp 28802 28803
spec 20213 193 20214
spec 28804 6646 28805
mp 173 28806 4166
= 193 6646
imp 6698 186
spec 110 193 4166
spec 28809 6646 28810
mp 28808 28811 7264
mp 28798 28807 28812
mp 28760 28794 28813
mp 28747 28756 28814
intro 28815
gen 28816
gen 28817
mp 630 28742 28818
intro 28819
= 9493 671
imp 28821 89
all 28822
imp 28823 89
* 112 64
= 28825 69
spec 28822 64 4166
* 127 6672
= 28828 1
* 615 5
* 6305 17
= 28831 6564
refl 28830
law 28833
subst 28832 615 17 4166 28834
= 1 28831
spec 18954 1 18955
spec 9472 5 28837
subst 28836 28830 28825 28838 28834
subst 28829 28830 69 28835 28839
mp 28826 28827 28840
intro 28841
mp 28824 4166 28842
intro 28843
gen 28844
mp 618 4166 28845
intro 28846
dne 28847
intro 28848
gen 28849
gen 28850
gen 28851
mp 627 28820 28852
intro 28853
+ 20230 1
= 28855 69
imp 28856 89
all 28857
imp 28858 89
= 442 20230
imp 28860 89
all 28861
imp 28862 89
= 28855 5
imp 28864 89
all 28865
imp 28866 89
imp 28867 606
imp 28863 28868
spec 28501 20230 28502
spec 28869 59 28870
= 51 20230
= 51 1
imp 28873 606
spec 110 51 4166
spec 28874 20230 28875
= 1 20230
refl 20230
law 28878
subst 28877 20230 51 20231 28879
mp 28872 28876 28880
mp 28863 28871 28881
= 28855 148
imp 28883 89
all 28884
imp 28885 89
imp 606 28886
imp 792 28887
= 24182 6305
imp 28889 89
all 28890
imp 28891 89
imp 108 28892
imp 682 28893
all 28894
spec 24197 5 24198
spec 28895 51 28896
spec 28888 1 28897
mp 602 28898 4166
mp 606 28899 4166
mp 28859 28882 28900
intro 28901
intro 28902
gen 28903
gen 28904
mp 614 28854 28905
intro 28906
= 51 379
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
imp 377 28912
imp 28913 89
= 51 314
imp 28915 89
all 28916
imp 28917 89
imp 28918 89
imp 312 28919
imp 28920 89
= 51 402
imp 28922 89
all 28923
imp 28924 89
imp 28925 89
imp 400 28926
imp 28927 89
imp 28921 28928
imp 390 28929
all 28930
all 28931
imp 28914 89
imp 28932 28933
imp 28934 89
imp 28935 89
imp 28914 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
spec 596 51 4166
s 20230
= 371 28943
imp 28944 89
all 28945
imp 28946 89
* 1 28943
+ 28948 51
= 51 28949
imp 28950 89
all 28951
imp 28952 89
imp 28953 89
imp 28947 28954
imp 28955 89
* 168 51
s 28957
= 7 28958
imp 28959 89
all 28960
imp 28961 89
* 1 28958
+ 28963 5
= 51 28964
imp 28965 89
all 28966
imp 28967 89
imp 28968 89
imp 28962 28969
imp 28970 89
* 394 51
s 28972
= 393 28973
imp 28974 89
all 28975
imp 28976 89
* 1 28973
+ 28978 391
= 51 28979
imp 28980 89
all 28981
imp 28982 89
imp 28983 89
imp 28977 28984
imp 28985 89
imp 28971 28986
imp 390 28987
all 28988
all 28989
imp 28956 89
imp 28990 28991
imp 28992 89
imp 28993 89
imp 28956 28994
imp 28995 89
spec 28939 51 4166
+ 370 0
= 28998 28943
spec 28945 0 4166
= 28998 1
+ 51 51
= 1 28943
= 28943 1
= 1 29002
= 29002 1
+ 51 0
s 29007
= 29008 193
refl 29008
law 29010
subst 29009 29007 51 16725 29011
addS 51 0
law 29013
subst 29006 29008 370 29012 29014
refl 29002
law 29016
subst 29005 29002 370 29015 29017
= 28943 193
refl 28943
law 29020
subst 29019 20230 51 20231 29021
subst 29004 370 29002 29018 29022
subst 29003 28943 29002 29023 29021
+ 29002 0
add0 29002
law 29026
= 28998 6701
refl 28998
law 29029
subst 29028 370 29002 29018 29030
subst 29001 29025 29002 29027 29031
subst 29001 29002 28943 29024 29032
mp 28999 29000 29033
intro 29034
mp 28947 4166 29035
* 0 28943
+ 29037 51
= 51 29038
spec 28951 0 4166
= 1 29038
= 29038 1
+ 0 51
spec 3 51 4166
= 29038 6646
= 29037 1
* 0 29002
spec 49 29002 4166
= 29037 48
refl 29037
law 29050
subst 29049 28943 29002 29023 29051
subst 29046 29047 0 29048 29052
refl 29038
law 29054
subst 29045 29037 0 29053 29055
subst 29042 29043 51 29044 29056
subst 29041 29038 51 29057 29055
mp 29039 29040 29058
intro 29059
mp 28953 29036 29060
intro 29061
mp 28956 4166 29062
mp 28990 4166 23383
mp 28956 29064 29062
intro 29065
mp 28993 29063 29066
intro 29067
mp 28996 28997 29068
intro 29069
mp 28941 28942 29070
intro 29071
mp 598 28907 29072
intro 29073
imp 204 89
spec 250 1 4166
spec 249 5 29076
mp 29075 29077 4166
mp 186 4166 29078
intro 29079
dne 29080
intro 29081
gen 29082
gen 29083
mp 586 29074 29084
intro 29085
= 253 21551
imp 29087 89
all 29088
imp 29089 89
+ 21556 127
= 17 29091
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
imp 29090 29096
imp 29097 89
imp 29098 89
imp 21549 29099
imp 29100 89
imp 29101 89
imp 386 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
imp 29107 89
all 29108
imp 29109 89
imp 21576 104
imp 29110 29111
all 29112
all 29113
imp 581 29114
all 29115
imp 438 104
imp 1686 29117
all 29118
all 29119
ind 581
spec 440 5 4166
mp 1686 29122 4166
subst 7916 51 1 21537 29123
intro 29124
intro 29125
gen 29126
gen 29127
mp 29120 29121 29128
= 17 280
imp 29130 89
imp 1156 29131
imp 29132 89
imp 29133 89
all 29134
= 414 21740
imp 29136 89
all 29137
imp 29138 89
+ 21745 112
= 17 29140
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
imp 29139 29145
imp 29146 89
imp 29147 89
imp 21735 29148
imp 29149 89
imp 29150 89
imp 386 29151
imp 29152 89
imp 29153 89
all 29154
imp 29155 89
imp 29156 89
all 29157
imp 29158 89
= 5 263
imp 29160 89
imp 11222 29161
imp 29162 89
imp 29163 89
all 29164
imp 29165 89
imp 29159 29166
spec 552 17 4166
spec 29167 5 29168
mp 29110 29169 4166
= 17 263
imp 29171 89
imp 11222 29172
imp 29173 89
imp 29174 89
all 29175
= 253 21740
imp 29177 89
all 29178
imp 29179 89
+ 21745 127
= 17 29181
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
imp 29180 29186
imp 29187 89
imp 29188 89
imp 21735 29189
imp 29190 89
imp 29191 89
imp 386 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
imp 29197 89
all 29198
imp 29199 89
imp 21802 89
imp 3173 29201
imp 29202 89
imp 29203 89
imp 386 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
= 5 17186
imp 29213 89
imp 11137 29214
imp 29215 89
imp 29216 89
all 29217
imp 29218 89
imp 29212 29219
spec 552 112 4166
spec 29220 5 29221
mp 29200 29222 4166
= 8982 1
mp 29171 4166 4166
intro 29225
intro 29226
mp 29173 4166 29227
intro 29228
dne 29229
subst 4526 17 263 29230 5474
= 8982 17186
imp 11137 7916
imp 1794 29233
imp 10655 104
imp 1382 29235
all 29236
spec 29237 5 4166
spec 29234 1 29238
= 112 260
imp 29240 89
imp 1818 29241
intro 14312
intro 29243
mp 29242 4166 29244
intro 29245
dne 29246
mp 1818 29239 29247
mp 11222 4166 4166
intro 29249
intro 29250
mp 29173 4166 29251
intro 29252
dne 29253
mp 11222 29248 29254
refl 260
law 29256
subst 29232 5 1 29255 29257
subst 29224 263 17 29231 29258
mp 29240 4166 4166
intro 29260
intro 29261
mp 29242 4166 29262
intro 29263
dne 29264
subst 13696 260 17 29259 29265
mp 13695 4166 29266
intro 29267
gen 29268
mp 29176 29223 29269
intro 29270
dne 29271
mp 37 4166 29272
intro 29273
gen 29274
mp 29135 29170 29275
intro 29276
dne 29277
intro 29278
intro 29279
gen 29280
gen 29281
intro 29282
gen 29283
mp 29116 29129 29284
mp 582 29086 29285
intro 29286
imp 29135 89
= 112 263
imp 29289 89
imp 11222 29290
imp 29291 89
imp 29292 89
all 29293
imp 29294 89
s 8982
= 7 29296
imp 29297 89
all 29298
imp 29299 89
* 1 29296
+ 29301 5
= 112 29302
imp 29303 89
all 29304
imp 29305 89
imp 29306 89
imp 29300 29307
imp 29308 89
imp 29309 89
all 29310
imp 21910 89
all 29312
imp 29313 89
all 29314
spec 469 5 4166
spec 29315 1 29316
spec 467 112 29317
= 127 17186
imp 29319 89
imp 11137 29320
imp 29321 89
imp 29322 89
all 29323
imp 29324 89
spec 29323 1 4166
= 127 379
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
imp 377 29331
imp 29332 89
= 471 314
imp 29334 89
all 29335
imp 29336 89
imp 29337 89
imp 312 29338
imp 29339 89
= 471 402
imp 29341 89
all 29342
imp 29343 89
imp 29344 89
imp 400 29345
imp 29346 89
imp 29340 29347
imp 1126 29348
all 29349
all 29350
= 169 1131
imp 29352 89
all 29353
imp 29354 89
+ 1136 17
= 127 29356
imp 29357 89
all 29358
imp 29359 89
imp 29360 89
imp 29355 29361
imp 29362 89
imp 29363 89
imp 29351 29364
imp 29365 89
imp 29366 89
imp 29333 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
spec 11220 17 4166
= 371 21977
imp 29374 89
all 29375
imp 29376 89
+ 21982 51
= 112 29378
imp 29379 89
all 29380
imp 29381 89
imp 29382 89
imp 29377 29383
imp 29384 89
* 394 127
s 29386
= 393 29387
imp 29388 89
all 29389
imp 29390 89
* 1 29387
+ 29392 391
= 254 29393
imp 29394 89
all 29395
imp 29396 89
imp 29397 89
imp 29391 29398
imp 29399 89
imp 969 29400
imp 512 29401
all 29402
all 29403
imp 29404 29310
imp 29405 89
imp 29406 89
imp 29385 29407
imp 29408 89
spec 29370 5 4166
mp 29385 4166 4166
* 15135 254
s 29412
= 22089 29413
imp 29414 89
all 29415
imp 29416 89
* 1 29413
+ 29418 2779
= 471 29419
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
imp 29417 29424
imp 29425 89
imp 22707 29426
imp 7649 29427
* 394 471
s 29429
= 393 29430
imp 29431 89
all 29432
imp 29433 89
* 1 29430
+ 29435 391
= 508 29436
imp 29437 89
all 29438
imp 29439 89
imp 29440 89
imp 29434 29441
imp 29442 89
imp 825 29443
imp 3170 29444
all 29445
spec 29446 5 4166
spec 29428 1 29447
= 2384 1032
imp 29449 89
all 29450
imp 29451 89
imp 3906 20208
imp 7835 29453
spec 20213 471 20214
spec 29454 472 29455
mp 512 29456 4166
spec 102 471 4166
mp 29452 29457 29458
mp 21546 29448 29459
mp 969 29460 4166
intro 29461
intro 29462
gen 29463
gen 29464
mp 29404 4166 29465
mp 29309 29466 4166
intro 29467
mp 29406 29411 29468
intro 29469
mp 29409 29410 29470
intro 29471
mp 29372 29373 29472
intro 29473
mp 11222 4166 29474
+ 517 1
* 1949 17
s 29477
= 29476 29478
imp 29479 89
all 29480
imp 29481 89
* 1 29478
+ 29483 516
= 112 29484
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
imp 29482 29489
imp 29490 89
= 253 29478
imp 29492 89
all 29493
imp 29494 89
+ 29483 127
= 112 29496
imp 29497 89
all 29498
imp 29499 89
imp 29500 89
imp 29495 29501
imp 29502 89
* 10821 112
s 29504
= 1056 29505
imp 29506 89
all 29507
imp 29508 89
* 1 29505
+ 29510 254
= 127 29511
imp 29512 89
all 29513
imp 29514 89
imp 29515 89
imp 29509 29516
imp 29517 89
= 7 29505
imp 29519 89
all 29520
imp 29521 89
+ 29510 5
= 127 29523
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
imp 29522 29528
imp 29529 89
imp 29530 13696
imp 29518 29531
* 3174 127
s 29533
= 169 29534
imp 29535 89
all 29536
imp 29537 89
* 1 29534
+ 29539 17
= 254 29540
imp 29541 89
all 29542
imp 29543 89
imp 29544 89
imp 29538 29545
imp 29546 89
= 7 29534
imp 29548 89
all 29549
imp 29550 89
+ 29539 5
= 254 29552
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
imp 29551 29557
imp 29558 89
imp 29559 104
imp 29547 29560
all 29561
imp 22707 104
imp 22695 29563
all 29564
all 29565
= 508 343
imp 29567 89
all 29568
imp 29569 89
imp 29570 89
imp 341 29571
imp 29572 89
= 508 355
imp 29574 89
all 29575
imp 29576 89
imp 29577 89
imp 354 29578
imp 29579 89
imp 29580 104
imp 29573 29581
all 29582
all 29583
all 29584
spec 368 17 4166
spec 29585 5 29586
spec 29566 252 29587
spec 29562 112 29588
spec 29532 263 29589
mp 29503 29590 4166
= 1056 255
imp 29592 89
all 29593
imp 29594 89
= 3072 472
imp 29596 89
all 29597
imp 29598 89
s 8984
= 7 29600
imp 29601 89
all 29602
imp 29603 89
* 1 29600
+ 29605 5
= 127 29606
imp 29607 89
all 29608
imp 29609 89
imp 29610 89
imp 29604 29611
imp 29612 89
+ 1131 1
= 29614 29505
imp 29615 89
all 29616
imp 29617 89
+ 29510 1130
= 127 29619
imp 29620 89
all 29621
imp 29622 89
imp 29623 89
imp 29618 29624
imp 29625 89
imp 29613 29626
imp 29599 29627
imp 21546 29401
all 29629
spec 29630 127 4166
spec 29628 1 29631
spec 92 252 4166
mp 29595 29632 29633
mp 29309 29634 4166
mp 29491 29591 29635
mp 29289 29475 29636
intro 29637
mp 29292 29326 29638
intro 29639
mp 29325 4166 29640
intro 29641
gen 29642
mp 29311 29318 29643
intro 29644
dne 29645
intro 29646
mp 495 4166 4166
intro 29648
intro 29649
mp 497 4166 29650
intro 29651
dne 29652
mp 495 29647 29653
intro 29654
mp 479 4166 4166
intro 29656
intro 29657
mp 497 4166 29658
intro 29659
dne 29660
mp 479 29655 29661
intro 29662
mp 498 4166 4166
intro 29664
intro 29665
mp 500 4166 29666
intro 29667
dne 29668
mp 498 29663 29669
intro 29670
mp 500 4166 22598
intro 29672
dne 29673
mp 386 29671 29674
intro 29675
mp 501 29676 4166
mp 29295 4166 29677
intro 29678
gen 29679
mp 503 4166 29680
intro 29681
dne 29682
mp 29288 4166 29683
intro 29684
gen 29685
mp 506 4166 29686
intro 29687
dne 29688
intro 29689
gen 29690
gen 29691
mp 553 29287 29692
intro 29693
imp 330 89
all 29695
+ 769 5
= 29697 17
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
imp 354 29702
imp 29703 89
imp 29704 89
all 29705
imp 29706 89
spec 458 6718 4166
spec 29707 17 29708
imp 362 89
all 29710
imp 29711 89
spec 29710 1 4166
= 29697 254
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
imp 354 29718
imp 29719 89
imp 29720 362
* 695 1
+ 29722 5
= 29723 471
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
imp 21769 29728
imp 29729 89
imp 29730 21778
all 29731
= 323 508
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
imp 312 29737
imp 29738 89
= 508 314
imp 29740 89
all 29741
imp 29742 89
imp 29743 89
imp 312 29744
imp 29745 89
imp 29739 29746
all 29747
all 29748
spec 463 112 4166
spec 29749 17 29750
spec 29732 5 29751
spec 29721 1 29752
mp 330 29753 4166
mp 321 29713 29754
intro 29755
mp 29712 4166 29756
intro 29757
gen 29758
mp 29696 29709 29759
intro 29760
dne 29761
gen 29762
gen 29763
gen 29764
mp 470 29694 29765
intro 29766
mp 312 4166 4166
intro 29768
intro 29769
mp 329 4166 29770
intro 29771
dne 29772
mp 312 4166 29773
mp 327 4166 4166
intro 29775
intro 29776
mp 329 4166 29777
intro 29778
dne 29779
spec 345 1 4166
+ 24071 17
= 29782 42
= 769 342
spec 66 308 4166
spec 29784 1 29785
refl 323
law 29787
subst 29783 322 313 29786 29788
= 1 29782
subst 29790 323 127 4166 29788
subst 8981 323 314 29789 29791
mp 315 29781 29792
intro 29793
mp 347 4166 29794
intro 29795
gen 29796
mp 326 29780 29797
intro 29798
dne 29799
mp 318 29774 29800
intro 29801
intro 29802
gen 29803
gen 29804
gen 29805
gen 29806
mp 464 29767 29807
intro 29808
= 293 168
imp 29810 89
all 29811
imp 29812 89
imp 29813 89
imp 292 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 457 29819
all 29820
= 7 168
imp 29822 89
all 29823
imp 29824 89
+ 543 5
= 29826 0
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
imp 29825 29831
imp 29832 89
imp 29833 89
all 29834
imp 29835 89
ind 457
+ 58 0
= 29838 0
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
imp 446 29843
imp 29844 89
spec 29834 0 4166
* 193 0
+ 29847 0
= 29848 0
spec 29840 0 4166
* 6 0
+ 29851 0
= 29852 1
mul0 193
law 29854
add0 29847
law 29856
subst 29853 29847 0 29855 29857
mp 29849 29850 29858
intro 29859
mp 29842 28493 29860
intro 29861
mp 29845 29846 29862
intro 29863
mp 29836 29837 29864
+ 263 5
= 29866 275
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
imp 8163 29871
imp 29872 89
imp 29873 89
all 29874
imp 29875 89
mp 451 4166 4166
intro 29877
intro 29878
mp 453 4166 29879
intro 29880
dne 29881
+ 17186 5
= 29883 252
imp 29884 89
all 29885
imp 29886 89
imp 29887 89
imp 26175 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
= 6 275
imp 29894 89
= 15941 252
imp 29896 89
all 29897
imp 29898 89
+ 263 168
= 29900 275
imp 29901 89
all 29902
imp 29903 89
imp 29904 89
imp 29899 29905
imp 29906 89
spec 29891 6 4166
imp 26981 89
imp 29909 16001
imp 20208 29910
spec 210 6 4166
spec 29911 275 29912
mp 23340 29913 4166
mp 29895 29914 4166
mp 29899 4166 29915
+ 280 6
= 29917 168
spec 29902 1 4166
+ 260 168
= 29920 1
s 293
+ 260 17
s 29923
= 29924 193
refl 29922
law 29926
subst 29925 293 17 4166 29927
addS 280 5
law 29929
subst 29921 29922 168 29928 29930
mp 29918 29919 29931
intro 29932
mp 29904 29916 29933
intro 29934
mp 29907 29908 29935
intro 29936
mp 29893 4166 29937
intro 29938
+ 263 0
= 29940 275
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
imp 21596 29945
imp 29946 89
spec 29891 0 4166
spec 446 112 4166
mp 21596 4166 29949
* 275 193
+ 29951 0
= 29952 168
spec 29942 193 4166
* 252 6
+ 29955 0
= 29956 1
+ 280 275
+ 260 252
= 29959 1
+ 64 1
+ 64 168
= 29961 29962
subst 28571 6 275 4166 28790
subst 11047 275 6 29964 11049
+ 58 6
refl 29966
law 29967
subst 29963 6 275 29965 29968
subst 29960 29917 168 29931 29969
mulS 275 1
law 29971
add0 29951
law 29973
subst 29957 29951 29958 29972 29974
subst 29957 29958 168 29970 29975
mp 29953 29954 29976
intro 29977
mp 29944 29950 29978
intro 29979
mp 29947 29948 29980
intro 29981
mp 29893 4166 29982
intro 29983
mp 29895 29939 29984
intro 29985
dne 29986
mp 29893 4166 29987
intro 29988
gen 29989
mp 450 29882 29990
intro 29991
dne 29992
intro 29993
mp 292 4166 4166
intro 29995
intro 29996
mp 453 4166 29997
intro 29998
dne 29999
mp 292 29994 30000
mp 29876 4166 30001
intro 30002
gen 30003
mp 456 4166 30004
intro 30005
dne 30006
intro 30007
gen 30008
mp 29821 29865 30009
gen 30010
mp 459 29809 30011
intro 30012
imp 97 446
spec 175 0 4166
spec 30014 1 30015
mp 97 30016 15287
gen 30017
mp 447 30013 30018
intro 30019
= 17 51
= 253 21977
imp 30022 89
all 30023
imp 30024 89
+ 21982 127
= 112 30026
imp 30027 89
all 30028
imp 30029 89
imp 30030 89
imp 30025 30031
imp 30032 89
imp 21990 3997
imp 30033 30034
= 169 21940
imp 30036 89
all 30037
imp 30038 89
+ 21945 17
= 127 30040
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
imp 30039 30045
imp 30046 89
= 7 21940
imp 30048 89
all 30049
imp 30050 89
+ 21945 5
= 127 30052
imp 30053 89
all 30054
imp 30055 89
imp 30056 89
imp 30051 30057
imp 30058 89
imp 30059 104
imp 30047 30060
all 30061
= 471 343
imp 30063 89
all 30064
imp 30065 89
imp 30066 89
imp 341 30067
imp 30068 89
= 471 355
imp 30070 89
all 30071
imp 30072 89
imp 30073 89
imp 354 30074
imp 30075 89
imp 30076 104
imp 30069 30077
all 30078
all 30079
all 30080
spec 368 5 4166
spec 30081 1 30082
spec 366 0 30083
spec 30062 17 30084
spec 30035 51 30085
mp 426 30086 4166
mp 386 30087 4166
intro 30088
mp 426 4166 4166
intro 30090
intro 30091
mp 428 4166 30092
intro 30093
dne 30094
mp 426 30089 30095
intro 30096
mp 413 4166 4166
intro 30098
intro 30099
mp 428 4166 30100
intro 30101
dne 30102
mp 413 30097 30103
intro 30104
mp 429 4166 4166
intro 30106
intro 30107
mp 431 4166 30108
intro 30109
dne 30110
mp 429 30105 30111
intro 30112
mp 431 4166 22598
intro 30114
dne 30115
mp 386 30113 30116
intro 30117
mp 432 30118 4166
mp 30021 4166 30119
intro 30120
gen 30121
mp 434 4166 30122
intro 30123
dne 30124
mp 13972 4166 30125
intro 30126
gen 30127
mp 437 4166 30128
intro 30129
dne 30130
intro 30131
gen 30132
mp 441 30020 30133
intro 30134
+ 769 17
= 30136 254
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
imp 341 30141
imp 30142 89
+ 24223 112
= 30144 471
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
imp 24052 30149
imp 30150 89
= 7 23427
imp 30152 89
all 30153
imp 30154 89
+ 24223 5
= 30156 471
imp 30157 89
all 30158
imp 30159 89
imp 30160 89
imp 30155 30161
imp 30162 89
imp 30163 7916
imp 30151 30164
+ 24235 17
= 30166 508
imp 30167 89
all 30168
imp 30169 89
imp 30170 89
imp 23466 30171
imp 30172 89
= 7 23462
imp 30174 89
all 30175
imp 30176 89
+ 24235 5
= 30178 508
imp 30179 89
all 30180
imp 30181 89
imp 30182 89
imp 30177 30183
imp 30184 89
imp 30185 104
imp 30173 30186
all 30187
= 281 912
imp 30189 89
all 30190
imp 30191 89
imp 30192 89
imp 279 30193
imp 30194 89
= 293 912
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
imp 292 30200
imp 30201 89
imp 30202 104
imp 30195 30203
all 30204
all 30205
spec 305 127 4166
spec 30206 307 30207
spec 30188 5 30208
spec 30165 1 30209
+ 23432 5
= 471 30211
imp 30212 89
all 30213
imp 30214 89
imp 30215 89
imp 30155 30216
imp 30217 89
imp 30218 30163
+ 24257 5
= 30220 508
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
imp 816 30225
imp 30226 89
imp 825 30227
all 30228
= 912 314
imp 30230 89
all 30231
imp 30232 89
imp 30233 89
imp 312 30234
imp 30235 89
= 323 912
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
imp 312 30241
imp 30242 89
imp 30236 30243
all 30244
all 30245
spec 334 127 4166
spec 30246 112 30247
spec 30229 17 30248
spec 30219 5 30249
mp 350 30250 4166
mp 30143 30210 30251
spec 30219 1 30249
mp 362 30253 4166
mp 29720 30252 30254
intro 30255
intro 30256
gen 30257
gen 30258
gen 30259
gen 30260
gen 30261
mp 369 30135 30262
intro 30263
mp 320 4166 29770
intro 30265
dne 30266
mp 312 4166 30267
spec 30138 1 4166
= 29782 1
subst 30270 314 127 23995 29789
mp 324 30269 30271
intro 30272
mp 30140 4166 30273
intro 30274
gen 30275
mp 317 23988 30276
intro 30277
dne 30278
mp 327 30268 30279
intro 30280
intro 30281
gen 30282
gen 30283
gen 30284
gen 30285
mp 335 30264 30286
intro 30287
imp 265 89
all 30289
= 261 29923
= 7349 8362
imp 30292 20943
spec 21406 17 21407
spec 30293 260 30294
+ 8982 127
= 30296 1
+ 17186 112
+ 8982 112
= 30298 30299
imp 641 7916
imp 121 30301
spec 214 5 4166
spec 30302 1 30303
= 414 255
imp 30305 89
all 30306
imp 30307 89
+ 516 112
= 30309 471
+ 17186 127
= 30311 471
imp 30312 204
imp 30310 30313
imp 15697 30314
+ 1130 127
= 30316 508
+ 18213 254
= 30318 508
imp 30319 204
imp 30317 30320
imp 15797 30321
all 30322
= 3072 1232
imp 30324 89
all 30325
imp 30326 89
+ 1636 254
= 30328 912
+ 17958 17
= 30330 912
imp 30331 204
imp 30329 30332
imp 30327 30333
all 30334
all 30335
+ 1233 112
= 30337 945
* 1232 1
+ 30339 17
= 30340 945
imp 30341 204
imp 30338 30342
imp 16437 30343
all 30344
all 30345
all 30346
= 261 1046
= 264 1046
imp 30349 204
imp 30348 30350
imp 259 30351
all 30352
all 30353
all 30354
all 30355
spec 273 254 4166
spec 30356 127 30357
spec 30347 17 30358
spec 30336 112 30359
spec 30323 1 30360
spec 30315 5 30361
mp 30308 30362 4166
mp 265 30363 4166
mp 262 30364 4166
mp 108 30304 30365
= 30296 471
= 30298 471
imp 30368 641
imp 30367 30369
imp 10831 30370
+ 1130 254
= 30372 508
+ 18213 127
= 30374 508
imp 30375 204
imp 30373 30376
imp 16242 30377
all 30378
+ 1636 471
= 30380 912
imp 30381 30332
imp 16335 30382
all 30383
all 30384
spec 30347 112 30358
spec 30385 17 30386
spec 30379 5 30387
spec 30371 1 30388
mp 259 30389 4166
mp 262 30390 4166
mp 265 30391 4166
mp 204 30366 30392
subst 4210 5 1 30393 4247
subst 13472 1 5 30394 13523
refl 29923
law 30396
subst 30300 5 1 30395 30397
= 1 30309
refl 264
law 30400
subst 30399 264 254 4166 30401
subst 21301 264 29923 30398 30402
subst 30297 254 29923 30403 4166
mp 30291 30295 30404
mp 13695 4166 30405
intro 30406
gen 30407
mp 30290 4166 30408
intro 30409
dne 30410
mp 37 4166 30411
intro 30412
gen 30413
mp 284 4166 30414
intro 30415
dne 30416
intro 30417
mp 297 4166 4166
intro 30419
intro 30420
mp 299 4166 30421
intro 30422
dne 30423
mp 297 30418 30424
intro 30425
mp 299 4166 29997
intro 30427
dne 30428
mp 292 30426 30429
intro 30430
mp 300 30431 4166
intro 30432
mp 285 4166 4166
intro 30434
intro 30435
mp 287 4166 30436
intro 30437
dne 30438
mp 285 30433 30439
intro 30440
mp 279 4166 4166
intro 30442
intro 30443
mp 287 4166 30444
intro 30445
dne 30446
mp 279 30441 30447
intro 30448
mp 288 30449 4166
intro 30450
intro 30451
gen 30452
gen 30453
gen 30454
gen 30455
mp 306 30288 30456
intro 30457
s 30296
+ 30459 1
= 30460 30296
imp 30461 89
all 30462
imp 30463 89
spec 181 261 4166
+ 30309 1
= 30466 30296
imp 30467 89
all 30468
imp 30469 89
= 30460 30309
imp 30471 89
all 30472
imp 30473 89
+ 8984 254
s 30475
+ 30476 1
+ 17768 127
= 30477 30478
imp 30479 89
all 30480
imp 30481 89
+ 30478 1
= 30483 5
imp 30484 89
all 30485
imp 30486 89
= 30477 5
imp 30488 89
all 30489
imp 30490 89
imp 30487 30491
imp 30482 30492
* 1032 127
+ 30494 471
s 30495
+ 30496 1
= 30497 17
imp 30498 89
all 30499
imp 30500 89
= 30497 5
imp 30502 89
all 30503
imp 30504 89
imp 108 30505
imp 30501 30506
all 30507
s 261
spec 125 30509 4166
spec 30508 264 30510
spec 30493 261 30511
+ 8982 255
+ 30513 1
= 30514 30309
imp 30515 89
all 30516
imp 30517 89
= 30460 30513
imp 30519 89
all 30520
imp 30521 89
+ 8984 472
= 30477 30523
imp 30524 89
all 30525
imp 30526 89
+ 30523 1
= 30528 5
imp 30529 89
all 30530
imp 30531 89
imp 30532 30491
imp 30527 30533
spec 30508 29959 30510
spec 30534 264 30535
+ 8982 252
+ 30537 1
= 30538 30513
imp 30539 89
all 30540
imp 30541 89
= 30460 30537
imp 30543 89
all 30544
imp 30545 89
+ 8984 255
= 30477 30547
imp 30548 89
all 30549
imp 30550 89
+ 30547 1
= 30552 5
imp 30553 89
all 30554
imp 30555 89
imp 30556 30491
imp 30551 30557
+ 260 275
spec 30508 30559 30510
spec 30558 29959 30560
= 30509 30559
= 30459 1
imp 30563 30491
spec 110 30509 4166
spec 30564 30559 30565
= 1 30537
addS 260 112
law 30568
refl 30559
law 30570
subst 30567 30559 30509 30569 30571
mp 30562 30566 30572
mp 30546 30561 30573
+ 8982 1
= 30575 8982
imp 30576 89
all 30577
imp 30578 89
+ 8984 1
= 30580 8984
imp 30581 89
all 30582
imp 30583 89
+ 8984 5
= 30552 30585
imp 30586 89
all 30587
imp 30588 89
imp 8702 30589
imp 30584 30590
+ 30494 1
= 30592 30494
imp 30593 89
all 30594
imp 30595 89
+ 30494 17
+ 30597 1
+ 30494 5
= 30598 30599
imp 30600 89
all 30601
imp 30602 89
imp 108 30603
imp 30596 30604
all 30605
+ 10111 1
= 30607 112
imp 30608 89
all 30609
imp 30610 89
+ 10111 17
+ 30612 1
= 30613 135
imp 30614 89
all 30615
imp 30616 89
imp 108 30617
imp 30611 30618
all 30619
all 30620
spec 144 260 4166
spec 30621 260 30622
spec 30606 275 30623
spec 30591 252 30624
spec 92 260 4166
mp 30579 30625 30626
mp 259 30627 4166
mp 30542 30574 30628
mp 30522 30536 30629
+ 516 1
= 30631 30309
imp 30632 89
all 30633
imp 30634 89
= 30514 516
imp 30636 89
all 30637
imp 30638 89
= 30528 17768
imp 30640 89
all 30641
imp 30642 89
+ 17768 1
= 30644 5
imp 30645 89
all 30646
imp 30647 89
imp 30648 30532
imp 30643 30649
+ 30494 1032
+ 30651 1
= 30652 17
imp 30653 89
all 30654
imp 30655 89
= 30652 5
imp 30657 89
all 30658
imp 30659 89
imp 108 30660
imp 30656 30661
all 30662
spec 125 29959 4166
spec 30663 263 30664
spec 30650 264 30665
* 255 168
+ 30667 1
= 30668 516
imp 30669 89
all 30670
imp 30671 89
= 30514 30667
imp 30673 89
all 30674
imp 30675 89
* 472 275
= 30528 30677
imp 30678 89
all 30679
imp 30680 89
+ 30677 1
= 30682 5
imp 30683 89
all 30684
imp 30685 89
imp 30686 30532
imp 30681 30687
spec 30663 29955 30664
spec 30688 263 30689
= 29959 29955
= 30513 1
imp 30692 30532
spec 110 29959 4166
spec 30693 29955 30694
= 1 30667
mulS 252 5
law 30697
refl 29955
law 30699
subst 30696 29955 29959 30698 30700
mp 30691 30695 30701
mp 30676 30690 30702
= 30682 1130
imp 30704 89
all 30705
imp 30706 89
imp 20208 30707
imp 29599 30708
= 1033 1032
imp 30710 89
all 30711
imp 30712 89
+ 11270 1
= 30714 1636
imp 30715 89
all 30716
imp 30717 89
imp 108 30718
imp 30713 30719
all 30720
* 1232 17
+ 30722 1
= 30723 148
imp 30724 89
all 30725
imp 30726 89
imp 108 30727
imp 7654 30728
all 30729
all 30730
spec 157 252 4166
spec 30731 252 30732
spec 30721 6 30733
spec 30709 1 30734
mp 29595 30735 29633
mp 186 30736 4166
mp 30672 30703 30737
mp 30639 30666 30738
= 264 264
spec 30633 17 4166
mp 30740 30741 30401
intro 30742
mp 30635 30739 30743
mp 30518 30630 30744
mp 30474 30512 30745
= 264 261
= 30309 1
imp 30748 30487
spec 110 264 4166
spec 30749 261 30750
= 1 30296
refl 261
law 30753
subst 30752 261 254 4166 30754
subst 30748 254 261 30755 4166
mp 30747 30751 30756
mp 30470 30746 30757
mp 30464 30465 30758
intro 30759
mp 186 30760 29078
intro 30761
dne 30762
intro 30763
intro 30764
intro 30765
gen 30766
gen 30767
gen 30768
gen 30769
gen 30770
gen 30771
mp 274 30458 30772
intro 30773
imp 13472 89
spec 209 5 26288
imp 649 641
spec 206 5 4166
spec 30777 1 30778
mp 200 30779 4166
mp 204 30776 30780
spec 28700 1 28701
subst 13472 1 5 4166 13523
mp 104 30782 30783
mp 108 4166 30784
intro 30785
mp 30775 30781 30786
intro 30787
gen 30788
gen 30789
mp 251 30774 30790
intro 30791
imp 8750 89
spec 8749 1 4166
intro 4166
mp 235 4166 30795
mp 117 4166 4166
intro 30797
dne 30798
intro 30799
mp 236 30796 30800
intro 30801
mp 239 30794 30802
intro 30803
mp 30793 4166 30804
intro 30805
gen 30806
mp 203 30780 30807
intro 30808
dne 30809
mp 242 4166 30810
intro 30811
= 6701 5
imp 204 30813
imp 108 1767
imp 30815 89
imp 30814 30816
imp 30817 89
spec 240 0 4166
= 6703 1
spec 214 1 4166
spec 213 5 30821
mp 204 30822 4166
mp 108 30823 4166
subst 30820 1 5 30824 6707
intro 30825
mp 30814 4166 30826
mp 30815 30827 20202
intro 30828
mp 30818 30819 30829
intro 30830
mp 242 4166 30831
intro 30832
mp 200 30812 30833
intro 30834
dne 30835
gen 30836
gen 30837
mp 244 30792 30838
intro 30839
imp 117 89
= 221 220
* 112 193
= 220 30843
imp 30844 16045
imp 1321 30845
= 30843 221
imp 30847 14979
imp 13962 30848
all 30849
spec 226 5 4166
spec 30850 17 30851
spec 30846 1 30852
imp 28528 686
spec 206 17 4166
spec 30854 5 30855
mp 30841 30856 4166
mp 234 30853 30857
* 112 6
= 1 30859
refl 220
law 30861
subst 30860 220 221 4166 30862
mp 30842 30858 30863
subst 4210 5 17 30864 4247
mp 37 4166 30865
intro 30866
= 30843 220
imp 30868 13695
imp 132 30869
* 127 193
= 30871 221
= 127 5
imp 30872 30873
imp 8759 30874
all 30875
spec 226 17 4166
spec 30876 5 30877
spec 30870 1 30878
mp 117 30879 4166
mp 222 30880 4166
mp 37 4166 30881
intro 30882
mp 30841 30867 30883
intro 30884
dne 30885
intro 30886
gen 30887
gen 30888
gen 30889
mp 230 30840 30890
intro 30891
= 28130 0
= 127 128
= 1 2667
refl 4204
law 30896
subst 30895 4204 112 4206 30897
subst 30894 0 1 15323 30898
subst 13696 113 17 4166 30899
intro 30900
= 29961 0
= 19198 0
imp 30903 191
spec 218 64 4166
spec 30904 1 30905
+ 6672 5
= 30907 1
= 1 28537
mulS 1 5
law 30910
refl 28130
law 30912
subst 30909 28130 29961 30911 30913
subst 30908 28130 0 4166 30914
mp 30902 30906 30915
mp 191 30901 30916
intro 30917
+ 30859 28130
+ 30859 0
= 30919 30920
+ 1 28537
= 30922 6701
= 28537 0
imp 30923 30924
+ 1 28542
= 30926 13
= 28542 5
imp 30927 30928
all 30929
spec 46 28130 4166
spec 30930 0 30931
spec 30925 30859 30932
* 127 168
+ 30934 28537
= 30935 1
* 113 6
* 10061 168
= 30938 1
* 17 6
* 112 168
= 30941 1
+ 30934 0
= 1 30943
add0 30859
law 30945
refl 30920
law 30947
subst 30944 30920 30859 30946 30948
= 1 30934
refl 30859
law 30951
subst 30950 30859 30940 4166 30952
subst 30942 30859 30920 30949 30953
= 30938 2780
refl 30937
law 30956
subst 30955 113 17 4166 30957
subst 30939 30940 30920 30954 30958
+ 9982 112
+ 64 30960
+ 1 30961
= 1 30938
* 8362 6663
+ 5 127
* 30965 8341
= 30966 1
+ 1 64
+ 30968 30960
+ 27215 1
+ 5 19198
= 30970 30971
spec 22 64 24582
spec 30972 30960 30973
* 1 6663
* 112 6663
+ 30975 30976
* 5 8341
* 127 8341
+ 30978 30979
= 30980 1
+ 30968 30976
+ 27215 30979
= 30983 30970
= 30979 1
+ 112 9982
spec 7350 9982 7351
+ 25360 148
* 127 51
+ 30989 146
= 30990 1
+ 112 148
+ 127 146
= 30993 128
refl 30992
law 30995
subst 30994 148 9982 11070 30996
= 30990 11074
spec 53 112 4166
refl 30988
law 31000
subst 30998 25360 112 30999 31001
subst 30991 30992 30986 30997 31002
* 127 442
+ 30989 9493
= 31004 31005
spec 27293 51 27294
spec 31006 5 31007
subst 30985 30988 30986 31003 31008
subst 30985 30986 30960 30987 31009
refl 30982
law 31011
subst 30984 30976 30960 31010 31012
+ 1 30979
= 30980 31014
= 30978 1
+ 52 64
+ 9507 6672
= 31018 6674
refl 31017
law 31020
subst 31019 52 1 9921 31021
spec 9927 5 9929
subst 31016 31017 30968 31022 31023
refl 30977
law 31025
subst 31015 30975 30968 31024 31026
subst 30981 30982 30969 31013 31027
* 30965 1
+ 59 9493
= 31029 31030
spec 79 112 24695
spec 31031 6663 31032
subst 30967 30977 30969 31028 31033
subst 30967 30969 30962 30974 31034
* 8362 6
* 30965 168
= 31037 31029
refl 31036
law 31039
subst 31038 6 6663 26995 31040
spec 7350 1 7351
subst 30955 113 8362 31042 30957
subst 30939 31036 30964 31041 31043
subst 30939 30964 30962 31035 31044
subst 30963 30937 30962 31045 30957
+ 30960 30968
+ 18505 127
+ 31048 27215
= 31049 1
+ 64 112
+ 1 31051
+ 9982 31052
+ 6672 127
+ 5 31054
+ 18505 31055
= 31056 1
+ 9982 31051
+ 1 31058
+ 18505 31054
+ 5 31060
= 31061 8
+ 18505 19198
+ 6672 26441
= 31063 31064
spec 27397 64 27398
spec 31065 112 31066
refl 31059
law 31068
subst 31062 31058 30961 31067 31069
spec 27397 1 27398
spec 26443 31051 31071
subst 31057 31059 30962 31070 31072
+ 112 30968
+ 9982 31074
+ 127 27215
+ 18505 31076
= 31077 26441
= 31076 1
+ 112 64
+ 1 31080
+ 127 6672
+ 5 31082
= 31083 8
spec 7350 64 7351
refl 31081
law 31086
subst 31084 31080 31051 31085 31087
spec 24989 64 24990
subst 31079 31081 31052 31088 31089
refl 31075
law 31091
subst 31078 31074 31052 31090 31092
+ 31048 1
+ 18505 128
= 31094 31095
+ 18470 5
+ 31097 1
= 31098 27393
all 31099
spec 23 9982 4166
spec 31100 112 31101
spec 31096 30968 31102
subst 31050 31075 31053 31093 31103
subst 31050 31053 30962 31073 31104
+ 30960 28130
+ 31048 28537
= 31107 31094
= 28537 1
= 28537 59
subst 31110 6 6663 26995 30913
subst 31109 30975 30968 31024 31111
refl 31106
law 31113
subst 31108 28130 30968 31112 31114
= 30935 30922
= 30934 1
= 30934 9493
subst 31118 6 6663 26995 30952
subst 31117 30976 30960 31010 31119
refl 30919
law 31121
subst 31116 30859 30960 31120 31122
subst 30936 31106 31047 31115 31123
subst 30936 31047 30962 31105 31124
subst 30936 30962 30937 31046 31125
subst 30936 30937 30920 30959 31126
mp 30921 30933 31127
mp 30893 30918 31128
mp 13695 4166 31129
intro 31130
gen 31131
mp 116 4166 31132
intro 31133
dne 31134
intro 31135
intro 31136
gen 31137
gen 31138
gen 31139
mp 227 30892 31140
intro 31141
+ 5 193
= 31143 0
= 193 0
imp 31144 31145
imp 217 31146
all 31147
= 6701 0
imp 31149 1767
ind 217
mp 31150 31151 20202
= 9 0
nz 8
law 31154
s 18
= 31156 1
+ 17 6
= 1 31158
addS 5 1
law 31160
refl 31143
law 31162
subst 31159 31143 9 31161 31163
subst 31157 31143 0 4166 31164
mp 31153 31155 31165
intro 31166
dne 31167
intro 31168
intro 31169
gen 31170
mp 31148 31152 31171
gen 31172
mp 219 31142 31173
intro 31174
spec 22293 1 22294
mp 108 31176 4166
mp 187 31177 4166
mp 186 20216 31178
mp 204 31179 4166
mp 16837 20204 31180
intro 31181
dne 31182
intro 31183
intro 31184
gen 31185
gen 31186
mp 215 31175 31187
intro 31188
spec 1313 1 4166
= 16111 1
= 1 133
refl 135
law 31193
subst 31192 135 17 4166 31194
subst 4526 17 135 31195 5474
= 16111 128
+ 51 8362
+ 112 193
+ 127 6
= 1 31200
= 31200 1
+ 112 442
+ 127 6663
= 31204 1
+ 51 113
+ 51 10061
= 31207 442
refl 31206
law 31209
subst 31208 113 8362 31042 31210
spec 8351 1 8357
subst 31205 31206 31198 31211 31212
= 31200 128
refl 31199
law 31215
subst 31214 193 442 6717 31216
subst 31202 31203 31198 31213 31217
subst 31201 31199 31198 31218 31216
+ 7347 1
+ 5420 5
= 31221 1
+ 5420 1
= 31223 8350
spec 12488 112 12489
spec 31224 1 31225
subst 31222 31206 31198 31211 31226
= 16111 13
refl 414
law 31229
subst 31228 275 7347 7366 31230
subst 31191 31220 31198 31227 31231
subst 31191 31198 31199 31219 31232
subst 31197 193 5 27685 31233
subst 31191 135 17 31196 31234
mp 1274 31190 31235
intro 31236
mp 1315 4166 31237
intro 31238
gen 31239
mp 196 15336 31240
intro 31241
dne 31242
mp 1277 4166 31243
intro 31244
= 112 113
subst 31246 0 1 15323 14202
subst 3997 25 5 4166 31247
mp 37 4166 31248
intro 31249
dne 31250
mp 1277 4166 31251
intro 31252
mp 192 31245 31253
intro 31254
dne 31255
mp 1277 4166 31256
intro 31257
gen 31258
mp 107 4166 31259
intro 31260
dne 31261
intro 31262
intro 31263
gen 31264
gen 31265
mp 211 31189 31266
intro 31267
imp 583 15950
all 31269
imp 206 31270
all 31271
imp 97 89
imp 31273 15257
all 31274
ind 206
mp 97 4166 15287
intro 31277
dne 31278
intro 31279
gen 31280
mp 31275 31276 31281
spec 175 1 4166
spec 174 17 31283
spec 30854 1 4166
= 253 6
imp 31286 89
all 31287
imp 31288 89
imp 858 31289
spec 175 17 4166
spec 31290 1 31291
mp 121 31292 4166
subst 16051 193 5 27685 31293
mp 1277 4166 31294
intro 31295
mp 649 31285 31296
mp 641 31284 31297
subst 28524 193 5 27685 31298
mp 15145 4166 31299
intro 31300
gen 31301
mp 196 15336 31302
intro 31303
dne 31304
mp 15950 4166 31305
intro 31306
spec 97 6 4166
subst 16006 0 1 15323 31308
mp 15950 4166 31309
intro 31310
mp 192 31307 31311
intro 31312
dne 31313
intro 31314
gen 31315
intro 31316
gen 31317
mp 31272 31282 31318
mp 207 31268 31319
intro 31320
imp 31145 89
= 6 193
imp 31323 89
all 31324
imp 31325 89
imp 31322 31326
imp 198 31327
all 31328
imp 1767 89
= 0 193
imp 31331 89
all 31332
imp 31333 89
imp 31330 31334
ind 198
mp 1767 4166 15290
intro 31337
dne 31338
intro 31339
mp 31335 31336 31340
= 193 193
spec 31324 1 4166
refl 193
law 31344
mp 31342 31343 31345
intro 31346
intro 31347
intro 31348
gen 31349
mp 31329 31341 31350
mp 199 31321 31351
intro 31352
spec 110 1 4166
spec 109 5 31354
subst 4210 5 1 4166 4247
mp 13472 31355 31356
mp 204 20217 31357
mp 16837 20204 31358
intro 31359
intro 31360
gen 31361
gen 31362
mp 190 31353 31363
intro 31364
nz 1
law 31366
= 31143 6703
+ 1 6
= 31369 6701
= 6 0
imp 31370 31371
+ 1 168
= 31373 13
= 168 5
imp 31374 31375
all 31376
spec 46 193 4166
spec 31377 0 31378
spec 31372 5 31379
= 31158 1
= 1 8368
refl 6703
law 31383
subst 31382 6703 5 17077 31384
subst 26966 5 6703 31385 4166
+ 17 6663
= 31387 1
+ 17 442
= 31389 26975
spec 24831 51 24832
spec 31390 1 31391
subst 31388 12486 26963 26973 31392
= 31158 25
subst 31394 193 442 6717 31163
subst 31381 25937 26963 31393 31395
subst 31381 26963 7 27000 31396
subst 31381 7 6703 31386 31397
mp 31368 31380 31398
mp 31145 31367 31399
mp 89 4166 31400
intro 31401
gen 31402
mp 179 4166 31403
intro 31404
dne 31405
intro 31406
gen 31407
mp 182 31365 31408
intro 31409
spec 28800 1 4166
+ 275 5
= 31412 193
subst 14986 25 5 4166 14994
subst 4210 5 25 31414 4247
= 31412 1
+ 51 42
s 25
s 135
= 1 31419
= 31419 1
+ 42 51
+ 5 112
+ 31423 51
= 31424 1
+ 1 8341
spec 25938 17 25940
+ 1 2905
+ 5 2791
= 31429 8
refl 31428
law 31431
subst 31430 2905 8341 8365 31432
+ 31423 1
= 31434 24829
spec 22 17 24582
spec 31435 51 31436
subst 31425 31428 31426 31433 31437
subst 31425 31426 31417 31427 31438
s 42
= 1 31424
+ 42 0
s 31442
+ 31423 0
s 31444
= 31445 193
add0 42
law 31447
refl 31443
law 31449
subst 31446 31442 42 31448 31450
addS 42 0
law 31452
subst 31425 31443 31440 31451 31453
refl 31422
law 31455
subst 31441 31422 31440 31454 31456
= 31419 193
spec 8363 1 8364
refl 31418
law 31460
subst 31458 25 42 31459 31461
subst 31421 31440 31422 31457 31462
subst 31421 31422 31417 31439 31463
subst 31420 31418 31417 31464 31461
+ 7347 5
= 31466 1
+ 51 135
= 31468 442
refl 26975
law 31470
subst 31469 25 42 31459 31471
= 31220 31206
spec 12488 17 12489
spec 31473 1 31474
subst 31467 26975 31417 31472 31475
= 31412 13
refl 169
law 31478
subst 31477 168 8341 8382 31479
subst 31416 26974 31417 31476 31480
subst 31416 31417 31418 31465 31481
subst 31413 25 5 31415 31482
mp 170 31411 31483
intro 31484
mp 28802 4166 31485
intro 31486
gen 31487
mp 107 4166 31488
intro 31489
dne 31490
intro 31491
gen 31492
gen 31493
mp 176 31410 31494
intro 31495
spec 130 1 4166
+ 113 5
= 31498 18
= 17910 113
= 10061 112
imp 31500 31501
= 22854 8
= 13573 5
imp 31503 31504
all 31505
spec 40 113 4166
spec 31506 17 31507
spec 31502 5 31508
+ 10061 17
= 31510 1
+ 1 31423
+ 133 5
= 1 31513
= 31513 1
+ 17 127
+ 31516 5
= 31517 1
+ 5 8362
spec 32 112 24847
+ 17 10061
= 31521 25
refl 24829
law 31523
subst 31522 113 8362 31042 31524
+ 31516 1
+ 17 128
= 31526 31527
spec 24541 112 24542
spec 31528 1 31529
subst 31518 24829 31519 31525 31530
subst 31518 31519 31512 31520 31531
= 31513 13
spec 7350 5 7351
refl 159
law 31535
subst 31533 135 31423 31534 31536
subst 31515 31434 31512 31532 31537
subst 31514 159 31512 31538 31536
+ 8362 5
+ 30965 17
= 31541 1
+ 1 135
+ 5 133
= 31544 8
refl 31543
law 31546
subst 31545 135 31423 31534 31547
+ 30965 1
= 31549 24988
spec 22 112 24582
spec 31550 5 31551
subst 31542 31543 31512 31548 31552
= 31510 42
refl 31498
law 31555
subst 31554 113 8362 31042 31556
subst 31511 31540 31512 31553 31557
subst 31511 31512 159 31539 31558
subst 31511 159 18 4166 31559
mp 31499 31509 31560
mp 114 31497 31561
intro 31562
mp 132 4166 31563
intro 31564
gen 31565
mp 162 4166 31566
intro 31567
dne 31568
intro 31569
gen 31570
gen 31571
gen 31572
mp 167 31496 31573
intro 31574
+ 4514 1
= 31576 146
imp 31577 89
all 31578
imp 31579 89
+ 4516 1
= 31581 4514
imp 31582 89
all 31583
imp 31584 89
+ 9982 9493
+ 4514 31586
= 31587 146
spec 31583 31586 4166
+ 18505 64
+ 4516 31590
= 31591 9459
= 1 8295
refl 774
law 31594
subst 31593 774 127 4166 31595
subst 21317 127 774 31596 21420
* 8295 5
+ 18505 31598
+ 4516 31599
* 8295 1
= 31600 31601
= 1 10061
refl 113
law 31604
subst 31603 113 17 4166 31605
subst 4526 17 113 31606 5474
= 31600 1
+ 9982 18470
+ 6310 31609
+ 64 31610
* 774 113
* 8295 10061
= 1 31613
= 31613 1
+ 5 254
* 31616 8362
+ 17 471
* 31618 30965
= 31619 1
+ 64 9982
+ 6310 18470
+ 31621 31622
+ 6672 18505
+ 6241 18483
+ 31624 31625
= 31626 1
+ 9982 31622
+ 64 31628
+ 18505 31625
+ 6672 31630
= 31631 19198
+ 18505 24513
+ 6241 26441
= 31633 31634
spec 27397 6310 27398
spec 31635 18470 31636
refl 31629
law 31638
subst 31632 31628 31610 31637 31639
+ 31624 1
= 31641 31064
spec 20041 9982 20042
spec 31642 31622 31643
subst 31627 31629 31611 31640 31644
* 5 8362
* 254 8362
+ 31646 31647
* 17 30965
* 471 30965
+ 31649 31650
= 31651 1
+ 31621 31647
+ 31624 31650
= 31654 31641
= 31650 1
+ 6300 4514
+ 6249 4516
= 31658 1
+ 6310 4514
+ 6241 4516
= 31661 24513
refl 31660
law 31663
subst 31662 4514 18470 18961 31664
+ 1 4516
= 31658 31666
refl 31657
law 31668
subst 31667 6300 6310 10038 31669
subst 31659 31660 31622 31665 31670
* 471 8
+ 6249 5665
= 31672 31673
spec 6478 1 6479
spec 31674 112 31675
subst 31656 31657 31622 31671 31676
refl 31653
law 31678
subst 31655 31647 31622 31677 31679
+ 1 31650
= 31651 31681
= 31649 1
+ 59 9982
+ 69 18505
= 31685 27237
refl 31684
law 31687
subst 31686 59 64 19208 31688
spec 72 112 19576
subst 31683 31684 31621 31689 31690
refl 31648
law 31692
subst 31682 31646 31621 31691 31693
subst 31652 31653 31623 31680 31694
* 31618 1
+ 70 5665
= 31696 31697
spec 19241 254 19242
spec 31698 8362 31699
subst 31620 31648 31623 31695 31700
subst 31620 31623 31611 31645 31701
* 31616 113
* 31618 10061
= 31704 31696
refl 31703
law 31706
subst 31705 113 8362 31042 31707
* 1 10061
= 31613 31709
spec 9934 5 9935
refl 31612
law 31712
subst 31710 774 31616 31711 31713
subst 31615 31703 31617 31708 31714
subst 31615 31617 31611 31702 31715
subst 31614 31612 31611 31716 31713
+ 6310 9982
+ 64 31718
+ 18470 31719
+ 6241 18505
+ 6672 31721
+ 18483 31722
= 31723 1
+ 18470 31718
+ 64 31725
+ 18483 31721
+ 6672 31727
= 31728 19198
= 31727 1
+ 18470 9982
+ 6310 31731
+ 18483 18505
+ 6241 31733
= 31734 24513
+ 18483 1
+ 1 18483
= 31736 31737
spec 15 18470 4166
spec 31738 9982 31739
refl 31732
law 31741
subst 31735 31731 31609 31740 31742
+ 18483 24513
+ 6241 31736
= 31744 31745
+ 6130 8
+ 6130 1
+ 5 31748
= 31747 31749
all 31750
spec 34 18470 4166
spec 31751 6310 31752
spec 31746 9982 31753
subst 31730 31732 31610 31743 31754
refl 31726
law 31756
subst 31729 31725 31610 31755 31757
+ 18483 19198
+ 6672 31736
= 31759 31760
spec 31751 64 31752
spec 31761 31718 31762
subst 31724 31726 31611 31758 31763
* 774 1
+ 9982 31765
+ 18470 31766
+ 18483 31599
= 31768 31736
= 31599 1
+ 64 6310
+ 9982 31771
+ 6672 6241
+ 18505 31773
= 31774 1
+ 9982 6310
+ 64 31776
+ 18505 6241
+ 6672 31778
= 31779 19198
spec 27238 6310 27239
refl 31777
law 31782
subst 31780 31776 31718 31781 31783
spec 31065 6310 31066
subst 31775 31777 31719 31784 31785
= 31599 26441
= 31598 1
* 31616 1
* 31618 5
= 31790 1
+ 59 6300
+ 69 6249
= 31793 1
+ 64 6300
+ 6672 6249
= 31796 19198
refl 31795
law 31798
subst 31797 6300 6310 10038 31799
= 31793 19590
refl 31792
law 31802
subst 31801 59 64 19208 31803
subst 31794 31795 31771 31800 31804
spec 31698 1 31699
subst 31791 31792 31771 31805 31806
= 31598 64
refl 31765
law 31809
subst 31808 774 31616 31711 31810
subst 31788 31789 31771 31807 31811
refl 31766
law 31813
subst 31787 31765 31771 31812 31814
subst 31770 31772 31719 31786 31815
refl 31767
law 31817
subst 31769 31766 31719 31816 31818
+ 1 31599
= 31600 31820
+ 4514 31766
refl 31822
law 31823
subst 31821 4514 18470 18961 31824
subst 31608 31767 31720 31819 31825
subst 31608 31720 31611 31764 31826
subst 31608 31611 31612 31717 31827
subst 31602 113 17 31607 31828
subst 31592 774 127 31597 31829
mp 31588 31589 31830
intro 31831
mp 31585 4166 31832
intro 31833
gen 31834
mp 116 4166 31835
intro 31836
dne 31837
mp 31580 4166 31838
intro 31839
gen 31840
mp 131 4166 31841
intro 31842
dne 31843
intro 31844
intro 31845
gen 31846
gen 31847
gen 31848
gen 31849
mp 158 31575 31850
intro 31851
+ 1187 1
= 31853 133
imp 31854 89
all 31855
imp 31856 89
+ 4518 1
= 31858 1187
imp 31859 89
all 31860
imp 31861 89
+ 1187 8
= 31863 133
spec 31860 8 4166
+ 4518 18
= 31866 8362
+ 8295 1
= 31866 31868
= 31866 1
+ 112 254
+ 5 31871
+ 1 31872
+ 774 113
+ 8295 10061
= 1 31875
= 31875 1
+ 31616 8362
+ 31618 30965
= 31879 1
+ 1 31871
+ 5 31881
spec 32 31871 24847
+ 254 8362
+ 5 31884
+ 471 30965
+ 17 31886
= 31887 25
= 31886 1
+ 1 1187
+ 5 4518
= 31891 8
spec 9934 112 9935
refl 31890
law 31894
subst 31892 1187 31871 31893 31895
spec 17594 1 17595
spec 5367 112 31897
subst 31889 31890 31881 31896 31898
refl 31885
law 31900
subst 31888 31884 31881 31899 31901
+ 31618 1
+ 17 1040
= 31903 31904
spec 24541 254 24542
spec 31905 8362 31906
subst 31880 31885 31882 31902 31907
subst 31880 31882 31873 31883 31908
+ 31616 113
+ 31618 10061
= 31911 31903
refl 31910
law 31913
subst 31912 113 8362 31042 31914
+ 1 10061
= 31875 31916
refl 31874
law 31918
subst 31917 774 31616 31711 31919
subst 31877 31910 31878 31915 31920
subst 31877 31878 31873 31909 31921
subst 31876 31874 31873 31922 31919
+ 31871 13
+ 5351 24591
= 31925 1
+ 1 31616
+ 112 31927
+ 5 31618
+ 127 31929
= 31930 1
+ 112 31616
+ 1 31932
+ 127 31618
+ 5 31934
= 31935 8
+ 127 25
= 31937 31527
spec 8355 5 8356
spec 31938 254 31939
refl 31933
law 31941
subst 31936 31932 31872 31940 31942
spec 24989 31616 24990
subst 31931 31933 31873 31943 31944
+ 254 13
+ 112 31946
+ 471 24591
+ 127 31948
= 31949 128
= 31948 1
+ 1 774
+ 5 8295
= 31953 8
refl 31952
law 31955
subst 31954 774 31616 31711 31956
spec 5367 5 31897
subst 31951 31952 31927 31957 31958
refl 31947
law 31960
subst 31950 31946 31927 31959 31961
+ 5351 1
+ 127 1040
= 31963 31964
+ 774 1
= 31966 8352
all 31967
spec 23 112 4166
spec 31968 254 31969
spec 31965 13 31970
subst 31926 31947 31928 31962 31971
subst 31926 31928 31873 31945 31972
+ 31871 8
+ 5351 18
= 31975 31963
refl 31974
law 31977
subst 31976 8 13 24789 31978
+ 1 18
= 31866 31980
refl 31863
law 31982
subst 31981 1187 31871 31893 31983
subst 31870 31974 31924 31979 31984
subst 31870 31924 31873 31973 31985
subst 31870 31873 31874 31923 31986
subst 31869 113 17 31607 31987
subst 31867 774 127 31597 31988
mp 31864 31865 31989
intro 31990
mp 31862 4166 31991
intro 31992
gen 31993
mp 116 4166 31994
intro 31995
dne 31996
mp 31857 4166 31997
intro 31998
gen 31999
mp 131 4166 32000
intro 32001
dne 32002
intro 32003
intro 32004
gen 32005
gen 32006
gen 32007
gen 32008
mp 145 31852 32009
intro 32010
= 17911 17
spec 2617 8 4166
+ 254 18
= 32014 1
= 32014 13
= 1 13573
subst 32017 10061 112 4166 22973
subst 5669 112 10061 32018 6121
+ 1 30965
+ 13573 5
= 1 32021
= 32021 1
+ 23141 5
= 32024 1
+ 5 7349
spec 32 127 24847
+ 17 774
= 32028 25
spec 5445 1 5446
refl 24988
law 32031
subst 32029 128 7349 32030 32032
+ 23141 1
+ 17 2476
= 32034 32035
spec 24541 127 24542
spec 32036 1 32037
subst 32025 24988 32026 32033 32038
subst 32025 32026 32020 32027 32039
= 32021 13
spec 5445 5 5446
refl 17910
law 32043
subst 32041 10061 30965 32042 32044
subst 32023 31549 32020 32040 32045
subst 32022 17910 32020 32046 32044
+ 127 13
+ 254 24591
= 32049 1
+ 5 13573
= 32051 8
refl 31916
law 32053
subst 32052 10061 30965 32042 32054
spec 5368 1 5369
spec 8354 5 32056
subst 32050 31916 32020 32055 32057
= 32014 2476
refl 17911
law 32060
subst 32059 8 13 24789 32061
subst 32015 32048 32020 32058 32062
subst 32015 32020 17910 32047 32063
subst 32016 10061 112 32019 32064
subst 32015 113 17 31607 32065
mp 32012 32013 32066
intro 32067
mp 2619 4166 32068
intro 32069
gen 32070
mp 116 4166 32071
intro 32072
dne 32073
mp 13962 4166 32074
intro 32075
gen 32076
mp 116 4166 32077
intro 32078
dne 32079
intro 32080
intro 32081
gen 32082
gen 32083
gen 32084
mp 126 32011 32085
intro 32086
spec 106 0 4166
= 8368 1
subst 32089 5 1 4166 17077
mp 30820 32088 32090
intro 32091
intro 32092
gen 32093
gen 32094
mp 111 32087 32095
intro 32096
= 6646 193
spec 100 51 4166
= 1 6
subst 32100 193 442 6717 31345
subst 6700 442 193 32101 6691
mp 32098 32099 32102
intro 32103
gen 32104
mp 103 32097 32105
intro 32106
spec 95 1 4166
spec 3 1 4166
mp 3 32108 32109
intro 32110
gen 32111
mp 98 32107 32112
intro 32113
= 6701 1
spec 90 0 4166
mp 32115 32116 6707
intro 32117
gen 32118
mp 93 32114 32119
intro 32120
* 69 193
* 17 221
= 32122 32123
imp 84 32124
all 32125
* 5 8409
= 1819 32127
ind 84
* 69 0
= 32130 1
* 5 0
* 17 0
= 32133 70
= 1 32132
refl 8409
law 32136
subst 32135 8409 0 8411 32137
refl 32132
law 32139
subst 32134 0 8409 32138 32140
= 1 32133
mul0 5
law 32143
subst 32142 32132 0 32144 32140
subst 11157 32132 32127 32141 32145
mul0 59
law 32147
subst 32131 0 32127 32146 32148
mp 32128 32129 32149
* 671 6
= 32151 1
+ 82 69
* 671 5
+ 32154 671
= 32155 1
+ 83 69
+ 27608 671
= 32158 1
+ 59 5
* 17 32160
+ 69 17
* 112 32162
= 32163 615
= 1 30940
mulS 5 1
law 32166
refl 221
law 32168
subst 32165 221 32160 32167 32169
refl 32161
law 32171
subst 32164 32160 221 32170 32172
= 1 32163
+ 69 1
* 112 32175
+ 27608 615
= 32176 32177
spec 9496 59 9497
spec 32178 5 32179
subst 32174 32161 32157 32180 32172
subst 32159 32161 32123 32173 32181
= 32155 26777
refl 32153
law 32184
subst 32183 82 83 4166 32185
subst 32156 32157 32123 32182 32186
mulS 69 1
law 32188
subst 32152 32153 32123 32187 32189
intro 32190
gen 32191
mp 32126 32150 32192
gen 32193
gen 32194
mp 87 32121 32195
intro 32196
* 2202 5
= 32198 1
* 1 18
* 5 2202
= 32201 1
+ 6564 64
+ 9982 6672
= 32204 1
+ 70 64
+ 148 6672
+ 148 1
= 32207 32208
spec 66 1 4166
spec 65 5 32210
refl 32206
law 32212
subst 32209 64 59 32211 32213
= 32204 6674
spec 65 17 32210
refl 32203
law 32217
subst 32215 6564 70 32216 32218
subst 32205 32206 77 32214 32219
* 5 113
+ 9982 59
= 32221 32222
spec 73 17 9928
spec 32223 5 32224
subst 32202 32203 77 32220 32225
* 1 2202
= 3307 32227
spec 66 18 4166
spec 32228 1 32229
subst 32199 32200 77 32226 32230
gen 32231
gen 32232
gen 32233
mp 81 32197 32234
intro 32235
* 17 31143
+ 69 220
= 32237 32238
imp 72 32239
all 32240
* 5 6701
+ 59 32132
= 32242 32243
ind 72
* 17 6703
= 32246 1
+ 59 0
+ 69 0
= 32249 32175
refl 32248
law 32251
subst 32250 0 32132 32145 32252
= 1 32249
add0 59
law 32255
subst 32254 32248 59 32256 32252
subst 3865 32248 32243 32253 32257
= 32246 70
refl 32242
law 32260
subst 32259 6701 1 6707 32261
subst 32247 59 32243 32258 32262
mp 32244 32245 32263
* 112 31158
= 32265 1
* 17 9
* 112 31156
= 32268 1
+ 68 17
* 112 18
+ 32271 112
= 32272 1
+ 71 17
+ 671 148
+ 32275 112
= 32276 1
+ 70 17
+ 69 32278
+ 148 112
+ 671 32280
+ 671 1
= 32281 32282
mulS 17 1
law 32284
subst 30860 220 32278 32285 30862
refl 32279
law 32287
subst 32283 32278 220 32286 32288
+ 32275 1
+ 671 32208
= 32290 32291
+ 14458 5
+ 32293 1
+ 14458 8
= 32294 32295
all 32296
spec 23 69 4166
spec 32297 70 32298
spec 32292 17 32299
subst 32277 32279 32238 32289 32300
= 32272 8362
refl 32270
law 32303
subst 32302 68 71 4166 32304
subst 32273 32274 32238 32301 32305
mulS 17 8
law 32307
subst 32269 32270 32238 32306 32308
= 32265 615
refl 32237
law 32311
subst 32310 31143 9 31161 32312
subst 32266 32267 32238 32309 32313
intro 32314
gen 32315
mp 32241 32264 32316
gen 32317
gen 32318
mp 75 32236 32319
intro 32320
= 221 6718
imp 65 32322
all 32323
= 8409 48
ind 65
= 32132 1
* 0 5
= 1 32328
refl 48
law 32330
subst 32329 48 0 7923 32331
subst 32327 0 48 32332 8411
mp 32325 32326 32333
= 30940 1
= 32162 1
= 1 6657
spec 62 1 4166
spec 61 5 32338
subst 32337 6718 6659 32339 6720
= 32162 42
refl 32160
law 32342
subst 32341 59 64 4166 32343
subst 32336 6659 6718 32340 32344
subst 32335 32160 6718 32345 32167
intro 32346
gen 32347
mp 32324 32334 32348
gen 32349
mp 67 32321 32350
intro 32351
* 6 193
+ 221 193
= 32353 32354
imp 61 32355
all 32356
+ 8409 0
= 29847 32358
ind 61
= 29851 1
+ 32132 0
= 1 32362
add0 8409
law 32364
refl 32358
law 32366
subst 32363 32358 8409 32365 32367
subst 11157 8409 32358 32368 32138
subst 32361 0 32358 32369 29855
mp 32359 32360 32370
* 168 6
= 32372 1
+ 391 168
= 32374 1
+ 60 6
+ 69 5
+ 32377 168
= 32378 1
+ 60 5
s 32380
+ 32377 17
s 32382
= 32383 1
+ 32160 1
s 32385
+ 32162 5
s 32387
= 32388 1
+ 32160 193
+ 32162 6
= 32391 31369
refl 32390
law 32393
subst 32392 32160 221 32170 32394
= 1 32391
addS 32160 1
law 32397
subst 32396 32390 32386 32398 32394
subst 32389 32390 32354 32395 32399
= 32383 193
+ 32377 1
+ 32175 5
= 32402 32403
+ 757 1
+ 32282 5
= 32405 32406
all 32407
spec 29 59 4166
spec 32408 1 32409
spec 32404 5 32410
refl 32381
law 32412
subst 32401 32380 32385 32411 32413
subst 32384 32386 32354 32400 32414
addS 60 5
law 32416
subst 32379 32381 32354 32415 32417
= 32374 31373
subst 32419 58 60 4166 29968
subst 32375 32376 32354 32418 32420
mulS 6 1
law 32422
subst 32373 29966 32354 32421 32423
intro 32424
gen 32425
mp 32357 32371 32426
gen 32427
mp 63 32352 32428
intro 32429
* 51 193
= 32431 193
imp 56 32432
all 32433
* 51 0
= 32435 0
ind 56
mul0 51
law 32438
mp 32436 32437 32439
* 51 6
= 32441 1
+ 55 51
+ 372 51
= 32444 1
+ 55 0
s 32446
+ 372 0
s 32448
= 32449 1
s 55
= 373 193
refl 32451
law 32453
subst 32452 55 1 4166 32454
= 32449 193
add0 55
law 32457
refl 32447
law 32459
subst 32456 32446 55 32458 32460
subst 32450 32451 193 32455 32461
addS 55 0
law 32463
subst 32445 32447 193 32462 32464
mulS 51 1
law 32466
subst 32442 32443 193 32465 32467
intro 32468
gen 32469
mp 32434 32440 32470
mp 57 32430 32471
intro 32472
= 9507 1
+ 8409 1
+ 32132 5
= 32476 1
= 32476 13
refl 32475
law 32479
subst 32478 8409 0 8411 32480
subst 32477 2 1 32109 32481
mulS 1 0
law 32483
subst 32474 32475 1 32482 32484
gen 32485
mp 54 32473 32486
intro 32487
* 0 193
= 32489 0
imp 49 32490
all 32491
* 0 0
= 32493 0
ind 49
mul0 0
law 32496
mp 32494 32495 32497
* 0 6
= 32499 1
+ 48 0
+ 32328 0
= 32502 1
add0 48
law 32504
subst 32503 48 0 4166 32505
mulS 0 1
law 32507
subst 32500 32501 0 32506 32508
intro 32509
gen 32510
mp 32492 32498 32511
mp 50 32488 32512
intro 32513
= 113 25
imp 32515 13695
= 128 8
imp 32517 30873
all 32518
spec 40 17 4166
spec 32519 5 32520
spec 32516 1 32521
= 31423 1
spec 14 5 6690
subst 32523 13 8 32524 4166
subst 8785 42 8 32525 31459
mp 36 32522 32526
intro 32527
gen 32528
gen 32529
gen 32530
mp 47 32514 32531
intro 32532
+ 17 193
= 32534 31143
imp 32535 37
imp 38 32536
all 32537
= 6703 6701
imp 32539 104
ind 38
subst 32089 6701 1 6707 4166
subst 7916 6703 1 32542 31385
intro 32543
mp 32540 32541 32544
= 31418 9
inj 25 8
law 32547
+ 112 6
= 32549 1
subst 32550 31143 9 31161 4166
= 1 32549
addS 17 1
law 32553
refl 32534
law 32555
subst 32552 32534 31418 32554 32556
subst 31421 32534 9 32551 32557
mp 32546 32548 32558
mp 36 4166 32559
intro 32560
intro 32561
gen 32562
mp 32538 32545 32563
gen 32564
gen 32565
mp 41 32533 32566
intro 32567
+ 112 18
= 32569 1
+ 2202 5
= 32571 1
+ 24591 1
+ 8337 1
= 32574 25235
spec 24541 17 24542
spec 32575 1 32576
= 32571 13
spec 8363 5 8364
refl 19
law 32580
subst 32578 18 24591 32579 32581
subst 32572 32573 31 32577 32582
= 1 32571
= 15041 25234
spec 17913 5 17914
spec 32585 1 32586
subst 32584 19 20 32587 32581
subst 32570 19 31 32583 32588
gen 32589
gen 32590
gen 32591
mp 35 32568 32592
intro 32593
+ 17 13
+ 135 17
= 1 32596
spec 17913 1 17914
spec 24540 5 32598
refl 26
law 32600
subst 32597 26 32595 32599 32601
= 32569 113
refl 20
law 32604
subst 32603 8 13 24789 32605
subst 32570 32595 26 32602 32606
subst 32572 20 26 32607 32587
gen 32608
gen 32609
gen 32610
mp 30 32594 32611
intro 32612
+ 18 193
+ 17 31143
= 32614 32615
imp 21 32616
all 32617
+ 8 0
+ 5 6701
= 32619 32620
ind 21
+ 18 0
= 32623 1
= 1 6703
refl 6701
law 32626
subst 32625 6701 1 6707 32627
subst 14977 1 6701 32628 16729
add0 8
law 32630
subst 32624 8 32620 32629 32631
mp 32621 32622 32632
+ 2202 6
= 32634 1
s 19
s 32571
= 32637 1
s 20
s 32569
= 32640 1
+ 17 9
+ 112 31156
= 32643 113
refl 32642
law 32645
subst 32644 9 31143 31164 32646
= 1 32643
addS 17 8
law 32649
subst 32648 32642 32639 32650 32646
subst 32641 32642 32615 32647 32651
= 32637 193
refl 32636
law 32654
subst 32653 19 20 4166 32655
subst 32638 32639 32615 32652 32656
addS 18 1
law 32658
subst 32635 32636 32615 32657 32659
intro 32660
gen 32661
mp 32618 32633 32662
gen 32663
gen 32664
mp 24 32613 32665
intro 32666
= 31143 26958
imp 14 32668
all 32669
= 6701 2
ind 14
= 1 20476
refl 2
law 32674
subst 32673 2 1 32109 32675
subst 30820 1 2 32676 6707
mp 32671 32672 32677
s 13
= 1 26961
spec 11 1 4166
spec 10 5 32681
subst 32680 26958 32679 32682 27006
= 31156 193
refl 9
law 32685
subst 32684 8 13 4166 32686
subst 31157 32679 26958 32683 32687
subst 31381 9 26958 32688 31161
intro 32689
gen 32690
mp 32670 32678 32691
gen 32692
mp 16 32667 32693
intro 32694
+ 6 193
s 31143
= 32696 32697
imp 10 32698
all 32699
+ 193 0
= 32701 6702
ind 10
+ 6 0
= 32704 1
subst 31323 1 6701 32628 31345
add0 193
law 32707
subst 32705 193 6702 32706 32708
mp 32702 32703 32709
+ 168 6
= 32711 1
s 7
s 26964
= 32714 1
s 9
s 31156
= 32717 193
refl 32716
law 32719
subst 32718 9 31143 31164 32720
= 32714 193
refl 32713
law 32723
subst 32722 7 9 4166 32724
subst 32715 32716 32697 32721 32725
addS 6 1
law 32727
subst 32712 32713 32697 32726 32728
intro 32729
gen 32730
mp 32700 32710 32731
gen 32732
mp 12 32695 32733
intro 32734
+ 0 193
= 32736 193
imp 3 32737
all 32738
+ 0 0
= 32740 0
ind 3
mp 32741 32742 16790
+ 0 6
= 32744 1
s 2
s 20476
= 32747 193
refl 32746
law 32749
subst 32748 2 1 4166 32750
addS 0 1
law 32752
subst 32745 32746 193 32751 32753
intro 32754
gen 32755
mp 32739 32743 32756
mp 4 32735 32757"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n6 : Nat, ((((n0 + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n0 + n1) + n3)) → False)) → False) → (((Nat.succ 0) + n8) = ((n0 + n1) + n3))) → ((((∀ n9 : Nat, (((((n0 + n1) + n3) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + n3)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n3)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n3)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (n1 + n3))) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + (n1 + n3)))) → ((((∀ n9 : Nat, ((((n0 + (n1 + n3)) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n1 + n3)) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, ((((n1 + n3) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((n1 + n3) + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n3)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n3)) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = n5)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n6 : Nat, (((n0 + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) ∧ (n2 = (n3 * n4)))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n0 + n1) + n3))) → (((Nat.succ 0) + n8) = ((n0 + n1) + n3))) ∧ ((∃ n9 : Nat, ((((n0 + n1) + n3) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + n3))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n3)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n3)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (n1 + n3)))) → (((Nat.succ 0) + n8) = (n0 + (n1 + n3)))) ∧ ((∃ n9 : Nat, (((n0 + (n1 + n3)) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n1 + n3))) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((n1 + n3) + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((n1 + n3) + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n3))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n3)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n3)) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → ((n2 * n4) = n5)))))))))) :=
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
