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
v n10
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
v n8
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
v n7
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
v n6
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
v n9
= 24 137
imp 138 9
all 139
imp 140 9
imp 141 68
all 142
all 143
v n5
s 145
+ 146 3
s 104
* 148 5
s 149
= 147 150
imp 151 9
all 152
imp 153 9
* 3 150
+ 155 145
= 13 156
imp 157 9
all 158
imp 159 9
imp 160 9
imp 154 161
imp 162 9
imp 163 9
imp 144 164
imp 165 9
imp 166 9
imp 22 167
imp 168 9
imp 169 9
all 170
imp 171 9
imp 172 9
all 173
imp 174 9
v n15
= 24 176
imp 177 9
all 178
imp 179 9
imp 180 68
all 181
all 182
v n13
s 184
* 185 5
s 186
= 73 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 183 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
= 24 74
imp 213 9
all 214
imp 215 9
imp 216 68
all 217
all 218
s 32
+ 220 3
s 110
* 222 5
s 223
= 221 224
imp 225 9
all 226
imp 227 9
* 3 224
+ 229 32
= 13 230
imp 231 9
all 232
imp 233 9
imp 234 9
imp 228 235
imp 236 9
imp 237 9
imp 219 238
imp 239 9
imp 240 9
imp 22 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 246 9
all 247
imp 248 9
* 5 3
* 250 145
= 251 13
imp 252 9
imp 249 253
imp 254 9
imp 255 9
imp 212 256
imp 257 9
imp 258 9
imp 175 259
imp 260 9
imp 261 9
imp 136 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 134 276
imp 277 9
imp 129 278
imp 279 9
imp 280 9
imp 123 281
imp 282 9
imp 283 9
all 284
imp 285 9
= 39 250
imp 287 9
imp 286 288
imp 289 9
imp 290 9
imp 102 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 73 224
imp 300 9
all 301
imp 302 9
+ 229 39
= 13 304
imp 305 9
all 306
imp 307 9
imp 308 9
imp 303 309
imp 310 9
imp 311 9
imp 219 312
imp 313 9
imp 314 9
imp 22 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
+ 110 145
= 103 324
imp 325 9
all 326
imp 327 9
+ 145 39
= 103 329
imp 328 330
+ 324 3
= 332 1
imp 333 9
all 334
imp 335 9
imp 336 119
imp 337 9
imp 331 338
imp 339 9
= 31 145
imp 341 9
all 342
imp 343 9
imp 344 128
+ 145 3
= 346 5
imp 347 9
all 348
imp 349 9
+ 74 32
= 351 39
= 24 184
imp 353 9
all 354
imp 355 9
imp 356 68
all 357
all 358
v n11
s 360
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
imp 359 377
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
imp 388 256
imp 389 9
imp 390 9
imp 175 391
imp 392 9
imp 393 9
imp 352 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
imp 350 408
imp 409 9
imp 345 410
imp 411 9
imp 412 9
imp 340 413
imp 414 9
imp 415 9
all 416
imp 417 9
= 13 250
imp 418 419
imp 323 420
imp 299 421
all 422
all 423
all 424
all 425
all 426"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 372 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 372 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 372 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 400 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 18 112
imp 1311 1434
imp 132 1306
imp 1436 89
imp 1435 1437
imp 1438 89
imp 1311 680
imp 132 191
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 104
imp 1439 1445
all 1446
all 1447
all 1448
all 1449
+ 240 127
= 428 1451
imp 1452 89
all 1453
imp 1454 89
+ 127 112
= 428 1456
imp 1455 1457
+ 1451 1
= 1459 51
imp 1460 89
all 1461
imp 1462 89
imp 1463 191
imp 1464 89
imp 1458 1465
imp 1466 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
= 17 0
imp 1471 1472
+ 494 112
= 1474 127
= 169 935
imp 1476 89
all 1477
imp 1478 89
imp 1479 396
all 1480
all 1481
* 1022 5
s 1483
= 1046 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 240
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 372 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 239 1323
imp 1510 89
all 1511
imp 1512 89
+ 1328 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1320 1522
imp 1523 89
imp 1524 89
imp 372 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
* 59 457
= 1534 17
imp 1535 89
imp 1146 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1509 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 848 1559
imp 1560 89
imp 1473 1561
imp 1562 89
imp 1563 89
imp 1467 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1457 89
all 1570
imp 1571 89
+ 112 17
= 428 1573
imp 1572 1574
+ 1456 1
= 1576 51
imp 1577 89
all 1578
imp 1579 89
imp 1580 191
imp 1581 89
imp 1575 1582
imp 1583 89
imp 727 1306
= 1312 127
imp 1509 1381
imp 1587 89
imp 1588 89
imp 1586 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 121 1603
imp 1604 89
imp 1585 1605
imp 1606 89
imp 1584 1607
imp 1569 1608
all 1609
all 1610
all 1611
all 1612
imp 1471 1306
imp 1533 1378
imp 1615 89
imp 1616 89
imp 1509 1617
imp 1618 89
imp 1619 89
imp 1475 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 848 1634
imp 1635 89
imp 1614 1636
imp 1637 89
imp 1638 89
imp 1467 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 104
imp 1569 1645
all 1646
all 1647
all 1648
all 1649
+ 902 494
= 428 1651
imp 1652 89
all 1653
imp 1654 89
+ 494 457
= 428 1656
imp 1655 1657
+ 1651 1
= 1659 51
imp 1660 89
all 1661
imp 1662 89
imp 1663 191
imp 1664 89
imp 1658 1665
imp 1666 89
= 7 494
imp 1668 89
all 1669
imp 1670 89
imp 1671 1306
+ 494 1
= 1673 5
imp 1674 89
all 1675
imp 1676 89
+ 1036 112
= 1678 127
= 239 1050
imp 1680 89
all 1681
imp 1682 89
+ 1055 127
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 1045 1692
imp 1693 89
imp 1694 89
imp 372 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 1378
imp 1704 89
imp 1705 89
imp 1509 1706
imp 1707 89
imp 1708 89
imp 1679 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1677 1723
imp 1724 89
imp 1672 1725
imp 1726 89
imp 1727 89
imp 1667 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 127 59
imp 1734 89
imp 1733 1735
imp 1736 89
imp 1737 89
imp 1249 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
hyp
= 112 69
= 127 657
= 240 1
* 127 112
= 64 1750
= 1 17
+ 458 1
= 1753 1224
imp 1754 89
all 1755
imp 1756 89
+ 1229 457
= 17 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 1765 89
imp 1221 1766
imp 1767 89
imp 1768 89
imp 372 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 400 1189
imp 1778 89
all 1779
imp 1780 89
+ 1194 112
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1186 1790
imp 1791 89
imp 1792 89
imp 372 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
= 17 1
imp 1801 1802
imp 1214 1803
= 400 1323
imp 1805 89
all 1806
imp 1807 89
+ 1328 112
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 1320 1817
imp 1818 89
imp 1819 89
imp 372 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 104
imp 1533 1829
all 1830
spec 567 240 1746
spec 1831 5 1832
spec 1804 112 1833
mp 1249 1834 1746
mp 1777 1835 1746
refl 5
law 1837
subst 1752 5 112 1836 1838
* 127 1
= 1840 1750
= 1 5
= 112 0
imp 1671 1843
* 59 494
= 1845 17
imp 1846 89
imp 1146 1847
imp 1848 89
imp 1849 89
imp 1703 1850
imp 1851 89
imp 1852 89
imp 1509 1853
imp 1854 89
imp 1855 89
imp 1679 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1677 1870
imp 1871 89
imp 1844 1872
imp 1873 89
imp 1874 89
imp 1667 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
+ 935 902
= 428 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 1652
+ 1881 1
= 1887 51
imp 1888 89
all 1889
imp 1890 89
imp 1891 191
imp 1892 89
imp 1886 1893
imp 1894 89
= 7 902
imp 1896 89
all 1897
imp 1898 89
imp 1899 1472
+ 902 1
= 1901 5
imp 1902 89
all 1903
imp 1904 89
+ 1179 112
= 1906 127
v n16
= 169 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 396
all 1913
all 1914
s 1076
* 1916 5
s 1917
= 239 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 127
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1915 1932
imp 1933 89
imp 1934 89
imp 372 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 1539
imp 1944 89
imp 1945 89
imp 1509 1946
imp 1947 89
imp 1948 89
imp 1907 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1905 1963
imp 1964 89
imp 1900 1965
imp 1966 89
imp 1967 89
imp 1895 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1899 1306
imp 1943 1378
imp 1975 89
imp 1976 89
imp 1509 1977
imp 1978 89
imp 1979 89
imp 1907 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1905 1994
imp 1995 89
imp 1974 1996
imp 1997 89
imp 1998 89
imp 1895 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 104
imp 1973 2005
+ 1036 935
= 428 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 1882
+ 2007 1
= 2013 51
imp 2014 89
all 2015
imp 2016 89
imp 2017 191
imp 2018 89
imp 2012 2019
imp 2020 89
= 7 935
imp 2022 89
all 2023
imp 2024 89
imp 2025 1472
+ 935 1
= 2027 5
imp 2028 89
all 2029
imp 2030 89
+ 1084 112
= 2032 127
v n17
= 169 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 396
all 2039
all 2040
s 1038
* 2042 5
s 2043
= 239 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 127
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
imp 2057 89
imp 2041 2058
imp 2059 89
imp 2060 89
imp 372 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 1539
imp 2070 89
imp 2071 89
imp 1509 2072
imp 2073 89
imp 2074 89
imp 2033 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2031 2089
imp 2090 89
imp 2026 2091
imp 2092 89
imp 2093 89
imp 2021 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2025 1306
imp 2069 1378
imp 2101 89
imp 2102 89
imp 1509 2103
imp 2104 89
imp 2105 89
imp 2033 2106
imp 2107 89
imp 2108 89
all 2109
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
imp 2031 2120
imp 2121 89
imp 2100 2122
imp 2123 89
imp 2124 89
imp 2021 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 104
imp 2099 2131
all 2132
+ 1179 127
= 428 2134
imp 2135 89
all 2136
imp 2137 89
= 428 1678
imp 2138 2139
+ 2134 1
= 2141 51
imp 2142 89
all 2143
imp 2144 89
imp 2145 191
imp 2146 89
imp 2140 2147
imp 2148 89
imp 2149 1564
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2149 1639
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 104
imp 2154 2160
all 2161
all 2162
spec 1649 457 1746
spec 2163 240 2164
spec 2133 1 2165
spec 2006 17 2166
mp 1733 2167 1746
mp 1880 2168 1746
refl 1
law 2170
subst 1842 1 17 2169 2171
refl 657
law 2173
subst 1841 17 1 2172 2174
subst 1751 112 5 1839 2175
subst 1749 59 657 2176 1746
intro 2177
mp 1734 1746 1746
intro 2179
intro 2180
mp 1736 1746 2181
intro 2182
dne 2183
mp 1734 2178 2184
intro 2185
mp 1733 1746 1746
intro 2187
intro 2188
mp 1736 1746 2189
intro 2190
dne 2191
mp 1733 2186 2192
intro 2193
mp 1737 1746 1746
intro 2195
intro 2196
mp 1739 1746 2197
intro 2198
dne 2199
mp 1737 2194 2200
intro 2201
mp 1249 1746 1746
intro 2203
intro 2204
mp 1739 1746 2205
intro 2206
dne 2207
mp 1249 2202 2208
intro 2209
mp 1740 2210 1746
mp 1748 1746 2211
intro 2212
gen 2213
mp 1742 1746 2214
intro 2215
dne 2216
mp 1747 1746 2217
intro 2218
gen 2219
mp 1745 1746 2220
intro 2221
dne 2222
intro 2223
intro 2224
intro 2225
gen 2226
gen 2227
gen 2228
gen 2229
gen 2230
intro 2231
imp 800 1843
+ 240 1
= 2234 17
imp 2235 89
all 2236
imp 2237 89
+ 902 112
= 2239 240
= 1046 1224
imp 2241 89
all 2242
imp 2243 89
+ 1229 240
= 17 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 2252 89
imp 1221 2253
imp 2254 89
imp 2255 89
imp 372 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
= 169 1047
imp 2265 89
all 2266
imp 2267 89
imp 2268 396
all 2269
all 2270
s 1179
* 2272 5
s 2273
= 239 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 127
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
imp 2287 89
imp 2271 2288
imp 2289 89
imp 2290 89
imp 372 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 1850
imp 2300 89
imp 2301 89
imp 2264 2302
imp 2303 89
imp 2304 89
imp 2240 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2238 2319
imp 2320 89
imp 2233 2321
imp 2322 89
imp 800 191
imp 2299 1272
imp 2325 89
imp 2326 89
imp 2264 2327
imp 2328 89
imp 2329 89
imp 2240 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2238 2344
imp 2345 89
imp 2324 2346
imp 2347 89
= 112 1
imp 2348 2349
imp 2323 2350
= 400 457
imp 2352 89
all 2353
imp 2354 89
imp 2355 1306
= 1030 112
imp 2357 89
all 2358
imp 2359 89
= 1035 457
imp 1112 1378
imp 2362 89
imp 2363 89
imp 1214 2364
imp 2365 89
imp 2366 89
imp 2361 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2360 2381
imp 2382 89
imp 2356 2383
imp 2384 89
imp 2355 191
imp 1112 1272
imp 2387 89
imp 2388 89
imp 1214 2389
imp 2390 89
imp 2391 89
imp 2361 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2360 2406
imp 2407 89
imp 2386 2408
imp 2409 89
imp 2410 104
imp 2385 2411
all 2412
spec 1432 1 1746
spec 1431 112 2414
spec 2413 17 2415
spec 2351 5 2416
mp 1563 2417 1746
+ 457 240
= 428 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 1452
+ 2419 1
= 2425 51
imp 2426 89
all 2427
imp 2428 89
imp 2429 191
imp 2430 89
imp 2424 2431
imp 2432 89
= 7 240
imp 2434 89
all 2435
imp 2436 89
imp 2437 1472
= 2234 5
imp 2439 89
all 2440
imp 2441 89
= 2239 127
imp 2299 1539
imp 2444 89
imp 2445 89
imp 1509 2446
imp 2447 89
imp 2448 89
imp 2443 2449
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
imp 2460 89
all 2461
imp 2462 89
imp 2442 2463
imp 2464 89
imp 2438 2465
imp 2466 89
imp 2467 89
imp 2433 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1657 89
all 2474
imp 2475 89
imp 2476 2420
+ 1656 1
= 2478 51
imp 2479 89
all 2480
imp 2481 89
imp 2482 191
imp 2483 89
imp 2477 2484
imp 2485 89
= 7 457
imp 2487 89
all 2488
imp 2489 89
imp 2490 1843
= 1030 5
imp 2492 89
all 2493
imp 2494 89
= 1035 127
imp 1112 1850
imp 2497 89
imp 2498 89
imp 1509 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2495 2516
imp 2517 89
imp 2491 2518
imp 2519 89
imp 2520 89
imp 2486 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2433 2467
imp 2526 2527
imp 1671 1472
imp 1703 1539
imp 2530 89
imp 2531 89
imp 1509 2532
imp 2533 89
imp 2534 89
imp 1679 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1677 2549
imp 2550 89
imp 2529 2551
imp 2552 89
imp 2553 89
imp 1667 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2490 1306
imp 1509 2364
imp 2561 89
imp 2562 89
imp 2496 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2495 2577
imp 2578 89
imp 2560 2579
imp 2580 89
imp 2486 2581
imp 2559 2582
all 2583
+ 935 127
= 428 2585
imp 2586 89
all 2587
imp 2588 89
= 428 2239
imp 2589 2590
+ 2585 1
= 2592 51
imp 2593 89
all 2594
imp 2595 89
imp 2596 191
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 1564
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2590 89
all 2606
imp 2607 89
+ 494 17
= 428 2609
imp 2608 2610
+ 2239 1
= 2612 51
imp 2613 89
all 2614
imp 2615 89
imp 2616 191
imp 2617 89
imp 2611 2618
imp 2619 89
imp 2620 1607
imp 2605 2621
all 2622
all 2623
spec 1612 127 1746
spec 2624 112 2625
spec 2584 5 2626
spec 2528 1 2627
mp 2473 2628 1746
mp 1467 2629 1746
mp 1638 2418 2630
intro 2631
mp 1563 1746 1746
intro 2633
intro 2634
mp 1565 1746 2635
intro 2636
dne 2637
mp 1563 2632 2638
intro 2639
mp 1467 1746 1746
intro 2641
intro 2642
mp 1565 1746 2643
intro 2644
dne 2645
mp 1467 2640 2646
intro 2647
mp 1566 2648 1746
mp 37 1746 2649
intro 2650
gen 2651
mp 1568 1746 2652
intro 2653
dne 2654
intro 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
mp 1650 2232 2661
intro 2662
= 169 127
imp 2664 89
all 2665
imp 2666 89
imp 2667 1472
= 128 17
imp 2669 89
all 2670
imp 2671 89
= 1474 240
imp 2264 1542
imp 2674 89
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2672 2690
imp 2691 89
imp 2668 2692
imp 2693 89
imp 2437 1843
imp 1509 2302
imp 2696 89
imp 2697 89
imp 2443 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2442 2712
imp 2713 89
imp 2695 2714
imp 2715 89
+ 51 5
= 2717 1456
imp 1455 2718
imp 1463 1306
imp 2720 89
imp 2719 2721
imp 2722 89
= 2717 1451
imp 2423 2724
imp 2429 1306
imp 2726 89
imp 2725 2727
imp 2728 89
imp 2433 104
imp 2729 2730
= 2717 2419
imp 2476 2732
imp 2482 1306
imp 2734 89
imp 2733 2735
imp 2736 89
imp 2486 104
imp 2737 2738
all 2739
= 113 1651
imp 2741 89
all 2742
imp 2743 89
= 18 1656
imp 2744 2745
= 1659 112
imp 2747 89
all 2748
imp 2749 89
imp 2750 1306
imp 2751 89
imp 2746 2752
imp 2753 89
= 25 1656
imp 2744 2755
imp 2750 191
imp 2757 89
imp 2756 2758
imp 2759 89
imp 2760 104
imp 2754 2761
all 2762
all 2763
spec 1449 1456 1746
spec 2764 51 2765
spec 2740 1 2766
spec 2731 5 2767
mp 1467 2768 1746
mp 2723 2769 1746
subst 2716 1 5 2770 1746
intro 2771
mp 1563 2772 2638
intro 2773
mp 1467 2774 2646
intro 2775
mp 1566 2776 1746
mp 2694 1746 2777
intro 2778
gen 2779
mp 1568 1746 2780
intro 2781
dne 2782
intro 2783
intro 2784
gen 2785
gen 2786
gen 2787
gen 2788
mp 1613 2663 2789
intro 2790
imp 132 89
= 18 25
+ 1 112
= 2794 13
= 112 5
imp 2795 2796
all 2797
spec 46 5 1746
spec 2798 1 2799
spec 44 17 2800
= 1573 1
= 1 135
mp 1440 1746 1746
intro 2804
intro 2805
mp 1443 1746 2806
intro 2807
dne 2808
imp 2442 89
= 8 240
imp 2811 89
all 2812
imp 2813 89
imp 2810 2814
spec 206 112 1746
spec 2815 17 2816
mp 2792 2817 1746
mp 1311 2809 2818
refl 25
law 2820
subst 2803 25 112 2819 2821
mp 1435 1746 1746
intro 2823
intro 2824
mp 1438 1746 2825
intro 2826
dne 2827
mp 1311 2828 2818
subst 2802 112 25 2822 2829
mp 2793 2801 2830
mp 104 1746 2831
intro 2832
mp 1441 1746 1746
intro 2834
intro 2835
mp 1443 1746 2836
intro 2837
dne 2838
mp 132 2839 1746
subst 1842 1 0 2840 2171
mp 1436 1746 1746
intro 2842
intro 2843
mp 1438 1746 2844
intro 2845
dne 2846
mp 132 2847 1746
subst 1802 0 1 2841 2848
mp 104 1746 2849
intro 2850
mp 2792 2833 2851
intro 2852
dne 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
gen 2859
mp 1450 2791 2860
intro 2861
imp 1305 89
= 1046 5
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2868 2814
spec 571 112 1746
spec 2869 17 2870
mp 2863 2871 1746
= 400 1224
imp 2873 89
all 2874
imp 2875 89
+ 1229 112
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1221 2885
imp 2886 89
imp 2887 89
imp 372 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
spec 1017 127 1746
= 112 17
= 127 112
imp 1146 89
all 2902
spec 1017 17 1746
= 240 127
= 69 193
imp 2906 89
all 2907
= 59 0
imp 2909 89
spec 198 59 1746
= 0 59
= 0 1
imp 2913 89
imp 592 2914
spec 189 0 1746
spec 2915 59 2916
= 428 148
imp 2918 89
all 2919
imp 2920 89
imp 592 2921
imp 782 2922
spec 599 5 1746
spec 2923 1 2924
imp 1828 592
spec 1020 457 1746
spec 2926 5 2927
mp 1372 2928 1746
mp 588 2925 2929
= 400 1484
imp 2931 89
all 2932
imp 2933 89
+ 1489 112
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2942 89
imp 1482 2943
imp 2944 89
imp 2945 89
imp 372 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 592
spec 1020 112 1746
spec 2955 1 2956
mp 1146 2957 1746
mp 592 2930 2958
mp 596 2917 2959
= 1 69
refl 59
law 2962
subst 2961 59 0 1746 2963
mp 2912 2960 2964
intro 2965
mp 2910 2911 2966
= 457 240
* 457 193
* 240 193
= 2969 2970
* 494 193
= 2972 2969
= 494 457
imp 2973 2974
* 902 193
= 2976 221
= 902 5
imp 2977 2978
all 2979
spec 229 457 1746
spec 2980 240 2981
spec 2975 1 2982
* 494 1
* 457 1
= 2984 2985
* 494 657
= 2987 1
* 69 457
* 240 69
* 657 494
= 2991 1
= 127 1
* 69 240
* 657 457
= 2995 1
* 17 240
* 5 2997
* 457 657
= 1 2999
= 2999 1
* 5 17
* 240 3002
* 17 112
* 457 3004
= 3005 1
* 240 17
* 5 3007
* 457 112
* 17 3009
= 3010 70
* 1 457
= 2985 3012
spec 66 240 1746
spec 3013 17 3014
refl 3008
law 3016
subst 3011 3007 2997 3015 3017
* 5 240
* 3019 17
* 17 457
* 3021 1
* 17 2985
= 3022 3023
* 148 1
* 112 59
= 3025 3026
all 3027
spec 86 5 1746
spec 3028 240 3029
spec 3024 17 3030
* 240 5
* 3032 17
* 457 17
* 3034 112
* 1 112
= 3035 3036
spec 3013 5 3014
refl 3033
law 3039
subst 3037 3032 3019 3038 3040
= 1 3035
* 3034 1
* 457 70
= 3043 3044
* 494 5
* 3046 1
* 494 59
= 3047 3048
all 3049
spec 86 240 1746
spec 3050 5 3051
spec 3045 17 3052
subst 3042 3033 3003 3053 3040
subst 3006 3033 3020 3041 3054
subst 3006 3020 3008 3031 3055
subst 3006 3008 2998 3018 3056
= 2999 2985
= 601 3036
spec 66 17 1746
spec 3059 5 3060
refl 2990
law 3062
subst 3058 69 3002 3061 3063
subst 3001 3003 2998 3057 3064
subst 3000 2990 2998 3065 3063
* 3002 240
* 3004 1
* 17 601
= 3068 3069
spec 3028 17 3029
spec 3070 240 3071
= 2995 3012
refl 2994
law 3074
subst 3073 69 3002 3061 3075
subst 2996 3067 2998 3072 3076
subst 2996 2998 2990 3066 3077
= 1 2995
= 239 1484
imp 3080 89
all 3081
imp 3082 89
+ 1489 127
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 1482 3092
imp 3093 89
imp 3094 89
imp 372 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 1753 2274
imp 3104 89
all 3105
imp 3106 89
+ 2279 457
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 2271 3116
imp 3117 89
imp 3118 89
imp 372 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
+ 494 127
= 3128 902
+ 1187 1
= 3130 902
imp 3131 89
all 3132
imp 3133 89
= 240 0
imp 3134 3135
= 1901 935
imp 3137 89
all 3138
imp 3139 89
= 1906 1084
= 1046 2044
imp 3142 89
all 3143
imp 3144 89
+ 2049 240
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 2041 3154
imp 3155 89
imp 3156 89
imp 372 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
* 59 935
= 3166 17
imp 3167 89
imp 1146 3168
imp 3169 89
imp 3170 89
imp 1943 3171
imp 3172 89
imp 3173 89
imp 3165 3174
imp 3175 89
imp 3176 89
imp 3141 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3140 3191
imp 3192 89
imp 3136 3193
imp 3194 89
+ 1321 1
= 3196 935
imp 3197 89
all 3198
imp 3199 89
= 457 0
imp 3200 3201
= 2027 1036
imp 3203 89
all 3204
imp 3205 89
= 2032 1047
v n18
= 169 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 396
all 3213
all 3214
s 1908
* 3216 5
s 3217
= 1046 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 240
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3215 3232
imp 3233 89
imp 3234 89
imp 372 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
* 59 1036
= 3244 17
imp 3245 89
imp 1146 3246
imp 3247 89
imp 3248 89
imp 2069 3249
imp 3250 89
imp 3251 89
imp 3243 3252
imp 3253 89
imp 3254 89
imp 3207 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3206 3269
imp 3270 89
imp 3202 3271
imp 3272 89
+ 902 240
= 3274 935
= 1023 1087
imp 3276 89
all 3277
imp 3278 89
+ 1092 494
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 1083 3288
imp 3289 89
imp 3290 89
imp 372 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
* 601 457
= 3300 127
imp 2896 3301
imp 3127 3302
imp 3299 3303
imp 3275 3304
imp 3273 3305
+ 2272 1
= 3307 1036
imp 3308 89
all 3309
imp 3310 89
= 494 0
imp 3311 3312
+ 1036 1
= 3314 1179
imp 3315 89
all 3316
imp 3317 89
+ 1047 112
= 3319 1076
v n19
= 169 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 396
all 3326
all 3327
s 2034
* 3329 5
s 3330
= 1046 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 240
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3328 3345
imp 3346 89
imp 3347 89
imp 372 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 239 3218
imp 3357 89
all 3358
imp 3359 89
+ 3223 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 3215 3369
imp 3370 89
imp 3371 89
imp 372 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
* 59 1179
= 3381 17
imp 3382 89
imp 1146 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3388 89
imp 3356 3389
imp 3390 89
imp 3391 89
imp 3320 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3318 3406
imp 3407 89
imp 3313 3408
imp 3409 89
+ 935 457
= 3411 1036
+ 1222 1
= 3413 1050
imp 3414 89
all 3415
imp 3416 89
+ 1055 902
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 89
imp 1045 3426
imp 3427 89
imp 3428 89
imp 372 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 1845 240
imp 1801 3438
imp 1112 3439
imp 3437 3440
imp 3412 3441
imp 3410 3442
all 3443
+ 1085 1
= 3445 1179
imp 3446 89
all 3447
imp 3448 89
= 902 0
imp 3449 3450
+ 1179 1
= 3452 1084
imp 3453 89
all 3454
imp 3455 89
+ 1076 112
= 3457 1038
v n20
= 169 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 396
all 3464
all 3465
s 3208
* 3467 5
s 3468
= 1046 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 240
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 3466 3483
imp 3484 89
imp 3485 89
imp 372 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 239 3331
imp 3495 89
all 3496
imp 3497 89
+ 3336 127
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 3506 89
imp 3328 3507
imp 3508 89
imp 3509 89
imp 372 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
* 59 1084
= 3519 17
imp 3520 89
imp 1146 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 3494 3527
imp 3528 89
imp 3529 89
imp 3458 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3456 3544
imp 3545 89
imp 3451 3546
imp 3547 89
+ 1036 494
= 3549 1179
= 1046 1918
imp 3551 89
all 3552
imp 3553 89
+ 1923 240
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 1915 3563
imp 3564 89
imp 3565 89
imp 372 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 1828 1148
imp 1703 3575
imp 3574 3576
imp 3550 3577
imp 3548 3578
all 3579
all 3580
+ 1048 1
= 3582 1084
imp 3583 89
all 3584
imp 3585 89
= 935 0
imp 3586 3587
+ 1084 1
= 3589 1047
imp 3590 89
all 3591
imp 3592 89
+ 1038 112
= 3594 1908
v n21
= 169 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 396
all 3601
all 3602
s 3321
* 3604 5
s 3605
= 1046 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 240
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
imp 3619 89
imp 3603 3620
imp 3621 89
imp 3622 89
imp 372 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 239 3469
imp 3632 89
all 3633
imp 3634 89
+ 3474 127
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3643 89
imp 3466 3644
imp 3645 89
imp 3646 89
imp 372 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
* 59 1047
= 3656 17
imp 3657 89
imp 1146 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 3631 3664
imp 3665 89
imp 3666 89
imp 3595 3667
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
imp 3678 89
all 3679
imp 3680 89
imp 3593 3681
imp 3682 89
imp 3588 3683
imp 3684 89
imp 1146 3167
imp 1943 3686
imp 3165 3687
imp 3141 3688
imp 3685 3689
all 3690
all 3691
all 3692
+ 1916 1
= 3694 1047
imp 3695 89
all 3696
imp 3697 89
imp 3698 1028
+ 1047 1
= 3700 1076
imp 3701 89
all 3702
imp 3703 89
+ 1908 112
= 3705 2034
v n22
= 169 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 396
all 3712
all 3713
s 3459
* 3715 5
s 3716
= 1046 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 240
= 17 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
imp 3730 89
imp 3714 3731
imp 3732 89
imp 3733 89
imp 372 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 239 3606
imp 3743 89
all 3744
imp 3745 89
+ 3611 127
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 89
imp 3603 3755
imp 3756 89
imp 3757 89
imp 372 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 1152
imp 3767 89
imp 3768 89
imp 3742 3769
imp 3770 89
imp 3771 89
imp 3706 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3704 3786
imp 3787 89
imp 3699 3788
imp 3789 89
imp 2069 1252
imp 3243 3791
imp 3207 3792
imp 3790 3793
all 3794
all 3795
all 3796
all 3797
+ 2042 1
= 3799 457
imp 3800 89
all 3801
imp 3802 89
imp 3803 1028
= 1030 1038
imp 3805 89
all 3806
imp 3807 89
= 1035 3208
v n23
= 169 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 396
all 3815
all 3816
s 3596
* 3818 5
s 3819
= 1046 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 240
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 89
imp 3817 3834
imp 3835 89
imp 3836 89
imp 372 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 1155
imp 3846 89
imp 3847 89
imp 3809 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3808 3862
imp 3863 89
imp 3804 3864
imp 3865 89
= 1177 1076
imp 3356 1253
imp 3867 3868
imp 3866 3869
all 3870
all 3871
all 3872
all 3873
all 3874
spec 1262 902 1746
spec 3875 494 3876
spec 3798 240 3877
spec 3693 127 3878
spec 3581 112 3879
spec 3444 17 3880
spec 3306 5 3881
mp 3195 3882 1746
mp 3129 3883 1746
mp 3127 3884 1746
mp 1348 3885 1746
mp 3103 3886 1746
subst 3079 2994 112 3887 3075
subst 2993 2994 2990 3078 3888
imp 3134 3201
imp 1943 3249
imp 3891 89
imp 3892 89
imp 3165 3893
imp 3894 89
imp 3895 89
imp 3141 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3140 3910
imp 3911 89
imp 3890 3912
imp 3913 89
imp 3200 3312
imp 2069 3386
imp 3916 89
imp 3917 89
imp 3243 3918
imp 3919 89
imp 3920 89
imp 3207 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3206 3935
imp 3936 89
imp 3915 3937
imp 3938 89
* 601 494
= 3940 127
imp 2896 3941
imp 3127 3942
imp 3299 3943
imp 3275 3944
imp 3939 3945
imp 3311 3450
imp 3380 3524
imp 3948 89
imp 3949 89
imp 3356 3950
imp 3951 89
imp 3952 89
imp 3320 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3318 3967
imp 3968 89
imp 3947 3969
imp 3970 89
= 1147 240
imp 1801 3972
imp 1112 3973
imp 3437 3974
imp 3412 3975
imp 3971 3976
all 3977
imp 3449 3587
imp 3518 3661
imp 3980 89
imp 3981 89
imp 3494 3982
imp 3983 89
imp 3984 89
imp 3458 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3456 3999
imp 4000 89
imp 3979 4001
imp 4002 89
imp 1828 3167
imp 1703 4004
imp 3574 4005
imp 3550 4006
imp 4003 4007
all 4008
all 4009
= 1036 0
imp 3586 4011
* 59 1076
= 4013 17
imp 4014 89
imp 1146 4015
imp 4016 89
imp 4017 89
imp 3655 4018
imp 4019 89
imp 4020 89
imp 3631 4021
imp 4022 89
imp 4023 89
imp 3595 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3593 4038
imp 4039 89
imp 4012 4040
imp 4041 89
imp 1146 3245
imp 1943 4043
imp 3165 4044
imp 3141 4045
imp 4042 4046
all 4047
all 4048
all 4049
spec 3798 457 3877
spec 4050 127 4051
spec 4010 112 4052
spec 3978 17 4053
spec 3946 5 4054
mp 3914 4055 1746
mp 3129 4056 1746
mp 3127 4057 1746
mp 1348 4058 1746
mp 3103 4059 1746
subst 2992 112 2990 3889 4060
* 5 3021
= 1 2991
* 3002 457
spec 3070 457 3071
* 1 494
= 2991 4066
refl 2989
law 4068
subst 4067 69 3002 3061 4069
subst 2992 4064 4062 4065 4070
subst 4063 2989 4062 4071 4069
* 457 3002
* 494 3004
= 4074 1
* 5 3034
* 494 112
* 17 4077
= 4078 70
= 2984 4066
spec 66 457 1746
spec 4080 17 4081
refl 4076
law 4083
subst 4079 3034 3021 4082 4084
* 5 457
* 4086 17
* 17 494
* 4088 1
* 17 2984
= 4089 4090
spec 3028 457 3029
spec 4091 17 4092
* 457 5
* 4094 17
* 494 17
* 4096 112
= 4097 3036
spec 4080 5 4081
refl 4095
law 4100
subst 4098 4094 4086 4099 4101
= 1 4097
* 4096 1
* 494 70
= 4104 4105
* 902 5
* 4107 1
* 902 59
= 4108 4109
all 4110
spec 86 457 1746
spec 4111 5 4112
spec 4106 17 4113
subst 4103 4095 4073 4114 4101
subst 4075 4095 4087 4102 4115
subst 4075 4087 4076 4093 4116
subst 4075 4076 4062 4085 4117
= 2987 2984
* 457 69
refl 4120
law 4121
subst 4119 69 3002 3061 4122
subst 2988 4073 4062 4118 4123
subst 2988 4062 2989 4072 4124
subst 2988 2989 2990 4061 4125
subst 2986 69 193 1746 4126
mp 2971 2983 4127
mp 2968 1746 4128
intro 4129
gen 4130
mp 2908 2967 4131
intro 4132
dne 4133
mp 2905 1746 4134
intro 4135
gen 4136
mp 2903 2904 4137
intro 4138
dne 4139
mp 2901 1746 4140
intro 4141
gen 4142
mp 2898 2899 4143
intro 4144
dne 4145
mp 2900 1746 4146
intro 4147
gen 4148
mp 2898 2899 4149
intro 4150
dne 4151
mp 37 1746 4152
intro 4153
gen 4154
mp 1310 2872 4155
intro 4156
dne 4157
mp 104 1746 4158
intro 4159
= 1046 127
imp 4161 89
all 4162
imp 4163 89
imp 4164 191
= 128 240
imp 4166 89
all 4167
imp 4168 89
= 1474 902
= 1046 2274
imp 4171 89
all 4172
imp 4173 89
+ 2279 240
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 2271 4183
imp 4184 89
imp 4185 89
imp 372 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 1533 1272
imp 4195 89
imp 4196 89
imp 4194 4197
imp 4198 89
imp 4199 89
imp 4170 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4169 4214
imp 4215 89
imp 4165 4216
imp 4217 89
imp 4218 191
imp 4164 4219
= 1753 17
imp 4221 89
all 4222
imp 4223 89
imp 4224 191
= 25 457
imp 4226 89
all 4227
imp 4228 89
= 1177 935
= 1046 1087
imp 4231 89
all 4232
imp 4233 89
+ 1092 240
= 17 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4242 89
imp 1083 4243
imp 4244 89
imp 4245 89
imp 372 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 1275
imp 4255 89
imp 4256 89
imp 4230 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4229 4271
imp 4272 89
imp 4225 4273
imp 4274 89
imp 4275 191
imp 4224 4276
all 4277
spec 1300 112 1746
spec 4278 17 4279
spec 4220 1 4280
mp 1305 4281 1746
mp 1427 4282 1746
subst 1842 1 0 4283 2171
spec 4220 5 4280
mp 1305 4285 1746
mp 1402 4286 1746
subst 1802 0 1 4284 4287
mp 104 1746 4288
intro 4289
mp 2863 4160 4290
intro 4291
dne 4292
intro 4293
intro 4294
gen 4295
gen 4296
gen 4297
gen 4298
mp 1433 2862 4299
intro 4300
mp 1268 1746 1746
intro 4302
intro 4303
mp 1295 1746 4304
intro 4305
dne 4306
mp 1267 4307 1746
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
mp 1301 4301 4313
intro 4314
mp 1173 1746 1746
intro 4316
intro 4317
mp 1175 1746 4318
intro 4319
dne 4320
spec 1032 112 1746
mp 1178 4322 1746
intro 4323
mp 1034 4321 4324
= 2994 112
= 2995 127
* 1750 494
= 4328 240
* 240 127
* 4330 902
= 4331 457
* 457 240
* 4333 935
= 4334 1
= 1 494
= 3130 1050
imp 4337 89
all 4338
imp 4339 89
+ 1055 935
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4340 4346
imp 4347 89
imp 4348 89
imp 1045 4349
imp 4350 89
imp 4351 89
imp 372 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
= 3196 1918
imp 4361 89
all 4362
imp 4363 89
+ 1923 1036
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 4372 89
imp 1915 4373
imp 4374 89
imp 4375 89
imp 372 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 400 1918
imp 4385 89
all 4386
imp 4387 89
+ 1923 112
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4396 89
imp 1915 4397
imp 4398 89
imp 4399 89
imp 372 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
= 494 1
imp 4408 4409
imp 4384 4410
= 400 2044
imp 4412 89
all 4413
imp 4414 89
+ 2049 112
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 89
imp 2041 4424
imp 4425 89
imp 4426 89
imp 372 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 104
imp 2069 4436
all 4437
spec 567 1036 1746
spec 4438 457 4439
spec 4411 17 4440
mp 4360 4441 1746
mp 1075 4442 1746
refl 457
law 4444
subst 4336 457 17 4443 4445
* 1 240
* 4447 935
= 4448 112
= 1 457
= 3413 1087
imp 4451 89
all 4452
imp 4453 89
+ 1092 902
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 1083 4463
imp 4464 89
imp 4465 89
imp 372 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
= 400 1050
imp 4475 89
all 4476
imp 4477 89
+ 1055 112
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 1045 4487
imp 4488 89
imp 4489 89
imp 372 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 457 1
imp 4498 4499
imp 4360 4500
imp 4408 104
imp 1943 4502
all 4503
spec 567 935 1746
spec 4504 240 4505
spec 4501 5 4506
mp 4474 4507 1746
mp 1112 4508 1746
refl 240
law 4510
subst 4450 240 5 4509 4511
* 70 935
= 4513 112
= 1 240
= 1023 1323
imp 4516 89
all 4517
imp 4518 89
+ 1328 494
= 17 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 89
imp 1320 4528
imp 4529 89
imp 4530 89
imp 372 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 3413 2274
imp 4540 89
all 4541
imp 4542 89
+ 2279 902
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
imp 2271 4552
imp 4553 89
imp 4554 89
imp 372 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
= 400 2274
imp 4564 89
all 4565
imp 4566 89
+ 2279 112
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
imp 2271 4576
imp 4577 89
imp 4578 89
imp 372 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 1749
imp 4563 4588
= 400 1087
imp 4590 89
all 4591
imp 4592 89
+ 1092 112
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 1083 4602
imp 4603 89
imp 4604 89
imp 372 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 104
imp 1112 4614
all 4615
spec 567 494 1746
spec 4616 127 4617
spec 4589 1 4618
mp 4539 4619 1746
imp 800 396
all 4621
all 4622
* 261 5
s 4624
= 239 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 127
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
imp 372 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
+ 935 494
= 1035 4651
+ 1 127
+ 1 902
= 4653 4654
= 127 902
imp 4655 4656
+ 1 240
= 4658 13
= 240 5
imp 4659 4660
all 4661
spec 46 112 1746
spec 4662 494 4663
spec 4657 935 4664
+ 1036 127
= 4666 1
+ 1036 902
= 1 4668
refl 4651
law 4670
subst 4669 4651 1036 1746 4671
subst 4667 1036 4651 4672 1746
mp 4652 4665 4673
subst 4650 112 494 4674 1746
mp 1828 4620 4675
refl 127
law 4677
subst 4515 127 1 4676 4678
subst 4514 1 127 4679 1746
subst 4449 5 240 4512 4680
subst 4335 17 457 4446 4681
intro 4682
mp 1148 1746 1746
intro 4684
intro 4685
mp 1150 1746 4686
intro 4687
dne 4688
mp 1148 4683 4689
intro 4690
mp 1146 1746 1746
intro 4692
intro 4693
mp 1150 1746 4694
intro 4695
dne 4696
mp 1146 4691 4697
intro 4698
mp 1151 1746 1746
intro 4700
intro 4701
mp 1153 1746 4702
intro 4703
dne 4704
mp 1151 4699 4705
intro 4706
mp 1112 1746 1746
intro 4708
intro 4709
mp 1153 1746 4710
intro 4711
dne 4712
mp 1112 4707 4713
intro 4714
mp 1154 1746 1746
intro 4716
intro 4717
mp 1156 1746 4718
intro 4719
dne 4720
mp 1154 4715 4721
intro 4722
mp 1075 1746 1746
intro 4724
intro 4725
mp 1156 1746 4726
intro 4727
dne 4728
mp 1075 4723 4729
intro 4730
mp 1157 1746 1746
intro 4732
intro 4733
mp 1159 1746 4734
intro 4735
dne 4736
mp 1157 4731 4737
intro 4738
mp 1037 1746 1746
intro 4740
intro 4741
mp 1159 1746 4742
intro 4743
dne 4744
mp 1037 4739 4745
intro 4746
mp 1160 4747 1746
mp 4332 1746 4748
intro 4749
gen 4750
mp 1162 1746 4751
intro 4752
dne 4753
mp 4329 1746 4754
intro 4755
gen 4756
mp 1165 1746 4757
intro 4758
dne 4759
mp 4327 1746 4760
intro 4761
gen 4762
mp 1168 1746 4763
intro 4764
dne 4765
mp 4326 1746 4766
intro 4767
gen 4768
mp 1171 4325 4769
intro 4770
dne 4771
intro 4772
intro 4773
intro 4774
intro 4775
intro 4776
gen 4777
gen 4778
gen 4779
gen 4780
gen 4781
gen 4782
gen 4783
mp 1263 4315 4784
intro 4785
imp 493 592
all 4787
imp 1020 4788
all 4789
imp 424 592
all 4791
ind 1020
spec 426 1 1746
mp 424 4794 1746
subst 1842 1 51 4795 2171
spec 432 0 1746
subst 592 51 1 4796 4797
intro 4798
gen 4799
mp 4792 4793 4800
= 169 1022
imp 4802 89
all 4803
imp 4804 89
imp 4805 396
all 4806
all 4807
s 241
* 4809 5
s 4810
= 400 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 112
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4808 4825
imp 4826 89
imp 4827 89
imp 372 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
= 5 266
imp 4837 89
imp 1146 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4836 4843
spec 538 5 1746
spec 4844 1 4845
mp 493 4846 1746
subst 1752 5 529 1746 1838
= 428 261
imp 4849 89
all 4850
imp 4851 89
= 428 238
imp 4853 89
all 4854
imp 4855 89
= 428 246
imp 4857 89
all 4858
imp 4859 89
imp 592 4860
imp 4856 4861
spec 599 168 1746
spec 4862 1 4863
spec 432 17 1746
mp 4852 4864 4865
imp 1146 592
spec 4867 1 1746
mp 528 4868 1746
mp 592 4866 4869
subst 592 529 5 4848 4870
intro 4871
mp 530 1746 1746
intro 4873
intro 4874
mp 532 1746 4875
intro 4876
dne 4877
mp 530 4872 4878
intro 4879
mp 528 1746 1746
intro 4881
intro 4882
mp 532 1746 4883
intro 4884
dne 4885
mp 528 4880 4886
intro 4887
mp 533 4888 1746
mp 588 1746 4889
intro 4890
gen 4891
mp 535 4847 4892
intro 4893
dne 4894
intro 4895
gen 4896
intro 4897
gen 4898
mp 4790 4801 4899
mp 1021 4786 4900
intro 4901
imp 493 89
all 4903
imp 4904 89
imp 1017 4905
all 4906
imp 424 89
all 4908
imp 4909 89
ind 1017
spec 4908 51 1746
mp 584 4912 1746
intro 4913
mp 4910 4911 4914
imp 4836 89
all 4916
imp 4917 89
spec 4916 58 1746
* 241 112
s 4920
+ 4921 1
= 4922 4811
imp 4923 89
all 4924
imp 4925 89
+ 4816 4920
= 17 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
imp 4934 89
imp 4808 4935
imp 4936 89
imp 4937 89
imp 372 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 528 4946
spec 1013 5 1746
spec 4947 1 4948
mp 984 4949 1746
mp 1011 4919 4950
intro 4951
mp 4918 1746 4952
intro 4953
gen 4954
mp 1016 1746 4955
intro 4956
dne 4957
intro 4958
gen 4959
mp 4907 4915 4960
mp 1018 4902 4961
intro 4962
* 241 127
s 4964
+ 4965 1
= 4966 4811
imp 4967 89
all 4968
imp 4969 89
+ 4816 4964
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 4978 89
imp 4808 4979
imp 4980 89
imp 4981 89
imp 372 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
= 169 1222
imp 4991 89
all 4992
imp 4993 89
imp 4994 396
all 4995
all 4996
* 458 240
s 4998
+ 4999 1
s 458
* 5001 5
s 5002
= 5000 5003
imp 5004 89
all 5005
imp 5006 89
* 1 5003
+ 5008 4998
= 17 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5007 5014
imp 5015 89
imp 5016 89
imp 4997 5017
imp 5018 89
imp 5019 89
imp 372 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
= 7 685
imp 5029 89
all 5030
imp 5031 89
* 1 685
+ 5033 5
= 457 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5032 5039
imp 5040 89
imp 5041 307
imp 4994 5042
all 5043
all 5044
imp 5045 89
imp 5016 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
s 1022
* 5054 5
s 5055
= 400 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 112
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
= 169 1187
imp 5070 89
all 5071
imp 5072 89
imp 815 307
imp 5073 5074
all 5075
all 5076
imp 5077 89
imp 5069 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
* 261 17
= 935 904
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 901 5092
imp 5093 89
imp 5094 307
imp 895 5095
all 5096
all 5097
imp 5098 89
imp 891 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
all 5107
all 5108
spec 927 5 1746
spec 5109 1 5110
spec 925 261 5111
spec 5086 5087 5112
imp 5073 396
all 5114
all 5115
* 1022 457
s 5117
+ 5118 1
= 5119 5056
imp 5120 89
all 5121
imp 5122 89
+ 5061 5117
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 5116 5132
imp 5133 89
imp 5134 89
imp 372 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
= 169 1321
imp 5144 89
all 5145
imp 5146 89
imp 5147 396
all 5148
all 5149
* 1222 494
s 5151
+ 5152 1
s 1222
* 5154 5
s 5155
= 5153 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 5151
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
imp 5169 89
imp 5150 5170
imp 5171 89
imp 5172 89
imp 372 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
= 112 365
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 363 5186
imp 5187 89
= 240 300
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 298 5193
imp 5194 89
= 240 388
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 386 5200
imp 5201 89
imp 5195 5202
imp 5073 5203
all 5204
all 5205
= 112 5124
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5123 5211
imp 5212 89
imp 5213 89
imp 5206 5214
imp 5215 89
imp 5216 89
imp 5188 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
spec 5179 5 1746
spec 5220 1 1746
* 51 112
s 5225
= 357 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 51
= 127 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
= 428 458
imp 5240 89
all 5241
imp 5242 89
= 428 1022
imp 5244 89
all 5245
imp 5246 89
* 51 127
s 5248
= 7 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 5
= 240 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
* 51 17
s 5263
= 7 5264
imp 5265 89
all 5266
imp 5267 89
* 1 5264
+ 5269 5
= 112 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5268 5275
imp 5276 89
imp 5262 5277
imp 5247 5278
spec 5044 0 1746
spec 5279 51 5280
spec 432 240 1746
mp 5243 5281 5282
mp 5239 5283 1746
mp 372 1746 5284
= 5 494
imp 5286 89
* 380 240
s 5288
= 379 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 377
= 457 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
+ 380 1
= 5303 1222
imp 5304 89
all 5305
imp 5306 89
s 261
+ 5308 1
= 5309 1187
imp 5310 89
all 5311
imp 5312 89
* 5308 457
s 5314
= 7 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 5
= 494 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
* 5308 127
s 5329
= 7 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 5
= 240 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
imp 5328 5343
imp 5313 5344
imp 911 5041
imp 5147 5346
all 5347
spec 5348 6 1746
spec 5345 58 5349
= 400 5
imp 5351 89
all 5352
imp 5353 89
= 5309 6
imp 5355 89
all 5356
imp 5357 89
imp 5354 5358
spec 175 6 1746
spec 5359 494 5360
mp 1116 5361 1746
mp 5307 5350 5362
= 400 935
imp 5364 89
all 5365
imp 5366 89
* 261 457
s 5368
= 7 5369
imp 5370 89
all 5371
imp 5372 89
* 1 5369
+ 5374 5
= 494 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5373 5380
imp 5381 89
+ 4625 1
= 5383 5315
imp 5384 89
all 5385
imp 5386 89
+ 5320 4624
= 494 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
imp 5382 5395
imp 5367 5396
* 380 494
s 5398
= 379 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 377
= 902 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
imp 911 5412
imp 1218 5413
all 5414
spec 5415 5 1746
spec 5397 1 5416
mp 1116 5417 1746
all 5348
= 169 2272
imp 5420 89
all 5421
imp 5422 89
imp 5423 945
all 5424
all 5425
= 400 1187
imp 5427 89
all 5428
imp 5429 89
imp 348 5382
imp 5430 5431
imp 5426 5432
= 169 1085
imp 5434 89
all 5435
imp 5436 89
* 168 935
s 5438
= 7 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 5
= 1036 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
imp 5452 911
imp 5437 5453
all 5454
all 5455
imp 5041 911
imp 5147 5457
imp 5456 5458
all 5459
* 168 1036
s 5461
= 7 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 5
= 1179 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 944
imp 800 5476
all 5477
all 5478
imp 815 944
imp 952 5480
imp 5479 5481
all 5482
all 5483
* 168 1179
s 5485
= 7 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 5
= 1084 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
= 1036 808
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 806 5504
imp 5505 89
imp 5499 5506
imp 800 5507
all 5508
all 5509
= 902 856
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 854 5515
imp 5516 89
imp 5517 5452
imp 952 5518
imp 5510 5519
all 5520
all 5521
all 5522
* 168 1084
s 5524
= 7 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5
= 1047 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 815
imp 800 5539
all 5540
all 5541
imp 959 5475
imp 952 5543
imp 5542 5544
all 5545
all 5546
all 5547
all 5548
= 1076 937
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 934 5554
imp 5555 89
imp 5556 815
imp 800 5557
all 5558
all 5559
= 1084 808
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 806 5565
imp 5566 89
imp 959 5567
imp 952 5568
imp 5560 5569
all 5570
all 5571
all 5572
all 5573
all 5574
spec 968 240 1746
spec 5575 127 5576
spec 5549 112 5577
spec 5523 17 5578
spec 5484 1022 5579
spec 5460 5 5580
spec 5433 1 5581
mp 5419 5582 1746
mp 4994 5583 1746
mp 307 5584 1746
mp 5041 5418 5585
mp 5302 5363 5586
intro 5587
= 25 902
imp 5589 89
all 5590
imp 5591 89
imp 1802 89
imp 5593 5354
imp 121 5594
spec 210 5 1746
spec 5595 494 5596
= 400 6
imp 5598 89
all 5599
imp 5600 89
imp 5601 121
spec 615 5 1746
spec 5602 494 5603
mp 4994 5604 1746
mp 5592 5597 5605
mp 5287 5606 1746
mp 1116 5588 5607
mp 395 1746 5608
intro 5609
* 6 17
s 5611
+ 5612 1
s 6
* 5614 127
s 5615
= 5613 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 5611
= 240 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
subst 1752 5 494 1746 1838
+ 1189 1
s 1187
* 5632 127
s 5633
= 5631 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 1188
= 240 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
* 1222 112
s 5648
= 7 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 5
= 127 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
= 1023 5649
imp 5663 89
all 5664
imp 5665 89
+ 5654 494
= 127 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
* 1187 127
s 5675
= 3413 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 902
= 240 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
= 7 5676
imp 5690 89
all 5691
imp 5692 89
+ 5681 5
= 240 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 4409
imp 5689 5702
* 1321 240
s 5704
= 169 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 17
= 457 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
= 7 5705
imp 5719 89
all 5720
imp 5721 89
+ 5710 5
= 457 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5722 5728
imp 5729 89
imp 5730 104
imp 5718 5731
all 5732
= 169 5369
imp 5734 89
all 5735
imp 5736 89
+ 5374 17
= 494 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5382 104
imp 5745 5746
all 5747
all 5748
= 902 329
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 327 5754
imp 5755 89
= 902 341
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 340 5761
imp 5762 89
imp 5763 104
imp 5756 5764
all 5765
all 5766
all 5767
spec 354 112 1746
spec 5768 17 5769
spec 5749 494 5770
spec 5733 457 5771
spec 5703 1 5772
* 1222 240
s 5774
= 1023 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 494
= 457 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
= 3413 1222
imp 5789 89
all 5790
imp 5791 89
= 3130 1187
imp 5793 89
all 5794
imp 5795 89
* 1187 457
s 5797
= 7 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 5
= 494 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 5811 5701
imp 5796 5812
spec 5348 494 1746
spec 5813 457 5814
spec 92 1022 1746
mp 5792 5815 5816
mp 5788 5817 1746
mp 5674 5773 5818
= 169 729
imp 5820 89
all 5821
imp 5822 89
* 1 729
+ 5824 17
= 240 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
subst 5832 5 494 1746 1746
mp 5662 5819 5833
subst 5647 457 1 5834 1746
subst 5629 494 5 5630 5835
mp 395 1746 5836
intro 5837
mp 5287 5610 5838
intro 5839
dne 5840
intro 5841
intro 5842
gen 5843
gen 5844
mp 4997 1746 5845
mp 5016 5846 1746
intro 5847
mp 5019 5285 5848
intro 5849
mp 5022 5224 5850
intro 5851
mp 5222 5223 5852
intro 5853
intro 5854
mp 5045 1746 1746
intro 5856
intro 5857
mp 5047 1746 5858
intro 5859
dne 5860
mp 5045 5855 5861
intro 5862
mp 5016 1746 1746
intro 5864
intro 5865
mp 5047 1746 5866
intro 5867
dne 5868
mp 5016 5863 5869
intro 5870
mp 5048 5871 1746
mp 5181 1746 5872
intro 5873
gen 5874
mp 5050 1746 5875
intro 5876
dne 5877
mp 5143 1746 5878
intro 5879
gen 5880
mp 5053 5113 5881
intro 5882
dne 5883
intro 5884
mp 891 1746 1746
intro 5886
intro 5887
mp 974 1746 5888
intro 5889
dne 5890
mp 891 5885 5891
intro 5892
mp 972 1746 1746
intro 5894
intro 5895
mp 974 1746 5896
intro 5897
dne 5898
mp 972 5893 5899
intro 5900
mp 975 1746 1746
intro 5902
intro 5903
mp 977 1746 5904
intro 5905
dne 5906
mp 975 5901 5907
intro 5908
mp 372 1746 1746
intro 5910
intro 5911
mp 977 1746 5912
intro 5913
dne 5914
mp 372 5909 5915
intro 5916
mp 978 5917 1746
mp 5028 1746 5918
intro 5919
gen 5920
mp 980 1746 5921
intro 5922
dne 5923
mp 4990 1746 5924
intro 5925
gen 5926
mp 983 1746 5927
intro 5928
dne 5929
intro 5930
gen 5931
gen 5932
mp 1014 4963 5933
intro 5934
* 261 494
s 5936
= 7 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 5
= 902 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
imp 5950 89
all 5951
imp 944 89
all 5953
imp 5954 89
= 1036 300
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 298 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
all 5965
spec 455 457 1746
spec 5966 240 5967
spec 5955 5 5968
= 169 5937
imp 5970 89
all 5971
imp 5972 89
+ 5942 17
= 902 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
* 238 902
s 5982
= 7 5983
imp 5984 89
all 5985
imp 5986 89
* 1 5983
+ 5988 5
= 935 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5987 5994
imp 5995 89
= 169 688
imp 5997 89
all 5998
imp 5999 89
* 1 688
+ 6001 17
= 457 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
= 7 688
imp 6010 89
all 6011
imp 6012 89
+ 6001 5
= 457 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
* 238 457
s 6022
= 169 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 17
= 494 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 7 6023
imp 6037 89
all 6038
imp 6039 89
+ 6028 5
= 494 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 6048 104
imp 6036 6049
* 241 494
s 6051
= 169 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 17
= 902 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
= 7 6052
imp 6066 89
all 6067
imp 6068 89
+ 6057 5
= 902 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 6077 104
imp 6065 6078
all 6079
* 261 902
s 6081
= 169 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 17
= 935 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
= 7 6082
imp 6096 89
all 6097
imp 6098 89
+ 6087 5
= 935 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 104
imp 6095 6108
all 6109
all 6110
= 1036 329
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 327 6116
imp 6117 89
= 1036 341
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 340 6123
imp 6124 89
imp 6125 104
imp 6118 6126
all 6127
all 6128
all 6129
spec 354 240 1746
spec 6130 127 6131
spec 6111 17 6132
spec 6080 1 6133
spec 6050 5 6134
= 400 127
imp 6136 89
all 6137
imp 6138 89
= 239 240
imp 6140 89
all 6141
imp 6142 89
imp 5996 6048
imp 6143 6144
imp 895 5453
all 6146
spec 6147 17 1746
spec 6145 1 6148
mp 6139 6149 1746
mp 5950 6150 1746
mp 6021 6135 6151
mp 6009 6152 1746
subst 5996 1 5 6153 1746
mp 5981 1746 6154
intro 6155
gen 6156
mp 5952 5969 6157
intro 6158
dne 6159
intro 6160
intro 6161
intro 6162
gen 6163
gen 6164
gen 6165
gen 6166
gen 6167
gen 6168
gen 6169
mp 969 5935 6170
intro 6171
imp 672 631
imp 592 6173
all 6174
+ 240 17
+ 6176 1
= 6177 5
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6175 6182
imp 6183 89
imp 6184 89
imp 592 6185
imp 6186 89
imp 6187 89
all 6188
+ 1312 1
= 6190 5
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 634 6195
imp 6196 89
imp 6197 89
imp 592 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
spec 644 113 1746
spec 6203 5 6204
imp 944 307
imp 498 6206
all 6207
all 6208
imp 6209 89
imp 551 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 911 863
imp 895 6219
all 6220
all 6221
imp 6222 89
all 6223
imp 2814 631
imp 592 6225
all 6226
imp 944 863
imp 498 6228
all 6229
all 6230
imp 6231 89
all 6232
imp 6233 89
imp 2495 6234
imp 6227 6235
imp 592 6236
imp 5452 863
imp 800 6238
all 6239
all 6240
imp 6241 89
all 6242
imp 6243 89
imp 1677 6244
imp 634 6245
imp 592 6246
all 6247
= 1179 808
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 806 6253
imp 6254 89
imp 6255 863
imp 800 6256
all 6257
all 6258
imp 6259 89
all 6260
imp 6261 89
imp 1905 6262
imp 634 6263
imp 592 6264
all 6265
all 6266
spec 876 127 1746
spec 6267 112 6268
spec 6248 17 6269
spec 6237 1 6270
mp 592 6271 1746
mp 6175 6272 1746
= 2234 6176
imp 6274 89
all 6275
imp 6276 89
= 1030 1312
imp 6278 89
all 6279
imp 6280 89
imp 6194 2495
imp 6281 6282
= 1673 17
imp 6284 89
all 6285
imp 6286 89
imp 108 1677
imp 6287 6288
all 6289
+ 127 5
spec 125 127 1746
spec 6290 6291 6292
spec 6283 1 6293
= 6291 6291
spec 6275 5 1746
refl 6291
law 6297
mp 6295 6296 6298
intro 6299
mp 6277 6294 6300
mp 6181 6301 1746
mp 2442 6273 6302
= 1046 1121
imp 6304 89
all 6305
imp 6306 89
+ 1126 240
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 5452 307
imp 1116 6316
all 6317
all 6318
imp 6319 89
imp 6315 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
= 239 4921
imp 6329 89
all 6330
imp 6331 89
* 1 4921
+ 6333 127
= 5 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
= 127 5034
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 5032 6346
imp 6347 89
= 112 5034
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 5032 6353
imp 6354 89
imp 6348 6355
imp 498 6356
all 6357
all 6358
imp 6359 89
imp 6341 6360
imp 6361 89
imp 6362 89
all 6363
imp 2814 720
imp 592 6365
all 6366
= 8 457
imp 6368 89
all 6369
imp 6370 89
imp 6371 786
imp 592 6372
all 6373
* 458 127
s 6375
= 169 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 17
= 5 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
= 240 808
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 806 6394
imp 6395 89
imp 6396 822
imp 1116 6397
all 6398
all 6399
imp 6400 89
imp 6389 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 627 6406
imp 6374 6407
imp 782 6408
imp 627 676
imp 592 6410
all 6411
= 5 6002
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6000 6417
imp 6418 89
= 457 904
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 901 6424
imp 6425 89
= 112 904
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 901 6431
imp 6432 89
imp 6426 6433
imp 800 6434
all 6435
all 6436
imp 6437 89
imp 6419 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 672 6443
imp 6412 6444
imp 668 6445
all 6446
spec 838 1 1746
spec 837 5 6448
spec 6447 112 6449
spec 6409 17 6450
mp 588 6451 1746
mp 6367 6452 1746
= 6190 17
imp 6454 89
all 6455
imp 6456 89
= 113 1312
imp 6458 89
all 6459
imp 6460 89
= 128 3128
imp 6462 89
all 6463
imp 6464 89
+ 3128 1
= 6466 5
imp 6467 89
all 6468
imp 6469 89
imp 6470 848
imp 6465 6471
imp 108 2442
imp 2238 6473
all 6474
spec 125 17 1746
spec 6475 6176 6476
spec 6472 5 6477
+ 17 240
= 6479 6176
spec 6459 240 1746
= 113 2794
spec 15 17 1746
spec 6482 240 6483
mp 6480 6481 6484
intro 6485
mp 6461 6478 6486
mp 6457 6487 1746
mp 117 6453 6488
= 1753 1484
imp 6490 89
all 6491
imp 6492 89
+ 1489 457
= 17 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 5475 307
imp 1479 6502
all 6503
all 6504
imp 6505 89
imp 6501 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
spec 6512 1 1746
imp 944 6355
imp 498 6516
all 6517
all 6518
imp 6519 89
imp 6341 6520
imp 6521 89
spec 6323 17 1746
mp 6341 1746 1746
= 400 902
imp 6525 89
all 6526
imp 6527 89
= 240 5375
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 5373 6533
imp 6534 89
= 127 5375
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 5373 6540
imp 6541 89
imp 6535 6542
imp 6528 6543
= 240 904
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 901 6549
imp 6550 89
imp 6426 6551
imp 1479 6552
all 6553
spec 6554 5 1746
spec 6544 1 6555
mp 498 6556 1746
* 261 935
s 6558
= 7 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 5
= 1036 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 6535
imp 6528 6573
imp 5475 6426
imp 1479 6575
all 6576
spec 6577 5 1746
spec 6574 1 6578
mp 498 6579 1746
mp 944 6580 1746
mp 6348 6557 6581
intro 6582
intro 6583
gen 6584
gen 6585
mp 6519 6524 6586
intro 6587
mp 6522 6523 6588
intro 6589
mp 6325 6515 6590
intro 6591
intro 6592
mp 6359 1746 1746
intro 6594
intro 6595
mp 6361 1746 6596
intro 6597
dne 6598
mp 6359 6593 6599
intro 6600
intro 6524
intro 6602
mp 6361 1746 6603
intro 6604
dne 6605
mp 6341 6601 6606
intro 6607
mp 6362 6608 1746
mp 6514 1746 6609
intro 6610
gen 6611
mp 6364 6489 6612
intro 6613
dne 6614
mp 6328 1746 6615
intro 6616
gen 6617
mp 6224 6303 6618
intro 6619
dne 6620
intro 6621
mp 6181 1746 1746
intro 6623
intro 6624
mp 6183 1746 6625
intro 6626
dne 6627
mp 6181 6622 6628
intro 6629
mp 6175 1746 1746
intro 6631
intro 6632
mp 6183 1746 6633
intro 6634
dne 6635
mp 6175 6630 6636
intro 6637
mp 6184 1746 1746
intro 6639
intro 6640
mp 6186 1746 6641
intro 6642
dne 6643
mp 6184 6638 6644
intro 6645
mp 592 1746 1746
intro 6647
intro 6648
mp 6186 1746 6649
intro 6650
dne 6651
mp 592 6646 6652
intro 6653
mp 6187 6654 1746
mp 6218 1746 6655
intro 6656
gen 6657
mp 6189 6205 6658
intro 6659
dne 6660
gen 6661
gen 6662
gen 6663
gen 6664
mp 928 6172 6665
intro 6666
imp 911 6355
imp 2667 6668
all 6669
all 6670
imp 6671 89
all 6672
imp 6673 89
imp 627 6674
all 6675
= 25 17
imp 6677 89
all 6678
imp 6679 89
spec 6675 5 1746
spec 92 5 1746
mp 6680 6681 6682
intro 6683
= 169 238
imp 6685 89
all 6686
imp 6687 89
imp 6688 6668
all 6689
all 6690
imp 6691 89
all 6692
imp 6693 89
imp 727 6694
imp 6675 6695
all 6696
= 2 17
imp 6698 89
all 6699
imp 6700 89
imp 376 864
all 6702
all 6703
imp 6704 89
all 6705
imp 6706 89
imp 6701 6707
ind 6675
= 0 300
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 298 6714
imp 6715 89
imp 5041 6716
imp 376 6717
all 6718
all 6719
spec 6705 0 1746
= 169 17
imp 6722 89
all 6723
imp 6724 89
spec 181 5 1746
= 400 0
imp 6727 89
all 6728
imp 6729 89
imp 97 5354
imp 6730 6731
= 239 17
imp 6733 89
all 6734
imp 6735 89
= 239 5
imp 6737 89
all 6738
imp 6739 89
imp 108 6740
imp 6736 6741
all 6742
spec 125 6 1746
spec 6743 0 6744
spec 6732 5 6745
mp 376 6746 1746
spec 97 5 1746
mp 6701 6747 6748
mp 6725 6726 6749
intro 6750
dne 6751
intro 6752
intro 6753
gen 6754
gen 6755
mp 6720 6721 6756
intro 6757
intro 6758
mp 6708 6709 6759
mp 627 1746 1746
= 169 241
imp 6762 89
all 6763
imp 6764 89
imp 944 822
imp 6765 6766
all 6767
all 6768
imp 6769 89
all 6770
imp 6771 89
imp 5382 89
all 6773
imp 911 89
all 6775
imp 6776 89
= 935 300
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 298 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
all 6787
spec 455 240 1746
spec 6788 127 6789
spec 6777 5 6790
imp 5452 6433
imp 462 6792
all 6793
all 6794
imp 6795 89
all 6796
imp 6797 89
* 238 240
s 6799
= 169 6800
imp 6801 89
all 6802
imp 6803 89
* 1 6800
+ 6805 17
= 5 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6804 6811
imp 6812 89
imp 6551 6433
imp 895 6814
all 6815
all 6816
imp 6817 89
imp 6813 6818
imp 6819 89
imp 6820 89
all 6821
= 428 240
imp 6823 89
all 6824
imp 6825 89
= 59 457
imp 6827 89
all 6828
imp 6829 89
imp 2814 6830
imp 592 6831
all 6832
* 241 457
s 6834
= 169 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 17
= 5 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
= 457 937
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 934 6853
imp 6854 89
= 112 937
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 934 6860
imp 6861 89
imp 6855 6862
imp 498 6863
all 6864
all 6865
imp 6866 89
imp 6848 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 2814 6872
imp 6833 6873
imp 6826 6874
= 428 457
imp 6876 89
all 6877
imp 6878 89
= 59 494
imp 6880 89
all 6881
imp 6882 89
imp 627 6883
imp 592 6884
all 6885
= 5 5974
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 5973 6891
imp 6892 89
= 494 5445
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 5443 6898
imp 6899 89
= 112 5445
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 5443 6905
imp 6906 89
imp 6900 6907
imp 800 6908
all 6909
all 6910
imp 6911 89
imp 6893 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6371 6917
imp 6886 6918
imp 6879 6919
all 6920
= 902 808
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 806 6926
imp 6927 89
imp 6928 822
imp 800 6929
all 6930
all 6931
imp 6932 89
imp 796 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 627 6938
imp 789 6939
imp 782 6940
all 6941
all 6942
spec 838 5 1746
spec 6943 112 6944
spec 6921 17 6945
spec 6875 1 6946
mp 668 6947 1746
= 8 494
imp 6949 89
all 6950
imp 6951 89
imp 6952 6830
imp 592 6953
spec 6954 1 1746
mp 592 6955 1746
= 128 457
imp 6957 89
all 6958
imp 6959 89
= 25 240
imp 6961 89
all 6962
imp 6963 89
imp 2442 108
imp 6964 6965
spec 125 1 1746
spec 124 112 6967
spec 6966 240 6968
mp 672 6969 1746
mp 6960 6970 1746
mp 6371 6956 6971
intro 6972
intro 6973
gen 6974
mp 679 6948 6975
= 1673 127
imp 6977 89
all 6978
imp 6979 89
imp 1905 108
imp 5592 6981
spec 124 457 6967
spec 6982 112 6983
* 238 494
s 6985
= 7 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 5
= 902 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
= 8 902
imp 7000 89
all 7001
imp 7002 89
imp 6999 7003
= 8 935
imp 7005 89
all 7006
imp 7007 89
imp 944 7008
all 7009
= 8 1036
imp 7011 89
all 7012
imp 7013 89
imp 5962 7014
all 7015
all 7016
spec 843 457 1746
spec 7017 240 7018
spec 7010 17 7019
spec 7004 1 7020
mp 5382 7021 1746
mp 6952 6984 7022
mp 6980 7023 1746
mp 672 6976 7024
imp 5475 6862
imp 4805 7026
all 7027
all 7028
imp 7029 89
all 7030
imp 7031 89
spec 7030 1 1746
= 5 240
imp 7034 89
= 400 494
imp 7036 89
all 7037
imp 7038 89
= 457 6100
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 6099 7044
imp 7045 89
= 127 6100
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 6099 7051
imp 7052 89
imp 7046 7053
imp 7039 7054
= 240 5445
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 5443 7060
imp 7061 89
imp 6900 7062
imp 1116 7063
all 7064
spec 7065 5 1746
spec 7055 1 7066
mp 895 7067 1746
* 261 1036
s 7069
= 7 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 5
= 1179 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 7046
imp 7039 7084
imp 5499 6900
imp 1116 7086
all 7087
spec 7088 5 1746
spec 7085 1 7089
mp 895 7090 1746
mp 5452 7091 1746
mp 6551 7068 7092
intro 7093
spec 5595 240 5596
spec 5602 240 5603
mp 462 7096 1746
mp 4229 7095 7097
mp 7035 7098 1746
mp 895 7094 7099
mp 6433 1746 7100
intro 7101
* 6 902
s 7103
= 169 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 17
= 127 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
subst 1752 5 240 1746 1838
* 458 935
s 7119
= 7 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 5
= 1036 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
* 1022 902
s 7134
= 7 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 5
= 127 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
= 239 7120
imp 7149 89
all 7150
imp 7151 89
+ 7125 127
= 1036 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
* 1022 1036
s 7161
= 1046 7162
imp 7163 89
all 7164
imp 7165 89
* 1 7162
+ 7167 240
= 1179 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7166 7173
imp 7174 89
= 7 7162
imp 7176 89
all 7177
imp 7178 89
+ 7167 5
= 1179 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 2993
imp 7175 7188
* 1222 1179
s 7190
= 169 7191
imp 7192 89
all 7193
imp 7194 89
* 1 7191
+ 7196 17
= 1084 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
= 7 7191
imp 7205 89
all 7206
imp 7207 89
+ 7196 5
= 1084 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
imp 7216 104
imp 7204 7217
all 7218
* 261 1084
s 7220
= 169 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 17
= 1047 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
= 7 7221
imp 7235 89
all 7236
imp 7237 89
+ 7226 5
= 1047 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
imp 7246 104
imp 7234 7247
all 7248
all 7249
= 1076 329
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 327 7255
imp 7256 89
= 1076 341
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 340 7262
imp 7263 89
imp 7264 104
imp 7257 7265
all 7266
all 7267
all 7268
spec 354 935 1746
spec 7269 902 7270
spec 7250 240 7271
spec 7219 112 7272
spec 7189 1 7273
mp 7160 7274 1746
mp 7133 7275 1746
subst 7148 112 1 7276 1746
intro 7277
* 6 1036
s 7279
= 169 7280
imp 7281 89
all 7282
imp 7283 89
* 1 7280
+ 7285 17
= 1179 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7284 7291
imp 7292 89
subst 4450 240 5 7118 4511
subst 7293 5 240 7294 1746
mp 7133 7278 7295
subst 7117 240 5 7118 7296
mp 6433 1746 7297
intro 7298
mp 7035 7102 7299
intro 7300
dne 7301
intro 7302
intro 7303
gen 7304
gen 7305
mp 6795 7033 7306
intro 7307
intro 7308
mp 6817 1746 1746
intro 7310
intro 7311
mp 6819 1746 7312
intro 7313
dne 7314
mp 6817 7309 7315
intro 7316
mp 6813 1746 1746
intro 7318
intro 7319
mp 6819 1746 7320
intro 7321
dne 7322
mp 6813 7317 7323
intro 7324
mp 6820 7325 1746
mp 7032 1746 7326
intro 7327
gen 7328
mp 6822 7025 7329
intro 7330
dne 7331
mp 6798 1746 7332
intro 7333
gen 7334
mp 6774 6791 7335
intro 7336
dne 7337
mp 6772 1746 7338
intro 7339
gen 7340
mp 6673 6761 7341
intro 7342
dne 7343
intro 7344
= 25 168
imp 7346 89
all 7347
imp 7348 89
imp 186 108
imp 7349 7350
spec 124 193 6967
spec 7351 17 7352
spec 102 1 1746
mp 102 7353 7354
mp 727 7355 1746
mp 627 7345 7356
intro 7357
intro 7358
gen 7359
mp 6697 6760 7360
mp 6676 6684 7361
intro 7362
intro 7363
intro 7364
gen 7365
gen 7366
gen 7367
gen 7368
mp 877 6667 7369
intro 7370
mp 304 1746 1746
intro 7372
intro 7373
mp 306 1746 7374
intro 7375
dne 7376
+ 5 299
= 7378 127
spec 6962 299 1746
* 5 323
+ 17 7381
= 7382 1
subst 4515 127 300 1746 4678
= 25 42
spec 15 5 1746
spec 7385 299 7386
subst 7383 300 127 7384 7387
mp 7379 7380 7388
intro 7389
mp 6964 1746 7390
intro 7391
gen 7392
mp 303 7377 7393
intro 7394
dne 7395
intro 7396
gen 7397
gen 7398
gen 7399
gen 7400
mp 844 7371 7401
intro 7402
* 6 240
s 7404
* 7405 1
* 6800 17
s 7407
= 7406 7408
imp 7409 89
all 7410
imp 7411 89
imp 1471 7412
all 7413
imp 7414 89
all 7415
imp 204 676
imp 592 7417
all 7418
* 6 457
s 7420
* 7421 1
* 5369 17
s 7423
= 7422 7424
imp 7425 89
all 7426
imp 7427 89
imp 727 7428
all 7429
imp 7430 89
all 7431
imp 7432 89
imp 7419 7433
imp 668 7434
spec 744 17 1746
spec 7435 5 7436
mp 782 7437 1746
mp 789 7438 1746
= 400 6800
imp 7440 89
all 7441
imp 7442 89
+ 6805 112
= 5 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 911 6433
imp 895 7452
all 7453
all 7454
imp 7455 89
imp 7451 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
* 323 5
s 7462
* 322 240
+ 7464 17
* 7463 7465
+ 240 7466
= 7467 329
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 327 7472
imp 7473 89
* 6835 112
s 7475
* 6834 494
+ 7477 127
* 7476 7478
+ 494 7479
= 7480 808
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 806 7485
imp 7486 89
imp 815 7487
imp 800 7488
all 7489
all 7490
imp 7491 89
imp 7474 7492
imp 7493 89
s 308
* 293 127
+ 7496 5
* 7495 7497
+ 127 7498
spec 7459 7499 1746
= 25 322
imp 7501 89
all 7502
imp 7503 89
imp 121 5601
spec 175 5 1746
spec 7505 293 7506
= 128 322
imp 7508 89
all 7509
imp 7510 89
= 25 127
imp 7512 89
all 7513
imp 7514 89
= 113 240
imp 7516 89
all 7517
imp 7518 89
imp 2442 121
imp 7519 7520
imp 108 848
imp 2672 7522
all 7523
spec 125 5 1746
spec 7524 112 7525
spec 7521 293 7526
mp 7515 7527 1746
+ 5248 1
= 7529 322
imp 7530 89
all 7531
imp 7532 89
= 128 5248
imp 7534 89
all 7535
imp 7536 89
* 51 240
= 2234 7538
imp 7539 89
all 7540
imp 7541 89
+ 7538 1
= 7543 5
imp 7544 89
all 7545
imp 7546 89
imp 7547 2442
imp 7542 7548
= 1030 17
imp 7550 89
all 7551
imp 7552 89
imp 108 2495
imp 7553 7554
all 7555
spec 125 112 1746
spec 7556 5225 7557
spec 7549 293 7558
= 112 5225
imp 2993 2442
spec 110 112 1746
spec 7561 5225 7562
= 1 5248
spec 56 112 1746
refl 5225
law 7566
subst 7564 5225 112 7565 7567
mp 7560 7563 7568
mp 7537 7559 7569
= 128 127
imp 7571 89
all 7572
imp 7573 89
= 7543 246
imp 7575 89
all 7576
imp 7577 89
imp 2442 7578
imp 4856 7579
= 428 241
imp 7581 89
all 7582
imp 7583 89
+ 5263 1
= 7585 502
imp 7586 89
all 7587
imp 7588 89
imp 108 7589
imp 7584 7590
all 7591
= 7585 148
imp 7593 89
all 7594
imp 7595 89
imp 108 7596
imp 782 7597
all 7598
all 7599
spec 157 51 1746
spec 7600 168 7601
spec 7592 112 7602
spec 7580 112 7603
mp 4852 7604 4865
spec 92 112 1746
mp 7574 7605 7606
mp 7533 7570 7607
mp 7511 7528 7608
mp 7504 7507 7609
mp 327 1746 7610
* 1 7497
+ 7612 127
* 7613 294
+ 7614 5
= 7499 7615
spec 7469 7613 1746
s 759
* 7618 7465
+ 240 7619
* 1 7465
+ 7621 240
* 7622 323
+ 7623 17
= 7620 7624
* 6800 1
s 7626
* 6799 457
+ 7628 5
* 7627 7629
+ 457 7630
* 1 7629
+ 7632 457
* 7633 6800
+ 7634 5
= 7631 7635
all 7636
* 6835 1
s 7638
* 6834 17
+ 7640 5
* 7639 7641
+ 17 7642
* 1 7641
+ 7644 17
* 7645 6835
+ 7646 5
= 7643 7647
all 7648
all 7649
spec 757 293 1746
spec 7650 127 7651
spec 7637 5 7652
spec 7625 1 7653
mp 7616 7617 7654
intro 7655
mp 7471 7611 7656
intro 7657
mp 7474 1746 7658
* 802 1
= 7660 7479
imp 7661 89
all 7662
imp 7663 89
* 5937 1
= 7665 5
imp 7666 89
all 7667
imp 7668 89
+ 902 5
= 7670 5974
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 5973 7675
imp 7676 89
imp 7669 7677
imp 5981 7678
+ 7628 112
* 7408 7680
= 169 5983
imp 7682 89
all 7683
imp 7684 89
+ 5988 17
= 935 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
* 5983 1
= 7694 5
imp 7695 89
all 7696
imp 7697 89
+ 935 5
= 7699 7686
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7685 7704
imp 7705 89
imp 7698 7706
imp 7693 7707
all 7708
= 169 6559
imp 7710 89
all 7711
imp 7712 89
+ 6564 17
= 1036 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
* 6559 1
= 7722 5
imp 7723 89
all 7724
imp 7725 89
+ 1036 5
= 7727 7714
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7713 7732
imp 7733 89
imp 7726 7734
imp 7721 7735
all 7736
all 7737
= 1179 329
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 327 7743
imp 7744 89
+ 1179 5
= 7746 329
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 327 7751
imp 7752 89
imp 763 7753
imp 7745 7754
all 7755
all 7756
all 7757
spec 777 457 1746
spec 7758 240 7759
spec 7738 5 7760
spec 7709 1 7761
spec 7679 7681 7762
mp 815 7763 1746
= 7660 7476
imp 7765 89
all 7766
imp 7767 89
* 458 494
s 7769
* 7770 127
s 7771
= 7665 7772
imp 7773 89
all 7774
imp 7775 89
* 7772 5
= 7665 7777
imp 7778 89
all 7779
imp 7780 89
imp 7776 7781
= 7694 17
imp 7783 89
all 7784
imp 7785 89
= 7694 69
imp 7787 89
all 7788
imp 7789 89
imp 7786 7790
all 7791
spec 612 7405 1746
spec 7792 7408 7793
spec 7782 7680 7794
* 6 494
s 7796
* 7797 1
= 7798 7772
imp 7799 89
all 7800
imp 7801 89
imp 2490 7802
spec 7803 5 1746
mp 800 7804 1746
mp 7768 7795 7805
mp 7664 7764 7806
intro 7807
intro 7808
gen 7809
gen 7810
mp 7491 7659 7811
intro 7812
mp 7494 7500 7813
intro 7814
mp 7461 1746 7815
intro 7816
gen 7817
mp 7416 7439 7818
intro 7819
dne 7820
intro 7821
intro 7822
intro 7823
gen 7824
gen 7825
gen 7826
gen 7827
mp 839 7403 7828
intro 7829
mp 327 1746 1746
intro 7831
intro 7832
mp 335 1746 7833
intro 7834
dne 7835
mp 327 1746 7836
mp 333 1746 1746
intro 7838
intro 7839
mp 335 1746 7840
intro 7841
dne 7842
+ 457 17
= 7844 7444
imp 7845 89
all 7846
imp 7847 89
= 7626 17
imp 7849 89
all 7850
+ 6840 127
= 1474 7852
imp 7853 89
all 7854
imp 7855 89
* 8 6800
+ 7857 112
= 7844 7858
spec 7854 8 1746
* 18 6835
+ 7861 127
= 2794 7862
* 5 6800
+ 7864 112
subst 4336 457 7865 1746 4445
* 17 6835
+ 7867 127
+ 7868 1
= 7869 7862
= 1 112
* 6835 5
= 1 7872
refl 7626
law 7874
subst 7873 7626 17 1746 7875
refl 17
law 7877
subst 7871 17 7626 7876 7878
+ 7868 7872
= 7880 1
* 127 240
* 1 7882
* 5 7882
+ 3019 112
+ 7884 7885
+ 5 7886
+ 4447 7887
+ 7883 7888
+ 1 7889
= 1 7862
= 7862 1
+ 7884 3019
+ 5 7893
+ 4447 7894
+ 7883 7895
+ 1 7896
+ 7897 112
* 240 457
* 5 7899
* 17 7899
+ 7901 3021
+ 17 7902
+ 4086 7903
+ 7900 7904
+ 5 7905
+ 7906 127
= 7907 1
+ 7896 112
+ 1 7909
+ 7905 127
+ 5 7911
= 7912 8
= 7911 1
+ 7895 112
+ 7883 7915
+ 7904 127
+ 7900 7917
+ 7900 1
= 7918 7919
= 7917 1
+ 7894 112
+ 4447 7922
+ 7903 127
+ 4086 7924
+ 4086 1
= 7925 7926
= 7924 1
+ 7893 112
+ 5 7929
+ 7902 127
+ 17 7931
= 7932 25
+ 7902 1
+ 3021 1
+ 7901 7935
= 7934 7936
* 457 494
* 112 7938
+ 7939 5
+ 7940 1
+ 7939 8
= 7941 7942
all 7943
spec 23 7884 1746
spec 7944 3019 7945
spec 7937 112 7946
refl 7930
law 7948
subst 7933 7929 7886 7947 7949
+ 7903 1
+ 17 7934
= 7951 7952
+ 112 8
= 159 7954
all 7955
spec 23 5 1746
spec 7956 7893 7957
spec 7953 112 7958
subst 7928 7930 7887 7950 7959
refl 7923
law 7961
subst 7927 7922 7887 7960 7962
+ 7904 1
+ 4086 7951
= 7964 7965
+ 4088 5
+ 7967 1
+ 4088 8
= 7968 7969
all 7970
spec 23 4447 1746
spec 7971 7894 7972
spec 7966 112 7973
subst 7921 7923 7888 7963 7974
refl 7916
law 7976
subst 7920 7915 7888 7975 7977
+ 7905 1
+ 7900 7964
= 7979 7980
* 17 7938
+ 7982 5
+ 7983 1
+ 7982 8
= 7984 7985
all 7986
spec 23 7883 1746
spec 7987 7895 7988
spec 7981 112 7989
subst 7914 7916 7889 7978 7990
refl 7910
law 7992
subst 7913 7909 7889 7991 7993
+ 7906 1
+ 5 7979
= 7995 7996
spec 23 1 1746
spec 22 7896 7998
spec 7997 112 7999
subst 7908 7910 7890 7994 8000
= 7862 4653
= 7861 1
+ 7882 240
+ 51 8004
* 13 8005
+ 5 17
+ 7899 457
+ 51 8008
* 8007 8009
= 8010 1
+ 7883 4447
+ 1 8012
+ 8013 7894
+ 7900 4086
+ 5 8015
+ 8016 7903
= 8017 1
+ 8012 7894
+ 1 8019
+ 8015 7903
+ 5 8021
= 8022 8
+ 8015 1
+ 7900 7926
= 8024 8025
spec 7987 4447 7988
spec 8026 7894 8027
refl 8020
law 8029
subst 8023 8019 7896 8028 8030
+ 8016 1
+ 5 8024
= 8032 8033
spec 22 8012 7998
spec 8034 7894 8035
subst 8018 8020 7897 8031 8036
* 1 8005
* 5 8005
+ 8038 8039
* 5 8009
* 17 8009
+ 8041 8042
= 8043 1
+ 8013 8039
+ 8016 8042
= 8046 8032
= 8042 1
* 5 51
* 5 8004
+ 8049 8050
* 17 51
* 17 8008
+ 8052 8053
= 8054 1
+ 5 8050
+ 17 8053
= 8057 25
+ 7899 1
* 17 8059
+ 7901 70
= 8060 8061
* 112 8
+ 148 601
= 8063 8064
all 8065
spec 74 5 1746
spec 8066 7882 8067
spec 8062 240 8068
refl 8056
law 8070
subst 8058 8050 7893 8069 8071
+ 1 8053
= 8054 8073
spec 53 5 1746
refl 8051
law 8076
subst 8074 8049 5 8075 8077
subst 8055 8056 7894 8072 8078
* 17 428
+ 8052 70
= 8080 8081
spec 8066 51 8067
spec 8082 8004 8083
subst 8048 8051 7894 8079 8084
refl 8045
law 8086
subst 8047 8039 7894 8085 8087
+ 1 8042
= 8043 8089
= 8041 1
* 1 8004
+ 52 8092
* 5 8008
+ 8049 8094
= 8095 1
+ 1 8092
+ 5 8094
= 8098 8
* 5 8059
+ 7900 59
= 8100 8101
spec 74 1 1746
spec 73 7882 8103
spec 8102 240 8104
refl 8097
law 8106
subst 8099 8092 8012 8105 8107
+ 1 8094
= 8095 8109
spec 53 1 1746
refl 8093
law 8112
subst 8110 52 1 8111 8113
subst 8096 8097 8013 8108 8114
* 5 428
+ 8049 59
= 8116 8117
spec 73 51 8103
spec 8118 8004 8119
subst 8091 8093 8013 8115 8120
refl 8040
law 8122
subst 8090 8038 8013 8121 8123
subst 8044 8045 8014 8088 8124
* 8007 1
+ 59 70
= 8126 8127
spec 80 1 1746
spec 79 5 8129
spec 8128 8005 8130
subst 8011 8040 8014 8125 8131
subst 8011 8014 7897 8037 8132
* 13 6800
* 8007 6835
= 8135 8126
= 6835 1
+ 8004 51
+ 8008 51
= 8139 1
+ 51 240
+ 7882 8141
+ 7899 428
+ 51 8059
= 8143 8144
+ 7938 8
+ 7938 1
+ 5 8147
= 8146 8148
all 8149
spec 34 7882 1746
spec 8150 51 8151
spec 8145 240 8152
+ 240 51
+ 7882 8154
+ 457 51
+ 7899 8156
= 8157 8059
+ 1 457
= 1030 8159
spec 15 240 1746
spec 8160 51 8161
refl 8155
law 8163
subst 8158 8154 8141 8162 8164
+ 8008 1
+ 7899 1030
= 8166 8167
+ 7938 5
+ 8169 1
= 8170 8146
all 8171
spec 23 7882 1746
spec 8172 240 8173
spec 8168 51 8174
subst 8140 8155 8142 8165 8175
subst 8140 8142 8005 8153 8176
s 8004
= 1 8139
+ 8004 0
s 8180
+ 8008 0
s 8182
= 8183 193
add0 8004
law 8185
refl 8181
law 8187
subst 8184 8180 8004 8186 8188
addS 8004 0
law 8190
subst 8140 8181 8178 8189 8191
refl 8138
law 8193
subst 8179 8138 8178 8192 8194
= 6835 193
= 6834 1
+ 51 127
* 8198 240
* 8141 457
= 8200 1
+ 240 7882
spec 8160 7882 8161
+ 7538 7882
* 51 457
+ 8205 7899
+ 1 7899
= 8206 8207
spec 56 240 1746
refl 8204
law 8210
subst 8208 7538 240 8209 8211
* 8141 1
* 240 1
+ 55 8214
= 8213 8215
* 2717 1
+ 55 59
= 8217 8218
all 8219
spec 80 51 1746
spec 8220 127 8221
spec 8216 240 8222
subst 8201 8204 8202 8212 8223
subst 8201 8202 8004 8203 8224
= 6834 3012
= 241 1
+ 127 51
= 2234 4658
spec 15 127 1746
spec 8229 51 8230
= 1 8154
= 8154 1
+ 127 0
s 8234
+ 240 0
s 8236
= 8237 193
add0 127
law 8239
refl 8235
law 8241
subst 8238 8234 127 8240 8242
addS 127 0
law 8244
subst 8233 8235 238 8243 8245
refl 8228
law 8247
subst 8232 8228 238 8246 8248
subst 8227 8228 8198 8231 8249
refl 6799
law 8251
subst 8226 238 8198 8250 8252
subst 8197 8199 8004 8225 8253
refl 6800
law 8255
subst 8196 6799 8004 8254 8256
subst 8137 8178 8138 8195 8257
subst 8137 8138 8005 8177 8258
refl 8134
law 8260
subst 8136 6800 8005 8259 8261
= 7861 6840
spec 7385 1 7386
refl 7857
law 8265
subst 8263 8 13 8264 8266
subst 8003 8134 8006 8262 8267
subst 8003 8006 7897 8133 8268
refl 7858
law 8270
subst 8002 7857 7897 8269 8271
subst 7892 7898 7890 8001 8272
subst 7891 7858 7890 8273 8271
+ 7887 8013
+ 3021 127
+ 7901 8276
+ 17 8277
+ 8278 8016
= 8279 1
+ 4447 7886
+ 7883 8281
+ 1 8282
+ 5 8283
+ 4086 8277
+ 7900 8285
+ 5 8286
+ 17 8287
= 8288 1
+ 5 8282
+ 1 8290
+ 17 8286
+ 5 8292
= 8293 8
= 8292 1
+ 5 8281
+ 7883 8296
+ 17 8285
+ 7900 8298
= 8299 7919
+ 17 7926
+ 4086 25
= 8301 8302
+ 5 113
= 7954 8304
all 8305
spec 34 5 1746
spec 8306 4447 8307
spec 8303 7886 8308
refl 8297
law 8310
subst 8300 8296 7888 8309 8311
+ 17 7919
+ 7900 25
= 8313 8314
spec 8306 7883 8307
spec 8315 8281 8316
subst 8295 8297 7889 8312 8317
refl 8291
law 8319
subst 8294 8290 7889 8318 8320
spec 8306 1 8307
spec 32 8282 8322
subst 8289 8291 7890 8321 8323
+ 7886 8013
+ 5 8325
+ 8277 8016
+ 17 8327
= 8328 25
= 8327 1
+ 4447 7885
+ 7883 8331
+ 1 8332
+ 7884 8333
+ 4086 8276
+ 7900 8335
+ 5 8336
+ 7901 8337
= 8338 1
+ 7884 8332
+ 1 8340
+ 7901 8336
+ 5 8342
= 8343 8
= 8342 1
+ 7884 8331
+ 7883 8346
+ 7901 8335
+ 7900 8348
= 8349 7919
+ 7901 7926
+ 7901 1
+ 4086 8352
= 8351 8353
+ 7939 1
+ 5 8355
= 7942 8356
all 8357
spec 34 7884 1746
spec 8358 4447 8359
spec 8354 7885 8360
refl 8347
law 8362
subst 8350 8346 8281 8361 8363
+ 7901 7919
+ 7900 8352
= 8365 8366
spec 8358 7883 8359
spec 8367 8331 8368
subst 8345 8347 8282 8364 8369
refl 8341
law 8371
subst 8344 8340 8282 8370 8372
+ 7901 8
+ 5 8352
= 8374 8375
spec 8358 1 8359
spec 8376 8332 8377
subst 8339 8341 8283 8373 8378
+ 7885 8013
+ 7884 8380
+ 8276 8016
+ 7901 8382
= 8383 8352
= 8382 1
+ 4447 112
+ 7883 8386
+ 1 8387
+ 3019 8388
+ 4086 127
+ 7900 8390
+ 5 8391
+ 3021 8392
= 8393 1
+ 3019 8387
+ 1 8395
+ 3021 8391
+ 5 8397
= 8398 8
= 8397 1
+ 3019 8386
+ 7883 8401
+ 3021 8390
+ 7900 8403
= 8404 7919
+ 3021 7926
+ 4086 7935
= 8406 8407
* 112 494
+ 8409 8
+ 8409 1
+ 5 8411
= 8410 8412
all 8413
spec 34 3019 1746
spec 8414 4447 8415
spec 8408 112 8416
refl 8402
law 8418
subst 8405 8401 8331 8417 8419
+ 3021 7919
+ 7900 7935
= 8421 8422
spec 8414 7883 8415
spec 8423 8386 8424
subst 8400 8402 8332 8420 8425
refl 8396
law 8427
subst 8399 8395 8332 8426 8428
+ 3021 8
+ 5 7935
= 8430 8431
spec 8414 1 8415
spec 8432 8387 8433
subst 8394 8396 8333 8429 8434
+ 112 8013
+ 3019 8436
+ 127 8016
+ 3021 8438
= 8439 7935
= 8438 1
+ 112 8012
+ 1 8442
+ 127 8015
+ 5 8444
= 8445 8
= 8444 1
+ 112 4447
+ 7883 8448
+ 127 4086
+ 7900 8450
= 8451 7919
= 128 4653
spec 15 112 1746
spec 8453 4447 8454
refl 8449
law 8456
subst 8452 8448 8386 8455 8457
+ 127 7919
+ 7900 128
= 8459 8460
+ 240 8
+ 5 2234
= 8462 8463
all 8464
spec 34 112 1746
spec 8465 7883 8466
spec 8461 4447 8467
subst 8447 8449 8387 8458 8468
refl 8443
law 8470
subst 8446 8442 8387 8469 8471
+ 127 8
+ 5 128
= 8473 8474
spec 8465 1 8466
spec 8475 8012 8476
subst 8441 8443 8388 8472 8477
refl 8437
law 8479
subst 8440 8436 8388 8478 8480
+ 8276 1
+ 3021 128
= 8482 8483
+ 8409 5
+ 8485 1
= 8486 8410
all 8487
spec 23 3019 1746
spec 8488 112 8489
spec 8484 8013 8490
subst 8385 8437 8389 8481 8491
subst 8385 8389 8333 8435 8492
refl 8381
law 8494
subst 8384 8380 8333 8493 8495
+ 8277 1
+ 7901 8482
= 8497 8498
spec 7944 7885 7945
spec 8499 8013 8500
subst 8330 8381 8334 8496 8501
subst 8330 8334 8283 8379 8502
refl 8326
law 8504
subst 8329 8325 8283 8503 8505
+ 8278 1
+ 17 8497
= 8507 8508
spec 7956 7886 7957
spec 8509 8013 8510
subst 8280 8326 8284 8506 8511
subst 8280 8284 7890 8324 8512
+ 7887 7626
+ 8278 7872
= 8515 8507
= 7872 1
* 8005 1
* 8009 5
= 8519 1
* 8004 1
+ 55 8521
* 8008 5
+ 358 8523
= 8524 1
+ 1 8521
+ 5 8523
= 8527 8
= 8523 1
* 7882 1
+ 8530 8214
* 7899 5
+ 8532 4094
= 8533 1
+ 7883 8214
+ 7900 4094
= 8536 7919
spec 3013 1 3014
refl 8535
law 8539
subst 8537 8214 4447 8538 8540
+ 1 4094
= 8533 8542
= 8532 1
* 127 4447
* 240 4086
= 8546 1
* 1 127
* 8548 240
* 3019 1
* 5 8214
= 8550 8551
spec 86 1 1746
spec 85 127 8553
spec 8552 240 8554
* 1840 240
* 3032 457
= 8557 3012
= 8214 4447
spec 66 127 1746
spec 8559 1 8560
refl 8556
law 8562
subst 8558 1840 8548 8561 8563
= 1 8557
* 3032 1
* 240 59
= 8566 8567
* 4094 1
* 457 59
= 8569 8570
all 8571
spec 86 127 1746
spec 8572 1 8573
spec 8568 240 8574
subst 8565 8556 8545 8575 8563
subst 8547 8556 8549 8564 8576
subst 8547 8549 7883 8555 8577
* 127 8214
* 240 4094
= 8580 8214
refl 8579
law 8582
subst 8581 8214 4447 8538 8583
* 7899 1
* 240 2985
= 8585 8586
spec 8572 240 8573
spec 8587 1 8588
subst 8544 8579 8545 8584 8589
subst 8544 8545 7883 8578 8590
refl 8531
law 8592
subst 8543 8530 7883 8591 8593
subst 8534 8535 8012 8541 8594
* 8008 1
+ 8585 2985
= 8596 8597
* 8169 1
* 7938 1
+ 8600 59
= 8599 8601
all 8602
spec 80 7882 1746
spec 8603 240 8604
spec 8598 1 8605
subst 8529 8531 8012 8595 8606
refl 8526
law 8608
subst 8528 8521 8012 8607 8609
+ 1 8523
= 8524 8611
spec 56 1 1746
refl 8522
law 8614
subst 8612 55 1 8613 8615
subst 8525 8526 8013 8610 8616
* 8009 1
+ 55 8596
= 8618 8619
spec 8220 8004 8221
spec 8620 1 8621
subst 8520 8522 8013 8617 8622
= 7872 64
subst 8624 6800 8005 8259 7875
subst 8517 8518 8013 8623 8625
refl 8514
law 8627
subst 8516 7626 8013 8626 8628
+ 1 7872
= 7880 8630
= 7868 1
= 7868 4653
= 7867 1
= 7867 70
refl 7864
law 8636
subst 8635 6800 8005 8259 8637
subst 8634 8039 7894 8085 8638
refl 7865
law 8640
subst 8633 7864 7894 8639 8641
subst 8632 7922 7887 7960 8642
+ 7865 7626
refl 8644
law 8645
subst 8631 7865 7887 8643 8646
subst 7881 8514 8275 8629 8647
subst 7881 8275 7890 8513 8648
subst 7881 7890 7858 8274 8649
subst 7870 7626 17 7879 8650
subst 7863 7865 457 7866 8651
mp 7859 7860 8652
intro 8653
mp 7856 1746 8654
intro 8655
gen 8656
mp 7851 1746 8657
intro 8658
dne 8659
mp 7848 1746 8660
intro 8661
gen 8662
mp 332 7843 8663
intro 8664
dne 8665
mp 768 7837 8666
intro 8667
intro 8668
intro 8669
gen 8670
gen 8671
gen 8672
gen 8673
gen 8674
mp 778 7830 8675
intro 8676
+ 1750 17
* 878 8678
+ 112 8679
= 8680 1
* 5 112
* 1 8682
* 1 3004
* 112 112
* 17 8685
* 1 8686
+ 17 3004
+ 5 8688
+ 8687 8689
+ 8684 8690
+ 8683 8691
+ 64 8692
* 5 8678
+ 8694 112
* 8695 238
+ 8696 17
= 1 8697
= 8697 1
+ 8687 8688
+ 8684 8700
+ 8683 8701
+ 64 8702
+ 8703 5
* 17 127
* 5 8705
* 112 127
* 5 8707
* 127 127
* 112 8709
* 5 8710
+ 112 8707
+ 8711 8712
+ 8708 8713
+ 8706 8714
+ 3002 8715
+ 8716 17
= 8717 1
+ 8702 5
+ 64 8719
+ 8715 17
+ 3002 8721
+ 3002 1
= 8722 8723
= 8721 1
+ 8701 5
+ 8683 8726
+ 8714 17
+ 8706 8728
+ 8706 1
= 8729 8730
= 8728 1
+ 8700 5
+ 8684 8733
+ 8713 17
+ 8708 8735
+ 8708 1
= 8736 8737
= 8735 1
+ 8688 5
+ 8687 8740
+ 8712 17
+ 8711 8742
+ 8711 1
= 8743 8744
= 8742 1
+ 5 3004
+ 17 8747
+ 112 25
+ 17 113
= 8749 8750
all 8475
spec 34 17 1746
spec 8752 5 8753
spec 8751 3004 8754
+ 3004 5
+ 17 8756
+ 8707 17
+ 112 8758
= 8759 113
+ 8707 1
+ 1 8707
= 8761 8762
spec 15 3004 1746
spec 8763 5 8764
refl 8757
law 8766
subst 8760 8756 8747 8765 8767
+ 8712 1
+ 112 8761
= 8769 8770
+ 6291 1
= 8772 8473
all 8773
spec 23 17 1746
spec 8774 3004 8775
spec 8771 5 8776
subst 8746 8757 8748 8768 8777
subst 8746 8748 8689 8755 8778
refl 8741
law 8780
subst 8745 8740 8689 8779 8781
+ 8713 1
+ 8711 8769
= 8783 8784
* 240 240
* 127 8786
* 17 8787
+ 8788 5
+ 8789 1
+ 8788 8
= 8790 8791
all 8792
spec 23 8687 1746
spec 8793 8688 8794
spec 8785 5 8795
subst 8739 8741 8690 8782 8796
refl 8734
law 8798
subst 8738 8733 8690 8797 8799
+ 8714 1
+ 8708 8783
= 8801 8802
* 17 7882
+ 8804 5
+ 8805 1
+ 8804 8
= 8806 8807
all 8808
spec 23 8684 1746
spec 8809 8700 8810
spec 8803 5 8811
subst 8732 8734 8691 8800 8812
refl 8727
law 8814
subst 8731 8726 8691 8813 8815
+ 8715 1
+ 8706 8801
= 8817 8818
* 112 240
* 17 8820
+ 8821 5
+ 8822 1
+ 8821 8
= 8823 8824
all 8825
spec 23 8683 1746
spec 8826 8701 8827
spec 8819 5 8828
subst 8725 8727 8692 8816 8829
refl 8720
law 8831
subst 8724 8719 8692 8830 8832
+ 8716 1
+ 3002 8817
= 8834 8835
+ 8756 1
+ 3004 8
= 8837 8838
all 8839
spec 23 64 1746
spec 8840 8702 8841
spec 8836 5 8842
subst 8718 8720 8693 8833 8843
= 8697 42
= 8696 1
+ 8684 17
+ 64 8847
+ 51 112
* 8848 8849
+ 8708 112
+ 3002 8851
* 8852 8198
= 8853 1
+ 64 8683
+ 8855 8701
+ 3002 8706
+ 8857 1
+ 3002 8730
= 8858 8859
spec 8840 8683 8841
spec 8860 8701 8861
* 64 8849
* 8847 8849
+ 8863 8864
* 3002 8198
* 8851 8198
+ 8866 8867
= 8868 1
+ 8855 8864
+ 8857 8867
= 8871 8858
= 8867 1
+ 8684 8687
+ 8874 8688
+ 8708 8711
+ 8876 1
+ 8708 8744
= 8877 8878
spec 8809 8687 8810
spec 8879 8688 8880
* 8684 8849
* 17 8849
+ 8882 8883
* 8708 8198
* 112 8198
+ 8885 8886
= 8887 1
+ 8874 8883
+ 8876 8886
= 8890 8877
= 8886 1
+ 8052 3004
* 112 51
+ 8894 8707
= 8895 8762
spec 53 17 1746
refl 8893
law 8898
subst 8896 8052 17 8897 8899
* 112 428
+ 8894 601
= 8901 8902
* 127 8
* 127 5
+ 8905 1840
= 8904 8906
all 8907
spec 74 17 1746
spec 8908 51 8909
spec 8903 112 8910
subst 8892 8893 8688 8900 8911
refl 8889
law 8913
subst 8891 8883 8688 8912 8914
+ 1 8886
= 8887 8916
= 8885 1
* 8684 51
* 8684 112
+ 8919 8920
* 8708 51
* 8708 127
+ 8922 8923
= 8924 1
+ 8684 8920
+ 8708 8923
= 8927 8737
= 8923 1
* 3004 112
* 1 8930
* 8707 127
* 5 8932
= 8933 59
* 8707 1
* 112 1840
= 8935 8936
* 8905 1
* 127 59
= 8938 8939
all 8940
spec 86 17 1746
spec 8941 112 8942
spec 8937 112 8943
refl 8931
law 8945
subst 8934 8930 8686 8944 8946
* 8708 1
* 5 8935
= 8948 8949
spec 85 3004 8553
spec 8950 112 8951
subst 8929 8931 8687 8947 8952
refl 8926
law 8954
subst 8928 8920 8687 8953 8955
+ 1 8923
= 8924 8957
spec 53 8684 1746
refl 8921
law 8960
subst 8958 8919 8684 8959 8961
subst 8925 8926 8874 8956 8962
* 8708 428
+ 8922 8948
= 8964 8965
* 8804 8
* 8804 5
* 8804 1
+ 8968 8969
= 8967 8970
all 8971
spec 74 8684 1746
spec 8972 51 8973
spec 8966 112 8974
subst 8918 8921 8874 8963 8975
refl 8884
law 8977
subst 8917 8882 8874 8976 8978
subst 8888 8889 8875 8915 8979
* 8851 1
+ 8948 601
= 8981 8982
* 8805 1
+ 8969 59
= 8984 8985
all 8986
spec 80 8684 1746
spec 8987 17 8988
spec 8983 8849 8989
subst 8873 8884 8875 8980 8990
subst 8873 8875 8701 8881 8991
refl 8870
law 8993
subst 8872 8864 8701 8992 8994
+ 1 8867
= 8868 8996
= 8866 1
* 64 51
* 64 112
+ 8999 9000
* 3002 51
* 3002 127
+ 9002 9003
= 9004 1
+ 64 9000
+ 3002 9003
= 9007 8723
* 3002 1
* 5 70
= 9009 9010
spec 85 5 8553
spec 9011 112 9012
refl 9006
law 9014
subst 9008 9000 8683 9013 9015
+ 1 9003
= 9004 9017
spec 53 64 1746
refl 9001
law 9020
subst 9018 8999 64 9019 9021
subst 9005 9006 8855 9016 9022
* 3002 428
+ 9002 9009
= 9024 9025
* 3004 8
* 3004 5
+ 9028 3068
= 9027 9029
all 9030
spec 74 64 1746
spec 9031 51 9032
spec 9026 112 9033
subst 8998 9001 8855 9023 9034
refl 8865
law 9036
subst 8997 8863 8855 9035 9037
subst 8869 8870 8856 8995 9038
* 8852 1
+ 9009 8981
= 9040 9041
* 8756 1
+ 3068 59
= 9043 9044
all 9045
spec 80 64 1746
spec 9046 8847 9047
spec 9042 8849 9048
subst 8854 8865 8856 9039 9049
subst 8854 8856 8703 8862 9050
* 8848 261
* 8852 238
= 9053 9040
= 238 1
+ 112 51
spec 8453 51 8454
= 1 8228
= 8228 1
+ 112 0
s 9060
= 8235 193
add0 112
law 9063
refl 9061
law 9065
subst 9062 9060 112 9064 9066
addS 112 0
law 9068
subst 9059 9061 261 9067 9069
refl 9056
law 9071
subst 9058 9056 261 9070 9072
subst 9055 9056 8849 9057 9073
refl 9052
law 9075
subst 9054 261 8849 9074 9076
* 1 238
= 8696 9078
= 8695 1
+ 64 8684
+ 9081 17
+ 3002 8708
+ 9083 1
+ 3002 8737
= 9084 9085
spec 8840 8684 8841
spec 9086 17 9087
= 8695 2794
= 8694 1
* 1 8747
* 5 25
+ 3002 59
= 9092 9093
spec 73 5 8103
spec 9094 3004 9095
= 8694 59
= 8678 1
= 8678 42
= 1840 8548
spec 66 112 1746
spec 9100 17 9101
refl 747
law 9103
subst 9099 657 3004 9102 9104
subst 9098 8756 8747 8765 9105
refl 750
law 9107
subst 9097 747 8747 9106 9108
subst 9090 9091 9081 9096 9109
refl 751
law 9111
subst 9089 750 9081 9110 9112
subst 9080 9082 8848 9088 9113
refl 752
law 9115
subst 9079 751 8848 9114 9116
subst 8846 9052 8850 9077 9117
subst 8846 8850 8703 9051 9118
refl 753
law 9120
subst 8845 752 8703 9119 9121
subst 8699 8704 8693 8844 9122
subst 8698 753 8693 9123 9121
+ 8687 8747
+ 8684 9125
+ 8683 9126
+ 64 9127
+ 17 9128
+ 17 8707
+ 8711 9130
+ 8708 9131
+ 8706 9132
+ 3002 9133
+ 112 9134
= 9135 1
+ 17 9127
+ 64 9137
+ 112 9133
+ 3002 9139
= 9140 8723
= 9139 1
+ 17 9126
+ 8683 9143
+ 112 9132
+ 8706 9145
= 9146 8730
= 9145 1
+ 17 9125
+ 8684 9149
+ 112 9131
+ 8708 9151
= 9152 8737
= 9151 1
+ 8687 8748
+ 112 9130
+ 8711 9156
= 9157 8744
refl 9155
law 9159
subst 9158 8748 8689 8755 9160
+ 112 8744
+ 8711 113
= 9162 9163
spec 8752 8687 8753
spec 9164 8747 9165
subst 9154 9155 8690 9161 9166
refl 9150
law 9168
subst 9153 9149 8690 9167 9169
+ 112 8737
+ 8708 113
= 9171 9172
spec 8752 8684 8753
spec 9173 9125 9174
subst 9148 9150 8691 9170 9175
refl 9144
law 9177
subst 9147 9143 8691 9176 9178
+ 112 8730
+ 8706 113
= 9180 9181
spec 8752 8683 8753
spec 9182 9126 9183
subst 9142 9144 8692 9179 9184
refl 9138
law 9186
subst 9141 9137 8692 9185 9187
+ 112 8723
+ 3002 113
= 9189 9190
spec 8752 64 8753
spec 9191 9127 9192
subst 9136 9138 8693 9188 9193
= 8680 113
= 8679 1
+ 1 3036
+ 51 9197
* 9198 8747
* 5 127
+ 5 9200
+ 51 9201
* 9202 9130
= 9203 1
+ 8683 8874
+ 64 9205
+ 8747 9206
+ 8706 8876
+ 3002 9208
+ 9130 9209
= 9210 1
+ 8687 3004
+ 8684 9212
+ 8683 9213
+ 64 9214
+ 5 9215
+ 8711 8707
+ 8708 9217
+ 8706 9218
+ 3002 9219
+ 17 9220
= 9221 1
+ 5 9214
+ 64 9223
+ 17 9219
+ 3002 9225
= 9226 8723
= 9225 1
+ 5 9213
+ 8683 9229
+ 17 9218
+ 8706 9231
= 9232 8730
= 9231 1
+ 5 9212
+ 8684 9235
+ 17 9217
+ 8708 9237
= 9238 8737
+ 17 8744
+ 8711 25
= 9240 9241
spec 8306 8687 8307
spec 9242 3004 9243
refl 9236
law 9245
subst 9239 9235 9125 9244 9246
+ 17 8737
+ 8708 25
= 9248 9249
spec 8306 8684 8307
spec 9250 9212 9251
subst 9234 9236 9126 9247 9252
refl 9230
law 9254
subst 9233 9229 9126 9253 9255
+ 17 8730
+ 8706 25
= 9257 9258
spec 8306 8683 8307
spec 9259 9213 9260
subst 9228 9230 9127 9256 9261
refl 9224
law 9263
subst 9227 9223 9127 9262 9264
+ 17 8723
+ 3002 25
= 9266 9267
spec 8306 64 8307
spec 9268 9214 9269
subst 9222 9224 9128 9265 9270
+ 3004 9206
+ 5 9272
+ 8707 9209
+ 17 9274
= 9275 25
= 9274 1
+ 3004 9205
+ 64 9278
+ 8707 9208
+ 3002 9280
= 9281 8723
= 9280 1
+ 3004 8874
+ 8683 9284
+ 8707 8876
+ 8706 9286
= 9287 8730
= 9286 1
+ 3004 8687
+ 8684 9290
+ 8707 8711
+ 8708 9292
= 9293 8737
spec 8763 8687 8764
refl 9291
law 9296
subst 9294 9290 9212 9295 9297
+ 8707 8737
+ 8708 8761
= 9299 9300
+ 7882 8
+ 7882 1
+ 5 9303
= 9302 9304
all 9305
spec 34 3004 1746
spec 9306 8684 9307
spec 9301 8687 9308
subst 9289 9291 9213 9298 9309
refl 9285
law 9311
subst 9288 9284 9213 9310 9312
+ 8707 8730
+ 8706 8761
= 9314 9315
spec 9306 8683 9307
spec 9316 8874 9317
subst 9283 9285 9214 9313 9318
refl 9279
law 9320
subst 9282 9278 9214 9319 9321
+ 8707 8723
+ 3002 8761
= 9323 9324
spec 9306 64 9307
spec 9325 9205 9326
subst 9277 9279 9215 9322 9327
refl 9273
law 9329
subst 9276 9272 9215 9328 9330
+ 9130 1
+ 17 8761
= 9332 9333
spec 7956 3004 7957
spec 9334 9206 9335
subst 9211 9273 9216 9331 9336
subst 9211 9216 9128 9271 9337
* 51 8747
* 9197 8747
+ 9339 9340
* 51 9130
* 9201 9130
+ 9342 9343
= 9344 1
+ 8747 9340
+ 9130 9343
= 9347 9332
= 9343 1
+ 8683 8687
+ 9081 9350
+ 8706 8711
+ 9083 9352
= 9353 1
+ 8684 9350
+ 64 9355
+ 8708 9352
+ 3002 9357
= 9358 8723
+ 8708 8730
+ 8706 8737
= 9360 9361
+ 8804 1
+ 5 9363
= 8807 9364
all 9365
spec 34 8684 1746
spec 9366 8683 9367
spec 9362 8687 9368
refl 9356
law 9370
subst 9359 9355 9205 9369 9371
spec 9086 9350 9087
subst 9354 9356 9206 9372 9373
* 3036 8747
+ 9091 9375
* 5 9130
* 9200 9130
+ 9377 9378
= 9379 1
+ 9081 9375
+ 9083 9378
= 9382 9084
= 9378 1
* 3036 5
* 3036 3004
+ 9385 9386
* 9200 17
* 9200 8707
+ 9388 9389
= 9390 1
+ 8683 9386
+ 8706 9389
= 9393 8730
= 9389 1
* 112 3004
* 1 9396
* 127 8707
* 5 9398
= 9399 59
= 9398 1
* 657 112
* 1750 127
= 9403 8548
refl 9402
law 9405
subst 9404 657 3004 9102 9406
= 1 9403
* 1750 1
* 127 601
= 9409 9410
all 8568
spec 86 112 1746
spec 9412 17 9413
spec 9411 112 9414
subst 9408 9402 9396 9415 9406
subst 9401 9402 8930 9407 9416
subst 9401 8930 8686 8944 9417
refl 9397
law 9419
subst 9400 9396 8686 9418 9420
* 9200 1
* 5 1840
= 9422 9423
spec 85 112 8553
spec 9424 3004 9425
subst 9395 9397 8687 9421 9426
refl 9392
law 9428
subst 9394 9386 8687 9427 9429
+ 1 9389
= 9390 9431
= 9388 1
* 1 148
* 5 146
= 9435 59
spec 9100 5 9101
refl 9434
law 9438
subst 9436 148 8682 9437 9439
spec 9424 5 9425
subst 9433 9434 8683 9440 9441
refl 9387
law 9443
subst 9432 9385 8683 9442 9444
subst 9391 9392 9350 9430 9445
* 9200 25
+ 9388 9422
= 9447 9448
* 2997 8
* 2997 5
* 2997 1
+ 9451 9452
= 9450 9453
all 9454
spec 74 3036 1746
spec 9455 5 9456
spec 9449 3004 9457
subst 9384 9387 9350 9446 9458
refl 9381
law 9460
subst 9383 9375 9350 9459 9461
+ 1 9378
= 9379 9463
refl 9376
law 9465
subst 9464 9091 9081 9096 9466
subst 9380 9381 9351 9462 9467
* 9201 1
+ 59 9422
= 9469 9470
spec 79 3036 8129
spec 9471 8747 9472
subst 9349 9376 9351 9468 9473
subst 9349 9351 9206 9374 9474
refl 9346
law 9476
subst 9348 9340 9206 9475 9477
+ 1 9343
= 9344 9479
= 9342 1
* 51 3004
+ 358 9482
* 51 8707
+ 5263 9484
= 9485 1
+ 5 9482
+ 17 9484
= 9488 25
spec 56 3004 1746
refl 9487
law 9491
subst 9489 9482 3004 9490 9492
+ 1 9484
= 9485 9494
spec 56 5 1746
refl 9483
law 9497
subst 9495 358 5 9496 9498
subst 9486 9487 8747 9493 9499
* 51 25
+ 5263 55
= 9501 9502
* 51 8
+ 358 55
= 9504 9505
all 9506
spec 74 51 1746
spec 9507 5 9508
spec 9503 3004 9509
subst 9481 9483 8747 9500 9510
refl 9341
law 9512
subst 9480 9339 8747 9511 9513
subst 9345 9346 9207 9478 9514
* 9202 1
+ 55 9469
= 9516 9517
spec 8220 9197 8221
spec 9518 8747 9519
subst 9204 9341 9207 9515 9520
subst 9204 9207 9128 9338 9521
* 9198 747
* 9202 8678
= 9524 9516
refl 9523
law 9526
subst 9525 747 8747 9106 9527
* 1 8678
= 8679 9529
= 878 1
+ 9197 51
+ 9201 51
= 9533 1
+ 51 3036
+ 1 9535
+ 5 428
+ 51 8
= 9537 9538
spec 34 1 1746
spec 33 51 9540
spec 9539 3036 9541
+ 3036 51
+ 1 9543
+ 9200 51
+ 5 9545
= 9546 8
+ 9200 1
+ 1 9200
= 9548 9549
spec 15 3036 1746
spec 9550 51 9551
refl 9544
law 9553
subst 9547 9543 9535 9552 9554
+ 9201 1
+ 5 9548
= 9556 9557
spec 22 3036 7998
spec 9558 51 9559
subst 9534 9544 9536 9555 9560
subst 9534 9536 9198 9542 9561
s 9197
= 1 9533
+ 9197 0
s 9565
+ 9201 0
s 9567
= 9568 193
add0 9197
law 9570
refl 9566
law 9572
subst 9569 9565 9197 9571 9573
addS 9197 0
law 9575
subst 9534 9566 9563 9574 9576
refl 9532
law 9578
subst 9564 9532 9563 9577 9579
= 878 193
= 246 1
* 8849 1
* 8198 5
= 9584 1
+ 55 601
+ 358 8905
= 9587 1
+ 1 601
+ 5 8905
= 9590 8
spec 9100 1 9101
refl 9589
law 9593
subst 9591 601 3036 9592 9594
+ 1 8905
= 9587 9596
refl 9586
law 9598
subst 9597 55 1 8613 9599
subst 9588 9589 9197 9595 9600
* 8198 1
+ 55 1840
= 9602 9603
spec 8220 112 8221
spec 9604 1 9605
subst 9585 9586 9197 9601 9606
= 246 64
refl 266
law 9609
subst 9608 261 8849 9074 9610
subst 9582 9583 9197 9607 9611
refl 746
law 9613
subst 9581 266 9197 9612 9614
subst 9531 9563 9532 9580 9615
subst 9531 9532 9198 9562 9616
refl 748
law 9618
subst 9530 746 9198 9617 9619
subst 9196 9523 9199 9528 9620
subst 9196 9199 9128 9522 9621
refl 749
law 9623
subst 9195 748 9128 9622 9624
subst 8681 9129 8693 9194 9625
subst 8681 8693 753 9124 9626
gen 9627
gen 9628
gen 9629
gen 9630
mp 758 8677 9631
intro 9632
imp 727 7412
all 9634
imp 9635 89
all 9636
imp 9637 89
imp 204 9638
all 9639
spec 9639 1 1746
spec 92 1 1746
mp 92 9641 9642
intro 9643
imp 278 7412
all 9645
imp 9646 89
all 9647
imp 9648 89
imp 234 9649
imp 9639 9650
all 9651
= 7 0
imp 9653 89
all 9654
imp 9655 89
imp 9656 736
all 9657
imp 9658 89
all 9659
imp 9660 89
imp 97 9661
ind 9639
* 6 112
s 9664
* 9665 1
* 294 0
s 9667
= 9666 9668
imp 9669 89
all 9670
imp 9671 89
imp 9656 9672
all 9673
spec 9659 0 1746
spec 181 1 1746
imp 97 186
imp 376 9677
imp 108 5354
imp 1267 9679
all 9680
spec 125 193 1746
spec 9681 0 9682
spec 9678 1 9683
mp 9656 9684 1746
spec 97 1 1746
mp 97 9685 9686
mp 180 9676 9687
intro 9688
dne 9689
intro 9690
gen 9691
mp 9674 9675 9692
intro 9693
intro 9694
mp 9662 9663 9695
spec 7351 5 7352
mp 102 9697 7354
mp 234 9698 1746
mp 204 1746 9699
= 7 238
imp 9701 89
all 9702
imp 9703 89
* 6835 17
s 9705
= 7422 9706
imp 9707 89
all 9708
imp 9709 89
imp 9704 9710
all 9711
imp 9712 89
all 9713
imp 9714 89
* 688 5
= 9716 7627
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
= 113 112
imp 9723 89
all 9724
imp 9725 89
* 802 5
= 9727 7639
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 1471 9734
imp 7574 9735
imp 6833 9736
imp 6826 9737
imp 6371 6883
imp 592 9739
all 9740
* 897 5
s 7665
= 9742 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 234 9750
imp 6964 9751
imp 9741 9752
imp 6879 9753
all 9754
= 428 494
imp 9756 89
all 9757
imp 9758 89
= 59 902
imp 9760 89
all 9761
imp 9762 89
imp 672 9763
imp 592 9764
all 9765
* 930 5
* 6082 1
s 9768
= 9767 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 234 9776
imp 683 9777
imp 9766 9778
imp 9759 9779
all 9780
all 9781
spec 704 112 1746
spec 9782 17 9783
spec 9755 17 9784
spec 9738 5 9785
mp 668 9786 1746
mp 679 9787 1746
spec 92 17 1746
mp 9726 9788 9789
mp 952 9790 1746
= 7 241
imp 9792 89
all 9793
imp 9794 89
* 7770 17
s 9796
= 7798 9797
imp 9798 89
all 9799
imp 9800 89
imp 9795 9801
all 9802
imp 9803 89
all 9804
imp 9805 89
= 7 458
imp 9807 89
all 9808
imp 9809 89
* 7104 1
* 7135 17
s 9812
= 9811 9813
imp 9814 89
all 9815
imp 9816 89
imp 9810 9817
all 9818
imp 9819 89
all 9820
imp 9821 89
* 127 9797
+ 9823 17
* 7770 9824
s 9825
= 7798 9826
imp 9827 89
all 9828
imp 9829 89
imp 9795 9830
all 9831
* 17 7627
+ 9833 1
spec 9820 9834 1746
* 930 1
= 9836 5
imp 9837 89
all 9838
imp 9839 89
s 7872
* 7476 9841
* 112 9841
+ 9843 5
* 6835 9844
s 9845
= 1 9826
* 7770 1
s 9848
* 127 9849
+ 9850 1
* 7770 9851
s 9852
* 7772 9849
= 9853 9854
* 7135 1
s 9856
* 5 9857
+ 9858 1
* 7135 9859
s 9860
* 7135 5
s 9862
* 9863 9857
= 9861 9864
all 9865
spec 715 6835 1746
spec 9866 112 9867
spec 9855 5 9868
refl 9846
law 9870
subst 9847 9846 9842 9869 9871
= 1 127
imp 9873 89
* 7772 9797
= 7798 9875
imp 9876 89
all 9877
imp 9878 89
* 7135 240
s 9880
= 9836 9881
imp 9882 89
all 9883
imp 9884 89
* 9881 5
= 9836 9886
imp 9887 89
all 9888
imp 9889 89
imp 9885 9890
= 7722 17
imp 9892 89
all 9893
imp 9894 89
= 7722 69
imp 9896 89
all 9897
imp 9898 89
imp 9895 9899
all 9900
* 193 457
s 9902
spec 612 9903 1746
spec 9901 7476 9904
spec 9891 9841 9905
= 9811 9881
imp 9907 89
all 9908
imp 9909 89
imp 2490 9910
spec 9911 1 1746
spec 210 1 1746
spec 209 127 9913
spec 615 1 1746
spec 614 127 9915
mp 9795 9916 1746
mp 2814 9914 9917
mp 9874 9918 1746
mp 2437 9912 9919
mp 7802 9906 9920
mp 9879 1746 9921
intro 9922
* 7135 112
s 9924
* 9881 9925
= 9811 9926
imp 9927 89
all 9928
imp 9929 89
subst 1842 1 127 1746 2171
* 458 902
s 9932
* 9933 1
= 9934 5
imp 9935 89
all 9936
imp 9937 89
* 9841 7476
= 1 9875
* 7772 1
* 1 7772
= 9941 9942
spec 66 7476 1746
spec 9943 9841 9944
refl 9842
law 9946
subst 9940 9842 9939 9945 9947
* 6052 1
= 9949 9797
imp 9950 89
all 9951
imp 9952 89
= 9934 9925
imp 9954 89
all 9955
imp 9956 89
* 9925 5
= 9934 9958
imp 9959 89
all 9960
imp 9961 89
imp 9957 9962
* 1022 935
s 9964
* 9965 1
= 9966 17
imp 9967 89
all 9968
imp 9969 89
= 9966 69
imp 9971 89
all 9972
imp 9973 89
imp 9970 9974
all 9975
spec 612 6023 1746
spec 9976 9841 9977
spec 9963 7476 9978
* 6023 17
= 9980 9841
spec 9951 17 1746
mp 9981 9982 1746
intro 9983
mp 9953 9979 9984
subst 9938 9939 9842 9948 9985
subst 9930 127 1 9931 9986
mp 9879 1746 9987
intro 9988
mp 9874 9923 9989
intro 9990
dne 9991
subst 9840 9842 9846 9872 9992
intro 9993
gen 9994
mp 9832 9835 9995
intro 9996
mp 9822 1746 9997
intro 9998
gen 9999
mp 9719 1746 10000
intro 10001
dne 10002
mp 9806 1746 10003
intro 10004
gen 10005
mp 9722 9791 10006
intro 10007
dne 10008
mp 9715 1746 10009
intro 10010
gen 10011
mp 9637 9700 10012
intro 10013
dne 10014
intro 10015
intro 10016
gen 10017
mp 9652 9696 10018
mp 9640 9644 10019
intro 10020
intro 10021
gen 10022
gen 10023
mp 745 9633 10024
intro 10025
s 148
* 17 10027
+ 10028 5
* 112 10029
s 10030
= 10031 1
* 17 17
* 5 10033
* 1 10034
* 1 17
+ 10036 3002
+ 10035 10037
+ 51 10038
s 657
* 10040 10027
= 1 10041
= 10041 1
+ 51 3002
+ 51 10036
* 10044 10045
+ 51 3004
+ 51 8682
* 10047 10048
= 10049 1
+ 10035 3002
+ 10045 10051
* 5 8686
+ 10053 3004
+ 10048 10054
= 10055 1
+ 10036 10051
+ 51 10057
+ 8682 10054
+ 51 10059
= 10060 428
+ 10053 1
+ 8682 10062
+ 8682 1
+ 10053 10064
= 10063 10065
+ 8705 8
+ 8705 1
+ 5 10068
= 10067 10069
all 10070
spec 34 10036 1746
spec 10071 10035 10072
spec 10066 3002 10073
refl 10058
law 10075
subst 10061 10057 10038 10074 10076
+ 10048 1
+ 51 10064
= 10078 10079
+ 2717 1
= 10081 9538
all 10082
spec 23 51 1746
spec 10083 10036 10084
spec 10080 10051 10085
subst 10056 10058 10039 10077 10086
* 51 10045
* 3002 10045
+ 10088 10089
* 51 10048
* 3004 10048
+ 10091 10092
= 10093 1
+ 10045 10089
+ 10048 10092
= 10096 10078
= 10092 1
+ 3002 10035
+ 3004 1
+ 1 3004
= 10100 10101
spec 15 3002 1746
spec 10102 10035 10103
* 3002 10036
+ 9002 10105
* 3004 51
* 3004 8682
+ 10107 10108
= 10109 1
+ 3002 10105
+ 3004 10108
= 10112 10100
= 10108 1
* 1 10033
* 5 10115
* 5 8685
* 17 10117
= 10118 1
* 64 10033
spec 9011 10033 9012
* 59 10033
* 69 8685
* 1 8685
= 10123 10124
= 70 10036
spec 66 5 1746
spec 10126 1 10127
refl 10122
law 10129
subst 10125 59 64 10128 10130
= 1 10123
spec 3028 1 3029
spec 84 10033 10133
subst 10132 10122 10116 10134 10130
subst 10119 10122 10120 10131 10135
subst 10119 10120 10035 10121 10136
* 17 10036
* 5 10138
* 112 8682
* 17 10140
= 10141 70
= 10140 1
* 10036 17
* 8682 1
* 5 601
= 10145 10146
spec 85 17 8553
spec 10147 17 10148
* 70 17
* 148 112
= 10151 3036
spec 3059 1 3060
refl 10150
law 10154
subst 10152 70 10036 10153 10155
= 1 10151
spec 8941 1 8942
spec 3027 17 10158
subst 10157 10150 10138 10159 10155
subst 10143 10150 10144 10156 10160
subst 10143 10144 10115 10149 10161
refl 10139
law 10163
subst 10142 10138 10115 10162 10164
spec 3070 10036 3071
subst 10114 10139 10116 10165 10166
subst 10114 10116 10035 10137 10167
refl 10111
law 10169
subst 10113 10105 10035 10168 10170
+ 1 10108
= 10109 10172
spec 53 3002 1746
refl 10106
law 10175
subst 10173 9002 3002 10174 10176
subst 10110 10111 10099 10171 10177
* 3004 428
+ 10107 3068
= 10179 10180
* 8707 8
* 8707 5
+ 10183 8935
= 10182 10184
all 10185
spec 74 3002 1746
spec 10186 51 10187
spec 10181 10036 10188
subst 10098 10106 10099 10178 10189
subst 10098 10099 10051 10104 10190
refl 10095
law 10192
subst 10097 10089 10051 10191 10193
+ 1 10092
= 10093 10195
= 10091 1
* 51 51
* 51 10036
+ 10198 10199
* 51 8682
+ 10198 10201
= 10202 1
+ 51 10199
+ 51 10201
= 10205 428
spec 56 10036 1746
refl 10204
law 10208
subst 10206 10199 10036 10207 10209
+ 1 10201
= 10202 10211
spec 56 51 1746
refl 10200
law 10214
subst 10212 10198 51 10213 10215
subst 10203 10204 10045 10210 10216
* 51 428
+ 10198 55
= 10218 10219
spec 9507 51 9508
spec 10220 10036 10221
subst 10197 10200 10045 10217 10222
refl 10090
law 10224
subst 10196 10088 10045 10223 10225
subst 10094 10095 10052 10194 10226
* 10047 1
+ 55 3068
= 10228 10229
spec 8220 3002 8221
spec 10230 10045 10231
subst 10050 10090 10052 10227 10232
subst 10050 10052 10039 10087 10233
* 10044 706
* 10047 10027
= 10236 10228
= 10027 1
+ 10036 51
+ 1 8682
= 10064 10240
spec 15 10036 1746
spec 10241 51 10242
s 10036
+ 8682 51
= 1 10245
= 10245 1
+ 10036 0
s 10248
+ 8682 0
s 10250
= 10251 193
add0 10036
law 10253
refl 10249
law 10255
subst 10252 10248 10036 10254 10256
addS 10036 0
law 10258
subst 10247 10249 10244 10257 10259
refl 10239
law 10261
subst 10246 10239 10244 10260 10262
= 10027 193
refl 706
law 10265
subst 10264 70 10036 10153 10266
subst 10238 10244 10239 10263 10267
subst 10238 10239 10045 10243 10268
refl 10235
law 10270
subst 10237 706 10045 10269 10271
* 1 10027
= 10041 10273
= 10040 1
+ 3002 51
spec 10102 51 10103
s 3002
+ 3004 51
= 1 10279
= 10279 1
+ 3002 0
s 10282
+ 3004 0
s 10284
= 10285 193
add0 3002
law 10287
refl 10283
law 10289
subst 10286 10282 3002 10288 10290
addS 3002 0
law 10292
subst 10281 10283 10278 10291 10293
refl 10276
law 10295
subst 10280 10276 10278 10294 10296
= 10040 193
refl 711
law 10299
subst 10298 69 3002 3061 10300
subst 10275 10278 10276 10297 10301
subst 10275 10276 10044 10277 10302
refl 712
law 10304
subst 10274 711 10044 10303 10305
subst 10043 10235 10046 10272 10306
subst 10043 10046 10039 10234 10307
subst 10042 712 10039 10308 10305
+ 10038 51
+ 8682 3004
+ 10053 10311
+ 10312 51
= 10313 1
+ 51 10037
+ 10035 10315
+ 10053 428
+ 51 10062
= 10317 10318
* 17 8710
+ 10320 8
+ 10320 1
+ 5 10322
= 10321 10323
all 10324
spec 34 10035 1746
spec 10325 51 10326
spec 10319 10037 10327
+ 10037 51
+ 10035 10329
+ 10311 51
+ 10053 10331
= 10332 10062
= 10331 1
+ 10036 10044
+ 8682 428
= 10336 10079
spec 10071 51 10072
spec 10337 3002 10338
+ 10036 10276
+ 8682 10279
= 10341 10064
refl 10340
law 10343
subst 10342 10276 10044 10277 10344
+ 10311 1
+ 8682 10100
= 10346 10347
+ 8705 5
+ 10349 1
= 10350 10067
all 10351
spec 23 10036 1746
spec 10352 3002 10353
spec 10348 51 10354
subst 10334 10340 10335 10345 10355
subst 10334 10335 10315 10339 10356
refl 10330
law 10358
subst 10333 10329 10315 10357 10359
+ 10312 1
+ 10053 10346
= 10361 10362
+ 10320 5
+ 10364 1
= 10365 10321
all 10366
spec 23 10035 1746
spec 10367 10037 10368
spec 10363 51 10369
subst 10314 10330 10316 10360 10370
subst 10314 10316 10039 10328 10371
s 10038
= 1 10313
+ 10038 0
s 10375
+ 10312 0
s 10377
= 10378 193
add0 10038
law 10380
refl 10376
law 10382
subst 10379 10375 10038 10381 10383
addS 10038 0
law 10385
subst 10314 10376 10373 10384 10386
refl 10310
law 10388
subst 10374 10310 10373 10387 10389
= 10031 193
= 10030 1
* 1 3002
+ 10393 5
+ 1 10394
* 17 10395
* 5 3004
+ 10397 17
+ 5 10398
* 112 10399
= 10400 1
* 17 10394
+ 70 10402
* 112 10398
+ 148 10404
= 10405 1
+ 10036 10402
+ 8682 10404
= 10408 10064
= 10404 1
* 17 10393
+ 10411 69
* 112 10397
+ 10413 657
= 10414 1
+ 10035 69
+ 10053 657
= 10417 10062
refl 10416
law 10419
subst 10418 69 3002 3061 10420
+ 1 657
= 10414 10422
= 10413 1
* 17 3002
* 1 10425
* 5 9396
= 10427 59
= 9396 1
* 3002 17
spec 3070 17 3071
* 69 17
= 9402 3036
refl 10432
law 10434
subst 10433 69 3002 3061 10435
= 1 9402
* 657 1
* 112 70
= 10438 10439
spec 8941 5 8942
spec 10440 17 10441
subst 10437 10432 10425 10442 10435
subst 10429 10432 10430 10436 10443
subst 10429 10430 10034 10431 10444
refl 10426
law 10446
subst 10428 10425 10034 10445 10447
* 10036 3002
spec 10147 3002 10148
* 70 3002
* 148 3004
= 10452 8684
refl 10451
law 10454
subst 10453 70 10036 10153 10455
= 1 10452
spec 3027 3002 10158
subst 10457 10451 10411 10458 10455
subst 10424 10451 10449 10456 10459
subst 10424 10449 10426 10450 10460
subst 10424 10426 10035 10448 10461
refl 10412
law 10463
subst 10423 10411 10035 10462 10464
subst 10415 10416 10051 10421 10465
+ 10397 1
* 112 10467
+ 10413 601
= 10468 10469
spec 8908 10393 8909
spec 10470 5 10471
subst 10410 10412 10051 10466 10472
refl 10407
law 10474
subst 10409 10402 10051 10473 10475
+ 1 10404
= 10405 10477
refl 10403
law 10479
subst 10478 70 10036 10153 10480
subst 10406 10407 10057 10476 10481
spec 8908 1 8909
spec 8065 10394 10483
subst 10401 10403 10057 10482 10484
subst 10401 10057 10038 10074 10485
= 10030 601
= 10029 1
+ 10394 1
+ 10398 5
= 10490 1
+ 10393 13
+ 10397 8
+ 5 10467
= 10493 10494
* 17 8707
+ 10496 8
+ 10496 1
+ 5 10498
= 10497 10499
all 10500
spec 34 10393 1746
spec 10501 1 10502
spec 10495 5 10503
+ 10393 8
+ 10397 18
= 10506 10467
refl 10505
law 10508
subst 10507 8 13 8264 10509
+ 10398 1
+ 10397 25
= 10511 10512
+ 10496 5
+ 10514 1
= 10515 10497
all 10516
spec 23 10393 1746
spec 10517 5 10518
spec 10513 1 10519
subst 10491 10505 10492 10510 10520
subst 10491 10492 10395 10504 10521
= 10029 13
= 10028 1
* 5 10045
* 17 10048
= 10526 1
+ 5 10393
spec 7385 10393 7386
* 5 10036
+ 8049 10530
* 17 8682
+ 8052 10532
= 10533 1
+ 5 10530
+ 17 10532
= 10536 25
= 10532 1
* 64 17
spec 9011 17 9012
* 59 17
* 69 112
= 10542 3036
refl 10541
law 10544
subst 10543 59 64 10128 10545
= 1 10542
spec 84 17 10133
subst 10547 10541 10530 10548 10545
subst 10538 10541 10539 10546 10549
subst 10538 10539 10393 10540 10550
refl 10535
law 10552
subst 10537 10530 10393 10551 10553
+ 1 10532
= 10533 10555
refl 10531
law 10557
subst 10556 8049 5 8075 10558
subst 10534 10535 10528 10554 10559
spec 8082 10036 8083
subst 10527 10531 10528 10560 10561
subst 10527 10528 10394 10529 10562
= 10028 70
refl 707
law 10565
subst 10564 706 10045 10269 10566
subst 10524 10525 10394 10563 10567
refl 708
law 10569
subst 10523 707 10394 10568 10570
subst 10488 10489 10395 10522 10571
refl 709
law 10573
subst 10487 708 10395 10572 10574
subst 10392 10396 10038 10486 10575
refl 710
law 10577
subst 10391 709 10038 10576 10578
subst 10032 10373 10310 10390 10579
subst 10032 10310 10039 10372 10580
subst 10032 10039 712 10309 10581
gen 10582
gen 10583
gen 10584
mp 716 10026 10585
intro 10586
* 5369 5
* 6023 1
s 10589
= 10588 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
= 58 240
imp 10598 89
all 10599
spec 6832 193 1746
spec 432 1 1746
mp 432 10601 10602
imp 848 186
imp 2667 10604
spec 9681 17 9682
spec 10605 112 10606
+ 193 5
= 10608 17
spec 725 5 1746
+ 6 17
= 10611 1
+ 51 13
+ 168 5
= 1 10614
= 10614 1
+ 51 17
+ 10617 5
= 10618 1
+ 51 18
= 10620 428
refl 9538
law 10622
subst 10621 8 13 8264 10623
+ 10617 1
+ 51 25
= 10625 10626
spec 10083 5 10084
spec 10627 1 10628
subst 10619 9538 10613 10624 10629
= 10614 13
= 168 1
+ 5 51
spec 7385 51 7386
+ 17 51
= 1 10635
= 10635 1
+ 5 0
s 10638
+ 17 0
s 10640
= 10641 193
add0 5
law 10643
refl 10639
law 10645
subst 10642 10638 5 10644 10646
addS 5 0
law 10648
subst 10637 10639 6 10647 10649
refl 10633
law 10651
subst 10636 10633 6 10650 10652
subst 10632 10633 2717 10634 10653
refl 7
law 10655
subst 10631 6 2717 10654 10656
subst 10616 10081 10613 10630 10657
subst 10615 7 10613 10658 10656
+ 428 5
spec 10083 1 10084
spec 10082 5 10661
= 10611 42
= 6 1
+ 1 51
spec 15 1 1746
spec 14 51 10666
= 1 10633
= 10633 1
+ 1 0
s 10670
= 10639 193
add0 1
law 10673
refl 10671
law 10675
subst 10672 10670 1 10674 10676
addS 1 0
law 10678
subst 10669 10671 193 10677 10679
refl 10665
law 10681
subst 10668 10665 193 10680 10682
subst 10664 10665 428 10667 10683
refl 10608
law 10685
subst 10663 193 428 10684 10686
subst 10612 10660 10613 10662 10687
subst 10612 10613 7 10659 10688
subst 10612 7 17 1746 10689
mp 10609 10610 10690
intro 10691
mp 727 10607 10692
mp 1311 10693 1746
mp 1471 10603 10694
* 6986 5
s 9949
= 10696 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
* 5369 1
* 5368 5368
* 5368 10706
s 10707
= 10705 10708
imp 10709 89
all 10710
= 428 5368
imp 10712 89
all 10713
imp 10714 89
spec 655 684 1746
spec 4862 240 4863
mp 4852 10717 4865
mp 6879 10718 1746
mp 10715 10716 10719
* 241 902
s 10721
* 10722 5
s 9934
= 10723 10724
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
* 238 17
* 238 6985
* 10732 10733
+ 10734 5
* 6986 10735
= 10736 10697
imp 10737 89
all 10738
imp 10739 89
* 261 5368
* 4624 10741
+ 10742 1
spec 10729 10743 1746
* 5369 10743
* 6023 10742
s 10746
= 10745 10747
spec 10738 10742 1746
= 10736 1
* 5369 10742
+ 10751 10705
* 6986 10734
+ 10753 10696
= 10754 1
+ 10751 10708
* 6985 6985
* 6985 10757
s 10758
+ 10753 10759
= 10760 1
* 801 10742
s 10762
+ 10751 10763
* 5936 10734
s 10765
+ 10753 10766
= 10767 1
+ 5369 801
* 10769 10742
s 10770
+ 6986 5936
* 10772 10734
s 10773
* 1 10734
s 10775
= 10774 10776
= 1 6052
= 6052 1
+ 261 168
* 10780 457
s 10781
+ 238 261
* 10783 494
s 10784
= 10785 1
+ 5368 801
s 10787
= 1 10772
+ 6986 1
+ 6985 1
s 10791
= 10790 10792
spec 11 5368 1746
spec 10793 801 10794
refl 10769
law 10796
subst 10789 10769 10788 10795 10797
= 10785 193
* 10783 1
+ 249 266
= 10800 10801
+ 241 5
* 10803 1
* 241 1
+ 10805 59
= 10804 10806
all 10807
spec 80 261 1746
spec 10808 168 10809
spec 10802 457 10810
refl 10782
law 10812
subst 10799 10781 10787 10811 10813
subst 10786 10788 10769 10798 10814
s 4066
= 6052 10816
+ 261 17
s 10818
= 1 10783
addS 261 17
law 10821
refl 10780
law 10823
subst 10820 10780 10819 10822 10824
= 241 193
+ 238 112
= 1 10827
refl 10818
law 10829
subst 10828 10818 127 1746 10830
refl 238
law 10832
subst 10826 127 10818 10831 10833
subst 8227 10819 10780 10825 10834
refl 6023
law 10836
subst 10817 238 10780 10835 10837
subst 10779 10782 10769 10815 10838
subst 10778 6023 10769 10839 10837
refl 10771
law 10841
subst 10777 10769 6023 10840 10842
+ 10751 10762
s 10844
+ 10753 10765
s 10846
= 10847 193
= 1 10773
* 10772 1
* 6986 1
* 5936 1
+ 10851 10852
= 10850 10853
+ 10722 5
* 10855 1
* 10722 1
+ 10857 59
= 10856 10858
all 10859
spec 80 5369 1746
spec 10860 801 10861
spec 10854 10742 10862
refl 10770
law 10864
subst 10849 10770 10844 10863 10865
refl 10845
law 10867
subst 10848 10844 10770 10866 10868
addS 10751 10762
law 10870
subst 10768 10845 10771 10869 10871
subst 10768 10771 10747 10843 10872
+ 10753 193
= 10760 10874
= 1 10765
= 10765 1
* 168 4624
* 457 10741
* 10878 10879
* 494 10733
* 1 10881
= 10882 10758
* 261 10732
= 1 10884
= 10884 1
* 261 377
* 238 5087
= 10888 249
refl 10887
law 10890
subst 10889 377 457 1746 10891
+ 10397 8682
+ 3002 10893
+ 5 10894
= 1 10888
= 10888 1
+ 5 3002
* 8849 10898
* 8198 8688
= 10900 1
+ 10898 10893
+ 8688 1
+ 17 10100
= 10903 10904
spec 7956 3002 7957
spec 10905 10893 10906
* 51 10898
* 112 10898
+ 10908 10909
* 51 8688
* 127 8688
+ 10911 10912
= 10913 1
+ 10898 10909
+ 8688 10912
= 10916 10903
= 10912 1
+ 8682 10397
+ 1 8705
= 10068 10920
spec 15 8682 1746
spec 10921 10397 10922
* 112 3002
+ 148 10924
* 127 3004
+ 146 10926
= 10927 1
+ 8682 10924
+ 8705 10926
= 10930 10068
= 10926 1
* 5 657
* 17 1750
= 10934 70
refl 10933
law 10936
subst 10935 657 3004 9102 10937
* 8682 17
* 8705 1
* 17 1840
= 10940 10941
spec 3028 112 3029
spec 10942 17 10943
* 148 17
* 146 112
= 10946 3036
refl 10945
law 10948
subst 10947 148 8682 9437 10949
= 1 10946
* 146 1
* 127 70
= 10952 10953
spec 9412 5 9413
spec 10954 17 10955
subst 10951 10945 10924 10956 10949
subst 10932 10945 10939 10950 10957
subst 10932 10939 10933 10944 10958
subst 10932 10933 10397 10938 10959
refl 10929
law 10961
subst 10931 10924 10397 10960 10962
+ 1 10926
= 10927 10964
refl 10925
law 10966
subst 10965 148 8682 9437 10967
subst 10928 10929 10919 10963 10968
* 127 25
+ 146 1840
= 10970 10971
* 240 8
+ 3032 8214
= 10973 10974
all 10975
spec 74 112 1746
spec 10976 5 10977
spec 10972 3002 10978
subst 10918 10925 10919 10969 10979
subst 10918 10919 10893 10923 10980
refl 10915
law 10982
subst 10917 10909 10893 10981 10983
+ 1 10912
= 10913 10985
= 10911 1
* 51 3002
+ 358 10988
+ 5263 9482
= 10990 1
+ 5 10988
+ 17 9482
= 10993 25
spec 56 3002 1746
refl 10992
law 10996
subst 10994 10988 3002 10995 10997
+ 1 9482
= 10990 10999
refl 10989
law 11001
subst 11000 358 5 9496 11002
subst 10991 10992 10898 10998 11003
spec 9503 3002 9509
subst 10987 10989 10898 11004 11005
refl 10910
law 11007
subst 10986 10908 10898 11006 11008
subst 10914 10915 10902 10984 11009
spec 9604 10898 9605
subst 10901 10910 10902 11010 11011
subst 10901 10902 10895 10907 11012
* 8849 377
* 8198 5087
= 11015 9602
= 5087 1
* 10617 5
* 8849 17
= 11019 1
+ 358 69
+ 5263 657
= 11022 1
+ 5 69
+ 17 657
= 11025 25
refl 11024
law 11027
subst 11026 69 3002 3061 11028
= 11022 10422
refl 11021
law 11031
subst 11030 358 5 9496 11032
subst 11023 11024 10898 11029 11033
= 9583 9586
spec 8220 17 8221
spec 11035 5 11036
subst 11020 11021 10898 11034 11037
= 5087 10036
= 261 1
spec 6482 51 6483
= 1 9056
= 9056 1
= 9061 193
add0 17
law 11045
refl 10641
law 11047
subst 11044 10640 17 11046 11048
addS 17 0
law 11050
subst 11043 10641 168 11049 11051
refl 10635
law 11053
subst 11042 10635 168 11052 11054
subst 11040 10635 10617 11041 11055
refl 377
law 11057
subst 11039 168 10617 11056 11058
subst 11017 11018 10898 11038 11059
refl 11014
law 11061
subst 11016 377 10898 11060 11062
* 1 5087
= 10888 11064
subst 11065 261 8849 9074 10891
subst 10897 11014 10899 11063 11066
subst 10897 10899 10895 11013 11067
subst 10896 10887 10895 11068 10891
+ 5 8682
* 10617 11070
+ 17 8705
* 8849 11072
= 11073 1
+ 3002 10397
+ 11070 11075
+ 3004 10496
+ 11072 11077
= 11078 1
+ 8682 11075
+ 5 11080
+ 8705 11077
+ 17 11082
= 11083 25
= 11082 1
+ 3002 10919
+ 8705 10496
+ 3004 11087
= 11088 10100
refl 11086
law 11090
subst 11089 10919 10893 10923 11091
+ 8705 10100
+ 3004 10068
= 11093 11094
+ 8820 8
+ 8820 1
+ 5 11097
= 11096 11098
all 11099
spec 34 8682 1746
spec 11100 3002 11101
spec 11095 10397 11102
subst 11085 11086 10894 11092 11103
refl 11081
law 11105
subst 11084 11080 10894 11104 11106
+ 11072 1
+ 17 10068
= 11108 11109
spec 7956 8682 7957
spec 11110 11075 11111
subst 11079 11081 10895 11107 11112
* 51 11070
* 17 11070
+ 11114 11115
* 51 11072
* 112 11072
+ 11117 11118
= 11119 1
+ 11070 11115
+ 11072 11118
= 11122 11108
= 11118 1
+ 69 10532
* 112 8705
+ 657 11126
= 11127 1
+ 3002 10532
+ 3004 11126
= 11130 10100
= 11126 1
* 3002 112
spec 3070 112 3071
* 657 127
= 11135 8548
refl 10542
law 11137
subst 11136 69 3002 3061 11138
= 1 11135
spec 10440 112 10441
subst 11140 10542 10532 11141 11138
subst 11132 10542 11133 11139 11142
subst 11132 11133 10397 11134 11143
refl 11129
law 11145
subst 11131 10532 10397 11144 11146
+ 1 11126
= 11127 11148
refl 11125
law 11150
subst 11149 69 3002 3061 11151
subst 11128 11129 11075 11147 11152
* 112 25
+ 657 601
= 11154 11155
spec 8908 5 8909
spec 11156 8682 11157
subst 11124 11125 11075 11153 11158
refl 11121
law 11160
subst 11123 11115 11075 11159 11161
+ 1 11118
= 11119 11163
= 11117 1
+ 358 10201
* 51 8705
+ 5263 11167
= 11168 1
+ 5 10201
+ 17 11167
= 11171 25
spec 56 8682 1746
refl 11170
law 11174
subst 11172 10201 8682 11173 11175
+ 1 11167
= 11168 11177
refl 11166
law 11179
subst 11178 358 5 9496 11180
subst 11169 11170 11070 11176 11181
spec 9503 8682 9509
subst 11165 11166 11070 11182 11183
refl 11116
law 11185
subst 11164 11114 11070 11184 11186
subst 11120 11121 11076 11162 11187
spec 11035 11070 11036
subst 11074 11116 11076 11188 11189
subst 11074 11076 10895 11113 11190
* 10617 4624
* 8849 10732
= 11193 9583
= 10732 1
* 8849 5
* 8198 17
= 11197 1
+ 358 148
+ 5263 146
= 11200 1
+ 5 148
+ 17 146
= 11203 25
refl 11202
law 11205
subst 11204 148 8682 9437 11206
+ 1 146
= 11200 11208
refl 11199
law 11210
subst 11209 358 5 9496 11211
subst 11201 11202 11070 11207 11212
spec 9604 5 9605
subst 11198 11199 11070 11213 11214
= 10732 10036
refl 4624
law 11217
subst 11216 261 8849 9074 11218
subst 11195 11196 11070 11215 11219
refl 11192
law 11221
subst 11194 4624 11070 11220 11222
* 1 10732
= 10884 11224
refl 10878
law 11226
subst 11225 168 10617 11056 11227
subst 10886 11192 11071 11223 11228
subst 10886 11071 10895 11191 11229
subst 10886 10895 10887 11069 11230
subst 10886 10887 5368 10892 11231
subst 10885 10878 5368 11232 11227
* 6985 1
= 11234 10758
= 1 10881
= 10881 1
* 457 261
* 11238 5368
* 494 238
* 11240 6985
* 1 6985
= 11241 11242
spec 4080 261 4081
refl 11239
law 11245
subst 11243 11238 5368 11244 11246
= 1 11241
* 11240 1
* 494 249
= 11249 11250
spec 4111 261 4112
spec 11251 5368 11252
subst 11248 11239 10879 11253 11246
subst 11237 11239 10706 11247 11254
refl 10879
law 11256
subst 11236 10879 10706 11255 11257
refl 10707
law 11259
subst 11235 10706 10879 11258 11260
subst 10883 5368 10878 11233 11261
* 10732 1
* 5936 11263
* 10884 2984
= 11264 11265
* 5982 59
* 902 1
* 246 11268
= 11267 11269
all 11270
* 241 17
* 11272 59
* 502 70
= 11273 11274
all 11275
all 11276
spec 663 168 1746
spec 11277 457 11278
spec 11271 4624 11279
spec 11266 10741 11280
subst 10877 10880 10707 11262 11281
refl 10762
law 11283
subst 10876 10762 10707 11282 11284
refl 10756
law 11286
subst 10875 10707 10762 11285 11287
subst 10761 10764 10747 10873 11288
+ 10753 1
= 10754 11290
refl 10752
law 11292
subst 11291 10705 10708 1746 11293
subst 10755 10756 10747 11289 11294
+ 10734 1
* 6986 11296
+ 10753 10851
= 11297 11298
* 10722 8
+ 10723 10857
= 11300 11301
all 11302
spec 74 5369 1746
spec 11303 10742 11304
spec 11299 1 11305
subst 10750 10752 10747 11295 11306
mp 10748 10749 11307
intro 11308
mp 10740 10744 11309
intro 11310
mp 10731 1746 11311
intro 11312
gen 11313
mp 10711 10720 11314
intro 11315
dne 11316
mp 10704 1746 11317
intro 11318
gen 11319
mp 10600 10695 11320
intro 11321
dne 11322
mp 10597 1746 11323
intro 11324
gen 11325
mp 233 1746 11326
intro 11327
dne 11328
intro 11329
intro 11330
intro 11331
intro 11332
gen 11333
gen 11334
gen 11335
gen 11336
mp 705 10587 11337
intro 11338
* 1750 69
= 11340 1
* 112 83
* 112 69
* 127 11343
= 11344 1
* 112 9010
* 146 148
= 1 11347
spec 10954 70 10955
refl 659
law 11350
subst 11348 659 11346 11349 11351
= 11344 1840
= 11343 1
* 17 148
= 1 11355
= 11355 1
= 11355 70
refl 9010
law 11359
subst 11358 70 10036 10153 11360
subst 11357 10530 10393 10551 11361
subst 11356 9010 10393 11362 11360
* 17 64
= 10924 1
* 1 69
= 10933 59
refl 11366
law 11368
subst 11367 69 3002 3061 11369
* 10036 5
spec 10147 5 10148
* 70 5
= 10945 10036
refl 11373
law 11375
subst 11374 70 10036 10153 11376
= 1 10945
spec 3027 5 10158
subst 11378 11373 11364 11379 11376
subst 11365 11373 11371 11377 11380
subst 11365 11371 11366 11372 11381
subst 11365 11366 10393 11370 11382
= 11343 601
refl 83
law 11385
subst 11384 59 64 10128 11386
subst 11354 11364 10393 11383 11387
subst 11354 10393 9010 11363 11388
refl 11342
law 11390
subst 11353 83 9010 11389 11391
subst 11345 11346 659 11352 11392
spec 9411 59 9414
subst 11341 11342 659 11393 11394
gen 11395
gen 11396
gen 11397
gen 11398
mp 664 11339 11399
intro 11400
spec 646 1 1746
mp 592 11402 1746
* 17 10033
s 11404
= 529 11405
imp 11406 89
all 11407
imp 11408 89
s 59
* 6 11410
= 11411 650
spec 11407 11410 1746
s 64
* 193 11414
* 1 1
* 1 11416
s 11417
= 11415 11418
subst 1752 5 193 1746 1838
* 6 5
s 11421
* 5614 11422
= 11423 1
+ 11416 11417
+ 11416 11425
+ 11416 11426
+ 1 11427
+ 1 11428
+ 1 11429
+ 51 11430
+ 51 11431
* 193 193
* 193 11433
s 11434
* 6 6
* 6 11436
s 11437
= 1 11438
= 11438 1
+ 11431 51
+ 648 649
+ 648 11442
+ 648 11443
+ 5 11444
+ 5 11445
+ 5 11446
+ 51 11447
+ 11448 51
= 11449 1
+ 11430 51
+ 51 11451
+ 11447 51
+ 51 11453
= 11454 428
= 11453 1
+ 51 11429
+ 1 11457
spec 9539 11429 9541
+ 11429 51
+ 1 11460
+ 11446 51
+ 5 11462
= 11463 8
= 11462 1
+ 51 11428
+ 1 11466
spec 9539 11428 9541
+ 11428 51
+ 1 11469
+ 11445 51
+ 5 11471
= 11472 8
= 11471 1
+ 51 11427
+ 1 11475
spec 9539 11427 9541
+ 11427 51
+ 1 11478
+ 11444 51
+ 5 11480
= 11481 8
= 11480 1
+ 51 11426
+ 11416 11484
+ 648 428
+ 648 1
+ 51 11487
= 11486 11488
+ 10033 8
+ 10033 1
+ 5 11491
= 11490 11492
all 11493
spec 34 11416 1746
spec 11494 51 11495
spec 11489 11426 11496
+ 11426 51
+ 11416 11498
+ 11443 51
+ 648 11500
= 11501 11487
= 11500 1
+ 51 11425
+ 11416 11504
spec 11489 11425 11496
+ 11425 51
+ 11416 11507
+ 11442 51
+ 648 11509
= 11510 11487
= 11509 1
+ 51 11417
+ 11416 11513
spec 11489 11417 11496
+ 11417 51
+ 11416 11516
+ 649 51
+ 648 11518
= 11519 11487
+ 649 1
+ 1 649
= 11521 11522
spec 15 11417 1746
spec 11523 51 11524
refl 11517
law 11526
subst 11520 11516 11513 11525 11527
+ 11442 1
+ 648 11521
= 11529 11530
+ 10033 5
+ 11532 1
= 11533 11490
all 11534
spec 23 11416 1746
spec 11535 11417 11536
spec 11531 51 11537
subst 11512 11517 11514 11528 11538
subst 11512 11514 11504 11515 11539
refl 11508
law 11541
subst 11511 11507 11504 11540 11542
+ 11443 1
+ 648 11529
= 11544 11545
spec 11535 11425 11536
spec 11546 51 11547
subst 11503 11508 11505 11543 11548
subst 11503 11505 11484 11506 11549
refl 11499
law 11551
subst 11502 11498 11484 11550 11552
+ 11444 1
+ 648 11544
= 11554 11555
spec 11535 11426 11536
spec 11556 51 11557
subst 11483 11499 11485 11553 11558
subst 11483 11485 11475 11497 11559
refl 11479
law 11561
subst 11482 11478 11475 11560 11562
+ 11445 1
+ 5 11554
= 11564 11565
spec 22 11427 7998
spec 11566 51 11567
subst 11474 11479 11476 11563 11568
subst 11474 11476 11466 11477 11569
refl 11470
law 11571
subst 11473 11469 11466 11570 11572
+ 11446 1
+ 5 11564
= 11574 11575
spec 22 11428 7998
spec 11576 51 11577
subst 11465 11470 11467 11573 11578
subst 11465 11467 11457 11468 11579
refl 11461
law 11581
subst 11464 11460 11457 11580 11582
+ 11447 1
+ 5 11574
= 11584 11585
spec 22 11429 7998
spec 11586 51 11587
subst 11456 11461 11458 11583 11588
subst 11456 11458 11431 11459 11589
refl 11452
law 11591
subst 11455 11451 11431 11590 11592
+ 11448 1
+ 51 11584
= 11594 11595
spec 10083 11430 10084
spec 11596 51 11597
subst 11450 11452 11432 11593 11598
s 11431
= 1 11449
+ 11431 0
s 11602
+ 11448 0
s 11604
= 11605 193
add0 11431
law 11607
refl 11603
law 11609
subst 11606 11602 11431 11608 11610
addS 11431 0
law 11612
subst 11450 11603 11600 11611 11613
refl 11441
law 11615
subst 11601 11441 11600 11614 11616
= 11438 193
= 11437 1
+ 1 11416
+ 1 11620
+ 51 11621
* 428 11622
+ 5 648
+ 5 11624
+ 51 11625
* 2717 11626
= 11627 1
+ 1 11426
+ 11622 11629
+ 5 11443
+ 11626 11631
= 11632 1
+ 11621 11629
+ 51 11634
+ 11625 11631
+ 51 11636
= 11637 428
= 11636 1
+ 11620 11629
+ 1 11640
+ 11624 11631
+ 5 11642
= 11643 8
= 11642 1
+ 11416 11629
+ 1 11646
+ 648 11631
+ 5 11648
= 11649 8
+ 648 8
+ 5 11487
= 11651 11652
spec 11494 1 11495
spec 11653 11426 11654
refl 11647
law 11656
subst 11650 11646 11428 11655 11657
+ 11624 1
= 11659 11652
spec 22 11416 7998
spec 11660 11629 11661
subst 11645 11647 11429 11658 11662
refl 11641
law 11664
subst 11644 11640 11429 11663 11665
+ 11625 1
+ 5 11659
= 11667 11668
spec 22 11620 7998
spec 11669 11629 11670
subst 11639 11641 11430 11666 11671
refl 11635
law 11673
subst 11638 11634 11430 11672 11674
+ 11626 1
+ 51 11667
= 11676 11677
spec 10083 11621 10084
spec 11678 11629 11679
subst 11633 11635 11431 11675 11680
* 51 11622
* 1 11622
+ 11682 11683
* 51 11626
* 5 11626
+ 11685 11686
= 11687 1
+ 11622 11683
+ 11626 11686
= 11690 11676
= 11686 1
* 1 11621
+ 52 11693
* 5 11625
+ 8049 11695
= 11696 1
+ 1 11693
+ 5 11695
= 11699 8
= 11695 1
* 1 11620
+ 11416 11702
* 5 11624
+ 648 11704
= 11705 11487
* 5 8
+ 648 59
= 11707 11708
spec 73 1 8103
spec 11709 11416 11710
refl 11703
law 11712
subst 11706 11702 11425 11711 11713
spec 11709 11620 11710
subst 11701 11703 11426 11714 11715
refl 11698
law 11717
subst 11700 11693 11426 11716 11718
+ 1 11695
= 11696 11720
refl 11694
law 11722
subst 11721 52 1 8111 11723
subst 11697 11698 11629 11719 11724
spec 8118 11621 8119
subst 11692 11694 11629 11725 11726
refl 11689
law 11728
subst 11691 11683 11629 11727 11729
+ 1 11686
= 11687 11731
= 11685 1
* 51 11621
+ 10198 11734
* 51 11625
+ 10198 11736
= 11737 1
+ 51 11734
+ 51 11736
= 11740 428
= 11736 1
* 51 11620
+ 55 11743
* 51 11624
+ 358 11745
= 11746 1
+ 1 11743
+ 5 11745
= 11749 8
= 11745 1
* 51 11416
+ 55 11752
* 51 648
+ 358 11754
= 11755 1
+ 1 11752
+ 5 11754
= 11758 8
spec 56 11416 1746
refl 11757
law 11761
subst 11759 11752 11416 11760 11762
+ 1 11754
= 11755 11764
refl 11753
law 11766
subst 11765 55 1 8613 11767
subst 11756 11757 11620 11763 11768
spec 9507 1 9508
spec 9506 11416 11770
subst 11751 11753 11620 11769 11771
refl 11748
law 11773
subst 11750 11743 11620 11772 11774
+ 1 11745
= 11746 11776
refl 11744
law 11778
subst 11777 55 1 8613 11779
subst 11747 11748 11621 11775 11780
spec 9506 11620 11770
subst 11742 11744 11621 11781 11782
refl 11739
law 11784
subst 11741 11734 11621 11783 11785
+ 1 11736
= 11737 11787
refl 11735
law 11789
subst 11788 10198 51 10213 11790
subst 11738 11739 11622 11786 11791
spec 10220 11621 10221
subst 11733 11735 11622 11792 11793
refl 11684
law 11795
subst 11732 11682 11622 11794 11796
subst 11688 11689 11630 11730 11797
spec 8220 1 8221
spec 8219 11622 11799
subst 11628 11684 11630 11798 11800
subst 11628 11630 11431 11681 11801
* 428 11433
* 2717 11436
= 11804 8217
= 11436 1
* 428 428
* 2717 2717
= 11808 1
+ 428 11620
spec 10082 11620 10661
* 1 428
+ 10218 11812
* 51 2717
* 5 2717
+ 11814 11815
= 11816 1
+ 428 11812
+ 2717 11815
= 11819 10081
= 11815 1
+ 52 11416
+ 8049 648
+ 1 648
= 11823 11824
refl 11822
law 11826
subst 11825 52 1 8111 11827
spec 8118 1 8119
subst 11821 11822 11620 11828 11829
refl 11818
law 11831
subst 11820 11812 11620 11830 11832
+ 1 11815
= 11816 11834
= 11814 1
+ 10198 358
= 11837 1
+ 51 55
+ 51 358
= 11840 428
refl 11839
law 11842
subst 11841 55 1 8613 11843
+ 1 358
= 11837 11845
refl 10219
law 11847
subst 11846 10198 51 10213 11848
subst 11838 11839 428 11844 11849
spec 10220 1 10221
subst 11836 10219 428 11850 11851
refl 11813
law 11853
subst 11835 10218 428 11852 11854
subst 11817 11818 11810 11833 11855
spec 8219 428 11799
subst 11809 11813 11810 11856 11857
subst 11809 11810 11622 11811 11858
* 428 193
* 2717 6
= 11861 8217
refl 11860
law 11863
subst 11862 193 428 10684 11864
* 1 6
= 11436 11866
refl 11433
law 11868
subst 11867 193 428 10684 11869
subst 11806 11860 11807 11865 11870
subst 11806 11807 11622 11859 11871
refl 11803
law 11873
subst 11805 11433 11622 11872 11874
* 1 11436
= 11437 11876
refl 11434
law 11878
subst 11877 193 428 10684 11879
subst 11619 11803 11623 11875 11880
subst 11619 11623 11431 11802 11881
refl 11435
law 11883
subst 11618 11434 11431 11882 11884
subst 11440 11600 11441 11617 11885
subst 11440 11441 11432 11599 11886
subst 11439 11435 11432 11887 11884
+ 51 428
+ 51 11620
* 11889 11890
+ 51 2717
+ 51 11624
* 11892 11893
= 11894 1
+ 1 11629
+ 51 11896
+ 11890 11897
+ 5 11631
+ 51 11899
+ 11893 11900
= 11901 1
+ 11620 11897
+ 51 11903
+ 11624 11900
+ 51 11905
= 11906 428
= 11905 1
+ 11416 11897
+ 1 11909
+ 648 11900
+ 5 11911
= 11912 8
= 11911 1
+ 11416 11896
+ 51 11915
+ 648 11899
+ 51 11917
= 11918 428
= 11917 1
spec 11653 11629 11654
subst 11920 11647 11429 11658 11921
refl 11916
law 11923
subst 11919 11915 11429 11922 11924
spec 11489 11896 11496
subst 11914 11916 11457 11925 11926
refl 11910
law 11928
subst 11913 11909 11457 11927 11929
spec 11660 11897 11661
subst 11908 11910 11458 11930 11931
subst 11908 11458 11431 11459 11932
refl 11904
law 11934
subst 11907 11903 11431 11933 11935
+ 11893 1
+ 51 11659
= 11937 11938
spec 10083 11620 10084
spec 11939 11897 11940
subst 11902 11904 11432 11936 11941
* 51 11890
* 428 11890
+ 11943 11944
* 51 11893
* 2717 11893
+ 11946 11947
= 11948 1
+ 11890 11944
+ 11893 11947
= 11951 11937
= 11947 1
+ 1 11425
+ 11890 11954
+ 5 11442
+ 11893 11956
= 11957 1
+ 11620 11954
+ 51 11959
+ 11624 11956
+ 51 11961
= 11962 428
= 11961 1
+ 11416 11954
+ 1 11965
+ 648 11956
+ 5 11967
= 11968 8
spec 11653 11425 11654
refl 11966
law 11971
subst 11969 11965 11629 11970 11972
spec 11660 11954 11661
subst 11964 11966 11896 11973 11974
refl 11960
law 11976
subst 11963 11959 11896 11975 11977
spec 11939 11954 11940
subst 11958 11960 11897 11978 11979
* 1 11890
+ 11943 11981
* 5 11893
+ 11946 11983
= 11984 1
+ 11890 11981
+ 11893 11983
= 11987 11937
= 11983 1
+ 52 11702
+ 8049 11704
= 11991 1
+ 1 11702
+ 5 11704
= 11994 8
refl 11993
law 11996
subst 11995 11702 11425 11711 11997
+ 1 11704
= 11991 11999
refl 11990
law 12001
subst 12000 52 1 8111 12002
subst 11992 11993 11954 11998 12003
spec 8118 11620 8119
subst 11989 11990 11954 12004 12005
refl 11986
law 12007
subst 11988 11981 11954 12006 12008
+ 1 11983
= 11984 12010
= 11946 1
+ 10198 11743
+ 10198 11745
= 12014 1
+ 51 11743
+ 51 11745
= 12017 428
refl 12016
law 12019
subst 12018 11743 11620 11772 12020
= 12014 11776
refl 12013
law 12023
subst 12022 10198 51 10213 12024
subst 12015 12016 11890 12021 12025
spec 10220 11620 10221
subst 12012 12013 11890 12026 12027
refl 11982
law 12029
subst 12011 11943 11890 12028 12030
subst 11985 11986 11955 12009 12031
spec 8219 11890 11799
subst 11953 11982 11955 12032 12033
subst 11953 11955 11897 11980 12034
refl 11950
law 12036
subst 11952 11944 11897 12035 12037
+ 1 11947
= 11948 12039
refl 11945
law 12041
subst 12040 11943 11890 12028 12042
subst 11949 11950 11898 12038 12043
* 11892 1
+ 55 8217
= 12045 12046
spec 8220 428 8221
spec 12047 11890 12048
subst 11895 11945 11898 12044 12049
subst 11895 11898 11432 11942 12050
* 193 1
s 12052
* 11889 12053
* 11892 11422
= 12055 12045
= 11422 1
+ 11620 51
+ 11624 51
= 12059 1
+ 51 11416
+ 1 12061
spec 9539 11416 9541
+ 11416 51
+ 1 12064
+ 648 51
+ 5 12066
= 12067 8
= 11487 11824
spec 15 11416 1746
spec 12069 51 12070
refl 12065
law 12072
subst 12068 12064 12061 12071 12073
spec 11660 51 11661
subst 12060 12065 12062 12074 12075
subst 12060 12062 11890 12063 12076
s 11620
= 1 12059
+ 11620 0
s 12080
+ 11624 0
s 12082
= 12083 193
add0 11620
law 12085
refl 12081
law 12087
subst 12084 12080 11620 12086 12088
addS 11620 0
law 12090
subst 12060 12081 12078 12089 12091
refl 12058
law 12093
subst 12079 12058 12078 12092 12094
= 11422 193
= 11421 1
* 428 1
* 2717 5
= 12099 1
+ 55 11416
+ 358 648
= 12102 11824
refl 12101
law 12104
subst 12103 55 1 8613 12105
spec 8219 1 11799
subst 12100 12101 11620 12106 12107
= 11421 64
refl 12052
law 12110
subst 12109 193 428 10684 12111
subst 12097 12098 11620 12108 12112
refl 12053
law 12114
subst 12096 12052 11620 12113 12115
subst 12057 12078 12058 12095 12116
subst 12057 12058 11890 12077 12117
refl 12054
law 12119
subst 12056 12053 11890 12118 12120
* 1 11422
= 11423 12122
s 193
= 5614 1
+ 428 51
+ 2717 51
= 12127 1
+ 51 10665
+ 51 10633
= 12130 428
refl 12129
law 12132
subst 12131 10665 428 10667 12133
spec 10082 51 10661
subst 12128 12129 11889 12134 12135
s 428
= 1 12127
+ 428 0
s 12139
+ 2717 0
s 12141
= 12142 193
add0 428
law 12144
refl 12140
law 12146
subst 12143 12139 428 12145 12147
addS 428 0
law 12149
subst 12128 12140 12137 12148 12150
refl 12126
law 12152
subst 12138 12126 12137 12151 12153
= 5614 193
refl 12124
law 12156
subst 12155 193 428 10684 12157
subst 12125 12137 12126 12154 12158
subst 12125 12126 11889 12136 12159
* 12124 12053
refl 12161
law 12162
subst 12123 12124 11889 12160 12163
subst 11424 12054 11891 12121 12164
subst 11424 11891 11432 12051 12165
subst 11424 11432 11435 11888 12166
subst 11419 193 5 11420 12167
mp 11412 11413 12168
intro 12169
mp 11409 1746 12170
intro 12171
gen 12172
mp 196 11403 12173
intro 12174
dne 12175
intro 12176
gen 12177
mp 656 11401 12178
intro 12179
spec 198 1 1746
spec 2915 1 2916
mp 592 12182 1746
subst 1842 1 0 1746 2171
mp 2913 12183 12184
intro 12185
mp 192 12181 12186
intro 12187
gen 12188
mp 647 12180 12189
intro 12190
= 8 261
imp 12192 89
all 12193
imp 12194 89
imp 12195 631
imp 592 12196
all 12197
imp 12198 635
imp 12199 89
imp 12200 89
imp 592 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 643 12206
all 12207
imp 216 89
all 12209
imp 12210 89
imp 12211 631
imp 592 12212
all 12213
imp 12214 200
imp 12215 89
imp 12216 89
imp 592 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
ind 643
= 59 168
imp 12224 89
all 12225
imp 12226 89
imp 12211 12227
imp 592 12228
all 12229
imp 102 89
imp 12230 12231
imp 12232 89
imp 12233 89
imp 432 12234
imp 12235 89
spec 12220 193 1746
mp 432 1746 10602
= 428 0
imp 12239 89
all 12240
imp 12241 89
spec 181 0 1746
imp 108 592
imp 588 12244
all 12245
spec 125 51 1746
spec 12246 1 12247
spec 12245 0 12248
mp 592 12249 1746
mp 12211 12250 1746
mp 12242 12243 12251
intro 12252
dne 12253
intro 12254
intro 12255
gen 12256
mp 12230 1746 12257
mp 102 12258 7354
intro 12259
mp 12233 12238 12260
intro 12261
mp 12236 12237 12262
intro 12263
mp 12222 12223 12264
= 8 238
imp 12266 89
all 12267
imp 12268 89
imp 12269 631
imp 592 12270
all 12271
imp 848 89
imp 12272 12273
imp 12274 89
imp 12275 89
imp 592 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
* 5 168
= 428 12282
imp 12283 89
all 12284
imp 12285 89
* 17 261
= 59 12287
imp 12288 89
all 12289
imp 12290 89
imp 12195 12291
imp 592 12292
all 12293
= 113 12282
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12294 12299
imp 12300 89
imp 12301 89
imp 12286 12302
imp 12303 89
spec 12279 11866 1746
= 428 168
imp 12306 89
all 12307
imp 12308 89
spec 599 1 1746
spec 598 6 12310
mp 592 12311 1746
spec 432 5 1746
mp 12309 12312 12313
mp 12286 1746 12314
= 1 168
imp 12316 89
= 70 112
imp 12318 89
all 12319
imp 12320 89
= 70 148
imp 12322 89
all 12323
imp 12324 89
imp 12321 12325
spec 612 1 1746
spec 611 5 12327
spec 12326 168 12328
imp 672 720
imp 592 12330
spec 12331 1 1746
mp 592 12332 1746
spec 614 17 9915
spec 209 168 9913
mp 12195 12335 1746
mp 12317 12336 1746
mp 278 12334 12337
mp 627 12333 12338
mp 631 12329 12339
mp 12291 1746 12340
intro 12341
= 64 12282
spec 12289 5 1746
= 10036 12287
subst 1842 1 168 1746 2171
* 1 261
= 266 12347
spec 66 168 1746
spec 12348 5 12349
subst 12345 168 1 12346 12350
mp 12343 12344 12351
intro 12352
mp 12291 1746 12353
intro 12354
mp 12317 12342 12355
intro 12356
dne 12357
intro 12358
intro 12359
gen 12360
mp 12294 1746 12361
= 8 12282
imp 12363 89
all 12364
imp 12365 89
spec 6475 1 6476
spec 7523 11866 12367
mp 121 12368 1746
spec 622 1 1746
spec 621 6 12370
mp 12309 12371 12313
mp 12366 12369 12372
mp 12298 12362 12373
intro 12374
mp 12301 12315 12375
intro 12376
mp 12304 12305 12377
intro 12378
intro 12379
mp 121 1746 1746
intro 12381
intro 12382
mp 636 1746 12383
intro 12384
dne 12385
mp 121 12380 12386
intro 12387
mp 634 1746 1746
intro 12389
intro 12390
mp 636 1746 12391
intro 12392
dne 12393
mp 634 12388 12394
intro 12395
mp 637 1746 1746
intro 12397
intro 12398
mp 639 1746 12399
intro 12400
dne 12401
mp 637 12396 12402
intro 12403
mp 639 1746 6649
intro 12405
dne 12406
mp 592 12404 12407
intro 12408
mp 640 12409 1746
mp 12281 1746 12410
intro 12411
gen 12412
mp 642 1746 12413
intro 12414
dne 12415
intro 12416
gen 12417
mp 12208 12265 12418
gen 12419
mp 645 12191 12420
intro 12421
+ 8052 1
= 12423 69
imp 12424 89
all 12425
imp 12426 89
= 25 8052
imp 12428 89
all 12429
imp 12430 89
= 113 8894
imp 12432 89
all 12433
imp 12434 89
+ 8894 1
= 12436 5
imp 12437 89
all 12438
imp 12439 89
imp 12440 121
imp 12435 12441
spec 7524 8049 7525
spec 12442 59 12443
= 5 8049
imp 1802 121
spec 110 5 1746
spec 12446 8049 12447
= 1 8052
refl 8049
law 12450
subst 12449 8049 5 8075 12451
mp 12445 12448 12452
mp 12431 12444 12453
= 12436 148
imp 12455 89
all 12456
imp 12457 89
imp 592 12458
imp 9726 12459
= 147 8905
imp 12461 89
all 12462
imp 12463 89
imp 108 12464
imp 7574 12465
all 12466
= 2234 112
imp 12468 89
all 12469
imp 12470 89
+ 3007 1
= 12472 148
imp 12473 89
all 12474
imp 12475 89
imp 108 12476
imp 12471 12477
all 12478
all 12479
spec 157 5 1746
spec 12480 5 12481
spec 12467 51 12482
spec 12460 1 12483
mp 6680 12484 6682
mp 592 12485 1746
mp 12427 12454 12486
intro 12487
gen 12488
gen 12489
mp 623 12422 12490
intro 12491
+ 10635 1
= 12493 10633
imp 12494 89
all 12495
imp 12496 89
= 8772 18
imp 12498 89
all 12499
imp 12500 89
imp 12501 2672
all 12502
spec 166 5 1746
spec 12503 1 12504
spec 164 51 12505
= 169 10633
imp 12507 89
all 12508
imp 12509 89
= 12493 168
imp 12511 89
all 12512
imp 12513 89
+ 9056 1
= 12515 261
imp 12516 89
all 12517
imp 12518 89
= 12515 5
imp 12520 89
all 12521
imp 12522 89
imp 5354 12523
imp 12519 12524
+ 8228 1
= 12526 17
imp 12527 89
all 12528
imp 12529 89
= 12526 5
imp 12531 89
all 12532
imp 12533 89
imp 108 12534
imp 12530 12535
all 12536
spec 125 10633 1746
spec 12537 6 12538
spec 12525 10665 12539
= 10633 6
imp 10637 12523
spec 110 10633 1746
spec 12542 6 12543
refl 6
law 12545
subst 12316 6 2717 10654 12546
subst 10637 2717 6 12547 10634
mp 12541 12544 12548
mp 12514 12540 12549
= 7 10633
imp 12551 89
all 12552
imp 12553 89
= 400 168
imp 12555 89
all 12556
imp 12557 89
imp 186 5354
imp 12558 12559
spec 6743 193 6744
spec 12560 10665 12561
mp 173 12562 1746
= 193 10665
imp 10664 186
spec 110 193 1746
spec 12565 10665 12566
subst 10668 10665 428 10667 10682
subst 10664 428 10665 12568 10684
mp 12564 12567 12569
mp 12554 12563 12570
mp 12510 12550 12571
mp 12497 12506 12572
intro 12573
gen 12574
gen 12575
mp 616 12492 12576
intro 12577
= 1840 657
imp 12579 89
all 12580
imp 12581 89
* 112 64
= 12583 69
spec 12580 64 1746
* 127 3002
= 12586 1
* 601 5
* 8905 17
= 12589 10036
refl 12588
law 12591
subst 12590 601 17 1746 12592
= 1 12589
spec 9412 1 9413
spec 8940 5 12595
subst 12594 12588 12583 12596 12592
subst 12587 12588 69 12593 12597
mp 12584 12585 12598
intro 12599
mp 12582 1746 12600
intro 12601
gen 12602
mp 604 1746 12603
intro 12604
dne 12605
intro 12606
gen 12607
gen 12608
gen 12609
mp 613 12578 12610
intro 12611
+ 10198 1
= 12613 69
imp 12614 89
all 12615
imp 12616 89
= 428 10198
imp 12618 89
all 12619
imp 12620 89
= 12613 5
imp 12622 89
all 12623
imp 12624 89
imp 12625 592
imp 12621 12626
spec 12246 10198 12247
spec 12627 59 12628
= 51 10198
= 51 1
imp 12631 592
spec 110 51 1746
spec 12632 10198 12633
= 1 10198
refl 10198
law 12636
subst 12635 10198 51 10213 12637
mp 12630 12634 12638
mp 12621 12629 12639
= 12613 148
imp 12641 89
all 12642
imp 12643 89
imp 592 12644
imp 782 12645
= 7585 8905
imp 12647 89
all 12648
imp 12649 89
imp 108 12650
imp 668 12651
all 12652
spec 7600 5 7601
spec 12653 51 12654
spec 12646 1 12655
mp 588 12656 1746
mp 592 12657 1746
mp 12617 12640 12658
intro 12659
intro 12660
gen 12661
gen 12662
mp 600 12612 12663
intro 12664
= 51 365
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 363 12670
imp 12671 89
= 51 300
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 298 12677
imp 12678 89
= 51 388
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 386 12684
imp 12685 89
imp 12679 12686
imp 376 12687
all 12688
all 12689
imp 12672 89
imp 12690 12691
imp 12692 89
imp 12693 89
imp 12672 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
spec 582 51 1746
s 10198
= 357 12701
imp 12702 89
all 12703
imp 12704 89
* 1 12701
+ 12706 51
= 51 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12705 12712
imp 12713 89
* 168 51
s 12715
= 7 12716
imp 12717 89
all 12718
imp 12719 89
* 1 12716
+ 12721 5
= 51 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 12720 12727
imp 12728 89
* 380 51
s 12730
= 379 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 377
= 51 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
imp 12729 12744
imp 376 12745
all 12746
all 12747
imp 12714 89
imp 12748 12749
imp 12750 89
imp 12751 89
imp 12714 12752
imp 12753 89
spec 12697 51 1746
+ 356 0
= 12756 12701
spec 12703 0 1746
= 12756 1
+ 51 51
= 1 12701
= 12701 1
= 1 12760
= 12760 1
+ 51 0
s 12765
= 12766 193
add0 51
law 12768
refl 12766
law 12770
subst 12767 12765 51 12769 12771
addS 51 0
law 12773
subst 12764 12766 356 12772 12774
refl 12760
law 12776
subst 12763 12760 356 12775 12777
= 12701 193
refl 12701
law 12780
subst 12779 10198 51 10213 12781
subst 12762 356 12760 12778 12782
subst 12761 12701 12760 12783 12781
+ 12760 0
add0 12760
law 12786
= 12756 10670
refl 12756
law 12789
subst 12788 356 12760 12778 12790
subst 12759 12785 12760 12787 12791
subst 12759 12760 12701 12784 12792
mp 12757 12758 12793
intro 12794
mp 12705 1746 12795
* 0 12701
+ 12797 51
= 51 12798
spec 12709 0 1746
= 1 12798
= 12798 1
+ 0 51
spec 3 51 1746
= 12798 10665
= 12797 1
* 0 12760
spec 49 12760 1746
= 12797 48
refl 12797
law 12810
subst 12809 12701 12760 12783 12811
subst 12806 12807 0 12808 12812
refl 12798
law 12814
subst 12805 12797 0 12813 12815
subst 12802 12803 51 12804 12816
subst 12801 12798 51 12817 12815
mp 12799 12800 12818
intro 12819
mp 12711 12796 12820
intro 12821
mp 12714 1746 12822
mp 12748 1746 6756
mp 12714 12824 12822
intro 12825
mp 12751 12823 12826
intro 12827
mp 12754 12755 12828
intro 12829
mp 12699 12700 12830
intro 12831
mp 584 12665 12832
intro 12833
imp 204 89
spec 236 1 1746
spec 235 5 12836
mp 12835 12837 1746
mp 186 1746 12838
intro 12839
dne 12840
intro 12841
gen 12842
gen 12843
mp 572 12834 12844
intro 12845
= 239 4811
imp 12847 89
all 12848
imp 12849 89
+ 4816 127
= 17 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
imp 12858 89
imp 4808 12859
imp 12860 89
imp 12861 89
imp 372 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 4836 104
imp 12870 12871
all 12872
all 12873
imp 567 12874
all 12875
= 239 359
imp 12877 89
all 12878
imp 12879 89
+ 364 127
= 17 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12880 12886
imp 12887 89
imp 12888 89
imp 399 12889
imp 12890 89
imp 12891 89
imp 372 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 424 104
imp 12900 12901
all 12902
all 12903
ind 567
spec 426 5 1746
mp 12900 12906 1746
subst 1802 51 1 4796 12907
intro 12908
intro 12909
gen 12910
gen 12911
mp 12904 12905 12912
= 17 266
imp 12914 89
imp 1146 12915
imp 12916 89
imp 12917 89
all 12918
= 400 5003
imp 12920 89
all 12921
imp 12922 89
+ 5008 112
= 17 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
imp 4997 12932
imp 12933 89
imp 12934 89
imp 372 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
= 5 249
imp 12944 89
imp 2954 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12943 12950
spec 538 17 1746
spec 12951 5 12952
mp 12870 12953 1746
= 17 249
imp 12955 89
imp 2954 12956
imp 12957 89
imp 12958 89
all 12959
= 239 5003
imp 12961 89
all 12962
imp 12963 89
+ 5008 127
= 17 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 12964 12970
imp 12971 89
imp 12972 89
imp 4997 12973
imp 12974 89
imp 12975 89
imp 372 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 5069 89
imp 5116 12985
imp 12986 89
imp 12987 89
imp 372 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
= 5 10805
imp 12997 89
imp 2896 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 12996 13003
spec 538 112 1746
spec 13004 5 13005
mp 12984 13006 1746
= 11272 1
mp 12955 1746 1746
intro 13009
intro 13010
mp 12957 1746 13011
intro 13012
dne 13013
subst 7871 17 249 13014 7878
= 11272 10805
imp 2896 1802
imp 2264 13017
imp 1801 104
imp 1372 13019
all 13020
spec 13021 5 1746
spec 13018 1 13022
= 112 246
imp 13024 89
imp 3103 13025
mp 3103 1746 1746
intro 13027
intro 13028
mp 13026 1746 13029
intro 13030
dne 13031
mp 3103 13023 13032
mp 2954 1746 1746
intro 13034
intro 13035
mp 12957 1746 13036
intro 13037
dne 13038
mp 2954 13033 13039
refl 246
law 13041
subst 13016 5 1 13040 13042
subst 13008 249 17 13015 13043
mp 13024 1746 1746
intro 13045
intro 13046
mp 13026 1746 13047
intro 13048
dne 13049
subst 2993 246 17 13044 13050
mp 2900 1746 13051
intro 13052
gen 13053
mp 12960 13007 13054
intro 13055
dne 13056
mp 37 1746 13057
intro 13058
gen 13059
mp 12919 12954 13060
intro 13061
dne 13062
intro 13063
intro 13064
gen 13065
gen 13066
intro 13067
gen 13068
mp 12876 12913 13069
mp 568 12846 13070
intro 13071
imp 12919 89
= 112 249
imp 13074 89
imp 2954 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
s 11272
= 7 13081
imp 13082 89
all 13083
imp 13084 89
* 1 13081
+ 13086 5
= 112 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13085 13092
imp 13093 89
imp 13094 89
all 13095
imp 5195 89
all 13097
imp 13098 89
all 13099
spec 455 5 1746
spec 13100 1 13101
spec 453 112 13102
= 127 10805
imp 13104 89
imp 2896 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
spec 13108 1 1746
= 127 365
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 363 13116
imp 13117 89
= 457 300
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 298 13123
imp 13124 89
= 457 388
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 386 13130
imp 13131 89
imp 13125 13132
imp 1116 13133
all 13134
all 13135
= 169 1121
imp 13137 89
all 13138
imp 13139 89
+ 1126 17
= 127 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
imp 13148 89
imp 13136 13149
imp 13150 89
imp 13151 89
imp 13118 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
spec 2952 17 1746
= 357 5264
imp 13159 89
all 13160
imp 13161 89
+ 5269 51
= 112 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 13162 13168
imp 13169 89
* 380 127
s 13171
= 379 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 377
= 240 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
imp 959 13185
imp 498 13186
all 13187
all 13188
imp 13189 13095
imp 13190 89
imp 13191 89
imp 13170 13192
imp 13193 89
spec 13155 5 1746
mp 13170 1746 1746
= 400 1222
imp 13197 89
all 13198
imp 13199 89
* 5308 240
s 13201
= 5383 13202
imp 13203 89
all 13204
imp 13205 89
* 1 13202
+ 13207 4624
= 457 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
imp 6021 13215
imp 13200 13216
* 380 457
s 13218
= 379 13219
imp 13220 89
all 13221
imp 13222 89
* 1 13219
+ 13224 377
= 494 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13223 13230
imp 13231 89
imp 815 13232
imp 5073 13233
all 13234
spec 13235 5 1746
spec 13217 1 13236
= 1673 1022
imp 13238 89
all 13239
imp 13240 89
imp 1905 5354
imp 6528 13242
spec 6743 457 6744
spec 13243 458 13244
mp 498 13245 1746
spec 102 457 1746
mp 13241 13246 13247
mp 4805 13237 13248
mp 959 13249 1746
intro 13250
intro 13251
gen 13252
gen 13253
mp 13189 1746 13254
mp 13094 13255 1746
intro 13256
mp 13191 13196 13257
intro 13258
mp 13194 13195 13259
intro 13260
mp 13157 13158 13261
intro 13262
mp 2954 1746 13263
+ 503 1
* 4809 17
s 13266
= 13265 13267
imp 13268 89
all 13269
imp 13270 89
* 1 13267
+ 13272 502
= 112 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13271 13278
imp 13279 89
= 239 13267
imp 13281 89
all 13282
imp 13283 89
+ 13272 127
= 112 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13284 13290
imp 13291 89
* 5001 112
s 13293
= 1046 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 240
= 127 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
= 7 13294
imp 13308 89
all 13309
imp 13310 89
+ 13299 5
= 127 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13311 13317
imp 13318 89
imp 13319 2993
imp 13307 13320
* 5054 127
s 13322
= 169 13323
imp 13324 89
all 13325
imp 13326 89
* 1 13323
+ 13328 17
= 240 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 13327 13334
imp 13335 89
= 7 13323
imp 13337 89
all 13338
imp 13339 89
+ 13328 5
= 240 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
imp 13348 104
imp 13336 13349
all 13350
imp 6021 104
imp 6009 13352
all 13353
all 13354
= 494 329
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 327 13360
imp 13361 89
= 494 341
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 340 13367
imp 13368 89
imp 13369 104
imp 13362 13370
all 13371
all 13372
all 13373
spec 354 17 1746
spec 13374 5 13375
spec 13355 238 13376
spec 13351 112 13377
spec 13321 249 13378
mp 13292 13379 1746
= 1046 241
imp 13381 89
all 13382
imp 13383 89
= 1753 458
imp 13385 89
all 13386
imp 13387 89
* 458 112
s 13389
= 7 13390
imp 13391 89
all 13392
imp 13393 89
* 1 13390
+ 13395 5
= 127 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13394 13401
imp 13402 89
+ 1121 1
= 13404 13294
imp 13405 89
all 13406
imp 13407 89
+ 13299 1120
= 127 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13408 13414
imp 13415 89
imp 13403 13416
imp 13388 13417
imp 4805 13186
all 13419
spec 13420 127 1746
spec 13418 1 13421
spec 92 238 1746
mp 13384 13422 13423
mp 13094 13424 1746
mp 13280 13380 13425
mp 13074 13264 13426
intro 13427
mp 13077 13111 13428
intro 13429
mp 13110 1746 13430
intro 13431
gen 13432
mp 13096 13103 13433
intro 13434
dne 13435
intro 13436
mp 481 1746 1746
intro 13438
intro 13439
mp 483 1746 13440
intro 13441
dne 13442
mp 481 13437 13443
intro 13444
mp 465 1746 1746
intro 13446
intro 13447
mp 483 1746 13448
intro 13449
dne 13450
mp 465 13445 13451
intro 13452
mp 484 1746 1746
intro 13454
intro 13455
mp 486 1746 13456
intro 13457
dne 13458
mp 484 13453 13459
intro 13460
mp 486 1746 5912
intro 13462
dne 13463
mp 372 13461 13464
intro 13465
mp 487 13466 1746
mp 13080 1746 13467
intro 13468
gen 13469
mp 489 1746 13470
intro 13471
dne 13472
mp 13073 1746 13473
intro 13474
gen 13475
mp 492 1746 13476
intro 13477
dne 13478
intro 13479
gen 13480
gen 13481
mp 539 13072 13482
intro 13483
imp 316 89
all 13485
+ 759 5
= 13487 17
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 340 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
* 193 5
spec 444 13498 1746
spec 13497 17 13499
imp 348 89
all 13501
imp 13502 89
spec 13501 1 1746
= 13487 240
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 340 13509
imp 13510 89
imp 13511 348
* 685 1
+ 13513 5
= 13514 457
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 5032 13519
imp 13520 89
imp 13521 5041
all 13522
= 309 494
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 298 13528
imp 13529 89
= 494 300
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 298 13535
imp 13536 89
imp 13530 13537
all 13538
all 13539
spec 449 112 1746
spec 13540 17 13541
spec 13523 5 13542
spec 13512 1 13543
mp 316 13544 1746
mp 307 13504 13545
intro 13546
mp 13503 1746 13547
intro 13548
gen 13549
mp 13486 13500 13550
intro 13551
dne 13552
gen 13553
gen 13554
gen 13555
mp 456 13484 13556
intro 13557
mp 298 1746 1746
intro 13559
intro 13560
mp 315 1746 13561
intro 13562
dne 13563
mp 298 1746 13564
mp 313 1746 1746
intro 13566
intro 13567
mp 315 1746 13568
intro 13569
dne 13570
spec 331 1 1746
+ 7462 17
= 13573 42
= 759 328
spec 66 294 1746
spec 13575 1 13576
refl 309
law 13578
subst 13574 308 299 13577 13579
= 1 13573
subst 13581 309 127 1746 13579
subst 1749 309 300 13580 13582
mp 301 13572 13583
intro 13584
mp 333 1746 13585
intro 13586
gen 13587
mp 312 13571 13588
intro 13589
dne 13590
mp 304 13565 13591
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 450 13558 13598
intro 13599
= 279 168
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 278 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 443 13610
all 13611
= 7 168
imp 13613 89
all 13614
imp 13615 89
+ 529 5
= 13617 0
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13616 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
ind 443
+ 58 0
= 13629 0
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 432 13634
imp 13635 89
spec 13625 0 1746
* 193 0
+ 13638 0
= 13639 0
spec 13631 0 1746
* 6 0
+ 13642 0
= 13643 1
mul0 193
law 13645
add0 13638
law 13647
subst 13644 13638 0 13646 13648
mp 13640 13641 13649
intro 13650
mp 13633 12238 13651
intro 13652
mp 13636 13637 13653
intro 13654
mp 13627 13628 13655
+ 249 5
= 13657 261
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 9704 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
mp 437 1746 1746
intro 13668
intro 13669
mp 439 1746 13670
intro 13671
dne 13672
+ 10805 5
= 13674 238
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 9795 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
= 6 261
imp 13685 89
= 5303 238
imp 13687 89
all 13688
imp 13689 89
+ 249 168
= 13691 261
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13690 13696
imp 13697 89
spec 13682 6 1746
imp 10632 89
= 5309 5
imp 13701 89
all 13702
imp 13703 89
imp 13700 13704
imp 5354 13705
spec 210 6 1746
spec 13706 261 13707
mp 6688 13708 1746
mp 13686 13709 1746
mp 13690 1746 13710
+ 266 6
= 13712 168
spec 13693 1 1746
+ 246 168
= 13715 1
s 279
+ 246 17
s 13718
= 13719 193
refl 13717
law 13721
subst 13720 279 17 1746 13722
addS 266 5
law 13724
subst 13716 13717 168 13723 13725
mp 13713 13714 13726
intro 13727
mp 13695 13711 13728
intro 13729
mp 13698 13699 13730
intro 13731
mp 13684 1746 13732
intro 13733
+ 249 0
= 13735 261
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 4856 13740
imp 13741 89
spec 13682 0 1746
spec 432 112 1746
mp 4856 1746 13744
* 261 193
+ 13746 0
= 13747 168
spec 13737 193 1746
* 238 6
+ 13750 0
= 13751 1
+ 266 261
+ 246 238
= 13754 1
+ 64 1
+ 64 168
= 13756 13757
= 1 238
subst 12316 6 261 1746 12546
refl 261
law 13761
subst 13759 261 6 13760 13762
+ 58 6
refl 13764
law 13765
subst 13758 6 261 13763 13766
subst 13755 13712 168 13726 13767
mulS 261 1
law 13769
add0 13746
law 13771
subst 13752 13746 13753 13770 13772
subst 13752 13753 168 13768 13773
mp 13748 13749 13774
intro 13775
mp 13739 13745 13776
intro 13777
mp 13742 13743 13778
intro 13779
mp 13684 1746 13780
intro 13781
mp 13686 13734 13782
intro 13783
dne 13784
mp 13684 1746 13785
intro 13786
gen 13787
mp 436 13673 13788
intro 13789
dne 13790
intro 13791
mp 278 1746 1746
intro 13793
intro 13794
mp 439 1746 13795
intro 13796
dne 13797
mp 278 13792 13798
mp 13667 1746 13799
intro 13800
gen 13801
mp 442 1746 13802
intro 13803
dne 13804
intro 13805
gen 13806
mp 13612 13656 13807
gen 13808
mp 445 13600 13809
intro 13810
imp 97 432
spec 175 0 1746
spec 13812 1 13813
mp 97 13814 9686
gen 13815
mp 433 13811 13816
intro 13817
= 5 51
= 17 51
= 239 5264
imp 13821 89
all 13822
imp 13823 89
+ 5269 127
= 112 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
imp 5277 2349
imp 13832 13833
= 169 5226
imp 13835 89
all 13836
imp 13837 89
+ 5231 17
= 127 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13838 13844
imp 13845 89
= 7 5226
imp 13847 89
all 13848
imp 13849 89
+ 5231 5
= 127 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 104
imp 13846 13859
all 13860
= 457 329
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 327 13866
imp 13867 89
= 457 341
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 340 13873
imp 13874 89
imp 13875 104
imp 13868 13876
all 13877
all 13878
all 13879
spec 354 5 1746
spec 13880 1 13881
spec 352 0 13882
spec 13861 17 13883
spec 13834 51 13884
mp 412 13885 1746
mp 372 13886 1746
intro 13887
mp 412 1746 1746
intro 13889
intro 13890
mp 414 1746 13891
intro 13892
dne 13893
mp 412 13888 13894
intro 13895
mp 399 1746 1746
intro 13897
intro 13898
mp 414 1746 13899
intro 13900
dne 13901
mp 399 13896 13902
intro 13903
mp 415 1746 1746
intro 13905
intro 13906
mp 417 1746 13907
intro 13908
dne 13909
mp 415 13904 13910
intro 13911
mp 417 1746 5912
intro 13913
dne 13914
mp 372 13912 13915
intro 13916
mp 418 13917 1746
mp 13820 1746 13918
intro 13919
gen 13920
mp 420 1746 13921
intro 13922
dne 13923
mp 13819 1746 13924
intro 13925
gen 13926
mp 423 1746 13927
intro 13928
dne 13929
intro 13930
gen 13931
mp 427 13818 13932
intro 13933
+ 759 17
= 13935 240
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 327 13940
imp 13941 89
+ 7626 112
= 13943 457
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 7443 13948
imp 13949 89
= 7 6800
imp 13951 89
all 13952
imp 13953 89
+ 7626 5
= 13955 457
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13954 13960
imp 13961 89
imp 13962 1802
imp 13950 13963
+ 7638 17
= 13965 494
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 6839 13970
imp 13971 89
= 7 6835
imp 13973 89
all 13974
imp 13975 89
+ 7638 5
= 13977 494
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13976 13982
imp 13983 89
imp 13984 104
imp 13972 13985
all 13986
= 267 902
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 265 13992
imp 13993 89
= 279 902
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 278 13999
imp 14000 89
imp 14001 104
imp 13994 14002
all 14003
all 14004
spec 291 127 1746
spec 14005 293 14006
spec 13987 5 14007
spec 13964 1 14008
+ 6805 5
= 457 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 13954 14015
imp 14016 89
imp 14017 13962
+ 7660 5
= 14019 494
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 806 14024
imp 14025 89
imp 815 14026
all 14027
= 902 300
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 298 14033
imp 14034 89
= 309 902
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 298 14040
imp 14041 89
imp 14035 14042
all 14043
all 14044
spec 320 127 1746
spec 14045 112 14046
spec 14028 17 14047
spec 14018 5 14048
mp 336 14049 1746
mp 13942 14009 14050
spec 14018 1 14048
mp 348 14052 1746
mp 13511 14051 14053
intro 14054
intro 14055
gen 14056
gen 14057
gen 14058
gen 14059
gen 14060
mp 355 13934 14061
intro 14062
mp 306 1746 13561
intro 14064
dne 14065
mp 298 1746 14066
spec 13937 1 1746
= 13573 1
subst 14069 300 127 7384 13580
mp 310 14068 14070
intro 14071
mp 13939 1746 14072
intro 14073
gen 14074
mp 303 7377 14075
intro 14076
dne 14077
mp 313 14067 14078
intro 14079
intro 14080
gen 14081
gen 14082
gen 14083
gen 14084
mp 321 14063 14085
intro 14086
imp 251 89
all 14088
= 247 13718
= 4653 2794
imp 14091 2901
spec 4662 17 4663
spec 14092 246 14093
+ 11272 127
= 14095 1
+ 10805 112
+ 11272 112
= 14097 14098
imp 627 1802
imp 121 14100
spec 214 5 1746
spec 14101 1 14102
= 400 241
imp 14104 89
all 14105
imp 14106 89
= 239 458
imp 14108 89
all 14109
imp 14110 89
+ 502 112
= 14112 457
+ 10805 127
= 14114 457
imp 14115 204
imp 14113 14116
imp 14111 14117
= 1046 1022
imp 14119 89
all 14120
imp 14121 89
+ 1120 127
= 14123 494
* 458 1
+ 14125 240
= 14126 494
imp 14127 204
imp 14124 14128
imp 14122 14129
all 14130
= 1753 1222
imp 14132 89
all 14133
imp 14134 89
+ 1483 240
= 14136 902
* 1022 1
+ 14138 17
= 14139 902
imp 14140 204
imp 14137 14141
imp 14135 14142
all 14143
all 14144
= 239 1187
imp 14146 89
all 14147
imp 14148 89
+ 1223 112
= 14150 935
* 1222 1
+ 14152 17
= 14153 935
imp 14154 204
imp 14151 14155
imp 14149 14156
all 14157
all 14158
all 14159
= 247 1036
= 250 1036
imp 14162 204
imp 14161 14163
imp 245 14164
all 14165
all 14166
all 14167
all 14168
spec 259 240 1746
spec 14169 127 14170
spec 14160 17 14171
spec 14145 112 14172
spec 14131 1 14173
spec 14118 5 14174
mp 14107 14175 1746
mp 251 14176 1746
mp 248 14177 1746
mp 108 14103 14178
= 1046 458
imp 14180 89
all 14181
imp 14182 89
= 14095 457
= 14097 457
imp 14185 627
imp 14184 14186
imp 14183 14187
= 1753 1022
imp 14189 89
all 14190
imp 14191 89
+ 1120 240
= 14193 494
+ 14125 127
= 14195 494
imp 14196 204
imp 14194 14197
imp 14192 14198
all 14199
= 1023 1222
imp 14201 89
all 14202
imp 14203 89
+ 1483 457
= 14205 902
imp 14206 14141
imp 14204 14207
all 14208
all 14209
spec 14160 112 14171
spec 14210 17 14211
spec 14200 5 14212
spec 14188 1 14213
mp 245 14214 1746
mp 248 14215 1746
mp 251 14216 1746
mp 204 14179 14217
subst 1752 5 1 14218 1838
subst 1842 1 5 14219 2171
refl 13718
law 14221
subst 14099 5 1 14220 14222
= 1 14112
refl 250
law 14225
subst 14224 250 240 1746 14226
subst 4499 250 13718 14223 14227
subst 14096 240 13718 14228 1746
mp 14090 14094 14229
mp 2900 1746 14230
intro 14231
gen 14232
mp 14089 1746 14233
intro 14234
dne 14235
mp 37 1746 14236
intro 14237
gen 14238
mp 270 1746 14239
intro 14240
dne 14241
intro 14242
mp 283 1746 1746
intro 14244
intro 14245
mp 285 1746 14246
intro 14247
dne 14248
mp 283 14243 14249
intro 14250
mp 285 1746 13795
intro 14252
dne 14253
mp 278 14251 14254
intro 14255
mp 286 14256 1746
intro 14257
mp 271 1746 1746
intro 14259
intro 14260
mp 273 1746 14261
intro 14262
dne 14263
mp 271 14258 14264
intro 14265
mp 265 1746 1746
intro 14267
intro 14268
mp 273 1746 14269
intro 14270
dne 14271
mp 265 14266 14272
intro 14273
mp 274 14274 1746
intro 14275
intro 14276
gen 14277
gen 14278
gen 14279
gen 14280
mp 292 14087 14281
intro 14282
s 14095
+ 14284 1
= 14285 14095
imp 14286 89
all 14287
imp 14288 89
spec 181 247 1746
+ 14112 1
= 14291 14095
imp 14292 89
all 14293
imp 14294 89
= 14285 14112
imp 14296 89
all 14297
imp 14298 89
+ 13389 240
s 14300
+ 14301 1
* 458 17
+ 14303 127
= 14302 14304
imp 14305 89
all 14306
imp 14307 89
+ 14304 1
= 14309 5
imp 14310 89
all 14311
imp 14312 89
= 14302 5
imp 14314 89
all 14315
imp 14316 89
imp 14313 14317
imp 14308 14318
* 1022 127
+ 14320 457
s 14321
+ 14322 1
= 14323 17
imp 14324 89
all 14325
imp 14326 89
= 14323 5
imp 14328 89
all 14329
imp 14330 89
imp 108 14331
imp 14327 14332
all 14333
s 247
spec 125 14335 1746
spec 14334 250 14336
spec 14319 247 14337
+ 11272 241
+ 14339 1
= 14340 14112
imp 14341 89
all 14342
imp 14343 89
= 14285 14339
imp 14345 89
all 14346
imp 14347 89
+ 13389 458
= 14302 14349
imp 14350 89
all 14351
imp 14352 89
+ 14349 1
= 14354 5
imp 14355 89
all 14356
imp 14357 89
imp 14358 14317
imp 14353 14359
spec 14334 13754 14336
spec 14360 250 14361
+ 11272 238
+ 14363 1
= 14364 14339
imp 14365 89
all 14366
imp 14367 89
= 14285 14363
imp 14369 89
all 14370
imp 14371 89
+ 13389 241
= 14302 14373
imp 14374 89
all 14375
imp 14376 89
+ 14373 1
= 14378 5
imp 14379 89
all 14380
imp 14381 89
imp 14382 14317
imp 14377 14383
+ 246 261
spec 14334 14385 14336
spec 14384 13754 14386
= 14335 14385
= 14284 1
imp 14389 14317
spec 110 14335 1746
spec 14390 14385 14391
= 1 14363
addS 246 112
law 14394
refl 14385
law 14396
subst 14393 14385 14335 14395 14397
mp 14388 14392 14398
mp 14372 14387 14399
+ 11272 1
= 14401 11272
imp 14402 89
all 14403
imp 14404 89
+ 13389 1
= 14406 13389
imp 14407 89
all 14408
imp 14409 89
+ 13389 5
= 14378 14411
imp 14412 89
all 14413
imp 14414 89
imp 2867 14415
imp 14410 14416
+ 14320 1
= 14418 14320
imp 14419 89
all 14420
imp 14421 89
+ 14320 17
+ 14423 1
+ 14320 5
= 14424 14425
imp 14426 89
all 14427
imp 14428 89
imp 108 14429
imp 14422 14430
all 14431
+ 5774 1
= 14433 112
imp 14434 89
all 14435
imp 14436 89
+ 5774 17
+ 14438 1
= 14439 135
imp 14440 89
all 14441
imp 14442 89
imp 108 14443
imp 14437 14444
all 14445
all 14446
spec 144 246 1746
spec 14447 246 14448
spec 14432 261 14449
spec 14417 238 14450
spec 92 246 1746
mp 14405 14451 14452
mp 245 14453 1746
mp 14368 14400 14454
mp 14348 14362 14455
+ 502 1
= 14457 14112
imp 14458 89
all 14459
imp 14460 89
= 14340 502
imp 14462 89
all 14463
imp 14464 89
= 14354 14303
imp 14466 89
all 14467
imp 14468 89
+ 14303 1
= 14470 5
imp 14471 89
all 14472
imp 14473 89
imp 14474 14358
imp 14469 14475
+ 14320 1022
+ 14477 1
= 14478 17
imp 14479 89
all 14480
imp 14481 89
= 14478 5
imp 14483 89
all 14484
imp 14485 89
imp 108 14486
imp 14482 14487
all 14488
spec 125 13754 1746
spec 14489 249 14490
spec 14476 250 14491
* 241 168
+ 14493 1
= 14494 502
imp 14495 89
all 14496
imp 14497 89
= 14340 14493
imp 14499 89
all 14500
imp 14501 89
* 458 261
= 14354 14503
imp 14504 89
all 14505
imp 14506 89
+ 14503 1
= 14508 5
imp 14509 89
all 14510
imp 14511 89
imp 14512 14358
imp 14507 14513
spec 14489 13750 14490
spec 14514 249 14515
= 13754 13750
= 14339 1
imp 14518 14358
spec 110 13754 1746
spec 14519 13750 14520
= 1 14493
mulS 238 5
law 14523
refl 13750
law 14525
subst 14522 13750 13754 14524 14526
mp 14517 14521 14527
mp 14502 14516 14528
= 14508 1120
imp 14530 89
all 14531
imp 14532 89
imp 5354 14533
imp 13388 14534
= 1023 1022
imp 14536 89
all 14537
imp 14538 89
* 1022 17
+ 14540 1
= 14541 1483
imp 14542 89
all 14543
imp 14544 89
imp 108 14545
imp 14539 14546
all 14547
= 3413 112
imp 14549 89
all 14550
imp 14551 89
* 1222 17
+ 14553 1
= 14554 148
imp 14555 89
all 14556
imp 14557 89
imp 108 14558
imp 14552 14559
all 14560
all 14561
spec 157 238 1746
spec 14562 238 14563
spec 14548 6 14564
spec 14535 1 14565
mp 13384 14566 13423
mp 186 14567 1746
mp 14498 14529 14568
mp 14465 14492 14569
= 250 250
spec 14459 17 1746
mp 14571 14572 14226
intro 14573
mp 14461 14570 14574
mp 14344 14456 14575
mp 14299 14338 14576
= 250 247
= 14112 1
imp 14579 14313
spec 110 250 1746
spec 14580 247 14581
= 1 14095
refl 247
law 14584
subst 14583 247 240 1746 14585
subst 14579 240 247 14586 1746
mp 14578 14582 14587
mp 14295 14577 14588
mp 14289 14290 14589
intro 14590
mp 186 14591 12838
intro 14592
dne 14593
intro 14594
intro 14595
intro 14596
gen 14597
gen 14598
gen 14599
gen 14600
gen 14601
gen 14602
mp 260 14283 14603
intro 14604
imp 1842 89
spec 209 5 9913
imp 635 627
spec 206 5 1746
spec 14608 1 14609
mp 200 14610 1746
mp 204 14607 14611
spec 12446 1 12447
subst 1842 1 5 1746 2171
mp 104 14613 14614
mp 108 1746 14615
intro 14616
mp 14606 14612 14617
intro 14618
gen 14619
gen 14620
mp 237 14605 14621
intro 14622
imp 117 89
= 221 220
* 112 193
= 220 14626
= 17 112
imp 14627 14628
imp 1311 14629
= 14626 221
imp 14631 2796
imp 2672 14632
all 14633
spec 226 5 1746
spec 14634 17 14635
spec 14630 1 14636
imp 12273 672
spec 206 17 1746
spec 14638 5 14639
mp 14624 14640 1746
mp 683 14637 14641
* 112 6
= 1 14643
refl 220
law 14645
subst 14644 220 221 1746 14646
mp 14625 14642 14647
subst 1752 5 17 14648 1838
mp 37 1746 14649
intro 14650
= 14626 220
imp 14652 2900
imp 132 14653
* 127 193
= 14655 221
= 127 5
imp 14656 14657
imp 2238 14658
all 14659
spec 226 17 1746
spec 14660 5 14661
spec 14654 1 14662
mp 117 14663 1746
mp 222 14664 1746
mp 37 1746 14665
intro 14666
mp 14624 14651 14667
intro 14668
dne 14669
intro 14670
gen 14671
gen 14672
gen 14673
mp 230 14623 14674
intro 14675
= 11866 0
= 127 128
= 1 8234
refl 9060
law 14680
subst 14679 9060 112 9064 14681
subst 14678 0 1 12184 14682
subst 2993 113 17 1746 14683
intro 14684
= 13756 0
= 8723 0
imp 14687 191
spec 218 64 1746
spec 14688 1 14689
+ 3002 5
= 14691 1
= 1 12282
mulS 1 5
law 14694
refl 11866
law 14696
subst 14693 11866 13756 14695 14697
subst 14692 11866 0 1746 14698
mp 14686 14690 14699
mp 191 14685 14700
intro 14701
+ 14643 11866
+ 14643 0
= 14703 14704
+ 1 12282
= 14706 10670
= 12282 0
imp 14707 14708
+ 1 12287
= 14710 13
= 12287 5
imp 14711 14712
all 14713
spec 46 11866 1746
spec 14714 0 14715
spec 14709 14643 14716
* 127 168
+ 14718 12282
= 14719 1
* 113 6
* 6291 168
= 14722 1
* 17 6
* 112 168
= 14725 1
+ 14718 0
= 1 14727
add0 14643
law 14729
refl 14704
law 14731
subst 14728 14704 14643 14730 14732
= 1 14718
refl 14643
law 14735
subst 14734 14643 14724 1746 14736
subst 14726 14643 14704 14733 14737
* 1 168
= 14722 14739
refl 14721
law 14741
subst 14740 113 17 1746 14742
subst 14723 14724 14704 14738 14743
+ 8682 112
+ 64 14745
+ 1 14746
= 1 14722
* 2794 2717
+ 5 127
* 14750 10617
= 14751 1
+ 1 64
+ 14753 14745
+ 10898 1
+ 5 8723
= 14755 14756
spec 22 64 7998
spec 14757 14745 14758
* 1 2717
* 112 2717
+ 14760 14761
* 5 10617
* 127 10617
+ 14763 14764
= 14765 1
+ 14753 14761
+ 10898 14764
= 14768 14755
= 14764 1
+ 112 8682
spec 8453 8682 8454
+ 8894 148
* 127 51
+ 14774 146
= 14775 1
+ 112 148
+ 127 146
= 14778 128
refl 14777
law 14780
subst 14779 148 8682 9437 14781
= 14775 11208
spec 53 112 1746
refl 14773
law 14785
subst 14783 8894 112 14784 14786
subst 14776 14777 14771 14782 14787
* 127 428
+ 14774 1840
= 14789 14790
spec 10976 51 10977
spec 14791 5 14792
subst 14770 14773 14771 14788 14793
subst 14770 14771 14745 14772 14794
refl 14767
law 14796
subst 14769 14761 14745 14795 14797
+ 1 14764
= 14765 14799
= 14763 1
+ 52 64
+ 8049 3002
+ 1 3002
= 14803 14804
refl 14802
law 14806
subst 14805 52 1 8111 14807
spec 8118 5 8119
subst 14801 14802 14753 14808 14809
refl 14762
law 14811
subst 14800 14760 14753 14810 14812
subst 14766 14767 14754 14798 14813
* 14750 1
+ 59 1840
= 14815 14816
spec 79 112 8129
spec 14817 2717 14818
subst 14752 14762 14754 14814 14819
subst 14752 14754 14747 14759 14820
* 2794 6
* 14750 168
= 14823 14815
refl 14822
law 14825
subst 14824 6 2717 10654 14826
spec 8453 1 8454
subst 14740 113 2794 14828 14742
subst 14723 14822 14749 14827 14829
subst 14723 14749 14747 14821 14830
subst 14748 14721 14747 14831 14742
+ 14745 14753
+ 8705 127
+ 14834 10898
= 14835 1
+ 64 112
+ 1 14837
+ 8682 14838
+ 3002 127
+ 5 14840
+ 8705 14841
= 14842 1
+ 8682 14837
+ 1 14844
+ 8705 14840
+ 5 14846
= 14847 8
+ 8705 8723
+ 3002 10068
= 14849 14850
spec 11100 64 11101
spec 14851 112 14852
refl 14845
law 14854
subst 14848 14844 14746 14853 14855
spec 11100 1 11101
spec 10070 14837 14857
subst 14843 14845 14747 14856 14858
+ 112 14753
+ 8682 14860
+ 127 10898
+ 8705 14862
= 14863 10068
= 14862 1
+ 112 64
+ 1 14866
+ 127 3002
+ 5 14868
= 14869 8
spec 8453 64 8454
refl 14867
law 14872
subst 14870 14866 14837 14871 14873
spec 8475 64 8476
subst 14865 14867 14838 14874 14875
refl 14861
law 14877
subst 14864 14860 14838 14876 14878
+ 14834 1
+ 8705 128
= 14880 14881
+ 8820 5
+ 14883 1
= 14884 11096
all 14885
spec 23 8682 1746
spec 14886 112 14887
spec 14882 14753 14888
subst 14836 14861 14839 14879 14889
subst 14836 14839 14747 14859 14890
+ 14745 11866
+ 14834 12282
= 14893 14880
= 12282 1
= 12282 59
subst 14896 6 2717 10654 14697
subst 14895 14760 14753 14810 14897
refl 14892
law 14899
subst 14894 11866 14753 14898 14900
= 14719 14706
= 14718 1
= 14718 1840
subst 14904 6 2717 10654 14736
subst 14903 14761 14745 14795 14905
refl 14703
law 14907
subst 14902 14643 14745 14906 14908
subst 14720 14892 14833 14901 14909
subst 14720 14833 14747 14891 14910
subst 14720 14747 14721 14832 14911
subst 14720 14721 14704 14744 14912
mp 14705 14717 14913
mp 14677 14702 14914
mp 2900 1746 14915
intro 14916
gen 14917
mp 116 1746 14918
intro 14919
dne 14920
intro 14921
intro 14922
gen 14923
gen 14924
gen 14925
mp 227 14676 14926
intro 14927
+ 5 193
= 14929 0
= 193 0
imp 14930 14931
imp 217 14932
all 14933
= 10670 0
= 0 0
imp 14935 14936
ind 217
refl 0
law 14939
intro 14940
mp 14937 14938 14941
= 9 0
nz 8
law 14944
s 18
= 14946 1
+ 17 6
= 1 14948
addS 5 1
law 14950
refl 14929
law 14952
subst 14949 14929 9 14951 14953
subst 14947 14929 0 1746 14954
mp 14943 14945 14955
intro 14956
dne 14957
intro 14958
intro 14959
gen 14960
mp 14934 14942 14961
gen 14962
mp 219 14928 14963
intro 14964
spec 6743 1 6744
spec 9680 5 14966
spec 5595 1 5596
mp 108 14968 1746
mp 187 14969 1746
mp 186 14967 14970
mp 204 14971 1746
mp 6725 6726 14972
intro 14973
dne 14974
intro 14975
intro 14976
gen 14977
gen 14978
mp 215 14965 14979
intro 14980
mp 192 12181 1746
spec 1303 1 1746
+ 238 5
= 14984 1
= 1 133
refl 135
law 14987
subst 14986 135 17 1746 14988
subst 7871 17 135 14989 7878
= 14984 128
+ 51 2794
+ 112 193
+ 127 6
= 1 14994
= 14994 1
+ 112 428
+ 127 2717
= 14998 1
+ 51 113
+ 51 6291
= 15001 428
refl 15000
law 15003
subst 15002 113 2794 14828 15004
+ 127 428
+ 51 128
= 15006 15007
spec 8465 51 8466
spec 15008 1 15009
subst 14999 15000 14992 15005 15010
= 14994 128
refl 14993
law 15013
subst 15012 193 428 10684 15014
subst 14996 14997 14992 15011 15015
subst 14995 14993 14992 15016 15014
+ 8849 1
+ 8198 5
= 15019 1
+ 8198 1
= 15021 15007
spec 10083 112 10084
spec 15022 1 15023
subst 15020 15000 14992 15005 15024
= 14984 13
refl 400
law 15027
subst 15026 261 8849 9074 15028
subst 14985 15018 14992 15025 15029
subst 14985 14992 14993 15017 15030
subst 14991 193 5 11420 15031
subst 14985 135 17 14990 15032
mp 1264 14983 15033
intro 15034
mp 1305 1746 15035
intro 15036
gen 15037
mp 196 14982 15038
intro 15039
dne 15040
mp 1267 1746 15041
intro 15042
= 112 113
= 1 9060
refl 10640
law 15046
subst 15045 10640 17 11046 15047
subst 15044 0 1 12184 15048
subst 2349 25 5 1746 15049
mp 37 1746 15050
intro 15051
dne 15052
mp 1267 1746 15053
intro 15054
mp 192 15043 15055
intro 15056
dne 15057
mp 1267 1746 15058
intro 15059
gen 15060
mp 107 1746 15061
intro 15062
dne 15063
intro 15064
intro 15065
gen 15066
gen 15067
mp 211 14981 15068
intro 15069
= 8 168
imp 15071 89
all 15072
imp 15073 89
imp 569 15074
all 15075
imp 206 15076
all 15077
imp 97 89
imp 15079 12211
all 15080
ind 206
mp 97 1746 9686
intro 15083
dne 15084
intro 15085
gen 15086
mp 15081 15082 15087
= 25 261
imp 15089 89
all 15090
imp 15091 89
spec 175 1 1746
spec 174 17 15093
spec 14638 1 1746
= 239 6
imp 15096 89
all 15097
imp 15098 89
imp 848 15099
spec 175 17 1746
spec 15100 1 15101
mp 121 15102 1746
subst 6740 193 5 11420 15103
mp 1267 1746 15104
intro 15105
mp 635 15095 15106
mp 627 15094 15107
subst 12269 193 5 11420 15108
mp 15092 1746 15109
intro 15110
gen 15111
mp 196 14982 15112
intro 15113
dne 15114
mp 15074 1746 15115
intro 15116
spec 97 6 1746
subst 12195 0 1 12184 15118
mp 15074 1746 15119
intro 15120
mp 192 15117 15121
intro 15122
dne 15123
intro 15124
gen 15125
intro 15126
gen 15127
mp 15078 15088 15128
mp 207 15070 15129
intro 15130
imp 14931 89
= 6 193
imp 15133 89
all 15134
imp 15135 89
imp 15132 15136
imp 198 15137
all 15138
imp 14936 89
= 0 193
imp 15141 89
all 15142
imp 15143 89
imp 15140 15144
ind 198
mp 14936 1746 14940
intro 15147
dne 15148
intro 15149
mp 15145 15146 15150
= 193 193
spec 15134 1 1746
refl 193
law 15154
mp 15152 15153 15155
intro 15156
intro 15157
intro 15158
gen 15159
mp 15139 15151 15160
mp 199 15131 15161
intro 15162
mp 186 14967 1746
spec 110 1 1746
spec 109 5 15165
subst 1752 5 1 1746 1838
mp 1842 15166 15167
mp 204 15164 15168
mp 6725 6726 15169
intro 15170
intro 15171
gen 15172
gen 15173
mp 190 15163 15174
intro 15175
nz 1
law 15177
= 14929 10638
+ 1 6
= 15180 10670
= 6 0
imp 15181 15182
+ 1 168
= 15184 13
= 168 5
imp 15185 15186
all 15187
spec 46 193 1746
spec 15188 0 15189
spec 15183 5 15190
= 14948 1
= 1 10640
refl 10638
law 15194
subst 15193 10638 5 10644 15195
subst 10616 5 10638 15196 1746
+ 17 2717
= 15198 1
+ 17 428
= 15200 10626
spec 8306 51 8307
spec 15201 1 15202
subst 15199 9538 10613 10624 15203
= 14948 25
subst 15205 193 428 10684 14953
subst 15192 9537 10613 15204 15206
subst 15192 10613 7 10659 15207
subst 15192 7 10638 15197 15208
mp 15179 15191 15209
mp 14931 15178 15210
mp 89 1746 15211
intro 15212
gen 15213
mp 179 1746 15214
intro 15215
dne 15216
intro 15217
gen 15218
mp 182 15176 15219
intro 15220
spec 12556 1 1746
+ 261 5
= 15223 193
subst 2803 25 5 1746 2821
subst 1752 5 25 15225 1838
= 15223 1
+ 51 42
s 25
s 135
= 1 15230
= 15230 1
+ 42 51
+ 5 112
+ 15234 51
= 15235 1
+ 1 10617
spec 9539 17 9541
+ 1 10635
+ 5 9056
= 15240 8
refl 15239
law 15242
subst 15241 10635 10617 11041 15243
+ 15234 1
= 15245 8304
spec 22 17 7998
spec 15246 51 15247
subst 15236 15239 15237 15244 15248
subst 15236 15237 15228 15238 15249
s 42
= 1 15235
+ 42 0
s 15253
+ 15234 0
s 15255
= 15256 193
add0 42
law 15258
refl 15254
law 15260
subst 15257 15253 42 15259 15261
addS 42 0
law 15263
subst 15236 15254 15251 15262 15264
refl 15233
law 15266
subst 15252 15233 15251 15265 15267
= 15230 193
spec 6482 1 6483
refl 15229
law 15271
subst 15269 25 42 15270 15272
subst 15232 15251 15233 15268 15273
subst 15232 15233 15228 15250 15274
subst 15231 15229 15228 15275 15272
+ 8849 5
= 15277 1
+ 51 135
= 15279 428
refl 10626
law 15281
subst 15280 25 42 15270 15282
= 15018 15000
spec 10083 17 10084
spec 15284 1 15285
subst 15278 10626 15228 15283 15286
= 15223 13
refl 169
law 15289
subst 15288 168 10617 11056 15290
subst 15227 10625 15228 15287 15291
subst 15227 15228 15229 15276 15292
subst 15224 25 5 15226 15293
mp 170 15222 15294
intro 15295
mp 12558 1746 15296
intro 15297
gen 15298
mp 107 1746 15299
intro 15300
dne 15301
intro 15302
gen 15303
gen 15304
mp 176 15221 15305
intro 15306
spec 130 1 1746
+ 113 5
= 15309 18
= 8772 113
= 6291 112
imp 15311 15312
= 6177 8
= 6176 5
imp 15314 15315
all 15316
spec 40 113 1746
spec 15317 17 15318
spec 15313 5 15319
+ 6291 17
= 15321 1
+ 1 15234
+ 133 5
= 1 15324
= 15324 1
+ 17 127
+ 15327 5
= 15328 1
+ 5 2794
spec 32 112 8322
+ 17 6291
= 15332 25
refl 8304
law 15334
subst 15333 113 2794 14828 15335
+ 15327 1
+ 17 128
= 15337 15338
spec 7956 112 7957
spec 15339 1 15340
subst 15329 8304 15330 15336 15341
subst 15329 15330 15323 15331 15342
= 15324 13
spec 8453 5 8454
refl 159
law 15346
subst 15344 135 15234 15345 15347
subst 15326 15245 15323 15343 15348
subst 15325 159 15323 15349 15347
+ 2794 5
+ 14750 17
= 15352 1
+ 1 135
+ 5 133
= 15355 8
refl 15354
law 15357
subst 15356 135 15234 15345 15358
+ 14750 1
= 15360 8474
spec 22 112 7998
spec 15361 5 15362
subst 15353 15354 15323 15359 15363
= 15321 42
refl 15309
law 15366
subst 15365 113 2794 14828 15367
subst 15322 15351 15323 15364 15368
subst 15322 15323 159 15350 15369
subst 15322 159 18 1746 15370
mp 15310 15320 15371
mp 114 15308 15372
intro 15373
mp 132 1746 15374
intro 15375
gen 15376
mp 162 1746 15377
intro 15378
dne 15379
intro 15380
gen 15381
gen 15382
gen 15383
mp 167 15307 15384
intro 15385
* 240 112
+ 15387 1
= 15388 146
imp 15389 89
all 15390
imp 15391 89
* 457 127
+ 15393 1
= 15394 15387
imp 15395 89
all 15396
imp 15397 89
+ 8682 1840
+ 15387 15399
= 15400 146
spec 15396 15399 1746
+ 8705 64
+ 15393 15403
= 15404 3036
= 1 7844
refl 764
law 15407
subst 15406 764 127 1746 15408
subst 4515 127 764 15409 4678
* 7844 5
+ 8705 15411
+ 15393 15412
* 7844 1
= 15413 15414
= 1 6291
refl 113
law 15417
subst 15416 113 17 1746 15418
subst 7871 17 113 15419 7878
= 15413 1
+ 8682 8820
+ 4447 15422
+ 64 15423
* 764 113
* 7844 6291
= 1 15426
= 15426 1
+ 5 240
* 15429 2794
+ 17 457
* 15431 14750
= 15432 1
+ 64 8682
+ 4447 8820
+ 15434 15435
+ 3002 8705
* 127 457
+ 4086 15438
+ 15437 15439
= 15440 1
+ 8682 15435
+ 64 15442
+ 8705 15439
+ 3002 15444
= 15445 8723
+ 8705 7926
+ 4086 10068
= 15447 15448
spec 11100 4447 11101
spec 15449 8820 15450
refl 15443
law 15452
subst 15446 15442 15423 15451 15453
+ 15437 1
= 15455 14850
spec 8840 8682 8841
spec 15456 15435 15457
subst 15441 15443 15424 15454 15458
* 5 2794
* 240 2794
+ 15460 15461
* 17 14750
* 457 14750
+ 15463 15464
= 15465 1
+ 15434 15461
+ 15437 15464
= 15468 15455
= 15464 1
+ 8214 15387
+ 4094 15393
= 15472 1
+ 4447 15387
+ 4086 15393
= 15475 7926
spec 3013 112 3014
refl 15474
law 15478
subst 15476 15387 8820 15477 15479
+ 1 15393
= 15472 15481
refl 15471
law 15483
subst 15482 8214 4447 8538 15484
subst 15473 15474 15435 15480 15485
* 457 8
+ 4094 2985
= 15487 15488
* 494 8
+ 3046 2984
= 15490 15491
all 15492
spec 74 240 1746
spec 15493 1 15494
spec 15489 112 15495
subst 15470 15471 15435 15486 15496
refl 15467
law 15498
subst 15469 15461 15435 15497 15499
+ 1 15464
= 15465 15501
= 15463 1
+ 59 8682
+ 69 8705
= 15505 10920
refl 15504
law 15507
subst 15506 59 64 10128 15508
spec 8066 1 8067
spec 72 112 15510
subst 15503 15504 15434 15509 15511
refl 15462
law 15513
subst 15502 15460 15434 15512 15514
subst 15466 15467 15436 15500 15515
* 15431 1
+ 70 2985
= 15517 15518
* 135 1
+ 601 59
= 15520 15521
all 15522
spec 80 5 1746
spec 15523 240 15524
spec 15519 2794 15525
subst 15433 15462 15436 15516 15526
subst 15433 15436 15424 15459 15527
* 15429 113
* 15431 6291
= 15530 15517
refl 15529
law 15532
subst 15531 113 2794 14828 15533
* 1 6291
= 15426 15535
spec 8160 5 8161
refl 15425
law 15538
subst 15536 764 15429 15537 15539
subst 15428 15529 15430 15534 15540
subst 15428 15430 15424 15528 15541
subst 15427 15425 15424 15542 15539
+ 4447 8682
+ 64 15544
+ 8820 15545
+ 4086 8705
+ 3002 15547
+ 15438 15548
= 15549 1
+ 8820 15544
+ 64 15551
+ 15438 15547
+ 3002 15553
= 15554 8723
= 15553 1
+ 8820 8682
+ 4447 15557
+ 15438 8705
+ 4086 15559
= 15560 7926
+ 15438 1
+ 1 15438
= 15562 15563
spec 15 8820 1746
spec 15564 8682 15565
refl 15558
law 15567
subst 15561 15557 15422 15566 15568
+ 15438 7926
+ 4086 15562
= 15570 15571
* 240 494
+ 15573 8
+ 15573 1
+ 5 15575
= 15574 15576
all 15577
spec 34 8820 1746
spec 15578 4447 15579
spec 15572 8682 15580
subst 15556 15558 15423 15569 15581
refl 15552
law 15583
subst 15555 15551 15423 15582 15584
+ 15438 8723
+ 3002 15562
= 15586 15587
spec 15578 64 15579
spec 15588 15544 15589
subst 15550 15552 15424 15585 15590
* 764 1
+ 8682 15592
+ 8820 15593
+ 15438 15412
= 15595 15562
= 15412 1
+ 64 4447
+ 8682 15598
+ 3002 4086
+ 8705 15600
= 15601 1
+ 8682 4447
+ 64 15603
+ 8705 4086
+ 3002 15605
= 15606 8723
spec 10921 4447 10922
refl 15604
law 15609
subst 15607 15603 15544 15608 15610
spec 14851 4447 14852
subst 15602 15604 15545 15611 15612
= 15412 10068
= 15411 1
* 15429 1
* 15431 5
= 15617 1
+ 59 8214
+ 69 4094
= 15620 1
+ 64 8214
+ 3002 4094
= 15623 8723
refl 15622
law 15625
subst 15624 8214 4447 8538 15626
= 15620 8542
refl 15619
law 15629
subst 15628 59 64 10128 15630
subst 15621 15622 15598 15627 15631
spec 15519 1 15525
subst 15618 15619 15598 15632 15633
= 15411 64
refl 15592
law 15636
subst 15635 764 15429 15537 15637
subst 15615 15616 15598 15634 15638
refl 15593
law 15640
subst 15614 15592 15598 15639 15641
subst 15597 15599 15545 15613 15642
refl 15594
law 15644
subst 15596 15593 15545 15643 15645
+ 1 15412
= 15413 15647
+ 15387 15593
refl 15649
law 15650
subst 15648 15387 8820 15477 15651
subst 15421 15594 15546 15646 15652
subst 15421 15546 15424 15591 15653
subst 15421 15424 15425 15543 15654
subst 15415 113 17 15420 15655
subst 15405 764 127 15410 15656
mp 15401 15402 15657
intro 15658
mp 15398 1746 15659
intro 15660
gen 15661
mp 116 1746 15662
intro 15663
dne 15664
mp 15392 1746 15665
intro 15666
gen 15667
mp 131 1746 15668
intro 15669
dne 15670
intro 15671
intro 15672
gen 15673
gen 15674
gen 15675
gen 15676
mp 158 15386 15677
intro 15678
+ 1177 1
= 15680 133
imp 15681 89
all 15682
imp 15683 89
+ 457 127
+ 15685 1
= 15686 1177
imp 15687 89
all 15688
imp 15689 89
+ 1177 8
= 15691 133
spec 15688 8 1746
+ 15685 18
= 15694 2794
+ 7844 1
= 15694 15696
= 15694 1
+ 112 240
+ 5 15699
+ 1 15700
+ 764 113
+ 7844 6291
= 1 15703
= 15703 1
+ 15429 2794
+ 15431 14750
= 15707 1
+ 1 15699
+ 5 15709
spec 32 15699 8322
+ 240 2794
+ 5 15712
+ 457 14750
+ 17 15714
= 15715 25
= 15714 1
+ 1 1177
+ 5 15685
= 15719 8
spec 8160 112 8161
refl 15718
law 15722
subst 15720 1177 15699 15721 15723
+ 457 8
+ 5 1030
= 15725 15726
+ 494 8
+ 5 1673
= 15728 15729
all 15730
spec 34 240 1746
spec 15731 1 15732
spec 15727 112 15733
subst 15717 15718 15709 15724 15734
refl 15713
law 15736
subst 15716 15712 15709 15735 15737
+ 15431 1
+ 17 1030
= 15739 15740
spec 7956 240 7957
spec 15741 2794 15742
subst 15708 15713 15710 15738 15743
subst 15708 15710 15701 15711 15744
+ 15429 113
+ 15431 6291
= 15747 15739
refl 15746
law 15749
subst 15748 113 2794 14828 15750
+ 1 6291
= 15703 15752
refl 15702
law 15754
subst 15753 764 15429 15537 15755
subst 15705 15746 15706 15751 15756
subst 15705 15706 15701 15745 15757
subst 15704 15702 15701 15758 15755
+ 15699 13
+ 127 457
+ 15761 8007
= 15762 1
+ 1 15429
+ 112 15764
+ 5 15431
+ 127 15766
= 15767 1
+ 112 15429
+ 1 15769
+ 127 15431
+ 5 15771
= 15772 8
+ 127 25
= 15774 15338
spec 8465 5 8466
spec 15775 240 15776
refl 15770
law 15778
subst 15773 15769 15700 15777 15779
spec 8475 15429 8476
subst 15768 15770 15701 15780 15781
+ 240 13
+ 112 15783
+ 457 8007
+ 127 15785
= 15786 128
= 15785 1
+ 1 764
+ 5 7844
= 15790 8
refl 15789
law 15792
subst 15791 764 15429 15537 15793
spec 15727 5 15733
subst 15788 15789 15764 15794 15795
refl 15784
law 15797
subst 15787 15783 15764 15796 15798
+ 15761 1
+ 127 1030
= 15800 15801
+ 764 1
= 15803 8462
all 15804
spec 23 112 1746
spec 15805 240 15806
spec 15802 13 15807
subst 15763 15784 15765 15799 15808
subst 15763 15765 15701 15782 15809
+ 15699 8
+ 15761 18
= 15812 15800
refl 15811
law 15814
subst 15813 8 13 8264 15815
+ 1 18
= 15694 15817
refl 15691
law 15819
subst 15818 1177 15699 15721 15820
subst 15698 15811 15760 15816 15821
subst 15698 15760 15701 15810 15822
subst 15698 15701 15702 15759 15823
subst 15697 113 17 15420 15824
subst 15695 764 127 15410 15825
mp 15692 15693 15826
intro 15827
mp 15690 1746 15828
intro 15829
gen 15830
mp 116 1746 15831
intro 15832
dne 15833
mp 15684 1746 15834
intro 15835
gen 15836
mp 131 1746 15837
intro 15838
dne 15839
intro 15840
intro 15841
gen 15842
gen 15843
gen 15844
gen 15845
mp 145 15679 15846
intro 15847
= 8473 17
spec 12469 8 1746
+ 240 18
= 15851 1
= 15851 13
= 1 6176
subst 15854 6291 112 1746 6298
refl 112
law 15856
subst 9873 112 6291 15855 15857
+ 1 14750
+ 6176 5
= 1 15860
= 15860 1
+ 6479 5
= 15863 1
+ 5 4653
spec 32 127 8322
+ 17 764
= 15867 25
spec 8229 1 8230
refl 8474
law 15870
subst 15868 128 4653 15869 15871
+ 6479 1
+ 17 2234
= 15873 15874
spec 7956 127 7957
spec 15875 1 15876
subst 15864 8474 15865 15872 15877
subst 15864 15865 15859 15866 15878
= 15860 13
spec 8229 5 8230
refl 8772
law 15882
subst 15880 6291 14750 15881 15883
subst 15862 15360 15859 15879 15884
subst 15861 8772 15859 15885 15883
+ 127 13
+ 240 8007
= 15888 1
+ 5 6176
= 15890 8
refl 15752
law 15892
subst 15891 6291 14750 15881 15893
all 15727
spec 34 127 1746
spec 15895 1 15896
spec 8464 5 15897
subst 15889 15752 15859 15894 15898
= 15851 2234
refl 8473
law 15901
subst 15900 8 13 8264 15902
subst 15852 15887 15859 15899 15903
subst 15852 15859 8772 15886 15904
subst 15853 6291 112 15858 15905
subst 15852 113 17 15420 15906
mp 15849 15850 15907
intro 15908
mp 12471 1746 15909
intro 15910
gen 15911
mp 116 1746 15912
intro 15913
dne 15914
mp 2672 1746 15915
intro 15916
gen 15917
mp 116 1746 15918
intro 15919
dne 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
mp 126 15848 15926
intro 15927
= 10638 1
spec 106 0 1746
= 10640 1
subst 15931 5 1 1746 10644
mp 15929 15930 15932
intro 15933
intro 15934
gen 15935
gen 15936
mp 111 15928 15937
intro 15938
= 10665 193
spec 100 51 1746
= 1 6
subst 15942 193 428 10684 15155
subst 10669 428 193 15943 10667
mp 15940 15941 15944
intro 15945
gen 15946
mp 103 15939 15947
intro 15948
spec 95 1 1746
spec 3 1 1746
mp 3 15950 15951
intro 15952
gen 15953
mp 98 15949 15954
intro 15955
= 10670 1
spec 90 0 1746
mp 15957 15958 10674
intro 15959
gen 15960
mp 93 15956 15961
intro 15962
* 69 193
* 17 221
= 15964 15965
imp 84 15966
all 15967
* 59 0
* 1 0
* 5 15970
= 15969 15971
ind 84
* 69 0
= 15974 1
* 5 0
* 17 0
= 15977 70
= 1 15976
mul0 1
law 15980
refl 15970
law 15982
subst 15979 15970 0 15981 15983
refl 15976
law 15985
subst 15978 0 15970 15984 15986
= 1 15977
mul0 5
law 15989
subst 15988 15976 0 15990 15986
subst 2913 15976 15971 15987 15991
mul0 59
law 15993
subst 15975 0 15971 15992 15994
mp 15972 15973 15995
* 657 6
= 15997 1
+ 82 69
* 657 5
+ 16000 657
= 16001 1
+ 83 69
+ 11343 657
= 16004 1
+ 59 5
* 17 16006
+ 69 17
* 112 16008
= 16009 601
= 1 14724
mulS 5 1
law 16012
refl 221
law 16014
subst 16011 221 16006 16013 16015
refl 16007
law 16017
subst 16010 16006 221 16016 16018
= 1 16009
+ 69 1
* 112 16021
+ 11343 601
= 16022 16023
spec 8908 59 8909
spec 16024 5 16025
subst 16020 16007 16003 16026 16018
subst 16005 16007 15965 16019 16027
= 16001 10422
refl 15999
law 16030
subst 16029 82 83 1746 16031
subst 16002 16003 15965 16028 16032
mulS 69 1
law 16034
subst 15998 15999 15965 16033 16035
intro 16036
gen 16037
mp 15968 15996 16038
gen 16039
gen 16040
mp 87 15963 16041
intro 16042
* 1573 5
= 16044 1
* 1 18
* 5 1573
= 16047 1
+ 10036 64
+ 8682 3002
= 16050 1
+ 70 64
+ 148 3002
+ 148 1
= 16053 16054
spec 66 1 1746
spec 65 5 16056
refl 16052
law 16058
subst 16055 64 59 16057 16059
= 16050 14804
spec 65 17 16056
refl 16049
law 16063
subst 16061 10036 70 16062 16064
subst 16051 16052 77 16060 16065
* 5 113
+ 8682 59
= 16067 16068
spec 73 17 8103
spec 16069 5 16070
subst 16048 16049 77 16066 16071
* 1573 1
* 1 1573
= 16073 16074
spec 66 18 1746
spec 16075 1 16076
subst 16045 16046 77 16072 16077
gen 16078
gen 16079
gen 16080
mp 81 16043 16081
intro 16082
* 17 14929
+ 69 220
= 16084 16085
imp 72 16086
all 16087
* 5 10670
+ 59 15976
= 16089 16090
ind 72
* 17 10638
= 16093 1
= 69 1
+ 59 0
+ 69 0
= 16097 16021
refl 16096
law 16099
subst 16098 0 15976 15991 16100
= 1 16097
add0 59
law 16103
subst 16102 16096 59 16104 16100
subst 16095 16096 16090 16101 16105
= 16093 70
refl 16089
law 16108
subst 16107 10670 1 10674 16109
subst 16094 59 16090 16106 16110
mp 16091 16092 16111
* 112 14948
= 16113 1
* 17 9
* 112 14946
= 16116 1
+ 68 17
* 112 18
+ 16119 112
= 16120 1
+ 71 17
+ 657 148
+ 16123 112
= 16124 1
+ 70 17
+ 69 16126
+ 148 112
+ 657 16128
+ 657 1
= 16129 16130
mulS 17 1
law 16132
subst 14644 220 16126 16133 14646
refl 16127
law 16135
subst 16131 16126 220 16134 16136
+ 16123 1
+ 657 16054
= 16138 16139
+ 1750 5
+ 16141 1
+ 1750 8
= 16142 16143
all 16144
spec 23 69 1746
spec 16145 70 16146
spec 16140 17 16147
subst 16125 16127 16085 16137 16148
= 16120 2794
refl 16118
law 16151
subst 16150 68 71 1746 16152
subst 16121 16122 16085 16149 16153
mulS 17 8
law 16155
subst 16117 16118 16085 16154 16156
= 16113 601
refl 16084
law 16159
subst 16158 14929 9 14951 16160
subst 16114 16115 16085 16157 16161
intro 16162
gen 16163
mp 16088 16112 16164
gen 16165
gen 16166
mp 75 16083 16167
intro 16168
= 221 13498
imp 65 16170
all 16171
= 15970 48
ind 65
= 15976 1
* 0 5
= 1 16176
spec 49 1 1746
refl 48
law 16179
subst 16177 48 0 16178 16180
subst 16175 0 48 16181 15981
mp 16173 16174 16182
= 14724 1
= 16008 1
+ 64 5
= 1 5611
spec 62 1 1746
spec 61 5 16188
refl 13498
law 16190
subst 16187 13498 16186 16189 16191
= 16008 42
refl 16006
law 16194
subst 16193 59 64 1746 16195
subst 16185 16186 13498 16192 16196
subst 16184 16006 13498 16197 16013
intro 16198
gen 16199
mp 16172 16183 16200
gen 16201
mp 67 16169 16202
intro 16203
* 6 193
+ 221 193
= 16205 16206
imp 61 16207
all 16208
+ 15970 0
= 13638 16210
ind 61
= 13642 1
+ 15976 0
= 1 16214
add0 15970
law 16216
refl 16210
law 16218
subst 16215 16210 15970 16217 16219
subst 2913 15970 16210 16220 15984
subst 16213 0 16210 16221 13646
mp 16211 16212 16222
* 168 6
= 16224 1
+ 377 168
= 16226 1
+ 60 6
+ 69 5
+ 16229 168
= 16230 1
+ 60 5
s 16232
+ 16229 17
s 16234
= 16235 1
+ 16006 1
s 16237
+ 16008 5
s 16239
= 16240 1
+ 16006 193
+ 16008 6
= 16243 15180
refl 16242
law 16245
subst 16244 16006 221 16016 16246
= 1 16243
addS 16006 1
law 16249
subst 16248 16242 16238 16250 16246
subst 16241 16242 16206 16247 16251
= 16235 193
+ 16229 1
+ 16021 5
= 16254 16255
+ 747 1
+ 16130 5
= 16257 16258
all 16259
spec 29 59 1746
spec 16260 1 16261
spec 16256 5 16262
refl 16233
law 16264
subst 16253 16232 16237 16263 16265
subst 16236 16238 16206 16252 16266
addS 60 5
law 16268
subst 16231 16233 16206 16267 16269
= 16226 15184
subst 16271 58 60 1746 13766
subst 16227 16228 16206 16270 16272
mulS 6 1
law 16274
subst 16225 13764 16206 16273 16275
intro 16276
gen 16277
mp 16209 16223 16278
gen 16279
mp 63 16204 16280
intro 16281
* 51 193
= 16283 193
imp 56 16284
all 16285
* 51 0
= 16287 0
ind 56
mul0 51
law 16290
mp 16288 16289 16291
* 51 6
= 16293 1
+ 55 51
+ 358 51
= 16296 1
+ 55 0
s 16298
+ 358 0
s 16300
= 16301 1
s 55
= 359 193
refl 16303
law 16305
subst 16304 55 1 1746 16306
= 16301 193
add0 55
law 16309
refl 16299
law 16311
subst 16308 16298 55 16310 16312
subst 16302 16303 193 16307 16313
addS 55 0
law 16315
subst 16297 16299 193 16314 16316
mulS 51 1
law 16318
subst 16294 16295 193 16317 16319
intro 16320
gen 16321
mp 16286 16292 16322
mp 57 16282 16323
intro 16324
= 8049 1
+ 15970 1
+ 15976 5
= 16328 1
= 16328 13
refl 16327
law 16331
subst 16330 15970 0 15981 16332
subst 16329 2 1 15951 16333
mulS 1 0
law 16335
subst 16326 16327 1 16334 16336
gen 16337
mp 54 16325 16338
intro 16339
* 0 193
= 16341 0
imp 49 16342
all 16343
* 0 0
= 16345 0
ind 49
mul0 0
law 16348
mp 16346 16347 16349
* 0 6
= 16351 1
+ 48 0
+ 16176 0
= 16354 1
add0 48
law 16356
subst 16355 48 0 1746 16357
mulS 0 1
law 16359
subst 16352 16353 0 16358 16360
intro 16361
gen 16362
mp 16344 16350 16363
mp 50 16340 16364
intro 16365
= 113 25
imp 16367 2900
= 128 8
imp 16369 14657
all 16370
spec 40 17 1746
spec 16371 5 16372
spec 16368 1 16373
= 135 1
= 15234 1
spec 14 5 10666
subst 16376 13 8 16377 1746
subst 16375 42 8 16378 15270
mp 36 16374 16379
intro 16380
gen 16381
gen 16382
gen 16383
mp 47 16366 16384
intro 16385
+ 17 193
= 16387 14929
imp 16388 37
imp 38 16389
all 16390
= 10638 10670
imp 16392 104
ind 38
subst 15931 10670 1 10674 1746
subst 1802 10638 1 16395 15196
intro 16396
mp 16393 16394 16397
= 15229 9
inj 25 8
law 16400
+ 112 6
= 16402 1
subst 16403 14929 9 14951 1746
= 1 16402
addS 17 1
law 16406
refl 16387
law 16408
subst 16405 16387 15229 16407 16409
subst 15232 16387 9 16404 16410
mp 16399 16401 16411
mp 36 1746 16412
intro 16413
intro 16414
gen 16415
mp 16391 16398 16416
gen 16417
gen 16418
mp 41 16386 16419
intro 16420
+ 112 18
= 16422 1
+ 1573 5
= 16424 1
+ 8007 1
+ 17 112
+ 16427 1
= 16428 8750
spec 7956 17 7957
spec 16429 1 16430
= 16424 13
spec 6482 5 6483
refl 19
law 16434
subst 16432 18 8007 16433 16435
subst 16425 16426 31 16431 16436
= 1 16424
+ 1573 1
= 16439 8749
spec 8774 5 8775
spec 16440 1 16441
subst 16438 19 20 16442 16435
subst 16423 19 31 16437 16443
gen 16444
gen 16445
gen 16446
mp 35 16421 16447
intro 16448
+ 17 13
+ 135 17
= 1 16451
spec 8774 1 8775
spec 7955 5 16453
refl 26
law 16455
subst 16452 26 16450 16454 16456
= 16422 113
refl 20
law 16459
subst 16458 8 13 8264 16460
subst 16423 16450 26 16457 16461
subst 16425 20 26 16462 16442
gen 16463
gen 16464
gen 16465
mp 30 16449 16466
intro 16467
+ 18 193
+ 17 14929
= 16469 16470
imp 21 16471
all 16472
+ 8 0
+ 5 10670
= 16474 16475
ind 21
+ 18 0
= 16478 1
= 1 10638
refl 10670
law 16481
subst 16480 10670 1 10674 16482
refl 8
law 16484
subst 2793 1 10670 16483 16485
add0 8
law 16487
subst 16479 8 16475 16486 16488
mp 16476 16477 16489
+ 1573 6
= 16491 1
s 19
s 16424
= 16494 1
s 20
s 16422
= 16497 1
+ 17 9
+ 112 14946
= 16500 113
refl 16499
law 16502
subst 16501 9 14929 14954 16503
= 1 16500
addS 17 8
law 16506
subst 16505 16499 16496 16507 16503
subst 16498 16499 16470 16504 16508
= 16494 193
refl 16493
law 16511
subst 16510 19 20 1746 16512
subst 16495 16496 16470 16509 16513
addS 18 1
law 16515
subst 16492 16493 16470 16514 16516
intro 16517
gen 16518
mp 16473 16490 16519
gen 16520
gen 16521
mp 24 16468 16522
intro 16523
= 14929 10608
imp 14 16525
all 16526
= 10670 2
ind 14
+ 0 5
= 1 16530
refl 2
law 16532
subst 16531 2 1 15951 16533
subst 15929 1 2 16534 10674
mp 16528 16529 16535
s 13
= 1 10611
spec 11 1 1746
spec 10 5 16539
subst 16538 10608 16537 16540 10686
= 14946 193
refl 9
law 16543
subst 16542 8 13 1746 16544
subst 14947 16537 10608 16541 16545
subst 15192 9 10608 16546 14951
intro 16547
gen 16548
mp 16527 16536 16549
gen 16550
mp 16 16524 16551
intro 16552
+ 6 193
s 14929
= 16554 16555
imp 10 16556
all 16557
+ 193 0
= 16559 10671
ind 10
+ 6 0
= 16562 1
subst 15133 1 10670 16483 15155
add0 193
law 16565
subst 16563 193 10671 16564 16566
mp 16560 16561 16567
+ 168 6
= 16569 1
s 7
s 10614
= 16572 1
s 9
s 14946
= 16575 193
refl 16574
law 16577
subst 16576 9 14929 14954 16578
= 16572 193
refl 16571
law 16581
subst 16580 7 9 1746 16582
subst 16573 16574 16555 16579 16583
addS 6 1
law 16585
subst 16570 16571 16555 16584 16586
intro 16587
gen 16588
mp 16558 16568 16589
gen 16590
mp 12 16553 16591
intro 16592
+ 0 193
= 16594 193
imp 3 16595
all 16596
+ 0 0
= 16598 0
ind 3
add0 0
law 16601
mp 16599 16600 16602
+ 0 6
= 16604 1
s 2
s 16530
= 16607 193
refl 16606
law 16609
subst 16608 2 1 1746 16610
addS 0 1
law 16612
subst 16605 16606 193 16611 16613
intro 16614
gen 16615
mp 16597 16603 16616
mp 4 16593 16617"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n7) = (n0 + n1))) → ((((∀ n8 : Nat, ((((n0 + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n6 : Nat, ((((n0 + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n1))) → (((Nat.succ 0) + n7) = (n0 + n1))) ∧ ((∃ n8 : Nat, (((n0 + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n2 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n6 : Nat, (((n0 + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) → (n2 = (n3 * n4)))))))))) :=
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
