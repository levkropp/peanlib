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
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n7
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
+ 1 3
v n6
+ 106 1
+ 75 107
= 105 108
imp 109 9
all 110
imp 111 9
v n5
+ 113 1
+ 106 114
= 105 115
imp 112 116
+ 108 3
= 118 1
imp 119 9
all 120
imp 121 9
= 3 0
imp 122 123
imp 124 9
imp 117 125
imp 126 9
= 32 107
imp 128 9
all 129
imp 130 9
= 5 0
imp 131 132
+ 107 3
= 134 5
imp 135 9
all 136
imp 137 9
+ 26 33
= 139 40
= 24 25
imp 141 9
all 142
imp 143 9
imp 144 69
all 145
all 146
s 113
+ 148 3
s 75
* 150 5
s 151
= 149 152
imp 153 9
all 154
imp 155 9
* 3 152
+ 157 113
= 13 158
imp 159 9
all 160
imp 161 9
imp 162 9
imp 156 163
imp 164 9
imp 165 9
imp 147 166
imp 167 9
imp 168 9
imp 22 169
imp 170 9
imp 171 9
all 172
imp 173 9
imp 174 9
all 175
imp 176 9
v n14
+ 178 1
= 24 179
imp 180 9
all 181
imp 182 9
imp 183 69
all 184
all 185
v n12
+ 187 1
s 188
* 189 5
s 190
= 74 191
imp 192 9
all 193
imp 194 9
* 3 191
+ 196 40
= 13 197
imp 198 9
all 199
imp 200 9
imp 201 9
imp 195 202
imp 203 9
imp 204 9
imp 186 205
imp 206 9
imp 207 9
imp 22 208
imp 209 9
imp 210 9
all 211
imp 212 9
imp 213 9
all 214
imp 215 9
v n8
= 24 217
imp 218 9
all 219
imp 220 9
imp 221 69
all 222
all 223
s 33
+ 225 3
s 106
* 227 5
s 228
= 226 229
imp 230 9
all 231
imp 232 9
* 3 229
+ 234 33
= 13 235
imp 236 9
all 237
imp 238 9
imp 239 9
imp 233 240
imp 241 9
imp 242 9
imp 224 243
imp 244 9
imp 245 9
imp 22 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
* 5 3
* 255 113
= 256 13
imp 257 9
imp 254 258
imp 259 9
imp 260 9
imp 216 261
imp 262 9
imp 263 9
imp 177 264
imp 265 9
imp 266 9
imp 140 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 138 281
imp 282 9
imp 133 283
imp 284 9
imp 285 9
imp 127 286
imp 287 9
imp 288 9
all 289
imp 290 9
= 33 255
imp 292 9
imp 291 293
imp 294 9
imp 295 9
imp 104 296
imp 297 9
imp 298 9
all 299
imp 300 9
imp 301 9
all 302
imp 303 9
= 74 152
imp 305 9
all 306
imp 307 9
+ 157 40
= 13 309
imp 310 9
all 311
imp 312 9
imp 313 9
imp 308 314
imp 315 9
imp 316 9
imp 147 317
imp 318 9
imp 319 9
imp 22 320
imp 321 9
imp 322 9
all 323
imp 324 9
imp 325 9
all 326
imp 327 9
+ 150 106
= 105 329
imp 330 9
all 331
imp 332 9
+ 227 113
= 105 334
imp 333 335
+ 329 3
= 337 1
imp 338 9
all 339
imp 340 9
imp 341 123
imp 342 9
imp 336 343
imp 344 9
= 32 106
imp 346 9
all 347
imp 348 9
imp 349 132
+ 106 3
= 351 5
imp 352 9
all 353
imp 354 9
+ 25 33
= 356 40
= 24 178
imp 358 9
all 359
imp 360 9
imp 361 69
all 362
all 363
s 187
* 365 5
s 366
= 74 367
imp 368 9
all 369
imp 370 9
* 3 367
+ 372 40
= 13 373
imp 374 9
all 375
imp 376 9
imp 377 9
imp 371 378
imp 379 9
imp 380 9
imp 364 381
imp 382 9
imp 383 9
imp 22 384
imp 385 9
imp 386 9
all 387
imp 388 9
imp 389 9
all 390
imp 391 9
imp 392 261
imp 393 9
imp 394 9
imp 177 395
imp 396 9
imp 397 9
imp 357 398
imp 399 9
imp 400 9
all 401
imp 402 9
imp 403 9
all 404
imp 405 9
imp 406 9
all 407
imp 408 9
imp 409 9
all 410
imp 411 9
imp 355 412
imp 413 9
imp 350 414
imp 415 9
imp 416 9
imp 345 417
imp 418 9
imp 419 9
all 420
imp 421 9
= 13 255
imp 423 9
imp 422 424
imp 425 9
imp 426 9
imp 328 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
* 33 3
= 5 436
imp 435 437
imp 304 438
all 439
all 440
all 441
all 442"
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
imp 1977 191
imp 2007 1951
imp 2140 89
imp 2141 89
imp 1983 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1982 2156
imp 2157 89
imp 2139 2158
imp 2159 89
* 369 5
* 1 168
= 2161 2162
imp 2160 2163
imp 1844 2164
all 2165
all 2166
all 2167
all 2168
= 17 0
imp 1460 2170
* 59 583
= 2172 17
imp 2173 89
imp 999 2174
imp 2175 89
imp 2176 89
imp 1538 2177
imp 2178 89
imp 2179 89
imp 1503 2180
imp 2181 89
imp 2182 89
imp 1468 2183
imp 2184 89
imp 2185 89
all 2186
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
imp 1466 2197
imp 2198 89
imp 2171 2199
imp 2200 89
imp 1572 1461
imp 1614 1544
imp 2203 89
imp 2204 89
imp 1503 2205
imp 2206 89
imp 2207 89
imp 1579 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 1577 2222
imp 2223 89
imp 2202 2224
imp 2225 89
imp 1466 1767
+ 435 1
= 2228 127
imp 2229 89
all 2230
imp 2231 89
imp 2232 191
imp 2233 89
imp 2227 2234
imp 2235 89
* 5 369
= 2237 70
imp 2236 2238
imp 2226 2239
imp 2201 2240
all 2241
all 2242
all 2243
all 2244
all 2245
+ 894 51
= 169 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 286
all 2252
all 2253
+ 761 51
s 2255
* 2256 5
s 2257
= 633 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2254 2272
imp 2273 89
imp 2274 89
imp 247 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
+ 583 51
= 1097 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 191
+ 2284 1
= 2290 590
imp 2291 89
all 2292
imp 2293 89
+ 794 51
+ 2295 112
= 2296 894
+ 1148 51
= 169 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 286
all 2303
all 2304
+ 1156 51
s 2306
* 2307 5
s 2308
= 633 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 127
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
imp 2322 89
imp 2305 2323
imp 2324 89
imp 2325 89
imp 247 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 1618
imp 2335 89
imp 2336 89
imp 1147 2337
imp 2338 89
imp 2339 89
imp 2297 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2294 2354
imp 2355 89
imp 2289 2356
imp 2357 89
imp 2358 2069
imp 2359 89
imp 2360 89
imp 2283 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 135 127
imp 1466 2370
imp 2232 1461
imp 2372 89
imp 2371 2373
imp 2374 89
imp 2130 89
imp 2067 2376
imp 2377 89
imp 2378 89
imp 1094 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 2130
imp 2375 2388
imp 2369 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 446 201
imp 117 191
imp 2397 89
imp 2396 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
all 2403
all 2404
= 302 892
imp 2406 89
all 2407
imp 2408 89
+ 112 17
= 302 2410
imp 2409 2411
+ 892 1
= 2413 51
imp 2414 89
all 2415
imp 2416 89
imp 2417 191
imp 2418 89
imp 2412 2419
imp 2420 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2424 89
imp 2425 89
imp 2423 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 121 2440
imp 2441 89
imp 2422 2442
imp 2443 89
imp 2444 89
imp 2421 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
all 2453
all 2454
= 18 112
imp 1770 2456
imp 132 1461
imp 2458 89
imp 2457 2459
imp 2460 89
imp 1770 443
imp 132 191
imp 2463 89
imp 2462 2464
imp 2465 89
imp 2466 104
imp 2461 2467
all 2468
all 2469
all 2470
all 2471
= 302 1686
imp 2473 89
all 2474
imp 2475 89
imp 2476 2406
+ 1686 1
= 2478 51
imp 2479 89
all 2480
imp 2481 89
imp 2482 191
imp 2483 89
imp 2477 2484
imp 2485 89
= 7 127
imp 2487 89
all 2488
imp 2489 89
imp 2490 2170
= 1467 127
imp 1258 2180
imp 2493 89
imp 2494 89
imp 2492 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 706 2509
imp 2510 89
imp 2491 2511
imp 2512 89
imp 2513 89
imp 2486 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2421 2444
imp 2519 2520
all 2521
all 2522
all 2523
all 2524
imp 2490 1461
imp 1258 1547
imp 2527 89
imp 2528 89
imp 2492 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 706 2543
imp 2544 89
imp 2526 2545
imp 2546 89
imp 2547 89
imp 2486 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 104
imp 2519 2554
all 2555
all 2556
all 2557
all 2558
+ 761 590
= 302 2560
imp 2561 89
all 2562
imp 2563 89
+ 590 583
= 302 2565
imp 2564 2566
+ 2560 1
= 2568 51
imp 2569 89
all 2570
imp 2571 89
imp 2572 191
imp 2573 89
imp 2567 2574
imp 2575 89
= 7 590
imp 2577 89
all 2578
imp 2579 89
imp 2580 1461
+ 590 1
= 2582 5
imp 2583 89
all 2584
imp 2585 89
+ 894 112
= 2587 127
= 633 1122
imp 2589 89
all 2590
imp 2591 89
+ 1127 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
imp 2600 89
imp 1118 2601
imp 2602 89
imp 2603 89
imp 247 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 1544
imp 2613 89
imp 2614 89
imp 1258 2615
imp 2616 89
imp 2617 89
imp 2588 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2586 2632
imp 2633 89
imp 2581 2634
imp 2635 89
imp 2636 89
imp 2576 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 2069
imp 2643 89
imp 2644 89
imp 1094 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
+ 583 435
= 302 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 2473
+ 2654 1
= 2660 51
imp 2661 89
all 2662
imp 2663 89
imp 2664 191
imp 2665 89
imp 2659 2666
imp 2667 89
= 7 435
imp 2669 89
all 2670
imp 2671 89
imp 2672 1461
= 2228 5
imp 2674 89
all 2675
imp 2676 89
+ 761 112
= 2678 127
= 633 1478
imp 2680 89
all 2681
imp 2682 89
+ 1483 127
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 89
imp 1475 2692
imp 2693 89
imp 2694 89
imp 247 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 1544
imp 2704 89
imp 2705 89
imp 1258 2706
imp 2707 89
imp 2708 89
imp 2679 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2677 2723
imp 2724 89
imp 2673 2725
imp 2726 89
imp 2727 89
imp 2668 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 2130
imp 2104 2734
imp 2653 2735
all 2736
all 2737
all 2738
all 2739
all 2740
imp 2566 89
all 2742
imp 2743 89
imp 2744 2655
+ 2565 1
= 2746 51
imp 2747 89
all 2748
imp 2749 89
imp 2750 191
imp 2751 89
imp 2745 2752
imp 2753 89
= 7 583
imp 2755 89
all 2756
imp 2757 89
imp 2758 1461
= 1104 5
imp 2760 89
all 2761
imp 2762 89
= 1109 127
imp 1184 1544
imp 2765 89
imp 2766 89
imp 1258 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2763 2784
imp 2785 89
imp 2759 2786
imp 2787 89
imp 2788 89
imp 2754 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
= 112 59
imp 2795 89
imp 2794 2796
imp 2797 89
imp 2798 89
imp 965 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 736 435
imp 2808 89
all 2809
imp 2810 89
imp 2811 191
= 2228 112
imp 2813 89
all 2814
imp 2815 89
= 2678 583
imp 2703 1618
imp 2818 89
imp 2819 89
imp 1070 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2816 2837
imp 2838 89
imp 2812 2839
imp 2840 89
imp 2841 2796
imp 2842 89
imp 2843 89
imp 965 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2421 2852
imp 2807 2853
all 2854
all 2855
all 2856
all 2857
imp 201 2400
all 2859
all 2860
all 2861
s 2654
+ 2863 1
= 2864 435
imp 2865 89
all 2866
imp 2867 89
imp 2868 191
= 2228 2654
imp 2870 89
all 2871
imp 2872 89
+ 794 761
= 2678 2874
+ 1148 1119
= 169 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 286
all 2881
all 2882
+ 1156 1035
s 2884
* 2885 5
s 2886
= 902 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 435
= 17 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2900 89
imp 2883 2901
imp 2902 89
imp 2903 89
imp 247 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 2820
imp 2913 89
imp 2914 89
imp 2875 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2873 2929
imp 2930 89
imp 2869 2931
imp 2932 89
imp 2933 2376
imp 2934 89
imp 2935 89
imp 965 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
= 113 892
imp 2945 89
all 2946
imp 2947 89
+ 17 112
= 2949 2410
imp 2948 2950
= 2413 112
imp 2952 89
all 2953
imp 2954 89
= 112 0
imp 2955 2956
imp 2957 89
imp 2951 2958
imp 2959 89
= 169 2295
imp 2961 89
all 2962
imp 2963 89
imp 2964 286
all 2965
all 2966
+ 590 51
s 2968
* 2969 5
s 2970
= 633 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 127
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
imp 2984 89
imp 2967 2985
imp 2986 89
imp 2987 89
imp 247 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
+ 435 51
= 2864 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 191
+ 2997 1
= 3003 2654
imp 3004 89
all 3005
imp 3006 89
+ 2255 112
= 3008 2874
+ 1119 51
= 169 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 286
all 3015
all 3016
+ 1035 51
s 3018
* 3019 5
s 3020
= 633 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 127
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3017 3035
imp 3036 89
imp 3037 89
imp 247 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 1618
imp 3047 89
imp 3048 89
imp 2912 3049
imp 3050 89
imp 3051 89
imp 3009 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3007 3066
imp 3067 89
imp 3002 3068
imp 3069 89
imp 3070 2796
imp 3071 89
imp 3072 89
imp 2996 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
s 2565
+ 3082 1
= 3083 2284
imp 3084 89
all 3085
imp 3086 89
imp 3087 191
= 2290 2565
imp 3089 89
all 3090
imp 3091 89
+ 894 794
= 2296 3093
+ 1111 1148
= 169 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 286
all 3100
all 3101
+ 1119 1156
s 3103
* 3104 5
s 3105
= 902 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 435
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3102 3120
imp 3121 89
imp 3122 89
imp 247 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 2337
imp 3132 89
imp 3133 89
imp 3094 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3092 3148
imp 3149 89
imp 3088 3150
imp 3151 89
imp 3152 2069
imp 3153 89
imp 3154 89
imp 2283 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 128 1686
imp 3164 89
all 3165
imp 3166 89
+ 112 127
= 3168 892
imp 3167 3169
= 2478 127
imp 3171 89
all 3172
imp 3173 89
imp 3174 1102
imp 3175 89
imp 3170 3176
imp 3177 89
= 3083 583
imp 3179 89
all 3180
imp 3181 89
imp 3182 191
= 1104 2565
imp 3184 89
all 3185
imp 3186 89
= 1109 3093
imp 3131 2046
imp 3189 89
imp 3190 89
imp 3188 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3187 3205
imp 3206 89
imp 3183 3207
imp 3208 89
imp 3209 2376
imp 3210 89
imp 3211 89
imp 1094 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
* 127 1
= 17 3221
imp 3220 3222
imp 3178 3223
imp 3163 3224
= 169 3018
imp 3226 89
all 3227
imp 3228 89
imp 3229 286
all 3230
all 3231
s 2295
* 3233 5
s 3234
= 633 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 127
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
imp 3232 3249
imp 3250 89
imp 3251 89
imp 247 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
s 2560
+ 3261 1
= 3262 2968
imp 3263 89
all 3264
imp 3265 89
imp 3266 191
+ 2968 1
= 3268 2560
imp 3269 89
all 3270
imp 3271 89
+ 2247 112
+ 1035 894
= 3273 3274
v n16
+ 3276 1111
= 169 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 286
all 3282
all 3283
s 2876
* 3285 5
s 3286
= 902 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 435
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3284 3301
imp 3302 89
imp 3303 89
imp 247 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
+ 1111 51
= 169 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 286
all 3318
all 3319
s 3010
* 3321 5
s 3322
= 633 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 127
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
imp 3336 89
imp 3320 3337
imp 3338 89
imp 3339 89
imp 247 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 1618
imp 3349 89
imp 3350 89
imp 3312 3351
imp 3352 89
imp 3353 89
imp 3275 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3272 3368
imp 3369 89
imp 3267 3370
imp 3371 89
= 435 59
imp 3373 89
imp 3372 3374
imp 3375 89
imp 3376 89
imp 3260 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 127 5
= 3386 1686
imp 2873 3387
= 2660 435
imp 3389 89
all 3390
imp 3391 89
imp 3392 1461
imp 3393 89
imp 3388 3394
imp 3395 89
= 3262 590
imp 3397 89
all 3398
imp 3399 89
imp 3400 191
= 2582 2560
imp 3402 89
all 3403
imp 3404 89
= 2587 3274
imp 2612 1618
imp 3407 89
imp 3408 89
imp 3312 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3405 3426
imp 3427 89
imp 3401 3428
imp 3429 89
imp 3430 2376
imp 3431 89
imp 3432 89
imp 1820 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 2795
imp 3396 3442
imp 3385 3443
all 3444
= 169 2306
imp 3446 89
all 3447
imp 3448 89
imp 3449 286
all 3450
all 3451
s 2247
* 3453 5
s 3454
= 633 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 127
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3468 89
imp 3452 3469
imp 3470 89
imp 3471 89
imp 247 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
s 2874
+ 3481 1
= 3482 2255
imp 3483 89
all 3484
imp 3485 89
imp 3486 191
+ 2255 1
= 3488 2874
imp 3489 89
all 3490
imp 3491 89
+ 3018 112
= 3493 2884
v n17
+ 3495 3276
= 169 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 286
all 3501
all 3502
s 3095
* 3504 5
s 3505
= 902 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 435
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
imp 3519 89
imp 3503 3520
imp 3521 89
imp 3522 89
imp 247 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
+ 3276 51
= 169 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 286
all 3537
all 3538
s 2298
* 3540 5
s 3541
= 633 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 127
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
imp 3555 89
imp 3539 3556
imp 3557 89
imp 3558 89
imp 247 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 1618
imp 3568 89
imp 3569 89
imp 3531 3570
imp 3571 89
imp 3572 89
imp 3494 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3492 3587
imp 3588 89
imp 3487 3589
imp 3590 89
imp 3591 2069
imp 3592 89
imp 3593 89
imp 3480 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
= 546 2654
imp 3187 3603
= 2746 583
imp 3605 89
all 3606
imp 3607 89
imp 3608 1461
imp 3609 89
imp 3604 3610
imp 3611 89
= 3482 761
imp 3613 89
all 3614
imp 3615 89
imp 3616 191
+ 761 1
= 3618 2874
imp 3619 89
all 3620
imp 3621 89
+ 1035 112
= 3623 2884
= 169 3276
imp 3625 89
all 3626
imp 3627 89
imp 3628 286
all 3629
all 3630
s 1148
* 3632 5
s 3633
= 633 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 127
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 89
imp 3631 3648
imp 3649 89
imp 3650 89
imp 247 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 1618
imp 3660 89
imp 3661 89
imp 3531 3662
imp 3663 89
imp 3664 89
imp 3624 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3622 3679
imp 3680 89
imp 3617 3681
imp 3682 89
imp 3683 2376
imp 3684 89
imp 3685 89
imp 1538 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 2130
imp 3612 3695
imp 3602 3696
all 3697
all 3698
s 3093
+ 3700 1
= 3701 2284
imp 3702 89
all 3703
imp 3704 89
imp 3705 191
= 2290 3093
imp 3707 89
all 3708
imp 3709 89
= 2296 3103
v n18
+ 3712 3495
= 169 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 286
all 3718
all 3719
s 3277
* 3721 5
s 3722
= 902 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 435
= 17 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3736 89
imp 3720 3737
imp 3738 89
imp 3739 89
imp 247 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 2337
imp 3749 89
imp 3750 89
imp 3711 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3710 3765
imp 3766 89
imp 3706 3767
imp 3768 89
imp 3769 2069
imp 3770 89
imp 3771 89
imp 2283 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
= 128 2560
imp 3781 89
all 3782
imp 3783 89
= 135 2565
imp 3784 3785
= 2568 127
imp 3787 89
all 3788
imp 3789 89
imp 3790 1461
imp 3791 89
imp 3786 3792
imp 3793 89
= 3701 583
imp 3795 89
all 3796
imp 3797 89
imp 3798 191
= 1104 3093
imp 3800 89
all 3801
imp 3802 89
= 1109 3103
imp 3748 2046
imp 3805 89
imp 3806 89
imp 3804 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3803 3821
imp 3822 89
imp 3799 3823
imp 3824 89
imp 3825 2376
imp 3826 89
imp 3827 89
imp 1094 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 2130
imp 3794 3837
imp 3780 3838
all 3839
all 3840
all 3841
hyp
spec 2394 2410 3843
spec 3842 17 3844
spec 3699 5 3845
spec 3445 112 3846
spec 3225 1 3847
+ 112 51
+ 127 3849
= 302 3850
imp 3851 89
all 3852
imp 3853 89
+ 51 2410
+ 17 51
+ 112 3856
= 3855 3857
imp 3854 3858
+ 3850 1
= 3860 51
imp 3861 89
all 3862
imp 3863 89
= 2410 0
imp 3864 3865
imp 3866 89
imp 3859 3867
imp 3868 89
+ 590 2284
= 302 3870
imp 3871 89
all 3872
imp 3873 89
+ 583 2997
= 302 3875
imp 3874 3876
+ 3870 1
= 3878 51
imp 3879 89
all 3880
imp 3881 89
imp 3882 191
imp 3883 89
imp 3877 3884
imp 3885 89
= 7 2284
imp 3887 89
all 3888
imp 3889 89
imp 3890 1461
= 2290 5
imp 3892 89
all 3893
imp 3894 89
= 2296 127
imp 2334 1544
imp 3897 89
imp 3898 89
imp 1258 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3895 3916
imp 3917 89
imp 3891 3918
imp 3919 89
imp 3920 89
imp 3886 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 2796
imp 3927 89
imp 3928 89
imp 2996 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
+ 761 2968
= 302 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 3871
+ 3938 1
= 3944 51
imp 3945 89
all 3946
imp 3947 89
imp 3948 191
imp 3949 89
imp 3943 3950
imp 3951 89
= 7 2968
imp 3953 89
all 3954
imp 3955 89
imp 3956 1461
= 3268 5
imp 3958 89
all 3959
imp 3960 89
= 3273 127
imp 3348 1544
imp 3963 89
imp 3964 89
imp 1258 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3961 3982
imp 3983 89
imp 3957 3984
imp 3985 89
imp 3986 89
imp 3952 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 2069
imp 3993 89
imp 3994 89
imp 2283 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
+ 127 51
+ 435 4004
= 302 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 3851
+ 4005 1
= 4011 51
imp 4012 89
all 4013
imp 4014 89
imp 4015 191
imp 4016 89
imp 4010 4017
imp 4018 89
= 736 2284
imp 4020 89
all 4021
imp 4022 89
imp 4023 191
= 2290 112
imp 4025 89
all 4026
imp 4027 89
= 2296 583
imp 1070 2337
imp 4030 89
imp 4031 89
imp 4029 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4028 4046
imp 4047 89
imp 4024 4048
imp 4049 89
imp 4050 2069
imp 4051 89
imp 4052 89
imp 2283 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4019 4061
imp 4003 4062
+ 794 2255
= 302 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 3939
+ 4064 1
= 4070 51
imp 4071 89
all 4072
imp 4073 89
imp 4074 191
imp 4075 89
imp 4069 4076
imp 4077 89
= 7 2255
imp 4079 89
all 4080
imp 4081 89
imp 4082 1461
= 3488 5
imp 4084 89
all 4085
imp 4086 89
= 3493 127
imp 3567 1544
imp 4089 89
imp 4090 89
imp 1258 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4087 4108
imp 4109 89
imp 4083 4110
imp 4111 89
imp 4112 89
imp 4078 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 2796
imp 4119 89
imp 4120 89
imp 3260 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 3876 89
all 4130
imp 4131 89
imp 4132 4006
+ 3875 1
= 4134 51
imp 4135 89
all 4136
imp 4137 89
imp 4138 191
imp 4139 89
imp 4133 4140
imp 4141 89
= 736 2968
imp 4143 89
all 4144
imp 4145 89
imp 4146 191
= 3268 112
imp 4148 89
all 4149
imp 4150 89
= 3273 583
imp 1070 3351
imp 4153 89
imp 4154 89
imp 4152 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4151 4169
imp 4170 89
imp 4147 4171
imp 4172 89
imp 4173 2796
imp 4174 89
imp 4175 89
imp 3260 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4142 4184
imp 4129 4185
all 4186
+ 894 583
= 302 4188
imp 4189 89
all 4190
imp 4191 89
+ 794 435
= 302 4193
imp 4192 4194
+ 4188 1
= 4196 51
imp 4197 89
all 4198
imp 4199 89
imp 4200 191
imp 4201 89
imp 4195 4202
imp 4203 89
imp 4204 2789
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 2796
imp 4210 89
imp 4211 89
imp 965 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
= 302 1467
imp 4221 89
all 4222
imp 4223 89
+ 583 17
= 302 4225
imp 4224 4226
+ 1467 1
= 4228 51
imp 4229 89
all 4230
imp 4231 89
imp 4232 191
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 2852
imp 4220 4237
all 4238
all 4239
spec 2857 112 3843
spec 4240 3856 4241
spec 4187 5 4242
spec 4063 2410 4243
mp 3937 4244 3843
imp 3851 4019
= 8 4005
= 25 3875
imp 4248 89
all 4249
imp 4250 89
imp 4251 4247
= 4134 17
imp 4253 89
all 4254
imp 4255 89
imp 4256 191
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4247 4260
all 4261
spec 2861 3857 3843
spec 4262 51 4263
spec 4246 2410 4264
+ 51 892
= 4266 1
+ 51 2949
= 1 3850
= 3850 1
+ 51 17
+ 112 4271
+ 51 112
+ 127 4273
= 4274 1
= 4266 302
+ 1 127
= 128 4277
spec 15 112 3843
spec 4278 17 4279
refl 3855
law 4281
subst 4276 2410 2949 4280 4282
+ 127 302
+ 51 128
= 4284 4285
+ 435 8
+ 5 2228
= 4287 4288
all 4289
spec 34 112 3843
spec 4290 51 4291
spec 4286 17 4292
subst 4275 3855 4268 4283 4293
= 3850 128
+ 1 112
= 113 4296
spec 15 17 3843
spec 4297 51 4298
refl 3857
law 4300
subst 4295 3856 4271 4299 4301
subst 4270 4272 4268 4294 4302
subst 4269 3857 4268 4303 4301
subst 4267 4268 3857 4304 4283
mp 3858 4265 4305
mp 3869 4245 4306
mp 3081 3848 4307
imp 3167 2945
imp 3174 191
imp 4310 89
imp 4309 4311
imp 4312 89
imp 2945 4313
= 8 1686
= 25 2654
imp 4316 89
all 4317
imp 4318 89
imp 4319 4315
= 2660 17
imp 4321 89
all 4322
imp 4323 89
imp 4324 191
imp 4325 89
imp 4320 4326
imp 4327 89
imp 4315 4328
all 4329
spec 2861 2410 3843
spec 4330 17 4331
spec 4314 112 4332
= 1 892
refl 2410
law 4335
subst 4334 2410 2949 4280 4336
mp 2950 4333 4337
mp 2960 4308 4338
+ 632 112
= 302 4340
imp 4341 89
all 4342
imp 4343 89
= 3855 1455
imp 4344 4345
+ 4340 1
= 4347 51
imp 4348 89
all 4349
imp 4350 89
imp 4351 3865
imp 4352 89
imp 4346 4353
imp 4354 89
+ 938 583
= 302 4356
imp 4357 89
all 4358
imp 4359 89
+ 844 435
= 302 4361
imp 4360 4362
+ 4356 1
= 4364 51
imp 4365 89
all 4366
imp 4367 89
imp 4368 191
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 2789
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 2376
imp 4378 89
imp 4379 89
imp 965 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
+ 903 590
= 302 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 4357
+ 4389 1
= 4395 51
imp 4396 89
all 4397
imp 4398 89
imp 4399 191
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 2637
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 2796
imp 4409 89
imp 4410 89
imp 1094 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
+ 634 127
= 302 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 4341
+ 4420 1
= 4426 51
imp 4427 89
all 4428
imp 4429 89
imp 4430 191
imp 4431 89
imp 4425 4432
imp 4433 89
= 736 583
imp 4435 89
all 4436
imp 4437 89
imp 4438 191
= 1104 112
imp 4440 89
all 4441
imp 4442 89
= 1109 583
imp 1070 2046
imp 4445 89
imp 4446 89
imp 4444 4447
imp 4448 89
imp 4449 89
all 4450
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
imp 4443 4461
imp 4462 89
imp 4439 4463
imp 4464 89
imp 4465 2796
imp 4466 89
imp 4467 89
imp 1094 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4434 4476
imp 4419 4477
+ 1043 761
= 302 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 4390
+ 4479 1
= 4485 51
imp 4486 89
all 4487
imp 4488 89
imp 4489 191
imp 4490 89
imp 4484 4491
imp 4492 89
= 7 761
imp 4494 89
all 4495
imp 4496 89
imp 4497 1461
= 3618 5
imp 4499 89
all 4500
imp 4501 89
= 3623 127
imp 3659 1544
imp 4504 89
imp 4505 89
imp 1258 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4502 4523
imp 4524 89
imp 4498 4525
imp 4526 89
imp 4527 89
imp 4493 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 2796
imp 4534 89
imp 4535 89
imp 1820 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4362 89
all 4545
imp 4546 89
imp 4547 4421
+ 4361 1
= 4549 51
imp 4550 89
all 4551
imp 4552 89
imp 4553 191
imp 4554 89
imp 4548 4555
imp 4556 89
= 736 590
imp 4558 89
all 4559
imp 4560 89
imp 4561 191
= 2582 112
imp 4563 89
all 4564
imp 4565 89
= 2587 583
imp 1070 3409
imp 4568 89
imp 4569 89
imp 4567 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4566 4584
imp 4585 89
imp 4562 4586
imp 4587 89
imp 4588 2796
imp 4589 89
imp 4590 89
imp 1820 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4557 4599
imp 4544 4600
all 4601
+ 1511 583
= 302 4603
imp 4604 89
all 4605
imp 4606 89
+ 1043 435
= 302 4608
imp 4607 4609
+ 4603 1
= 4611 51
imp 4612 89
all 4613
imp 4614 89
imp 4615 191
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 2789
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 2796
imp 4625 89
imp 4626 89
imp 965 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
= 302 1578
imp 4636 89
all 4637
imp 4638 89
+ 844 17
= 302 4640
imp 4639 4641
+ 1578 1
= 4643 51
imp 4644 89
all 4645
imp 4646 89
imp 4647 191
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 2852
imp 4635 4652
all 4653
all 4654
spec 2857 369 3843
spec 4655 17 4656
spec 4602 1 4657
spec 4478 2410 4658
mp 4388 4659 3843
imp 4341 4434
= 8 4420
= 25 4361
imp 4663 89
all 4664
imp 4665 89
imp 4666 4662
= 4549 17
imp 4668 89
all 4669
imp 4670 89
imp 4671 191
imp 4672 89
imp 4667 4673
imp 4674 89
imp 4662 4675
all 4676
spec 2861 1455 3843
spec 4677 51 4678
spec 4661 2410 4679
= 1 4340
= 4340 1
+ 4273 17
+ 51 127
+ 4684 112
= 4685 1
+ 4684 1
= 4687 4285
+ 51 5
+ 4689 1
+ 51 8
= 4690 4691
all 4692
spec 23 51 3843
spec 4693 112 4694
spec 4688 17 4695
subst 4686 3855 4268 4283 4696
= 4340 4296
= 632 1
spec 4278 51 4279
= 1 4004
= 4004 1
+ 112 0
s 4703
+ 127 0
s 4705
= 4706 193
add0 112
law 4708
refl 4704
law 4710
subst 4707 4703 112 4709 4711
addS 112 0
law 4713
subst 4702 4704 369 4712 4714
refl 3849
law 4716
subst 4701 3849 369 4715 4717
subst 4699 3849 4273 4700 4718
refl 1455
law 4720
subst 4698 369 4273 4719 4721
subst 4682 4683 4268 4697 4722
subst 4681 1455 4268 4723 4721
subst 4267 4268 1455 4724 4283
mp 4345 4680 4725
mp 4355 4660 4726
mp 2944 4339 4727
intro 4728
intro 4729
gen 4730
gen 4731
gen 4732
gen 4733
intro 4734
imp 2466 89
all 4736
= 25 435
imp 4738 89
all 4739
imp 4740 89
imp 4741 431
= 2228 17
imp 4743 89
all 4744
imp 4745 89
imp 4746 191
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
spec 2404 17 3843
spec 4753 5 4754
= 25 18
= 13 42
= 5 17
imp 4757 4758
spec 46 1 3843
spec 45 5 4760
spec 4759 17 4761
= 135 1
= 1 2410
refl 18
law 4765
subst 4764 18 112 3843 4766
mp 2462 3843 3843
intro 4768
intro 4769
mp 2465 3843 4770
intro 4771
dne 4772
spec 1768 5 3843
mp 2456 4774 3843
intro 4775
mp 1770 4773 4776
subst 4763 112 18 4767 4777
mp 4756 4762 4778
subst 2236 1 5 4779 3843
mp 2461 3843 4780
intro 4781
gen 4782
mp 4737 4755 4783
intro 4784
dne 4785
intro 4786
gen 4787
gen 4788
gen 4789
mp 2862 4735 4790
intro 4791
imp 999 89
all 4793
spec 888 17 3843
= 633 583
imp 4796 89
all 4797
imp 4798 89
imp 4799 191
= 1104 127
imp 4801 89
all 4802
imp 4803 89
= 1109 590
imp 1796 2046
imp 4806 89
imp 4807 89
imp 4805 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4804 4822
imp 4823 89
imp 4800 4824
imp 4825 89
imp 4826 2069
imp 4827 89
imp 4828 89
imp 1094 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 2794 89
all 4838
= 302 2678
imp 4840 89
all 4841
imp 4842 89
+ 590 17
= 302 4844
imp 4843 4845
+ 2678 1
= 4847 51
imp 4848 89
all 4849
imp 4850 89
imp 4851 191
imp 4852 89
imp 4846 4853
imp 4854 89
imp 4855 2445
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
spec 2454 127 3843
spec 4863 112 4864
= 902 590
imp 4866 89
all 4867
imp 4868 89
imp 4869 191
= 2582 435
imp 4871 89
all 4872
imp 4873 89
= 2587 761
imp 1503 3409
imp 4876 89
imp 4877 89
imp 4875 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4874 4892
imp 4893 89
imp 4870 4894
imp 4895 89
imp 4896 3374
imp 4897 89
imp 4898 89
imp 1820 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 127 70
imp 4908 89
imp 4826 4909
imp 4910 89
imp 4911 89
imp 930 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
spec 4905 5 3843
spec 4915 1 3843
mp 965 3843 3843
= 4271 1686
imp 2658 4921
imp 2664 2170
imp 4923 89
imp 4922 4924
imp 4925 89
imp 2580 2170
imp 2612 2177
imp 4928 89
imp 4929 89
imp 1258 4930
imp 4931 89
imp 4932 89
imp 2588 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 2586 4947
imp 4948 89
imp 4927 4949
imp 4950 89
imp 4951 89
imp 2576 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 2754 2788
imp 4957 4958
= 302 2874
imp 4960 89
all 4961
imp 4962 89
imp 4963 2561
+ 2874 1
= 4965 51
imp 4966 89
all 4967
imp 4968 89
imp 4969 191
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4497 2170
imp 3659 2177
imp 4975 89
imp 4976 89
imp 1258 4977
imp 4978 89
imp 4979 89
imp 4503 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4502 4994
imp 4995 89
imp 4974 4996
imp 4997 89
imp 4998 89
imp 4973 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 2576 2636
imp 5004 5005
all 5006
+ 894 127
= 302 5008
imp 5009 89
all 5010
imp 5011 89
= 302 1109
imp 5012 5013
+ 5008 1
= 5015 51
imp 5016 89
all 5017
imp 5018 89
imp 5019 191
imp 5020 89
imp 5014 5021
imp 5022 89
imp 5023 2514
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5013 89
all 5029
imp 5030 89
+ 761 17
= 302 5032
imp 5031 5033
+ 1109 1
= 5035 51
imp 5036 89
all 5037
imp 5038 89
imp 5039 191
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 2444
imp 5028 5044
all 5045
all 5046
spec 2524 435 3843
spec 5047 127 5048
spec 5007 1 5049
spec 4959 17 5050
mp 2794 5051 3843
mp 4926 5052 3843
mp 2841 3843 5053
imp 4973 4528
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 3374
imp 5060 89
imp 5061 89
imp 1820 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
= 302 3093
imp 5071 89
all 5072
imp 5073 89
imp 5074 4960
+ 3093 1
= 5076 51
imp 5077 89
all 5078
imp 5079 89
imp 5080 191
imp 5081 89
imp 5075 5082
imp 5083 89
= 7 794
imp 5085 89
all 5086
imp 5087 89
imp 5088 1461
+ 794 1
= 5090 5
imp 5091 89
all 5092
imp 5093 89
+ 1156 112
= 5095 127
= 169 3495
imp 5097 89
all 5098
imp 5099 89
imp 5100 286
all 5101
all 5102
s 1111
* 5104 5
s 5105
= 633 5106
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
imp 5103 5120
imp 5121 89
imp 5122 89
imp 247 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 1544
imp 5132 89
imp 5133 89
imp 1258 5134
imp 5135 89
imp 5136 89
imp 5096 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5094 5151
imp 5152 89
imp 5089 5153
imp 5154 89
imp 5155 89
imp 5084 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
= 583 59
imp 5162 89
imp 5161 5163
imp 5164 89
imp 5165 89
imp 1538 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 2642 4908
imp 930 5175
imp 5174 5176
= 302 3274
imp 5178 89
all 5179
imp 5180 89
imp 5181 5071
+ 3274 1
= 5183 51
imp 5184 89
all 5185
imp 5186 89
imp 5187 191
imp 5188 89
imp 5182 5189
imp 5190 89
= 7 894
imp 5192 89
all 5193
imp 5194 89
imp 5195 1461
+ 894 1
= 5197 5
imp 5198 89
all 5199
imp 5200 89
+ 1119 112
= 5202 127
= 169 3712
imp 5204 89
all 5205
imp 5206 89
imp 5207 286
all 5208
all 5209
s 3276
* 5211 5
s 5212
= 633 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 127
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 89
imp 5210 5227
imp 5228 89
imp 5229 89
imp 247 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 1544
imp 5239 89
imp 5240 89
imp 1258 5241
imp 5242 89
imp 5243 89
imp 5203 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5201 5258
imp 5259 89
imp 5196 5260
imp 5261 89
imp 5262 89
imp 5191 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
= 590 59
imp 5269 89
imp 5268 5270
imp 5271 89
imp 5272 89
imp 2703 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5059 3373
imp 1820 5282
imp 5281 5283
all 5284
= 302 2884
imp 5286 89
all 5287
imp 5288 89
imp 5289 5178
+ 2884 1
= 5291 51
imp 5292 89
all 5293
imp 5294 89
imp 5295 191
imp 5296 89
imp 5290 5297
imp 5298 89
= 7 1035
imp 5300 89
all 5301
imp 5302 89
imp 5303 1461
+ 1035 1
= 5305 5
imp 5306 89
all 5307
imp 5308 89
+ 1148 112
= 5310 127
v n19
= 169 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 286
all 5317
all 5318
s 3495
* 5320 5
s 5321
= 633 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 127
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
imp 5335 89
imp 5319 5336
imp 5337 89
imp 5338 89
imp 247 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 1544
imp 5348 89
imp 5349 89
imp 1258 5350
imp 5351 89
imp 5352 89
imp 5311 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5309 5367
imp 5368 89
imp 5304 5369
imp 5370 89
imp 5371 89
imp 5299 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 2069
imp 5378 89
imp 5379 89
imp 1184 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5161 2130
imp 1538 5389
imp 5388 5390
all 5391
all 5392
+ 1119 590
= 302 5394
imp 5395 89
all 5396
imp 5397 89
+ 1156 583
= 302 5399
imp 5398 5400
+ 5394 1
= 5402 51
imp 5403 89
all 5404
imp 5405 89
imp 5406 191
imp 5407 89
imp 5401 5408
imp 5409 89
imp 5410 2637
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 2069
imp 5416 89
imp 5417 89
imp 1094 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
+ 1035 435
= 302 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 5009
+ 5427 1
= 5433 51
imp 5434 89
all 5435
imp 5436 89
imp 5437 191
imp 5438 89
imp 5432 5439
imp 5440 89
imp 5441 2728
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 2130
imp 2104 5447
imp 5426 5448
all 5449
all 5450
all 5451
spec 2740 435 3843
spec 5452 127 5453
spec 5393 112 5454
spec 5285 5 5455
spec 5177 1 5456
mp 5070 5457 3843
mp 965 5458 3843
mp 2794 5459 3843
mp 2795 5054 5460
intro 5461
mp 2843 4920 5462
intro 5463
mp 2846 4919 5464
intro 5465
mp 4917 4918 5466
intro 5467
mp 4907 3843 5468
intro 5469
gen 5470
mp 4839 4865 5471
intro 5472
dne 5473
mp 4837 3843 5474
intro 5475
gen 5476
mp 4794 4795 5477
intro 5478
dne 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
mp 2858 4792 5486
intro 5487
= 112 69
= 127 419
= 435 1
* 127 112
= 64 5492
= 1 17
+ 844 1
= 5495 905
imp 5496 89
all 5497
imp 5498 89
+ 910 583
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 901 5508
imp 5509 89
imp 5510 89
imp 247 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 736 1045
imp 5520 89
all 5521
imp 5522 89
+ 1050 112
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5523 5529
imp 5530 89
imp 5531 89
imp 1042 5532
imp 5533 89
imp 5534 89
imp 247 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
= 17 1
imp 5543 5544
imp 1070 5545
= 736 1513
imp 5547 89
all 5548
imp 5549 89
+ 1518 112
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 1510 5559
imp 5560 89
imp 5561 89
imp 247 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 104
imp 1538 5571
all 5572
spec 1441 435 3843
spec 5573 5 5574
spec 5546 112 5575
mp 1094 5576 3843
mp 5519 5577 3843
refl 5
law 5579
subst 5494 5 112 5578 5580
= 3221 5492
= 1 5
imp 2580 2956
* 59 590
= 5585 17
imp 5586 89
imp 999 5587
imp 5588 89
imp 5589 89
imp 2612 5590
imp 5591 89
imp 5592 89
imp 1258 5593
imp 5594 89
imp 5595 89
imp 2588 5596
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
imp 2586 5610
imp 5611 89
imp 5584 5612
imp 5613 89
imp 5614 89
imp 2576 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5059 104
imp 5004 5621
imp 5088 2170
imp 5131 2177
imp 5624 89
imp 5625 89
imp 1258 5626
imp 5627 89
imp 5628 89
imp 5096 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5094 5643
imp 5644 89
imp 5623 5645
imp 5646 89
imp 5647 89
imp 5084 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5161 104
imp 5653 5654
all 5655
+ 1035 127
= 302 5657
imp 5658 89
all 5659
imp 5660 89
= 302 2587
imp 5661 5662
+ 5657 1
= 5664 51
imp 5665 89
all 5666
imp 5667 89
imp 5668 191
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 2514
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5672 2548
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 104
imp 5677 5683
all 5684
all 5685
spec 2558 583 3843
spec 5686 435 5687
spec 5656 1 5688
spec 5622 17 5689
mp 2642 5690 3843
mp 5620 5691 3843
refl 1
law 5693
subst 5583 1 17 5692 5694
refl 419
law 5696
subst 5582 17 1 5695 5697
subst 5493 112 5 5581 5698
subst 5491 59 419 5699 3843
intro 5700
mp 2068 3843 3843
intro 5702
intro 5703
mp 2643 3843 5704
intro 5705
dne 5706
mp 2068 5701 5707
intro 5708
mp 2642 3843 3843
intro 5710
intro 5711
mp 2643 3843 5712
intro 5713
dne 5714
mp 2642 5709 5715
intro 5716
mp 2644 3843 3843
intro 5718
intro 5719
mp 2646 3843 5720
intro 5721
dne 5722
mp 2644 5717 5723
intro 5724
mp 1094 3843 3843
intro 5726
intro 5727
mp 2646 3843 5728
intro 5729
dne 5730
mp 1094 5725 5731
intro 5732
mp 2647 5733 3843
mp 5490 3843 5734
intro 5735
gen 5736
mp 2649 3843 5737
intro 5738
dne 5739
mp 5489 3843 5740
intro 5741
gen 5742
mp 2652 3843 5743
intro 5744
dne 5745
intro 5746
intro 5747
intro 5748
gen 5749
gen 5750
gen 5751
gen 5752
gen 5753
mp 2741 5488 5754
intro 5755
imp 582 2956
= 2678 435
imp 2703 5590
imp 5759 89
imp 5760 89
imp 930 5761
imp 5762 89
imp 5763 89
imp 5758 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 4746 5778
imp 5779 89
imp 5757 5780
imp 5781 89
imp 582 191
imp 930 2820
imp 5784 89
imp 5785 89
imp 5758 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 4746 5800
imp 5801 89
imp 5783 5802
imp 5803 89
= 112 1
imp 5804 5805
imp 5782 5806
imp 4438 1461
imp 1070 2767
imp 5809 89
imp 5810 89
imp 4444 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 4443 5825
imp 5826 89
imp 5808 5827
imp 5828 89
imp 4465 104
imp 5829 5830
all 5831
spec 1874 1 3843
spec 1873 112 5833
spec 5832 17 5834
spec 5807 5 5835
mp 2513 5836 3843
imp 2672 2170
imp 2703 2177
imp 5839 89
imp 5840 89
imp 1258 5841
imp 5842 89
imp 5843 89
imp 2679 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 2677 5858
imp 5859 89
imp 5838 5860
imp 5861 89
imp 5862 89
imp 2668 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 2758 2956
imp 1184 5590
imp 5870 89
imp 5871 89
imp 1258 5872
imp 5873 89
imp 5874 89
imp 2764 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 2763 5889
imp 5890 89
imp 5869 5891
imp 5892 89
imp 5893 89
imp 2754 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 2668 5862
imp 5899 5900
all 4959
+ 794 127
= 302 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 4840
+ 5903 1
= 5909 51
imp 5910 89
all 5911
imp 5912 89
imp 5913 191
imp 5914 89
imp 5908 5915
imp 5916 89
imp 5917 2514
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 4855 2444
imp 5922 5923
all 5924
all 5925
spec 2524 127 3843
spec 5926 112 5927
spec 5902 5 5928
spec 5901 1 5929
mp 5868 5930 3843
mp 2486 5931 3843
mp 2547 5837 5932
intro 5933
mp 2513 3843 3843
intro 5935
intro 5936
mp 2515 3843 5937
intro 5938
dne 5939
mp 2513 5934 5940
intro 5941
mp 2486 3843 3843
intro 5943
intro 5944
mp 2515 3843 5945
intro 5946
dne 5947
mp 2486 5942 5948
intro 5949
mp 2516 5950 3843
mp 37 3843 5951
intro 5952
gen 5953
mp 2518 3843 5954
intro 5955
dne 5956
intro 5957
intro 5958
gen 5959
gen 5960
gen 5961
gen 5962
mp 2559 5756 5963
intro 5964
= 169 127
imp 5966 89
all 5967
imp 5968 89
imp 5969 2170
= 128 17
imp 5971 89
all 5972
imp 5973 89
= 1467 435
imp 930 2180
imp 5976 89
imp 5977 89
imp 5975 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5974 5992
imp 5993 89
imp 5970 5994
imp 5995 89
imp 2672 2956
imp 1258 5761
imp 5998 89
imp 5999 89
imp 2679 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 2677 6014
imp 6015 89
imp 5997 6016
imp 6017 89
= 4689 892
imp 2476 6019
imp 2482 1461
imp 6021 89
imp 6020 6022
imp 6023 89
= 4689 1686
imp 2658 6025
imp 2664 1461
imp 6027 89
imp 6026 6028
imp 6029 89
imp 2668 104
imp 6030 6031
= 4689 2654
imp 2744 6033
imp 2750 1461
imp 6035 89
imp 6034 6036
imp 6037 89
imp 2754 104
imp 6038 6039
all 6040
= 113 2560
imp 6042 89
all 6043
imp 6044 89
= 18 2565
imp 6045 6046
= 2568 112
imp 6048 89
all 6049
imp 6050 89
imp 6051 1461
imp 6052 89
imp 6047 6053
imp 6054 89
= 25 2565
imp 6045 6056
imp 6051 191
imp 6058 89
imp 6057 6059
imp 6060 89
imp 6061 104
imp 6055 6062
all 6063
all 6064
spec 2471 892 3843
spec 6065 51 6066
spec 6041 1 6067
spec 6032 5 6068
mp 2486 6069 3843
mp 6024 6070 3843
subst 6018 1 5 6071 3843
intro 6072
mp 2513 6073 5940
intro 6074
mp 2486 6075 5948
intro 6076
mp 2516 6077 3843
mp 5996 3843 6078
intro 6079
gen 6080
mp 2518 3843 6081
intro 6082
dne 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
gen 6089
mp 2525 5965 6090
intro 6091
imp 132 89
= 18 25
= 4296 13
= 112 5
imp 6095 6096
all 6097
spec 46 5 3843
spec 6098 1 6099
spec 44 17 6100
= 2410 1
= 1 135
imp 2677 89
= 8 435
imp 6105 89
all 6106
imp 6107 89
imp 6104 6108
spec 206 112 3843
spec 6109 17 6110
mp 6093 6111 3843
mp 1770 4773 6112
refl 25
law 6114
subst 6103 25 112 6113 6115
mp 2457 3843 3843
intro 6117
intro 6118
mp 2460 3843 6119
intro 6120
dne 6121
mp 1770 6122 6112
subst 6102 112 25 6116 6123
mp 6094 6101 6124
mp 104 3843 6125
intro 6126
mp 2463 3843 3843
intro 6128
intro 6129
mp 2465 3843 6130
intro 6131
dne 6132
mp 132 6133 3843
subst 5583 1 0 6134 5694
mp 2458 3843 3843
intro 6136
intro 6137
mp 2460 3843 6138
intro 6139
dne 6140
mp 132 6141 3843
subst 5544 0 1 6135 6142
mp 104 3843 6143
intro 6144
mp 6093 6127 6145
intro 6146
dne 6147
intro 6148
intro 6149
gen 6150
gen 6151
gen 6152
gen 6153
mp 2472 6092 6154
intro 6155
imp 2411 89
all 6157
imp 6158 89
= 302 18
imp 6159 6160
+ 2410 1
= 6162 51
imp 6163 89
all 6164
imp 6165 89
imp 6166 191
imp 6167 89
imp 6161 6168
imp 6169 89
imp 6170 89
all 6171
= 25 892
imp 6173 89
all 6174
imp 6175 89
= 8 2410
imp 6176 6177
= 2413 17
imp 6179 89
all 6180
imp 6181 89
imp 6182 191
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
spec 2404 8 3843
spec 6189 51 6190
imp 2553 89
all 6192
imp 6193 89
imp 811 191
= 1771 435
imp 930 1848
imp 6197 89
imp 6198 89
imp 6196 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 117 6213
imp 6214 89
imp 6195 6215
imp 6216 89
imp 6217 89
all 6218
spec 2041 1 3843
spec 2040 5 6220
imp 2733 89
all 6222
imp 6223 89
spec 6222 1 3843
= 4689 2410
imp 2409 6226
imp 2417 1461
imp 6228 89
imp 6227 6229
imp 6230 89
imp 6231 6218
imp 6232 89
spec 2551 5 3843
mp 6231 3843 3843
mp 6217 6235 3843
intro 6236
mp 6233 6234 6237
intro 6238
mp 2553 6225 6239
intro 6240
mp 6224 3843 6241
intro 6242
gen 6243
mp 6219 6221 6244
intro 6245
dne 6246
mp 6194 3843 6247
intro 6248
gen 6249
mp 6172 6191 6250
intro 6251
dne 6252
gen 6253
gen 6254
mp 2455 6156 6255
intro 6256
imp 358 350
spec 206 5 3843
spec 6258 1 6259
mp 200 6260 3843
imp 4737 89
spec 4736 1 3843
intro 3843
mp 2396 3843 6264
mp 117 3843 3843
intro 6266
dne 6267
intro 6268
mp 2397 6265 6269
intro 6270
mp 2400 6263 6271
intro 6272
mp 6262 3843 6273
intro 6274
gen 6275
mp 203 6261 6276
intro 6277
dne 6278
mp 2403 3843 6279
intro 6280
+ 1 0
= 6282 5
imp 204 6283
imp 108 890
imp 6285 89
imp 6284 6286
imp 6287 89
spec 2401 0 3843
+ 5 0
= 6290 1
spec 214 1 3843
spec 213 5 6292
mp 204 6293 3843
mp 108 6294 3843
add0 1
law 6296
subst 6291 1 5 6295 6297
intro 6298
mp 6284 3843 6299
refl 0
law 6301
intro 6302
mp 6285 6300 6303
intro 6304
mp 6288 6289 6305
intro 6306
mp 2403 3843 6307
intro 6308
mp 200 6281 6309
intro 6310
dne 6311
gen 6312
gen 6313
mp 2405 6257 6314
intro 6315
= 736 940
imp 6317 89
all 6318
imp 6319 89
+ 945 112
= 17 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6320 6326
imp 6327 89
imp 6328 89
imp 937 6329
imp 6330 89
imp 6331 89
imp 247 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
spec 888 112 3843
imp 2067 89
all 6344
+ 903 1
= 6346 17
imp 6347 89
all 6348
imp 6349 89
imp 6350 191
= 25 761
imp 6352 89
all 6353
imp 6354 89
= 1033 1035
= 902 3634
imp 6357 89
all 6358
imp 6359 89
+ 3639 435
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 89
imp 3631 6369
imp 6370 89
imp 6371 89
imp 247 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 1735
imp 6381 89
imp 6382 89
imp 6356 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6355 6397
imp 6398 89
imp 6351 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
spec 2041 435 3843
spec 6404 127 6405
= 6346 2968
imp 6407 89
all 6408
imp 6409 89
imp 6410 191
= 3268 761
imp 6412 89
all 6413
imp 6414 89
= 3273 1035
imp 6380 3351
imp 6417 89
imp 6418 89
imp 6416 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6415 6433
imp 6434 89
imp 6411 6435
imp 6436 89
imp 6437 89
all 6438
+ 1043 1
= 6440 17
imp 6441 89
all 6442
imp 6443 89
imp 6444 191
= 25 794
imp 6446 89
all 6447
imp 6448 89
= 1033 1156
= 902 5106
imp 6451 89
all 6452
imp 6453 89
+ 5111 435
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 89
imp 5103 6463
imp 6464 89
imp 6465 89
imp 247 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 1735
imp 6475 89
imp 6476 89
imp 6450 6477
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
imp 6449 6491
imp 6492 89
imp 6445 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
spec 2041 583 3843
spec 6498 2997 6499
= 435 5492
= 583 1
* 844 17
* 6503 1
* 938 112
* 6505 5
= 6506 1
* 1 844
* 17 6508
* 5 938
* 112 6510
= 6511 1
* 5 127
* 17 6513
* 435 127
= 1 6515
* 435 1
* 17 435
* 112 6518
= 6517 6519
= 1 127
= 6346 590
imp 6522 89
all 6523
imp 6524 89
imp 6525 1461
= 2582 761
imp 6527 89
all 6528
imp 6529 89
= 2587 1035
imp 6380 2615
imp 6532 89
imp 6533 89
imp 6531 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6530 6548
imp 6549 89
imp 6526 6550
imp 6551 89
+ 1511 1
= 6553 794
imp 6554 89
all 6555
imp 6556 89
imp 6557 191
= 5090 894
imp 6559 89
all 6560
imp 6561 89
= 5095 1119
= 902 5213
imp 6564 89
all 6565
imp 6566 89
+ 5218 435
= 17 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
imp 6575 89
imp 5210 6576
imp 6577 89
imp 6578 89
imp 247 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 5131 1618
imp 6588 89
imp 6589 89
imp 6587 6590
imp 6591 89
imp 6592 89
imp 6563 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6562 6607
imp 6608 89
imp 6558 6609
imp 6610 89
imp 6611 3374
imp 6612 89
imp 6613 89
imp 2703 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
+ 1476 1
= 6623 894
imp 6624 89
all 6625
imp 6626 89
imp 6627 191
= 5197 1035
imp 6629 89
all 6630
imp 6631 89
= 5202 1148
= 902 5322
imp 6634 89
all 6635
imp 6636 89
+ 5327 435
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 89
imp 5319 6646
imp 6647 89
imp 6648 89
imp 247 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 5238 1618
imp 6658 89
imp 6659 89
imp 6657 6660
imp 6661 89
imp 6662 89
imp 6633 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6632 6677
imp 6678 89
imp 6628 6679
imp 6680 89
imp 6681 5163
imp 6682 89
imp 6683 89
imp 1184 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
= 5495 1513
imp 6693 89
all 6694
imp 6695 89
+ 1518 583
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 1510 6705
imp 6706 89
imp 6707 89
imp 247 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 6440 761
imp 6717 89
all 6718
imp 6719 89
imp 6720 191
= 3618 794
imp 6722 89
all 6723
imp 6724 89
= 3623 1156
imp 6474 3662
imp 6727 89
imp 6728 89
imp 6726 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6725 6743
imp 6744 89
imp 6721 6745
imp 6746 89
= 127 324
imp 6747 6748
imp 6716 6749
imp 6692 6750
+ 1157 1
= 6752 1035
imp 6753 89
all 6754
imp 6755 89
imp 6756 191
= 5305 1156
imp 6758 89
all 6759
imp 6760 89
= 5310 1111
v n20
= 169 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 286
all 6768
all 6769
s 3712
* 6771 5
s 6772
= 902 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 435
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
imp 6786 89
imp 6770 6787
imp 6788 89
imp 6789 89
imp 247 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 5347 1618
imp 6799 89
imp 6800 89
imp 6798 6801
imp 6802 89
imp 6803 89
imp 6762 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6761 6818
imp 6819 89
imp 6757 6820
imp 6821 89
imp 6822 5270
imp 6823 89
imp 6824 89
imp 2612 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6611 3373
imp 2703 6834
imp 6833 6835
all 6836
+ 1120 1
= 6838 1156
imp 6839 89
all 6840
imp 6841 89
imp 6842 191
+ 1156 1
= 6844 1119
imp 6845 89
all 6846
imp 6847 89
+ 1111 112
= 6849 3276
v n21
= 169 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 286
all 6856
all 6857
s 5312
* 6859 5
s 6860
= 902 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 435
= 17 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
imp 6874 89
imp 6858 6875
imp 6876 89
imp 6877 89
imp 247 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
= 633 6773
imp 6887 89
all 6888
imp 6889 89
+ 6778 127
= 17 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
imp 6898 89
imp 6770 6899
imp 6900 89
imp 6901 89
imp 247 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 1618
imp 6911 89
imp 6912 89
imp 6886 6913
imp 6914 89
imp 6915 89
imp 6850 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6848 6930
imp 6931 89
imp 6843 6932
imp 6933 89
imp 6934 2069
imp 6935 89
imp 6936 89
imp 3659 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6681 2130
imp 1184 6946
imp 6945 6947
all 6948
all 6949
+ 3632 1
= 6951 583
imp 6952 89
all 6953
imp 6954 89
imp 6955 191
= 1104 1148
imp 6957 89
all 6958
imp 6959 89
= 1109 3495
v n22
= 169 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 286
all 6967
all 6968
s 6763
* 6970 5
s 6971
= 902 6972
imp 6973 89
all 6974
imp 6975 89
* 1 6972
+ 6977 435
= 17 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6976 6983
imp 6984 89
imp 6985 89
imp 6969 6986
imp 6987 89
imp 6988 89
imp 247 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 2046
imp 6998 89
imp 6999 89
imp 6961 7000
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
imp 6960 7014
imp 7015 89
imp 6956 7016
imp 7017 89
imp 7018 2069
imp 7019 89
imp 7020 89
imp 1094 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
= 6752 127
imp 7030 89
all 7031
imp 7032 89
imp 7033 191
= 128 1156
imp 7035 89
all 7036
imp 7037 89
= 1467 1111
imp 6798 2108
imp 7040 89
imp 7041 89
imp 7039 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7038 7056
imp 7057 89
imp 7034 7058
imp 7059 89
imp 7060 2130
imp 2104 7061
imp 7029 7062
all 7063
all 7064
all 7065
spec 2137 590 3843
spec 7066 583 7067
spec 6950 112 7068
spec 6837 17 7069
spec 6751 5 7070
mp 6622 7071 3843
mp 1070 7072 3843
mp 6552 7073 3843
refl 112
law 7075
subst 6521 112 69 7074 7076
* 435 419
= 7078 1
* 17 127
* 5 7080
= 1 6519
= 6519 1
* 5 17
* 7084 127
* 17 112
* 7086 1
* 17 324
= 7087 7088
* 148 1
* 112 59
= 7090 7091
all 7092
spec 86 5 3843
spec 7093 17 7094
spec 7089 127 7095
* 69 127
* 419 435
* 1 435
= 7098 7099
* 1 112
= 324 7101
spec 66 17 3843
spec 7102 5 7103
refl 7097
law 7105
subst 7100 69 7084 7104 7106
= 1 7098
* 419 1
* 112 70
= 7109 7110
* 127 5
* 7112 1
* 127 59
= 7113 7114
all 7115
spec 86 17 3843
spec 7116 5 7117
spec 7111 127 7118
subst 7108 7097 6514 7119 7106
subst 7083 7097 7085 7107 7120
subst 7083 7085 7081 7096 7121
refl 6514
law 7123
subst 7082 6514 7081 7122 7124
* 127 7084
* 435 7086
= 7127 1
* 5 146
* 435 112
* 17 7130
= 7131 70
= 6517 7099
spec 66 127 3843
spec 7133 17 7134
refl 7129
law 7136
subst 7132 146 7080 7135 7137
* 6513 17
* 6518 1
* 17 6517
= 7140 7141
spec 7093 127 7094
spec 7142 17 7143
* 7112 17
* 435 17
* 7146 112
= 7147 7101
spec 7133 5 7134
refl 7145
law 7150
subst 7148 7112 6513 7149 7151
= 1 7147
* 7146 1
* 435 70
= 7154 7155
* 583 5
* 7157 1
* 583 59
= 7158 7159
all 7160
spec 86 127 3843
spec 7161 5 7162
spec 7156 17 7163
subst 7153 7145 7126 7164 7151
subst 7128 7145 7139 7152 7165
subst 7128 7139 7129 7144 7166
subst 7128 7129 7081 7138 7167
= 7078 6517
* 127 69
refl 7170
law 7171
subst 7169 69 7084 7104 7172
subst 7079 7126 7081 7168 7173
subst 7079 7081 6514 7125 7174
subst 6520 69 112 7077 7175
refl 5492
law 7177
subst 6516 5492 6514 7176 7178
= 6511 324
+ 583 127
= 7181 590
imp 6530 7182
= 3618 590
imp 7184 89
all 7185
imp 7186 89
imp 7187 1102
imp 7188 89
imp 7183 7189
imp 7190 89
= 6346 938
imp 7192 89
all 7193
imp 7194 89
imp 7195 191
= 1097 761
imp 7197 89
all 7198
imp 7199 89
+ 1511 112
= 7201 1035
= 169 5104
imp 7203 89
all 7204
imp 7205 89
imp 7206 286
all 7207
all 7208
s 1120
* 7210 5
s 7211
= 633 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 127
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 7209 7226
imp 7227 89
imp 7228 89
imp 247 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 1618
imp 7238 89
imp 7239 89
imp 6380 7240
imp 7241 89
imp 7242 89
imp 7202 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7200 7257
imp 7258 89
imp 7196 7259
imp 7260 89
imp 6720 2170
imp 6474 4977
imp 7263 89
imp 7264 89
imp 6726 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 6725 7279
imp 7280 89
imp 7262 7281
imp 7282 89
= 6440 903
imp 7284 89
all 7285
imp 7286 89
imp 7287 1461
= 6346 794
imp 7289 89
all 7290
imp 7291 89
+ 1476 112
= 7293 1156
= 169 5211
imp 7295 89
all 7296
imp 7297 89
imp 7298 286
all 7299
all 7300
s 3632
* 7302 5
s 7303
= 633 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 127
= 17 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
imp 7317 89
imp 7301 7318
imp 7319 89
imp 7320 89
imp 247 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 1544
imp 7330 89
imp 7331 89
imp 6474 7332
imp 7333 89
imp 7334 89
imp 7294 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7292 7349
imp 7350 89
imp 7288 7351
imp 7352 89
imp 6725 6527
= 5090 761
imp 7355 89
all 7356
imp 7357 89
imp 7358 191
imp 7359 89
imp 7354 7360
imp 7361 89
= 6510 70
imp 7362 7363
imp 7353 7364
imp 7283 7365
imp 6557 2956
imp 5131 5590
imp 7368 89
imp 7369 89
imp 6587 7370
imp 7371 89
imp 7372 89
imp 6563 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 6562 7387
imp 7388 89
imp 7367 7389
imp 7390 89
= 6553 1043
imp 7392 89
all 7393
imp 7394 89
imp 7395 1461
= 6440 894
imp 7397 89
all 7398
imp 7399 89
+ 1157 112
= 7401 1119
= 169 5320
imp 7403 89
all 7404
imp 7405 89
imp 7406 286
all 7407
all 7408
s 5104
* 7410 5
s 7411
= 633 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 127
= 17 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
imp 7425 89
imp 7409 7426
imp 7427 89
imp 7428 89
imp 247 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 1544
imp 7438 89
imp 7439 89
imp 6587 7440
imp 7441 89
imp 7442 89
imp 7402 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7400 7457
imp 7458 89
imp 7396 7459
imp 7460 89
imp 6562 6722
= 5197 794
imp 7463 89
all 7464
imp 7465 89
imp 7466 191
imp 7467 89
imp 7462 7468
imp 7469 89
* 5 903
= 7471 324
imp 7470 7472
imp 7461 7473
imp 7391 7474
all 7475
imp 6627 2170
imp 5238 2177
imp 7478 89
imp 7479 89
imp 6657 7480
imp 7481 89
imp 7482 89
imp 6633 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 6632 7497
imp 7498 89
imp 7477 7499
imp 7500 89
= 6623 1511
imp 7502 89
all 7503
imp 7504 89
imp 7505 1461
= 6553 1035
imp 7507 89
all 7508
imp 7509 89
+ 1120 112
= 7511 1148
= 169 6771
imp 7513 89
all 7514
imp 7515 89
imp 7516 286
all 7517
all 7518
s 5211
* 7520 5
s 7521
= 633 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 127
= 17 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
imp 7535 89
imp 7519 7536
imp 7537 89
imp 7538 89
imp 247 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 1544
imp 7548 89
imp 7549 89
imp 6657 7550
imp 7551 89
imp 7552 89
imp 7512 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7510 7567
imp 7568 89
imp 7506 7569
imp 7570 89
imp 6632 6559
= 5305 894
imp 7573 89
all 7574
imp 7575 89
imp 7576 191
imp 7577 89
imp 7572 7578
imp 7579 89
* 5 1043
= 7581 70
imp 7580 7582
imp 7571 7583
imp 7501 7584
all 7585
all 7586
imp 7033 2170
imp 6798 2180
imp 7589 89
imp 7590 89
imp 7039 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7038 7605
imp 7606 89
imp 7588 7607
imp 7608 89
= 6752 632
imp 7610 89
all 7611
imp 7612 89
imp 7613 1461
= 633 1156
imp 7615 89
all 7616
imp 7617 89
= 1578 1111
imp 6798 2205
imp 7620 89
imp 7621 89
imp 7619 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7618 7636
imp 7637 89
imp 7614 7638
imp 7639 89
= 113 1035
imp 7038 7641
= 6844 127
imp 7643 89
all 7644
imp 7645 89
imp 7646 191
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 2238
imp 7640 7651
imp 7609 7652
all 7653
all 7654
all 7655
spec 2245 590 3843
spec 7656 583 7657
spec 7587 5 7658
spec 7476 1 7659
spec 7366 127 7660
mp 6552 7661 3843
= 6440 5
imp 7663 89
all 7664
imp 7665 89
imp 7666 1461
= 8 794
imp 7668 89
all 7669
imp 7670 89
= 892 1156
imp 965 1544
imp 7673 89
imp 7674 89
imp 6474 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7671 7692
imp 7693 89
imp 7667 7694
imp 7695 89
= 2968 1
+ 51 583
= 1 938
= 938 1
+ 1 590
= 2582 7701
spec 15 583 3843
spec 7702 51 7703
= 1 2968
+ 583 0
s 7706
+ 590 0
s 7708
= 7709 193
add0 583
law 7711
refl 7707
law 7713
subst 7710 7706 583 7712 7714
addS 583 0
law 7716
subst 7697 7707 844 7715 7717
refl 2284
law 7719
subst 7705 2284 844 7718 7720
subst 7700 2284 7698 7704 7721
refl 844
law 7723
subst 7699 844 7698 7722 7724
subst 7697 7698 844 7725 7704
subst 7696 2284 844 7726 3843
mp 7261 7662 7727
mp 7191 7728 3843
refl 6509
law 7730
subst 7180 6508 6513 7729 7731
subst 6512 6514 5492 7179 7732
* 1 17
* 17 583
* 1 7735
+ 7734 7736
= 1 6511
* 1 583
+ 1 7739
* 17 7740
* 5 590
+ 5 7742
* 112 7743
= 7744 1
* 17 7739
+ 70 7746
* 112 7742
+ 148 7748
= 7749 1
+ 7734 7746
* 5 112
+ 7752 7748
+ 7752 1
= 7753 7754
= 7748 1
* 7734 583
* 7752 1
* 5 324
= 7758 7759
spec 86 1 3843
spec 85 17 7761
spec 7760 583 7762
* 70 583
* 148 590
* 1 590
= 7765 7766
spec 7102 1 7103
refl 7764
law 7769
subst 7767 70 7734 7768 7770
= 1 7765
spec 7116 1 7117
spec 7092 583 7773
subst 7772 7764 7746 7774 7770
subst 7756 7764 7757 7771 7775
subst 7756 7757 7736 7763 7776
refl 7751
law 7778
subst 7755 7746 7736 7777 7779
+ 1 7748
= 7749 7781
refl 7747
law 7783
subst 7782 70 7734 7768 7784
subst 7750 7751 7737 7780 7785
* 112 8
+ 148 324
= 7787 7788
* 127 8
+ 7112 3221
= 7790 7791
all 7792
spec 74 17 3843
spec 7793 1 7794
spec 7789 7739 7795
subst 7745 7747 7737 7786 7796
= 6510 1
* 1 7698
+ 51 590
* 5 7800
= 7801 1
+ 52 7739
* 5 51
+ 7804 7742
+ 1 7742
= 7805 7806
spec 53 1 3843
refl 7803
law 7809
subst 7807 52 1 7808 7810
* 5 302
+ 7804 59
= 7812 7813
spec 74 1 3843
spec 73 51 7815
spec 7814 583 7816
subst 7802 7803 7740 7811 7817
= 6510 59
refl 6508
law 7820
subst 7819 844 7698 7722 7821
subst 7798 7799 7740 7818 7822
subst 7180 6508 7740 7823 7731
subst 6512 7741 7737 7797 7824
subst 7738 6509 7737 7825 7731
+ 17 7735
* 7827 1
* 112 590
+ 112 7829
* 7830 5
= 7831 1
* 7735 1
+ 70 7833
* 7829 5
+ 148 7835
= 7836 1
+ 7734 7833
+ 7752 7835
= 7839 7754
= 7835 1
* 583 1
* 17 7842
* 590 5
* 112 7844
= 7845 324
* 590 1
= 7847 7766
spec 66 583 3843
spec 7848 1 7849
refl 7843
law 7851
subst 7846 7842 7739 7850 7852
* 7829 1
* 112 7847
= 7854 7855
spec 7116 583 7117
spec 7856 1 7857
subst 7841 7843 7746 7853 7858
subst 7841 7746 7736 7777 7859
refl 7838
law 7861
subst 7840 7833 7736 7860 7862
+ 1 7835
= 7836 7864
refl 7834
law 7866
subst 7865 70 7734 7768 7867
subst 7837 7838 7737 7863 7868
* 7830 1
+ 324 7854
= 7870 7871
* 3386 1
+ 3221 59
= 7873 7874
all 7875
spec 80 17 3843
spec 7876 7735 7877
spec 7872 1 7878
subst 7832 7834 7737 7869 7879
= 6506 64
= 6505 1
* 7698 17
* 7800 112
= 7884 1
* 51 17
* 583 17
+ 7886 7887
* 51 112
* 590 112
+ 7889 7890
= 7891 1
+ 17 7887
+ 112 7890
= 7894 113
spec 7848 17 7849
refl 7893
law 7897
subst 7895 7887 7735 7896 7898
+ 1 7890
= 7891 7900
spec 56 17 3843
refl 7888
law 7903
subst 7901 7886 17 7902 7904
subst 7892 7893 7827 7899 7905
* 7800 1
+ 55 7847
= 7907 7908
* 4689 1
+ 55 59
= 7910 7911
all 7912
spec 80 51 3843
spec 7913 583 7914
spec 7909 17 7915
subst 7885 7888 7827 7906 7916
= 6505 7101
refl 6503
law 7919
subst 7918 844 7698 7722 7920
subst 7882 7883 7827 7917 7921
refl 6504
law 7923
subst 7881 6503 7827 7922 7924
subst 6507 7828 7737 7880 7925
subst 6507 7737 6509 7826 7926
subst 6507 6509 5492 7733 7927
* 1043 435
s 7929
+ 7930 1
= 7931 3235
imp 7932 89
all 7933
imp 7934 89
+ 3240 7929
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7943 89
imp 3232 7944
imp 7945 89
imp 7946 89
imp 247 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
= 6553 2295
imp 7956 89
all 7957
imp 7958 89
imp 7959 191
+ 2295 1
= 7961 894
imp 7962 89
all 7963
imp 7964 89
+ 2306 112
= 7966 1119
+ 3495 51
= 169 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 286
all 7973
all 7974
s 3313
* 7976 5
s 7977
= 633 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 127
= 17 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
imp 7991 89
imp 7975 7992
imp 7993 89
imp 7994 89
imp 247 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 1618
imp 8004 89
imp 8005 89
imp 6587 8006
imp 8007 89
imp 8008 89
imp 7967 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 7965 8023
imp 8024 89
imp 7960 8025
imp 8026 89
imp 8027 5270
imp 8028 89
imp 8029 89
imp 3046 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
= 6623 2247
imp 8039 89
all 8040
imp 8041 89
imp 8042 191
+ 2247 1
= 8044 1035
imp 8045 89
all 8046
imp 8047 89
+ 3010 112
= 8049 1148
+ 3712 51
= 169 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 286
all 8056
all 8057
s 3532
* 8059 5
s 8060
= 633 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 127
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
imp 8074 89
imp 8058 8075
imp 8076 89
imp 8077 89
imp 247 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 1618
imp 8087 89
imp 8088 89
imp 6657 8089
imp 8090 89
imp 8091 89
imp 8050 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8048 8106
imp 8107 89
imp 8043 8108
imp 8109 89
= 761 59
imp 8111 89
imp 8110 8112
imp 8113 89
imp 8114 89
imp 2334 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
* 1511 583
s 8124
+ 8125 1
= 8126 3455
imp 8127 89
all 8128
imp 8129 89
+ 3460 8124
= 17 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 8138 89
imp 3452 8139
imp 8140 89
imp 8141 89
imp 247 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
= 6440 2255
imp 8151 89
all 8152
imp 8153 89
imp 8154 191
= 3488 794
imp 8156 89
all 8157
imp 8158 89
= 3493 1156
imp 6474 3570
imp 8161 89
imp 8162 89
imp 8160 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8159 8177
imp 8178 89
imp 8155 8179
imp 8180 89
* 6505 1
= 583 8182
imp 8181 8183
imp 8150 8184
imp 8123 8185
= 6752 3018
imp 8187 89
all 8188
imp 8189 89
imp 8190 191
+ 3018 1
= 8192 1156
imp 8193 89
all 8194
imp 8195 89
+ 2298 112
= 8197 1111
+ 5312 51
= 169 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 286
all 8204
all 8205
s 7968
* 8207 5
s 8208
= 633 8209
imp 8210 89
all 8211
imp 8212 89
* 1 8209
+ 8214 127
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8213 8220
imp 8221 89
imp 8222 89
imp 8206 8223
imp 8224 89
imp 8225 89
imp 247 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 1618
imp 8235 89
imp 8236 89
imp 6798 8237
imp 8238 89
imp 8239 89
imp 8198 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8196 8254
imp 8255 89
imp 8191 8256
imp 8257 89
= 794 59
imp 8259 89
imp 8258 8260
imp 8261 89
imp 8262 89
imp 3348 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8027 5269
imp 3046 8272
imp 8271 8273
all 8274
= 6838 2306
imp 8276 89
all 8277
imp 8278 89
imp 8279 191
+ 2306 1
= 8281 1119
imp 8282 89
all 8283
imp 8284 89
+ 3313 112
= 8286 3276
+ 6763 51
= 169 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 286
all 8293
all 8294
s 8051
* 8296 5
s 8297
= 633 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 127
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
imp 8311 89
imp 8295 8312
imp 8313 89
imp 8314 89
imp 247 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 1618
imp 8324 89
imp 8325 89
imp 6886 8326
imp 8327 89
imp 8328 89
imp 8287 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8285 8343
imp 8344 89
imp 8280 8345
imp 8346 89
imp 8347 2069
imp 8348 89
imp 8349 89
imp 3567 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8110 2130
imp 2334 8359
imp 8358 8360
all 8361
all 8362
spec 7066 2284 7067
spec 8363 435 8364
spec 8275 6503 8365
spec 8186 1 8366
mp 8038 8367 3843
imp 582 286
all 8369
all 8370
s 2161
= 8126 8372
imp 8373 89
all 8374
imp 8375 89
* 1 8372
+ 8377 8124
= 17 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8376 8383
imp 8384 89
imp 8385 89
imp 8371 8386
imp 8387 89
imp 8388 89
imp 247 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
subst 7705 2284 7698 7704 7720
subst 7700 7698 2284 8398 7722
* 1511 112
s 8400
+ 8401 1
= 8402 1589
imp 8403 89
all 8404
imp 8405 89
+ 1594 8400
= 17 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8406 8412
imp 8413 89
imp 8414 89
imp 1586 8415
imp 8416 89
imp 8417 89
imp 247 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 5570 8426
spec 884 583 3843
spec 8427 17 8428
mp 1070 8429 3843
subst 8397 844 2284 8399 8430
mp 7955 8368 8431
mp 6437 8432 3843
subst 6502 6504 5492 7928 8433
mp 6501 3843 8434
intro 8435
gen 8436
mp 6439 6500 8437
intro 8438
dne 8439
mp 5490 3843 8440
intro 8441
gen 8442
mp 6345 6406 8443
intro 8444
dne 8445
mp 5489 3843 8446
intro 8447
gen 8448
mp 6342 6343 8449
intro 8450
dne 8451
intro 8452
intro 8453
intro 8454
gen 8455
gen 8456
gen 8457
gen 8458
gen 8459
mp 2395 6316 8460
intro 8461
imp 1460 89
* 17 369
+ 2237 8464
+ 70 8464
= 8465 8466
* 17 632
+ 8468 1
+ 148 1
= 8469 8470
= 8468 148
imp 8471 8472
* 112 634
+ 8474 1
= 8475 8
= 8474 5
imp 8476 8477
all 8478
spec 40 2237 3843
spec 8479 70 8480
spec 8473 8464 8481
* 112 632
+ 8468 8483
= 8484 1
* 18 369
* 2410 632
= 8487 1
* 632 17
* 193 112
+ 148 8483
= 8490 8491
= 1 435
= 1 3386
mp 2227 3843 3843
intro 8495
intro 8496
mp 2235 3843 8497
intro 8498
dne 8499
= 5495 5
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
= 8 583
imp 8506 89
all 8507
imp 8508 89
imp 8505 8509
spec 1316 127 3843
spec 8510 112 8511
mp 8463 8512 3843
mp 1466 8500 8513
refl 113
law 8515
subst 8494 113 127 8514 8516
refl 127
law 8518
subst 8493 127 113 8517 8519
s 3386
* 8521 112
= 8522 1
+ 17 7086
+ 7734 8524
= 1 8491
= 8491 1
+ 7734 8464
+ 7752 8483
= 8529 7754
= 8483 1
* 17 4273
* 112 4684
= 8533 1
* 17 51
+ 8535 7086
* 112 51
* 112 127
+ 8537 8538
+ 1 8538
= 8539 8540
spec 53 17 3843
refl 8536
law 8543
subst 8541 8535 17 8542 8544
* 112 302
+ 8537 324
= 8546 8547
spec 7793 51 7794
spec 8548 112 8549
subst 8534 8536 8524 8545 8550
= 8483 324
refl 8464
law 8553
subst 8552 369 4273 4719 8554
subst 8531 8532 8524 8551 8555
refl 8528
law 8557
subst 8530 8464 8524 8556 8558
+ 1 8483
= 8491 8560
refl 8466
law 8562
subst 8561 70 7734 7768 8563
subst 8527 8528 8525 8559 8564
subst 8526 8466 8525 8565 8563
+ 51 4296
* 8567 17
+ 5 127
+ 51 8569
* 8570 112
= 8571 1
+ 7734 7086
+ 17 8573
+ 112 7754
+ 7752 113
= 8575 8576
+ 127 8
+ 5 128
= 8578 8579
all 8580
spec 34 17 3843
spec 8581 7734 8582
spec 8577 7086 8583
* 4296 17
+ 7886 8585
* 8569 112
+ 7889 8587
= 8588 1
+ 17 8585
+ 112 8587
= 8591 113
= 8587 1
+ 7734 419
+ 7752 5492
= 8595 7754
* 1 127
= 3221 8597
spec 66 112 3843
spec 8598 17 8599
refl 8594
law 8601
subst 8596 419 7086 8600 8602
* 8569 1
+ 59 3221
= 8604 8605
spec 80 1 3843
spec 79 112 8607
spec 8606 17 8608
subst 8593 8594 8573 8603 8609
refl 8590
law 8611
subst 8592 8585 8573 8610 8612
+ 1 8587
= 8588 8614
refl 8586
law 8616
subst 8615 7886 17 7902 8617
subst 8589 8590 8574 8613 8618
* 8570 1
+ 55 8604
= 8620 8621
spec 7913 4296 7914
spec 8622 17 8623
subst 8572 8586 8574 8619 8624
subst 8572 8574 8525 8584 8625
= 8522 7101
s 113
= 8521 1
+ 4296 51
+ 8569 51
= 8631 1
+ 1 4273
+ 5 302
= 8634 4691
spec 34 1 3843
spec 33 51 8636
spec 8635 112 8637
+ 1 3849
+ 5 4004
= 8640 8
refl 8639
law 8642
subst 8641 3849 4273 4700 8643
+ 8569 1
= 8645 8579
spec 23 1 3843
spec 22 112 8647
spec 8646 51 8648
subst 8632 8639 8633 8644 8649
subst 8632 8633 8567 8638 8650
s 4296
= 1 8631
+ 4296 0
s 8654
+ 8569 0
s 8656
= 8657 193
add0 4296
law 8659
refl 8655
law 8661
subst 8658 8654 4296 8660 8662
addS 4296 0
law 8664
subst 8632 8655 8652 8663 8665
refl 8630
law 8667
subst 8653 8630 8652 8666 8668
= 8521 193
spec 4278 1 4279
refl 8628
law 8672
subst 8670 113 4296 8671 8673
subst 8629 8652 8630 8669 8674
subst 8629 8630 8567 8651 8675
* 8628 17
refl 8677
law 8678
subst 8627 8628 8567 8676 8679
subst 8523 8568 8525 8626 8680
subst 8523 8525 8466 8566 8681
subst 8492 113 127 8520 8682
* 634 112
= 1 8684
= 18 0
imp 1648 8686
* 59 2654
= 8688 17
imp 8689 89
imp 999 8690
imp 8691 89
imp 8692 89
imp 1614 8693
imp 8694 89
imp 8695 89
imp 1685 8696
imp 8697 89
imp 8698 89
imp 1650 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 638 8713
imp 8714 89
imp 8687 8715
imp 8716 89
= 5495 435
imp 8718 89
all 8719
imp 8720 89
imp 8721 2956
= 2228 583
imp 8723 89
all 8724
imp 8725 89
= 2678 794
= 902 1159
imp 8728 89
all 8729
imp 8730 89
+ 1164 435
= 17 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8731 8737
imp 8738 89
imp 8739 89
imp 1155 8740
imp 8741 89
imp 8742 89
imp 247 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 5761
imp 8752 89
imp 8753 89
imp 8727 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8726 8768
imp 8769 89
imp 8722 8770
imp 8771 89
s 844
+ 8773 1
= 8774 634
imp 8775 89
all 8776
imp 8777 89
imp 8778 191
= 902 844
imp 8780 89
all 8781
imp 8782 89
+ 903 112
= 8784 1043
= 169 3632
imp 8786 89
all 8787
imp 8788 89
imp 8789 286
all 8790
all 8791
s 1157
* 8793 5
s 8794
= 902 8795
imp 8796 89
all 8797
imp 8798 89
* 1 8795
+ 8800 435
= 17 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8799 8806
imp 8807 89
imp 8808 89
imp 8792 8809
imp 8810 89
imp 8811 89
imp 247 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
= 633 1660
imp 8821 89
all 8822
imp 8823 89
+ 1665 127
= 17 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
imp 8832 89
imp 1657 8833
imp 8834 89
imp 8835 89
imp 247 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 1618
imp 8845 89
imp 8846 89
imp 8820 8847
imp 8848 89
imp 8849 89
imp 8785 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8783 8864
imp 8865 89
imp 8779 8866
imp 8867 89
* 1 632
= 8684 8869
imp 8868 8870
imp 8772 8871
imp 1101 1461
imp 1147 2767
imp 8874 89
imp 8875 89
imp 1110 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 1108 8890
imp 8891 89
imp 8873 8892
imp 8893 89
s 938
+ 8895 1
= 8896 844
imp 8897 89
all 8898
imp 8899 89
imp 8900 191
= 5495 938
imp 8902 89
all 8903
imp 8904 89
+ 1043 112
= 8906 1511
= 902 7212
imp 8908 89
all 8909
imp 8910 89
+ 7217 435
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
imp 8919 89
imp 7209 8920
imp 8921 89
imp 8922 89
imp 247 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 633 8795
imp 8932 89
all 8933
imp 8934 89
+ 8800 127
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 8792 8944
imp 8945 89
imp 8946 89
imp 247 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 1618
imp 8956 89
imp 8957 89
imp 8931 8958
imp 8959 89
imp 8960 89
imp 8907 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8905 8975
imp 8976 89
imp 8901 8977
imp 8978 89
* 1 634
= 973 8980
imp 8979 8981
imp 8894 8982
all 8983
= 6346 112
imp 8985 89
all 8986
imp 8987 89
imp 8988 1461
= 113 761
imp 8990 89
all 8991
imp 8992 89
= 1771 1035
imp 6380 1823
imp 8995 89
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 8993 9011
imp 9012 89
imp 8989 9013
imp 9014 89
s 903
+ 9016 1
= 9017 369
imp 9018 89
all 9019
imp 9020 89
imp 9021 191
= 736 903
imp 9023 89
all 9024
imp 9025 89
= 1912 1476
= 902 7304
imp 9028 89
all 9029
imp 9030 89
+ 7309 435
= 17 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9031 9037
imp 9038 89
imp 9039 89
imp 7301 9040
imp 9041 89
imp 9042 89
imp 247 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 1951
imp 9052 89
imp 9053 89
imp 9027 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9026 9068
imp 9069 89
imp 9022 9070
imp 9071 89
= 939 2162
imp 9072 9073
imp 9015 9074
all 9075
all 9076
spec 2168 127 3843
spec 9077 112 9078
spec 8984 17 9079
spec 8872 18 9080
mp 2201 9081 3843
= 5495 634
imp 9083 89
all 9084
imp 9085 89
imp 9086 191
= 902 583
imp 9088 89
all 9089
imp 9090 89
= 8784 794
imp 8751 8847
imp 9093 89
imp 9094 89
imp 9092 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9091 9109
imp 9110 89
imp 9087 9111
imp 9112 89
= 113 0
imp 8778 9114
+ 590 127
* 59 9116
= 9117 17
imp 9118 89
imp 999 9119
imp 9120 89
imp 9121 89
imp 8844 9122
imp 9123 89
imp 9124 89
imp 8820 9125
imp 9126 89
imp 9127 89
imp 8785 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 8783 9142
imp 9143 89
imp 9115 9144
imp 9145 89
imp 9113 9146
imp 8772 9147
= 1097 844
imp 9149 89
all 9150
imp 9151 89
imp 9152 191
= 5495 590
imp 9154 89
all 9155
imp 9156 89
= 8906 894
imp 1147 8958
imp 9159 89
imp 9160 89
imp 9158 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9157 9175
imp 9176 89
imp 9153 9177
imp 9178 89
imp 8900 216
imp 8955 1692
imp 9181 89
imp 9182 89
imp 8931 9183
imp 9184 89
imp 9185 89
imp 8907 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 8905 9200
imp 9201 89
imp 9180 9202
imp 9203 89
imp 9179 9204
imp 8894 9205
all 9206
= 6346 369
imp 9208 89
all 9209
imp 9210 89
imp 9211 191
= 736 761
imp 9213 89
all 9214
imp 9215 89
= 1912 1035
imp 6380 1951
imp 9218 89
imp 9219 89
imp 9217 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9216 9234
imp 9235 89
imp 9212 9236
imp 9237 89
imp 9021 216
imp 9051 2010
imp 9240 89
imp 9241 89
imp 9027 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9026 9256
imp 9257 89
imp 9239 9258
imp 9259 89
imp 9238 9260
imp 9015 9261
all 9262
all 9263
spec 2036 127 3843
spec 9264 112 9265
spec 9207 17 9266
spec 9148 5 9267
mp 2201 9268 3843
mp 2226 9269 3843
mp 8717 9082 9270
refl 8489
law 9272
subst 8685 8489 8486 9271 9273
subst 8488 8489 8466 8683 9274
+ 7752 8524
+ 5 9276
= 1 8487
+ 5 17
* 9279 4273
* 2949 4684
= 9281 1
+ 5 7752
+ 9283 8524
+ 17 7080
+ 9285 1
+ 7080 1
+ 17 9287
= 9286 9288
+ 112 8
= 159 9290
all 9291
spec 23 5 3843
spec 9292 7752 9293
spec 9289 8524 9294
* 5 4273
+ 9296 8532
* 17 4684
+ 9298 8533
= 9299 1
+ 9283 8532
+ 9285 8533
= 9302 9286
refl 9301
law 9304
subst 9303 8532 8524 8551 9305
+ 1 8533
= 9299 9307
= 9298 1
+ 7804 7752
+ 8535 7080
+ 1 7080
= 9311 9312
spec 53 5 3843
refl 9310
law 9315
subst 9313 7804 5 9314 9316
* 17 302
+ 8535 70
= 9318 9319
all 7789
spec 74 5 3843
spec 9321 51 9322
spec 9320 112 9323
subst 9309 9310 9283 9317 9324
refl 9297
law 9326
subst 9308 9296 9283 9325 9327
subst 9300 9301 9284 9306 9328
* 2949 1
+ 70 324
= 9330 9331
* 135 1
+ 324 59
= 9333 9334
all 9335
spec 80 5 3843
spec 9336 17 9337
spec 9332 4273 9338
subst 9282 9297 9284 9329 9339
subst 9282 9284 9277 9295 9340
* 9279 369
* 2949 632
= 9343 9330
refl 9342
law 9345
subst 9344 369 4273 4719 9346
= 8487 8869
spec 4297 5 4298
refl 8486
law 9350
subst 9348 18 9279 9349 9351
subst 8488 9342 9280 9347 9352
subst 8488 9280 9277 9341 9353
subst 9278 8486 9277 9354 9351
+ 9283 8464
+ 9285 8483
= 9357 9286
refl 9356
law 9359
subst 9358 8464 8524 8556 9360
= 8484 8560
= 8468 1
= 8468 70
refl 2237
law 9365
subst 9364 369 4273 4719 9366
subst 9363 9296 9283 9325 9367
refl 8465
law 9369
subst 9362 2237 9283 9368 9370
subst 8485 9356 9284 9361 9371
subst 8485 9284 9277 9295 9372
subst 8485 9277 8486 9355 9373
subst 8485 8486 8466 9275 9374
mp 8467 8482 9375
mp 2238 3843 9376
intro 9377
= 8468 64
= 1 112
imp 8721 191
imp 8751 2820
imp 9382 89
imp 9383 89
imp 8727 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 8726 9398
imp 9399 89
imp 9381 9400
imp 9401 89
imp 9402 191
imp 8721 9403
= 1097 17
imp 9405 89
all 9406
imp 9407 89
imp 9408 191
= 25 590
imp 9410 89
all 9411
imp 9412 89
= 1033 894
imp 1147 1735
imp 9415 89
imp 9416 89
imp 9414 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9413 9431
imp 9432 89
imp 9409 9433
imp 9434 89
imp 9435 191
imp 9408 9436
all 9437
spec 1760 127 3843
spec 9438 112 9439
spec 9404 17 9440
mp 1460 9441 3843
mp 2201 9442 3843
refl 17
law 9444
subst 9380 17 0 9443 9445
* 0 5
= 8869 9447
imp 9113 191
imp 9086 9449
spec 9438 369 9439
spec 9450 5 9451
= 128 632
imp 9453 89
all 9454
imp 9455 89
imp 2677 8504
imp 8721 9457
= 1097 5
imp 9459 89
all 9460
imp 9461 89
imp 108 9462
imp 9408 9463
all 9464
spec 125 632 3843
spec 9465 112 9466
spec 9458 369 9467
mp 1460 9468 3843
spec 102 112 3843
mp 9456 9469 9470
mp 1572 9452 9471
mp 2226 9472 3843
subst 5494 5 0 9473 5580
* 0 632
= 9475 1
= 1 9447
spec 49 1 3843
refl 48
law 9479
subst 9477 48 0 9478 9480
* 0 4273
spec 49 4273 3843
= 9475 48
* 0 369
refl 9485
law 9486
subst 9484 369 4273 4719 9487
subst 9476 9482 0 9483 9488
subst 9476 0 48 9481 9489
subst 9448 0 5 9474 9490
subst 9379 0 17 9446 9491
mp 2238 3843 9492
intro 9493
mp 8463 9378 9494
intro 9495
dne 9496
intro 9497
intro 9498
intro 9499
gen 9500
gen 9501
gen 9502
gen 9503
gen 9504
mp 2246 8462 9505
intro 9506
imp 1765 89
= 902 5
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9513 6108
spec 1316 112 3843
spec 9514 17 9515
mp 9508 9516 3843
= 8489 2237
= 736 905
imp 9519 89
all 9520
imp 9521 89
+ 910 112
= 17 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
imp 9530 89
imp 901 9531
imp 9532 89
imp 9533 89
imp 247 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
spec 888 127 3843
= 8684 8468
* 844 127
= 9547 8474
* 938 435
* 127 844
= 9549 9550
= 69 193
imp 9552 89
all 9553
= 59 0
imp 9555 89
spec 198 59 3843
= 0 59
= 0 1
imp 9559 89
imp 315 9560
spec 189 0 3843
spec 9561 59 9562
= 302 148
imp 9564 89
all 9565
imp 9566 89
imp 315 9567
imp 564 9568
spec 322 5 3843
spec 9569 1 9570
imp 5570 315
spec 1726 583 3843
spec 9572 5 9573
mp 1820 9574 3843
mp 311 9571 9575
imp 6340 315
spec 1726 112 3843
spec 9577 1 9578
mp 999 9579 3843
mp 315 9576 9580
mp 319 9563 9581
= 1 69
refl 59
law 9584
subst 9583 59 0 3843 9585
mp 9558 9582 9586
intro 9587
mp 9556 9557 9588
* 903 583
* 435 938
= 9590 9591
* 9590 193
* 9591 193
= 9593 9594
* 1043 590
* 9596 193
* 583 903
* 9598 193
= 9597 9599
= 9596 9598
imp 9600 9601
* 1511 761
* 9603 193
= 9604 221
= 9603 5
imp 9605 9606
all 9607
spec 229 9590 3843
spec 9608 9591 9609
spec 9602 1 9610
* 9596 1
* 9598 1
= 9612 9613
* 9596 419
= 9615 1
* 69 583
* 903 9617
* 9591 69
* 419 590
* 1043 9620
= 9621 1
* 903 112
* 1043 127
= 9624 1
* 938 17
* 9626 5
* 9627 435
* 9623 17
* 9629 583
= 9630 1
* 5 6518
* 435 590
* 17 9633
* 5 9634
+ 9632 9635
* 9598 419
= 1 9637
= 9637 1
+ 435 9633
* 9640 7084
* 583 761
+ 583 9642
* 9643 7086
= 9644 1
* 435 7084
* 9633 7084
+ 9646 9647
* 583 7086
* 9642 7086
+ 9649 9650
= 9651 1
+ 9632 9647
* 112 583
* 17 9654
+ 9655 9650
+ 9655 1
= 9656 9657
= 9650 1
* 17 590
* 5 9660
* 435 9661
* 112 761
* 17 9663
* 583 9664
= 9665 1
* 435 9660
* 5 9667
* 583 9663
* 17 9669
= 9670 70
= 9669 1
* 6518 590
* 9654 1
* 112 7842
= 9674 9675
spec 7116 435 7117
spec 9676 590 9677
* 7146 590
* 583 112
* 9680 761
* 1 761
= 9681 9682
= 7842 7739
spec 66 435 3843
spec 9684 17 9685
refl 9679
law 9687
subst 9683 7146 6518 9686 9688
= 1 9681
* 9680 1
* 583 324
= 9691 9692
* 7844 1
* 590 59
= 9694 9695
all 9696
spec 86 435 3843
spec 9697 17 9698
spec 9693 590 9699
subst 9690 9679 9667 9700 9688
subst 9672 9679 9673 9689 9701
subst 9672 9673 9634 9678 9702
refl 9668
law 9704
subst 9671 9667 9634 9703 9705
* 5 435
* 9707 9660
= 7833 7843
spec 7093 435 7094
spec 9709 9660 9710
* 435 5
* 9712 9660
* 7887 9663
* 1 9663
= 9714 9715
spec 9684 5 9685
refl 9713
law 9718
subst 9716 9712 9707 9717 9719
= 1 9714
* 7887 1
* 583 70
= 9722 9723
spec 9697 5 9698
spec 9724 9660 9725
subst 9721 9713 9662 9726 9719
subst 9666 9713 9708 9720 9727
subst 9666 9708 9668 9711 9728
subst 9666 9668 9635 9706 9729
* 590 7084
* 435 9731
* 761 7086
* 583 9733
= 9734 7842
= 9733 1
* 590 17
* 5 9737
* 761 112
* 17 9739
= 9740 70
* 761 1
= 9742 9682
spec 66 590 3843
spec 9743 17 9744
refl 9738
law 9746
subst 9741 9737 9660 9745 9747
* 7742 17
* 17 761
* 9750 1
* 17 9742
= 9751 9752
spec 7093 590 7094
spec 9753 17 9754
* 7844 17
* 761 17
* 9757 112
= 9758 7101
spec 9743 5 9744
refl 9756
law 9761
subst 9759 7844 7742 9760 9762
= 1 9758
* 9757 1
* 761 70
= 9765 9766
* 794 5
* 9768 1
* 794 59
= 9769 9770
all 9771
spec 86 590 3843
spec 9772 5 9773
spec 9767 17 9774
subst 9764 9756 9731 9775 9762
subst 9736 9756 9749 9763 9776
subst 9736 9749 9738 9755 9777
subst 9736 9738 9661 9748 9778
refl 9732
law 9780
subst 9735 9731 9661 9779 9781
* 9642 1
* 583 9742
= 9783 9784
spec 9697 590 9698
spec 9785 7084 9786
subst 9659 9732 9662 9782 9787
subst 9659 9662 9635 9730 9788
refl 9653
law 9790
subst 9658 9647 9635 9789 9791
+ 1 9650
= 9651 9793
= 9649 1
* 5 7146
* 17 9680
= 9797 70
refl 9796
law 9799
subst 9798 7146 6518 9686 9800
* 9707 17
spec 9709 17 9710
* 9712 17
* 7887 112
= 9805 7101
refl 9804
law 9807
subst 9806 9712 9707 9717 9808
= 1 9805
spec 9724 17 9725
subst 9810 9804 9646 9811 9808
subst 9795 9804 9802 9809 9812
subst 9795 9802 9796 9803 9813
subst 9795 9796 9632 9801 9814
refl 9648
law 9816
subst 9794 9646 9632 9815 9817
subst 9652 9653 9636 9792 9818
* 9643 1
+ 7842 9783
= 9820 9821
+ 590 5
* 9823 1
+ 7847 59
= 9824 9825
all 9826
spec 80 435 3843
spec 9827 9633 9828
spec 9822 7084 9829
subst 9645 9648 9636 9819 9830
* 9640 69
* 9643 419
= 9833 9820
refl 9832
law 9835
subst 9834 69 7084 7104 9836
* 1 419
= 9637 9838
= 9598 1
* 435 7800
+ 51 761
* 583 9842
= 9843 1
* 435 51
+ 9845 9633
* 583 51
+ 9847 9642
+ 1 9642
= 9848 9849
spec 53 435 3843
refl 9846
law 9852
subst 9850 9845 435 9851 9853
* 583 302
+ 9847 7842
= 9855 9856
* 590 8
+ 7844 7847
= 9858 9859
all 9860
spec 74 435 3843
spec 9861 51 9862
spec 9857 590 9863
subst 9844 9846 9640 9854 9864
= 9598 7842
= 903 1
+ 1 761
= 3618 9868
spec 15 590 3843
spec 9869 51 9870
= 1 2255
= 2255 1
+ 761 0
s 9874
= 9875 193
add0 590
law 9877
refl 7709
law 9879
subst 9876 7708 590 9878 9880
addS 590 0
law 9882
subst 9873 7709 938 9881 9883
refl 2968
law 9885
subst 9872 2968 938 9884 9886
subst 9867 2968 7800 9871 9887
refl 9591
law 9889
subst 9866 938 7800 9888 9890
subst 9840 9841 9640 9865 9891
refl 9619
law 9893
subst 9839 9591 9640 9892 9894
subst 9639 9832 9641 9837 9895
subst 9639 9641 9636 9831 9896
subst 9638 9619 9636 9897 9894
+ 7084 9661
* 9899 435
+ 7086 9664
* 9901 583
= 9902 1
* 7084 435
* 9661 435
+ 9904 9905
* 7086 583
* 9664 583
+ 9907 9908
= 9909 1
+ 9632 9905
+ 9655 9908
= 9912 9657
= 9908 1
* 9660 435
* 5 9915
* 9663 583
* 17 9917
= 9918 70
= 9917 1
* 590 435
* 17 9921
* 761 583
* 112 9923
= 9924 324
spec 9743 435 9744
refl 9922
law 9927
subst 9925 9921 9633 9926 9928
* 9663 1
* 112 9742
= 9930 9931
spec 7116 590 7117
spec 9932 435 9933
subst 9920 9922 9634 9929 9934
refl 9916
law 9936
subst 9919 9915 9634 9935 9937
* 9664 1
* 17 9930
= 9939 9940
spec 7093 9660 7094
spec 9941 435 9942
subst 9914 9916 9635 9938 9943
refl 9911
law 9945
subst 9913 9905 9635 9944 9946
+ 1 9908
= 9909 9948
spec 7089 435 7095
refl 9906
law 9951
subst 9949 9904 9632 9950 9952
subst 9910 9911 9636 9947 9953
* 9901 1
+ 7087 9939
= 9955 9956
+ 8538 5
* 9958 1
* 8538 1
+ 9960 59
= 9959 9961
all 9962
spec 80 7084 3843
spec 9963 9661 9964
spec 9957 435 9965
subst 9903 9906 9636 9954 9966
= 9630 7739
= 9629 1
+ 17 9660
* 9970 5
+ 112 9663
* 9972 17
= 9973 1
* 9660 5
+ 69 9975
* 9663 17
+ 419 9977
= 9978 1
+ 7084 9975
+ 7086 9977
+ 7086 1
= 9981 9982
= 9977 1
* 17 7742
* 112 9750
= 9986 1
* 7084 590
spec 7089 590 7095
* 69 590
* 419 761
= 9991 9682
refl 9990
law 9993
subst 9992 69 7084 7104 9994
= 1 9991
spec 7111 590 7118
subst 9996 9990 9985 9997 9994
subst 9987 9990 9988 9995 9998
subst 9987 9988 9661 9989 9999
* 17 7844
* 112 9757
= 10002 324
refl 10001
law 10004
subst 10003 7844 7742 9760 10005
spec 9932 5 9933
subst 9984 10001 9985 10006 10007
subst 9984 9985 9661 10000 10008
refl 9980
law 10010
subst 9983 9975 9661 10009 10011
+ 1 9977
= 9978 10013
refl 9976
law 10015
subst 10014 69 7084 7104 10016
subst 9979 9980 9899 10012 10017
* 9972 1
+ 324 9930
= 10019 10020
spec 7876 9660 7877
spec 10021 5 10022
subst 9974 9976 9899 10018 10023
= 9629 7734
= 9623 1
* 7800 17
* 9842 112
= 10028 1
+ 7886 9737
+ 7889 9739
= 10031 1
+ 17 9737
+ 112 9739
= 10034 113
refl 10033
law 10036
subst 10035 9737 9660 9745 10037
+ 1 9739
= 10031 10039
refl 10030
law 10041
subst 10040 7886 17 7902 10042
subst 10032 10033 9970 10038 10043
* 9842 1
+ 55 9742
= 10045 10046
spec 7913 590 7914
spec 10047 17 10048
subst 10029 10030 9970 10044 10049
= 9623 7101
refl 9626
law 10052
subst 10051 938 7800 9888 10053
subst 10026 10027 9970 10050 10054
refl 9627
law 10056
subst 10025 9626 9970 10055 10057
subst 9969 9971 9899 10024 10058
refl 9628
law 10060
subst 9968 9627 9899 10059 10061
subst 9631 9900 9636 9967 10062
subst 9631 9636 9619 9898 10063
= 1 9630
* 1511 435
s 10066
+ 10067 1
= 10068 1589
imp 10069 89
all 10070
imp 10071 89
+ 1594 10066
= 17 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10072 10078
imp 10079 89
imp 10080 89
imp 1586 10081
imp 10082 89
imp 10083 89
imp 247 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
* 1476 583
s 10093
+ 10094 1
= 10095 1660
imp 10096 89
all 10097
imp 10098 89
+ 1665 10093
= 17 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
imp 10107 89
imp 1657 10108
imp 10109 89
imp 10110 89
imp 247 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
+ 938 127
= 10120 903
+ 1921 1
= 10122 903
imp 10123 89
all 10124
imp 10125 89
= 435 0
imp 10126 10127
= 6346 1043
imp 10129 89
all 10130
imp 10131 89
= 7293 1157
= 902 7412
imp 10134 89
all 10135
imp 10136 89
+ 7417 435
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 7409 10146
imp 10147 89
imp 10148 89
imp 247 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
* 59 794
= 10158 17
imp 10159 89
imp 999 10160
imp 10161 89
imp 10162 89
imp 7329 10163
imp 10164 89
imp 10165 89
imp 10157 10166
imp 10167 89
imp 10168 89
imp 10133 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10132 10183
imp 10184 89
imp 10128 10185
imp 10186 89
+ 1587 1
= 10188 1043
imp 10189 89
all 10190
imp 10191 89
= 583 0
imp 10192 10193
= 6440 1511
imp 10195 89
all 10196
imp 10197 89
= 7401 1120
= 902 7522
imp 10200 89
all 10201
imp 10202 89
+ 7527 435
= 17 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
imp 7519 10212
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
* 59 894
= 10224 17
imp 10225 89
imp 999 10226
imp 10227 89
imp 10228 89
imp 7437 10229
imp 10230 89
imp 10231 89
imp 10223 10232
imp 10233 89
imp 10234 89
imp 10199 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10198 10249
imp 10250 89
imp 10194 10251
imp 10252 89
+ 903 435
= 10254 1043
* 1157 590
s 10256
+ 10257 1
= 10258 8795
imp 10259 89
all 10260
imp 10261 89
+ 8800 10256
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 89
imp 8792 10271
imp 10272 89
imp 10273 89
imp 247 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
* 9623 1
* 10283 583
= 10284 9624
imp 9542 10285
imp 10119 10286
imp 10282 10287
imp 10255 10288
imp 10253 10289
+ 1658 1
= 10291 1511
imp 10292 89
all 10293
imp 10294 89
= 590 0
imp 10295 10296
= 6553 1476
imp 10298 89
all 10299
imp 10300 89
= 7511 3632
= 169 6859
imp 10303 89
all 10304
imp 10305 89
imp 10306 286
all 10307
all 10308
s 5320
* 10310 5
s 10311
= 902 10312
imp 10313 89
all 10314
imp 10315 89
* 1 10312
+ 10317 435
= 17 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10316 10323
imp 10324 89
imp 10325 89
imp 10309 10326
imp 10327 89
imp 10328 89
imp 247 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
* 59 1035
= 10338 17
imp 10339 89
imp 999 10340
imp 10341 89
imp 10342 89
imp 7547 10343
imp 10344 89
imp 10345 89
imp 10337 10346
imp 10347 89
imp 10348 89
imp 10302 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10301 10363
imp 10364 89
imp 10297 10365
imp 10366 89
+ 1043 583
= 10368 1511
* 1120 761
s 10370
+ 10371 1
= 10372 7212
imp 10373 89
all 10374
imp 10375 89
+ 7217 10370
= 17 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10376 10382
imp 10383 89
imp 10384 89
imp 7209 10385
imp 10386 89
imp 10387 89
imp 247 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
= 5585 10066
imp 5543 10397
imp 8955 10398
imp 10396 10399
imp 10369 10400
imp 10367 10401
all 10402
+ 8793 1
= 10404 1476
imp 10405 89
all 10406
imp 10407 89
= 761 0
imp 10408 10409
= 6623 1157
imp 10411 89
all 10412
imp 10413 89
+ 3632 112
= 10415 5104
= 169 6970
imp 10417 89
all 10418
imp 10419 89
imp 10420 286
all 10421
all 10422
s 6771
* 10424 5
s 10425
= 902 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 435
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
imp 10439 89
imp 10423 10440
imp 10441 89
imp 10442 89
imp 247 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
= 633 10312
imp 10452 89
all 10453
imp 10454 89
+ 10317 127
= 17 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
imp 10463 89
imp 10309 10464
imp 10465 89
imp 10466 89
imp 247 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
* 59 1156
= 10476 17
imp 10477 89
imp 999 10478
imp 10479 89
imp 10480 89
imp 10475 10481
imp 10482 89
imp 10483 89
imp 10451 10484
imp 10485 89
imp 10486 89
imp 10416 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10414 10501
imp 10502 89
imp 10410 10503
imp 10504 89
+ 1511 590
= 10506 1476
imp 5570 1186
imp 7237 10508
imp 9051 10509
imp 10507 10510
imp 10505 10511
all 10512
all 10513
+ 7210 1
= 10515 1157
imp 10516 89
all 10517
imp 10518 89
= 794 0
imp 10519 10520
= 6752 1120
imp 10522 89
all 10523
imp 10524 89
+ 5104 112
= 10526 5211
s 6851
= 169 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 286
all 10533
all 10534
s 6859
* 10536 5
s 10537
= 902 10538
imp 10539 89
all 10540
imp 10541 89
* 1 10538
+ 10543 435
= 17 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10542 10549
imp 10550 89
imp 10551 89
imp 10535 10552
imp 10553 89
imp 10554 89
imp 247 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
= 633 10426
imp 10564 89
all 10565
imp 10566 89
+ 10431 127
= 17 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10567 10573
imp 10574 89
imp 10575 89
imp 10423 10576
imp 10577 89
imp 10578 89
imp 247 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
* 59 1119
= 10588 17
imp 10589 89
imp 999 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 10595 89
imp 10563 10596
imp 10597 89
imp 10598 89
imp 10527 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10525 10613
imp 10614 89
imp 10521 10615
imp 10616 89
imp 999 10159
imp 7329 10618
imp 10157 10619
imp 10133 10620
imp 10617 10621
all 10622
all 10623
all 10624
+ 7302 1
= 10626 1120
imp 10627 89
all 10628
imp 10629 89
imp 10630 1102
= 6838 3632
imp 10632 89
all 10633
imp 10634 89
+ 5211 112
= 10636 5320
s 6962
= 169 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 286
all 10643
all 10644
s 6970
* 10646 5
s 10647
= 902 10648
imp 10649 89
all 10650
imp 10651 89
* 1 10648
+ 10653 435
= 17 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10652 10659
imp 10660 89
imp 10661 89
imp 10645 10662
imp 10663 89
imp 10664 89
imp 247 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
= 633 10538
imp 10674 89
all 10675
imp 10676 89
+ 10543 127
= 17 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10685 89
imp 10535 10686
imp 10687 89
imp 10688 89
imp 247 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 1190
imp 10698 89
imp 10699 89
imp 10673 10700
imp 10701 89
imp 10702 89
imp 10637 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10635 10717
imp 10718 89
imp 10631 10719
imp 10720 89
imp 7437 1443
imp 10223 10722
imp 10199 10723
imp 10721 10724
all 10725
all 10726
all 10727
all 10728
+ 7410 1
= 10730 583
imp 10731 89
all 10732
imp 10733 89
imp 10734 1102
= 1104 5104
imp 10736 89
all 10737
imp 10738 89
= 1109 6771
v n23
s 10741
= 169 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 286
all 10747
all 10748
s 10528
* 10750 5
s 10751
= 902 10752
imp 10753 89
all 10754
imp 10755 89
* 1 10752
+ 10757 435
= 17 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10756 10763
imp 10764 89
imp 10765 89
imp 10749 10766
imp 10767 89
imp 10768 89
imp 247 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 1193
imp 10778 89
imp 10779 89
imp 10740 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10739 10794
imp 10795 89
imp 10735 10796
imp 10797 89
= 1033 3632
imp 10337 1444
imp 10799 10800
imp 10798 10801
all 10802
all 10803
all 10804
all 10805
all 10806
spec 1453 903 3843
spec 10807 938 10808
spec 10729 435 10809
spec 10625 127 10810
spec 10514 9623 10811
spec 10403 9626 10812
spec 10290 5 10813
mp 10187 10814 3843
= 10254 1
s 9116
+ 761 435
s 10818
= 10819 193
refl 10817
law 10821
subst 10820 9116 761 3843 10822
+ 127 590
+ 51 10824
= 1 10819
= 10819 1
+ 10824 51
+ 435 761
+ 10829 51
= 10830 1
+ 127 7800
+ 435 302
+ 51 2228
= 10833 10834
+ 583 8
+ 5 1104
= 10836 10837
all 10838
spec 34 127 3843
spec 10839 51 10840
spec 10835 590 10841
+ 127 2968
+ 435 2255
= 10844 2228
refl 10843
law 10846
subst 10845 2968 7800 9871 10847
+ 10829 1
+ 435 3618
= 10849 10850
+ 583 5
+ 10852 1
= 10853 10836
all 10854
spec 23 127 3843
spec 10855 590 10856
spec 10851 51 10857
subst 10831 10843 10832 10848 10858
subst 10831 10832 10825 10842 10859
s 10824
= 1 10830
+ 10824 0
s 10863
+ 10829 0
s 10865
= 10866 193
add0 10824
law 10868
refl 10864
law 10870
subst 10867 10863 10824 10869 10871
addS 10824 0
law 10873
subst 10831 10864 10861 10872 10874
refl 10828
law 10876
subst 10862 10828 10861 10875 10877
spec 9869 127 9870
subst 10820 9116 10824 10879 10822
subst 10827 10861 10828 10878 10880
subst 10827 10828 10825 10860 10881
subst 10826 10817 10825 10882 10822
+ 7800 127
+ 9842 435
= 10885 1
+ 51 9116
+ 51 10818
= 10888 302
refl 10887
law 10890
subst 10889 9116 10824 10879 10891
+ 9842 1
+ 51 3618
= 10893 10894
spec 4693 590 4694
spec 10895 127 10896
subst 10886 10887 10825 10892 10897
+ 1 435
= 10254 10899
refl 10120
law 10901
subst 10900 938 7800 9888 10902
subst 10816 10884 10825 10898 10903
subst 10816 10825 10817 10883 10904
subst 10816 10817 903 10823 10905
mp 10121 10815 10906
= 5495 1478
imp 10908 89
all 10909
imp 10910 89
+ 1483 583
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 89
imp 1475 10920
imp 10921 89
imp 10922 89
imp 247 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
= 736 1159
imp 10932 89
all 10933
imp 10934 89
+ 1164 112
= 17 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10935 10941
imp 10942 89
imp 10943 89
imp 1155 10944
imp 10945 89
imp 10946 89
imp 247 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
* 1157 112
s 10956
+ 10957 1
= 10958 8795
imp 10959 89
all 10960
imp 10961 89
+ 8800 10956
= 17 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10962 10968
imp 10969 89
imp 10970 89
imp 8792 10971
imp 10972 89
imp 10973 89
imp 247 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10955 10982
spec 884 761 3843
spec 10983 112 10984
mp 10931 10985 3843
mp 10119 10907 10986
= 736 1478
imp 10988 89
all 10989
imp 10990 89
+ 1483 112
= 17 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10991 10997
imp 10998 89
imp 10999 89
imp 1475 11000
imp 11001 89
imp 11002 89
imp 247 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
* 1476 112
s 11012
+ 11013 1
= 11014 1660
imp 11015 89
all 11016
imp 11017 89
+ 1665 11012
= 17 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11018 11024
imp 11025 89
imp 11026 89
imp 1657 11027
imp 11028 89
imp 11029 89
imp 247 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11011 11038
spec 884 590 3843
spec 11039 17 11040
mp 1796 11041 3843
mp 10092 10987 11042
mp 965 11043 3843
subst 10065 9628 9623 11044 10061
subst 9625 9628 9619 10064 11045
* 1043 1
= 9621 11047
= 9116 761
imp 6720 10193
imp 3659 10229
imp 11051 89
imp 11052 89
imp 6474 11053
imp 11054 89
imp 11055 89
imp 6726 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 6725 11070
imp 11071 89
imp 11050 11072
imp 11073 89
imp 6557 10296
imp 5131 10343
imp 11076 89
imp 11077 89
imp 6587 11078
imp 11079 89
imp 11080 89
imp 6563 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 6562 11095
imp 11096 89
imp 11075 11097
imp 11098 89
= 10818 794
= 1097 1159
imp 11101 89
all 11102
imp 11103 89
+ 1164 590
= 17 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 11112 89
imp 1155 11113
imp 11114 89
imp 11115 89
imp 247 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
* 324 590
= 11125 127
imp 9542 11126
imp 10931 11127
imp 11124 11128
imp 11100 11129
imp 11099 11130
imp 6627 10409
imp 5238 10481
imp 11133 89
imp 11134 89
imp 6657 11135
imp 11136 89
imp 11137 89
imp 6633 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 6632 11152
imp 11153 89
imp 11132 11154
imp 11155 89
+ 794 583
= 11157 894
= 6346 1122
imp 11159 89
all 11160
imp 11161 89
+ 1127 761
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 1118 11171
imp 11172 89
imp 11173 89
imp 247 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
= 1185 435
imp 5543 11183
imp 1184 11184
imp 11182 11185
imp 11158 11186
imp 11156 11187
all 11188
imp 6756 10520
imp 5347 10593
imp 11191 89
imp 11192 89
imp 6798 11193
imp 11194 89
imp 11195 89
imp 6762 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 6761 11210
imp 11211 89
imp 11190 11212
imp 11213 89
+ 894 590
= 11215 1035
imp 5570 10159
imp 2612 11217
imp 6380 11218
imp 11216 11219
imp 11214 11220
all 11221
all 11222
= 894 0
imp 6842 11224
* 59 1148
= 11226 17
imp 11227 89
imp 999 11228
imp 11229 89
imp 11230 89
imp 6910 11231
imp 11232 89
imp 11233 89
imp 6886 11234
imp 11235 89
imp 11236 89
imp 6850 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 6848 11251
imp 11252 89
imp 11225 11253
imp 11254 89
imp 999 10225
imp 3659 11256
imp 6474 11257
imp 6726 11258
imp 11255 11259
all 11260
all 11261
all 11262
= 6951 1119
imp 11264 89
all 11265
imp 11266 89
imp 11267 1102
+ 1119 1
= 11269 1148
imp 11270 89
all 11271
imp 11272 89
+ 3276 112
= 11274 3495
= 633 6861
imp 11276 89
all 11277
imp 11278 89
+ 6866 127
= 17 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 11287 89
imp 6858 11288
imp 11289 89
imp 11290 89
imp 247 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 1190
imp 11300 89
imp 11301 89
imp 6997 11302
imp 11303 89
imp 11304 89
imp 11275 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11273 11319
imp 11320 89
imp 11268 11321
imp 11322 89
imp 5131 1443
imp 6587 11324
imp 6563 11325
imp 11323 11326
all 11327
all 11328
all 11329
all 11330
+ 5104 1
= 11332 583
imp 11333 89
all 11334
imp 11335 89
imp 11336 1102
= 1104 1111
imp 11338 89
all 11339
imp 11340 89
= 1109 3712
= 169 10741
imp 11343 89
all 11344
imp 11345 89
imp 11346 286
all 11347
all 11348
* 10528 5
s 11350
= 902 11351
imp 11352 89
all 11353
imp 11354 89
* 1 11351
+ 11356 435
= 17 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11355 11362
imp 11363 89
imp 11364 89
imp 11349 11365
imp 11366 89
imp 11367 89
imp 247 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 1193
imp 11377 89
imp 11378 89
imp 11342 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11341 11393
imp 11394 89
imp 11337 11395
imp 11396 89
= 1033 1148
imp 6657 1444
imp 11398 11399
imp 11397 11400
all 11401
all 11402
all 11403
all 11404
all 11405
spec 1453 761 3843
spec 11406 590 11407
spec 11331 583 11408
spec 11263 127 11409
spec 11223 112 11410
spec 11189 17 11411
spec 11131 5 11412
mp 11074 11413 3843
mp 11049 11414 3843
mp 10931 11415 3843
mp 1796 11416 3843
mp 965 11417 3843
refl 9618
law 11419
subst 11048 9617 112 11418 11420
subst 9622 9623 9619 11046 11421
* 5 7735
* 17 9642
* 5 11424
+ 11423 11425
= 1 9621
* 9842 11423
+ 51 794
* 17 7829
* 11429 11430
= 11431 1
* 51 11423
* 761 11423
+ 11433 11434
* 51 11430
* 794 11430
+ 11436 11437
= 11438 1
+ 11423 11434
+ 11430 11437
+ 11430 1
= 11441 11442
= 11437 1
* 761 7735
* 5 11445
* 794 7829
* 17 11447
= 11448 70
= 11447 1
* 17 9923
* 794 590
* 112 11452
= 11453 324
* 794 1
* 1 794
= 11455 11456
spec 66 761 3843
spec 11457 583 11458
refl 11451
law 11460
subst 11454 9923 9642 11459 11461
* 9750 583
* 112 794
* 11464 1
* 112 11455
= 11465 11466
spec 7116 761 7117
spec 11467 583 11468
* 9757 583
* 794 112
* 11471 590
= 11472 7766
spec 11457 17 11458
refl 11470
law 11475
subst 11473 9757 9750 11474 11476
= 1 11472
* 11471 1
* 794 324
= 11479 11480
* 894 5
* 11482 1
* 894 59
= 11483 11484
all 11485
spec 86 761 3843
spec 11486 17 11487
spec 11481 583 11488
subst 11478 11470 11445 11489 11476
subst 11450 11470 11463 11477 11490
subst 11450 11463 11451 11469 11491
subst 11450 11451 11424 11462 11492
refl 11446
law 11494
subst 11449 11445 11424 11493 11495
* 5 761
* 11497 7735
* 17 794
* 11499 1
* 17 11455
= 11500 11501
spec 7093 761 7094
spec 11502 7735 11503
* 761 5
* 11505 7735
* 794 17
* 11507 7829
* 1 7829
= 11508 11509
spec 11457 5 11458
refl 11506
law 11512
subst 11510 11505 11497 11511 11513
= 1 11508
* 11507 1
* 794 70
= 11516 11517
spec 11486 5 11487
spec 11518 7735 11519
subst 11515 11506 11434 11520 11513
subst 11444 11506 11498 11514 11521
subst 11444 11498 11446 11504 11522
subst 11444 11446 11425 11496 11523
refl 11440
law 11525
subst 11443 11434 11425 11524 11526
+ 1 11437
= 11438 11528
spec 56 11423 3843
refl 11435
law 11531
subst 11529 11433 11423 11530 11532
subst 11439 11440 11426 11527 11533
* 11429 1
+ 55 11455
= 11535 11536
spec 7913 761 7914
spec 11537 11423 11538
subst 11432 11435 11426 11534 11539
* 9842 9617
* 11429 9620
= 11542 11535
= 9620 1
* 7084 583
spec 7089 583 7095
= 9620 7766
refl 9617
law 11548
subst 11547 69 7084 7104 11549
subst 11544 11545 11423 11546 11550
refl 11541
law 11552
subst 11543 9617 11423 11551 11553
* 1 9620
= 9621 11555
= 1043 1
+ 1 794
= 5090 11558
spec 15 761 3843
spec 11559 51 11560
= 1 2295
= 2295 1
+ 794 0
s 11564
= 11565 193
add0 761
law 11567
refl 9875
law 11569
subst 11566 9874 761 11568 11570
addS 761 0
law 11572
subst 11563 9875 903 11571 11573
refl 2255
law 11575
subst 11562 2255 903 11574 11576
subst 11557 2255 9842 11561 11577
subst 11556 903 9842 11578 11420
subst 9622 11541 11428 11554 11579
subst 9622 11428 11426 11540 11580
subst 11427 9618 11426 11581 11420
* 9643 7084
* 590 794
+ 590 11584
* 11585 7086
= 11586 1
* 583 7084
* 9642 7084
+ 11588 11589
* 590 7086
* 11584 7086
+ 11591 11592
= 11593 1
+ 11423 11589
+ 11430 11592
= 11596 11442
= 11592 1
* 5 9750
* 583 11599
* 17 11464
* 590 11601
= 11602 1
* 583 9750
* 5 11604
* 590 11464
* 17 11606
= 11607 70
= 11606 1
* 7735 761
spec 7856 761 7857
* 7887 761
* 7890 794
= 11613 11456
refl 11612
law 11615
subst 11614 7887 7735 7896 11616
= 1 11613
* 7890 1
* 590 324
= 11619 11620
* 11505 1
* 761 59
= 11622 11623
all 11624
spec 86 583 3843
spec 11625 17 11626
spec 11621 761 11627
subst 11618 11612 11604 11628 11616
subst 11609 11612 11610 11617 11629
subst 11609 11610 11424 11611 11630
refl 11605
law 11632
subst 11608 11604 11424 11631 11633
* 5 583
* 11635 9750
* 9660 1
* 17 7847
= 11637 11638
spec 7093 583 7094
spec 11639 9750 11640
* 7157 9750
* 9737 11464
* 1 11464
= 11643 11644
spec 7848 5 7849
refl 11642
law 11647
subst 11645 7157 11635 11646 11648
= 1 11643
* 9737 1
* 590 70
= 11651 11652
spec 11625 5 11626
spec 11653 9750 11654
subst 11650 11642 11600 11655 11648
subst 11603 11642 11636 11649 11656
subst 11603 11636 11605 11641 11657
subst 11603 11605 11425 11634 11658
* 761 7084
* 583 11660
* 794 7086
* 590 11662
= 11663 7847
= 11662 1
* 5 9757
* 17 11471
= 11667 70
refl 11666
law 11669
subst 11668 9757 9750 11474 11670
* 11497 17
spec 11502 17 11503
* 11505 17
* 11507 112
= 11675 7101
refl 11674
law 11677
subst 11676 11505 11497 11511 11678
= 1 11675
spec 11518 17 11519
subst 11680 11674 11660 11681 11678
subst 11665 11674 11672 11679 11682
subst 11665 11672 11666 11673 11683
subst 11665 11666 11599 11671 11684
refl 11661
law 11686
subst 11664 11660 11599 11685 11687
* 11584 1
* 590 11455
= 11689 11690
spec 11625 761 11626
spec 11691 7084 11692
subst 11598 11661 11600 11688 11693
subst 11598 11600 11425 11659 11694
refl 11595
law 11696
subst 11597 11589 11425 11695 11697
+ 1 11592
= 11593 11699
= 11591 1
* 5 7887
* 17 7890
= 11703 70
refl 11702
law 11705
subst 11704 7887 7735 7896 11706
* 11635 17
spec 11639 17 11640
* 7157 17
* 9737 112
= 11711 7101
refl 11710
law 11713
subst 11712 7157 11635 11646 11714
= 1 11711
spec 11653 17 11654
subst 11716 11710 11588 11717 11714
subst 11701 11710 11708 11715 11718
subst 11701 11708 11702 11709 11719
subst 11701 11702 11423 11707 11720
refl 11590
law 11722
subst 11700 11588 11423 11721 11723
subst 11594 11595 11426 11698 11724
* 11585 1
+ 7847 11689
= 11726 11727
+ 761 5
* 11729 1
+ 9742 59
= 11730 11731
all 11732
spec 80 583 3843
spec 11733 9642 11734
spec 11728 7084 11735
subst 11587 11590 11426 11725 11736
* 9643 69
* 11585 419
= 11739 11726
refl 11738
law 11741
subst 11740 69 7084 7104 11742
= 9615 9838
= 9596 1
* 9842 583
* 11429 590
= 11747 1
* 51 583
+ 11749 9923
* 51 590
+ 11751 11452
= 11752 1
+ 583 9923
+ 590 11452
= 11755 2582
refl 11754
law 11757
subst 11756 9923 9642 11459 11758
+ 1 11452
= 11752 11760
spec 56 583 3843
refl 11750
law 11763
subst 11761 11749 583 11762 11764
subst 11753 11754 9643 11759 11765
spec 11537 583 11538
subst 11748 11750 9643 11766 11767
= 9596 7766
refl 9590
law 11770
subst 11769 903 9842 11578 11771
subst 11745 11746 9643 11768 11772
* 9590 69
refl 11774
law 11775
subst 11744 9590 9643 11773 11776
subst 9616 11738 11583 11743 11777
subst 9616 11583 11426 11737 11778
subst 9616 11426 9618 11582 11779
subst 9616 9618 9619 11422 11780
subst 9614 69 193 3843 11781
mp 9595 9611 11782
mp 9592 3843 11783
intro 11784
gen 11785
mp 9554 9589 11786
intro 11787
dne 11788
mp 9551 3843 11789
intro 11790
gen 11791
mp 4794 4795 11792
intro 11793
dne 11794
mp 9548 3843 11795
intro 11796
gen 11797
mp 9544 9545 11798
intro 11799
dne 11800
mp 9546 3843 11801
intro 11802
gen 11803
mp 9544 9545 11804
intro 11805
dne 11806
mp 9518 3843 11807
intro 11808
gen 11809
mp 1769 9517 11810
intro 11811
dne 11812
mp 2163 3843 11813
intro 11814
= 642 2237
imp 2129 191
imp 1460 11817
= 5495 17
imp 11819 89
all 11820
imp 11821 89
imp 11822 191
= 25 583
imp 11824 89
all 11825
imp 11826 89
= 1033 794
imp 8751 1735
imp 11829 89
imp 11830 89
imp 11828 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11827 11845
imp 11846 89
imp 11823 11847
imp 11848 89
imp 11849 191
imp 11822 11850
all 11851
spec 1760 112 3843
spec 11852 17 11853
spec 11818 5 11854
mp 1765 11855 3843
mp 1844 11856 3843
subst 5494 5 0 11857 5580
* 632 0
* 1 369
= 11859 11860
imp 1648 191
imp 1685 1621
imp 11863 89
imp 11864 89
imp 1650 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 638 11879
imp 11880 89
imp 11862 11881
imp 11882 89
imp 11883 191
imp 1648 11884
= 8774 17
imp 11886 89
all 11887
imp 11888 89
imp 11889 191
= 25 844
imp 11891 89
all 11892
imp 11893 89
= 1033 1043
imp 8820 1735
imp 11896 89
imp 11897 89
imp 11895 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11894 11912
imp 11913 89
imp 11890 11914
imp 11915 89
imp 11916 191
imp 11889 11917
all 11918
spec 1760 369 3843
spec 11919 168 11920
spec 11885 1 11921
= 1644 6
imp 11923 89
all 11924
imp 11925 89
imp 9512 11926
spec 175 369 3843
spec 11927 17 11928
mp 1765 11929 3843
mp 1977 11922 11930
mp 2160 11931 3843
subst 5583 1 0 11932 5694
= 11859 1
* 0 168
= 1 9485
= 9485 1
* 0 4271
spec 49 4271 3843
= 9485 48
= 369 1
= 1 3849
= 3849 1
+ 17 0
s 11944
= 4704 193
add0 17
law 11947
refl 11945
law 11949
subst 11946 11944 17 11948 11950
addS 17 0
law 11952
subst 11943 11945 168 11951 11953
refl 3856
law 11955
subst 11942 3856 168 11954 11956
subst 11941 3856 4271 4299 11957
refl 11935
law 11959
subst 11940 168 4271 11958 11960
subst 11937 11938 0 11939 11961
subst 11936 11935 0 11962 11960
* 4273 0
mul0 4273
law 11965
* 1 0
= 11859 11967
* 369 0
refl 11969
law 11970
subst 11968 369 4273 4719 11971
subst 11934 11964 0 11966 11972
subst 11934 0 11935 11963 11973
subst 11861 0 1 11933 11974
subst 11816 0 5 11858 11975
mp 2163 3843 11976
intro 11977
mp 9508 11815 11978
intro 11979
dne 11980
intro 11981
intro 11982
gen 11983
gen 11984
gen 11985
gen 11986
mp 2169 9507 11987
intro 11988
imp 1101 2170
imp 1184 2177
imp 11991 89
imp 11992 89
imp 1147 11993
imp 11994 89
imp 11995 89
imp 1110 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 1108 12010
imp 12011 89
imp 11990 12012
imp 12013 89
imp 6525 191
imp 6380 3409
imp 12016 89
imp 12017 89
imp 6531 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 6530 12032
imp 12033 89
imp 12015 12034
imp 12035 89
imp 12036 104
imp 6552 12037
imp 6720 1461
imp 6474 4506
imp 12040 89
imp 12041 89
imp 6726 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 6725 12056
imp 12057 89
imp 12039 12058
imp 12059 89
imp 6747 104
imp 12060 12061
all 12062
= 6553 112
imp 12064 89
all 12065
imp 12066 89
imp 12067 1461
= 113 894
imp 12069 89
all 12070
imp 12071 89
= 1771 1119
imp 6587 1823
imp 12074 89
imp 12075 89
imp 12073 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12072 12090
imp 12091 89
imp 12068 12092
imp 12093 89
imp 12067 191
imp 6587 1848
imp 12096 89
imp 12097 89
imp 12073 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12072 12112
imp 12113 89
imp 12095 12114
imp 12115 89
imp 12116 104
imp 12094 12117
all 12118
all 12119
spec 1874 583 3843
spec 12120 435 12121
spec 12063 1 12122
spec 12038 17 12123
mp 2067 12124 3843
mp 12014 12125 3843
subst 5583 1 17 12126 5694
subst 5582 17 1 12127 5697
subst 5493 112 5 5581 12128
subst 5491 59 419 12129 3843
intro 12130
mp 2070 3843 5704
intro 12132
dne 12133
mp 2068 12131 12134
intro 12135
mp 2067 3843 3843
intro 12137
intro 12138
mp 2070 3843 12139
intro 12140
dne 12141
mp 2067 12136 12142
intro 12143
mp 2071 3843 3843
intro 12145
intro 12146
mp 2073 3843 12147
intro 12148
dne 12149
mp 2071 12144 12150
intro 12151
mp 2073 3843 5728
intro 12153
dne 12154
mp 1094 12152 12155
intro 12156
mp 2074 12157 3843
mp 5490 3843 12158
intro 12159
gen 12160
mp 2076 3843 12161
intro 12162
dne 12163
mp 5489 3843 12164
intro 12165
gen 12166
mp 2079 3843 12167
intro 12168
dne 12169
intro 12170
intro 12171
intro 12172
gen 12173
gen 12174
gen 12175
gen 12176
gen 12177
mp 2138 11989 12178
intro 12179
s 369
+ 12181 1
= 12182 17
imp 12183 89
all 12184
imp 12185 89
imp 12186 191
= 25 369
imp 12188 89
all 12189
imp 12190 89
= 1033 844
= 902 1923
imp 12193 89
all 12194
imp 12195 89
+ 1928 435
= 17 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
imp 12204 89
imp 1920 12205
imp 12206 89
imp 12207 89
imp 247 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 1735
imp 12217 89
imp 12218 89
imp 12192 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12191 12233
imp 12234 89
imp 12187 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
all 12240
imp 2041 12241
all 12242
imp 311 191
= 25 0
imp 12245 89
all 12246
imp 12247 89
= 1033 0
= 902 234
imp 12250 89
all 12251
imp 12252 89
+ 239 435
= 17 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12253 12259
imp 12260 89
imp 12261 89
imp 289 12262
imp 12263 89
imp 12264 89
imp 247 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 1735
imp 12274 89
imp 12275 89
imp 12249 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12248 12290
imp 12291 89
imp 12244 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
all 12297
ind 2041
imp 315 890
imp 216 89
all 12301
imp 12302 89
= 892 0
imp 12273 1008
imp 12305 89
imp 12306 89
imp 12304 12307
imp 12308 89
imp 12309 89
all 12310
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
imp 12303 12321
imp 12322 89
imp 12300 12323
imp 12324 89
spec 12295 0 3843
imp 315 12325
spec 1031 0 3843
spec 12327 1 12328
imp 9560 315
imp 97 12330
spec 210 0 3843
spec 12331 1 12332
spec 97 1 3843
mp 97 12333 12334
subst 191 0 1 3843 6302
mp 191 3843 12336
intro 12337
mp 9560 12335 12338
mp 315 12329 12339
mp 12325 12326 12340
intro 12341
mp 12297 3843 12342
intro 12343
imp 315 1231
imp 12273 1880
imp 12346 89
imp 12347 89
imp 12304 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12303 12362
imp 12363 89
imp 12345 12364
imp 12365 89
spec 12295 51 3843
subst 5583 1 0 3843 5694
spec 1312 0 3843
subst 12366 0 1 12368 12369
mp 12366 12367 12370
intro 12371
mp 12297 3843 12372
intro 12373
mp 192 12344 12374
intro 12375
dne 12376
gen 12377
mp 12298 12299 12378
spec 198 1 3843
mp 192 12380 3843
= 1973 112
imp 12382 89
all 12383
imp 12384 89
imp 12385 191
= 113 632
imp 12387 89
all 12388
imp 12389 89
= 1771 938
imp 2007 1848
imp 12392 89
imp 12393 89
imp 12391 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12390 12408
imp 12409 89
imp 12386 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
= 633 17
imp 12416 89
all 12417
imp 12418 89
imp 12419 191
= 25 127
imp 12421 89
all 12422
imp 12423 89
= 1033 590
imp 1796 1735
imp 12426 89
imp 12427 89
imp 12425 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12424 12442
imp 12443 89
imp 12420 12444
imp 12445 89
imp 12446 89
all 12447
= 902 17
imp 12449 89
all 12450
imp 12451 89
imp 12452 191
= 1033 761
imp 1503 1735
imp 12455 89
imp 12456 89
imp 12454 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 4741 12471
imp 12472 89
imp 12453 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
spec 12478 1 3843
= 1644 127
imp 12480 89
all 12481
imp 12482 89
imp 12483 191
= 128 634
imp 12485 89
all 12486
imp 12487 89
= 1467 903
imp 1685 2108
imp 12490 89
imp 12491 89
imp 12489 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12488 12506
imp 12507 89
imp 12484 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
= 902 369
imp 12514 89
all 12515
imp 12516 89
imp 12517 191
= 1912 761
imp 1503 1951
imp 12520 89
imp 12521 89
imp 12519 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 2811 12536
imp 12537 89
imp 12518 12538
imp 12539 89
imp 12540 89
all 12541
imp 11849 89
all 12543
imp 12544 89
spec 12545 6 3843
= 8774 435
imp 12547 89
all 12548
imp 12549 89
imp 12550 191
= 2228 844
imp 12552 89
all 12553
imp 12554 89
= 2678 1043
imp 8820 2820
imp 12557 89
imp 12558 89
imp 12556 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12555 12573
imp 12574 89
imp 12551 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12483 216
imp 1538 1692
imp 12582 89
imp 12583 89
imp 1685 12584
imp 12585 89
imp 12586 89
imp 12489 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12488 12601
imp 12602 89
imp 12581 12603
imp 12604 89
spec 12578 8 3843
= 8774 5
imp 12607 89
all 12608
imp 12609 89
imp 12610 8686
= 8 844
imp 12612 89
all 12613
imp 12614 89
= 892 1043
imp 965 8693
imp 12617 89
imp 12618 89
imp 8820 12619
imp 12620 89
imp 12621 89
imp 12616 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12615 12636
imp 12637 89
imp 12611 12638
imp 12639 89
subst 6521 112 168 3843 7076
= 902 112
imp 12642 89
all 12643
imp 12644 89
imp 12645 1461
= 113 435
imp 12647 89
all 12648
imp 12649 89
= 1771 761
imp 1503 1823
imp 12652 89
imp 12653 89
imp 12651 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12650 12668
imp 12669 89
imp 12646 12670
imp 12671 89
= 5495 127
imp 12673 89
all 12674
imp 12675 89
imp 12676 2170
= 128 583
imp 12678 89
all 12679
imp 12680 89
= 1467 794
imp 8751 2180
imp 12683 89
imp 12684 89
imp 12682 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12681 12699
imp 12700 89
imp 12677 12701
imp 12702 89
= 5495 632
imp 12704 89
all 12705
imp 12706 89
imp 12707 191
= 1578 794
imp 8751 1621
imp 12710 89
imp 12711 89
imp 12709 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 4799 12726
imp 12727 89
imp 12708 12728
imp 12729 89
= 8774 632
imp 12731 89
all 12732
imp 12733 89
imp 12734 12245
= 633 844
imp 12736 89
all 12737
imp 12738 89
= 1578 1043
* 59 7181
= 12741 17
imp 12742 89
imp 999 12743
imp 12744 89
imp 12745 89
imp 1614 12746
imp 12747 89
imp 12748 89
imp 8820 12749
imp 12750 89
imp 12751 89
imp 12740 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12739 12766
imp 12767 89
imp 12735 12768
imp 12769 89
imp 12730 12770
imp 12703 12771
= 1097 435
imp 12773 89
all 12774
imp 12775 89
imp 12776 1461
= 2228 590
imp 12778 89
all 12779
imp 12780 89
= 2678 894
imp 1147 2706
imp 12783 89
imp 12784 89
imp 12782 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12781 12799
imp 12800 89
imp 12777 12801
imp 12802 89
= 1097 634
imp 12804 89
all 12805
imp 12806 89
imp 12807 191
= 8784 894
imp 1147 8847
imp 12810 89
imp 12811 89
imp 12809 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 4869 12826
imp 12827 89
imp 12808 12828
imp 12829 89
= 8896 634
imp 12831 89
all 12832
imp 12833 89
imp 12834 216
= 902 938
imp 12836 89
all 12837
imp 12838 89
= 8784 1511
imp 8844 1692
imp 12841 89
imp 12842 89
imp 8931 12843
imp 12844 89
imp 12845 89
imp 12840 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12839 12860
imp 12861 89
imp 12835 12862
imp 12863 89
imp 12830 12864
imp 12803 12865
all 12866
spec 9264 17 9265
spec 12867 5 12868
spec 12772 1 12869
mp 12672 12870 3843
mp 12540 12871 3843
subst 12640 168 112 12641 12872
mp 12605 12606 12873
intro 12874
mp 12580 3843 12875
intro 12876
gen 12877
mp 12542 12546 12878
intro 12879
dne 12880
mp 12513 3843 12881
intro 12882
gen 12883
mp 12448 12479 12884
intro 12885
dne 12886
mp 12415 3843 12887
intro 12888
gen 12889
mp 196 12381 12890
intro 12891
dne 12892
mp 12240 3843 12893
intro 12894
+ 270 1
= 12896 5
imp 12897 89
all 12898
imp 12899 89
imp 12900 1231
= 8 168
imp 12902 89
all 12903
imp 12904 89
= 892 634
= 169 1511
imp 12907 89
all 12908
imp 12909 89
imp 12910 286
all 12911
all 12912
* 9016 5
s 12914
= 902 12915
imp 12916 89
all 12917
imp 12918 89
* 1 12915
+ 12920 435
= 17 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12919 12926
imp 12927 89
imp 12928 89
imp 12913 12929
imp 12930 89
imp 12931 89
imp 247 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 1880
imp 12941 89
imp 12942 89
imp 12906 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12905 12957
imp 12958 89
imp 12901 12959
imp 12960 89
spec 12238 51 3843
= 12182 5
imp 12963 89
all 12964
imp 12965 89
imp 12966 1231
= 8 369
imp 12968 89
all 12969
imp 12970 89
= 892 844
imp 12216 1880
imp 12973 89
imp 12974 89
imp 12972 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12971 12989
imp 12990 89
imp 12967 12991
imp 12992 89
spec 1312 6 3843
subst 12993 0 1 12368 12994
mp 12961 12962 12995
intro 12996
mp 12240 3843 12997
intro 12998
mp 192 12895 12999
intro 13000
dne 13001
gen 13002
intro 13003
gen 13004
mp 12243 12379 13005
mp 2042 12180 13006
intro 13007
= 112 17
imp 13009 89
= 17 112
imp 13011 89
imp 5805 89
= 633 5
imp 13014 89
all 13015
imp 13016 89
imp 13013 13017
imp 706 13018
spec 210 17 3843
spec 13019 112 13020
mp 1770 13021 9517
subst 9380 17 112 3843 9445
mp 13009 3843 13023
intro 13024
mp 13012 13022 13025
+ 632 5
= 13027 435
imp 13028 9148
+ 634 17
= 13030 583
imp 13031 9206
all 13032
= 4640 590
= 9017 938
imp 13035 89
all 13036
imp 13037 89
imp 13038 216
= 1097 903
imp 13040 89
all 13041
imp 13042 89
= 7201 1476
imp 7237 1692
imp 13045 89
imp 13046 89
imp 9051 13047
imp 13048 89
imp 13049 89
imp 13044 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13043 13064
imp 13065 89
imp 13039 13066
imp 13067 89
imp 7261 13068
imp 6552 13069
imp 13034 13070
all 13071
all 13072
= 1455 761
= 6440 127
imp 13075 89
all 13076
imp 13077 89
imp 13078 1461
= 128 794
imp 13080 89
all 13081
imp 13082 89
= 1467 1156
imp 6474 1547
imp 13085 89
imp 13086 89
imp 13084 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13083 13101
imp 13102 89
imp 13079 13103
imp 13104 89
= 6440 632
imp 13106 89
all 13107
imp 13108 89
imp 13109 191
= 633 794
imp 13111 89
all 13112
imp 13113 89
= 1578 1156
imp 6474 1621
imp 13116 89
imp 13117 89
imp 13115 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13114 13132
imp 13133 89
imp 13110 13134
imp 13135 89
= 10122 632
imp 13137 89
all 13138
imp 13139 89
imp 13140 216
= 633 1043
imp 13142 89
all 13143
imp 13144 89
= 1578 1157
imp 10157 1695
imp 13147 89
imp 13148 89
imp 13146 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13145 13163
imp 13164 89
imp 13141 13165
imp 13166 89
imp 13136 13167
imp 13105 13168
imp 13074 13169
all 13170
all 13171
all 13172
spec 1723 127 3843
spec 13173 112 13174
spec 13073 1 13175
spec 13033 17 13176
spec 13029 5 13177
mp 1908 13178 3843
mp 2201 13179 3843
mp 2226 13180 3843
mp 8717 3843 13181
intro 13182
gen 13183
mp 1910 13026 13184
intro 13185
dne 13186
mp 2031 3843 13187
intro 13188
= 1 18
= 13 51
= 736 112
imp 13192 89
all 13193
imp 13194 89
imp 13195 1231
= 113 112
imp 13197 89
all 13198
imp 13199 89
= 1771 583
imp 1820 1288
imp 13202 89
imp 13203 89
imp 1070 13204
imp 13205 89
imp 13206 89
imp 13201 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13200 13221
imp 13222 89
imp 13196 13223
imp 13224 89
imp 13195 1461
imp 1070 1823
imp 13227 89
imp 13228 89
imp 13201 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13200 13243
imp 13244 89
imp 13226 13245
imp 13246 89
= 633 127
imp 13248 89
all 13249
imp 13250 89
imp 13251 2170
= 128 127
imp 13253 89
all 13254
imp 13255 89
= 1467 590
imp 1796 2180
imp 13258 89
imp 13259 89
imp 13257 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13256 13274
imp 13275 89
imp 13252 13276
imp 13277 89
imp 13251 191
imp 1796 2108
imp 13280 89
imp 13281 89
imp 13257 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13256 13296
imp 13297 89
imp 13279 13298
imp 13299 89
imp 13300 5544
imp 13278 13301
= 902 435
imp 13303 89
all 13304
imp 13305 89
imp 13306 1461
= 2228 435
imp 13308 89
all 13309
imp 13310 89
= 2678 761
imp 1503 2706
imp 13313 89
imp 13314 89
imp 13312 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13311 13329
imp 13330 89
imp 13307 13331
imp 13332 89
imp 13306 191
imp 1503 2820
imp 13335 89
imp 13336 89
imp 13312 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13311 13351
imp 13352 89
imp 13334 13353
imp 13354 89
imp 13355 104
imp 13333 13356
all 13357
= 5495 112
imp 13359 89
all 13360
imp 13361 89
imp 13362 1461
= 113 583
imp 13364 89
all 13365
imp 13366 89
= 1771 794
imp 8751 1823
imp 13369 89
imp 13370 89
imp 13368 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13367 13385
imp 13386 89
imp 13363 13387
imp 13388 89
imp 13362 191
imp 8751 1848
imp 13391 89
imp 13392 89
imp 13368 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13367 13407
imp 13408 89
imp 13390 13409
imp 13410 89
imp 13411 104
imp 13389 13412
all 13413
all 13414
spec 1874 17 3843
spec 13415 17 13416
spec 13358 5 13417
spec 13302 51 13418
subst 2513 112 17 3843 3843
mp 13247 13419 13420
spec 1901 17 3843
mp 13225 13421 13422
subst 5494 5 51 13423 5580
= 302 51
imp 1642 191
imp 1572 13426
spec 11852 168 11853
spec 13427 1 13428
= 7 632
imp 13430 89
all 13431
imp 13432 89
subst 6521 112 17 3843 7076
spec 92 168 3843
subst 13433 17 112 13434 13435
mp 1906 13429 13436
mp 1972 13437 3843
subst 5583 1 0 13438 5694
add0 51
law 13440
subst 13425 0 1 13439 13441
subst 13191 51 5 13424 13442
refl 8
law 13444
subst 13190 8 51 13443 13445
imp 13433 1231
= 1578 127
imp 1614 1288
imp 13449 89
imp 13450 89
imp 1258 13451
imp 13452 89
imp 13453 89
imp 13448 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13017 13468
imp 13469 89
imp 13447 13470
imp 13471 89
= 369 193
refl 168
law 13474
subst 13473 17 112 13434 13475
spec 1901 168 3843
subst 13472 168 369 13476 13477
subst 11883 51 8 13446 13478
mp 2031 3843 13479
intro 13480
mp 13010 13189 13481
intro 13482
dne 13483
mp 2031 3843 13484
intro 13485
= 13 0
= 2 0
= 113 369
imp 13489 89
all 13490
imp 13491 89
imp 706 9512
imp 1460 13493
imp 108 8504
imp 11822 13495
all 13496
spec 125 369 3843
spec 13497 17 13498
spec 13494 168 13499
mp 1765 13500 3843
spec 102 17 3843
mp 13492 13501 13502
mp 1906 13429 13503
mp 1972 13504 3843
subst 5583 1 0 13505 5694
add0 0
law 13507
subst 13488 0 1 13506 13508
subst 13487 0 5 11858 13509
subst 13190 8 0 13510 13445
= 1644 5
imp 13512 89
all 13513
imp 13514 89
imp 13515 890
= 8 634
imp 13517 89
all 13518
imp 13519 89
= 892 903
imp 1685 1008
imp 13522 89
imp 13523 89
imp 13521 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13520 13538
imp 13539 89
imp 13516 13540
imp 13541 89
imp 13515 13542
spec 1031 369 3843
spec 13543 168 13544
mp 1977 13545 11930
subst 11883 0 8 13511 13546
mp 2031 3843 13547
intro 13548
mp 9508 13486 13549
intro 13550
dne 13551
intro 13552
intro 13553
gen 13554
gen 13555
gen 13556
gen 13557
mp 2037 13008 13558
intro 13559
spec 888 1 3843
= 169 17
imp 13562 89
all 13563
imp 13564 89
imp 13565 1231
= 25 17
imp 13567 89
all 13568
imp 13569 89
= 1033 435
imp 1094 1288
imp 13572 89
imp 13573 89
imp 930 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13570 13591
imp 13592 89
imp 13566 13593
imp 13594 89
* 52 51
= 13596 1
= 6290 5
= 11944 17
= 1283 5
imp 13600 13225
imp 1341 13601
imp 1437 13602
imp 1437 13603
imp 13599 13604
= 4703 112
= 902 974
imp 13607 89
all 13608
imp 13609 89
+ 979 435
= 17 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13610 13616
imp 13617 89
imp 13618 89
imp 972 13619
imp 13620 89
imp 13621 89
imp 247 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13251 1231
imp 1538 1288
imp 13632 89
imp 13633 89
imp 1796 13634
imp 13635 89
imp 13636 89
imp 13257 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13256 13651
imp 13652 89
imp 13631 13653
imp 13654 89
imp 1284 13655
imp 1341 13656
imp 2104 13657
imp 13630 13658
imp 13606 13659
all 13660
= 4705 127
imp 13306 1231
imp 2703 1288
imp 13664 89
imp 13665 89
imp 1503 13666
imp 13667 89
imp 13668 89
imp 13312 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13311 13683
imp 13684 89
imp 13663 13685
imp 13686 89
imp 1284 13687
imp 1341 13688
imp 965 13689
imp 1258 13690
imp 13662 13691
all 13692
all 13693
= 5495 583
imp 13695 89
all 13696
imp 13697 89
imp 13698 1231
= 1104 583
imp 13700 89
all 13701
imp 13702 89
= 1109 794
imp 1184 1288
imp 13705 89
imp 13706 89
imp 8751 13707
imp 13708 89
imp 13709 89
imp 13704 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13703 13724
imp 13725 89
imp 13699 13726
imp 13727 89
imp 1284 13728
imp 999 13729
imp 1094 13730
imp 930 13731
imp 13571 13732
all 13733
all 13734
all 13735
= 1097 590
imp 13737 89
all 13738
imp 13739 89
imp 13740 1102
= 2582 590
imp 13742 89
all 13743
imp 13744 89
= 2587 894
imp 2612 1190
imp 13747 89
imp 13748 89
imp 1147 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13745 13766
imp 13767 89
imp 13741 13768
imp 13769 89
imp 1096 13770
imp 999 13771
imp 1820 13772
imp 1070 13773
imp 13201 13774
all 13775
all 13776
all 13777
all 13778
= 6346 583
imp 13780 89
all 13781
imp 13782 89
imp 13783 1102
= 1104 761
imp 13785 89
all 13786
imp 13787 89
= 1109 1035
imp 6380 1193
imp 13790 89
imp 13791 89
imp 13789 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13788 13806
imp 13807 89
imp 13784 13808
imp 13809 89
imp 1096 13810
imp 999 13811
imp 1094 13812
imp 1796 13813
imp 12425 13814
all 13815
all 13816
all 13817
all 13818
all 13819
spec 1225 5 3843
spec 13820 5 13821
spec 13779 51 13822
spec 13736 0 13823
spec 13694 1 13824
spec 13661 1 13825
spec 13605 51 13826
add0 5
law 13828
mp 13598 13827 13829
mp 843 13830 3843
mp 843 13831 3843
mp 301 13832 3843
* 7804 51
= 13834 1
= 13834 52
refl 13596
law 13837
subst 13836 52 1 7808 13838
subst 13835 52 1 7808 13839
mp 13597 13833 13840
mp 13595 3843 13841
intro 13842
gen 13843
mp 887 13561 13844
intro 13845
dne 13846
gen 13847
mp 1902 13560 13848
intro 13849
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 13854 13855
* 590 193
= 13857 13854
= 590 583
imp 13858 13859
* 761 193
= 13861 221
= 761 5
imp 13862 13863
all 13864
spec 229 583 3843
spec 13865 435 13866
spec 13860 1 13867
= 7847 7842
* 590 419
= 13870 1
* 435 69
= 127 1
* 69 435
* 419 583
= 13875 1
* 583 419
= 1 13877
= 13877 1
= 13877 7842
refl 13872
law 13881
subst 13880 69 7084 7104 13882
subst 13879 9646 9632 9815 13883
subst 13878 13872 9632 13884 13882
= 13875 7739
refl 13874
law 13887
subst 13886 69 7084 7104 13888
subst 13876 9904 9632 9950 13889
subst 13876 9632 13872 13885 13890
= 1 13875
imp 6720 10127
imp 3659 10163
imp 13894 89
imp 13895 89
imp 6474 13896
imp 13897 89
imp 13898 89
imp 6726 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 6725 13913
imp 13914 89
imp 13893 13915
imp 13916 89
imp 6557 10193
imp 5131 10229
imp 13919 89
imp 13920 89
imp 6587 13921
imp 13922 89
imp 13923 89
imp 6563 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 6562 13938
imp 13939 89
imp 13918 13940
imp 13941 89
* 324 583
= 13943 127
imp 9542 13944
imp 10931 13945
imp 11124 13946
imp 11100 13947
imp 13942 13948
imp 6627 10296
imp 5238 10343
imp 13951 89
imp 13952 89
imp 6657 13953
imp 13954 89
imp 13955 89
imp 6633 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 6632 13970
imp 13971 89
imp 13950 13972
imp 13973 89
= 5585 435
imp 5543 13975
imp 1184 13976
imp 11182 13977
imp 11158 13978
imp 13974 13979
all 13980
imp 6756 10409
imp 5347 10481
imp 13983 89
imp 13984 89
imp 6798 13985
imp 13986 89
imp 13987 89
imp 6762 13988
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
imp 13999 89
all 14000
imp 14001 89
imp 6761 14002
imp 14003 89
imp 13982 14004
imp 14005 89
imp 2612 10508
imp 6380 14007
imp 11216 14008
imp 14006 14009
all 14010
all 14011
imp 6842 10520
imp 6910 10593
imp 14014 89
imp 14015 89
imp 6886 14016
imp 14017 89
imp 14018 89
imp 6850 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 6848 14033
imp 14034 89
imp 14013 14035
imp 14036 89
imp 3659 10618
imp 6474 14038
imp 6726 14039
imp 14037 14040
all 14041
all 14042
all 14043
spec 11331 435 11408
spec 14044 127 14045
spec 14012 112 14046
spec 13981 17 14047
spec 13949 5 14048
mp 13917 14049 3843
mp 11049 14050 3843
mp 10931 14051 3843
mp 1796 14052 3843
mp 965 14053 3843
subst 13892 13874 112 14054 13888
subst 13873 13874 13872 13891 14055
subst 11544 112 13872 14056 11418
= 1 9620
subst 14058 9617 11423 11551 11549
= 13870 7847
* 583 69
refl 14061
law 14062
subst 14060 69 7084 7104 14063
subst 13871 11588 11423 11721 14064
subst 13871 11423 9617 14059 14065
subst 13871 9617 13872 14057 14066
subst 13869 69 193 3843 14067
mp 13856 13868 14068
mp 13853 3843 14069
intro 14070
gen 14071
mp 9554 9589 14072
intro 14073
dne 14074
mp 13852 3843 14075
intro 14076
gen 14077
mp 4794 4795 14078
intro 14079
dne 14080
mp 13851 3843 14081
intro 14082
gen 14083
mp 9544 9545 14084
intro 14085
dne 14086
mp 13009 3843 14087
intro 14088
gen 14089
mp 9544 9545 14090
intro 14091
dne 14092
mp 37 3843 14093
intro 14094
gen 14095
mp 1769 9517 14096
intro 14097
dne 14098
mp 104 3843 14099
intro 14100
spec 11818 1 11854
mp 1765 14102 3843
mp 1869 14103 3843
subst 5583 1 0 14104 5694
subst 5544 0 1 14105 11857
mp 104 3843 14106
intro 14107
mp 9508 14101 14108
intro 14109
dne 14110
intro 14111
intro 14112
gen 14113
gen 14114
gen 14115
gen 14116
mp 1875 13850 14117
intro 14118
mp 1732 3843 3843
intro 14120
intro 14121
mp 1755 3843 14122
intro 14123
dne 14124
mp 1731 14125 3843
intro 14126
intro 14127
gen 14128
gen 14129
gen 14130
mp 1761 14119 14131
intro 14132
imp 1368 315
all 14134
imp 1726 14135
all 14136
imp 1341 315
all 14138
ind 1726
spec 1343 1 3843
mp 1341 14141 3843
subst 5583 1 51 14142 5694
spec 306 0 3843
subst 315 51 1 14143 14144
intro 14145
gen 14146
mp 14139 14140 14147
= 169 938
imp 14149 89
all 14150
imp 14151 89
imp 14152 286
all 14153
all 14154
* 1643 5
s 14156
= 736 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 112
= 17 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
imp 14170 89
imp 14155 14171
imp 14172 89
imp 14173 89
imp 247 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
= 5 374
imp 14183 89
imp 999 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14182 14189
spec 1412 5 3843
spec 14190 1 14191
mp 1368 14192 3843
subst 5494 5 1403 3843 5580
= 302 369
imp 14195 89
all 14196
imp 14197 89
= 302 632
imp 14199 89
all 14200
imp 14201 89
= 302 639
imp 14203 89
all 14204
imp 14205 89
imp 315 14206
imp 14202 14207
spec 322 168 3843
spec 14208 1 14209
spec 306 17 3843
mp 14198 14210 14211
imp 999 315
spec 14213 1 3843
mp 1402 14214 3843
mp 315 14212 14215
subst 315 1403 5 14194 14216
intro 14217
mp 1404 3843 3843
intro 14219
intro 14220
mp 1406 3843 14221
intro 14222
dne 14223
mp 1404 14218 14224
intro 14225
mp 1402 3843 3843
intro 14227
intro 14228
mp 1406 3843 14229
intro 14230
dne 14231
mp 1402 14226 14232
intro 14233
mp 1407 14234 3843
mp 311 3843 14235
intro 14236
gen 14237
mp 1409 14193 14238
intro 14239
dne 14240
intro 14241
gen 14242
intro 14243
gen 14244
mp 14137 14148 14245
mp 1727 14133 14246
intro 14247
imp 8778 8686
imp 8844 8693
imp 14250 89
imp 14251 89
imp 8820 14252
imp 14253 89
imp 14254 89
imp 8785 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 8783 14269
imp 14270 89
imp 14249 14271
imp 14272 89
imp 8900 3865
* 59 2565
= 14275 17
imp 14276 89
imp 999 14277
imp 14278 89
imp 14279 89
imp 8955 14280
imp 14281 89
imp 14282 89
imp 8931 14283
imp 14284 89
imp 14285 89
imp 8907 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 8905 14300
imp 14301 89
imp 14274 14302
imp 14303 89
imp 13038 12304
* 59 2560
= 14306 17
imp 14307 89
imp 999 14308
imp 14309 89
imp 14310 89
imp 7237 14311
imp 14312 89
imp 14313 89
imp 9051 14314
imp 14315 89
imp 14316 89
imp 13044 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 13043 14331
imp 14332 89
imp 14305 14333
imp 14334 89
* 634 1
* 973 14336
* 14337 892
= 14338 9626
s 9623
+ 14340 1
= 14341 12915
imp 14342 89
all 14343
imp 14344 89
+ 12920 9623
= 17 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14345 14351
imp 14352 89
imp 14353 89
imp 12913 14354
imp 14355 89
imp 14356 89
imp 247 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
s 9624
+ 14366 1
= 14367 1923
imp 14368 89
all 14369
imp 14370 89
+ 1928 9624
= 17 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14371 14377
imp 14378 89
imp 14379 89
imp 1920 14380
imp 14381 89
imp 14382 89
imp 247 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
+ 844 634
= 14392 938
+ 938 844
= 14394 903
= 736 1923
imp 14396 89
all 14397
imp 14398 89
+ 1928 112
= 17 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14399 14405
imp 14406 89
imp 14407 89
imp 1920 14408
imp 14409 89
imp 14410 89
imp 247 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
* 9626 1
* 14420 1686
= 14421 9623
= 1686 0
imp 10126 14423
* 59 2874
= 14425 17
imp 14426 89
imp 999 14427
imp 14428 89
imp 14429 89
imp 7329 14430
imp 14431 89
imp 14432 89
imp 10157 14433
imp 14434 89
imp 14435 89
imp 10133 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 10132 14450
imp 14451 89
imp 14424 14452
imp 14453 89
imp 14422 14454
imp 14419 14455
imp 10092 14456
imp 10119 14457
imp 14395 14458
+ 903 938
= 14460 1043
= 736 1589
imp 14462 89
all 14463
imp 14464 89
+ 1594 112
= 17 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14465 14471
imp 14472 89
imp 14473 89
imp 1586 14474
imp 14475 89
imp 14476 89
imp 247 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
= 8688 9624
= 2654 0
imp 10192 14487
* 59 3093
= 14489 17
imp 14490 89
imp 999 14491
imp 14492 89
imp 14493 89
imp 7437 14494
imp 14495 89
imp 14496 89
imp 10223 14497
imp 14498 89
imp 14499 89
imp 10199 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 10198 14514
imp 14515 89
imp 14488 14516
imp 14517 89
imp 14486 14518
imp 14485 14519
imp 8844 14520
imp 10282 14521
imp 14461 14522
all 14523
+ 1043 903
= 14525 1511
= 736 1660
imp 14527 89
all 14528
imp 14529 89
+ 1665 112
= 17 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 14530 14536
imp 14537 89
imp 14538 89
imp 1657 14539
imp 14540 89
imp 14541 89
imp 247 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
= 2565 0
imp 10295 14551
* 59 3274
= 14553 17
imp 14554 89
imp 999 14555
imp 14556 89
imp 14557 89
imp 7547 14558
imp 14559 89
imp 14560 89
imp 10337 14561
imp 14562 89
imp 14563 89
imp 10302 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 10301 14578
imp 14579 89
imp 14552 14580
imp 14581 89
imp 14276 14582
imp 14550 14583
imp 8955 14584
imp 8931 14585
imp 14526 14586
all 14587
all 14588
= 2560 0
imp 10408 14590
* 59 2884
= 14592 17
imp 14593 89
imp 999 14594
imp 14595 89
imp 14596 89
imp 10475 14597
imp 14598 89
imp 14599 89
imp 10451 14600
imp 14601 89
imp 14602 89
imp 10416 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 10414 14617
imp 14618 89
imp 14591 14619
imp 14620 89
imp 14307 14621
imp 999 14622
imp 7237 14623
imp 9051 14624
imp 13044 14625
all 14626
all 14627
all 14628
imp 10519 1102
imp 10587 1190
imp 14631 89
imp 14632 89
imp 10563 14633
imp 14634 89
imp 14635 89
imp 10527 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 10525 14650
imp 14651 89
imp 14630 14652
imp 14653 89
imp 1096 14654
imp 999 14655
imp 7329 14656
imp 10157 14657
imp 10133 14658
all 14659
all 14660
all 14661
all 14662
= 1033 1120
= 10626 583
imp 14665 89
all 14666
imp 14667 89
imp 14668 1102
= 1104 3632
imp 14670 89
all 14671
imp 14672 89
= 1109 5320
imp 10673 1193
imp 14675 89
imp 14676 89
imp 14674 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14673 14691
imp 14692 89
imp 14669 14693
imp 14694 89
imp 1096 14695
imp 999 14696
imp 1094 14697
imp 10223 14698
imp 14664 14699
all 14700
all 14701
all 14702
all 14703
all 14704
spec 1225 938 3843
spec 14705 844 14706
spec 14663 892 14707
spec 14629 634 14708
spec 14589 9626 14709
spec 14524 973 14710
spec 14459 14336 14711
= 14394 1
s 4361
s 4356
= 14715 193
refl 14714
law 14717
subst 14716 4361 590 3843 14718
+ 435 583
+ 51 14720
+ 51 14721
= 1 14715
= 14715 1
+ 14721 51
+ 583 590
+ 51 14726
+ 14727 51
= 14728 1
+ 14720 51
+ 51 14730
+ 14726 51
+ 51 14732
= 14733 302
= 14732 1
+ 435 7698
+ 583 302
+ 51 1104
= 14737 14738
+ 590 8
+ 5 2582
= 14740 14741
all 14742
spec 34 435 3843
spec 14743 51 14744
spec 14739 583 14745
+ 435 2284
+ 583 2968
= 14748 1104
refl 14747
law 14750
subst 14749 2284 7698 7704 14751
+ 14726 1
+ 583 2582
= 14753 14754
+ 9823 1
= 14756 14740
all 14757
spec 23 435 3843
spec 14758 583 14759
spec 14755 51 14760
subst 14735 14747 14736 14752 14761
subst 14735 14736 14721 14746 14762
refl 14731
law 14764
subst 14734 14730 14721 14763 14765
+ 14727 1
+ 51 14753
= 14767 14768
spec 4693 14720 4694
spec 14769 51 14770
subst 14729 14731 14722 14766 14771
s 14721
= 1 14728
+ 14721 0
s 14775
+ 14727 0
s 14777
= 14778 193
add0 14721
law 14780
refl 14776
law 14782
subst 14779 14775 14721 14781 14783
addS 14721 0
law 14785
subst 14729 14776 14773 14784 14786
refl 14725
law 14788
subst 14774 14725 14773 14787 14789
= 4356 1
+ 7698 435
+ 7800 583
= 14793 1
+ 51 2654
+ 51 2565
= 14796 302
spec 7702 435 7703
refl 14795
law 14799
subst 14797 2654 14720 14798 14800
+ 7800 1
+ 51 2582
= 14802 14803
spec 4693 583 4694
spec 14804 435 14805
subst 14794 14795 14721 14801 14806
+ 1 583
= 4356 14808
refl 4361
law 14810
subst 14809 844 7698 7722 14811
subst 14791 14792 14721 14807 14812
subst 14716 4361 14721 14813 14718
subst 14724 14773 14725 14790 14814
subst 14724 14725 14722 14772 14815
subst 14723 14714 14722 14816 14718
+ 51 435
+ 7698 14818
+ 7800 7698
= 14820 1
+ 583 14818
+ 51 14822
+ 590 7698
+ 51 14824
= 14825 302
= 14824 1
+ 590 302
= 14828 14803
+ 761 8
+ 5 3618
= 14830 14831
all 14832
spec 34 583 3843
spec 14833 51 14834
spec 14829 435 14835
subst 14827 14795 14721 14801 14836
refl 14823
law 14838
subst 14826 14822 14721 14837 14839
spec 14804 14818 14805
subst 14821 14823 14722 14840 14841
+ 7698 634
+ 7800 844
= 14844 14802
= 844 1
= 1104 14808
spec 15 435 3843
spec 14847 51 14848
= 1 2284
= 2284 1
+ 435 0
s 14852
= 7707 193
add0 435
law 14855
refl 14853
law 14857
subst 14854 14852 435 14856 14858
addS 435 0
law 14860
subst 14851 14853 634 14859 14861
refl 2997
law 14863
subst 14850 2997 634 14862 14864
subst 14846 2997 14818 14849 14865
refl 14843
law 14867
subst 14845 634 14818 14866 14868
+ 1 844
= 14394 14870
refl 14392
law 14872
subst 14871 844 7698 7722 14873
subst 14713 14843 14819 14869 14874
subst 14713 14819 14722 14842 14875
subst 14713 14722 14714 14817 14876
subst 14713 14714 938 14719 14877
mp 14393 14712 14878
mp 10092 14879 11042
spec 8427 5 8428
mp 1820 14881 3843
mp 14391 14880 14882
* 1043 112
s 14884
+ 14885 1
= 14886 1923
imp 14887 89
all 14888
imp 14889 89
+ 1928 14884
= 17 14891
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 14890 14896
imp 14897 89
imp 14898 89
imp 1920 14899
imp 14900 89
imp 14901 89
imp 247 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 5543 14910
spec 884 435 3843
spec 14911 1 14912
mp 9542 14913 3843
mp 14365 14883 14914
* 9626 973
* 14916 1686
= 14917 1
* 5 14336
* 14919 127
* 844 14920
* 973 1
* 14922 112
* 634 14923
+ 14921 14924
* 17 973
* 14926 435
* 938 14927
* 9627 127
* 844 14929
+ 14928 14930
= 14931 1
* 634 17
+ 6503 14933
* 844 112
+ 6505 14935
= 14936 8490
= 1 761
= 1 4356
subst 14939 4361 590 3843 14811
refl 590
law 14941
subst 14938 590 4361 14940 14942
= 14936 1
+ 6518 7735
+ 17 14945
+ 17 14946
* 14714 17
* 14715 112
= 1 14949
= 14949 1
* 14722 17
+ 51 14727
* 14953 112
= 14954 1
* 14721 17
+ 7886 14956
* 14727 112
+ 7889 14958
= 14959 1
+ 17 14956
+ 112 14958
= 14962 113
= 14958 1
* 14720 17
+ 7886 14965
* 14726 112
+ 7889 14967
= 14968 1
+ 17 14965
+ 112 14967
= 14971 113
= 14967 1
+ 7146 7887
+ 9680 7890
= 14975 1
+ 6518 7887
+ 9654 7890
+ 9654 1
= 14978 14979
refl 14977
law 14981
subst 14980 7887 7735 7896 14982
= 14975 7900
refl 14974
law 14985
subst 14984 7146 6518 9686 14986
subst 14976 14977 14945 14983 14987
* 14726 1
+ 7842 7847
= 14989 14990
spec 9827 583 9828
spec 14991 17 14992
subst 14973 14974 14945 14988 14993
refl 14970
law 14995
subst 14972 14965 14945 14994 14996
+ 1 14967
= 14968 14998
refl 14966
law 15000
subst 14999 7886 17 7902 15001
subst 14969 14970 14946 14997 15002
* 14727 1
+ 55 14989
= 15004 15005
spec 7913 14720 7914
spec 15006 17 15007
subst 14964 14966 14946 15003 15008
refl 14961
law 15010
subst 14963 14956 14946 15009 15011
+ 1 14958
= 14959 15013
refl 14957
law 15015
subst 15014 7886 17 7902 15016
subst 14960 14961 14947 15012 15017
* 14953 1
+ 55 15004
= 15019 15020
spec 7913 14721 7914
spec 15021 17 15022
subst 14955 14957 14947 15018 15023
= 14949 7101
refl 14948
law 15026
subst 15025 14714 14722 14816 15027
subst 14951 14952 14947 15024 15028
subst 14950 14948 14947 15029 15027
+ 17 6518
+ 7827 15031
+ 112 9654
+ 7830 15033
= 15034 1
+ 7735 15031
+ 17 15036
+ 7829 15033
+ 112 15038
= 15039 113
= 15038 1
+ 7735 6518
+ 17 15042
+ 7829 9654
+ 112 15044
= 15045 113
+ 7829 1
+ 1 7829
= 15047 15048
spec 15 7735 3843
spec 15049 6518 15050
refl 15043
law 15052
subst 15046 15042 14945 15051 15053
+ 7829 113
+ 112 15047
= 15055 15056
* 127 761
+ 15058 8
+ 15058 1
+ 5 15060
= 15059 15061
all 15062
spec 34 7735 3843
spec 15063 17 15064
spec 15057 6518 15065
subst 15041 15043 14946 15054 15066
refl 15037
law 15068
subst 15040 15036 14946 15067 15069
+ 7830 1
= 15071 15056
+ 3386 1
= 15073 8578
all 15074
spec 23 17 3843
spec 15075 7735 15076
spec 15072 15031 15077
subst 15035 15037 14947 15070 15078
+ 7827 14933
+ 7830 14935
= 15081 15071
= 14935 1
* 14818 17
* 7698 112
= 15085 1
+ 7886 7146
+ 7889 9680
= 15088 1
+ 17 7146
+ 112 9680
= 15091 113
refl 15090
law 15093
subst 15092 7146 6518 9686 15094
+ 1 9680
= 15088 15096
refl 15087
law 15098
subst 15097 7886 17 7902 15099
subst 15089 15090 15031 15095 15100
* 7698 1
+ 55 7842
= 15102 15103
spec 7913 435 7914
spec 15104 17 15105
subst 15086 15087 15031 15101 15106
= 14935 7101
refl 14933
law 15109
subst 15108 634 14818 14866 15110
subst 15083 15084 15031 15107 15111
refl 15080
law 15113
subst 15082 14933 15031 15112 15114
+ 1 14935
= 14936 15116
refl 14934
law 15118
subst 15117 6503 7827 7922 15119
subst 14944 15080 15032 15115 15120
subst 14944 15032 14947 15079 15121
subst 14944 14947 14948 15030 15122
subst 14937 4361 590 14943 15123
* 938 1
+ 15125 14930
= 15126 14936
= 1 14927
+ 583 634
= 15129 590
imp 6525 1102
imp 6380 13749
imp 15132 89
imp 15133 89
imp 6531 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 6530 15148
imp 15149 89
imp 15131 15150
imp 15151 89
+ 590 844
= 15153 761
* 70 435
= 15155 112
imp 14419 15156
imp 1796 15157
imp 10931 15158
imp 15154 15159
imp 13917 15160
+ 761 938
= 15162 794
= 2172 127
imp 14485 15164
imp 2703 15165
imp 11124 15166
imp 15163 15167
imp 13942 15168
all 15169
+ 794 903
= 15171 894
imp 14550 5586
imp 1184 15173
imp 1147 15174
imp 15172 15175
imp 13974 15176
all 15177
all 15178
imp 999 1186
imp 2612 15180
imp 6380 15181
imp 6531 15182
imp 14006 15183
all 15184
all 15185
all 15186
imp 6842 1102
imp 6910 1190
imp 15189 89
imp 15190 89
imp 6886 15191
imp 15192 89
imp 15193 89
imp 6850 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 6848 15208
imp 15209 89
imp 15188 15210
imp 15211 89
imp 3659 1443
imp 6474 15213
imp 6726 15214
imp 15212 15215
all 15216
all 15217
all 15218
all 15219
imp 6955 1102
imp 6997 1193
imp 15222 89
imp 15223 89
imp 6961 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 6960 15238
imp 15239 89
imp 15221 15240
imp 15241 89
= 1033 1119
imp 6587 1444
imp 15243 15244
imp 15242 15245
all 15246
all 15247
all 15248
all 15249
all 15250
spec 1453 590 3843
spec 15251 583 15252
spec 15220 127 15253
spec 15187 634 15254
spec 15179 17 15255
spec 15170 5 15256
spec 15161 14336 15257
mp 15152 15258 3843
= 15153 1
subst 14939 4361 14721 14813 14811
= 15153 2582
refl 15129
law 15263
subst 15262 634 14818 14866 15264
subst 15260 14822 14721 14837 15265
subst 15260 14721 4361 15261 15266
subst 15260 4361 590 3843 15267
mp 15130 15259 15268
mp 1796 15269 3843
mp 1820 15270 3843
mp 14365 15271 14914
refl 14920
law 15273
subst 15128 14920 17 15272 15274
* 844 1
+ 6505 15276
= 15277 14936
= 1 14929
= 4361 590
imp 7195 2956
imp 7237 5590
imp 15282 89
imp 15283 89
imp 6380 15284
imp 15285 89
imp 15286 89
imp 7202 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 7200 15301
imp 15302 89
imp 15281 15303
imp 15304 89
imp 7287 1102
imp 7329 1190
imp 15307 89
imp 15308 89
imp 6474 15309
imp 15310 89
imp 15311 89
imp 7294 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 7292 15326
imp 15327 89
imp 15306 15328
imp 15329 89
= 4356 761
* 14420 127
= 15332 112
imp 5543 15333
imp 10092 15334
imp 10931 15335
imp 15331 15336
imp 15330 15337
imp 7395 10127
imp 7437 10163
imp 15340 89
imp 15341 89
imp 6587 15342
imp 15343 89
imp 15344 89
imp 7402 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 7400 15359
imp 15360 89
imp 15339 15361
imp 15362 89
= 4389 794
= 1539 127
imp 5570 15365
imp 8844 15366
imp 11124 15367
imp 15364 15368
imp 15363 15369
all 15370
imp 7505 10193
imp 7547 10229
imp 15373 89
imp 15374 89
imp 6657 15375
imp 15376 89
imp 15377 89
imp 7512 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 7510 15392
imp 15393 89
imp 15372 15394
imp 15395 89
= 4479 894
imp 11011 2173
imp 8955 15398
imp 1147 15399
imp 15397 15400
imp 15396 15401
all 15402
all 15403
= 6752 1476
imp 15405 89
all 15406
imp 15407 89
imp 15408 10296
= 6623 1156
imp 15410 89
all 15411
imp 15412 89
= 10415 1111
imp 10475 10343
imp 15415 89
imp 15416 89
imp 6798 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15413 15434
imp 15435 89
imp 15409 15436
imp 15437 89
imp 999 5586
imp 7237 15439
imp 6380 15440
imp 7202 15441
imp 15438 15442
all 15443
all 15444
all 15445
= 6838 1157
imp 15447 89
all 15448
imp 15449 89
imp 15450 1102
= 6752 1119
imp 15452 89
all 15453
imp 15454 89
= 10526 3276
imp 6886 14633
imp 15457 89
imp 15458 89
imp 15456 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15455 15473
imp 15474 89
imp 15451 15475
imp 15476 89
imp 7329 1443
imp 6474 15478
imp 7294 15479
imp 15477 15480
all 15481
all 15482
all 15483
all 15484
spec 15251 844 15252
spec 15485 112 15486
spec 15446 435 15487
spec 15404 17 15488
spec 15371 973 15489
spec 15338 1 15490
mp 15305 15491 3843
mp 15280 15492 3843
mp 1796 15493 3843
mp 14391 15494 14882
mp 9542 15495 3843
refl 14923
law 15497
subst 15279 14923 17 15496 15498
subst 15278 17 14923 15499 15119
subst 15127 17 14920 15275 15500
subst 14932 14934 9626 15124 15501
* 1 7752
* 112 435
* 5 15504
* 1 15505
* 435 583
* 112 15507
* 5 15508
* 1 15509
* 5 9654
* 1 15511
* 1 6513
* 127 435
* 5 15514
* 1 15515
* 127 15507
* 5 15517
* 1 15518
* 127 583
* 5 15520
* 1 15521
+ 15519 15522
+ 15516 15523
+ 15513 15524
+ 15512 15525
+ 15510 15526
+ 15506 15527
+ 15503 15528
= 1 14931
+ 15510 15512
+ 15506 15531
+ 15503 15532
+ 15525 15533
* 17 15507
* 5 15535
* 583 590
* 435 15537
* 17 15538
* 5 15539
+ 15540 9635
+ 15536 15541
+ 9632 15542
* 17 15520
* 5 15544
* 127 15537
* 17 15546
* 5 15547
* 127 590
* 17 15549
* 5 15550
+ 15548 15551
+ 15545 15552
+ 7081 15553
+ 15543 15554
= 15555 1
+ 15512 15524
+ 15510 15557
+ 15506 15558
+ 15503 15559
+ 15513 15560
+ 15551 15542
+ 15548 15562
+ 15545 15563
+ 7081 15564
+ 9632 15565
= 15566 1
+ 15513 15559
+ 15503 15568
+ 9632 15564
+ 7081 15570
+ 7081 1
= 15571 15572
= 15570 1
+ 15513 15558
+ 15506 15575
+ 9632 15563
+ 15545 15577
+ 15545 1
= 15578 15579
= 15577 1
+ 15513 15557
+ 15510 15582
+ 9632 15562
+ 15548 15584
+ 15548 1
= 15585 15586
+ 15551 1
+ 9632 15588
+ 9632 1
+ 15551 15590
= 15589 15591
+ 9655 8
+ 5 9657
= 15593 15594
all 15595
spec 34 15513 3843
spec 15596 15512 15597
spec 15592 15524 15598
refl 15583
law 15600
subst 15587 15582 15526 15599 15601
+ 9632 15586
+ 15548 15590
= 15603 15604
spec 15596 15510 15597
spec 15605 15557 15606
subst 15581 15583 15527 15602 15607
refl 15576
law 15609
subst 15580 15575 15527 15608 15610
+ 9632 15579
+ 15545 15590
= 15612 15613
spec 15596 15506 15597
spec 15614 15558 15615
subst 15574 15576 15528 15611 15616
refl 15569
law 15618
subst 15573 15568 15528 15617 15619
+ 9632 15572
+ 7081 15590
= 15621 15622
spec 15596 15503 15597
spec 15623 15559 15624
subst 15567 15569 15529 15620 15625
+ 15524 15533
+ 15513 15627
+ 15542 15554
+ 9632 15629
= 15630 15590
= 15629 1
+ 15512 15523
+ 15510 15633
+ 15506 15634
+ 15503 15635
+ 15516 15636
+ 15551 15541
+ 15548 15638
+ 15545 15639
+ 7081 15640
+ 15536 15641
= 15642 1
+ 15516 15635
+ 15503 15644
+ 15536 15640
+ 7081 15646
= 15647 15572
= 15646 1
+ 15516 15634
+ 15506 15650
+ 15536 15639
+ 15545 15652
= 15653 15579
= 15652 1
+ 15516 15633
+ 15510 15656
+ 15536 15638
+ 15548 15658
= 15659 15586
+ 15536 15588
+ 15536 1
+ 15551 15662
= 15661 15663
* 112 15537
* 17 15665
+ 15666 8
+ 15666 1
+ 5 15668
= 15667 15669
all 15670
spec 34 15516 3843
spec 15671 15512 15672
spec 15664 15523 15673
refl 15657
law 15675
subst 15660 15656 15557 15674 15676
+ 15536 15586
+ 15548 15662
= 15678 15679
spec 15671 15510 15672
spec 15680 15633 15681
subst 15655 15657 15558 15677 15682
refl 15651
law 15684
subst 15654 15650 15558 15683 15685
+ 15536 15579
+ 15545 15662
= 15687 15688
spec 15671 15506 15672
spec 15689 15634 15690
subst 15649 15651 15559 15686 15691
refl 15645
law 15693
subst 15648 15644 15559 15692 15694
+ 15536 15572
+ 7081 15662
= 15696 15697
spec 15671 15503 15672
spec 15698 15635 15699
subst 15643 15645 15560 15695 15700
+ 15523 15533
+ 15516 15702
+ 15541 15554
+ 15536 15704
= 15705 15662
= 15704 1
+ 15512 15522
+ 15510 15708
+ 15506 15709
+ 15503 15710
+ 15519 15711
+ 15551 9635
+ 15548 15713
+ 15545 15714
+ 7081 15715
+ 15540 15716
= 15717 1
+ 15519 15710
+ 15503 15719
+ 15540 15715
+ 7081 15721
= 15722 15572
= 15721 1
+ 15519 15709
+ 15506 15725
+ 15540 15714
+ 15545 15727
= 15728 15579
= 15727 1
+ 15519 15708
+ 15510 15731
+ 15540 15713
+ 15548 15733
= 15734 15586
+ 15540 15588
+ 15540 1
+ 15551 15737
= 15736 15738
* 590 761
* 583 15740
* 112 15741
* 17 15742
+ 15743 8
+ 15743 1
+ 5 15745
= 15744 15746
all 15747
spec 34 15519 3843
spec 15748 15512 15749
spec 15739 15522 15750
refl 15732
law 15752
subst 15735 15731 15633 15751 15753
+ 15540 15586
+ 15548 15737
= 15755 15756
spec 15748 15510 15749
spec 15757 15708 15758
subst 15730 15732 15634 15754 15759
refl 15726
law 15761
subst 15729 15725 15634 15760 15762
+ 15540 15579
+ 15545 15737
= 15764 15765
spec 15748 15506 15749
spec 15766 15709 15767
subst 15724 15726 15635 15763 15768
refl 15720
law 15770
subst 15723 15719 15635 15769 15771
+ 15540 15572
+ 7081 15737
= 15773 15774
spec 15748 15503 15749
spec 15775 15710 15776
subst 15718 15720 15636 15772 15777
+ 15522 15533
+ 15519 15779
+ 9635 15554
+ 15540 15781
= 15782 15737
= 15781 1
+ 15522 15532
+ 15503 15785
+ 9635 15553
+ 7081 15787
= 15788 15572
= 15787 1
+ 15522 15531
+ 15506 15791
+ 9635 15552
+ 15545 15793
= 15794 15579
= 15793 1
+ 15522 15512
+ 15510 15797
+ 9635 15551
+ 15548 15799
= 15800 15586
+ 9635 1
+ 1 9635
= 15802 15803
spec 15 15522 3843
spec 15804 15512 15805
refl 15798
law 15807
subst 15801 15797 15708 15806 15808
+ 9635 15586
+ 15548 15802
= 15810 15811
* 112 9642
* 17 15813
+ 15814 8
+ 15814 1
+ 5 15816
= 15815 15817
all 15818
spec 34 15522 3843
spec 15819 15510 15820
spec 15812 15512 15821
subst 15796 15798 15709 15809 15822
refl 15792
law 15824
subst 15795 15791 15709 15823 15825
+ 9635 15579
+ 15545 15802
= 15827 15828
spec 15819 15506 15820
spec 15829 15531 15830
subst 15790 15792 15710 15826 15831
refl 15786
law 15833
subst 15789 15785 15710 15832 15834
+ 9635 15572
+ 7081 15802
= 15836 15837
spec 15819 15503 15820
spec 15838 15532 15839
subst 15784 15786 15711 15835 15840
refl 15780
law 15842
subst 15783 15779 15711 15841 15843
+ 15541 1
+ 15540 15802
= 15845 15846
+ 15743 5
+ 15848 1
= 15849 15744
all 15850
spec 23 15519 3843
spec 15851 15522 15852
spec 15847 15533 15853
subst 15707 15780 15712 15844 15854
subst 15707 15712 15636 15778 15855
refl 15703
law 15857
subst 15706 15702 15636 15856 15858
+ 15542 1
+ 15536 15845
= 15860 15861
+ 15666 5
+ 15863 1
= 15864 15667
all 15865
spec 23 15516 3843
spec 15866 15523 15867
spec 15862 15533 15868
subst 15632 15703 15637 15859 15869
subst 15632 15637 15560 15701 15870
refl 15628
law 15872
subst 15631 15627 15560 15871 15873
+ 15543 1
+ 9632 15860
= 15875 15876
+ 9655 5
+ 15878 1
= 15879 15593
all 15880
spec 23 15513 3843
spec 15881 15524 15882
spec 15877 15533 15883
subst 15556 15628 15561 15874 15884
subst 15556 15561 15529 15626 15885
+ 15525 14924
+ 15543 14930
= 15888 15875
= 14930 1
+ 15503 15512
* 14818 15891
+ 7081 15551
* 7698 15893
= 15894 1
+ 15506 15510
+ 15891 15896
+ 15545 15548
+ 15893 15898
= 15899 1
+ 15512 15896
+ 15503 15901
+ 15551 15898
+ 7081 15903
= 15904 15572
= 15903 1
+ 15512 15510
+ 15506 15907
+ 15551 15548
+ 15545 15909
= 15910 15579
+ 1 15551
= 15588 15912
spec 15 15512 3843
spec 15913 15510 15914
refl 15908
law 15916
subst 15911 15907 15531 15915 15917
+ 15551 15579
+ 15545 15588
= 15919 15920
* 435 761
* 112 15922
* 17 15923
+ 15924 8
+ 15924 1
+ 5 15926
= 15925 15927
all 15928
spec 34 15512 3843
spec 15929 15506 15930
spec 15921 15510 15931
subst 15906 15908 15532 15918 15932
refl 15902
law 15934
subst 15905 15901 15532 15933 15935
+ 15893 1
+ 7081 15588
= 15937 15938
* 17 15504
+ 15940 5
+ 15941 1
+ 15940 8
= 15942 15943
all 15944
spec 23 15503 3843
spec 15945 15512 15946
spec 15939 15896 15947
subst 15900 15902 15533 15936 15948
* 51 15891
* 435 15891
+ 15950 15951
* 51 15893
* 583 15893
+ 15953 15954
= 15955 1
+ 15891 15951
+ 15893 15954
= 15958 15937
= 15954 1
* 435 15503
* 435 15512
+ 15961 15962
* 583 7081
* 583 15551
+ 15964 15965
= 15966 1
+ 15506 15962
+ 15545 15965
= 15969 15579
= 15965 1
* 435 15511
* 1 15972
* 583 15550
* 5 15974
= 15975 59
= 15974 1
* 435 9654
* 5 15978
* 583 15549
* 17 15980
= 15981 70
= 15980 1
* 15504 583
* 15520 1
* 127 7842
= 15985 15986
* 9712 1
* 435 59
= 15988 15989
all 15990
spec 86 112 3843
spec 15991 435 15992
spec 15987 583 15993
* 7130 583
* 583 127
* 15996 590
= 15997 7766
spec 9684 112 9685
refl 15995
law 16000
subst 15998 7130 15504 15999 16001
= 1 15997
* 15996 1
* 583 3221
= 16004 16005
spec 9697 112 9698
spec 16006 583 16007
subst 16003 15995 15978 16008 16001
subst 15983 15995 15984 16002 16009
subst 15983 15984 15508 15994 16010
refl 15979
law 16012
subst 15982 15978 15508 16011 16013
* 9707 9654
spec 9709 9654 9710
* 9712 9654
* 7887 15549
* 1 15549
= 16018 16019
refl 16017
law 16021
subst 16020 9712 9707 9717 16022
= 1 16018
spec 9724 9654 9725
subst 16024 16017 15972 16025 16022
subst 15977 16017 16015 16023 16026
subst 15977 16015 15979 16016 16027
subst 15977 15979 15509 16014 16028
refl 15973
law 16030
subst 15976 15972 15509 16029 16031
* 7099 15511
* 11635 1
* 5 7842
= 16034 16035
spec 85 435 7761
spec 16036 15511 16037
* 6517 15511
* 7157 15550
* 1 15550
= 16040 16041
spec 9684 1 9685
refl 16039
law 16044
subst 16042 6517 7099 16043 16045
= 1 16040
spec 9697 1 9698
spec 7160 15511 16048
subst 16047 16039 15962 16049 16045
subst 15971 16039 16033 16046 16050
subst 15971 16033 15973 16038 16051
subst 15971 15973 15510 16032 16052
refl 15968
law 16054
subst 15970 15962 15510 16053 16055
+ 1 15965
= 15966 16057
= 15964 1
* 435 7752
* 1 16060
* 583 7080
* 5 16062
= 16063 59
= 16062 1
* 5 7130
* 17 15996
= 16067 70
refl 16066
law 16069
subst 16068 7130 15504 15999 16070
* 9707 112
spec 9709 112 9710
* 9712 112
* 7887 127
= 16075 8597
refl 16074
law 16077
subst 16076 9712 9707 9717 16078
= 1 16075
spec 9724 112 9725
subst 16080 16074 16060 16081 16078
subst 16065 16074 16072 16079 16082
subst 16065 16072 16066 16073 16083
subst 16065 16066 15505 16071 16084
refl 16061
law 16086
subst 16064 16060 15505 16085 16087
* 7099 7752
spec 16036 7752 16037
* 6517 7752
* 7157 7080
* 1 7080
= 16092 16093
refl 16091
law 16095
subst 16094 6517 7099 16043 16096
= 1 16092
spec 7160 7752 16048
subst 16098 16091 15961 16099 16096
subst 16059 16091 16089 16097 16100
subst 16059 16089 16061 16090 16101
subst 16059 16061 15506 16088 16102
refl 15963
law 16104
subst 16058 15961 15506 16103 16105
subst 15967 15968 15896 16056 16106
* 583 15572
+ 15964 7842
= 16108 16109
spec 9861 15503 9862
spec 16110 15512 16111
subst 15960 15963 15896 16107 16112
refl 15957
law 16114
subst 15959 15951 15896 16113 16115
+ 1 15954
= 15955 16117
= 15953 1
* 51 15503
* 51 15512
+ 16120 16121
* 51 7081
* 51 15551
+ 16123 16124
= 16125 1
+ 15503 16121
+ 7081 16124
= 16128 15572
spec 56 15512 3843
refl 16127
law 16131
subst 16129 16121 15512 16130 16132
+ 1 16124
= 16125 16134
spec 56 15503 3843
refl 16122
law 16137
subst 16135 16120 15503 16136 16138
subst 16126 16127 15891 16133 16139
* 51 15572
+ 16123 55
= 16141 16142
* 51 8
+ 233 55
= 16144 16145
all 16146
spec 74 51 3843
spec 16147 15503 16148
spec 16143 15512 16149
subst 16119 16122 15891 16140 16150
refl 15952
law 16152
subst 16118 15950 15891 16151 16153
subst 15956 15957 15897 16116 16154
spec 15104 15891 15105
subst 15895 15952 15897 16155 16156
subst 15895 15897 15533 15949 16157
* 14818 14923
* 7698 14929
= 16160 15102
= 14929 1
* 1 11635
+ 64 16163
* 16164 112
* 9899 127
= 16166 1
* 64 112
* 16163 112
+ 16168 16169
* 9661 127
+ 7085 16171
= 16172 1
+ 15503 16169
+ 7081 16171
= 16175 15572
= 16171 1
* 11635 112
* 1 16178
* 9660 127
* 5 16180
= 16181 59
= 16180 1
* 5 9680
* 590 127
* 17 16185
= 16186 70
spec 7848 112 7849
refl 16184
law 16189
subst 16187 9680 9654 16188 16190
spec 11639 112 11640
subst 16183 16184 15511 16191 16192
refl 16179
law 16194
subst 16182 16178 15511 16193 16195
* 9661 1
* 5 11637
= 16197 16198
spec 85 11635 7761
spec 16199 112 16200
subst 16177 16179 15512 16196 16201
refl 16174
law 16203
subst 16176 16169 15512 16202 16204
+ 1 16171
= 16172 16206
* 7084 1
* 5 70
= 16208 16209
spec 85 5 7761
spec 16210 112 16211
refl 16170
law 16213
subst 16207 16168 15503 16212 16214
subst 16173 16174 15891 16205 16215
* 9899 1
+ 16208 16197
= 16217 16218
+ 7086 5
* 16220 1
+ 7087 59
= 16221 16222
all 16223
spec 80 64 3843
spec 16224 16163 16225
spec 16219 112 16226
subst 16167 16170 15891 16216 16227
= 14929 8597
= 9627 1
+ 5 11635
* 16231 1
= 9971 1
+ 59 16034
= 9976 1
+ 64 16034
+ 7084 1
= 9980 16237
= 9975 1
* 5 7739
= 9985 1
* 64 583
spec 16210 583 16211
= 9990 7766
= 70 7734
spec 66 5 3843
spec 16245 1 16246
refl 2172
law 16248
subst 16244 59 64 16247 16249
= 1 9990
spec 7093 1 7094
spec 84 583 16252
subst 16251 2172 16240 16253 16249
subst 16241 2172 16242 16250 16254
subst 16241 16242 16163 16243 16255
= 10001 70
refl 16035
law 16258
subst 16257 7842 7739 7850 16259
spec 11639 1 11640
subst 16239 16035 16240 16260 16261
subst 16239 16240 16163 16256 16262
refl 16236
law 16264
subst 16238 16034 16163 16263 16265
+ 1 9975
= 9976 16267
refl 16234
law 16269
subst 16268 59 64 16247 16270
subst 16235 16236 16164 16266 16271
* 9970 1
+ 70 11637
= 16273 16274
spec 9336 11635 9337
spec 16275 1 16276
subst 16233 16234 16164 16272 16277
= 9627 64
= 9626 1
* 7698 5
= 10027 1
+ 233 7157
= 10030 1
+ 5 7157
= 10033 25
refl 16285
law 16287
subst 16286 7157 11635 11646 16288
+ 1 9737
= 10030 16290
spec 56 5 3843
refl 16283
law 16293
subst 16291 233 5 16292 16294
subst 16284 16285 16231 16289 16295
spec 7909 5 7915
subst 16282 16283 16231 16296 16297
= 9626 7734
refl 973
law 16300
subst 16299 844 7698 7722 16301
subst 16280 16281 16231 16298 16302
refl 14922
law 16304
subst 16279 973 16231 16303 16305
subst 16230 16232 16164 16278 16306
subst 16229 14922 16164 16307 15498
subst 16162 16165 15891 16228 16308
refl 16159
law 16310
subst 16161 14923 15891 16309 16311
* 1 14929
= 14930 16313
refl 14924
law 16315
subst 16314 634 14818 14866 16316
subst 15890 16159 15892 16312 16317
subst 15890 15892 15533 16158 16318
refl 15887
law 16320
subst 15889 14924 15533 16319 16321
+ 1 14930
= 14931 16323
= 14928 1
+ 15513 15516
* 7698 16326
+ 9632 15536
* 7800 16328
= 16329 1
+ 16326 15523
+ 16328 1
+ 9632 15662
= 16332 16333
spec 15881 15516 15882
spec 16334 15523 16335
* 51 16326
* 583 16326
+ 16337 16338
* 51 16328
* 590 16328
+ 16340 16341
= 16342 1
+ 16326 16338
+ 16328 16341
= 16345 16332
= 16341 1
+ 15522 15519
spec 15804 15519 15805
* 583 15513
* 583 15516
+ 16350 16351
* 590 9632
* 590 15536
+ 16353 16354
= 16355 1
+ 15522 16351
+ 9635 16354
= 16358 15802
= 16354 1
* 583 15515
* 1 16361
* 590 15535
* 5 16363
= 16364 59
= 16363 1
* 583 15514
* 5 16367
* 590 15507
* 17 16369
= 16370 70
= 16369 1
* 583 435
* 127 16373
* 590 583
* 435 16375
= 16376 6517
spec 7848 435 7849
refl 16374
law 16379
subst 16377 16373 15507 16378 16380
* 15520 435
* 9633 1
* 435 7847
= 16383 16384
spec 7161 583 7162
spec 16385 435 16386
* 15996 435
* 9921 583
= 16389 7739
spec 7848 127 7849
refl 16388
law 16392
subst 16390 15996 15520 16391 16393
= 1 16389
* 9921 1
* 590 6517
= 16396 16397
spec 11625 127 11626
spec 16398 435 16399
subst 16395 16388 16367 16400 16393
subst 16372 16388 16382 16394 16401
subst 16372 16382 16374 16387 16402
subst 16372 16374 15517 16381 16403
refl 16368
law 16405
subst 16371 16367 15517 16404 16406
* 11635 15514
spec 11639 15514 11640
* 7157 15514
* 9737 15507
* 1 15507
= 16411 16412
refl 16410
law 16414
subst 16413 7157 11635 11646 16415
= 1 16411
spec 11653 15514 11654
subst 16417 16410 16361 16418 16415
subst 16366 16410 16408 16416 16419
subst 16366 16408 16368 16409 16420
subst 16366 16368 15518 16407 16421
refl 16362
law 16423
subst 16365 16361 15518 16422 16424
* 7739 15515
* 7742 1
* 5 7847
= 16427 16428
spec 85 583 7761
spec 16429 15515 16430
* 7842 15515
* 7844 15535
* 1 15535
= 16433 16434
refl 16432
law 16436
subst 16435 7842 7739 7850 16437
= 1 16433
spec 11625 1 11626
spec 9696 15515 16440
subst 16439 16432 16351 16441 16437
subst 16360 16432 16426 16438 16442
subst 16360 16426 16362 16431 16443
subst 16360 16362 15519 16425 16444
refl 16357
law 16446
subst 16359 16351 15519 16445 16447
+ 1 16354
= 16355 16449
= 16353 1
* 583 6513
* 1 16452
* 590 6518
* 5 16454
= 16455 59
= 16454 1
* 5 15996
= 9922 70
refl 16458
law 16460
subst 16459 15996 15520 16391 16461
* 11635 127
spec 11639 127 11640
* 7157 127
* 9737 435
= 16466 7099
refl 16465
law 16468
subst 16467 7157 11635 11646 16469
= 1 16466
spec 11653 127 11654
subst 16471 16465 16452 16472 16469
subst 16457 16465 16463 16470 16473
subst 16457 16463 16458 16464 16474
subst 16457 16458 15521 16462 16475
refl 16453
law 16477
subst 16456 16452 15521 16476 16478
* 7739 6513
spec 16429 6513 16430
* 7842 6513
* 7844 6518
* 1 6518
= 16483 16484
refl 16482
law 16486
subst 16485 7842 7739 7850 16487
= 1 16483
spec 9696 6513 16440
subst 16489 16482 16350 16490 16487
subst 16451 16482 16480 16488 16491
subst 16451 16480 16453 16481 16492
subst 16451 16453 15522 16479 16493
refl 16352
law 16495
subst 16450 16350 15522 16494 16496
subst 16356 16357 16348 16448 16497
* 590 15590
+ 16353 7847
= 16499 16500
* 761 8
+ 11505 9742
= 16502 16503
all 16504
spec 74 583 3843
spec 16505 15513 16506
spec 16501 15516 16507
subst 16347 16352 16348 16498 16508
subst 16347 16348 15523 16349 16509
refl 16344
law 16511
subst 16346 16338 15523 16510 16512
+ 1 16341
= 16342 16514
= 16340 1
* 51 15513
* 51 15516
+ 16517 16518
* 51 9632
* 51 15536
+ 16520 16521
= 16522 1
+ 15513 16518
+ 9632 16521
= 16525 15590
spec 56 15516 3843
refl 16524
law 16528
subst 16526 16518 15516 16527 16529
+ 1 16521
= 16522 16531
spec 56 15513 3843
refl 16519
law 16534
subst 16532 16517 15513 16533 16535
subst 16523 16524 16326 16530 16536
* 51 15590
+ 16520 55
= 16538 16539
spec 16147 15513 16148
spec 16540 15516 16541
subst 16516 16519 16326 16537 16542
refl 16339
law 16544
subst 16515 16337 16326 16543 16545
subst 16343 16344 16331 16513 16546
spec 7909 16326 7915
subst 16330 16339 16331 16547 16548
subst 16330 16331 15525 16336 16549
* 7698 14920
* 7800 14927
= 16552 7907
= 14927 1
* 1 9707
+ 64 16555
* 16556 127
+ 7084 11423
* 16558 435
= 16559 1
* 64 127
* 16555 127
+ 16561 16562
* 11423 435
+ 9904 16564
= 16565 1
+ 15513 16562
+ 9632 16564
= 16568 15590
= 16564 1
* 9707 127
* 1 16571
* 7735 435
* 5 16573
= 16574 59
= 16573 1
* 5 6515
* 17 16373
= 16578 70
spec 9684 127 9685
refl 16577
law 16581
subst 16579 6515 15514 16580 16582
spec 9709 127 9710
subst 16576 16577 15515 16583 16584
refl 16572
law 16586
subst 16575 16571 15515 16585 16587
* 11423 1
* 5 7833
= 16589 16590
spec 85 9707 7761
spec 16591 127 16592
subst 16570 16572 15516 16588 16593
refl 16567
law 16595
subst 16569 16562 15516 16594 16596
+ 1 16564
= 16565 16598
spec 16210 127 16211
refl 16563
law 16601
subst 16599 16561 15513 16600 16602
subst 16566 16567 16326 16597 16603
* 16558 1
+ 16208 16589
= 16605 16606
spec 16224 16555 16225
spec 16607 127 16608
subst 16560 16563 16326 16604 16609
= 14927 7099
= 14926 1
+ 1 7099
* 5 16613
* 17 16231
= 16615 1
* 5 7099
+ 59 16617
* 17 11635
+ 69 16619
= 16620 1
+ 64 16617
+ 7084 16619
= 16623 16237
= 16619 1
* 64 435
spec 16210 435 16211
= 9617 7739
refl 1539
law 16629
subst 16628 59 64 16247 16630
= 1 9617
spec 84 435 16252
subst 16632 1539 16617 16633 16630
subst 16625 1539 16626 16631 16634
subst 16625 16626 16555 16627 16635
refl 16622
law 16637
subst 16624 16617 16555 16636 16638
+ 1 16619
= 16620 16640
refl 16618
law 16642
subst 16641 59 64 16247 16643
subst 16621 16622 16556 16639 16644
spec 9321 1 9322
spec 72 7099 16646
subst 16616 16618 16556 16645 16647
= 14926 70
= 973 1
* 14818 1
= 16281 1
+ 55 6517
= 16283 1
+ 1 6517
= 16285 8
refl 16655
law 16657
subst 16656 6517 7099 16043 16658
+ 1 7157
= 16283 16660
spec 56 1 3843
refl 16653
law 16663
subst 16661 55 1 16662 16664
subst 16654 16655 16613 16659 16665
spec 15104 1 15105
subst 16652 16653 16613 16666 16667
= 973 64
refl 14336
law 16670
subst 16669 634 14818 14866 16671
subst 16650 16651 16613 16668 16672
refl 14919
law 16674
subst 16649 14336 16613 16673 16675
subst 16612 16614 16556 16648 16676
subst 16611 14919 16556 16677 15274
subst 16554 16557 16326 16610 16678
refl 16551
law 16680
subst 16553 14920 16326 16679 16681
* 1 14927
= 14928 16683
refl 14921
law 16685
subst 16684 844 7698 7722 16686
subst 16325 16551 16327 16682 16687
subst 16325 16327 15525 16550 16688
refl 14925
law 16690
subst 16324 14921 15525 16689 16691
subst 14932 15887 15534 16322 16692
subst 14932 15534 15529 15886 16693
subst 15530 14925 15529 16694 16691
* 5 15507
* 1 16696
+ 16697 16163
+ 16555 16698
+ 64 16699
* 16700 3168
* 17 15537
* 5 16702
+ 16703 9661
+ 11423 16704
+ 7084 16705
+ 127 435
* 16706 16707
= 16708 1
+ 15503 15513
+ 16710 15559
+ 7081 9632
+ 16712 15564
= 16713 1
+ 16712 1
= 16715 15622
spec 15945 15513 15946
spec 16716 15559 16717
subst 16714 15569 15529 15620 16718
* 64 3168
* 16699 3168
+ 16720 16721
* 7084 16707
* 16705 16707
+ 16723 16724
= 16725 1
+ 16710 16721
+ 16712 16724
= 16728 16715
= 16724 1
+ 15506 15516
+ 16731 15634
+ 15545 15536
+ 16733 15639
= 16734 1
+ 16733 1
= 16736 15688
* 112 9633
* 17 16738
+ 16739 5
+ 16740 1
+ 16739 8
= 16741 16742
all 16743
spec 23 15506 3843
spec 16744 15516 16745
spec 16737 15634 16746
subst 16735 15651 15559 15686 16747
* 16555 3168
* 16698 3168
+ 16749 16750
* 11423 16707
* 16704 16707
+ 16752 16753
= 16754 1
+ 16731 16750
+ 16733 16753
= 16757 16736
= 16753 1
+ 15510 15519
+ 16760 15708
+ 15548 15540
+ 16762 15713
= 16763 1
+ 16762 1
= 16765 15756
* 435 15740
* 112 16767
* 17 16768
+ 16769 5
+ 16770 1
+ 16769 8
= 16771 16772
all 16773
spec 23 15510 3843
spec 16774 15519 16775
spec 16766 15708 16776
subst 16764 15732 15634 15754 16777
* 16697 3168
* 16163 3168
+ 16779 16780
* 16703 16707
* 9661 16707
+ 16782 16783
= 16784 1
+ 16760 16780
+ 16762 16783
= 16787 16765
= 16783 1
* 16163 127
+ 16169 16790
+ 16171 9905
= 16792 1
+ 15512 16790
+ 15551 9905
= 16795 15588
= 9905 1
* 1 16463
= 9916 59
= 9915 1
subst 16800 16458 15521 16462 16464
refl 16798
law 16802
subst 16799 16463 15521 16801 16803
spec 16199 127 16200
subst 16797 16798 15522 16804 16805
refl 16794
law 16807
subst 16796 16790 15522 16806 16808
+ 1 9905
= 16792 16810
refl 16791
law 16812
subst 16811 16169 15512 16202 16813
subst 16793 16794 15708 16809 16814
* 9661 128
+ 16171 16197
= 16816 16817
* 9664 8
* 9664 5
+ 16820 9939
= 16819 16821
all 16822
spec 74 16163 3843
spec 16823 112 16824
spec 16818 127 16825
subst 16789 16791 15708 16815 16826
refl 16786
law 16828
subst 16788 16780 15708 16827 16829
+ 1 16783
= 16784 16831
= 16782 1
* 16697 112
* 16697 127
+ 16834 16835
* 16703 127
* 16703 435
+ 16837 16838
= 16839 1
+ 15510 16835
+ 15548 16838
= 16842 15586
= 16838 1
* 16696 127
* 1 16845
* 16702 435
* 5 16847
= 16848 59
= 16847 1
* 15507 127
* 5 16851
* 15537 435
* 17 16853
= 16854 70
= 16853 1
* 435 15520
* 583 9633
= 16858 1
* 15514 583
* 15507 1
* 435 7842
= 16861 16862
spec 7161 435 7162
spec 16863 583 16864
* 6515 583
* 16373 590
= 16867 7766
refl 16866
law 16869
subst 16868 6515 15514 16580 16870
= 1 16867
* 16373 1
* 583 6517
= 16873 16874
spec 9697 127 9698
spec 16875 583 16876
subst 16872 16866 16857 16877 16870
subst 16859 16866 16860 16871 16878
subst 16859 16860 15517 16865 16879
* 435 15996
* 583 9921
= 16882 7842
refl 16881
law 16884
subst 16883 15996 15520 16391 16885
* 15537 1
* 583 7847
= 16887 16888
spec 9697 583 9698
spec 16889 127 16890
subst 16856 16881 16857 16886 16891
subst 16856 16857 15517 16880 16892
refl 16852
law 16894
subst 16855 16851 15517 16893 16895
* 16702 1
* 17 16887
= 16897 16898
spec 7093 15507 7094
spec 16899 127 16900
subst 16850 16852 15518 16896 16901
refl 16846
law 16903
subst 16849 16845 15518 16902 16904
* 16703 1
* 5 16897
= 16906 16907
spec 85 16696 7761
spec 16908 127 16909
subst 16844 16846 15519 16905 16910
refl 16841
law 16912
subst 16843 16835 15519 16911 16913
+ 1 16838
= 16839 16915
= 16837 1
* 16696 112
* 1 16918
* 16702 127
* 5 16920
= 16921 59
= 16920 1
* 15507 112
* 5 16924
* 15537 127
* 17 16926
= 16927 70
= 16926 1
* 435 9680
* 583 16185
= 16931 7842
refl 16930
law 16933
subst 16932 9680 9654 16188 16934
spec 16889 112 16890
subst 16929 16930 15978 16935 16936
subst 16929 15978 15508 16011 16937
refl 16925
law 16939
subst 16928 16924 15508 16938 16940
spec 16899 112 16900
subst 16923 16925 15509 16941 16942
refl 16919
law 16944
subst 16922 16918 15509 16943 16945
spec 16908 112 16909
subst 16917 16919 15510 16946 16947
refl 16836
law 16949
subst 16916 16834 15510 16948 16950
subst 16840 16841 16760 16914 16951
* 16703 128
+ 16837 16906
= 16953 16954
* 112 15740
* 17 16956
* 16957 8
* 16957 5
* 16957 1
+ 16959 16960
= 16958 16961
all 16962
spec 74 16697 3843
spec 16963 112 16964
spec 16955 127 16965
subst 16833 16836 16760 16952 16966
refl 16781
law 16968
subst 16832 16779 16760 16967 16969
subst 16785 16786 16761 16830 16970
* 16704 1
+ 16906 16197
= 16972 16973
+ 16957 5
* 16975 1
+ 16960 59
= 16976 16977
all 16978
spec 80 16697 3843
spec 16979 16163 16980
spec 16974 3168 16981
subst 16759 16781 16761 16971 16982
subst 16759 16761 15634 16778 16983
refl 16756
law 16985
subst 16758 16750 15634 16984 16986
+ 1 16753
= 16754 16988
= 16752 1
* 16555 112
+ 16991 16562
* 11423 127
+ 16993 16564
= 16994 1
+ 15506 16562
+ 15545 16564
= 16997 15579
refl 16996
law 16999
subst 16998 16562 15516 16594 17000
= 16994 16598
= 16993 1
* 1 16072
* 7735 127
* 5 17005
= 17006 59
= 17005 1
subst 17008 16066 15505 16071 16073
refl 17004
law 17010
subst 17007 16072 15505 17009 17011
spec 16591 112 16592
subst 17003 17004 15506 17012 17013
refl 16992
law 17015
subst 17002 16991 15506 17014 17016
subst 16995 16996 16731 17001 17017
* 11423 128
+ 16993 16589
= 17019 17020
* 11430 8
* 11430 5
* 11430 1
+ 17023 17024
= 17022 17025
all 17026
spec 74 16555 3843
spec 17027 112 17028
spec 17021 127 17029
subst 16990 16992 16731 17018 17030
refl 16751
law 17032
subst 16989 16749 16731 17031 17033
subst 16755 16756 16732 16987 17034
* 16705 1
+ 16589 16972
= 17036 17037
+ 11430 5
* 17039 1
+ 17024 59
= 17040 17041
all 17042
spec 80 16555 3843
spec 17043 16698 17044
spec 17038 3168 17045
subst 16730 16751 16732 17035 17046
subst 16730 16732 15559 16748 17047
refl 16727
law 17049
subst 16729 16721 15559 17048 17050
+ 1 16724
= 16725 17052
= 16723 1
+ 16168 16561
+ 7085 9904
= 17056 1
+ 15503 16561
+ 7081 9904
= 17059 15572
refl 17058
law 17061
subst 17060 16561 15513 16600 17062
+ 1 9904
= 17056 17064
refl 17055
law 17066
subst 17065 16168 15503 16212 17067
subst 17057 17058 16710 17063 17068
* 7084 128
+ 7085 16208
= 17070 17071
* 7086 8
* 7086 5
+ 17074 7087
= 17073 17075
all 17076
spec 74 64 3843
spec 17077 112 17078
spec 17072 127 17079
subst 17054 17055 16710 17069 17080
refl 16722
law 17082
subst 17053 16720 16710 17081 17083
subst 16726 16727 16711 17051 17084
* 16706 1
+ 16208 17036
= 17086 17087
spec 16224 16699 16225
spec 17088 3168 17089
subst 16709 16722 16711 17085 17090
subst 16709 16711 15529 16719 17091
* 16700 892
* 16706 1686
= 17094 17086
= 2228 10899
spec 15 127 3843
spec 17096 112 17097
refl 17093
law 17099
subst 17095 892 3168 17098 17100
* 1 1686
= 14917 17102
= 14916 1
* 16231 16613
* 9970 16231
= 17106 1
+ 16556 16698
+ 16558 1
+ 11423 1
+ 7084 17110
= 17109 17111
+ 16220 1
+ 7086 8
= 17113 17114
all 17115
spec 23 64 3843
spec 17116 16555 17117
spec 17112 16698 17118
* 11635 16613
+ 16614 17120
* 9660 16231
+ 16615 17122
= 17123 1
+ 16556 17120
+ 16558 17122
= 17126 17109
= 17122 1
+ 16163 16697
+ 9661 1
+ 1 9661
= 17130 17131
spec 15 16163 3843
spec 17132 16697 17133
* 11635 7099
+ 16034 17135
* 9660 11635
+ 9975 17137
= 17138 1
+ 16163 17135
+ 9661 17137
= 17141 17130
= 17137 1
* 5 16412
* 5 15537
* 17 17145
= 17146 1
* 64 15507
spec 16210 15507 16211
* 59 15507
* 69 15537
* 1 15537
= 17151 17152
refl 17150
law 17154
subst 17153 59 64 16247 17155
= 1 17151
spec 84 15507 16252
subst 17157 17150 17144 17158 17155
subst 17147 17150 17148 17156 17159
subst 17147 17148 16697 17149 17160
* 583 7099
* 5 17162
* 590 11635
* 17 17164
= 17165 70
= 17164 1
* 1 16373
* 5 16375
= 17169 59
refl 17168
law 17171
subst 17170 16373 15507 16378 17172
* 7739 435
spec 16429 435 16430
* 7842 435
* 7844 583
= 17177 7739
refl 17176
law 17179
subst 17178 7842 7739 7850 17180
= 1 17177
spec 9696 435 16440
subst 17182 17176 17162 17183 17180
subst 17167 17176 17174 17181 17184
subst 17167 17174 17168 17175 17185
subst 17167 17168 16412 17173 17186
refl 17163
law 17188
subst 17166 17162 16412 17187 17189
spec 11639 7099 11640
subst 17143 17163 17144 17190 17191
subst 17143 17144 16697 17161 17192
refl 17140
law 17194
subst 17142 17135 16697 17193 17195
+ 1 17137
= 17138 17197
refl 17136
law 17199
subst 17198 16034 16163 16263 17200
subst 17139 17140 17129 17196 17201
* 9660 8
+ 9975 11637
= 17203 17204
* 9663 8
* 9663 5
+ 17207 9930
= 17206 17208
all 17209
spec 74 11635 3843
spec 17210 1 17211
spec 17205 7099 17212
subst 17128 17136 17129 17202 17213
subst 17128 17129 16698 17134 17214
refl 17125
law 17216
subst 17127 17120 16698 17215 17217
+ 1 17122
= 17123 17219
refl 17121
law 17221
subst 17220 16614 16556 16648 17222
subst 17124 17125 17108 17218 17223
spec 16275 16613 16276
subst 17107 17121 17108 17224 17225
subst 17107 17108 16700 17119 17226
* 16231 14336
* 9970 973
= 17229 16273
refl 17228
law 17231
subst 17230 14336 16613 16673 17232
* 1 973
= 14916 17234
refl 14337
law 17236
subst 17235 973 16231 16303 17237
subst 17104 17228 17105 17233 17238
subst 17104 17105 16700 17227 17239
refl 14338
law 17241
subst 17103 14337 16700 17240 17242
subst 14918 17093 16701 17101 17243
subst 14918 16701 15529 17092 17244
subst 14918 15529 14925 16695 17245
subst 14918 14925 9626 15502 17246
mp 14339 14915 17247
mp 14335 3843 17248
intro 17249
gen 17250
mp 9544 9545 17251
intro 17252
dne 17253
mp 14304 3843 17254
intro 17255
gen 17256
mp 9544 9545 17257
intro 17258
dne 17259
mp 14273 3843 17260
intro 17261
gen 17262
mp 9544 9545 17263
intro 17264
dne 17265
intro 17266
intro 17267
intro 17268
gen 17269
gen 17270
gen 17271
gen 17272
gen 17273
mp 1724 14248 17274
intro 17275
mp 1211 3843 3843
intro 17277
intro 17278
mp 1213 3843 17279
intro 17280
dne 17281
spec 1106 112 3843
mp 1034 17283 3843
intro 17284
mp 1108 17282 17285
= 13874 112
= 13875 127
* 5492 590
= 17289 435
* 6515 761
= 17291 583
* 16373 794
= 17293 1
= 1 590
= 6440 1122
imp 17296 89
all 17297
imp 17298 89
+ 1127 794
= 17 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 17299 17305
imp 17306 89
imp 17307 89
imp 1118 17308
imp 17309 89
imp 17310 89
imp 247 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
= 6553 3634
imp 17320 89
all 17321
imp 17322 89
+ 3639 894
= 17 17324
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 17323 17329
imp 17330 89
imp 17331 89
imp 3631 17332
imp 17333 89
imp 17334 89
imp 247 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
= 736 3634
imp 17344 89
all 17345
imp 17346 89
+ 3639 112
= 17 17348
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
imp 17347 17353
imp 17354 89
imp 17355 89
imp 3631 17356
imp 17357 89
imp 17358 89
imp 247 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
= 590 1
imp 17367 17368
imp 17343 17369
= 736 5106
imp 17371 89
all 17372
imp 17373 89
+ 5111 112
= 17 17375
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 17374 17380
imp 17381 89
imp 17382 89
imp 5103 17383
imp 17384 89
imp 17385 89
imp 247 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 104
imp 5131 17395
all 17396
spec 1441 894 3843
spec 17397 583 17398
spec 17370 17 17399
mp 17319 17400 3843
mp 1147 17401 3843
refl 583
law 17403
subst 17295 583 17 17402 17404
* 7099 794
= 17406 112
= 1 583
= 6346 1159
imp 17409 89
all 17410
imp 17411 89
+ 1164 761
= 17 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17412 17418
imp 17419 89
imp 17420 89
imp 1155 17421
imp 17422 89
imp 17423 89
imp 247 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
= 736 1122
imp 17433 89
all 17434
imp 17435 89
+ 1127 112
= 17 17437
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 17436 17442
imp 17443 89
imp 17444 89
imp 1118 17445
imp 17446 89
imp 17447 89
imp 247 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17456 6502
imp 17319 17457
imp 17367 104
imp 3659 17459
all 17460
spec 1441 794 3843
spec 17461 435 17462
spec 17458 5 17463
mp 17432 17464 3843
mp 1184 17465 3843
refl 435
law 17467
subst 17408 435 5 17466 17468
* 70 794
= 17470 112
= 1097 1513
imp 17472 89
all 17473
imp 17474 89
+ 1518 590
= 17 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17475 17481
imp 17482 89
imp 17483 89
imp 1510 17484
imp 17485 89
imp 17486 89
imp 247 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
= 6346 1478
imp 17496 89
all 17497
imp 17498 89
+ 1483 761
= 17 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17499 17505
imp 17506 89
imp 17507 89
imp 1475 17508
imp 17509 89
imp 17510 89
imp 247 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 11011 5491
imp 17519 17520
imp 10955 104
imp 1184 17522
all 17523
spec 1441 590 3843
spec 17524 127 17525
spec 17521 1 17526
mp 17495 17527 3843
= 633 8372
imp 17529 89
all 17530
imp 17531 89
+ 8377 127
= 17 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 17532 17538
imp 17539 89
imp 17540 89
imp 8371 17541
imp 17542 89
imp 17543 89
imp 247 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
+ 794 590
= 1109 17553
= 4277 9868
= 127 761
imp 17555 17556
= 10899 13
= 435 5
imp 17558 17559
all 17560
spec 46 112 3843
spec 17561 590 17562
spec 17557 794 17563
= 5008 1
+ 894 761
= 1 17566
refl 17553
law 17568
subst 17567 17553 894 3843 17569
subst 17565 894 17553 17570 3843
mp 17554 17564 17571
subst 17552 112 590 17572 3843
mp 5570 17528 17573
subst 8493 127 1 17574 8519
subst 17471 1 127 17575 3843
subst 17407 5 435 17469 17576
subst 17294 17 583 17405 17577
intro 17578
mp 1186 3843 3843
intro 17580
intro 17581
mp 1188 3843 17582
intro 17583
dne 17584
mp 1186 17579 17585
intro 17586
mp 999 3843 3843
intro 17588
intro 17589
mp 1188 3843 17590
intro 17591
dne 17592
mp 999 17587 17593
intro 17594
mp 1189 3843 3843
intro 17596
intro 17597
mp 1191 3843 17598
intro 17599
dne 17600
mp 1189 17595 17601
intro 17602
mp 1184 3843 3843
intro 17604
intro 17605
mp 1191 3843 17606
intro 17607
dne 17608
mp 1184 17603 17609
intro 17610
mp 1192 3843 3843
intro 17612
intro 17613
mp 1194 3843 17614
intro 17615
dne 17616
mp 1192 17611 17617
intro 17618
mp 1147 3843 3843
intro 17620
intro 17621
mp 1194 3843 17622
intro 17623
dne 17624
mp 1147 17619 17625
intro 17626
mp 1195 3843 3843
intro 17628
intro 17629
mp 1197 3843 17630
intro 17631
dne 17632
mp 1195 17627 17633
intro 17634
mp 1110 3843 3843
intro 17636
intro 17637
mp 1197 3843 17638
intro 17639
dne 17640
mp 1110 17635 17641
intro 17642
mp 1198 17643 3843
mp 17292 3843 17644
intro 17645
gen 17646
mp 1200 3843 17647
intro 17648
dne 17649
mp 17290 3843 17650
intro 17651
gen 17652
mp 1203 3843 17653
intro 17654
dne 17655
mp 17288 3843 17656
intro 17657
gen 17658
mp 1206 3843 17659
intro 17660
dne 17661
mp 17287 3843 17662
intro 17663
gen 17664
mp 1209 17286 17665
intro 17666
dne 17667
intro 17668
intro 17669
intro 17670
intro 17671
intro 17672
gen 17673
gen 17674
gen 17675
gen 17676
gen 17677
gen 17678
gen 17679
mp 1454 17276 17680
intro 17681
= 633 14157
imp 17683 89
all 17684
imp 17685 89
+ 14162 127
= 17 17687
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 17686 17692
imp 17693 89
imp 17694 89
imp 14155 17695
imp 17696 89
imp 17697 89
imp 247 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 14182 104
imp 17706 17707
all 17708
all 17709
imp 1441 17710
all 17711
imp 1341 104
imp 1282 17713
all 17714
all 17715
ind 1441
spec 1343 5 3843
mp 1282 17718 3843
subst 5544 51 1 14143 17719
intro 17720
intro 17721
gen 17722
gen 17723
mp 17716 17717 17724
= 17 374
imp 17726 89
imp 999 17727
imp 17728 89
imp 17729 89
all 17730
= 169 903
imp 17732 89
all 17733
imp 17734 89
imp 17735 286
all 17736
all 17737
* 8773 5
s 17739
= 736 17740
imp 17741 89
all 17742
imp 17743 89
* 1 17740
+ 17745 112
= 17 17746
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17744 17751
imp 17752 89
imp 17753 89
imp 17738 17754
imp 17755 89
imp 17756 89
imp 247 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
= 5 642
imp 17766 89
imp 6340 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17765 17772
spec 1412 17 3843
spec 17773 5 17774
mp 17706 17775 3843
= 17 642
imp 17777 89
imp 6340 17778
imp 17779 89
imp 17780 89
all 17781
= 633 17740
imp 17783 89
all 17784
imp 17785 89
+ 17745 127
= 17 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17786 17792
imp 17793 89
imp 17794 89
imp 17738 17795
imp 17796 89
imp 17797 89
imp 247 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
= 169 1043
imp 17807 89
all 17808
imp 17809 89
imp 17810 286
all 17811
all 17812
* 8895 5
s 17814
= 736 17815
imp 17816 89
all 17817
imp 17818 89
* 1 17815
+ 17820 112
= 17 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17819 17826
imp 17827 89
imp 17828 89
imp 17813 17829
imp 17830 89
imp 17831 89
imp 247 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
= 5 14336
imp 17841 89
imp 9542 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17840 17847
spec 1412 112 3843
spec 17848 5 17849
mp 17806 17850 3843
= 14933 1
mp 17777 3843 3843
intro 17853
intro 17854
mp 17779 3843 17855
intro 17856
dne 17857
subst 9380 17 642 17858 9445
= 14933 14336
imp 9542 5544
imp 930 17861
imp 5543 104
imp 1820 17863
all 17864
spec 17865 5 3843
spec 17862 1 17866
= 112 639
imp 17868 89
imp 965 17869
intro 4920
intro 17871
mp 17870 3843 17872
intro 17873
dne 17874
mp 965 17867 17875
mp 6340 3843 3843
intro 17877
intro 17878
mp 17779 3843 17879
intro 17880
dne 17881
mp 6340 17876 17882
refl 639
law 17884
subst 17860 5 1 17883 17885
subst 17852 642 17 17859 17886
mp 17868 3843 3843
intro 17888
intro 17889
mp 17870 3843 17890
intro 17891
dne 17892
subst 13873 639 17 17887 17893
mp 13009 3843 17894
intro 17895
gen 17896
mp 17782 17851 17897
intro 17898
dne 17899
mp 37 3843 17900
intro 17901
gen 17902
mp 17731 17776 17903
intro 17904
dne 17905
intro 17906
intro 17907
gen 17908
gen 17909
intro 17910
gen 17911
mp 17712 17725 17912
mp 1442 17682 17913
intro 17914
imp 17731 89
= 112 642
imp 17917 89
imp 6340 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
s 14933
= 7 17924
imp 17925 89
all 17926
imp 17927 89
* 1 17924
+ 17929 5
= 112 17930
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
imp 17928 17935
imp 17936 89
imp 17937 89
all 17938
= 435 259
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 257 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
all 17949
spec 406 5 3843
spec 17950 1 17951
spec 404 112 17952
= 127 14336
imp 17954 89
imp 9542 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
spec 17958 1 3843
= 127 240
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
imp 238 17966
imp 17967 89
= 583 259
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
imp 257 17973
imp 17974 89
= 583 278
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 276 17980
imp 17981 89
imp 17975 17982
imp 969 17983
all 17984
all 17985
= 169 974
imp 17987 89
all 17988
imp 17989 89
+ 979 17
= 127 17991
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 17990 17996
imp 17997 89
imp 17998 89
imp 17986 17999
imp 18000 89
imp 18001 89
imp 17968 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
spec 6338 17 3843
s 7886
= 232 18009
imp 18010 89
all 18011
imp 18012 89
* 1 18009
+ 18014 51
= 112 18015
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 18013 18020
imp 18021 89
* 270 127
s 18023
= 269 18024
imp 18025 89
all 18026
imp 18027 89
* 1 18024
+ 18029 267
= 435 18030
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 18028 18035
imp 18036 89
imp 818 18037
imp 1372 18038
all 18039
all 18040
imp 18041 17938
imp 18042 89
imp 18043 89
imp 18022 18044
imp 18045 89
spec 18005 5 3843
mp 18022 3843 3843
= 7 455
imp 18049 89
all 18050
imp 18051 89
* 1 455
+ 18053 5
= 583 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 18052 18059
imp 18060 89
+ 8372 1
* 12181 435
s 18063
= 18062 18064
imp 18065 89
all 18066
imp 18067 89
* 1 18064
+ 18069 2161
= 583 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18068 18075
imp 18076 89
imp 18061 18077
imp 9026 18078
* 270 583
s 18080
= 269 18081
imp 18082 89
all 18083
imp 18084 89
* 1 18081
+ 18086 267
= 590 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18085 18092
imp 18093 89
imp 599 18094
imp 17810 18095
all 18096
spec 18097 5 3843
spec 18079 1 18098
= 2582 938
imp 18100 89
all 18101
imp 18102 89
= 736 5
imp 18104 89
all 18105
imp 18106 89
imp 4502 18107
imp 9216 18108
imp 108 13017
imp 12419 18110
all 18111
spec 125 6 3843
spec 18112 583 18113
spec 18109 844 18114
mp 1372 18115 3843
spec 102 583 3843
mp 18103 18116 18117
mp 14152 18099 18118
mp 818 18119 3843
intro 18120
intro 18121
gen 18122
gen 18123
mp 18041 3843 18124
mp 17937 18125 3843
intro 18126
mp 18043 18048 18127
intro 18128
mp 18046 18047 18129
intro 18130
mp 18007 18008 18131
intro 18132
mp 6340 3843 18133
+ 1377 1
* 1643 17
s 18136
= 18135 18137
imp 18138 89
all 18139
imp 18140 89
* 1 18137
+ 18142 1376
= 112 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 18141 18148
imp 18149 89
= 633 18137
imp 18151 89
all 18152
imp 18153 89
+ 18142 127
= 112 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 18154 18160
imp 18161 89
* 8773 112
s 18163
= 902 18164
imp 18165 89
all 18166
imp 18167 89
* 1 18164
+ 18169 435
= 127 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18168 18175
imp 18176 89
= 7 18164
imp 18178 89
all 18179
imp 18180 89
+ 18169 5
= 127 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18181 18187
imp 18188 89
imp 18189 13873
imp 18177 18190
* 8895 127
s 18192
= 169 18193
imp 18194 89
all 18195
imp 18196 89
* 1 18193
+ 18198 17
= 435 18199
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18197 18204
imp 18205 89
= 7 18193
imp 18207 89
all 18208
imp 18209 89
+ 18198 5
= 435 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18210 18216
imp 18217 89
imp 18218 104
imp 18206 18219
all 18220
= 169 455
imp 18222 89
all 18223
imp 18224 89
+ 18053 17
= 583 18226
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
imp 18225 18231
imp 18232 89
imp 18061 104
imp 18233 18234
all 18235
all 18236
= 590 533
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 531 18242
imp 18243 89
= 590 688
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 687 18249
imp 18250 89
imp 18251 104
imp 18244 18252
all 18253
all 18254
all 18255
spec 701 17 3843
spec 18256 5 18257
spec 18237 632 18258
spec 18221 112 18259
spec 18191 642 18260
mp 18162 18261 3843
= 902 634
imp 18263 89
all 18264
imp 18265 89
= 5495 844
imp 18267 89
all 18268
imp 18269 89
s 14935
= 7 18271
imp 18272 89
all 18273
imp 18274 89
* 1 18271
+ 18276 5
= 127 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 18275 18282
imp 18283 89
+ 974 1
= 18285 18164
imp 18286 89
all 18287
imp 18288 89
+ 18169 973
= 127 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 18289 18295
imp 18296 89
imp 18284 18297
imp 18270 18298
imp 14152 18038
all 18300
spec 18301 127 3843
spec 18299 1 18302
spec 92 632 3843
mp 18266 18303 18304
mp 17937 18305 3843
mp 18150 18262 18306
mp 17917 18134 18307
intro 18308
mp 17920 17961 18309
intro 18310
mp 17960 3843 18311
intro 18312
gen 18313
mp 17939 17953 18314
intro 18315
dne 18316
intro 18317
mp 1356 3843 3843
intro 18319
intro 18320
mp 1358 3843 18321
intro 18322
dne 18323
mp 1356 18318 18324
intro 18325
mp 851 3843 3843
intro 18327
intro 18328
mp 1358 3843 18329
intro 18330
dne 18331
mp 851 18326 18332
intro 18333
mp 1359 3843 3843
intro 18335
intro 18336
mp 1361 3843 18337
intro 18338
dne 18339
mp 1359 18334 18340
intro 18341
mp 247 3843 3843
intro 18343
intro 18344
mp 1361 3843 18345
intro 18346
dne 18347
mp 247 18342 18348
intro 18349
mp 1362 18350 3843
mp 17923 3843 18351
intro 18352
gen 18353
mp 1364 3843 18354
intro 18355
dne 18356
mp 17916 3843 18357
intro 18358
gen 18359
mp 1367 3843 18360
intro 18361
dne 18362
intro 18363
gen 18364
gen 18365
mp 1413 17915 18366
intro 18367
= 5 51
= 17 51
= 633 18009
imp 18371 89
all 18372
imp 18373 89
+ 18014 127
= 112 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 18374 18380
imp 18381 89
= 7 18009
imp 18383 89
all 18384
imp 18385 89
+ 18014 5
= 112 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 18386 18392
imp 18393 89
imp 18394 5805
imp 18382 18395
s 7889
= 169 18397
imp 18398 89
all 18399
imp 18400 89
* 1 18397
+ 18402 17
= 127 18403
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 18401 18408
imp 18409 89
= 7 18397
imp 18411 89
all 18412
imp 18413 89
+ 18402 5
= 127 18415
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
imp 18414 18420
imp 18421 89
imp 18422 104
imp 18410 18423
all 18424
= 583 533
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 531 18430
imp 18431 89
= 583 688
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 687 18437
imp 18438 89
imp 18439 104
imp 18432 18440
all 18441
all 18442
all 18443
spec 701 5 3843
spec 18444 1 18445
spec 699 0 18446
spec 18425 17 18447
spec 18396 51 18448
mp 1329 18449 3843
mp 247 18450 3843
intro 18451
mp 1329 3843 3843
intro 18453
intro 18454
mp 1331 3843 18455
intro 18456
dne 18457
mp 1329 18452 18458
intro 18459
mp 289 3843 3843
intro 18461
intro 18462
mp 1331 3843 18463
intro 18464
dne 18465
mp 289 18460 18466
intro 18467
mp 1332 3843 3843
intro 18469
intro 18470
mp 1334 3843 18471
intro 18472
dne 18473
mp 1332 18468 18474
intro 18475
mp 1334 3843 18345
intro 18477
dne 18478
mp 247 18476 18479
intro 18480
mp 1335 18481 3843
mp 18370 3843 18482
intro 18483
gen 18484
mp 1337 3843 18485
intro 18486
dne 18487
mp 18369 3843 18488
intro 18489
gen 18490
mp 1340 3843 18491
intro 18492
dne 18493
intro 18494
gen 18495
mp 1344 18368 18496
intro 18497
imp 204 89
spec 630 1 3843
spec 629 5 18500
mp 18499 18501 3843
mp 186 3843 18502
intro 18503
dne 18504
intro 18505
gen 18506
gen 18507
mp 1317 18498 18508
intro 18509
imp 251 1231
= 2 17
imp 18512 89
all 18513
imp 18514 89
= 1233 435
imp 930 1291
imp 18517 89
imp 18518 89
imp 18516 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18515 18533
imp 18534 89
imp 18511 18535
imp 18536 89
* 55 51
= 18538 1
+ 0 5
= 18540 5
+ 0 17
= 18542 17
= 18538 5
= 736 0
imp 18545 89
all 18546
imp 18547 89
imp 18548 1231
= 2 112
imp 18550 89
all 18551
imp 18552 89
= 1233 583
imp 1070 1291
imp 18555 89
imp 18556 89
imp 18554 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18553 18571
imp 18572 89
imp 18549 18573
imp 18574 89
imp 18544 18575
imp 1402 18576
imp 301 18577
imp 1437 18578
imp 18543 18579
= 1233 112
= 633 0
imp 18582 89
all 18583
imp 18584 89
imp 18585 1231
= 2 127
imp 18587 89
all 18588
imp 18589 89
= 1233 590
imp 1796 1291
imp 18592 89
imp 18593 89
imp 18591 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 18590 18608
imp 18609 89
imp 18586 18610
imp 18611 89
imp 1284 18612
imp 999 18613
imp 1282 18614
imp 13630 18615
imp 18581 18616
all 18617
+ 0 127
= 18619 127
= 902 0
imp 18621 89
all 18622
imp 18623 89
imp 18624 1231
= 2 435
imp 18626 89
all 18627
imp 18628 89
= 1233 761
imp 1503 1291
imp 18631 89
imp 18632 89
imp 18630 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 18629 18647
imp 18648 89
imp 18625 18649
imp 18650 89
imp 1284 18651
imp 6340 18652
imp 1282 18653
imp 1258 18654
imp 18620 18655
all 18656
all 18657
= 5495 0
imp 18659 89
all 18660
imp 18661 89
imp 18662 1231
= 2 583
imp 18664 89
all 18665
imp 18666 89
= 1233 794
imp 8751 1291
imp 18669 89
imp 18670 89
imp 18668 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18667 18685
imp 18686 89
imp 18663 18687
imp 18688 89
imp 1284 18689
imp 999 18690
imp 1282 18691
imp 930 18692
imp 18516 18693
all 18694
all 18695
all 18696
= 1097 0
imp 18698 89
all 18699
imp 18700 89
imp 18701 1102
= 2 590
imp 18703 89
all 18704
imp 18705 89
= 1233 894
imp 1282 1190
imp 18708 89
imp 18709 89
imp 1147 18710
imp 18711 89
imp 18712 89
imp 18707 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
all 18725
imp 18726 89
imp 18706 18727
imp 18728 89
imp 18702 18729
imp 18730 89
imp 1096 18731
imp 999 18732
imp 1282 18733
imp 1070 18734
imp 18554 18735
all 18736
all 18737
all 18738
all 18739
spec 13820 0 13821
spec 18740 51 18741
spec 18697 5 18742
spec 18658 1 18743
spec 18618 51 18744
spec 18580 1 18745
spec 3 5 3843
mp 18541 18746 18747
mp 843 18748 3843
mp 301 18749 3843
mp 843 18750 3843
* 233 51
= 18752 1
= 18752 52
refl 18538
law 18755
subst 18754 55 1 16662 18756
subst 18753 52 1 7808 18757
mp 18539 18751 18758
mp 18537 3843 18759
intro 18760
gen 18761
mp 887 13561 18762
intro 18763
dne 18764
gen 18765
mp 1313 18510 18766
intro 18767
spec 181 583 3843
= 6346 5
imp 18770 89
all 18771
imp 18772 89
imp 2586 18773
imp 6525 18774
imp 108 7666
imp 6444 18776
all 18777
spec 125 844 3843
spec 18778 435 18779
spec 18775 583 18780
mp 1101 18781 3843
mp 1108 18782 17285
mp 13740 18769 18783
intro 18784
dne 18785
intro 18786
mp 1103 3843 18787
+ 761 583
= 18789 794
imp 5543 5587
imp 18791 89
imp 18792 89
imp 2703 18793
imp 18794 89
imp 18795 89
imp 8751 18796
imp 18797 89
imp 18798 89
imp 18790 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
spec 1208 112 3843
+ 590 435
= 18812 761
= 1097 1478
imp 18814 89
all 18815
imp 18816 89
+ 1483 590
= 17 18818
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 18817 18823
imp 18824 89
imp 18825 89
imp 1475 18826
imp 18827 89
imp 18828 89
imp 247 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 15164 89
imp 9542 18838
imp 18839 89
imp 18840 89
imp 1538 18841
imp 18842 89
imp 18843 89
imp 18837 18844
imp 18845 89
imp 18846 89
imp 18813 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
spec 18808 17 3843
imp 15156 89
imp 6340 18857
imp 18858 89
imp 18859 89
imp 1070 18860
imp 18861 89
imp 18862 89
imp 6716 18863
imp 18864 89
imp 18865 89
imp 7182 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
spec 18853 5 3843
spec 18869 1 3843
mp 1034 3843 3843
mp 1070 3843 3843
mp 1096 17588 3843
intro 18876
mp 1617 5726 18877
intro 18878
mp 1734 18875 18879
intro 18880
mp 1737 18874 18881
intro 18882
mp 1740 18873 18883
intro 18884
mp 18871 18872 18885
intro 18886
mp 18855 18856 18887
intro 18888
mp 18810 18811 18889
intro 18890
intro 18891
mp 1211 18788 18892
intro 18893
intro 18894
intro 18895
intro 18896
intro 18897
intro 18898
gen 18899
gen 18900
gen 18901
gen 18902
gen 18903
gen 18904
gen 18905
mp 1226 18768 18906
intro 18907
mp 891 3843 6303
spec 181 5 3843
imp 108 18107
imp 1731 18911
spec 18112 1 18113
spec 18912 5 18913
mp 186 18914 3843
mp 204 18915 3843
mp 13565 18910 18916
intro 18917
dne 18918
intro 18919
mp 1026 18909 18920
intro 18921
intro 18922
gen 18923
gen 18924
mp 1032 18908 18925
intro 18926
imp 1368 89
all 18928
imp 18929 89
imp 888 18930
all 18931
imp 1341 89
all 18933
imp 18934 89
ind 888
spec 18933 51 3843
mp 301 18937 3843
intro 18938
mp 18935 18936 18939
imp 14182 89
all 18941
imp 18942 89
spec 18941 58 3843
s 8684
+ 18945 1
= 18946 14157
imp 18947 89
all 18948
imp 18949 89
+ 14162 8684
= 17 18951
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 18950 18956
imp 18957 89
imp 18958 89
imp 14155 18959
imp 18960 89
imp 18961 89
imp 247 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 1402 18970
spec 884 5 3843
spec 18971 1 18972
mp 843 18973 3843
mp 882 18944 18974
intro 18975
mp 18943 3843 18976
intro 18977
gen 18978
mp 887 3843 18979
intro 18980
dne 18981
intro 18982
gen 18983
mp 18932 18940 18984
mp 889 18927 18985
intro 18986
* 634 127
s 18988
+ 18989 1
= 18990 14157
imp 18991 89
all 18992
imp 18993 89
+ 14162 18988
= 17 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
imp 18994 19000
imp 19001 89
imp 19002 89
imp 14155 19003
imp 19004 89
imp 19005 89
imp 247 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
* 844 435
s 19015
+ 19016 1
= 19017 17740
imp 19018 89
all 19019
imp 19020 89
+ 17745 19015
= 17 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19021 19027
imp 19028 89
imp 19029 89
imp 17738 19030
imp 19031 89
imp 19032 89
imp 247 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
= 7 452
imp 19042 89
all 19043
imp 19044 89
* 1 452
+ 19046 5
= 583 19047
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 19045 19052
imp 19053 89
imp 19054 266
imp 17735 19055
all 19056
all 19057
imp 19058 89
imp 19029 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
all 19065
imp 599 266
imp 17810 19067
all 19068
all 19069
imp 19070 89
imp 17828 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
* 369 17
= 794 763
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 760 19085
imp 19086 89
imp 19087 266
imp 754 19088
all 19089
all 19090
imp 19091 89
imp 750 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
all 19100
all 19101
spec 786 5 3843
spec 19102 1 19103
spec 784 369 19104
spec 19079 19080 19105
* 938 583
s 19107
+ 19108 1
= 19109 17815
imp 19110 89
all 19111
imp 19112 89
+ 17820 19107
= 17 19114
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 19113 19119
imp 19120 89
imp 19121 89
imp 17813 19122
imp 19123 89
imp 19124 89
imp 247 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
* 903 590
s 19134
+ 19135 1
= 19136 12915
imp 19137 89
all 19138
imp 19139 89
+ 12920 19134
= 17 19141
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 19140 19146
imp 19147 89
imp 19148 89
imp 12913 19149
imp 19150 89
imp 19151 89
imp 247 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
= 112 240
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
imp 238 19165
imp 19166 89
= 435 278
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 276 19172
imp 19173 89
imp 17946 19174
imp 17810 19175
all 19176
all 19177
= 112 19114
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19113 19183
imp 19184 89
imp 19185 89
imp 19178 19186
imp 19187 89
imp 19188 89
imp 19167 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
spec 19158 5 3843
spec 19192 1 3843
= 232 18397
imp 19197 89
all 19198
imp 19199 89
+ 18402 51
= 127 19201
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 19200 19206
imp 19207 89
= 302 844
imp 19209 89
all 19210
imp 19211 89
= 302 938
imp 19213 89
all 19214
imp 19215 89
* 51 127
s 19217
= 7 19218
imp 19219 89
all 19220
imp 19221 89
* 1 19218
+ 19223 5
= 435 19224
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 19222 19229
imp 19230 89
imp 19231 18394
imp 19216 19232
spec 19057 0 3843
spec 19233 51 19234
spec 306 435 3843
mp 19212 19235 19236
mp 19208 19237 3843
mp 247 3843 19238
= 5 590
imp 19240 89
* 270 435
s 19242
= 269 19243
imp 19244 89
all 19245
imp 19246 89
* 1 19243
+ 19248 267
= 583 19249
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 19247 19254
imp 19255 89
= 12896 903
imp 19257 89
all 19258
imp 19259 89
= 12182 1043
imp 19261 89
all 19262
imp 19263 89
* 12181 583
s 19265
= 7 19266
imp 19267 89
all 19268
imp 19269 89
* 1 19266
+ 19271 5
= 590 19272
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 19270 19277
imp 19278 89
* 12181 127
s 19280
= 7 19281
imp 19282 89
all 19283
imp 19284 89
* 1 19281
+ 19286 5
= 435 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19285 19292
imp 19293 89
imp 19279 19294
imp 19264 19295
imp 770 19054
imp 12910 19297
all 19298
spec 19299 6 3843
spec 19296 58 19300
= 12182 6
imp 19302 89
all 19303
imp 19304 89
imp 18107 19305
spec 175 6 3843
spec 19306 590 19307
mp 969 19308 3843
mp 19260 19301 19309
= 736 794
imp 19311 89
all 19312
imp 19313 89
* 369 583
s 19315
= 7 19316
imp 19317 89
all 19318
imp 19319 89
* 1 19316
+ 19321 5
= 590 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 19320 19327
imp 19328 89
= 18062 19266
imp 19330 89
all 19331
imp 19332 89
+ 19271 2161
= 590 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 19333 19339
imp 19340 89
imp 19329 19341
imp 19314 19342
* 270 590
s 19344
= 269 19345
imp 19346 89
all 19347
imp 19348 89
* 1 19345
+ 19350 267
= 761 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 19349 19356
imp 19357 89
imp 770 19358
imp 898 19359
all 19360
spec 19361 5 3843
spec 19343 1 19362
mp 969 19363 3843
all 19299
imp 1917 804
all 19366
all 19367
= 736 1043
imp 19369 89
all 19370
imp 19371 89
imp 695 19329
imp 19372 19373
imp 19368 19374
* 168 794
s 19376
= 7 19377
imp 19378 89
all 19379
imp 19380 89
* 1 19377
+ 19382 5
= 894 19383
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
imp 19381 19388
imp 19389 89
imp 19390 770
imp 1583 19391
all 19392
all 19393
imp 19054 770
imp 12910 19395
imp 19394 19396
all 19397
* 168 894
s 19399
= 7 19400
imp 19401 89
all 19402
imp 19403 89
* 1 19400
+ 19405 5
= 1035 19406
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
imp 19404 19411
imp 19412 89
imp 19413 803
imp 582 19414
all 19415
all 19416
imp 599 803
imp 811 19418
imp 19417 19419
all 19420
all 19421
* 168 1035
s 19423
= 7 19424
imp 19425 89
all 19426
imp 19427 89
* 1 19424
+ 19429 5
= 1156 19430
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 19428 19435
imp 19436 89
= 894 592
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 589 19442
imp 19443 89
imp 19437 19444
imp 582 19445
all 19446
all 19447
= 761 714
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
imp 712 19453
imp 19454 89
imp 19455 19390
imp 811 19456
imp 19448 19457
all 19458
all 19459
all 19460
* 168 1156
s 19462
= 7 19463
imp 19464 89
all 19465
imp 19466 89
* 1 19463
+ 19468 5
= 1119 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19467 19474
imp 19475 89
imp 19476 599
imp 582 19477
all 19478
all 19479
imp 818 19413
imp 811 19481
imp 19480 19482
all 19483
all 19484
all 19485
all 19486
= 1148 796
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 793 19492
imp 19493 89
imp 19494 599
imp 582 19495
all 19496
all 19497
= 1156 592
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
imp 589 19503
imp 19504 89
imp 818 19505
imp 811 19506
imp 19498 19507
all 19508
all 19509
all 19510
all 19511
all 19512
spec 827 435 3843
spec 19513 127 19514
spec 19487 112 19515
spec 19461 17 19516
spec 19422 938 19517
spec 19398 5 19518
spec 19375 1 19519
mp 19365 19520 3843
mp 17735 19521 3843
mp 266 19522 3843
mp 19054 19364 19523
mp 19256 19310 19524
intro 19525
imp 5544 89
imp 19527 18107
imp 121 19528
spec 210 5 3843
spec 19529 590 19530
= 736 6
imp 19532 89
all 19533
imp 19534 89
imp 19535 121
spec 338 5 3843
spec 19536 590 19537
mp 17735 19538 3843
mp 6355 19531 19539
mp 19241 19540 3843
mp 969 19526 19541
mp 285 3843 19542
intro 19543
* 6 17
s 19545
+ 19546 1
s 6
* 19548 127
s 19549
= 19547 19550
imp 19551 89
all 19552
imp 19553 89
* 1 19550
+ 19555 19545
= 435 19556
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
imp 19554 19561
imp 19562 89
subst 5494 5 590 3843 5580
+ 1045 1
* 1921 127
s 19566
= 19565 19567
imp 19568 89
all 19569
imp 19570 89
* 1 19567
+ 19572 1044
= 435 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 19571 19578
imp 19579 89
= 7 14340
imp 19581 89
all 19582
imp 19583 89
* 1 14340
+ 19585 5
= 127 19586
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 19584 19591
imp 19592 89
= 1097 14340
imp 19594 89
all 19595
imp 19596 89
+ 19585 590
= 127 19598
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
imp 19597 19603
imp 19604 89
= 6346 14366
imp 19606 89
all 19607
imp 19608 89
* 1 14366
+ 19610 761
= 435 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 19609 19616
imp 19617 89
= 7 14366
imp 19619 89
all 19620
imp 19621 89
+ 19610 5
= 435 19623
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
imp 19622 19628
imp 19629 89
imp 19630 17368
imp 19618 19631
= 169 10067
imp 19633 89
all 19634
imp 19635 89
* 1 10067
+ 19637 17
= 583 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 19636 19643
imp 19644 89
= 7 10067
imp 19646 89
all 19647
imp 19648 89
+ 19637 5
= 583 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 19649 19655
imp 19656 89
imp 19657 104
imp 19645 19658
all 19659
= 169 19316
imp 19661 89
all 19662
imp 19663 89
+ 19321 17
= 590 19665
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
imp 19664 19670
imp 19671 89
imp 19329 104
imp 19672 19673
all 19674
all 19675
= 761 533
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 531 19681
imp 19682 89
= 761 688
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
imp 687 19688
imp 19689 89
imp 19690 104
imp 19683 19691
all 19692
all 19693
all 19694
spec 701 112 3843
spec 19695 17 19696
spec 19676 590 19697
spec 19660 583 19698
spec 19632 1 19699
* 903 435
s 19701
= 1097 19702
imp 19703 89
all 19704
imp 19705 89
* 1 19702
+ 19707 590
= 583 19708
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
imp 19706 19713
imp 19714 89
= 6346 903
imp 19716 89
all 19717
imp 19718 89
= 6440 1043
imp 19720 89
all 19721
imp 19722 89
* 1043 583
s 19724
= 7 19725
imp 19726 89
all 19727
imp 19728 89
* 1 19725
+ 19730 5
= 590 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19729 19736
imp 19737 89
imp 19738 19630
imp 19723 19739
spec 19299 590 3843
spec 19740 583 19741
spec 92 938 3843
mp 19719 19742 19743
mp 19715 19744 3843
mp 19605 19700 19745
= 169 496
imp 19747 89
all 19748
imp 19749 89
* 1 496
+ 19751 17
= 435 19752
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 19750 19757
imp 19758 89
subst 19759 5 590 3843 3843
mp 19593 19746 19760
subst 19580 583 1 19761 3843
subst 19563 590 5 19564 19762
mp 285 3843 19763
intro 19764
mp 19241 19544 19765
intro 19766
dne 19767
intro 19768
intro 19769
gen 19770
gen 19771
mp 17738 3843 19772
mp 19029 19773 3843
intro 19774
mp 19032 19239 19775
intro 19776
mp 19035 19196 19777
intro 19778
mp 19194 19195 19779
intro 19780
intro 19781
mp 19058 3843 3843
intro 19783
intro 19784
mp 19060 3843 19785
intro 19786
dne 19787
mp 19058 19782 19788
intro 19789
mp 19029 3843 3843
intro 19791
intro 19792
mp 19060 3843 19793
intro 19794
dne 19795
mp 19029 19790 19796
intro 19797
mp 19061 19798 3843
mp 19160 3843 19799
intro 19800
gen 19801
mp 19063 3843 19802
intro 19803
dne 19804
mp 19133 3843 19805
intro 19806
gen 19807
mp 19066 19106 19808
intro 19809
dne 19810
intro 19811
mp 750 3843 3843
intro 19813
intro 19814
mp 833 3843 19815
intro 19816
dne 19817
mp 750 19812 19818
intro 19819
mp 831 3843 3843
intro 19821
intro 19822
mp 833 3843 19823
intro 19824
dne 19825
mp 831 19820 19826
intro 19827
mp 834 3843 3843
intro 19829
intro 19830
mp 836 3843 19831
intro 19832
dne 19833
mp 834 19828 19834
intro 19835
mp 836 3843 18345
intro 19837
dne 19838
mp 247 19836 19839
intro 19840
mp 837 19841 3843
mp 19041 3843 19842
intro 19843
gen 19844
mp 839 3843 19845
intro 19846
dne 19847
mp 19014 3843 19848
intro 19849
gen 19850
mp 842 3843 19851
intro 19852
dne 19853
intro 19854
gen 19855
gen 19856
mp 885 18987 19857
intro 19858
* 369 590
s 19860
= 7 19861
imp 19862 89
all 19863
imp 19864 89
* 1 19861
+ 19866 5
= 761 19867
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 19865 19872
imp 19873 89
imp 19874 89
all 19875
imp 803 89
all 19877
imp 19878 89
= 894 259
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
imp 257 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
all 19889
spec 406 583 3843
spec 19890 435 19891
spec 19879 5 19892
= 169 19861
imp 19894 89
all 19895
imp 19896 89
+ 19866 17
= 761 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 19897 19903
imp 19904 89
* 632 761
s 19906
= 7 19907
imp 19908 89
all 19909
imp 19910 89
* 1 19907
+ 19912 5
= 794 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19911 19918
imp 19919 89
* 632 583
s 19921
= 169 19922
imp 19923 89
all 19924
imp 19925 89
* 1 19922
+ 19927 17
= 590 19928
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 19926 19933
imp 19934 89
= 7 19922
imp 19936 89
all 19937
imp 19938 89
+ 19927 5
= 590 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19939 19945
imp 19946 89
imp 19947 104
imp 19935 19948
* 634 590
s 19950
= 169 19951
imp 19952 89
all 19953
imp 19954 89
* 1 19951
+ 19956 17
= 761 19957
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 19955 19962
imp 19963 89
= 7 19951
imp 19965 89
all 19966
imp 19967 89
+ 19956 5
= 761 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19968 19974
imp 19975 89
imp 19976 104
imp 19964 19977
all 19978
* 369 761
s 19980
= 169 19981
imp 19982 89
all 19983
imp 19984 89
* 1 19981
+ 19986 17
= 794 19987
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
imp 19985 19992
imp 19993 89
= 7 19981
imp 19995 89
all 19996
imp 19997 89
+ 19986 5
= 794 19999
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
imp 19998 20004
imp 20005 89
imp 20006 104
imp 19994 20007
all 20008
all 20009
= 894 533
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 531 20015
imp 20016 89
= 894 688
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
imp 687 20022
imp 20023 89
imp 20024 104
imp 20017 20025
all 20026
all 20027
all 20028
spec 701 435 3843
spec 20029 127 20030
spec 20010 17 20031
spec 19979 1 20032
spec 19949 5 20033
imp 19920 19947
imp 1577 20035
imp 754 19391
all 20037
spec 20038 17 3843
spec 20036 1 20039
mp 1911 20040 3843
mp 19874 20041 3843
mp 18061 20034 20042
mp 18233 20043 3843
subst 19920 1 5 20044 3843
mp 19905 3843 20045
intro 20046
gen 20047
mp 19876 19893 20048
intro 20049
dne 20050
intro 20051
intro 20052
intro 20053
gen 20054
gen 20055
gen 20056
gen 20057
gen 20058
gen 20059
gen 20060
mp 828 19859 20061
intro 20062
imp 434 354
imp 315 20064
all 20065
+ 435 17
+ 20067 1
= 20068 5
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
imp 20066 20073
imp 20074 89
imp 20075 89
imp 315 20076
imp 20077 89
imp 20078 89
all 20079
+ 1771 1
= 20081 5
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 357 20086
imp 20087 89
imp 20088 89
imp 315 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
spec 367 113 3843
spec 20094 5 20095
imp 803 266
imp 1372 20097
all 20098
all 20099
imp 20100 89
imp 1425 20101
imp 20102 89
imp 20103 89
all 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 770 721
imp 754 20110
all 20111
all 20112
imp 20113 89
all 20114
imp 6108 354
imp 315 20116
all 20117
imp 803 721
imp 1372 20119
all 20120
all 20121
imp 20122 89
all 20123
imp 20124 89
imp 2763 20125
imp 20118 20126
imp 315 20127
imp 19390 721
imp 582 20129
all 20130
all 20131
imp 20132 89
all 20133
imp 20134 89
imp 2586 20135
imp 357 20136
imp 315 20137
all 20138
= 1035 592
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
imp 589 20144
imp 20145 89
imp 20146 721
imp 582 20147
all 20148
all 20149
imp 20150 89
all 20151
imp 20152 89
imp 4502 20153
imp 357 20154
imp 315 20155
all 20156
all 20157
spec 734 127 3843
spec 20158 112 20159
spec 20139 17 20160
spec 20128 1 20161
mp 315 20162 3843
mp 20066 20163 3843
= 2228 20067
imp 20165 89
all 20166
imp 20167 89
= 1104 1771
imp 20169 89
all 20170
imp 20171 89
imp 20085 2763
imp 20172 20173
= 2582 17
imp 20175 89
all 20176
imp 20177 89
imp 108 2586
imp 20178 20179
all 20180
spec 125 127 3843
spec 20181 3386 20182
spec 20174 1 20183
= 3386 3386
spec 20166 5 3843
refl 3386
law 20187
mp 20185 20186 20188
intro 20189
mp 20168 20184 20190
mp 20072 20191 3843
mp 2677 20164 20192
imp 19390 266
imp 969 20194
all 20195
all 20196
imp 20197 89
imp 13618 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
= 633 18945
imp 20207 89
all 20208
imp 20209 89
* 1 18945
+ 20211 127
= 5 20212
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20210 20217
imp 20218 89
= 127 19047
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 19045 20224
imp 20225 89
= 112 19047
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
imp 19045 20231
imp 20232 89
imp 20226 20233
imp 1372 20234
all 20235
all 20236
imp 20237 89
imp 20219 20238
imp 20239 89
imp 20240 89
all 20241
imp 6108 487
imp 315 20243
all 20244
imp 8509 568
imp 315 20246
all 20247
s 9547
= 169 20249
imp 20250 89
all 20251
imp 20252 89
* 1 20249
+ 20254 17
= 5 20255
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 20253 20260
imp 20261 89
= 435 592
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 589 20267
imp 20268 89
imp 20269 606
imp 969 20270
all 20271
all 20272
imp 20273 89
imp 20262 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 350 20279
imp 20248 20280
imp 564 20281
imp 350 439
imp 315 20283
all 20284
= 5 18226
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
imp 18225 20290
imp 20291 89
= 583 763
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
imp 760 20297
imp 20298 89
= 112 763
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 760 20304
imp 20305 89
imp 20299 20306
imp 582 20307
all 20308
all 20309
imp 20310 89
imp 20292 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 434 20316
imp 20285 20317
imp 430 20318
all 20319
spec 622 1 3843
spec 621 5 20321
spec 20320 112 20322
spec 20282 17 20323
mp 311 20324 3843
mp 20245 20325 3843
= 20081 17
imp 20327 89
all 20328
imp 20329 89
= 113 1771
imp 20331 89
all 20332
imp 20333 89
= 128 9116
imp 20335 89
all 20336
imp 20337 89
+ 9116 1
= 20339 5
imp 20340 89
all 20341
imp 20342 89
imp 20343 706
imp 20338 20344
imp 108 2677
imp 4746 20346
all 20347
spec 125 17 3843
spec 20348 20067 20349
spec 20345 5 20350
+ 17 435
= 20352 20067
spec 20332 435 3843
spec 4297 435 4298
mp 20353 20354 20355
intro 20356
mp 20334 20351 20357
mp 20330 20358 3843
mp 117 20326 20359
= 5495 940
imp 20361 89
all 20362
imp 20363 89
+ 945 583
= 17 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20364 20370
imp 20371 89
imp 19413 266
imp 934 20373
all 20374
all 20375
imp 20376 89
imp 20372 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
spec 20383 1 3843
imp 803 20233
imp 1372 20387
all 20388
all 20389
imp 20390 89
imp 20219 20391
imp 20392 89
spec 20201 17 3843
mp 20219 3843 3843
= 435 19322
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 19320 20400
imp 20401 89
= 127 19322
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
imp 19320 20407
imp 20408 89
imp 20402 20409
imp 9216 20410
= 435 763
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 760 20416
imp 20417 89
imp 20299 20418
imp 934 20419
all 20420
spec 20421 5 3843
spec 20411 1 20422
mp 1372 20423 3843
* 369 794
s 20425
= 7 20426
imp 20427 89
all 20428
imp 20429 89
* 1 20426
+ 20431 5
= 894 20432
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
imp 20430 20437
imp 20438 89
imp 20439 20402
imp 9216 20440
imp 19413 20299
imp 934 20442
all 20443
spec 20444 5 3843
spec 20441 1 20445
mp 1372 20446 3843
mp 803 20447 3843
mp 20226 20424 20448
intro 20449
intro 20450
gen 20451
gen 20452
mp 20390 20395 20453
intro 20454
mp 20393 20394 20455
intro 20456
mp 20203 20386 20457
intro 20458
intro 20459
mp 20237 3843 3843
intro 20461
intro 20462
mp 20239 3843 20463
intro 20464
dne 20465
mp 20237 20460 20466
intro 20467
intro 20395
intro 20469
mp 20239 3843 20470
intro 20471
dne 20472
mp 20219 20468 20473
intro 20474
mp 20240 20475 3843
mp 20385 3843 20476
intro 20477
gen 20478
mp 20242 20360 20479
intro 20480
dne 20481
mp 20206 3843 20482
intro 20483
gen 20484
mp 20115 20193 20485
intro 20486
dne 20487
intro 20488
mp 20072 3843 3843
intro 20490
intro 20491
mp 20074 3843 20492
intro 20493
dne 20494
mp 20072 20489 20495
intro 20496
mp 20066 3843 3843
intro 20498
intro 20499
mp 20074 3843 20500
intro 20501
dne 20502
mp 20066 20497 20503
intro 20504
mp 20075 3843 3843
intro 20506
intro 20507
mp 20077 3843 20508
intro 20509
dne 20510
mp 20075 20505 20511
intro 20512
mp 315 3843 3843
intro 20514
intro 20515
mp 20077 3843 20516
intro 20517
dne 20518
mp 315 20513 20519
intro 20520
mp 20078 20521 3843
mp 20109 3843 20522
intro 20523
gen 20524
mp 20080 20096 20525
intro 20526
dne 20527
gen 20528
gen 20529
gen 20530
gen 20531
mp 787 20063 20532
intro 20533
imp 770 20233
imp 5969 20535
all 20536
all 20537
imp 20538 89
all 20539
imp 20540 89
imp 350 20541
all 20542
spec 20542 5 3843
spec 92 5 3843
mp 13570 20544 20545
intro 20546
= 169 632
imp 20548 89
all 20549
imp 20550 89
imp 20551 20535
all 20552
all 20553
imp 20554 89
all 20555
imp 20556 89
imp 494 20557
imp 20542 20558
all 20559
imp 251 722
all 20561
all 20562
imp 20563 89
all 20564
imp 20565 89
imp 18515 20566
ind 20542
= 0 259
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 257 20573
imp 20574 89
imp 19054 20575
imp 251 20576
all 20577
all 20578
spec 20564 0 3843
imp 97 18107
imp 18548 20581
spec 18112 0 18113
spec 20582 5 20583
mp 251 20584 3843
spec 97 5 3843
mp 18515 20585 20586
mp 13565 18910 20587
intro 20588
dne 20589
intro 20590
intro 20591
gen 20592
gen 20593
mp 20579 20580 20594
intro 20595
intro 20596
mp 20567 20568 20597
mp 350 3843 3843
= 169 634
imp 20600 89
all 20601
imp 20602 89
imp 803 606
imp 20603 20604
all 20605
all 20606
imp 20607 89
all 20608
imp 20609 89
imp 19329 89
all 20611
imp 770 89
all 20613
imp 20614 89
= 794 259
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 257 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
all 20625
spec 406 435 3843
spec 20626 127 20627
spec 20615 5 20628
imp 19390 20306
imp 848 20630
all 20631
all 20632
imp 20633 89
all 20634
imp 20635 89
* 632 435
s 20637
= 169 20638
imp 20639 89
all 20640
imp 20641 89
* 1 20638
+ 20643 17
= 5 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20642 20649
imp 20650 89
imp 20418 20306
imp 754 20652
all 20653
all 20654
imp 20655 89
imp 20651 20656
imp 20657 89
imp 20658 89
all 20659
= 302 435
imp 20661 89
all 20662
imp 20663 89
= 59 583
imp 20665 89
all 20666
imp 20667 89
imp 6108 20668
imp 315 20669
all 20670
* 634 583
s 20672
= 169 20673
imp 20674 89
all 20675
imp 20676 89
* 1 20673
+ 20678 17
= 5 20679
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
imp 20677 20684
imp 20685 89
= 583 796
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 793 20691
imp 20692 89
= 112 796
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 793 20698
imp 20699 89
imp 20693 20700
imp 1372 20701
all 20702
all 20703
imp 20704 89
imp 20686 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
imp 6108 20710
imp 20671 20711
imp 20664 20712
= 302 583
imp 20714 89
all 20715
imp 20716 89
= 59 590
imp 20718 89
all 20719
imp 20720 89
imp 350 20721
imp 315 20722
all 20723
= 5 19898
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 19897 20729
imp 20730 89
= 590 19383
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
imp 19381 20736
imp 20737 89
= 112 19383
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 19381 20743
imp 20744 89
imp 20738 20745
imp 582 20746
all 20747
all 20748
imp 20749 89
imp 20731 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 8509 20755
imp 20724 20756
imp 20717 20757
all 20758
= 761 592
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 589 20764
imp 20765 89
imp 20766 606
imp 582 20767
all 20768
all 20769
imp 20770 89
imp 578 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 350 20776
imp 571 20777
imp 564 20778
all 20779
all 20780
spec 622 5 3843
spec 20781 112 20782
spec 20759 17 20783
spec 20713 1 20784
mp 430 20785 3843
= 8 590
imp 20787 89
all 20788
imp 20789 89
imp 20790 20668
imp 315 20791
spec 20792 1 3843
mp 315 20793 3843
imp 2677 108
imp 4741 20795
spec 125 1 3843
spec 124 112 20797
spec 20796 435 20798
mp 434 20799 3843
mp 12681 20800 3843
mp 8509 20794 20801
intro 20802
intro 20803
gen 20804
mp 442 20786 20805
= 2582 127
imp 20807 89
all 20808
imp 20809 89
imp 4502 108
imp 6355 20811
spec 124 583 20797
spec 20812 112 20813
* 632 590
s 20815
= 7 20816
imp 20817 89
all 20818
imp 20819 89
* 1 20816
+ 20821 5
= 761 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 20820 20827
imp 20828 89
= 8 761
imp 20830 89
all 20831
imp 20832 89
imp 20829 20833
imp 803 7671
all 20835
= 8 894
imp 20837 89
all 20838
imp 20839 89
imp 19886 20840
all 20841
all 20842
spec 627 583 3843
spec 20843 435 20844
spec 20836 17 20845
spec 20834 1 20846
mp 19329 20847 3843
mp 20790 20814 20848
mp 20810 20849 3843
mp 434 20806 20850
imp 19413 20700
imp 14152 20852
all 20853
all 20854
imp 20855 89
all 20856
imp 20857 89
spec 20856 1 3843
= 5 435
imp 20860 89
= 583 19999
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 19998 20866
imp 20867 89
= 127 19999
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 19998 20873
imp 20874 89
imp 20868 20875
imp 4561 20876
= 435 19383
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
imp 19381 20882
imp 20883 89
imp 20738 20884
imp 969 20885
all 20886
spec 20887 5 3843
spec 20877 1 20888
mp 754 20889 3843
* 369 894
s 20891
= 7 20892
imp 20893 89
all 20894
imp 20895 89
* 1 20892
+ 20897 5
= 1035 20898
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 20896 20903
imp 20904 89
imp 20905 20868
imp 4561 20906
imp 19437 20738
imp 969 20908
all 20909
spec 20910 5 3843
spec 20907 1 20911
mp 754 20912 3843
mp 19390 20913 3843
mp 20418 20890 20914
intro 20915
spec 19529 435 19530
spec 19536 435 19537
mp 848 20918 3843
mp 11827 20917 20919
mp 20861 20920 3843
mp 754 20916 20921
mp 20306 3843 20922
intro 20923
* 6 761
s 20925
= 169 20926
imp 20927 89
all 20928
imp 20929 89
* 1 20926
+ 20931 17
= 127 20932
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 20930 20937
imp 20938 89
subst 5494 5 435 3843 5580
* 844 794
s 20941
= 7 20942
imp 20943 89
all 20944
imp 20945 89
* 1 20942
+ 20947 5
= 894 20948
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
imp 20946 20953
imp 20954 89
* 938 761
s 20956
= 7 20957
imp 20958 89
all 20959
imp 20960 89
* 1 20957
+ 20962 5
= 127 20963
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
imp 20961 20968
imp 20969 89
= 633 20942
imp 20971 89
all 20972
imp 20973 89
+ 20947 127
= 894 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20974 20980
imp 20981 89
* 938 894
s 20983
= 902 20984
imp 20985 89
all 20986
imp 20987 89
* 1 20984
+ 20989 435
= 1035 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20988 20995
imp 20996 89
= 7 20984
imp 20998 89
all 20999
imp 21000 89
+ 20989 5
= 1035 21002
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 21001 21007
imp 21008 89
imp 21009 13873
imp 20997 21010
* 903 1035
s 21012
= 169 21013
imp 21014 89
all 21015
imp 21016 89
* 1 21013
+ 21018 17
= 1156 21019
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 21017 21024
imp 21025 89
= 7 21013
imp 21027 89
all 21028
imp 21029 89
+ 21018 5
= 1156 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21030 21036
imp 21037 89
imp 21038 104
imp 21026 21039
all 21040
* 369 1156
s 21042
= 169 21043
imp 21044 89
all 21045
imp 21046 89
* 1 21043
+ 21048 17
= 1119 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21047 21054
imp 21055 89
= 7 21043
imp 21057 89
all 21058
imp 21059 89
+ 21048 5
= 1119 21061
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
imp 21060 21066
imp 21067 89
imp 21068 104
imp 21056 21069
all 21070
all 21071
= 1148 533
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
imp 531 21077
imp 21078 89
= 1148 688
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
imp 687 21084
imp 21085 89
imp 21086 104
imp 21079 21087
all 21088
all 21089
all 21090
spec 701 794 3843
spec 21091 761 21092
spec 21072 435 21093
spec 21041 112 21094
spec 21011 1 21095
mp 20982 21096 3843
mp 20955 21097 3843
subst 20970 112 1 21098 3843
intro 21099
* 6 894
s 21101
= 169 21102
imp 21103 89
all 21104
imp 21105 89
* 1 21102
+ 21107 17
= 1035 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21106 21113
imp 21114 89
subst 17408 435 5 20940 17468
subst 21115 5 435 21116 3843
mp 20955 21100 21117
subst 20939 435 5 20940 21118
mp 20306 3843 21119
intro 21120
mp 20861 20924 21121
intro 21122
dne 21123
intro 21124
intro 21125
gen 21126
gen 21127
mp 20633 20859 21128
intro 21129
intro 21130
mp 20655 3843 3843
intro 21132
intro 21133
mp 20657 3843 21134
intro 21135
dne 21136
mp 20655 21131 21137
intro 21138
mp 20651 3843 3843
intro 21140
intro 21141
mp 20657 3843 21142
intro 21143
dne 21144
mp 20651 21139 21145
intro 21146
mp 20658 21147 3843
mp 20858 3843 21148
intro 21149
gen 21150
mp 20660 20851 21151
intro 21152
dne 21153
mp 20636 3843 21154
intro 21155
gen 21156
mp 20612 20629 21157
intro 21158
dne 21159
mp 20610 3843 21160
intro 21161
gen 21162
mp 20540 20599 21163
intro 21164
dne 21165
intro 21166
= 25 168
imp 21168 89
all 21169
imp 21170 89
imp 186 108
imp 21171 21172
spec 124 193 20797
spec 21173 17 21174
spec 102 1 3843
mp 102 21175 21176
mp 494 21177 3843
mp 350 21167 21178
intro 21179
intro 21180
gen 21181
mp 20560 20598 21182
mp 20543 20547 21183
intro 21184
intro 21185
intro 21186
gen 21187
gen 21188
gen 21189
gen 21190
mp 735 20534 21191
intro 21192
+ 541 5
= 21194 435
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 687 21199
imp 21200 89
+ 541 17
= 21202 435
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
imp 531 21207
imp 21208 89
= 736 20638
imp 21210 89
all 21211
imp 21212 89
* 20638 1
+ 21214 112
= 21215 583
imp 21216 89
all 21217
imp 21218 89
imp 21219 89
imp 21213 21220
imp 21221 89
= 7 20638
imp 21223 89
all 21224
imp 21225 89
+ 21214 5
= 21227 583
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 21226 21232
imp 21233 89
imp 21234 5544
imp 21222 21235
* 20673 1
+ 21237 17
= 21238 590
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 20677 21243
imp 21244 89
= 7 20673
imp 21246 89
all 21247
imp 21248 89
+ 21237 5
= 21250 590
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
imp 21249 21255
imp 21256 89
imp 21257 104
imp 21245 21258
all 21259
= 658 761
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
imp 657 21265
imp 21266 89
= 375 761
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
imp 373 21272
imp 21273 89
imp 21274 104
imp 21267 21275
all 21276
all 21277
spec 677 127 3843
spec 21278 252 21279
spec 21260 5 21280
spec 21236 1 21281
+ 20643 5
= 583 21283
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 21226 21288
imp 21289 89
imp 21290 21234
* 585 1
+ 21292 5
= 21293 590
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 589 21298
imp 21299 89
imp 599 21300
all 21301
= 761 259
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 257 21307
imp 21308 89
= 389 761
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 257 21314
imp 21315 89
imp 21309 21316
all 21317
all 21318
spec 682 127 3843
spec 21319 112 21320
spec 21302 17 21321
spec 21291 5 21322
mp 540 21323 3843
mp 21209 21282 21324
spec 21291 1 21322
mp 695 21326 3843
mp 21201 21325 21327
intro 21328
intro 21329
gen 21330
gen 21331
gen 21332
gen 21333
gen 21334
mp 702 21193 21335
intro 21336
mp 257 3843 3843
intro 21338
intro 21339
mp 265 3843 21340
intro 21341
dne 21342
mp 257 3843 21343
mp 263 3843 3843
intro 21345
intro 21346
mp 265 3843 21347
intro 21348
dne 21349
spec 21204 1 3843
* 499 5
+ 21352 17
= 21353 1
subst 8493 127 259 3843 8519
= 21353 42
= 541 532
spec 66 253 3843
spec 21357 1 21358
refl 389
law 21360
subst 21356 388 258 21359 21361
subst 21354 259 127 21355 21362
mp 390 21351 21363
intro 21364
mp 21206 3843 21365
intro 21366
gen 21367
mp 262 21350 21368
intro 21369
dne 21370
mp 393 21344 21371
intro 21372
intro 21373
gen 21374
gen 21375
gen 21376
gen 21377
mp 683 21337 21378
intro 21379
imp 644 89
all 21381
+ 639 17
= 640 21383
= 4277 4296
imp 21385 13851
spec 17561 17 17562
spec 21386 639 21387
+ 14933 127
= 21389 1
+ 14336 112
+ 14933 112
= 21391 21392
imp 350 5544
imp 121 21394
spec 214 5 3843
spec 21395 1 21396
= 736 634
imp 21398 89
all 21399
imp 21400 89
+ 1376 112
= 21402 583
+ 14336 127
= 21404 583
imp 21405 204
imp 21403 21406
imp 12739 21407
+ 973 127
= 21409 590
+ 15276 435
= 21411 590
imp 21412 204
imp 21410 21413
imp 12839 21414
all 21415
= 5495 903
imp 21417 89
all 21418
imp 21419 89
+ 939 435
= 21421 761
+ 15125 17
= 21423 761
imp 21424 204
imp 21422 21425
imp 21420 21426
all 21427
all 21428
+ 904 112
= 21430 794
* 903 1
+ 21432 17
= 21433 794
imp 21434 204
imp 21431 21435
imp 13145 21436
all 21437
all 21438
all 21439
= 640 894
= 643 894
imp 21442 204
imp 21441 21443
imp 638 21444
all 21445
all 21446
all 21447
all 21448
spec 652 435 3843
spec 21449 127 21450
spec 21440 17 21451
spec 21429 112 21452
spec 21416 1 21453
spec 21408 5 21454
mp 21401 21455 3843
mp 644 21456 3843
mp 641 21457 3843
mp 108 21397 21458
= 21389 583
= 21391 583
imp 21461 350
imp 21460 21462
imp 8783 21463
+ 973 435
= 21465 590
+ 15276 127
= 21467 590
imp 21468 204
imp 21466 21469
imp 8905 21470
all 21471
+ 939 583
= 21473 761
imp 21474 21425
imp 13043 21475
all 21476
all 21477
spec 21440 112 21451
spec 21478 17 21479
spec 21472 5 21480
spec 21464 1 21481
mp 638 21482 3843
mp 641 21483 3843
mp 644 21484 3843
mp 204 21459 21485
subst 5494 5 1 21486 5580
subst 5583 1 5 21487 5694
refl 21383
law 21489
subst 21393 5 1 21488 21490
= 1 21402
refl 643
law 21493
subst 21492 643 435 3843 21494
subst 6502 643 21383 21491 21495
subst 21390 435 21383 21496 3843
mp 21384 21388 21497
mp 13009 3843 21498
intro 21499
gen 21500
mp 21382 3843 21501
intro 21502
dne 21503
mp 37 3843 21504
intro 21505
gen 21506
mp 661 3843 21507
intro 21508
dne 21509
intro 21510
mp 669 3843 3843
intro 21512
intro 21513
mp 671 3843 21514
intro 21515
dne 21516
mp 669 21511 21517
intro 21518
mp 373 3843 3843
intro 21520
intro 21521
mp 671 3843 21522
intro 21523
dne 21524
mp 373 21519 21525
intro 21526
mp 672 21527 3843
intro 21528
mp 662 3843 3843
intro 21530
intro 21531
mp 664 3843 21532
intro 21533
dne 21534
mp 662 21529 21535
intro 21536
mp 657 3843 3843
intro 21538
intro 21539
mp 664 3843 21540
intro 21541
dne 21542
mp 657 21537 21543
intro 21544
mp 665 21545 3843
intro 21546
intro 21547
gen 21548
gen 21549
gen 21550
gen 21551
mp 678 21380 21552
intro 21553
s 21389
+ 21555 1
= 21556 21389
imp 21557 89
all 21558
imp 21559 89
spec 181 640 3843
+ 21402 1
= 21562 21389
imp 21563 89
all 21564
imp 21565 89
= 21556 21402
imp 21567 89
all 21568
imp 21569 89
+ 14935 435
s 21571
+ 21572 1
+ 6503 127
= 21573 21574
imp 21575 89
all 21576
imp 21577 89
+ 21574 1
= 21579 5
imp 21580 89
all 21581
imp 21582 89
= 21573 5
imp 21584 89
all 21585
imp 21586 89
imp 21583 21587
imp 21578 21588
* 938 127
+ 21590 583
s 21591
+ 21592 1
= 21593 17
imp 21594 89
all 21595
imp 21596 89
= 21593 5
imp 21598 89
all 21599
imp 21600 89
imp 108 21601
imp 21597 21602
all 21603
s 640
spec 125 21605 3843
spec 21604 643 21606
spec 21589 640 21607
+ 14933 634
+ 21609 1
= 21610 21402
imp 21611 89
all 21612
imp 21613 89
= 21556 21609
imp 21615 89
all 21616
imp 21617 89
+ 14935 844
= 21573 21619
imp 21620 89
all 21621
imp 21622 89
+ 21619 1
= 21624 5
imp 21625 89
all 21626
imp 21627 89
imp 21628 21587
imp 21623 21629
+ 639 632
spec 21604 21631 21606
spec 21630 643 21632
+ 14933 632
+ 21634 1
= 21635 21609
imp 21636 89
all 21637
imp 21638 89
= 21556 21634
imp 21640 89
all 21641
imp 21642 89
+ 14935 634
= 21573 21644
imp 21645 89
all 21646
imp 21647 89
+ 21644 1
= 21649 5
imp 21650 89
all 21651
imp 21652 89
imp 21653 21587
imp 21648 21654
+ 639 369
spec 21604 21656 21606
spec 21655 21631 21657
= 21605 21656
= 21555 1
imp 21660 21587
spec 110 21605 3843
spec 21661 21656 21662
= 1 21634
addS 639 112
law 21665
refl 21656
law 21667
subst 21664 21656 21605 21666 21668
mp 21659 21663 21669
mp 21643 21658 21670
+ 14933 1
= 21672 14933
imp 21673 89
all 21674
imp 21675 89
+ 14935 1
= 21677 14935
imp 21678 89
all 21679
imp 21680 89
+ 14935 5
= 21649 21682
imp 21683 89
all 21684
imp 21685 89
imp 9512 21686
imp 21681 21687
+ 21590 1
= 21689 21590
imp 21690 89
all 21691
imp 21692 89
+ 21590 17
+ 21694 1
+ 21590 5
= 21695 21696
imp 21697 89
all 21698
imp 21699 89
imp 108 21700
imp 21693 21701
all 21702
+ 19701 1
= 21704 112
imp 21705 89
all 21706
imp 21707 89
+ 19701 17
+ 21709 1
= 21710 135
imp 21711 89
all 21712
imp 21713 89
imp 108 21714
imp 21708 21715
all 21716
all 21717
spec 144 639 3843
spec 21718 639 21719
spec 21703 369 21720
spec 21688 632 21721
spec 92 639 3843
mp 21676 21722 21723
mp 638 21724 3843
mp 21639 21671 21725
mp 21618 21633 21726
+ 1376 1
= 21728 21402
imp 21729 89
all 21730
imp 21731 89
= 21610 1376
imp 21733 89
all 21734
imp 21735 89
= 21624 6503
imp 21737 89
all 21738
imp 21739 89
+ 6503 1
= 21741 5
imp 21742 89
all 21743
imp 21744 89
imp 21745 21628
imp 21740 21746
+ 21590 938
+ 21748 1
= 21749 17
imp 21750 89
all 21751
imp 21752 89
= 21749 5
imp 21754 89
all 21755
imp 21756 89
imp 108 21757
imp 21753 21758
all 21759
spec 125 21631 3843
spec 21760 642 21761
spec 21747 643 21762
* 634 168
+ 21764 1
= 21765 1376
imp 21766 89
all 21767
imp 21768 89
= 21610 21764
imp 21770 89
all 21771
imp 21772 89
* 844 369
= 21624 21774
imp 21775 89
all 21776
imp 21777 89
+ 21774 1
= 21779 5
imp 21780 89
all 21781
imp 21782 89
imp 21783 21628
imp 21778 21784
* 632 6
spec 21760 21786 21761
spec 21785 642 21787
= 21631 21786
= 21609 1
imp 21790 21628
spec 110 21631 3843
spec 21791 21786 21792
= 1 21764
mulS 632 5
law 21795
refl 21786
law 21797
subst 21794 21786 21631 21796 21798
mp 21789 21793 21799
mp 21773 21788 21800
= 21779 973
imp 21802 89
all 21803
imp 21804 89
imp 18107 21805
imp 18270 21806
= 1097 938
imp 21808 89
all 21809
imp 21810 89
+ 9626 1
= 21812 939
imp 21813 89
all 21814
imp 21815 89
imp 108 21816
imp 21811 21817
all 21818
* 903 17
+ 21820 1
= 21821 148
imp 21822 89
all 21823
imp 21824 89
imp 108 21825
imp 8988 21826
all 21827
all 21828
spec 157 632 3843
spec 21829 632 21830
spec 21819 6 21831
spec 21807 1 21832
mp 18266 21833 18304
mp 186 21834 3843
mp 21769 21801 21835
mp 21736 21763 21836
= 643 643
spec 21730 17 3843
mp 21838 21839 21494
intro 21840
mp 21732 21837 21841
mp 21614 21727 21842
mp 21570 21608 21843
= 643 640
= 21402 1
imp 21846 21583
spec 110 643 3843
spec 21847 640 21848
= 1 21389
refl 640
law 21851
subst 21850 640 435 3843 21852
subst 21846 435 640 21853 3843
mp 21845 21849 21854
mp 21566 21844 21855
mp 21560 21561 21856
intro 21857
mp 186 21858 18502
intro 21859
dne 21860
intro 21861
intro 21862
intro 21863
gen 21864
gen 21865
gen 21866
gen 21867
gen 21868
gen 21869
mp 653 21554 21870
intro 21871
imp 5583 89
spec 210 1 3843
spec 209 5 21874
mp 204 21875 6261
imp 5544 121
spec 110 5 3843
spec 21877 1 21878
subst 5583 1 5 3843 5694
mp 104 21879 21880
mp 108 3843 21881
intro 21882
mp 21873 21876 21883
intro 21884
gen 21885
gen 21886
mp 631 21872 21887
intro 21888
+ 5 258
= 21890 127
spec 4739 258 3843
* 5 499
+ 17 21893
= 21894 1
= 25 42
spec 15 5 3843
spec 21896 258 21897
subst 21895 259 127 21355 21898
mp 21891 21892 21899
intro 21900
mp 4741 3843 21901
intro 21902
gen 21903
mp 262 21350 21904
intro 21905
dne 21906
intro 21907
gen 21908
gen 21909
gen 21910
gen 21911
mp 628 21889 21912
intro 21913
* 6 435
s 21915
* 21916 1
* 20638 17
s 21918
= 21917 21919
imp 21920 89
all 21921
imp 21922 89
imp 2490 21923
all 21924
imp 21925 89
all 21926
imp 204 439
imp 315 21928
all 21929
* 6 583
s 21931
* 21932 1
* 19316 17
s 21934
= 21933 21935
imp 21936 89
all 21937
imp 21938 89
imp 494 21939
all 21940
imp 21941 89
all 21942
imp 21943 89
imp 21930 21944
imp 430 21945
spec 513 17 3843
spec 21946 5 21947
mp 564 21948 3843
mp 571 21949 3843
+ 20643 112
= 5 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 21213 21956
imp 21957 89
imp 770 20306
imp 754 21959
all 21960
all 21961
imp 21962 89
imp 21958 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
s 21352
* 498 435
+ 21970 17
* 21969 21971
+ 435 21972
= 21973 533
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 531 21978
imp 21979 89
* 20673 112
s 21981
* 20672 590
+ 21983 127
* 21982 21984
+ 590 21985
= 21986 592
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 589 21991
imp 21992 89
imp 599 21993
imp 582 21994
all 21995
all 21996
imp 21997 89
imp 21980 21998
imp 21999 89
s 388
* 252 127
+ 22002 5
* 22001 22003
+ 127 22004
spec 21966 22005 3843
= 25 498
imp 22007 89
all 22008
imp 22009 89
imp 121 19535
spec 175 5 3843
spec 22011 252 22012
= 128 498
imp 22014 89
all 22015
imp 22016 89
imp 2677 121
imp 12650 22018
imp 108 706
imp 5974 22020
all 22021
spec 125 5 3843
spec 22022 112 22023
spec 22019 252 22024
mp 12424 22025 3843
+ 19217 1
= 22027 498
imp 22028 89
all 22029
imp 22030 89
= 128 19217
imp 22032 89
all 22033
imp 22034 89
* 51 435
= 2228 22036
imp 22037 89
all 22038
imp 22039 89
+ 22036 1
= 22041 5
imp 22042 89
all 22043
imp 22044 89
imp 22045 2677
imp 22040 22046
= 1104 17
imp 22048 89
all 22049
imp 22050 89
imp 108 2763
imp 22051 22052
all 22053
spec 125 112 3843
spec 22054 7889 22055
spec 22047 252 22056
= 112 7889
imp 13873 2677
spec 110 112 3843
spec 22059 7889 22060
= 1 19217
spec 56 112 3843
refl 7889
law 22064
subst 22062 7889 112 22063 22065
mp 22058 22061 22066
mp 22035 22057 22067
= 22041 639
imp 22069 89
all 22070
imp 22071 89
imp 2677 22072
imp 14202 22073
= 302 634
imp 22075 89
all 22076
imp 22077 89
+ 7886 1
= 22079 1376
imp 22080 89
all 22081
imp 22082 89
imp 108 22083
imp 22078 22084
all 22085
= 22079 148
imp 22087 89
all 22088
imp 22089 89
imp 108 22090
imp 564 22091
all 22092
all 22093
spec 157 51 3843
spec 22094 168 22095
spec 22086 112 22096
spec 22074 112 22097
mp 14198 22098 14211
spec 92 112 3843
mp 13256 22099 22100
mp 22031 22068 22101
mp 22017 22026 22102
mp 22010 22013 22103
mp 531 3843 22104
* 1 22003
+ 22106 127
* 22107 253
+ 22108 5
= 22005 22109
spec 21975 22107 3843
s 541
* 22112 21971
+ 435 22113
* 1 21971
+ 22115 435
* 22116 499
+ 22117 17
= 22114 22118
s 21214
* 20637 583
+ 22121 5
* 22120 22122
+ 583 22123
* 1 22122
+ 22125 583
* 22126 20638
+ 22127 5
= 22124 22128
all 22129
s 21237
* 20672 17
+ 22132 5
* 22131 22133
+ 17 22134
* 1 22133
+ 22136 17
* 22137 20673
+ 22138 5
= 22135 22139
all 22140
all 22141
spec 526 252 3843
spec 22142 127 22143
spec 22130 5 22144
spec 22119 1 22145
mp 22110 22111 22146
intro 22147
mp 21977 22105 22148
intro 22149
mp 21980 3843 22150
= 21292 21985
imp 22152 89
all 22153
imp 22154 89
* 19861 1
= 22156 5
imp 22157 89
all 22158
imp 22159 89
= 11729 19898
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
imp 19897 22165
imp 22166 89
imp 22160 22167
imp 19905 22168
+ 22121 112
* 21919 22170
= 169 19907
imp 22172 89
all 22173
imp 22174 89
+ 19912 17
= 794 22176
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 22175 22181
imp 22182 89
* 19907 1
= 22184 5
imp 22185 89
all 22186
imp 22187 89
+ 794 5
= 22189 22176
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22175 22194
imp 22195 89
imp 22188 22196
imp 22183 22197
all 22198
= 169 20426
imp 22200 89
all 22201
imp 22202 89
+ 20431 17
= 894 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 22203 22209
imp 22210 89
* 20426 1
= 22212 5
imp 22213 89
all 22214
imp 22215 89
+ 894 5
= 22217 22204
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 22203 22222
imp 22223 89
imp 22216 22224
imp 22211 22225
all 22226
all 22227
= 1035 533
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 531 22233
imp 22234 89
+ 1035 5
= 22236 533
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
imp 531 22241
imp 22242 89
imp 545 22243
imp 22235 22244
all 22245
all 22246
all 22247
spec 559 583 3843
spec 22248 435 22249
spec 22228 5 22250
spec 22199 1 22251
spec 22169 22171 22252
mp 599 22253 3843
= 21292 21982
imp 22255 89
all 22256
imp 22257 89
* 844 590
s 22259
* 22260 127
s 22261
= 22156 22262
imp 22263 89
all 22264
imp 22265 89
* 22262 5
= 22156 22267
imp 22268 89
all 22269
imp 22270 89
imp 22266 22271
= 22184 17
imp 22273 89
all 22274
imp 22275 89
= 22184 69
imp 22277 89
all 22278
imp 22279 89
imp 22276 22280
all 22281
spec 335 21916 3843
spec 22282 21919 22283
spec 22272 22170 22284
* 6 590
s 22286
* 22287 1
= 22288 22262
imp 22289 89
all 22290
imp 22291 89
imp 2758 22292
spec 22293 5 3843
mp 582 22294 3843
mp 22258 22285 22295
mp 22155 22254 22296
intro 22297
intro 22298
gen 22299
gen 22300
mp 21997 22151 22301
intro 22302
mp 22000 22006 22303
intro 22304
mp 21968 3843 22305
intro 22306
gen 22307
mp 21927 21950 22308
intro 22309
dne 22310
intro 22311
intro 22312
intro 22313
gen 22314
gen 22315
gen 22316
gen 22317
mp 623 21914 22318
intro 22319
mp 531 3843 3843
intro 22321
intro 22322
mp 539 3843 22323
intro 22324
dne 22325
mp 531 3843 22326
mp 537 3843 3843
intro 22328
intro 22329
mp 539 3843 22330
intro 22331
dne 22332
= 4225 21951
imp 22334 89
all 22335
imp 22336 89
= 21214 17
imp 22338 89
all 22339
+ 20678 127
= 1467 22341
imp 22342 89
all 22343
imp 22344 89
* 8 20638
+ 22346 112
= 4225 22347
spec 22343 8 3843
* 18 20673
+ 22350 127
= 4296 22351
* 5 20638
+ 22353 112
subst 17295 583 22354 3843 17404
* 17 20673
+ 22356 127
+ 22357 1
= 22358 22351
* 20673 5
= 1 22360
refl 21214
law 22362
subst 22361 21214 17 3843 22363
subst 9380 17 21214 22364 9445
+ 22357 22360
= 22366 1
* 1 15514
+ 9707 112
+ 15515 22369
+ 5 22370
+ 7099 22371
+ 22368 22372
+ 1 22373
= 1 22351
= 22351 1
+ 15515 9707
+ 5 22377
+ 7099 22378
+ 22368 22379
+ 1 22380
+ 22381 112
+ 15535 7735
+ 17 22383
+ 11635 22384
+ 16696 22385
+ 5 22386
+ 22387 127
= 22388 1
+ 22380 112
+ 1 22390
+ 22386 127
+ 5 22392
= 22393 8
= 22392 1
+ 22379 112
+ 22368 22396
+ 22385 127
+ 16696 22398
+ 16696 1
= 22399 22400
= 22398 1
+ 22378 112
+ 7099 22403
+ 22384 127
+ 11635 22405
+ 11635 1
= 22406 22407
= 22405 1
+ 22377 112
+ 5 22410
+ 22383 127
+ 17 22412
= 22413 25
+ 22383 1
+ 7735 1
+ 15535 22416
= 22415 22417
+ 15665 5
+ 22419 1
+ 15665 8
= 22420 22421
all 22422
spec 23 15515 3843
spec 22423 9707 22424
spec 22418 112 22425
refl 22411
law 22427
subst 22414 22410 22370 22426 22428
+ 22384 1
+ 17 22415
= 22430 22431
spec 9292 22377 9293
spec 22432 112 22433
subst 22409 22411 22371 22429 22434
refl 22404
law 22436
subst 22408 22403 22371 22435 22437
+ 22385 1
+ 11635 22430
= 22439 22440
+ 9660 5
+ 22442 1
+ 9660 8
= 22443 22444
all 22445
spec 23 7099 3843
spec 22446 22378 22447
spec 22441 112 22448
subst 22402 22404 22372 22438 22449
refl 22397
law 22451
subst 22401 22396 22372 22450 22452
+ 22386 1
+ 16696 22439
= 22454 22455
+ 16702 5
+ 22457 1
+ 16702 8
= 22458 22459
all 22460
spec 23 22368 3843
spec 22461 22379 22462
spec 22456 112 22463
subst 22395 22397 22373 22453 22464
refl 22391
law 22466
subst 22394 22390 22373 22465 22467
+ 22387 1
+ 5 22454
= 22469 22470
spec 22 22380 8647
spec 22471 112 22472
subst 22389 22391 22374 22468 22473
= 22351 4277
= 22350 1
+ 15514 435
+ 51 22477
* 13 22478
+ 15507 583
+ 51 22480
* 9279 22481
= 22482 1
+ 22368 7099
+ 1 22484
+ 22485 22378
+ 16696 11635
+ 5 22487
+ 22488 22384
= 22489 1
+ 22484 22378
+ 1 22491
+ 22487 22384
+ 5 22493
= 22494 8
+ 22487 1
+ 16696 22407
= 22496 22497
spec 22461 7099 22462
spec 22498 22378 22499
refl 22492
law 22501
subst 22495 22491 22380 22500 22502
+ 22488 1
+ 5 22496
= 22504 22505
spec 22 22484 8647
spec 22506 22378 22507
subst 22490 22492 22381 22503 22508
* 1 22478
* 5 22478
+ 22510 22511
* 5 22481
* 17 22481
+ 22513 22514
= 22515 1
+ 22485 22511
+ 22488 22514
= 22518 22504
= 22514 1
* 5 22477
+ 7804 22521
* 17 22480
+ 8535 22523
= 22524 1
+ 5 22521
+ 17 22523
= 22527 25
+ 15507 1
* 17 22529
+ 15535 70
= 22530 22531
spec 9321 15514 9322
spec 22532 435 22533
refl 22526
law 22535
subst 22528 22521 22377 22534 22536
+ 1 22523
= 22524 22538
refl 22522
law 22540
subst 22539 7804 5 9314 22541
subst 22525 22526 22378 22537 22542
spec 9320 22477 9323
subst 22520 22522 22378 22543 22544
refl 22517
law 22546
subst 22519 22511 22378 22545 22547
+ 1 22514
= 22515 22549
= 22513 1
* 1 22477
+ 52 22552
* 5 22480
+ 7804 22554
= 22555 1
+ 1 22552
+ 5 22554
= 22558 8
* 5 22529
+ 16696 59
= 22560 22561
spec 73 15514 7815
spec 22562 435 22563
refl 22557
law 22565
subst 22559 22552 22484 22564 22566
+ 1 22554
= 22555 22568
refl 22553
law 22570
subst 22569 52 1 7808 22571
subst 22556 22557 22485 22567 22572
spec 7814 22477 7816
subst 22551 22553 22485 22573 22574
refl 22512
law 22576
subst 22550 22510 22485 22575 22577
subst 22516 22517 22486 22548 22578
* 9279 1
+ 59 70
= 22580 22581
spec 79 5 8607
spec 22582 22478 22583
subst 22483 22512 22486 22579 22584
subst 22483 22486 22381 22509 22585
* 13 20638
* 9279 20673
= 22588 22580
= 20673 1
+ 22477 51
+ 22480 51
= 22592 1
+ 15514 14818
+ 15507 302
+ 51 22529
= 22595 22596
+ 15537 8
+ 15537 1
+ 5 22599
= 22598 22600
all 22601
spec 34 15514 3843
spec 22602 51 22603
spec 22597 435 22604
+ 15514 2997
+ 15507 2284
= 22607 22529
refl 22606
law 22609
subst 22608 2997 14818 14849 22610
+ 22480 1
+ 15507 1104
= 22612 22613
+ 15537 5
+ 22615 1
= 22616 22598
all 22617
spec 23 15514 3843
spec 22618 435 22619
spec 22614 51 22620
subst 22593 22606 22594 22611 22621
subst 22593 22594 22478 22605 22622
s 22477
= 1 22592
+ 22477 0
s 22626
+ 22480 0
s 22628
= 22629 193
add0 22477
law 22631
refl 22627
law 22633
subst 22630 22626 22477 22632 22634
addS 22477 0
law 22636
subst 22593 22627 22624 22635 22637
refl 22591
law 22639
subst 22625 22591 22624 22638 22640
= 20673 193
= 20672 1
* 4684 435
* 14818 583
= 22645 1
+ 435 15514
spec 14847 15514 14848
+ 22036 15514
+ 11749 15507
+ 1 15507
= 22650 22651
spec 56 435 3843
refl 22649
law 22654
subst 22652 22036 435 22653 22655
= 16651 16653
spec 7913 127 7914
spec 22657 435 22658
subst 22646 22649 22647 22656 22659
subst 22646 22647 22477 22648 22660
= 20672 7739
= 634 1
spec 17096 51 17097
= 1 2997
= 2997 1
= 14853 193
add0 127
law 22668
refl 4706
law 22670
subst 22667 4705 127 22669 22671
addS 127 0
law 22673
subst 22666 4706 632 22672 22674
refl 4004
law 22676
subst 22665 4004 632 22675 22677
subst 22663 4004 4684 22664 22678
refl 20637
law 22680
subst 22662 632 4684 22679 22681
subst 22643 22644 22477 22661 22682
refl 20638
law 22684
subst 22642 20637 22477 22683 22685
subst 22590 22624 22591 22641 22686
subst 22590 22591 22478 22623 22687
refl 22587
law 22689
subst 22589 20638 22478 22688 22690
= 22350 20678
spec 21896 1 21897
refl 22346
law 22694
subst 22692 8 13 22693 22695
subst 22476 22587 22479 22691 22696
subst 22476 22479 22381 22586 22697
refl 22347
law 22699
subst 22475 22346 22381 22698 22700
subst 22376 22382 22374 22474 22701
subst 22375 22347 22374 22702 22700
+ 22371 22485
+ 7735 127
+ 15535 22705
+ 17 22706
+ 22707 22488
= 22708 1
+ 7099 22370
+ 22368 22710
+ 1 22711
+ 5 22712
+ 11635 22706
+ 16696 22714
+ 5 22715
+ 17 22716
= 22717 1
+ 5 22711
+ 1 22719
+ 17 22715
+ 5 22721
= 22722 8
= 22721 1
+ 5 22710
+ 22368 22725
+ 17 22714
+ 16696 22727
= 22728 22400
+ 17 22407
+ 11635 25
= 22730 22731
+ 5 113
= 9290 22733
all 22734
spec 34 5 3843
spec 22735 7099 22736
spec 22732 22370 22737
refl 22726
law 22739
subst 22729 22725 22372 22738 22740
+ 17 22400
+ 16696 25
= 22742 22743
spec 22735 22368 22736
spec 22744 22710 22745
subst 22724 22726 22373 22741 22746
refl 22720
law 22748
subst 22723 22719 22373 22747 22749
spec 22735 1 22736
spec 32 22711 22751
subst 22718 22720 22374 22750 22752
+ 22370 22485
+ 5 22754
+ 22706 22488
+ 17 22756
= 22757 25
= 22756 1
+ 7099 22369
+ 22368 22760
+ 1 22761
+ 15515 22762
+ 11635 22705
+ 16696 22764
+ 5 22765
+ 15535 22766
= 22767 1
+ 15515 22761
+ 1 22769
+ 15535 22765
+ 5 22771
= 22772 8
= 22771 1
+ 15515 22760
+ 22368 22775
+ 15535 22764
+ 16696 22777
= 22778 22400
+ 15535 22407
+ 15535 1
+ 11635 22781
= 22780 22782
+ 15665 1
+ 5 22784
= 22421 22785
all 22786
spec 34 15515 3843
spec 22787 7099 22788
spec 22783 22369 22789
refl 22776
law 22791
subst 22779 22775 22710 22790 22792
+ 15535 22400
+ 16696 22781
= 22794 22795
spec 22787 22368 22788
spec 22796 22760 22797
subst 22774 22776 22711 22793 22798
refl 22770
law 22800
subst 22773 22769 22711 22799 22801
+ 15535 8
+ 5 22781
= 22803 22804
spec 22787 1 22788
spec 22805 22761 22806
subst 22768 22770 22712 22802 22807
+ 22369 22485
+ 15515 22809
+ 22705 22488
+ 15535 22811
= 22812 22781
= 22811 1
+ 7099 112
+ 22368 22815
+ 1 22816
+ 9707 22817
+ 11635 127
+ 16696 22819
+ 5 22820
+ 7735 22821
= 22822 1
+ 9707 22816
+ 1 22824
+ 7735 22820
+ 5 22826
= 22827 8
= 22826 1
+ 9707 22815
+ 22368 22830
+ 7735 22819
+ 16696 22832
= 22833 22400
+ 7735 22407
+ 11635 22416
= 22835 22836
+ 7829 8
+ 5 15047
= 22838 22839
all 22840
spec 34 9707 3843
spec 22841 7099 22842
spec 22837 112 22843
refl 22831
law 22845
subst 22834 22830 22760 22844 22846
+ 7735 22400
+ 16696 22416
= 22848 22849
spec 22841 22368 22842
spec 22850 22815 22851
subst 22829 22831 22761 22847 22852
refl 22825
law 22854
subst 22828 22824 22761 22853 22855
+ 7735 8
+ 5 22416
= 22857 22858
spec 22841 1 22842
spec 22859 22816 22860
subst 22823 22825 22762 22856 22861
+ 112 22485
+ 9707 22863
+ 127 22488
+ 7735 22865
= 22866 22416
= 22865 1
+ 112 22484
+ 1 22869
+ 127 22487
+ 5 22871
= 22872 8
= 22871 1
+ 112 7099
+ 22368 22875
+ 127 11635
+ 16696 22877
= 22878 22400
spec 4278 7099 4279
refl 22876
law 22881
subst 22879 22875 22815 22880 22882
+ 127 22400
+ 16696 128
= 22884 22885
spec 4290 22368 4291
spec 22886 7099 22887
subst 22874 22876 22816 22883 22888
refl 22870
law 22890
subst 22873 22869 22816 22889 22891
spec 4290 1 4291
spec 8580 22484 22893
subst 22868 22870 22817 22892 22894
refl 22864
law 22896
subst 22867 22863 22817 22895 22897
+ 22705 1
+ 7735 128
= 22899 22900
+ 7829 5
+ 22902 1
= 22903 22838
all 22904
spec 23 9707 3843
spec 22905 112 22906
spec 22901 22485 22907
subst 22814 22864 22818 22898 22908
subst 22814 22818 22762 22862 22909
refl 22810
law 22911
subst 22813 22809 22762 22910 22912
+ 22706 1
+ 15535 22899
= 22914 22915
spec 22423 22369 22424
spec 22916 22485 22917
subst 22759 22810 22763 22913 22918
subst 22759 22763 22712 22808 22919
refl 22755
law 22921
subst 22758 22754 22712 22920 22922
+ 22707 1
+ 17 22914
= 22924 22925
spec 9292 22370 9293
spec 22926 22485 22927
subst 22709 22755 22713 22923 22928
subst 22709 22713 22374 22753 22929
+ 22371 21214
+ 22707 22360
= 22932 22924
= 22360 1
* 22478 1
* 22481 5
= 22936 1
* 22477 1
+ 55 22938
* 22480 5
+ 233 22940
= 22941 1
+ 1 22938
+ 5 22940
= 22944 8
= 22940 1
* 15514 1
+ 22947 6517
* 15507 5
+ 22949 7157
= 22950 1
+ 22368 6517
+ 16696 7157
= 22953 22400
refl 22952
law 22955
subst 22954 6517 7099 16043 22956
= 22950 16660
= 22949 1
* 127 7099
* 435 11635
= 22961 1
* 8597 435
* 9707 1
* 5 6517
= 22964 22965
spec 85 127 7761
spec 22966 435 22967
* 3221 435
* 9712 583
= 22970 7739
spec 7133 1 7134
refl 22969
law 22973
subst 22971 3221 8597 22972 22974
= 1 22970
spec 7161 1 7162
spec 15990 435 22977
subst 22976 22969 22960 22978 22974
subst 22962 22969 22963 22975 22979
subst 22962 22963 22368 22968 22980
* 127 6517
* 435 7157
= 22983 6517
refl 22982
law 22985
subst 22984 6517 7099 16043 22986
spec 16863 1 16864
subst 22959 22982 22960 22987 22988
subst 22959 22960 22368 22981 22989
refl 22948
law 22991
subst 22958 22947 22368 22990 22992
subst 22951 22952 22484 22957 22993
* 22480 1
+ 16861 7842
= 22995 22996
* 22615 1
+ 16887 59
= 22998 22999
all 23000
spec 80 15514 3843
spec 23001 435 23002
spec 22997 1 23003
subst 22946 22948 22484 22994 23004
refl 22943
law 23006
subst 22945 22938 22484 23005 23007
+ 1 22940
= 22941 23009
refl 22939
law 23011
subst 23010 55 1 16662 23012
subst 22942 22943 22485 23008 23013
* 22481 1
+ 55 22995
= 23015 23016
spec 7913 22477 7914
spec 23017 1 23018
subst 22937 22939 22485 23014 23019
= 22360 64
subst 23021 20638 22478 22688 22363
subst 22934 22935 22485 23020 23022
refl 22931
law 23024
subst 22933 21214 22485 23023 23025
+ 1 22360
= 22366 23027
= 22357 1
= 22357 4277
= 22356 1
= 22356 70
refl 22353
law 23033
subst 23032 20638 22478 22688 23034
subst 23031 22511 22378 22545 23035
refl 22354
law 23037
subst 23030 22353 22378 23036 23038
subst 23029 22403 22371 22435 23039
+ 22354 21214
refl 23041
law 23042
subst 23028 22354 22371 23040 23043
subst 22367 22931 22704 23026 23044
subst 22367 22704 22374 22930 23045
subst 22367 22374 22347 22703 23046
subst 22359 21214 17 22365 23047
subst 22352 22354 583 22355 23048
mp 22348 22349 23049
intro 23050
mp 22345 3843 23051
intro 23052
gen 23053
mp 22340 3843 23054
intro 23055
dne 23056
mp 22337 3843 23057
intro 23058
gen 23059
mp 536 22333 23060
intro 23061
dne 23062
mp 550 22327 23063
intro 23064
intro 23065
intro 23066
gen 23067
gen 23068
gen 23069
gen 23070
gen 23071
mp 560 22320 23072
intro 23073
+ 5492 17
* 737 23075
+ 112 23076
= 23077 1
* 1 7086
* 112 112
* 17 23080
* 1 23081
+ 5 8524
+ 23082 23083
+ 23079 23084
+ 15503 23085
+ 64 23086
* 5 23075
+ 23088 112
* 23089 632
+ 23090 17
= 1 23091
= 23091 1
+ 23082 8524
+ 23079 23094
+ 15503 23095
+ 64 23096
+ 23097 5
* 5 8538
* 127 127
* 112 23100
* 5 23101
+ 112 8538
+ 23102 23103
+ 23099 23104
+ 7081 23105
+ 7084 23106
+ 23107 17
= 23108 1
+ 23096 5
+ 64 23110
+ 23106 17
+ 7084 23112
= 23113 16237
= 23112 1
+ 23095 5
+ 15503 23116
+ 23105 17
+ 7081 23118
= 23119 15572
= 23118 1
+ 23094 5
+ 23079 23122
+ 23104 17
+ 23099 23124
+ 23099 1
= 23125 23126
= 23124 1
+ 8524 5
+ 23082 23129
+ 23103 17
+ 23102 23131
+ 23102 1
= 23132 23133
= 23131 1
+ 5 7086
+ 17 23136
+ 112 25
+ 17 113
= 23138 23139
spec 8581 5 8582
spec 23140 7086 23141
+ 17 16220
+ 8538 17
+ 112 23144
= 23145 113
+ 8538 1
= 23147 8540
spec 15 7086 3843
spec 23148 5 23149
refl 23143
law 23151
subst 23146 16220 23136 23150 23152
+ 23103 1
+ 112 23147
= 23154 23155
spec 15075 7086 15076
spec 23156 5 23157
subst 23135 23143 23137 23153 23158
subst 23135 23137 23083 23142 23159
refl 23130
law 23161
subst 23134 23129 23083 23160 23162
+ 23104 1
+ 23102 23154
= 23164 23165
* 435 435
* 127 23167
* 17 23168
+ 23169 5
+ 23170 1
+ 23169 8
= 23171 23172
all 23173
spec 23 23082 3843
spec 23174 8524 23175
spec 23166 5 23176
subst 23128 23130 23084 23163 23177
refl 23123
law 23179
subst 23127 23122 23084 23178 23180
+ 23105 1
+ 23099 23164
= 23182 23183
* 17 15514
+ 23185 5
+ 23186 1
+ 23185 8
= 23187 23188
all 23189
spec 23 23079 3843
spec 23190 23094 23191
spec 23184 5 23192
subst 23121 23123 23085 23181 23193
refl 23117
law 23195
subst 23120 23116 23085 23194 23196
+ 23106 1
+ 7081 23182
= 23198 23199
spec 15945 23095 15946
spec 23200 5 23201
subst 23115 23117 23086 23197 23202
refl 23111
law 23204
subst 23114 23110 23086 23203 23205
+ 23107 1
+ 7084 23198
= 23207 23208
spec 17116 23096 17117
spec 23209 5 23210
subst 23109 23111 23087 23206 23211
= 23091 42
= 23090 1
+ 23079 17
+ 64 23215
* 23216 4273
+ 23099 112
+ 7084 23218
* 23219 4684
= 23220 1
+ 64 15503
+ 23222 23095
+ 7084 7081
+ 23224 1
+ 7084 15572
= 23225 23226
spec 17116 15503 17117
spec 23227 23095 23228
* 64 4273
* 23215 4273
+ 23230 23231
* 7084 4684
* 23218 4684
+ 23233 23234
= 23235 1
+ 23222 23231
+ 23224 23234
= 23238 23225
= 23234 1
+ 23079 23082
+ 23241 8524
+ 23099 23102
+ 23243 1
+ 23099 23133
= 23244 23245
spec 23190 23082 23191
spec 23246 8524 23247
* 23079 4273
+ 23249 8532
* 23099 4684
+ 23251 8533
= 23252 1
+ 23241 8532
+ 23243 8533
= 23255 23244
refl 23254
law 23257
subst 23256 8532 8524 8551 23258
= 23252 9307
= 23251 1
* 23079 51
* 23079 112
+ 23262 23263
* 23099 51
* 23099 127
+ 23265 23266
= 23267 1
+ 23079 23263
+ 23099 23266
= 23270 23126
= 23266 1
* 7086 112
* 1 23273
* 8538 127
* 5 23275
= 23276 59
* 112 3221
= 9960 23278
spec 7116 112 7117
spec 23279 112 23280
refl 23274
law 23282
subst 23277 23273 23081 23281 23283
* 23099 1
* 5 9960
= 23285 23286
spec 85 7086 7761
spec 23287 112 23288
subst 23272 23274 23082 23284 23289
refl 23269
law 23291
subst 23271 23263 23082 23290 23292
+ 1 23266
= 23267 23294
spec 53 23079 3843
refl 23264
law 23297
subst 23295 23262 23079 23296 23298
subst 23268 23269 23241 23293 23299
* 23099 302
+ 23265 23285
= 23301 23302
* 23185 8
* 23185 5
* 23185 1
+ 23305 23306
= 23304 23307
all 23308
spec 74 23079 3843
spec 23309 51 23310
spec 23303 112 23311
subst 23261 23264 23241 23300 23312
refl 23250
law 23314
subst 23260 23249 23241 23313 23315
subst 23253 23254 23242 23259 23316
* 23218 1
+ 23285 324
= 23318 23319
* 23186 1
+ 23306 59
= 23321 23322
all 23323
spec 80 23079 3843
spec 23324 17 23325
spec 23320 4273 23326
subst 23240 23250 23242 23317 23327
subst 23240 23242 23095 23248 23328
refl 23237
law 23330
subst 23239 23231 23095 23329 23331
+ 1 23234
= 23235 23333
= 23233 1
* 64 51
+ 23336 16168
* 7084 51
+ 23338 7085
= 23339 1
+ 64 16168
+ 7084 7085
= 23342 16237
refl 23341
law 23344
subst 23343 16168 15503 16212 23345
+ 1 7085
= 23339 23347
spec 53 64 3843
refl 23337
law 23350
subst 23348 23336 64 23349 23351
subst 23340 23341 23222 23346 23352
* 7084 302
+ 23338 16208
= 23354 23355
spec 17077 51 17078
spec 23356 112 23357
subst 23335 23337 23222 23353 23358
refl 23232
law 23360
subst 23334 23230 23222 23359 23361
subst 23236 23237 23223 23332 23362
* 23219 1
+ 16208 23318
= 23364 23365
spec 16224 23215 16225
spec 23366 4273 23367
subst 23221 23232 23223 23363 23368
subst 23221 23223 23097 23229 23369
* 23216 369
* 23219 632
= 23372 23364
refl 23371
law 23374
subst 23373 369 4273 4719 23375
= 23090 8869
= 23089 1
+ 64 23079
+ 23379 17
+ 7084 23099
+ 23381 1
+ 7084 23126
= 23382 23383
spec 17116 23079 17117
spec 23384 17 23385
= 23089 4296
= 23088 1
* 1 23136
* 5 25
+ 7084 59
= 23390 23391
spec 73 5 7815
spec 23392 7086 23393
= 23088 59
= 23075 1
= 23075 42
refl 516
law 23398
subst 23397 419 7086 8600 23399
subst 23396 16220 23136 23150 23400
refl 519
law 23402
subst 23395 516 23136 23401 23403
subst 23388 23389 23379 23394 23404
refl 520
law 23406
subst 23387 519 23379 23405 23407
subst 23378 23380 23216 23386 23408
refl 521
law 23410
subst 23377 520 23216 23409 23411
subst 23214 23371 23217 23376 23412
subst 23214 23217 23097 23370 23413
refl 522
law 23415
subst 23213 521 23097 23414 23416
subst 23093 23098 23087 23212 23417
subst 23092 522 23087 23418 23416
+ 23082 23136
+ 23079 23420
+ 15503 23421
+ 64 23422
+ 17 23423
+ 17 8538
+ 23102 23425
+ 23099 23426
+ 7081 23427
+ 7084 23428
+ 112 23429
= 23430 1
+ 17 23422
+ 64 23432
+ 112 23428
+ 7084 23434
= 23435 16237
= 23434 1
+ 17 23421
+ 15503 23438
+ 112 23427
+ 7081 23440
= 23441 15572
= 23440 1
+ 17 23420
+ 23079 23444
+ 112 23426
+ 23099 23446
= 23447 23126
= 23446 1
+ 23082 23137
+ 112 23425
+ 23102 23451
= 23452 23133
refl 23450
law 23454
subst 23453 23137 23083 23142 23455
+ 112 23133
+ 23102 113
= 23457 23458
spec 8581 23082 8582
spec 23459 23136 23460
subst 23449 23450 23084 23456 23461
refl 23445
law 23463
subst 23448 23444 23084 23462 23464
+ 112 23126
+ 23099 113
= 23466 23467
spec 8581 23079 8582
spec 23468 23420 23469
subst 23443 23445 23085 23465 23470
refl 23439
law 23472
subst 23442 23438 23085 23471 23473
+ 112 15572
+ 7081 113
= 23475 23476
spec 8581 15503 8582
spec 23477 23421 23478
subst 23437 23439 23086 23474 23479
refl 23433
law 23481
subst 23436 23432 23086 23480 23482
+ 112 16237
+ 7084 113
= 23484 23485
spec 8581 64 8582
spec 23486 23422 23487
subst 23431 23433 23087 23483 23488
= 23077 113
= 23076 1
+ 1 7101
+ 51 23492
* 23493 23136
+ 5 6513
+ 51 23495
* 23496 23425
= 23497 1
+ 15503 23241
+ 64 23499
+ 23136 23500
+ 7081 23243
+ 7084 23502
+ 23425 23503
= 23504 1
+ 23082 7086
+ 23079 23506
+ 15503 23507
+ 64 23508
+ 5 23509
+ 23102 8538
+ 23099 23511
+ 7081 23512
+ 7084 23513
+ 17 23514
= 23515 1
+ 5 23508
+ 64 23517
+ 17 23513
+ 7084 23519
= 23520 16237
= 23519 1
+ 5 23507
+ 15503 23523
+ 17 23512
+ 7081 23525
= 23526 15572
= 23525 1
+ 5 23506
+ 23079 23529
+ 17 23511
+ 23099 23531
= 23532 23126
+ 17 23133
+ 23102 25
= 23534 23535
spec 22735 23082 22736
spec 23536 7086 23537
refl 23530
law 23539
subst 23533 23529 23420 23538 23540
+ 17 23126
+ 23099 25
= 23542 23543
spec 22735 23079 22736
spec 23544 23506 23545
subst 23528 23530 23421 23541 23546
refl 23524
law 23548
subst 23527 23523 23421 23547 23549
+ 17 15572
+ 7081 25
= 23551 23552
spec 22735 15503 22736
spec 23553 23507 23554
subst 23522 23524 23422 23550 23555
refl 23518
law 23557
subst 23521 23517 23422 23556 23558
+ 17 16237
+ 7084 25
= 23560 23561
spec 22735 64 22736
spec 23562 23508 23563
subst 23516 23518 23423 23559 23564
+ 7086 23500
+ 5 23566
+ 8538 23503
+ 17 23568
= 23569 25
= 23568 1
+ 7086 23499
+ 64 23572
+ 8538 23502
+ 7084 23574
= 23575 16237
= 23574 1
+ 7086 23241
+ 15503 23578
+ 8538 23243
+ 7081 23580
= 23581 15572
= 23580 1
+ 7086 23082
+ 23079 23584
+ 8538 23102
+ 23099 23586
= 23587 23126
spec 23148 23082 23149
refl 23585
law 23590
subst 23588 23584 23506 23589 23591
+ 8538 23126
+ 23099 23147
= 23593 23594
+ 15514 8
+ 15514 1
+ 5 23597
= 23596 23598
all 23599
spec 34 7086 3843
spec 23600 23079 23601
spec 23595 23082 23602
subst 23583 23585 23507 23592 23603
refl 23579
law 23605
subst 23582 23578 23507 23604 23606
+ 8538 15572
+ 7081 23147
= 23608 23609
spec 23600 15503 23601
spec 23610 23241 23611
subst 23577 23579 23508 23607 23612
refl 23573
law 23614
subst 23576 23572 23508 23613 23615
+ 8538 16237
+ 7084 23147
= 23617 23618
spec 23600 64 23601
spec 23619 23499 23620
subst 23571 23573 23509 23616 23621
refl 23567
law 23623
subst 23570 23566 23509 23622 23624
+ 23425 1
+ 17 23147
= 23626 23627
spec 9292 7086 9293
spec 23628 23500 23629
subst 23505 23567 23510 23625 23630
subst 23505 23510 23423 23565 23631
* 51 23136
* 23492 23136
+ 23633 23634
* 51 23425
* 23495 23425
+ 23636 23637
= 23638 1
+ 23136 23634
+ 23425 23637
= 23641 23626
= 23637 1
+ 15503 23082
+ 23379 23644
+ 7081 23102
+ 23381 23646
= 23647 1
+ 23079 23644
+ 64 23649
+ 23099 23646
+ 7084 23651
= 23652 16237
+ 23099 15572
+ 7081 23126
= 23654 23655
+ 23185 1
+ 5 23657
= 23188 23658
all 23659
spec 34 23079 3843
spec 23660 15503 23661
spec 23656 23082 23662
refl 23650
law 23664
subst 23653 23649 23499 23663 23665
spec 23384 23644 23385
subst 23648 23650 23500 23666 23667
* 7101 23136
+ 23389 23669
* 5 23425
* 6513 23425
+ 23671 23672
= 23673 1
+ 23379 23669
+ 23381 23672
= 23676 23382
= 23672 1
* 7101 5
* 7101 7086
+ 23679 23680
* 6513 8538
+ 7139 23682
= 23683 1
+ 15503 23680
+ 7081 23682
= 23686 15572
= 23682 1
* 112 7086
* 1 23689
* 127 8538
* 5 23691
= 23692 59
= 23691 1
* 419 112
* 5492 127
= 23696 8597
refl 23695
law 23698
subst 23697 419 7086 8600 23699
= 1 23696
* 5492 1
* 127 324
= 23702 23703
spec 15991 17 15992
spec 23704 112 23705
subst 23701 23695 23689 23706 23699
subst 23694 23695 23273 23700 23707
subst 23694 23273 23081 23281 23708
refl 23690
law 23710
subst 23693 23689 23081 23709 23711
* 6513 1
* 5 3221
= 23713 23714
spec 85 112 7761
spec 23715 7086 23716
subst 23688 23690 23082 23712 23717
refl 23685
law 23719
subst 23687 23680 23082 23718 23720
+ 1 23682
= 23683 23722
= 7139 1
* 1 148
= 7129 59
spec 8598 5 8599
refl 23725
law 23728
subst 23726 148 7752 23727 23729
spec 23715 5 23716
subst 23724 23725 15503 23730 23731
refl 23681
law 23733
subst 23723 23679 15503 23732 23734
subst 23684 23685 23644 23721 23735
* 6513 25
+ 7139 23713
= 23737 23738
* 6518 8
* 6518 5
+ 23741 7140
= 23740 23742
all 23743
spec 74 7101 3843
spec 23744 5 23745
spec 23739 7086 23746
subst 23678 23681 23644 23736 23747
refl 23675
law 23749
subst 23677 23669 23644 23748 23750
+ 1 23672
= 23673 23752
refl 23670
law 23754
subst 23753 23389 23379 23394 23755
subst 23674 23675 23645 23751 23756
* 23495 1
+ 59 23713
= 23758 23759
spec 79 7101 8607
spec 23760 23136 23761
subst 23643 23670 23645 23757 23762
subst 23643 23645 23500 23668 23763
refl 23640
law 23765
subst 23642 23634 23500 23764 23766
+ 1 23637
= 23638 23768
= 23636 1
* 51 7086
+ 233 23771
* 51 8538
+ 7886 23773
= 23774 1
+ 5 23771
+ 17 23773
= 23777 25
spec 56 7086 3843
refl 23776
law 23780
subst 23778 23771 7086 23779 23781
+ 1 23773
= 23774 23783
refl 23772
law 23785
subst 23784 233 5 16292 23786
subst 23775 23776 23136 23782 23787
* 51 25
+ 7886 55
= 23789 23790
spec 16147 5 16148
spec 23791 7086 23792
subst 23770 23772 23136 23788 23793
refl 23635
law 23795
subst 23769 23633 23136 23794 23796
subst 23639 23640 23501 23767 23797
* 23496 1
+ 55 23758
= 23799 23800
spec 7913 23492 7914
spec 23801 23136 23802
subst 23498 23635 23501 23798 23803
subst 23498 23501 23423 23632 23804
* 23493 516
* 23496 23075
= 23807 23799
refl 23806
law 23809
subst 23808 516 23136 23401 23810
* 1 23075
= 23076 23812
= 737 1
+ 23492 51
+ 23495 51
= 23816 1
+ 51 7101
+ 1 23818
spec 8635 7101 8637
+ 7101 51
+ 1 23821
+ 6513 51
+ 5 23823
= 23824 8
+ 6513 1
+ 1 6513
= 23826 23827
spec 15 7101 3843
spec 23828 51 23829
refl 23822
law 23831
subst 23825 23821 23818 23830 23832
+ 23495 1
+ 5 23826
= 23834 23835
spec 22 7101 8647
spec 23836 51 23837
subst 23817 23822 23819 23833 23838
subst 23817 23819 23493 23820 23839
s 23492
= 1 23816
+ 23492 0
s 23843
+ 23495 0
s 23845
= 23846 193
add0 23492
law 23848
refl 23844
law 23850
subst 23847 23843 23492 23849 23851
addS 23492 0
law 23853
subst 23817 23844 23841 23852 23854
refl 23815
law 23856
subst 23842 23815 23841 23855 23857
= 737 193
= 639 1
* 4273 1
* 4684 5
= 23862 1
+ 55 324
+ 233 7112
= 23865 1
+ 1 324
+ 5 7112
= 23868 8
spec 8598 1 8599
refl 23867
law 23871
subst 23869 324 7101 23870 23872
+ 1 7112
= 23865 23874
refl 23864
law 23876
subst 23875 55 1 16662 23877
subst 23866 23867 23492 23873 23878
* 4684 1
+ 55 3221
= 23880 23881
spec 7913 112 7914
spec 23882 1 23883
subst 23863 23864 23492 23879 23884
= 639 64
refl 374
law 23887
subst 23886 369 4273 4719 23888
subst 23860 23861 23492 23885 23889
refl 515
law 23891
subst 23859 374 23492 23890 23892
subst 23814 23841 23815 23858 23893
subst 23814 23815 23493 23840 23894
refl 517
law 23896
subst 23813 515 23493 23895 23897
subst 23491 23806 23494 23811 23898
subst 23491 23494 23423 23805 23899
refl 518
law 23901
subst 23490 517 23423 23900 23902
subst 23078 23424 23087 23489 23903
subst 23078 23087 522 23419 23904
gen 23905
gen 23906
gen 23907
gen 23908
mp 527 23074 23909
intro 23910
imp 494 21923
all 23912
imp 23913 89
all 23914
imp 23915 89
imp 204 23916
all 23917
spec 23917 1 3843
spec 92 1 3843
mp 92 23919 23920
intro 23921
imp 373 21923
all 23923
imp 23924 89
all 23925
imp 23926 89
imp 450 23927
imp 23917 23928
all 23929
imp 1230 505
all 23931
imp 23932 89
all 23933
imp 23934 89
imp 97 23935
ind 23917
* 6 112
s 23938
* 23939 1
* 253 0
s 23941
= 23940 23942
imp 23943 89
all 23944
imp 23945 89
imp 1230 23946
all 23947
spec 23933 0 3843
spec 181 1 3843
imp 97 186
imp 251 23951
all 18912
spec 125 193 3843
spec 23953 0 23954
spec 23952 1 23955
mp 1230 23956 3843
mp 97 23957 12334
mp 180 23950 23958
intro 23959
dne 23960
intro 23961
gen 23962
mp 23948 23949 23963
intro 23964
intro 23965
mp 23936 23937 23966
spec 21173 5 21174
mp 102 23968 21176
mp 450 23969 3843
mp 204 3843 23970
* 20673 17
s 23972
= 21933 23973
imp 23974 89
all 23975
imp 23976 89
imp 13433 23977
all 23978
imp 23979 89
all 23980
imp 23981 89
* 455 5
= 23983 22120
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
* 585 5
= 23990 22131
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 2490 23997
imp 13256 23998
imp 20671 23999
imp 20664 24000
imp 8509 20721
imp 315 24002
all 24003
* 756 5
s 22156
= 24005 24006
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 450 24013
imp 4741 24014
imp 24004 24015
imp 20717 24016
all 24017
= 302 590
imp 24019 89
all 24020
imp 24021 89
= 59 761
imp 24023 89
all 24024
imp 24025 89
imp 434 24026
imp 315 24027
all 24028
* 789 5
* 19981 1
s 24031
= 24030 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 450 24039
imp 446 24040
imp 24029 24041
imp 24022 24042
all 24043
all 24044
spec 471 112 3843
spec 24045 17 24046
spec 24018 17 24047
spec 24001 5 24048
mp 430 24049 3843
mp 442 24050 3843
spec 92 17 3843
mp 13200 24051 24052
mp 811 24053 3843
= 7 634
imp 24055 89
all 24056
imp 24057 89
* 22260 17
s 24059
= 22288 24060
imp 24061 89
all 24062
imp 24063 89
imp 24058 24064
all 24065
imp 24066 89
all 24067
imp 24068 89
= 7 844
imp 24070 89
all 24071
imp 24072 89
* 20926 1
* 20957 17
s 24075
= 24074 24076
imp 24077 89
all 24078
imp 24079 89
imp 24073 24080
all 24081
imp 24082 89
all 24083
imp 24084 89
* 127 24060
+ 24086 17
* 22260 24087
s 24088
= 22288 24089
imp 24090 89
all 24091
imp 24092 89
imp 24058 24093
all 24094
* 17 22120
+ 24096 1
spec 24083 24097 3843
* 789 1
= 24099 5
imp 24100 89
all 24101
imp 24102 89
s 22360
* 21982 24104
* 112 24104
+ 24106 5
* 20673 24107
s 24108
= 1 24089
* 22260 1
s 24111
* 127 24112
+ 24113 1
* 22260 24114
s 24115
* 22262 24112
= 24116 24117
* 20957 1
s 24119
* 5 24120
+ 24121 1
* 20957 24122
s 24123
* 20957 5
s 24125
* 24126 24120
= 24124 24127
all 24128
spec 482 20673 3843
spec 24129 112 24130
spec 24118 5 24131
refl 24109
law 24133
subst 24110 24109 24105 24132 24134
imp 6521 89
* 22262 24060
= 22288 24137
imp 24138 89
all 24139
imp 24140 89
* 20957 435
s 24142
= 24099 24143
imp 24144 89
all 24145
imp 24146 89
* 24143 5
= 24099 24148
imp 24149 89
all 24150
imp 24151 89
imp 24147 24152
= 22212 17
imp 24154 89
all 24155
imp 24156 89
= 22212 69
imp 24158 89
all 24159
imp 24160 89
imp 24157 24161
all 24162
* 193 583
s 24164
spec 335 24165 3843
spec 24163 21982 24166
spec 24153 24104 24167
= 24074 24143
imp 24169 89
all 24170
imp 24171 89
imp 2758 24172
spec 24173 1 3843
spec 209 127 21874
spec 338 1 3843
spec 337 127 24176
mp 24058 24177 3843
mp 6108 24175 24178
mp 24136 24179 3843
mp 2672 24174 24180
mp 22292 24168 24181
mp 24141 3843 24182
intro 24183
* 20957 112
s 24185
* 24143 24186
= 24074 24187
imp 24188 89
all 24189
imp 24190 89
subst 5583 1 127 3843 5694
* 844 761
s 24193
* 24194 1
= 24195 5
imp 24196 89
all 24197
imp 24198 89
* 24104 21982
= 1 24137
* 22262 1
* 1 22262
= 24202 24203
spec 66 21982 3843
spec 24204 24104 24205
refl 24105
law 24207
subst 24201 24105 24200 24206 24208
* 19951 1
= 24210 24060
imp 24211 89
all 24212
imp 24213 89
= 24195 24186
imp 24215 89
all 24216
imp 24217 89
* 24186 5
= 24195 24219
imp 24220 89
all 24221
imp 24222 89
imp 24218 24223
* 938 794
s 24225
* 24226 1
= 24227 17
imp 24228 89
all 24229
imp 24230 89
= 24227 69
imp 24232 89
all 24233
imp 24234 89
imp 24231 24235
all 24236
spec 335 19922 3843
spec 24237 24104 24238
spec 24224 21982 24239
* 19922 17
= 24241 24104
spec 24212 17 3843
mp 24242 24243 3843
intro 24244
mp 24214 24240 24245
subst 24199 24200 24105 24209 24246
subst 24191 127 1 24192 24247
mp 24141 3843 24248
intro 24249
mp 24136 24184 24250
intro 24251
dne 24252
subst 24103 24105 24109 24135 24253
intro 24254
gen 24255
mp 24095 24098 24256
intro 24257
mp 24085 3843 24258
intro 24259
gen 24260
mp 23986 3843 24261
intro 24262
dne 24263
mp 24069 3843 24264
intro 24265
gen 24266
mp 23989 24054 24267
intro 24268
dne 24269
mp 23982 3843 24270
intro 24271
gen 24272
mp 23915 23971 24273
intro 24274
dne 24275
intro 24276
intro 24277
gen 24278
mp 23930 23967 24279
mp 23918 23922 24280
intro 24281
intro 24282
gen 24283
gen 24284
mp 514 23911 24285
intro 24286
s 148
* 17 24288
+ 24289 5
* 112 24290
s 24291
= 24292 1
* 17 17
* 5 24294
* 1 24295
+ 7734 7084
+ 24296 24297
+ 51 24298
s 419
* 24300 24288
= 1 24301
= 24301 1
+ 51 7084
+ 51 7734
* 24304 24305
+ 51 7086
+ 51 7752
* 24307 24308
= 24309 1
+ 24296 7084
+ 24305 24311
* 5 23081
+ 24313 7086
+ 24308 24314
= 24315 1
+ 7734 24311
+ 51 24317
+ 7752 24314
+ 51 24319
= 24320 302
+ 24313 1
+ 7752 24322
+ 24313 7754
= 24323 24324
+ 7080 8
+ 5 9287
= 24326 24327
all 24328
spec 34 7734 3843
spec 24329 24296 24330
spec 24325 7084 24331
refl 24318
law 24333
subst 24321 24317 24298 24332 24334
+ 24308 1
+ 51 7754
= 24336 24337
spec 4693 7734 4694
spec 24338 24311 24339
subst 24316 24318 24299 24335 24340
* 51 24305
* 7084 24305
+ 24342 24343
* 51 24308
* 7086 24308
+ 24345 24346
= 24347 1
+ 24305 24343
+ 24308 24346
= 24350 24336
= 24346 1
+ 7084 24296
+ 1 7086
= 9982 24354
spec 15 7084 3843
spec 24355 24296 24356
* 7084 7734
+ 23338 24358
* 7086 51
* 7086 7752
+ 24360 24361
= 24362 1
+ 7084 24358
+ 7086 24361
= 24365 9982
= 24361 1
* 1 24294
* 5 24368
* 5 23080
* 17 24370
= 24371 1
* 64 24294
spec 16210 24294 16211
* 59 24294
* 69 23080
* 1 23080
= 24376 24377
refl 24375
law 24379
subst 24378 59 64 16247 24380
= 1 24376
spec 84 24294 16252
subst 24382 24375 24369 24383 24380
subst 24372 24375 24373 24381 24384
subst 24372 24373 24296 24374 24385
* 17 7734
* 5 24387
* 112 7752
* 17 24389
= 24390 70
= 24389 1
* 7734 17
spec 7760 17 7762
* 70 17
* 148 112
= 24396 7101
refl 24395
law 24398
subst 24397 70 7734 7768 24399
= 1 24396
spec 7092 17 7773
subst 24401 24395 24387 24402 24399
subst 24392 24395 24393 24400 24403
subst 24392 24393 24368 24394 24404
refl 24388
law 24406
subst 24391 24387 24368 24405 24407
spec 7089 7734 7095
subst 24367 24388 24369 24408 24409
subst 24367 24369 24296 24386 24410
refl 24364
law 24412
subst 24366 24358 24296 24411 24413
+ 1 24361
= 24362 24415
spec 53 7084 3843
refl 24359
law 24418
subst 24416 23338 7084 24417 24419
subst 24363 24364 24353 24414 24420
* 7086 302
+ 24360 7087
= 24422 24423
* 8538 8
* 8538 5
+ 24426 9960
= 24425 24427
all 24428
spec 74 7084 3843
spec 24429 51 24430
spec 24424 7734 24431
subst 24352 24359 24353 24421 24432
subst 24352 24353 24311 24357 24433
refl 24349
law 24435
subst 24351 24343 24311 24434 24436
+ 1 24346
= 24347 24438
= 24345 1
* 51 51
* 51 7734
+ 24441 24442
* 51 7752
+ 24441 24444
= 24445 1
+ 51 24442
+ 51 24444
= 24448 302
spec 56 7734 3843
refl 24447
law 24451
subst 24449 24442 7734 24450 24452
+ 1 24444
= 24445 24454
spec 56 51 3843
refl 24443
law 24457
subst 24455 24441 51 24456 24458
subst 24446 24447 24305 24453 24459
* 51 302
+ 24441 55
= 24461 24462
spec 16147 51 16148
spec 24463 7734 24464
subst 24440 24443 24305 24460 24465
refl 24344
law 24467
subst 24439 24342 24305 24466 24468
subst 24348 24349 24312 24437 24469
* 24307 1
+ 55 7087
= 24471 24472
spec 7913 7084 7914
spec 24473 24305 24474
subst 24310 24344 24312 24470 24475
subst 24310 24312 24299 24341 24476
* 24304 473
* 24307 24288
= 24479 24471
= 24288 1
+ 7734 51
+ 1 7752
= 7754 24483
spec 15 7734 3843
spec 24484 51 24485
s 7734
+ 7752 51
= 1 24488
= 24488 1
+ 7734 0
s 24491
+ 7752 0
s 24493
= 24494 193
add0 7734
law 24496
refl 24492
law 24498
subst 24495 24491 7734 24497 24499
addS 7734 0
law 24501
subst 24490 24492 24487 24500 24502
refl 24482
law 24504
subst 24489 24482 24487 24503 24505
= 24288 193
refl 473
law 24508
subst 24507 70 7734 7768 24509
subst 24481 24487 24482 24506 24510
subst 24481 24482 24305 24486 24511
refl 24478
law 24513
subst 24480 473 24305 24512 24514
* 1 24288
= 24301 24516
= 24300 1
+ 7084 51
spec 24355 51 24356
s 7084
+ 7086 51
= 1 24522
= 24522 1
+ 7084 0
s 24525
+ 7086 0
s 24527
= 24528 193
add0 7084
law 24530
refl 24526
law 24532
subst 24529 24525 7084 24531 24533
addS 7084 0
law 24535
subst 24524 24526 24521 24534 24536
refl 24519
law 24538
subst 24523 24519 24521 24537 24539
= 24300 193
refl 478
law 24542
subst 24541 69 7084 7104 24543
subst 24518 24521 24519 24540 24544
subst 24518 24519 24304 24520 24545
refl 479
law 24547
subst 24517 478 24304 24546 24548
subst 24303 24478 24306 24515 24549
subst 24303 24306 24299 24477 24550
subst 24302 479 24299 24551 24548
+ 24298 51
+ 7752 7086
+ 24313 24554
+ 24555 51
= 24556 1
+ 51 24297
+ 24296 24558
+ 24313 302
+ 51 24322
= 24560 24561
* 17 23101
+ 24563 8
+ 24563 1
+ 5 24565
= 24564 24566
all 24567
spec 34 24296 3843
spec 24568 51 24569
spec 24562 24297 24570
+ 24297 51
+ 24296 24572
+ 24554 51
+ 24313 24574
= 24575 24322
= 24574 1
+ 7734 24304
+ 7752 302
= 24579 24337
spec 24329 51 24330
spec 24580 7084 24581
+ 7734 24519
+ 7752 24522
= 24584 7754
refl 24583
law 24586
subst 24585 24519 24304 24520 24587
+ 24554 1
+ 7752 9982
= 24589 24590
+ 7080 5
+ 24592 1
= 24593 24326
all 24594
spec 23 7734 3843
spec 24595 7084 24596
spec 24591 51 24597
subst 24577 24583 24578 24588 24598
subst 24577 24578 24558 24582 24599
refl 24573
law 24601
subst 24576 24572 24558 24600 24602
+ 24555 1
+ 24313 24589
= 24604 24605
+ 24563 5
+ 24607 1
= 24608 24564
all 24609
spec 23 24296 3843
spec 24610 24297 24611
spec 24606 51 24612
subst 24557 24573 24559 24603 24613
subst 24557 24559 24299 24571 24614
s 24298
= 1 24556
+ 24298 0
s 24618
+ 24555 0
s 24620
= 24621 193
add0 24298
law 24623
refl 24619
law 24625
subst 24622 24618 24298 24624 24626
addS 24298 0
law 24628
subst 24557 24619 24616 24627 24629
refl 24553
law 24631
subst 24617 24553 24616 24630 24632
= 24292 193
= 24291 1
* 1 7084
+ 24636 5
+ 1 24637
* 17 24638
* 5 7086
+ 24640 17
+ 5 24641
* 112 24642
= 24643 1
* 17 24637
+ 70 24645
* 112 24641
+ 148 24647
= 24648 1
+ 7734 24645
+ 7752 24647
= 24651 7754
= 24647 1
* 17 24636
+ 24654 69
* 112 24640
+ 24656 419
= 24657 1
+ 24296 69
+ 24313 419
= 24660 24322
refl 24659
law 24662
subst 24661 69 7084 7104 24663
+ 1 419
= 24657 24665
= 24656 1
* 17 7084
* 1 24668
* 5 23689
= 24670 59
= 23689 1
* 7084 17
spec 7089 17 7095
* 69 17
= 23695 7101
refl 24675
law 24677
subst 24676 69 7084 7104 24678
= 1 23695
spec 7111 17 7118
subst 24680 24675 24668 24681 24678
subst 24672 24675 24673 24679 24682
subst 24672 24673 24295 24674 24683
refl 24669
law 24685
subst 24671 24668 24295 24684 24686
* 7734 7084
spec 7760 7084 7762
* 70 7084
* 148 7086
= 24691 23079
refl 24690
law 24693
subst 24692 70 7734 7768 24694
= 1 24691
spec 7092 7084 7773
subst 24696 24690 24654 24697 24694
subst 24667 24690 24688 24695 24698
subst 24667 24688 24669 24689 24699
subst 24667 24669 24296 24687 24700
refl 24655
law 24702
subst 24666 24654 24296 24701 24703
subst 24658 24659 24311 24664 24704
+ 24640 1
* 112 24706
+ 24656 324
= 24707 24708
spec 7793 24636 7794
spec 24709 5 24710
subst 24653 24655 24311 24705 24711
refl 24650
law 24713
subst 24652 24645 24311 24712 24714
+ 1 24647
= 24648 24716
refl 24646
law 24718
subst 24717 70 7734 7768 24719
subst 24649 24650 24317 24715 24720
spec 7789 24637 7795
subst 24644 24646 24317 24721 24722
subst 24644 24317 24298 24332 24723
= 24291 324
= 24290 1
+ 24637 1
+ 24641 5
= 24728 1
+ 24636 13
+ 24640 8
+ 5 24706
= 24731 24732
* 17 8538
+ 24734 8
+ 24734 1
+ 5 24736
= 24735 24737
all 24738
spec 34 24636 3843
spec 24739 1 24740
spec 24733 5 24741
+ 24636 8
+ 24640 18
= 24744 24706
refl 24743
law 24746
subst 24745 8 13 22693 24747
+ 24641 1
+ 24640 25
= 24749 24750
+ 24734 5
+ 24752 1
= 24753 24735
all 24754
spec 23 24636 3843
spec 24755 5 24756
spec 24751 1 24757
subst 24729 24743 24730 24748 24758
subst 24729 24730 24638 24742 24759
= 24290 13
= 24289 1
* 5 24305
* 17 24308
= 24764 1
+ 5 24636
spec 21896 24636 21897
* 5 7734
+ 7804 24768
* 17 7752
+ 8535 24770
= 24771 1
+ 5 24768
+ 17 24770
= 24774 25
= 24770 1
* 64 17
spec 16210 17 16211
* 59 17
* 69 112
= 24780 7101
refl 24779
law 24782
subst 24781 59 64 16247 24783
= 1 24780
spec 84 17 16252
subst 24785 24779 24768 24786 24783
subst 24776 24779 24777 24784 24787
subst 24776 24777 24636 24778 24788
refl 24773
law 24790
subst 24775 24768 24636 24789 24791
+ 1 24770
= 24771 24793
refl 24769
law 24795
subst 24794 7804 5 9314 24796
subst 24772 24773 24766 24792 24797
spec 9320 7734 9323
subst 24765 24769 24766 24798 24799
subst 24765 24766 24637 24767 24800
= 24289 70
refl 474
law 24803
subst 24802 473 24305 24512 24804
subst 24762 24763 24637 24801 24805
refl 475
law 24807
subst 24761 474 24637 24806 24808
subst 24726 24727 24638 24760 24809
refl 476
law 24811
subst 24725 475 24638 24810 24812
subst 24635 24639 24298 24724 24813
refl 477
law 24815
subst 24634 476 24298 24814 24816
subst 24293 24616 24553 24633 24817
subst 24293 24553 24299 24615 24818
subst 24293 24299 479 24552 24819
gen 24820
gen 24821
gen 24822
mp 483 24287 24823
intro 24824
* 19316 5
* 19922 1
s 24827
= 24826 24828
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
= 58 435
imp 24836 89
all 24837
spec 20670 193 3843
spec 306 1 3843
mp 306 24839 24840
imp 706 186
imp 5969 24842
spec 23953 17 23954
spec 24843 112 24844
+ 193 5
= 24846 17
spec 492 5 3843
+ 6 17
= 24849 1
+ 51 13
+ 168 5
= 1 24852
= 24852 1
+ 4271 5
= 24855 1
+ 51 18
= 24857 302
refl 4691
law 24859
subst 24858 8 13 22693 24860
+ 4271 1
+ 51 25
= 24862 24863
spec 4693 5 4694
spec 24864 1 24865
subst 24856 4691 24851 24861 24866
= 24852 13
= 168 1
+ 5 51
spec 21896 51 21897
= 1 3856
= 3856 1
s 6290
= 11945 193
refl 24874
law 24876
subst 24875 6290 5 13829 24877
addS 5 0
law 24879
subst 24873 24874 6 24878 24880
refl 24870
law 24882
subst 24872 24870 6 24881 24883
subst 24869 24870 4689 24871 24884
refl 7
law 24886
subst 24868 6 4689 24885 24887
subst 24854 4690 24851 24867 24888
subst 24853 7 24851 24889 24887
+ 302 5
spec 4693 1 4694
spec 4692 5 24892
= 24849 42
= 6 1
+ 1 51
spec 15 1 3843
spec 14 51 24897
= 1 24870
= 24870 1
s 6282
= 24874 193
refl 24901
law 24903
subst 24902 6282 1 6297 24904
addS 1 0
law 24906
subst 24900 24901 193 24905 24907
refl 24896
law 24909
subst 24899 24896 193 24908 24910
subst 24895 24896 302 24898 24911
refl 24846
law 24913
subst 24894 193 302 24912 24914
subst 24850 24891 24851 24893 24915
subst 24850 24851 7 24890 24916
subst 24850 7 17 3843 24917
mp 24847 24848 24918
intro 24919
mp 494 24845 24920
mp 1770 24921 3843
mp 2490 24841 24922
* 20816 5
s 24210
= 24924 24925
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
* 19316 1
* 19315 19315
* 19315 24934
s 24935
= 24933 24936
imp 24937 89
all 24938
= 302 19315
imp 24940 89
all 24941
imp 24942 89
spec 417 451 3843
spec 14208 435 14209
mp 14198 24945 14211
mp 20717 24946 3843
mp 24943 24944 24947
* 634 761
s 24949
* 24950 5
s 24195
= 24951 24952
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
* 632 20815
* 8489 24960
+ 24961 5
* 20816 24962
= 24963 24925
imp 24964 89
all 24965
imp 24966 89
* 369 19315
* 2161 24968
+ 24969 1
spec 24957 24970 3843
* 19316 24970
* 19922 24969
s 24973
= 24972 24974
spec 24965 24969 3843
= 24963 1
* 19316 24969
+ 24978 24933
* 20816 24961
+ 24980 24924
= 24981 1
+ 24978 24936
* 20815 20815
* 20815 24984
s 24985
+ 24980 24986
= 24987 1
* 584 24969
s 24989
+ 24978 24990
* 19860 24961
s 24992
+ 24980 24993
= 24994 1
+ 19316 584
* 24996 24969
s 24997
+ 20816 19860
* 24999 24961
s 25000
* 1 24961
s 25002
= 25001 25003
= 1 19951
= 19951 1
+ 369 168
* 25007 583
s 25008
+ 632 369
* 25010 590
s 25011
= 25012 1
+ 19315 584
s 25014
= 1 24999
+ 20816 1
+ 20815 1
s 25018
= 25017 25019
spec 11 19315 3843
spec 25020 584 25021
refl 24996
law 25023
subst 25016 24996 25015 25022 25024
= 25012 193
* 25010 1
+ 642 374
= 25027 25028
+ 634 5
* 25030 1
+ 14336 59
= 25031 25032
all 25033
spec 80 369 3843
spec 25034 168 25035
spec 25029 583 25036
refl 25009
law 25038
subst 25026 25008 25014 25037 25039
subst 25013 25015 24996 25025 25040
s 7766
= 19951 25042
s 1455
= 1 25010
addS 369 17
law 25046
refl 25007
law 25048
subst 25045 25007 25044 25047 25049
= 634 193
subst 4681 1455 127 3843 4721
refl 632
law 25053
subst 25051 127 1455 25052 25054
subst 22663 25044 25007 25050 25055
refl 19922
law 25057
subst 25043 632 25007 25056 25058
subst 25006 25009 24996 25041 25059
subst 25005 19922 24996 25060 25058
refl 24998
law 25062
subst 25004 24996 19922 25061 25063
+ 24978 24989
s 25065
+ 24980 24992
s 25067
= 25068 193
= 1 25000
* 24999 1
* 20816 1
* 19860 1
+ 25072 25073
= 25071 25074
+ 24950 5
* 25076 1
* 24950 1
+ 25078 59
= 25077 25079
all 25080
spec 80 19316 3843
spec 25081 584 25082
spec 25075 24969 25083
refl 24997
law 25085
subst 25070 24997 25065 25084 25086
refl 25066
law 25088
subst 25069 25065 24997 25087 25089
addS 24978 24989
law 25091
subst 24995 25066 24998 25090 25092
subst 24995 24998 24974 25064 25093
+ 24980 193
= 24987 25095
= 1 24992
= 24992 1
* 168 2161
* 583 24968
* 25099 25100
* 590 24960
* 1 25102
= 25103 24985
* 369 8489
= 1 25105
= 25105 1
* 369 267
* 632 19080
= 25109 642
refl 25108
law 25111
subst 25110 267 583 3843 25112
+ 24640 7752
+ 7084 25114
+ 5 25115
= 1 25109
= 25109 1
+ 5 7084
* 4273 25119
* 4684 8524
= 25121 1
+ 25119 25114
+ 8524 1
+ 17 9982
= 25124 25125
spec 9292 7084 9293
spec 25126 25114 25127
* 51 25119
* 112 25119
+ 25129 25130
* 51 8524
* 127 8524
+ 25132 25133
= 25134 1
+ 25119 25130
+ 8524 25133
= 25137 25124
= 25133 1
+ 7752 24640
= 9287 9312
spec 15 7752 3843
spec 25141 24640 25142
* 112 7084
+ 148 25144
* 127 7086
+ 146 25146
= 25147 1
+ 7752 25144
+ 7080 25146
= 25150 9287
= 25146 1
* 5 419
* 17 5492
= 25154 70
refl 25153
law 25156
subst 25155 419 7086 8600 25157
* 7752 17
* 7080 1
* 17 3221
= 25160 25161
spec 7093 112 7094
spec 25162 17 25163
* 148 17
* 146 112
= 25166 7101
refl 25165
law 25168
subst 25167 148 7752 23727 25169
= 1 25166
* 146 1
* 127 70
= 25172 25173
spec 15991 5 15992
spec 25174 17 25175
subst 25171 25165 25144 25176 25169
subst 25152 25165 25159 25170 25177
subst 25152 25159 25153 25164 25178
subst 25152 25153 24640 25158 25179
refl 25149
law 25181
subst 25151 25144 24640 25180 25182
+ 1 25146
= 25147 25184
refl 25145
law 25186
subst 25185 148 7752 23727 25187
subst 25148 25149 25140 25183 25188
* 127 25
+ 146 3221
= 25190 25191
* 435 8
+ 9712 6517
= 25193 25194
all 25195
spec 74 112 3843
spec 25196 5 25197
spec 25192 7084 25198
subst 25139 25145 25140 25189 25199
subst 25139 25140 25114 25143 25200
refl 25136
law 25202
subst 25138 25130 25114 25201 25203
+ 1 25133
= 25134 25205
= 25132 1
* 51 7084
+ 233 25208
+ 7886 23771
= 25210 1
+ 5 25208
+ 17 23771
= 25213 25
spec 56 7084 3843
refl 25212
law 25216
subst 25214 25208 7084 25215 25217
+ 1 23771
= 25210 25219
refl 25209
law 25221
subst 25220 233 5 16292 25222
subst 25211 25212 25119 25218 25223
spec 23791 7084 23792
subst 25207 25209 25119 25224 25225
refl 25131
law 25227
subst 25206 25129 25119 25226 25228
subst 25135 25136 25123 25204 25229
spec 23882 25119 23883
subst 25122 25131 25123 25230 25231
subst 25122 25123 25116 25128 25232
* 4273 267
* 4684 19080
= 25235 23880
= 19080 1
* 4271 5
* 4273 17
= 25239 1
+ 233 69
+ 7886 419
= 25242 1
+ 5 69
+ 17 419
= 25245 25
refl 25244
law 25247
subst 25246 69 7084 7104 25248
= 25242 24665
refl 25241
law 25251
subst 25250 233 5 16292 25252
subst 25243 25244 25119 25249 25253
= 23861 23864
spec 7913 17 7914
spec 25255 5 25256
subst 25240 25241 25119 25254 25257
= 19080 7734
refl 267
law 25260
subst 25259 168 4271 11958 25261
subst 25237 25238 25119 25258 25262
refl 25234
law 25264
subst 25236 267 25119 25263 25265
* 1 19080
= 25109 25267
subst 25268 369 4273 4719 25112
subst 25118 25234 25120 25266 25269
subst 25118 25120 25116 25233 25270
subst 25117 25108 25116 25271 25112
* 4271 9283
* 4273 9285
= 25274 1
+ 7084 24640
+ 9283 25276
+ 7086 24734
+ 9285 25278
= 25279 1
+ 7752 25276
+ 5 25281
+ 7080 25278
+ 17 25283
= 25284 25
= 25283 1
+ 7084 25140
+ 7080 24734
+ 7086 25288
= 25289 9982
refl 25287
law 25291
subst 25290 25140 25114 25143 25292
+ 7080 9982
+ 7086 9287
= 25294 25295
+ 15504 8
+ 15504 1
+ 5 25298
= 25297 25299
all 25300
spec 34 7752 3843
spec 25301 7084 25302
spec 25296 24640 25303
subst 25286 25287 25115 25293 25304
refl 25282
law 25306
subst 25285 25281 25115 25305 25307
spec 9289 25276 9294
subst 25280 25282 25116 25308 25309
* 51 9283
* 17 9283
+ 25311 25312
* 51 9285
* 112 9285
+ 25314 25315
= 25316 1
+ 9283 25312
+ 9285 25315
= 25319 9286
= 25315 1
+ 69 24770
* 112 7080
+ 419 25323
= 25324 1
+ 7084 24770
+ 7086 25323
= 25327 9982
= 25323 1
* 7084 112
spec 7089 112 7095
* 419 127
= 25332 8597
refl 24780
law 25334
subst 25333 69 7084 7104 25335
= 1 25332
spec 7111 112 7118
subst 25337 24780 24770 25338 25335
subst 25329 24780 25330 25336 25339
subst 25329 25330 24640 25331 25340
refl 25326
law 25342
subst 25328 24770 24640 25341 25343
+ 1 25323
= 25324 25345
refl 25322
law 25347
subst 25346 69 7084 7104 25348
subst 25325 25326 25276 25344 25349
* 112 25
+ 419 324
= 25351 25352
spec 7793 5 7794
spec 25353 7752 25354
subst 25321 25322 25276 25350 25355
refl 25318
law 25357
subst 25320 25312 25276 25356 25358
+ 1 25315
= 25316 25360
= 25314 1
+ 233 24444
* 51 7080
+ 7886 25364
= 25365 1
+ 5 24444
+ 17 25364
= 25368 25
spec 56 7752 3843
refl 25367
law 25371
subst 25369 24444 7752 25370 25372
+ 1 25364
= 25365 25374
refl 25363
law 25376
subst 25375 233 5 16292 25377
subst 25366 25367 9283 25373 25378
spec 23791 7752 23792
subst 25362 25363 9283 25379 25380
refl 25313
law 25382
subst 25361 25311 9283 25381 25383
subst 25317 25318 25277 25359 25384
spec 25255 9283 25256
subst 25275 25313 25277 25385 25386
subst 25275 25277 25116 25310 25387
* 4271 2161
* 4273 8489
= 25390 23861
= 8489 1
* 4273 5
* 4684 17
= 25394 1
+ 233 148
+ 7886 146
= 25397 1
+ 5 148
+ 17 146
= 25400 25
refl 25399
law 25402
subst 25401 148 7752 23727 25403
+ 1 146
= 25397 25405
refl 25396
law 25407
subst 25406 233 5 16292 25408
subst 25398 25399 9283 25404 25409
spec 23882 5 23883
subst 25395 25396 9283 25410 25411
= 8489 7734
refl 2161
law 25414
subst 25413 369 4273 4719 25415
subst 25392 25393 9283 25412 25416
refl 25389
law 25418
subst 25391 2161 9283 25417 25419
* 1 8489
= 25105 25421
refl 25099
law 25423
subst 25422 168 4271 11958 25424
subst 25107 25389 25273 25420 25425
subst 25107 25273 25116 25388 25426
subst 25107 25116 25108 25272 25427
subst 25107 25108 19315 25113 25428
subst 25106 25099 19315 25429 25424
* 20815 1
= 25431 24985
= 1 25102
= 25102 1
* 583 369
* 25435 19315
* 590 632
* 25437 20815
* 1 20815
= 25438 25439
spec 7848 369 7849
refl 25436
law 25442
subst 25440 25435 19315 25441 25443
= 1 25438
* 25437 1
* 590 642
= 25446 25447
spec 11625 369 11626
spec 25448 19315 25449
subst 25445 25436 25100 25450 25443
subst 25434 25436 24934 25444 25451
refl 25100
law 25453
subst 25433 25100 24934 25452 25454
refl 24935
law 25456
subst 25432 24934 25100 25455 25457
subst 25104 19315 25099 25430 25458
* 8489 1
* 19860 25460
* 25105 7847
= 25461 25462
* 19906 59
* 639 9742
= 25464 25465
all 25466
* 14933 59
* 1376 70
= 25468 25469
all 25470
all 25471
spec 425 168 3843
spec 25472 583 25473
spec 25467 2161 25474
spec 25463 24968 25475
subst 25098 25101 24935 25459 25476
refl 24989
law 25478
subst 25097 24989 24935 25477 25479
refl 24983
law 25481
subst 25096 24935 24989 25480 25482
subst 24988 24991 24974 25094 25483
+ 24980 1
= 24981 25485
refl 24979
law 25487
subst 25486 24933 24936 3843 25488
subst 24982 24983 24974 25484 25489
+ 24961 1
* 20816 25491
+ 24980 25072
= 25492 25493
* 24950 8
+ 24951 25078
= 25495 25496
all 25497
spec 74 19316 3843
spec 25498 24969 25499
spec 25494 1 25500
subst 24977 24979 24974 25490 25501
mp 24975 24976 25502
intro 25503
mp 24967 24971 25504
intro 25505
mp 24959 3843 25506
intro 25507
gen 25508
mp 24939 24948 25509
intro 25510
dne 25511
mp 24932 3843 25512
intro 25513
gen 25514
mp 24838 24923 25515
intro 25516
dne 25517
mp 24835 3843 25518
intro 25519
gen 25520
mp 449 3843 25521
intro 25522
dne 25523
intro 25524
intro 25525
intro 25526
intro 25527
gen 25528
gen 25529
gen 25530
gen 25531
mp 472 24825 25532
intro 25533
* 5492 69
= 25535 1
* 112 83
* 112 69
* 127 25538
= 25539 1
* 112 16209
* 146 148
= 1 25542
spec 25174 70 25175
refl 421
law 25545
subst 25543 421 25541 25544 25546
= 25539 3221
= 25538 1
* 17 148
= 1 25550
= 25550 1
= 25550 70
refl 16209
law 25554
subst 25553 70 7734 7768 25555
subst 25552 24768 24636 24789 25556
subst 25551 16209 24636 25557 25555
* 17 64
= 25144 1
* 1 69
= 25153 59
refl 25561
law 25563
subst 25562 69 7084 7104 25564
* 7734 5
spec 7760 5 7762
* 70 5
= 25165 7734
refl 25568
law 25570
subst 25569 70 7734 7768 25571
= 1 25165
spec 7092 5 7773
subst 25573 25568 25559 25574 25571
subst 25560 25568 25566 25572 25575
subst 25560 25566 25561 25567 25576
subst 25560 25561 24636 25565 25577
= 25538 324
refl 83
law 25580
subst 25579 59 64 16247 25581
subst 25549 25559 24636 25578 25582
subst 25549 24636 16209 25558 25583
refl 25537
law 25585
subst 25548 83 16209 25584 25586
subst 25540 25541 421 25547 25587
spec 23704 59 23705
subst 25536 25537 421 25588 25589
gen 25590
gen 25591
gen 25592
gen 25593
mp 426 25534 25594
intro 25595
spec 408 1 3843
mp 315 25597 3843
* 17 24294
s 25599
= 1403 25600
imp 25601 89
all 25602
imp 25603 89
s 59
* 6 25605
= 25606 412
spec 25602 25605 3843
s 64
* 193 25609
* 1 1
* 1 25611
s 25612
= 25610 25613
subst 5494 5 193 3843 5580
* 6 5
s 25616
* 19548 25617
= 25618 1
+ 25611 25612
+ 25611 25620
+ 25611 25621
+ 1 25622
+ 1 25623
+ 1 25624
+ 51 25625
+ 51 25626
* 193 193
* 193 25628
s 25629
* 6 6
* 6 25631
s 25632
= 1 25633
= 25633 1
+ 25626 51
+ 410 411
+ 410 25637
+ 410 25638
+ 5 25639
+ 5 25640
+ 5 25641
+ 51 25642
+ 25643 51
= 25644 1
+ 25625 51
+ 51 25646
+ 25642 51
+ 51 25648
= 25649 302
= 25648 1
+ 51 25624
+ 1 25652
spec 8635 25624 8637
+ 25624 51
+ 1 25655
+ 25641 51
+ 5 25657
= 25658 8
= 25657 1
+ 51 25623
+ 1 25661
spec 8635 25623 8637
+ 25623 51
+ 1 25664
+ 25640 51
+ 5 25666
= 25667 8
= 25666 1
+ 51 25622
+ 1 25670
spec 8635 25622 8637
+ 25622 51
+ 1 25673
+ 25639 51
+ 5 25675
= 25676 8
= 25675 1
+ 51 25621
+ 25611 25679
+ 410 302
+ 410 1
+ 51 25682
= 25681 25683
+ 24294 8
+ 24294 1
+ 5 25686
= 25685 25687
all 25688
spec 34 25611 3843
spec 25689 51 25690
spec 25684 25621 25691
+ 25621 51
+ 25611 25693
+ 25638 51
+ 410 25695
= 25696 25682
= 25695 1
+ 51 25620
+ 25611 25699
spec 25684 25620 25691
+ 25620 51
+ 25611 25702
+ 25637 51
+ 410 25704
= 25705 25682
= 25704 1
+ 51 25612
+ 25611 25708
spec 25684 25612 25691
+ 25612 51
+ 25611 25711
+ 411 51
+ 410 25713
= 25714 25682
+ 411 1
+ 1 411
= 25716 25717
spec 15 25612 3843
spec 25718 51 25719
refl 25712
law 25721
subst 25715 25711 25708 25720 25722
+ 25637 1
+ 410 25716
= 25724 25725
+ 24294 5
+ 25727 1
= 25728 25685
all 25729
spec 23 25611 3843
spec 25730 25612 25731
spec 25726 51 25732
subst 25707 25712 25709 25723 25733
subst 25707 25709 25699 25710 25734
refl 25703
law 25736
subst 25706 25702 25699 25735 25737
+ 25638 1
+ 410 25724
= 25739 25740
spec 25730 25620 25731
spec 25741 51 25742
subst 25698 25703 25700 25738 25743
subst 25698 25700 25679 25701 25744
refl 25694
law 25746
subst 25697 25693 25679 25745 25747
+ 25639 1
+ 410 25739
= 25749 25750
spec 25730 25621 25731
spec 25751 51 25752
subst 25678 25694 25680 25748 25753
subst 25678 25680 25670 25692 25754
refl 25674
law 25756
subst 25677 25673 25670 25755 25757
+ 25640 1
+ 5 25749
= 25759 25760
spec 22 25622 8647
spec 25761 51 25762
subst 25669 25674 25671 25758 25763
subst 25669 25671 25661 25672 25764
refl 25665
law 25766
subst 25668 25664 25661 25765 25767
+ 25641 1
+ 5 25759
= 25769 25770
spec 22 25623 8647
spec 25771 51 25772
subst 25660 25665 25662 25768 25773
subst 25660 25662 25652 25663 25774
refl 25656
law 25776
subst 25659 25655 25652 25775 25777
+ 25642 1
+ 5 25769
= 25779 25780
spec 22 25624 8647
spec 25781 51 25782
subst 25651 25656 25653 25778 25783
subst 25651 25653 25626 25654 25784
refl 25647
law 25786
subst 25650 25646 25626 25785 25787
+ 25643 1
+ 51 25779
= 25789 25790
spec 4693 25625 4694
spec 25791 51 25792
subst 25645 25647 25627 25788 25793
s 25626
= 1 25644
+ 25626 0
s 25797
+ 25643 0
s 25799
= 25800 193
add0 25626
law 25802
refl 25798
law 25804
subst 25801 25797 25626 25803 25805
addS 25626 0
law 25807
subst 25645 25798 25795 25806 25808
refl 25636
law 25810
subst 25796 25636 25795 25809 25811
= 25633 193
= 25632 1
+ 1 25611
+ 1 25815
+ 51 25816
* 302 25817
+ 5 410
+ 5 25819
+ 51 25820
* 4689 25821
= 25822 1
+ 1 25621
+ 25817 25824
+ 5 25638
+ 25821 25826
= 25827 1
+ 25816 25824
+ 51 25829
+ 25820 25826
+ 51 25831
= 25832 302
= 25831 1
+ 25815 25824
+ 1 25835
+ 25819 25826
+ 5 25837
= 25838 8
= 25837 1
+ 25611 25824
+ 1 25841
+ 410 25826
+ 5 25843
= 25844 8
+ 410 8
+ 5 25682
= 25846 25847
spec 25689 1 25690
spec 25848 25621 25849
refl 25842
law 25851
subst 25845 25841 25623 25850 25852
+ 25819 1
= 25854 25847
spec 22 25611 8647
spec 25855 25824 25856
subst 25840 25842 25624 25853 25857
refl 25836
law 25859
subst 25839 25835 25624 25858 25860
+ 25820 1
+ 5 25854
= 25862 25863
spec 22 25815 8647
spec 25864 25824 25865
subst 25834 25836 25625 25861 25866
refl 25830
law 25868
subst 25833 25829 25625 25867 25869
+ 25821 1
+ 51 25862
= 25871 25872
spec 4693 25816 4694
spec 25873 25824 25874
subst 25828 25830 25626 25870 25875
* 51 25817
* 1 25817
+ 25877 25878
* 51 25821
* 5 25821
+ 25880 25881
= 25882 1
+ 25817 25878
+ 25821 25881
= 25885 25871
= 25881 1
* 1 25816
+ 52 25888
* 5 25820
+ 7804 25890
= 25891 1
+ 1 25888
+ 5 25890
= 25894 8
= 25890 1
* 1 25815
+ 25611 25897
* 5 25819
+ 410 25899
= 25900 25682
* 5 8
+ 410 59
= 25902 25903
spec 73 1 7815
spec 25904 25611 25905
refl 25898
law 25907
subst 25901 25897 25620 25906 25908
spec 25904 25815 25905
subst 25896 25898 25621 25909 25910
refl 25893
law 25912
subst 25895 25888 25621 25911 25913
+ 1 25890
= 25891 25915
refl 25889
law 25917
subst 25916 52 1 7808 25918
subst 25892 25893 25824 25914 25919
spec 7814 25816 7816
subst 25887 25889 25824 25920 25921
refl 25884
law 25923
subst 25886 25878 25824 25922 25924
+ 1 25881
= 25882 25926
= 25880 1
* 51 25816
+ 24441 25929
* 51 25820
+ 24441 25931
= 25932 1
+ 51 25929
+ 51 25931
= 25935 302
= 25931 1
* 51 25815
+ 55 25938
* 51 25819
+ 233 25940
= 25941 1
+ 1 25938
+ 5 25940
= 25944 8
= 25940 1
* 51 25611
+ 55 25947
* 51 410
+ 233 25949
= 25950 1
+ 1 25947
+ 5 25949
= 25953 8
spec 56 25611 3843
refl 25952
law 25956
subst 25954 25947 25611 25955 25957
+ 1 25949
= 25950 25959
refl 25948
law 25961
subst 25960 55 1 16662 25962
subst 25951 25952 25815 25958 25963
spec 16147 1 16148
spec 16146 25611 25965
subst 25946 25948 25815 25964 25966
refl 25943
law 25968
subst 25945 25938 25815 25967 25969
+ 1 25940
= 25941 25971
refl 25939
law 25973
subst 25972 55 1 16662 25974
subst 25942 25943 25816 25970 25975
spec 16146 25815 25965
subst 25937 25939 25816 25976 25977
refl 25934
law 25979
subst 25936 25929 25816 25978 25980
+ 1 25931
= 25932 25982
refl 25930
law 25984
subst 25983 24441 51 24456 25985
subst 25933 25934 25817 25981 25986
spec 24463 25816 24464
subst 25928 25930 25817 25987 25988
refl 25879
law 25990
subst 25927 25877 25817 25989 25991
subst 25883 25884 25825 25925 25992
spec 7913 1 7914
spec 7912 25817 25994
subst 25823 25879 25825 25993 25995
subst 25823 25825 25626 25876 25996
* 302 25628
* 4689 25631
= 25999 7910
= 25631 1
* 302 302
* 4689 4689
= 26003 1
+ 302 25815
spec 4692 25815 24892
* 1 302
+ 24461 26007
* 51 4689
* 5 4689
+ 26009 26010
= 26011 1
+ 302 26007
+ 4689 26010
= 26014 4690
= 26010 1
+ 52 25611
+ 7804 410
+ 1 410
= 26018 26019
refl 26017
law 26021
subst 26020 52 1 7808 26022
spec 7814 1 7816
subst 26016 26017 25815 26023 26024
refl 26013
law 26026
subst 26015 26007 25815 26025 26027
+ 1 26010
= 26011 26029
= 26009 1
+ 24441 233
= 26032 1
+ 51 55
+ 51 233
= 26035 302
refl 26034
law 26037
subst 26036 55 1 16662 26038
+ 1 233
= 26032 26040
refl 24462
law 26042
subst 26041 24441 51 24456 26043
subst 26033 26034 302 26039 26044
spec 24463 1 24464
subst 26031 24462 302 26045 26046
refl 26008
law 26048
subst 26030 24461 302 26047 26049
subst 26012 26013 26005 26028 26050
spec 7912 302 25994
subst 26004 26008 26005 26051 26052
subst 26004 26005 25817 26006 26053
* 302 193
* 4689 6
= 26056 7910
refl 26055
law 26058
subst 26057 193 302 24912 26059
* 1 6
= 25631 26061
refl 25628
law 26063
subst 26062 193 302 24912 26064
subst 26001 26055 26002 26060 26065
subst 26001 26002 25817 26054 26066
refl 25998
law 26068
subst 26000 25628 25817 26067 26069
* 1 25631
= 25632 26071
refl 25629
law 26073
subst 26072 193 302 24912 26074
subst 25814 25998 25818 26070 26075
subst 25814 25818 25626 25997 26076
refl 25630
law 26078
subst 25813 25629 25626 26077 26079
subst 25635 25795 25636 25812 26080
subst 25635 25636 25627 25794 26081
subst 25634 25630 25627 26082 26079
+ 51 302
+ 51 25815
* 26084 26085
+ 51 4689
+ 51 25819
* 26087 26088
= 26089 1
+ 1 25824
+ 51 26091
+ 26085 26092
+ 5 25826
+ 51 26094
+ 26088 26095
= 26096 1
+ 25815 26092
+ 51 26098
+ 25819 26095
+ 51 26100
= 26101 302
= 26100 1
+ 25611 26092
+ 1 26104
+ 410 26095
+ 5 26106
= 26107 8
= 26106 1
+ 25611 26091
+ 51 26110
+ 410 26094
+ 51 26112
= 26113 302
= 26112 1
spec 25848 25824 25849
subst 26115 25842 25624 25853 26116
refl 26111
law 26118
subst 26114 26110 25624 26117 26119
spec 25684 26091 25691
subst 26109 26111 25652 26120 26121
refl 26105
law 26123
subst 26108 26104 25652 26122 26124
spec 25855 26092 25856
subst 26103 26105 25653 26125 26126
subst 26103 25653 25626 25654 26127
refl 26099
law 26129
subst 26102 26098 25626 26128 26130
+ 26088 1
+ 51 25854
= 26132 26133
spec 4693 25815 4694
spec 26134 26092 26135
subst 26097 26099 25627 26131 26136
* 51 26085
* 302 26085
+ 26138 26139
* 51 26088
* 4689 26088
+ 26141 26142
= 26143 1
+ 26085 26139
+ 26088 26142
= 26146 26132
= 26142 1
+ 1 25620
+ 26085 26149
+ 5 25637
+ 26088 26151
= 26152 1
+ 25815 26149
+ 51 26154
+ 25819 26151
+ 51 26156
= 26157 302
= 26156 1
+ 25611 26149
+ 1 26160
+ 410 26151
+ 5 26162
= 26163 8
spec 25848 25620 25849
refl 26161
law 26166
subst 26164 26160 25824 26165 26167
spec 25855 26149 25856
subst 26159 26161 26091 26168 26169
refl 26155
law 26171
subst 26158 26154 26091 26170 26172
spec 26134 26149 26135
subst 26153 26155 26092 26173 26174
* 1 26085
+ 26138 26176
* 5 26088
+ 26141 26178
= 26179 1
+ 26085 26176
+ 26088 26178
= 26182 26132
= 26178 1
+ 52 25897
+ 7804 25899
= 26186 1
+ 1 25897
+ 5 25899
= 26189 8
refl 26188
law 26191
subst 26190 25897 25620 25906 26192
+ 1 25899
= 26186 26194
refl 26185
law 26196
subst 26195 52 1 7808 26197
subst 26187 26188 26149 26193 26198
spec 7814 25815 7816
subst 26184 26185 26149 26199 26200
refl 26181
law 26202
subst 26183 26176 26149 26201 26203
+ 1 26178
= 26179 26205
= 26141 1
+ 24441 25938
+ 24441 25940
= 26209 1
+ 51 25938
+ 51 25940
= 26212 302
refl 26211
law 26214
subst 26213 25938 25815 25967 26215
= 26209 25971
refl 26208
law 26218
subst 26217 24441 51 24456 26219
subst 26210 26211 26085 26216 26220
spec 24463 25815 24464
subst 26207 26208 26085 26221 26222
refl 26177
law 26224
subst 26206 26138 26085 26223 26225
subst 26180 26181 26150 26204 26226
spec 7912 26085 25994
subst 26148 26177 26150 26227 26228
subst 26148 26150 26092 26175 26229
refl 26145
law 26231
subst 26147 26139 26092 26230 26232
+ 1 26142
= 26143 26234
refl 26140
law 26236
subst 26235 26138 26085 26223 26237
subst 26144 26145 26093 26233 26238
* 26087 1
+ 55 7910
= 26240 26241
spec 7913 302 7914
spec 26242 26085 26243
subst 26090 26140 26093 26239 26244
subst 26090 26093 25627 26137 26245
* 193 1
s 26247
* 26084 26248
* 26087 25617
= 26250 26240
= 25617 1
+ 25815 51
+ 25819 51
= 26254 1
+ 51 25611
+ 1 26256
spec 8635 25611 8637
+ 25611 51
+ 1 26259
+ 410 51
+ 5 26261
= 26262 8
= 25682 26019
spec 15 25611 3843
spec 26264 51 26265
refl 26260
law 26267
subst 26263 26259 26256 26266 26268
spec 25855 51 25856
subst 26255 26260 26257 26269 26270
subst 26255 26257 26085 26258 26271
s 25815
= 1 26254
+ 25815 0
s 26275
+ 25819 0
s 26277
= 26278 193
add0 25815
law 26280
refl 26276
law 26282
subst 26279 26275 25815 26281 26283
addS 25815 0
law 26285
subst 26255 26276 26273 26284 26286
refl 26253
law 26288
subst 26274 26253 26273 26287 26289
= 25617 193
= 25616 1
* 302 1
* 4689 5
= 26294 1
+ 55 25611
+ 233 410
= 26297 26019
refl 26296
law 26299
subst 26298 55 1 16662 26300
spec 7912 1 25994
subst 26295 26296 25815 26301 26302
= 25616 64
refl 26247
law 26305
subst 26304 193 302 24912 26306
subst 26292 26293 25815 26303 26307
refl 26248
law 26309
subst 26291 26247 25815 26308 26310
subst 26252 26273 26253 26290 26311
subst 26252 26253 26085 26272 26312
refl 26249
law 26314
subst 26251 26248 26085 26313 26315
* 1 25617
= 25618 26317
s 193
= 19548 1
+ 302 51
+ 4689 51
= 26322 1
+ 51 24896
+ 51 24870
= 26325 302
refl 26324
law 26327
subst 26326 24896 302 24898 26328
spec 4692 51 24892
subst 26323 26324 26084 26329 26330
s 302
= 1 26322
+ 302 0
s 26334
+ 4689 0
s 26336
= 26337 193
add0 302
law 26339
refl 26335
law 26341
subst 26338 26334 302 26340 26342
addS 302 0
law 26344
subst 26323 26335 26332 26343 26345
refl 26321
law 26347
subst 26333 26321 26332 26346 26348
= 19548 193
refl 26319
law 26351
subst 26350 193 302 24912 26352
subst 26320 26332 26321 26349 26353
subst 26320 26321 26084 26331 26354
* 26319 26248
refl 26356
law 26357
subst 26318 26319 26084 26355 26358
subst 25619 26249 26086 26316 26359
subst 25619 26086 25627 26246 26360
subst 25619 25627 25630 26083 26361
subst 25614 193 5 25615 26362
mp 25607 25608 26363
intro 26364
mp 25604 3843 26365
intro 26366
gen 26367
mp 196 25598 26368
intro 26369
dne 26370
intro 26371
gen 26372
mp 418 25596 26373
intro 26374
spec 9561 1 9562
mp 315 26376 3843
mp 9559 26377 12368
intro 26378
mp 192 12380 26379
intro 26380
gen 26381
mp 409 26375 26382
intro 26383
imp 396 89
all 26385
= 21194 17
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 687 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
* 193 5
spec 386 26397 3843
spec 26396 17 26398
imp 695 89
all 26400
imp 26401 89
spec 26400 1 3843
imp 21201 695
* 452 1
+ 26405 5
= 26406 583
imp 26407 89
all 26408
imp 26409 89
imp 26410 89
imp 19045 26411
imp 26412 89
imp 26413 19054
all 26414
= 389 590
imp 26416 89
all 26417
imp 26418 89
imp 26419 89
imp 257 26420
imp 26421 89
= 590 259
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
imp 257 26427
imp 26428 89
imp 26422 26429
all 26430
all 26431
spec 400 112 3843
spec 26432 17 26433
spec 26415 5 26434
spec 26404 1 26435
mp 396 26436 3843
mp 266 26403 26437
intro 26438
mp 26402 3843 26439
intro 26440
gen 26441
mp 26386 26399 26442
intro 26443
dne 26444
gen 26445
gen 26446
gen 26447
mp 407 26384 26448
intro 26449
mp 395 3843 21340
intro 26451
dne 26452
mp 257 3843 26453
mp 393 3843 3843
intro 26455
intro 26456
mp 395 3843 26457
intro 26458
dne 26459
spec 535 1 3843
= 1 21353
subst 26462 389 127 3843 21361
subst 5491 389 259 21362 26463
mp 260 26461 26464
intro 26465
mp 537 3843 26466
intro 26467
gen 26468
mp 392 26460 26469
intro 26470
dne 26471
mp 263 26454 26472
intro 26473
intro 26474
gen 26475
gen 26476
gen 26477
gen 26478
mp 401 26450 26479
intro 26480
= 375 168
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
imp 373 26486
imp 26487 89
imp 26488 89
all 26489
imp 26490 89
imp 385 26491
all 26492
= 7 168
imp 26494 89
all 26495
imp 26496 89
+ 1403 5
= 26498 0
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
imp 26497 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
ind 385
+ 58 0
= 26510 0
imp 26511 89
all 26512
imp 26513 89
imp 26514 89
imp 306 26515
imp 26516 89
spec 26506 0 3843
mp 306 3843 24840
* 193 0
+ 26520 0
= 26521 0
spec 26512 0 3843
* 6 0
+ 26524 0
= 26525 1
mul0 193
law 26527
add0 26520
law 26529
subst 26526 26520 0 26528 26530
mp 26522 26523 26531
intro 26532
mp 26514 26519 26533
intro 26534
mp 26517 26518 26535
intro 26536
mp 26508 26509 26537
+ 642 5
= 26539 369
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 13433 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
mp 379 3843 3843
intro 26550
intro 26551
mp 381 3843 26552
intro 26553
dne 26554
+ 14336 5
= 26556 632
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
imp 24058 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
= 6 369
imp 26567 89
= 12896 632
imp 26569 89
all 26570
imp 26571 89
+ 642 168
= 26573 369
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
imp 26572 26578
imp 26579 89
spec 26564 6 3843
imp 24869 89
imp 26582 12966
imp 18107 26583
spec 210 6 3843
spec 26584 369 26585
mp 20551 26586 3843
mp 26568 26587 3843
mp 26572 3843 26588
+ 374 6
= 26590 168
spec 26575 1 3843
+ 639 168
= 26593 1
s 375
s 21383
= 26596 193
refl 26595
law 26598
subst 26597 375 17 3843 26599
addS 374 5
law 26601
subst 26594 26595 168 26600 26602
mp 26591 26592 26603
intro 26604
mp 26577 26589 26605
intro 26606
mp 26580 26581 26607
intro 26608
mp 26566 3843 26609
intro 26610
+ 642 0
= 26612 369
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
imp 14202 26617
imp 26618 89
spec 26564 0 3843
spec 306 112 3843
mp 14202 3843 26621
* 369 193
+ 26623 0
= 26624 168
spec 26614 193 3843
+ 21786 0
= 26627 1
+ 374 369
= 21631 1
+ 64 1
+ 64 168
= 26631 26632
= 1 632
= 1 168
refl 6
law 26636
subst 26635 6 369 3843 26637
refl 369
law 26639
subst 26634 369 6 26638 26640
+ 58 6
refl 26642
law 26643
subst 26633 6 369 26641 26644
subst 26630 26590 168 26603 26645
mulS 369 1
law 26647
add0 26623
law 26649
subst 26628 26623 26629 26648 26650
subst 26628 26629 168 26646 26651
mp 26625 26626 26652
intro 26653
mp 26616 26622 26654
intro 26655
mp 26619 26620 26656
intro 26657
mp 26566 3843 26658
intro 26659
mp 26568 26611 26660
intro 26661
dne 26662
mp 26566 3843 26663
intro 26664
gen 26665
mp 378 26555 26666
intro 26667
dne 26668
intro 26669
mp 381 3843 21522
intro 26671
dne 26672
mp 373 26670 26673
mp 26549 3843 26674
intro 26675
gen 26676
mp 384 3843 26677
intro 26678
dne 26679
intro 26680
gen 26681
mp 26493 26538 26682
gen 26683
mp 387 26481 26684
intro 26685
imp 12971 354
imp 315 26687
all 26688
imp 26689 358
imp 26690 89
imp 26691 89
imp 315 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 366 26697
all 26698
imp 12303 354
imp 315 26700
all 26701
imp 26702 200
imp 26703 89
imp 26704 89
imp 315 26705
imp 26706 89
imp 26707 89
all 26708
imp 26709 89
ind 366
= 59 168
imp 26712 89
all 26713
imp 26714 89
imp 12303 26715
imp 315 26716
all 26717
imp 102 89
imp 26718 26719
imp 26720 89
imp 26721 89
imp 306 26722
imp 26723 89
spec 26708 193 3843
= 302 0
imp 26726 89
all 26727
imp 26728 89
spec 181 0 3843
imp 108 315
imp 311 26731
all 26732
spec 125 51 3843
spec 26733 1 26734
spec 26732 0 26735
mp 315 26736 3843
mp 12303 26737 3843
mp 26729 26730 26738
intro 26739
dne 26740
intro 26741
intro 26742
gen 26743
mp 26718 3843 26744
mp 102 26745 21176
intro 26746
mp 26721 26519 26747
intro 26748
mp 26724 26725 26749
intro 26750
mp 26710 26711 26751
= 8 632
imp 26753 89
all 26754
imp 26755 89
imp 26756 354
imp 315 26757
all 26758
imp 706 89
imp 26759 26760
imp 26761 89
imp 26762 89
imp 315 26763
imp 26764 89
imp 26765 89
all 26766
imp 26767 89
* 5 168
= 302 26769
imp 26770 89
all 26771
imp 26772 89
= 59 8464
imp 26774 89
all 26775
imp 26776 89
imp 12971 26777
imp 315 26778
all 26779
= 113 26769
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
imp 26780 26785
imp 26786 89
imp 26787 89
imp 26773 26788
imp 26789 89
spec 26766 26061 3843
= 302 168
imp 26792 89
all 26793
imp 26794 89
spec 322 1 3843
spec 321 6 26796
mp 315 26797 3843
spec 306 5 3843
mp 26795 26798 26799
mp 26773 3843 26800
imp 26635 89
= 70 112
imp 26803 89
all 26804
imp 26805 89
= 70 148
imp 26807 89
all 26808
imp 26809 89
imp 26806 26810
spec 335 1 3843
spec 334 5 26812
spec 26811 168 26813
imp 434 487
imp 315 26815
spec 26816 1 3843
mp 315 26817 3843
spec 337 17 24176
spec 209 168 21874
mp 12971 26820 3843
mp 26802 26821 3843
mp 373 26819 26822
mp 350 26818 26823
mp 354 26814 26824
mp 26777 3843 26825
intro 26826
= 64 26769
spec 26775 5 3843
= 7734 8464
subst 5583 1 168 3843 5694
= 374 11860
spec 66 168 3843
spec 26832 5 26833
subst 26830 168 1 26831 26834
mp 26828 26829 26835
intro 26836
mp 26777 3843 26837
intro 26838
mp 26802 26827 26839
intro 26840
dne 26841
intro 26842
intro 26843
gen 26844
mp 26780 3843 26845
= 8 26769
imp 26847 89
all 26848
imp 26849 89
spec 20348 1 20349
spec 22021 26061 26851
mp 121 26852 3843
spec 345 1 3843
spec 344 6 26854
mp 26795 26855 26799
mp 26850 26853 26856
mp 26784 26846 26857
intro 26858
mp 26787 26801 26859
intro 26860
mp 26790 26791 26861
intro 26862
intro 26863
mp 121 3843 3843
intro 26865
intro 26866
mp 359 3843 26867
intro 26868
dne 26869
mp 121 26864 26870
intro 26871
mp 357 3843 3843
intro 26873
intro 26874
mp 359 3843 26875
intro 26876
dne 26877
mp 357 26872 26878
intro 26879
mp 360 3843 3843
intro 26881
intro 26882
mp 362 3843 26883
intro 26884
dne 26885
mp 360 26880 26886
intro 26887
mp 362 3843 20516
intro 26889
dne 26890
mp 315 26888 26891
intro 26892
mp 363 26893 3843
mp 26768 3843 26894
intro 26895
gen 26896
mp 365 3843 26897
intro 26898
dne 26899
intro 26900
gen 26901
mp 26699 26752 26902
gen 26903
mp 368 26686 26904
intro 26905
+ 8535 1
= 26907 69
imp 26908 89
all 26909
imp 26910 89
= 25 8535
imp 26912 89
all 26913
imp 26914 89
= 113 8537
imp 26916 89
all 26917
imp 26918 89
+ 8537 1
= 26920 5
imp 26921 89
all 26922
imp 26923 89
imp 26924 121
imp 26919 26925
spec 22022 7804 22023
spec 26926 59 26927
= 5 7804
spec 21877 7804 21878
= 1 8535
refl 7804
law 26932
subst 26931 7804 5 9314 26933
mp 26929 26930 26934
mp 26915 26928 26935
= 26920 148
imp 26937 89
all 26938
imp 26939 89
imp 315 26940
imp 13200 26941
= 147 7112
imp 26943 89
all 26944
imp 26945 89
imp 108 26946
imp 13256 26947
all 26948
+ 7146 1
= 26950 148
imp 26951 89
all 26952
imp 26953 89
imp 108 26954
imp 2816 26955
all 26956
all 26957
spec 157 5 3843
spec 26958 5 26959
spec 26949 51 26960
spec 26942 1 26961
mp 13570 26962 20545
mp 315 26963 3843
mp 26911 26936 26964
intro 26965
gen 26966
gen 26967
mp 346 26906 26968
intro 26969
+ 3856 1
= 26971 24870
imp 26972 89
all 26973
imp 26974 89
= 15073 18
imp 26976 89
all 26977
imp 26978 89
imp 26979 5974
all 26980
spec 166 5 3843
spec 26981 1 26982
spec 164 51 26983
= 169 24870
imp 26985 89
all 26986
imp 26987 89
= 26971 168
imp 26989 89
all 26990
imp 26991 89
+ 3849 1
= 26993 369
imp 26994 89
all 26995
imp 26996 89
= 26993 5
imp 26998 89
all 26999
imp 27000 89
imp 18107 27001
imp 26997 27002
+ 4004 1
= 27004 17
imp 27005 89
all 27006
imp 27007 89
= 27004 5
imp 27009 89
all 27010
imp 27011 89
imp 108 27012
imp 27008 27013
all 27014
spec 125 24870 3843
spec 27015 6 27016
spec 27003 24896 27017
= 24870 6
imp 24873 27001
spec 110 24870 3843
spec 27020 6 27021
subst 26635 6 4689 24885 26637
subst 24873 4689 6 27023 24871
mp 27019 27022 27024
mp 26992 27018 27025
= 7 24870
imp 27027 89
all 27028
imp 27029 89
= 736 168
imp 27031 89
all 27032
imp 27033 89
imp 186 18107
imp 27034 27035
spec 18112 193 18113
spec 27036 24896 27037
mp 173 27038 3843
= 193 24896
imp 24895 186
spec 110 193 3843
spec 27041 24896 27042
subst 24899 24896 302 24898 24910
subst 24895 302 24896 27044 24912
mp 27040 27043 27045
mp 27030 27039 27046
mp 26988 27026 27047
mp 26975 26984 27048
intro 27049
gen 27050
gen 27051
mp 339 26970 27052
intro 27053
= 3221 419
imp 27055 89
all 27056
imp 27057 89
* 112 64
= 27059 69
spec 27056 64 3843
= 7126 1
* 324 5
= 7145 7734
refl 27063
law 27065
subst 27064 324 17 3843 27066
= 1 7145
spec 15991 1 15992
spec 7115 5 27069
subst 27068 27063 27059 27070 27066
subst 27062 27063 69 27067 27071
mp 27060 27061 27072
intro 27073
mp 27058 3843 27074
intro 27075
gen 27076
mp 327 3843 27077
intro 27078
dne 27079
intro 27080
gen 27081
gen 27082
gen 27083
mp 336 27054 27084
intro 27085
+ 24441 1
= 27087 69
imp 27088 89
all 27089
imp 27090 89
= 302 24441
imp 27092 89
all 27093
imp 27094 89
= 27087 5
imp 27096 89
all 27097
imp 27098 89
imp 27099 315
imp 27095 27100
spec 26733 24441 26734
spec 27101 59 27102
= 51 24441
= 51 1
imp 27105 315
spec 110 51 3843
spec 27106 24441 27107
= 1 24441
refl 24441
law 27110
subst 27109 24441 51 24456 27111
mp 27104 27108 27112
mp 27095 27103 27113
= 27087 148
imp 27115 89
all 27116
imp 27117 89
imp 315 27118
imp 564 27119
= 22079 7112
imp 27121 89
all 27122
imp 27123 89
imp 108 27124
imp 430 27125
all 27126
spec 22094 5 22095
spec 27127 51 27128
spec 27120 1 27129
mp 311 27130 3843
mp 315 27131 3843
mp 27091 27114 27132
intro 27133
intro 27134
gen 27135
gen 27136
mp 323 27086 27137
intro 27138
imp 97 306
spec 175 0 3843
spec 27140 1 27141
mp 97 27142 12334
gen 27143
mp 307 27139 27144
intro 27145
= 51 240
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
imp 238 27151
imp 27152 89
= 51 259
imp 27154 89
all 27155
imp 27156 89
imp 27157 89
imp 257 27158
imp 27159 89
= 51 278
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
imp 276 27165
imp 27166 89
imp 27160 27167
imp 251 27168
all 27169
all 27170
imp 27153 89
imp 27171 27172
imp 27173 89
imp 27174 89
imp 27153 27175
imp 27176 89
imp 27177 89
all 27178
imp 27179 89
spec 299 51 3843
s 24441
= 232 27182
imp 27183 89
all 27184
imp 27185 89
* 1 27182
+ 27187 51
= 51 27188
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
imp 27186 27193
imp 27194 89
* 168 51
s 27196
= 7 27197
imp 27198 89
all 27199
imp 27200 89
* 1 27197
+ 27202 5
= 51 27203
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
imp 27201 27208
imp 27209 89
* 270 51
s 27211
= 269 27212
imp 27213 89
all 27214
imp 27215 89
* 1 27212
+ 27217 267
= 51 27218
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
imp 27216 27223
imp 27224 89
imp 27210 27225
imp 251 27226
all 27227
all 27228
imp 27195 89
imp 27229 27230
imp 27231 89
imp 27232 89
imp 27195 27233
imp 27234 89
spec 27178 51 3843
+ 231 0
= 27237 27182
spec 27184 0 3843
= 27237 1
+ 51 51
= 1 27182
= 27182 1
= 1 27241
= 27241 1
+ 51 0
s 27246
= 27247 193
refl 27247
law 27249
subst 27248 27246 51 13441 27250
addS 51 0
law 27252
subst 27245 27247 231 27251 27253
refl 27241
law 27255
subst 27244 27241 231 27254 27256
= 27182 193
refl 27182
law 27259
subst 27258 24441 51 24456 27260
subst 27243 231 27241 27257 27261
subst 27242 27182 27241 27262 27260
+ 27241 0
add0 27241
law 27265
= 27237 6282
refl 27237
law 27268
subst 27267 231 27241 27257 27269
subst 27240 27264 27241 27266 27270
subst 27240 27241 27182 27263 27271
mp 27238 27239 27272
intro 27273
mp 27186 3843 27274
* 0 27182
+ 27276 51
= 51 27277
spec 27190 0 3843
= 1 27277
= 27277 1
+ 0 51
spec 3 51 3843
= 27277 24896
= 27276 1
* 0 27241
spec 49 27241 3843
= 27276 48
refl 27276
law 27289
subst 27288 27182 27241 27262 27290
subst 27285 27286 0 27287 27291
refl 27277
law 27293
subst 27284 27276 0 27292 27294
subst 27281 27282 51 27283 27295
subst 27280 27277 51 27296 27294
mp 27278 27279 27297
intro 27298
mp 27192 27275 27299
intro 27300
mp 27195 3843 27301
mp 27229 3843 20594
mp 27195 27303 27301
intro 27304
mp 27232 27302 27305
intro 27306
mp 27235 27236 27307
intro 27308
mp 27180 27181 27309
intro 27310
mp 301 27146 27311
intro 27312
imp 117 89
= 221 220
* 112 193
= 220 27316
imp 27317 13011
imp 1770 27318
= 27316 221
imp 27320 6096
imp 5974 27321
all 27322
spec 226 5 3843
spec 27323 17 27324
spec 27319 1 27325
imp 26760 434
spec 206 17 3843
spec 27327 5 27328
mp 27314 27329 3843
mp 446 27326 27330
* 112 6
= 1 27332
refl 220
law 27334
subst 27333 220 221 3843 27335
mp 27315 27331 27336
subst 5494 5 17 27337 5580
mp 37 3843 27338
intro 27339
= 27316 220
imp 27341 13009
imp 132 27342
* 127 193
= 27344 221
= 127 5
imp 27345 27346
imp 4746 27347
all 27348
spec 226 17 3843
spec 27349 5 27350
spec 27343 1 27351
mp 117 27352 3843
mp 222 27353 3843
mp 37 3843 27354
intro 27355
mp 27314 27340 27356
intro 27357
dne 27358
intro 27359
gen 27360
gen 27361
gen 27362
mp 230 27313 27363
intro 27364
= 26061 0
= 127 128
= 1 4705
refl 4703
law 27369
subst 27368 4703 112 4709 27370
subst 27367 0 1 12368 27371
subst 13873 113 17 3843 27372
intro 27373
= 26631 0
= 16237 0
imp 27376 191
spec 218 64 3843
spec 27377 1 27378
+ 7084 5
= 27380 1
= 1 26769
mulS 1 5
law 27383
refl 26061
law 27385
subst 27382 26061 26631 27384 27386
subst 27381 26061 0 3843 27387
mp 27375 27379 27388
mp 191 27374 27389
intro 27390
+ 27332 26061
+ 27332 0
= 27392 27393
+ 1 26769
= 27395 6282
= 26769 0
imp 27396 27397
+ 1 8464
= 27399 13
= 8464 5
imp 27400 27401
all 27402
spec 46 26061 3843
spec 27403 0 27404
spec 27398 27332 27405
* 127 168
+ 27407 26769
= 27408 1
* 113 6
* 3386 168
= 27411 1
* 17 6
* 112 168
= 27414 1
+ 27407 0
= 1 27416
add0 27332
law 27418
refl 27393
law 27420
subst 27417 27393 27332 27419 27421
= 1 27407
refl 27332
law 27424
subst 27423 27332 27413 3843 27425
subst 27415 27332 27393 27422 27426
= 27411 2162
refl 27410
law 27429
subst 27428 113 17 3843 27430
subst 27412 27413 27393 27427 27431
+ 7752 112
+ 64 27433
+ 1 27434
= 1 27411
* 4296 4689
* 8569 4271
= 27438 1
+ 1 64
+ 27440 27433
+ 25119 1
+ 5 16237
= 27442 27443
spec 22 64 8647
spec 27444 27433 27445
* 1 4689
* 112 4689
+ 27447 27448
* 5 4271
* 127 4271
+ 27450 27451
= 27452 1
+ 27440 27448
+ 25119 27451
= 27455 27442
= 27451 1
+ 112 7752
spec 4278 7752 4279
+ 8537 148
* 127 51
+ 27461 146
= 27462 1
+ 112 148
+ 127 146
= 27465 128
refl 27464
law 27467
subst 27466 148 7752 23727 27468
= 27462 25405
spec 53 112 3843
refl 27460
law 27472
subst 27470 8537 112 27471 27473
subst 27463 27464 27458 27469 27474
* 127 302
+ 27461 3221
= 27476 27477
spec 25196 51 25197
spec 27478 5 27479
subst 27457 27460 27458 27475 27480
subst 27457 27458 27433 27459 27481
refl 27454
law 27483
subst 27456 27448 27433 27482 27484
+ 1 27451
= 27452 27486
= 27450 1
+ 52 64
+ 7804 7084
+ 1 7084
= 27490 27491
refl 27489
law 27493
subst 27492 52 1 7808 27494
spec 7814 5 7816
subst 27488 27489 27440 27495 27496
refl 27449
law 27498
subst 27487 27447 27440 27497 27499
subst 27453 27454 27441 27485 27500
spec 8606 4689 8608
subst 27439 27449 27441 27501 27502
subst 27439 27441 27435 27446 27503
* 4296 6
* 8569 168
= 27506 8604
refl 27505
law 27508
subst 27507 6 4689 24885 27509
subst 27428 113 4296 8671 27430
subst 27412 27505 27437 27510 27511
subst 27412 27437 27435 27504 27512
subst 27436 27410 27435 27513 27430
+ 27433 27440
+ 7080 127
+ 27516 25119
= 27517 1
+ 64 112
+ 1 27519
+ 7752 27520
+ 7084 127
+ 5 27522
+ 7080 27523
= 27524 1
+ 7752 27519
+ 1 27526
+ 7080 27522
+ 5 27528
= 27529 8
+ 7080 16237
+ 7084 9287
= 27531 27532
spec 25301 64 25302
spec 27533 112 27534
refl 27527
law 27536
subst 27530 27526 27434 27535 27537
spec 25301 1 25302
spec 24328 27519 27539
subst 27525 27527 27435 27538 27540
+ 112 27440
+ 7752 27542
+ 127 25119
+ 7080 27544
= 27545 9287
= 27544 1
+ 112 64
+ 1 27548
+ 127 7084
+ 5 27550
= 27551 8
spec 4278 64 4279
refl 27549
law 27554
subst 27552 27548 27519 27553 27555
spec 8580 64 22893
subst 27547 27549 27520 27556 27557
refl 27543
law 27559
subst 27546 27542 27520 27558 27560
+ 27516 1
+ 7080 128
= 27562 27563
+ 15504 5
+ 27565 1
= 27566 25297
all 27567
spec 23 7752 3843
spec 27568 112 27569
spec 27564 27440 27570
subst 27518 27543 27521 27561 27571
subst 27518 27521 27435 27541 27572
+ 27433 26061
+ 27516 26769
= 27575 27562
= 26769 1
= 26769 59
subst 27578 6 4689 24885 27386
subst 27577 27447 27440 27497 27579
refl 27574
law 27581
subst 27576 26061 27440 27580 27582
= 27408 27395
= 27407 1
= 27407 3221
subst 27586 6 4689 24885 27425
subst 27585 27448 27433 27482 27587
refl 27392
law 27589
subst 27584 27332 27433 27588 27590
subst 27409 27574 27515 27583 27591
subst 27409 27515 27435 27573 27592
subst 27409 27435 27410 27514 27593
subst 27409 27410 27393 27432 27594
mp 27394 27406 27595
mp 27366 27391 27596
mp 13009 3843 27597
intro 27598
gen 27599
mp 116 3843 27600
intro 27601
dne 27602
intro 27603
intro 27604
gen 27605
gen 27606
gen 27607
mp 227 27365 27608
intro 27609
+ 5 193
= 27611 0
= 193 0
imp 27612 27613
imp 217 27614
all 27615
= 6282 0
imp 27617 890
ind 217
mp 27618 27619 6303
= 9 0
nz 8
law 27622
s 18
= 27624 1
+ 17 6
= 1 27626
addS 5 1
law 27628
refl 27611
law 27630
subst 27627 27611 9 27629 27631
subst 27625 27611 0 3843 27632
mp 27621 27623 27633
intro 27634
dne 27635
intro 27636
intro 27637
gen 27638
mp 27616 27620 27639
gen 27640
mp 219 27610 27641
intro 27642
spec 19529 1 19530
mp 108 27644 3843
mp 187 27645 3843
mp 186 18914 27646
mp 204 27647 3843
mp 13565 18910 27648
intro 27649
dne 27650
intro 27651
intro 27652
gen 27653
gen 27654
mp 215 27643 27655
intro 27656
spec 1763 1 3843
= 13027 1
= 1 133
refl 135
law 27661
subst 27660 135 17 3843 27662
subst 9380 17 135 27663 9445
= 13027 128
+ 112 193
+ 127 6
= 1 27667
= 27667 1
+ 112 302
+ 127 4689
= 27671 1
+ 51 113
+ 51 3386
= 27674 302
refl 27673
law 27676
subst 27675 113 4296 8671 27677
spec 4286 1 4292
subst 27672 27673 8567 27678 27679
= 27667 128
refl 27666
law 27682
subst 27681 193 302 24912 27683
subst 27669 27670 8567 27680 27684
subst 27668 27666 8567 27685 27683
+ 4273 1
+ 4684 5
= 27688 1
spec 4688 1 4695
subst 27689 27673 8567 27678 27690
= 13027 13
refl 736
law 27693
subst 27692 369 4273 4719 27694
subst 27659 27687 8567 27691 27695
subst 27659 8567 27666 27686 27696
subst 27665 193 5 25615 27697
subst 27659 135 17 27664 27698
mp 1728 27658 27699
intro 27700
mp 1765 3843 27701
intro 27702
gen 27703
mp 196 12381 27704
intro 27705
dne 27706
mp 1731 3843 27707
intro 27708
= 112 113
= 1 4703
refl 11944
law 27712
subst 27711 11944 17 11948 27713
subst 27710 0 1 12368 27714
subst 5805 25 5 3843 27715
mp 37 3843 27716
intro 27717
dne 27718
mp 1731 3843 27719
intro 27720
mp 192 27709 27721
intro 27722
dne 27723
mp 1731 3843 27724
intro 27725
gen 27726
mp 107 3843 27727
intro 27728
dne 27729
intro 27730
intro 27731
gen 27732
gen 27733
mp 211 27657 27734
intro 27735
imp 1314 12905
all 27737
imp 206 27738
all 27739
imp 97 89
imp 27741 12303
all 27742
ind 206
mp 97 3843 12334
intro 27745
dne 27746
intro 27747
gen 27748
mp 27743 27744 27749
spec 175 1 3843
spec 174 17 27751
spec 27327 1 3843
= 633 6
imp 27754 89
all 27755
imp 27756 89
imp 706 27757
spec 175 17 3843
spec 27758 1 27759
mp 121 27760 3843
subst 13017 193 5 25615 27761
mp 1731 3843 27762
intro 27763
mp 358 27753 27764
mp 350 27752 27765
subst 26756 193 5 25615 27766
mp 12191 3843 27767
intro 27768
gen 27769
mp 196 12381 27770
intro 27771
dne 27772
mp 12905 3843 27773
intro 27774
spec 97 6 3843
subst 12971 0 1 12368 27776
mp 12905 3843 27777
intro 27778
mp 192 27775 27779
intro 27780
dne 27781
intro 27782
gen 27783
intro 27784
gen 27785
mp 27740 27750 27786
mp 207 27736 27787
intro 27788
imp 27613 89
= 6 193
imp 27791 89
all 27792
imp 27793 89
imp 27790 27794
imp 198 27795
all 27796
imp 890 89
= 0 193
imp 27799 89
all 27800
imp 27801 89
imp 27798 27802
ind 198
mp 890 3843 6302
intro 27805
dne 27806
intro 27807
mp 27803 27804 27808
= 193 193
spec 27792 1 3843
refl 193
law 27812
mp 27810 27811 27813
intro 27814
intro 27815
intro 27816
gen 27817
mp 27797 27809 27818
mp 199 27789 27819
intro 27820
spec 110 1 3843
spec 109 5 27822
subst 5494 5 1 3843 5580
mp 5583 27823 27824
mp 204 18915 27825
mp 13565 18910 27826
intro 27827
intro 27828
gen 27829
gen 27830
mp 190 27821 27831
intro 27832
nz 1
law 27834
= 27611 6290
+ 1 6
= 27837 6282
= 6 0
imp 27838 27839
+ 1 168
= 27841 13
= 168 5
imp 27842 27843
all 27844
spec 46 193 3843
spec 27845 0 27846
spec 27840 5 27847
= 27626 1
= 1 11944
refl 6290
law 27851
subst 27850 6290 5 13829 27852
subst 24854 5 6290 27853 3843
+ 17 4689
= 27855 1
+ 17 302
= 27857 24863
spec 22735 51 22736
spec 27858 1 27859
subst 27856 4691 24851 24861 27860
= 27626 25
subst 27862 193 302 24912 27631
subst 27849 8634 24851 27861 27863
subst 27849 24851 7 24890 27864
subst 27849 7 6290 27854 27865
mp 27836 27848 27866
mp 27613 27835 27867
mp 89 3843 27868
intro 27869
gen 27870
mp 179 3843 27871
intro 27872
dne 27873
intro 27874
gen 27875
mp 182 27833 27876
intro 27877
spec 27032 1 3843
+ 369 5
= 27880 193
subst 6103 25 5 3843 6115
subst 5494 5 25 27882 5580
= 27880 1
+ 51 42
s 25
s 135
= 1 27887
= 27887 1
+ 42 51
+ 5 112
+ 27891 51
= 27892 1
+ 1 4271
spec 8635 17 8637
+ 1 3856
+ 5 3849
= 27897 8
refl 27896
law 27899
subst 27898 3856 4271 4299 27900
+ 27891 1
= 27902 22733
spec 22 17 8647
spec 27903 51 27904
subst 27893 27896 27894 27901 27905
subst 27893 27894 27885 27895 27906
s 42
= 1 27892
+ 42 0
s 27910
+ 27891 0
s 27912
= 27913 193
add0 42
law 27915
refl 27911
law 27917
subst 27914 27910 42 27916 27918
addS 42 0
law 27920
subst 27893 27911 27908 27919 27921
refl 27890
law 27923
subst 27909 27890 27908 27922 27924
= 27887 193
spec 4297 1 4298
refl 27886
law 27928
subst 27926 25 42 27927 27929
subst 27889 27908 27890 27925 27930
subst 27889 27890 27885 27907 27931
subst 27888 27886 27885 27932 27929
+ 4273 5
= 27934 1
+ 51 135
= 27936 302
refl 24863
law 27938
subst 27937 25 42 27927 27939
= 27687 27673
spec 4693 17 4694
spec 27941 1 27942
subst 27935 24863 27885 27940 27943
= 27880 13
refl 169
law 27946
subst 27945 168 4271 11958 27947
subst 27884 24862 27885 27944 27948
subst 27884 27885 27886 27933 27949
subst 27881 25 5 27883 27950
mp 170 27879 27951
intro 27952
mp 27034 3843 27953
intro 27954
gen 27955
mp 107 3843 27956
intro 27957
dne 27958
intro 27959
gen 27960
gen 27961
mp 176 27878 27962
intro 27963
spec 130 1 3843
+ 113 5
= 27966 18
= 15073 113
= 3386 112
imp 27968 27969
= 20068 8
= 20067 5
imp 27971 27972
all 27973
spec 40 113 3843
spec 27974 17 27975
spec 27970 5 27976
+ 3386 17
= 27978 1
+ 1 27891
+ 133 5
= 1 27981
= 27981 1
+ 17 127
+ 27984 5
= 27985 1
+ 5 4296
spec 32 112 22751
+ 17 3386
= 27989 25
refl 22733
law 27991
subst 27990 113 4296 8671 27992
+ 27984 1
+ 17 128
= 27994 27995
spec 9292 112 9293
spec 27996 1 27997
subst 27986 22733 27987 27993 27998
subst 27986 27987 27980 27988 27999
= 27981 13
spec 4278 5 4279
refl 159
law 28003
subst 28001 135 27891 28002 28004
subst 27983 27902 27980 28000 28005
subst 27982 159 27980 28006 28004
+ 4296 5
+ 8569 17
= 28009 1
+ 1 135
+ 5 133
= 28012 8
refl 28011
law 28014
subst 28013 135 27891 28002 28015
spec 8646 5 8648
subst 28010 28011 27980 28016 28017
= 27978 42
refl 27966
law 28020
subst 28019 113 4296 8671 28021
subst 27979 28008 27980 28018 28022
subst 27979 27980 159 28007 28023
subst 27979 159 18 3843 28024
mp 27967 27977 28025
mp 114 27965 28026
intro 28027
mp 132 3843 28028
intro 28029
gen 28030
mp 162 3843 28031
intro 28032
dne 28033
intro 28034
gen 28035
gen 28036
gen 28037
mp 167 27964 28038
intro 28039
+ 7130 1
= 28041 146
imp 28042 89
all 28043
imp 28044 89
+ 15996 1
= 28046 7130
imp 28047 89
all 28048
imp 28049 89
+ 7752 3221
+ 7130 28051
= 28052 146
spec 28048 28051 3843
+ 7080 64
+ 15996 28055
= 28056 7101
= 1 4225
refl 546
law 28059
subst 28058 546 127 3843 28060
subst 8493 127 546 28061 8519
* 4225 5
+ 7080 28063
+ 15996 28064
* 4225 1
= 28065 28066
subst 8494 113 17 3843 8516
subst 9380 17 113 28068 9445
= 28065 1
+ 7752 15504
+ 7099 28071
+ 64 28072
* 546 113
* 4225 3386
= 1 28075
= 28075 1
+ 5 435
* 28078 4296
+ 17 583
* 28080 8569
= 28081 1
+ 64 7752
+ 7099 15504
+ 28083 28084
+ 7084 7080
+ 11635 15520
+ 28086 28087
= 28088 1
+ 7752 28084
+ 64 28090
+ 7080 28087
+ 7084 28092
= 28093 16237
+ 7080 22407
+ 11635 9287
= 28095 28096
spec 25301 7099 25302
spec 28097 15504 28098
refl 28091
law 28100
subst 28094 28090 28072 28099 28101
+ 28086 1
= 28103 27532
spec 17116 7752 17117
spec 28104 28084 28105
subst 28089 28091 28073 28102 28106
* 5 4296
* 435 4296
+ 28108 28109
* 17 8569
* 583 8569
+ 28111 28112
= 28113 1
+ 28083 28109
+ 28086 28112
= 28116 28103
= 28112 1
+ 6517 7130
+ 7157 15996
= 28120 1
+ 7099 7130
+ 11635 15996
= 28123 22407
refl 28122
law 28125
subst 28124 7130 15504 15999 28126
+ 1 15996
= 28120 28128
refl 28119
law 28130
subst 28129 6517 7099 16043 28131
subst 28121 28122 28084 28127 28132
* 583 8
+ 7157 7842
= 28134 28135
spec 9861 1 9862
spec 28136 112 28137
subst 28118 28119 28084 28133 28138
refl 28115
law 28140
subst 28117 28109 28084 28139 28141
+ 1 28112
= 28113 28143
= 28111 1
+ 59 7752
+ 69 7080
= 28147 9312
refl 28146
law 28149
subst 28148 59 64 16247 28150
spec 72 112 16646
subst 28145 28146 28083 28151 28152
refl 28110
law 28154
subst 28144 28108 28083 28153 28155
subst 28114 28115 28085 28142 28156
* 28080 1
+ 70 7842
= 28158 28159
spec 9336 435 9337
spec 28160 4296 28161
subst 28082 28110 28085 28157 28162
subst 28082 28085 28073 28107 28163
* 28078 113
* 28080 3386
= 28166 28158
refl 28165
law 28168
subst 28167 113 4296 8671 28169
* 1 3386
= 28075 28171
spec 14847 5 14848
refl 28074
law 28174
subst 28172 546 28078 28173 28175
subst 28077 28165 28079 28170 28176
subst 28077 28079 28073 28164 28177
subst 28076 28074 28073 28178 28175
+ 7099 7752
+ 64 28180
+ 15504 28181
+ 11635 7080
+ 7084 28183
+ 15520 28184
= 28185 1
+ 15504 28180
+ 64 28187
+ 15520 28183
+ 7084 28189
= 28190 16237
= 28189 1
+ 15504 7752
+ 7099 28193
+ 15520 7080
+ 11635 28195
= 28196 22407
+ 15520 1
+ 1 15520
= 28198 28199
spec 15 15504 3843
spec 28200 7752 28201
refl 28194
law 28203
subst 28197 28193 28071 28202 28204
+ 15520 22407
+ 11635 28198
= 28206 28207
+ 9633 8
+ 9633 1
+ 5 28210
= 28209 28211
all 28212
spec 34 15504 3843
spec 28213 7099 28214
spec 28208 7752 28215
subst 28192 28194 28072 28205 28216
refl 28188
law 28218
subst 28191 28187 28072 28217 28219
+ 15520 16237
+ 7084 28198
= 28221 28222
spec 28213 64 28214
spec 28223 28180 28224
subst 28186 28188 28073 28220 28225
* 546 1
+ 7752 28227
+ 15504 28228
+ 15520 28064
= 28230 28198
= 28064 1
+ 64 7099
+ 7752 28233
+ 7084 11635
+ 7080 28235
= 28236 1
+ 7752 7099
+ 64 28238
+ 7080 11635
+ 7084 28240
= 28241 16237
spec 25141 7099 25142
refl 28239
law 28244
subst 28242 28238 28180 28243 28245
spec 27533 7099 27534
subst 28237 28239 28181 28246 28247
= 28064 9287
= 28063 1
* 28078 1
* 28080 5
= 28252 1
+ 59 6517
+ 69 7157
= 28255 1
+ 64 6517
+ 7084 7157
= 28258 16237
refl 28257
law 28260
subst 28259 6517 7099 16043 28261
= 28255 16660
refl 28254
law 28264
subst 28263 59 64 16247 28265
subst 28256 28257 28233 28262 28266
spec 28160 1 28161
subst 28253 28254 28233 28267 28268
= 28063 64
refl 28227
law 28271
subst 28270 546 28078 28173 28272
subst 28250 28251 28233 28269 28273
refl 28228
law 28275
subst 28249 28227 28233 28274 28276
subst 28232 28234 28181 28248 28277
refl 28229
law 28279
subst 28231 28228 28181 28278 28280
+ 1 28064
= 28065 28282
+ 7130 28228
refl 28284
law 28285
subst 28283 7130 15504 15999 28286
subst 28070 28229 28182 28281 28287
subst 28070 28182 28073 28226 28288
subst 28070 28073 28074 28179 28289
subst 28067 113 17 28069 28290
subst 28057 546 127 28062 28291
mp 28053 28054 28292
intro 28293
mp 28050 3843 28294
intro 28295
gen 28296
mp 116 3843 28297
intro 28298
dne 28299
mp 28045 3843 28300
intro 28301
gen 28302
mp 131 3843 28303
intro 28304
dne 28305
intro 28306
intro 28307
gen 28308
gen 28309
gen 28310
gen 28311
mp 158 28040 28312
intro 28313
+ 1033 1
= 28315 133
imp 28316 89
all 28317
imp 28318 89
+ 7181 1
= 28320 1033
imp 28321 89
all 28322
imp 28323 89
+ 1033 8
= 28325 133
spec 28322 8 3843
+ 7181 18
= 28328 4296
+ 4225 1
= 28328 28330
= 28328 1
+ 112 435
+ 5 28333
+ 1 28334
+ 546 113
+ 4225 3386
= 1 28337
= 28337 1
+ 28078 4296
+ 28080 8569
= 28341 1
+ 1 28333
+ 5 28343
spec 32 28333 22751
+ 435 4296
+ 5 28346
+ 583 8569
+ 17 28348
= 28349 25
= 28348 1
+ 1 1033
+ 5 7181
= 28353 8
spec 14847 112 14848
refl 28352
law 28356
subst 28354 1033 28333 28355 28357
spec 14743 1 14744
spec 10838 112 28359
subst 28351 28352 28343 28358 28360
refl 28347
law 28362
subst 28350 28346 28343 28361 28363
+ 28080 1
+ 17 1104
= 28365 28366
spec 9292 435 9293
spec 28367 4296 28368
subst 28342 28347 28344 28364 28369
subst 28342 28344 28335 28345 28370
+ 28078 113
+ 28080 3386
= 28373 28365
refl 28372
law 28375
subst 28374 113 4296 8671 28376
+ 1 3386
= 28337 28378
refl 28336
law 28380
subst 28379 546 28078 28173 28381
subst 28339 28372 28340 28377 28382
subst 28339 28340 28335 28371 28383
subst 28338 28336 28335 28384 28381
+ 28333 13
+ 127 583
+ 28387 9279
= 28388 1
+ 1 28078
+ 112 28390
+ 5 28080
+ 127 28392
= 28393 1
+ 112 28078
+ 1 28395
+ 127 28080
+ 5 28397
= 28398 8
+ 127 25
= 28400 27995
spec 4290 5 4291
spec 28401 435 28402
refl 28396
law 28404
subst 28399 28395 28334 28403 28405
spec 8580 28078 22893
subst 28394 28396 28335 28406 28407
+ 435 13
+ 112 28409
+ 583 9279
+ 127 28411
= 28412 128
= 28411 1
+ 1 546
+ 5 4225
= 28416 8
refl 28415
law 28418
subst 28417 546 28078 28173 28419
spec 10838 5 28359
subst 28414 28415 28390 28420 28421
refl 28410
law 28423
subst 28413 28409 28390 28422 28424
+ 28387 1
+ 127 1104
= 28426 28427
+ 546 1
= 28429 4287
all 28430
spec 23 112 3843
spec 28431 435 28432
spec 28428 13 28433
subst 28389 28410 28391 28425 28434
subst 28389 28391 28335 28408 28435
+ 28333 8
+ 28387 18
= 28438 28426
refl 28437
law 28440
subst 28439 8 13 22693 28441
+ 1 18
= 28328 28443
refl 28325
law 28445
subst 28444 1033 28333 28355 28446
subst 28332 28437 28386 28442 28447
subst 28332 28386 28335 28436 28448
subst 28332 28335 28336 28385 28449
subst 28331 113 17 28069 28450
subst 28329 546 127 28062 28451
mp 28326 28327 28452
intro 28453
mp 28324 3843 28454
intro 28455
gen 28456
mp 116 3843 28457
intro 28458
dne 28459
mp 28319 3843 28460
intro 28461
gen 28462
mp 131 3843 28463
intro 28464
dne 28465
intro 28466
intro 28467
gen 28468
gen 28469
gen 28470
gen 28471
mp 145 28314 28472
intro 28473
= 8578 17
spec 2814 8 3843
+ 435 18
= 28477 1
= 28477 13
= 1 20067
subst 28480 3386 112 3843 20188
subst 6521 112 3386 28481 7076
+ 1 8569
+ 20067 5
= 1 28484
= 28484 1
+ 20352 5
= 28487 1
+ 5 4277
spec 32 127 22751
+ 17 546
= 28491 25
spec 17096 1 17097
refl 8579
law 28494
subst 28492 128 4277 28493 28495
+ 20352 1
+ 17 2228
= 28497 28498
spec 9292 127 9293
spec 28499 1 28500
subst 28488 8579 28489 28496 28501
subst 28488 28489 28483 28490 28502
= 28484 13
spec 17096 5 17097
refl 15073
law 28506
subst 28504 3386 8569 28505 28507
subst 28486 8645 28483 28503 28508
subst 28485 15073 28483 28509 28507
+ 127 13
+ 435 9279
= 28512 1
+ 5 20067
= 28514 8
refl 28378
law 28516
subst 28515 3386 8569 28505 28517
spec 10839 1 10840
spec 4289 5 28519
subst 28513 28378 28483 28518 28520
= 28477 2228
refl 8578
law 28523
subst 28522 8 13 22693 28524
subst 28478 28511 28483 28521 28525
subst 28478 28483 15073 28510 28526
subst 28479 3386 112 28482 28527
subst 28478 113 17 28069 28528
mp 28475 28476 28529
intro 28530
mp 2816 3843 28531
intro 28532
gen 28533
mp 116 3843 28534
intro 28535
dne 28536
mp 5974 3843 28537
intro 28538
gen 28539
mp 116 3843 28540
intro 28541
dne 28542
intro 28543
intro 28544
gen 28545
gen 28546
gen 28547
mp 126 28474 28548
intro 28549
spec 106 0 3843
= 11944 1
subst 28552 5 1 3843 13829
mp 6291 28551 28553
intro 28554
intro 28555
gen 28556
gen 28557
mp 111 28550 28558
intro 28559
= 24896 193
spec 100 51 3843
= 1 6
subst 28563 193 302 24912 27813
subst 24900 302 193 28564 24898
mp 28561 28562 28565
intro 28566
gen 28567
mp 103 28560 28568
intro 28569
spec 95 1 3843
spec 3 1 3843
mp 3 28571 28572
intro 28573
gen 28574
mp 98 28570 28575
intro 28576
= 6282 1
spec 90 0 3843
mp 28578 28579 6297
intro 28580
gen 28581
mp 93 28577 28582
intro 28583
* 69 193
* 17 221
= 28585 28586
imp 84 28587
all 28588
* 5 11967
= 1000 28590
ind 84
* 69 0
= 28593 1
* 5 0
* 17 0
= 28596 70
= 1 28595
mul0 1
law 28599
refl 11967
law 28601
subst 28598 11967 0 28600 28602
refl 28595
law 28604
subst 28597 0 11967 28603 28605
= 1 28596
mul0 5
law 28608
subst 28607 28595 0 28609 28605
subst 9559 28595 28590 28606 28610
mul0 59
law 28612
subst 28594 0 28590 28611 28613
mp 28591 28592 28614
* 419 6
= 28616 1
+ 82 69
* 419 5
+ 28619 419
= 28620 1
+ 83 69
+ 25538 419
= 28623 1
+ 59 5
* 17 28625
+ 69 17
* 112 28627
= 28628 324
= 1 27413
mulS 5 1
law 28631
refl 221
law 28633
subst 28630 221 28625 28632 28634
refl 28626
law 28636
subst 28629 28625 221 28635 28637
= 1 28628
+ 69 1
* 112 28640
+ 25538 324
= 28641 28642
spec 7793 59 7794
spec 28643 5 28644
subst 28639 28626 28622 28645 28637
subst 28624 28626 28586 28638 28646
= 28620 24665
refl 28618
law 28649
subst 28648 82 83 3843 28650
subst 28621 28622 28586 28647 28651
mulS 69 1
law 28653
subst 28617 28618 28586 28652 28654
intro 28655
gen 28656
mp 28589 28615 28657
gen 28658
gen 28659
mp 87 28584 28660
intro 28661
* 2410 5
= 28663 1
* 1 18
* 5 2410
= 28666 1
+ 7734 64
+ 7752 7084
= 28669 1
+ 70 64
+ 148 7084
= 28672 8470
spec 66 1 3843
spec 65 5 28674
refl 28671
law 28676
subst 28673 64 59 28675 28677
= 28669 27491
spec 65 17 28674
refl 28668
law 28681
subst 28679 7734 70 28680 28682
subst 28670 28671 77 28678 28683
* 5 113
+ 7752 59
= 28685 28686
spec 73 17 7815
spec 28687 5 28688
subst 28667 28668 77 28684 28689
* 2410 1
* 1 2410
= 28691 28692
spec 66 18 3843
spec 28693 1 28694
subst 28664 28665 77 28690 28695
gen 28696
gen 28697
gen 28698
mp 81 28662 28699
intro 28700
* 17 27611
+ 69 220
= 28702 28703
imp 72 28704
all 28705
* 5 6282
+ 59 28595
= 28707 28708
ind 72
* 17 6290
= 28711 1
= 69 1
+ 59 0
+ 69 0
= 28715 28640
refl 28714
law 28717
subst 28716 0 28595 28610 28718
= 1 28715
add0 59
law 28721
subst 28720 28714 59 28722 28718
subst 28713 28714 28708 28719 28723
= 28711 70
refl 28707
law 28726
subst 28725 6282 1 6297 28727
subst 28712 59 28708 28724 28728
mp 28709 28710 28729
* 112 27626
= 28731 1
* 17 9
* 112 27624
= 28734 1
+ 68 17
* 112 18
+ 28737 112
= 28738 1
+ 71 17
+ 419 148
+ 28741 112
= 28742 1
+ 70 17
+ 69 28744
+ 148 112
+ 419 28746
+ 419 1
= 28747 28748
mulS 17 1
law 28750
subst 27333 220 28744 28751 27335
refl 28745
law 28753
subst 28749 28744 220 28752 28754
+ 28741 1
+ 419 8470
= 28756 28757
+ 5492 5
+ 28759 1
+ 5492 8
= 28760 28761
all 28762
spec 23 69 3843
spec 28763 70 28764
spec 28758 17 28765
subst 28743 28745 28703 28755 28766
= 28738 4296
refl 28736
law 28769
subst 28768 68 71 3843 28770
subst 28739 28740 28703 28767 28771
mulS 17 8
law 28773
subst 28735 28736 28703 28772 28774
= 28731 324
refl 28702
law 28777
subst 28776 27611 9 27629 28778
subst 28732 28733 28703 28775 28779
intro 28780
gen 28781
mp 28706 28730 28782
gen 28783
gen 28784
mp 75 28701 28785
intro 28786
= 221 26397
imp 65 28788
all 28789
= 11967 48
ind 65
= 28595 1
subst 28793 0 48 9481 28600
mp 28791 28792 28794
= 27413 1
= 28627 1
+ 64 5
= 1 19545
spec 62 1 3843
spec 61 5 28800
refl 26397
law 28802
subst 28799 26397 28798 28801 28803
= 28627 42
refl 28625
law 28806
subst 28805 59 64 3843 28807
subst 28797 28798 26397 28804 28808
subst 28796 28625 26397 28809 28632
intro 28810
gen 28811
mp 28790 28795 28812
gen 28813
mp 67 28787 28814
intro 28815
* 6 193
+ 221 193
= 28817 28818
imp 61 28819
all 28820
+ 11967 0
= 26520 28822
ind 61
= 26524 1
+ 28595 0
= 1 28826
add0 11967
law 28828
refl 28822
law 28830
subst 28827 28822 11967 28829 28831
subst 9559 11967 28822 28832 28603
subst 28825 0 28822 28833 26528
mp 28823 28824 28834
* 168 6
= 28836 1
+ 267 168
= 28838 1
+ 60 6
+ 69 5
+ 28841 168
= 28842 1
+ 60 5
s 28844
+ 28841 17
s 28846
= 28847 1
+ 28625 1
s 28849
+ 28627 5
s 28851
= 28852 1
+ 28625 193
+ 28627 6
= 28855 27837
refl 28854
law 28857
subst 28856 28625 221 28635 28858
= 1 28855
addS 28625 1
law 28861
subst 28860 28854 28850 28862 28858
subst 28853 28854 28818 28859 28863
= 28847 193
+ 28841 1
+ 28640 5
= 28866 28867
+ 516 1
+ 28748 5
= 28869 28870
all 28871
spec 29 59 3843
spec 28872 1 28873
spec 28868 5 28874
refl 28845
law 28876
subst 28865 28844 28849 28875 28877
subst 28848 28850 28818 28864 28878
addS 60 5
law 28880
subst 28843 28845 28818 28879 28881
= 28838 27841
subst 28883 58 60 3843 26644
subst 28839 28840 28818 28882 28884
mulS 6 1
law 28886
subst 28837 26642 28818 28885 28887
intro 28888
gen 28889
mp 28821 28835 28890
gen 28891
mp 63 28816 28892
intro 28893
* 51 193
= 28895 193
imp 56 28896
all 28897
* 51 0
= 28899 0
ind 56
mul0 51
law 28902
mp 28900 28901 28903
* 51 6
= 28905 1
+ 55 51
+ 233 51
= 28908 1
+ 55 0
s 28910
+ 233 0
s 28912
= 28913 1
s 55
= 234 193
refl 28915
law 28917
subst 28916 55 1 3843 28918
= 28913 193
add0 55
law 28921
refl 28911
law 28923
subst 28920 28910 55 28922 28924
subst 28914 28915 193 28919 28925
addS 55 0
law 28927
subst 28909 28911 193 28926 28928
mulS 51 1
law 28930
subst 28906 28907 193 28929 28931
intro 28932
gen 28933
mp 28898 28904 28934
mp 57 28894 28935
intro 28936
= 7804 1
+ 11967 1
+ 28595 5
= 28940 1
= 28940 13
refl 28939
law 28943
subst 28942 11967 0 28600 28944
subst 28941 2 1 28572 28945
mulS 1 0
law 28947
subst 28938 28939 1 28946 28948
gen 28949
mp 54 28937 28950
intro 28951
* 0 193
= 28953 0
imp 49 28954
all 28955
* 0 0
= 28957 0
ind 49
mul0 0
law 28960
mp 28958 28959 28961
* 0 6
= 28963 1
+ 48 0
+ 9447 0
= 28966 1
add0 48
law 28968
subst 28967 48 0 3843 28969
mulS 0 1
law 28971
subst 28964 28965 0 28970 28972
intro 28973
gen 28974
mp 28956 28962 28975
mp 50 28952 28976
intro 28977
= 113 25
imp 28979 13009
= 128 8
imp 28981 27346
all 28982
spec 40 17 3843
spec 28983 5 28984
spec 28980 1 28985
= 27891 1
spec 14 5 24897
subst 28987 13 8 28988 3843
subst 4763 42 8 28989 27927
mp 36 28986 28990
intro 28991
gen 28992
gen 28993
gen 28994
mp 47 28978 28995
intro 28996
+ 17 193
= 28998 27611
imp 28999 37
imp 38 29000
all 29001
= 6290 6282
imp 29003 104
ind 38
subst 28552 6282 1 6297 3843
subst 5544 6290 1 29006 27853
intro 29007
mp 29004 29005 29008
= 27886 9
inj 25 8
law 29011
+ 112 6
= 29013 1
subst 29014 27611 9 27629 3843
= 1 29013
addS 17 1
law 29017
refl 28998
law 29019
subst 29016 28998 27886 29018 29020
subst 27889 28998 9 29015 29021
mp 29010 29012 29022
mp 36 3843 29023
intro 29024
intro 29025
gen 29026
mp 29002 29009 29027
gen 29028
gen 29029
mp 41 28997 29030
intro 29031
+ 112 18
= 29033 1
+ 2410 5
= 29035 1
+ 9279 1
+ 2949 1
= 29038 23139
spec 9292 17 9293
spec 29039 1 29040
= 29035 13
refl 19
law 29043
subst 29042 18 9279 9349 29044
subst 29036 29037 31 29041 29045
= 1 29035
= 6162 23138
spec 15075 5 15076
spec 29048 1 29049
subst 29047 19 20 29050 29044
subst 29034 19 31 29046 29051
gen 29052
gen 29053
gen 29054
mp 35 29032 29055
intro 29056
+ 17 13
+ 135 17
= 1 29059
spec 15075 1 15076
spec 9291 5 29061
refl 26
law 29063
subst 29060 26 29058 29062 29064
= 29033 113
refl 20
law 29067
subst 29066 8 13 22693 29068
subst 29034 29058 26 29065 29069
subst 29036 20 26 29070 29050
gen 29071
gen 29072
gen 29073
mp 30 29057 29074
intro 29075
+ 18 193
+ 17 27611
= 29077 29078
imp 21 29079
all 29080
+ 8 0
+ 5 6282
= 29082 29083
ind 21
+ 18 0
= 29086 1
= 1 6290
refl 6282
law 29089
subst 29088 6282 1 6297 29090
subst 6094 1 6282 29091 13445
add0 8
law 29093
subst 29087 8 29083 29092 29094
mp 29084 29085 29095
+ 2410 6
= 29097 1
s 19
s 29035
= 29100 1
s 20
s 29033
= 29103 1
+ 17 9
+ 112 27624
= 29106 113
refl 29105
law 29108
subst 29107 9 27611 27632 29109
= 1 29106
addS 17 8
law 29112
subst 29111 29105 29102 29113 29109
subst 29104 29105 29078 29110 29114
= 29100 193
refl 29099
law 29117
subst 29116 19 20 3843 29118
subst 29101 29102 29078 29115 29119
addS 18 1
law 29121
subst 29098 29099 29078 29120 29122
intro 29123
gen 29124
mp 29081 29096 29125
gen 29126
gen 29127
mp 24 29076 29128
intro 29129
= 27611 24846
imp 14 29131
all 29132
= 6282 2
ind 14
= 1 18540
refl 2
law 29137
subst 29136 2 1 28572 29138
subst 6291 1 2 29139 6297
mp 29134 29135 29140
s 13
= 1 24849
spec 11 1 3843
spec 10 5 29144
subst 29143 24846 29142 29145 24914
= 27624 193
refl 9
law 29148
subst 29147 8 13 3843 29149
subst 27625 29142 24846 29146 29150
subst 27849 9 24846 29151 27629
intro 29152
gen 29153
mp 29133 29141 29154
gen 29155
mp 16 29130 29156
intro 29157
+ 6 193
s 27611
= 29159 29160
imp 10 29161
all 29162
+ 193 0
= 29164 24901
ind 10
+ 6 0
= 29167 1
subst 27791 1 6282 29091 27813
add0 193
law 29170
subst 29168 193 24901 29169 29171
mp 29165 29166 29172
+ 168 6
= 29174 1
s 7
s 24852
= 29177 1
s 9
s 27624
= 29180 193
refl 29179
law 29182
subst 29181 9 27611 27632 29183
= 29177 193
refl 29176
law 29186
subst 29185 7 9 3843 29187
subst 29178 29179 29160 29184 29188
addS 6 1
law 29190
subst 29175 29176 29160 29189 29191
intro 29192
gen 29193
mp 29163 29173 29194
gen 29195
mp 12 29158 29196
intro 29197
+ 0 193
= 29199 193
imp 3 29200
all 29201
+ 0 0
= 29203 0
ind 3
mp 29204 29205 13508
+ 0 6
= 29207 1
s 2
s 18540
= 29210 193
refl 29209
law 29212
subst 29211 2 1 3843 29213
addS 0 1
law 29215
subst 29208 29209 193 29214 29216
intro 29217
gen 29218
mp 29202 29206 29219
mp 4 29198 29220"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (n1 + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + (n1 + (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((n0 + (n1 + (Nat.succ 0))) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n1 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ 0)) + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((Nat.succ n0) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((Nat.succ n0) + n1))) → ((((∀ n7 : Nat, (((((Nat.succ n0) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n0 * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n1 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (n1 + (Nat.succ 0))))) → (((Nat.succ 0) + n6) = (n0 + (n1 + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((n0 + (n1 + (Nat.succ 0))) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n1 + (Nat.succ 0)))) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ 0)) + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((Nat.succ n0) + n1))) → (((Nat.succ 0) + n6) = ((Nat.succ n0) + n1))) ∧ ((∃ n7 : Nat, ((((Nat.succ n0) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = (n0 * n3)))))))) :=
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
