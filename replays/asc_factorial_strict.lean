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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
v n1
* 1 17
s 18
= 11 19
imp 20 6
all 21
imp 22 6
v n2
* 2 19
+ 25 1
= 24 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 23 31
imp 32 6
s 24
+ 34 2
v n7
= 35 36
imp 37 6
all 38
imp 39 6
s 17
+ 41 2
* 34 12
s 43
= 42 44
imp 45 6
all 46
imp 47 6
* 2 44
+ 49 17
= 4 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n8
* 17 58
s 59
+ 60 2
s 34
* 62 12
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 59
= 4 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 40 78
all 79
all 80
s 4
+ 82 2
v n5
s 84
* 85 17
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 2 87
+ 92 4
= 24 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 33 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
v n9
= 35 113
imp 114 6
all 115
imp 116 6
* 34 17
s 118
+ 119 2
= 120 64
imp 121 6
all 122
imp 123 6
+ 69 118
= 4 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 131 6
imp 57 132
imp 117 133
all 134
all 135
s 36
* 137 17
s 138
= 83 139
imp 140 6
all 141
imp 142 6
* 2 139
+ 144 4
= 24 145
imp 146 6
all 147
imp 148 6
imp 149 6
imp 143 150
imp 151 6
imp 152 6
imp 136 153
imp 154 6
imp 155 6
imp 33 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
all 162
imp 163 6
v n6
+ 36 165
= 3 166
imp 167 6
all 168
imp 169 6
+ 165 84
= 3 171
imp 170 172
+ 166 2
= 174 1
imp 175 6
all 176
imp 177 6
= 2 0
imp 178 179
imp 180 6
imp 173 181
imp 182 6
= 42 165
imp 184 6
all 185
imp 186 6
= 17 0
imp 187 188
+ 165 2
= 190 17
imp 191 6
all 192
imp 193 6
+ 113 12
= 195 4
+ 85 2
= 197 139
imp 198 6
all 199
imp 200 6
+ 144 84
= 24 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 201 207
imp 208 6
imp 209 6
imp 136 210
imp 211 6
imp 212 6
imp 33 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
v n14
= 35 222
imp 223 6
all 224
imp 225 6
imp 226 133
all 227
all 228
v n12
s 230
* 231 17
s 232
= 83 233
imp 234 6
all 235
imp 236 6
* 2 233
+ 238 4
= 24 239
imp 240 6
all 241
imp 242 6
imp 243 6
imp 237 244
imp 245 6
imp 246 6
imp 229 247
imp 248 6
imp 249 6
imp 33 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
= 35 58
imp 259 6
all 260
imp 261 6
imp 262 133
all 263
all 264
s 12
+ 266 2
s 165
* 268 17
s 269
= 267 270
imp 271 6
all 272
imp 273 6
* 2 270
+ 275 12
= 24 276
imp 277 6
all 278
imp 279 6
imp 280 6
imp 274 281
imp 282 6
imp 283 6
imp 265 284
imp 285 6
imp 286 6
imp 33 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
* 17 2
* 296 84
= 297 24
imp 298 6
imp 295 299
imp 300 6
imp 301 6
imp 258 302
imp 303 6
imp 304 6
imp 221 305
imp 306 6
imp 307 6
imp 196 308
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
imp 319 6
all 320
imp 321 6
imp 194 322
imp 323 6
imp 189 324
imp 325 6
imp 326 6
imp 183 327
imp 328 6
imp 329 6
all 330
imp 331 6
= 24 296
imp 333 6
imp 332 334
imp 335 6
imp 336 6
imp 164 337
imp 338 6
imp 339 6
all 340
imp 341 6
imp 342 6
all 343
imp 344 6
= 35 17
imp 346 6
all 347
imp 348 6
imp 345 349
imp 112 350
imp 16 351
imp 9 352
all 353
all 354
all 355
all 356"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
imp 447 201
imp 117 191
imp 991 89
imp 990 992
imp 993 89
imp 994 89
all 995
imp 996 89
all 997
all 998
= 0 0
imp 186 1000
+ 127 112
= 1002 274
v n10
= 169 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 924
all 1009
all 1010
+ 635 1
s 762
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 274
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1011 1029
imp 1030 89
imp 1031 89
imp 254 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 169 795
imp 1041 89
all 1042
imp 1043 89
imp 1044 924
all 1045
all 1046
s 591
* 1048 5
s 1049
= 634 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 762
imp 1076 89
all 1077
imp 1078 89
imp 1079 924
all 1080
all 1081
* 861 5
s 1083
= 737 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 254 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 0
= 1110 17
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
imp 1075 1115
imp 1116 89
imp 1117 89
imp 1040 1118
imp 1119 89
imp 1120 89
imp 1003 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 204 1135
imp 1136 89
imp 1001 1137
imp 1138 89
imp 186 1139
all 1140
all 1141
+ 274 112
= 1143 584
v n11
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 924
all 1150
all 1151
s 795
* 1153 5
s 1154
= 1012 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 274
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1152 1169
imp 1170 89
imp 1171 89
imp 254 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 634 1015
imp 1181 89
all 1182
imp 1183 89
+ 1020 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1011 1193
imp 1194 89
imp 1195 89
imp 254 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
+ 1048 1
= 1207 584
imp 1208 89
all 1209
imp 1210 89
= 127 0
imp 1211 1212
+ 584 1
= 1214 591
imp 1215 89
all 1216
imp 1217 89
+ 795 112
= 1219 1004
v n15
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 924
all 1226
all 1227
v n13
s 1229
* 1230 5
s 1231
= 1012 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 274
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 254 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
v n14
= 169 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 924
all 1263
all 1264
v n12
s 1266
* 1267 5
s 1268
= 634 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1265 1283
imp 1284 89
imp 1285 89
imp 254 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 762
= 1295 17
imp 1296 89
imp 1109 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1305 89
imp 1220 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1218 1320
imp 1321 89
imp 1213 1322
imp 1323 89
imp 1206 1324
imp 1109 1325
imp 1204 1326
imp 1180 1327
imp 1144 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
= 7 0
imp 1337 89
all 1338
imp 1339 89
= 51 0
imp 1340 1341
+ 0 112
= 1343 127
= 1012 1050
imp 1345 89
all 1346
imp 1347 89
+ 1055 274
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1047 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 241
imp 1369 89
all 1370
imp 1371 89
+ 246 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 927 1381
imp 1382 89
imp 1383 89
imp 254 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 59 51
= 1393 17
imp 1394 89
imp 1109 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1368 1401
imp 1402 89
imp 1403 89
imp 1344 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 97 1418
imp 1419 89
imp 1342 1420
imp 1421 89
all 1422
imp 186 89
imp 1424 204
all 1425
all 1426
= 737 241
imp 1428 89
all 1429
imp 1430 89
+ 246 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 927 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 1 51
imp 1451 1452
all 1453
= 737 874
imp 1455 89
all 1456
imp 1457 89
+ 879 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 955 1467
imp 1468 89
imp 1469 89
imp 254 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 169 591
imp 1479 89
all 1480
imp 1481 89
imp 1482 924
all 1483
all 1484
* 635 5
s 1486
= 737 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 112
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 254 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
* 168 1
= 5 1513
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1478 1520
all 1521
all 1522
= 634 1487
imp 1524 89
all 1525
imp 1526 89
+ 1492 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1485 1536
imp 1537 89
imp 1538 89
imp 254 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1512 104
imp 1547 1548
all 1549
all 1550
all 1551
imp 1109 1206
imp 1204 1553
imp 1180 1554
imp 1144 1555
imp 1324 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
+ 373 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 274
imp 1573 89
all 1574
imp 1575 89
+ 591 112
= 1577 762
= 169 1229
imp 1579 89
all 1580
imp 1581 89
imp 1582 924
all 1583
all 1584
s 1145
* 1586 5
s 1587
= 1012 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 274
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1585 1602
imp 1603 89
imp 1604 89
imp 254 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 169 1266
imp 1614 89
all 1615
imp 1616 89
imp 1617 924
all 1618
all 1619
s 1004
* 1621 5
s 1622
= 634 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 274
= 1649 17
imp 1650 89
imp 1109 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1613 1657
imp 1658 89
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1576 1674
imp 1675 89
imp 1572 1676
imp 1677 89
= 1012 633
imp 1679 89
all 1680
imp 1681 89
imp 1682 191
= 634 274
imp 1684 89
all 1685
imp 1686 89
+ 1048 112
= 1688 762
= 169 1267
imp 1690 89
all 1691
imp 1692 89
imp 1693 924
all 1694
all 1695
s 1621
* 1697 5
s 1698
= 634 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 127
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1696 1713
imp 1714 89
imp 1715 89
imp 254 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1206 89
imp 1109 1725
imp 1726 89
imp 1727 89
imp 1724 1728
imp 1729 89
imp 1730 89
imp 1613 1731
imp 1732 89
imp 1733 89
imp 1689 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1687 1748
imp 1749 89
imp 1683 1750
imp 1751 89
s 635
+ 1753 1
= 1754 633
imp 1755 89
all 1756
imp 1757 89
imp 1758 216
= 1688 1013
= 169 1230
imp 1761 89
all 1762
imp 1763 89
imp 1764 924
all 1765
all 1766
s 1586
* 1768 5
s 1769
= 1012 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 274
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 254 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 274 127
* 59 1796
= 1797 17
imp 1798 89
imp 1109 1799
imp 1800 89
imp 1801 89
imp 1724 1802
imp 1803 89
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1807 89
imp 1760 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 639 1822
imp 1823 89
imp 1759 1824
imp 1825 89
imp 1752 1826
imp 1678 1827
imp 1566 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 952 235
all 1835
all 1836
= 737 17
imp 1838 89
all 1839
imp 1840 89
imp 1841 191
imp 1204 1728
imp 1843 89
imp 1844 89
imp 1180 1845
imp 1846 89
imp 1847 89
imp 1144 1848
imp 1849 89
imp 1850 89
all 1851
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
imp 447 1862
imp 1863 89
imp 1842 1864
imp 1865 89
imp 1866 191
imp 1841 1867
all 1868
all 1869
all 1870
= 634 112
imp 1872 89
all 1873
imp 1874 89
imp 1875 1571
= 113 127
imp 1877 89
all 1878
imp 1879 89
+ 584 112
= 1881 591
= 1012 1623
imp 1883 89
all 1884
imp 1885 89
+ 1628 274
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 89
imp 1620 1895
imp 1896 89
imp 1897 89
imp 254 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
= 634 1155
imp 1907 89
all 1908
imp 1909 89
+ 1160 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1152 1919
imp 1920 89
imp 1921 89
imp 254 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1654
imp 1931 89
imp 1932 89
imp 1906 1933
imp 1934 89
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1880 1950
imp 1951 89
imp 1876 1952
imp 1953 89
imp 1875 191
imp 1930 1728
imp 1956 89
imp 1957 89
imp 1906 1958
imp 1959 89
imp 1960 89
imp 1882 1961
imp 1962 89
imp 1963 89
all 1964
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
imp 1880 1975
imp 1976 89
imp 1955 1977
imp 1978 89
imp 1979 104
imp 1954 1980
all 1981
all 1982
all 1983
all 1984
imp 180 1341
= 1002 127
imp 1075 1398
imp 1988 89
imp 1989 89
imp 1368 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 92 2007
imp 2008 89
imp 1986 2009
imp 2010 89
all 2011
= 634 373
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 737 127
imp 2018 89
all 2019
imp 2020 89
+ 861 112
= 2022 591
= 169 1586
imp 2024 89
all 2025
imp 2026 89
imp 2027 924
all 2028
all 2029
s 1153
* 2031 5
s 2032
= 634 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 254 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1728
imp 2059 89
imp 2060 89
imp 1906 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 872 1
= 2083 373
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 737 633
imp 2089 89
all 2090
imp 2091 89
= 2022 1048
= 1012 1699
imp 2094 89
all 2095
imp 2096 89
+ 1704 274
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1696 2106
imp 2107 89
imp 2108 89
imp 254 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2058 1802
imp 2118 89
imp 2119 89
imp 2117 2120
imp 2121 89
imp 2122 89
imp 2093 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2092 2137
imp 2138 89
imp 2088 2139
imp 2140 89
imp 2082 2141
imp 1954 2142
all 2143
all 2144
all 2145
all 2146
imp 1866 89
all 2148
imp 2149 89
all 2150
all 2151
= 231 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 231 2157
imp 2156 2158
+ 1002 1
= 2160 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 191
imp 2165 89
imp 2159 2166
imp 2167 89
imp 495 1571
= 1881 127
imp 1368 1933
imp 2171 89
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 121 2187
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
all 2201
= 634 1084
imp 2203 89
all 2204
imp 2205 89
+ 1089 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1082 2215
imp 2216 89
imp 2217 89
imp 254 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 274
= 231 2227
imp 2228 89
all 2229
imp 2230 89
= 231 1796
imp 2231 2232
+ 2227 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 274
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 274 1
= 2248 5
imp 2249 89
all 2250
imp 2251 89
+ 762 112
= 2253 127
= 634 1588
imp 2255 89
all 2256
imp 2257 89
+ 1593 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1585 2267
imp 2268 89
imp 2269 89
imp 254 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1654
imp 2279 89
imp 2280 89
imp 1368 2281
imp 2282 89
imp 2283 89
imp 2254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2252 2298
imp 2299 89
imp 2247 2300
imp 2301 89
imp 2302 89
imp 2242 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 17 59
imp 2309 89
imp 2308 2310
imp 2311 89
imp 2312 89
imp 2226 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
* 5 584
s 2327
+ 2328 1
= 2329 280
imp 2330 89
all 2331
imp 2332 89
+ 285 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 273 2341
imp 258 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 254 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1452
all 2357
all 2358
imp 868 1467
imp 2360 89
imp 2361 89
imp 254 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 5 762
s 2371
+ 2372 1
= 2373 280
imp 2374 89
all 2375
imp 2376 89
+ 285 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 273 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 254 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 1 112
= 5 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2370 2408
all 2409
all 2410
all 2411
imp 2389 1536
imp 2413 89
imp 2414 89
imp 254 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2400 104
imp 2423 2424
all 2425
all 2426
all 2427
all 2428
= 169 1048
imp 2430 89
all 2431
imp 2432 89
imp 2433 2386
all 2434
all 2435
* 1753 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2436 2452
imp 2453 89
imp 2454 89
imp 254 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 5 112
= 1 2464
imp 2463 2465
imp 2423 2466
all 2467
all 2468
all 2469
all 2470
s 146
+ 2472 1
= 2473 148
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 319 2478
imp 1875 2479
all 2480
all 2481
all 2482
all 2483
s 133
+ 2485 1
= 2486 135
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 1875 2491
all 2492
all 2493
all 2494
all 2495
imp 860 235
all 2497
all 2498
imp 235 2499
all 2500
imp 1211 191
imp 1294 1728
imp 2503 89
imp 2504 89
imp 1257 2505
imp 2506 89
imp 2507 89
imp 1220 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1218 2522
imp 2523 89
imp 2502 2524
imp 2525 89
= 127 59
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2530 89
imp 1204 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1570 191
imp 1648 1728
imp 2541 89
imp 2542 89
imp 1613 2543
imp 2544 89
imp 2545 89
imp 1578 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 1576 2560
imp 2561 89
imp 2540 2562
imp 2563 89
imp 2564 2309
imp 2226 2565
imp 2539 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 634 0
imp 2573 89
all 2574
imp 2575 89
imp 2576 191
= 2 127
imp 2578 89
all 2579
imp 2580 89
= 1343 591
imp 1392 1728
imp 2583 89
imp 2584 89
imp 1906 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2581 2602
imp 2603 89
imp 2577 2604
imp 2605 89
imp 2606 2310
imp 2607 89
imp 2608 89
imp 1392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1452
all 2618
all 2619
= 18 112
imp 1880 2621
imp 132 1571
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1880 444
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
imp 2232 89
all 2638
imp 2639 89
imp 2640 2153
+ 1796 1
= 2642 51
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 127
imp 2651 89
all 2652
imp 2653 89
= 17 0
imp 2654 2655
= 1577 127
* 59 584
= 2658 17
imp 2659 89
imp 1109 2660
imp 2661 89
imp 2662 89
imp 1648 2663
imp 2664 89
imp 2665 89
imp 1368 2666
imp 2667 89
imp 2668 89
imp 2657 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 707 2683
imp 2684 89
imp 2656 2685
imp 2686 89
imp 2687 89
imp 2650 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2168 2191
imp 2693 2694
all 2695
all 2696
all 2697
all 2698
imp 2654 1571
imp 1368 1657
imp 2701 89
imp 2702 89
imp 2657 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 707 2717
imp 2718 89
imp 2700 2719
imp 2720 89
imp 2721 89
imp 2650 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 104
imp 2693 2728
all 2729
all 2730
all 2731
all 2732
+ 762 591
= 231 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 231 2739
imp 2738 2740
+ 2734 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 191
imp 2747 89
imp 2741 2748
imp 2749 89
= 7 591
imp 2751 89
all 2752
imp 2753 89
imp 2754 1571
+ 591 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
+ 1004 112
= 2761 127
= 634 1232
imp 2763 89
all 2764
imp 2765 89
+ 1237 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1228 2775
imp 2776 89
imp 2777 89
imp 254 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1654
imp 2787 89
imp 2788 89
imp 1368 2789
imp 2790 89
imp 2791 89
imp 2762 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2755 2808
imp 2809 89
imp 2810 89
imp 2750 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2528
imp 2817 89
imp 2818 89
imp 1204 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2308 2309
imp 2226 2828
imp 2827 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 2740 89
all 2836
imp 2837 89
imp 2838 2228
+ 2739 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 191
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 584
imp 2849 89
all 2850
imp 2851 89
imp 2852 1571
= 1214 5
imp 2854 89
all 2855
imp 2856 89
= 1219 127
imp 1294 1654
imp 2859 89
imp 2860 89
imp 1368 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2857 2878
imp 2879 89
imp 2853 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 112 59
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
imp 1075 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 737 274
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
= 2248 112
imp 2907 89
all 2908
imp 2909 89
= 2253 584
imp 2278 1728
imp 2912 89
imp 2913 89
imp 1180 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 2890
imp 2936 89
imp 2937 89
imp 1075 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2168 2946
imp 2901 2947
all 2948
all 2949
all 2950
all 2951
+ 274 0
= 231 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 231 2958
imp 2957 2959
+ 2953 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 1340 1571
imp 1392 1654
imp 2971 89
imp 2972 89
imp 1368 2973
imp 2974 89
imp 2975 89
imp 1344 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 97 2990
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
imp 2969 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2310
imp 3001 89
imp 3002 89
imp 1392 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1452
all 3012
all 3013
imp 2087 191
imp 2117 2061
imp 3016 89
imp 3017 89
imp 2093 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2092 3032
imp 3033 89
imp 3015 3034
imp 3035 89
* 373 5
* 1 168
= 3037 3038
imp 3036 3039
imp 1954 3040
all 3041
all 3042
all 3043
all 3044
+ 127 51
s 3046
+ 3047 1
+ 112 51
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
+ 3049 1
= 3055 3046
imp 3056 89
all 3057
imp 3058 89
+ 584 51
+ 3060 112
+ 591 51
= 3061 3062
+ 1266 51
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 924
all 3069
all 3070
+ 1004 51
s 3072
* 3073 5
s 3074
= 1012 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 274
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 254 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1145 51
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 924
all 3106
all 3107
+ 795 51
s 3109
* 3110 5
s 3111
= 634 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3108 3126
imp 3127 89
imp 3128 89
imp 254 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1728
imp 3138 89
imp 3139 89
imp 3100 3140
imp 3141 89
imp 3142 89
imp 3063 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3059 3157
imp 3158 89
imp 3054 3159
imp 3160 89
* 3049 5
+ 17 51
* 1 3163
= 3162 3164
imp 3161 3165
imp 1954 3166
all 3167
all 3168
all 3169
all 3170
= 169 3109
imp 3172 89
all 3173
imp 3174 89
imp 3175 924
all 3176
all 3177
s 3062
* 3179 5
s 3180
= 634 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 254 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 274 51
= 3208 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
+ 3209 1
= 3215 3060
imp 3216 89
all 3217
imp 3218 89
+ 762 51
+ 3220 112
= 3221 3109
+ 1258 51
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 924
all 3228
all 3229
s 3064
* 3231 5
s 3232
= 1012 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 274
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 254 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 1229 51
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 924
all 3264
all 3265
s 3101
* 3267 5
s 3268
= 634 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 254 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1728
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
imp 3222 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3219 3314
imp 3315 89
imp 3214 3316
imp 3317 89
imp 3318 2890
imp 3319 89
imp 3320 89
imp 3206 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 861 1
= 3330 274
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 2248 584
imp 3336 89
all 3337
imp 3338 89
= 2253 795
= 1012 1269
imp 3341 89
all 3342
imp 3343 89
+ 1274 274
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1265 3353
imp 3354 89
imp 3355 89
imp 254 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2914
imp 3365 89
imp 3366 89
imp 3340 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3339 3381
imp 3382 89
imp 3335 3383
imp 3384 89
imp 3385 2310
imp 3386 89
imp 3387 89
imp 1075 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
* 3049 1
= 5 3397
imp 3396 3398
imp 3329 3399
all 3400
all 3401
all 3402
all 3403
imp 201 994
all 3405
all 3406
all 3407
imp 2564 2310
imp 3409 89
imp 3410 89
imp 2226 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 191
imp 1841 3420
all 3421
all 3422
all 3423
= 169 1153
imp 3425 89
all 3426
imp 3427 89
imp 3428 924
all 3429
all 3430
s 1048
* 3432 5
s 3433
= 634 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 127
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 254 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 231 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 231 3465
imp 3464 3466
+ 3460 1
= 3468 51
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 861
imp 3477 89
all 3478
imp 3479 89
imp 3480 1571
= 3330 5
imp 3482 89
all 3483
imp 3484 89
+ 1153 112
= 3486 127
s 1258
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 924
all 3493
all 3494
s 1267
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 254 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 1654
imp 3524 89
imp 3525 89
imp 1368 3526
imp 3527 89
imp 3528 89
imp 3487 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3485 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
imp 3476 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2890
imp 3554 89
imp 3555 89
imp 3459 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 2888 2310
imp 3565 89
imp 3566 89
imp 1075 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 2157 1
= 5 3576
imp 3575 3577
imp 3564 3578
all 3579
all 3580
all 3581
all 3582
imp 3575 108
imp 2423 3584
all 3585
all 3586
all 3587
all 3588
= 634 2438
imp 3590 89
all 3591
imp 3592 89
+ 2443 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 2436 3602
imp 3603 89
imp 3604 89
imp 254 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3553 2310
imp 3614 89
imp 3615 89
imp 3459 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 186
imp 3613 3625
imp 565 3626
imp 432 3627
all 3628
all 3629
all 3630
all 3631
= 112 193
imp 3633 89
all 3634
hyp
spec 236 17 3636
= 239 112
imp 3638 89
all 3639
imp 3640 89
= 231 238
imp 3642 89
all 3643
imp 3644 89
= 239 5
imp 3646 89
all 3647
imp 3648 89
imp 3649 235
imp 3645 3650
imp 108 235
imp 319 3652
all 3653
spec 125 51 3636
spec 3654 238 3655
spec 3651 17 3656
spec 102 51 3636
mp 3645 3657 3658
mp 3641 3659 3636
mp 565 3637 3660
imp 2433 924
all 3662
all 3663
imp 3664 3602
imp 3665 89
imp 3666 89
imp 254 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
+ 762 633
= 231 3676
imp 3677 89
all 3678
imp 3679 89
+ 591 373
= 231 3681
imp 3680 3682
+ 3676 1
= 3684 51
imp 3685 89
all 3686
imp 3687 89
imp 3688 191
imp 3689 89
imp 3683 3690
imp 3691 89
= 7 633
imp 3693 89
all 3694
imp 3695 89
imp 3696 1571
= 634 5
imp 3698 89
all 3699
imp 3700 89
= 1688 127
imp 1724 1654
imp 3703 89
imp 3704 89
imp 1368 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3701 3722
imp 3723 89
imp 3697 3724
imp 3725 89
imp 3726 89
imp 3692 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 2890
imp 3733 89
imp 3734 89
imp 3675 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 169 635
imp 3744 89
all 3745
imp 3746 89
* 5 795
s 3748
+ 3749 1
= 3750 280
imp 3751 89
all 3752
imp 3753 89
+ 285 3748
= 127 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 273 3762
imp 3747 3763
all 3764
all 3765
s 373
* 3767 5
s 3768
= 1012 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 274
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 89
imp 3766 3783
imp 3784 89
imp 3785 89
imp 254 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
= 231 274
imp 3795 89
all 3796
imp 3797 89
= 231 584
imp 3799 89
all 3800
imp 3801 89
* 5 1004
s 3803
+ 3804 1
= 3805 280
imp 3806 89
all 3807
imp 3808 89
+ 285 3803
= 127 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 273 3817
imp 865 3818
all 3819
all 3820
= 3330 874
imp 3822 89
all 3823
imp 3824 89
+ 879 584
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
imp 3833 89
imp 3821 3834
imp 3835 89
imp 3836 89
imp 254 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
= 169 1013
imp 3846 89
all 3847
imp 3848 89
imp 3849 924
all 3850
all 3851
s 861
* 3853 5
s 3854
= 634 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 127
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 254 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
+ 795 635
= 231 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 3677
+ 3881 1
= 3887 51
imp 3888 89
all 3889
imp 3890 89
imp 3891 191
imp 3892 89
imp 3886 3893
imp 3894 89
= 7 635
imp 3896 89
all 3897
imp 3898 89
imp 3899 1571
= 1012 5
imp 3901 89
all 3902
imp 3903 89
+ 1013 112
= 3905 127
= 634 1770
imp 3907 89
all 3908
imp 3909 89
+ 1775 127
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3918 89
imp 1767 3919
imp 3920 89
imp 3921 89
imp 254 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 1654
imp 3931 89
imp 3932 89
imp 1368 3933
imp 3934 89
imp 3935 89
imp 3906 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3904 3950
imp 3951 89
imp 3900 3952
imp 3953 89
imp 3954 89
imp 3895 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 2310
imp 3961 89
imp 3962 89
imp 3880 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 3701
imp 3845 3972
imp 319 3973
imp 3802 3974
= 231 591
imp 3976 89
all 3977
imp 3978 89
* 5 1145
s 3980
+ 3981 1
= 3982 280
imp 3983 89
all 3984
imp 3985 89
+ 285 3980
= 127 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
imp 273 3994
imp 2433 3995
all 3996
all 3997
imp 3998 3602
imp 3999 89
imp 4000 89
imp 254 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
+ 1004 861
= 231 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 3882
+ 4010 1
= 4016 51
imp 4017 89
all 4018
imp 4019 89
imp 4020 191
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 3548
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 2310
imp 4030 89
imp 4031 89
imp 3459 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 186
imp 4009 4041
imp 565 4042
imp 3979 4043
all 4044
= 231 762
imp 4046 89
all 4047
imp 4048 89
* 5 1266
s 4050
+ 4051 1
= 4052 280
imp 4053 89
all 4054
imp 4055 89
+ 285 4050
= 127 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 273 4064
imp 2433 4065
all 4066
all 4067
imp 4068 3602
imp 4069 89
imp 4070 89
imp 254 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
+ 1145 861
= 231 4080
imp 4081 89
all 4082
imp 4083 89
+ 1004 635
= 231 4085
imp 4084 4086
+ 4080 1
= 4088 51
imp 4089 89
all 4090
imp 4091 89
imp 4092 191
imp 4093 89
imp 4087 4094
imp 4095 89
imp 4096 3548
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 2310
imp 4102 89
imp 4103 89
imp 3459 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 186
imp 4079 4113
imp 565 4114
imp 4049 4115
all 4116
all 4117
spec 3631 127 3636
spec 4118 1 4119
spec 4045 17 4120
spec 3975 5 4121
mp 3798 4122 3636
= 239 6
imp 4124 89
all 4125
imp 4126 89
imp 4127 235
spec 342 51 3636
spec 4128 1 4129
subst 3649 112 193 3636 3636
mp 4127 4130 4131
mp 235 4123 4132
imp 583 3818
all 4134
all 4135
s 3037
= 3330 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 584
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4136 4151
imp 4152 89
imp 4153 89
imp 254 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
subst 4162 112 193 3636 3636
mp 3794 4133 4163
+ 795 127
= 231 4165
imp 4166 89
all 4167
imp 4168 89
= 231 2253
imp 4169 4170
+ 4165 1
= 4172 51
imp 4173 89
all 4174
imp 4175 89
imp 4176 191
imp 4177 89
imp 4171 4178
imp 4179 89
imp 4180 2722
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 2528
imp 4186 89
imp 4187 89
imp 1547 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
subst 4196 112 193 3636 3636
mp 3743 4164 4197
mp 1841 3636 4198
intro 4199
gen 4200
mp 3635 3661 4201
intro 4202
dne 4203
intro 4204
intro 4205
intro 4206
intro 4207
gen 4208
gen 4209
gen 4210
gen 4211
intro 4212
imp 1079 3763
all 4214
all 4215
imp 4216 1098
imp 4217 89
imp 4218 89
imp 254 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 755 3818
all 4230
all 4231
imp 4232 849
imp 4233 89
imp 4234 89
imp 254 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
spec 907 112 3636
spec 4246 17 4247
+ 795 762
= 231 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 2735
+ 4249 1
= 4255 51
imp 4256 89
all 4257
imp 4258 89
imp 4259 191
imp 4260 89
imp 4254 4261
imp 4262 89
= 7 762
imp 4264 89
all 4265
imp 4266 89
imp 4267 1571
+ 762 1
= 4269 5
imp 4270 89
all 4271
imp 4272 89
+ 1145 112
= 4274 127
v n16
= 169 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 924
all 4281
all 4282
* 3488 5
s 4284
= 634 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 127
= 17 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
imp 4298 89
imp 4283 4299
imp 4300 89
imp 4301 89
imp 254 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 1654
imp 4311 89
imp 4312 89
imp 1368 4313
imp 4314 89
imp 4315 89
imp 4275 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4273 4330
imp 4331 89
imp 4268 4332
imp 4333 89
imp 4334 89
imp 4263 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 2310
imp 4341 89
imp 4342 89
imp 1930 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
+ 1004 274
= 231 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 4166
+ 4354 1
= 4360 51
imp 4361 89
all 4362
imp 4363 89
imp 4364 191
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 2303
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 2310
imp 4374 89
imp 4375 89
imp 2226 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
spec 2325 127 3636
spec 4387 112 4388
* 584 17
s 4390
+ 4391 1
= 4392 112
imp 4393 89
all 4394
imp 4395 89
= 634 4391
imp 4397 89
all 4398
imp 4399 89
* 591 112
s 4401
= 1012 4402
imp 4403 89
all 4404
imp 4405 89
+ 4402 1
= 4407 5
imp 4408 89
all 4409
imp 4410 89
imp 4411 3904
imp 4406 4412
= 3330 17
imp 4414 89
all 4415
imp 4416 89
imp 108 3485
imp 4417 4418
all 4419
* 274 5
s 4421
spec 125 373 3636
spec 4420 4422 4423
spec 4413 17 4424
= 373 4422
= 633 1
imp 4427 3904
spec 110 373 3636
spec 4428 4422 4429
= 633 193
= 127 1
= 1 4390
* 584 1
* 1 584
= 4434 4435
spec 66 274 3636
spec 4436 5 4437
refl 4421
law 4439
subst 4433 4421 275 4438 4440
imp 3428 3818
all 4442
all 4443
= 3330 3434
imp 4445 89
all 4446
imp 4447 89
+ 3439 584
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 4444 4457
imp 4458 89
imp 4459 89
imp 254 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 1044 3818
all 4469
all 4470
imp 4471 1064
imp 4472 89
imp 4473 89
imp 254 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 1008 3995
all 4483
all 4484
imp 4485 1029
imp 4486 89
imp 4487 89
imp 254 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 169 1621
imp 4497 89
all 4498
imp 4499 89
imp 4500 3995
all 4501
all 4502
s 1013
* 4504 5
s 4505
= 737 4506
imp 4507 89
all 4508
imp 4509 89
* 1 4506
+ 4511 112
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4510 4517
imp 4518 89
imp 4519 89
imp 4503 4520
imp 4521 89
imp 4522 89
imp 254 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
* 17 584
= 1 4532
imp 4531 4533
imp 4496 4534
imp 1149 4065
all 4536
all 4537
imp 4538 1919
imp 4539 89
imp 4540 89
imp 254 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 2027 4065
all 4550
all 4551
= 737 2033
imp 4553 89
all 4554
imp 4555 89
+ 2038 112
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 4552 4565
imp 4566 89
imp 4567 89
imp 254 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 1 830
imp 4576 4577
imp 4549 4578
all 4579
* 5 1229
s 4581
+ 4582 1
= 4583 280
imp 4584 89
all 4585
imp 4586 89
+ 285 4581
= 127 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4587 4593
imp 4594 89
imp 273 4595
imp 1482 4596
all 4597
all 4598
imp 4599 1536
imp 4600 89
imp 4601 89
imp 254 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 2433 4596
all 4611
all 4612
imp 4613 2452
imp 4614 89
imp 4615 89
imp 254 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
= 1 2371
imp 4624 4625
imp 4610 4626
all 4627
all 4628
spec 2470 274 3636
spec 4629 127 4630
spec 4580 5 4631
spec 4535 112 4632
mp 4482 4633 3636
mp 4468 4634 3636
subst 4432 275 4421 4441 4635
refl 373
law 4637
subst 4431 112 4421 4636 4638
mp 4426 4430 4639
mp 4400 4425 4640
* 2227 5
+ 4642 1
= 4643 112
imp 4644 89
all 4645
imp 4646 89
= 4392 4642
imp 4648 89
all 4649
imp 4650 89
* 2739 17
= 4407 4652
imp 4653 89
all 4654
imp 4655 89
+ 4652 1
= 4657 5
imp 4658 89
all 4659
imp 4660 89
imp 4661 4411
imp 4656 4662
* 762 127
s 4664
+ 4665 1
= 4666 17
imp 4667 89
all 4668
imp 4669 89
= 4666 5
imp 4671 89
all 4672
imp 4673 89
imp 108 4674
imp 4670 4675
all 4676
* 1796 1
spec 125 4422 3636
spec 4677 4678 4679
spec 4663 17 4680
= 3330 2227
imp 4682 89
all 4683
imp 4684 89
= 1207 2739
imp 4686 89
all 4687
imp 4688 89
* 2739 5
= 4407 4690
imp 4691 89
all 4692
imp 4693 89
imp 121 4694
imp 565 4695
imp 4689 4696
+ 1013 1
= 4698 2734
imp 4699 89
all 4700
imp 4701 89
* 762 17
s 4703
+ 4704 1
* 2734 5
= 4705 4706
imp 4707 89
all 4708
imp 4709 89
imp 108 4710
imp 319 4711
imp 4702 4712
all 4713
+ 1153 1
= 4715 112
imp 4716 89
all 4717
imp 4718 89
* 795 17
s 4720
+ 4721 1
= 4722 148
imp 4723 89
all 4724
imp 4725 89
imp 108 4726
imp 319 4727
imp 4719 4728
all 4729
all 4730
spec 2483 274 3636
spec 4731 1796 4732
spec 4714 5 4733
spec 4697 1 4734
+ 0 584
s 4736
+ 4737 1
= 4738 2227
imp 4739 89
all 4740
imp 4741 89
= 3330 4737
imp 4743 89
all 4744
imp 4745 89
+ 0 591
s 4747
= 1207 4748
imp 4749 89
all 4750
imp 4751 89
+ 4748 1
= 4753 5
imp 4754 89
all 4755
imp 4756 89
= 1207 5
imp 4758 89
all 4759
imp 4760 89
imp 4757 4761
imp 4752 4762
= 4698 17
imp 4764 89
all 4765
imp 4766 89
= 4698 5
imp 4768 89
all 4769
imp 4770 89
imp 108 4771
imp 4767 4772
all 4773
+ 0 274
s 4775
spec 125 635 3636
spec 4774 4776 4777
spec 4763 1796 4778
= 635 4776
= 861 1
imp 4781 4761
spec 110 635 3636
spec 4782 4776 4783
+ 51 274
= 1 4737
= 4737 1
+ 1 584
= 1214 4788
spec 15 274 3636
spec 4789 51 4790
= 1 3060
= 3060 1
s 2953
+ 584 0
s 4795
= 4796 193
add0 274
law 4798
refl 4794
law 4800
subst 4797 2953 274 4799 4801
addS 274 0
law 4803
subst 4793 4794 635 4802 4804
refl 3209
law 4806
subst 4792 3209 635 4805 4807
= 4737 193
spec 3 274 3636
refl 4776
law 4811
subst 4809 4775 274 4810 4812
subst 4787 635 3209 4808 4813
subst 4787 3209 4785 4791 4814
subst 4786 4776 4785 4815 4812
subst 4781 3209 4785 4791 4808
subst 4781 4785 4776 4816 4817
mp 4780 4784 4818
mp 4746 4779 4819
+ 274 584
+ 4821 1
= 4822 2227
imp 4823 89
all 4824
imp 4825 89
= 4738 4821
imp 4827 89
all 4828
imp 4829 89
+ 584 591
= 4753 4831
imp 4832 89
all 4833
imp 4834 89
+ 4831 1
= 4836 5
imp 4837 89
all 4838
imp 4839 89
imp 4840 4757
imp 4835 4841
+ 0 762
s 4843
+ 4844 1
= 4845 17
imp 4846 89
all 4847
imp 4848 89
= 4845 5
imp 4850 89
all 4851
imp 4852 89
imp 108 4853
imp 4849 4854
all 4855
+ 127 274
spec 125 4776 3636
spec 4856 4857 4858
spec 4842 1796 4859
= 1214 584
imp 4861 89
all 4862
imp 4863 89
+ 584 5
= 4753 4865
imp 4866 89
all 4867
imp 4868 89
imp 2760 4869
imp 3802 4870
+ 0 17
s 4872
+ 4873 1
+ 591 5
= 4874 4875
imp 4876 89
all 4877
imp 4878 89
imp 108 4879
imp 3979 4880
all 4881
= 4874 135
imp 4883 89
all 4884
imp 4885 89
imp 108 4886
imp 565 4887
all 4888
all 4889
spec 2495 0 3636
spec 4890 127 4891
spec 4882 274 4892
spec 4871 274 4893
mp 3798 4894 3636
spec 92 274 3636
mp 4864 4895 4896
mp 4830 4860 4897
= 4857 1796
= 4821 1
imp 4900 4840
spec 110 4857 3636
spec 4901 1796 4902
= 1 2227
spec 4789 127 4790
refl 1796
law 4906
subst 4904 1796 4857 4905 4907
mp 4899 4903 4908
mp 4826 4898 4909
mp 4742 4820 4910
mp 4685 4735 4911
= 737 1015
imp 4913 89
all 4914
imp 4915 89
+ 1020 112
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 4485 4925
imp 4926 89
imp 4927 89
imp 254 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 235
imp 755 4065
all 4938
all 4939
imp 4940 849
imp 4941 89
imp 4942 89
imp 254 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 235
all 4952
spec 2500 274 3636
mp 3802 4954 3636
spec 4953 127 4955
spec 4937 5 4956
mp 4482 4957 3636
mp 319 4912 4958
+ 1004 795
= 231 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 4250
+ 4960 1
= 4966 51
imp 4967 89
all 4968
imp 4969 89
imp 4970 191
imp 4971 89
imp 4965 4972
imp 4973 89
= 7 795
imp 4975 89
all 4976
imp 4977 89
imp 4978 1571
+ 795 1
= 4980 5
imp 4981 89
all 4982
imp 4983 89
+ 1266 112
= 4985 127
v n17
= 169 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 924
all 4992
all 4993
s 1221
* 4995 5
s 4996
= 634 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 127
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
imp 5010 89
imp 4994 5011
imp 5012 89
imp 5013 89
imp 254 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 1654
imp 5023 89
imp 5024 89
imp 1368 5025
imp 5026 89
imp 5027 89
imp 4986 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 4984 5042
imp 5043 89
imp 4979 5044
imp 5045 89
imp 5046 89
imp 4974 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 2310
imp 5053 89
imp 5054 89
imp 1648 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 121
imp 4496 5064
+ 1145 1004
= 231 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 4961
+ 5066 1
= 5072 51
imp 5073 89
all 5074
imp 5075 89
imp 5076 191
imp 5077 89
imp 5071 5078
imp 5079 89
= 7 1004
imp 5081 89
all 5082
imp 5083 89
imp 5084 1571
+ 1004 1
= 5086 5
imp 5087 89
all 5088
imp 5089 89
+ 1229 112
= 5091 127
v n18
= 169 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 924
all 5098
all 5099
s 4276
* 5101 5
s 5102
= 634 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 127
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
imp 5116 89
imp 5100 5117
imp 5118 89
imp 5119 89
imp 254 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 1654
imp 5129 89
imp 5130 89
imp 1368 5131
imp 5132 89
imp 5133 89
imp 5092 5134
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
imp 5145 89
all 5146
imp 5147 89
imp 5090 5148
imp 5149 89
imp 5085 5150
imp 5151 89
imp 5152 89
imp 5080 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 2310
imp 5159 89
imp 5160 89
imp 2278 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 108
imp 4549 5170
all 5171
+ 1266 584
= 231 5173
imp 5174 89
all 5175
imp 5176 89
+ 1145 274
= 231 5178
imp 5177 5179
+ 5173 1
= 5181 51
imp 5182 89
all 5183
imp 5184 89
imp 5185 191
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 2883
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 2310
imp 5195 89
imp 5196 89
imp 1075 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 108
imp 4610 5206
all 5207
all 5208
spec 3588 274 3636
spec 5209 127 5210
spec 5172 5 5211
spec 5065 1 5212
mp 4482 5213 3636
mp 4351 5214 3636
mp 108 4959 5215
mp 4651 4681 5216
= 4678 17
= 4642 1
imp 5219 4661
spec 110 4678 3636
spec 5220 17 5221
= 1 112
+ 795 1013
= 231 5224
imp 5225 89
all 5226
imp 5227 89
+ 762 1048
= 231 5229
imp 5228 5230
+ 5224 1
= 5232 51
imp 5233 89
all 5234
imp 5235 89
imp 5236 191
imp 5237 89
imp 5231 5238
imp 5239 89
= 7 1013
imp 5241 89
all 5242
imp 5243 89
imp 5244 1571
+ 1586 112
= 5246 127
= 169 5101
imp 5248 89
all 5249
imp 5250 89
imp 5251 924
all 5252
all 5253
s 3488
* 5255 5
s 5256
= 634 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 127
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
imp 5270 89
imp 5254 5271
imp 5272 89
imp 5273 89
imp 254 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 1654
imp 5283 89
imp 5284 89
imp 1368 5285
imp 5286 89
imp 5287 89
imp 5247 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 4771 5302
imp 5303 89
imp 5245 5304
imp 5305 89
imp 5306 89
imp 5240 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 2528
imp 5313 89
imp 5314 89
imp 2058 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
+ 1004 1153
= 231 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 5225
+ 5324 1
= 5330 51
imp 5331 89
all 5332
imp 5333 89
imp 5334 191
imp 5335 89
imp 5329 5336
imp 5337 89
= 7 1153
imp 5339 89
all 5340
imp 5341 89
imp 5342 1571
= 4715 5
imp 5344 89
all 5345
imp 5346 89
+ 1267 112
= 5348 127
s 4987
= 169 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 924
all 5355
all 5356
s 4995
* 5358 5
s 5359
= 634 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 127
= 17 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 89
imp 5357 5374
imp 5375 89
imp 5376 89
imp 254 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 1654
imp 5386 89
imp 5387 89
imp 1368 5388
imp 5389 89
imp 5390 89
imp 5349 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5347 5405
imp 5406 89
imp 5343 5407
imp 5408 89
imp 5409 89
imp 5338 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
= 274 59
imp 5416 89
imp 5415 5417
imp 5418 89
imp 5419 89
imp 1724 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
* 2227 1
= 112 5429
imp 5063 5430
imp 5428 5431
+ 1145 1621
= 231 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 5325
+ 5433 1
= 5439 51
imp 5440 89
all 5441
imp 5442 89
imp 5443 191
imp 5444 89
imp 5438 5445
imp 5446 89
= 7 1621
imp 5448 89
all 5449
imp 5450 89
imp 5451 1571
+ 1621 1
= 5453 5
imp 5454 89
all 5455
imp 5456 89
+ 1230 112
= 5458 127
s 5093
= 169 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 924
all 5465
all 5466
s 5101
* 5468 5
s 5469
= 634 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 127
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 5467 5484
imp 5485 89
imp 5486 89
imp 254 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 1654
imp 5496 89
imp 5497 89
imp 1368 5498
imp 5499 89
imp 5500 89
imp 5459 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5457 5515
imp 5516 89
imp 5452 5517
imp 5518 89
imp 5519 89
imp 5447 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 2890
imp 5526 89
imp 5527 89
imp 3930 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
* 2739 1
= 5 5537
imp 5169 5538
imp 5536 5539
all 5540
+ 1266 861
= 231 5542
imp 5543 89
all 5544
imp 5545 89
+ 1145 635
= 231 5547
imp 5546 5548
+ 5542 1
= 5550 51
imp 5551 89
all 5552
imp 5553 89
imp 5554 191
imp 5555 89
imp 5549 5556
imp 5557 89
imp 5558 3548
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 2890
imp 5564 89
imp 5565 89
imp 3459 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
+ 762 17
* 5575 1
= 5 5576
imp 5205 5577
imp 5574 5578
all 5579
all 5580
spec 3582 274 3636
spec 5581 127 5582
spec 5541 17 5583
spec 5432 1 5584
mp 5323 5585 3636
mp 4351 5586 3636
refl 17
law 5588
subst 5223 17 4678 5587 5589
mp 5218 5222 5590
mp 4647 5217 5591
mp 4396 4641 5592
mp 1875 3636 5593
intro 5594
gen 5595
mp 4353 4389 5596
intro 5597
dne 5598
mp 1841 3636 5599
intro 5600
gen 5601
mp 4229 4248 5602
intro 5603
dne 5604
intro 5605
intro 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
gen 5612
mp 3632 4213 5613
intro 5614
imp 3624 108
imp 3613 5616
all 5617
all 5618
imp 3587 5619
all 5620
imp 258 845
all 5622
all 5623
imp 5624 1381
imp 5625 89
imp 5626 89
imp 254 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 231 4795
imp 5636 89
all 5637
imp 5638 89
imp 5639 2954
+ 4795 1
= 5641 51
imp 5642 89
all 5643
imp 5644 89
imp 5645 191
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 2995
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 2310
imp 5655 89
imp 5656 89
imp 1392 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 108
imp 5635 5666
all 5667
all 5668
ind 3587
= 17 1
imp 5671 121
spec 110 5 3636
spec 5672 1 5673
= 1 5
+ 591 0
= 231 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 5636
+ 5676 1
= 5682 51
imp 5683 89
all 5684
imp 5685 89
imp 5686 191
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 2995
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 2310
imp 5696 89
imp 5697 89
imp 1392 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 1452
spec 3013 17 3636
spec 5707 1 5708
mp 5665 5709 3636
refl 1
law 5711
subst 5675 1 51 5710 5712
imp 258 2386
all 5714
all 5715
imp 5716 1440
imp 5717 89
imp 5718 89
imp 254 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 1452
spec 2358 17 3636
spec 5728 5 5729
mp 5635 5730 3636
subst 5671 51 1 5713 5731
mp 104 5674 5732
intro 5733
intro 5734
gen 5735
gen 5736
mp 5669 5670 5737
+ 4390 1
= 5739 112
imp 5740 89
all 5741
imp 5742 89
= 128 4390
imp 5744 89
all 5745
imp 5746 89
= 2248 4401
imp 5748 89
all 5749
imp 5750 89
+ 4401 1
= 5752 5
imp 5753 89
all 5754
imp 5755 89
imp 5756 2252
imp 5751 5757
= 1214 17
imp 5759 89
all 5760
imp 5761 89
imp 108 2857
imp 5762 5763
all 5764
spec 125 112 3636
spec 5765 4421 5766
spec 5758 17 5767
= 112 4421
imp 4432 2252
spec 110 112 3636
spec 5770 4421 5771
mp 5769 5772 4636
mp 5747 5768 5773
= 5739 4642
imp 5775 89
all 5776
imp 5777 89
= 5752 4652
imp 5779 89
all 5780
imp 5781 89
imp 4661 5756
imp 5782 5783
+ 4664 1
= 5785 17
imp 5786 89
all 5787
imp 5788 89
= 5785 5
imp 5790 89
all 5791
imp 5792 89
imp 108 5793
imp 5789 5794
all 5795
spec 125 4421 3636
spec 5796 4678 5797
spec 5784 17 5798
= 1214 2227
imp 5800 89
all 5801
imp 5802 89
= 2756 2739
imp 5804 89
all 5805
imp 5806 89
= 5752 4690
imp 5808 89
all 5809
imp 5810 89
imp 121 5811
imp 5807 5812
= 4269 2734
imp 5814 89
all 5815
imp 5816 89
+ 4703 1
= 5818 4706
imp 5819 89
all 5820
imp 5821 89
imp 108 5822
imp 5817 5823
all 5824
= 4980 112
imp 5826 89
all 5827
imp 5828 89
+ 4720 1
= 5830 148
imp 5831 89
all 5832
imp 5833 89
imp 108 5834
imp 5829 5835
all 5836
all 5837
spec 157 274 3636
spec 5838 1796 5839
spec 5825 5 5840
spec 5813 1 5841
= 1796 1796
spec 5801 127 3636
mp 5843 5844 4907
intro 5845
mp 5803 5842 5846
spec 5172 5 3636
spec 5065 1 5848
mp 4482 5849 3636
mp 4351 5850 3636
mp 108 5847 5851
mp 5778 5799 5852
mp 4647 5853 5591
mp 5743 5774 5854
mp 132 3636 5855
intro 5856
gen 5857
mp 4353 4389 5858
intro 5859
dne 5860
mp 117 3636 5861
intro 5862
gen 5863
mp 4229 4248 5864
intro 5865
dne 5866
intro 5867
intro 5868
gen 5869
gen 5870
intro 5871
gen 5872
mp 5621 5738 5873
gen 5874
mp 3589 5615 5875
intro 5876
= 2157 0
imp 5878 89
= 1002 193
imp 5880 89
all 5881
spec 198 2157 3636
mp 5879 5883 3636
* 1002 5
= 17 5885
= 112 1
+ 1 51
* 5888 5
* 1796 17
= 1 5890
* 1 17
+ 5 51
* 5893 17
= 5892 5894
= 1 1796
refl 1002
law 5897
subst 5896 1002 193 3636 5898
* 6 17
= 5900 1
+ 64 5
= 1 5894
= 5894 1
* 231 5
+ 51 5
* 5906 17
= 5907 1
+ 5 64
= 25 42
spec 15 5 3636
spec 5910 64 5911
+ 240 64
* 51 17
* 5 17
+ 5914 5915
+ 1 5915
= 5916 5917
spec 56 5 3636
refl 5913
law 5920
subst 5918 240 5 5919 5921
* 5906 1
+ 55 59
= 5923 5924
all 5925
spec 80 51 3636
spec 5926 1 5927
spec 5925 5 5928
subst 5908 5913 5909 5922 5929
subst 5908 5909 5902 5912 5930
= 5894 5892
spec 15 1 3636
spec 14 51 5933
refl 5889
law 5935
subst 5932 5888 231 5934 5936
subst 5904 5905 5902 5931 5937
subst 5903 5889 5902 5938 5936
= 5900 5892
= 6 1
= 1 5893
= 5893 1
+ 1 0
s 5944
+ 5 0
s 5946
= 5947 193
add0 1
law 5949
refl 5945
law 5951
subst 5948 5944 1 5950 5952
addS 1 0
law 5954
subst 5943 5945 193 5953 5955
refl 5888
law 5957
subst 5942 5888 193 5956 5958
subst 5941 5888 231 5934 5959
* 193 5
refl 5961
law 5962
subst 5940 193 231 5960 5963
subst 5901 5905 5902 5931 5964
subst 5901 5902 5889 5939 5965
subst 5895 193 1002 5899 5966
refl 5885
law 5968
subst 5891 5885 5889 5967 5969
= 737 584
imp 5971 89
all 5972
imp 5973 89
imp 5974 191
= 1214 112
imp 5976 89
all 5977
imp 5978 89
= 1219 584
imp 1180 2505
imp 5981 89
imp 5982 89
imp 5980 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5975 5999
imp 6000 89
imp 6001 2890
imp 6002 89
imp 6003 89
imp 1204 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
= 169 3072
imp 6013 89
all 6014
imp 6015 89
imp 6016 924
all 6017
all 6018
s 3220
* 6020 5
s 6021
= 634 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 127
= 17 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 6035 89
imp 6019 6036
imp 6037 89
imp 6038 89
imp 254 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
s 3049
+ 6048 1
= 6049 3060
imp 6050 89
all 6051
imp 6052 89
imp 6053 191
+ 3060 1
= 6055 3049
imp 6056 89
all 6057
imp 6058 89
+ 3109 112
= 6060 3060
= 1012 3112
imp 6062 89
all 6063
imp 6064 89
+ 3117 274
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 3108 6074
imp 6075 89
imp 6076 89
imp 254 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
= 634 3233
imp 6086 89
all 6087
imp 6088 89
+ 3238 127
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 6097 89
imp 3230 6098
imp 6099 89
imp 6100 89
imp 254 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 1728
imp 6110 89
imp 6111 89
imp 6085 6112
imp 6113 89
imp 6114 89
imp 6061 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6059 6129
imp 6130 89
imp 6054 6131
imp 6132 89
imp 6133 2528
imp 6134 89
imp 6135 89
imp 6047 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
= 3048 3062
imp 6145 89
all 6146
imp 6147 89
imp 6148 191
+ 3062 1
= 6150 3046
imp 6151 89
all 6152
imp 6153 89
+ 3072 112
= 6155 3062
+ 1221 51
= 169 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 924
all 6162
all 6163
s 3259
* 6165 5
s 6166
= 634 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 127
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
imp 6180 89
imp 6164 6181
imp 6182 89
imp 6183 89
imp 254 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 1728
imp 6193 89
imp 6194 89
imp 3100 6195
imp 6196 89
imp 6197 89
imp 6156 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6154 6212
imp 6213 89
imp 6149 6214
imp 6215 89
imp 6216 5417
imp 6217 89
imp 6218 89
imp 3137 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
= 634 591
imp 6228 89
all 6229
imp 6230 89
imp 6231 191
= 2756 127
imp 6233 89
all 6234
imp 6235 89
= 2761 591
imp 2786 1728
imp 6238 89
imp 6239 89
imp 1906 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6236 6257
imp 6258 89
imp 6232 6259
imp 6260 89
imp 6261 2310
imp 6262 89
imp 6263 89
imp 1930 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
* 5893 1
= 112 6273
imp 6272 6274
imp 6227 6275
= 634 3075
imp 6277 89
all 6278
imp 6279 89
+ 3080 127
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 3071 6289
imp 6290 89
imp 6291 89
imp 254 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
s 3209
+ 6301 1
= 6302 3220
imp 6303 89
all 6304
imp 6305 89
imp 6306 191
+ 3220 1
= 6308 3209
imp 6309 89
all 6310
imp 6311 89
+ 3101 112
= 6313 3220
= 1012 3269
imp 6315 89
all 6316
imp 6317 89
+ 3274 274
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 89
imp 3266 6327
imp 6328 89
imp 6329 89
imp 254 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
+ 4276 51
= 169 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 924
all 6344
all 6345
s 3223
* 6347 5
s 6348
= 634 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 127
= 17 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
imp 6362 89
imp 6346 6363
imp 6364 89
imp 6365 89
imp 254 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 1728
imp 6375 89
imp 6376 89
imp 6338 6377
imp 6378 89
imp 6379 89
imp 6314 6380
imp 6381 89
imp 6382 89
all 6383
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
imp 6312 6394
imp 6395 89
imp 6307 6396
imp 6397 89
imp 6398 2890
imp 6399 89
imp 6400 89
imp 6300 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
= 1012 762
imp 6410 89
all 6411
imp 6412 89
imp 6413 191
= 4269 274
imp 6415 89
all 6416
imp 6417 89
= 4274 762
imp 4310 1728
imp 6420 89
imp 6421 89
imp 1613 6422
imp 6423 89
imp 6424 89
imp 6419 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6418 6439
imp 6440 89
imp 6414 6441
imp 6442 89
imp 6443 2310
imp 6444 89
imp 6445 89
imp 1648 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
* 3163 1
= 5 6455
imp 6454 6456
imp 6409 6457
all 6458
spec 3403 1 3636
spec 3402 112 6460
spec 6459 17 6461
spec 6276 5 6462
= 737 3062
imp 6464 89
all 6465
imp 6466 89
imp 6467 191
= 6150 112
imp 6469 89
all 6470
imp 6471 89
= 6155 584
imp 1180 6195
imp 6474 89
imp 6475 89
imp 6473 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6472 6490
imp 6491 89
imp 6468 6492
imp 6493 89
imp 6494 5417
imp 6495 89
imp 6496 89
imp 3137 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
subst 5942 5888 231 5934 5958
subst 5941 231 5888 6506 5960
subst 5942 193 1002 5899 6507
s 2734
+ 6509 1
= 6510 112
imp 6511 89
all 6512
imp 6513 89
imp 6514 191
= 113 2734
imp 6516 89
all 6517
imp 6518 89
= 1881 5066
+ 4276 1221
= 169 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 924
all 6526
all 6527
+ 1258 1229
s 6529
* 6530 5
s 6531
= 1012 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 274
= 17 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
imp 6545 89
imp 6528 6546
imp 6547 89
imp 6548 89
imp 254 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 1958
imp 6558 89
imp 6559 89
imp 6520 6560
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
imp 6519 6574
imp 6575 89
imp 6515 6576
imp 6577 89
imp 6578 5417
imp 6579 89
imp 6580 89
imp 1547 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
+ 51 112
= 1 3046
+ 1 127
= 128 6592
spec 15 112 3636
spec 6593 51 6594
refl 3049
law 6596
subst 6591 3049 6590 6595 6597
= 3046 1
+ 112 0
s 6600
s 2958
= 6602 193
add0 112
law 6604
refl 6601
law 6606
subst 6603 6600 112 6605 6607
addS 112 0
law 6609
subst 6599 6601 373 6608 6610
subst 6591 3049 373 6611 6597
subst 4427 3049 6590 6595 6612
subst 4427 6590 3049 6598 6613
+ 274 633
= 231 6615
imp 6616 89
all 6617
imp 6618 89
+ 51 1002
+ 127 373
= 6620 6621
imp 6619 6622
+ 6615 1
= 6624 51
imp 6625 89
all 6626
imp 6627 89
= 1002 0
imp 6628 6629
imp 6630 89
imp 6623 6631
imp 6632 89
imp 4500 924
all 6634
all 6635
= 634 4506
imp 6637 89
all 6638
imp 6639 89
+ 4511 127
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 6636 6649
imp 6650 89
imp 6651 89
imp 254 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 5230 89
all 6661
imp 6662 89
imp 6663 3461
+ 5229 1
= 6665 51
imp 6666 89
all 6667
imp 6668 89
imp 6669 191
imp 6670 89
imp 6664 6671
imp 6672 89
= 7 1048
imp 6674 89
all 6675
imp 6676 89
imp 6677 1571
+ 1621 112
= 6679 127
= 169 4995
imp 6681 89
all 6682
imp 6683 89
imp 6684 924
all 6685
all 6686
s 1230
* 6688 5
s 6689
= 634 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 127
= 17 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 89
imp 6687 6704
imp 6705 89
imp 6706 89
imp 254 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 1654
imp 6716 89
imp 6717 89
imp 1368 6718
imp 6719 89
imp 6720 89
imp 6680 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 4761 6735
imp 6736 89
imp 6678 6737
imp 6738 89
imp 6739 89
imp 6673 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 2528
imp 6746 89
imp 6747 89
imp 6660 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 5312 5417
imp 6757 89
imp 6758 89
imp 2058 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 3466 89
all 6768
imp 6769 89
imp 6770 6616
+ 3465 1
= 6772 51
imp 6773 89
all 6774
imp 6775 89
imp 6776 191
imp 6777 89
imp 6771 6778
imp 6779 89
= 737 1048
imp 6781 89
all 6782
imp 6783 89
imp 6784 191
= 1207 112
imp 6786 89
all 6787
imp 6788 89
= 6679 584
imp 6715 1728
imp 6791 89
imp 6792 89
imp 1180 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6789 6810
imp 6811 89
imp 6785 6812
imp 6813 89
imp 6814 5417
imp 6815 89
imp 6816 89
imp 2058 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6780 6825
imp 6767 6826
imp 5415 2890
imp 6828 89
imp 6829 89
imp 1724 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
= 737 1013
imp 6839 89
all 6840
imp 6841 89
imp 6842 191
= 4698 112
imp 6844 89
all 6845
imp 6846 89
= 5246 584
imp 5282 1728
imp 6849 89
imp 6850 89
imp 1180 6851
imp 6852 89
imp 6853 89
imp 6848 6854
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
imp 6847 6868
imp 6869 89
imp 6843 6870
imp 6871 89
imp 6872 2890
imp 6873 89
imp 6874 89
imp 1724 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 3476 6883
imp 6838 6884
all 6885
+ 1145 584
= 231 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 4355
+ 6887 1
= 6893 51
imp 6894 89
all 6895
imp 6896 89
imp 6897 191
imp 6898 89
imp 6892 6899
imp 6900 89
imp 6901 2883
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 2890
imp 6907 89
imp 6908 89
imp 1075 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 4170 89
all 6918
imp 6919 89
+ 591 17
= 231 6921
imp 6920 6922
+ 2253 1
= 6924 51
imp 6925 89
all 6926
imp 6927 89
imp 6928 191
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 2946
imp 6917 6933
all 6934
all 6935
spec 2951 127 3636
spec 6936 373 6937
spec 6886 17 6938
spec 6827 1002 6939
mp 6756 6940 3636
imp 6616 6780
= 8 3465
= 25 3460
imp 6944 89
all 6945
imp 6946 89
imp 6947 6943
= 3468 17
imp 6949 89
all 6950
imp 6951 89
imp 6952 191
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6943 6956
all 6957
spec 3407 6621 3636
spec 6958 51 6959
spec 6942 1002 6960
+ 51 1796
= 6962 1
+ 112 127
+ 51 6964
= 1 6615
= 6615 1
+ 127 6590
+ 51 127
+ 274 6969
= 6970 1
= 6962 231
+ 1 274
= 2248 6973
spec 15 127 3636
spec 6974 112 6975
refl 6620
law 6977
subst 6972 1002 6964 6976 6978
+ 274 231
+ 51 2248
= 6980 6981
+ 584 8
+ 5 1214
= 6983 6984
all 6985
spec 34 127 3636
spec 6986 51 6987
spec 6982 112 6988
subst 6971 6620 6965 6979 6989
= 6615 2248
refl 6621
law 6992
subst 6991 373 6590 6613 6993
subst 6967 6968 6965 6990 6994
subst 6966 6621 6965 6995 6993
subst 6963 6965 6621 6996 6979
mp 6622 6961 6997
mp 6633 6941 6998
subst 6589 373 3049 6614 6999
subst 6505 1002 5888 6508 7000
mp 6144 6463 7001
imp 2816 2890
imp 7003 89
imp 7004 89
imp 1204 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 4340 2528
imp 7014 89
imp 7015 89
imp 1930 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
= 737 591
imp 7025 89
all 7026
imp 7027 89
imp 7028 191
= 2756 112
imp 7030 89
all 7031
imp 7032 89
= 2761 584
imp 1180 6240
imp 7035 89
imp 7036 89
imp 7034 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7033 7051
imp 7052 89
imp 7029 7053
imp 7054 89
imp 7055 2528
imp 7056 89
imp 7057 89
imp 1930 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 2242 7066
imp 7024 7067
imp 5052 2890
imp 7069 89
imp 7070 89
imp 1648 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
= 737 762
imp 7080 89
all 7081
imp 7082 89
imp 7083 191
= 4269 112
imp 7085 89
all 7086
imp 7087 89
= 4274 584
imp 1180 6422
imp 7090 89
imp 7091 89
imp 7089 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7088 7106
imp 7107 89
imp 7084 7108
imp 7109 89
imp 7110 2890
imp 7111 89
imp 7112 89
imp 1648 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 2848 7121
imp 7079 7122
all 7123
spec 6936 112 6937
spec 7124 5 7125
spec 7068 1 7126
mp 7013 7127 3636
imp 2232 2242
= 8 2227
= 25 2739
imp 7131 89
all 7132
imp 7133 89
imp 7134 7130
= 2840 17
imp 7136 89
all 7137
imp 7138 89
imp 7139 191
imp 7140 89
imp 7135 7141
imp 7142 89
imp 7130 7143
all 7144
spec 3407 1002 3636
spec 7145 51 7146
spec 7129 1 7147
= 5906 1
subst 5896 1002 5888 6508 5898
subst 7149 5888 1002 7150 6506
mp 2153 7148 7151
mp 2650 7128 7152
mp 6012 7002 7153
subst 5887 5889 5885 5970 7154
mp 5886 3636 7155
intro 7156
gen 7157
mp 5882 5884 7158
intro 7159
dne 7160
mp 3577 3636 7161
intro 7162
= 1 5885
= 64 0
= 1 1002
refl 2157
law 7167
subst 7166 2157 0 3636 7168
spec 49 1 3636
subst 7165 0 2157 7169 7170
refl 3576
law 7172
subst 7164 3576 0 7171 7173
s 2227
+ 7175 1
= 7176 635
imp 7177 89
all 7178
imp 7179 89
imp 7180 191
= 1012 2227
imp 7182 89
all 7183
imp 7184 89
= 3905 4249
= 169 6529
imp 7187 89
all 7188
imp 7189 89
imp 7190 924
all 7191
all 7192
+ 1266 1145
s 7194
* 7195 5
s 7196
= 1012 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 274
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 89
imp 7193 7211
imp 7212 89
imp 7213 89
imp 254 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 3930 1728
imp 7223 89
imp 7224 89
imp 7222 7225
imp 7226 89
imp 7227 89
imp 7186 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7185 7242
imp 7243 89
imp 7181 7244
imp 7245 89
imp 7246 2890
imp 7247 89
imp 7248 89
imp 3459 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
s 1002
+ 7258 1
= 7259 373
imp 7260 89
all 7261
imp 7262 89
s 1796
+ 7264 1
= 7265 633
imp 7266 89
all 7267
imp 7268 89
s 2739
+ 7270 1
= 7271 861
imp 7272 89
all 7273
imp 7274 89
imp 7275 191
= 3330 2739
imp 7277 89
all 7278
imp 7279 89
= 3486 4960
+ 1221 1258
= 169 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 924
all 7287
all 7288
+ 1229 1266
s 7290
* 7291 5
s 7292
= 1012 7293
imp 7294 89
all 7295
imp 7296 89
* 1 7293
+ 7298 274
= 17 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 7306 89
imp 7289 7307
imp 7308 89
imp 7309 89
imp 254 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 3523 1728
imp 7319 89
imp 7320 89
imp 7318 7321
imp 7322 89
imp 7323 89
imp 7281 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7280 7338
imp 7339 89
imp 7276 7340
imp 7341 89
imp 7342 2310
imp 7343 89
imp 7344 89
imp 6660 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 191
imp 7269 7354
= 7176 17
imp 7356 89
all 7357
imp 7358 89
= 6510 127
imp 7360 89
all 7361
imp 7362 89
imp 7363 191
= 128 2734
imp 7365 89
all 7366
imp 7367 89
= 1577 5066
imp 6557 2543
imp 7370 89
imp 7371 89
imp 7369 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7368 7386
imp 7387 89
imp 7364 7388
imp 7389 89
imp 7390 2310
imp 7391 89
imp 7392 89
imp 2226 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 191
imp 7359 7402
all 7403
spec 3423 2157 3636
spec 7404 168 7405
spec 7355 5 7406
spec 314 17 3636
subst 3696 0 2157 7169 7408
mp 7263 7407 7409
= 231 6621
imp 7411 89
all 7412
imp 7413 89
+ 51 2157
+ 112 168
= 7415 7416
imp 7414 7417
+ 6621 1
= 7419 51
imp 7420 89
all 7421
imp 7422 89
imp 7423 5878
imp 7424 89
imp 7418 7425
imp 7426 89
imp 6619 7411
imp 6628 191
imp 7429 89
imp 7428 7430
imp 7431 89
= 737 861
imp 7433 89
all 7434
imp 7435 89
imp 7436 191
= 3330 112
imp 7438 89
all 7439
imp 7440 89
= 3486 584
imp 1180 7321
imp 7443 89
imp 7444 89
imp 7442 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7441 7459
imp 7460 89
imp 7437 7461
imp 7462 89
imp 7463 2528
imp 7464 89
imp 7465 89
imp 6660 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7432 7474
imp 6756 7475
imp 5312 2890
imp 7477 89
imp 7478 89
imp 2058 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 6814 2890
imp 7488 89
imp 7489 89
imp 2058 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 6780 7498
imp 7487 7499
all 7500
+ 1004 584
= 231 7502
imp 7503 89
all 7504
imp 7505 89
+ 795 274
= 231 7507
imp 7506 7508
+ 7502 1
= 7510 51
imp 7511 89
all 7512
imp 7513 89
imp 7514 191
imp 7515 89
imp 7509 7516
imp 7517 89
imp 7518 2883
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 2890
imp 7524 89
imp 7525 89
imp 1075 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
= 231 1577
imp 7535 89
all 7536
imp 7537 89
+ 584 17
= 231 7539
imp 7538 7540
+ 1577 1
= 7542 51
imp 7543 89
all 7544
imp 7545 89
imp 7546 191
imp 7547 89
imp 7541 7548
imp 7549 89
imp 7550 2946
imp 7534 7551
all 7552
all 7553
spec 2951 112 3636
spec 7554 168 7555
spec 7501 5 7556
spec 7476 2157 7557
mp 3564 7558 3636
imp 7411 7432
= 8 6615
= 25 3465
imp 7562 89
all 7563
imp 7564 89
imp 7565 7561
= 6772 17
imp 7567 89
all 7568
imp 7569 89
imp 7570 191
imp 7571 89
imp 7566 7572
imp 7573 89
imp 7561 7574
all 7575
spec 3407 7416 3636
spec 7576 51 7577
spec 7560 2157 7578
= 6620 1
+ 17 112
+ 51 7581
= 1 6621
= 6621 1
+ 51 17
+ 112 7585
= 6968 1
= 6620 231
spec 6593 17 6594
refl 7415
law 7590
subst 7588 2157 7581 7589 7591
+ 127 231
+ 51 128
= 7593 7594
+ 274 8
+ 5 2248
= 7596 7597
all 7598
spec 34 112 3636
spec 7599 51 7600
spec 7595 17 7601
subst 7587 7415 7582 7592 7602
= 6621 128
= 373 1
+ 1 112
= 113 7606
spec 15 17 3636
spec 7607 51 7608
= 1 3049
= 3049 1
+ 17 0
s 7612
= 6601 193
add0 17
law 7615
refl 7613
law 7617
subst 7614 7612 17 7616 7618
addS 17 0
law 7620
subst 7611 7613 168 7619 7621
refl 3163
law 7623
subst 7610 3163 168 7622 7624
subst 7605 3163 7585 7609 7625
refl 7416
law 7627
subst 7604 168 7585 7626 7628
subst 7584 7586 7582 7603 7629
subst 7583 7416 7582 7630 7628
subst 7580 7582 7416 7631 7592
mp 7417 7579 7632
mp 7427 7559 7633
mp 7257 7410 7634
subst 5671 0 3576 7174 7635
mp 3577 3636 7636
intro 7637
mp 5879 7163 7638
intro 7639
dne 7640
intro 7641
intro 7642
gen 7643
gen 7644
gen 7645
gen 7646
mp 3583 5877 7647
intro 7648
imp 1512 89
all 7650
spec 988 5 3636
* 1 0
mul0 1
law 7654
imp 1875 1000
imp 1930 1115
imp 7657 89
imp 7658 89
imp 1906 7659
imp 7660 89
imp 7661 89
imp 1882 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 1880 7676
imp 7677 89
imp 7656 7678
imp 7679 89
imp 3385 2890
imp 7681 89
imp 7682 89
imp 1075 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
= 4698 591
imp 7692 89
all 7693
imp 7694 89
imp 7695 191
= 2756 762
imp 7697 89
all 7698
imp 7699 89
= 2761 1145
= 1012 4285
imp 7702 89
all 7703
imp 7704 89
+ 4290 274
= 17 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7705 7711
imp 7712 89
imp 7713 89
imp 4283 7714
imp 7715 89
imp 7716 89
imp 254 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 6240
imp 7726 89
imp 7727 89
imp 7701 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7700 7742
imp 7743 89
imp 7696 7744
imp 7745 89
imp 7746 5417
imp 7747 89
imp 7748 89
imp 1930 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 3385 2889
imp 1075 7758
imp 7757 7759
all 7760
= 4715 762
imp 7762 89
all 7763
imp 7764 89
imp 7765 191
= 4269 795
imp 7767 89
all 7768
imp 7769 89
= 4274 1266
= 1012 4997
imp 7772 89
all 7773
imp 7774 89
+ 5002 274
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
imp 7783 89
imp 4994 7784
imp 7785 89
imp 7786 89
imp 254 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 6422
imp 7796 89
imp 7797 89
imp 7771 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7770 7812
imp 7813 89
imp 7766 7814
imp 7815 89
imp 7816 2528
imp 7817 89
imp 7818 89
imp 1648 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 2526 2309
imp 1204 7828
imp 7827 7829
all 7830
all 7831
= 5453 584
imp 7833 89
all 7834
imp 7835 89
imp 7836 191
= 1214 1004
imp 7838 89
all 7839
imp 7840 89
= 1219 1229
= 1012 5103
imp 7843 89
all 7844
imp 7845 89
+ 5108 274
= 17 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
imp 7854 89
imp 5100 7855
imp 7856 89
imp 7857 89
imp 254 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 2505
imp 7867 89
imp 7868 89
imp 7842 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7841 7883
imp 7884 89
imp 7837 7885
imp 7886 89
imp 7887 2528
imp 7888 89
imp 7889 89
imp 1204 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
= 4698 127
imp 7899 89
all 7900
imp 7901 89
imp 7902 191
= 128 762
imp 7904 89
all 7905
imp 7906 89
= 1577 1145
imp 7725 2543
imp 7909 89
imp 7910 89
imp 7908 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7907 7925
imp 7926 89
imp 7903 7927
imp 7928 89
imp 7929 2309
imp 2226 7930
imp 7898 7931
all 7932
all 7933
all 7934
spec 2571 112 3636
spec 7935 17 7936
spec 7832 5 7937
spec 7761 1 7938
spec 2567 0 7939
mp 7691 7940 3636
mp 1512 7941 3636
imp 3904 1000
= 8 274
imp 7944 89
all 7945
imp 7946 89
= 1002 762
imp 1613 1118
imp 7949 89
imp 7950 89
imp 7948 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7947 7965
imp 7966 89
imp 7943 7967
imp 7968 89
imp 3904 7969
spec 1141 112 3636
spec 7970 17 7971
mp 1875 7972 3636
mp 7680 7942 7973
subst 5671 7653 0 7655 7974
mp 1571 3636 7975
intro 7976
gen 7977
mp 7651 7652 7978
intro 7979
dne 7980
intro 7981
intro 7982
gen 7983
gen 7984
gen 7985
mp 3424 7649 7986
intro 7987
imp 2631 89
all 7989
= 25 274
imp 7991 89
all 7992
imp 7993 89
imp 7994 433
= 2248 17
imp 7996 89
all 7997
imp 7998 89
imp 7999 191
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
spec 998 17 3636
spec 8006 5 8007
imp 1576 1877
= 2248 127
imp 8010 89
all 8011
imp 8012 89
imp 8013 191
imp 8014 89
imp 8009 8015
imp 8016 89
= 25 18
= 13 42
= 5 17
imp 8019 8020
spec 46 1 3636
spec 45 5 8022
spec 8021 17 8023
= 135 1
= 1 2157
refl 18
law 8027
subst 8026 18 112 3636 8028
mp 2627 3636 3636
intro 8030
intro 8031
mp 2630 3636 8032
intro 8033
dne 8034
spec 1878 5 3636
mp 2621 8036 3636
intro 8037
mp 1880 8035 8038
subst 8025 112 18 8029 8039
mp 8018 8024 8040
subst 8017 1 5 8041 3636
mp 2626 3636 8042
intro 8043
gen 8044
mp 7990 8008 8045
intro 8046
dne 8047
intro 8048
gen 8049
gen 8050
gen 8051
mp 3408 7988 8052
intro 8053
imp 1109 89
all 8055
spec 988 17 3636
* 3046 5
= 17 8058
imp 3385 89
all 8060
= 1207 17
imp 8062 89
all 8063
imp 8064 89
imp 8065 191
= 25 591
imp 8067 89
all 8068
imp 8069 89
= 1143 1004
imp 1257 1845
imp 8072 89
imp 8073 89
imp 8071 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8070 8088
imp 8089 89
imp 8066 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
spec 2151 127 3636
spec 8095 112 8096
* 3209 17
= 112 8098
+ 3179 1
= 8100 3060
imp 8101 89
all 8102
imp 8103 89
imp 8104 191
= 6055 3062
imp 8106 89
all 8107
imp 8108 89
= 6060 3072
= 1012 6167
imp 8111 89
all 8112
imp 8113 89
+ 6172 274
= 17 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8114 8120
imp 8121 89
imp 8122 89
imp 6164 8123
imp 8124 89
imp 8125 89
imp 254 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 6112
imp 8135 89
imp 8136 89
imp 8110 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8109 8151
imp 8152 89
imp 8105 8153
imp 8154 89
imp 8155 89
all 8156
+ 6020 1
= 8158 17
imp 8159 89
all 8160
imp 8161 89
imp 8162 191
= 25 3220
imp 8164 89
all 8165
imp 8166 89
= 1143 3101
= 1012 6349
imp 8169 89
all 8170
imp 8171 89
+ 6354 274
= 17 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8172 8178
imp 8179 89
imp 8180 89
imp 6346 8181
imp 8182 89
imp 8183 89
imp 254 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 1845
imp 8193 89
imp 8194 89
imp 8168 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8167 8209
imp 8210 89
imp 8163 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
spec 2151 3209 3636
spec 8216 3046 8217
* 3060 112
= 127 8219
= 274 1
* 635 17
* 8222 1
* 861 112
* 8224 5
= 8225 1
* 1 635
* 17 8227
* 5 861
* 112 8229
= 8230 1
* 5 3060
* 17 8232
* 3062 127
= 1 8234
* 3062 1
* 17 3062
* 112 8237
= 8236 8238
= 1 127
imp 1211 1571
imp 1257 2861
imp 8242 89
imp 8243 89
imp 1220 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 1218 8258
imp 8259 89
imp 8241 8260
imp 8261 89
imp 7816 5417
imp 8263 89
imp 8264 89
imp 1648 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
= 5453 795
imp 8274 89
all 8275
imp 8276 89
imp 8277 191
= 4980 1004
imp 8279 89
all 8280
imp 8281 89
= 4985 1229
imp 5022 1728
imp 8284 89
imp 8285 89
imp 7866 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8282 8303
imp 8304 89
imp 8278 8305
imp 8306 89
= 584 59
imp 8308 89
imp 8307 8309
imp 8310 89
imp 8311 89
imp 2278 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
= 3330 1155
imp 8321 89
all 8322
imp 8323 89
+ 1160 584
= 17 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8324 8330
imp 8331 89
imp 8332 89
imp 1152 8333
imp 8334 89
imp 8335 89
imp 254 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
= 127 328
imp 7746 8345
imp 8344 8346
imp 8320 8347
+ 1586 1
= 8349 1004
imp 8350 89
all 8351
imp 8352 89
imp 8353 191
= 5086 1145
imp 8355 89
all 8356
imp 8357 89
= 5091 1258
v n19
= 169 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 924
all 8365
all 8366
* 5350 5
s 8368
= 1012 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 274
= 17 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
imp 8382 89
imp 8367 8383
imp 8384 89
imp 8385 89
imp 254 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 5128 1728
imp 8395 89
imp 8396 89
imp 8394 8397
imp 8398 89
imp 8399 89
imp 8359 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8358 8414
imp 8415 89
imp 8354 8416
imp 8417 89
= 591 59
imp 8419 89
imp 8418 8420
imp 8421 89
imp 8422 89
imp 1294 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 7816 5416
imp 1648 8432
imp 8431 8433
all 8434
+ 1267 1
= 8436 1145
imp 8437 89
all 8438
imp 8439 89
imp 8440 191
+ 1145 1
= 8442 1266
imp 8443 89
all 8444
imp 8445 89
+ 1258 112
= 8447 1221
v n20
= 169 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 924
all 8454
all 8455
* 5460 5
s 8457
= 1012 8458
imp 8459 89
all 8460
imp 8461 89
* 1 8458
+ 8463 274
= 17 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8462 8469
imp 8470 89
imp 8471 89
imp 8456 8472
imp 8473 89
imp 8474 89
imp 254 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
= 634 8369
imp 8484 89
all 8485
imp 8486 89
+ 8374 127
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8367 8496
imp 8497 89
imp 8498 89
imp 254 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 1728
imp 8508 89
imp 8509 89
imp 8483 8510
imp 8511 89
imp 8512 89
imp 8448 8513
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
imp 8446 8527
imp 8528 89
imp 8441 8529
imp 8530 89
imp 8531 2528
imp 8532 89
imp 8533 89
imp 2786 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8307 2309
imp 2278 8543
imp 8542 8544
all 8545
all 8546
+ 1230 1
= 8548 584
imp 8549 89
all 8550
imp 8551 89
imp 8552 191
= 1214 1229
imp 8554 89
all 8555
imp 8556 89
= 1219 4276
v n21
= 169 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 924
all 8564
all 8565
s 8360
* 8567 5
s 8568
= 1012 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 274
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8566 8583
imp 8584 89
imp 8585 89
imp 254 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 2505
imp 8595 89
imp 8596 89
imp 8558 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8557 8611
imp 8612 89
imp 8553 8613
imp 8614 89
imp 8615 2528
imp 8616 89
imp 8617 89
imp 1204 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
= 8349 127
imp 8627 89
all 8628
imp 8629 89
imp 8630 191
= 128 1145
imp 8632 89
all 8633
imp 8634 89
= 1577 1258
imp 8394 2543
imp 8637 89
imp 8638 89
imp 8636 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8635 8653
imp 8654 89
imp 8631 8655
imp 8656 89
imp 8657 2309
imp 2226 8658
imp 8626 8659
all 8660
all 8661
all 8662
spec 2571 584 3636
spec 8663 274 8664
spec 8547 112 8665
spec 8435 17 8666
spec 8348 5 8667
mp 8273 8668 3636
mp 1040 8669 3636
mp 8262 8670 3636
refl 112
law 8672
subst 8240 112 69 8671 8673
* 3062 421
= 8675 1
* 5 4532
+ 5915 8677
= 1 8238
= 8238 1
+ 5 2327
* 17 8681
* 17 591
+ 17 8683
* 112 8684
= 8685 1
* 17 2327
+ 69 8687
* 112 8683
+ 421 8689
= 8690 1
+ 5915 8687
* 17 112
+ 8693 8689
+ 8693 1
= 8694 8695
= 8689 1
* 5915 584
* 8693 1
* 17 328
= 8699 8700
* 148 1
* 112 59
= 8702 8703
all 8704
spec 86 5 3636
spec 8705 17 8706
spec 8701 584 8707
* 69 584
* 421 591
* 1 591
= 8710 8711
= 328 2401
spec 66 17 3636
spec 8713 5 8714
refl 8709
law 8716
subst 8712 69 5915 8715 8717
= 1 8710
* 421 1
* 112 70
= 8720 8721
* 127 5
* 8723 1
* 127 59
= 8724 8725
all 8726
spec 86 17 3636
spec 8727 5 8728
spec 8722 584 8729
subst 8719 8709 8687 8730 8717
subst 8697 8709 8698 8718 8731
subst 8697 8698 8677 8708 8732
refl 8692
law 8734
subst 8696 8687 8677 8733 8735
+ 1 8689
= 8690 8737
refl 8688
law 8739
subst 8738 69 5915 8715 8740
subst 8691 8692 8678 8736 8741
* 112 25
+ 421 328
= 8743 8744
* 127 8
* 127 1
+ 8723 8747
= 8746 8748
all 8749
spec 74 17 3636
spec 8750 5 8751
spec 8745 2327 8752
subst 8686 8688 8678 8742 8753
= 8238 328
= 8237 1
+ 51 584
* 5 8757
+ 51 591
* 17 8759
= 8760 1
* 5 51
+ 8762 2327
* 17 51
+ 8764 8683
+ 1 8683
= 8765 8766
spec 53 5 3636
refl 8763
law 8769
subst 8767 8762 5 8768 8770
* 17 231
+ 8764 70
= 8772 8773
* 112 8
+ 148 328
= 8775 8776
all 8777
spec 74 5 3636
spec 8778 51 8779
spec 8774 584 8780
subst 8761 8763 8681 8771 8781
= 8237 70
+ 1 591
= 2756 8784
spec 15 584 3636
spec 8785 51 8786
refl 8232
law 8788
subst 8783 3060 8757 8787 8789
subst 8756 8758 8681 8782 8790
refl 8233
law 8792
subst 8755 8232 8681 8791 8793
subst 8680 8682 8678 8754 8794
subst 8679 8233 8678 8795 8793
* 8757 5915
* 8759 8693
= 8798 1
* 51 5915
* 584 5915
+ 8800 8801
* 51 8693
* 591 8693
+ 8803 8804
= 8805 1
+ 5915 8801
+ 8693 8804
= 8808 8695
= 8804 1
* 5 4390
* 17 4401
= 8812 70
* 591 1
= 8814 8711
spec 66 584 3636
spec 8815 17 8816
refl 8811
law 8818
subst 8813 4390 4532 8817 8819
* 2327 17
* 8683 1
* 17 8814
= 8822 8823
spec 8705 584 8706
spec 8824 17 8825
* 584 5
* 8827 17
* 591 17
* 8829 112
= 8830 2401
spec 8815 5 8816
refl 8828
law 8833
subst 8831 8827 2327 8832 8834
= 1 8830
* 8829 1
* 591 70
= 8837 8838
* 762 5
* 8840 1
* 762 59
= 8841 8842
all 8843
spec 86 584 3636
spec 8844 5 8845
spec 8839 17 8846
subst 8836 8828 8801 8847 8834
subst 8810 8828 8821 8835 8848
subst 8810 8821 8811 8826 8849
subst 8810 8811 8677 8820 8850
refl 8807
law 8852
subst 8809 8801 8677 8851 8853
+ 1 8804
= 8805 8855
spec 56 5915 3636
refl 8802
law 8858
subst 8856 8800 5915 8857 8859
subst 8806 8807 8678 8854 8860
* 8759 1
+ 55 8814
= 8862 8863
spec 5926 584 5927
spec 8864 5915 8865
subst 8799 8802 8678 8861 8866
* 8757 69
* 8759 421
= 8869 8862
refl 8868
law 8871
subst 8870 69 5915 8715 8872
* 1 421
= 8675 8874
* 3060 69
refl 8876
law 8877
subst 8875 3060 8757 8787 8878
subst 8676 8868 8797 8873 8879
subst 8676 8797 8678 8867 8880
subst 8676 8678 8233 8796 8881
subst 8239 69 112 8674 8882
refl 8219
law 8884
subst 8235 8219 8233 8883 8885
= 8230 328
= 8229 1
* 1 3209
= 8232 1
* 3060 5
* 3062 17
= 8892 1
= 1 8237
subst 8894 8232 8681 8791 8789
* 8757 5
* 8759 17
= 8897 1
+ 240 8827
+ 5914 8829
= 8900 1
+ 5 8827
+ 17 8829
= 8903 25
refl 8902
law 8905
subst 8904 8827 2327 8832 8906
+ 1 8829
= 8900 8908
refl 8899
law 8910
subst 8909 240 5 5919 8911
subst 8901 8902 8681 8907 8912
spec 8864 5 8865
subst 8898 8899 8681 8913 8914
= 8892 5892
refl 8891
law 8917
subst 8916 3060 8757 8787 8918
subst 8893 8896 8681 8915 8919
subst 8893 8681 8232 8895 8920
= 1 8892
imp 7695 2655
imp 2786 2663
imp 8924 89
imp 8925 89
imp 7725 8926
imp 8927 89
imp 8928 89
imp 7701 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 7700 8943
imp 8944 89
imp 8923 8945
imp 8946 89
= 8158 3062
imp 8948 89
all 8949
imp 8950 89
imp 8951 191
= 6150 3220
imp 8953 89
all 8954
imp 8955 89
= 6155 3101
imp 8192 6195
imp 8958 89
imp 8959 89
imp 8957 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8956 8974
imp 8975 89
imp 8952 8976
imp 8977 89
* 1 3060
= 8892 8979
imp 8978 8980
imp 8947 8981
imp 7765 1571
imp 7795 4313
imp 8984 89
imp 8985 89
imp 7771 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 7770 9000
imp 9001 89
imp 8983 9002
imp 9003 89
+ 3110 1
= 9005 3220
imp 9006 89
all 9007
imp 9008 89
imp 9009 191
= 6308 3109
imp 9011 89
all 9012
imp 9013 89
= 6313 3064
+ 4987 51
= 169 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 924
all 9021
all 9022
s 6157
* 9024 5
s 9025
= 1012 9026
imp 9027 89
all 9028
imp 9029 89
* 1 9026
+ 9031 274
= 17 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9030 9037
imp 9038 89
imp 9039 89
imp 9023 9040
imp 9041 89
imp 9042 89
imp 254 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 6377
imp 9052 89
imp 9053 89
imp 9015 9054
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
imp 9014 9068
imp 9069 89
imp 9010 9070
imp 9071 89
* 3220 5
* 1 3062
= 9073 9074
imp 9072 9075
imp 9004 9076
all 9077
= 5453 112
imp 9079 89
all 9080
imp 9081 89
imp 9082 1571
= 113 1004
imp 9084 89
all 9085
imp 9086 89
= 1881 1229
imp 7866 1933
imp 9089 89
imp 9090 89
imp 9088 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9087 9105
imp 9106 89
imp 9083 9107
imp 9108 89
+ 3073 1
= 9110 3049
imp 9111 89
all 9112
imp 9113 89
imp 9114 191
= 3055 3072
imp 9116 89
all 9117
imp 9118 89
= 3061 3259
+ 5093 51
= 169 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 924
all 9126
all 9127
s 6339
* 9129 5
s 9130
= 1012 9131
imp 9132 89
all 9133
imp 9134 89
* 1 9131
+ 9136 274
= 17 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9135 9142
imp 9143 89
imp 9144 89
imp 9128 9145
imp 9146 89
imp 9147 89
imp 254 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 3140
imp 9157 89
imp 9158 89
imp 9120 9159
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
imp 9170 89
all 9171
imp 9172 89
imp 9119 9173
imp 9174 89
imp 9115 9175
imp 9176 89
* 3109 5
= 9178 3164
imp 9177 9179
imp 9109 9180
all 9181
all 9182
spec 3170 584 3636
spec 9183 274 9184
spec 9078 5 9185
spec 8982 1 9186
mp 8262 9187 3636
mp 8155 9188 3636
subst 8922 8891 8889 9189 8918
subst 8890 8891 8232 8921 9190
* 1 274
+ 1 9192
= 1 8232
* 1 4785
= 8758 1
+ 52 9192
+ 1 2327
= 8763 9198
spec 53 1 3636
refl 9197
law 9201
subst 9199 52 1 9200 9202
* 5 231
+ 8762 59
= 9204 9205
spec 74 1 3636
spec 73 51 9207
spec 9206 274 9208
subst 9196 9197 9193 9203 9209
= 8232 59
refl 8889
law 9212
subst 9211 3209 4785 4791 9213
subst 8890 9195 9193 9210 9214
subst 9194 8889 9193 9215 9213
= 8229 59
refl 8227
law 9218
subst 9217 635 4785 4817 9219
subst 8888 9195 9193 9210 9220
subst 8888 9193 8889 9216 9221
subst 8888 8889 8232 9191 9222
refl 8228
law 9224
subst 8887 8227 8232 9223 9225
subst 8231 8233 8219 8886 9226
* 17 274
* 1 9228
+ 5892 9229
= 1 8230
* 17 9193
* 112 8681
= 9233 1
* 17 9192
+ 70 9235
* 112 2327
+ 148 9237
= 9238 1
+ 5892 9235
+ 2464 9237
+ 2464 1
= 9241 9242
= 9237 1
* 5892 274
* 2464 1
* 5 328
= 9246 9247
spec 86 1 3636
spec 85 17 9249
spec 9248 274 9250
* 70 274
* 148 584
= 9253 4435
spec 8713 1 8714
refl 9252
law 9256
subst 9254 70 5892 9255 9257
= 1 9253
spec 8727 1 8728
spec 8704 274 9260
subst 9259 9252 9235 9261 9257
subst 9244 9252 9245 9258 9262
subst 9244 9245 9229 9251 9263
refl 9240
law 9265
subst 9243 9235 9229 9264 9266
+ 1 9237
= 9238 9268
refl 9236
law 9270
subst 9269 70 5892 9255 9271
subst 9239 9240 9230 9267 9272
spec 8750 1 8751
spec 8777 9192 9274
subst 9234 9236 9230 9273 9275
subst 8887 8227 9193 9221 9225
subst 8231 9232 9230 9276 9277
subst 9231 8228 9230 9278 9225
+ 17 9228
* 9280 1
* 112 584
+ 112 9282
* 9283 5
= 9284 1
* 9228 1
+ 70 9286
* 9282 5
+ 148 9288
= 9289 1
+ 5892 9286
+ 2464 9288
= 9292 9242
= 9288 1
* 274 1
* 17 9295
* 112 8827
= 9297 328
spec 4436 1 4437
refl 9296
law 9300
subst 9298 9295 9192 9299 9301
* 9282 1
* 112 4434
= 9303 9304
spec 8727 274 8728
spec 9305 1 9306
subst 9294 9296 9235 9302 9307
subst 9294 9235 9229 9264 9308
refl 9291
law 9310
subst 9293 9286 9229 9309 9311
+ 1 9288
= 9289 9313
refl 9287
law 9315
subst 9314 70 5892 9255 9316
subst 9290 9291 9230 9312 9317
* 9283 1
+ 328 9303
= 9319 9320
+ 127 5
* 9322 1
+ 8747 59
= 9323 9324
all 9325
spec 80 17 3636
spec 9326 9228 9327
spec 9321 1 9328
subst 9285 9287 9230 9318 9329
= 8225 64
= 8224 1
* 4785 17
* 8757 112
= 9334 1
* 274 17
+ 5914 9336
* 51 112
* 584 112
+ 9338 9339
= 9340 1
+ 17 9336
+ 112 9339
= 9343 113
spec 4436 17 4437
refl 9342
law 9346
subst 9344 9336 9228 9345 9347
+ 1 9339
= 9340 9349
spec 56 17 3636
refl 9337
law 9352
subst 9350 5914 17 9351 9353
subst 9341 9342 9280 9348 9354
* 8757 1
+ 55 4434
= 9356 9357
spec 5926 274 5927
spec 9358 17 9359
subst 9335 9337 9280 9355 9360
= 8224 2401
refl 8222
law 9363
subst 9362 635 4785 4817 9364
subst 9332 9333 9280 9361 9365
refl 8223
law 9367
subst 9331 8222 9280 9366 9368
subst 8226 9281 9230 9330 9369
subst 8226 9230 8228 9279 9370
subst 8226 8228 8219 9227 9371
* 1013 274
s 9373
+ 9374 1
= 9375 6022
imp 9376 89
all 9377
imp 9378 89
+ 6027 9373
= 17 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 89
imp 6019 9388
imp 9389 89
imp 9390 89
imp 254 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9072 8309
imp 9400 89
imp 9401 89
imp 6300 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
= 9110 3109
imp 9411 89
all 9412
imp 9413 89
imp 9414 191
+ 3109 1
= 9416 3072
imp 9417 89
all 9418
imp 9419 89
+ 3064 112
= 9421 3259
= 634 9026
imp 9423 89
all 9424
imp 9425 89
+ 9031 127
= 17 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
imp 9434 89
imp 9023 9435
imp 9436 89
imp 9437 89
imp 254 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 1728
imp 9447 89
imp 9448 89
imp 9156 9449
imp 9450 89
imp 9451 89
imp 9422 9452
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
imp 9420 9466
imp 9467 89
imp 9415 9468
imp 9469 89
imp 9470 8420
imp 9471 89
imp 9472 89
imp 3294 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
* 1153 584
s 9482
+ 9483 1
= 9484 3112
imp 9485 89
all 9486
imp 9487 89
+ 3117 9482
= 17 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9488 9494
imp 9495 89
imp 9496 89
imp 3108 9497
imp 9498 89
imp 9499 89
imp 254 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
* 8224 1
= 274 9509
imp 8978 9510
imp 9508 9511
imp 9481 9512
+ 3267 1
= 9514 3072
imp 9515 89
all 9516
imp 9517 89
imp 9518 191
+ 3072 1
= 9520 3101
imp 9521 89
all 9522
imp 9523 89
+ 3259 112
= 9525 3223
+ 8360 51
= 169 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 924
all 9532
all 9533
s 9016
* 9535 5
s 9536
= 1012 9537
imp 9538 89
all 9539
imp 9540 89
* 1 9537
+ 9542 274
= 17 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9541 9548
imp 9549 89
imp 9550 89
imp 9534 9551
imp 9552 89
imp 9553 89
imp 254 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
= 634 9131
imp 9563 89
all 9564
imp 9565 89
+ 9136 127
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9566 9572
imp 9573 89
imp 9574 89
imp 9128 9575
imp 9576 89
imp 9577 89
imp 254 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 1728
imp 9587 89
imp 9588 89
imp 9562 9589
imp 9590 89
imp 9591 89
imp 9526 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9524 9606
imp 9607 89
imp 9519 9608
imp 9609 89
= 762 59
imp 9611 89
imp 9610 9612
imp 9613 89
imp 9614 89
imp 6109 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9072 8308
imp 6300 9624
imp 9623 9625
all 9626
+ 3231 1
= 9628 3101
imp 9629 89
all 9630
imp 9631 89
imp 9632 191
+ 3101 1
= 9634 3064
imp 9635 89
all 9636
imp 9637 89
+ 3223 112
= 9639 6157
+ 8449 51
= 169 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 924
all 9646
all 9647
s 9121
* 9649 5
s 9650
= 1012 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 274
= 17 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
imp 9664 89
imp 9648 9665
imp 9666 89
imp 9667 89
imp 254 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
= 634 9537
imp 9677 89
all 9678
imp 9679 89
+ 9542 127
= 17 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
imp 9688 89
imp 9534 9689
imp 9690 89
imp 9691 89
imp 254 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 1728
imp 9701 89
imp 9702 89
imp 9676 9703
imp 9704 89
imp 9705 89
imp 9640 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9638 9720
imp 9721 89
imp 9633 9722
imp 9723 89
imp 9724 2528
imp 9725 89
imp 9726 89
imp 6192 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9470 2309
imp 3294 9736
imp 9735 9737
all 9738
all 9739
+ 6165 1
= 9741 584
imp 9742 89
all 9743
imp 9744 89
imp 9745 191
= 1214 3259
imp 9747 89
all 9748
imp 9749 89
= 1219 6339
+ 8559 51
= 169 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 924
all 9757
all 9758
s 9527
* 9760 5
s 9761
= 1012 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 274
= 17 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
imp 9775 89
imp 9759 9776
imp 9777 89
imp 9778 89
imp 254 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 2505
imp 9788 89
imp 9789 89
imp 9751 9790
imp 9791 89
imp 9792 89
all 9793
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
imp 9750 9804
imp 9805 89
imp 9746 9806
imp 9807 89
imp 9808 2528
imp 9809 89
imp 9810 89
imp 1204 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
= 9514 127
imp 9820 89
all 9821
imp 9822 89
imp 9823 191
= 128 3101
imp 9825 89
all 9826
imp 9827 89
= 1577 3223
imp 9562 2543
imp 9830 89
imp 9831 89
imp 9829 9832
imp 9833 89
imp 9834 89
all 9835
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
imp 9828 9846
imp 9847 89
imp 9824 9848
imp 9849 89
imp 9850 2309
imp 2226 9851
imp 9819 9852
all 9853
all 9854
all 9855
spec 2571 3060 3636
spec 9856 3209 9857
spec 9740 127 9858
spec 9627 8222 9859
spec 9513 1 9860
mp 9410 9861 3636
imp 583 924
all 9863
all 9864
= 9484 4137
imp 9866 89
all 9867
imp 9868 89
+ 4142 9482
= 17 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9869 9875
imp 9876 89
imp 9877 89
imp 9865 9878
imp 9879 89
imp 9880 89
imp 254 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
subst 4792 3209 4785 4791 4807
subst 4781 4785 3209 9890 4817
= 737 1155
imp 9892 89
all 9893
imp 9894 89
+ 1160 112
= 17 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9895 9901
imp 9902 89
imp 9903 89
imp 1152 9904
imp 9905 89
imp 9906 89
imp 254 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
* 1153 112
s 9916
+ 9917 1
= 9918 2033
imp 9919 89
all 9920
imp 9921 89
+ 2038 9916
= 17 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 89
imp 2030 9931
imp 9932 89
imp 9933 89
imp 254 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9915 9942
spec 984 274 3636
spec 9943 17 9944
mp 1040 9945 3636
subst 9889 635 3209 9891 9946
mp 9399 9862 9947
mp 8155 9948 3636
subst 8221 8223 8219 9372 9949
mp 8220 3636 9950
intro 9951
gen 9952
mp 8157 8218 9953
intro 9954
dne 9955
mp 8099 3636 9956
intro 9957
gen 9958
mp 8061 8097 9959
intro 9960
dne 9961
mp 8059 3636 9962
intro 9963
gen 9964
mp 8056 8057 9965
intro 9966
dne 9967
intro 9968
intro 9969
gen 9970
gen 9971
gen 9972
gen 9973
mp 3404 8054 9974
intro 9975
* 3046 17
= 9977 1
* 633 17
= 9979 1
* 5 373
= 9981 1
+ 1 5892
* 5 3049
= 1 9984
= 9984 1
* 1 7585
* 5 6590
= 9988 1
+ 52 5892
+ 8762 2464
+ 1 2464
= 9991 9992
refl 9990
law 9994
subst 9993 52 1 9200 9995
spec 9206 17 9208
subst 9989 9990 9983 9996 9997
= 9984 59
refl 3164
law 10000
subst 9999 3163 7585 7609 10001
subst 9986 9987 9983 9998 10002
subst 9985 3164 9983 10003 10001
= 9981 59
refl 3038
law 10006
subst 10005 168 7585 7626 10007
subst 9982 9987 9983 9998 10008
subst 9982 9983 3164 10004 10009
imp 1570 2655
imp 1613 2666
imp 10012 89
imp 10013 89
imp 1578 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 1576 10028
imp 10029 89
imp 10011 10030
imp 10031 89
imp 1758 191
imp 1795 1731
imp 10034 89
imp 10035 89
imp 1760 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 639 10050
imp 10051 89
imp 10033 10052
imp 10053 89
* 1 373
= 9979 10055
imp 10054 10056
imp 10032 10057
imp 3334 1571
imp 3364 2281
imp 10060 89
imp 10061 89
imp 3340 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 3339 10076
imp 10077 89
imp 10059 10078
imp 10079 89
+ 3853 1
= 10081 635
imp 10082 89
all 10083
imp 10084 89
imp 10085 191
= 1012 861
imp 10087 89
all 10088
imp 10089 89
= 3905 1153
= 1012 3498
imp 10092 89
all 10093
imp 10094 89
+ 3503 274
= 17 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10095 10101
imp 10102 89
imp 10103 89
imp 3495 10104
imp 10105 89
imp 10106 89
imp 254 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 7225
imp 10116 89
imp 10117 89
imp 10091 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10090 10132
imp 10133 89
imp 10086 10134
imp 10135 89
* 1 633
= 1486 10137
imp 10136 10138
imp 10080 10139
all 10140
imp 6789 1571
= 113 591
imp 10143 89
all 10144
imp 10145 89
= 1881 1004
imp 1257 1933
imp 10148 89
imp 10149 89
imp 10147 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10146 10164
imp 10165 89
imp 10142 10166
imp 10167 89
+ 3432 1
= 10169 373
imp 10170 89
all 10171
imp 10172 89
imp 10173 191
= 2022 1621
= 1012 6690
imp 10176 89
all 10177
imp 10178 89
+ 6695 274
= 17 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10179 10185
imp 10186 89
imp 10187 89
imp 6687 10188
imp 10189 89
imp 10190 89
imp 254 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 2061
imp 10200 89
imp 10201 89
imp 10175 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 6784 10216
imp 10217 89
imp 10174 10218
imp 10219 89
= 1083 3038
imp 10220 10221
imp 10168 10222
all 10223
all 10224
spec 3044 112 3636
spec 10225 17 10226
spec 10141 5 10227
spec 10058 1 10228
mp 1954 10229 3636
= 1754 5
imp 10231 89
all 10232
imp 10233 89
imp 10234 1571
= 8 635
imp 10236 89
all 10237
imp 10238 89
= 1002 1013
imp 1075 1654
imp 10241 89
imp 10242 89
imp 1795 10243
imp 10244 89
imp 10245 89
imp 10240 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10239 10260
imp 10261 89
imp 10235 10262
imp 10263 89
= 1 373
refl 168
law 10266
subst 10265 168 7585 7626 10267
subst 7611 7585 168 10268 7609
= 7 3046
imp 10270 89
all 10271
imp 10272 89
imp 10273 1571
+ 3046 1
= 10275 5
imp 10276 89
all 10277
imp 10278 89
+ 3062 112
= 10280 127
imp 6300 1654
imp 10282 89
imp 10283 89
imp 1368 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10279 10301
imp 10302 89
imp 10274 10303
imp 10304 89
= 1 633
subst 10306 373 6590 6613 4638
subst 6599 6590 373 10307 6595
subst 10305 3049 373 10308 3636
subst 10264 3163 168 10269 10309
mp 3036 10230 10310
subst 9980 3038 3164 10010 10311
+ 5 2464
= 1 9979
* 6590 5
* 6969 17
= 10316 1
+ 240 148
+ 5914 146
= 10319 1
+ 5 148
+ 17 146
= 10322 25
* 1 127
= 8747 10324
spec 66 112 3636
spec 10325 5 10326
refl 10321
law 10328
subst 10323 148 2464 10327 10329
+ 1 146
= 10319 10331
refl 10318
law 10333
subst 10332 240 5 5919 10334
subst 10320 10321 10313 10330 10335
* 6969 1
+ 55 8747
= 10337 10338
spec 5926 112 5927
spec 10339 5 10340
subst 10317 10318 10313 10336 10341
= 9979 5892
refl 3037
law 10344
subst 10343 373 6590 6613 10345
subst 9980 10315 10313 10342 10346
subst 10314 3037 10313 10347 10345
= 9977 5892
refl 3162
law 10350
subst 10349 3049 6590 6595 10351
subst 9978 10315 10313 10342 10352
subst 9978 10313 3037 10348 10353
subst 9978 3037 3164 10312 10354
intro 10355
intro 10356
gen 10357
gen 10358
gen 10359
gen 10360
mp 3171 9976 10361
intro 10362
imp 1875 89
imp 3904 89
imp 10365 7947
spec 1426 112 3636
spec 10366 17 10367
mp 10364 10368 3636
= 9979 9981
imp 1011 4925
imp 10371 89
imp 10372 89
imp 254 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
spec 988 127 3636
* 635 112
* 17 633
= 10385 10386
* 861 127
* 112 635
= 10388 10389
* 1048 274
* 127 861
= 10391 10392
= 69 193
imp 10394 89
all 10395
= 59 0
imp 10397 89
spec 198 59 3636
= 0 59
= 0 1
imp 10401 89
imp 235 10402
spec 189 0 3636
spec 10403 59 10404
= 231 148
imp 10406 89
all 10407
imp 10408 89
imp 235 10409
imp 565 10410
spec 326 5 3636
spec 10411 1 10412
= 737 1623
imp 10414 89
all 10415
imp 10416 89
+ 1628 112
= 17 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10417 10423
imp 10424 89
imp 10425 89
imp 1620 10426
imp 10427 89
imp 10428 89
imp 254 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 235
spec 1836 584 3636
spec 10438 5 10439
mp 1930 10440 3636
mp 319 10413 10441
= 737 1050
imp 10443 89
all 10444
imp 10445 89
+ 1055 112
= 17 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10446 10452
imp 10453 89
imp 10454 89
imp 1047 10455
imp 10456 89
imp 10457 89
imp 254 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 235
spec 1836 112 3636
spec 10467 1 10468
mp 1109 10469 3636
mp 235 10442 10470
mp 323 10405 10471
= 1 69
refl 59
law 10474
subst 10473 59 0 3636 10475
mp 10400 10472 10476
intro 10477
mp 10398 10399 10478
* 1013 584
* 274 1048
= 10480 10481
* 10480 193
* 10481 193
= 10483 10484
* 1153 591
* 10486 193
* 584 1013
* 10488 193
= 10487 10489
= 10486 10488
imp 10490 10491
* 1621 762
* 10493 193
= 10494 221
= 10493 5
imp 10495 10496
all 10497
spec 229 10480 3636
spec 10498 10481 10499
spec 10492 1 10500
* 10486 1
* 10488 1
= 10502 10503
* 10486 421
= 10505 1
* 1013 8709
* 10481 69
* 1153 8710
= 10509 1
* 1013 112
* 1153 127
= 10512 1
* 1048 17
* 10514 5
* 10515 274
* 10511 17
* 10517 584
= 10518 1
* 5 9228
* 274 591
* 17 10521
* 5 10522
+ 10520 10523
* 10488 421
= 1 10525
= 10525 1
+ 274 10521
* 10528 5915
* 584 762
+ 584 10530
* 10531 8693
= 10532 1
* 274 5915
* 10521 5915
+ 10534 10535
* 584 8693
* 10530 8693
+ 10537 10538
= 10539 1
+ 10520 10535
* 17 9282
+ 10542 10538
+ 10542 1
= 10543 10544
= 10538 1
* 5 8683
* 274 10547
* 112 762
* 17 10549
* 584 10550
= 10551 1
* 274 8683
* 5 10553
* 584 10549
* 17 10555
= 10556 70
= 10555 1
* 9228 591
spec 9305 591 9306
* 9336 591
* 9339 762
* 1 762
= 10562 10563
refl 10561
law 10565
subst 10564 9336 9228 9345 10566
= 1 10562
* 9339 1
* 584 328
= 10569 10570
* 591 5
* 10572 1
* 591 59
= 10573 10574
all 10575
spec 86 274 3636
spec 10576 17 10577
spec 10571 591 10578
subst 10568 10561 10553 10579 10566
subst 10558 10561 10559 10567 10580
subst 10558 10559 10522 10560 10581
refl 10554
law 10583
subst 10557 10553 10522 10582 10584
* 275 8683
* 4532 1
* 17 4434
= 10587 10588
spec 8705 274 8706
spec 10589 8683 10590
* 4421 8683
* 4390 10549
* 1 10549
= 10593 10594
refl 10592
law 10596
subst 10595 4421 275 4438 10597
= 1 10593
* 4390 1
* 584 70
= 10600 10601
spec 10576 5 10577
spec 10602 8683 10603
subst 10599 10592 10548 10604 10597
subst 10552 10592 10586 10598 10605
subst 10552 10586 10554 10591 10606
subst 10552 10554 10523 10585 10607
* 591 5915
* 274 10609
* 762 8693
* 584 10611
= 10612 4434
= 10611 1
* 5 8829
* 762 112
* 17 10616
= 10617 70
* 762 1
= 10619 10563
spec 66 591 3636
spec 10620 17 10621
refl 10615
law 10623
subst 10618 8829 8683 10622 10624
* 830 17
* 17 762
* 10627 1
* 17 10619
= 10628 10629
spec 8705 591 8706
spec 10630 17 10631
* 10572 17
* 4703 112
= 10634 2401
spec 10620 5 10621
refl 10633
law 10637
subst 10635 10572 830 10636 10638
= 1 10634
* 4703 1
* 762 70
= 10641 10642
* 795 5
* 10644 1
* 795 59
= 10645 10646
all 10647
spec 86 591 3636
spec 10648 5 10649
spec 10643 17 10650
subst 10640 10633 10609 10651 10638
subst 10614 10633 10626 10639 10652
subst 10614 10626 10615 10632 10653
subst 10614 10615 10547 10625 10654
refl 10610
law 10656
subst 10613 10609 10547 10655 10657
* 10530 1
* 584 10619
= 10659 10660
spec 10576 591 10577
spec 10661 5915 10662
subst 10546 10610 10548 10658 10663
subst 10546 10548 10523 10608 10664
refl 10541
law 10666
subst 10545 10535 10523 10665 10667
+ 1 10538
= 10539 10669
= 10537 1
* 5 9336
* 17 9339
= 10673 70
refl 10672
law 10675
subst 10674 9336 9228 9345 10676
* 275 17
spec 10589 17 10590
* 4421 17
* 4390 112
= 10681 2401
refl 10680
law 10683
subst 10682 4421 275 4438 10684
= 1 10681
spec 10602 17 10603
subst 10686 10680 10534 10687 10684
subst 10671 10680 10678 10685 10688
subst 10671 10678 10672 10679 10689
subst 10671 10672 10520 10677 10690
refl 10536
law 10692
subst 10670 10534 10520 10691 10693
subst 10540 10541 10524 10668 10694
* 10531 1
+ 4434 10659
= 10696 10697
* 4875 1
+ 8814 59
= 10699 10700
all 10701
spec 80 274 3636
spec 10702 10521 10703
spec 10698 5915 10704
subst 10533 10536 10524 10695 10705
* 10528 69
* 10531 421
= 10708 10696
refl 10707
law 10710
subst 10709 69 5915 8715 10711
= 10525 8874
= 10488 1
* 274 8759
+ 51 762
* 584 10716
= 10717 1
* 274 51
+ 10719 10521
* 584 51
+ 10721 10530
+ 1 10530
= 10722 10723
spec 53 274 3636
refl 10720
law 10726
subst 10724 10719 274 10725 10727
* 584 231
+ 10721 4434
= 10729 10730
* 591 8
+ 10572 8814
= 10732 10733
all 10734
spec 74 274 3636
spec 10735 51 10736
spec 10731 591 10737
subst 10718 10720 10528 10728 10738
= 10488 4434
= 1013 1
+ 1 762
= 4269 10742
spec 15 591 3636
spec 10743 51 10744
= 1 3220
= 3220 1
s 5676
+ 762 0
s 10749
= 10750 193
add0 591
law 10752
refl 10748
law 10754
subst 10751 5676 591 10753 10755
addS 591 0
law 10757
subst 10747 10748 1048 10756 10758
refl 3062
law 10760
subst 10746 3062 1048 10759 10761
subst 10741 3062 8759 10745 10762
refl 10481
law 10764
subst 10740 1048 8759 10763 10765
subst 10714 10715 10528 10739 10766
refl 10508
law 10768
subst 10713 10481 10528 10767 10769
subst 10527 10707 10529 10712 10770
subst 10527 10529 10524 10706 10771
subst 10526 10508 10524 10772 10769
+ 5915 10547
* 10774 274
+ 8693 10550
* 10776 584
= 10777 1
* 5915 274
* 10547 274
+ 10779 10780
* 8693 584
* 10550 584
+ 10782 10783
= 10784 1
+ 10520 10780
+ 10542 10783
= 10787 10544
= 10783 1
* 8683 274
* 5 10790
* 10549 584
* 17 10792
= 10793 70
= 10792 1
* 591 274
* 17 10796
* 762 584
* 112 10798
= 10799 328
spec 10620 274 10621
refl 10797
law 10802
subst 10800 10796 10521 10801 10803
* 10549 1
* 112 10619
= 10805 10806
spec 8727 591 8728
spec 10807 274 10808
subst 10795 10797 10522 10804 10809
refl 10791
law 10811
subst 10794 10790 10522 10810 10812
* 10550 1
* 17 10805
= 10814 10815
spec 8705 8683 8706
spec 10816 274 10817
subst 10789 10791 10523 10813 10818
refl 10786
law 10820
subst 10788 10780 10523 10819 10821
+ 1 10783
= 10784 10823
spec 8701 274 8707
refl 10781
law 10826
subst 10824 10779 10520 10825 10827
subst 10785 10786 10524 10822 10828
* 10776 1
+ 8699 10814
= 10830 10831
* 112 127
+ 10833 5
* 10834 1
* 10833 1
+ 10836 59
= 10835 10837
all 10838
spec 80 5915 3636
spec 10839 10547 10840
spec 10832 274 10841
subst 10778 10781 10524 10829 10842
= 10518 4435
= 10517 1
* 8684 5
+ 112 10549
* 10847 17
= 10848 1
* 8683 5
+ 69 10850
* 10549 17
+ 421 10852
= 10853 1
+ 5915 10850
+ 8693 10852
= 10856 8695
= 10852 1
* 17 830
* 112 10627
= 10860 1
* 5915 591
spec 8701 591 8707
* 69 591
* 421 762
= 10865 10563
refl 10864
law 10867
subst 10866 69 5915 8715 10868
= 1 10865
spec 8722 591 8729
subst 10870 10864 10859 10871 10868
subst 10861 10864 10862 10869 10872
subst 10861 10862 10547 10863 10873
* 17 10572
* 112 4703
= 10876 328
refl 10875
law 10878
subst 10877 10572 830 10636 10879
spec 10807 5 10808
subst 10858 10875 10859 10880 10881
subst 10858 10859 10547 10874 10882
refl 10855
law 10884
subst 10857 10850 10547 10883 10885
+ 1 10852
= 10853 10887
refl 10851
law 10889
subst 10888 69 5915 8715 10890
subst 10854 10855 10774 10886 10891
* 10847 1
+ 328 10805
= 10893 10894
spec 9326 8683 9327
spec 10895 5 10896
subst 10849 10851 10774 10892 10897
= 10517 5892
= 10511 1
* 10716 112
= 10901 1
+ 9338 10616
= 10903 1
+ 112 10616
= 10905 113
refl 8903
law 10907
subst 10906 8829 8683 10622 10908
+ 1 10616
= 10903 10910
refl 8900
law 10912
subst 10911 5914 17 9351 10913
subst 10904 8903 8684 10909 10914
* 10716 1
+ 55 10619
= 10916 10917
spec 5926 591 5927
spec 10918 17 10919
subst 10902 8900 8684 10915 10920
= 10511 2401
refl 10514
law 10923
subst 10922 1048 8759 10763 10924
subst 10900 8897 8684 10921 10925
refl 10515
law 10927
subst 10899 10514 8684 10926 10928
subst 10845 10846 10774 10898 10929
refl 10516
law 10931
subst 10844 10515 10774 10930 10932
subst 10519 10775 10524 10843 10933
subst 10519 10524 10508 10773 10934
= 1 10518
* 1621 274
s 10937
+ 10938 1
= 10939 1699
imp 10940 89
all 10941
imp 10942 89
+ 1704 10937
= 17 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 89
imp 1696 10952
imp 10953 89
imp 10954 89
imp 254 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
* 1586 584
s 10964
+ 10965 1
= 10966 1770
imp 10967 89
all 10968
imp 10969 89
+ 1775 10964
= 17 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
imp 10978 89
imp 1767 10979
imp 10980 89
imp 10981 89
imp 254 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
+ 1048 127
= 10991 1013
+ 2031 1
= 10993 1013
imp 10994 89
all 10995
imp 10996 89
= 274 0
imp 10997 10998
= 4698 1153
imp 11000 89
all 11001
imp 11002 89
= 5246 1267
= 1012 5360
imp 11005 89
all 11006
imp 11007 89
+ 5365 274
= 17 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11008 11014
imp 11015 89
imp 11016 89
imp 5357 11017
imp 11018 89
imp 11019 89
imp 254 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
* 59 795
= 11029 17
imp 11030 89
imp 1109 11031
imp 11032 89
imp 11033 89
imp 5282 11034
imp 11035 89
imp 11036 89
imp 11028 11037
imp 11038 89
imp 11039 89
imp 11004 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11003 11054
imp 11055 89
imp 10999 11056
imp 11057 89
+ 1697 1
= 11059 1153
imp 11060 89
all 11061
imp 11062 89
= 584 0
imp 11063 11064
= 4715 1621
imp 11066 89
all 11067
imp 11068 89
= 5348 1230
= 1012 5470
imp 11071 89
all 11072
imp 11073 89
+ 5475 274
= 17 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11074 11080
imp 11081 89
imp 11082 89
imp 5467 11083
imp 11084 89
imp 11085 89
imp 254 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
* 59 1004
= 11095 17
imp 11096 89
imp 1109 11097
imp 11098 89
imp 11099 89
imp 5385 11100
imp 11101 89
imp 11102 89
imp 11094 11103
imp 11104 89
imp 11105 89
imp 11070 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11069 11120
imp 11121 89
imp 11065 11122
imp 11123 89
+ 1013 274
= 11125 1153
* 1267 591
s 11127
+ 11128 1
= 11129 3498
imp 11130 89
all 11131
imp 11132 89
+ 3503 11127
= 17 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11141 89
imp 3495 11142
imp 11143 89
imp 11144 89
imp 254 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
* 10511 1
* 11154 584
= 11155 10512
imp 10381 11156
imp 10990 11157
imp 11153 11158
imp 11126 11159
imp 11124 11160
+ 1768 1
= 11162 1621
imp 11163 89
all 11164
imp 11165 89
= 591 0
imp 11166 11167
= 5453 1586
imp 11169 89
all 11170
imp 11171 89
= 5458 3488
= 169 8567
imp 11174 89
all 11175
imp 11176 89
imp 11177 924
all 11178
all 11179
s 5350
* 11181 5
s 11182
= 1012 11183
imp 11184 89
all 11185
imp 11186 89
* 1 11183
+ 11188 274
= 17 11189
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 11187 11194
imp 11195 89
imp 11196 89
imp 11180 11197
imp 11198 89
imp 11199 89
imp 254 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
* 59 1145
= 11209 17
imp 11210 89
imp 1109 11211
imp 11212 89
imp 11213 89
imp 5495 11214
imp 11215 89
imp 11216 89
imp 11208 11217
imp 11218 89
imp 11219 89
imp 11173 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11172 11234
imp 11235 89
imp 11168 11236
imp 11237 89
+ 1153 584
= 11239 1621
* 1230 762
s 11241
+ 11242 1
= 11243 6690
imp 11244 89
all 11245
imp 11246 89
+ 6695 11241
= 17 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 11255 89
imp 6687 11256
imp 11257 89
imp 11258 89
imp 254 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
* 59 591
= 11268 10937
imp 9915 11269
imp 3523 11270
imp 11267 11271
imp 11240 11272
imp 11238 11273
all 11274
+ 3496 1
= 11276 1586
imp 11277 89
all 11278
imp 11279 89
= 762 0
imp 11280 11281
= 8349 1267
imp 11283 89
all 11284
imp 11285 89
+ 3488 112
= 11287 4995
s 8449
= 169 11289
imp 11290 89
all 11291
imp 11292 89
imp 11293 924
all 11294
all 11295
s 5460
* 11297 5
s 11298
= 1012 11299
imp 11300 89
all 11301
imp 11302 89
* 1 11299
+ 11304 274
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11303 11310
imp 11311 89
imp 11312 89
imp 11296 11313
imp 11314 89
imp 11315 89
imp 254 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
= 634 11183
imp 11325 89
all 11326
imp 11327 89
+ 11188 127
= 17 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11328 11334
imp 11335 89
imp 11336 89
imp 11180 11337
imp 11338 89
imp 11339 89
imp 254 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
* 59 1266
= 11349 17
imp 11350 89
imp 1109 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 11324 11357
imp 11358 89
imp 11359 89
imp 11288 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11286 11374
imp 11375 89
imp 11282 11376
imp 11377 89
+ 1621 591
= 11379 1586
= 1012 5257
imp 11381 89
all 11382
imp 11383 89
+ 5262 274
= 17 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11384 11390
imp 11391 89
imp 11392 89
imp 5254 11393
imp 11394 89
imp 11395 89
imp 254 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 10437 1296
imp 6715 11405
imp 11404 11406
imp 11380 11407
imp 11378 11408
all 11409
all 11410
+ 6688 1
= 11412 1267
imp 11413 89
all 11414
imp 11415 89
= 795 0
imp 11416 11417
= 8436 1230
imp 11419 89
all 11420
imp 11421 89
+ 4995 112
= 11423 5101
s 8559
= 169 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 924
all 11430
all 11431
s 8567
* 11433 5
s 11434
= 1012 11435
imp 11436 89
all 11437
imp 11438 89
* 1 11435
+ 11440 274
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11439 11446
imp 11447 89
imp 11448 89
imp 11432 11449
imp 11450 89
imp 11451 89
imp 254 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
= 634 11299
imp 11461 89
all 11462
imp 11463 89
+ 11304 127
= 17 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
imp 11472 89
imp 11296 11473
imp 11474 89
imp 11475 89
imp 254 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
* 59 1229
= 11485 17
imp 11486 89
imp 1109 11487
imp 11488 89
imp 11489 89
imp 11484 11490
imp 11491 89
imp 11492 89
imp 11460 11493
imp 11494 89
imp 11495 89
imp 11424 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11422 11510
imp 11511 89
imp 11418 11512
imp 11513 89
imp 1109 11030
imp 5282 11515
imp 11028 11516
imp 11004 11517
imp 11514 11518
all 11519
all 11520
all 11521
+ 5255 1
= 11523 1230
imp 11524 89
all 11525
imp 11526 89
imp 11527 1212
= 8548 3488
imp 11529 89
all 11530
imp 11531 89
+ 5101 112
= 11533 5350
v n22
s 11535
= 169 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 924
all 11541
all 11542
s 11289
* 11544 5
s 11545
= 1012 11546
imp 11547 89
all 11548
imp 11549 89
* 1 11546
+ 11551 274
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11550 11557
imp 11558 89
imp 11559 89
imp 11543 11560
imp 11561 89
imp 11562 89
imp 254 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
= 634 11435
imp 11572 89
all 11573
imp 11574 89
+ 11440 127
= 17 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11575 11581
imp 11582 89
imp 11583 89
imp 11432 11584
imp 11585 89
imp 11586 89
imp 254 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 1300
imp 11596 89
imp 11597 89
imp 11571 11598
imp 11599 89
imp 11600 89
imp 11534 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11532 11615
imp 11616 89
imp 11528 11617
imp 11618 89
imp 5385 1553
imp 11094 11620
imp 11070 11621
imp 11619 11622
all 11623
all 11624
all 11625
all 11626
+ 5358 1
= 11628 584
imp 11629 89
all 11630
imp 11631 89
imp 11632 1212
= 1214 4995
imp 11634 89
all 11635
imp 11636 89
= 1219 5460
v n23
s 11639
= 169 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 924
all 11645
all 11646
s 11425
* 11648 5
s 11649
= 1012 11650
imp 11651 89
all 11652
imp 11653 89
* 1 11650
+ 11655 274
= 17 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11654 11661
imp 11662 89
imp 11663 89
imp 11647 11664
imp 11665 89
imp 11666 89
imp 254 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 1303
imp 11676 89
imp 11677 89
imp 11638 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11637 11692
imp 11693 89
imp 11633 11694
imp 11695 89
= 1143 3488
imp 11208 1554
imp 11697 11698
imp 11696 11699
all 11700
all 11701
all 11702
all 11703
all 11704
spec 1563 1013 3636
spec 11705 1048 11706
spec 11627 274 11707
spec 11522 127 11708
spec 11411 10511 11709
spec 11275 10514 11710
spec 11161 5 11711
mp 11058 11712 3636
= 11125 1
+ 591 127
s 11715
+ 762 274
s 11717
= 11718 193
refl 11716
law 11720
subst 11719 11715 762 3636 11721
+ 127 591
+ 51 11723
= 1 11718
= 11718 1
+ 11723 51
+ 274 762
+ 11728 51
= 11729 1
+ 127 8759
spec 6982 591 6988
+ 127 3062
+ 274 3220
= 11734 2248
refl 11733
law 11736
subst 11735 3062 8759 10745 11737
+ 11728 1
+ 274 4269
= 11739 11740
+ 4865 1
= 11742 6983
all 11743
spec 23 127 3636
spec 11744 591 11745
spec 11741 51 11746
subst 11730 11733 11731 11738 11747
subst 11730 11731 11724 11732 11748
s 11723
= 1 11729
+ 11723 0
s 11752
+ 11728 0
s 11754
= 11755 193
add0 11723
law 11757
refl 11753
law 11759
subst 11756 11752 11723 11758 11760
addS 11723 0
law 11762
subst 11730 11753 11750 11761 11763
refl 11727
law 11765
subst 11751 11727 11750 11764 11766
spec 10743 127 10744
subst 11719 11715 11723 11768 11721
subst 11726 11750 11727 11767 11769
subst 11726 11727 11724 11749 11770
subst 11725 11716 11724 11771 11721
+ 8759 127
+ 10716 274
= 11774 1
+ 51 11715
+ 51 11717
= 11777 231
refl 11776
law 11779
subst 11778 11715 11723 11768 11780
+ 10716 1
+ 51 4269
= 11782 11783
+ 5906 1
+ 51 8
= 11785 11786
all 11787
spec 23 51 3636
spec 11788 591 11789
spec 11784 127 11790
subst 11775 11776 11724 11781 11791
= 11125 6973
refl 10991
law 11794
subst 11793 1048 8759 10763 11795
subst 11714 11773 11724 11792 11796
subst 11714 11724 11716 11772 11797
subst 11714 11716 1013 11722 11798
mp 10992 11713 11799
= 3330 1588
imp 11801 89
all 11802
imp 11803 89
+ 1593 584
= 17 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 11804 11810
imp 11811 89
imp 11812 89
imp 1585 11813
imp 11814 89
imp 11815 89
imp 254 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
= 737 1269
imp 11825 89
all 11826
imp 11827 89
+ 1274 112
= 17 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
imp 11836 89
imp 1265 11837
imp 11838 89
imp 11839 89
imp 254 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
* 1267 112
s 11849
+ 11850 1
= 11851 3498
imp 11852 89
all 11853
imp 11854 89
+ 3503 11849
= 17 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11855 11861
imp 11862 89
imp 11863 89
imp 3495 11864
imp 11865 89
imp 11866 89
imp 254 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11848 11875
spec 984 762 3636
spec 11876 112 11877
mp 11824 11878 3636
mp 10990 11800 11879
= 737 1588
imp 11881 89
all 11882
imp 11883 89
+ 1593 112
= 17 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11884 11890
imp 11891 89
imp 11892 89
imp 1585 11893
imp 11894 89
imp 11895 89
imp 254 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
* 1586 112
s 11905
+ 11906 1
= 11907 1770
imp 11908 89
all 11909
imp 11910 89
+ 1775 11905
= 17 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11911 11917
imp 11918 89
imp 11919 89
imp 1767 11920
imp 11921 89
imp 11922 89
imp 254 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11904 11931
spec 984 591 3636
spec 11932 17 11933
mp 1906 11934 3636
mp 10963 11880 11935
mp 1075 11936 3636
subst 10936 10516 10511 11937 10932
subst 10513 10516 10508 10935 11938
* 1153 1
= 10509 11940
= 11715 762
imp 7765 11064
imp 4310 11100
imp 11944 89
imp 11945 89
imp 7795 11946
imp 11947 89
imp 11948 89
imp 7771 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 7770 11963
imp 11964 89
imp 11943 11965
imp 11966 89
imp 8277 11167
imp 5022 11214
imp 11969 89
imp 11970 89
imp 7866 11971
imp 11972 89
imp 11973 89
imp 8283 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 8282 11988
imp 11989 89
imp 11968 11990
imp 11991 89
= 11717 795
= 1207 1269
imp 11994 89
all 11995
imp 11996 89
+ 1274 591
= 17 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
imp 12005 89
imp 1265 12006
imp 12007 89
imp 12008 89
imp 254 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
* 328 591
= 12018 127
imp 10381 12019
imp 11824 12020
imp 12017 12021
imp 11993 12022
imp 11992 12023
imp 8353 11281
imp 5128 11354
imp 12026 89
imp 12027 89
imp 8394 12028
imp 12029 89
imp 12030 89
imp 8359 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 8358 12045
imp 12046 89
imp 12025 12047
imp 12048 89
+ 795 584
= 12050 1004
= 4698 1232
imp 12052 89
all 12053
imp 12054 89
+ 1237 762
= 17 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12055 12061
imp 12062 89
imp 12063 89
imp 1228 12064
imp 12065 89
imp 12066 89
imp 254 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
= 1295 274
imp 9915 12076
imp 1294 12077
imp 12075 12078
imp 12051 12079
imp 12049 12080
all 12081
imp 8440 11417
imp 8507 11490
imp 12084 89
imp 12085 89
imp 8483 12086
imp 12087 89
imp 12088 89
imp 8448 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 8446 12103
imp 12104 89
imp 12083 12105
imp 12106 89
+ 1004 591
= 12108 1145
imp 10437 11030
imp 2786 12110
imp 7725 12111
imp 12109 12112
imp 12107 12113
all 12114
all 12115
= 8548 1266
imp 12117 89
all 12118
imp 12119 89
= 1004 0
imp 12120 12121
+ 1266 1
= 12123 1229
imp 12124 89
all 12125
imp 12126 89
+ 1221 112
= 12128 4276
= 634 8458
imp 12130 89
all 12131
imp 12132 89
+ 8463 127
= 17 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 12141 89
imp 8456 12142
imp 12143 89
imp 12144 89
imp 254 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
* 59 1258
= 12154 17
imp 12155 89
imp 1109 12156
imp 12157 89
imp 12158 89
imp 12153 12159
imp 12160 89
imp 12161 89
imp 8594 12162
imp 12163 89
imp 12164 89
imp 12129 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12127 12179
imp 12180 89
imp 12122 12181
imp 12182 89
imp 1109 11096
imp 4310 12184
imp 7795 12185
imp 7771 12186
imp 12183 12187
all 12188
all 12189
all 12190
+ 3488 1
= 12192 1229
imp 12193 89
all 12194
imp 12195 89
imp 12196 1212
+ 1229 1
= 12198 1258
imp 12199 89
all 12200
imp 12201 89
+ 4276 112
= 12203 4987
= 169 11535
imp 12205 89
all 12206
imp 12207 89
imp 12208 924
all 12209
all 12210
* 11289 5
s 12212
= 1012 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 274
= 17 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12226 89
imp 12211 12227
imp 12228 89
imp 12229 89
imp 254 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
= 634 8569
imp 12239 89
all 12240
imp 12241 89
+ 8574 127
= 17 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
imp 12250 89
imp 8566 12251
imp 12252 89
imp 12253 89
imp 254 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 1300
imp 12263 89
imp 12264 89
imp 12238 12265
imp 12266 89
imp 12267 89
imp 12204 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12202 12282
imp 12283 89
imp 12197 12284
imp 12285 89
imp 5022 1553
imp 7866 12287
imp 8283 12288
imp 12286 12289
all 12290
all 12291
all 12292
all 12293
+ 4995 1
= 12295 584
imp 12296 89
all 12297
imp 12298 89
imp 12299 1212
= 1214 1221
imp 12301 89
all 12302
imp 12303 89
= 1219 5093
= 169 11639
imp 12306 89
all 12307
imp 12308 89
imp 12309 924
all 12310
all 12311
* 11425 5
s 12313
= 1012 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 274
= 17 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
imp 12327 89
imp 12312 12328
imp 12329 89
imp 12330 89
imp 254 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 1303
imp 12340 89
imp 12341 89
imp 12305 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12304 12356
imp 12357 89
imp 12300 12358
imp 12359 89
= 1143 1258
imp 8394 1554
imp 12361 12362
imp 12360 12363
all 12364
all 12365
all 12366
all 12367
all 12368
spec 1563 762 3636
spec 12369 591 12370
spec 12294 584 12371
spec 12191 127 12372
spec 12116 112 12373
spec 12082 17 12374
spec 12024 5 12375
mp 11967 12376 3636
mp 11942 12377 3636
mp 11824 12378 3636
mp 1906 12379 3636
mp 1075 12380 3636
refl 10507
law 12382
subst 11941 8709 112 12381 12383
subst 10510 10511 10508 11939 12384
* 17 10530
* 5 12386
+ 8677 12387
= 1 10509
* 10716 8677
+ 51 795
* 112 591
* 17 12392
* 12391 12393
= 12394 1
* 51 8677
* 762 8677
+ 12396 12397
* 51 12393
* 795 12393
+ 12399 12400
= 12401 1
+ 8677 12397
+ 12393 12400
+ 12393 1
= 12404 12405
= 12400 1
* 762 4532
* 5 12408
* 795 12392
* 17 12410
= 12411 70
= 12410 1
* 17 10798
* 795 591
* 112 12415
= 12416 328
* 795 1
* 1 795
= 12418 12419
spec 66 762 3636
spec 12420 584 12421
refl 12414
law 12423
subst 12417 10798 10530 12422 12424
* 10627 584
* 112 795
* 12427 1
* 112 12418
= 12428 12429
spec 8727 762 8728
spec 12430 584 12431
* 4703 584
* 795 112
* 12434 591
= 12435 8711
spec 12420 17 12421
refl 12433
law 12438
subst 12436 4703 10627 12437 12439
= 1 12435
* 12434 1
* 795 328
= 12442 12443
* 1004 5
* 12445 1
* 1004 59
= 12446 12447
all 12448
spec 86 762 3636
spec 12449 17 12450
spec 12444 584 12451
subst 12441 12433 12408 12452 12439
subst 12413 12433 12426 12440 12453
subst 12413 12426 12414 12432 12454
subst 12413 12414 12386 12425 12455
refl 12409
law 12457
subst 12412 12408 12386 12456 12458
* 2371 4532
* 17 795
* 12461 1
* 17 12418
= 12462 12463
spec 8705 762 8706
spec 12464 4532 12465
* 8840 4532
* 4720 12392
* 1 12392
= 12468 12469
spec 12420 5 12421
refl 12467
law 12472
subst 12470 8840 2371 12471 12473
= 1 12468
* 4720 1
* 795 70
= 12476 12477
spec 12449 5 12450
spec 12478 4532 12479
subst 12475 12467 12397 12480 12473
subst 12407 12467 12460 12474 12481
subst 12407 12460 12409 12466 12482
subst 12407 12409 12387 12459 12483
refl 12403
law 12485
subst 12406 12397 12387 12484 12486
+ 1 12400
= 12401 12488
spec 56 8677 3636
refl 12398
law 12491
subst 12489 12396 8677 12490 12492
subst 12402 12403 12388 12487 12493
* 12391 1
+ 55 12418
= 12495 12496
spec 5926 762 5927
spec 12497 8677 12498
subst 12395 12398 12388 12494 12499
* 10716 8709
* 12391 8710
= 12502 12495
= 8710 1
subst 12504 8698 8677 8708 8718
refl 12501
law 12506
subst 12503 8709 8677 12505 12507
* 1 8710
= 10509 12509
= 1153 1
+ 1 795
= 4980 12512
spec 15 762 3636
spec 12513 51 12514
= 1 3109
= 3109 1
+ 795 0
s 12518
= 12519 193
add0 762
law 12521
refl 10750
law 12523
subst 12520 10749 762 12522 12524
addS 762 0
law 12526
subst 12517 10750 1013 12525 12527
refl 3220
law 12529
subst 12516 3220 1013 12528 12530
subst 12511 3220 10716 12515 12531
subst 12510 1013 10716 12532 12383
subst 10510 12501 12390 12508 12533
subst 10510 12390 12388 12500 12534
subst 12389 10507 12388 12535 12383
* 10531 5915
* 591 795
+ 591 12538
* 12539 8693
= 12540 1
* 10530 5915
+ 8801 12542
* 12538 8693
+ 8804 12544
= 12545 1
+ 8677 12542
+ 12393 12544
= 12548 12405
= 12544 1
* 5 10627
* 584 12551
* 17 12427
* 591 12553
= 12554 1
* 584 10627
* 5 12556
* 591 12427
* 17 12558
= 12559 70
= 12558 1
* 4532 762
* 12392 1
* 112 8814
= 12563 12564
spec 8727 584 8728
spec 12565 762 12566
* 4390 762
* 4401 795
= 12569 12419
refl 12568
law 12571
subst 12570 4390 4532 8817 12572
= 1 12569
* 4401 1
* 591 328
= 12575 12576
spec 8844 17 8845
spec 12577 762 12578
subst 12574 12568 12556 12579 12572
subst 12561 12568 12562 12573 12580
subst 12561 12562 12386 12567 12581
refl 12557
law 12583
subst 12560 12556 12386 12582 12584
* 2327 10627
spec 8824 10627 8825
* 8827 10627
* 8829 12427
* 1 12427
= 12589 12590
refl 12588
law 12592
subst 12591 8827 2327 8832 12593
= 1 12589
spec 8839 10627 8846
subst 12595 12588 12552 12596 12593
subst 12555 12588 12586 12594 12597
subst 12555 12586 12557 12587 12598
subst 12555 12557 12387 12585 12599
* 762 5915
* 584 12601
* 795 8693
* 591 12603
= 12604 8814
= 12603 1
* 5 4703
* 17 12434
= 12608 70
refl 12607
law 12610
subst 12609 4703 10627 12437 12611
* 2371 17
spec 12464 17 12465
* 8840 17
* 4720 112
= 12616 2401
refl 12615
law 12618
subst 12617 8840 2371 12471 12619
= 1 12616
spec 12478 17 12479
subst 12621 12615 12601 12622 12619
subst 12606 12615 12613 12620 12623
subst 12606 12613 12607 12614 12624
subst 12606 12607 12551 12612 12625
refl 12602
law 12627
subst 12605 12601 12551 12626 12628
* 12538 1
* 591 12418
= 12630 12631
spec 8844 762 8845
spec 12632 5915 12633
subst 12550 12602 12552 12629 12634
subst 12550 12552 12387 12600 12635
refl 12547
law 12637
subst 12549 12542 12387 12636 12638
+ 1 12544
= 12545 12640
refl 12543
law 12642
subst 12641 8801 8677 8851 12643
subst 12546 12547 12388 12639 12644
* 12539 1
+ 8814 12630
= 12646 12647
+ 762 5
* 12649 1
+ 10619 59
= 12650 12651
all 12652
spec 80 584 3636
spec 12653 10530 12654
spec 12648 5915 12655
subst 12541 12543 12388 12645 12656
* 10531 69
* 12539 421
= 12659 12646
refl 12658
law 12661
subst 12660 69 5915 8715 12662
= 10505 8874
= 10486 1
* 10716 584
* 12391 591
= 12667 1
* 51 584
+ 12669 10798
* 51 591
+ 12671 12415
= 12672 1
+ 584 10798
+ 591 12415
= 12675 2756
refl 12674
law 12677
subst 12676 10798 10530 12422 12678
+ 1 12415
= 12672 12680
spec 56 584 3636
refl 12670
law 12683
subst 12681 12669 584 12682 12684
subst 12673 12674 10531 12679 12685
spec 12497 584 12498
subst 12668 12670 10531 12686 12687
= 10486 8711
refl 10480
law 12690
subst 12689 1013 10716 12532 12691
subst 12665 12666 10531 12688 12692
* 10480 69
refl 12694
law 12695
subst 12664 10480 10531 12693 12696
subst 10506 12658 12537 12663 12697
subst 10506 12537 12388 12657 12698
subst 10506 12388 10507 12536 12699
subst 10506 10507 10508 12385 12700
subst 10504 69 193 3636 12701
mp 10485 10501 12702
mp 10482 3636 12703
intro 12704
gen 12705
mp 10396 10479 12706
intro 12707
dne 12708
mp 10393 3636 12709
intro 12710
gen 12711
mp 8056 8057 12712
intro 12713
dne 12714
mp 10390 3636 12715
intro 12716
gen 12717
mp 10383 10384 12718
intro 12719
dne 12720
mp 10387 3636 12721
intro 12722
gen 12723
mp 10383 10384 12724
intro 12725
dne 12726
mp 10370 3636 12727
intro 12728
gen 12729
mp 1879 10369 12730
intro 12731
dne 12732
mp 3039 3636 12733
intro 12734
= 643 9981
= 1 17
imp 2564 191
imp 1570 12738
imp 4417 191
= 25 584
imp 12741 89
all 12742
imp 12743 89
= 1143 795
imp 3364 1845
imp 12746 89
imp 12747 89
imp 12745 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12744 12762
imp 12763 89
imp 12740 12764
imp 12765 89
imp 12766 191
imp 4417 12767
all 12768
spec 1870 112 3636
spec 12769 17 12770
spec 12739 5 12771
mp 1875 12772 3636
mp 1954 12773 3636
refl 5
law 12775
subst 12737 5 0 12774 12776
* 633 0
= 12778 10055
imp 10054 191
imp 1758 12780
= 10081 17
imp 12782 89
all 12783
imp 12784 89
imp 12785 191
= 25 861
imp 12787 89
all 12788
imp 12789 89
= 1143 1153
imp 10115 1845
imp 12792 89
imp 12793 89
imp 12791 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12790 12808
imp 12809 89
imp 12786 12810
imp 12811 89
imp 12812 191
imp 12785 12813
all 12814
spec 1870 373 3636
spec 12815 168 12816
spec 12781 1 12817
= 1754 6
imp 12819 89
all 12820
imp 12821 89
imp 3904 12822
spec 175 373 3636
spec 12823 17 12824
mp 1875 12825 3636
mp 2087 12818 12826
mp 3036 12827 3636
subst 5675 1 0 12828 5712
= 12778 1
* 0 168
* 0 373
= 1 12832
= 12832 1
* 0 7585
spec 49 7585 3636
= 12832 48
refl 12831
law 12838
subst 12837 168 7585 7626 12839
subst 12834 12835 0 12836 12840
subst 12833 12831 0 12841 12839
* 6590 0
mul0 6590
law 12844
= 12778 7653
* 373 0
refl 12847
law 12848
subst 12846 373 6590 6613 12849
subst 12830 12843 0 12845 12850
subst 12830 0 12831 12842 12851
subst 12779 0 1 12829 12852
subst 12736 0 5 12777 12853
mp 3039 3636 12854
intro 12855
mp 10364 12735 12856
intro 12857
dne 12858
intro 12859
intro 12860
gen 12861
gen 12862
gen 12863
gen 12864
mp 3045 10363 12865
intro 12866
imp 565 316
= 113 51
imp 12869 89
all 12870
imp 12871 89
imp 12872 191
imp 12873 89
imp 12868 12874
imp 12875 89
imp 12876 89
all 12877
= 25 127
imp 12879 89
all 12880
imp 12881 89
imp 12882 351
= 128 17
imp 12884 89
all 12885
imp 12886 89
imp 12887 191
imp 12888 89
imp 12883 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
spec 998 5 3636
spec 12894 51 12895
= 5 51
= 737 0
imp 12898 89
all 12899
imp 12900 89
imp 12901 191
= 2 112
imp 12903 89
all 12904
imp 12905 89
= 1343 584
imp 1180 2585
imp 12908 89
imp 12909 89
imp 12907 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12906 12924
imp 12925 89
imp 12902 12926
imp 12927 89
imp 12928 2890
imp 12929 89
imp 12930 89
imp 1392 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
spec 2619 1 3636
spec 2618 5 12940
= 231 6600
imp 12942 89
all 12943
imp 12944 89
= 231 7612
imp 12945 12946
+ 6600 1
= 12948 51
imp 12949 89
all 12950
imp 12951 89
imp 12952 191
imp 12953 89
imp 12947 12954
imp 12955 89
imp 5654 2890
imp 12957 89
imp 12958 89
imp 1392 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 5695 2528
imp 12968 89
imp 12969 89
imp 1392 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 2959 89
all 12979
imp 12980 89
imp 12981 12942
+ 2958 1
= 12983 51
imp 12984 89
all 12985
imp 12986 89
imp 12987 191
imp 12988 89
imp 12982 12989
imp 12990 89
imp 12928 2528
imp 12992 89
imp 12993 89
imp 1392 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 12991 13002
imp 12978 13003
= 231 10749
imp 13005 89
all 13006
imp 13007 89
imp 13008 5677
+ 10749 1
= 13010 51
imp 13011 89
all 13012
imp 13013 89
imp 13014 191
imp 13015 89
imp 13009 13016
imp 13017 89
imp 13018 2995
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 2890
imp 13024 89
imp 13025 89
imp 1392 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 2969 12939
imp 13034 13035
all 13036
= 231 12050
imp 13038 89
all 13039
imp 13040 89
= 231 11717
imp 13041 13042
+ 12050 1
= 13044 51
imp 13045 89
all 13046
imp 13047 89
imp 13048 191
imp 13049 89
imp 13043 13050
imp 13051 89
imp 13052 2883
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 2890
imp 13058 89
imp 13059 89
imp 1075 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
= 231 1881
imp 13069 89
all 13070
imp 13071 89
+ 274 17
= 231 13073
imp 13072 13074
+ 1881 1
= 13076 51
imp 13077 89
all 13078
imp 13079 89
imp 13080 191
imp 13081 89
imp 13075 13082
imp 13083 89
imp 13084 2946
imp 13068 13085
all 13086
all 13087
spec 2951 17 3636
spec 13088 0 13089
spec 13037 5 13090
spec 13004 1 13091
mp 12967 13092 3636
imp 235 7149
= 8 51
imp 13095 89
all 13096
imp 13097 89
imp 13098 1571
imp 13099 89
imp 13094 13100
imp 13101 89
= 1 6600
refl 7612
law 13104
subst 13103 7612 17 7616 13105
subst 13102 17 7612 13106 3636
mp 12956 13093 13107
mp 12939 12941 13108
mp 12897 3636 13109
intro 13110
gen 13111
mp 12878 12896 13112
intro 13113
dne 13114
intro 13115
gen 13116
gen 13117
mp 3014 12867 13118
intro 13119
= 634 584
imp 13121 89
all 13122
imp 13123 89
imp 13124 191
= 1214 127
imp 13126 89
all 13127
imp 13128 89
= 1219 591
imp 1906 2505
imp 13131 89
imp 13132 89
imp 13130 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13129 13147
imp 13148 89
imp 13125 13149
imp 13150 89
imp 13151 2528
imp 13152 89
imp 13153 89
imp 1204 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 2888 89
all 13163
imp 6932 2192
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
spec 2201 127 3636
spec 13172 112 13173
= 1012 591
imp 13175 89
all 13176
imp 13177 89
imp 13178 191
= 2756 274
imp 13180 89
all 13181
imp 13182 89
= 2761 762
imp 1613 6240
imp 13185 89
imp 13186 89
imp 13184 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13183 13201
imp 13202 89
imp 13179 13203
imp 13204 89
imp 13205 5417
imp 13206 89
imp 13207 89
imp 1930 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
= 127 70
imp 13217 89
imp 13151 13218
imp 13219 89
imp 13220 89
imp 1040 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
spec 13214 5 3636
spec 13224 1 3636
mp 1075 3636 3636
= 7585 1796
imp 2231 13230
imp 2238 2655
imp 13232 89
imp 13231 13233
imp 13234 89
imp 2754 2655
imp 1368 8926
imp 13237 89
imp 13238 89
imp 2762 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 2760 13253
imp 13254 89
imp 13236 13255
imp 13256 89
imp 13257 89
imp 2750 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 2848 2882
imp 13263 13264
imp 4267 2655
imp 4310 2663
imp 13267 89
imp 13268 89
imp 1368 13269
imp 13270 89
imp 13271 89
imp 4275 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 4273 13286
imp 13287 89
imp 13266 13288
imp 13289 89
imp 13290 89
imp 4263 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 2750 2810
imp 13296 13297
all 13298
+ 1004 127
= 231 13300
imp 13301 89
all 13302
imp 13303 89
= 231 1219
imp 13304 13305
+ 13300 1
= 13307 51
imp 13308 89
all 13309
imp 13310 89
imp 13311 191
imp 13312 89
imp 13306 13313
imp 13314 89
imp 13315 2688
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13305 89
all 13321
imp 13322 89
= 231 5575
imp 13323 13324
+ 1219 1
= 13326 51
imp 13327 89
all 13328
imp 13329 89
imp 13330 191
imp 13331 89
imp 13325 13332
imp 13333 89
imp 13334 2191
imp 13320 13335
all 13336
all 13337
spec 2698 274 3636
spec 13338 127 13339
spec 13299 1 13340
spec 13265 17 13341
mp 2888 13342 3636
mp 13235 13343 3636
mp 2935 3636 13344
imp 4340 5417
imp 13346 89
imp 13347 89
imp 1930 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 5052 8309
imp 13357 89
imp 13358 89
imp 1648 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 2816 13217
imp 1040 13368
imp 13367 13369
imp 5158 8420
imp 13371 89
imp 13372 89
imp 2278 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 4340 5416
imp 1930 13382
imp 13381 13383
all 13384
= 231 7194
imp 13386 89
all 13387
imp 13388 89
imp 13389 5067
+ 7194 1
= 13391 51
imp 13392 89
all 13393
imp 13394 89
imp 13395 191
imp 13396 89
imp 13390 13397
imp 13398 89
= 7 1145
imp 13400 89
all 13401
imp 13402 89
imp 13403 1571
= 8442 5
imp 13405 89
all 13406
imp 13407 89
= 8447 127
imp 8507 1654
imp 13410 89
imp 13411 89
imp 1368 13412
imp 13413 89
imp 13414 89
imp 13409 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13408 13429
imp 13430 89
imp 13404 13431
imp 13432 89
imp 13433 89
imp 13399 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 2528
imp 13440 89
imp 13441 89
imp 1294 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 5052 2309
imp 1648 13451
imp 13450 13452
all 13453
all 13454
+ 1229 591
= 231 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 5174
+ 13456 1
= 13462 51
imp 13463 89
all 13464
imp 13465 89
imp 13466 191
imp 13467 89
imp 13461 13468
imp 13469 89
imp 13470 2811
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 2528
imp 13476 89
imp 13477 89
imp 1204 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 5179 89
all 13487
imp 13488 89
imp 13489 13301
+ 5178 1
= 13491 51
imp 13492 89
all 13493
imp 13494 89
imp 13495 191
imp 13496 89
imp 13490 13497
imp 13498 89
imp 13499 2303
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 2309
imp 2226 13505
imp 13486 13506
all 13507
all 13508
all 13509
spec 2834 274 3636
spec 13510 127 13511
spec 13455 112 13512
spec 13385 5 13513
spec 13370 1 13514
mp 13356 13515 3636
mp 1075 13516 3636
mp 2888 13517 3636
mp 2889 13345 13518
intro 13519
mp 2937 13229 13520
intro 13521
mp 2940 13228 13522
intro 13523
mp 13226 13227 13524
intro 13525
mp 13216 3636 13526
intro 13527
gen 13528
mp 13164 13174 13529
intro 13530
dne 13531
mp 13162 3636 13532
intro 13533
gen 13534
mp 8056 8057 13535
intro 13536
dne 13537
intro 13538
intro 13539
gen 13540
gen 13541
gen 13542
gen 13543
mp 2952 13120 13544
intro 13545
= 112 69
= 127 421
* 127 112
= 64 13549
= 3330 1015
imp 13551 89
all 13552
imp 13553 89
+ 1020 584
= 17 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13554 13560
imp 13561 89
imp 13562 89
imp 1011 13563
imp 13564 89
imp 13565 89
imp 254 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 9915 5671
imp 1180 13575
imp 10437 104
imp 1648 13577
all 13578
spec 1551 274 3636
spec 13579 5 13580
spec 13576 112 13581
mp 1204 13582 3636
mp 13574 13583 3636
subst 12737 5 112 13584 12776
= 8747 13549
= 112 0
imp 2754 13587
= 11268 17
imp 13589 89
imp 1109 13590
imp 13591 89
imp 13592 89
imp 2786 13593
imp 13594 89
imp 13595 89
imp 1368 13596
imp 13597 89
imp 13598 89
imp 2762 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 2760 13613
imp 13614 89
imp 13588 13615
imp 13616 89
imp 13617 89
imp 2750 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 4340 104
imp 13296 13624
imp 4978 2655
imp 5022 2663
imp 13627 89
imp 13628 89
imp 1368 13629
imp 13630 89
imp 13631 89
imp 4986 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 4984 13646
imp 13647 89
imp 13626 13648
imp 13649 89
imp 13650 89
imp 4974 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 5052 104
imp 13656 13657
all 13658
+ 1145 127
= 231 13660
imp 13661 89
all 13662
imp 13663 89
= 231 2761
imp 13664 13665
+ 13660 1
= 13667 51
imp 13668 89
all 13669
imp 13670 89
imp 13671 191
imp 13672 89
imp 13666 13673
imp 13674 89
imp 13675 2688
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13675 2722
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 104
imp 13680 13686
all 13687
all 13688
spec 2732 584 3636
spec 13689 274 13690
spec 13659 1 13691
spec 13625 17 13692
mp 2816 13693 3636
mp 13623 13694 3636
subst 5675 1 17 13695 5712
refl 421
law 13697
subst 13586 17 1 13696 13698
subst 13550 112 5 13585 13699
subst 8221 59 421 13700 3636
intro 13701
mp 2527 3636 3636
intro 13703
intro 13704
mp 2817 3636 13705
intro 13706
dne 13707
mp 2527 13702 13708
intro 13709
mp 2816 3636 3636
intro 13711
intro 13712
mp 2817 3636 13713
intro 13714
dne 13715
mp 2816 13710 13716
intro 13717
mp 2818 3636 3636
intro 13719
intro 13720
mp 2820 3636 13721
intro 13722
dne 13723
mp 2818 13718 13724
intro 13725
mp 1204 3636 3636
intro 13727
intro 13728
mp 2820 3636 13729
intro 13730
dne 13731
mp 1204 13726 13732
intro 13733
mp 2821 13734 3636
mp 13548 3636 13735
intro 13736
gen 13737
mp 2823 3636 13738
intro 13739
dne 13740
mp 13547 3636 13741
intro 13742
gen 13743
mp 2826 3636 13744
intro 13745
dne 13746
intro 13747
intro 13748
intro 13749
gen 13750
gen 13751
gen 13752
gen 13753
gen 13754
mp 2835 13546 13755
intro 13756
imp 583 13587
= 2253 274
imp 2278 13593
imp 13760 89
imp 13761 89
imp 1040 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 7999 13779
imp 13780 89
imp 13758 13781
imp 13782 89
imp 583 191
imp 1040 2914
imp 13785 89
imp 13786 89
imp 13759 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 7999 13801
imp 13802 89
imp 13784 13803
imp 13804 89
imp 13805 5887
imp 13783 13806
imp 5974 1571
imp 1180 2861
imp 13809 89
imp 13810 89
imp 5980 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 5979 13825
imp 13826 89
imp 13808 13827
imp 13828 89
imp 6001 104
imp 13829 13830
all 13831
spec 1984 1 3636
spec 1983 112 13833
spec 13832 17 13834
spec 13807 5 13835
mp 2687 13836 3636
imp 2246 2655
imp 2278 2663
imp 13839 89
imp 13840 89
imp 1368 13841
imp 13842 89
imp 13843 89
imp 2254 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 2252 13858
imp 13859 89
imp 13838 13860
imp 13861 89
imp 13862 89
imp 2242 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 2852 13587
imp 1294 13593
imp 13870 89
imp 13871 89
imp 1368 13872
imp 13873 89
imp 13874 89
imp 2858 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 2857 13889
imp 13890 89
imp 13869 13891
imp 13892 89
imp 13893 89
imp 2848 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 2242 13862
imp 13899 13900
all 13265
imp 4180 2688
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 6932 2191
imp 13907 13908
all 13909
all 13910
spec 2698 127 3636
spec 13911 112 13912
spec 13902 5 13913
spec 13901 1 13914
mp 13868 13915 3636
mp 2650 13916 3636
mp 2721 13837 13917
intro 13918
mp 2687 3636 3636
intro 13920
intro 13921
mp 2689 3636 13922
intro 13923
dne 13924
mp 2687 13919 13925
intro 13926
mp 2650 3636 3636
intro 13928
intro 13929
mp 2689 3636 13930
intro 13931
dne 13932
mp 2650 13927 13933
intro 13934
mp 2690 13935 3636
mp 37 3636 13936
intro 13937
gen 13938
mp 2692 3636 13939
intro 13940
dne 13941
intro 13942
intro 13943
gen 13944
gen 13945
gen 13946
gen 13947
mp 2733 13757 13948
intro 13949
= 169 127
imp 13951 89
all 13952
imp 13953 89
imp 13954 2655
= 1577 274
imp 1040 2666
imp 13957 89
imp 13958 89
imp 13956 13959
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
imp 13970 89
all 13971
imp 13972 89
imp 12887 13973
imp 13974 89
imp 13955 13975
imp 13976 89
imp 2246 13587
imp 1368 13762
imp 13979 89
imp 13980 89
imp 2254 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 2252 13995
imp 13996 89
imp 13978 13997
imp 13998 89
= 5906 1002
imp 2640 14000
imp 2646 1571
imp 14002 89
imp 14001 14003
imp 14004 89
= 5906 1796
imp 2231 14006
imp 2238 1571
imp 14008 89
imp 14007 14009
imp 14010 89
imp 2242 104
imp 14011 14012
= 5906 2227
imp 2838 14014
imp 2844 1571
imp 14016 89
imp 14015 14017
imp 14018 89
imp 2848 104
imp 14019 14020
all 14021
= 18 2739
imp 6519 14023
= 2742 112
imp 14025 89
all 14026
imp 14027 89
imp 14028 1571
imp 14029 89
imp 14024 14030
imp 14031 89
imp 6519 7131
imp 14028 191
imp 14034 89
imp 14033 14035
imp 14036 89
imp 14037 104
imp 14032 14038
all 14039
all 14040
spec 2636 1002 3636
spec 14041 51 14042
spec 14022 1 14043
spec 14013 5 14044
mp 2650 14045 3636
mp 14005 14046 3636
subst 13999 1 5 14047 3636
intro 14048
mp 2687 14049 13925
intro 14050
mp 2650 14051 13933
intro 14052
mp 2690 14053 3636
mp 13977 3636 14054
intro 14055
gen 14056
mp 2692 3636 14057
intro 14058
dne 14059
intro 14060
intro 14061
gen 14062
gen 14063
gen 14064
gen 14065
mp 2699 13950 14066
intro 14067
imp 132 89
= 18 25
= 7606 13
= 112 5
imp 14071 14072
all 14073
spec 46 5 3636
spec 14074 1 14075
spec 44 17 14076
= 2157 1
= 1 135
imp 2252 89
imp 14080 7947
spec 206 112 3636
spec 14081 17 14082
mp 14069 14083 3636
mp 1880 8035 14084
refl 25
law 14086
subst 14079 25 112 14085 14087
mp 2622 3636 3636
intro 14089
intro 14090
mp 2625 3636 14091
intro 14092
dne 14093
mp 1880 14094 14084
subst 14078 112 25 14088 14095
mp 14070 14077 14096
mp 104 3636 14097
intro 14098
mp 2628 3636 3636
intro 14100
intro 14101
mp 2630 3636 14102
intro 14103
dne 14104
mp 132 14105 3636
subst 5675 1 0 14106 5712
mp 2623 3636 3636
intro 14108
intro 14109
mp 2625 3636 14110
intro 14111
dne 14112
mp 132 14113 3636
subst 5671 0 1 14107 14114
mp 104 3636 14115
intro 14116
mp 14069 14099 14117
intro 14118
dne 14119
intro 14120
intro 14121
gen 14122
gen 14123
gen 14124
gen 14125
mp 2637 14068 14126
intro 14127
* 51 51
spec 56 51 3636
imp 258 1341
= 2 17
imp 14132 89
all 14133
imp 14134 89
= 1343 274
imp 1040 1401
imp 14137 89
imp 14138 89
imp 14136 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14135 14153
imp 14154 89
imp 14131 14155
imp 14156 89
= 1012 0
imp 14158 89
all 14159
imp 14160 89
imp 14161 191
= 2 274
imp 14163 89
all 14164
imp 14165 89
= 1343 762
imp 1613 2585
imp 14168 89
imp 14169 89
imp 14167 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14166 14184
imp 14185 89
imp 14162 14186
imp 14187 89
imp 14188 2890
imp 14189 89
imp 14190 89
imp 1392 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
= 5 55
imp 12928 14200
imp 938 14201
imp 14199 14202
= 3330 0
imp 14204 89
all 14205
imp 14206 89
imp 14207 191
= 2 584
imp 14209 89
all 14210
imp 14211 89
= 1343 795
imp 3364 2585
imp 14214 89
imp 14215 89
imp 14213 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14212 14230
imp 14231 89
imp 14208 14232
imp 14233 89
imp 14234 2528
imp 14235 89
imp 14236 89
imp 1392 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 2606 2309
imp 1392 14246
imp 14245 14247
all 14248
= 1207 0
imp 14250 89
all 14251
imp 14252 89
imp 14253 191
= 2 591
imp 14255 89
all 14256
imp 14257 89
= 1343 1004
imp 1257 2585
imp 14260 89
imp 14261 89
imp 14259 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14258 14276
imp 14277 89
imp 14254 14278
imp 14279 89
imp 14280 2528
imp 14281 89
imp 14282 89
imp 1392 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14188 2309
imp 1392 14292
imp 14291 14293
all 14294
all 14295
= 4698 584
imp 14297 89
all 14298
imp 14299 89
imp 14300 191
= 1214 762
imp 14302 89
all 14303
imp 14304 89
= 1219 1145
imp 7725 2505
imp 14307 89
imp 14308 89
imp 14306 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14305 14323
imp 14324 89
imp 14301 14325
imp 14326 89
imp 14327 2528
imp 14328 89
imp 14329 89
imp 1204 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
= 3330 127
imp 14339 89
all 14340
imp 14341 89
imp 14342 191
= 128 584
imp 14344 89
all 14345
imp 14346 89
= 1577 795
imp 3364 2543
imp 14349 89
imp 14350 89
imp 14348 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14347 14365
imp 14366 89
imp 14343 14367
imp 14368 89
imp 14369 2309
imp 2226 14370
imp 14338 14371
all 14372
all 14373
all 14374
spec 2571 5 3636
spec 14375 0 14376
spec 14296 1 14377
spec 14249 51 14378
spec 14203 51 14379
mp 2617 14380 3636
mp 938 14381 3636
spec 1422 5 3636
mp 14157 14382 14383
subst 104 14129 51 14130 14384
intro 14385
gen 14386
gen 14387
mp 2620 14128 14388
intro 14389
imp 1211 2655
imp 1294 2663
imp 14392 89
imp 14393 89
imp 1257 14394
imp 14395 89
imp 14396 89
imp 1220 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 1218 14411
imp 14412 89
imp 14391 14413
imp 14414 89
imp 7695 1571
imp 7725 2789
imp 14417 89
imp 14418 89
imp 7701 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 7700 14433
imp 14434 89
imp 14416 14435
imp 14436 89
imp 7746 104
imp 14437 14438
imp 7816 104
imp 9004 14440
all 14441
imp 9082 191
imp 7866 1958
imp 14444 89
imp 14445 89
imp 9088 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 9087 14460
imp 14461 89
imp 14443 14462
imp 14463 89
imp 14464 104
imp 9109 14465
all 14466
all 14467
spec 1984 584 3636
spec 14468 274 14469
spec 14442 1 14470
spec 14439 17 14471
mp 2526 14472 3636
mp 14415 14473 3636
subst 5675 1 17 14474 5712
subst 13586 17 1 14475 13698
subst 13550 112 5 13585 14476
subst 8221 59 421 14477 3636
intro 14478
mp 2529 3636 13705
intro 14480
dne 14481
mp 2527 14479 14482
intro 14483
mp 2526 3636 3636
intro 14485
intro 14486
mp 2529 3636 14487
intro 14488
dne 14489
mp 2526 14484 14490
intro 14491
mp 2530 3636 3636
intro 14493
intro 14494
mp 2532 3636 14495
intro 14496
dne 14497
mp 2530 14492 14498
intro 14499
mp 2532 3636 13729
intro 14501
dne 14502
mp 1204 14500 14503
intro 14504
mp 2533 14505 3636
mp 13548 3636 14506
intro 14507
gen 14508
mp 2535 3636 14509
intro 14510
dne 14511
mp 13547 3636 14512
intro 14513
gen 14514
mp 2538 3636 14515
intro 14516
dne 14517
intro 14518
intro 14519
intro 14520
gen 14521
gen 14522
gen 14523
gen 14524
gen 14525
mp 2572 14390 14526
intro 14527
imp 2370 235
all 14529
imp 2498 14530
all 14531
imp 2356 235
all 14533
ind 2498
imp 5624 1440
imp 14536 89
imp 14537 89
imp 254 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 1452
spec 2358 5 3636
spec 14547 1 14548
mp 2356 14549 3636
subst 5675 1 51 14550 5712
spec 92 51 3636
subst 235 51 1 14551 14552
intro 14553
gen 14554
mp 14534 14535 14555
= 5 10324
imp 14557 89
imp 4227 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 2463 14563
imp 865 3763
all 14565
all 14566
imp 14567 1467
imp 14568 89
imp 14569 89
imp 254 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 1482 3818
all 14579
all 14580
imp 14581 1501
imp 14582 89
imp 14583 89
imp 254 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
= 5 9192
imp 14593 89
imp 14592 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14578 14599
all 14600
spec 2411 17 3636
spec 14601 5 14602
spec 14564 1 14603
mp 2370 14604 3636
mp 2402 3636 3636
intro 14606
intro 14607
mp 2404 3636 14608
intro 14609
dne 14610
subst 12737 5 2401 14611 12776
spec 326 1 3636
spec 325 112 14613
imp 4227 235
spec 14615 1 3636
mp 2400 3636 3636
intro 14617
intro 14618
mp 2404 3636 14619
intro 14620
dne 14621
mp 2400 14616 14622
mp 235 14614 14623
mp 432 14624 3636
subst 235 2401 5 14612 14625
mp 319 3636 14626
intro 14627
gen 14628
mp 2407 14605 14629
intro 14630
dne 14631
intro 14632
gen 14633
intro 14634
gen 14635
mp 14532 14556 14636
intro 14637
gen 14638
mp 2501 14528 14639
intro 14640
+ 633 17
+ 14642 1
= 14643 135
imp 14644 89
all 14645
imp 14646 89
= 2486 14642
imp 14648 89
all 14649
imp 14650 89
s 1143
+ 14652 1
+ 635 112
= 14653 14654
imp 14655 89
all 14656
imp 14657 89
+ 14654 1
= 14659 5
imp 14660 89
all 14661
imp 14662 89
= 14653 5
imp 14664 89
all 14665
imp 14666 89
imp 14663 14667
imp 14658 14668
+ 584 127
s 14670
+ 14671 1
= 14672 17
imp 14673 89
all 14674
imp 14675 89
= 14672 5
imp 14677 89
all 14678
imp 14679 89
imp 108 14680
imp 14676 14681
all 14682
+ 373 5
s 135
spec 125 14685 3636
spec 14683 14684 14686
spec 14669 25 14687
= 14685 14684
= 2485 1
imp 14690 14667
spec 110 14685 3636
spec 14691 14684 14692
= 1 14642
s 128
= 634 14695
spec 11 112 3636
spec 14696 5 14697
refl 14684
law 14699
subst 14694 14684 14685 14698 14700
mp 14689 14693 14701
mp 14651 14688 14702
= 14659 9322
imp 14704 89
all 14705
imp 14706 89
imp 121 14707
imp 1570 14708
+ 861 17
+ 14710 1
= 14711 547
imp 14712 89
all 14713
imp 14714 89
imp 108 14715
imp 3334 14716
all 14717
+ 1048 17
+ 14719 1
= 14720 135
imp 14721 89
all 14722
imp 14723 89
imp 108 14724
imp 6789 14725
all 14726
all 14727
spec 144 373 3636
spec 14728 17 14729
spec 14718 5 14730
spec 14709 1 14731
mp 1875 14732 3636
mp 108 14733 3636
mp 14647 14703 14734
intro 14735
intro 14736
gen 14737
gen 14738
gen 14739
gen 14740
mp 2496 14641 14741
intro 14742
+ 9979 1
= 14744 148
imp 14745 89
all 14746
imp 14747 89
= 2473 9979
imp 14749 89
all 14750
imp 14751 89
* 274 112
s 14753
+ 14754 1
= 14755 10385
imp 14756 89
all 14757
imp 14758 89
+ 10385 1
= 14760 5
imp 14761 89
all 14762
imp 14763 89
= 14755 5
imp 14765 89
all 14766
imp 14767 89
imp 14764 14768
imp 14759 14769
* 584 127
s 14771
+ 14772 1
= 14773 17
imp 14774 89
all 14775
imp 14776 89
= 14773 5
imp 14778 89
all 14779
imp 14780 89
imp 108 14781
imp 14777 14782
all 14783
s 148
spec 125 14785 3636
spec 14784 3037 14786
spec 14770 70 14787
+ 146 51
+ 14789 1
= 14790 9979
imp 14791 89
all 14792
imp 14793 89
= 2473 14789
imp 14795 89
all 14796
imp 14797 89
+ 14753 51
= 14755 14799
imp 14800 89
all 14801
imp 14802 89
+ 14799 1
= 14804 5
imp 14805 89
all 14806
imp 14807 89
imp 14808 14768
imp 14803 14809
+ 148 51
spec 14784 14811 14786
spec 14810 3037 14812
= 14785 14811
= 2472 1
imp 14815 14768
spec 110 14785 3636
spec 14816 14811 14817
+ 51 2464
= 1 14789
= 14789 1
+ 2464 51
* 17 127
+ 14823 1
+ 1 14823
= 14824 14825
spec 15 2464 3636
spec 14826 51 14827
= 14789 5888
refl 14811
law 14830
subst 14829 148 2464 10327 14831
subst 14821 14822 14819 14828 14832
subst 14820 14811 14819 14833 14831
s 2464
+ 14823 51
= 1 14836
= 14836 1
+ 2464 0
s 14839
+ 14823 0
s 14841
= 14842 193
add0 2464
law 14844
refl 14840
law 14846
subst 14843 14839 2464 14845 14847
addS 2464 0
law 14849
subst 14838 14840 14835 14848 14850
refl 14822
law 14852
subst 14837 14822 14835 14851 14853
= 2472 193
refl 14785
law 14856
subst 14855 148 2464 10327 14857
subst 14815 14835 14822 14854 14858
subst 14815 14822 14819 14828 14859
subst 14815 14819 14811 14834 14860
mp 14814 14818 14861
mp 14798 14813 14862
+ 146 17
+ 14864 1
= 14865 9979
imp 14866 89
all 14867
imp 14868 89
= 14790 14864
imp 14870 89
all 14871
imp 14872 89
+ 14753 112
= 14804 14874
imp 14875 89
all 14876
imp 14877 89
+ 14874 1
= 14879 5
imp 14880 89
all 14881
imp 14882 89
imp 14883 14808
imp 14878 14884
+ 14771 51
+ 14886 1
= 14887 17
imp 14888 89
all 14889
imp 14890 89
= 14887 5
imp 14892 89
all 14893
imp 14894 89
imp 108 14895
imp 14891 14896
all 14897
+ 148 5
spec 125 14811 3636
spec 14898 14899 14900
spec 14885 3037 14901
= 147 146
imp 14903 89
all 14904
imp 14905 89
+ 14753 1
= 14907 14753
imp 14908 89
all 14909
imp 14910 89
+ 14753 5
= 14804 14912
imp 14913 89
all 14914
imp 14915 89
imp 235 14916
imp 14911 14917
+ 14771 1
= 14919 14771
imp 14920 89
all 14921
imp 14922 89
+ 14771 17
+ 14924 1
+ 14771 5
= 14925 14926
imp 14927 89
all 14928
imp 14929 89
imp 108 14930
imp 14923 14931
all 14932
+ 10796 1
= 14934 112
imp 14935 89
all 14936
imp 14937 89
+ 10796 17
+ 14939 1
= 14940 135
imp 14941 89
all 14942
imp 14943 89
imp 108 14944
imp 14938 14945
all 14946
all 14947
spec 144 148 3636
spec 14948 148 14949
spec 14933 51 14950
spec 14918 5 14951
spec 92 148 3636
mp 14906 14952 14953
mp 319 14954 3636
mp 14873 14902 14955
= 14899 3037
= 14864 1
imp 14958 14883
spec 110 14899 3636
spec 14959 3037 14960
+ 2464 5
spec 14826 5 14827
= 14864 42
refl 14899
law 14965
subst 14964 148 2464 10327 14966
subst 14958 14962 10313 14963 14967
subst 14958 10313 3037 10348 14968
mp 14957 14961 14969
mp 14869 14956 14970
mp 14794 14863 14971
mp 14752 14788 14972
= 14760 8723
imp 14974 89
all 14975
imp 14976 89
imp 121 14977
imp 1570 14978
* 861 17
+ 14980 1
= 14981 4421
imp 14982 89
all 14983
imp 14984 89
imp 108 14985
imp 3334 14986
all 14987
+ 10514 1
= 14989 148
imp 14990 89
all 14991
imp 14992 89
imp 108 14993
imp 6789 14994
all 14995
all 14996
spec 157 373 3636
spec 14997 17 14998
spec 14988 5 14999
spec 14979 1 15000
mp 1875 15001 3636
mp 108 15002 3636
mp 14748 14973 15003
intro 15004
intro 15005
intro 15006
gen 15007
gen 15008
gen 15009
gen 15010
mp 2484 14743 15011
intro 15012
* 127 584
s 15014
+ 15015 1
= 15016 2438
imp 15017 89
all 15018
imp 15019 89
+ 2443 15014
= 17 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15020 15026
imp 15027 89
imp 15028 89
imp 2436 15029
imp 15030 89
imp 15031 89
imp 254 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 3849 3763
all 15041
all 15042
imp 15043 3869
imp 15044 89
imp 15045 89
imp 254 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
= 737 3855
imp 15055 89
all 15056
imp 15057 89
+ 3860 112
= 17 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 15058 15064
imp 15065 89
imp 15066 89
imp 15043 15067
imp 15068 89
imp 15069 89
imp 254 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 104
imp 15054 15079
imp 4444 3448
imp 15081 89
imp 15082 89
imp 254 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
= 737 3434
imp 15092 89
all 15093
imp 15094 89
+ 3439 112
= 17 15096
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15095 15101
imp 15102 89
imp 15103 89
imp 4444 15104
imp 15105 89
imp 15106 89
imp 254 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 104
imp 15091 15116
all 15117
imp 1482 3995
all 15119
all 15120
imp 15121 1536
imp 15122 89
imp 15123 89
imp 254 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15121 1501
imp 15133 89
imp 15134 89
imp 254 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 104
imp 15132 15144
all 15145
all 15146
spec 2428 112 3636
spec 15147 168 15148
spec 15118 1 15149
spec 15080 2464 15150
mp 2463 15151 3636
s 12392
+ 15153 1
= 15154 3855
imp 15155 89
all 15156
imp 15157 89
+ 3860 12392
= 17 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15158 15164
imp 15165 89
imp 15166 89
imp 15043 15167
imp 15168 89
imp 15169 89
imp 254 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 4227 15178
s 10549
+ 15180 1
= 15181 874
imp 15182 89
all 15183
imp 15184 89
+ 879 10549
= 17 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 15185 15191
imp 15192 89
imp 15193 89
imp 3821 15194
imp 15195 89
imp 15196 89
imp 254 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 4243 15205
all 15206
spec 902 112 3636
spec 15207 17 15208
spec 15179 5 15209
mp 2423 15210 3636
mp 15040 15152 15211
intro 15212
intro 15213
gen 15214
gen 15215
gen 15216
gen 15217
mp 2471 15013 15218
intro 15219
imp 2463 104
imp 3613 15221
all 15222
all 15223
imp 2427 15224
all 15225
imp 14546 104
imp 5635 15227
all 15228
all 15229
ind 2427
spec 5728 1 5729
mp 14546 15232 3636
subst 5675 1 51 15233 5712
subst 5671 51 1 15234 5731
intro 15235
intro 15236
gen 15237
gen 15238
mp 15230 15231 15239
= 17 10324
imp 15241 89
imp 4227 15242
imp 15243 89
imp 15244 89
all 15245
imp 4471 10455
imp 15247 89
imp 15248 89
imp 254 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 14594
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15078 15262
imp 3821 1467
imp 15264 89
imp 15265 89
imp 254 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
= 5 4435
imp 15275 89
imp 15143 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15274 15281
all 15282
spec 2411 112 3636
spec 15283 17 15284
spec 15263 5 15285
mp 3613 15286 3636
= 17 9192
imp 15288 89
imp 15257 15289
imp 15290 89
imp 15291 89
all 15292
imp 4936 15276
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15115 15298
imp 865 3995
all 15300
all 15301
imp 15302 1467
imp 15303 89
imp 15304 89
imp 254 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 1482 4065
all 15314
all 15315
imp 15316 1501
imp 15317 89
imp 15318 89
imp 254 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
= 5 8711
imp 15328 89
imp 15327 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15313 15334
all 15335
spec 2411 127 3636
spec 15336 112 15337
spec 15299 5 15338
mp 15054 15339 3636
= 112 17
= 4532 1
mp 15288 3636 3636
intro 15343
intro 15344
mp 15290 3636 15345
intro 15346
dne 15347
subst 5223 17 9192 15348 5589
= 4532 4435
imp 4936 5671
imp 4496 15351
imp 4538 9904
imp 15353 89
imp 15354 89
imp 254 15355
imp 15356 89
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 15363 104
imp 4549 15364
all 15365
spec 15366 5 3636
spec 15352 1 15367
= 112 275
imp 15369 89
imp 4482 15370
mp 4482 3636 3636
intro 15372
intro 15373
mp 15371 3636 15374
intro 15375
dne 15376
mp 4482 15368 15377
mp 15257 3636 3636
intro 15379
intro 15380
mp 15290 3636 15381
intro 15382
dne 15383
mp 15257 15378 15384
refl 275
law 15386
subst 15350 5 1 15385 15387
subst 15342 9192 17 15349 15388
mp 15369 3636 3636
intro 15390
intro 15391
mp 15371 3636 15392
intro 15393
dne 15394
subst 4432 275 17 15389 15395
mp 15341 3636 15396
intro 15397
gen 15398
mp 15293 15340 15399
intro 15400
dne 15401
mp 37 3636 15402
intro 15403
gen 15404
mp 15246 15287 15405
intro 15406
dne 15407
intro 15408
intro 15409
gen 15410
gen 15411
intro 15412
gen 15413
mp 15226 15240 15414
gen 15415
mp 2429 15220 15416
intro 15417
imp 15246 89
= 112 9192
imp 15420 89
imp 15257 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
s 8222
= 7 15427
imp 15428 89
all 15429
imp 15430 89
* 1 15427
+ 15432 5
= 112 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15431 15438
imp 15439 89
imp 15440 89
all 15441
= 274 266
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 264 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
all 15452
spec 410 5 3636
spec 15453 1 15454
spec 408 112 15455
= 127 4435
imp 15457 89
imp 4936 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
spec 15461 1 3636
= 127 247
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 245 15469
imp 15470 89
= 584 266
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 264 15476
imp 15477 89
= 584 3755
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 3754 15483
imp 15484 89
imp 15478 15485
imp 1079 15486
all 15487
all 15488
= 169 1084
imp 15490 89
all 15491
imp 15492 89
+ 1089 17
= 127 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 15493 15499
imp 15500 89
imp 15501 89
imp 15489 15502
imp 15503 89
imp 15504 89
imp 15471 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
spec 15255 17 3636
s 5914
= 239 15512
imp 15513 89
all 15514
imp 15515 89
* 1 15512
+ 15517 51
= 112 15518
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 15516 15523
imp 15524 89
* 278 127
s 15526
= 2373 15527
imp 15528 89
all 15529
imp 15530 89
* 1 15527
+ 15532 2371
= 274 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15531 15538
imp 15539 89
imp 819 15540
imp 1482 15541
all 15542
all 15543
imp 15544 15441
imp 15545 89
imp 15546 89
imp 15525 15547
imp 15548 89
spec 15508 5 3636
mp 15525 3636 3636
= 7 456
imp 15552 89
all 15553
imp 15554 89
* 1 456
+ 15556 5
= 584 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
* 3767 274
s 15565
= 3750 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 3748
= 584 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
imp 15564 15579
imp 6842 15580
* 278 584
s 15582
= 3805 15583
imp 15584 89
all 15585
imp 15586 89
* 1 15583
+ 15588 3803
= 591 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15587 15594
imp 15595 89
imp 600 15596
imp 3428 15597
all 15598
spec 15599 5 3636
spec 15581 1 15600
= 2756 1048
imp 15602 89
all 15603
imp 15604 89
= 737 5
imp 15606 89
all 15607
imp 15608 89
imp 4273 15609
imp 7083 15610
= 634 17
imp 15612 89
all 15613
imp 15614 89
imp 108 3701
imp 15615 15616
all 15617
spec 125 6 3636
spec 15618 584 15619
spec 15611 861 15620
mp 1482 15621 3636
spec 102 584 3636
mp 15605 15622 15623
mp 2433 15601 15624
mp 819 15625 3636
intro 15626
intro 15627
gen 15628
gen 15629
mp 15544 3636 15630
mp 15440 15631 3636
intro 15632
mp 15546 15551 15633
intro 15634
mp 15549 15550 15635
intro 15636
mp 15510 15511 15637
intro 15638
mp 15257 3636 15639
* 1753 17
s 15641
= 2329 15642
imp 15643 89
all 15644
imp 15645 89
* 1 15642
+ 15647 2327
= 112 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15646 15653
imp 15654 89
= 634 15642
imp 15656 89
all 15657
imp 15658 89
+ 15647 127
= 112 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15659 15665
imp 15666 89
* 3853 112
s 15668
= 1012 15669
imp 15670 89
all 15671
imp 15672 89
* 1 15669
+ 15674 274
= 127 15675
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 15673 15680
imp 15681 89
= 7 15669
imp 15683 89
all 15684
imp 15685 89
+ 15674 5
= 127 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15686 15692
imp 15693 89
imp 15694 4432
imp 15682 15695
* 3432 127
s 15697
= 169 15698
imp 15699 89
all 15700
imp 15701 89
* 1 15698
+ 15703 17
= 274 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15702 15709
imp 15710 89
= 7 15698
imp 15712 89
all 15713
imp 15714 89
+ 15703 5
= 274 15716
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 15715 15721
imp 15722 89
imp 15723 104
imp 15711 15724
all 15725
= 169 456
imp 15727 89
all 15728
imp 15729 89
+ 15556 17
= 584 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15730 15736
imp 15737 89
imp 15564 104
imp 15738 15739
all 15740
all 15741
= 591 534
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 532 15747
imp 15748 89
= 591 689
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 688 15754
imp 15755 89
imp 15756 104
imp 15749 15757
all 15758
all 15759
all 15760
spec 702 17 3636
spec 15761 5 15762
spec 15742 633 15763
spec 15726 112 15764
spec 15696 9192 15765
mp 15667 15766 3636
= 1012 635
imp 15768 89
all 15769
imp 15770 89
= 3330 861
imp 15772 89
all 15773
imp 15774 89
s 8224
= 7 15776
imp 15777 89
all 15778
imp 15779 89
* 1 15776
+ 15781 5
= 127 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15780 15787
imp 15788 89
= 832 15669
imp 15790 89
all 15791
imp 15792 89
+ 15674 830
= 127 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15793 15799
imp 15800 89
imp 15789 15801
imp 15775 15802
imp 2433 15541
all 15804
spec 15805 127 3636
spec 15803 1 15806
spec 92 633 3636
mp 15771 15807 15808
mp 15440 15809 3636
mp 15655 15767 15810
mp 15420 15640 15811
intro 15812
mp 15423 15464 15813
intro 15814
mp 15463 3636 15815
intro 15816
gen 15817
mp 15442 15456 15818
intro 15819
dne 15820
intro 15821
mp 1466 3636 3636
intro 15823
intro 15824
mp 2360 3636 15825
intro 15826
dne 15827
mp 1466 15822 15828
intro 15829
mp 868 3636 3636
intro 15831
intro 15832
mp 2360 3636 15833
intro 15834
dne 15835
mp 868 15830 15836
intro 15837
mp 2361 3636 3636
intro 15839
intro 15840
mp 2363 3636 15841
intro 15842
dne 15843
mp 2361 15838 15844
intro 15845
mp 254 3636 3636
intro 15847
intro 15848
mp 2363 3636 15849
intro 15850
dne 15851
mp 254 15846 15852
intro 15853
mp 2364 15854 3636
mp 15426 3636 15855
intro 15856
gen 15857
mp 2366 3636 15858
intro 15859
dne 15860
mp 15419 3636 15861
intro 15862
gen 15863
mp 2369 3636 15864
intro 15865
dne 15866
intro 15867
gen 15868
gen 15869
gen 15870
mp 2412 15418 15871
intro 15872
= 17 51
= 634 15512
imp 15875 89
all 15876
imp 15877 89
+ 15517 127
= 112 15879
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 15878 15884
imp 15885 89
= 7 15512
imp 15887 89
all 15888
imp 15889 89
+ 15517 5
= 112 15891
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 15890 15896
imp 15897 89
imp 15898 5887
imp 15886 15899
s 9338
= 169 15901
imp 15902 89
all 15903
imp 15904 89
* 1 15901
+ 15906 17
= 127 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15905 15912
imp 15913 89
= 7 15901
imp 15915 89
all 15916
imp 15917 89
+ 15906 5
= 127 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 15918 15924
imp 15925 89
imp 15926 104
imp 15914 15927
all 15928
= 584 534
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 532 15934
imp 15935 89
= 584 689
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 688 15941
imp 15942 89
imp 15943 104
imp 15936 15944
all 15945
all 15946
all 15947
spec 702 5 3636
spec 15948 1 15949
spec 700 0 15950
spec 15929 17 15951
spec 15900 51 15952
mp 1439 15953 3636
mp 254 15954 3636
intro 15955
mp 1439 3636 3636
intro 15957
intro 15958
mp 2346 3636 15959
intro 15960
dne 15961
mp 1439 15956 15962
intro 15963
mp 2345 3636 3636
intro 15965
intro 15966
mp 2346 3636 15967
intro 15968
dne 15969
mp 2345 15964 15970
intro 15971
mp 2347 3636 3636
intro 15973
intro 15974
mp 2349 3636 15975
intro 15976
dne 15977
mp 2347 15972 15978
intro 15979
mp 2349 3636 15849
intro 15981
dne 15982
mp 254 15980 15983
intro 15984
mp 2350 15985 3636
mp 15874 3636 15986
intro 15987
gen 15988
mp 2352 3636 15989
intro 15990
dne 15991
mp 12897 3636 15992
intro 15993
gen 15994
mp 2355 3636 15995
intro 15996
dne 15997
intro 15998
gen 15999
gen 16000
mp 2359 15873 16001
intro 16002
spec 988 1 3636
imp 3575 89
all 16005
imp 16006 89
imp 2727 89
all 16008
imp 13084 2192
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
spec 2201 17 3636
spec 16017 5 16018
imp 2816 2310
imp 16020 89
imp 16021 89
imp 1204 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
= 421 59
imp 16034 89
imp 2888 16035
imp 16036 89
imp 16037 89
imp 1075 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
spec 16031 59 3636
= 1012 1084
imp 16048 89
all 16049
imp 16050 89
+ 1089 274
= 17 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16051 16057
imp 16058 89
imp 16059 89
imp 1082 16060
imp 16061 89
imp 16062 89
imp 254 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
= 69 70
imp 16072 89
imp 2308 16073
imp 16074 89
imp 16075 89
imp 16071 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
spec 16044 5 3636
= 59 59
imp 16083 89
imp 2727 16084
imp 16085 89
imp 16086 89
imp 1547 16087
imp 16088 89
spec 16079 1 3636
mp 1547 3636 3636
mp 2727 3636 3636
mp 16083 16092 10475
intro 16093
mp 16086 16091 16094
intro 16095
mp 16089 16090 16096
intro 16097
mp 16081 16082 16098
intro 16099
mp 16046 16047 16100
intro 16101
mp 16033 3636 16102
intro 16103
gen 16104
mp 16009 16019 16105
intro 16106
dne 16107
mp 16007 3636 16108
intro 16109
gen 16110
mp 987 16004 16111
intro 16112
dne 16113
gen 16114
gen 16115
mp 2326 16003 16116
intro 16117
imp 2158 89
all 16119
imp 16120 89
= 231 18
imp 16121 16122
+ 2157 1
= 16124 51
imp 16125 89
all 16126
imp 16127 89
imp 16128 191
imp 16129 89
imp 16123 16130
imp 16131 89
imp 16132 89
all 16133
= 25 1002
imp 16135 89
all 16136
imp 16137 89
= 8 2157
imp 16138 16139
= 2160 17
imp 16141 89
all 16142
imp 16143 89
imp 16144 191
imp 16145 89
imp 16140 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
spec 998 8 3636
spec 16151 51 16152
imp 16009 89
imp 812 191
= 1881 274
imp 1040 1958
imp 16157 89
imp 16158 89
imp 16156 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 117 16173
imp 16174 89
imp 16155 16175
imp 16176 89
imp 16177 89
all 16178
spec 2151 1 3636
spec 2150 5 16180
imp 2308 89
all 16182
imp 16183 89
spec 16182 1 3636
= 5906 2157
imp 2156 16186
imp 2164 1571
imp 16188 89
imp 16187 16189
imp 16190 89
imp 16191 16178
imp 16192 89
spec 2725 5 3636
mp 16191 3636 3636
mp 16177 16195 3636
intro 16196
mp 16193 16194 16197
intro 16198
mp 2727 16185 16199
intro 16200
mp 16184 3636 16201
intro 16202
gen 16203
mp 16179 16181 16204
intro 16205
dne 16206
mp 16154 3636 16207
intro 16208
gen 16209
mp 16134 16153 16210
intro 16211
dne 16212
gen 16213
gen 16214
mp 2202 16118 16215
intro 16216
+ 3767 1
= 16218 17
imp 16219 89
all 16220
imp 16221 89
imp 16222 191
= 25 373
imp 16224 89
all 16225
imp 16226 89
= 1143 861
= 1012 2033
imp 16229 89
all 16230
imp 16231 89
+ 2038 274
= 17 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16232 16238
imp 16239 89
imp 16240 89
imp 2030 16241
imp 16242 89
imp 16243 89
imp 254 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 1845
imp 16253 89
imp 16254 89
imp 16228 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16227 16269
imp 16270 89
imp 16223 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
all 16276
imp 2151 16277
all 16278
imp 319 191
= 25 0
imp 16281 89
all 16282
imp 16283 89
= 1143 0
= 1012 241
imp 16286 89
all 16287
imp 16288 89
+ 246 274
= 17 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16289 16295
imp 16296 89
imp 16297 89
imp 927 16298
imp 16299 89
imp 16300 89
imp 254 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 1845
imp 16310 89
imp 16311 89
imp 16285 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16284 16326
imp 16327 89
imp 16280 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
all 16333
ind 2151
imp 235 1000
imp 216 89
all 16337
imp 16338 89
imp 16309 1118
imp 16340 89
imp 16341 89
imp 6629 16342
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
imp 16339 16356
imp 16357 89
imp 16336 16358
imp 16359 89
spec 16331 0 3636
imp 235 16360
spec 1141 0 3636
spec 16362 1 16363
imp 10402 235
imp 97 16365
spec 210 0 3636
spec 16366 1 16367
spec 97 1 3636
mp 97 16368 16369
refl 0
law 16371
subst 191 0 1 3636 16372
mp 191 3636 16373
intro 16374
mp 10402 16370 16375
mp 235 16364 16376
mp 16360 16361 16377
intro 16378
mp 16333 3636 16379
intro 16380
imp 235 1341
imp 16309 1990
imp 16383 89
imp 16384 89
imp 6629 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16339 16399
imp 16400 89
imp 16382 16401
imp 16402 89
spec 16331 51 3636
subst 5675 1 0 3636 5712
spec 1422 0 3636
subst 16403 0 1 16405 16406
mp 16403 16404 16407
intro 16408
mp 16333 3636 16409
intro 16410
mp 192 16381 16411
intro 16412
dne 16413
gen 16414
mp 16334 16335 16415
spec 198 1 3636
mp 192 16417 3636
= 2083 112
imp 16419 89
all 16420
imp 16421 89
imp 16422 191
= 113 633
imp 16424 89
all 16425
imp 16426 89
= 1881 1048
imp 2117 1958
imp 16429 89
imp 16430 89
imp 16428 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16427 16445
imp 16446 89
imp 16423 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 15615 191
= 1143 591
imp 1906 1845
imp 16455 89
imp 16456 89
imp 16454 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 12882 16471
imp 16472 89
imp 16453 16473
imp 16474 89
imp 16475 89
all 16476
= 1012 17
imp 16478 89
all 16479
imp 16480 89
imp 16481 191
= 1143 762
imp 1613 1845
imp 16484 89
imp 16485 89
imp 16483 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 7994 16500
imp 16501 89
imp 16482 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
spec 16507 1 3636
= 1754 127
imp 16509 89
all 16510
imp 16511 89
imp 16512 191
= 128 635
imp 16514 89
all 16515
imp 16516 89
= 1577 1013
imp 1795 2543
imp 16519 89
imp 16520 89
imp 16518 16521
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
imp 16517 16535
imp 16536 89
imp 16513 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
= 1012 373
imp 16543 89
all 16544
imp 16545 89
imp 16546 191
= 2022 762
imp 1613 2061
imp 16549 89
imp 16550 89
imp 16548 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 2905 16565
imp 16566 89
imp 16547 16567
imp 16568 89
imp 16569 89
all 16570
imp 12766 89
all 16572
imp 16573 89
spec 16574 6 3636
= 10081 274
imp 16576 89
all 16577
imp 16578 89
imp 16579 191
= 2248 861
imp 16581 89
all 16582
imp 16583 89
= 2253 1153
imp 10115 2914
imp 16586 89
imp 16587 89
imp 16585 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16584 16602
imp 16603 89
imp 16580 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16512 216
imp 1648 1802
imp 16611 89
imp 16612 89
imp 1795 16613
imp 16614 89
imp 16615 89
imp 16518 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16517 16630
imp 16631 89
imp 16610 16632
imp 16633 89
spec 16607 8 3636
= 10081 5
imp 16636 89
all 16637
imp 16638 89
= 18 0
imp 16639 16640
= 8 861
imp 16642 89
all 16643
imp 16644 89
= 1002 1153
* 59 2227
= 16647 17
imp 16648 89
imp 1109 16649
imp 16650 89
imp 16651 89
imp 1075 16652
imp 16653 89
imp 16654 89
imp 10115 16655
imp 16656 89
imp 16657 89
imp 16646 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16645 16672
imp 16673 89
imp 16641 16674
imp 16675 89
subst 8240 112 168 3636 8673
= 1012 112
imp 16678 89
all 16679
imp 16680 89
imp 16681 1571
= 113 274
imp 16683 89
all 16684
imp 16685 89
= 1881 762
imp 1613 1933
imp 16688 89
imp 16689 89
imp 16687 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16686 16704
imp 16705 89
imp 16682 16706
imp 16707 89
imp 14342 2655
imp 3364 2666
imp 16710 89
imp 16711 89
imp 14348 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 14347 16726
imp 16727 89
imp 16709 16728
imp 16729 89
= 3330 633
imp 16731 89
all 16732
imp 16733 89
imp 16734 191
= 1688 795
imp 3364 1731
imp 16737 89
imp 16738 89
imp 16736 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 13124 16753
imp 16754 89
imp 16735 16755
imp 16756 89
= 10081 633
imp 16758 89
all 16759
imp 16760 89
imp 16761 16281
= 634 861
imp 16763 89
all 16764
imp 16765 89
= 1688 1153
* 59 14670
= 16768 17
imp 16769 89
imp 1109 16770
imp 16771 89
imp 16772 89
imp 1724 16773
imp 16774 89
imp 16775 89
imp 10115 16776
imp 16777 89
imp 16778 89
imp 16767 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16766 16793
imp 16794 89
imp 16762 16795
imp 16796 89
imp 16757 16797
imp 16730 16798
= 1207 274
imp 16800 89
all 16801
imp 16802 89
imp 16803 1571
= 2248 591
imp 16805 89
all 16806
imp 16807 89
= 2253 1004
imp 1257 2281
imp 16810 89
imp 16811 89
imp 16809 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16808 16826
imp 16827 89
imp 16804 16828
imp 16829 89
= 1207 635
imp 16831 89
all 16832
imp 16833 89
imp 16834 191
= 3905 1004
imp 1257 7225
imp 16837 89
imp 16838 89
imp 16836 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 13178 16853
imp 16854 89
imp 16835 16855
imp 16856 89
= 10169 635
imp 16858 89
all 16859
imp 16860 89
imp 16861 216
= 1012 1048
imp 16863 89
all 16864
imp 16865 89
= 3905 1621
imp 3930 1802
imp 16868 89
imp 16869 89
imp 10199 16870
imp 16871 89
imp 16872 89
imp 16867 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16866 16887
imp 16888 89
imp 16862 16889
imp 16890 89
imp 16857 16891
imp 16830 16892
all 16893
imp 6847 1571
= 113 762
imp 16896 89
all 16897
imp 16898 89
= 1881 1145
imp 7725 1933
imp 16901 89
imp 16902 89
imp 16900 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16899 16917
imp 16918 89
imp 16895 16919
imp 16920 89
= 4698 373
imp 16922 89
all 16923
imp 16924 89
imp 16925 191
= 2022 1145
imp 7725 2061
imp 16928 89
imp 16929 89
imp 16927 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 7083 16944
imp 16945 89
imp 16926 16946
imp 16947 89
+ 4504 1
= 16949 373
imp 16950 89
all 16951
imp 16952 89
imp 16953 216
= 2022 1586
imp 11404 2120
imp 16956 89
imp 16957 89
imp 16955 16958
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
imp 6842 16972
imp 16973 89
imp 16954 16974
imp 16975 89
imp 16948 16976
imp 16921 16977
all 16978
all 16979
spec 2146 127 3636
spec 16980 17 16981
spec 16894 5 16982
spec 16799 1 16983
mp 16708 16984 3636
mp 16569 16985 3636
subst 16676 168 112 16677 16986
mp 16634 16635 16987
intro 16988
mp 16609 3636 16989
intro 16990
gen 16991
mp 16571 16575 16992
intro 16993
dne 16994
mp 16542 3636 16995
intro 16996
gen 16997
mp 16477 16508 16998
intro 16999
dne 17000
mp 16452 3636 17001
intro 17002
gen 17003
mp 196 16418 17004
intro 17005
dne 17006
mp 16276 3636 17007
intro 17008
+ 278 1
= 17010 5
imp 17011 89
all 17012
imp 17013 89
imp 17014 1341
= 8 168
imp 17016 89
all 17017
imp 17018 89
= 1002 635
= 1012 4506
imp 17021 89
all 17022
imp 17023 89
+ 4511 274
= 17 17025
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 17024 17030
imp 17031 89
imp 17032 89
imp 6636 17033
imp 17034 89
imp 17035 89
imp 254 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 1990
imp 17045 89
imp 17046 89
imp 17020 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17019 17061
imp 17062 89
imp 17015 17063
imp 17064 89
spec 16274 51 3636
= 16218 5
imp 17067 89
all 17068
imp 17069 89
imp 17070 1341
= 8 373
imp 17072 89
all 17073
imp 17074 89
= 1002 861
imp 16252 1990
imp 17077 89
imp 17078 89
imp 17076 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 17075 17093
imp 17094 89
imp 17071 17095
imp 17096 89
spec 1422 6 3636
subst 17097 0 1 16405 17098
mp 17065 17066 17099
intro 17100
mp 16276 3636 17101
intro 17102
mp 192 17009 17103
intro 17104
dne 17105
gen 17106
intro 17107
gen 17108
mp 16279 16416 17109
mp 2152 16217 17110
intro 17111
imp 15341 89
= 17 112
imp 17114 89
imp 5887 89
imp 17116 3701
imp 707 17117
spec 210 17 3636
spec 17118 112 17119
mp 1880 17120 10369
subst 5223 17 112 3636 5589
mp 15341 3636 17122
intro 17123
mp 17115 17121 17124
imp 1758 16640
imp 1724 16652
imp 17127 89
imp 17128 89
imp 1795 17129
imp 17130 89
imp 17131 89
imp 1760 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 639 17146
imp 17147 89
imp 17126 17148
imp 17149 89
imp 1682 1571
imp 1613 3705
imp 17152 89
imp 17153 89
imp 1689 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 1687 17168
imp 17169 89
imp 17151 17170
imp 17171 89
+ 633 5
= 17173 274
imp 3334 13587
imp 3364 13762
imp 17176 89
imp 17177 89
imp 3340 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 3339 17192
imp 17193 89
imp 17175 17194
imp 17195 89
= 3330 635
imp 17197 89
all 17198
imp 17199 89
imp 17200 191
= 1012 584
imp 17202 89
all 17203
imp 17204 89
= 3905 795
imp 3364 7225
imp 17207 89
imp 17208 89
imp 17206 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17205 17223
imp 17224 89
imp 17201 17225
imp 17226 89
= 113 0
imp 10085 17228
* 59 11715
= 17230 17
imp 17231 89
imp 1109 17232
imp 17233 89
imp 17234 89
imp 3930 17235
imp 17236 89
imp 17237 89
imp 10115 17238
imp 17239 89
imp 17240 89
imp 10091 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 10090 17255
imp 17256 89
imp 17229 17257
imp 17258 89
imp 17227 17259
imp 17196 17260
imp 17174 17261
+ 635 17
= 17263 584
= 1207 861
imp 17265 89
all 17266
imp 17267 89
imp 17268 191
= 3330 591
imp 17270 89
all 17271
imp 17272 89
= 3486 1004
imp 1257 7321
imp 17275 89
imp 17276 89
imp 17274 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17273 17291
imp 17292 89
imp 17269 17293
imp 17294 89
= 10169 861
imp 17296 89
all 17297
imp 17298 89
imp 17299 216
= 3330 1048
imp 17301 89
all 17302
imp 17303 89
= 3486 1621
imp 3523 1802
imp 17306 89
imp 17307 89
imp 10199 17308
imp 17309 89
imp 17310 89
imp 17305 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17304 17325
imp 17326 89
imp 17300 17327
imp 17328 89
imp 17295 17329
imp 8262 17330
imp 17264 17331
all 17332
= 14710 591
= 4698 1048
imp 17335 89
all 17336
imp 17337 89
imp 17338 191
= 1207 762
imp 17340 89
all 17341
imp 17342 89
= 6679 1145
imp 7725 6793
imp 17345 89
imp 17346 89
imp 17344 17347
imp 17348 89
imp 17349 89
all 17350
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
imp 17343 17361
imp 17362 89
imp 17339 17363
imp 17364 89
= 16949 1048
imp 17366 89
all 17367
imp 17368 89
imp 17369 216
= 1207 1013
imp 17371 89
all 17372
imp 17373 89
= 6679 1586
imp 6715 1802
imp 17376 89
imp 17377 89
imp 11404 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17374 17395
imp 17396 89
imp 17370 17397
imp 17398 89
imp 17365 17399
imp 14437 17400
imp 17334 17401
all 17402
all 17403
= 1565 762
= 4715 127
imp 17406 89
all 17407
imp 17408 89
imp 17409 1571
= 128 795
imp 17411 89
all 17412
imp 17413 89
= 1577 1266
imp 7795 1657
imp 17416 89
imp 17417 89
imp 17415 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17414 17432
imp 17433 89
imp 17410 17434
imp 17435 89
= 4715 633
imp 17437 89
all 17438
imp 17439 89
imp 17440 191
= 634 795
imp 17442 89
all 17443
imp 17444 89
= 1688 1266
imp 7795 1731
imp 17447 89
imp 17448 89
imp 17446 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17445 17463
imp 17464 89
imp 17441 17465
imp 17466 89
= 10993 633
imp 17468 89
all 17469
imp 17470 89
imp 17471 216
= 634 1153
imp 17473 89
all 17474
imp 17475 89
= 1688 1267
imp 11028 1805
imp 17478 89
imp 17479 89
imp 17477 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17476 17494
imp 17495 89
imp 17472 17496
imp 17497 89
imp 17467 17498
imp 17436 17499
imp 17405 17500
all 17501
all 17502
all 17503
spec 1833 127 3636
spec 17504 112 17505
spec 17404 1 17506
spec 17333 17 17507
spec 17262 5 17508
mp 2018 17509 3636
mp 10032 17510 3636
mp 17172 17511 3636
mp 17150 3636 17512
intro 17513
gen 17514
mp 2020 17125 17515
intro 17516
dne 17517
mp 2141 3636 17518
intro 17519
= 1 18
= 13 51
= 737 112
imp 17523 89
all 17524
imp 17525 89
imp 17526 1341
= 113 112
imp 17528 89
all 17529
imp 17530 89
= 1881 584
imp 1930 1398
imp 17533 89
imp 17534 89
imp 1180 17535
imp 17536 89
imp 17537 89
imp 17532 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17531 17552
imp 17553 89
imp 17527 17554
imp 17555 89
imp 17526 1571
imp 1180 1933
imp 17558 89
imp 17559 89
imp 17532 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 17531 17574
imp 17575 89
imp 17557 17576
imp 17577 89
= 634 127
imp 17579 89
all 17580
imp 17581 89
imp 17582 2655
= 128 127
imp 17584 89
all 17585
imp 17586 89
= 1577 591
imp 1906 2666
imp 17589 89
imp 17590 89
imp 17588 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 17587 17605
imp 17606 89
imp 17583 17607
imp 17608 89
imp 17582 191
imp 1906 2543
imp 17611 89
imp 17612 89
imp 17588 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17587 17627
imp 17628 89
imp 17610 17629
imp 17630 89
imp 17631 5671
imp 17609 17632
= 1012 274
imp 17634 89
all 17635
imp 17636 89
imp 17637 1571
= 2248 274
imp 17639 89
all 17640
imp 17641 89
= 2253 762
imp 1613 2281
imp 17644 89
imp 17645 89
imp 17643 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17642 17660
imp 17661 89
imp 17638 17662
imp 17663 89
imp 17637 191
imp 1613 2914
imp 17666 89
imp 17667 89
imp 17643 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17642 17682
imp 17683 89
imp 17665 17684
imp 17685 89
imp 17686 104
imp 17664 17687
all 17688
imp 7441 1571
= 113 584
imp 17691 89
all 17692
imp 17693 89
= 1881 795
imp 3364 1933
imp 17696 89
imp 17697 89
imp 17695 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17694 17712
imp 17713 89
imp 17690 17714
imp 17715 89
imp 7441 191
imp 3364 1958
imp 17718 89
imp 17719 89
imp 17695 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17694 17734
imp 17735 89
imp 17717 17736
imp 17737 89
imp 17738 104
imp 17716 17739
all 17740
all 17741
spec 1984 17 3636
spec 17742 17 17743
spec 17689 5 17744
spec 17633 51 17745
subst 2687 112 17 3636 3636
mp 17578 17746 17747
spec 2011 17 3636
mp 17556 17748 17749
subst 12737 5 51 17750 12776
= 231 51
imp 1752 191
imp 1682 17753
spec 12769 168 12770
spec 17754 1 17755
subst 8240 112 17 3636 8673
spec 92 168 3636
subst 3696 17 112 17757 17758
mp 2016 17756 17759
mp 2082 17760 3636
subst 5675 1 0 17761 5712
add0 51
law 17763
subst 17752 0 1 17762 17764
subst 17522 51 5 17751 17765
refl 8
law 17767
subst 17521 8 51 17766 17768
imp 3696 1341
imp 1724 1398
imp 17771 89
imp 17772 89
imp 1368 17773
imp 17774 89
imp 17775 89
imp 3702 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 3701 17790
imp 17791 89
imp 17770 17792
imp 17793 89
= 373 193
subst 17795 17 112 17757 10267
spec 2011 168 3636
subst 17794 168 373 17796 17797
subst 10054 51 8 17769 17798
mp 2141 3636 17799
intro 17800
mp 17113 17520 17801
intro 17802
dne 17803
mp 2141 3636 17804
intro 17805
= 13 0
= 2 0
= 113 373
imp 17809 89
all 17810
imp 17811 89
imp 707 3904
imp 1570 17813
spec 4420 17 4423
spec 17814 168 17815
mp 1875 17816 3636
spec 102 17 3636
mp 17812 17817 17818
mp 2016 17756 17819
mp 2082 17820 3636
subst 5675 1 0 17821 5712
add0 0
law 17823
subst 17808 0 1 17822 17824
subst 17807 0 5 12777 17825
subst 17521 8 0 17826 17768
imp 10234 1000
imp 1795 1118
imp 17829 89
imp 17830 89
imp 10240 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 10239 17845
imp 17846 89
imp 17828 17847
imp 17848 89
imp 10234 17849
spec 1141 373 3636
spec 17850 168 17851
mp 2087 17852 12826
subst 10054 0 8 17827 17853
mp 2141 3636 17854
intro 17855
mp 10364 17806 17856
intro 17857
dne 17858
intro 17859
intro 17860
gen 17861
gen 17862
gen 17863
gen 17864
mp 2147 17112 17865
intro 17866
= 169 17
imp 17868 89
all 17869
imp 17870 89
imp 17871 1341
= 25 17
imp 17873 89
all 17874
imp 17875 89
= 1143 274
imp 1204 1398
imp 17878 89
imp 17879 89
imp 1040 17880
imp 17881 89
imp 17882 89
imp 17877 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17876 17897
imp 17898 89
imp 17872 17899
imp 17900 89
* 52 51
= 17902 1
= 5946 5
= 7612 17
= 1393 5
imp 17906 17556
imp 1451 17907
imp 1547 17908
imp 1547 17909
imp 17905 17910
= 6600 112
imp 17582 1341
imp 1648 1398
imp 17914 89
imp 17915 89
imp 1906 17916
imp 17917 89
imp 17918 89
imp 17588 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 17587 17933
imp 17934 89
imp 17913 17935
imp 17936 89
imp 1394 17937
imp 1451 17938
imp 2226 17939
imp 16071 17940
imp 17912 17941
all 17942
= 2958 127
imp 17637 1341
imp 2278 1398
imp 17946 89
imp 17947 89
imp 1613 17948
imp 17949 89
imp 17950 89
imp 17643 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 17642 17965
imp 17966 89
imp 17945 17967
imp 17968 89
imp 1394 17969
imp 1451 17970
imp 1075 17971
imp 1368 17972
imp 17944 17973
all 17974
all 17975
= 3330 584
imp 17977 89
all 17978
imp 17979 89
imp 17980 1341
= 1219 795
imp 1294 1398
imp 17983 89
imp 17984 89
imp 3364 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
imp 17990 89
all 17991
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
imp 4864 18002
imp 18003 89
imp 17981 18004
imp 18005 89
imp 1394 18006
imp 1109 18007
imp 1204 18008
imp 1040 18009
imp 17877 18010
all 18011
all 18012
all 18013
= 1207 591
imp 18015 89
all 18016
imp 18017 89
imp 18018 1212
= 2756 591
imp 18020 89
all 18021
imp 18022 89
= 2761 1004
imp 2786 1300
imp 18025 89
imp 18026 89
imp 1257 18027
imp 18028 89
imp 18029 89
imp 18024 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18023 18044
imp 18045 89
imp 18019 18046
imp 18047 89
imp 1206 18048
imp 1109 18049
imp 1930 18050
imp 1180 18051
imp 17532 18052
all 18053
all 18054
all 18055
all 18056
imp 14300 1212
imp 7725 1303
imp 18059 89
imp 18060 89
imp 14306 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 14305 18075
imp 18076 89
imp 18058 18077
imp 18078 89
imp 1206 18079
imp 1109 18080
imp 1204 18081
imp 1906 18082
imp 16454 18083
all 18084
all 18085
all 18086
all 18087
all 18088
spec 1335 5 3636
spec 18089 5 18090
spec 18057 51 18091
spec 18014 0 18092
spec 17976 1 18093
spec 17943 1 18094
spec 17911 51 18095
add0 5
law 18097
mp 17904 18096 18098
mp 952 18099 3636
mp 952 18100 3636
mp 938 18101 3636
* 8762 51
= 18103 1
= 18103 52
refl 17902
law 18106
subst 18105 52 1 9200 18107
subst 18104 52 1 9200 18108
mp 17903 18102 18109
mp 17901 3636 18110
intro 18111
gen 18112
mp 987 16004 18113
intro 18114
dne 18115
gen 18116
mp 2012 17867 18117
intro 18118
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 18123 18124
* 591 193
= 18126 18123
= 591 584
imp 18127 18128
* 762 193
= 18130 221
= 762 5
imp 18131 18132
all 18133
spec 229 584 3636
spec 18134 274 18135
spec 18129 1 18136
= 8814 4434
* 591 421
= 18139 1
* 274 69
* 69 274
* 421 584
= 18143 1
* 584 421
= 1 18145
= 18145 1
= 18145 4434
refl 18141
law 18149
subst 18148 69 5915 8715 18150
subst 18147 10534 10520 10691 18151
subst 18146 18141 10520 18152 18150
= 18143 4435
refl 18142
law 18155
subst 18154 69 5915 8715 18156
subst 18144 10779 10520 10825 18157
subst 18144 10520 18141 18153 18158
= 1 18143
imp 7765 10998
imp 4310 11034
imp 18162 89
imp 18163 89
imp 7795 18164
imp 18165 89
imp 18166 89
imp 7771 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 7770 18181
imp 18182 89
imp 18161 18183
imp 18184 89
imp 8277 11064
imp 5022 11100
imp 18187 89
imp 18188 89
imp 7866 18189
imp 18190 89
imp 18191 89
imp 8283 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 8282 18206
imp 18207 89
imp 18186 18208
imp 18209 89
* 328 584
= 18211 127
imp 10381 18212
imp 11824 18213
imp 12017 18214
imp 11993 18215
imp 18210 18216
imp 8353 11167
imp 5128 11214
imp 18219 89
imp 18220 89
imp 8394 18221
imp 18222 89
imp 18223 89
imp 8359 18224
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
imp 8358 18238
imp 18239 89
imp 18218 18240
imp 18241 89
= 11268 274
imp 9915 18243
imp 1294 18244
imp 12075 18245
imp 12051 18246
imp 18242 18247
all 18248
imp 8440 11281
imp 8507 11354
imp 18251 89
imp 18252 89
imp 8483 18253
imp 18254 89
imp 18255 89
imp 8448 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 8446 18270
imp 18271 89
imp 18250 18272
imp 18273 89
imp 2786 11405
imp 7725 18275
imp 12109 18276
imp 18274 18277
all 18278
all 18279
imp 12120 11417
imp 12153 11490
imp 18282 89
imp 18283 89
imp 8594 18284
imp 18285 89
imp 18286 89
imp 12129 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 12127 18301
imp 18302 89
imp 18281 18303
imp 18304 89
imp 4310 11515
imp 7795 18306
imp 7771 18307
imp 18305 18308
all 18309
all 18310
all 18311
spec 12294 274 12371
spec 18312 127 18313
spec 18280 112 18314
spec 18249 17 18315
spec 18217 5 18316
mp 18185 18317 3636
mp 11942 18318 3636
mp 11824 18319 3636
mp 1906 18320 3636
mp 1075 18321 3636
subst 18160 18142 112 18322 18156
subst 4432 18142 18141 18159 18323
subst 12504 112 18141 18324 12381
subst 8719 8709 8677 12505 8717
= 18139 8814
* 584 69
refl 18328
law 18329
subst 18327 69 5915 8715 18330
subst 18140 8801 8677 8851 18331
subst 18140 8677 8709 18326 18332
subst 18140 8709 18141 18325 18333
subst 18138 69 193 3636 18334
mp 18125 18137 18335
mp 18122 3636 18336
intro 18337
gen 18338
mp 10396 10479 18339
intro 18340
dne 18341
mp 18121 3636 18342
intro 18343
gen 18344
mp 8056 8057 18345
intro 18346
dne 18347
mp 18120 3636 18348
intro 18349
gen 18350
mp 10383 10384 18351
intro 18352
dne 18353
mp 15341 3636 18354
intro 18355
gen 18356
mp 10383 10384 18357
intro 18358
dne 18359
mp 37 3636 18360
intro 18361
gen 18362
mp 1879 10369 18363
intro 18364
dne 18365
mp 104 3636 18366
intro 18367
spec 12739 1 12771
mp 1875 18369 3636
mp 1979 18370 3636
subst 5675 1 0 18371 5712
subst 5671 0 1 18372 12774
mp 104 3636 18373
intro 18374
mp 10364 18368 18375
intro 18376
dne 18377
intro 18378
intro 18379
gen 18380
gen 18381
gen 18382
gen 18383
mp 1985 18119 18384
intro 18385
mp 1842 3636 3636
intro 18387
intro 18388
mp 1865 3636 18389
intro 18390
dne 18391
mp 1841 18392 3636
intro 18393
intro 18394
gen 18395
gen 18396
gen 18397
mp 1871 18386 18398
intro 18399
imp 1478 235
all 18401
imp 1836 18402
all 18403
imp 1451 235
all 18405
ind 1836
spec 1453 1 3636
mp 1451 18408 3636
subst 5675 1 51 18409 5712
spec 314 0 3636
subst 235 51 1 18410 18411
intro 18412
gen 18413
mp 18406 18407 18414
imp 3664 2452
imp 18416 89
imp 18417 89
imp 254 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
= 5 378
imp 18427 89
imp 1109 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18426 18433
spec 1522 5 3636
spec 18434 1 18435
mp 1478 18436 3636
subst 12737 5 1513 3636 12776
= 231 373
imp 18439 89
all 18440
imp 18441 89
= 231 633
imp 18443 89
all 18444
imp 18445 89
= 231 640
imp 18447 89
all 18448
imp 18449 89
imp 235 18450
imp 18446 18451
spec 326 168 3636
spec 18452 1 18453
mp 18442 18454 7408
imp 1109 235
spec 18456 1 3636
mp 1512 18457 3636
mp 235 18455 18458
subst 235 1513 5 18438 18459
intro 18460
mp 1514 3636 3636
intro 18462
intro 18463
mp 1516 3636 18464
intro 18465
dne 18466
mp 1514 18461 18467
intro 18468
mp 1512 3636 3636
intro 18470
intro 18471
mp 1516 3636 18472
intro 18473
dne 18474
mp 1512 18469 18475
intro 18476
mp 1517 18477 3636
mp 319 3636 18478
intro 18479
gen 18480
mp 1519 18437 18481
intro 18482
dne 18483
intro 18484
gen 18485
intro 18486
gen 18487
mp 18404 18415 18488
mp 1837 18400 18489
intro 18490
imp 10085 16640
imp 3930 16652
imp 18493 89
imp 18494 89
imp 10115 18495
imp 18496 89
imp 18497 89
imp 10091 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 10090 18512
imp 18513 89
imp 18492 18514
imp 18515 89
imp 17299 5878
* 59 2739
= 18518 17
imp 18519 89
imp 1109 18520
imp 18521 89
imp 18522 89
imp 3523 18523
imp 18524 89
imp 18525 89
imp 10199 18526
imp 18527 89
imp 18528 89
imp 17305 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 17304 18543
imp 18544 89
imp 18517 18545
imp 18546 89
imp 17369 6629
* 59 2734
= 18549 17
imp 18550 89
imp 1109 18551
imp 18552 89
imp 18553 89
imp 6715 18554
imp 18555 89
imp 18556 89
imp 11404 18557
imp 18558 89
imp 18559 89
imp 17375 18560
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
imp 18571 89
all 18572
imp 18573 89
imp 17374 18574
imp 18575 89
imp 18548 18576
imp 18577 89
* 635 1
* 1083 18579
* 18580 1002
= 18581 10514
s 10511
+ 18583 1
= 18584 4506
imp 18585 89
all 18586
imp 18587 89
+ 4511 10511
= 17 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18588 18594
imp 18595 89
imp 18596 89
imp 6636 18597
imp 18598 89
imp 18599 89
imp 254 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
s 10512
+ 18609 1
= 18610 2033
imp 18611 89
all 18612
imp 18613 89
+ 2038 10512
= 17 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18614 18620
imp 18621 89
imp 18622 89
imp 2030 18623
imp 18624 89
imp 18625 89
imp 254 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
+ 861 635
= 18635 1048
+ 1048 861
= 18637 1013
imp 2030 4565
imp 18639 89
imp 18640 89
imp 254 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
* 10514 1
* 18650 1796
= 18651 10511
= 1796 0
imp 10997 18653
* 59 4249
= 18655 17
imp 18656 89
imp 1109 18657
imp 18658 89
imp 18659 89
imp 5282 18660
imp 18661 89
imp 18662 89
imp 11028 18663
imp 18664 89
imp 18665 89
imp 11004 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 11003 18680
imp 18681 89
imp 18654 18682
imp 18683 89
imp 18652 18684
imp 18649 18685
imp 10963 18686
imp 10990 18687
imp 18638 18688
+ 1013 1048
= 18690 1153
= 737 1699
imp 18692 89
all 18693
imp 18694 89
+ 1704 112
= 17 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18695 18701
imp 18702 89
imp 18703 89
imp 1696 18704
imp 18705 89
imp 18706 89
imp 254 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
= 16647 10512
= 2227 0
imp 11063 18717
* 59 4960
= 18719 17
imp 18720 89
imp 1109 18721
imp 18722 89
imp 18723 89
imp 5385 18724
imp 18725 89
imp 18726 89
imp 11094 18727
imp 18728 89
imp 18729 89
imp 11070 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 11069 18744
imp 18745 89
imp 18718 18746
imp 18747 89
imp 18716 18748
imp 18715 18749
imp 3930 18750
imp 11153 18751
imp 18691 18752
all 18753
+ 1153 1013
= 18755 1621
= 737 1770
imp 18757 89
all 18758
imp 18759 89
+ 1775 112
= 17 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 18760 18766
imp 18767 89
imp 18768 89
imp 1767 18769
imp 18770 89
imp 18771 89
imp 254 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
= 2739 0
imp 11166 18781
* 59 5066
= 18783 17
imp 18784 89
imp 1109 18785
imp 18786 89
imp 18787 89
imp 5495 18788
imp 18789 89
imp 18790 89
imp 11208 18791
imp 18792 89
imp 18793 89
imp 11173 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
imp 11172 18808
imp 18809 89
imp 18782 18810
imp 18811 89
imp 18519 18812
imp 18780 18813
imp 3523 18814
imp 10199 18815
imp 18756 18816
all 18817
all 18818
= 2734 0
imp 11280 18820
* 59 7194
= 18822 17
imp 18823 89
imp 1109 18824
imp 18825 89
imp 18826 89
imp 11348 18827
imp 18828 89
imp 18829 89
imp 11324 18830
imp 18831 89
imp 18832 89
imp 11288 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
imp 11286 18847
imp 18848 89
imp 18821 18849
imp 18850 89
imp 18550 18851
imp 1109 18852
imp 6715 18853
imp 11404 18854
imp 17375 18855
all 18856
all 18857
all 18858
imp 11416 1212
imp 11484 1300
imp 18861 89
imp 18862 89
imp 11460 18863
imp 18864 89
imp 18865 89
imp 11424 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 11422 18880
imp 18881 89
imp 18860 18882
imp 18883 89
imp 1206 18884
imp 1109 18885
imp 5282 18886
imp 11028 18887
imp 11004 18888
all 18889
all 18890
all 18891
all 18892
= 1143 1230
= 11523 584
imp 18895 89
all 18896
imp 18897 89
imp 18898 1212
= 1214 3488
imp 18900 89
all 18901
imp 18902 89
= 1219 5350
imp 11571 1303
imp 18905 89
imp 18906 89
imp 18904 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18903 18921
imp 18922 89
imp 18899 18923
imp 18924 89
imp 1206 18925
imp 1109 18926
imp 1204 18927
imp 11094 18928
imp 18894 18929
all 18930
all 18931
all 18932
all 18933
all 18934
spec 1335 1048 3636
spec 18935 861 18936
spec 18893 1002 18937
spec 18859 635 18938
spec 18819 10514 18939
spec 18754 1083 18940
spec 18689 18579 18941
= 18637 1
+ 861 274
s 18944
+ 1048 584
s 18946
= 18947 193
refl 18945
law 18949
subst 18948 18944 591 3636 18950
+ 51 4821
+ 51 18952
= 1 18947
= 18947 1
+ 18952 51
+ 51 4831
+ 18957 51
= 18958 1
+ 4821 51
+ 51 18960
+ 4831 51
+ 51 18962
= 18963 231
= 18962 1
+ 274 8757
+ 584 231
+ 51 1214
= 18967 18968
+ 591 8
+ 5 2756
= 18970 18971
all 18972
spec 34 274 3636
spec 18973 51 18974
spec 18969 584 18975
+ 274 3060
+ 584 3062
= 18978 1214
refl 18977
law 18980
subst 18979 3060 8757 8787 18981
+ 584 2756
= 4836 18983
+ 4875 1
= 18985 18970
all 18986
spec 23 274 3636
spec 18987 584 18988
spec 18984 51 18989
subst 18965 18977 18966 18982 18990
subst 18965 18966 18952 18976 18991
refl 18961
law 18993
subst 18964 18960 18952 18992 18994
+ 18957 1
+ 51 4836
= 18996 18997
spec 11788 4821 11789
spec 18998 51 18999
subst 18959 18961 18953 18995 19000
s 18952
= 1 18958
+ 18952 0
s 19004
+ 18957 0
s 19006
= 19007 193
add0 18952
law 19009
refl 19005
law 19011
subst 19008 19004 18952 19010 19012
addS 18952 0
law 19014
subst 18959 19005 19002 19013 19015
refl 18956
law 19017
subst 19003 18956 19002 19016 19018
= 18946 1
+ 8757 274
+ 8759 584
= 19022 1
+ 51 2227
+ 51 2739
= 19025 231
spec 8785 274 8786
refl 19024
law 19028
subst 19026 2227 4821 19027 19029
+ 8759 1
+ 51 2756
= 19031 19032
spec 11788 584 11789
spec 19033 274 19034
subst 19023 19024 18952 19030 19035
= 18946 4788
= 1048 1
= 1 3062
= 3062 1
= 10748 193
add0 584
law 19042
refl 4796
law 19044
subst 19041 4795 584 19043 19045
addS 584 0
law 19047
subst 19040 4796 861 19046 19048
refl 3060
law 19050
subst 19039 3060 861 19049 19051
subst 19038 3060 8757 8787 19052
refl 18944
law 19054
subst 19037 861 8757 19053 19055
subst 19020 19021 18952 19036 19056
subst 18948 18944 18952 19057 18950
subst 18955 19002 18956 19019 19058
subst 18955 18956 18953 19001 19059
subst 18954 18945 18953 19060 18950
+ 8757 4785
+ 8759 8757
= 19063 1
+ 584 4785
+ 51 19065
+ 591 8757
+ 51 19067
= 19068 231
= 19067 1
+ 591 231
= 19071 19032
+ 762 8
+ 5 4269
= 19073 19074
all 19075
spec 34 584 3636
spec 19076 51 19077
spec 19072 274 19078
subst 19070 19024 18952 19030 19079
refl 19066
law 19081
subst 19069 19065 18952 19080 19082
spec 19033 4785 19034
subst 19064 19066 18953 19083 19084
+ 8757 635
+ 8759 861
= 19087 19031
refl 19086
law 19089
subst 19088 635 4785 4817 19090
+ 1 861
= 18637 19092
refl 18635
law 19094
subst 19093 861 8757 19053 19095
subst 18943 19086 19062 19091 19096
subst 18943 19062 18953 19085 19097
subst 18943 18953 18945 19061 19098
subst 18943 18945 1048 18951 19099
mp 18636 18942 19100
mp 10963 19101 11935
* 1621 112
s 19103
+ 19104 1
= 19105 1699
imp 19106 89
all 19107
imp 19108 89
+ 1704 19103
= 17 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19109 19115
imp 19116 89
imp 19117 89
imp 1696 19118
imp 19119 89
imp 19120 89
imp 254 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 10437 19129
spec 984 584 3636
spec 19130 5 19131
mp 1930 19132 3636
mp 18634 19102 19133
spec 9943 1 9944
mp 10381 19135 3636
mp 18608 19134 19136
* 10514 1083
* 19138 1796
= 19139 1
* 5 18579
* 19141 127
* 861 19142
* 1083 1
* 19144 112
* 635 19145
+ 19143 19146
* 17 1083
* 19148 274
* 1048 19149
* 10515 127
* 861 19151
+ 19150 19152
= 19153 1
+ 14980 8222
* 1048 112
+ 19156 8224
* 193 112
= 19157 19158
= 1 762
= 1 18946
subst 19161 18944 591 3636 19055
refl 591
law 19163
subst 19160 591 18944 19162 19164
= 19157 1
+ 9228 4532
+ 17 19167
+ 17 19168
* 18945 17
* 18947 112
= 1 19171
= 19171 1
* 18953 17
+ 51 18957
* 19175 112
= 19176 1
* 18952 17
+ 5914 19178
* 18957 112
+ 9338 19180
= 19181 1
+ 17 19178
+ 112 19180
= 19184 113
= 19180 1
* 4821 17
+ 5914 19187
* 4831 112
+ 9338 19189
= 19190 1
+ 17 19187
+ 112 19189
= 19193 113
= 19189 1
+ 9336 4390
+ 9339 4401
= 19197 1
+ 9228 4390
+ 9282 4401
+ 9282 1
= 19200 19201
refl 19199
law 19203
subst 19202 4390 4532 8817 19204
+ 1 4401
= 19197 19206
refl 19196
law 19208
subst 19207 9336 9228 9345 19209
subst 19198 19199 19167 19205 19210
* 4831 1
+ 4434 8814
= 19212 19213
spec 10702 584 10703
spec 19214 17 19215
subst 19195 19196 19167 19211 19216
refl 19192
law 19218
subst 19194 19187 19167 19217 19219
+ 1 19189
= 19190 19221
refl 19188
law 19223
subst 19222 5914 17 9351 19224
subst 19191 19192 19168 19220 19225
* 18957 1
+ 55 19212
= 19227 19228
spec 5926 4821 5927
spec 19229 17 19230
subst 19186 19188 19168 19226 19231
refl 19183
law 19233
subst 19185 19178 19168 19232 19234
+ 1 19180
= 19181 19236
refl 19179
law 19238
subst 19237 5914 17 9351 19239
subst 19182 19183 19169 19235 19240
* 19175 1
+ 55 19227
= 19242 19243
spec 5926 18952 5927
spec 19244 17 19245
subst 19177 19179 19169 19241 19246
= 19171 2401
refl 19170
law 19249
subst 19248 18945 18953 19060 19250
subst 19173 19174 19169 19247 19251
subst 19172 19170 19169 19252 19250
+ 17 4532
+ 19254 9280
+ 112 12392
+ 19256 9283
= 19257 1
+ 4532 9280
+ 17 19259
+ 12392 9283
+ 112 19261
= 19262 113
= 19261 1
+ 4532 9228
+ 17 19265
+ 12392 9282
+ 112 19267
= 19268 113
+ 12392 1
+ 1 12392
= 19270 19271
spec 15 4532 3636
spec 19272 9228 19273
refl 19266
law 19275
subst 19269 19265 19167 19274 19276
+ 12392 113
+ 112 19270
= 19278 19279
* 127 762
+ 19281 8
+ 19281 1
+ 5 19283
= 19282 19284
all 19285
spec 34 4532 3636
spec 19286 17 19287
spec 19280 9228 19288
subst 19264 19266 19168 19277 19289
refl 19260
law 19291
subst 19263 19259 19168 19290 19292
+ 19256 1
= 19294 19279
+ 9322 1
+ 127 8
= 19296 19297
all 19298
spec 23 17 3636
spec 19299 4532 19300
spec 19295 9280 19301
subst 19258 19260 19169 19293 19302
+ 19254 8222
+ 19256 8224
= 19305 19294
refl 19304
law 19307
subst 19306 8222 9280 9366 19308
+ 1 8224
= 19157 19310
= 19156 1
* 8757 17
* 8759 112
= 19314 1
+ 5914 4390
+ 9338 4401
= 19317 1
+ 17 4390
+ 112 4401
= 19320 113
refl 19319
law 19322
subst 19321 4390 4532 8817 19323
= 19317 19206
refl 19316
law 19326
subst 19325 5914 17 9351 19327
subst 19318 19319 19254 19324 19328
spec 8864 17 8865
subst 19315 19316 19254 19329 19330
= 19156 2401
refl 14980
law 19333
subst 19332 861 8757 19053 19334
subst 19312 19313 19254 19331 19335
refl 19155
law 19337
subst 19311 14980 19254 19336 19338
subst 19166 19304 19255 19309 19339
subst 19166 19255 19169 19303 19340
subst 19166 19169 19170 19253 19341
subst 19159 18944 591 19165 19342
* 1048 1
+ 19344 19152
= 19345 19157
= 1 19149
= 3465 591
imp 7695 1212
imp 7725 18027
imp 19350 89
imp 19351 89
imp 7701 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 7700 19366
imp 19367 89
imp 19349 19368
imp 19369 89
= 3460 762
= 9252 112
imp 18649 19372
imp 1906 19373
imp 11824 19374
imp 19371 19375
imp 18185 19376
= 5229 795
= 2658 127
imp 18715 19379
imp 2278 19380
imp 12017 19381
imp 19378 19382
imp 18210 19383
all 19384
= 5224 1004
imp 18780 13589
imp 1294 19387
imp 1257 19388
imp 19386 19389
imp 18242 19390
all 19391
all 19392
imp 1109 1296
imp 2786 19394
imp 7725 19395
imp 7701 19396
imp 18274 19397
all 19398
all 19399
all 19400
imp 12120 1212
imp 12153 1300
imp 19403 89
imp 19404 89
imp 8594 19405
imp 19406 89
imp 19407 89
imp 12129 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 12127 19422
imp 19423 89
imp 19402 19424
imp 19425 89
imp 4310 1553
imp 7795 19427
imp 7771 19428
imp 19426 19429
all 19430
all 19431
all 19432
all 19433
= 12192 584
imp 19435 89
all 19436
imp 19437 89
imp 19438 1212
= 1214 1258
imp 19440 89
all 19441
imp 19442 89
= 1219 4987
imp 12238 1303
imp 19445 89
imp 19446 89
imp 19444 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19443 19461
imp 19462 89
imp 19439 19463
imp 19464 89
= 1143 1229
imp 7866 1554
imp 19466 19467
imp 19465 19468
all 19469
all 19470
all 19471
all 19472
all 19473
spec 1563 591 3636
spec 19474 584 19475
spec 19434 127 19476
spec 19401 635 19477
spec 19393 17 19478
spec 19385 5 19479
spec 19377 18579 19480
mp 19370 19481 3636
= 3460 1
subst 19161 18944 18952 19057 19055
= 3460 2756
refl 3465
law 19486
subst 19485 635 4785 4817 19487
subst 19483 19065 18952 19080 19488
subst 19483 18952 18944 19484 19489
subst 19483 18944 591 3636 19490
mp 19348 19482 19491
mp 1906 19492 3636
mp 1930 19493 3636
mp 18608 19494 19136
refl 19142
law 19496
subst 19347 19142 17 19495 19497
* 861 1
+ 19156 19499
= 19500 19157
= 1 19151
= 18944 591
imp 17338 13587
imp 6715 13593
imp 19505 89
imp 19506 89
imp 7725 19507
imp 19508 89
imp 19509 89
imp 17344 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 17343 19524
imp 19525 89
imp 19504 19526
imp 19527 89
= 4715 1013
imp 19529 89
all 19530
imp 19531 89
imp 19532 1212
= 4698 795
imp 19534 89
all 19535
imp 19536 89
= 5246 1266
imp 5282 1300
imp 19539 89
imp 19540 89
imp 7795 19541
imp 19542 89
imp 19543 89
imp 19538 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19537 19558
imp 19559 89
imp 19533 19560
imp 19561 89
= 18946 762
* 18650 127
= 19564 112
imp 9915 19565
imp 10963 19566
imp 11824 19567
imp 19563 19568
imp 19562 19569
= 5453 1153
imp 19571 89
all 19572
imp 19573 89
imp 19574 10998
= 4715 1004
imp 19576 89
all 19577
imp 19578 89
= 5348 1229
imp 5385 11034
imp 19581 89
imp 19582 89
imp 7866 19583
imp 19584 89
imp 19585 89
imp 19580 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19579 19600
imp 19601 89
imp 19575 19602
imp 19603 89
+ 1013 591
= 19605 795
= 1649 127
imp 10437 19607
imp 3930 19608
imp 12017 19609
imp 19606 19610
imp 19604 19611
all 19612
= 8349 1621
imp 19614 89
all 19615
imp 19616 89
imp 19617 11064
= 5453 1145
imp 19619 89
all 19620
imp 19621 89
= 5458 1258
imp 5495 11100
imp 19624 89
imp 19625 89
imp 8394 19626
imp 19627 89
imp 19628 89
imp 19623 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19622 19643
imp 19644 89
imp 19618 19645
imp 19646 89
+ 1153 762
= 19648 1004
imp 11904 2659
imp 3523 19650
imp 1257 19651
imp 19649 19652
imp 19647 19653
all 19654
all 19655
= 8436 1586
imp 19657 89
all 19658
imp 19659 89
imp 19660 11167
= 8349 1266
imp 19662 89
all 19663
imp 19664 89
= 11287 1221
imp 11348 11214
imp 19667 89
imp 19668 89
imp 8483 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19665 19686
imp 19687 89
imp 19661 19688
imp 19689 89
imp 1109 13589
imp 6715 19691
imp 7725 19692
imp 17344 19693
imp 19690 19694
all 19695
all 19696
all 19697
= 8548 1267
imp 19699 89
all 19700
imp 19701 89
imp 19702 1212
= 8436 1229
imp 19704 89
all 19705
imp 19706 89
= 11423 4276
imp 8594 18863
imp 19709 89
imp 19710 89
imp 19708 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19707 19725
imp 19726 89
imp 19703 19727
imp 19728 89
imp 5282 1553
imp 7795 19730
imp 19538 19731
imp 19729 19732
all 19733
all 19734
all 19735
all 19736
spec 19474 861 19475
spec 19737 112 19738
spec 19698 274 19739
spec 19656 17 19740
spec 19613 1083 19741
spec 19570 1 19742
mp 19528 19743 3636
mp 19503 19744 3636
mp 1906 19745 3636
mp 18634 19746 19133
mp 10381 19747 3636
refl 19145
law 19749
subst 19502 19145 17 19748 19750
subst 19501 17 19145 19751 19338
subst 19346 17 19142 19498 19752
subst 19154 19155 10514 19343 19753
* 1 2464
* 5 869
* 1 19756
* 274 584
* 112 19758
* 5 19759
* 1 19760
* 5 9282
* 1 19762
* 5 127
* 1 19764
* 127 274
* 5 19766
* 1 19767
* 127 19758
* 5 19769
* 1 19770
* 5 15014
* 1 19772
+ 19771 19773
+ 19768 19774
+ 19765 19775
+ 19763 19776
+ 19761 19777
+ 19757 19778
+ 19755 19779
= 1 19153
+ 19761 19763
+ 19757 19782
+ 19755 19783
+ 19776 19784
* 17 19758
* 5 19786
* 584 591
* 274 19788
* 17 19789
* 5 19790
+ 19791 10523
+ 19787 19792
+ 10520 19793
* 5 14823
* 17 15014
* 5 19796
* 127 19788
* 17 19798
* 5 19799
* 127 591
* 17 19801
* 5 19802
+ 19800 19803
+ 19797 19804
+ 19795 19805
+ 19794 19806
= 19807 1
+ 19763 19775
+ 19761 19809
+ 19757 19810
+ 19755 19811
+ 19765 19812
+ 19803 19793
+ 19800 19814
+ 19797 19815
+ 19795 19816
+ 10520 19817
= 19818 1
+ 19765 19811
+ 19755 19820
+ 10520 19816
+ 19795 19822
+ 19795 1
= 19823 19824
= 19822 1
+ 19765 19810
+ 19757 19827
+ 10520 19815
+ 19797 19829
+ 19797 1
= 19830 19831
= 19829 1
+ 19765 19809
+ 19761 19834
+ 10520 19814
+ 19800 19836
+ 19800 1
= 19837 19838
+ 19803 1
+ 10520 19840
+ 10520 1
+ 19803 19842
= 19841 19843
+ 10542 8
+ 5 10544
= 19845 19846
all 19847
spec 34 19765 3636
spec 19848 19763 19849
spec 19844 19775 19850
refl 19835
law 19852
subst 19839 19834 19777 19851 19853
+ 10520 19838
+ 19800 19842
= 19855 19856
spec 19848 19761 19849
spec 19857 19809 19858
subst 19833 19835 19778 19854 19859
refl 19828
law 19861
subst 19832 19827 19778 19860 19862
+ 10520 19831
+ 19797 19842
= 19864 19865
spec 19848 19757 19849
spec 19866 19810 19867
subst 19826 19828 19779 19863 19868
refl 19821
law 19870
subst 19825 19820 19779 19869 19871
+ 10520 19824
+ 19795 19842
= 19873 19874
spec 19848 19755 19849
spec 19875 19811 19876
subst 19819 19821 19780 19872 19877
+ 19775 19784
+ 19765 19879
+ 19793 19806
+ 10520 19881
= 19882 19842
= 19881 1
+ 19763 19774
+ 19761 19885
+ 19757 19886
+ 19755 19887
+ 19768 19888
+ 19803 19792
+ 19800 19890
+ 19797 19891
+ 19795 19892
+ 19787 19893
= 19894 1
+ 19768 19887
+ 19755 19896
+ 19787 19892
+ 19795 19898
= 19899 19824
= 19898 1
+ 19768 19886
+ 19757 19902
+ 19787 19891
+ 19797 19904
= 19905 19831
= 19904 1
+ 19768 19885
+ 19761 19908
+ 19787 19890
+ 19800 19910
= 19911 19838
+ 19787 19840
+ 19787 1
+ 19803 19914
= 19913 19915
* 112 19788
* 17 19917
+ 19918 8
+ 19918 1
+ 5 19920
= 19919 19921
all 19922
spec 34 19768 3636
spec 19923 19763 19924
spec 19916 19774 19925
refl 19909
law 19927
subst 19912 19908 19809 19926 19928
+ 19787 19838
+ 19800 19914
= 19930 19931
spec 19923 19761 19924
spec 19932 19885 19933
subst 19907 19909 19810 19929 19934
refl 19903
law 19936
subst 19906 19902 19810 19935 19937
+ 19787 19831
+ 19797 19914
= 19939 19940
spec 19923 19757 19924
spec 19941 19886 19942
subst 19901 19903 19811 19938 19943
refl 19897
law 19945
subst 19900 19896 19811 19944 19946
+ 19787 19824
+ 19795 19914
= 19948 19949
spec 19923 19755 19924
spec 19950 19887 19951
subst 19895 19897 19812 19947 19952
+ 19774 19784
+ 19768 19954
+ 19792 19806
+ 19787 19956
= 19957 19914
= 19956 1
+ 19763 19773
+ 19761 19960
+ 19757 19961
+ 19755 19962
+ 19771 19963
+ 19803 10523
+ 19800 19965
+ 19797 19966
+ 19795 19967
+ 19791 19968
= 19969 1
+ 19771 19962
+ 19755 19971
+ 19791 19967
+ 19795 19973
= 19974 19824
= 19973 1
+ 19771 19961
+ 19757 19977
+ 19791 19966
+ 19797 19979
= 19980 19831
= 19979 1
+ 19771 19960
+ 19761 19983
+ 19791 19965
+ 19800 19985
= 19986 19838
+ 19791 19840
+ 19791 1
+ 19803 19989
= 19988 19990
* 591 762
* 584 19992
* 112 19993
* 17 19994
+ 19995 8
+ 19995 1
+ 5 19997
= 19996 19998
all 19999
spec 34 19771 3636
spec 20000 19763 20001
spec 19991 19773 20002
refl 19984
law 20004
subst 19987 19983 19885 20003 20005
+ 19791 19838
+ 19800 19989
= 20007 20008
spec 20000 19761 20001
spec 20009 19960 20010
subst 19982 19984 19886 20006 20011
refl 19978
law 20013
subst 19981 19977 19886 20012 20014
+ 19791 19831
+ 19797 19989
= 20016 20017
spec 20000 19757 20001
spec 20018 19961 20019
subst 19976 19978 19887 20015 20020
refl 19972
law 20022
subst 19975 19971 19887 20021 20023
+ 19791 19824
+ 19795 19989
= 20025 20026
spec 20000 19755 20001
spec 20027 19962 20028
subst 19970 19972 19888 20024 20029
+ 19773 19784
+ 19771 20031
+ 10523 19806
+ 19791 20033
= 20034 19989
= 20033 1
+ 19773 19783
+ 19755 20037
+ 10523 19805
+ 19795 20039
= 20040 19824
= 20039 1
+ 19773 19782
+ 19757 20043
+ 10523 19804
+ 19797 20045
= 20046 19831
= 20045 1
+ 19773 19763
+ 19761 20049
+ 10523 19803
+ 19800 20051
= 20052 19838
+ 10523 1
+ 1 10523
= 20054 20055
spec 15 19773 3636
spec 20056 19763 20057
refl 20050
law 20059
subst 20053 20049 19960 20058 20060
+ 10523 19838
+ 19800 20054
= 20062 20063
* 112 10530
* 17 20065
+ 20066 8
+ 20066 1
+ 5 20068
= 20067 20069
all 20070
spec 34 19773 3636
spec 20071 19761 20072
spec 20064 19763 20073
subst 20048 20050 19961 20061 20074
refl 20044
law 20076
subst 20047 20043 19961 20075 20077
+ 10523 19831
+ 19797 20054
= 20079 20080
spec 20071 19757 20072
spec 20081 19782 20082
subst 20042 20044 19962 20078 20083
refl 20038
law 20085
subst 20041 20037 19962 20084 20086
+ 10523 19824
+ 19795 20054
= 20088 20089
spec 20071 19755 20072
spec 20090 19783 20091
subst 20036 20038 19963 20087 20092
refl 20032
law 20094
subst 20035 20031 19963 20093 20095
+ 19792 1
+ 19791 20054
= 20097 20098
+ 19995 5
+ 20100 1
= 20101 19996
all 20102
spec 23 19771 3636
spec 20103 19773 20104
spec 20099 19784 20105
subst 19959 20032 19964 20096 20106
subst 19959 19964 19888 20030 20107
refl 19955
law 20109
subst 19958 19954 19888 20108 20110
+ 19793 1
+ 19787 20097
= 20112 20113
+ 19918 5
+ 20115 1
= 20116 19919
all 20117
spec 23 19768 3636
spec 20118 19774 20119
spec 20114 19784 20120
subst 19884 19955 19889 20111 20121
subst 19884 19889 19812 19953 20122
refl 19880
law 20124
subst 19883 19879 19812 20123 20125
+ 19794 1
+ 10520 20112
= 20127 20128
+ 10542 5
+ 20130 1
= 20131 19845
all 20132
spec 23 19765 3636
spec 20133 19775 20134
spec 20129 19784 20135
subst 19808 19880 19813 20126 20136
subst 19808 19813 19780 19878 20137
+ 19776 19146
+ 19794 19152
= 20140 20127
= 19152 1
+ 19755 19763
* 4785 20143
+ 19795 19803
* 8757 20145
= 20146 1
+ 19757 19761
+ 20143 20148
+ 19797 19800
+ 20145 20150
= 20151 1
+ 19763 20148
+ 19755 20153
+ 19803 20150
+ 19795 20155
= 20156 19824
= 20155 1
+ 19763 19761
+ 19757 20159
+ 19803 19800
+ 19797 20161
= 20162 19831
+ 1 19803
= 19840 20164
spec 15 19763 3636
spec 20165 19761 20166
refl 20160
law 20168
subst 20163 20159 19782 20167 20169
+ 19803 19831
+ 19797 19840
= 20171 20172
* 274 762
* 112 20174
* 17 20175
+ 20176 8
+ 20176 1
+ 5 20178
= 20177 20179
all 20180
spec 34 19763 3636
spec 20181 19757 20182
spec 20173 19761 20183
subst 20158 20160 19783 20170 20184
refl 20154
law 20186
subst 20157 20153 19783 20185 20187
+ 20145 1
+ 19795 19840
= 20189 20190
* 17 869
+ 20192 5
+ 20193 1
+ 20192 8
= 20194 20195
all 20196
spec 23 19755 3636
spec 20197 19763 20198
spec 20191 20148 20199
subst 20152 20154 19784 20188 20200
* 51 20143
* 274 20143
+ 20202 20203
* 51 20145
* 584 20145
+ 20205 20206
= 20207 1
+ 20143 20203
+ 20145 20206
= 20210 20189
= 20206 1
* 274 19755
* 274 19763
+ 20213 20214
* 584 19795
* 584 19803
+ 20216 20217
= 20218 1
+ 19757 20214
+ 19797 20217
= 20221 19831
= 20217 1
* 274 19762
* 1 20224
* 584 19802
* 5 20226
= 20227 59
= 20226 1
* 274 9282
* 5 20230
* 584 19801
* 17 20232
= 20233 70
= 20232 1
* 869 584
* 15014 1
* 127 4434
= 20237 20238
* 4421 1
* 274 59
= 20240 20241
all 20242
spec 86 112 3636
spec 20243 274 20244
spec 20239 584 20245
* 14753 584
* 14771 591
= 20248 8711
spec 4436 112 4437
refl 20247
law 20251
subst 20249 14753 869 20250 20252
= 1 20248
* 14771 1
* 584 8747
= 20255 20256
spec 10576 112 10577
spec 20257 584 20258
subst 20254 20247 20230 20259 20252
subst 20235 20247 20236 20253 20260
subst 20235 20236 19759 20246 20261
refl 20231
law 20263
subst 20234 20230 19759 20262 20264
* 275 9282
spec 10589 9282 10590
* 4421 9282
* 4390 19801
* 1 19801
= 20269 20270
refl 20268
law 20272
subst 20271 4421 275 4438 20273
= 1 20269
spec 10602 9282 10603
subst 20275 20268 20224 20276 20273
subst 20229 20268 20266 20274 20277
subst 20229 20266 20231 20267 20278
subst 20229 20231 19760 20265 20279
refl 20225
law 20281
subst 20228 20224 19760 20280 20282
* 9192 19762
* 2327 1
* 5 4434
= 20285 20286
spec 85 274 9249
spec 20287 19762 20288
* 9295 19762
* 8827 19802
* 1 19802
= 20291 20292
refl 20290
law 20294
subst 20293 9295 9192 9299 20295
= 1 20291
* 8827 1
* 584 59
= 20298 20299
spec 10576 1 10577
spec 20300 19762 20301
subst 20297 20290 20214 20302 20295
subst 20223 20290 20284 20296 20303
subst 20223 20284 20225 20289 20304
subst 20223 20225 19761 20283 20305
refl 20220
law 20307
subst 20222 20214 19761 20306 20308
+ 1 20217
= 20218 20310
= 20216 1
* 274 2464
* 1 20313
* 584 14823
* 5 20315
= 20316 59
= 20315 1
* 5 14753
* 17 14771
= 20320 70
refl 20319
law 20322
subst 20321 14753 869 20250 20323
* 275 112
spec 10589 112 10590
* 4421 112
* 4390 127
= 20328 10324
refl 20327
law 20330
subst 20329 4421 275 4438 20331
= 1 20328
spec 10602 112 10603
subst 20333 20327 20313 20334 20331
subst 20318 20327 20325 20332 20335
subst 20318 20325 20319 20326 20336
subst 20318 20319 19756 20324 20337
refl 20314
law 20339
subst 20317 20313 19756 20338 20340
* 9192 2464
spec 20287 2464 20288
* 9295 2464
* 8827 14823
* 1 14823
= 20345 20346
refl 20344
law 20348
subst 20347 9295 9192 9299 20349
= 1 20345
spec 20300 2464 20301
subst 20351 20344 20213 20352 20349
subst 20312 20344 20342 20350 20353
subst 20312 20342 20314 20343 20354
subst 20312 20314 19757 20341 20355
refl 20215
law 20357
subst 20311 20213 19757 20356 20358
subst 20219 20220 20148 20309 20359
* 584 19824
+ 20216 4434
= 20361 20362
spec 10735 19755 10736
spec 20363 19763 20364
subst 20212 20215 20148 20360 20365
refl 20209
law 20367
subst 20211 20203 20148 20366 20368
+ 1 20206
= 20207 20370
= 20205 1
* 51 19755
* 51 19763
+ 20373 20374
* 51 19795
* 51 19803
+ 20376 20377
= 20378 1
+ 19755 20374
+ 19795 20377
= 20381 19824
spec 56 19763 3636
refl 20380
law 20384
subst 20382 20374 19763 20383 20385
+ 1 20377
= 20378 20387
spec 56 19755 3636
refl 20375
law 20390
subst 20388 20373 19755 20389 20391
subst 20379 20380 20143 20386 20392
* 51 19824
+ 20376 55
= 20394 20395
* 51 8
+ 240 55
= 20397 20398
all 20399
spec 74 51 3636
spec 20400 19755 20401
spec 20396 19763 20402
subst 20372 20375 20143 20393 20403
refl 20204
law 20405
subst 20371 20202 20143 20404 20406
subst 20208 20209 20149 20369 20407
spec 9358 20143 9359
subst 20147 20204 20149 20408 20409
subst 20147 20149 19784 20201 20410
* 4785 19145
* 8757 19151
= 20413 9356
= 19151 1
* 1 2327
+ 64 20416
* 20417 112
* 10774 127
= 20419 1
* 64 112
* 20416 112
+ 20421 20422
* 5915 127
* 10547 127
+ 20424 20425
= 20426 1
+ 19755 20422
+ 19795 20425
= 20429 19824
= 20425 1
* 2327 112
* 1 20432
* 8683 127
* 5 20434
= 20435 59
= 20434 1
* 5 9339
* 591 127
* 17 20439
= 20440 70
spec 8815 112 8816
refl 20438
law 20443
subst 20441 9339 9282 20442 20444
spec 8824 112 8825
subst 20437 20438 19762 20445 20446
refl 20433
law 20448
subst 20436 20432 19762 20447 20449
* 10547 1
* 5 8822
= 20451 20452
spec 85 2327 9249
spec 20453 112 20454
subst 20431 20433 19763 20450 20455
refl 20428
law 20457
subst 20430 20422 19763 20456 20458
+ 1 20425
= 20426 20460
* 5915 1
* 5 70
= 20462 20463
spec 85 5 9249
spec 20464 112 20465
refl 20423
law 20467
subst 20461 20421 19755 20466 20468
subst 20427 20428 20143 20459 20469
* 10774 1
+ 20462 20451
= 20471 20472
+ 8693 5
* 20474 1
+ 8699 59
= 20475 20476
all 20477
spec 80 64 3636
spec 20478 20416 20479
spec 20473 112 20480
subst 20420 20423 20143 20470 20481
= 19151 10324
= 10515 1
* 8681 1
= 10846 1
+ 59 20285
= 10851 1
+ 64 20285
+ 5915 1
= 10855 20490
= 10850 1
* 5 4435
= 10859 1
* 64 584
spec 20464 584 20465
= 10864 8711
= 70 5892
spec 66 5 3636
spec 20498 1 20499
refl 2658
law 20501
subst 20497 59 64 20500 20502
= 1 10864
spec 8705 1 8706
spec 84 584 20505
subst 20504 2658 20493 20506 20502
subst 20494 2658 20495 20503 20507
subst 20494 20495 20416 20496 20508
= 10875 70
spec 8815 1 8816
refl 20286
law 20512
subst 20510 4434 4435 20511 20513
spec 8824 1 8825
subst 20492 20286 20493 20514 20515
subst 20492 20493 20416 20509 20516
refl 20489
law 20518
subst 20491 20285 20416 20517 20519
+ 1 10850
= 10851 20521
refl 20487
law 20523
subst 20522 59 64 20500 20524
subst 20488 20489 20417 20520 20525
* 8684 1
+ 70 8822
= 20527 20528
* 135 1
+ 328 59
= 20530 20531
all 20532
spec 80 5 3636
spec 20533 2327 20534
spec 20529 1 20535
subst 20486 20487 20417 20526 20536
= 10515 64
= 10514 1
= 10514 5892
refl 1083
law 20541
subst 20540 861 8757 19053 20542
subst 20539 8896 8681 8915 20543
refl 19144
law 20545
subst 20538 1083 8681 20544 20546
subst 20484 20485 20417 20537 20547
subst 20483 19144 20417 20548 19750
subst 20415 20418 20143 20482 20549
refl 20412
law 20551
subst 20414 19145 20143 20550 20552
* 1 19151
= 19152 20554
refl 19146
law 20556
subst 20555 635 4785 4817 20557
subst 20142 20412 20144 20553 20558
subst 20142 20144 19784 20411 20559
refl 20139
law 20561
subst 20141 19146 19784 20560 20562
+ 1 19152
= 19153 20564
= 19150 1
+ 19765 19768
* 8757 20567
+ 10520 19787
* 8759 20569
= 20570 1
+ 20567 19774
+ 20569 1
+ 10520 19914
= 20573 20574
spec 20133 19768 20134
spec 20575 19774 20576
* 51 20567
* 584 20567
+ 20578 20579
* 51 20569
* 591 20569
+ 20581 20582
= 20583 1
+ 20567 20579
+ 20569 20582
= 20586 20573
= 20582 1
+ 19773 19771
spec 20056 19771 20057
* 584 19765
* 584 19768
+ 20591 20592
* 591 10520
* 591 19787
+ 20594 20595
= 20596 1
+ 19773 20592
+ 10523 20595
= 20599 20054
= 20595 1
* 584 19767
* 1 20602
* 591 19786
* 5 20604
= 20605 59
= 20604 1
* 584 19766
* 5 20608
* 591 19758
* 17 20610
= 20611 70
= 20610 1
* 584 274
* 127 20614
* 591 584
* 274 20616
= 20617 9295
spec 8815 274 8816
refl 20615
law 20620
subst 20618 20614 19758 20619 20621
* 15014 274
* 10521 1
* 274 8814
= 20624 20625
all 20300
spec 86 127 3636
spec 20627 584 20628
spec 20626 274 20629
* 14771 274
* 10796 584
= 20632 4435
spec 8815 127 8816
refl 20631
law 20635
subst 20633 14771 15014 20634 20636
= 1 20632
* 10796 1
* 591 9295
= 20639 20640
spec 8844 127 8845
spec 20641 274 20642
subst 20638 20631 20608 20643 20636
subst 20613 20631 20623 20637 20644
subst 20613 20623 20615 20630 20645
subst 20613 20615 19769 20622 20646
refl 20609
law 20648
subst 20612 20608 19769 20647 20649
* 2327 19766
spec 8824 19766 8825
* 8827 19766
* 8829 19758
* 1 19758
= 20654 20655
refl 20653
law 20657
subst 20656 8827 2327 8832 20658
= 1 20654
spec 8839 19766 8846
subst 20660 20653 20602 20661 20658
subst 20607 20653 20651 20659 20662
subst 20607 20651 20609 20652 20663
subst 20607 20609 19770 20650 20664
refl 20603
law 20666
subst 20606 20602 19770 20665 20667
* 4435 19767
* 830 1
* 5 8814
= 20670 20671
spec 85 584 9249
spec 20672 19767 20673
* 4434 19767
* 10572 19786
* 1 19786
= 20676 20677
refl 20675
law 20679
subst 20678 4434 4435 20511 20680
= 1 20676
spec 8844 1 8845
spec 10575 19767 20683
subst 20682 20675 20592 20684 20680
subst 20601 20675 20669 20681 20685
subst 20601 20669 20603 20674 20686
subst 20601 20603 19771 20668 20687
refl 20598
law 20689
subst 20600 20592 19771 20688 20690
+ 1 20595
= 20596 20692
= 20594 1
* 584 19764
* 1 20695
* 591 9228
* 5 20697
= 20698 59
= 20697 1
* 5 14771
= 10797 70
refl 20701
law 20703
subst 20702 14771 15014 20634 20704
* 2327 127
spec 8824 127 8825
* 8827 127
* 8829 274
= 20709 9192
refl 20708
law 20711
subst 20710 8827 2327 8832 20712
= 1 20709
spec 8839 127 8846
subst 20714 20708 20695 20715 20712
subst 20700 20708 20706 20713 20716
subst 20700 20706 20701 20707 20717
subst 20700 20701 19772 20705 20718
refl 20696
law 20720
subst 20699 20695 19772 20719 20721
* 4435 19764
spec 20672 19764 20673
* 4434 19764
* 10572 9228
= 20726 9229
refl 20725
law 20728
subst 20727 4434 4435 20511 20729
= 1 20726
spec 10575 19764 20683
subst 20731 20725 20591 20732 20729
subst 20694 20725 20723 20730 20733
subst 20694 20723 20696 20724 20734
subst 20694 20696 19773 20722 20735
refl 20593
law 20737
subst 20693 20591 19773 20736 20738
subst 20597 20598 20589 20691 20739
* 591 19842
+ 20594 8814
= 20741 20742
* 762 8
+ 8840 10619
= 20744 20745
all 20746
spec 74 584 3636
spec 20747 19765 20748
spec 20743 19768 20749
subst 20588 20593 20589 20740 20750
subst 20588 20589 19774 20590 20751
refl 20585
law 20753
subst 20587 20579 19774 20752 20754
+ 1 20582
= 20583 20756
= 20581 1
* 51 19765
* 51 19768
+ 20759 20760
* 51 10520
* 51 19787
+ 20762 20763
= 20764 1
+ 19765 20760
+ 10520 20763
= 20767 19842
spec 56 19768 3636
refl 20766
law 20770
subst 20768 20760 19768 20769 20771
+ 1 20763
= 20764 20773
spec 56 19765 3636
refl 20761
law 20776
subst 20774 20759 19765 20775 20777
subst 20765 20766 20567 20772 20778
* 51 19842
+ 20762 55
= 20780 20781
spec 20400 19765 20401
spec 20782 19768 20783
subst 20758 20761 20567 20779 20784
refl 20580
law 20786
subst 20757 20578 20567 20785 20787
subst 20584 20585 20572 20755 20788
spec 8864 20567 8865
subst 20571 20580 20572 20789 20790
subst 20571 20572 19776 20577 20791
* 8757 19142
* 8759 19149
= 20794 8862
= 19149 1
* 1 275
+ 64 20797
* 20798 127
* 8678 274
= 20800 1
* 64 127
* 20797 127
+ 20802 20803
* 8677 274
+ 10779 20805
= 20806 1
+ 19765 20803
+ 10520 20805
= 20809 19842
= 20805 1
* 275 127
* 1 20812
* 4532 274
* 5 20814
= 20815 59
= 20814 1
* 274 127
* 5 20818
* 17 20614
= 20820 70
spec 4436 127 4437
refl 20819
law 20823
subst 20821 20818 19766 20822 20824
spec 10589 127 10590
subst 20817 20819 19767 20825 20826
refl 20813
law 20828
subst 20816 20812 19767 20827 20829
* 8677 1
* 5 10587
= 20831 20832
spec 85 275 9249
spec 20833 127 20834
subst 20811 20813 19768 20830 20835
refl 20808
law 20837
subst 20810 20803 19768 20836 20838
+ 1 20805
= 20806 20840
spec 20464 127 20465
refl 20804
law 20843
subst 20841 20802 19765 20842 20844
subst 20807 20808 20567 20839 20845
* 8678 1
+ 20462 20831
= 20847 20848
spec 20478 20797 20479
spec 20849 127 20850
subst 20801 20804 20567 20846 20851
= 19149 9192
= 19148 1
* 5 9193
= 8682 1
* 5 9192
+ 59 20857
= 8688 1
+ 64 20857
= 8692 20490
= 8687 1
* 64 274
spec 20464 274 20465
= 8709 4435
refl 1649
law 20866
subst 20865 59 64 20500 20867
= 1 8709
spec 84 274 20505
subst 20869 1649 20857 20870 20867
subst 20862 1649 20863 20868 20871
subst 20862 20863 20797 20864 20872
refl 20860
law 20874
subst 20861 20857 20797 20873 20875
+ 1 8687
= 8688 20877
refl 20858
law 20879
subst 20878 59 64 20500 20880
subst 20859 20860 20798 20876 20881
spec 8778 1 8779
spec 72 9192 20883
subst 20856 20858 20798 20882 20884
= 19148 70
= 1083 1
* 4785 1
= 8896 1
+ 55 9295
= 8899 1
+ 1 9295
= 8902 8
refl 20892
law 20894
subst 20893 9295 9192 9299 20895
+ 1 8827
= 8899 20897
spec 56 1 3636
refl 20890
law 20900
subst 20898 55 1 20899 20901
subst 20891 20892 9193 20896 20902
spec 9358 1 9359
subst 20889 20890 9193 20903 20904
= 1083 64
refl 18579
law 20907
subst 20906 635 4785 4817 20908
subst 20887 20888 9193 20905 20909
refl 19141
law 20911
subst 20886 18579 9193 20910 20912
subst 20854 20855 20798 20885 20913
subst 20853 19141 20798 20914 19497
subst 20796 20799 20567 20852 20915
refl 20793
law 20917
subst 20795 19142 20567 20916 20918
* 1 19149
= 19150 20920
refl 19143
law 20922
subst 20921 861 8757 19053 20923
subst 20566 20793 20568 20919 20924
subst 20566 20568 19776 20792 20925
refl 19147
law 20927
subst 20565 19143 19776 20926 20928
subst 19154 20139 19785 20563 20929
subst 19154 19785 19780 20138 20930
subst 19781 19147 19780 20931 20928
* 5 19758
* 1 20933
+ 20934 20416
+ 20797 20935
+ 64 20936
* 20937 6964
* 17 19788
* 5 20939
+ 20940 10547
+ 8677 20941
+ 5915 20942
* 20943 4857
= 20944 1
+ 19755 19765
+ 20946 19811
+ 19795 10520
+ 20948 19816
= 20949 1
+ 20948 1
= 20951 19874
spec 20197 19765 20198
spec 20952 19811 20953
subst 20950 19821 19780 19872 20954
* 64 6964
* 20936 6964
+ 20956 20957
* 5915 4857
* 20942 4857
+ 20959 20960
= 20961 1
+ 20946 20957
+ 20948 20960
= 20964 20951
= 20960 1
+ 19757 19768
+ 20967 19886
+ 19797 19787
+ 20969 19891
= 20970 1
+ 20969 1
= 20972 19940
* 112 10521
* 17 20974
+ 20975 5
+ 20976 1
+ 20975 8
= 20977 20978
all 20979
spec 23 19757 3636
spec 20980 19768 20981
spec 20973 19886 20982
subst 20971 19903 19811 19938 20983
* 20797 6964
* 20935 6964
+ 20985 20986
* 8677 4857
* 20941 4857
+ 20988 20989
= 20990 1
+ 20967 20986
+ 20969 20989
= 20993 20972
= 20989 1
+ 19761 19771
+ 20996 19960
+ 19800 19791
+ 20998 19965
= 20999 1
+ 20998 1
= 21001 20008
* 274 19992
* 112 21003
* 17 21004
+ 21005 5
+ 21006 1
+ 21005 8
= 21007 21008
all 21009
spec 23 19761 3636
spec 21010 19771 21011
spec 21002 19960 21012
subst 21000 19984 19886 20006 21013
* 20934 6964
* 20416 6964
+ 21015 21016
* 20940 4857
* 10547 4857
+ 21018 21019
= 21020 1
+ 20996 21016
+ 20998 21019
= 21023 21001
= 21019 1
* 20416 127
+ 20422 21026
+ 20425 10780
= 21028 1
+ 19763 21026
+ 19803 10780
= 21031 19840
= 10780 1
* 1 20706
= 10791 59
= 10790 1
subst 21036 20701 19772 20705 20707
refl 21034
law 21038
subst 21035 20706 19772 21037 21039
spec 20453 127 20454
subst 21033 21034 19773 21040 21041
refl 21030
law 21043
subst 21032 21026 19773 21042 21044
+ 1 10780
= 21028 21046
refl 21027
law 21048
subst 21047 20422 19763 20456 21049
subst 21029 21030 19960 21045 21050
* 10547 128
+ 20425 20451
= 21052 21053
* 10550 8
* 10550 5
+ 21056 10814
= 21055 21057
all 21058
spec 74 20416 3636
spec 21059 112 21060
spec 21054 127 21061
subst 21025 21027 19960 21051 21062
refl 21022
law 21064
subst 21024 21016 19960 21063 21065
+ 1 21019
= 21020 21067
= 21018 1
* 20934 112
* 20934 127
+ 21070 21071
* 20940 127
* 20940 274
+ 21073 21074
= 21075 1
+ 19761 21071
+ 19800 21074
= 21078 19838
= 21074 1
* 20933 127
* 1 21081
* 20939 274
* 5 21083
= 21084 59
= 21083 1
* 19758 127
* 5 21087
* 19788 274
* 17 21089
= 21090 70
= 21089 1
* 274 15014
* 584 10521
= 21094 1
* 19766 584
* 19758 1
* 274 4434
= 21097 21098
spec 20627 274 20628
spec 21099 584 21100
* 20818 584
* 20614 591
= 21103 8711
refl 21102
law 21105
subst 21104 20818 19766 20822 21106
= 1 21103
* 20614 1
* 584 9295
= 21109 21110
spec 10576 127 10577
spec 21111 584 21112
subst 21108 21102 21093 21113 21106
subst 21095 21102 21096 21107 21114
subst 21095 21096 19769 21101 21115
* 274 14771
* 584 10796
= 21118 4434
refl 21117
law 21120
subst 21119 14771 15014 20634 21121
* 19788 1
* 584 8814
= 21123 21124
spec 10576 584 10577
spec 21125 127 21126
subst 21092 21117 21093 21122 21127
subst 21092 21093 19769 21116 21128
refl 21088
law 21130
subst 21091 21087 19769 21129 21131
* 20939 1
* 17 21123
= 21133 21134
spec 8705 19758 8706
spec 21135 127 21136
subst 21086 21088 19770 21132 21137
refl 21082
law 21139
subst 21085 21081 19770 21138 21140
* 20940 1
* 5 21133
= 21142 21143
spec 85 20933 9249
spec 21144 127 21145
subst 21080 21082 19771 21141 21146
refl 21077
law 21148
subst 21079 21071 19771 21147 21149
+ 1 21074
= 21075 21151
= 21073 1
* 20933 112
* 1 21154
* 20939 127
* 5 21156
= 21157 59
= 21156 1
* 19758 112
* 5 21160
* 19788 127
* 17 21162
= 21163 70
= 21162 1
* 274 9339
* 584 20439
= 21167 4434
refl 21166
law 21169
subst 21168 9339 9282 20442 21170
spec 21125 112 21126
subst 21165 21166 20230 21171 21172
subst 21165 20230 19759 20262 21173
refl 21161
law 21175
subst 21164 21160 19759 21174 21176
spec 21135 112 21136
subst 21159 21161 19760 21177 21178
refl 21155
law 21180
subst 21158 21154 19760 21179 21181
spec 21144 112 21145
subst 21153 21155 19761 21182 21183
refl 21072
law 21185
subst 21152 21070 19761 21184 21186
subst 21076 21077 20996 21150 21187
* 20940 128
+ 21073 21142
= 21189 21190
* 112 19992
* 17 21192
* 21193 8
* 21193 5
* 21193 1
+ 21195 21196
= 21194 21197
all 21198
spec 74 20934 3636
spec 21199 112 21200
spec 21191 127 21201
subst 21069 21072 20996 21188 21202
refl 21017
law 21204
subst 21068 21015 20996 21203 21205
subst 21021 21022 20997 21066 21206
* 20941 1
+ 21142 20451
= 21208 21209
+ 21193 5
* 21211 1
+ 21196 59
= 21212 21213
all 21214
spec 80 20934 3636
spec 21215 20416 21216
spec 21210 6964 21217
subst 20995 21017 20997 21207 21218
subst 20995 20997 19886 21014 21219
refl 20992
law 21221
subst 20994 20986 19886 21220 21222
+ 1 20989
= 20990 21224
= 20988 1
* 20797 112
+ 21227 20803
* 8677 127
+ 21229 20805
= 21230 1
+ 19757 20803
+ 19797 20805
= 21233 19831
refl 21232
law 21235
subst 21234 20803 19768 20836 21236
= 21230 20840
= 21229 1
* 1 20325
* 4532 127
* 5 21241
= 21242 59
= 21241 1
subst 21244 20319 19756 20324 20326
refl 21240
law 21246
subst 21243 20325 19756 21245 21247
spec 20833 112 20834
subst 21239 21240 19757 21248 21249
refl 21228
law 21251
subst 21238 21227 19757 21250 21252
subst 21231 21232 20967 21237 21253
* 8677 128
+ 21229 20831
= 21255 21256
* 12393 8
* 12393 5
* 12393 1
+ 21259 21260
= 21258 21261
all 21262
spec 74 20797 3636
spec 21263 112 21264
spec 21257 127 21265
subst 21226 21228 20967 21254 21266
refl 20987
law 21268
subst 21225 20985 20967 21267 21269
subst 20991 20992 20968 21223 21270
* 20942 1
+ 20831 21208
= 21272 21273
+ 12393 5
* 21275 1
+ 21260 59
= 21276 21277
all 21278
spec 80 20797 3636
spec 21279 20935 21280
spec 21274 6964 21281
subst 20966 20987 20968 21271 21282
subst 20966 20968 19811 20984 21283
refl 20963
law 21285
subst 20965 20957 19811 21284 21286
+ 1 20960
= 20961 21288
= 20959 1
+ 20421 20802
+ 20424 10779
= 21292 1
+ 19755 20802
+ 19795 10779
= 21295 19824
refl 21294
law 21297
subst 21296 20802 19765 20842 21298
+ 1 10779
= 21292 21300
refl 21291
law 21302
subst 21301 20421 19755 20466 21303
subst 21293 21294 20946 21299 21304
* 5915 128
+ 20424 20462
= 21306 21307
* 8693 8
* 8693 5
+ 21310 8699
= 21309 21311
all 21312
spec 74 64 3636
spec 21313 112 21314
spec 21308 127 21315
subst 21290 21291 20946 21305 21316
refl 20958
law 21318
subst 21289 20956 20946 21317 21319
subst 20962 20963 20947 21287 21320
* 20943 1
+ 20462 21272
= 21322 21323
spec 20478 20936 20479
spec 21324 6964 21325
subst 20945 20958 20947 21321 21326
subst 20945 20947 19780 20955 21327
* 20937 1002
* 20943 1796
= 21330 21322
refl 21329
law 21332
subst 21331 1002 6964 6976 21333
* 1 1796
= 19139 21335
= 19138 1
* 8681 9193
* 8684 8681
= 21339 1
+ 20798 20935
+ 8678 1
+ 8677 1
+ 5915 21343
= 21342 21344
+ 20474 1
+ 8693 8
= 21346 21347
all 21348
spec 23 64 3636
spec 21349 20797 21350
spec 21345 20935 21351
* 2327 9193
+ 20855 21353
* 8683 8681
+ 8682 21355
= 21356 1
+ 20798 21353
+ 8678 21355
= 21359 21342
= 21355 1
+ 20416 20934
+ 10547 1
+ 1 10547
= 21363 21364
spec 15 20416 3636
spec 21365 20934 21366
* 2327 9192
+ 20285 21368
* 8683 2327
+ 10850 21370
= 21371 1
+ 20416 21368
+ 10547 21370
= 21374 21363
= 21370 1
* 5 20655
* 5 19788
* 17 21378
= 21379 1
* 64 19758
spec 20464 19758 20465
* 59 19758
* 69 19788
* 1 19788
= 21384 21385
refl 21383
law 21387
subst 21386 59 64 20500 21388
= 1 21384
spec 84 19758 20505
subst 21390 21383 21377 21391 21388
subst 21380 21383 21381 21389 21392
subst 21380 21381 20934 21382 21393
* 584 9192
* 5 21395
* 591 2327
* 17 21397
= 21398 70
= 21397 1
* 1 20614
* 5 20616
= 21402 59
refl 21401
law 21404
subst 21403 20614 19758 20619 21405
* 4435 274
spec 20672 274 20673
* 4434 274
* 10572 584
= 21410 4435
refl 21409
law 21412
subst 21411 4434 4435 20511 21413
= 1 21410
spec 10575 274 20683
subst 21415 21409 21395 21416 21413
subst 21400 21409 21407 21414 21417
subst 21400 21407 21401 21408 21418
subst 21400 21401 20655 21406 21419
refl 21396
law 21421
subst 21399 21395 20655 21420 21422
spec 8824 9192 8825
subst 21376 21396 21377 21423 21424
subst 21376 21377 20934 21394 21425
refl 21373
law 21427
subst 21375 21368 20934 21426 21428
+ 1 21370
= 21371 21430
refl 21369
law 21432
subst 21431 20285 20416 20517 21433
subst 21372 21373 21362 21429 21434
* 8683 8
+ 10850 8822
= 21436 21437
* 10549 8
* 10549 5
+ 21440 10805
= 21439 21441
all 21442
spec 74 2327 3636
spec 21443 1 21444
spec 21438 9192 21445
subst 21361 21369 21362 21435 21446
subst 21361 21362 20935 21367 21447
refl 21358
law 21449
subst 21360 21353 20935 21448 21450
+ 1 21355
= 21356 21452
refl 21354
law 21454
subst 21453 20855 20798 20885 21455
subst 21357 21358 21341 21451 21456
spec 20529 9193 20535
subst 21340 21354 21341 21457 21458
subst 21340 21341 20937 21352 21459
* 8681 18579
* 8684 1083
= 21462 20527
refl 21461
law 21464
subst 21463 18579 9193 20910 21465
* 1 1083
= 19138 21467
refl 18580
law 21469
subst 21468 1083 8681 20544 21470
subst 21337 21461 21338 21466 21471
subst 21337 21338 20937 21460 21472
refl 18581
law 21474
subst 21336 18580 20937 21473 21475
subst 19140 21329 20938 21334 21476
subst 19140 20938 19780 21328 21477
subst 19140 19780 19147 20932 21478
subst 19140 19147 10514 19754 21479
mp 18582 19137 21480
mp 18578 3636 21481
intro 21482
gen 21483
mp 10383 10384 21484
intro 21485
dne 21486
mp 18547 3636 21487
intro 21488
gen 21489
mp 10383 10384 21490
intro 21491
dne 21492
mp 18516 3636 21493
intro 21494
gen 21495
mp 10383 10384 21496
intro 21497
dne 21498
intro 21499
intro 21500
intro 21501
gen 21502
gen 21503
gen 21504
gen 21505
gen 21506
mp 1834 18491 21507
intro 21508
mp 1321 3636 3636
intro 21510
intro 21511
mp 1323 3636 21512
intro 21513
dne 21514
spec 1216 112 3636
mp 1144 21516 3636
intro 21517
mp 1218 21515 21518
= 18142 112
= 18143 127
* 13549 591
= 21522 274
* 20818 762
= 21524 584
* 20614 795
= 21526 1
= 1 591
= 4715 1232
imp 21529 89
all 21530
imp 21531 89
+ 1237 795
= 17 21533
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 21532 21538
imp 21539 89
imp 21540 89
imp 1228 21541
imp 21542 89
imp 21543 89
imp 254 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
= 5453 4285
imp 21553 89
all 21554
imp 21555 89
+ 4290 1004
= 17 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
imp 21564 89
imp 4283 21565
imp 21566 89
imp 21567 89
imp 254 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
= 737 4285
imp 21577 89
all 21578
imp 21579 89
+ 4290 112
= 17 21581
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 21580 21586
imp 21587 89
imp 21588 89
imp 4283 21589
imp 21590 89
imp 21591 89
imp 254 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
= 591 1
imp 21600 21601
imp 21576 21602
= 737 4997
imp 21604 89
all 21605
imp 21606 89
+ 5002 112
= 17 21608
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 21607 21613
imp 21614 89
imp 21615 89
imp 4994 21616
imp 21617 89
imp 21618 89
imp 254 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21627 104
imp 5022 21628
all 21629
spec 1551 1004 3636
spec 21630 584 21631
spec 21603 17 21632
mp 21552 21633 3636
mp 1257 21634 3636
refl 584
law 21636
subst 21528 584 17 21635 21637
* 9192 795
= 21639 112
= 1 584
= 4698 1269
imp 21642 89
all 21643
imp 21644 89
+ 1274 762
= 17 21646
imp 21647 89
all 21648
imp 21649 89
imp 21650 89
imp 21645 21651
imp 21652 89
imp 21653 89
imp 1265 21654
imp 21655 89
imp 21656 89
imp 254 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
= 737 1232
imp 21666 89
all 21667
imp 21668 89
+ 1237 112
= 17 21670
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
imp 21669 21675
imp 21676 89
imp 21677 89
imp 1228 21678
imp 21679 89
imp 21680 89
imp 254 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
= 584 1
imp 21689 21690
imp 21552 21691
imp 21600 104
imp 4310 21693
all 21694
spec 1551 795 3636
spec 21695 274 21696
spec 21692 5 21697
mp 21665 21698 3636
mp 1294 21699 3636
refl 274
law 21701
subst 21641 274 5 21700 21702
* 70 795
= 21704 112
= 1 274
= 1207 1623
imp 21707 89
all 21708
imp 21709 89
+ 1628 591
= 17 21711
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21710 21716
imp 21717 89
imp 21718 89
imp 1620 21719
imp 21720 89
imp 21721 89
imp 254 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
= 4698 1588
imp 21731 89
all 21732
imp 21733 89
+ 1593 762
= 17 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 21734 21740
imp 21741 89
imp 21742 89
imp 1585 21743
imp 21744 89
imp 21745 89
imp 254 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 11904 8221
imp 21754 21755
imp 11848 104
imp 1294 21757
all 21758
spec 1551 591 3636
spec 21759 127 21760
spec 21756 1 21761
mp 21730 21762 3636
= 634 4137
imp 21764 89
all 21765
imp 21766 89
+ 4142 127
= 17 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 21767 21773
imp 21774 89
imp 21775 89
imp 9865 21776
imp 21777 89
imp 21778 89
imp 254 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
+ 795 591
= 1219 21788
= 6592 10742
= 127 762
imp 21790 21791
= 6973 13
= 274 5
imp 21793 21794
all 21795
spec 46 112 3636
spec 21796 591 21797
spec 21792 795 21798
= 13300 1
+ 1004 762
= 1 21801
refl 21788
law 21803
subst 21802 21788 1004 3636 21804
subst 21800 1004 21788 21805 3636
mp 21789 21799 21806
subst 21787 112 591 21807 3636
mp 10437 21763 21808
refl 127
law 21810
subst 21706 127 1 21809 21811
subst 21705 1 127 21812 3636
subst 21640 5 274 21703 21813
subst 21527 17 584 21638 21814
intro 21815
mp 1296 3636 3636
intro 21817
intro 21818
mp 1298 3636 21819
intro 21820
dne 21821
mp 1296 21816 21822
intro 21823
mp 1109 3636 3636
intro 21825
intro 21826
mp 1298 3636 21827
intro 21828
dne 21829
mp 1109 21824 21830
intro 21831
mp 1299 3636 3636
intro 21833
intro 21834
mp 1301 3636 21835
intro 21836
dne 21837
mp 1299 21832 21838
intro 21839
mp 1294 3636 3636
intro 21841
intro 21842
mp 1301 3636 21843
intro 21844
dne 21845
mp 1294 21840 21846
intro 21847
mp 1302 3636 3636
intro 21849
intro 21850
mp 1304 3636 21851
intro 21852
dne 21853
mp 1302 21848 21854
intro 21855
mp 1257 3636 3636
intro 21857
intro 21858
mp 1304 3636 21859
intro 21860
dne 21861
mp 1257 21856 21862
intro 21863
mp 1305 3636 3636
intro 21865
intro 21866
mp 1307 3636 21867
intro 21868
dne 21869
mp 1305 21864 21870
intro 21871
mp 1220 3636 3636
intro 21873
intro 21874
mp 1307 3636 21875
intro 21876
dne 21877
mp 1220 21872 21878
intro 21879
mp 1308 21880 3636
mp 21525 3636 21881
intro 21882
gen 21883
mp 1310 3636 21884
intro 21885
dne 21886
mp 21523 3636 21887
intro 21888
gen 21889
mp 1313 3636 21890
intro 21891
dne 21892
mp 21521 3636 21893
intro 21894
gen 21895
mp 1316 3636 21896
intro 21897
dne 21898
mp 21520 3636 21899
intro 21900
gen 21901
mp 1319 21519 21902
intro 21903
dne 21904
intro 21905
intro 21906
intro 21907
intro 21908
intro 21909
gen 21910
gen 21911
gen 21912
gen 21913
gen 21914
gen 21915
gen 21916
mp 1564 21509 21917
intro 21918
imp 18426 104
imp 3675 21920
all 21921
all 21922
imp 1551 21923
all 21924
imp 1451 104
imp 1392 21926
all 21927
all 21928
ind 1551
spec 1453 5 3636
mp 1392 21931 3636
subst 5671 51 1 18410 21932
intro 21933
intro 21934
gen 21935
gen 21936
mp 21929 21930 21937
= 17 378
imp 21939 89
imp 1109 21940
imp 21941 89
imp 21942 89
all 21943
imp 3852 15067
imp 21945 89
imp 21946 89
imp 254 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
= 5 643
imp 21956 89
imp 10466 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 21955 21962
spec 1522 17 3636
spec 21963 5 21964
mp 3675 21965 3636
= 17 643
imp 21967 89
imp 10466 21968
imp 21969 89
imp 21970 89
all 21971
imp 3431 15104
imp 21973 89
imp 21974 89
imp 254 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
= 5 18579
imp 21984 89
imp 10381 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21983 21990
spec 1522 112 3636
spec 21991 5 21992
mp 3880 21993 3636
= 8222 1
mp 21967 3636 3636
intro 21996
intro 21997
mp 21969 3636 21998
intro 21999
dne 22000
subst 5223 17 643 22001 5589
= 8222 18579
imp 10381 5671
imp 1040 22004
imp 9915 104
imp 1930 22006
all 22007
spec 22008 5 3636
spec 22005 1 22009
= 112 640
imp 22011 89
imp 1075 22012
intro 13229
intro 22014
mp 22013 3636 22015
intro 22016
dne 22017
mp 1075 22010 22018
mp 10466 3636 3636
intro 22020
intro 22021
mp 21969 3636 22022
intro 22023
dne 22024
mp 10466 22019 22025
refl 640
law 22027
subst 22003 5 1 22026 22028
subst 21995 643 17 22002 22029
mp 22011 3636 3636
intro 22031
intro 22032
mp 22013 3636 22033
intro 22034
dne 22035
subst 4432 640 17 22030 22036
mp 15341 3636 22037
intro 22038
gen 22039
mp 21972 21994 22040
intro 22041
dne 22042
mp 37 3636 22043
intro 22044
gen 22045
mp 21944 21966 22046
intro 22047
dne 22048
intro 22049
intro 22050
gen 22051
gen 22052
intro 22053
gen 22054
mp 21925 21938 22055
mp 1552 21919 22056
intro 22057
imp 21944 89
= 112 643
imp 22060 89
imp 10466 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
= 127 18579
imp 22067 89
imp 10381 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
spec 22071 1 3636
= 584 916
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 915 22079
imp 22080 89
imp 15478 22081
imp 1079 22082
all 22083
all 22084
imp 22085 15502
imp 22086 89
imp 22087 89
imp 15471 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
spec 10464 17 3636
= 911 15527
imp 22095 89
all 22096
imp 22097 89
+ 15532 909
= 274 22099
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 22098 22104
imp 22105 89
imp 819 22106
imp 1482 22107
all 22108
all 22109
imp 22110 15441
imp 22111 89
imp 22112 89
imp 15525 22113
imp 22114 89
spec 22091 5 3636
+ 4137 1
= 22117 15566
imp 22118 89
all 22119
imp 22120 89
+ 15571 3037
= 584 22122
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
imp 22121 22127
imp 22128 89
imp 15564 22129
imp 6842 22130
= 911 15583
imp 22132 89
all 22133
imp 22134 89
+ 15588 909
= 591 22136
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
imp 22135 22141
imp 22142 89
imp 600 22143
imp 3428 22144
all 22145
spec 22146 5 3636
spec 22131 1 22147
mp 2433 22148 15624
mp 819 22149 3636
intro 22150
intro 22151
gen 22152
gen 22153
mp 22110 3636 22154
mp 15440 22155 3636
intro 22156
mp 22112 15551 22157
intro 22158
mp 22115 22116 22159
intro 22160
mp 22093 22094 22161
intro 22162
mp 10466 3636 22163
+ 1487 1
= 22165 15642
imp 22166 89
all 22167
imp 22168 89
+ 15647 1486
= 112 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
imp 22169 22175
imp 22176 89
spec 15696 643 15765
mp 15667 22178 3636
+ 1084 1
= 22180 15669
imp 22181 89
all 22182
imp 22183 89
+ 15674 1083
= 127 22185
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
imp 22184 22190
imp 22191 89
imp 15789 22192
imp 15775 22193
imp 2433 22107
all 22195
spec 22196 127 3636
spec 22194 1 22197
mp 15771 22198 15808
mp 15440 22199 3636
mp 22177 22179 22200
mp 22060 22164 22201
intro 22202
mp 22063 22074 22203
intro 22204
mp 22073 3636 22205
intro 22206
gen 22207
mp 15442 15456 22208
intro 22209
dne 22210
intro 22211
mp 1468 3636 15825
intro 22213
dne 22214
mp 1466 22212 22215
intro 22216
mp 955 3636 3636
intro 22218
intro 22219
mp 1468 3636 22220
intro 22221
dne 22222
mp 955 22217 22223
intro 22224
mp 1469 3636 3636
intro 22226
intro 22227
mp 1471 3636 22228
intro 22229
dne 22230
mp 1469 22225 22231
intro 22232
mp 1471 3636 15849
intro 22234
dne 22235
mp 254 22233 22236
intro 22237
mp 1472 22238 3636
mp 22066 3636 22239
intro 22240
gen 22241
mp 1474 3636 22242
intro 22243
dne 22244
mp 22059 3636 22245
intro 22246
gen 22247
mp 1477 3636 22248
intro 22249
dne 22250
intro 22251
gen 22252
gen 22253
mp 1523 22058 22254
intro 22255
mp 1441 3636 15959
intro 22257
dne 22258
mp 1439 15956 22259
intro 22260
mp 927 3636 3636
intro 22262
intro 22263
mp 1441 3636 22264
intro 22265
dne 22266
mp 927 22261 22267
intro 22268
mp 1442 3636 3636
intro 22270
intro 22271
mp 1444 3636 22272
intro 22273
dne 22274
mp 1442 22269 22275
intro 22276
mp 1444 3636 15849
intro 22278
dne 22279
mp 254 22277 22280
intro 22281
mp 1445 22282 3636
mp 15874 3636 22283
intro 22284
gen 22285
mp 1447 3636 22286
intro 22287
dne 22288
mp 12897 3636 22289
intro 22290
gen 22291
mp 1450 3636 22292
intro 22293
dne 22294
intro 22295
gen 22296
mp 1454 22256 22297
intro 22298
imp 204 89
spec 631 1 3636
spec 630 5 22301
mp 22300 22302 3636
mp 186 3636 22303
intro 22304
dne 22305
intro 22306
gen 22307
gen 22308
mp 1427 22299 22309
intro 22310
* 55 51
= 22312 1
+ 0 5
= 22314 5
= 4872 17
= 22312 5
imp 12901 1341
imp 1180 1401
imp 22319 89
imp 22320 89
imp 12907 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 12906 22335
imp 22336 89
imp 22318 22337
imp 22338 89
imp 22317 22339
imp 1512 22340
imp 938 22341
imp 1547 22342
imp 22316 22343
= 1343 112
imp 2576 1341
imp 1906 1401
imp 22347 89
imp 22348 89
imp 2582 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 2581 22363
imp 22364 89
imp 22346 22365
imp 22366 89
imp 1394 22367
imp 1109 22368
imp 1392 22369
imp 16071 22370
imp 22345 22371
all 22372
+ 0 127
= 22374 127
imp 14161 1341
imp 1613 1401
imp 22377 89
imp 22378 89
imp 14167 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 14166 22393
imp 22394 89
imp 22376 22395
imp 22396 89
imp 1394 22397
imp 10466 22398
imp 1392 22399
imp 1368 22400
imp 22375 22401
all 22402
all 22403
imp 14207 1341
imp 3364 1401
imp 22406 89
imp 22407 89
imp 14213 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 14212 22422
imp 22423 89
imp 22405 22424
imp 22425 89
imp 1394 22426
imp 1109 22427
imp 1392 22428
imp 1040 22429
imp 14136 22430
all 22431
all 22432
all 22433
imp 14253 1212
imp 1392 1300
imp 22436 89
imp 22437 89
imp 1257 22438
imp 22439 89
imp 22440 89
imp 14259 22441
imp 22442 89
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 14258 22455
imp 22456 89
imp 22435 22457
imp 22458 89
imp 1206 22459
imp 1109 22460
imp 1392 22461
imp 1180 22462
imp 12907 22463
all 22464
all 22465
all 22466
all 22467
spec 18089 0 18090
spec 22468 51 22469
spec 22434 5 22470
spec 22404 1 22471
spec 22373 51 22472
spec 22344 1 22473
spec 3 5 3636
mp 22315 22474 22475
mp 952 22476 3636
mp 938 22477 3636
mp 952 22478 3636
* 240 51
= 22480 1
= 22480 52
refl 22312
law 22483
subst 22482 55 1 20899 22484
subst 22481 52 1 9200 22485
mp 22313 22479 22486
mp 14157 3636 22487
intro 22488
gen 22489
mp 987 16004 22490
intro 22491
dne 22492
gen 22493
mp 1423 22311 22494
intro 22495
spec 181 584 3636
imp 2760 4771
imp 7695 22498
= 4715 17
imp 22500 89
all 22501
imp 22502 89
imp 108 5347
imp 22503 22504
all 22505
spec 125 861 3636
spec 22506 274 22507
spec 22499 584 22508
mp 1211 22509 3636
mp 1218 22510 21518
mp 18018 22497 22511
intro 22512
dne 22513
intro 22514
mp 1213 3636 22515
+ 762 584
= 22517 795
imp 9915 13590
imp 22519 89
imp 22520 89
imp 2278 22521
imp 22522 89
imp 22523 89
imp 3364 22524
imp 22525 89
imp 22526 89
imp 22518 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
spec 1318 112 3636
+ 591 274
= 22540 762
= 1207 1588
imp 22542 89
all 22543
imp 22544 89
+ 1593 591
= 17 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22545 22551
imp 22552 89
imp 22553 89
imp 1585 22554
imp 22555 89
imp 22556 89
imp 254 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 19379 89
imp 10381 22566
imp 22567 89
imp 22568 89
imp 1648 22569
imp 22570 89
imp 22571 89
imp 22565 22572
imp 22573 89
imp 22574 89
imp 22541 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
spec 22536 17 3636
= 14670 591
= 3330 1623
imp 22586 89
all 22587
imp 22588 89
+ 1628 584
= 17 22590
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
imp 22589 22595
imp 22596 89
imp 22597 89
imp 1620 22598
imp 22599 89
imp 22600 89
imp 254 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 19372 89
imp 10466 22610
imp 22611 89
imp 22612 89
imp 1180 22613
imp 22614 89
imp 22615 89
imp 22609 22616
imp 22617 89
imp 22618 89
imp 22585 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
spec 22581 5 3636
spec 22622 1 3636
mp 1144 3636 3636
mp 1180 3636 3636
mp 1206 21825 3636
intro 22629
mp 1727 13727 22630
intro 22631
mp 1844 22628 22632
intro 22633
mp 1847 22627 22634
intro 22635
mp 1850 22626 22636
intro 22637
mp 22624 22625 22638
intro 22639
mp 22583 22584 22640
intro 22641
mp 22538 22539 22642
intro 22643
intro 22644
mp 1321 22516 22645
intro 22646
intro 22647
intro 22648
intro 22649
intro 22650
intro 22651
gen 22652
gen 22653
gen 22654
gen 22655
gen 22656
gen 22657
gen 22658
mp 1336 22496 22659
intro 22660
intro 16372
mp 1001 3636 22662
spec 181 5 3636
imp 108 15609
imp 1841 22665
spec 15618 1 15619
spec 22666 5 22667
mp 186 22668 3636
mp 204 22669 3636
mp 17871 22664 22670
intro 22671
dne 22672
intro 22673
mp 1136 22663 22674
intro 22675
intro 22676
gen 22677
gen 22678
mp 1142 22661 22679
intro 22680
imp 362 354
spec 206 5 3636
spec 22682 1 22683
mp 200 22684 3636
imp 7990 89
spec 7989 1 3636
intro 3636
mp 990 3636 22688
mp 117 3636 3636
intro 22690
dne 22691
intro 22692
mp 991 22689 22693
intro 22694
mp 994 22687 22695
intro 22696
mp 22686 3636 22697
intro 22698
gen 22699
mp 203 22685 22700
intro 22701
dne 22702
mp 997 3636 22703
intro 22704
= 5944 5
imp 204 22706
imp 108 1000
imp 22708 89
imp 22707 22709
imp 22710 89
spec 995 0 3636
= 5946 1
spec 214 1 3636
spec 213 5 22714
mp 204 22715 3636
mp 108 22716 3636
subst 22713 1 5 22717 5950
intro 22718
mp 22707 3636 22719
mp 22708 22720 22662
intro 22721
mp 22711 22712 22722
intro 22723
mp 997 3636 22724
intro 22725
mp 200 22705 22726
intro 22727
dne 22728
gen 22729
gen 22730
mp 999 22681 22731
intro 22732
imp 1478 89
all 22734
imp 22735 89
imp 988 22736
all 22737
imp 1451 89
all 22739
imp 22740 89
ind 988
spec 22739 51 3636
mp 938 22743 3636
intro 22744
mp 22741 22742 22745
imp 18426 89
all 22747
imp 22748 89
spec 22747 58 3636
s 10385
+ 22751 1
= 22752 2438
imp 22753 89
all 22754
imp 22755 89
+ 2443 10385
= 17 22757
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
imp 22756 22762
imp 22763 89
imp 22764 89
imp 3664 22765
imp 22766 89
imp 22767 89
imp 254 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 1512 22776
spec 984 5 3636
spec 22777 1 22778
mp 952 22779 3636
mp 982 22750 22780
intro 22781
mp 22749 3636 22782
intro 22783
gen 22784
mp 987 3636 22785
intro 22786
dne 22787
intro 22788
gen 22789
mp 22738 22746 22790
mp 989 22733 22791
intro 22792
* 635 127
s 22794
+ 22795 1
= 22796 2438
imp 22797 89
all 22798
imp 22799 89
+ 2443 22794
= 17 22801
imp 22802 89
all 22803
imp 22804 89
imp 22805 89
imp 22800 22806
imp 22807 89
imp 22808 89
imp 3664 22809
imp 22810 89
imp 22811 89
imp 254 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
* 861 274
s 22821
+ 22822 1
= 22823 3855
imp 22824 89
all 22825
imp 22826 89
+ 3860 22821
= 17 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22827 22833
imp 22834 89
imp 22835 89
imp 3852 22836
imp 22837 89
imp 22838 89
imp 254 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
= 7 453
imp 22848 89
all 22849
imp 22850 89
* 1 453
+ 22852 5
= 584 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 22851 22858
imp 22859 89
imp 22860 273
imp 3849 22861
all 22862
all 22863
imp 22864 89
imp 22835 22865
imp 22866 89
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
all 22871
imp 600 273
imp 3428 22873
all 22874
all 22875
imp 22876 89
imp 15103 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
* 373 17
= 795 764
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 761 22891
imp 22892 89
imp 22893 273
imp 755 22894
all 22895
all 22896
imp 22897 89
imp 751 22898
imp 22899 89
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
all 22904
imp 22905 89
all 22906
all 22907
spec 787 5 3636
spec 22908 1 22909
spec 785 373 22910
spec 22885 22886 22911
* 1048 584
s 22913
+ 22914 1
= 22915 3434
imp 22916 89
all 22917
imp 22918 89
+ 3439 22913
= 17 22920
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 22919 22925
imp 22926 89
imp 22927 89
imp 3431 22928
imp 22929 89
imp 22930 89
imp 254 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
* 1013 591
s 22940
+ 22941 1
= 22942 4506
imp 22943 89
all 22944
imp 22945 89
+ 4511 22940
= 17 22947
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
imp 22946 22952
imp 22953 89
imp 22954 89
imp 6636 22955
imp 22956 89
imp 22957 89
imp 254 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
= 112 247
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 245 22971
imp 22972 89
= 274 916
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
imp 915 22978
imp 22979 89
imp 15449 22980
imp 3428 22981
all 22982
all 22983
= 112 22920
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
imp 22919 22989
imp 22990 89
imp 22991 89
imp 22984 22992
imp 22993 89
imp 22994 89
imp 22973 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
spec 22964 5 3636
spec 22998 1 3636
= 239 15901
imp 23003 89
all 23004
imp 23005 89
+ 15906 51
= 127 23007
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
imp 23006 23012
imp 23013 89
= 231 861
imp 23015 89
all 23016
imp 23017 89
= 231 1048
imp 23019 89
all 23020
imp 23021 89
* 51 127
s 23023
= 7 23024
imp 23025 89
all 23026
imp 23027 89
* 1 23024
+ 23029 5
= 274 23030
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
imp 23028 23035
imp 23036 89
imp 23037 15898
imp 23022 23038
spec 22863 0 3636
spec 23039 51 23040
spec 314 274 3636
mp 23018 23041 23042
mp 23014 23043 3636
mp 254 3636 23044
= 5 591
imp 23046 89
* 278 274
s 23048
= 911 23049
imp 23050 89
all 23051
imp 23052 89
* 1 23049
+ 23054 909
= 584 23055
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
imp 23053 23060
imp 23061 89
= 17010 1013
imp 23063 89
all 23064
imp 23065 89
= 16218 1153
imp 23067 89
all 23068
imp 23069 89
* 3767 584
s 23071
= 7 23072
imp 23073 89
all 23074
imp 23075 89
* 1 23072
+ 23077 5
= 591 23078
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
imp 23076 23083
imp 23084 89
* 3767 127
s 23086
= 7 23087
imp 23088 89
all 23089
imp 23090 89
* 1 23087
+ 23092 5
= 274 23093
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
imp 23091 23098
imp 23099 89
imp 23085 23100
imp 23070 23101
imp 771 22860
imp 4500 23103
all 23104
spec 23105 6 3636
spec 23102 58 23106
= 16218 6
imp 23108 89
all 23109
imp 23110 89
imp 15609 23111
spec 175 6 3636
spec 23112 591 23113
mp 1079 23114 3636
mp 23066 23107 23115
= 737 795
imp 23117 89
all 23118
imp 23119 89
* 373 584
s 23121
= 7 23122
imp 23123 89
all 23124
imp 23125 89
* 1 23122
+ 23127 5
= 591 23128
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
imp 23126 23133
imp 23134 89
= 22117 23072
imp 23136 89
all 23137
imp 23138 89
+ 23077 3037
= 591 23140
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
imp 23139 23145
imp 23146 89
imp 23135 23147
imp 23120 23148
* 278 591
s 23150
= 911 23151
imp 23152 89
all 23153
imp 23154 89
* 1 23151
+ 23156 909
= 762 23157
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
imp 23155 23162
imp 23163 89
imp 771 23164
imp 1008 23165
all 23166
spec 23167 5 3636
spec 23149 1 23168
mp 1079 23169 3636
all 23105
imp 2027 805
all 23172
all 23173
= 737 1153
imp 23175 89
all 23176
imp 23177 89
imp 696 23135
imp 23178 23179
imp 23174 23180
* 168 795
s 23182
= 7 23183
imp 23184 89
all 23185
imp 23186 89
* 1 23183
+ 23188 5
= 1004 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 23187 23194
imp 23195 89
imp 23196 771
imp 1693 23197
all 23198
all 23199
imp 22860 771
imp 4500 23201
imp 23200 23202
all 23203
* 168 1004
s 23205
= 7 23206
imp 23207 89
all 23208
imp 23209 89
* 1 23206
+ 23211 5
= 1145 23212
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
imp 23210 23217
imp 23218 89
imp 23219 804
imp 583 23220
all 23221
all 23222
imp 600 804
imp 812 23224
imp 23223 23225
all 23226
all 23227
* 168 1145
s 23229
= 7 23230
imp 23231 89
all 23232
imp 23233 89
* 1 23230
+ 23235 5
= 1266 23236
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
imp 23234 23241
imp 23242 89
= 1004 593
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 590 23248
imp 23249 89
imp 23243 23250
imp 583 23251
all 23252
all 23253
= 762 715
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
imp 713 23259
imp 23260 89
imp 23261 23196
imp 812 23262
imp 23254 23263
all 23264
all 23265
all 23266
* 168 1266
s 23268
= 7 23269
imp 23270 89
all 23271
imp 23272 89
* 1 23269
+ 23274 5
= 1229 23275
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23273 23280
imp 23281 89
imp 23282 600
imp 583 23283
all 23284
all 23285
imp 819 23219
imp 812 23287
imp 23286 23288
all 23289
all 23290
all 23291
all 23292
= 1258 797
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
imp 794 23298
imp 23299 89
imp 23300 600
imp 583 23301
all 23302
all 23303
= 1266 593
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
imp 590 23309
imp 23310 89
imp 819 23311
imp 812 23312
imp 23304 23313
all 23314
all 23315
all 23316
all 23317
all 23318
spec 828 274 3636
spec 23319 127 23320
spec 23293 112 23321
spec 23267 17 23322
spec 23228 1048 23323
spec 23204 5 23324
spec 23181 1 23325
mp 23171 23326 3636
mp 3849 23327 3636
mp 273 23328 3636
mp 22860 23170 23329
mp 23062 23116 23330
intro 23331
= 25 762
imp 23333 89
all 23334
imp 23335 89
imp 5671 89
imp 23337 15609
imp 121 23338
spec 210 5 3636
spec 23339 591 23340
= 737 6
imp 23342 89
all 23343
imp 23344 89
imp 23345 121
spec 342 5 3636
spec 23346 591 23347
mp 3849 23348 3636
mp 23336 23341 23349
mp 23047 23350 3636
mp 1079 23332 23351
mp 923 3636 23352
intro 23353
s 5900
+ 23355 1
s 6
* 23357 127
s 23358
= 23356 23359
imp 23360 89
all 23361
imp 23362 89
* 1 23359
+ 23364 5900
= 274 23365
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
imp 23363 23370
imp 23371 89
subst 12737 5 591 3636 12776
+ 1155 1
* 2031 127
s 23375
= 23374 23376
imp 23377 89
all 23378
imp 23379 89
* 1 23376
+ 23381 1154
= 274 23382
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
imp 23380 23387
imp 23388 89
= 7 18583
imp 23390 89
all 23391
imp 23392 89
* 1 18583
+ 23394 5
= 127 23395
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 23393 23400
imp 23401 89
= 1207 18583
imp 23403 89
all 23404
imp 23405 89
+ 23394 591
= 127 23407
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
imp 23406 23412
imp 23413 89
= 4698 18609
imp 23415 89
all 23416
imp 23417 89
* 1 18609
+ 23419 762
= 274 23420
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
imp 23418 23425
imp 23426 89
= 7 18609
imp 23428 89
all 23429
imp 23430 89
+ 23419 5
= 274 23432
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
imp 23431 23437
imp 23438 89
imp 23439 21601
imp 23427 23440
= 169 10938
imp 23442 89
all 23443
imp 23444 89
* 1 10938
+ 23446 17
= 584 23447
imp 23448 89
all 23449
imp 23450 89
imp 23451 89
imp 23445 23452
imp 23453 89
= 7 10938
imp 23455 89
all 23456
imp 23457 89
+ 23446 5
= 584 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 23458 23464
imp 23465 89
imp 23466 104
imp 23454 23467
all 23468
= 169 23122
imp 23470 89
all 23471
imp 23472 89
+ 23127 17
= 591 23474
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 23473 23479
imp 23480 89
imp 23135 104
imp 23481 23482
all 23483
all 23484
= 762 534
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 532 23490
imp 23491 89
= 762 689
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
imp 688 23497
imp 23498 89
imp 23499 104
imp 23492 23500
all 23501
all 23502
all 23503
spec 702 112 3636
spec 23504 17 23505
spec 23485 591 23506
spec 23469 584 23507
spec 23441 1 23508
= 1207 9374
imp 23510 89
all 23511
imp 23512 89
* 1 9374
+ 23514 591
= 584 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23513 23520
imp 23521 89
= 4698 1013
imp 23523 89
all 23524
imp 23525 89
= 4715 1153
imp 23527 89
all 23528
imp 23529 89
= 7 9483
imp 23531 89
all 23532
imp 23533 89
* 1 9483
+ 23535 5
= 591 23536
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 23534 23541
imp 23542 89
imp 23543 23439
imp 23530 23544
spec 23105 591 3636
spec 23545 584 23546
spec 92 1048 3636
mp 23526 23547 23548
mp 23522 23549 3636
mp 23414 23509 23550
= 169 497
imp 23552 89
all 23553
imp 23554 89
* 1 497
+ 23556 17
= 274 23557
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
imp 23555 23562
imp 23563 89
subst 23564 5 591 3636 3636
mp 23402 23551 23565
subst 23389 584 1 23566 3636
subst 23372 591 5 23373 23567
mp 923 3636 23568
intro 23569
mp 23047 23354 23570
intro 23571
dne 23572
intro 23573
intro 23574
gen 23575
gen 23576
mp 3852 3636 23577
mp 22835 23578 3636
intro 23579
mp 22838 23045 23580
intro 23581
mp 22841 23002 23582
intro 23583
mp 23000 23001 23584
intro 23585
intro 23586
mp 22864 3636 3636
intro 23588
intro 23589
mp 22866 3636 23590
intro 23591
dne 23592
mp 22864 23587 23593
intro 23594
mp 22835 3636 3636
intro 23596
intro 23597
mp 22866 3636 23598
intro 23599
dne 23600
mp 22835 23595 23601
intro 23602
mp 22867 23603 3636
mp 22966 3636 23604
intro 23605
gen 23606
mp 22869 3636 23607
intro 23608
dne 23609
mp 22939 3636 23610
intro 23611
gen 23612
mp 22872 22912 23613
intro 23614
dne 23615
intro 23616
mp 751 3636 3636
intro 23618
intro 23619
mp 942 3636 23620
intro 23621
dne 23622
mp 751 23617 23623
intro 23624
mp 941 3636 3636
intro 23626
intro 23627
mp 942 3636 23628
intro 23629
dne 23630
mp 941 23625 23631
intro 23632
mp 943 3636 3636
intro 23634
intro 23635
mp 945 3636 23636
intro 23637
dne 23638
mp 943 23633 23639
intro 23640
mp 945 3636 15849
intro 23642
dne 23643
mp 254 23641 23644
intro 23645
mp 946 23646 3636
mp 22847 3636 23647
intro 23648
gen 23649
mp 948 3636 23650
intro 23651
dne 23652
mp 22820 3636 23653
intro 23654
gen 23655
mp 951 3636 23656
intro 23657
dne 23658
intro 23659
gen 23660
gen 23661
mp 985 22793 23662
intro 23663
= 51 247
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
imp 245 23669
imp 23670 89
= 51 266
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 264 23676
imp 23677 89
= 51 916
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 915 23683
imp 23684 89
imp 23678 23685
imp 258 23686
all 23687
all 23688
imp 23671 89
imp 23689 23690
imp 23691 89
imp 23692 89
imp 23671 23693
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
spec 936 51 3636
s 14129
= 239 23700
imp 23701 89
all 23702
imp 23703 89
* 1 23700
+ 23705 51
= 51 23706
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 23704 23711
imp 23712 89
* 168 51
s 23714
= 7 23715
imp 23716 89
all 23717
imp 23718 89
* 1 23715
+ 23720 5
= 51 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23719 23726
imp 23727 89
* 278 51
s 23729
= 911 23730
imp 23731 89
all 23732
imp 23733 89
* 1 23730
+ 23735 909
= 51 23736
imp 23737 89
all 23738
imp 23739 89
imp 23740 89
imp 23734 23741
imp 23742 89
imp 23728 23743
imp 258 23744
all 23745
all 23746
imp 23713 89
imp 23747 23748
imp 23749 89
imp 23750 89
imp 23713 23751
imp 23752 89
spec 23696 51 3636
+ 238 0
= 23755 23700
spec 23702 0 3636
= 23755 1
+ 51 51
= 1 23700
= 23700 1
= 1 23759
= 23759 1
+ 51 0
s 23764
= 23765 193
refl 23765
law 23767
subst 23766 23764 51 17764 23768
addS 51 0
law 23770
subst 23763 23765 238 23769 23771
refl 23759
law 23773
subst 23762 23759 238 23772 23774
= 23700 193
refl 23700
law 23777
subst 23776 14129 51 14130 23778
subst 23761 238 23759 23775 23779
subst 23760 23700 23759 23780 23778
+ 23759 0
add0 23759
law 23783
= 23755 5944
refl 23755
law 23786
subst 23785 238 23759 23775 23787
subst 23758 23782 23759 23784 23788
subst 23758 23759 23700 23781 23789
mp 23756 23757 23790
intro 23791
mp 23704 3636 23792
* 0 23700
+ 23794 51
= 51 23795
spec 23708 0 3636
= 1 23795
= 23795 1
+ 0 51
spec 3 51 3636
= 23795 5888
= 23794 1
* 0 23759
spec 49 23759 3636
= 23794 48
refl 23794
law 23807
subst 23806 23700 23759 23780 23808
subst 23803 23804 0 23805 23809
refl 23795
law 23811
subst 23802 23794 0 23810 23812
subst 23799 23800 51 23801 23813
subst 23798 23795 51 23814 23812
mp 23796 23797 23815
intro 23816
mp 23710 23793 23817
intro 23818
mp 23713 3636 23819
imp 97 15609
imp 12901 23821
spec 15618 0 15619
spec 23822 5 23823
mp 258 23824 3636
spec 97 5 3636
mp 14135 23825 23826
mp 17871 22664 23827
intro 23828
dne 23829
intro 23830
intro 23831
gen 23832
gen 23833
mp 23747 3636 23834
mp 23713 23835 23819
intro 23836
mp 23750 23820 23837
intro 23838
mp 23753 23754 23839
intro 23840
mp 23698 23699 23841
intro 23842
mp 938 23664 23843
intro 23844
imp 2370 89
all 23846
imp 23847 89
imp 906 23848
all 23849
imp 2356 89
all 23851
imp 23852 89
ind 906
spec 23851 51 3636
spec 309 1 3636
mp 309 23855 23856
intro 23857
mp 23853 23854 23858
imp 2463 89
all 23860
imp 23861 89
spec 23860 5892 3636
s 9282
+ 23864 1
= 23865 2438
imp 23866 89
all 23867
imp 23868 89
+ 2443 9282
= 17 23870
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 23869 23875
imp 23876 89
imp 23877 89
imp 2436 23878
imp 23879 89
imp 23880 89
imp 254 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 2400 23889
imp 755 3763
all 23891
all 23892
imp 23893 849
imp 23894 89
imp 23895 89
imp 254 23896
imp 23897 89
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
= 15154 874
imp 23905 89
all 23906
imp 23907 89
+ 879 12392
= 17 23909
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
imp 23908 23914
imp 23915 89
imp 23916 89
imp 14567 23917
imp 23918 89
imp 23919 89
imp 254 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23904 23928
all 23929
spec 902 17 3636
spec 23930 5 23931
spec 23890 1 23932
mp 860 23933 3636
mp 899 23863 23934
intro 23935
mp 23862 3636 23936
intro 23937
gen 23938
mp 905 3636 23939
intro 23940
dne 23941
intro 23942
gen 23943
mp 23850 23859 23944
gen 23945
mp 908 23845 23946
intro 23947
s 10521
+ 23949 1
= 23950 3855
imp 23951 89
all 23952
imp 23953 89
+ 3860 10521
= 17 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
imp 23954 23960
imp 23961 89
imp 23962 89
imp 15043 23963
imp 23964 89
imp 23965 89
imp 254 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
imp 23962 22865
imp 23975 89
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
all 23980
spec 22885 14823 22911
s 10530
+ 23983 1
= 23984 3434
imp 23985 89
all 23986
imp 23987 89
+ 3439 10530
= 17 23989
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
imp 23988 23994
imp 23995 89
imp 23996 89
imp 4444 23997
imp 23998 89
imp 23999 89
imp 254 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
s 12538
+ 24009 1
= 24010 4506
imp 24011 89
all 24012
imp 24013 89
+ 4511 12538
= 17 24015
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
imp 24014 24020
imp 24021 89
imp 24022 89
imp 4503 24023
imp 24024 89
imp 24025 89
imp 254 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
= 274 3810
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
imp 3809 24039
imp 24040 89
imp 15449 24041
imp 3428 24042
all 24043
all 24044
= 112 23989
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 23988 24050
imp 24051 89
imp 24052 89
imp 24045 24053
imp 24054 89
imp 24055 89
imp 22973 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
spec 24032 5 3636
spec 24059 1 3636
= 3750 23049
imp 24064 89
all 24065
imp 24066 89
+ 23054 3748
= 584 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
imp 24067 24073
imp 24074 89
spec 23102 10563 23106
mp 23066 24076 23115
= 3805 23072
imp 24078 89
all 24079
imp 24080 89
+ 23077 3803
= 591 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
imp 24081 24087
imp 24088 89
imp 23135 24089
imp 23120 24090
= 3982 23151
imp 24092 89
all 24093
imp 24094 89
+ 23156 3980
= 762 24096
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
imp 24095 24101
imp 24102 89
imp 771 24103
imp 1008 24104
all 24105
spec 24106 5 3636
spec 24091 1 24107
mp 1079 24108 3636
mp 22860 24109 23329
mp 24075 24077 24110
intro 24111
mp 1079 24112 23351
mp 3762 3636 24113
intro 24114
* 17 1004
s 24116
+ 24117 1
= 24118 23359
imp 24119 89
all 24120
imp 24121 89
+ 23364 24116
= 274 24123
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
imp 24122 24128
imp 24129 89
= 3805 23376
imp 24131 89
all 24132
imp 24133 89
+ 23381 3803
= 274 24135
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
imp 24134 24140
imp 24141 89
subst 24142 584 1 23566 3636
subst 24130 591 5 23373 24143
mp 3762 3636 24144
intro 24145
mp 23047 24115 24146
intro 24147
dne 24148
intro 24149
intro 24150
gen 24151
gen 24152
mp 15043 3636 24153
mp 23962 24154 3636
intro 24155
mp 23965 23045 24156
intro 24157
mp 23968 24063 24158
intro 24159
mp 24061 24062 24160
intro 24161
intro 24162
mp 23975 3636 23590
intro 24164
dne 24165
mp 22864 24163 24166
intro 24167
mp 23962 3636 3636
intro 24169
intro 24170
mp 23975 3636 24171
intro 24172
dne 24173
mp 23962 24168 24174
intro 24175
mp 23976 24176 3636
mp 24034 3636 24177
intro 24178
gen 24179
mp 23978 3636 24180
intro 24181
dne 24182
mp 24008 3636 24183
intro 24184
gen 24185
mp 23981 23982 24186
intro 24187
dne 24188
intro 24189
mp 850 3636 23620
intro 24191
dne 24192
mp 751 24190 24193
intro 24194
mp 848 3636 3636
intro 24196
intro 24197
mp 850 3636 24198
intro 24199
dne 24200
mp 848 24195 24201
intro 24202
mp 851 3636 3636
intro 24204
intro 24205
mp 853 3636 24206
intro 24207
dne 24208
mp 851 24203 24209
intro 24210
mp 853 3636 15849
intro 24212
dne 24213
mp 254 24211 24214
intro 24215
mp 854 24216 3636
mp 23974 3636 24217
intro 24218
gen 24219
mp 856 3636 24220
intro 24221
dne 24222
mp 15040 3636 24223
intro 24224
gen 24225
mp 859 3636 24226
intro 24227
dne 24228
intro 24229
gen 24230
gen 24231
gen 24232
mp 903 23948 24233
intro 24234
* 373 591
s 24236
= 7 24237
imp 24238 89
all 24239
imp 24240 89
* 1 24237
+ 24242 5
= 762 24243
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 24241 24248
imp 24249 89
imp 24250 89
all 24251
imp 804 89
all 24253
imp 24254 89
= 1004 266
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
imp 264 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
all 24265
spec 410 584 3636
spec 24266 274 24267
spec 24255 5 24268
= 169 24237
imp 24270 89
all 24271
imp 24272 89
+ 24242 17
= 762 24274
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 24273 24279
imp 24280 89
* 633 762
s 24282
= 7 24283
imp 24284 89
all 24285
imp 24286 89
* 1 24283
+ 24288 5
= 795 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24287 24294
imp 24295 89
* 633 584
s 24297
= 169 24298
imp 24299 89
all 24300
imp 24301 89
* 1 24298
+ 24303 17
= 591 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24302 24309
imp 24310 89
= 7 24298
imp 24312 89
all 24313
imp 24314 89
+ 24303 5
= 591 24316
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 24315 24321
imp 24322 89
imp 24323 104
imp 24311 24324
* 635 591
s 24326
= 169 24327
imp 24328 89
all 24329
imp 24330 89
* 1 24327
+ 24332 17
= 762 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24331 24338
imp 24339 89
= 7 24327
imp 24341 89
all 24342
imp 24343 89
+ 24332 5
= 762 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
imp 24344 24350
imp 24351 89
imp 24352 104
imp 24340 24353
all 24354
* 373 762
s 24356
= 169 24357
imp 24358 89
all 24359
imp 24360 89
* 1 24357
+ 24362 17
= 795 24363
imp 24364 89
all 24365
imp 24366 89
imp 24367 89
imp 24361 24368
imp 24369 89
= 7 24357
imp 24371 89
all 24372
imp 24373 89
+ 24362 5
= 795 24375
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 24374 24380
imp 24381 89
imp 24382 104
imp 24370 24383
all 24384
all 24385
= 1004 534
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 532 24391
imp 24392 89
= 1004 689
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 688 24398
imp 24399 89
imp 24400 104
imp 24393 24401
all 24402
all 24403
all 24404
spec 702 274 3636
spec 24405 127 24406
spec 24386 17 24407
spec 24355 1 24408
spec 24325 5 24409
imp 24296 24323
imp 1687 24411
imp 755 23197
all 24413
spec 24414 17 3636
spec 24412 1 24415
mp 2021 24416 3636
mp 24250 24417 3636
mp 15564 24410 24418
mp 15738 24419 3636
subst 24296 1 5 24420 3636
mp 24281 3636 24421
intro 24422
gen 24423
mp 24252 24269 24424
intro 24425
dne 24426
intro 24427
intro 24428
intro 24429
gen 24430
gen 24431
gen 24432
gen 24433
gen 24434
gen 24435
gen 24436
mp 829 24235 24437
intro 24438
imp 436 358
imp 235 24440
all 24441
+ 13073 1
= 24443 5
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
imp 24442 24448
imp 24449 89
imp 24450 89
imp 235 24451
imp 24452 89
imp 24453 89
all 24454
= 13076 5
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
imp 361 24460
imp 24461 89
imp 24462 89
imp 235 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
spec 371 113 3636
spec 24468 5 24469
imp 804 273
imp 1482 24471
all 24472
all 24473
imp 24474 89
imp 1535 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 771 722
imp 755 24484
all 24485
all 24486
imp 24487 89
all 24488
imp 7947 358
imp 235 24490
all 24491
imp 804 722
imp 1482 24493
all 24494
all 24495
imp 24496 89
all 24497
imp 24498 89
imp 2857 24499
imp 24492 24500
imp 235 24501
imp 23196 722
imp 583 24503
all 24504
all 24505
imp 24506 89
all 24507
imp 24508 89
imp 2760 24509
imp 361 24510
imp 235 24511
all 24512
= 1145 593
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
imp 590 24518
imp 24519 89
imp 24520 722
imp 583 24521
all 24522
all 24523
imp 24524 89
all 24525
imp 24526 89
imp 4273 24527
imp 361 24528
imp 235 24529
all 24530
all 24531
spec 735 127 3636
spec 24532 112 24533
spec 24513 17 24534
spec 24502 1 24535
mp 235 24536 3636
mp 24442 24537 3636
= 2248 13073
imp 24539 89
all 24540
imp 24541 89
= 1214 1881
imp 24543 89
all 24544
imp 24545 89
imp 24459 2857
imp 24546 24547
= 2756 17
imp 24549 89
all 24550
imp 24551 89
imp 108 2760
imp 24552 24553
all 24554
spec 125 127 3636
spec 24555 9322 24556
spec 24548 1 24557
= 9322 9322
spec 24540 5 3636
refl 9322
law 24561
mp 24559 24560 24562
intro 24563
mp 24542 24558 24564
mp 24447 24565 3636
mp 2252 24538 24566
imp 23196 273
imp 1079 24568
all 24569
all 24570
imp 24571 89
imp 16059 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
imp 24579 89
= 634 22751
imp 24581 89
all 24582
imp 24583 89
* 1 22751
+ 24585 127
= 5 24586
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 24584 24591
imp 24592 89
= 127 22853
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
imp 22851 24598
imp 24599 89
= 112 22853
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 22851 24605
imp 24606 89
imp 24600 24607
imp 1482 24608
all 24609
all 24610
imp 24611 89
imp 24593 24612
imp 24613 89
imp 24614 89
all 24615
imp 7947 488
imp 235 24617
all 24618
= 8 584
imp 24620 89
all 24621
imp 24622 89
imp 24623 569
imp 235 24624
all 24625
s 10388
= 169 24627
imp 24628 89
all 24629
imp 24630 89
* 1 24627
+ 24632 17
= 5 24633
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
imp 24631 24638
imp 24639 89
= 274 593
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 590 24645
imp 24646 89
imp 24647 607
imp 1079 24648
all 24649
all 24650
imp 24651 89
imp 24640 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 354 24657
imp 24626 24658
imp 565 24659
imp 354 440
imp 235 24661
all 24662
= 5 15731
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 15730 24668
imp 24669 89
= 584 764
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
imp 761 24675
imp 24676 89
= 112 764
imp 24678 89
all 24679
imp 24680 89
imp 24681 89
imp 761 24682
imp 24683 89
imp 24677 24684
imp 583 24685
all 24686
all 24687
imp 24688 89
imp 24670 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 436 24694
imp 24663 24695
imp 432 24696
all 24697
spec 623 1 3636
spec 622 5 24699
spec 24698 112 24700
spec 24660 17 24701
mp 319 24702 3636
mp 24619 24703 3636
= 13076 17
imp 24705 89
all 24706
imp 24707 89
= 113 1881
imp 24709 89
all 24710
imp 24711 89
= 128 11715
imp 24713 89
all 24714
imp 24715 89
+ 11715 1
= 24717 5
imp 24718 89
all 24719
imp 24720 89
imp 24721 707
imp 24716 24722
imp 108 2252
imp 7999 24724
all 24725
spec 125 17 3636
spec 24726 13073 24727
spec 24723 5 24728
+ 17 274
= 24730 13073
spec 24710 274 3636
spec 7607 274 7608
mp 24731 24732 24733
intro 24734
mp 24712 24729 24735
mp 24708 24736 3636
mp 117 24704 24737
= 3330 1050
imp 24739 89
all 24740
imp 24741 89
+ 1055 584
= 17 24743
imp 24744 89
all 24745
imp 24746 89
imp 24747 89
imp 24742 24748
imp 24749 89
imp 23219 273
imp 1044 24751
all 24752
all 24753
imp 24754 89
imp 24750 24755
imp 24756 89
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
spec 24761 1 3636
imp 804 24607
imp 1482 24765
all 24766
all 24767
imp 24768 89
imp 24593 24769
imp 24770 89
spec 24575 17 3636
mp 24593 3636 3636
= 274 23128
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 23126 24778
imp 24779 89
= 127 23128
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
imp 23126 24785
imp 24786 89
imp 24780 24787
imp 7083 24788
= 274 764
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 761 24794
imp 24795 89
imp 24677 24796
imp 1044 24797
all 24798
spec 24799 5 3636
spec 24789 1 24800
mp 1482 24801 3636
* 373 795
s 24803
= 7 24804
imp 24805 89
all 24806
imp 24807 89
* 1 24804
+ 24809 5
= 1004 24810
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
imp 24808 24815
imp 24816 89
imp 24817 24780
imp 7083 24818
imp 23219 24677
imp 1044 24820
all 24821
spec 24822 5 3636
spec 24819 1 24823
mp 1482 24824 3636
mp 804 24825 3636
mp 24600 24802 24826
intro 24827
intro 24828
gen 24829
gen 24830
mp 24768 24773 24831
intro 24832
mp 24771 24772 24833
intro 24834
mp 24577 24764 24835
intro 24836
intro 24837
mp 24611 3636 3636
intro 24839
intro 24840
mp 24613 3636 24841
intro 24842
dne 24843
mp 24611 24838 24844
intro 24845
intro 24773
intro 24847
mp 24613 3636 24848
intro 24849
dne 24850
mp 24593 24846 24851
intro 24852
mp 24614 24853 3636
mp 24763 3636 24854
intro 24855
gen 24856
mp 24616 24738 24857
intro 24858
dne 24859
mp 24580 3636 24860
intro 24861
gen 24862
mp 24489 24567 24863
intro 24864
dne 24865
intro 24866
mp 24447 3636 3636
intro 24868
intro 24869
mp 24449 3636 24870
intro 24871
dne 24872
mp 24447 24867 24873
intro 24874
mp 24442 3636 3636
intro 24876
intro 24877
mp 24449 3636 24878
intro 24879
dne 24880
mp 24442 24875 24881
intro 24882
mp 24450 3636 3636
intro 24884
intro 24885
mp 24452 3636 24886
intro 24887
dne 24888
mp 24450 24883 24889
intro 24890
mp 235 3636 3636
intro 24892
intro 24893
mp 24452 3636 24894
intro 24895
dne 24896
mp 235 24891 24897
intro 24898
mp 24453 24899 3636
mp 24483 3636 24900
intro 24901
gen 24902
mp 24455 24470 24903
intro 24904
dne 24905
gen 24906
gen 24907
gen 24908
gen 24909
mp 788 24439 24910
intro 24911
imp 771 24607
imp 13954 24913
all 24914
all 24915
imp 24916 89
all 24917
imp 24918 89
imp 354 24919
all 24920
spec 24920 5 3636
spec 92 5 3636
mp 17876 24922 24923
intro 24924
= 169 633
imp 24926 89
all 24927
imp 24928 89
imp 24929 24913
all 24930
all 24931
imp 24932 89
all 24933
imp 24934 89
imp 495 24935
imp 24920 24936
all 24937
imp 258 723
all 24939
all 24940
imp 24941 89
all 24942
imp 24943 89
imp 14135 24944
ind 24920
= 0 266
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 264 24951
imp 24952 89
imp 22860 24953
imp 258 24954
all 24955
all 24956
spec 24942 0 3636
mp 24957 24958 23834
intro 24959
intro 24960
mp 24945 24946 24961
mp 354 3636 3636
imp 804 607
imp 3747 24964
all 24965
all 24966
imp 24967 89
all 24968
imp 24969 89
imp 23135 89
all 24971
imp 771 89
all 24973
imp 24974 89
= 795 266
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
imp 264 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
all 24985
spec 410 274 3636
spec 24986 127 24987
spec 24975 5 24988
imp 23196 24684
imp 865 24990
all 24991
all 24992
imp 24993 89
all 24994
imp 24995 89
* 633 274
s 24997
= 169 24998
imp 24999 89
all 25000
imp 25001 89
* 1 24998
+ 25003 17
= 5 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 25002 25009
imp 25010 89
imp 24796 24684
imp 755 25012
all 25013
all 25014
imp 25015 89
imp 25011 25016
imp 25017 89
imp 25018 89
all 25019
= 59 584
imp 25021 89
all 25022
imp 25023 89
imp 7947 25024
imp 235 25025
all 25026
* 635 584
s 25028
= 169 25029
imp 25030 89
all 25031
imp 25032 89
* 1 25029
+ 25034 17
= 5 25035
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
imp 25033 25040
imp 25041 89
= 584 797
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
imp 794 25047
imp 25048 89
= 112 797
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 794 25054
imp 25055 89
imp 25049 25056
imp 1482 25057
all 25058
all 25059
imp 25060 89
imp 25042 25061
imp 25062 89
imp 25063 89
all 25064
imp 25065 89
imp 7947 25066
imp 25027 25067
imp 3798 25068
= 59 591
imp 25070 89
all 25071
imp 25072 89
imp 354 25073
imp 235 25074
all 25075
= 5 24274
imp 25077 89
all 25078
imp 25079 89
imp 25080 89
imp 24273 25081
imp 25082 89
= 591 23189
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 23187 25088
imp 25089 89
= 112 23189
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 23187 25095
imp 25096 89
imp 25090 25097
imp 583 25098
all 25099
all 25100
imp 25101 89
imp 25083 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 24623 25107
imp 25076 25108
imp 3802 25109
all 25110
= 762 593
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 590 25116
imp 25117 89
imp 25118 607
imp 583 25119
all 25120
all 25121
imp 25122 89
imp 579 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 354 25128
imp 572 25129
imp 565 25130
all 25131
all 25132
spec 623 5 3636
spec 25133 112 25134
spec 25111 17 25135
spec 25069 1 25136
mp 432 25137 3636
= 8 591
imp 25139 89
all 25140
imp 25141 89
imp 25142 25024
imp 235 25143
spec 25144 1 3636
mp 235 25145 3636
imp 2252 108
imp 7994 25147
spec 125 1 3636
spec 124 112 25149
spec 25148 274 25150
mp 436 25151 3636
mp 14347 25152 3636
mp 24623 25146 25153
intro 25154
intro 25155
gen 25156
mp 443 25138 25157
imp 4273 108
imp 23336 25159
spec 124 584 25149
spec 25160 112 25161
* 633 591
s 25163
= 7 25164
imp 25165 89
all 25166
imp 25167 89
* 1 25164
+ 25169 5
= 762 25170
imp 25171 89
all 25172
imp 25173 89
imp 25174 89
imp 25168 25175
imp 25176 89
= 8 762
imp 25178 89
all 25179
imp 25180 89
imp 25177 25181
= 8 795
imp 25183 89
all 25184
imp 25185 89
imp 804 25186
all 25187
= 8 1004
imp 25189 89
all 25190
imp 25191 89
imp 24262 25192
all 25193
all 25194
spec 628 584 3636
spec 25195 274 25196
spec 25188 17 25197
spec 25182 1 25198
mp 23135 25199 3636
mp 25142 25162 25200
mp 6236 25201 3636
mp 436 25158 25202
imp 23219 25056
imp 2433 25204
all 25205
all 25206
imp 25207 89
all 25208
imp 25209 89
spec 25208 1 3636
= 5 274
imp 25212 89
= 584 24375
imp 25214 89
all 25215
imp 25216 89
imp 25217 89
imp 24374 25218
imp 25219 89
= 127 24375
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
imp 24374 25225
imp 25226 89
imp 25220 25227
imp 7028 25228
= 274 23189
imp 25230 89
all 25231
imp 25232 89
imp 25233 89
imp 23187 25234
imp 25235 89
imp 25090 25236
imp 1079 25237
all 25238
spec 25239 5 3636
spec 25229 1 25240
mp 755 25241 3636
* 373 1004
s 25243
= 7 25244
imp 25245 89
all 25246
imp 25247 89
* 1 25244
+ 25249 5
= 1145 25250
imp 25251 89
all 25252
imp 25253 89
imp 25254 89
imp 25248 25255
imp 25256 89
imp 25257 25220
imp 7028 25258
imp 23243 25090
imp 1079 25260
all 25261
spec 25262 5 3636
spec 25259 1 25263
mp 755 25264 3636
mp 23196 25265 3636
mp 24796 25242 25266
intro 25267
spec 23339 274 23340
spec 23346 274 23347
mp 865 25270 3636
mp 12744 25269 25271
mp 25213 25272 3636
mp 755 25268 25273
mp 24684 3636 25274
intro 25275
* 6 762
s 25277
= 169 25278
imp 25279 89
all 25280
imp 25281 89
* 1 25278
+ 25283 17
= 127 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
imp 25282 25289
imp 25290 89
subst 12737 5 274 3636 12776
* 861 795
s 25293
= 7 25294
imp 25295 89
all 25296
imp 25297 89
* 1 25294
+ 25299 5
= 1004 25300
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 25298 25305
imp 25306 89
* 1048 762
s 25308
= 7 25309
imp 25310 89
all 25311
imp 25312 89
* 1 25309
+ 25314 5
= 127 25315
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
imp 25313 25320
imp 25321 89
= 634 25294
imp 25323 89
all 25324
imp 25325 89
+ 25299 127
= 1004 25327
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 25326 25332
imp 25333 89
* 1048 1004
s 25335
= 1012 25336
imp 25337 89
all 25338
imp 25339 89
* 1 25336
+ 25341 274
= 1145 25342
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
imp 25340 25347
imp 25348 89
= 7 25336
imp 25350 89
all 25351
imp 25352 89
+ 25341 5
= 1145 25354
imp 25355 89
all 25356
imp 25357 89
imp 25358 89
imp 25353 25359
imp 25360 89
imp 25361 4432
imp 25349 25362
* 1013 1145
s 25364
= 169 25365
imp 25366 89
all 25367
imp 25368 89
* 1 25365
+ 25370 17
= 1266 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25369 25376
imp 25377 89
= 7 25365
imp 25379 89
all 25380
imp 25381 89
+ 25370 5
= 1266 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25382 25388
imp 25389 89
imp 25390 104
imp 25378 25391
all 25392
* 373 1266
s 25394
= 169 25395
imp 25396 89
all 25397
imp 25398 89
* 1 25395
+ 25400 17
= 1229 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 25399 25406
imp 25407 89
= 7 25395
imp 25409 89
all 25410
imp 25411 89
+ 25400 5
= 1229 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 25412 25418
imp 25419 89
imp 25420 104
imp 25408 25421
all 25422
all 25423
= 1258 534
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
imp 532 25429
imp 25430 89
= 1258 689
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
imp 688 25436
imp 25437 89
imp 25438 104
imp 25431 25439
all 25440
all 25441
all 25442
spec 702 795 3636
spec 25443 762 25444
spec 25424 274 25445
spec 25393 112 25446
spec 25363 1 25447
mp 25334 25448 3636
mp 25307 25449 3636
subst 25322 112 1 25450 3636
intro 25451
* 6 1004
s 25453
= 169 25454
imp 25455 89
all 25456
imp 25457 89
* 1 25454
+ 25459 17
= 1145 25460
imp 25461 89
all 25462
imp 25463 89
imp 25464 89
imp 25458 25465
imp 25466 89
subst 21641 274 5 25292 21702
subst 25467 5 274 25468 3636
mp 25307 25452 25469
subst 25291 274 5 25292 25470
mp 24684 3636 25471
intro 25472
mp 25213 25276 25473
intro 25474
dne 25475
intro 25476
intro 25477
gen 25478
gen 25479
mp 24993 25211 25480
intro 25481
intro 25482
mp 25015 3636 3636
intro 25484
intro 25485
mp 25017 3636 25486
intro 25487
dne 25488
mp 25015 25483 25489
intro 25490
mp 25011 3636 3636
intro 25492
intro 25493
mp 25017 3636 25494
intro 25495
dne 25496
mp 25011 25491 25497
intro 25498
mp 25018 25499 3636
mp 25210 3636 25500
intro 25501
gen 25502
mp 25020 25203 25503
intro 25504
dne 25505
mp 24996 3636 25506
intro 25507
gen 25508
mp 24972 24989 25509
intro 25510
dne 25511
mp 24970 3636 25512
intro 25513
gen 25514
mp 24918 24963 25515
intro 25516
dne 25517
intro 25518
= 25 168
imp 25520 89
all 25521
imp 25522 89
imp 186 108
imp 25523 25524
spec 124 193 25149
spec 25525 17 25526
spec 102 1 3636
mp 102 25527 25528
mp 495 25529 3636
mp 354 25519 25530
intro 25531
intro 25532
gen 25533
mp 24938 24962 25534
mp 24921 24925 25535
intro 25536
intro 25537
intro 25538
gen 25539
gen 25540
gen 25541
gen 25542
mp 736 24912 25543
intro 25544
+ 542 5
= 25546 274
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 688 25551
imp 25552 89
+ 542 17
= 25554 274
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
imp 532 25559
imp 25560 89
= 737 24998
imp 25562 89
all 25563
imp 25564 89
* 24998 1
+ 25566 112
= 25567 584
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 25565 25572
imp 25573 89
= 7 24998
imp 25575 89
all 25576
imp 25577 89
+ 25566 5
= 25579 584
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 25578 25584
imp 25585 89
imp 25586 5671
imp 25574 25587
* 25029 1
+ 25589 17
= 25590 591
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 25033 25595
imp 25596 89
= 7 25029
imp 25598 89
all 25599
imp 25600 89
+ 25589 5
= 25602 591
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 25601 25607
imp 25608 89
imp 25609 104
imp 25597 25610
all 25611
= 659 762
imp 25613 89
all 25614
imp 25615 89
imp 25616 89
imp 658 25617
imp 25618 89
= 379 762
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 377 25624
imp 25625 89
imp 25626 104
imp 25619 25627
all 25628
all 25629
spec 678 127 3636
spec 25630 259 25631
spec 25612 5 25632
spec 25588 1 25633
+ 25003 5
= 584 25635
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 25578 25640
imp 25641 89
imp 25642 25586
* 586 1
+ 25644 5
= 25645 591
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 590 25650
imp 25651 89
imp 600 25652
all 25653
= 762 266
imp 25655 89
all 25656
imp 25657 89
imp 25658 89
imp 264 25659
imp 25660 89
= 393 762
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 264 25666
imp 25667 89
imp 25661 25668
all 25669
all 25670
spec 683 127 3636
spec 25671 112 25672
spec 25654 17 25673
spec 25643 5 25674
mp 541 25675 3636
mp 25561 25634 25676
spec 25643 1 25674
mp 696 25678 3636
mp 25553 25677 25679
intro 25680
intro 25681
gen 25682
gen 25683
gen 25684
gen 25685
gen 25686
mp 703 25545 25687
intro 25688
mp 264 3636 3636
intro 25690
intro 25691
mp 272 3636 25692
intro 25693
dne 25694
mp 264 3636 25695
mp 270 3636 3636
intro 25697
intro 25698
mp 272 3636 25699
intro 25700
dne 25701
spec 25556 1 3636
* 500 5
+ 25704 17
= 25705 1
subst 21706 127 266 3636 21811
= 25705 42
= 542 533
spec 66 260 3636
spec 25709 1 25710
refl 393
law 25712
subst 25708 392 265 25711 25713
subst 25706 266 127 25707 25714
mp 394 25703 25715
intro 25716
mp 25558 3636 25717
intro 25718
gen 25719
mp 269 25702 25720
intro 25721
dne 25722
mp 397 25696 25723
intro 25724
intro 25725
gen 25726
gen 25727
gen 25728
gen 25729
mp 684 25689 25730
intro 25731
imp 645 89
all 25733
+ 640 17
= 641 25735
= 6592 7606
imp 25737 18120
spec 21796 17 21797
spec 25738 640 25739
+ 8222 127
= 25741 1
+ 18579 112
+ 8222 112
= 25743 25744
imp 354 5671
imp 121 25746
spec 214 5 3636
spec 25747 1 25748
= 737 635
imp 25750 89
all 25751
imp 25752 89
+ 1486 112
= 25754 584
+ 18579 127
= 25756 584
imp 25757 204
imp 25755 25758
imp 16766 25759
+ 1083 127
= 25761 591
+ 19499 274
= 25763 591
imp 25764 204
imp 25762 25765
imp 16866 25766
all 25767
= 3330 1013
imp 25769 89
all 25770
imp 25771 89
+ 1049 274
= 25773 762
+ 19344 17
= 25775 762
imp 25776 204
imp 25774 25777
imp 25772 25778
all 25779
all 25780
+ 1014 112
= 25782 795
* 1013 1
+ 25784 17
= 25785 795
imp 25786 204
imp 25783 25787
imp 17476 25788
all 25789
all 25790
all 25791
= 641 1004
= 644 1004
imp 25794 204
imp 25793 25795
imp 639 25796
all 25797
all 25798
all 25799
all 25800
spec 653 274 3636
spec 25801 127 25802
spec 25792 17 25803
spec 25781 112 25804
spec 25768 1 25805
spec 25760 5 25806
mp 25753 25807 3636
mp 645 25808 3636
mp 642 25809 3636
mp 108 25749 25810
= 25741 584
= 25743 584
imp 25813 354
imp 25812 25814
imp 10090 25815
+ 1083 274
= 25817 591
+ 19499 127
= 25819 591
imp 25820 204
imp 25818 25821
imp 17304 25822
all 25823
+ 1049 584
= 25825 762
imp 25826 25777
imp 17374 25827
all 25828
all 25829
spec 25792 112 25803
spec 25830 17 25831
spec 25824 5 25832
spec 25816 1 25833
mp 639 25834 3636
mp 642 25835 3636
mp 645 25836 3636
mp 204 25811 25837
subst 12737 5 1 25838 12776
subst 5675 1 5 25839 5712
refl 25735
law 25841
subst 25745 5 1 25840 25842
= 1 25754
refl 644
law 25845
subst 25844 644 274 3636 25846
subst 21690 644 25735 25843 25847
subst 25742 274 25735 25848 3636
mp 25736 25740 25849
mp 15341 3636 25850
intro 25851
gen 25852
mp 25734 3636 25853
intro 25854
dne 25855
mp 37 3636 25856
intro 25857
gen 25858
mp 662 3636 25859
intro 25860
dne 25861
intro 25862
mp 670 3636 3636
intro 25864
intro 25865
mp 672 3636 25866
intro 25867
dne 25868
mp 670 25863 25869
intro 25870
mp 377 3636 3636
intro 25872
intro 25873
mp 672 3636 25874
intro 25875
dne 25876
mp 377 25871 25877
intro 25878
mp 673 25879 3636
intro 25880
mp 663 3636 3636
intro 25882
intro 25883
mp 665 3636 25884
intro 25885
dne 25886
mp 663 25881 25887
intro 25888
mp 658 3636 3636
intro 25890
intro 25891
mp 665 3636 25892
intro 25893
dne 25894
mp 658 25889 25895
intro 25896
mp 666 25897 3636
intro 25898
intro 25899
gen 25900
gen 25901
gen 25902
gen 25903
mp 679 25732 25904
intro 25905
s 25741
+ 25907 1
= 25908 25741
imp 25909 89
all 25910
imp 25911 89
spec 181 641 3636
+ 25754 1
= 25914 25741
imp 25915 89
all 25916
imp 25917 89
= 25908 25754
imp 25919 89
all 25920
imp 25921 89
+ 8224 274
s 25923
+ 25924 1
+ 14980 127
= 25925 25926
imp 25927 89
all 25928
imp 25929 89
+ 25926 1
= 25931 5
imp 25932 89
all 25933
imp 25934 89
= 25925 5
imp 25936 89
all 25937
imp 25938 89
imp 25935 25939
imp 25930 25940
* 1048 127
+ 25942 584
s 25943
+ 25944 1
= 25945 17
imp 25946 89
all 25947
imp 25948 89
= 25945 5
imp 25950 89
all 25951
imp 25952 89
imp 108 25953
imp 25949 25954
all 25955
s 641
spec 125 25957 3636
spec 25956 644 25958
spec 25941 641 25959
+ 8222 635
+ 25961 1
= 25962 25754
imp 25963 89
all 25964
imp 25965 89
= 25908 25961
imp 25967 89
all 25968
imp 25969 89
+ 8224 861
= 25925 25971
imp 25972 89
all 25973
imp 25974 89
+ 25971 1
= 25976 5
imp 25977 89
all 25978
imp 25979 89
imp 25980 25939
imp 25975 25981
+ 640 633
spec 25956 25983 25958
spec 25982 644 25984
+ 8222 633
+ 25986 1
= 25987 25961
imp 25988 89
all 25989
imp 25990 89
= 25908 25986
imp 25992 89
all 25993
imp 25994 89
+ 8224 635
= 25925 25996
imp 25997 89
all 25998
imp 25999 89
+ 25996 1
= 26001 5
imp 26002 89
all 26003
imp 26004 89
imp 26005 25939
imp 26000 26006
+ 640 373
spec 25956 26008 25958
spec 26007 25983 26009
= 25957 26008
= 25907 1
imp 26012 25939
spec 110 25957 3636
spec 26013 26008 26014
= 1 25986
addS 640 112
law 26017
refl 26008
law 26019
subst 26016 26008 25957 26018 26020
mp 26011 26015 26021
mp 25995 26010 26022
+ 8222 1
= 26024 8222
imp 26025 89
all 26026
imp 26027 89
+ 8224 1
= 26029 8224
imp 26030 89
all 26031
imp 26032 89
+ 8224 5
= 26001 26034
imp 26035 89
all 26036
imp 26037 89
imp 3904 26038
imp 26033 26039
+ 25942 1
= 26041 25942
imp 26042 89
all 26043
imp 26044 89
+ 25942 17
+ 26046 1
+ 25942 5
= 26047 26048
imp 26049 89
all 26050
imp 26051 89
imp 108 26052
imp 26045 26053
all 26054
+ 9373 1
= 26056 112
imp 26057 89
all 26058
imp 26059 89
+ 9373 17
+ 26061 1
= 26062 135
imp 26063 89
all 26064
imp 26065 89
imp 108 26066
imp 26060 26067
all 26068
all 26069
spec 144 640 3636
spec 26070 640 26071
spec 26055 373 26072
spec 26040 633 26073
spec 92 640 3636
mp 26028 26074 26075
mp 639 26076 3636
mp 25991 26023 26077
mp 25970 25985 26078
+ 1486 1
= 26080 25754
imp 26081 89
all 26082
imp 26083 89
= 25962 1486
imp 26085 89
all 26086
imp 26087 89
= 25976 14980
imp 26089 89
all 26090
imp 26091 89
= 14981 5
imp 26093 89
all 26094
imp 26095 89
imp 26096 25980
imp 26092 26097
+ 25942 1048
+ 26099 1
= 26100 17
imp 26101 89
all 26102
imp 26103 89
= 26100 5
imp 26105 89
all 26106
imp 26107 89
imp 108 26108
imp 26104 26109
all 26110
spec 125 25983 3636
spec 26111 643 26112
spec 26098 644 26113
* 635 168
+ 26115 1
= 26116 1486
imp 26117 89
all 26118
imp 26119 89
= 25962 26115
imp 26121 89
all 26122
imp 26123 89
* 861 373
= 25976 26125
imp 26126 89
all 26127
imp 26128 89
+ 26125 1
= 26130 5
imp 26131 89
all 26132
imp 26133 89
imp 26134 25980
imp 26129 26135
* 633 6
spec 26111 26137 26112
spec 26136 643 26138
= 25983 26137
= 25961 1
imp 26141 25980
spec 110 25983 3636
spec 26142 26137 26143
= 1 26115
mulS 633 5
law 26146
refl 26137
law 26148
subst 26145 26137 25983 26147 26149
mp 26140 26144 26150
mp 26124 26139 26151
= 26130 1083
imp 26153 89
all 26154
imp 26155 89
imp 15609 26156
imp 15775 26157
= 1207 1048
imp 26159 89
all 26160
imp 26161 89
= 14989 1049
imp 26163 89
all 26164
imp 26165 89
imp 108 26166
imp 26162 26167
all 26168
* 1013 17
+ 26170 1
= 26171 148
imp 26172 89
all 26173
imp 26174 89
imp 108 26175
imp 6847 26176
all 26177
all 26178
spec 157 633 3636
spec 26179 633 26180
spec 26169 6 26181
spec 26158 1 26182
mp 15771 26183 15808
mp 186 26184 3636
mp 26120 26152 26185
mp 26088 26114 26186
= 644 644
spec 26082 17 3636
mp 26188 26189 25846
intro 26190
mp 26084 26187 26191
mp 25966 26079 26192
mp 25922 25960 26193
= 644 641
= 25754 1
imp 26196 25935
spec 110 644 3636
spec 26197 641 26198
= 1 25741
refl 641
law 26201
subst 26200 641 274 3636 26202
subst 26196 274 641 26203 3636
mp 26195 26199 26204
mp 25918 26194 26205
mp 25912 25913 26206
intro 26207
mp 186 26208 22303
intro 26209
dne 26210
intro 26211
intro 26212
intro 26213
gen 26214
gen 26215
gen 26216
gen 26217
gen 26218
gen 26219
mp 654 25906 26220
intro 26221
imp 5675 89
spec 210 1 3636
spec 209 5 26224
mp 204 26225 22685
subst 5675 1 5 3636 5712
mp 104 5674 26227
mp 108 3636 26228
intro 26229
mp 26223 26226 26230
intro 26231
gen 26232
gen 26233
mp 632 26222 26234
intro 26235
+ 5 265
= 26237 127
spec 7992 265 3636
* 5 500
+ 17 26240
= 26241 1
spec 5910 265 5911
subst 26242 266 127 25707 26243
mp 26238 26239 26244
intro 26245
mp 7994 3636 26246
intro 26247
gen 26248
mp 269 25702 26249
intro 26250
dne 26251
intro 26252
gen 26253
gen 26254
gen 26255
gen 26256
mp 629 26236 26257
intro 26258
* 6 274
s 26260
* 26261 1
* 24998 17
s 26263
= 26262 26264
imp 26265 89
all 26266
imp 26267 89
imp 2654 26268
all 26269
imp 26270 89
all 26271
imp 204 440
imp 235 26273
all 26274
* 6 584
s 26276
* 26277 1
* 23122 17
s 26279
= 26278 26280
imp 26281 89
all 26282
imp 26283 89
imp 495 26284
all 26285
imp 26286 89
all 26287
imp 26288 89
imp 26275 26289
imp 432 26290
spec 514 17 3636
spec 26291 5 26292
mp 565 26293 3636
mp 572 26294 3636
+ 25003 112
= 5 26296
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
imp 25565 26301
imp 26302 89
imp 771 24684
imp 755 26304
all 26305
all 26306
imp 26307 89
imp 26303 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
s 25704
* 499 274
+ 26315 17
* 26314 26316
+ 274 26317
= 26318 534
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
imp 532 26323
imp 26324 89
* 25029 112
s 26326
* 25028 591
+ 26328 127
* 26327 26329
+ 591 26330
= 26331 593
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
imp 590 26336
imp 26337 89
imp 600 26338
imp 583 26339
all 26340
all 26341
imp 26342 89
imp 26325 26343
imp 26344 89
s 392
* 259 127
+ 26347 5
* 26346 26348
+ 127 26349
spec 26311 26350 3636
= 25 499
imp 26352 89
all 26353
imp 26354 89
imp 121 23345
spec 175 5 3636
spec 26356 259 26357
= 128 499
imp 26359 89
all 26360
imp 26361 89
imp 2252 121
imp 16686 26363
imp 108 707
imp 12887 26365
all 26366
spec 125 5 3636
spec 26367 112 26368
spec 26364 259 26369
mp 12882 26370 3636
+ 23023 1
= 26372 499
imp 26373 89
all 26374
imp 26375 89
= 128 23023
imp 26377 89
all 26378
imp 26379 89
* 51 274
= 2248 26381
imp 26382 89
all 26383
imp 26384 89
+ 26381 1
= 26386 5
imp 26387 89
all 26388
imp 26389 89
imp 26390 2252
imp 26385 26391
spec 5765 9338 5766
spec 26392 259 26393
= 112 9338
spec 5770 9338 5771
= 1 23023
spec 56 112 3636
refl 9338
law 26399
subst 26397 9338 112 26398 26400
mp 26395 26396 26401
mp 26380 26394 26402
= 26386 640
imp 26404 89
all 26405
imp 26406 89
imp 2252 26407
imp 18446 26408
= 231 635
imp 26410 89
all 26411
imp 26412 89
+ 5914 1
= 26414 1486
imp 26415 89
all 26416
imp 26417 89
imp 108 26418
imp 26413 26419
all 26420
= 26414 148
imp 26422 89
all 26423
imp 26424 89
imp 108 26425
imp 565 26426
all 26427
all 26428
spec 157 51 3636
spec 26429 168 26430
spec 26421 112 26431
spec 26409 112 26432
mp 18442 26433 7408
spec 92 112 3636
mp 17587 26434 26435
mp 26376 26403 26436
mp 26362 26371 26437
mp 26355 26358 26438
mp 532 3636 26439
* 1 26348
+ 26441 127
* 26442 260
+ 26443 5
= 26350 26444
spec 26320 26442 3636
s 542
* 26447 26316
+ 274 26448
* 1 26316
+ 26450 274
* 26451 500
+ 26452 17
= 26449 26453
s 25566
* 24997 584
+ 26456 5
* 26455 26457
+ 584 26458
* 1 26457
+ 26460 584
* 26461 24998
+ 26462 5
= 26459 26463
all 26464
s 25589
* 25028 17
+ 26467 5
* 26466 26468
+ 17 26469
* 1 26468
+ 26471 17
* 26472 25029
+ 26473 5
= 26470 26474
all 26475
all 26476
spec 527 259 3636
spec 26477 127 26478
spec 26465 5 26479
spec 26454 1 26480
mp 26445 26446 26481
intro 26482
mp 26322 26440 26483
intro 26484
mp 26325 3636 26485
= 25644 26330
imp 26487 89
all 26488
imp 26489 89
* 24237 1
= 26491 5
imp 26492 89
all 26493
imp 26494 89
= 12649 24274
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
imp 24273 26500
imp 26501 89
imp 26495 26502
imp 24281 26503
+ 26456 112
* 26264 26505
= 169 24283
imp 26507 89
all 26508
imp 26509 89
+ 24288 17
= 795 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
imp 26510 26516
imp 26517 89
* 24283 1
= 26519 5
imp 26520 89
all 26521
imp 26522 89
+ 795 5
= 26524 26511
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
imp 26510 26529
imp 26530 89
imp 26523 26531
imp 26518 26532
all 26533
= 169 24804
imp 26535 89
all 26536
imp 26537 89
+ 24809 17
= 1004 26539
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 26538 26544
imp 26545 89
* 24804 1
= 26547 5
imp 26548 89
all 26549
imp 26550 89
+ 1004 5
= 26552 26539
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
imp 26538 26557
imp 26558 89
imp 26551 26559
imp 26546 26560
all 26561
all 26562
= 1145 534
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 532 26568
imp 26569 89
+ 1145 5
= 26571 534
imp 26572 89
all 26573
imp 26574 89
imp 26575 89
imp 532 26576
imp 26577 89
imp 546 26578
imp 26570 26579
all 26580
all 26581
all 26582
spec 560 584 3636
spec 26583 274 26584
spec 26563 5 26585
spec 26534 1 26586
spec 26504 26506 26587
mp 600 26588 3636
= 25644 26327
imp 26590 89
all 26591
imp 26592 89
* 861 591
s 26594
* 26595 127
s 26596
= 26491 26597
imp 26598 89
all 26599
imp 26600 89
* 26597 5
= 26491 26602
imp 26603 89
all 26604
imp 26605 89
imp 26601 26606
= 26519 17
imp 26608 89
all 26609
imp 26610 89
= 26519 69
imp 26612 89
all 26613
imp 26614 89
imp 26611 26615
all 26616
spec 339 26261 3636
spec 26617 26264 26618
spec 26607 26505 26619
* 6 591
s 26621
* 26622 1
= 26623 26597
imp 26624 89
all 26625
imp 26626 89
imp 2852 26627
spec 26628 5 3636
mp 583 26629 3636
mp 26593 26620 26630
mp 26490 26589 26631
intro 26632
intro 26633
gen 26634
gen 26635
mp 26342 26486 26636
intro 26637
mp 26345 26351 26638
intro 26639
mp 26313 3636 26640
intro 26641
gen 26642
mp 26272 26295 26643
intro 26644
dne 26645
intro 26646
intro 26647
intro 26648
gen 26649
gen 26650
gen 26651
gen 26652
mp 624 26259 26653
intro 26654
mp 532 3636 3636
intro 26656
intro 26657
mp 540 3636 26658
intro 26659
dne 26660
mp 532 3636 26661
mp 538 3636 3636
intro 26663
intro 26664
mp 540 3636 26665
intro 26666
dne 26667
= 7539 26296
imp 26669 89
all 26670
imp 26671 89
= 25566 17
imp 26673 89
all 26674
+ 25034 127
= 1577 26676
imp 26677 89
all 26678
imp 26679 89
* 8 24998
+ 26681 112
= 7539 26682
spec 26678 8 3636
* 18 25029
+ 26685 127
= 7606 26686
* 5 24998
+ 26688 112
subst 21528 584 26689 3636 21637
* 17 25029
+ 26691 127
+ 26692 1
= 26693 26686
* 25029 5
= 1 26695
refl 25566
law 26697
subst 26696 25566 17 3636 26698
subst 5223 17 25566 26699 5589
+ 26692 26695
= 26701 1
* 1 19766
+ 275 112
+ 19767 26704
+ 5 26705
+ 9192 26706
+ 26703 26707
+ 1 26708
= 1 26686
= 26686 1
+ 19767 275
+ 5 26712
+ 9192 26713
+ 26703 26714
+ 1 26715
+ 26716 112
+ 19786 4532
+ 17 26718
+ 2327 26719
+ 20933 26720
+ 5 26721
+ 26722 127
= 26723 1
+ 26715 112
+ 1 26725
+ 26721 127
+ 5 26727
= 26728 8
= 26727 1
+ 26714 112
+ 26703 26731
+ 26720 127
+ 20933 26733
+ 20933 1
= 26734 26735
= 26733 1
+ 26713 112
+ 9192 26738
+ 26719 127
+ 2327 26740
+ 2327 1
= 26741 26742
= 26740 1
+ 26712 112
+ 5 26745
+ 26718 127
+ 17 26747
= 26748 25
+ 26718 1
+ 4532 1
+ 19786 26751
= 26750 26752
+ 19917 5
+ 26754 1
+ 19917 8
= 26755 26756
all 26757
spec 23 19767 3636
spec 26758 275 26759
spec 26753 112 26760
refl 26746
law 26762
subst 26749 26745 26705 26761 26763
+ 26719 1
+ 17 26750
= 26765 26766
+ 112 8
= 159 26768
all 26769
spec 23 5 3636
spec 26770 26712 26771
spec 26767 112 26772
subst 26744 26746 26706 26764 26773
refl 26739
law 26775
subst 26743 26738 26706 26774 26776
+ 26720 1
+ 2327 26765
= 26778 26779
+ 8683 5
+ 26781 1
+ 8683 8
= 26782 26783
all 26784
spec 23 9192 3636
spec 26785 26713 26786
spec 26780 112 26787
subst 26737 26739 26707 26777 26788
refl 26732
law 26790
subst 26736 26731 26707 26789 26791
+ 26721 1
+ 20933 26778
= 26793 26794
+ 20939 5
+ 26796 1
+ 20939 8
= 26797 26798
all 26799
spec 23 26703 3636
spec 26800 26714 26801
spec 26795 112 26802
subst 26730 26732 26708 26792 26803
refl 26726
law 26805
subst 26729 26725 26708 26804 26806
+ 26722 1
+ 5 26793
= 26808 26809
spec 23 1 3636
spec 22 26715 26811
spec 26810 112 26812
subst 26724 26726 26709 26807 26813
= 26686 6592
= 26685 1
+ 19766 274
+ 51 26817
* 13 26818
+ 5 17
+ 19758 584
+ 51 26821
* 26820 26822
= 26823 1
+ 26703 9192
+ 1 26825
+ 26826 26713
+ 20933 2327
+ 5 26828
+ 26829 26719
= 26830 1
+ 26825 26713
+ 1 26832
+ 26828 26719
+ 5 26834
= 26835 8
+ 26828 1
+ 20933 26742
= 26837 26838
spec 26800 9192 26801
spec 26839 26713 26840
refl 26833
law 26842
subst 26836 26832 26715 26841 26843
+ 26829 1
+ 5 26837
= 26845 26846
spec 22 26825 26811
spec 26847 26713 26848
subst 26831 26833 26716 26844 26849
* 1 26818
* 5 26818
+ 26851 26852
* 5 26822
* 17 26822
+ 26854 26855
= 26856 1
+ 26826 26852
+ 26829 26855
= 26859 26845
= 26855 1
* 5 26817
+ 8762 26862
* 17 26821
+ 8764 26864
= 26865 1
+ 5 26862
+ 17 26864
= 26868 25
+ 19758 1
* 17 26870
+ 19786 70
= 26871 26872
spec 8778 19766 8779
spec 26873 274 26874
refl 26867
law 26876
subst 26869 26862 26712 26875 26877
+ 1 26864
= 26865 26879
refl 26863
law 26881
subst 26880 8762 5 8768 26882
subst 26866 26867 26713 26878 26883
spec 8774 26817 8780
subst 26861 26863 26713 26884 26885
refl 26858
law 26887
subst 26860 26852 26713 26886 26888
+ 1 26855
= 26856 26890
= 26854 1
* 1 26817
+ 52 26893
* 5 26821
+ 8762 26895
= 26896 1
+ 1 26893
+ 5 26895
= 26899 8
* 5 26870
+ 20933 59
= 26901 26902
spec 73 19766 9207
spec 26903 274 26904
refl 26898
law 26906
subst 26900 26893 26825 26905 26907
+ 1 26895
= 26896 26909
refl 26894
law 26911
subst 26910 52 1 9200 26912
subst 26897 26898 26826 26908 26913
spec 9206 26817 9208
subst 26892 26894 26826 26914 26915
refl 26853
law 26917
subst 26891 26851 26826 26916 26918
subst 26857 26858 26827 26889 26919
* 26820 1
+ 59 70
= 26921 26922
spec 80 1 3636
spec 79 5 26924
spec 26923 26818 26925
subst 26824 26853 26827 26920 26926
subst 26824 26827 26716 26850 26927
* 13 24998
* 26820 25029
= 26930 26921
= 25029 1
+ 26817 51
+ 26821 51
= 26934 1
+ 19766 4785
+ 19758 231
+ 51 26870
= 26937 26938
+ 19788 8
+ 19788 1
+ 5 26941
= 26940 26942
all 26943
spec 34 19766 3636
spec 26944 51 26945
spec 26939 274 26946
+ 19766 3209
+ 19758 3060
= 26949 26870
refl 26948
law 26951
subst 26950 3209 4785 4791 26952
+ 26821 1
+ 19758 1214
= 26954 26955
+ 19788 5
+ 26957 1
= 26958 26940
all 26959
spec 23 19766 3636
spec 26960 274 26961
spec 26956 51 26962
subst 26935 26948 26936 26953 26963
subst 26935 26936 26818 26947 26964
s 26817
= 1 26934
+ 26817 0
s 26968
+ 26821 0
s 26970
= 26971 193
add0 26817
law 26973
refl 26969
law 26975
subst 26972 26968 26817 26974 26976
addS 26817 0
law 26978
subst 26935 26969 26966 26977 26979
refl 26933
law 26981
subst 26967 26933 26966 26980 26982
= 25029 193
= 25028 1
* 6969 274
* 4785 584
= 26987 1
+ 274 19766
spec 4789 19766 4790
+ 26381 19766
+ 12669 19758
+ 1 19758
= 26992 26993
spec 56 274 3636
refl 26991
law 26996
subst 26994 26381 274 26995 26997
= 20888 20890
spec 5926 127 5927
spec 26999 274 27000
subst 26988 26991 26989 26998 27001
subst 26988 26989 26817 26990 27002
= 25028 4435
= 635 1
spec 6974 51 6975
= 1 3209
= 3209 1
= 4794 193
add0 127
law 27010
refl 6602
law 27012
subst 27009 2958 127 27011 27013
addS 127 0
law 27015
subst 27008 6602 633 27014 27016
refl 3046
law 27018
subst 27007 3046 633 27017 27019
subst 27005 3046 6969 27006 27020
refl 24997
law 27022
subst 27004 633 6969 27021 27023
subst 26985 26986 26817 27003 27024
refl 24998
law 27026
subst 26984 24997 26817 27025 27027
subst 26932 26966 26933 26983 27028
subst 26932 26933 26818 26965 27029
refl 26929
law 27031
subst 26931 24998 26818 27030 27032
= 26685 25034
spec 5910 1 5911
refl 26681
law 27036
subst 27034 8 13 27035 27037
subst 26816 26929 26819 27033 27038
subst 26816 26819 26716 26928 27039
refl 26682
law 27041
subst 26815 26681 26716 27040 27042
subst 26711 26717 26709 26814 27043
subst 26710 26682 26709 27044 27042
+ 26706 26826
+ 4532 127
+ 19786 27047
+ 17 27048
+ 27049 26829
= 27050 1
+ 9192 26705
+ 26703 27052
+ 1 27053
+ 5 27054
+ 2327 27048
+ 20933 27056
+ 5 27057
+ 17 27058
= 27059 1
+ 5 27053
+ 1 27061
+ 17 27057
+ 5 27063
= 27064 8
= 27063 1
+ 5 27052
+ 26703 27067
+ 17 27056
+ 20933 27069
= 27070 26735
+ 17 26742
+ 2327 25
= 27072 27073
+ 5 113
= 26768 27075
all 27076
spec 34 5 3636
spec 27077 9192 27078
spec 27074 26705 27079
refl 27068
law 27081
subst 27071 27067 26707 27080 27082
+ 17 26735
+ 20933 25
= 27084 27085
spec 27077 26703 27078
spec 27086 27052 27087
subst 27066 27068 26708 27083 27088
refl 27062
law 27090
subst 27065 27061 26708 27089 27091
spec 27077 1 27078
spec 32 27053 27093
subst 27060 27062 26709 27092 27094
+ 26705 26826
+ 5 27096
+ 27048 26829
+ 17 27098
= 27099 25
= 27098 1
+ 9192 26704
+ 26703 27102
+ 1 27103
+ 19767 27104
+ 2327 27047
+ 20933 27106
+ 5 27107
+ 19786 27108
= 27109 1
+ 19767 27103
+ 1 27111
+ 19786 27107
+ 5 27113
= 27114 8
= 27113 1
+ 19767 27102
+ 26703 27117
+ 19786 27106
+ 20933 27119
= 27120 26735
+ 19786 26742
+ 19786 1
+ 2327 27123
= 27122 27124
+ 19917 1
+ 5 27126
= 26756 27127
all 27128
spec 34 19767 3636
spec 27129 9192 27130
spec 27125 26704 27131
refl 27118
law 27133
subst 27121 27117 27052 27132 27134
+ 19786 26735
+ 20933 27123
= 27136 27137
spec 27129 26703 27130
spec 27138 27102 27139
subst 27116 27118 27053 27135 27140
refl 27112
law 27142
subst 27115 27111 27053 27141 27143
+ 19786 8
+ 5 27123
= 27145 27146
spec 27129 1 27130
spec 27147 27103 27148
subst 27110 27112 27054 27144 27149
+ 26704 26826
+ 19767 27151
+ 27047 26829
+ 19786 27153
= 27154 27123
= 27153 1
+ 9192 112
+ 26703 27157
+ 1 27158
+ 275 27159
+ 2327 127
+ 20933 27161
+ 5 27162
+ 4532 27163
= 27164 1
+ 275 27158
+ 1 27166
+ 4532 27162
+ 5 27168
= 27169 8
= 27168 1
+ 275 27157
+ 26703 27172
+ 4532 27161
+ 20933 27174
= 27175 26735
+ 4532 26742
+ 2327 26751
= 27177 27178
+ 12392 8
+ 5 19270
= 27180 27181
all 27182
spec 34 275 3636
spec 27183 9192 27184
spec 27179 112 27185
refl 27173
law 27187
subst 27176 27172 27102 27186 27188
+ 4532 26735
+ 20933 26751
= 27190 27191
spec 27183 26703 27184
spec 27192 27157 27193
subst 27171 27173 27103 27189 27194
refl 27167
law 27196
subst 27170 27166 27103 27195 27197
+ 4532 8
+ 5 26751
= 27199 27200
spec 27183 1 27184
spec 27201 27158 27202
subst 27165 27167 27104 27198 27203
+ 112 26826
+ 275 27205
+ 127 26829
+ 4532 27207
= 27208 26751
= 27207 1
+ 112 26825
+ 1 27211
+ 127 26828
+ 5 27213
= 27214 8
= 27213 1
+ 112 9192
+ 26703 27217
+ 127 2327
+ 20933 27219
= 27220 26735
spec 6593 9192 6594
refl 27218
law 27223
subst 27221 27217 27157 27222 27224
+ 127 26735
+ 20933 128
= 27226 27227
spec 7599 26703 7600
spec 27228 9192 27229
subst 27216 27218 27158 27225 27230
refl 27212
law 27232
subst 27215 27211 27158 27231 27233
+ 5 128
= 19297 27235
spec 7599 1 7600
spec 27236 26825 27237
subst 27210 27212 27159 27234 27238
refl 27206
law 27240
subst 27209 27205 27159 27239 27241
+ 27047 1
+ 4532 128
= 27243 27244
+ 12392 5
+ 27246 1
= 27247 27180
all 27248
spec 23 275 3636
spec 27249 112 27250
spec 27245 26826 27251
subst 27156 27206 27160 27242 27252
subst 27156 27160 27104 27204 27253
refl 27152
law 27255
subst 27155 27151 27104 27254 27256
+ 27048 1
+ 19786 27243
= 27258 27259
spec 26758 26704 26759
spec 27260 26826 27261
subst 27101 27152 27105 27257 27262
subst 27101 27105 27054 27150 27263
refl 27097
law 27265
subst 27100 27096 27054 27264 27266
+ 27049 1
+ 17 27258
= 27268 27269
spec 26770 26705 26771
spec 27270 26826 27271
subst 27051 27097 27055 27267 27272
subst 27051 27055 26709 27095 27273
+ 26706 25566
+ 27049 26695
= 27276 27268
= 26695 1
* 26818 1
* 26822 5
= 27280 1
* 26817 1
+ 55 27282
* 26821 5
+ 240 27284
= 27285 1
+ 1 27282
+ 5 27284
= 27288 8
= 27284 1
* 19766 1
+ 27291 9295
* 19758 5
+ 27293 8827
= 27294 1
+ 26703 9295
+ 20933 8827
= 27297 26735
refl 27296
law 27299
subst 27298 9295 9192 9299 27300
= 27294 20897
= 27293 1
* 127 9192
* 274 2327
= 27305 1
* 10324 274
* 275 1
* 5 9295
= 27308 27309
spec 85 127 9249
spec 27310 274 27311
* 8747 274
* 4421 584
= 27314 4435
= 9295 9192
spec 66 127 3636
spec 27316 1 27317
refl 27313
law 27319
subst 27315 8747 10324 27318 27320
= 1 27314
spec 20627 1 20628
spec 20242 274 27323
subst 27322 27313 27304 27324 27320
subst 27306 27313 27307 27321 27325
subst 27306 27307 26703 27312 27326
* 127 9295
* 274 8827
= 27329 9295
refl 27328
law 27331
subst 27330 9295 9192 9299 27332
spec 21099 1 21100
subst 27303 27328 27304 27333 27334
subst 27303 27304 26703 27327 27335
refl 27292
law 27337
subst 27302 27291 26703 27336 27338
subst 27295 27296 26825 27301 27339
* 26821 1
+ 21097 4434
= 27341 27342
* 26957 1
+ 21123 59
= 27344 27345
all 27346
spec 80 19766 3636
spec 27347 274 27348
spec 27343 1 27349
subst 27290 27292 26825 27340 27350
refl 27287
law 27352
subst 27289 27282 26825 27351 27353
+ 1 27284
= 27285 27355
refl 27283
law 27357
subst 27356 55 1 20899 27358
subst 27286 27287 26826 27354 27359
* 26822 1
+ 55 27341
= 27361 27362
spec 5926 26817 5927
spec 27363 1 27364
subst 27281 27283 26826 27360 27365
= 26695 64
subst 27367 24998 26818 27030 26698
subst 27278 27279 26826 27366 27368
refl 27275
law 27370
subst 27277 25566 26826 27369 27371
+ 1 26695
= 26701 27373
= 26692 1
= 26692 6592
= 26691 1
= 26691 70
refl 26688
law 27379
subst 27378 24998 26818 27030 27380
subst 27377 26852 26713 26886 27381
refl 26689
law 27383
subst 27376 26688 26713 27382 27384
subst 27375 26738 26706 26774 27385
+ 26689 25566
refl 27387
law 27388
subst 27374 26689 26706 27386 27389
subst 26702 27275 27046 27372 27390
subst 26702 27046 26709 27274 27391
subst 26702 26709 26682 27045 27392
subst 26694 25566 17 26700 27393
subst 26687 26689 584 26690 27394
mp 26683 26684 27395
intro 27396
mp 26680 3636 27397
intro 27398
gen 27399
mp 26675 3636 27400
intro 27401
dne 27402
mp 26672 3636 27403
intro 27404
gen 27405
mp 537 26668 27406
intro 27407
dne 27408
mp 551 26662 27409
intro 27410
intro 27411
intro 27412
gen 27413
gen 27414
gen 27415
gen 27416
gen 27417
mp 561 26655 27418
intro 27419
+ 13549 17
* 738 27421
+ 112 27422
= 27423 1
* 1 8693
* 112 112
* 17 27426
* 1 27427
+ 17 8693
+ 5 27429
+ 27428 27430
+ 27425 27431
+ 19755 27432
+ 64 27433
* 5 27421
+ 27435 112
* 27436 633
+ 27437 17
= 1 27438
= 27438 1
+ 27428 27429
+ 27425 27441
+ 19755 27442
+ 64 27443
+ 27444 5
* 5 10833
* 127 127
* 112 27447
* 5 27448
+ 112 10833
+ 27449 27450
+ 27446 27451
+ 19795 27452
+ 5915 27453
+ 27454 17
= 27455 1
+ 27443 5
+ 64 27457
+ 27453 17
+ 5915 27459
= 27460 20490
= 27459 1
+ 27442 5
+ 19755 27463
+ 27452 17
+ 19795 27465
= 27466 19824
= 27465 1
+ 27441 5
+ 27425 27469
+ 27451 17
+ 27446 27471
+ 27446 1
= 27472 27473
= 27471 1
+ 27429 5
+ 27428 27476
+ 27450 17
+ 27449 27478
+ 27449 1
= 27479 27480
= 27478 1
+ 5 8693
+ 17 27483
+ 112 25
+ 17 113
= 27485 27486
all 27236
spec 34 17 3636
spec 27488 5 27489
spec 27487 8693 27490
+ 17 20474
+ 10833 17
+ 112 27493
= 27494 113
+ 10833 1
+ 1 10833
= 27496 27497
spec 15 8693 3636
spec 27498 5 27499
refl 27492
law 27501
subst 27495 20474 27483 27500 27502
+ 27450 1
+ 112 27496
= 27504 27505
spec 19299 8693 19300
spec 27506 5 27507
subst 27482 27492 27484 27503 27508
subst 27482 27484 27430 27491 27509
refl 27477
law 27511
subst 27481 27476 27430 27510 27512
+ 27451 1
+ 27449 27504
= 27514 27515
* 274 274
* 127 27517
* 17 27518
+ 27519 5
+ 27520 1
+ 27519 8
= 27521 27522
all 27523
spec 23 27428 3636
spec 27524 27429 27525
spec 27516 5 27526
subst 27475 27477 27431 27513 27527
refl 27470
law 27529
subst 27474 27469 27431 27528 27530
+ 27452 1
+ 27446 27514
= 27532 27533
* 17 19766
+ 27535 5
+ 27536 1
+ 27535 8
= 27537 27538
all 27539
spec 23 27425 3636
spec 27540 27441 27541
spec 27534 5 27542
subst 27468 27470 27432 27531 27543
refl 27464
law 27545
subst 27467 27463 27432 27544 27546
+ 27453 1
+ 19795 27532
= 27548 27549
spec 20197 27442 20198
spec 27550 5 27551
subst 27462 27464 27433 27547 27552
refl 27458
law 27554
subst 27461 27457 27433 27553 27555
+ 27454 1
+ 5915 27548
= 27557 27558
spec 21349 27443 21350
spec 27559 5 27560
subst 27456 27458 27434 27556 27561
= 27438 42
= 27437 1
+ 27425 17
+ 64 27565
* 27566 6590
+ 27446 112
+ 5915 27568
* 27569 6969
= 27570 1
+ 64 19755
+ 27572 27442
+ 5915 19795
+ 27574 1
+ 5915 19824
= 27575 27576
spec 21349 19755 21350
spec 27577 27442 27578
* 64 6590
* 27565 6590
+ 27580 27581
* 5915 6969
* 27568 6969
+ 27583 27584
= 27585 1
+ 27572 27581
+ 27574 27584
= 27588 27575
= 27584 1
+ 27425 27428
+ 27591 27429
+ 27446 27449
+ 27593 1
+ 27446 27480
= 27594 27595
spec 27540 27428 27541
spec 27596 27429 27597
* 27425 6590
* 17 6590
+ 27599 27600
* 27446 6969
* 112 6969
+ 27602 27603
= 27604 1
+ 27591 27600
+ 27593 27603
= 27607 27594
= 27603 1
+ 8764 8693
* 112 51
+ 27611 10833
= 27612 27497
spec 53 17 3636
refl 27610
law 27615
subst 27613 8764 17 27614 27616
* 112 231
+ 27611 328
= 27618 27619
spec 8750 51 8751
spec 27620 112 27621
subst 27609 27610 27429 27617 27622
refl 27606
law 27624
subst 27608 27600 27429 27623 27625
+ 1 27603
= 27604 27627
= 27602 1
* 27425 51
* 27425 112
+ 27630 27631
* 27446 51
* 27446 127
+ 27633 27634
= 27635 1
+ 27425 27631
+ 27446 27634
= 27638 27473
= 27634 1
* 8693 112
* 1 27641
* 10833 127
* 5 27643
= 27644 59
* 112 8747
= 10836 27646
spec 8727 112 8728
spec 27647 112 27648
refl 27642
law 27650
subst 27645 27641 27427 27649 27651
* 27446 1
* 5 10836
= 27653 27654
spec 85 8693 9249
spec 27655 112 27656
subst 27640 27642 27428 27652 27657
refl 27637
law 27659
subst 27639 27631 27428 27658 27660
+ 1 27634
= 27635 27662
spec 53 27425 3636
refl 27632
law 27665
subst 27663 27630 27425 27664 27666
subst 27636 27637 27591 27661 27667
* 27446 231
+ 27633 27653
= 27669 27670
* 27535 8
* 27535 5
* 27535 1
+ 27673 27674
= 27672 27675
all 27676
spec 74 27425 3636
spec 27677 51 27678
spec 27671 112 27679
subst 27629 27632 27591 27668 27680
refl 27601
law 27682
subst 27628 27599 27591 27681 27683
subst 27605 27606 27592 27626 27684
* 27568 1
+ 27653 328
= 27686 27687
* 27536 1
+ 27674 59
= 27689 27690
all 27691
spec 80 27425 3636
spec 27692 17 27693
spec 27688 6590 27694
subst 27590 27601 27592 27685 27695
subst 27590 27592 27442 27598 27696
refl 27587
law 27698
subst 27589 27581 27442 27697 27699
+ 1 27584
= 27585 27701
= 27583 1
* 64 51
+ 27704 20421
* 5915 51
+ 27706 20424
= 27707 1
+ 64 20421
+ 5915 20424
= 27710 20490
refl 27709
law 27712
subst 27711 20421 19755 20466 27713
+ 1 20424
= 27707 27715
spec 53 64 3636
refl 27705
law 27718
subst 27716 27704 64 27717 27719
subst 27708 27709 27572 27714 27720
* 5915 231
+ 27706 20462
= 27722 27723
spec 21313 51 21314
spec 27724 112 27725
subst 27703 27705 27572 27721 27726
refl 27582
law 27728
subst 27702 27580 27572 27727 27729
subst 27586 27587 27573 27700 27730
* 27569 1
+ 20462 27686
= 27732 27733
spec 20478 27565 20479
spec 27734 6590 27735
subst 27571 27582 27573 27731 27736
subst 27571 27573 27444 27579 27737
* 27566 373
* 27569 633
= 27740 27732
refl 27739
law 27742
subst 27741 373 6590 6613 27743
= 27437 10137
= 27436 1
+ 64 27425
+ 27747 17
+ 5915 27446
+ 27749 1
+ 5915 27473
= 27750 27751
spec 21349 27425 21350
spec 27752 17 27753
= 27436 7606
= 27435 1
* 1 27483
* 5 25
+ 5915 59
= 27758 27759
spec 73 5 9207
spec 27760 8693 27761
= 27435 59
= 27421 1
= 27421 42
spec 10325 17 10326
refl 517
law 27767
subst 27765 421 8693 27766 27768
subst 27764 20474 27483 27500 27769
refl 520
law 27771
subst 27763 517 27483 27770 27772
subst 27756 27757 27747 27762 27773
refl 521
law 27775
subst 27755 520 27747 27774 27776
subst 27746 27748 27566 27754 27777
refl 522
law 27779
subst 27745 521 27566 27778 27780
subst 27564 27739 27567 27744 27781
subst 27564 27567 27444 27738 27782
refl 523
law 27784
subst 27563 522 27444 27783 27785
subst 27440 27445 27434 27562 27786
subst 27439 523 27434 27787 27785
+ 27428 27483
+ 27425 27789
+ 19755 27790
+ 64 27791
+ 17 27792
+ 17 10833
+ 27449 27794
+ 27446 27795
+ 19795 27796
+ 5915 27797
+ 112 27798
= 27799 1
+ 17 27791
+ 64 27801
+ 112 27797
+ 5915 27803
= 27804 20490
= 27803 1
+ 17 27790
+ 19755 27807
+ 112 27796
+ 19795 27809
= 27810 19824
= 27809 1
+ 17 27789
+ 27425 27813
+ 112 27795
+ 27446 27815
= 27816 27473
= 27815 1
+ 27428 27484
+ 112 27794
+ 27449 27820
= 27821 27480
refl 27819
law 27823
subst 27822 27484 27430 27491 27824
+ 112 27480
+ 27449 113
= 27826 27827
spec 27488 27428 27489
spec 27828 27483 27829
subst 27818 27819 27431 27825 27830
refl 27814
law 27832
subst 27817 27813 27431 27831 27833
+ 112 27473
+ 27446 113
= 27835 27836
spec 27488 27425 27489
spec 27837 27789 27838
subst 27812 27814 27432 27834 27839
refl 27808
law 27841
subst 27811 27807 27432 27840 27842
+ 112 19824
+ 19795 113
= 27844 27845
spec 27488 19755 27489
spec 27846 27790 27847
subst 27806 27808 27433 27843 27848
refl 27802
law 27850
subst 27805 27801 27433 27849 27851
+ 112 20490
+ 5915 113
= 27853 27854
spec 27488 64 27489
spec 27855 27791 27856
subst 27800 27802 27434 27852 27857
= 27423 113
= 27422 1
+ 1 2401
+ 51 27861
* 27862 27483
+ 5 19764
+ 51 27864
* 27865 27794
= 27866 1
+ 19755 27591
+ 64 27868
+ 27483 27869
+ 19795 27593
+ 5915 27871
+ 27794 27872
= 27873 1
+ 27428 8693
+ 27425 27875
+ 19755 27876
+ 64 27877
+ 5 27878
+ 27449 10833
+ 27446 27880
+ 19795 27881
+ 5915 27882
+ 17 27883
= 27884 1
+ 5 27877
+ 64 27886
+ 17 27882
+ 5915 27888
= 27889 20490
= 27888 1
+ 5 27876
+ 19755 27892
+ 17 27881
+ 19795 27894
= 27895 19824
= 27894 1
+ 5 27875
+ 27425 27898
+ 17 27880
+ 27446 27900
= 27901 27473
+ 17 27480
+ 27449 25
= 27903 27904
spec 27077 27428 27078
spec 27905 8693 27906
refl 27899
law 27908
subst 27902 27898 27789 27907 27909
+ 17 27473
+ 27446 25
= 27911 27912
spec 27077 27425 27078
spec 27913 27875 27914
subst 27897 27899 27790 27910 27915
refl 27893
law 27917
subst 27896 27892 27790 27916 27918
+ 17 19824
+ 19795 25
= 27920 27921
spec 27077 19755 27078
spec 27922 27876 27923
subst 27891 27893 27791 27919 27924
refl 27887
law 27926
subst 27890 27886 27791 27925 27927
+ 17 20490
+ 5915 25
= 27929 27930
spec 27077 64 27078
spec 27931 27877 27932
subst 27885 27887 27792 27928 27933
+ 8693 27869
+ 5 27935
+ 10833 27872
+ 17 27937
= 27938 25
= 27937 1
+ 8693 27868
+ 64 27941
+ 10833 27871
+ 5915 27943
= 27944 20490
= 27943 1
+ 8693 27591
+ 19755 27947
+ 10833 27593
+ 19795 27949
= 27950 19824
= 27949 1
+ 8693 27428
+ 27425 27953
+ 10833 27449
+ 27446 27955
= 27956 27473
spec 27498 27428 27499
refl 27954
law 27959
subst 27957 27953 27875 27958 27960
+ 10833 27473
+ 27446 27496
= 27962 27963
+ 19766 8
+ 19766 1
+ 5 27966
= 27965 27967
all 27968
spec 34 8693 3636
spec 27969 27425 27970
spec 27964 27428 27971
subst 27952 27954 27876 27961 27972
refl 27948
law 27974
subst 27951 27947 27876 27973 27975
+ 10833 19824
+ 19795 27496
= 27977 27978
spec 27969 19755 27970
spec 27979 27591 27980
subst 27946 27948 27877 27976 27981
refl 27942
law 27983
subst 27945 27941 27877 27982 27984
+ 10833 20490
+ 5915 27496
= 27986 27987
spec 27969 64 27970
spec 27988 27868 27989
subst 27940 27942 27878 27985 27990
refl 27936
law 27992
subst 27939 27935 27878 27991 27993
+ 27794 1
+ 17 27496
= 27995 27996
spec 26770 8693 26771
spec 27997 27869 27998
subst 27874 27936 27879 27994 27999
subst 27874 27879 27792 27934 28000
* 51 27483
* 27861 27483
+ 28002 28003
* 51 27794
* 27864 27794
+ 28005 28006
= 28007 1
+ 27483 28003
+ 27794 28006
= 28010 27995
= 28006 1
+ 19755 27428
+ 27747 28013
+ 19795 27449
+ 27749 28015
= 28016 1
+ 27425 28013
+ 64 28018
+ 27446 28015
+ 5915 28020
= 28021 20490
+ 27446 19824
+ 19795 27473
= 28023 28024
+ 27535 1
+ 5 28026
= 27538 28027
all 28028
spec 34 27425 3636
spec 28029 19755 28030
spec 28025 27428 28031
refl 28019
law 28033
subst 28022 28018 27868 28032 28034
spec 27752 28013 27753
subst 28017 28019 27869 28035 28036
* 2401 27483
+ 27757 28038
* 5 27794
* 19764 27794
+ 28040 28041
= 28042 1
+ 27747 28038
+ 27749 28041
= 28045 27750
= 28041 1
* 2401 5
* 2401 8693
+ 28048 28049
* 19764 17
* 19764 10833
+ 28051 28052
= 28053 1
+ 19755 28049
+ 19795 28052
= 28056 19824
= 28052 1
* 112 8693
* 1 28059
* 127 10833
* 5 28061
= 28062 59
= 28061 1
* 421 112
* 13549 127
= 28066 10324
refl 28065
law 28068
subst 28067 421 8693 27766 28069
= 1 28066
* 13549 1
* 127 328
= 28072 28073
spec 20243 17 20244
spec 28074 112 28075
subst 28071 28065 28059 28076 28069
subst 28064 28065 27641 28070 28077
subst 28064 27641 27427 27649 28078
refl 28060
law 28080
subst 28063 28059 27427 28079 28081
* 19764 1
* 5 8747
= 28083 28084
spec 85 112 9249
spec 28085 8693 28086
subst 28058 28060 27428 28082 28087
refl 28055
law 28089
subst 28057 28049 27428 28088 28090
+ 1 28052
= 28053 28092
= 28051 1
* 1 148
* 5 146
= 28096 59
refl 28095
law 28098
subst 28097 148 2464 10327 28099
spec 28085 5 28086
subst 28094 28095 19755 28100 28101
refl 28050
law 28103
subst 28093 28048 19755 28102 28104
subst 28054 28055 28013 28091 28105
* 19764 25
+ 28051 28083
= 28107 28108
* 9228 8
* 9228 5
+ 28111 9286
= 28110 28112
all 28113
spec 74 2401 3636
spec 28114 5 28115
spec 28109 8693 28116
subst 28047 28050 28013 28106 28117
refl 28044
law 28119
subst 28046 28038 28013 28118 28120
+ 1 28041
= 28042 28122
refl 28039
law 28124
subst 28123 27757 27747 27762 28125
subst 28043 28044 28014 28121 28126
* 27864 1
+ 59 28083
= 28128 28129
spec 79 2401 26924
spec 28130 27483 28131
subst 28012 28039 28014 28127 28132
subst 28012 28014 27869 28037 28133
refl 28009
law 28135
subst 28011 28003 27869 28134 28136
+ 1 28006
= 28007 28138
= 28005 1
+ 240 8803
* 51 10833
+ 5914 28142
= 28143 1
+ 5 8803
+ 17 28142
= 28146 25
spec 56 8693 3636
refl 28145
law 28149
subst 28147 8803 8693 28148 28150
+ 1 28142
= 28143 28152
refl 28141
law 28154
subst 28153 240 5 5919 28155
subst 28144 28145 27483 28151 28156
* 51 25
+ 5914 55
= 28158 28159
spec 20400 5 20401
spec 28160 8693 28161
subst 28140 28141 27483 28157 28162
refl 28004
law 28164
subst 28139 28002 27483 28163 28165
subst 28008 28009 27870 28137 28166
* 27865 1
+ 55 28128
= 28168 28169
spec 5926 27861 5927
spec 28170 27483 28171
subst 27867 28004 27870 28167 28172
subst 27867 27870 27792 28001 28173
* 27862 517
* 27865 27421
= 28176 28168
refl 28175
law 28178
subst 28177 517 27483 27770 28179
* 1 27421
= 27422 28181
= 738 1
+ 27861 51
+ 27864 51
= 28185 1
+ 51 2401
+ 1 28187
+ 5 231
= 28189 11786
spec 34 1 3636
spec 33 51 28191
spec 28190 2401 28192
+ 2401 51
+ 1 28194
+ 19764 51
+ 5 28196
= 28197 8
+ 19764 1
+ 1 19764
= 28199 28200
spec 15 2401 3636
spec 28201 51 28202
refl 28195
law 28204
subst 28198 28194 28187 28203 28205
+ 27864 1
+ 5 28199
= 28207 28208
spec 22 2401 26811
spec 28209 51 28210
subst 28186 28195 28188 28206 28211
subst 28186 28188 27862 28193 28212
s 27861
= 1 28185
+ 27861 0
s 28216
+ 27864 0
s 28218
= 28219 193
add0 27861
law 28221
refl 28217
law 28223
subst 28220 28216 27861 28222 28224
addS 27861 0
law 28226
subst 28186 28217 28214 28225 28227
refl 28184
law 28229
subst 28215 28184 28214 28228 28230
= 738 193
= 640 1
* 6590 1
* 6969 5
= 28235 1
+ 55 328
+ 240 8723
= 28238 1
+ 1 328
+ 5 8723
= 28241 8
spec 10325 1 10326
refl 28240
law 28244
subst 28242 328 2401 28243 28245
+ 1 8723
= 28238 28247
refl 28237
law 28249
subst 28248 55 1 20899 28250
subst 28239 28240 27861 28246 28251
spec 10339 1 10340
subst 28236 28237 27861 28252 28253
= 640 64
refl 378
law 28256
subst 28255 373 6590 6613 28257
subst 28233 28234 27861 28254 28258
refl 516
law 28260
subst 28232 378 27861 28259 28261
subst 28183 28214 28184 28231 28262
subst 28183 28184 27862 28213 28263
refl 518
law 28265
subst 28182 516 27862 28264 28266
subst 27860 28175 27863 28180 28267
subst 27860 27863 27792 28174 28268
refl 519
law 28270
subst 27859 518 27792 28269 28271
subst 27424 27793 27434 27858 28272
subst 27424 27434 523 27788 28273
gen 28274
gen 28275
gen 28276
gen 28277
mp 528 27420 28278
intro 28279
imp 495 26268
all 28281
imp 28282 89
all 28283
imp 28284 89
imp 204 28285
all 28286
spec 28286 1 3636
spec 92 1 3636
mp 92 28288 28289
intro 28290
imp 377 26268
all 28292
imp 28293 89
all 28294
imp 28295 89
imp 451 28296
imp 28286 28297
all 28298
imp 1340 506
all 28300
imp 28301 89
all 28302
imp 28303 89
imp 97 28304
ind 28286
* 6 112
s 28307
* 28308 1
* 260 0
s 28310
= 28309 28311
imp 28312 89
all 28313
imp 28314 89
imp 1340 28315
all 28316
spec 28302 0 3636
spec 181 1 3636
imp 97 186
imp 258 28320
all 22666
spec 125 193 3636
spec 28322 0 28323
spec 28321 1 28324
mp 1340 28325 3636
mp 97 28326 16369
mp 180 28319 28327
intro 28328
dne 28329
intro 28330
gen 28331
mp 28317 28318 28332
intro 28333
intro 28334
mp 28305 28306 28335
spec 25525 5 25526
mp 102 28337 25528
mp 451 28338 3636
mp 204 3636 28339
* 25029 17
s 28341
= 26278 28342
imp 28343 89
all 28344
imp 28345 89
imp 3696 28346
all 28347
imp 28348 89
all 28349
imp 28350 89
* 456 5
= 28352 26455
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
* 586 5
= 28359 26466
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
all 28364
imp 28365 89
imp 2654 28366
imp 17587 28367
imp 25027 28368
imp 3798 28369
imp 24623 25073
imp 235 28371
all 28372
* 757 5
s 26491
= 28374 28375
imp 28376 89
all 28377
imp 28378 89
imp 28379 89
all 28380
imp 28381 89
imp 451 28382
imp 7994 28383
imp 28373 28384
imp 3802 28385
all 28386
= 59 762
imp 28388 89
all 28389
imp 28390 89
imp 436 28391
imp 235 28392
all 28393
* 790 5
* 24357 1
s 28396
= 28395 28397
imp 28398 89
all 28399
imp 28400 89
imp 28401 89
all 28402
imp 28403 89
imp 451 28404
imp 447 28405
imp 28394 28406
imp 3979 28407
all 28408
all 28409
spec 472 112 3636
spec 28410 17 28411
spec 28387 17 28412
spec 28370 5 28413
mp 432 28414 3636
mp 443 28415 3636
spec 92 17 3636
mp 17531 28416 28417
mp 812 28418 3636
* 26595 17
s 28420
= 26623 28421
imp 28422 89
all 28423
imp 28424 89
imp 3899 28425
all 28426
imp 28427 89
all 28428
imp 28429 89
* 25278 1
* 25309 17
s 28432
= 28431 28433
imp 28434 89
all 28435
imp 28436 89
imp 3480 28437
all 28438
imp 28439 89
all 28440
imp 28441 89
* 127 28421
+ 28443 17
* 26595 28444
s 28445
= 26623 28446
imp 28447 89
all 28448
imp 28449 89
imp 3899 28450
all 28451
* 17 26455
+ 28453 1
spec 28440 28454 3636
* 790 1
= 28456 5
imp 28457 89
all 28458
imp 28459 89
s 26695
* 26327 28461
* 112 28461
+ 28463 5
* 25029 28464
s 28465
= 1 28446
* 26595 1
s 28468
* 127 28469
+ 28470 1
* 26595 28471
s 28472
* 26597 28469
= 28473 28474
* 25309 1
s 28476
* 5 28477
+ 28478 1
* 25309 28479
s 28480
* 25309 5
s 28482
* 28483 28477
= 28481 28484
all 28485
spec 483 25029 3636
spec 28486 112 28487
spec 28475 5 28488
refl 28466
law 28490
subst 28467 28466 28462 28489 28491
imp 8240 89
* 26597 28421
= 26623 28494
imp 28495 89
all 28496
imp 28497 89
* 25309 274
s 28499
= 28456 28500
imp 28501 89
all 28502
imp 28503 89
* 28500 5
= 28456 28505
imp 28506 89
all 28507
imp 28508 89
imp 28504 28509
= 26547 17
imp 28511 89
all 28512
imp 28513 89
= 26547 69
imp 28515 89
all 28516
imp 28517 89
imp 28514 28518
all 28519
* 193 584
s 28521
spec 339 28522 3636
spec 28520 26327 28523
spec 28510 28461 28524
= 28431 28500
imp 28526 89
all 28527
imp 28528 89
imp 2852 28529
spec 28530 1 3636
spec 209 127 26224
spec 342 1 3636
spec 341 127 28533
mp 3899 28534 3636
mp 7947 28532 28535
mp 28493 28536 3636
mp 2246 28531 28537
mp 26627 28525 28538
mp 28498 3636 28539
intro 28540
* 25309 112
s 28542
* 28500 28543
= 28431 28544
imp 28545 89
all 28546
imp 28547 89
subst 5675 1 127 3636 5712
* 861 762
s 28550
* 28551 1
= 28552 5
imp 28553 89
all 28554
imp 28555 89
* 28461 26327
= 1 28494
* 26597 1
* 1 26597
= 28559 28560
spec 66 26327 3636
spec 28561 28461 28562
refl 28462
law 28564
subst 28558 28462 28557 28563 28565
* 24327 1
= 28567 28421
imp 28568 89
all 28569
imp 28570 89
= 28552 28543
imp 28572 89
all 28573
imp 28574 89
* 28543 5
= 28552 28576
imp 28577 89
all 28578
imp 28579 89
imp 28575 28580
* 1048 795
s 28582
* 28583 1
= 28584 17
imp 28585 89
all 28586
imp 28587 89
= 28584 69
imp 28589 89
all 28590
imp 28591 89
imp 28588 28592
all 28593
spec 339 24298 3636
spec 28594 28461 28595
spec 28581 26327 28596
* 24298 17
= 28598 28461
spec 28569 17 3636
mp 28599 28600 3636
intro 28601
mp 28571 28597 28602
subst 28556 28557 28462 28566 28603
subst 28548 127 1 28549 28604
mp 28498 3636 28605
intro 28606
mp 28493 28541 28607
intro 28608
dne 28609
subst 28460 28462 28466 28492 28610
intro 28611
gen 28612
mp 28452 28455 28613
intro 28614
mp 28442 3636 28615
intro 28616
gen 28617
mp 28355 3636 28618
intro 28619
dne 28620
mp 28430 3636 28621
intro 28622
gen 28623
mp 28358 28419 28624
intro 28625
dne 28626
mp 28351 3636 28627
intro 28628
gen 28629
mp 28284 28340 28630
intro 28631
dne 28632
intro 28633
intro 28634
gen 28635
mp 28299 28336 28636
mp 28287 28291 28637
intro 28638
intro 28639
gen 28640
gen 28641
mp 515 28280 28642
intro 28643
* 17 14785
+ 28645 5
* 112 28646
s 28647
= 28648 1
* 17 17
* 5 28650
* 1 28651
+ 5892 5915
+ 28652 28653
+ 51 28654
s 421
* 28656 14785
= 1 28657
= 28657 1
+ 51 5915
+ 51 5892
* 28660 28661
+ 51 8693
* 28663 14819
= 28664 1
+ 28652 5915
+ 28661 28666
* 5 27427
+ 28668 8693
+ 14819 28669
= 28670 1
+ 5892 28666
+ 51 28672
+ 2464 28669
+ 51 28674
= 28675 231
+ 28668 1
+ 2464 28677
+ 28668 9242
= 28678 28679
+ 14823 8
+ 5 14824
= 28681 28682
all 28683
spec 34 5892 3636
spec 28684 28652 28685
spec 28680 5915 28686
refl 28673
law 28688
subst 28676 28672 28654 28687 28689
+ 14819 1
+ 51 9242
= 28691 28692
spec 11788 5892 11789
spec 28693 28666 28694
subst 28671 28673 28655 28690 28695
* 51 28661
* 5915 28661
+ 28697 28698
* 51 14819
* 8693 14819
+ 28700 28701
= 28702 1
+ 28661 28698
+ 14819 28701
= 28705 28691
= 28701 1
+ 5915 28652
+ 1 8693
= 8695 28709
spec 15 5915 3636
spec 28710 28652 28711
* 5915 5892
+ 27706 28713
* 8693 51
* 8693 2464
+ 28715 28716
= 28717 1
+ 5915 28713
+ 8693 28716
= 28720 8695
= 28716 1
* 1 28650
* 5 28723
* 5 27426
* 17 28725
= 28726 1
* 64 28650
spec 20464 28650 20465
* 59 28650
* 69 27426
* 1 27426
= 28731 28732
refl 28730
law 28734
subst 28733 59 64 20500 28735
= 1 28731
spec 84 28650 20505
subst 28737 28730 28724 28738 28735
subst 28727 28730 28728 28736 28739
subst 28727 28728 28652 28729 28740
* 17 5892
* 5 28742
* 112 2464
* 17 28744
= 28745 70
= 28744 1
* 5892 17
spec 9248 17 9250
* 70 17
* 148 112
= 28751 2401
refl 28750
law 28753
subst 28752 70 5892 9255 28754
= 1 28751
spec 8704 17 9260
subst 28756 28750 28742 28757 28754
subst 28747 28750 28748 28755 28758
subst 28747 28748 28723 28749 28759
refl 28743
law 28761
subst 28746 28742 28723 28760 28762
spec 8701 5892 8707
subst 28722 28743 28724 28763 28764
subst 28722 28724 28652 28741 28765
refl 28719
law 28767
subst 28721 28713 28652 28766 28768
+ 1 28716
= 28717 28770
spec 53 5915 3636
refl 28714
law 28773
subst 28771 27706 5915 28772 28774
subst 28718 28719 28708 28769 28775
* 8693 231
+ 28715 8699
= 28777 28778
* 10833 8
* 10833 5
+ 28781 10836
= 28780 28782
all 28783
spec 74 5915 3636
spec 28784 51 28785
spec 28779 5892 28786
subst 28707 28714 28708 28776 28787
subst 28707 28708 28666 28712 28788
refl 28704
law 28790
subst 28706 28698 28666 28789 28791
+ 1 28701
= 28702 28793
= 28700 1
* 51 5892
+ 14129 28796
* 51 2464
+ 14129 28798
= 28799 1
+ 51 28796
+ 51 28798
= 28802 231
spec 56 5892 3636
refl 28801
law 28805
subst 28803 28796 5892 28804 28806
+ 1 28798
= 28799 28808
refl 28797
law 28810
subst 28809 14129 51 14130 28811
subst 28800 28801 28661 28807 28812
* 51 231
+ 14129 55
= 28814 28815
spec 20400 51 20401
spec 28816 5892 28817
subst 28795 28797 28661 28813 28818
refl 28699
law 28820
subst 28794 28697 28661 28819 28821
subst 28703 28704 28667 28792 28822
* 28663 1
+ 55 8699
= 28824 28825
spec 5926 5915 5927
spec 28826 28661 28827
subst 28665 28699 28667 28823 28828
subst 28665 28667 28655 28696 28829
* 28660 474
* 28663 14785
= 28832 28824
= 14785 1
+ 5892 51
= 9242 9992
spec 15 5892 3636
spec 28836 51 28837
s 5892
= 1 14822
= 14822 1
+ 5892 0
s 28842
= 14840 193
add0 5892
law 28845
refl 28843
law 28847
subst 28844 28842 5892 28846 28848
addS 5892 0
law 28850
subst 28841 28843 28839 28849 28851
refl 28835
law 28853
subst 28840 28835 28839 28852 28854
= 14785 193
refl 474
law 28857
subst 28856 70 5892 9255 28858
subst 28834 28839 28835 28855 28859
subst 28834 28835 28661 28838 28860
refl 28831
law 28862
subst 28833 474 28661 28861 28863
* 1 14785
= 28657 28865
= 28656 1
+ 5915 51
spec 28710 51 28711
s 5915
+ 8693 51
= 1 28871
= 28871 1
+ 5915 0
s 28874
+ 8693 0
s 28876
= 28877 193
add0 5915
law 28879
refl 28875
law 28881
subst 28878 28874 5915 28880 28882
addS 5915 0
law 28884
subst 28873 28875 28870 28883 28885
refl 28868
law 28887
subst 28872 28868 28870 28886 28888
= 28656 193
refl 479
law 28891
subst 28890 69 5915 8715 28892
subst 28867 28870 28868 28889 28893
subst 28867 28868 28660 28869 28894
refl 480
law 28896
subst 28866 479 28660 28895 28897
subst 28659 28831 28662 28864 28898
subst 28659 28662 28655 28830 28899
subst 28658 480 28655 28900 28897
+ 28654 51
+ 2464 8693
+ 28668 28903
+ 28904 51
= 28905 1
+ 51 28653
+ 28652 28907
+ 28668 231
+ 51 28677
= 28909 28910
* 17 27448
+ 28912 8
+ 28912 1
+ 5 28914
= 28913 28915
all 28916
spec 34 28652 3636
spec 28917 51 28918
spec 28911 28653 28919
+ 28653 51
+ 28652 28921
+ 28903 51
+ 28668 28923
= 28924 28677
= 28923 1
+ 5892 28660
+ 2464 231
= 28928 28692
spec 28684 51 28685
spec 28929 5915 28930
+ 5892 28868
+ 2464 28871
= 28933 9242
refl 28932
law 28935
subst 28934 28868 28660 28869 28936
+ 28903 1
+ 2464 8695
= 28938 28939
+ 14823 5
+ 28941 1
= 28942 28681
all 28943
spec 23 5892 3636
spec 28944 5915 28945
spec 28940 51 28946
subst 28926 28932 28927 28937 28947
subst 28926 28927 28907 28931 28948
refl 28922
law 28950
subst 28925 28921 28907 28949 28951
+ 28904 1
+ 28668 28938
= 28953 28954
+ 28912 5
+ 28956 1
= 28957 28913
all 28958
spec 23 28652 3636
spec 28959 28653 28960
spec 28955 51 28961
subst 28906 28922 28908 28952 28962
subst 28906 28908 28655 28920 28963
s 28654
= 1 28905
+ 28654 0
s 28967
+ 28904 0
s 28969
= 28970 193
add0 28654
law 28972
refl 28968
law 28974
subst 28971 28967 28654 28973 28975
addS 28654 0
law 28977
subst 28906 28968 28965 28976 28978
refl 28902
law 28980
subst 28966 28902 28965 28979 28981
= 28648 193
= 28647 1
* 1 5915
+ 28985 5
+ 1 28986
* 17 28987
* 5 8693
+ 28989 17
+ 5 28990
* 112 28991
= 28992 1
* 17 28986
+ 70 28994
* 112 28990
+ 148 28996
= 28997 1
+ 5892 28994
+ 2464 28996
= 29000 9242
= 28996 1
* 17 28985
+ 29003 69
* 112 28989
+ 29005 421
= 29006 1
+ 28652 69
+ 28668 421
= 29009 28677
refl 29008
law 29011
subst 29010 69 5915 8715 29012
+ 1 421
= 29006 29014
= 29005 1
* 17 5915
* 1 29017
* 5 28059
= 29019 59
= 28059 1
* 5915 17
spec 8701 17 8707
* 69 17
= 28065 2401
refl 29024
law 29026
subst 29025 69 5915 8715 29027
= 1 28065
spec 8722 17 8729
subst 29029 29024 29017 29030 29027
subst 29021 29024 29022 29028 29031
subst 29021 29022 28651 29023 29032
refl 29018
law 29034
subst 29020 29017 28651 29033 29035
* 5892 5915
spec 9248 5915 9250
* 70 5915
* 148 8693
= 29040 27425
refl 29039
law 29042
subst 29041 70 5892 9255 29043
= 1 29040
spec 8704 5915 9260
subst 29045 29039 29003 29046 29043
subst 29016 29039 29037 29044 29047
subst 29016 29037 29018 29038 29048
subst 29016 29018 28652 29036 29049
refl 29004
law 29051
subst 29015 29003 28652 29050 29052
subst 29007 29008 28666 29013 29053
+ 28989 1
* 112 29055
+ 29005 328
= 29056 29057
spec 8750 28985 8751
spec 29058 5 29059
subst 29002 29004 28666 29054 29060
refl 28999
law 29062
subst 29001 28994 28666 29061 29063
+ 1 28996
= 28997 29065
refl 28995
law 29067
subst 29066 70 5892 9255 29068
subst 28998 28999 28672 29064 29069
spec 8777 28986 9274
subst 28993 28995 28672 29070 29071
subst 28993 28672 28654 28687 29072
= 28647 328
= 28646 1
+ 28986 1
+ 28990 5
= 29077 1
+ 28985 13
+ 28989 8
+ 5 29055
= 29080 29081
* 17 10833
+ 29083 8
+ 29083 1
+ 5 29085
= 29084 29086
all 29087
spec 34 28985 3636
spec 29088 1 29089
spec 29082 5 29090
+ 28985 8
+ 28989 18
= 29093 29055
refl 29092
law 29095
subst 29094 8 13 27035 29096
+ 28990 1
+ 28989 25
= 29098 29099
+ 29083 5
+ 29101 1
= 29102 29084
all 29103
spec 23 28985 3636
spec 29104 5 29105
spec 29100 1 29106
subst 29078 29092 29079 29097 29107
subst 29078 29079 28987 29091 29108
= 28646 13
= 28645 1
* 5 28661
* 17 14819
= 29113 1
+ 5 28985
spec 5910 28985 5911
* 5 5892
+ 8762 29117
* 17 2464
+ 8764 29119
= 29120 1
+ 5 29117
+ 17 29119
= 29123 25
= 29119 1
* 64 17
spec 20464 17 20465
* 59 17
* 69 112
= 29129 2401
refl 29128
law 29131
subst 29130 59 64 20500 29132
= 1 29129
spec 84 17 20505
subst 29134 29128 29117 29135 29132
subst 29125 29128 29126 29133 29136
subst 29125 29126 28985 29127 29137
refl 29122
law 29139
subst 29124 29117 28985 29138 29140
+ 1 29119
= 29120 29142
refl 29118
law 29144
subst 29143 8762 5 8768 29145
subst 29121 29122 29115 29141 29146
spec 8774 5892 8780
subst 29114 29118 29115 29147 29148
subst 29114 29115 28986 29116 29149
= 28645 70
refl 475
law 29152
subst 29151 474 28661 28861 29153
subst 29111 29112 28986 29150 29154
refl 476
law 29156
subst 29110 475 28986 29155 29157
subst 29075 29076 28987 29109 29158
refl 477
law 29160
subst 29074 476 28987 29159 29161
subst 28984 28988 28654 29073 29162
refl 478
law 29164
subst 28983 477 28654 29163 29165
subst 28649 28965 28902 28982 29166
subst 28649 28902 28655 28964 29167
subst 28649 28655 480 28901 29168
gen 29169
gen 29170
gen 29171
mp 484 28644 29172
intro 29173
* 23122 5
* 24298 1
s 29176
= 29175 29177
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
all 29182
imp 29183 89
= 58 274
imp 29185 89
all 29186
spec 25026 193 3636
spec 314 1 3636
mp 314 29188 29189
imp 707 186
imp 13954 29191
spec 28322 17 28323
spec 29192 112 29193
+ 193 5
= 29195 17
spec 493 5 3636
+ 6 17
= 29198 1
+ 51 13
+ 168 5
= 1 29201
= 29201 1
+ 7585 5
= 29204 1
+ 51 18
= 29206 231
refl 11786
law 29208
subst 29207 8 13 27035 29209
+ 7585 1
+ 51 25
= 29211 29212
spec 11788 5 11789
spec 29213 1 29214
subst 29205 11786 29200 29210 29215
= 29201 13
= 168 1
spec 5910 51 5911
= 1 3163
= 3163 1
= 7613 193
refl 5947
law 29223
subst 29222 5946 5 18098 29224
addS 5 0
law 29226
subst 29221 5947 6 29225 29227
refl 5893
law 29229
subst 29220 5893 6 29228 29230
subst 29218 5893 5906 29219 29231
refl 7
law 29233
subst 29217 6 5906 29232 29234
subst 29203 11785 29200 29216 29235
subst 29202 7 29200 29236 29234
+ 231 5
spec 11788 1 11789
spec 11787 5 29239
= 29198 42
refl 29195
law 29242
subst 29241 193 231 5960 29243
subst 29199 29238 29200 29240 29244
subst 29199 29200 7 29237 29245
subst 29199 7 17 3636 29246
mp 29196 29197 29247
intro 29248
mp 495 29194 29249
mp 1880 29250 3636
mp 2654 29190 29251
* 25164 5
s 28567
= 29253 29254
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
all 29259
imp 29260 89
* 23122 1
* 23121 23121
* 23121 29263
s 29264
= 29262 29265
imp 29266 89
all 29267
= 231 23121
imp 29269 89
all 29270
imp 29271 89
spec 419 452 3636
spec 18452 274 18453
mp 18442 29274 7408
mp 3802 29275 3636
mp 29272 29273 29276
* 635 762
s 29278
* 29279 5
s 28552
= 29280 29281
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
all 29286
imp 29287 89
* 633 25163
* 9979 29289
+ 29290 5
* 25164 29291
= 29292 29254
imp 29293 89
all 29294
imp 29295 89
* 373 23121
* 3037 29297
+ 29298 1
spec 29286 29299 3636
* 23122 29299
* 24298 29298
s 29302
= 29301 29303
spec 29294 29298 3636
= 29292 1
* 23122 29298
+ 29307 29262
* 25164 29290
+ 29309 29253
= 29310 1
+ 29307 29265
* 25163 25163
* 25163 29313
s 29314
+ 29309 29315
= 29316 1
* 585 29298
s 29318
+ 29307 29319
* 24236 29290
s 29321
+ 29309 29322
= 29323 1
+ 23122 585
* 29325 29298
s 29326
+ 25164 24236
* 29328 29290
s 29329
* 1 29290
s 29331
= 29330 29332
= 1 24327
= 24327 1
+ 373 168
* 29336 584
s 29337
+ 633 373
* 29339 591
s 29340
= 29341 1
+ 23121 585
s 29343
= 1 29328
+ 25164 1
+ 25163 1
s 29347
= 29346 29348
spec 11 23121 3636
spec 29349 585 29350
refl 29325
law 29352
subst 29345 29325 29344 29351 29353
= 29341 193
* 29339 1
+ 643 378
= 29356 29357
+ 635 5
* 29359 1
+ 18579 59
= 29360 29361
all 29362
spec 80 373 3636
spec 29363 168 29364
spec 29358 584 29365
refl 29338
law 29367
subst 29355 29337 29343 29366 29368
subst 29342 29344 29325 29354 29369
s 8711
= 24327 29371
s 1565
= 1 29339
addS 373 17
law 29375
refl 29336
law 29377
subst 29374 29336 29373 29376 29378
= 635 193
+ 633 112
= 1 29381
refl 1565
law 29383
subst 29382 1565 127 3636 29384
refl 633
law 29386
subst 29380 127 1565 29385 29387
subst 27005 29373 29336 29379 29388
refl 24298
law 29390
subst 29372 633 29336 29389 29391
subst 29335 29338 29325 29370 29392
subst 29334 24298 29325 29393 29391
refl 29327
law 29395
subst 29333 29325 24298 29394 29396
+ 29307 29318
s 29398
+ 29309 29321
s 29400
= 29401 193
= 1 29329
* 29328 1
* 25164 1
* 24236 1
+ 29405 29406
= 29404 29407
+ 29279 5
* 29409 1
* 29279 1
+ 29411 59
= 29410 29412
all 29413
spec 80 23122 3636
spec 29414 585 29415
spec 29408 29298 29416
refl 29326
law 29418
subst 29403 29326 29398 29417 29419
refl 29399
law 29421
subst 29402 29398 29326 29420 29422
addS 29307 29318
law 29424
subst 29324 29399 29327 29423 29425
subst 29324 29327 29303 29397 29426
+ 29309 193
= 29316 29428
= 1 29321
= 29321 1
* 168 3037
* 584 29297
* 29432 29433
* 591 29289
* 1 29435
= 29436 29314
* 373 9979
= 1 29438
= 29438 1
* 373 909
* 633 22886
= 29442 643
refl 29441
law 29444
subst 29443 909 584 3636 29445
+ 28989 2464
+ 5915 29447
+ 5 29448
= 1 29442
= 29442 1
+ 5 5915
* 6590 29452
* 6969 27429
= 29454 1
+ 29452 29447
+ 27429 1
+ 17 8695
= 29457 29458
spec 26770 5915 26771
spec 29459 29447 29460
* 51 29452
* 112 29452
+ 29462 29463
* 51 27429
* 127 27429
+ 29465 29466
= 29467 1
+ 29452 29463
+ 27429 29466
= 29470 29457
= 29466 1
+ 2464 28989
spec 14826 28989 14827
* 112 5915
+ 148 29475
* 127 8693
+ 146 29477
= 29478 1
+ 2464 29475
+ 14823 29477
= 29481 14824
= 29477 1
* 5 421
* 17 13549
= 29485 70
refl 29484
law 29487
subst 29486 421 8693 27766 29488
* 2464 17
* 14823 1
* 17 8747
= 29491 29492
spec 8705 112 8706
spec 29493 17 29494
* 148 17
* 146 112
= 29497 2401
refl 29496
law 29499
subst 29498 148 2464 10327 29500
= 1 29497
* 146 1
* 127 70
= 29503 29504
spec 20243 5 20244
spec 29505 17 29506
subst 29502 29496 29475 29507 29500
subst 29483 29496 29490 29501 29508
subst 29483 29490 29484 29495 29509
subst 29483 29484 28989 29489 29510
refl 29480
law 29512
subst 29482 29475 28989 29511 29513
+ 1 29477
= 29478 29515
refl 29476
law 29517
subst 29516 148 2464 10327 29518
subst 29479 29480 29473 29514 29519
* 127 25
+ 146 8747
= 29521 29522
* 274 8
+ 4421 9295
= 29524 29525
all 29526
spec 74 112 3636
spec 29527 5 29528
spec 29523 5915 29529
subst 29472 29476 29473 29520 29530
subst 29472 29473 29447 29474 29531
refl 29469
law 29533
subst 29471 29463 29447 29532 29534
+ 1 29466
= 29467 29536
= 29465 1
+ 240 8800
+ 5914 8803
= 29540 1
+ 5 8800
+ 17 8803
= 29543 25
refl 29542
law 29545
subst 29544 8800 5915 8857 29546
+ 1 8803
= 29540 29548
refl 29539
law 29550
subst 29549 240 5 5919 29551
subst 29541 29542 29452 29547 29552
spec 28160 5915 28161
subst 29538 29539 29452 29553 29554
refl 29464
law 29556
subst 29537 29462 29452 29555 29557
subst 29468 29469 29456 29535 29558
spec 10339 29452 10340
subst 29455 29464 29456 29559 29560
subst 29455 29456 29449 29461 29561
* 6590 909
* 6969 22886
= 29564 10337
= 22886 1
* 7585 5
* 6590 17
= 29568 1
+ 240 69
+ 5914 421
= 29571 1
+ 5 69
+ 17 421
= 29574 25
refl 29573
law 29576
subst 29575 69 5915 8715 29577
= 29571 29014
refl 29570
law 29580
subst 29579 240 5 5919 29581
subst 29572 29573 29452 29578 29582
= 28234 28237
spec 5926 17 5927
spec 29584 5 29585
subst 29569 29570 29452 29583 29586
= 22886 5892
refl 909
law 29589
subst 29588 168 7585 7626 29590
subst 29566 29567 29452 29587 29591
refl 29563
law 29593
subst 29565 909 29452 29592 29594
* 1 22886
= 29442 29596
subst 29597 373 6590 6613 29445
subst 29451 29563 29453 29595 29598
subst 29451 29453 29449 29562 29599
subst 29450 29441 29449 29600 29445
* 7585 10313
+ 17 14823
* 6590 29603
= 29604 1
+ 5915 28989
+ 10313 29606
+ 8693 29083
+ 29603 29608
= 29609 1
+ 2464 29606
+ 5 29611
+ 14823 29608
+ 17 29613
= 29614 25
= 29613 1
+ 5915 29473
+ 14823 29083
+ 8693 29618
= 29619 8695
refl 29617
law 29621
subst 29620 29473 29447 29474 29622
+ 14823 8695
+ 8693 14824
= 29624 29625
+ 869 8
+ 869 1
+ 5 29628
= 29627 29629
all 29630
spec 34 2464 3636
spec 29631 5915 29632
spec 29626 28989 29633
subst 29616 29617 29448 29623 29634
refl 29612
law 29636
subst 29615 29611 29448 29635 29637
+ 29603 1
+ 17 14824
= 29639 29640
spec 26770 2464 26771
spec 29641 29606 29642
subst 29610 29612 29449 29638 29643
* 51 10313
* 17 10313
+ 29645 29646
* 51 29603
* 112 29603
+ 29648 29649
= 29650 1
+ 10313 29646
+ 29603 29649
= 29653 29639
= 29649 1
+ 69 29119
* 112 14823
+ 421 29657
= 29658 1
+ 5915 29119
+ 8693 29657
= 29661 8695
= 29657 1
* 5915 112
spec 8701 112 8707
* 421 127
= 29666 10324
refl 29129
law 29668
subst 29667 69 5915 8715 29669
= 1 29666
spec 8722 112 8729
subst 29671 29129 29119 29672 29669
subst 29663 29129 29664 29670 29673
subst 29663 29664 28989 29665 29674
refl 29660
law 29676
subst 29662 29119 28989 29675 29677
+ 1 29657
= 29658 29679
refl 29656
law 29681
subst 29680 69 5915 8715 29682
subst 29659 29660 29606 29678 29683
spec 8745 2464 8752
subst 29655 29656 29606 29684 29685
refl 29652
law 29687
subst 29654 29646 29606 29686 29688
+ 1 29649
= 29650 29690
= 29648 1
+ 240 28798
* 51 14823
+ 5914 29694
= 29695 1
+ 5 28798
+ 17 29694
= 29698 25
spec 56 2464 3636
refl 29697
law 29701
subst 29699 28798 2464 29700 29702
+ 1 29694
= 29695 29704
refl 29693
law 29706
subst 29705 240 5 5919 29707
subst 29696 29697 10313 29703 29708
spec 28160 2464 28161
subst 29692 29693 10313 29709 29710
refl 29647
law 29712
subst 29691 29645 10313 29711 29713
subst 29651 29652 29607 29689 29714
spec 29584 10313 29585
subst 29605 29647 29607 29715 29716
subst 29605 29607 29449 29644 29717
* 7585 3037
* 6590 9979
= 29720 28234
refl 29719
law 29722
subst 29721 3037 10313 10347 29723
* 1 9979
= 29438 29725
refl 29432
law 29727
subst 29726 168 7585 7626 29728
subst 29440 29719 29602 29724 29729
subst 29440 29602 29449 29718 29730
subst 29440 29449 29441 29601 29731
subst 29440 29441 23121 29446 29732
subst 29439 29432 23121 29733 29728
* 25163 1
= 29735 29314
= 1 29435
= 29435 1
* 584 373
* 29739 23121
* 591 633
* 29741 25163
* 1 25163
= 29742 29743
spec 8815 373 8816
refl 29740
law 29746
subst 29744 29739 23121 29745 29747
= 1 29742
* 29741 1
* 591 643
= 29750 29751
spec 8844 373 8845
spec 29752 23121 29753
subst 29749 29740 29433 29754 29747
subst 29738 29740 29263 29748 29755
refl 29433
law 29757
subst 29737 29433 29263 29756 29758
refl 29264
law 29760
subst 29736 29263 29433 29759 29761
subst 29437 23121 29432 29734 29762
* 9979 1
* 24236 29764
* 29438 8814
= 29765 29766
* 24282 59
* 640 10619
= 29768 29769
all 29770
* 8222 59
* 1486 70
= 29772 29773
all 29774
all 29775
spec 427 168 3636
spec 29776 584 29777
spec 29771 3037 29778
spec 29767 29297 29779
subst 29431 29434 29264 29763 29780
refl 29318
law 29782
subst 29430 29318 29264 29781 29783
refl 29312
law 29785
subst 29429 29264 29318 29784 29786
subst 29317 29320 29303 29427 29787
+ 29309 1
= 29310 29789
refl 29308
law 29791
subst 29790 29262 29265 3636 29792
subst 29311 29312 29303 29788 29793
+ 29290 1
* 25164 29795
+ 29309 29405
= 29796 29797
* 29279 8
+ 29280 29411
= 29799 29800
all 29801
spec 74 23122 3636
spec 29802 29298 29803
spec 29798 1 29804
subst 29306 29308 29303 29794 29805
mp 29304 29305 29806
intro 29807
mp 29296 29300 29808
intro 29809
mp 29288 3636 29810
intro 29811
gen 29812
mp 29268 29277 29813
intro 29814
dne 29815
mp 29261 3636 29816
intro 29817
gen 29818
mp 29187 29252 29819
intro 29820
dne 29821
mp 29184 3636 29822
intro 29823
gen 29824
mp 450 3636 29825
intro 29826
dne 29827
intro 29828
intro 29829
intro 29830
intro 29831
gen 29832
gen 29833
gen 29834
gen 29835
mp 473 29174 29836
intro 29837
* 13549 69
= 29839 1
* 112 83
* 112 69
* 127 29842
= 29843 1
* 112 20463
* 146 148
= 1 29846
spec 29505 70 29506
refl 423
law 29849
subst 29847 423 29845 29848 29850
= 29843 8747
= 29842 1
* 17 148
= 1 29854
= 29854 1
= 29854 70
refl 20463
law 29858
subst 29857 70 5892 9255 29859
subst 29856 29117 28985 29138 29860
subst 29855 20463 28985 29861 29859
* 17 64
= 29475 1
* 1 69
= 29484 59
refl 29865
law 29867
subst 29866 69 5915 8715 29868
* 5892 5
spec 9248 5 9250
* 70 5
= 29496 5892
refl 29872
law 29874
subst 29873 70 5892 9255 29875
= 1 29496
spec 8704 5 9260
subst 29877 29872 29863 29878 29875
subst 29864 29872 29870 29876 29879
subst 29864 29870 29865 29871 29880
subst 29864 29865 28985 29869 29881
= 29842 328
refl 83
law 29884
subst 29883 59 64 20500 29885
subst 29853 29863 28985 29882 29886
subst 29853 28985 20463 29862 29887
refl 29841
law 29889
subst 29852 83 20463 29888 29890
subst 29844 29845 423 29851 29891
spec 28074 59 28075
subst 29840 29841 423 29892 29893
gen 29894
gen 29895
gen 29896
gen 29897
mp 428 29838 29898
intro 29899
spec 236 1 3636
mp 235 29901 3636
* 17 28650
s 29903
= 1513 29904
imp 29905 89
all 29906
imp 29907 89
s 59
* 6 29909
= 29910 414
spec 29906 29909 3636
s 64
* 193 29913
* 1 1
* 1 29915
s 29916
= 29914 29917
subst 12737 5 193 3636 12776
* 6 5
s 29920
* 23357 29921
= 29922 1
+ 29915 29916
+ 29915 29924
+ 29915 29925
+ 1 29926
+ 1 29927
+ 1 29928
+ 51 29929
+ 51 29930
* 193 193
* 193 29932
s 29933
* 6 6
* 6 29935
s 29936
= 1 29937
= 29937 1
+ 29930 51
+ 412 413
+ 412 29941
+ 412 29942
+ 5 29943
+ 5 29944
+ 5 29945
+ 51 29946
+ 29947 51
= 29948 1
+ 29929 51
+ 51 29950
+ 29946 51
+ 51 29952
= 29953 231
= 29952 1
+ 51 29928
+ 1 29956
spec 28190 29928 28192
+ 29928 51
+ 1 29959
+ 29945 51
+ 5 29961
= 29962 8
= 29961 1
+ 51 29927
+ 1 29965
spec 28190 29927 28192
+ 29927 51
+ 1 29968
+ 29944 51
+ 5 29970
= 29971 8
= 29970 1
+ 51 29926
+ 1 29974
spec 28190 29926 28192
+ 29926 51
+ 1 29977
+ 29943 51
+ 5 29979
= 29980 8
= 29979 1
+ 51 29925
+ 29915 29983
+ 412 231
+ 412 1
+ 51 29986
= 29985 29987
+ 28650 8
+ 28650 1
+ 5 29990
= 29989 29991
all 29992
spec 34 29915 3636
spec 29993 51 29994
spec 29988 29925 29995
+ 29925 51
+ 29915 29997
+ 29942 51
+ 412 29999
= 30000 29986
= 29999 1
+ 51 29924
+ 29915 30003
spec 29988 29924 29995
+ 29924 51
+ 29915 30006
+ 29941 51
+ 412 30008
= 30009 29986
= 30008 1
+ 51 29916
+ 29915 30012
spec 29988 29916 29995
+ 29916 51
+ 29915 30015
+ 413 51
+ 412 30017
= 30018 29986
+ 413 1
+ 1 413
= 30020 30021
spec 15 29916 3636
spec 30022 51 30023
refl 30016
law 30025
subst 30019 30015 30012 30024 30026
+ 29941 1
+ 412 30020
= 30028 30029
+ 28650 5
+ 30031 1
= 30032 29989
all 30033
spec 23 29915 3636
spec 30034 29916 30035
spec 30030 51 30036
subst 30011 30016 30013 30027 30037
subst 30011 30013 30003 30014 30038
refl 30007
law 30040
subst 30010 30006 30003 30039 30041
+ 29942 1
+ 412 30028
= 30043 30044
spec 30034 29924 30035
spec 30045 51 30046
subst 30002 30007 30004 30042 30047
subst 30002 30004 29983 30005 30048
refl 29998
law 30050
subst 30001 29997 29983 30049 30051
+ 29943 1
+ 412 30043
= 30053 30054
spec 30034 29925 30035
spec 30055 51 30056
subst 29982 29998 29984 30052 30057
subst 29982 29984 29974 29996 30058
refl 29978
law 30060
subst 29981 29977 29974 30059 30061
+ 29944 1
+ 5 30053
= 30063 30064
spec 22 29926 26811
spec 30065 51 30066
subst 29973 29978 29975 30062 30067
subst 29973 29975 29965 29976 30068
refl 29969
law 30070
subst 29972 29968 29965 30069 30071
+ 29945 1
+ 5 30063
= 30073 30074
spec 22 29927 26811
spec 30075 51 30076
subst 29964 29969 29966 30072 30077
subst 29964 29966 29956 29967 30078
refl 29960
law 30080
subst 29963 29959 29956 30079 30081
+ 29946 1
+ 5 30073
= 30083 30084
spec 22 29928 26811
spec 30085 51 30086
subst 29955 29960 29957 30082 30087
subst 29955 29957 29930 29958 30088
refl 29951
law 30090
subst 29954 29950 29930 30089 30091
+ 29947 1
+ 51 30083
= 30093 30094
spec 11788 29929 11789
spec 30095 51 30096
subst 29949 29951 29931 30092 30097
s 29930
= 1 29948
+ 29930 0
s 30101
+ 29947 0
s 30103
= 30104 193
add0 29930
law 30106
refl 30102
law 30108
subst 30105 30101 29930 30107 30109
addS 29930 0
law 30111
subst 29949 30102 30099 30110 30112
refl 29940
law 30114
subst 30100 29940 30099 30113 30115
= 29937 193
= 29936 1
+ 1 29915
+ 1 30119
+ 51 30120
* 231 30121
+ 5 412
+ 5 30123
+ 51 30124
* 5906 30125
= 30126 1
+ 1 29925
+ 30121 30128
+ 5 29942
+ 30125 30130
= 30131 1
+ 30120 30128
+ 51 30133
+ 30124 30130
+ 51 30135
= 30136 231
= 30135 1
+ 30119 30128
+ 1 30139
+ 30123 30130
+ 5 30141
= 30142 8
= 30141 1
+ 29915 30128
+ 1 30145
+ 412 30130
+ 5 30147
= 30148 8
+ 412 8
+ 5 29986
= 30150 30151
spec 29993 1 29994
spec 30152 29925 30153
refl 30146
law 30155
subst 30149 30145 29927 30154 30156
+ 30123 1
= 30158 30151
spec 22 29915 26811
spec 30159 30128 30160
subst 30144 30146 29928 30157 30161
refl 30140
law 30163
subst 30143 30139 29928 30162 30164
+ 30124 1
+ 5 30158
= 30166 30167
spec 22 30119 26811
spec 30168 30128 30169
subst 30138 30140 29929 30165 30170
refl 30134
law 30172
subst 30137 30133 29929 30171 30173
+ 30125 1
+ 51 30166
= 30175 30176
spec 11788 30120 11789
spec 30177 30128 30178
subst 30132 30134 29930 30174 30179
* 51 30121
* 1 30121
+ 30181 30182
* 51 30125
* 5 30125
+ 30184 30185
= 30186 1
+ 30121 30182
+ 30125 30185
= 30189 30175
= 30185 1
* 1 30120
+ 52 30192
* 5 30124
+ 8762 30194
= 30195 1
+ 1 30192
+ 5 30194
= 30198 8
= 30194 1
* 1 30119
+ 29915 30201
* 5 30123
+ 412 30203
= 30204 29986
* 5 8
+ 412 59
= 30206 30207
spec 73 1 9207
spec 30208 29915 30209
refl 30202
law 30211
subst 30205 30201 29924 30210 30212
spec 30208 30119 30209
subst 30200 30202 29925 30213 30214
refl 30197
law 30216
subst 30199 30192 29925 30215 30217
+ 1 30194
= 30195 30219
refl 30193
law 30221
subst 30220 52 1 9200 30222
subst 30196 30197 30128 30218 30223
spec 9206 30120 9208
subst 30191 30193 30128 30224 30225
refl 30188
law 30227
subst 30190 30182 30128 30226 30228
+ 1 30185
= 30186 30230
= 30184 1
* 51 30120
+ 14129 30233
* 51 30124
+ 14129 30235
= 30236 1
+ 51 30233
+ 51 30235
= 30239 231
= 30235 1
* 51 30119
+ 55 30242
* 51 30123
+ 240 30244
= 30245 1
+ 1 30242
+ 5 30244
= 30248 8
= 30244 1
* 51 29915
+ 55 30251
* 51 412
+ 240 30253
= 30254 1
+ 1 30251
+ 5 30253
= 30257 8
spec 56 29915 3636
refl 30256
law 30260
subst 30258 30251 29915 30259 30261
+ 1 30253
= 30254 30263
refl 30252
law 30265
subst 30264 55 1 20899 30266
subst 30255 30256 30119 30262 30267
spec 20400 1 20401
spec 20399 29915 30269
subst 30250 30252 30119 30268 30270
refl 30247
law 30272
subst 30249 30242 30119 30271 30273
+ 1 30244
= 30245 30275
refl 30243
law 30277
subst 30276 55 1 20899 30278
subst 30246 30247 30120 30274 30279
spec 20399 30119 30269
subst 30241 30243 30120 30280 30281
refl 30238
law 30283
subst 30240 30233 30120 30282 30284
+ 1 30235
= 30236 30286
refl 30234
law 30288
subst 30287 14129 51 14130 30289
subst 30237 30238 30121 30285 30290
spec 28816 30120 28817
subst 30232 30234 30121 30291 30292
refl 30183
law 30294
subst 30231 30181 30121 30293 30295
subst 30187 30188 30129 30229 30296
spec 5925 30121 5928
subst 30127 30183 30129 30297 30298
subst 30127 30129 29930 30180 30299
* 231 29932
* 5906 29935
= 30302 5923
= 29935 1
* 231 231
* 5906 5906
= 30306 1
+ 231 30119
spec 11787 30119 29239
* 1 231
+ 28814 30310
* 51 5906
* 5 5906
+ 30312 30313
= 30314 1
+ 231 30310
+ 5906 30313
= 30317 11785
= 30313 1
+ 52 29915
+ 8762 412
+ 1 412
= 30321 30322
refl 30320
law 30324
subst 30323 52 1 9200 30325
spec 9206 1 9208
subst 30319 30320 30119 30326 30327
refl 30316
law 30329
subst 30318 30310 30119 30328 30330
+ 1 30313
= 30314 30332
= 30312 1
+ 14129 240
= 30335 1
+ 51 55
+ 51 240
= 30338 231
refl 30337
law 30340
subst 30339 55 1 20899 30341
+ 1 240
= 30335 30343
refl 28815
law 30345
subst 30344 14129 51 14130 30346
subst 30336 30337 231 30342 30347
spec 28816 1 28817
subst 30334 28815 231 30348 30349
refl 30311
law 30351
subst 30333 28814 231 30350 30352
subst 30315 30316 30308 30331 30353
spec 5925 231 5928
subst 30307 30311 30308 30354 30355
subst 30307 30308 30121 30309 30356
* 231 193
* 5906 6
= 30359 5923
refl 30358
law 30361
subst 30360 193 231 5960 30362
* 1 6
= 29935 30364
refl 29932
law 30366
subst 30365 193 231 5960 30367
subst 30304 30358 30305 30363 30368
subst 30304 30305 30121 30357 30369
refl 30301
law 30371
subst 30303 29932 30121 30370 30372
* 1 29935
= 29936 30374
refl 29933
law 30376
subst 30375 193 231 5960 30377
subst 30118 30301 30122 30373 30378
subst 30118 30122 29930 30300 30379
refl 29934
law 30381
subst 30117 29933 29930 30380 30382
subst 29939 30099 29940 30116 30383
subst 29939 29940 29931 30098 30384
subst 29938 29934 29931 30385 30382
+ 51 231
+ 51 30119
* 30387 30388
+ 51 5906
+ 51 30123
* 30390 30391
= 30392 1
+ 1 30128
+ 51 30394
+ 30388 30395
+ 5 30130
+ 51 30397
+ 30391 30398
= 30399 1
+ 30119 30395
+ 51 30401
+ 30123 30398
+ 51 30403
= 30404 231
= 30403 1
+ 29915 30395
+ 1 30407
+ 412 30398
+ 5 30409
= 30410 8
= 30409 1
+ 29915 30394
+ 51 30413
+ 412 30397
+ 51 30415
= 30416 231
= 30415 1
spec 30152 30128 30153
subst 30418 30146 29928 30157 30419
refl 30414
law 30421
subst 30417 30413 29928 30420 30422
spec 29988 30394 29995
subst 30412 30414 29956 30423 30424
refl 30408
law 30426
subst 30411 30407 29956 30425 30427
spec 30159 30395 30160
subst 30406 30408 29957 30428 30429
subst 30406 29957 29930 29958 30430
refl 30402
law 30432
subst 30405 30401 29930 30431 30433
+ 30391 1
+ 51 30158
= 30435 30436
spec 11788 30119 11789
spec 30437 30395 30438
subst 30400 30402 29931 30434 30439
* 51 30388
* 231 30388
+ 30441 30442
* 51 30391
* 5906 30391
+ 30444 30445
= 30446 1
+ 30388 30442
+ 30391 30445
= 30449 30435
= 30445 1
+ 1 29924
+ 30388 30452
+ 5 29941
+ 30391 30454
= 30455 1
+ 30119 30452
+ 51 30457
+ 30123 30454
+ 51 30459
= 30460 231
= 30459 1
+ 29915 30452
+ 1 30463
+ 412 30454
+ 5 30465
= 30466 8
spec 30152 29924 30153
refl 30464
law 30469
subst 30467 30463 30128 30468 30470
spec 30159 30452 30160
subst 30462 30464 30394 30471 30472
refl 30458
law 30474
subst 30461 30457 30394 30473 30475
spec 30437 30452 30438
subst 30456 30458 30395 30476 30477
* 1 30388
+ 30441 30479
* 5 30391
+ 30444 30481
= 30482 1
+ 30388 30479
+ 30391 30481
= 30485 30435
= 30481 1
+ 52 30201
+ 8762 30203
= 30489 1
+ 1 30201
+ 5 30203
= 30492 8
refl 30491
law 30494
subst 30493 30201 29924 30210 30495
+ 1 30203
= 30489 30497
refl 30488
law 30499
subst 30498 52 1 9200 30500
subst 30490 30491 30452 30496 30501
spec 9206 30119 9208
subst 30487 30488 30452 30502 30503
refl 30484
law 30505
subst 30486 30479 30452 30504 30506
+ 1 30481
= 30482 30508
= 30444 1
+ 14129 30242
+ 14129 30244
= 30512 1
+ 51 30242
+ 51 30244
= 30515 231
refl 30514
law 30517
subst 30516 30242 30119 30271 30518
= 30512 30275
refl 30511
law 30521
subst 30520 14129 51 14130 30522
subst 30513 30514 30388 30519 30523
spec 28816 30119 28817
subst 30510 30511 30388 30524 30525
refl 30480
law 30527
subst 30509 30441 30388 30526 30528
subst 30483 30484 30453 30507 30529
spec 5925 30388 5928
subst 30451 30480 30453 30530 30531
subst 30451 30453 30395 30478 30532
refl 30448
law 30534
subst 30450 30442 30395 30533 30535
+ 1 30445
= 30446 30537
refl 30443
law 30539
subst 30538 30441 30388 30526 30540
subst 30447 30448 30396 30536 30541
* 30390 1
+ 55 5923
= 30543 30544
spec 5926 231 5927
spec 30545 30388 30546
subst 30393 30443 30396 30542 30547
subst 30393 30396 29931 30440 30548
* 193 1
s 30550
* 30387 30551
* 30390 29921
= 30553 30543
= 29921 1
+ 30119 51
+ 30123 51
= 30557 1
+ 51 29915
+ 1 30559
spec 28190 29915 28192
+ 29915 51
+ 1 30562
+ 412 51
+ 5 30564
= 30565 8
= 29986 30322
spec 15 29915 3636
spec 30567 51 30568
refl 30563
law 30570
subst 30566 30562 30559 30569 30571
spec 30159 51 30160
subst 30558 30563 30560 30572 30573
subst 30558 30560 30388 30561 30574
s 30119
= 1 30557
+ 30119 0
s 30578
+ 30123 0
s 30580
= 30581 193
add0 30119
law 30583
refl 30579
law 30585
subst 30582 30578 30119 30584 30586
addS 30119 0
law 30588
subst 30558 30579 30576 30587 30589
refl 30556
law 30591
subst 30577 30556 30576 30590 30592
= 29921 193
= 29920 1
* 231 1
* 5906 5
= 30597 1
+ 55 29915
+ 240 412
= 30600 30322
refl 30599
law 30602
subst 30601 55 1 20899 30603
spec 5925 1 5928
subst 30598 30599 30119 30604 30605
= 29920 64
refl 30550
law 30608
subst 30607 193 231 5960 30609
subst 30595 30596 30119 30606 30610
refl 30551
law 30612
subst 30594 30550 30119 30611 30613
subst 30555 30576 30556 30593 30614
subst 30555 30556 30388 30575 30615
refl 30552
law 30617
subst 30554 30551 30388 30616 30618
* 1 29921
= 29922 30620
s 193
= 23357 1
+ 231 51
+ 5906 51
= 30625 1
+ 51 5888
+ 51 5893
= 30628 231
refl 30627
law 30630
subst 30629 5888 231 5934 30631
spec 11787 51 29239
subst 30626 30627 30387 30632 30633
s 231
= 1 30625
+ 231 0
s 30637
+ 5906 0
s 30639
= 30640 193
add0 231
law 30642
refl 30638
law 30644
subst 30641 30637 231 30643 30645
addS 231 0
law 30647
subst 30626 30638 30635 30646 30648
refl 30624
law 30650
subst 30636 30624 30635 30649 30651
= 23357 193
refl 30622
law 30654
subst 30653 193 231 5960 30655
subst 30623 30635 30624 30652 30656
subst 30623 30624 30387 30634 30657
* 30622 30551
refl 30659
law 30660
subst 30621 30622 30387 30658 30661
subst 29923 30552 30389 30619 30662
subst 29923 30389 29931 30549 30663
subst 29923 29931 29934 30386 30664
subst 29918 193 5 29919 30665
mp 29911 29912 30666
intro 30667
mp 29908 3636 30668
intro 30669
gen 30670
mp 196 29902 30671
intro 30672
dne 30673
intro 30674
gen 30675
mp 420 29900 30676
intro 30677
imp 400 89
all 30679
= 25546 17
imp 30681 89
all 30682
imp 30683 89
imp 30684 89
imp 688 30685
imp 30686 89
imp 30687 89
all 30688
imp 30689 89
spec 390 5961 3636
spec 30690 17 30691
imp 696 89
all 30693
imp 30694 89
spec 30693 1 3636
imp 25553 696
* 453 1
+ 30698 5
= 30699 584
imp 30700 89
all 30701
imp 30702 89
imp 30703 89
imp 22851 30704
imp 30705 89
imp 30706 22860
all 30707
= 393 591
imp 30709 89
all 30710
imp 30711 89
imp 30712 89
imp 264 30713
imp 30714 89
= 591 266
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
imp 264 30720
imp 30721 89
imp 30715 30722
all 30723
all 30724
spec 404 112 3636
spec 30725 17 30726
spec 30708 5 30727
spec 30697 1 30728
mp 400 30729 3636
mp 273 30696 30730
intro 30731
mp 30695 3636 30732
intro 30733
gen 30734
mp 30680 30692 30735
intro 30736
dne 30737
gen 30738
gen 30739
gen 30740
mp 411 30678 30741
intro 30742
mp 399 3636 25692
intro 30744
dne 30745
mp 264 3636 30746
mp 397 3636 3636
intro 30748
intro 30749
mp 399 3636 30750
intro 30751
dne 30752
spec 536 1 3636
= 1 25705
subst 30755 393 127 3636 25713
subst 8221 393 266 25714 30756
mp 267 30754 30757
intro 30758
mp 538 3636 30759
intro 30760
gen 30761
mp 396 30753 30762
intro 30763
dne 30764
mp 270 30747 30765
intro 30766
intro 30767
gen 30768
gen 30769
gen 30770
gen 30771
mp 405 30743 30772
intro 30773
= 379 168
imp 30775 89
all 30776
imp 30777 89
imp 30778 89
imp 377 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 389 30784
all 30785
= 7 168
imp 30787 89
all 30788
imp 30789 89
+ 1513 5
= 30791 0
imp 30792 89
all 30793
imp 30794 89
imp 30795 89
imp 30790 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
ind 389
+ 58 0
= 30803 0
imp 30804 89
all 30805
imp 30806 89
imp 30807 89
imp 314 30808
imp 30809 89
spec 30799 0 3636
mp 314 3636 29189
* 193 0
+ 30813 0
= 30814 0
spec 30805 0 3636
* 6 0
+ 30817 0
= 30818 1
mul0 193
law 30820
add0 30813
law 30822
subst 30819 30813 0 30821 30823
mp 30815 30816 30824
intro 30825
mp 30807 30812 30826
intro 30827
mp 30810 30811 30828
intro 30829
mp 30801 30802 30830
+ 643 5
= 30832 373
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
imp 3696 30837
imp 30838 89
imp 30839 89
all 30840
imp 30841 89
mp 383 3636 3636
intro 30843
intro 30844
mp 385 3636 30845
intro 30846
dne 30847
+ 18579 5
= 30849 633
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
imp 3899 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
= 6 373
imp 30860 89
= 17010 633
imp 30862 89
all 30863
imp 30864 89
+ 643 168
= 30866 373
imp 30867 89
all 30868
imp 30869 89
imp 30870 89
imp 30865 30871
imp 30872 89
spec 30857 6 3636
imp 29218 89
imp 30875 17070
imp 15609 30876
spec 210 6 3636
spec 30877 373 30878
mp 24929 30879 3636
mp 30861 30880 3636
mp 30865 3636 30881
+ 378 6
= 30883 168
spec 30868 1 3636
+ 640 168
= 30886 1
s 379
s 25735
= 30889 193
refl 30888
law 30891
subst 30890 379 17 3636 30892
addS 378 5
law 30894
subst 30887 30888 168 30893 30895
mp 30884 30885 30896
intro 30897
mp 30870 30882 30898
intro 30899
mp 30873 30874 30900
intro 30901
mp 30859 3636 30902
intro 30903
+ 643 0
= 30905 373
imp 30906 89
all 30907
imp 30908 89
imp 30909 89
imp 18446 30910
imp 30911 89
spec 30857 0 3636
spec 314 112 3636
mp 18446 3636 30914
* 373 193
+ 30916 0
= 30917 168
spec 30907 193 3636
+ 26137 0
= 30920 1
+ 378 373
= 25983 1
+ 64 1
+ 64 168
= 30924 30925
= 1 168
refl 6
law 30928
subst 30927 6 373 3636 30929
subst 10306 373 6 30930 4638
+ 58 6
refl 30932
law 30933
subst 30926 6 373 30931 30934
subst 30923 30883 168 30896 30935
mulS 373 1
law 30937
add0 30916
law 30939
subst 30921 30916 30922 30938 30940
subst 30921 30922 168 30936 30941
mp 30918 30919 30942
intro 30943
mp 30909 30915 30944
intro 30945
mp 30912 30913 30946
intro 30947
mp 30859 3636 30948
intro 30949
mp 30861 30904 30950
intro 30951
dne 30952
mp 30859 3636 30953
intro 30954
gen 30955
mp 382 30848 30956
intro 30957
dne 30958
intro 30959
mp 385 3636 25874
intro 30961
dne 30962
mp 377 30960 30963
mp 30842 3636 30964
intro 30965
gen 30966
mp 388 3636 30967
intro 30968
dne 30969
intro 30970
gen 30971
mp 30786 30831 30972
gen 30973
mp 391 30774 30974
intro 30975
imp 17075 358
imp 235 30977
all 30978
imp 30979 362
imp 30980 89
imp 30981 89
imp 235 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
imp 370 30987
all 30988
imp 16339 358
imp 235 30990
all 30991
imp 30992 200
imp 30993 89
imp 30994 89
imp 235 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
ind 370
= 59 168
imp 31002 89
all 31003
imp 31004 89
imp 16339 31005
imp 235 31006
all 31007
imp 102 89
imp 31008 31009
imp 31010 89
imp 31011 89
imp 314 31012
imp 31013 89
spec 30998 193 3636
= 231 0
imp 31016 89
all 31017
imp 31018 89
spec 181 0 3636
spec 3654 1 3655
spec 3653 0 31021
mp 235 31022 3636
mp 16339 31023 3636
mp 31019 31020 31024
intro 31025
dne 31026
intro 31027
intro 31028
gen 31029
mp 31008 3636 31030
mp 102 31031 25528
intro 31032
mp 31011 30812 31033
intro 31034
mp 31014 31015 31035
intro 31036
mp 31000 31001 31037
= 8 633
imp 31039 89
all 31040
imp 31041 89
imp 31042 358
imp 235 31043
all 31044
imp 707 89
imp 31045 31046
imp 31047 89
imp 31048 89
imp 235 31049
imp 31050 89
imp 31051 89
all 31052
imp 31053 89
* 5 168
= 231 31055
imp 31056 89
all 31057
imp 31058 89
* 17 373
= 59 31060
imp 31061 89
all 31062
imp 31063 89
imp 17075 31064
imp 235 31065
all 31066
= 113 31055
imp 31068 89
all 31069
imp 31070 89
imp 31071 89
imp 31067 31072
imp 31073 89
imp 31074 89
imp 31059 31075
imp 31076 89
spec 31052 30364 3636
= 231 168
imp 31079 89
all 31080
imp 31081 89
spec 325 6 14613
mp 235 31083 3636
spec 314 5 3636
mp 31082 31084 31085
mp 31059 3636 31086
imp 30927 89
= 70 112
imp 31089 89
all 31090
imp 31091 89
= 70 148
imp 31093 89
all 31094
imp 31095 89
imp 31092 31096
spec 339 1 3636
spec 338 5 31098
spec 31097 168 31099
imp 436 488
imp 235 31101
spec 31102 1 3636
mp 235 31103 3636
spec 341 17 28533
spec 209 168 26224
mp 17075 31106 3636
mp 31088 31107 3636
mp 377 31105 31108
mp 354 31104 31109
mp 358 31100 31110
mp 31064 3636 31111
intro 31112
= 64 31055
spec 31062 5 3636
= 5892 31060
subst 5675 1 168 3636 5712
= 378 10055
spec 66 168 3636
spec 31118 5 31119
subst 31116 168 1 31117 31120
mp 31114 31115 31121
intro 31122
mp 31064 3636 31123
intro 31124
mp 31088 31113 31125
intro 31126
dne 31127
intro 31128
intro 31129
gen 31130
mp 31067 3636 31131
= 8 31055
imp 31133 89
all 31134
imp 31135 89
spec 24726 1 24727
spec 26366 30364 31137
mp 121 31138 3636
spec 349 1 3636
spec 348 6 31140
mp 31082 31141 31085
mp 31136 31139 31142
mp 31071 31132 31143
intro 31144
mp 31074 31087 31145
intro 31146
mp 31077 31078 31147
intro 31148
intro 31149
mp 121 3636 3636
intro 31151
intro 31152
mp 363 3636 31153
intro 31154
dne 31155
mp 121 31150 31156
intro 31157
mp 361 3636 3636
intro 31159
intro 31160
mp 363 3636 31161
intro 31162
dne 31163
mp 361 31158 31164
intro 31165
mp 364 3636 3636
intro 31167
intro 31168
mp 366 3636 31169
intro 31170
dne 31171
mp 364 31166 31172
intro 31173
mp 366 3636 24894
intro 31175
dne 31176
mp 235 31174 31177
intro 31178
mp 367 31179 3636
mp 31054 3636 31180
intro 31181
gen 31182
mp 369 3636 31183
intro 31184
dne 31185
intro 31186
gen 31187
mp 30989 31038 31188
gen 31189
mp 372 30976 31190
intro 31191
+ 8764 1
= 31193 69
imp 31194 89
all 31195
imp 31196 89
= 25 8764
imp 31198 89
all 31199
imp 31200 89
= 113 27611
imp 31202 89
all 31203
imp 31204 89
+ 27611 1
= 31206 5
imp 31207 89
all 31208
imp 31209 89
imp 31210 121
imp 31205 31211
spec 26367 8762 26368
spec 31212 59 31213
= 5 8762
spec 5672 8762 5673
= 1 8764
refl 8762
law 31218
subst 31217 8762 5 8768 31219
mp 31215 31216 31220
mp 31201 31214 31221
= 31206 148
imp 31223 89
all 31224
imp 31225 89
imp 235 31226
imp 17531 31227
= 147 8723
imp 31229 89
all 31230
imp 31231 89
imp 108 31232
imp 17587 31233
all 31234
+ 9336 1
= 31236 148
imp 31237 89
all 31238
imp 31239 89
imp 108 31240
imp 2910 31241
all 31242
all 31243
spec 157 5 3636
spec 31244 5 31245
spec 31235 51 31246
spec 31228 1 31247
mp 17876 31248 24923
mp 235 31249 3636
mp 31197 31222 31250
intro 31251
gen 31252
gen 31253
mp 350 31192 31254
intro 31255
+ 3163 1
= 31257 5893
imp 31258 89
all 31259
imp 31260 89
= 19296 18
imp 31262 89
all 31263
imp 31264 89
imp 31265 12887
all 31266
spec 166 5 3636
spec 31267 1 31268
spec 164 51 31269
= 169 5893
imp 31271 89
all 31272
imp 31273 89
= 31257 168
imp 31275 89
all 31276
imp 31277 89
= 3055 373
imp 31279 89
all 31280
imp 31281 89
= 3055 5
imp 31283 89
all 31284
imp 31285 89
imp 15609 31286
imp 31282 31287
= 10275 17
imp 31289 89
all 31290
imp 31291 89
imp 108 10279
imp 31292 31293
all 31294
spec 125 5893 3636
spec 31295 6 31296
spec 31288 5888 31297
= 5893 6
imp 29221 31286
spec 110 5893 3636
spec 31300 6 31301
subst 30927 6 5906 29232 30929
subst 29221 5906 6 31303 29219
mp 31299 31302 31304
mp 31278 31298 31305
= 7 5893
imp 31307 89
all 31308
imp 31309 89
= 737 168
imp 31311 89
all 31312
imp 31313 89
imp 186 15609
imp 31314 31315
spec 15618 193 15619
spec 31316 5888 31317
mp 173 31318 3636
= 193 5888
imp 5941 186
spec 110 193 3636
spec 31321 5888 31322
mp 31320 31323 6507
mp 31310 31319 31324
mp 31274 31306 31325
mp 31261 31270 31326
intro 31327
gen 31328
gen 31329
mp 343 31256 31330
intro 31331
= 8747 421
imp 31333 89
all 31334
imp 31335 89
* 112 64
= 31337 69
spec 31334 64 3636
* 127 5915
= 31340 1
* 328 5
* 8723 17
= 31343 5892
refl 31342
law 31345
subst 31344 328 17 3636 31346
= 1 31343
spec 20243 1 20244
spec 8726 5 31349
subst 31348 31342 31337 31350 31346
subst 31341 31342 69 31347 31351
mp 31338 31339 31352
intro 31353
mp 31336 3636 31354
intro 31355
gen 31356
mp 331 3636 31357
intro 31358
dne 31359
intro 31360
gen 31361
gen 31362
gen 31363
mp 340 31332 31364
intro 31365
+ 14129 1
= 31367 69
imp 31368 89
all 31369
imp 31370 89
= 231 14129
imp 31372 89
all 31373
imp 31374 89
= 31367 5
imp 31376 89
all 31377
imp 31378 89
imp 31379 235
imp 31375 31380
spec 3654 14129 3655
spec 31381 59 31382
= 51 14129
= 51 1
imp 31385 235
spec 110 51 3636
spec 31386 14129 31387
= 1 14129
refl 14129
law 31390
subst 31389 14129 51 14130 31391
mp 31384 31388 31392
mp 31375 31383 31393
= 31367 148
imp 31395 89
all 31396
imp 31397 89
imp 235 31398
imp 565 31399
= 26414 8723
imp 31401 89
all 31402
imp 31403 89
imp 108 31404
imp 432 31405
all 31406
spec 26429 5 26430
spec 31407 51 31408
spec 31400 1 31409
mp 319 31410 3636
mp 235 31411 3636
mp 31371 31394 31412
intro 31413
intro 31414
gen 31415
gen 31416
mp 327 31366 31417
intro 31418
imp 97 314
spec 175 0 3636
spec 31420 1 31421
mp 97 31422 16369
gen 31423
mp 315 31419 31424
intro 31425
s 19764
+ 31427 1
= 31428 280
imp 31429 89
all 31430
imp 31431 89
+ 285 19764
= 51 31433
imp 31434 89
all 31435
imp 31436 89
imp 31437 89
imp 31432 31438
imp 31439 89
imp 23678 31440
imp 258 31441
all 31442
all 31443
imp 31444 23690
imp 31445 89
imp 31446 89
imp 23671 31447
imp 31448 89
imp 31449 89
all 31450
imp 31451 89
spec 307 51 3636
+ 14835 1
= 31454 23730
imp 31455 89
all 31456
imp 31457 89
+ 23735 2464
= 51 31459
imp 31460 89
all 31461
imp 31462 89
imp 31463 89
imp 31458 31464
imp 31465 89
imp 23728 31466
imp 258 31467
all 31468
all 31469
imp 31470 23748
imp 31471 89
imp 31472 89
imp 23713 31473
imp 31474 89
spec 31450 51 3636
mp 31470 3636 23834
mp 23713 31477 23819
intro 31478
mp 31472 23820 31479
intro 31480
mp 31475 31476 31481
intro 31482
mp 31452 31453 31483
intro 31484
gen 31485
mp 310 31426 31486
intro 31487
spec 10403 1 10404
mp 235 31489 3636
mp 10401 31490 16405
intro 31491
mp 192 16417 31492
intro 31493
gen 31494
mp 237 31488 31495
intro 31496
imp 117 89
= 221 220
* 112 193
= 220 31500
imp 31501 17114
imp 1880 31502
= 31500 221
imp 31504 14072
imp 12887 31505
all 31506
spec 226 5 3636
spec 31507 17 31508
spec 31503 1 31509
imp 31046 436
spec 206 17 3636
spec 31511 5 31512
mp 31498 31513 3636
mp 447 31510 31514
* 112 6
= 1 31516
refl 220
law 31518
subst 31517 220 221 3636 31519
mp 31499 31515 31520
subst 12737 5 17 31521 12776
mp 37 3636 31522
intro 31523
= 31500 220
imp 31525 15341
imp 132 31526
* 127 193
= 31528 221
= 127 5
imp 31529 31530
imp 7999 31531
all 31532
spec 226 17 3636
spec 31533 5 31534
spec 31527 1 31535
mp 117 31536 3636
mp 222 31537 3636
mp 37 3636 31538
intro 31539
mp 31498 31524 31540
intro 31541
dne 31542
intro 31543
gen 31544
gen 31545
gen 31546
mp 230 31497 31547
intro 31548
= 30364 0
= 127 128
= 1 2958
refl 6600
law 31553
subst 31552 6600 112 6605 31554
subst 31551 0 1 16405 31555
subst 4432 113 17 3636 31556
intro 31557
= 30924 0
= 20490 0
imp 31560 191
spec 218 64 3636
spec 31561 1 31562
+ 5915 5
= 31564 1
= 1 31055
mulS 1 5
law 31567
refl 30364
law 31569
subst 31566 30364 30924 31568 31570
subst 31565 30364 0 3636 31571
mp 31559 31563 31572
mp 191 31558 31573
intro 31574
+ 31516 30364
+ 31516 0
= 31576 31577
+ 1 31055
= 31579 5944
= 31055 0
imp 31580 31581
+ 1 31060
= 31583 13
= 31060 5
imp 31584 31585
all 31586
spec 46 30364 3636
spec 31587 0 31588
spec 31582 31516 31589
* 127 168
+ 31591 31055
= 31592 1
* 113 6
* 9322 168
= 31595 1
* 17 6
* 112 168
= 31598 1
+ 31591 0
= 1 31600
add0 31516
law 31602
refl 31577
law 31604
subst 31601 31577 31516 31603 31605
= 1 31591
refl 31516
law 31608
subst 31607 31516 31597 3636 31609
subst 31599 31516 31577 31606 31610
= 31595 3038
refl 31594
law 31613
subst 31612 113 17 3636 31614
subst 31596 31597 31577 31611 31615
+ 2464 112
+ 64 31617
+ 1 31618
= 1 31595
* 7606 5906
+ 5 127
* 31622 7585
= 31623 1
+ 1 64
+ 31625 31617
+ 29452 1
+ 5 20490
= 31627 31628
spec 22 64 26811
spec 31629 31617 31630
* 1 5906
* 112 5906
+ 31632 31633
* 5 7585
* 127 7585
+ 31635 31636
= 31637 1
+ 31625 31633
+ 29452 31636
= 31640 31627
= 31636 1
+ 112 2464
spec 6593 2464 6594
+ 27611 148
* 127 51
+ 31646 146
= 31647 1
+ 112 148
+ 127 146
= 31650 128
refl 31649
law 31652
subst 31651 148 2464 10327 31653
= 31647 10331
spec 53 112 3636
refl 31645
law 31657
subst 31655 27611 112 31656 31658
subst 31648 31649 31643 31654 31659
* 127 231
+ 31646 8747
= 31661 31662
spec 29527 51 29528
spec 31663 5 31664
subst 31642 31645 31643 31660 31665
subst 31642 31643 31617 31644 31666
refl 31639
law 31668
subst 31641 31633 31617 31667 31669
+ 1 31636
= 31637 31671
= 31635 1
+ 52 64
+ 8762 5915
= 31675 5917
refl 31674
law 31677
subst 31676 52 1 9200 31678
spec 9206 5 9208
subst 31673 31674 31625 31679 31680
refl 31634
law 31682
subst 31672 31632 31625 31681 31683
subst 31638 31639 31626 31670 31684
* 31622 1
+ 59 8747
= 31686 31687
spec 79 112 26924
spec 31688 5906 31689
subst 31624 31634 31626 31685 31690
subst 31624 31626 31619 31631 31691
* 7606 6
* 31622 168
= 31694 31686
refl 31693
law 31696
subst 31695 6 5906 29232 31697
spec 6593 1 6594
subst 31612 113 7606 31699 31614
subst 31596 31693 31621 31698 31700
subst 31596 31621 31619 31692 31701
subst 31620 31594 31619 31702 31614
+ 31617 31625
+ 14823 127
+ 31705 29452
= 31706 1
+ 64 112
+ 1 31708
+ 2464 31709
+ 5915 127
+ 5 31711
+ 14823 31712
= 31713 1
+ 2464 31708
+ 1 31715
+ 14823 31711
+ 5 31717
= 31718 8
+ 14823 20490
+ 5915 14824
= 31720 31721
spec 29631 64 29632
spec 31722 112 31723
refl 31716
law 31725
subst 31719 31715 31618 31724 31726
spec 29631 1 29632
spec 28683 31708 31728
subst 31714 31716 31619 31727 31729
+ 112 31625
+ 2464 31731
+ 127 29452
+ 14823 31733
= 31734 14824
= 31733 1
+ 112 64
+ 1 31737
+ 127 5915
+ 5 31739
= 31740 8
spec 6593 64 6594
refl 31738
law 31743
subst 31741 31737 31708 31742 31744
spec 27236 64 27237
subst 31736 31738 31709 31745 31746
refl 31732
law 31748
subst 31735 31731 31709 31747 31749
+ 31705 1
+ 14823 128
= 31751 31752
+ 869 5
+ 31754 1
= 31755 29627
all 31756
spec 23 2464 3636
spec 31757 112 31758
spec 31753 31625 31759
subst 31707 31732 31710 31750 31760
subst 31707 31710 31619 31730 31761
+ 31617 30364
+ 31705 31055
= 31764 31751
= 31055 1
= 31055 59
subst 31767 6 5906 29232 31570
subst 31766 31632 31625 31681 31768
refl 31763
law 31770
subst 31765 30364 31625 31769 31771
= 31592 31579
= 31591 1
= 31591 8747
subst 31775 6 5906 29232 31609
subst 31774 31633 31617 31667 31776
refl 31576
law 31778
subst 31773 31516 31617 31777 31779
subst 31593 31763 31704 31772 31780
subst 31593 31704 31619 31762 31781
subst 31593 31619 31594 31703 31782
subst 31593 31594 31577 31616 31783
mp 31578 31590 31784
mp 31550 31575 31785
mp 15341 3636 31786
intro 31787
gen 31788
mp 116 3636 31789
intro 31790
dne 31791
intro 31792
intro 31793
gen 31794
gen 31795
gen 31796
mp 227 31549 31797
intro 31798
+ 5 193
= 31800 0
= 193 0
imp 31801 31802
imp 217 31803
all 31804
= 5944 0
imp 31806 1000
ind 217
mp 31807 31808 22662
= 9 0
nz 8
law 31811
s 18
= 31813 1
+ 17 6
= 1 31815
addS 5 1
law 31817
refl 31800
law 31819
subst 31816 31800 9 31818 31820
subst 31814 31800 0 3636 31821
mp 31810 31812 31822
intro 31823
dne 31824
intro 31825
intro 31826
gen 31827
mp 31805 31809 31828
gen 31829
mp 219 31799 31830
intro 31831
spec 23339 1 23340
mp 108 31833 3636
mp 187 31834 3636
mp 186 22668 31835
mp 204 31836 3636
mp 17871 22664 31837
intro 31838
dne 31839
intro 31840
intro 31841
gen 31842
gen 31843
mp 215 31832 31844
intro 31845
spec 1873 1 3636
= 17173 1
= 1 133
refl 135
law 31850
subst 31849 135 17 3636 31851
subst 5223 17 135 31852 5589
= 17173 128
+ 51 7606
+ 112 193
+ 127 6
= 1 31857
= 31857 1
+ 112 231
+ 127 5906
= 31861 1
+ 51 113
+ 51 9322
= 31864 231
refl 31863
law 31866
subst 31865 113 7606 31699 31867
spec 7595 1 7601
subst 31862 31863 31855 31868 31869
= 31857 128
refl 31856
law 31872
subst 31871 193 231 5960 31873
subst 31859 31860 31855 31870 31874
subst 31858 31856 31855 31875 31873
+ 6590 1
+ 6969 5
= 31878 1
+ 6969 1
= 31880 7594
spec 11788 112 11789
spec 31881 1 31882
subst 31879 31863 31855 31868 31883
= 17173 13
refl 737
law 31886
subst 31885 373 6590 6613 31887
subst 31848 31877 31855 31884 31888
subst 31848 31855 31856 31876 31889
subst 31854 193 5 29919 31890
subst 31848 135 17 31853 31891
mp 1838 31847 31892
intro 31893
mp 1875 3636 31894
intro 31895
gen 31896
mp 196 16418 31897
intro 31898
dne 31899
mp 1841 3636 31900
intro 31901
= 112 113
subst 31903 0 1 16405 13106
subst 5887 25 5 3636 31904
mp 37 3636 31905
intro 31906
dne 31907
mp 1841 3636 31908
intro 31909
mp 192 31902 31910
intro 31911
dne 31912
mp 1841 3636 31913
intro 31914
gen 31915
mp 107 3636 31916
intro 31917
dne 31918
intro 31919
intro 31920
gen 31921
gen 31922
mp 211 31846 31923
intro 31924
imp 1424 17019
all 31926
imp 206 31927
all 31928
imp 97 89
imp 31930 16339
all 31931
ind 206
mp 97 3636 16369
intro 31934
dne 31935
intro 31936
gen 31937
mp 31932 31933 31938
spec 175 1 3636
spec 174 17 31940
spec 31511 1 3636
= 634 6
imp 31943 89
all 31944
imp 31945 89
imp 707 31946
spec 175 17 3636
spec 31947 1 31948
mp 121 31949 3636
subst 3701 193 5 29919 31950
mp 1841 3636 31951
intro 31952
mp 362 31942 31953
mp 354 31941 31954
subst 31042 193 5 29919 31955
mp 16227 3636 31956
intro 31957
gen 31958
mp 196 16418 31959
intro 31960
dne 31961
mp 17019 3636 31962
intro 31963
spec 97 6 3636
subst 17075 0 1 16405 31965
mp 17019 3636 31966
intro 31967
mp 192 31964 31968
intro 31969
dne 31970
intro 31971
gen 31972
intro 31973
gen 31974
mp 31929 31939 31975
mp 207 31925 31976
intro 31977
imp 31802 89
= 6 193
imp 31980 89
all 31981
imp 31982 89
imp 31979 31983
imp 198 31984
all 31985
imp 1000 89
= 0 193
imp 31988 89
all 31989
imp 31990 89
imp 31987 31991
ind 198
mp 1000 3636 16372
intro 31994
dne 31995
intro 31996
mp 31992 31993 31997
= 193 193
spec 31981 1 3636
refl 193
law 32001
mp 31999 32000 32002
intro 32003
intro 32004
intro 32005
gen 32006
mp 31986 31998 32007
mp 199 31978 32008
intro 32009
spec 110 1 3636
spec 109 5 32011
subst 12737 5 1 3636 12776
mp 5675 32012 32013
mp 204 22669 32014
mp 17871 22664 32015
intro 32016
intro 32017
gen 32018
gen 32019
mp 190 32010 32020
intro 32021
nz 1
law 32023
= 31800 5946
+ 1 6
= 32026 5944
= 6 0
imp 32027 32028
+ 1 168
= 32030 13
= 168 5
imp 32031 32032
all 32033
spec 46 193 3636
spec 32034 0 32035
spec 32029 5 32036
= 31815 1
= 1 7612
refl 5946
law 32040
subst 32039 5946 5 18098 32041
subst 29203 5 5946 32042 3636
+ 17 5906
= 32044 1
+ 17 231
= 32046 29212
spec 27077 51 27078
spec 32047 1 32048
subst 32045 11786 29200 29210 32049
= 31815 25
subst 32051 193 231 5960 31820
subst 32038 28189 29200 32050 32052
subst 32038 29200 7 29237 32053
subst 32038 7 5946 32043 32054
mp 32025 32037 32055
mp 31802 32024 32056
mp 89 3636 32057
intro 32058
gen 32059
mp 179 3636 32060
intro 32061
dne 32062
intro 32063
gen 32064
mp 182 32022 32065
intro 32066
spec 31312 1 3636
= 14684 193
subst 14079 25 5 3636 14087
subst 12737 5 25 32070 12776
= 14684 1
+ 51 42
s 25
= 1 14685
= 14685 1
+ 42 51
+ 5 112
+ 32078 51
= 32079 1
+ 1 7585
spec 28190 17 28192
+ 1 3163
+ 5 3049
= 32084 8
refl 32083
law 32086
subst 32085 3163 7585 7609 32087
+ 32078 1
= 32089 27075
spec 22 17 26811
spec 32090 51 32091
subst 32080 32083 32081 32088 32092
subst 32080 32081 32073 32082 32093
s 42
= 1 32079
+ 42 0
s 32097
+ 32078 0
s 32099
= 32100 193
add0 42
law 32102
refl 32098
law 32104
subst 32101 32097 42 32103 32105
addS 42 0
law 32107
subst 32080 32098 32095 32106 32108
refl 32077
law 32110
subst 32096 32077 32095 32109 32111
= 14685 193
spec 7607 1 7608
refl 32074
law 32115
subst 32113 25 42 32114 32116
subst 32076 32095 32077 32112 32117
subst 32076 32077 32073 32094 32118
subst 32075 32074 32073 32119 32116
+ 6590 5
= 32121 1
+ 51 135
= 32123 231
refl 29212
law 32125
subst 32124 25 42 32114 32126
= 31877 31863
spec 11788 17 11789
spec 32128 1 32129
subst 32122 29212 32073 32127 32130
= 14684 13
refl 169
law 32133
subst 32132 168 7585 7626 32134
subst 32072 29211 32073 32131 32135
subst 32072 32073 32074 32120 32136
subst 32069 25 5 32071 32137
mp 170 32068 32138
intro 32139
mp 31314 3636 32140
intro 32141
gen 32142
mp 107 3636 32143
intro 32144
dne 32145
intro 32146
gen 32147
gen 32148
mp 176 32067 32149
intro 32150
spec 130 1 3636
+ 113 5
= 32153 18
= 19296 113
= 9322 112
imp 32155 32156
= 24443 8
= 13073 5
imp 32158 32159
all 32160
spec 40 113 3636
spec 32161 17 32162
spec 32157 5 32163
+ 9322 17
= 32165 1
+ 1 32078
+ 133 5
= 1 32168
= 32168 1
+ 17 127
+ 32171 5
= 32172 1
+ 5 7606
spec 32 112 27093
+ 17 9322
= 32176 25
refl 27075
law 32178
subst 32177 113 7606 31699 32179
+ 32171 1
+ 17 128
= 32181 32182
spec 26770 112 26771
spec 32183 1 32184
subst 32173 27075 32174 32180 32185
subst 32173 32174 32167 32175 32186
= 32168 13
spec 6593 5 6594
refl 159
law 32190
subst 32188 135 32078 32189 32191
subst 32170 32089 32167 32187 32192
subst 32169 159 32167 32193 32191
+ 7606 5
+ 31622 17
= 32196 1
+ 1 135
+ 5 133
= 32199 8
refl 32198
law 32201
subst 32200 135 32078 32189 32202
+ 31622 1
= 32204 27235
spec 22 112 26811
spec 32205 5 32206
subst 32197 32198 32167 32203 32207
= 32165 42
refl 32153
law 32210
subst 32209 113 7606 31699 32211
subst 32166 32195 32167 32208 32212
subst 32166 32167 159 32194 32213
subst 32166 159 18 3636 32214
mp 32154 32164 32215
mp 114 32152 32216
intro 32217
mp 132 3636 32218
intro 32219
gen 32220
mp 162 3636 32221
intro 32222
dne 32223
intro 32224
gen 32225
gen 32226
gen 32227
mp 167 32151 32228
intro 32229
= 14907 146
imp 32231 89
all 32232
imp 32233 89
= 14919 14753
imp 32235 89
all 32236
imp 32237 89
+ 2464 8747
+ 14753 32239
= 32240 146
spec 32236 32239 3636
+ 14823 64
+ 14771 32243
= 32244 2401
= 1 7539
refl 547
law 32247
subst 32246 547 127 3636 32248
subst 21706 127 547 32249 21811
* 7539 5
+ 14823 32251
+ 14771 32252
* 7539 1
= 32253 32254
= 1 9322
refl 113
law 32257
subst 32256 113 17 3636 32258
subst 5223 17 113 32259 5589
= 32253 1
+ 2464 869
+ 9192 32262
+ 64 32263
* 547 113
* 7539 9322
= 1 32266
= 32266 1
+ 5 274
* 32269 7606
+ 17 584
* 32271 31622
= 32272 1
+ 64 2464
+ 9192 869
+ 32274 32275
+ 5915 14823
+ 2327 15014
+ 32277 32278
= 32279 1
+ 2464 32275
+ 64 32281
+ 14823 32278
+ 5915 32283
= 32284 20490
+ 14823 26742
+ 2327 14824
= 32286 32287
spec 29631 9192 29632
spec 32288 869 32289
refl 32282
law 32291
subst 32285 32281 32263 32290 32292
+ 32277 1
= 32294 31721
spec 21349 2464 21350
spec 32295 32275 32296
subst 32280 32282 32264 32293 32297
* 5 7606
* 274 7606
+ 32299 32300
* 17 31622
* 584 31622
+ 32302 32303
= 32304 1
+ 32274 32300
+ 32277 32303
= 32307 32294
= 32303 1
+ 9295 14753
+ 8827 14771
= 32311 1
+ 9192 14753
+ 2327 14771
= 32314 26742
refl 32313
law 32316
subst 32315 14753 869 20250 32317
+ 1 14771
= 32311 32319
refl 32310
law 32321
subst 32320 9295 9192 9299 32322
subst 32312 32313 32275 32318 32323
* 584 8
+ 8827 4434
= 32325 32326
spec 10735 1 10736
spec 32327 112 32328
subst 32309 32310 32275 32324 32329
refl 32306
law 32331
subst 32308 32300 32275 32330 32332
+ 1 32303
= 32304 32334
= 32302 1
+ 59 2464
+ 69 14823
= 32338 14825
refl 32337
law 32340
subst 32339 59 64 20500 32341
spec 72 112 20883
subst 32336 32337 32274 32342 32343
refl 32301
law 32345
subst 32335 32299 32274 32344 32346
subst 32305 32306 32276 32333 32347
* 32271 1
+ 70 4434
= 32349 32350
spec 20533 274 20534
spec 32351 7606 32352
subst 32273 32301 32276 32348 32353
subst 32273 32276 32264 32298 32354
* 32269 113
* 32271 9322
= 32357 32349
refl 32356
law 32359
subst 32358 113 7606 31699 32360
* 1 9322
= 32266 32362
spec 4789 5 4790
refl 32265
law 32365
subst 32363 547 32269 32364 32366
subst 32268 32356 32270 32361 32367
subst 32268 32270 32264 32355 32368
subst 32267 32265 32264 32369 32366
+ 9192 2464
+ 64 32371
+ 869 32372
+ 2327 14823
+ 5915 32374
+ 15014 32375
= 32376 1
+ 869 32371
+ 64 32378
+ 15014 32374
+ 5915 32380
= 32381 20490
= 32380 1
+ 869 2464
+ 9192 32384
+ 15014 14823
+ 2327 32386
= 32387 26742
+ 15014 1
+ 1 15014
= 32389 32390
spec 15 869 3636
spec 32391 2464 32392
refl 32385
law 32394
subst 32388 32384 32262 32393 32395
+ 15014 26742
+ 2327 32389
= 32397 32398
+ 10521 8
+ 10521 1
+ 5 32401
= 32400 32402
all 32403
spec 34 869 3636
spec 32404 9192 32405
spec 32399 2464 32406
subst 32383 32385 32263 32396 32407
refl 32379
law 32409
subst 32382 32378 32263 32408 32410
+ 15014 20490
+ 5915 32389
= 32412 32413
spec 32404 64 32405
spec 32414 32371 32415
subst 32377 32379 32264 32411 32416
* 547 1
+ 2464 32418
+ 869 32419
+ 15014 32252
= 32421 32389
= 32252 1
+ 64 9192
+ 2464 32424
+ 5915 2327
+ 14823 32426
= 32427 1
+ 2464 9192
+ 64 32429
+ 14823 2327
+ 5915 32431
= 32432 20490
spec 14826 9192 14827
refl 32430
law 32435
subst 32433 32429 32371 32434 32436
spec 31722 9192 31723
subst 32428 32430 32372 32437 32438
= 32252 14824
= 32251 1
* 32269 1
* 32271 5
= 32443 1
+ 59 9295
+ 69 8827
= 32446 1
+ 64 9295
+ 5915 8827
= 32449 20490
refl 32448
law 32451
subst 32450 9295 9192 9299 32452
= 32446 20897
refl 32445
law 32455
subst 32454 59 64 20500 32456
subst 32447 32448 32424 32453 32457
spec 32351 1 32352
subst 32444 32445 32424 32458 32459
= 32251 64
refl 32418
law 32462
subst 32461 547 32269 32364 32463
subst 32441 32442 32424 32460 32464
refl 32419
law 32466
subst 32440 32418 32424 32465 32467
subst 32423 32425 32372 32439 32468
refl 32420
law 32470
subst 32422 32419 32372 32469 32471
+ 1 32252
= 32253 32473
+ 14753 32419
refl 32475
law 32476
subst 32474 14753 869 20250 32477
subst 32261 32420 32373 32472 32478
subst 32261 32373 32264 32417 32479
subst 32261 32264 32265 32370 32480
subst 32255 113 17 32260 32481
subst 32245 547 127 32250 32482
mp 32241 32242 32483
intro 32484
mp 32238 3636 32485
intro 32486
gen 32487
mp 116 3636 32488
intro 32489
dne 32490
mp 32234 3636 32491
intro 32492
gen 32493
mp 131 3636 32494
intro 32495
dne 32496
intro 32497
intro 32498
gen 32499
gen 32500
gen 32501
gen 32502
mp 158 32230 32503
intro 32504
+ 1143 1
= 32506 133
imp 32507 89
all 32508
imp 32509 89
+ 14670 1
= 32511 1143
imp 32512 89
all 32513
imp 32514 89
+ 1143 8
= 32516 133
spec 32513 8 3636
+ 14670 18
= 32519 7606
+ 7539 1
= 32519 32521
= 32519 1
+ 112 274
+ 5 32524
+ 1 32525
+ 547 113
+ 7539 9322
= 1 32528
= 32528 1
+ 32269 7606
+ 32271 31622
= 32532 1
+ 1 32524
+ 5 32534
spec 32 32524 27093
+ 274 7606
+ 5 32537
+ 584 31622
+ 17 32539
= 32540 25
= 32539 1
+ 1 1143
+ 5 14670
= 32544 8
spec 4789 112 4790
refl 32543
law 32547
subst 32545 1143 32524 32546 32548
spec 18973 1 18974
spec 6985 112 32550
subst 32542 32543 32534 32549 32551
refl 32538
law 32553
subst 32541 32537 32534 32552 32554
+ 32271 1
+ 17 1214
= 32556 32557
spec 26770 274 26771
spec 32558 7606 32559
subst 32533 32538 32535 32555 32560
subst 32533 32535 32526 32536 32561
+ 32269 113
+ 32271 9322
= 32564 32556
refl 32563
law 32566
subst 32565 113 7606 31699 32567
+ 1 9322
= 32528 32569
refl 32527
law 32571
subst 32570 547 32269 32364 32572
subst 32530 32563 32531 32568 32573
subst 32530 32531 32526 32562 32574
subst 32529 32527 32526 32575 32572
+ 32524 13
+ 127 584
+ 32578 26820
= 32579 1
+ 1 32269
+ 112 32581
+ 5 32271
+ 127 32583
= 32584 1
+ 112 32269
+ 1 32586
+ 127 32271
+ 5 32588
= 32589 8
+ 127 25
= 32591 32182
spec 7599 5 7600
spec 32592 274 32593
refl 32587
law 32595
subst 32590 32586 32525 32594 32596
spec 27236 32269 27237
subst 32585 32587 32526 32597 32598
+ 274 13
+ 112 32600
+ 584 26820
+ 127 32602
= 32603 128
= 32602 1
+ 1 547
+ 5 7539
= 32607 8
refl 32606
law 32609
subst 32608 547 32269 32364 32610
spec 6985 5 32550
subst 32605 32606 32581 32611 32612
refl 32601
law 32614
subst 32604 32600 32581 32613 32615
+ 32578 1
+ 127 1214
= 32617 32618
+ 547 1
= 32620 7596
all 32621
spec 23 112 3636
spec 32622 274 32623
spec 32619 13 32624
subst 32580 32601 32582 32616 32625
subst 32580 32582 32526 32599 32626
+ 32524 8
+ 32578 18
= 32629 32617
refl 32628
law 32631
subst 32630 8 13 27035 32632
+ 1 18
= 32519 32634
refl 32516
law 32636
subst 32635 1143 32524 32546 32637
subst 32523 32628 32577 32633 32638
subst 32523 32577 32526 32627 32639
subst 32523 32526 32527 32576 32640
subst 32522 113 17 32260 32641
subst 32520 547 127 32250 32642
mp 32517 32518 32643
intro 32644
mp 32515 3636 32645
intro 32646
gen 32647
mp 116 3636 32648
intro 32649
dne 32650
mp 32510 3636 32651
intro 32652
gen 32653
mp 131 3636 32654
intro 32655
dne 32656
intro 32657
intro 32658
gen 32659
gen 32660
gen 32661
gen 32662
mp 145 32505 32663
intro 32664
= 19297 17
spec 2908 8 3636
+ 274 18
= 32668 1
= 32668 13
= 1 13073
subst 32671 9322 112 3636 24562
subst 8240 112 9322 32672 8673
+ 1 31622
+ 13073 5
= 1 32675
= 32675 1
+ 24730 5
= 32678 1
+ 5 6592
spec 32 127 27093
+ 17 547
= 32682 25
spec 6974 1 6975
refl 27235
law 32685
subst 32683 128 6592 32684 32686
+ 24730 1
+ 17 2248
= 32688 32689
spec 26770 127 26771
spec 32690 1 32691
subst 32679 27235 32680 32687 32692
subst 32679 32680 32674 32681 32693
= 32675 13
spec 6974 5 6975
refl 19296
law 32697
subst 32695 9322 31622 32696 32698
subst 32677 32204 32674 32694 32699
subst 32676 19296 32674 32700 32698
+ 127 13
+ 274 26820
= 32703 1
+ 5 13073
= 32705 8
refl 32569
law 32707
subst 32706 9322 31622 32696 32708
spec 6986 1 6987
spec 7598 5 32710
subst 32704 32569 32674 32709 32711
= 32668 2248
refl 19297
law 32714
subst 32713 8 13 27035 32715
subst 32669 32702 32674 32712 32716
subst 32669 32674 19296 32701 32717
subst 32670 9322 112 32673 32718
subst 32669 113 17 32260 32719
mp 32666 32667 32720
intro 32721
mp 2910 3636 32722
intro 32723
gen 32724
mp 116 3636 32725
intro 32726
dne 32727
mp 12887 3636 32728
intro 32729
gen 32730
mp 116 3636 32731
intro 32732
dne 32733
intro 32734
intro 32735
gen 32736
gen 32737
gen 32738
mp 126 32665 32739
intro 32740
spec 106 0 3636
= 7612 1
subst 32743 5 1 3636 18098
mp 22713 32742 32744
intro 32745
intro 32746
gen 32747
gen 32748
mp 111 32741 32749
intro 32750
= 5888 193
spec 100 51 3636
= 1 6
subst 32754 193 231 5960 32002
subst 5943 231 193 32755 5934
mp 32752 32753 32756
intro 32757
gen 32758
mp 103 32751 32759
intro 32760
spec 95 1 3636
spec 3 1 3636
mp 3 32762 32763
intro 32764
gen 32765
mp 98 32761 32766
intro 32767
= 5944 1
spec 90 0 3636
mp 32769 32770 5950
intro 32771
gen 32772
mp 93 32768 32773
intro 32774
* 69 193
* 17 221
= 32776 32777
imp 84 32778
all 32779
* 5 7653
= 1110 32781
ind 84
* 69 0
= 32784 1
* 5 0
* 17 0
= 32787 70
= 1 32786
refl 7653
law 32790
subst 32789 7653 0 7655 32791
refl 32786
law 32793
subst 32788 0 7653 32792 32794
= 1 32787
mul0 5
law 32797
subst 32796 32786 0 32798 32794
subst 10401 32786 32781 32795 32799
mul0 59
law 32801
subst 32785 0 32781 32800 32802
mp 32782 32783 32803
* 421 6
= 32805 1
+ 82 69
* 421 5
+ 32808 421
= 32809 1
+ 83 69
+ 29842 421
= 32812 1
+ 59 5
* 17 32814
+ 69 17
* 112 32816
= 32817 328
= 1 31597
mulS 5 1
law 32820
refl 221
law 32822
subst 32819 221 32814 32821 32823
refl 32815
law 32825
subst 32818 32814 221 32824 32826
= 1 32817
+ 69 1
* 112 32829
+ 29842 328
= 32830 32831
spec 8750 59 8751
spec 32832 5 32833
subst 32828 32815 32811 32834 32826
subst 32813 32815 32777 32827 32835
= 32809 29014
refl 32807
law 32838
subst 32837 82 83 3636 32839
subst 32810 32811 32777 32836 32840
mulS 69 1
law 32842
subst 32806 32807 32777 32841 32843
intro 32844
gen 32845
mp 32780 32804 32846
gen 32847
gen 32848
mp 87 32775 32849
intro 32850
* 2157 5
= 32852 1
* 1 18
* 5 2157
= 32855 1
+ 5892 64
+ 2464 5915
= 32858 1
+ 70 64
+ 148 5915
+ 148 1
= 32861 32862
spec 66 1 3636
spec 65 5 32864
refl 32860
law 32866
subst 32863 64 59 32865 32867
= 32858 5917
spec 65 17 32864
refl 32857
law 32871
subst 32869 5892 70 32870 32872
subst 32859 32860 77 32868 32873
* 5 113
+ 2464 59
= 32875 32876
spec 73 17 9207
spec 32877 5 32878
subst 32856 32857 77 32874 32879
* 1 2157
= 3576 32881
spec 66 18 3636
spec 32882 1 32883
subst 32853 32854 77 32880 32884
gen 32885
gen 32886
gen 32887
mp 81 32851 32888
intro 32889
* 17 31800
+ 69 220
= 32891 32892
imp 72 32893
all 32894
* 5 5944
+ 59 32786
= 32896 32897
ind 72
* 17 5946
= 32900 1
= 69 1
+ 59 0
+ 69 0
= 32904 32829
refl 32903
law 32906
subst 32905 0 32786 32799 32907
= 1 32904
add0 59
law 32910
subst 32909 32903 59 32911 32907
subst 32902 32903 32897 32908 32912
= 32900 70
refl 32896
law 32915
subst 32914 5944 1 5950 32916
subst 32901 59 32897 32913 32917
mp 32898 32899 32918
* 112 31815
= 32920 1
* 17 9
* 112 31813
= 32923 1
+ 68 17
* 112 18
+ 32926 112
= 32927 1
+ 71 17
+ 421 148
+ 32930 112
= 32931 1
+ 70 17
+ 69 32933
+ 148 112
+ 421 32935
+ 421 1
= 32936 32937
mulS 17 1
law 32939
subst 31517 220 32933 32940 31519
refl 32934
law 32942
subst 32938 32933 220 32941 32943
+ 32930 1
+ 421 32862
= 32945 32946
+ 13549 5
+ 32948 1
+ 13549 8
= 32949 32950
all 32951
spec 23 69 3636
spec 32952 70 32953
spec 32947 17 32954
subst 32932 32934 32892 32944 32955
= 32927 7606
refl 32925
law 32958
subst 32957 68 71 3636 32959
subst 32928 32929 32892 32956 32960
mulS 17 8
law 32962
subst 32924 32925 32892 32961 32963
= 32920 328
refl 32891
law 32966
subst 32965 31800 9 31818 32967
subst 32921 32922 32892 32964 32968
intro 32969
gen 32970
mp 32895 32919 32971
gen 32972
gen 32973
mp 75 32890 32974
intro 32975
= 221 5961
imp 65 32977
all 32978
= 7653 48
ind 65
= 32786 1
* 0 5
= 1 32983
refl 48
law 32985
subst 32984 48 0 7170 32986
subst 32982 0 48 32987 7655
mp 32980 32981 32988
= 31597 1
= 32816 1
= 1 5900
spec 62 1 3636
spec 61 5 32993
subst 32992 5961 5902 32994 5963
= 32816 42
refl 32814
law 32997
subst 32996 59 64 3636 32998
subst 32991 5902 5961 32995 32999
subst 32990 32814 5961 33000 32821
intro 33001
gen 33002
mp 32979 32989 33003
gen 33004
mp 67 32976 33005
intro 33006
* 6 193
+ 221 193
= 33008 33009
imp 61 33010
all 33011
+ 7653 0
= 30813 33013
ind 61
= 30817 1
+ 32786 0
= 1 33017
add0 7653
law 33019
refl 33013
law 33021
subst 33018 33013 7653 33020 33022
subst 10401 7653 33013 33023 32792
subst 33016 0 33013 33024 30821
mp 33014 33015 33025
* 168 6
= 33027 1
+ 909 168
= 33029 1
+ 60 6
+ 69 5
+ 33032 168
= 33033 1
+ 60 5
s 33035
+ 33032 17
s 33037
= 33038 1
+ 32814 1
s 33040
+ 32816 5
s 33042
= 33043 1
+ 32814 193
+ 32816 6
= 33046 32026
refl 33045
law 33048
subst 33047 32814 221 32824 33049
= 1 33046
addS 32814 1
law 33052
subst 33051 33045 33041 33053 33049
subst 33044 33045 33009 33050 33054
= 33038 193
+ 33032 1
+ 32829 5
= 33057 33058
+ 517 1
+ 32937 5
= 33060 33061
all 33062
spec 29 59 3636
spec 33063 1 33064
spec 33059 5 33065
refl 33036
law 33067
subst 33056 33035 33040 33066 33068
subst 33039 33041 33009 33055 33069
addS 60 5
law 33071
subst 33034 33036 33009 33070 33072
= 33029 32030
subst 33074 58 60 3636 30934
subst 33030 33031 33009 33073 33075
mulS 6 1
law 33077
subst 33028 30932 33009 33076 33078
intro 33079
gen 33080
mp 33012 33026 33081
gen 33082
mp 63 33007 33083
intro 33084
* 51 193
= 33086 193
imp 56 33087
all 33088
* 51 0
= 33090 0
ind 56
mul0 51
law 33093
mp 33091 33092 33094
* 51 6
= 33096 1
+ 55 51
+ 240 51
= 33099 1
+ 55 0
s 33101
+ 240 0
s 33103
= 33104 1
s 55
= 241 193
refl 33106
law 33108
subst 33107 55 1 3636 33109
= 33104 193
add0 55
law 33112
refl 33102
law 33114
subst 33111 33101 55 33113 33115
subst 33105 33106 193 33110 33116
addS 55 0
law 33118
subst 33100 33102 193 33117 33119
mulS 51 1
law 33121
subst 33097 33098 193 33120 33122
intro 33123
gen 33124
mp 33089 33095 33125
mp 57 33085 33126
intro 33127
= 8762 1
+ 7653 1
+ 32786 5
= 33131 1
= 33131 13
refl 33130
law 33134
subst 33133 7653 0 7655 33135
subst 33132 2 1 32763 33136
mulS 1 0
law 33138
subst 33129 33130 1 33137 33139
gen 33140
mp 54 33128 33141
intro 33142
* 0 193
= 33144 0
imp 49 33145
all 33146
* 0 0
= 33148 0
ind 49
mul0 0
law 33151
mp 33149 33150 33152
* 0 6
= 33154 1
+ 48 0
+ 32983 0
= 33157 1
add0 48
law 33159
subst 33158 48 0 3636 33160
mulS 0 1
law 33162
subst 33155 33156 0 33161 33163
intro 33164
gen 33165
mp 33147 33153 33166
mp 50 33143 33167
intro 33168
= 113 25
imp 33170 15341
= 128 8
imp 33172 31530
all 33173
spec 40 17 3636
spec 33174 5 33175
spec 33171 1 33176
= 32078 1
spec 14 5 5933
subst 33178 13 8 33179 3636
subst 8025 42 8 33180 32114
mp 36 33177 33181
intro 33182
gen 33183
gen 33184
gen 33185
mp 47 33169 33186
intro 33187
+ 17 193
= 33189 31800
imp 33190 37
imp 38 33191
all 33192
= 5946 5944
imp 33194 104
ind 38
subst 32743 5944 1 5950 3636
subst 5671 5946 1 33197 32042
intro 33198
mp 33195 33196 33199
= 32074 9
inj 25 8
law 33202
+ 112 6
= 33204 1
subst 33205 31800 9 31818 3636
= 1 33204
addS 17 1
law 33208
refl 33189
law 33210
subst 33207 33189 32074 33209 33211
subst 32076 33189 9 33206 33212
mp 33201 33203 33213
mp 36 3636 33214
intro 33215
intro 33216
gen 33217
mp 33193 33200 33218
gen 33219
gen 33220
mp 41 33188 33221
intro 33222
+ 112 18
= 33224 1
+ 2157 5
= 33226 1
+ 26820 1
+ 7581 1
= 33229 27486
spec 26770 17 26771
spec 33230 1 33231
= 33226 13
spec 7607 5 7608
refl 19
law 33235
subst 33233 18 26820 33234 33236
subst 33227 33228 31 33232 33237
= 1 33226
= 16124 27485
spec 19299 5 19300
spec 33240 1 33241
subst 33239 19 20 33242 33236
subst 33225 19 31 33238 33243
gen 33244
gen 33245
gen 33246
mp 35 33223 33247
intro 33248
+ 17 13
+ 135 17
= 1 33251
spec 19299 1 19300
spec 26769 5 33253
refl 26
law 33255
subst 33252 26 33250 33254 33256
= 33224 113
refl 20
law 33259
subst 33258 8 13 27035 33260
subst 33225 33250 26 33257 33261
subst 33227 20 26 33262 33242
gen 33263
gen 33264
gen 33265
mp 30 33249 33266
intro 33267
+ 18 193
+ 17 31800
= 33269 33270
imp 21 33271
all 33272
+ 8 0
+ 5 5944
= 33274 33275
ind 21
+ 18 0
= 33278 1
= 1 5946
refl 5944
law 33281
subst 33280 5944 1 5950 33282
subst 14070 1 5944 33283 17768
add0 8
law 33285
subst 33279 8 33275 33284 33286
mp 33276 33277 33287
+ 2157 6
= 33289 1
s 19
s 33226
= 33292 1
s 20
s 33224
= 33295 1
+ 17 9
+ 112 31813
= 33298 113
refl 33297
law 33300
subst 33299 9 31800 31821 33301
= 1 33298
addS 17 8
law 33304
subst 33303 33297 33294 33305 33301
subst 33296 33297 33270 33302 33306
= 33292 193
refl 33291
law 33309
subst 33308 19 20 3636 33310
subst 33293 33294 33270 33307 33311
addS 18 1
law 33313
subst 33290 33291 33270 33312 33314
intro 33315
gen 33316
mp 33273 33288 33317
gen 33318
gen 33319
mp 24 33268 33320
intro 33321
= 31800 29195
imp 14 33323
all 33324
= 5944 2
ind 14
= 1 22314
refl 2
law 33329
subst 33328 2 1 32763 33330
subst 22713 1 2 33331 5950
mp 33326 33327 33332
s 13
= 1 29198
spec 11 1 3636
spec 10 5 33336
subst 33335 29195 33334 33337 29243
= 31813 193
refl 9
law 33340
subst 33339 8 13 3636 33341
subst 31814 33334 29195 33338 33342
subst 32038 9 29195 33343 31818
intro 33344
gen 33345
mp 33325 33333 33346
gen 33347
mp 16 33322 33348
intro 33349
+ 6 193
s 31800
= 33351 33352
imp 10 33353
all 33354
+ 193 0
= 33356 5945
ind 10
+ 6 0
= 33359 1
subst 31980 1 5944 33283 32002
add0 193
law 33362
subst 33360 193 5945 33361 33363
mp 33357 33358 33364
+ 168 6
= 33366 1
s 7
s 29201
= 33369 1
s 9
s 31813
= 33372 193
refl 33371
law 33374
subst 33373 9 31800 31821 33375
= 33369 193
refl 33368
law 33378
subst 33377 7 9 3636 33379
subst 33370 33371 33352 33376 33380
addS 6 1
law 33382
subst 33367 33368 33352 33381 33383
intro 33384
gen 33385
mp 33355 33365 33386
gen 33387
mp 12 33350 33388
intro 33389
+ 0 193
= 33391 193
imp 3 33392
all 33393
+ 0 0
= 33395 0
ind 3
mp 33396 33397 17824
+ 0 6
= 33399 1
s 2
s 22314
= 33402 193
refl 33401
law 33404
subst 33403 2 1 3636 33405
addS 0 1
law 33407
subst 33400 33401 193 33406 33408
intro 33409
gen 33410
mp 33394 33398 33411
mp 4 33390 33412"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 3 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
