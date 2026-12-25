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
v n3
= 3 10
imp 11 6
all 12
imp 13 6
s 1
+ 15 2
v n1
* 1 17
s 18
= 16 19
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
s 36
= 35 37
imp 38 6
all 39
imp 40 6
s 17
+ 42 2
* 34 10
s 44
= 43 45
imp 46 6
all 47
imp 48 6
* 2 45
+ 50 17
= 4 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 49 56
imp 57 6
v n8
* 17 59
s 60
+ 61 2
s 34
* 63 10
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 60
= 4 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 41 79
all 80
all 81
s 4
+ 83 2
v n5
s 85
s 86
* 87 17
s 88
= 84 89
imp 90 6
all 91
imp 92 6
* 2 89
+ 94 4
= 24 95
imp 96 6
all 97
imp 98 6
imp 99 6
imp 93 100
imp 101 6
imp 102 6
imp 82 103
imp 104 6
imp 105 6
imp 33 106
imp 107 6
imp 108 6
all 109
imp 110 6
imp 111 6
all 112
imp 113 6
v n9
s 115
= 35 116
imp 117 6
all 118
imp 119 6
* 34 17
s 121
+ 122 2
= 123 65
imp 124 6
all 125
imp 126 6
+ 70 121
= 4 128
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 134 6
imp 58 135
imp 120 136
all 137
all 138
s 37
* 140 17
s 141
= 84 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 4
= 24 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 155 6
imp 139 156
imp 157 6
imp 158 6
imp 33 159
imp 160 6
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
v n6
s 168
+ 36 169
= 3 170
imp 171 6
all 172
imp 173 6
+ 168 86
= 3 175
imp 174 176
+ 170 2
= 178 1
imp 179 6
all 180
imp 181 6
= 2 0
imp 182 183
imp 184 6
imp 177 185
imp 186 6
= 43 169
imp 188 6
all 189
imp 190 6
= 17 0
imp 191 192
+ 169 2
= 194 17
imp 195 6
all 196
imp 197 6
+ 116 10
= 199 4
= 35 115
imp 201 6
all 202
imp 203 6
imp 204 136
all 205
all 206
+ 86 2
* 37 17
s 209
= 208 210
imp 211 6
all 212
imp 213 6
* 2 210
+ 215 85
= 24 216
imp 217 6
all 218
imp 219 6
imp 220 6
imp 214 221
imp 222 6
imp 223 6
imp 207 224
imp 225 6
imp 226 6
imp 33 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
v n14
s 236
= 35 237
imp 238 6
all 239
imp 240 6
imp 241 136
all 242
all 243
v n12
s 245
s 246
* 247 17
s 248
= 84 249
imp 250 6
all 251
imp 252 6
* 2 249
+ 254 4
= 24 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 253 260
imp 261 6
imp 262 6
imp 244 263
imp 264 6
imp 265 6
imp 33 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
= 35 59
imp 275 6
all 276
imp 277 6
imp 278 136
all 279
all 280
s 10
+ 282 2
* 169 17
s 284
= 283 285
imp 286 6
all 287
imp 288 6
* 2 285
+ 290 10
= 24 291
imp 292 6
all 293
imp 294 6
imp 295 6
imp 289 296
imp 297 6
imp 298 6
imp 281 299
imp 300 6
imp 301 6
imp 33 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
* 17 2
* 311 85
= 312 24
imp 313 6
imp 310 314
imp 315 6
imp 316 6
imp 274 317
imp 318 6
imp 319 6
imp 235 320
imp 321 6
imp 322 6
imp 200 323
imp 324 6
imp 325 6
all 326
imp 327 6
imp 328 6
all 329
imp 330 6
imp 331 6
all 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 198 337
imp 338 6
imp 193 339
imp 340 6
imp 341 6
imp 187 342
imp 343 6
imp 344 6
all 345
imp 346 6
= 24 311
imp 348 6
imp 347 349
imp 350 6
imp 351 6
imp 167 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 357 6
all 358
imp 359 6
= 35 17
imp 361 6
all 362
imp 363 6
imp 360 364
imp 114 365
imp 14 366
imp 9 367
all 368
all 369
all 370
all 371"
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
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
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
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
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
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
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
= 267 534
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
+ 267 5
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
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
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
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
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
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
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
imp 771 266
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
= 267 715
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
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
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
* 112 267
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
imp 247 891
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
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
imp 927 291
imp 928 89
imp 929 89
imp 247 930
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
imp 247 944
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
imp 247 974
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
= 1002 267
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
+ 1020 267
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
imp 247 1032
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
imp 247 1067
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
imp 247 1101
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
+ 267 112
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
+ 1160 267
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
imp 247 1172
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
imp 247 1196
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
+ 1237 267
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
imp 247 1249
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
imp 247 1286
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
+ 1055 267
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
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 234
imp 1369 89
all 1370
imp 1371 89
+ 239 127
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
imp 247 1384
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
= 737 234
imp 1428 89
all 1429
imp 1430 89
+ 239 112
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
imp 247 1443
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
imp 247 1470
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
imp 247 1504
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
imp 247 1539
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
+ 371 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 267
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
+ 1593 267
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
imp 247 1605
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
imp 247 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 267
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
= 634 267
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
imp 247 1716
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
+ 1775 267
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
imp 247 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 267 127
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
imp 952 317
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
+ 1628 267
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
imp 247 1898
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
imp 247 1922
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
= 634 371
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
imp 247 2050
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
= 2083 371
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
+ 1704 267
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
imp 247 2109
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
= 304 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 304 2157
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
imp 247 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 267
= 304 2227
imp 2228 89
all 2229
imp 2230 89
= 304 1796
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
= 7 267
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 267 1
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
imp 247 2270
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
= 2329 273
imp 2330 89
all 2331
imp 2332 89
+ 278 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 266 2341
imp 251 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 247 2348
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
imp 247 2362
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
= 2373 273
imp 2374 89
all 2375
imp 2376 89
+ 278 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 266 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 247 2392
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
imp 247 2415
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
imp 247 2455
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
imp 313 2478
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
imp 860 317
all 2497
all 2498
imp 317 2499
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
= 304 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 304 2739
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
imp 247 2778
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
= 737 267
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
+ 267 0
= 304 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 304 2958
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
* 371 5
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
+ 3080 267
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
imp 247 3092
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
imp 247 3129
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
imp 247 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 267 51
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
+ 3238 267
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
imp 247 3250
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
imp 247 3286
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
= 3330 267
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
+ 1274 267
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
imp 247 3356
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
imp 247 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 304 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 304 3465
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
imp 247 3515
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
* 5 795
s 3590
+ 3591 1
= 3592 273
imp 3593 89
all 3594
imp 3595 89
+ 278 3590
= 127 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 266 3604
imp 1079 3605
all 3606
all 3607
imp 3608 1098
imp 3609 89
imp 3610 89
imp 247 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
* 5 1004
s 3622
+ 3623 1
= 3624 273
imp 3625 89
all 3626
imp 3627 89
+ 278 3622
= 127 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3635 89
imp 266 3636
imp 755 3637
all 3638
all 3639
imp 3640 849
imp 3641 89
imp 3642 89
imp 247 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
hyp
spec 907 112 3655
spec 3654 17 3656
+ 795 762
= 304 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 2735
+ 3658 1
= 3664 51
imp 3665 89
all 3666
imp 3667 89
imp 3668 191
imp 3669 89
imp 3663 3670
imp 3671 89
= 7 762
imp 3673 89
all 3674
imp 3675 89
imp 3676 1571
+ 762 1
= 3678 5
imp 3679 89
all 3680
imp 3681 89
+ 1145 112
= 3683 127
v n16
= 169 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 924
all 3690
all 3691
* 3488 5
s 3693
= 634 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 127
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3707 89
imp 3692 3708
imp 3709 89
imp 3710 89
imp 247 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 1654
imp 3720 89
imp 3721 89
imp 1368 3722
imp 3723 89
imp 3724 89
imp 3684 3725
imp 3726 89
imp 3727 89
all 3728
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
imp 3682 3739
imp 3740 89
imp 3677 3741
imp 3742 89
imp 3743 89
imp 3672 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 2310
imp 3750 89
imp 3751 89
imp 1930 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
+ 1004 267
= 304 3763
imp 3764 89
all 3765
imp 3766 89
+ 795 127
= 304 3768
imp 3767 3769
+ 3763 1
= 3771 51
imp 3772 89
all 3773
imp 3774 89
imp 3775 191
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3779 2303
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 2310
imp 3785 89
imp 3786 89
imp 2226 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
spec 2325 127 3655
spec 3798 112 3799
* 584 17
s 3801
+ 3802 1
= 3803 112
imp 3804 89
all 3805
imp 3806 89
= 634 3802
imp 3808 89
all 3809
imp 3810 89
* 591 112
s 3812
= 1012 3813
imp 3814 89
all 3815
imp 3816 89
+ 3813 1
= 3818 5
imp 3819 89
all 3820
imp 3821 89
= 1012 5
imp 3823 89
all 3824
imp 3825 89
imp 3822 3826
imp 3817 3827
= 3330 17
imp 3829 89
all 3830
imp 3831 89
imp 108 3485
imp 3832 3833
all 3834
* 267 5
s 3836
spec 125 371 3655
spec 3835 3837 3838
spec 3828 17 3839
= 371 3837
= 633 1
imp 3842 3826
spec 110 371 3655
spec 3843 3837 3844
= 633 193
= 127 1
= 1 3801
* 584 1
* 1 584
= 3849 3850
spec 66 267 3655
spec 3851 5 3852
refl 3836
law 3854
subst 3848 3836 268 3853 3855
imp 3428 3637
all 3857
all 3858
= 3330 3434
imp 3860 89
all 3861
imp 3862 89
+ 3439 584
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 89
imp 3859 3872
imp 3873 89
imp 3874 89
imp 247 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 1044 3637
all 3884
all 3885
imp 3886 1064
imp 3887 89
imp 3888 89
imp 247 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
* 5 1145
s 3898
+ 3899 1
= 3900 273
imp 3901 89
all 3902
imp 3903 89
+ 278 3898
= 127 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3904 3910
imp 3911 89
imp 266 3912
imp 1008 3913
all 3914
all 3915
imp 3916 1029
imp 3917 89
imp 3918 89
imp 247 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
= 169 1621
imp 3928 89
all 3929
imp 3930 89
imp 3931 3913
all 3932
all 3933
s 1013
* 3935 5
s 3936
= 737 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 112
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 89
imp 3934 3951
imp 3952 89
imp 3953 89
imp 247 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
* 17 584
= 1 3963
imp 3962 3964
imp 3927 3965
* 5 1266
s 3967
+ 3968 1
= 3969 273
imp 3970 89
all 3971
imp 3972 89
+ 278 3967
= 127 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 266 3981
imp 1149 3982
all 3983
all 3984
imp 3985 1919
imp 3986 89
imp 3987 89
imp 247 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 2027 3982
all 3997
all 3998
= 737 2033
imp 4000 89
all 4001
imp 4002 89
+ 2038 112
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 89
imp 3999 4012
imp 4013 89
imp 4014 89
imp 247 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 1 830
imp 4023 4024
imp 3996 4025
all 4026
* 5 1229
s 4028
+ 4029 1
= 4030 273
imp 4031 89
all 4032
imp 4033 89
+ 278 4028
= 127 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4034 4040
imp 4041 89
imp 266 4042
imp 1482 4043
all 4044
all 4045
imp 4046 1536
imp 4047 89
imp 4048 89
imp 247 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 2433 4043
all 4058
all 4059
imp 4060 2452
imp 4061 89
imp 4062 89
imp 247 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 1 2371
imp 4071 4072
imp 4057 4073
all 4074
all 4075
spec 2470 267 3655
spec 4076 127 4077
spec 4027 5 4078
spec 3966 112 4079
mp 3897 4080 3655
mp 3883 4081 3655
subst 3847 268 3836 3856 4082
refl 371
law 4084
subst 3846 112 3836 4083 4085
mp 3841 3845 4086
mp 3811 3840 4087
* 2227 5
+ 4089 1
= 4090 112
imp 4091 89
all 4092
imp 4093 89
= 3803 4089
imp 4095 89
all 4096
imp 4097 89
* 2739 17
= 3818 4099
imp 4100 89
all 4101
imp 4102 89
+ 4099 1
= 4104 5
imp 4105 89
all 4106
imp 4107 89
imp 4108 3822
imp 4103 4109
* 762 127
s 4111
+ 4112 1
= 4113 17
imp 4114 89
all 4115
imp 4116 89
= 4113 5
imp 4118 89
all 4119
imp 4120 89
imp 108 4121
imp 4117 4122
all 4123
* 1796 1
spec 125 3837 3655
spec 4124 4125 4126
spec 4110 17 4127
= 3330 2227
imp 4129 89
all 4130
imp 4131 89
= 1207 2739
imp 4133 89
all 4134
imp 4135 89
* 2739 5
= 3818 4137
imp 4138 89
all 4139
imp 4140 89
imp 121 4141
imp 565 4142
imp 4136 4143
+ 1013 1
= 4145 2734
imp 4146 89
all 4147
imp 4148 89
* 762 17
s 4150
+ 4151 1
* 2734 5
= 4152 4153
imp 4154 89
all 4155
imp 4156 89
imp 108 4157
imp 313 4158
imp 4149 4159
all 4160
+ 1153 1
= 4162 112
imp 4163 89
all 4164
imp 4165 89
* 795 17
s 4167
+ 4168 1
= 4169 148
imp 4170 89
all 4171
imp 4172 89
imp 108 4173
imp 313 4174
imp 4166 4175
all 4176
all 4177
spec 2483 267 3655
spec 4178 1796 4179
spec 4161 5 4180
spec 4144 1 4181
+ 0 584
s 4183
+ 4184 1
= 4185 2227
imp 4186 89
all 4187
imp 4188 89
= 3330 4184
imp 4190 89
all 4191
imp 4192 89
+ 0 591
s 4194
= 1207 4195
imp 4196 89
all 4197
imp 4198 89
+ 4195 1
= 4200 5
imp 4201 89
all 4202
imp 4203 89
= 1207 5
imp 4205 89
all 4206
imp 4207 89
imp 4204 4208
imp 4199 4209
= 4145 17
imp 4211 89
all 4212
imp 4213 89
= 4145 5
imp 4215 89
all 4216
imp 4217 89
imp 108 4218
imp 4214 4219
all 4220
+ 0 267
s 4222
spec 125 635 3655
spec 4221 4223 4224
spec 4210 1796 4225
= 635 4223
= 861 1
imp 4228 4208
spec 110 635 3655
spec 4229 4223 4230
+ 51 267
= 1 4184
= 4184 1
+ 1 584
= 1214 4235
spec 15 267 3655
spec 4236 51 4237
= 1 3060
= 3060 1
s 2953
+ 584 0
s 4242
= 4243 193
add0 267
law 4245
refl 4241
law 4247
subst 4244 2953 267 4246 4248
addS 267 0
law 4250
subst 4240 4241 635 4249 4251
refl 3209
law 4253
subst 4239 3209 635 4252 4254
= 4184 193
spec 3 267 3655
refl 4223
law 4258
subst 4256 4222 267 4257 4259
subst 4234 635 3209 4255 4260
subst 4234 3209 4232 4238 4261
subst 4233 4223 4232 4262 4259
subst 4228 3209 4232 4238 4255
subst 4228 4232 4223 4263 4264
mp 4227 4231 4265
mp 4193 4226 4266
+ 267 584
+ 4268 1
= 4269 2227
imp 4270 89
all 4271
imp 4272 89
= 4185 4268
imp 4274 89
all 4275
imp 4276 89
+ 584 591
= 4200 4278
imp 4279 89
all 4280
imp 4281 89
+ 4278 1
= 4283 5
imp 4284 89
all 4285
imp 4286 89
imp 4287 4204
imp 4282 4288
+ 0 762
s 4290
+ 4291 1
= 4292 17
imp 4293 89
all 4294
imp 4295 89
= 4292 5
imp 4297 89
all 4298
imp 4299 89
imp 108 4300
imp 4296 4301
all 4302
+ 127 267
spec 125 4223 3655
spec 4303 4304 4305
spec 4289 1796 4306
= 1214 584
imp 4308 89
all 4309
imp 4310 89
= 304 267
imp 4312 89
all 4313
imp 4314 89
= 304 584
imp 4316 89
all 4317
imp 4318 89
+ 584 5
= 4200 4320
imp 4321 89
all 4322
imp 4323 89
imp 2760 4324
imp 4319 4325
= 304 591
imp 4327 89
all 4328
imp 4329 89
+ 0 17
s 4331
+ 4332 1
+ 591 5
= 4333 4334
imp 4335 89
all 4336
imp 4337 89
imp 108 4338
imp 4330 4339
all 4340
= 4333 135
imp 4342 89
all 4343
imp 4344 89
imp 108 4345
imp 565 4346
all 4347
all 4348
spec 2495 0 3655
spec 4349 127 4350
spec 4341 267 4351
spec 4326 267 4352
mp 4315 4353 3655
spec 92 267 3655
mp 4311 4354 4355
mp 4277 4307 4356
= 4304 1796
= 4268 1
imp 4359 4287
spec 110 4304 3655
spec 4360 1796 4361
= 1 2227
spec 4236 127 4237
refl 1796
law 4365
subst 4363 1796 4304 4364 4366
mp 4358 4362 4367
mp 4273 4357 4368
mp 4189 4267 4369
mp 4132 4182 4370
= 737 1015
imp 4372 89
all 4373
imp 4374 89
+ 1020 112
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 3916 4384
imp 4385 89
imp 4386 89
imp 247 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 317
imp 755 3982
all 4397
all 4398
imp 4399 849
imp 4400 89
imp 4401 89
imp 247 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 317
all 4411
spec 2500 267 3655
mp 4319 4413 3655
spec 4412 127 4414
spec 4396 5 4415
mp 3897 4416 3655
mp 313 4371 4417
+ 1004 795
= 304 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 3659
+ 4419 1
= 4425 51
imp 4426 89
all 4427
imp 4428 89
imp 4429 191
imp 4430 89
imp 4424 4431
imp 4432 89
= 7 795
imp 4434 89
all 4435
imp 4436 89
imp 4437 1571
+ 795 1
= 4439 5
imp 4440 89
all 4441
imp 4442 89
+ 1266 112
= 4444 127
v n17
= 169 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 924
all 4451
all 4452
s 1221
* 4454 5
s 4455
= 634 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 127
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
imp 4469 89
imp 4453 4470
imp 4471 89
imp 4472 89
imp 247 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 1654
imp 4482 89
imp 4483 89
imp 1368 4484
imp 4485 89
imp 4486 89
imp 4445 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4443 4501
imp 4502 89
imp 4438 4503
imp 4504 89
imp 4505 89
imp 4433 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 2310
imp 4512 89
imp 4513 89
imp 1648 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 121
imp 3927 4523
+ 1145 1004
= 304 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 4420
+ 4525 1
= 4531 51
imp 4532 89
all 4533
imp 4534 89
imp 4535 191
imp 4536 89
imp 4530 4537
imp 4538 89
= 7 1004
imp 4540 89
all 4541
imp 4542 89
imp 4543 1571
+ 1004 1
= 4545 5
imp 4546 89
all 4547
imp 4548 89
+ 1229 112
= 4550 127
v n18
= 169 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 924
all 4557
all 4558
s 3685
* 4560 5
s 4561
= 634 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 127
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
imp 4575 89
imp 4559 4576
imp 4577 89
imp 4578 89
imp 247 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 1654
imp 4588 89
imp 4589 89
imp 1368 4590
imp 4591 89
imp 4592 89
imp 4551 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4549 4607
imp 4608 89
imp 4544 4609
imp 4610 89
imp 4611 89
imp 4539 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 2310
imp 4618 89
imp 4619 89
imp 2278 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 108
imp 3996 4629
all 4630
+ 1266 584
= 304 4632
imp 4633 89
all 4634
imp 4635 89
+ 1145 267
= 304 4637
imp 4636 4638
+ 4632 1
= 4640 51
imp 4641 89
all 4642
imp 4643 89
imp 4644 191
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 2883
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 2310
imp 4654 89
imp 4655 89
imp 1075 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 108
imp 4057 4665
all 4666
all 4667
spec 3588 267 3655
spec 4668 127 4669
spec 4631 5 4670
spec 4524 1 4671
mp 3897 4672 3655
mp 3760 4673 3655
mp 108 4418 4674
mp 4098 4128 4675
= 4125 17
= 4089 1
imp 4678 4108
spec 110 4125 3655
spec 4679 17 4680
= 1 112
+ 795 1013
= 304 4683
imp 4684 89
all 4685
imp 4686 89
+ 762 1048
= 304 4688
imp 4687 4689
+ 4683 1
= 4691 51
imp 4692 89
all 4693
imp 4694 89
imp 4695 191
imp 4696 89
imp 4690 4697
imp 4698 89
= 7 1013
imp 4700 89
all 4701
imp 4702 89
imp 4703 1571
+ 1586 112
= 4705 127
= 169 4560
imp 4707 89
all 4708
imp 4709 89
imp 4710 924
all 4711
all 4712
s 3488
* 4714 5
s 4715
= 634 4716
imp 4717 89
all 4718
imp 4719 89
* 1 4716
+ 4721 127
= 17 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4720 4727
imp 4728 89
imp 4729 89
imp 4713 4730
imp 4731 89
imp 4732 89
imp 247 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 1654
imp 4742 89
imp 4743 89
imp 1368 4744
imp 4745 89
imp 4746 89
imp 4706 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4218 4761
imp 4762 89
imp 4704 4763
imp 4764 89
imp 4765 89
imp 4699 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 2528
imp 4772 89
imp 4773 89
imp 2058 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
+ 1004 1153
= 304 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 4684
+ 4783 1
= 4789 51
imp 4790 89
all 4791
imp 4792 89
imp 4793 191
imp 4794 89
imp 4788 4795
imp 4796 89
= 7 1153
imp 4798 89
all 4799
imp 4800 89
imp 4801 1571
= 4162 5
imp 4803 89
all 4804
imp 4805 89
+ 1267 112
= 4807 127
s 4446
= 169 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 924
all 4814
all 4815
s 4454
* 4817 5
s 4818
= 634 4819
imp 4820 89
all 4821
imp 4822 89
* 1 4819
+ 4824 127
= 17 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4823 4830
imp 4831 89
imp 4832 89
imp 4816 4833
imp 4834 89
imp 4835 89
imp 247 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 1654
imp 4845 89
imp 4846 89
imp 1368 4847
imp 4848 89
imp 4849 89
imp 4808 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4806 4864
imp 4865 89
imp 4802 4866
imp 4867 89
imp 4868 89
imp 4797 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
= 267 59
imp 4875 89
imp 4874 4876
imp 4877 89
imp 4878 89
imp 1724 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
* 2227 1
= 112 4888
imp 4522 4889
imp 4887 4890
= 634 1770
imp 4892 89
all 4893
imp 4894 89
+ 1775 127
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 1767 4904
imp 4905 89
imp 4906 89
imp 247 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
+ 1145 1621
= 304 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 4784
+ 4916 1
= 4922 51
imp 4923 89
all 4924
imp 4925 89
imp 4926 191
imp 4927 89
imp 4921 4928
imp 4929 89
= 7 1621
imp 4931 89
all 4932
imp 4933 89
imp 4934 1571
+ 1621 1
= 4936 5
imp 4937 89
all 4938
imp 4939 89
+ 1230 112
= 4941 127
s 4552
= 169 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 924
all 4948
all 4949
s 4560
* 4951 5
s 4952
= 634 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 127
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 4966 89
imp 4950 4967
imp 4968 89
imp 4969 89
imp 247 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 1654
imp 4979 89
imp 4980 89
imp 1368 4981
imp 4982 89
imp 4983 89
imp 4942 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4940 4998
imp 4999 89
imp 4935 5000
imp 5001 89
imp 5002 89
imp 4930 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 2890
imp 5009 89
imp 5010 89
imp 4915 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
* 2739 1
= 5 5020
imp 4628 5021
imp 5019 5022
all 5023
+ 1266 861
= 304 5025
imp 5026 89
all 5027
imp 5028 89
+ 1145 635
= 304 5030
imp 5029 5031
+ 5025 1
= 5033 51
imp 5034 89
all 5035
imp 5036 89
imp 5037 191
imp 5038 89
imp 5032 5039
imp 5040 89
imp 5041 3548
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 2890
imp 5047 89
imp 5048 89
imp 3459 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
+ 762 17
* 5058 1
= 5 5059
imp 4664 5060
imp 5057 5061
all 5062
all 5063
spec 3582 267 3655
spec 5064 127 5065
spec 5024 17 5066
spec 4891 1 5067
mp 4782 5068 3655
mp 3760 5069 3655
refl 17
law 5071
subst 4682 17 4125 5070 5072
mp 4677 4681 5073
mp 4094 4676 5074
mp 3807 4088 5075
mp 1875 3655 5076
intro 5077
gen 5078
mp 3762 3800 5079
intro 5080
dne 5081
mp 1841 3655 5082
intro 5083
gen 5084
mp 3621 3657 5085
intro 5086
dne 5087
intro 5088
intro 5089
intro 5090
intro 5091
gen 5092
gen 5093
gen 5094
gen 5095
intro 5096
= 634 2438
imp 5098 89
all 5099
imp 5100 89
+ 2443 127
= 17 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
imp 5109 89
imp 2436 5110
imp 5111 89
imp 5112 89
imp 247 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 3553 2310
imp 5122 89
imp 5123 89
imp 3459 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 108
imp 5121 5133
all 5134
all 5135
imp 3587 5136
all 5137
imp 251 845
all 5139
all 5140
imp 5141 1381
imp 5142 89
imp 5143 89
imp 247 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
= 304 4242
imp 5153 89
all 5154
imp 5155 89
imp 5156 2954
+ 4242 1
= 5158 51
imp 5159 89
all 5160
imp 5161 89
imp 5162 191
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 2995
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 2310
imp 5172 89
imp 5173 89
imp 1392 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 108
imp 5152 5183
all 5184
all 5185
ind 3587
= 17 1
imp 5188 121
spec 110 5 3655
spec 5189 1 5190
= 1 5
+ 591 0
= 304 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 5153
+ 5193 1
= 5199 51
imp 5200 89
all 5201
imp 5202 89
imp 5203 191
imp 5204 89
imp 5198 5205
imp 5206 89
imp 5207 2995
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 2310
imp 5213 89
imp 5214 89
imp 1392 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 1452
spec 3013 17 3655
spec 5224 1 5225
mp 5182 5226 3655
refl 1
law 5228
subst 5192 1 51 5227 5229
imp 251 2386
all 5231
all 5232
imp 5233 1440
imp 5234 89
imp 5235 89
imp 247 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 1452
spec 2358 17 3655
spec 5245 5 5246
mp 5152 5247 3655
subst 5188 51 1 5230 5248
mp 104 5191 5249
intro 5250
intro 5251
gen 5252
gen 5253
mp 5186 5187 5254
+ 3801 1
= 5256 112
imp 5257 89
all 5258
imp 5259 89
= 128 3801
imp 5261 89
all 5262
imp 5263 89
= 2248 3812
imp 5265 89
all 5266
imp 5267 89
+ 3812 1
= 5269 5
imp 5270 89
all 5271
imp 5272 89
imp 5273 2252
imp 5268 5274
= 1214 17
imp 5276 89
all 5277
imp 5278 89
imp 108 2857
imp 5279 5280
all 5281
spec 125 112 3655
spec 5282 3836 5283
spec 5275 17 5284
= 112 3836
imp 3847 2252
spec 110 112 3655
spec 5287 3836 5288
mp 5286 5289 4083
mp 5264 5285 5290
= 5256 4089
imp 5292 89
all 5293
imp 5294 89
= 5269 4099
imp 5296 89
all 5297
imp 5298 89
imp 4108 5273
imp 5299 5300
+ 4111 1
= 5302 17
imp 5303 89
all 5304
imp 5305 89
= 5302 5
imp 5307 89
all 5308
imp 5309 89
imp 108 5310
imp 5306 5311
all 5312
spec 125 3836 3655
spec 5313 4125 5314
spec 5301 17 5315
= 1214 2227
imp 5317 89
all 5318
imp 5319 89
= 2756 2739
imp 5321 89
all 5322
imp 5323 89
= 5269 4137
imp 5325 89
all 5326
imp 5327 89
imp 121 5328
imp 5324 5329
= 3678 2734
imp 5331 89
all 5332
imp 5333 89
+ 4150 1
= 5335 4153
imp 5336 89
all 5337
imp 5338 89
imp 108 5339
imp 5334 5340
all 5341
= 4439 112
imp 5343 89
all 5344
imp 5345 89
+ 4167 1
= 5347 148
imp 5348 89
all 5349
imp 5350 89
imp 108 5351
imp 5346 5352
all 5353
all 5354
spec 157 267 3655
spec 5355 1796 5356
spec 5342 5 5357
spec 5330 1 5358
= 1796 1796
spec 5318 127 3655
mp 5360 5361 4366
intro 5362
mp 5320 5359 5363
spec 4631 5 3655
spec 4524 1 5365
mp 3897 5366 3655
mp 3760 5367 3655
mp 108 5364 5368
mp 5295 5316 5369
mp 4094 5370 5074
mp 5260 5291 5371
mp 132 3655 5372
intro 5373
gen 5374
mp 3762 3800 5375
intro 5376
dne 5377
mp 117 3655 5378
intro 5379
gen 5380
mp 3621 3657 5381
intro 5382
dne 5383
intro 5384
intro 5385
gen 5386
gen 5387
intro 5388
gen 5389
mp 5138 5255 5390
gen 5391
mp 3589 5097 5392
intro 5393
= 2157 0
imp 5395 89
= 1002 193
imp 5397 89
all 5398
spec 198 2157 3655
mp 5396 5400 3655
* 1002 5
= 17 5402
= 112 1
+ 1 51
* 5405 5
* 1796 17
= 1 5407
* 1 17
+ 5 51
* 5410 17
= 5409 5411
= 1 1796
refl 1002
law 5414
subst 5413 1002 193 3655 5415
* 6 17
= 5417 1
+ 64 5
= 1 5411
= 5411 1
* 304 5
+ 51 5
* 5423 17
= 5424 1
+ 5 64
= 25 42
spec 15 5 3655
spec 5427 64 5428
+ 233 64
* 51 17
* 5 17
+ 5431 5432
+ 1 5432
= 5433 5434
spec 56 5 3655
refl 5430
law 5437
subst 5435 233 5 5436 5438
* 5423 1
+ 55 59
= 5440 5441
all 5442
spec 80 51 3655
spec 5443 1 5444
spec 5442 5 5445
subst 5425 5430 5426 5439 5446
subst 5425 5426 5419 5429 5447
= 5411 5409
spec 15 1 3655
spec 14 51 5450
refl 5406
law 5452
subst 5449 5405 304 5451 5453
subst 5421 5422 5419 5448 5454
subst 5420 5406 5419 5455 5453
= 5417 5409
= 6 1
= 1 5410
= 5410 1
+ 1 0
s 5461
+ 5 0
s 5463
= 5464 193
add0 1
law 5466
refl 5462
law 5468
subst 5465 5461 1 5467 5469
addS 1 0
law 5471
subst 5460 5462 193 5470 5472
refl 5405
law 5474
subst 5459 5405 193 5473 5475
subst 5458 5405 304 5451 5476
* 193 5
refl 5478
law 5479
subst 5457 193 304 5477 5480
subst 5418 5422 5419 5448 5481
subst 5418 5419 5406 5456 5482
subst 5412 193 1002 5416 5483
refl 5402
law 5485
subst 5408 5402 5406 5484 5486
= 737 584
imp 5488 89
all 5489
imp 5490 89
imp 5491 191
= 1214 112
imp 5493 89
all 5494
imp 5495 89
= 1219 584
imp 1180 2505
imp 5498 89
imp 5499 89
imp 5497 5500
imp 5501 89
imp 5502 89
all 5503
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
imp 5496 5514
imp 5515 89
imp 5492 5516
imp 5517 89
imp 5518 2890
imp 5519 89
imp 5520 89
imp 1204 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 169 3072
imp 5530 89
all 5531
imp 5532 89
imp 5533 924
all 5534
all 5535
s 3220
* 5537 5
s 5538
= 634 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 127
= 17 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
imp 5552 89
imp 5536 5553
imp 5554 89
imp 5555 89
imp 247 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
s 3049
+ 5565 1
= 5566 3060
imp 5567 89
all 5568
imp 5569 89
imp 5570 191
+ 3060 1
= 5572 3049
imp 5573 89
all 5574
imp 5575 89
+ 3109 112
= 5577 3060
= 1012 3112
imp 5579 89
all 5580
imp 5581 89
+ 3117 267
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
imp 3108 5591
imp 5592 89
imp 5593 89
imp 247 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
= 634 3233
imp 5603 89
all 5604
imp 5605 89
+ 3238 127
= 17 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 89
imp 3230 5615
imp 5616 89
imp 5617 89
imp 247 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 1728
imp 5627 89
imp 5628 89
imp 5602 5629
imp 5630 89
imp 5631 89
imp 5578 5632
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
imp 5643 89
all 5644
imp 5645 89
imp 5576 5646
imp 5647 89
imp 5571 5648
imp 5649 89
imp 5650 2528
imp 5651 89
imp 5652 89
imp 5564 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
= 3048 3062
imp 5662 89
all 5663
imp 5664 89
imp 5665 191
+ 3062 1
= 5667 3046
imp 5668 89
all 5669
imp 5670 89
+ 3072 112
= 5672 3062
+ 1221 51
= 169 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 924
all 5679
all 5680
s 3259
* 5682 5
s 5683
= 634 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 127
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 5681 5698
imp 5699 89
imp 5700 89
imp 247 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 1728
imp 5710 89
imp 5711 89
imp 3100 5712
imp 5713 89
imp 5714 89
imp 5673 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5671 5729
imp 5730 89
imp 5666 5731
imp 5732 89
imp 5733 4876
imp 5734 89
imp 5735 89
imp 3137 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
= 634 591
imp 5745 89
all 5746
imp 5747 89
imp 5748 191
= 2756 127
imp 5750 89
all 5751
imp 5752 89
= 2761 591
imp 2786 1728
imp 5755 89
imp 5756 89
imp 1906 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5753 5774
imp 5775 89
imp 5749 5776
imp 5777 89
imp 5778 2310
imp 5779 89
imp 5780 89
imp 1930 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
* 5410 1
= 112 5790
imp 5789 5791
imp 5744 5792
= 634 3075
imp 5794 89
all 5795
imp 5796 89
+ 3080 127
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 5805 89
imp 3071 5806
imp 5807 89
imp 5808 89
imp 247 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
s 3209
+ 5818 1
= 5819 3220
imp 5820 89
all 5821
imp 5822 89
imp 5823 191
+ 3220 1
= 5825 3209
imp 5826 89
all 5827
imp 5828 89
+ 3101 112
= 5830 3220
= 1012 3269
imp 5832 89
all 5833
imp 5834 89
+ 3274 267
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 3266 5844
imp 5845 89
imp 5846 89
imp 247 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
+ 3685 51
= 169 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 924
all 5861
all 5862
s 3223
* 5864 5
s 5865
= 634 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 127
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 89
imp 5863 5880
imp 5881 89
imp 5882 89
imp 247 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 1728
imp 5892 89
imp 5893 89
imp 5855 5894
imp 5895 89
imp 5896 89
imp 5831 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5829 5911
imp 5912 89
imp 5824 5913
imp 5914 89
imp 5915 2890
imp 5916 89
imp 5917 89
imp 5817 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
= 1012 762
imp 5927 89
all 5928
imp 5929 89
imp 5930 191
= 3678 267
imp 5932 89
all 5933
imp 5934 89
= 3683 762
imp 3719 1728
imp 5937 89
imp 5938 89
imp 1613 5939
imp 5940 89
imp 5941 89
imp 5936 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5935 5956
imp 5957 89
imp 5931 5958
imp 5959 89
imp 5960 2310
imp 5961 89
imp 5962 89
imp 1648 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
* 3163 1
= 5 5972
imp 5971 5973
imp 5926 5974
all 5975
spec 3403 1 3655
spec 3402 112 5977
spec 5976 17 5978
spec 5793 5 5979
= 737 3062
imp 5981 89
all 5982
imp 5983 89
imp 5984 191
= 5667 112
imp 5986 89
all 5987
imp 5988 89
= 5672 584
imp 1180 5712
imp 5991 89
imp 5992 89
imp 5990 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 5989 6007
imp 6008 89
imp 5985 6009
imp 6010 89
imp 6011 4876
imp 6012 89
imp 6013 89
imp 3137 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
subst 5459 5405 304 5451 5475
subst 5458 304 5405 6023 5477
subst 5459 193 1002 5416 6024
s 2734
+ 6026 1
= 6027 112
imp 6028 89
all 6029
imp 6030 89
imp 6031 191
= 113 2734
imp 6033 89
all 6034
imp 6035 89
= 1881 4525
+ 3685 1221
= 169 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 924
all 6043
all 6044
+ 1258 1229
s 6046
* 6047 5
s 6048
= 1012 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 267
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
imp 6062 89
imp 6045 6063
imp 6064 89
imp 6065 89
imp 247 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 1958
imp 6075 89
imp 6076 89
imp 6037 6077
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
imp 6088 89
all 6089
imp 6090 89
imp 6036 6091
imp 6092 89
imp 6032 6093
imp 6094 89
imp 6095 4876
imp 6096 89
imp 6097 89
imp 1547 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
+ 51 112
= 1 3046
+ 1 127
= 128 6109
spec 15 112 3655
spec 6110 51 6111
refl 3049
law 6113
subst 6108 3049 6107 6112 6114
= 3046 1
+ 112 0
s 6117
s 2958
= 6119 193
add0 112
law 6121
refl 6118
law 6123
subst 6120 6117 112 6122 6124
addS 112 0
law 6126
subst 6116 6118 371 6125 6127
subst 6108 3049 371 6128 6114
subst 3842 3049 6107 6112 6129
subst 3842 6107 3049 6115 6130
+ 267 633
= 304 6132
imp 6133 89
all 6134
imp 6135 89
+ 51 1002
+ 127 371
= 6137 6138
imp 6136 6139
+ 6132 1
= 6141 51
imp 6142 89
all 6143
imp 6144 89
= 1002 0
imp 6145 6146
imp 6147 89
imp 6140 6148
imp 6149 89
imp 3931 924
all 6151
all 6152
= 634 3937
imp 6154 89
all 6155
imp 6156 89
+ 3942 127
= 17 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6165 89
imp 6153 6166
imp 6167 89
imp 6168 89
imp 247 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 4689 89
all 6178
imp 6179 89
imp 6180 3461
+ 4688 1
= 6182 51
imp 6183 89
all 6184
imp 6185 89
imp 6186 191
imp 6187 89
imp 6181 6188
imp 6189 89
= 7 1048
imp 6191 89
all 6192
imp 6193 89
imp 6194 1571
+ 1621 112
= 6196 127
= 169 4454
imp 6198 89
all 6199
imp 6200 89
imp 6201 924
all 6202
all 6203
s 1230
* 6205 5
s 6206
= 634 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 127
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
imp 6220 89
imp 6204 6221
imp 6222 89
imp 6223 89
imp 247 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 1654
imp 6233 89
imp 6234 89
imp 1368 6235
imp 6236 89
imp 6237 89
imp 6197 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 4208 6252
imp 6253 89
imp 6195 6254
imp 6255 89
imp 6256 89
imp 6190 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 2528
imp 6263 89
imp 6264 89
imp 6177 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 4771 4876
imp 6274 89
imp 6275 89
imp 2058 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 3466 89
all 6285
imp 6286 89
imp 6287 6133
+ 3465 1
= 6289 51
imp 6290 89
all 6291
imp 6292 89
imp 6293 191
imp 6294 89
imp 6288 6295
imp 6296 89
= 737 1048
imp 6298 89
all 6299
imp 6300 89
imp 6301 191
= 1207 112
imp 6303 89
all 6304
imp 6305 89
= 6196 584
imp 6232 1728
imp 6308 89
imp 6309 89
imp 1180 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6306 6327
imp 6328 89
imp 6302 6329
imp 6330 89
imp 6331 4876
imp 6332 89
imp 6333 89
imp 2058 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6297 6342
imp 6284 6343
imp 4874 2890
imp 6345 89
imp 6346 89
imp 1724 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
= 737 1013
imp 6356 89
all 6357
imp 6358 89
imp 6359 191
= 4145 112
imp 6361 89
all 6362
imp 6363 89
= 4705 584
imp 4741 1728
imp 6366 89
imp 6367 89
imp 1180 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6364 6385
imp 6386 89
imp 6360 6387
imp 6388 89
imp 6389 2890
imp 6390 89
imp 6391 89
imp 1724 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 3476 6400
imp 6355 6401
all 6402
+ 1145 584
= 304 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 3764
+ 6404 1
= 6410 51
imp 6411 89
all 6412
imp 6413 89
imp 6414 191
imp 6415 89
imp 6409 6416
imp 6417 89
imp 6418 2883
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 2890
imp 6424 89
imp 6425 89
imp 1075 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
= 304 2253
imp 6435 89
all 6436
imp 6437 89
+ 591 17
= 304 6439
imp 6438 6440
+ 2253 1
= 6442 51
imp 6443 89
all 6444
imp 6445 89
imp 6446 191
imp 6447 89
imp 6441 6448
imp 6449 89
imp 6450 2946
imp 6434 6451
all 6452
all 6453
spec 2951 127 3655
spec 6454 371 6455
spec 6403 17 6456
spec 6344 1002 6457
mp 6273 6458 3655
imp 6133 6297
= 8 3465
= 25 3460
imp 6462 89
all 6463
imp 6464 89
imp 6465 6461
= 3468 17
imp 6467 89
all 6468
imp 6469 89
imp 6470 191
imp 6471 89
imp 6466 6472
imp 6473 89
imp 6461 6474
all 6475
spec 3407 6138 3655
spec 6476 51 6477
spec 6460 1002 6478
+ 51 1796
= 6480 1
+ 112 127
+ 51 6482
= 1 6132
= 6132 1
+ 127 6107
+ 51 127
+ 267 6487
= 6488 1
= 6480 304
+ 1 267
= 2248 6491
spec 15 127 3655
spec 6492 112 6493
refl 6137
law 6495
subst 6490 1002 6482 6494 6496
+ 267 304
+ 51 2248
= 6498 6499
+ 584 8
+ 5 1214
= 6501 6502
all 6503
spec 34 127 3655
spec 6504 51 6505
spec 6500 112 6506
subst 6489 6137 6483 6497 6507
= 6132 2248
refl 6138
law 6510
subst 6509 371 6107 6130 6511
subst 6485 6486 6483 6508 6512
subst 6484 6138 6483 6513 6511
subst 6481 6483 6138 6514 6497
mp 6139 6479 6515
mp 6150 6459 6516
subst 6106 371 3049 6131 6517
subst 6022 1002 5405 6025 6518
mp 5661 5980 6519
imp 2816 2890
imp 6521 89
imp 6522 89
imp 1204 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 3749 2528
imp 6532 89
imp 6533 89
imp 1930 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
= 737 591
imp 6543 89
all 6544
imp 6545 89
imp 6546 191
= 2756 112
imp 6548 89
all 6549
imp 6550 89
= 2761 584
imp 1180 5757
imp 6553 89
imp 6554 89
imp 6552 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6551 6569
imp 6570 89
imp 6547 6571
imp 6572 89
imp 6573 2528
imp 6574 89
imp 6575 89
imp 1930 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 2242 6584
imp 6542 6585
imp 4511 2890
imp 6587 89
imp 6588 89
imp 1648 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
= 737 762
imp 6598 89
all 6599
imp 6600 89
imp 6601 191
= 3678 112
imp 6603 89
all 6604
imp 6605 89
= 3683 584
imp 1180 5939
imp 6608 89
imp 6609 89
imp 6607 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6606 6624
imp 6625 89
imp 6602 6626
imp 6627 89
imp 6628 2890
imp 6629 89
imp 6630 89
imp 1648 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 2848 6639
imp 6597 6640
all 6641
spec 6454 112 6455
spec 6642 5 6643
spec 6586 1 6644
mp 6531 6645 3655
imp 2232 2242
= 8 2227
= 25 2739
imp 6649 89
all 6650
imp 6651 89
imp 6652 6648
= 2840 17
imp 6654 89
all 6655
imp 6656 89
imp 6657 191
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6648 6661
all 6662
spec 3407 1002 3655
spec 6663 51 6664
spec 6647 1 6665
= 5423 1
subst 5413 1002 5405 6025 5415
subst 6667 5405 1002 6668 6023
mp 2153 6666 6669
mp 2650 6646 6670
mp 5529 6520 6671
subst 5404 5406 5402 5487 6672
mp 5403 3655 6673
intro 6674
gen 6675
mp 5399 5401 6676
intro 6677
dne 6678
mp 3577 3655 6679
intro 6680
= 1 5402
= 64 0
= 1 1002
refl 2157
law 6685
subst 6684 2157 0 3655 6686
spec 49 1 3655
subst 6683 0 2157 6687 6688
refl 3576
law 6690
subst 6682 3576 0 6689 6691
s 2227
+ 6693 1
= 6694 635
imp 6695 89
all 6696
imp 6697 89
imp 6698 191
= 1012 2227
imp 6700 89
all 6701
imp 6702 89
+ 1013 112
= 6704 3658
= 169 6046
imp 6706 89
all 6707
imp 6708 89
imp 6709 924
all 6710
all 6711
+ 1266 1145
s 6713
* 6714 5
s 6715
= 1012 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 267
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
imp 6729 89
imp 6712 6730
imp 6731 89
imp 6732 89
imp 247 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 4915 1728
imp 6742 89
imp 6743 89
imp 6741 6744
imp 6745 89
imp 6746 89
imp 6705 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6703 6761
imp 6762 89
imp 6699 6763
imp 6764 89
imp 6765 2890
imp 6766 89
imp 6767 89
imp 3459 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
s 1002
+ 6777 1
= 6778 371
imp 6779 89
all 6780
imp 6781 89
s 1796
+ 6783 1
= 6784 633
imp 6785 89
all 6786
imp 6787 89
s 2739
+ 6789 1
= 6790 861
imp 6791 89
all 6792
imp 6793 89
imp 6794 191
= 3330 2739
imp 6796 89
all 6797
imp 6798 89
= 3486 4419
+ 1221 1258
= 169 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 924
all 6806
all 6807
+ 1229 1266
s 6809
* 6810 5
s 6811
= 1012 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 267
= 17 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
imp 6825 89
imp 6808 6826
imp 6827 89
imp 6828 89
imp 247 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 3523 1728
imp 6838 89
imp 6839 89
imp 6837 6840
imp 6841 89
imp 6842 89
imp 6800 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6799 6857
imp 6858 89
imp 6795 6859
imp 6860 89
imp 6861 2310
imp 6862 89
imp 6863 89
imp 6177 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 191
imp 6788 6873
= 6694 17
imp 6875 89
all 6876
imp 6877 89
= 6027 127
imp 6879 89
all 6880
imp 6881 89
imp 6882 191
= 128 2734
imp 6884 89
all 6885
imp 6886 89
= 1577 4525
imp 6074 2543
imp 6889 89
imp 6890 89
imp 6888 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6887 6905
imp 6906 89
imp 6883 6907
imp 6908 89
imp 6909 2310
imp 6910 89
imp 6911 89
imp 2226 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 191
imp 6878 6921
all 6922
spec 3423 2157 3655
spec 6923 168 6924
spec 6874 5 6925
= 7 633
imp 6927 89
all 6928
imp 6929 89
spec 308 17 3655
subst 6930 0 2157 6687 6931
mp 6782 6926 6932
= 304 6138
imp 6934 89
all 6935
imp 6936 89
+ 51 2157
+ 112 168
= 6938 6939
imp 6937 6940
+ 6138 1
= 6942 51
imp 6943 89
all 6944
imp 6945 89
imp 6946 5395
imp 6947 89
imp 6941 6948
imp 6949 89
imp 6136 6934
imp 6145 191
imp 6952 89
imp 6951 6953
imp 6954 89
= 737 861
imp 6956 89
all 6957
imp 6958 89
imp 6959 191
= 3330 112
imp 6961 89
all 6962
imp 6963 89
= 3486 584
imp 1180 6840
imp 6966 89
imp 6967 89
imp 6965 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6964 6982
imp 6983 89
imp 6960 6984
imp 6985 89
imp 6986 2528
imp 6987 89
imp 6988 89
imp 6177 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6955 6997
imp 6273 6998
imp 4771 2890
imp 7000 89
imp 7001 89
imp 2058 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 6331 2890
imp 7011 89
imp 7012 89
imp 2058 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 6297 7021
imp 7010 7022
all 7023
+ 1004 584
= 304 7025
imp 7026 89
all 7027
imp 7028 89
+ 795 267
= 304 7030
imp 7029 7031
+ 7025 1
= 7033 51
imp 7034 89
all 7035
imp 7036 89
imp 7037 191
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 2883
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 2890
imp 7047 89
imp 7048 89
imp 1075 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
= 304 1577
imp 7058 89
all 7059
imp 7060 89
+ 584 17
= 304 7062
imp 7061 7063
+ 1577 1
= 7065 51
imp 7066 89
all 7067
imp 7068 89
imp 7069 191
imp 7070 89
imp 7064 7071
imp 7072 89
imp 7073 2946
imp 7057 7074
all 7075
all 7076
spec 2951 112 3655
spec 7077 168 7078
spec 7024 5 7079
spec 6999 2157 7080
mp 3564 7081 3655
imp 6934 6955
= 8 6132
= 25 3465
imp 7085 89
all 7086
imp 7087 89
imp 7088 7084
= 6289 17
imp 7090 89
all 7091
imp 7092 89
imp 7093 191
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7084 7097
all 7098
spec 3407 6939 3655
spec 7099 51 7100
spec 7083 2157 7101
= 6137 1
+ 17 112
+ 51 7104
= 1 6138
= 6138 1
+ 51 17
+ 112 7108
= 6486 1
= 6137 304
spec 6110 17 6111
refl 6938
law 7113
subst 7111 2157 7104 7112 7114
+ 127 304
+ 51 128
= 7116 7117
+ 267 8
+ 5 2248
= 7119 7120
all 7121
spec 34 112 3655
spec 7122 51 7123
spec 7118 17 7124
subst 7110 6938 7105 7115 7125
= 6138 128
= 371 1
+ 1 112
= 113 7129
spec 15 17 3655
spec 7130 51 7131
= 1 3049
= 3049 1
+ 17 0
s 7135
= 6118 193
add0 17
law 7138
refl 7136
law 7140
subst 7137 7135 17 7139 7141
addS 17 0
law 7143
subst 7134 7136 168 7142 7144
refl 3163
law 7146
subst 7133 3163 168 7145 7147
subst 7128 3163 7108 7132 7148
refl 6939
law 7150
subst 7127 168 7108 7149 7151
subst 7107 7109 7105 7126 7152
subst 7106 6939 7105 7153 7151
subst 7103 7105 6939 7154 7115
mp 6940 7102 7155
mp 6950 7082 7156
mp 6776 6933 7157
subst 5188 0 3576 6692 7158
mp 3577 3655 7159
intro 7160
mp 5396 6681 7161
intro 7162
dne 7163
intro 7164
intro 7165
gen 7166
gen 7167
gen 7168
gen 7169
mp 3583 5394 7170
intro 7171
imp 1512 89
all 7173
spec 988 5 3655
* 1 0
mul0 1
law 7177
imp 1875 1000
imp 1930 1115
imp 7180 89
imp 7181 89
imp 1906 7182
imp 7183 89
imp 7184 89
imp 1882 7185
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
imp 1880 7199
imp 7200 89
imp 7179 7201
imp 7202 89
imp 3385 2890
imp 7204 89
imp 7205 89
imp 1075 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
= 4145 591
imp 7215 89
all 7216
imp 7217 89
imp 7218 191
= 2756 762
imp 7220 89
all 7221
imp 7222 89
= 2761 1145
= 1012 3694
imp 7225 89
all 7226
imp 7227 89
+ 3699 267
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 3692 7237
imp 7238 89
imp 7239 89
imp 247 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 5757
imp 7249 89
imp 7250 89
imp 7224 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7223 7265
imp 7266 89
imp 7219 7267
imp 7268 89
imp 7269 4876
imp 7270 89
imp 7271 89
imp 1930 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 3385 2889
imp 1075 7281
imp 7280 7282
all 7283
= 4162 762
imp 7285 89
all 7286
imp 7287 89
imp 7288 191
= 3678 795
imp 7290 89
all 7291
imp 7292 89
= 3683 1266
= 1012 4456
imp 7295 89
all 7296
imp 7297 89
+ 4461 267
= 17 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 89
imp 4453 7307
imp 7308 89
imp 7309 89
imp 247 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 5939
imp 7319 89
imp 7320 89
imp 7294 7321
imp 7322 89
imp 7323 89
all 7324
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
imp 7293 7335
imp 7336 89
imp 7289 7337
imp 7338 89
imp 7339 2528
imp 7340 89
imp 7341 89
imp 1648 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 2526 2309
imp 1204 7351
imp 7350 7352
all 7353
all 7354
= 4936 584
imp 7356 89
all 7357
imp 7358 89
imp 7359 191
= 1214 1004
imp 7361 89
all 7362
imp 7363 89
= 1219 1229
= 1012 4562
imp 7366 89
all 7367
imp 7368 89
+ 4567 267
= 17 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 89
imp 4559 7378
imp 7379 89
imp 7380 89
imp 247 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 2505
imp 7390 89
imp 7391 89
imp 7365 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7364 7406
imp 7407 89
imp 7360 7408
imp 7409 89
imp 7410 2528
imp 7411 89
imp 7412 89
imp 1204 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
= 4145 127
imp 7422 89
all 7423
imp 7424 89
imp 7425 191
= 128 762
imp 7427 89
all 7428
imp 7429 89
= 1577 1145
imp 7248 2543
imp 7432 89
imp 7433 89
imp 7431 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7430 7448
imp 7449 89
imp 7426 7450
imp 7451 89
imp 7452 2309
imp 2226 7453
imp 7421 7454
all 7455
all 7456
all 7457
spec 2571 112 3655
spec 7458 17 7459
spec 7355 5 7460
spec 7284 1 7461
spec 2567 0 7462
mp 7214 7463 3655
mp 1512 7464 3655
imp 3826 1000
= 8 267
imp 7467 89
all 7468
imp 7469 89
= 1002 762
imp 1613 1118
imp 7472 89
imp 7473 89
imp 7471 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7470 7488
imp 7489 89
imp 7466 7490
imp 7491 89
imp 3826 7492
spec 1141 112 3655
spec 7493 17 7494
mp 1875 7495 3655
mp 7203 7465 7496
subst 5188 7176 0 7178 7497
mp 1571 3655 7498
intro 7499
gen 7500
mp 7174 7175 7501
intro 7502
dne 7503
intro 7504
intro 7505
gen 7506
gen 7507
gen 7508
mp 3424 7172 7509
intro 7510
imp 2631 89
all 7512
= 25 267
imp 7514 89
all 7515
imp 7516 89
imp 7517 433
= 2248 17
imp 7519 89
all 7520
imp 7521 89
imp 7522 191
imp 7523 89
imp 7518 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
spec 998 17 3655
spec 7529 5 7530
imp 1576 1877
= 2248 127
imp 7533 89
all 7534
imp 7535 89
imp 7536 191
imp 7537 89
imp 7532 7538
imp 7539 89
= 25 18
= 13 42
= 5 17
imp 7542 7543
spec 46 1 3655
spec 45 5 7545
spec 7544 17 7546
= 135 1
= 1 2157
refl 18
law 7550
subst 7549 18 112 3655 7551
mp 2627 3655 3655
intro 7553
intro 7554
mp 2630 3655 7555
intro 7556
dne 7557
spec 1878 5 3655
mp 2621 7559 3655
intro 7560
mp 1880 7558 7561
subst 7548 112 18 7552 7562
mp 7541 7547 7563
subst 7540 1 5 7564 3655
mp 2626 3655 7565
intro 7566
gen 7567
mp 7513 7531 7568
intro 7569
dne 7570
intro 7571
gen 7572
gen 7573
gen 7574
mp 3408 7511 7575
intro 7576
imp 1109 89
all 7578
spec 988 17 3655
* 3046 5
= 17 7581
imp 3385 89
all 7583
= 1207 17
imp 7585 89
all 7586
imp 7587 89
imp 7588 191
= 25 591
imp 7590 89
all 7591
imp 7592 89
= 1143 1004
imp 1257 1845
imp 7595 89
imp 7596 89
imp 7594 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7593 7611
imp 7612 89
imp 7589 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
spec 2151 127 3655
spec 7618 112 7619
* 3209 17
= 112 7621
+ 3179 1
= 7623 3060
imp 7624 89
all 7625
imp 7626 89
imp 7627 191
= 5572 3062
imp 7629 89
all 7630
imp 7631 89
= 5577 3072
= 1012 5684
imp 7634 89
all 7635
imp 7636 89
+ 5689 267
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 5681 7646
imp 7647 89
imp 7648 89
imp 247 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 5629
imp 7658 89
imp 7659 89
imp 7633 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7632 7674
imp 7675 89
imp 7628 7676
imp 7677 89
imp 7678 89
all 7679
+ 5537 1
= 7681 17
imp 7682 89
all 7683
imp 7684 89
imp 7685 191
= 25 3220
imp 7687 89
all 7688
imp 7689 89
= 1143 3101
= 1012 5866
imp 7692 89
all 7693
imp 7694 89
+ 5871 267
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 5863 7704
imp 7705 89
imp 7706 89
imp 247 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 1845
imp 7716 89
imp 7717 89
imp 7691 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7690 7732
imp 7733 89
imp 7686 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
spec 2151 3209 3655
spec 7739 3046 7740
* 3060 112
= 127 7742
= 267 1
* 635 17
* 7745 1
* 861 112
* 7747 5
= 7748 1
* 1 635
* 17 7750
* 5 861
* 112 7752
= 7753 1
* 5 3060
* 17 7755
* 3062 127
= 1 7757
* 3062 1
* 17 3062
* 112 7760
= 7759 7761
= 1 127
imp 1211 1571
imp 1257 2861
imp 7765 89
imp 7766 89
imp 1220 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 1218 7781
imp 7782 89
imp 7764 7783
imp 7784 89
imp 7339 4876
imp 7786 89
imp 7787 89
imp 1648 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
= 4936 795
imp 7797 89
all 7798
imp 7799 89
imp 7800 191
= 4439 1004
imp 7802 89
all 7803
imp 7804 89
= 4444 1229
imp 4481 1728
imp 7807 89
imp 7808 89
imp 7389 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7805 7826
imp 7827 89
imp 7801 7828
imp 7829 89
= 584 59
imp 7831 89
imp 7830 7832
imp 7833 89
imp 7834 89
imp 2278 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
= 3330 1155
imp 7844 89
all 7845
imp 7846 89
+ 1160 584
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 89
imp 1152 7856
imp 7857 89
imp 7858 89
imp 247 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
= 127 326
imp 7269 7868
imp 7867 7869
imp 7843 7870
+ 1586 1
= 7872 1004
imp 7873 89
all 7874
imp 7875 89
imp 7876 191
= 4545 1145
imp 7878 89
all 7879
imp 7880 89
= 4550 1258
v n19
= 169 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 924
all 7888
all 7889
* 4809 5
s 7891
= 1012 7892
imp 7893 89
all 7894
imp 7895 89
* 1 7892
+ 7897 267
= 17 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
imp 7905 89
imp 7890 7906
imp 7907 89
imp 7908 89
imp 247 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 4587 1728
imp 7918 89
imp 7919 89
imp 7917 7920
imp 7921 89
imp 7922 89
imp 7882 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7881 7937
imp 7938 89
imp 7877 7939
imp 7940 89
= 591 59
imp 7942 89
imp 7941 7943
imp 7944 89
imp 7945 89
imp 1294 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7339 4875
imp 1648 7955
imp 7954 7956
all 7957
+ 1267 1
= 7959 1145
imp 7960 89
all 7961
imp 7962 89
imp 7963 191
+ 1145 1
= 7965 1266
imp 7966 89
all 7967
imp 7968 89
+ 1258 112
= 7970 1221
v n20
= 169 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 924
all 7977
all 7978
* 4943 5
s 7980
= 1012 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 267
= 17 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
imp 7994 89
imp 7979 7995
imp 7996 89
imp 7997 89
imp 247 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
= 634 7892
imp 8007 89
all 8008
imp 8009 89
+ 7897 127
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 89
imp 7890 8019
imp 8020 89
imp 8021 89
imp 247 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 1728
imp 8031 89
imp 8032 89
imp 8006 8033
imp 8034 89
imp 8035 89
imp 7971 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 7969 8050
imp 8051 89
imp 7964 8052
imp 8053 89
imp 8054 2528
imp 8055 89
imp 8056 89
imp 2786 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 7830 2309
imp 2278 8066
imp 8065 8067
all 8068
all 8069
+ 1230 1
= 8071 584
imp 8072 89
all 8073
imp 8074 89
imp 8075 191
= 1214 1229
imp 8077 89
all 8078
imp 8079 89
= 1219 3685
v n21
= 169 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 924
all 8087
all 8088
s 7883
* 8090 5
s 8091
= 1012 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 267
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
imp 8105 89
imp 8089 8106
imp 8107 89
imp 8108 89
imp 247 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 2505
imp 8118 89
imp 8119 89
imp 8081 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8080 8134
imp 8135 89
imp 8076 8136
imp 8137 89
imp 8138 2528
imp 8139 89
imp 8140 89
imp 1204 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
= 7872 127
imp 8150 89
all 8151
imp 8152 89
imp 8153 191
= 128 1145
imp 8155 89
all 8156
imp 8157 89
= 1577 1258
imp 7917 2543
imp 8160 89
imp 8161 89
imp 8159 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8158 8176
imp 8177 89
imp 8154 8178
imp 8179 89
imp 8180 2309
imp 2226 8181
imp 8149 8182
all 8183
all 8184
all 8185
spec 2571 584 3655
spec 8186 267 8187
spec 8070 112 8188
spec 7958 17 8189
spec 7871 5 8190
mp 7796 8191 3655
mp 1040 8192 3655
mp 7785 8193 3655
refl 112
law 8195
subst 7763 112 69 8194 8196
* 3062 421
= 8198 1
* 5 3963
+ 5432 8200
= 1 7761
= 7761 1
+ 5 2327
* 17 8204
* 17 591
+ 17 8206
* 112 8207
= 8208 1
* 17 2327
+ 69 8210
* 112 8206
+ 421 8212
= 8213 1
+ 5432 8210
* 17 112
+ 8216 8212
+ 8216 1
= 8217 8218
= 8212 1
* 5432 584
* 8216 1
* 17 326
= 8222 8223
* 148 1
* 112 59
= 8225 8226
all 8227
spec 86 5 3655
spec 8228 17 8229
spec 8224 584 8230
* 69 584
* 421 591
* 1 591
= 8233 8234
= 326 2401
spec 66 17 3655
spec 8236 5 8237
refl 8232
law 8239
subst 8235 69 5432 8238 8240
= 1 8233
* 421 1
* 112 70
= 8243 8244
* 127 5
* 8246 1
* 127 59
= 8247 8248
all 8249
spec 86 17 3655
spec 8250 5 8251
spec 8245 584 8252
subst 8242 8232 8210 8253 8240
subst 8220 8232 8221 8241 8254
subst 8220 8221 8200 8231 8255
refl 8215
law 8257
subst 8219 8210 8200 8256 8258
+ 1 8212
= 8213 8260
refl 8211
law 8262
subst 8261 69 5432 8238 8263
subst 8214 8215 8201 8259 8264
* 112 25
+ 421 326
= 8266 8267
* 127 8
* 127 1
+ 8246 8270
= 8269 8271
all 8272
spec 74 17 3655
spec 8273 5 8274
spec 8268 2327 8275
subst 8209 8211 8201 8265 8276
= 7761 326
= 7760 1
+ 51 584
* 5 8280
+ 51 591
* 17 8282
= 8283 1
* 5 51
+ 8285 2327
* 17 51
+ 8287 8206
+ 1 8206
= 8288 8289
spec 53 5 3655
refl 8286
law 8292
subst 8290 8285 5 8291 8293
* 17 304
+ 8287 70
= 8295 8296
* 112 8
+ 148 326
= 8298 8299
all 8300
spec 74 5 3655
spec 8301 51 8302
spec 8297 584 8303
subst 8284 8286 8204 8294 8304
= 7760 70
+ 1 591
= 2756 8307
spec 15 584 3655
spec 8308 51 8309
refl 7755
law 8311
subst 8306 3060 8280 8310 8312
subst 8279 8281 8204 8305 8313
refl 7756
law 8315
subst 8278 7755 8204 8314 8316
subst 8203 8205 8201 8277 8317
subst 8202 7756 8201 8318 8316
* 8280 5432
* 8282 8216
= 8321 1
* 51 5432
* 584 5432
+ 8323 8324
* 51 8216
* 591 8216
+ 8326 8327
= 8328 1
+ 5432 8324
+ 8216 8327
= 8331 8218
= 8327 1
* 5 3801
* 17 3812
= 8335 70
* 591 1
= 8337 8234
spec 66 584 3655
spec 8338 17 8339
refl 8334
law 8341
subst 8336 3801 3963 8340 8342
* 2327 17
* 8206 1
* 17 8337
= 8345 8346
spec 8228 584 8229
spec 8347 17 8348
* 584 5
* 8350 17
* 591 17
* 8352 112
= 8353 2401
spec 8338 5 8339
refl 8351
law 8356
subst 8354 8350 2327 8355 8357
= 1 8353
* 8352 1
* 591 70
= 8360 8361
* 762 5
* 8363 1
* 762 59
= 8364 8365
all 8366
spec 86 584 3655
spec 8367 5 8368
spec 8362 17 8369
subst 8359 8351 8324 8370 8357
subst 8333 8351 8344 8358 8371
subst 8333 8344 8334 8349 8372
subst 8333 8334 8200 8343 8373
refl 8330
law 8375
subst 8332 8324 8200 8374 8376
+ 1 8327
= 8328 8378
spec 56 5432 3655
refl 8325
law 8381
subst 8379 8323 5432 8380 8382
subst 8329 8330 8201 8377 8383
* 8282 1
+ 55 8337
= 8385 8386
spec 5443 584 5444
spec 8387 5432 8388
subst 8322 8325 8201 8384 8389
* 8280 69
* 8282 421
= 8392 8385
refl 8391
law 8394
subst 8393 69 5432 8238 8395
* 1 421
= 8198 8397
* 3060 69
refl 8399
law 8400
subst 8398 3060 8280 8310 8401
subst 8199 8391 8320 8396 8402
subst 8199 8320 8201 8390 8403
subst 8199 8201 7756 8319 8404
subst 7762 69 112 8197 8405
refl 7742
law 8407
subst 7758 7742 7756 8406 8408
= 7753 326
= 7752 1
* 1 3209
= 7755 1
* 3060 5
* 3062 17
= 8415 1
= 1 7760
subst 8417 7755 8204 8314 8312
* 8280 5
* 8282 17
= 8420 1
+ 233 8350
+ 5431 8352
= 8423 1
+ 5 8350
+ 17 8352
= 8426 25
refl 8425
law 8428
subst 8427 8350 2327 8355 8429
+ 1 8352
= 8423 8431
refl 8422
law 8433
subst 8432 233 5 5436 8434
subst 8424 8425 8204 8430 8435
spec 8387 5 8388
subst 8421 8422 8204 8436 8437
= 8415 5409
refl 8414
law 8440
subst 8439 3060 8280 8310 8441
subst 8416 8419 8204 8438 8442
subst 8416 8204 7755 8418 8443
= 1 8415
imp 7218 2655
imp 2786 2663
imp 8447 89
imp 8448 89
imp 7248 8449
imp 8450 89
imp 8451 89
imp 7224 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 7223 8466
imp 8467 89
imp 8446 8468
imp 8469 89
= 7681 3062
imp 8471 89
all 8472
imp 8473 89
imp 8474 191
= 5667 3220
imp 8476 89
all 8477
imp 8478 89
= 5672 3101
imp 7715 5712
imp 8481 89
imp 8482 89
imp 8480 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8479 8497
imp 8498 89
imp 8475 8499
imp 8500 89
* 1 3060
= 8415 8502
imp 8501 8503
imp 8470 8504
imp 7288 1571
imp 7318 3722
imp 8507 89
imp 8508 89
imp 7294 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 7293 8523
imp 8524 89
imp 8506 8525
imp 8526 89
+ 3110 1
= 8528 3220
imp 8529 89
all 8530
imp 8531 89
imp 8532 191
= 5825 3109
imp 8534 89
all 8535
imp 8536 89
= 5830 3064
+ 4446 51
= 169 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 924
all 8544
all 8545
s 5674
* 8547 5
s 8548
= 1012 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 267
= 17 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
imp 8562 89
imp 8546 8563
imp 8564 89
imp 8565 89
imp 247 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 5894
imp 8575 89
imp 8576 89
imp 8538 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8537 8591
imp 8592 89
imp 8533 8593
imp 8594 89
* 3220 5
* 1 3062
= 8596 8597
imp 8595 8598
imp 8527 8599
all 8600
= 4936 112
imp 8602 89
all 8603
imp 8604 89
imp 8605 1571
= 113 1004
imp 8607 89
all 8608
imp 8609 89
= 1881 1229
imp 7389 1933
imp 8612 89
imp 8613 89
imp 8611 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8610 8628
imp 8629 89
imp 8606 8630
imp 8631 89
+ 3073 1
= 8633 3049
imp 8634 89
all 8635
imp 8636 89
imp 8637 191
= 3055 3072
imp 8639 89
all 8640
imp 8641 89
= 3061 3259
+ 4552 51
= 169 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 924
all 8649
all 8650
s 5856
* 8652 5
s 8653
= 1012 8654
imp 8655 89
all 8656
imp 8657 89
* 1 8654
+ 8659 267
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8658 8665
imp 8666 89
imp 8667 89
imp 8651 8668
imp 8669 89
imp 8670 89
imp 247 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 3140
imp 8680 89
imp 8681 89
imp 8643 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8642 8696
imp 8697 89
imp 8638 8698
imp 8699 89
* 3109 5
= 8701 3164
imp 8700 8702
imp 8632 8703
all 8704
all 8705
spec 3170 584 3655
spec 8706 267 8707
spec 8601 5 8708
spec 8505 1 8709
mp 7785 8710 3655
mp 7678 8711 3655
subst 8445 8414 8412 8712 8441
subst 8413 8414 7755 8444 8713
* 1 267
+ 1 8715
= 1 7755
* 1 4232
= 8281 1
+ 52 8715
+ 1 2327
= 8286 8721
spec 53 1 3655
refl 8720
law 8724
subst 8722 52 1 8723 8725
* 5 304
+ 8285 59
= 8727 8728
spec 74 1 3655
spec 73 51 8730
spec 8729 267 8731
subst 8719 8720 8716 8726 8732
= 7755 59
refl 8412
law 8735
subst 8734 3209 4232 4238 8736
subst 8413 8718 8716 8733 8737
subst 8717 8412 8716 8738 8736
= 7752 59
refl 7750
law 8741
subst 8740 635 4232 4264 8742
subst 8411 8718 8716 8733 8743
subst 8411 8716 8412 8739 8744
subst 8411 8412 7755 8714 8745
refl 7751
law 8747
subst 8410 7750 7755 8746 8748
subst 7754 7756 7742 8409 8749
* 17 267
* 1 8751
+ 5409 8752
= 1 7753
* 17 8716
* 112 8204
= 8756 1
* 17 8715
+ 70 8758
* 112 2327
+ 148 8760
= 8761 1
+ 5409 8758
+ 2464 8760
+ 2464 1
= 8764 8765
= 8760 1
* 5409 267
* 2464 1
* 5 326
= 8769 8770
spec 86 1 3655
spec 85 17 8772
spec 8771 267 8773
* 70 267
* 148 584
= 8776 3850
spec 8236 1 8237
refl 8775
law 8779
subst 8777 70 5409 8778 8780
= 1 8776
spec 8250 1 8251
spec 8227 267 8783
subst 8782 8775 8758 8784 8780
subst 8767 8775 8768 8781 8785
subst 8767 8768 8752 8774 8786
refl 8763
law 8788
subst 8766 8758 8752 8787 8789
+ 1 8760
= 8761 8791
refl 8759
law 8793
subst 8792 70 5409 8778 8794
subst 8762 8763 8753 8790 8795
spec 8273 1 8274
spec 8300 8715 8797
subst 8757 8759 8753 8796 8798
subst 8410 7750 8716 8744 8748
subst 7754 8755 8753 8799 8800
subst 8754 7751 8753 8801 8748
+ 17 8751
* 8803 1
* 112 584
+ 112 8805
* 8806 5
= 8807 1
* 8751 1
+ 70 8809
* 8805 5
+ 148 8811
= 8812 1
+ 5409 8809
+ 2464 8811
= 8815 8765
= 8811 1
* 267 1
* 17 8818
* 112 8350
= 8820 326
spec 3851 1 3852
refl 8819
law 8823
subst 8821 8818 8715 8822 8824
* 8805 1
* 112 3849
= 8826 8827
spec 8250 267 8251
spec 8828 1 8829
subst 8817 8819 8758 8825 8830
subst 8817 8758 8752 8787 8831
refl 8814
law 8833
subst 8816 8809 8752 8832 8834
+ 1 8811
= 8812 8836
refl 8810
law 8838
subst 8837 70 5409 8778 8839
subst 8813 8814 8753 8835 8840
* 8806 1
+ 326 8826
= 8842 8843
+ 127 5
* 8845 1
+ 8270 59
= 8846 8847
all 8848
spec 80 17 3655
spec 8849 8751 8850
spec 8844 1 8851
subst 8808 8810 8753 8841 8852
= 7748 64
= 7747 1
* 4232 17
* 8280 112
= 8857 1
* 267 17
+ 5431 8859
* 51 112
* 584 112
+ 8861 8862
= 8863 1
+ 17 8859
+ 112 8862
= 8866 113
spec 3851 17 3852
refl 8865
law 8869
subst 8867 8859 8751 8868 8870
+ 1 8862
= 8863 8872
spec 56 17 3655
refl 8860
law 8875
subst 8873 5431 17 8874 8876
subst 8864 8865 8803 8871 8877
* 8280 1
+ 55 3849
= 8879 8880
spec 5443 267 5444
spec 8881 17 8882
subst 8858 8860 8803 8878 8883
= 7747 2401
refl 7745
law 8886
subst 8885 635 4232 4264 8887
subst 8855 8856 8803 8884 8888
refl 7746
law 8890
subst 8854 7745 8803 8889 8891
subst 7749 8804 8753 8853 8892
subst 7749 8753 7751 8802 8893
subst 7749 7751 7742 8750 8894
* 1013 267
s 8896
+ 8897 1
= 8898 5539
imp 8899 89
all 8900
imp 8901 89
+ 5544 8896
= 17 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
imp 8910 89
imp 5536 8911
imp 8912 89
imp 8913 89
imp 247 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8595 7832
imp 8923 89
imp 8924 89
imp 5817 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
= 8633 3109
imp 8934 89
all 8935
imp 8936 89
imp 8937 191
+ 3109 1
= 8939 3072
imp 8940 89
all 8941
imp 8942 89
+ 3064 112
= 8944 3259
= 634 8549
imp 8946 89
all 8947
imp 8948 89
+ 8554 127
= 17 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8949 8955
imp 8956 89
imp 8957 89
imp 8546 8958
imp 8959 89
imp 8960 89
imp 247 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 1728
imp 8970 89
imp 8971 89
imp 8679 8972
imp 8973 89
imp 8974 89
imp 8945 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8943 8989
imp 8990 89
imp 8938 8991
imp 8992 89
imp 8993 7943
imp 8994 89
imp 8995 89
imp 3294 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
* 1153 584
s 9005
+ 9006 1
= 9007 3112
imp 9008 89
all 9009
imp 9010 89
+ 3117 9005
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 3108 9020
imp 9021 89
imp 9022 89
imp 247 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
* 7747 1
= 267 9032
imp 8501 9033
imp 9031 9034
imp 9004 9035
+ 3267 1
= 9037 3072
imp 9038 89
all 9039
imp 9040 89
imp 9041 191
+ 3072 1
= 9043 3101
imp 9044 89
all 9045
imp 9046 89
+ 3259 112
= 9048 3223
+ 7883 51
= 169 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 924
all 9055
all 9056
s 8539
* 9058 5
s 9059
= 1012 9060
imp 9061 89
all 9062
imp 9063 89
* 1 9060
+ 9065 267
= 17 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
imp 9073 89
imp 9057 9074
imp 9075 89
imp 9076 89
imp 247 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
= 634 8654
imp 9086 89
all 9087
imp 9088 89
+ 8659 127
= 17 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9089 9095
imp 9096 89
imp 9097 89
imp 8651 9098
imp 9099 89
imp 9100 89
imp 247 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 1728
imp 9110 89
imp 9111 89
imp 9085 9112
imp 9113 89
imp 9114 89
imp 9049 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9047 9129
imp 9130 89
imp 9042 9131
imp 9132 89
= 762 59
imp 9134 89
imp 9133 9135
imp 9136 89
imp 9137 89
imp 5626 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 8595 7831
imp 5817 9147
imp 9146 9148
all 9149
+ 3231 1
= 9151 3101
imp 9152 89
all 9153
imp 9154 89
imp 9155 191
+ 3101 1
= 9157 3064
imp 9158 89
all 9159
imp 9160 89
+ 3223 112
= 9162 5674
+ 7972 51
= 169 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 924
all 9169
all 9170
s 8644
* 9172 5
s 9173
= 1012 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 267
= 17 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
imp 9187 89
imp 9171 9188
imp 9189 89
imp 9190 89
imp 247 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
= 634 9060
imp 9200 89
all 9201
imp 9202 89
+ 9065 127
= 17 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 9203 9209
imp 9210 89
imp 9211 89
imp 9057 9212
imp 9213 89
imp 9214 89
imp 247 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 1728
imp 9224 89
imp 9225 89
imp 9199 9226
imp 9227 89
imp 9228 89
imp 9163 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9161 9243
imp 9244 89
imp 9156 9245
imp 9246 89
imp 9247 2528
imp 9248 89
imp 9249 89
imp 5709 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 8993 2309
imp 3294 9259
imp 9258 9260
all 9261
all 9262
+ 5682 1
= 9264 584
imp 9265 89
all 9266
imp 9267 89
imp 9268 191
= 1214 3259
imp 9270 89
all 9271
imp 9272 89
= 1219 5856
+ 8082 51
= 169 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 924
all 9280
all 9281
s 9050
* 9283 5
s 9284
= 1012 9285
imp 9286 89
all 9287
imp 9288 89
* 1 9285
+ 9290 267
= 17 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 89
imp 9282 9299
imp 9300 89
imp 9301 89
imp 247 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 2505
imp 9311 89
imp 9312 89
imp 9274 9313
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
imp 9324 89
all 9325
imp 9326 89
imp 9273 9327
imp 9328 89
imp 9269 9329
imp 9330 89
imp 9331 2528
imp 9332 89
imp 9333 89
imp 1204 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
= 9037 127
imp 9343 89
all 9344
imp 9345 89
imp 9346 191
= 128 3101
imp 9348 89
all 9349
imp 9350 89
= 1577 3223
imp 9085 2543
imp 9353 89
imp 9354 89
imp 9352 9355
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
imp 9366 89
all 9367
imp 9368 89
imp 9351 9369
imp 9370 89
imp 9347 9371
imp 9372 89
imp 9373 2309
imp 2226 9374
imp 9342 9375
all 9376
all 9377
all 9378
spec 2571 3060 3655
spec 9379 3209 9380
spec 9263 127 9381
spec 9150 7745 9382
spec 9036 1 9383
mp 8933 9384 3655
imp 583 924
all 9386
all 9387
s 3037
= 9007 9389
imp 9390 89
all 9391
imp 9392 89
* 1 9389
+ 9394 9005
= 17 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9393 9400
imp 9401 89
imp 9402 89
imp 9388 9403
imp 9404 89
imp 9405 89
imp 247 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
subst 4239 3209 4232 4238 4254
subst 4228 4232 3209 9415 4264
= 737 1155
imp 9417 89
all 9418
imp 9419 89
+ 1160 112
= 17 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 89
imp 1152 9429
imp 9430 89
imp 9431 89
imp 247 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
* 1153 112
s 9441
+ 9442 1
= 9443 2033
imp 9444 89
all 9445
imp 9446 89
+ 2038 9441
= 17 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9447 9453
imp 9454 89
imp 9455 89
imp 2030 9456
imp 9457 89
imp 9458 89
imp 247 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9440 9467
spec 984 267 3655
spec 9468 17 9469
mp 1040 9470 3655
subst 9414 635 3209 9416 9471
mp 8922 9385 9472
mp 7678 9473 3655
subst 7744 7746 7742 8895 9474
mp 7743 3655 9475
intro 9476
gen 9477
mp 7680 7741 9478
intro 9479
dne 9480
mp 7622 3655 9481
intro 9482
gen 9483
mp 7584 7620 9484
intro 9485
dne 9486
mp 7582 3655 9487
intro 9488
gen 9489
mp 7579 7580 9490
intro 9491
dne 9492
intro 9493
intro 9494
gen 9495
gen 9496
gen 9497
gen 9498
mp 3404 7577 9499
intro 9500
* 3046 17
= 9502 1
* 633 17
= 9504 1
* 5 371
= 9506 1
+ 1 5409
* 5 3049
= 1 9509
= 9509 1
* 1 7108
* 5 6107
= 9513 1
+ 52 5409
+ 8285 2464
+ 1 2464
= 9516 9517
refl 9515
law 9519
subst 9518 52 1 8723 9520
spec 8729 17 8731
subst 9514 9515 9508 9521 9522
= 9509 59
refl 3164
law 9525
subst 9524 3163 7108 7132 9526
subst 9511 9512 9508 9523 9527
subst 9510 3164 9508 9528 9526
= 9506 59
refl 3038
law 9531
subst 9530 168 7108 7149 9532
subst 9507 9512 9508 9523 9533
subst 9507 9508 3164 9529 9534
imp 1570 2655
imp 1613 2666
imp 9537 89
imp 9538 89
imp 1578 9539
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
imp 1576 9553
imp 9554 89
imp 9536 9555
imp 9556 89
imp 1758 191
imp 1795 1731
imp 9559 89
imp 9560 89
imp 1760 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 639 9575
imp 9576 89
imp 9558 9577
imp 9578 89
* 1 371
= 9504 9580
imp 9579 9581
imp 9557 9582
imp 3334 1571
imp 3364 2281
imp 9585 89
imp 9586 89
imp 3340 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 3339 9601
imp 9602 89
imp 9584 9603
imp 9604 89
s 861
+ 9606 1
= 9607 635
imp 9608 89
all 9609
imp 9610 89
imp 9611 191
= 1012 861
imp 9613 89
all 9614
imp 9615 89
= 6704 1153
= 1012 3498
imp 9618 89
all 9619
imp 9620 89
+ 3503 267
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 89
imp 3495 9630
imp 9631 89
imp 9632 89
imp 247 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 6744
imp 9642 89
imp 9643 89
imp 9617 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9616 9658
imp 9659 89
imp 9612 9660
imp 9661 89
* 1 633
= 1486 9663
imp 9662 9664
imp 9605 9665
all 9666
imp 6306 1571
= 113 591
imp 9669 89
all 9670
imp 9671 89
= 1881 1004
imp 1257 1933
imp 9674 89
imp 9675 89
imp 9673 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9672 9690
imp 9691 89
imp 9668 9692
imp 9693 89
+ 3432 1
= 9695 371
imp 9696 89
all 9697
imp 9698 89
imp 9699 191
= 2022 1621
= 1012 6207
imp 9702 89
all 9703
imp 9704 89
+ 6212 267
= 17 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9705 9711
imp 9712 89
imp 9713 89
imp 6204 9714
imp 9715 89
imp 9716 89
imp 247 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 2061
imp 9726 89
imp 9727 89
imp 9701 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 6301 9742
imp 9743 89
imp 9700 9744
imp 9745 89
= 1083 3038
imp 9746 9747
imp 9694 9748
all 9749
all 9750
spec 3044 112 3655
spec 9751 17 9752
spec 9667 5 9753
spec 9583 1 9754
mp 1954 9755 3655
= 1754 5
imp 9757 89
all 9758
imp 9759 89
imp 9760 1571
= 8 635
imp 9762 89
all 9763
imp 9764 89
= 1002 1013
imp 1075 1654
imp 9767 89
imp 9768 89
imp 1795 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9765 9786
imp 9787 89
imp 9761 9788
imp 9789 89
= 1 371
refl 168
law 9792
subst 9791 168 7108 7149 9793
subst 7134 7108 168 9794 7132
= 7 3046
imp 9796 89
all 9797
imp 9798 89
imp 9799 1571
+ 3046 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
+ 3062 112
= 9806 127
imp 5817 1654
imp 9808 89
imp 9809 89
imp 1368 9810
imp 9811 89
imp 9812 89
imp 9807 9813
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
imp 9805 9827
imp 9828 89
imp 9800 9829
imp 9830 89
= 1 633
subst 9832 371 6107 6130 4085
subst 6116 6107 371 9833 6112
subst 9831 3049 371 9834 3655
subst 9790 3163 168 9795 9835
mp 3036 9756 9836
subst 9505 3038 3164 9535 9837
+ 5 2464
= 1 9504
* 6107 5
* 6487 17
= 9842 1
+ 233 148
+ 5431 146
= 9845 1
+ 5 148
+ 17 146
= 9848 25
* 1 127
= 8270 9850
spec 66 112 3655
spec 9851 5 9852
refl 9847
law 9854
subst 9849 148 2464 9853 9855
+ 1 146
= 9845 9857
refl 9844
law 9859
subst 9858 233 5 5436 9860
subst 9846 9847 9839 9856 9861
* 6487 1
+ 55 8270
= 9863 9864
spec 5443 112 5444
spec 9865 5 9866
subst 9843 9844 9839 9862 9867
= 9504 5409
refl 3037
law 9870
subst 9869 371 6107 6130 9871
subst 9505 9841 9839 9868 9872
subst 9840 3037 9839 9873 9871
= 9502 5409
refl 3162
law 9876
subst 9875 3049 6107 6112 9877
subst 9503 9841 9839 9868 9878
subst 9503 9839 3037 9874 9879
subst 9503 3037 3164 9838 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 3171 9501 9887
intro 9888
imp 1875 89
imp 3826 89
imp 9891 7470
spec 1426 112 3655
spec 9892 17 9893
mp 9890 9894 3655
= 9504 9506
imp 1011 4384
imp 9897 89
imp 9898 89
imp 247 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
spec 988 127 3655
* 635 112
* 17 633
= 9911 9912
* 861 127
* 112 635
= 9914 9915
* 1048 267
* 127 861
= 9917 9918
= 69 193
imp 9920 89
all 9921
= 59 0
imp 9923 89
spec 198 59 3655
= 0 59
= 0 1
imp 9927 89
imp 317 9928
spec 189 0 3655
spec 9929 59 9930
= 304 148
imp 9932 89
all 9933
imp 9934 89
imp 317 9935
imp 565 9936
spec 324 5 3655
spec 9937 1 9938
= 737 1623
imp 9940 89
all 9941
imp 9942 89
+ 1628 112
= 17 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
imp 9951 89
imp 1620 9952
imp 9953 89
imp 9954 89
imp 247 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 317
spec 1836 584 3655
spec 9964 5 9965
mp 1930 9966 3655
mp 313 9939 9967
= 737 1050
imp 9969 89
all 9970
imp 9971 89
+ 1055 112
= 17 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9972 9978
imp 9979 89
imp 9980 89
imp 1047 9981
imp 9982 89
imp 9983 89
imp 247 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 317
spec 1836 112 3655
spec 9993 1 9994
mp 1109 9995 3655
mp 317 9968 9996
mp 321 9931 9997
= 1 69
refl 59
law 10000
subst 9999 59 0 3655 10001
mp 9926 9998 10002
intro 10003
mp 9924 9925 10004
* 1013 584
* 267 1048
= 10006 10007
* 10006 193
* 10007 193
= 10009 10010
* 1153 591
* 10012 193
* 584 1013
* 10014 193
= 10013 10015
= 10012 10014
imp 10016 10017
* 1621 762
* 10019 193
= 10020 221
= 10019 5
imp 10021 10022
all 10023
spec 229 10006 3655
spec 10024 10007 10025
spec 10018 1 10026
* 10012 1
* 10014 1
= 10028 10029
* 10012 421
= 10031 1
* 1013 8232
* 10007 69
* 1153 8233
= 10035 1
* 1013 112
* 1153 127
= 10038 1
* 1048 17
* 10040 5
* 10041 267
* 10037 17
* 10043 584
= 10044 1
* 5 8751
* 267 591
* 17 10047
* 5 10048
+ 10046 10049
* 10014 421
= 1 10051
= 10051 1
+ 267 10047
* 10054 5432
* 584 762
+ 584 10056
* 10057 8216
= 10058 1
* 267 5432
* 10047 5432
+ 10060 10061
* 584 8216
* 10056 8216
+ 10063 10064
= 10065 1
+ 10046 10061
* 17 8805
+ 10068 10064
+ 10068 1
= 10069 10070
= 10064 1
* 5 8206
* 267 10073
* 112 762
* 17 10075
* 584 10076
= 10077 1
* 267 8206
* 5 10079
* 584 10075
* 17 10081
= 10082 70
= 10081 1
* 8751 591
spec 8828 591 8829
* 8859 591
* 8862 762
* 1 762
= 10088 10089
refl 10087
law 10091
subst 10090 8859 8751 8868 10092
= 1 10088
* 8862 1
* 584 326
= 10095 10096
* 591 5
* 10098 1
* 591 59
= 10099 10100
all 10101
spec 86 267 3655
spec 10102 17 10103
spec 10097 591 10104
subst 10094 10087 10079 10105 10092
subst 10084 10087 10085 10093 10106
subst 10084 10085 10048 10086 10107
refl 10080
law 10109
subst 10083 10079 10048 10108 10110
* 268 8206
* 3963 1
* 17 3849
= 10113 10114
spec 8228 267 8229
spec 10115 8206 10116
* 3836 8206
* 3801 10075
* 1 10075
= 10119 10120
refl 10118
law 10122
subst 10121 3836 268 3853 10123
= 1 10119
* 3801 1
* 584 70
= 10126 10127
spec 10102 5 10103
spec 10128 8206 10129
subst 10125 10118 10074 10130 10123
subst 10078 10118 10112 10124 10131
subst 10078 10112 10080 10117 10132
subst 10078 10080 10049 10111 10133
* 591 5432
* 267 10135
* 762 8216
* 584 10137
= 10138 3849
= 10137 1
* 5 8352
* 762 112
* 17 10142
= 10143 70
* 762 1
= 10145 10089
spec 66 591 3655
spec 10146 17 10147
refl 10141
law 10149
subst 10144 8352 8206 10148 10150
* 830 17
* 17 762
* 10153 1
* 17 10145
= 10154 10155
spec 8228 591 8229
spec 10156 17 10157
* 10098 17
* 4150 112
= 10160 2401
spec 10146 5 10147
refl 10159
law 10163
subst 10161 10098 830 10162 10164
= 1 10160
* 4150 1
* 762 70
= 10167 10168
* 795 5
* 10170 1
* 795 59
= 10171 10172
all 10173
spec 86 591 3655
spec 10174 5 10175
spec 10169 17 10176
subst 10166 10159 10135 10177 10164
subst 10140 10159 10152 10165 10178
subst 10140 10152 10141 10158 10179
subst 10140 10141 10073 10151 10180
refl 10136
law 10182
subst 10139 10135 10073 10181 10183
* 10056 1
* 584 10145
= 10185 10186
spec 10102 591 10103
spec 10187 5432 10188
subst 10072 10136 10074 10184 10189
subst 10072 10074 10049 10134 10190
refl 10067
law 10192
subst 10071 10061 10049 10191 10193
+ 1 10064
= 10065 10195
= 10063 1
* 5 8859
* 17 8862
= 10199 70
refl 10198
law 10201
subst 10200 8859 8751 8868 10202
* 268 17
spec 10115 17 10116
* 3836 17
* 3801 112
= 10207 2401
refl 10206
law 10209
subst 10208 3836 268 3853 10210
= 1 10207
spec 10128 17 10129
subst 10212 10206 10060 10213 10210
subst 10197 10206 10204 10211 10214
subst 10197 10204 10198 10205 10215
subst 10197 10198 10046 10203 10216
refl 10062
law 10218
subst 10196 10060 10046 10217 10219
subst 10066 10067 10050 10194 10220
* 10057 1
+ 3849 10185
= 10222 10223
* 4334 1
+ 8337 59
= 10225 10226
all 10227
spec 80 267 3655
spec 10228 10047 10229
spec 10224 5432 10230
subst 10059 10062 10050 10221 10231
* 10054 69
* 10057 421
= 10234 10222
refl 10233
law 10236
subst 10235 69 5432 8238 10237
= 10051 8397
= 10014 1
* 267 8282
+ 51 762
* 584 10242
= 10243 1
* 267 51
+ 10245 10047
* 584 51
+ 10247 10056
+ 1 10056
= 10248 10249
spec 53 267 3655
refl 10246
law 10252
subst 10250 10245 267 10251 10253
* 584 304
+ 10247 3849
= 10255 10256
* 591 8
+ 10098 8337
= 10258 10259
all 10260
spec 74 267 3655
spec 10261 51 10262
spec 10257 591 10263
subst 10244 10246 10054 10254 10264
= 10014 3849
= 1013 1
+ 1 762
= 3678 10268
spec 15 591 3655
spec 10269 51 10270
= 1 3220
= 3220 1
s 5193
+ 762 0
s 10275
= 10276 193
add0 591
law 10278
refl 10274
law 10280
subst 10277 5193 591 10279 10281
addS 591 0
law 10283
subst 10273 10274 1048 10282 10284
refl 3062
law 10286
subst 10272 3062 1048 10285 10287
subst 10267 3062 8282 10271 10288
refl 10007
law 10290
subst 10266 1048 8282 10289 10291
subst 10240 10241 10054 10265 10292
refl 10034
law 10294
subst 10239 10007 10054 10293 10295
subst 10053 10233 10055 10238 10296
subst 10053 10055 10050 10232 10297
subst 10052 10034 10050 10298 10295
+ 5432 10073
* 10300 267
+ 8216 10076
* 10302 584
= 10303 1
* 5432 267
* 10073 267
+ 10305 10306
* 8216 584
* 10076 584
+ 10308 10309
= 10310 1
+ 10046 10306
+ 10068 10309
= 10313 10070
= 10309 1
* 8206 267
* 5 10316
* 10075 584
* 17 10318
= 10319 70
= 10318 1
* 591 267
* 17 10322
* 762 584
* 112 10324
= 10325 326
spec 10146 267 10147
refl 10323
law 10328
subst 10326 10322 10047 10327 10329
* 10075 1
* 112 10145
= 10331 10332
spec 8250 591 8251
spec 10333 267 10334
subst 10321 10323 10048 10330 10335
refl 10317
law 10337
subst 10320 10316 10048 10336 10338
* 10076 1
* 17 10331
= 10340 10341
spec 8228 8206 8229
spec 10342 267 10343
subst 10315 10317 10049 10339 10344
refl 10312
law 10346
subst 10314 10306 10049 10345 10347
+ 1 10309
= 10310 10349
spec 8224 267 8230
refl 10307
law 10352
subst 10350 10305 10046 10351 10353
subst 10311 10312 10050 10348 10354
* 10302 1
+ 8222 10340
= 10356 10357
* 112 127
+ 10359 5
* 10360 1
* 10359 1
+ 10362 59
= 10361 10363
all 10364
spec 80 5432 3655
spec 10365 10073 10366
spec 10358 267 10367
subst 10304 10307 10050 10355 10368
= 10044 3850
= 10043 1
* 8207 5
+ 112 10075
* 10373 17
= 10374 1
* 8206 5
+ 69 10376
* 10075 17
+ 421 10378
= 10379 1
+ 5432 10376
+ 8216 10378
= 10382 8218
= 10378 1
* 17 830
* 112 10153
= 10386 1
* 5432 591
spec 8224 591 8230
* 69 591
* 421 762
= 10391 10089
refl 10390
law 10393
subst 10392 69 5432 8238 10394
= 1 10391
spec 8245 591 8252
subst 10396 10390 10385 10397 10394
subst 10387 10390 10388 10395 10398
subst 10387 10388 10073 10389 10399
* 17 10098
* 112 4150
= 10402 326
refl 10401
law 10404
subst 10403 10098 830 10162 10405
spec 10333 5 10334
subst 10384 10401 10385 10406 10407
subst 10384 10385 10073 10400 10408
refl 10381
law 10410
subst 10383 10376 10073 10409 10411
+ 1 10378
= 10379 10413
refl 10377
law 10415
subst 10414 69 5432 8238 10416
subst 10380 10381 10300 10412 10417
* 10373 1
+ 326 10331
= 10419 10420
spec 8849 8206 8850
spec 10421 5 10422
subst 10375 10377 10300 10418 10423
= 10043 5409
= 10037 1
* 10242 112
= 10427 1
+ 8861 10142
= 10429 1
+ 112 10142
= 10431 113
refl 8426
law 10433
subst 10432 8352 8206 10148 10434
+ 1 10142
= 10429 10436
refl 8423
law 10438
subst 10437 5431 17 8874 10439
subst 10430 8426 8207 10435 10440
* 10242 1
+ 55 10145
= 10442 10443
spec 5443 591 5444
spec 10444 17 10445
subst 10428 8423 8207 10441 10446
= 10037 2401
refl 10040
law 10449
subst 10448 1048 8282 10289 10450
subst 10426 8420 8207 10447 10451
refl 10041
law 10453
subst 10425 10040 8207 10452 10454
subst 10371 10372 10300 10424 10455
refl 10042
law 10457
subst 10370 10041 10300 10456 10458
subst 10045 10301 10050 10369 10459
subst 10045 10050 10034 10299 10460
= 1 10044
* 1621 267
s 10463
+ 10464 1
= 10465 1699
imp 10466 89
all 10467
imp 10468 89
+ 1704 10463
= 17 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10469 10475
imp 10476 89
imp 10477 89
imp 1696 10478
imp 10479 89
imp 10480 89
imp 247 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
* 1586 584
s 10490
+ 10491 1
= 10492 1770
imp 10493 89
all 10494
imp 10495 89
+ 1775 10490
= 17 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10504 89
imp 1767 10505
imp 10506 89
imp 10507 89
imp 247 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
+ 1048 127
= 10517 1013
+ 2031 1
= 10519 1013
imp 10520 89
all 10521
imp 10522 89
= 267 0
imp 10523 10524
= 4145 1153
imp 10526 89
all 10527
imp 10528 89
= 4705 1267
= 1012 4819
imp 10531 89
all 10532
imp 10533 89
+ 4824 267
= 17 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10534 10540
imp 10541 89
imp 10542 89
imp 4816 10543
imp 10544 89
imp 10545 89
imp 247 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
* 59 795
= 10555 17
imp 10556 89
imp 1109 10557
imp 10558 89
imp 10559 89
imp 4741 10560
imp 10561 89
imp 10562 89
imp 10554 10563
imp 10564 89
imp 10565 89
imp 10530 10566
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
imp 10529 10580
imp 10581 89
imp 10525 10582
imp 10583 89
+ 1697 1
= 10585 1153
imp 10586 89
all 10587
imp 10588 89
= 584 0
imp 10589 10590
= 4162 1621
imp 10592 89
all 10593
imp 10594 89
= 4807 1230
= 1012 4953
imp 10597 89
all 10598
imp 10599 89
+ 4958 267
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10600 10606
imp 10607 89
imp 10608 89
imp 4950 10609
imp 10610 89
imp 10611 89
imp 247 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
* 59 1004
= 10621 17
imp 10622 89
imp 1109 10623
imp 10624 89
imp 10625 89
imp 4844 10626
imp 10627 89
imp 10628 89
imp 10620 10629
imp 10630 89
imp 10631 89
imp 10596 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10595 10646
imp 10647 89
imp 10591 10648
imp 10649 89
+ 1013 267
= 10651 1153
* 1267 591
s 10653
+ 10654 1
= 10655 3498
imp 10656 89
all 10657
imp 10658 89
+ 3503 10653
= 17 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10659 10665
imp 10666 89
imp 10667 89
imp 3495 10668
imp 10669 89
imp 10670 89
imp 247 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
* 10037 1
* 10680 584
= 10681 10038
imp 9907 10682
imp 10516 10683
imp 10679 10684
imp 10652 10685
imp 10650 10686
+ 1768 1
= 10688 1621
imp 10689 89
all 10690
imp 10691 89
= 591 0
imp 10692 10693
= 4936 1586
imp 10695 89
all 10696
imp 10697 89
= 4941 3488
= 169 8090
imp 10700 89
all 10701
imp 10702 89
imp 10703 924
all 10704
all 10705
s 4809
* 10707 5
s 10708
= 1012 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 267
= 17 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
imp 10722 89
imp 10706 10723
imp 10724 89
imp 10725 89
imp 247 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
* 59 1145
= 10735 17
imp 10736 89
imp 1109 10737
imp 10738 89
imp 10739 89
imp 4978 10740
imp 10741 89
imp 10742 89
imp 10734 10743
imp 10744 89
imp 10745 89
imp 10699 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10698 10760
imp 10761 89
imp 10694 10762
imp 10763 89
+ 1153 584
= 10765 1621
* 1230 762
s 10767
+ 10768 1
= 10769 6207
imp 10770 89
all 10771
imp 10772 89
+ 6212 10767
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 89
imp 6204 10782
imp 10783 89
imp 10784 89
imp 247 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
* 59 591
= 10794 10463
imp 9440 10795
imp 3523 10796
imp 10793 10797
imp 10766 10798
imp 10764 10799
all 10800
+ 3496 1
= 10802 1586
imp 10803 89
all 10804
imp 10805 89
= 762 0
imp 10806 10807
= 7872 1267
imp 10809 89
all 10810
imp 10811 89
+ 3488 112
= 10813 4454
s 7972
= 169 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 924
all 10820
all 10821
s 4943
* 10823 5
s 10824
= 1012 10825
imp 10826 89
all 10827
imp 10828 89
* 1 10825
+ 10830 267
= 17 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10829 10836
imp 10837 89
imp 10838 89
imp 10822 10839
imp 10840 89
imp 10841 89
imp 247 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
= 634 10709
imp 10851 89
all 10852
imp 10853 89
+ 10714 127
= 17 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10854 10860
imp 10861 89
imp 10862 89
imp 10706 10863
imp 10864 89
imp 10865 89
imp 247 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
* 59 1266
= 10875 17
imp 10876 89
imp 1109 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 89
imp 10850 10883
imp 10884 89
imp 10885 89
imp 10814 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10812 10900
imp 10901 89
imp 10808 10902
imp 10903 89
+ 1621 591
= 10905 1586
= 1012 4716
imp 10907 89
all 10908
imp 10909 89
+ 4721 267
= 17 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10910 10916
imp 10917 89
imp 10918 89
imp 4713 10919
imp 10920 89
imp 10921 89
imp 247 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 9963 1296
imp 6232 10931
imp 10930 10932
imp 10906 10933
imp 10904 10934
all 10935
all 10936
+ 6205 1
= 10938 1267
imp 10939 89
all 10940
imp 10941 89
= 795 0
imp 10942 10943
= 7959 1230
imp 10945 89
all 10946
imp 10947 89
+ 4454 112
= 10949 4560
s 8082
= 169 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 924
all 10956
all 10957
s 8090
* 10959 5
s 10960
= 1012 10961
imp 10962 89
all 10963
imp 10964 89
* 1 10961
+ 10966 267
= 17 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 10965 10972
imp 10973 89
imp 10974 89
imp 10958 10975
imp 10976 89
imp 10977 89
imp 247 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
= 634 10825
imp 10987 89
all 10988
imp 10989 89
+ 10830 127
= 17 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
imp 10998 89
imp 10822 10999
imp 11000 89
imp 11001 89
imp 247 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
* 59 1229
= 11011 17
imp 11012 89
imp 1109 11013
imp 11014 89
imp 11015 89
imp 11010 11016
imp 11017 89
imp 11018 89
imp 10986 11019
imp 11020 89
imp 11021 89
imp 10950 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 10948 11036
imp 11037 89
imp 10944 11038
imp 11039 89
imp 1109 10556
imp 4741 11041
imp 10554 11042
imp 10530 11043
imp 11040 11044
all 11045
all 11046
all 11047
+ 4714 1
= 11049 1230
imp 11050 89
all 11051
imp 11052 89
imp 11053 1212
= 8071 3488
imp 11055 89
all 11056
imp 11057 89
+ 4560 112
= 11059 4809
v n22
s 11061
= 169 11062
imp 11063 89
all 11064
imp 11065 89
imp 11066 924
all 11067
all 11068
s 10815
* 11070 5
s 11071
= 1012 11072
imp 11073 89
all 11074
imp 11075 89
* 1 11072
+ 11077 267
= 17 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11076 11083
imp 11084 89
imp 11085 89
imp 11069 11086
imp 11087 89
imp 11088 89
imp 247 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
= 634 10961
imp 11098 89
all 11099
imp 11100 89
+ 10966 127
= 17 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11101 11107
imp 11108 89
imp 11109 89
imp 10958 11110
imp 11111 89
imp 11112 89
imp 247 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 1300
imp 11122 89
imp 11123 89
imp 11097 11124
imp 11125 89
imp 11126 89
imp 11060 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11058 11141
imp 11142 89
imp 11054 11143
imp 11144 89
imp 4844 1553
imp 10620 11146
imp 10596 11147
imp 11145 11148
all 11149
all 11150
all 11151
all 11152
+ 4817 1
= 11154 584
imp 11155 89
all 11156
imp 11157 89
imp 11158 1212
= 1214 4454
imp 11160 89
all 11161
imp 11162 89
= 1219 4943
v n23
s 11165
= 169 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 924
all 11171
all 11172
s 10951
* 11174 5
s 11175
= 1012 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 267
= 17 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
imp 11189 89
imp 11173 11190
imp 11191 89
imp 11192 89
imp 247 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 1303
imp 11202 89
imp 11203 89
imp 11164 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11163 11218
imp 11219 89
imp 11159 11220
imp 11221 89
= 1143 3488
imp 10734 1554
imp 11223 11224
imp 11222 11225
all 11226
all 11227
all 11228
all 11229
all 11230
spec 1563 1013 3655
spec 11231 1048 11232
spec 11153 267 11233
spec 11048 127 11234
spec 10937 10037 11235
spec 10801 10040 11236
spec 10687 5 11237
mp 10584 11238 3655
= 10651 1
+ 591 127
s 11241
+ 762 267
s 11243
= 11244 193
refl 11242
law 11246
subst 11245 11241 762 3655 11247
+ 127 591
+ 51 11249
= 1 11244
= 11244 1
+ 11249 51
+ 267 762
+ 11254 51
= 11255 1
+ 127 8282
spec 6500 591 6506
+ 127 3062
+ 267 3220
= 11260 2248
refl 11259
law 11262
subst 11261 3062 8282 10271 11263
+ 11254 1
+ 267 3678
= 11265 11266
+ 4320 1
= 11268 6501
all 11269
spec 23 127 3655
spec 11270 591 11271
spec 11267 51 11272
subst 11256 11259 11257 11264 11273
subst 11256 11257 11250 11258 11274
s 11249
= 1 11255
+ 11249 0
s 11278
+ 11254 0
s 11280
= 11281 193
add0 11249
law 11283
refl 11279
law 11285
subst 11282 11278 11249 11284 11286
addS 11249 0
law 11288
subst 11256 11279 11276 11287 11289
refl 11253
law 11291
subst 11277 11253 11276 11290 11292
spec 10269 127 10270
subst 11245 11241 11249 11294 11247
subst 11252 11276 11253 11293 11295
subst 11252 11253 11250 11275 11296
subst 11251 11242 11250 11297 11247
+ 8282 127
+ 10242 267
= 11300 1
+ 51 11241
+ 51 11243
= 11303 304
refl 11302
law 11305
subst 11304 11241 11249 11294 11306
+ 10242 1
+ 51 3678
= 11308 11309
+ 5423 1
+ 51 8
= 11311 11312
all 11313
spec 23 51 3655
spec 11314 591 11315
spec 11310 127 11316
subst 11301 11302 11250 11307 11317
= 10651 6491
refl 10517
law 11320
subst 11319 1048 8282 10289 11321
subst 11240 11299 11250 11318 11322
subst 11240 11250 11242 11298 11323
subst 11240 11242 1013 11248 11324
mp 10518 11239 11325
= 3330 1588
imp 11327 89
all 11328
imp 11329 89
+ 1593 584
= 17 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11330 11336
imp 11337 89
imp 11338 89
imp 1585 11339
imp 11340 89
imp 11341 89
imp 247 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
= 737 1269
imp 11351 89
all 11352
imp 11353 89
+ 1274 112
= 17 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 11354 11360
imp 11361 89
imp 11362 89
imp 1265 11363
imp 11364 89
imp 11365 89
imp 247 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
* 1267 112
s 11375
+ 11376 1
= 11377 3498
imp 11378 89
all 11379
imp 11380 89
+ 3503 11375
= 17 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11381 11387
imp 11388 89
imp 11389 89
imp 3495 11390
imp 11391 89
imp 11392 89
imp 247 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11374 11401
spec 984 762 3655
spec 11402 112 11403
mp 11350 11404 3655
mp 10516 11326 11405
= 737 1588
imp 11407 89
all 11408
imp 11409 89
+ 1593 112
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11410 11416
imp 11417 89
imp 11418 89
imp 1585 11419
imp 11420 89
imp 11421 89
imp 247 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
* 1586 112
s 11431
+ 11432 1
= 11433 1770
imp 11434 89
all 11435
imp 11436 89
+ 1775 11431
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 89
imp 1767 11446
imp 11447 89
imp 11448 89
imp 247 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11430 11457
spec 984 591 3655
spec 11458 17 11459
mp 1906 11460 3655
mp 10489 11406 11461
mp 1075 11462 3655
subst 10462 10042 10037 11463 10458
subst 10039 10042 10034 10461 11464
* 1153 1
= 10035 11466
= 11241 762
imp 7288 10590
imp 3719 10626
imp 11470 89
imp 11471 89
imp 7318 11472
imp 11473 89
imp 11474 89
imp 7294 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 7293 11489
imp 11490 89
imp 11469 11491
imp 11492 89
imp 7800 10693
imp 4481 10740
imp 11495 89
imp 11496 89
imp 7389 11497
imp 11498 89
imp 11499 89
imp 7806 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 7805 11514
imp 11515 89
imp 11494 11516
imp 11517 89
= 11243 795
= 1207 1269
imp 11520 89
all 11521
imp 11522 89
+ 1274 591
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11523 11529
imp 11530 89
imp 11531 89
imp 1265 11532
imp 11533 89
imp 11534 89
imp 247 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
* 326 591
= 11544 127
imp 9907 11545
imp 11350 11546
imp 11543 11547
imp 11519 11548
imp 11518 11549
imp 7876 10807
imp 4587 10880
imp 11552 89
imp 11553 89
imp 7917 11554
imp 11555 89
imp 11556 89
imp 7882 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 7881 11571
imp 11572 89
imp 11551 11573
imp 11574 89
+ 795 584
= 11576 1004
= 4145 1232
imp 11578 89
all 11579
imp 11580 89
+ 1237 762
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 1228 11590
imp 11591 89
imp 11592 89
imp 247 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
= 1295 267
imp 9440 11602
imp 1294 11603
imp 11601 11604
imp 11577 11605
imp 11575 11606
all 11607
imp 7963 10943
imp 8030 11016
imp 11610 89
imp 11611 89
imp 8006 11612
imp 11613 89
imp 11614 89
imp 7971 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 7969 11629
imp 11630 89
imp 11609 11631
imp 11632 89
+ 1004 591
= 11634 1145
imp 9963 10556
imp 2786 11636
imp 7248 11637
imp 11635 11638
imp 11633 11639
all 11640
all 11641
= 8071 1266
imp 11643 89
all 11644
imp 11645 89
= 1004 0
imp 11646 11647
+ 1266 1
= 11649 1229
imp 11650 89
all 11651
imp 11652 89
+ 1221 112
= 11654 3685
= 634 7981
imp 11656 89
all 11657
imp 11658 89
+ 7986 127
= 17 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11659 11665
imp 11666 89
imp 11667 89
imp 7979 11668
imp 11669 89
imp 11670 89
imp 247 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
* 59 1258
= 11680 17
imp 11681 89
imp 1109 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
imp 11687 89
imp 8117 11688
imp 11689 89
imp 11690 89
imp 11655 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11653 11705
imp 11706 89
imp 11648 11707
imp 11708 89
imp 1109 10622
imp 3719 11710
imp 7318 11711
imp 7294 11712
imp 11709 11713
all 11714
all 11715
all 11716
+ 3488 1
= 11718 1229
imp 11719 89
all 11720
imp 11721 89
imp 11722 1212
+ 1229 1
= 11724 1258
imp 11725 89
all 11726
imp 11727 89
+ 3685 112
= 11729 4446
= 169 11061
imp 11731 89
all 11732
imp 11733 89
imp 11734 924
all 11735
all 11736
* 10815 5
s 11738
= 1012 11739
imp 11740 89
all 11741
imp 11742 89
* 1 11739
+ 11744 267
= 17 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11743 11750
imp 11751 89
imp 11752 89
imp 11737 11753
imp 11754 89
imp 11755 89
imp 247 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
= 634 8092
imp 11765 89
all 11766
imp 11767 89
+ 8097 127
= 17 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11768 11774
imp 11775 89
imp 11776 89
imp 8089 11777
imp 11778 89
imp 11779 89
imp 247 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 1300
imp 11789 89
imp 11790 89
imp 11764 11791
imp 11792 89
imp 11793 89
imp 11730 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11728 11808
imp 11809 89
imp 11723 11810
imp 11811 89
imp 4481 1553
imp 7389 11813
imp 7806 11814
imp 11812 11815
all 11816
all 11817
all 11818
all 11819
+ 4454 1
= 11821 584
imp 11822 89
all 11823
imp 11824 89
imp 11825 1212
= 1214 1221
imp 11827 89
all 11828
imp 11829 89
= 1219 4552
= 169 11165
imp 11832 89
all 11833
imp 11834 89
imp 11835 924
all 11836
all 11837
* 10951 5
s 11839
= 1012 11840
imp 11841 89
all 11842
imp 11843 89
* 1 11840
+ 11845 267
= 17 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11844 11851
imp 11852 89
imp 11853 89
imp 11838 11854
imp 11855 89
imp 11856 89
imp 247 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 1303
imp 11866 89
imp 11867 89
imp 11831 11868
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
imp 11879 89
all 11880
imp 11881 89
imp 11830 11882
imp 11883 89
imp 11826 11884
imp 11885 89
= 1143 1258
imp 7917 1554
imp 11887 11888
imp 11886 11889
all 11890
all 11891
all 11892
all 11893
all 11894
spec 1563 762 3655
spec 11895 591 11896
spec 11820 584 11897
spec 11717 127 11898
spec 11642 112 11899
spec 11608 17 11900
spec 11550 5 11901
mp 11493 11902 3655
mp 11468 11903 3655
mp 11350 11904 3655
mp 1906 11905 3655
mp 1075 11906 3655
refl 10033
law 11908
subst 11467 8232 112 11907 11909
subst 10036 10037 10034 11465 11910
* 17 10056
* 5 11912
+ 8200 11913
= 1 10035
* 10242 8200
+ 51 795
* 112 591
* 17 11918
* 11917 11919
= 11920 1
* 51 8200
* 762 8200
+ 11922 11923
* 51 11919
* 795 11919
+ 11925 11926
= 11927 1
+ 8200 11923
+ 11919 11926
+ 11919 1
= 11930 11931
= 11926 1
* 762 3963
* 5 11934
* 795 11918
* 17 11936
= 11937 70
= 11936 1
* 17 10324
* 795 591
* 112 11941
= 11942 326
* 795 1
* 1 795
= 11944 11945
spec 66 762 3655
spec 11946 584 11947
refl 11940
law 11949
subst 11943 10324 10056 11948 11950
* 10153 584
* 112 795
* 11953 1
* 112 11944
= 11954 11955
spec 8250 762 8251
spec 11956 584 11957
* 4150 584
* 795 112
* 11960 591
= 11961 8234
spec 11946 17 11947
refl 11959
law 11964
subst 11962 4150 10153 11963 11965
= 1 11961
* 11960 1
* 795 326
= 11968 11969
* 1004 5
* 11971 1
* 1004 59
= 11972 11973
all 11974
spec 86 762 3655
spec 11975 17 11976
spec 11970 584 11977
subst 11967 11959 11934 11978 11965
subst 11939 11959 11952 11966 11979
subst 11939 11952 11940 11958 11980
subst 11939 11940 11912 11951 11981
refl 11935
law 11983
subst 11938 11934 11912 11982 11984
* 2371 3963
* 17 795
* 11987 1
* 17 11944
= 11988 11989
spec 8228 762 8229
spec 11990 3963 11991
* 8363 3963
* 4167 11918
* 1 11918
= 11994 11995
spec 11946 5 11947
refl 11993
law 11998
subst 11996 8363 2371 11997 11999
= 1 11994
* 4167 1
* 795 70
= 12002 12003
spec 11975 5 11976
spec 12004 3963 12005
subst 12001 11993 11923 12006 11999
subst 11933 11993 11986 12000 12007
subst 11933 11986 11935 11992 12008
subst 11933 11935 11913 11985 12009
refl 11929
law 12011
subst 11932 11923 11913 12010 12012
+ 1 11926
= 11927 12014
spec 56 8200 3655
refl 11924
law 12017
subst 12015 11922 8200 12016 12018
subst 11928 11929 11914 12013 12019
* 11917 1
+ 55 11944
= 12021 12022
spec 5443 762 5444
spec 12023 8200 12024
subst 11921 11924 11914 12020 12025
* 10242 8232
* 11917 8233
= 12028 12021
= 8233 1
subst 12030 8221 8200 8231 8241
refl 12027
law 12032
subst 12029 8232 8200 12031 12033
* 1 8233
= 10035 12035
= 1153 1
+ 1 795
= 4439 12038
spec 15 762 3655
spec 12039 51 12040
= 1 3109
= 3109 1
+ 795 0
s 12044
= 12045 193
add0 762
law 12047
refl 10276
law 12049
subst 12046 10275 762 12048 12050
addS 762 0
law 12052
subst 12043 10276 1013 12051 12053
refl 3220
law 12055
subst 12042 3220 1013 12054 12056
subst 12037 3220 10242 12041 12057
subst 12036 1013 10242 12058 11909
subst 10036 12027 11916 12034 12059
subst 10036 11916 11914 12026 12060
subst 11915 10033 11914 12061 11909
* 10057 5432
* 591 795
+ 591 12064
* 12065 8216
= 12066 1
* 10056 5432
+ 8324 12068
* 12064 8216
+ 8327 12070
= 12071 1
+ 8200 12068
+ 11919 12070
= 12074 11931
= 12070 1
* 5 10153
* 584 12077
* 17 11953
* 591 12079
= 12080 1
* 584 10153
* 5 12082
* 591 11953
* 17 12084
= 12085 70
= 12084 1
* 3963 762
* 11918 1
* 112 8337
= 12089 12090
spec 8250 584 8251
spec 12091 762 12092
* 3801 762
* 3812 795
= 12095 11945
refl 12094
law 12097
subst 12096 3801 3963 8340 12098
= 1 12095
* 3812 1
* 591 326
= 12101 12102
spec 8367 17 8368
spec 12103 762 12104
subst 12100 12094 12082 12105 12098
subst 12087 12094 12088 12099 12106
subst 12087 12088 11912 12093 12107
refl 12083
law 12109
subst 12086 12082 11912 12108 12110
* 2327 10153
spec 8347 10153 8348
* 8350 10153
* 8352 11953
* 1 11953
= 12115 12116
refl 12114
law 12118
subst 12117 8350 2327 8355 12119
= 1 12115
spec 8362 10153 8369
subst 12121 12114 12078 12122 12119
subst 12081 12114 12112 12120 12123
subst 12081 12112 12083 12113 12124
subst 12081 12083 11913 12111 12125
* 762 5432
* 584 12127
* 795 8216
* 591 12129
= 12130 8337
= 12129 1
* 5 4150
* 17 11960
= 12134 70
refl 12133
law 12136
subst 12135 4150 10153 11963 12137
* 2371 17
spec 11990 17 11991
* 8363 17
* 4167 112
= 12142 2401
refl 12141
law 12144
subst 12143 8363 2371 11997 12145
= 1 12142
spec 12004 17 12005
subst 12147 12141 12127 12148 12145
subst 12132 12141 12139 12146 12149
subst 12132 12139 12133 12140 12150
subst 12132 12133 12077 12138 12151
refl 12128
law 12153
subst 12131 12127 12077 12152 12154
* 12064 1
* 591 11944
= 12156 12157
spec 8367 762 8368
spec 12158 5432 12159
subst 12076 12128 12078 12155 12160
subst 12076 12078 11913 12126 12161
refl 12073
law 12163
subst 12075 12068 11913 12162 12164
+ 1 12070
= 12071 12166
refl 12069
law 12168
subst 12167 8324 8200 8374 12169
subst 12072 12073 11914 12165 12170
* 12065 1
+ 8337 12156
= 12172 12173
+ 762 5
* 12175 1
+ 10145 59
= 12176 12177
all 12178
spec 80 584 3655
spec 12179 10056 12180
spec 12174 5432 12181
subst 12067 12069 11914 12171 12182
* 10057 69
* 12065 421
= 12185 12172
refl 12184
law 12187
subst 12186 69 5432 8238 12188
= 10031 8397
= 10012 1
* 10242 584
* 11917 591
= 12193 1
* 51 584
+ 12195 10324
* 51 591
+ 12197 11941
= 12198 1
+ 584 10324
+ 591 11941
= 12201 2756
refl 12200
law 12203
subst 12202 10324 10056 11948 12204
+ 1 11941
= 12198 12206
spec 56 584 3655
refl 12196
law 12209
subst 12207 12195 584 12208 12210
subst 12199 12200 10057 12205 12211
spec 12023 584 12024
subst 12194 12196 10057 12212 12213
= 10012 8234
refl 10006
law 12216
subst 12215 1013 10242 12058 12217
subst 12191 12192 10057 12214 12218
* 10006 69
refl 12220
law 12221
subst 12190 10006 10057 12219 12222
subst 10032 12184 12063 12189 12223
subst 10032 12063 11914 12183 12224
subst 10032 11914 10033 12062 12225
subst 10032 10033 10034 11911 12226
subst 10030 69 193 3655 12227
mp 10011 10027 12228
mp 10008 3655 12229
intro 12230
gen 12231
mp 9922 10005 12232
intro 12233
dne 12234
mp 9919 3655 12235
intro 12236
gen 12237
mp 7579 7580 12238
intro 12239
dne 12240
mp 9916 3655 12241
intro 12242
gen 12243
mp 9909 9910 12244
intro 12245
dne 12246
mp 9913 3655 12247
intro 12248
gen 12249
mp 9909 9910 12250
intro 12251
dne 12252
mp 9896 3655 12253
intro 12254
gen 12255
mp 1879 9895 12256
intro 12257
dne 12258
mp 3039 3655 12259
intro 12260
= 643 9506
= 1 17
imp 2564 191
imp 1570 12264
imp 3832 191
= 25 584
imp 12267 89
all 12268
imp 12269 89
= 1143 795
imp 3364 1845
imp 12272 89
imp 12273 89
imp 12271 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12270 12288
imp 12289 89
imp 12266 12290
imp 12291 89
imp 12292 191
imp 3832 12293
all 12294
spec 1870 112 3655
spec 12295 17 12296
spec 12265 5 12297
mp 1875 12298 3655
mp 1954 12299 3655
refl 5
law 12301
subst 12263 5 0 12300 12302
* 633 0
= 12304 9580
imp 9579 191
imp 1758 12306
= 9607 17
imp 12308 89
all 12309
imp 12310 89
imp 12311 191
= 25 861
imp 12313 89
all 12314
imp 12315 89
= 1143 1153
imp 9641 1845
imp 12318 89
imp 12319 89
imp 12317 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12316 12334
imp 12335 89
imp 12312 12336
imp 12337 89
imp 12338 191
imp 12311 12339
all 12340
spec 1870 371 3655
spec 12341 168 12342
spec 12307 1 12343
= 1754 6
imp 12345 89
all 12346
imp 12347 89
imp 3826 12348
spec 175 371 3655
spec 12349 17 12350
mp 1875 12351 3655
mp 2087 12344 12352
mp 3036 12353 3655
subst 5192 1 0 12354 5229
= 12304 1
* 0 168
* 0 371
= 1 12358
= 12358 1
* 0 7108
spec 49 7108 3655
= 12358 48
refl 12357
law 12364
subst 12363 168 7108 7149 12365
subst 12360 12361 0 12362 12366
subst 12359 12357 0 12367 12365
* 6107 0
mul0 6107
law 12370
= 12304 7176
* 371 0
refl 12373
law 12374
subst 12372 371 6107 6130 12375
subst 12356 12369 0 12371 12376
subst 12356 0 12357 12368 12377
subst 12305 0 1 12355 12378
subst 12262 0 5 12303 12379
mp 3039 3655 12380
intro 12381
mp 9890 12261 12382
intro 12383
dne 12384
intro 12385
intro 12386
gen 12387
gen 12388
gen 12389
gen 12390
mp 3045 9889 12391
intro 12392
imp 565 310
= 113 51
imp 12395 89
all 12396
imp 12397 89
imp 12398 191
imp 12399 89
imp 12394 12400
imp 12401 89
imp 12402 89
all 12403
= 25 127
imp 12405 89
all 12406
imp 12407 89
imp 12408 349
= 128 17
imp 12410 89
all 12411
imp 12412 89
imp 12413 191
imp 12414 89
imp 12409 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
spec 998 5 3655
spec 12420 51 12421
= 5 51
= 737 0
imp 12424 89
all 12425
imp 12426 89
imp 12427 191
= 2 112
imp 12429 89
all 12430
imp 12431 89
= 1343 584
imp 1180 2585
imp 12434 89
imp 12435 89
imp 12433 12436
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
imp 12447 89
all 12448
imp 12449 89
imp 12432 12450
imp 12451 89
imp 12428 12452
imp 12453 89
imp 12454 2890
imp 12455 89
imp 12456 89
imp 1392 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
spec 2619 1 3655
spec 2618 5 12466
= 304 6117
imp 12468 89
all 12469
imp 12470 89
= 304 7135
imp 12471 12472
+ 6117 1
= 12474 51
imp 12475 89
all 12476
imp 12477 89
imp 12478 191
imp 12479 89
imp 12473 12480
imp 12481 89
imp 5171 2890
imp 12483 89
imp 12484 89
imp 1392 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 5212 2528
imp 12494 89
imp 12495 89
imp 1392 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 2959 89
all 12505
imp 12506 89
imp 12507 12468
+ 2958 1
= 12509 51
imp 12510 89
all 12511
imp 12512 89
imp 12513 191
imp 12514 89
imp 12508 12515
imp 12516 89
imp 12454 2528
imp 12518 89
imp 12519 89
imp 1392 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12517 12528
imp 12504 12529
= 304 10275
imp 12531 89
all 12532
imp 12533 89
imp 12534 5194
+ 10275 1
= 12536 51
imp 12537 89
all 12538
imp 12539 89
imp 12540 191
imp 12541 89
imp 12535 12542
imp 12543 89
imp 12544 2995
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 2890
imp 12550 89
imp 12551 89
imp 1392 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 2969 12465
imp 12560 12561
all 12562
= 304 11576
imp 12564 89
all 12565
imp 12566 89
= 304 11243
imp 12567 12568
+ 11576 1
= 12570 51
imp 12571 89
all 12572
imp 12573 89
imp 12574 191
imp 12575 89
imp 12569 12576
imp 12577 89
imp 12578 2883
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 2890
imp 12584 89
imp 12585 89
imp 1075 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
= 304 1881
imp 12595 89
all 12596
imp 12597 89
+ 267 17
= 304 12599
imp 12598 12600
+ 1881 1
= 12602 51
imp 12603 89
all 12604
imp 12605 89
imp 12606 191
imp 12607 89
imp 12601 12608
imp 12609 89
imp 12610 2946
imp 12594 12611
all 12612
all 12613
spec 2951 17 3655
spec 12614 0 12615
spec 12563 5 12616
spec 12530 1 12617
mp 12493 12618 3655
imp 317 6667
= 8 51
imp 12621 89
all 12622
imp 12623 89
imp 12624 1571
imp 12625 89
imp 12620 12626
imp 12627 89
= 1 6117
refl 7135
law 12630
subst 12629 7135 17 7139 12631
subst 12628 17 7135 12632 3655
mp 12482 12619 12633
mp 12465 12467 12634
mp 12423 3655 12635
intro 12636
gen 12637
mp 12404 12422 12638
intro 12639
dne 12640
intro 12641
gen 12642
gen 12643
mp 3014 12393 12644
intro 12645
= 634 584
imp 12647 89
all 12648
imp 12649 89
imp 12650 191
= 1214 127
imp 12652 89
all 12653
imp 12654 89
= 1219 591
imp 1906 2505
imp 12657 89
imp 12658 89
imp 12656 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12655 12673
imp 12674 89
imp 12651 12675
imp 12676 89
imp 12677 2528
imp 12678 89
imp 12679 89
imp 1204 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 2888 89
all 12689
imp 6450 2192
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
spec 2201 127 3655
spec 12698 112 12699
= 1012 591
imp 12701 89
all 12702
imp 12703 89
imp 12704 191
= 2756 267
imp 12706 89
all 12707
imp 12708 89
= 2761 762
imp 1613 5757
imp 12711 89
imp 12712 89
imp 12710 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12709 12727
imp 12728 89
imp 12705 12729
imp 12730 89
imp 12731 4876
imp 12732 89
imp 12733 89
imp 1930 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
= 127 70
imp 12743 89
imp 12677 12744
imp 12745 89
imp 12746 89
imp 1040 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
spec 12740 5 3655
spec 12750 1 3655
mp 1075 3655 3655
= 7108 1796
imp 2231 12756
imp 2238 2655
imp 12758 89
imp 12757 12759
imp 12760 89
imp 2754 2655
imp 1368 8449
imp 12763 89
imp 12764 89
imp 2762 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 2760 12779
imp 12780 89
imp 12762 12781
imp 12782 89
imp 12783 89
imp 2750 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 2848 2882
imp 12789 12790
imp 3676 2655
imp 3719 2663
imp 12793 89
imp 12794 89
imp 1368 12795
imp 12796 89
imp 12797 89
imp 3684 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 3682 12812
imp 12813 89
imp 12792 12814
imp 12815 89
imp 12816 89
imp 3672 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 2750 2810
imp 12822 12823
all 12824
+ 1004 127
= 304 12826
imp 12827 89
all 12828
imp 12829 89
= 304 1219
imp 12830 12831
+ 12826 1
= 12833 51
imp 12834 89
all 12835
imp 12836 89
imp 12837 191
imp 12838 89
imp 12832 12839
imp 12840 89
imp 12841 2688
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12831 89
all 12847
imp 12848 89
= 304 5058
imp 12849 12850
+ 1219 1
= 12852 51
imp 12853 89
all 12854
imp 12855 89
imp 12856 191
imp 12857 89
imp 12851 12858
imp 12859 89
imp 12860 2191
imp 12846 12861
all 12862
all 12863
spec 2698 267 3655
spec 12864 127 12865
spec 12825 1 12866
spec 12791 17 12867
mp 2888 12868 3655
mp 12761 12869 3655
mp 2935 3655 12870
imp 3749 4876
imp 12872 89
imp 12873 89
imp 1930 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 4511 7832
imp 12883 89
imp 12884 89
imp 1648 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 2816 12743
imp 1040 12894
imp 12893 12895
imp 4617 7943
imp 12897 89
imp 12898 89
imp 2278 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 3749 4875
imp 1930 12908
imp 12907 12909
all 12910
= 304 6713
imp 12912 89
all 12913
imp 12914 89
imp 12915 4526
+ 6713 1
= 12917 51
imp 12918 89
all 12919
imp 12920 89
imp 12921 191
imp 12922 89
imp 12916 12923
imp 12924 89
= 7 1145
imp 12926 89
all 12927
imp 12928 89
imp 12929 1571
= 7965 5
imp 12931 89
all 12932
imp 12933 89
= 7970 127
imp 8030 1654
imp 12936 89
imp 12937 89
imp 1368 12938
imp 12939 89
imp 12940 89
imp 12935 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12934 12955
imp 12956 89
imp 12930 12957
imp 12958 89
imp 12959 89
imp 12925 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 2528
imp 12966 89
imp 12967 89
imp 1294 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 4511 2309
imp 1648 12977
imp 12976 12978
all 12979
all 12980
+ 1229 591
= 304 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 4633
+ 12982 1
= 12988 51
imp 12989 89
all 12990
imp 12991 89
imp 12992 191
imp 12993 89
imp 12987 12994
imp 12995 89
imp 12996 2811
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 2528
imp 13002 89
imp 13003 89
imp 1204 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 4638 89
all 13013
imp 13014 89
imp 13015 12827
+ 4637 1
= 13017 51
imp 13018 89
all 13019
imp 13020 89
imp 13021 191
imp 13022 89
imp 13016 13023
imp 13024 89
imp 13025 2303
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 2309
imp 2226 13031
imp 13012 13032
all 13033
all 13034
all 13035
spec 2834 267 3655
spec 13036 127 13037
spec 12981 112 13038
spec 12911 5 13039
spec 12896 1 13040
mp 12882 13041 3655
mp 1075 13042 3655
mp 2888 13043 3655
mp 2889 12871 13044
intro 13045
mp 2937 12755 13046
intro 13047
mp 2940 12754 13048
intro 13049
mp 12752 12753 13050
intro 13051
mp 12742 3655 13052
intro 13053
gen 13054
mp 12690 12700 13055
intro 13056
dne 13057
mp 12688 3655 13058
intro 13059
gen 13060
mp 7579 7580 13061
intro 13062
dne 13063
intro 13064
intro 13065
gen 13066
gen 13067
gen 13068
gen 13069
mp 2952 12646 13070
intro 13071
= 112 69
= 127 421
* 127 112
= 64 13075
= 3330 1015
imp 13077 89
all 13078
imp 13079 89
+ 1020 584
= 17 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 89
imp 1011 13089
imp 13090 89
imp 13091 89
imp 247 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 9440 5188
imp 1180 13101
imp 9963 104
imp 1648 13103
all 13104
spec 1551 267 3655
spec 13105 5 13106
spec 13102 112 13107
mp 1204 13108 3655
mp 13100 13109 3655
subst 12263 5 112 13110 12302
= 8270 13075
= 112 0
imp 2754 13113
= 10794 17
imp 13115 89
imp 1109 13116
imp 13117 89
imp 13118 89
imp 2786 13119
imp 13120 89
imp 13121 89
imp 1368 13122
imp 13123 89
imp 13124 89
imp 2762 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 2760 13139
imp 13140 89
imp 13114 13141
imp 13142 89
imp 13143 89
imp 2750 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 3749 104
imp 12822 13150
imp 4437 2655
imp 4481 2663
imp 13153 89
imp 13154 89
imp 1368 13155
imp 13156 89
imp 13157 89
imp 4445 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 4443 13172
imp 13173 89
imp 13152 13174
imp 13175 89
imp 13176 89
imp 4433 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 4511 104
imp 13182 13183
all 13184
+ 1145 127
= 304 13186
imp 13187 89
all 13188
imp 13189 89
= 304 2761
imp 13190 13191
+ 13186 1
= 13193 51
imp 13194 89
all 13195
imp 13196 89
imp 13197 191
imp 13198 89
imp 13192 13199
imp 13200 89
imp 13201 2688
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13201 2722
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 104
imp 13206 13212
all 13213
all 13214
spec 2732 584 3655
spec 13215 267 13216
spec 13185 1 13217
spec 13151 17 13218
mp 2816 13219 3655
mp 13149 13220 3655
subst 5192 1 17 13221 5229
refl 421
law 13223
subst 13112 17 1 13222 13224
subst 13076 112 5 13111 13225
subst 7744 59 421 13226 3655
intro 13227
mp 2527 3655 3655
intro 13229
intro 13230
mp 2817 3655 13231
intro 13232
dne 13233
mp 2527 13228 13234
intro 13235
mp 2816 3655 3655
intro 13237
intro 13238
mp 2817 3655 13239
intro 13240
dne 13241
mp 2816 13236 13242
intro 13243
mp 2818 3655 3655
intro 13245
intro 13246
mp 2820 3655 13247
intro 13248
dne 13249
mp 2818 13244 13250
intro 13251
mp 1204 3655 3655
intro 13253
intro 13254
mp 2820 3655 13255
intro 13256
dne 13257
mp 1204 13252 13258
intro 13259
mp 2821 13260 3655
mp 13074 3655 13261
intro 13262
gen 13263
mp 2823 3655 13264
intro 13265
dne 13266
mp 13073 3655 13267
intro 13268
gen 13269
mp 2826 3655 13270
intro 13271
dne 13272
intro 13273
intro 13274
intro 13275
gen 13276
gen 13277
gen 13278
gen 13279
gen 13280
mp 2835 13072 13281
intro 13282
imp 583 13113
= 2253 267
imp 2278 13119
imp 13286 89
imp 13287 89
imp 1040 13288
imp 13289 89
imp 13290 89
imp 13285 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 7522 13305
imp 13306 89
imp 13284 13307
imp 13308 89
imp 583 191
imp 1040 2914
imp 13311 89
imp 13312 89
imp 13285 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 7522 13327
imp 13328 89
imp 13310 13329
imp 13330 89
imp 13331 5404
imp 13309 13332
imp 5491 1571
imp 1180 2861
imp 13335 89
imp 13336 89
imp 5497 13337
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
imp 5496 13351
imp 13352 89
imp 13334 13353
imp 13354 89
imp 5518 104
imp 13355 13356
all 13357
spec 1984 1 3655
spec 1983 112 13359
spec 13358 17 13360
spec 13333 5 13361
mp 2687 13362 3655
imp 2246 2655
imp 2278 2663
imp 13365 89
imp 13366 89
imp 1368 13367
imp 13368 89
imp 13369 89
imp 2254 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 2252 13384
imp 13385 89
imp 13364 13386
imp 13387 89
imp 13388 89
imp 2242 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 2852 13113
imp 1294 13119
imp 13396 89
imp 13397 89
imp 1368 13398
imp 13399 89
imp 13400 89
imp 2858 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 2857 13415
imp 13416 89
imp 13395 13417
imp 13418 89
imp 13419 89
imp 2848 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 2242 13388
imp 13425 13426
all 12791
imp 3769 89
all 13429
imp 13430 89
imp 13431 6435
+ 3768 1
= 13433 51
imp 13434 89
all 13435
imp 13436 89
imp 13437 191
imp 13438 89
imp 13432 13439
imp 13440 89
imp 13441 2688
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 6450 2191
imp 13446 13447
all 13448
all 13449
spec 2698 127 3655
spec 13450 112 13451
spec 13428 5 13452
spec 13427 1 13453
mp 13394 13454 3655
mp 2650 13455 3655
mp 2721 13363 13456
intro 13457
mp 2687 3655 3655
intro 13459
intro 13460
mp 2689 3655 13461
intro 13462
dne 13463
mp 2687 13458 13464
intro 13465
mp 2650 3655 3655
intro 13467
intro 13468
mp 2689 3655 13469
intro 13470
dne 13471
mp 2650 13466 13472
intro 13473
mp 2690 13474 3655
mp 37 3655 13475
intro 13476
gen 13477
mp 2692 3655 13478
intro 13479
dne 13480
intro 13481
intro 13482
gen 13483
gen 13484
gen 13485
gen 13486
mp 2733 13283 13487
intro 13488
= 169 127
imp 13490 89
all 13491
imp 13492 89
imp 13493 2655
= 1577 267
imp 1040 2666
imp 13496 89
imp 13497 89
imp 13495 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 12413 13512
imp 13513 89
imp 13494 13514
imp 13515 89
imp 2246 13113
imp 1368 13288
imp 13518 89
imp 13519 89
imp 2254 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 2252 13534
imp 13535 89
imp 13517 13536
imp 13537 89
= 5423 1002
imp 2640 13539
imp 2646 1571
imp 13541 89
imp 13540 13542
imp 13543 89
= 5423 1796
imp 2231 13545
imp 2238 1571
imp 13547 89
imp 13546 13548
imp 13549 89
imp 2242 104
imp 13550 13551
= 5423 2227
imp 2838 13553
imp 2844 1571
imp 13555 89
imp 13554 13556
imp 13557 89
imp 2848 104
imp 13558 13559
all 13560
= 18 2739
imp 6036 13562
= 2742 112
imp 13564 89
all 13565
imp 13566 89
imp 13567 1571
imp 13568 89
imp 13563 13569
imp 13570 89
imp 6036 6649
imp 13567 191
imp 13573 89
imp 13572 13574
imp 13575 89
imp 13576 104
imp 13571 13577
all 13578
all 13579
spec 2636 1002 3655
spec 13580 51 13581
spec 13561 1 13582
spec 13552 5 13583
mp 2650 13584 3655
mp 13544 13585 3655
subst 13538 1 5 13586 3655
intro 13587
mp 2687 13588 13464
intro 13589
mp 2650 13590 13472
intro 13591
mp 2690 13592 3655
mp 13516 3655 13593
intro 13594
gen 13595
mp 2692 3655 13596
intro 13597
dne 13598
intro 13599
intro 13600
gen 13601
gen 13602
gen 13603
gen 13604
mp 2699 13489 13605
intro 13606
imp 132 89
= 18 25
= 7129 13
= 112 5
imp 13610 13611
all 13612
spec 46 5 3655
spec 13613 1 13614
spec 44 17 13615
= 2157 1
= 1 135
imp 2252 89
imp 13619 7470
spec 206 112 3655
spec 13620 17 13621
mp 13608 13622 3655
mp 1880 7558 13623
refl 25
law 13625
subst 13618 25 112 13624 13626
mp 2622 3655 3655
intro 13628
intro 13629
mp 2625 3655 13630
intro 13631
dne 13632
mp 1880 13633 13623
subst 13617 112 25 13627 13634
mp 13609 13616 13635
mp 104 3655 13636
intro 13637
mp 2628 3655 3655
intro 13639
intro 13640
mp 2630 3655 13641
intro 13642
dne 13643
mp 132 13644 3655
subst 5192 1 0 13645 5229
mp 2623 3655 3655
intro 13647
intro 13648
mp 2625 3655 13649
intro 13650
dne 13651
mp 132 13652 3655
subst 5188 0 1 13646 13653
mp 104 3655 13654
intro 13655
mp 13608 13638 13656
intro 13657
dne 13658
intro 13659
intro 13660
gen 13661
gen 13662
gen 13663
gen 13664
mp 2637 13607 13665
intro 13666
* 51 51
spec 56 51 3655
imp 251 1341
= 2 17
imp 13671 89
all 13672
imp 13673 89
= 1343 267
imp 1040 1401
imp 13676 89
imp 13677 89
imp 13675 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13674 13692
imp 13693 89
imp 13670 13694
imp 13695 89
= 1012 0
imp 13697 89
all 13698
imp 13699 89
imp 13700 191
= 2 267
imp 13702 89
all 13703
imp 13704 89
= 1343 762
imp 1613 2585
imp 13707 89
imp 13708 89
imp 13706 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13705 13723
imp 13724 89
imp 13701 13725
imp 13726 89
imp 13727 2890
imp 13728 89
imp 13729 89
imp 1392 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
= 5 55
imp 12454 13739
imp 938 13740
imp 13738 13741
= 3330 0
imp 13743 89
all 13744
imp 13745 89
imp 13746 191
= 2 584
imp 13748 89
all 13749
imp 13750 89
= 1343 795
imp 3364 2585
imp 13753 89
imp 13754 89
imp 13752 13755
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
imp 13766 89
all 13767
imp 13768 89
imp 13751 13769
imp 13770 89
imp 13747 13771
imp 13772 89
imp 13773 2528
imp 13774 89
imp 13775 89
imp 1392 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 2606 2309
imp 1392 13785
imp 13784 13786
all 13787
= 1207 0
imp 13789 89
all 13790
imp 13791 89
imp 13792 191
= 2 591
imp 13794 89
all 13795
imp 13796 89
= 1343 1004
imp 1257 2585
imp 13799 89
imp 13800 89
imp 13798 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13797 13815
imp 13816 89
imp 13793 13817
imp 13818 89
imp 13819 2528
imp 13820 89
imp 13821 89
imp 1392 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13727 2309
imp 1392 13831
imp 13830 13832
all 13833
all 13834
= 4145 584
imp 13836 89
all 13837
imp 13838 89
imp 13839 191
= 1214 762
imp 13841 89
all 13842
imp 13843 89
= 1219 1145
imp 7248 2505
imp 13846 89
imp 13847 89
imp 13845 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13844 13862
imp 13863 89
imp 13840 13864
imp 13865 89
imp 13866 2528
imp 13867 89
imp 13868 89
imp 1204 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
= 3330 127
imp 13878 89
all 13879
imp 13880 89
imp 13881 191
= 128 584
imp 13883 89
all 13884
imp 13885 89
= 1577 795
imp 3364 2543
imp 13888 89
imp 13889 89
imp 13887 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13886 13904
imp 13905 89
imp 13882 13906
imp 13907 89
imp 13908 2309
imp 2226 13909
imp 13877 13910
all 13911
all 13912
all 13913
spec 2571 5 3655
spec 13914 0 13915
spec 13835 1 13916
spec 13788 51 13917
spec 13742 51 13918
mp 2617 13919 3655
mp 938 13920 3655
spec 1422 5 3655
mp 13696 13921 13922
subst 104 13668 51 13669 13923
intro 13924
gen 13925
gen 13926
mp 2620 13667 13927
intro 13928
imp 1211 2655
imp 1294 2663
imp 13931 89
imp 13932 89
imp 1257 13933
imp 13934 89
imp 13935 89
imp 1220 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 1218 13950
imp 13951 89
imp 13930 13952
imp 13953 89
imp 7218 1571
imp 7248 2789
imp 13956 89
imp 13957 89
imp 7224 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 7223 13972
imp 13973 89
imp 13955 13974
imp 13975 89
imp 7269 104
imp 13976 13977
imp 7339 104
imp 8527 13979
all 13980
imp 8605 191
imp 7389 1958
imp 13983 89
imp 13984 89
imp 8611 13985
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
imp 8610 13999
imp 14000 89
imp 13982 14001
imp 14002 89
imp 14003 104
imp 8632 14004
all 14005
all 14006
spec 1984 584 3655
spec 14007 267 14008
spec 13981 1 14009
spec 13978 17 14010
mp 2526 14011 3655
mp 13954 14012 3655
subst 5192 1 17 14013 5229
subst 13112 17 1 14014 13224
subst 13076 112 5 13111 14015
subst 7744 59 421 14016 3655
intro 14017
mp 2529 3655 13231
intro 14019
dne 14020
mp 2527 14018 14021
intro 14022
mp 2526 3655 3655
intro 14024
intro 14025
mp 2529 3655 14026
intro 14027
dne 14028
mp 2526 14023 14029
intro 14030
mp 2530 3655 3655
intro 14032
intro 14033
mp 2532 3655 14034
intro 14035
dne 14036
mp 2530 14031 14037
intro 14038
mp 2532 3655 13255
intro 14040
dne 14041
mp 1204 14039 14042
intro 14043
mp 2533 14044 3655
mp 13074 3655 14045
intro 14046
gen 14047
mp 2535 3655 14048
intro 14049
dne 14050
mp 13073 3655 14051
intro 14052
gen 14053
mp 2538 3655 14054
intro 14055
dne 14056
intro 14057
intro 14058
intro 14059
gen 14060
gen 14061
gen 14062
gen 14063
gen 14064
mp 2572 13929 14065
intro 14066
imp 2370 317
all 14068
imp 2498 14069
all 14070
imp 2356 317
all 14072
ind 2498
imp 5141 1440
imp 14075 89
imp 14076 89
imp 247 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 1452
spec 2358 5 3655
spec 14086 1 14087
mp 2356 14088 3655
subst 5192 1 51 14089 5229
spec 92 51 3655
subst 317 51 1 14090 14091
intro 14092
gen 14093
mp 14073 14074 14094
= 5 9850
imp 14096 89
imp 3619 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 2463 14102
imp 865 3605
all 14104
all 14105
imp 14106 1467
imp 14107 89
imp 14108 89
imp 247 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 1482 3637
all 14118
all 14119
imp 14120 1501
imp 14121 89
imp 14122 89
imp 247 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
= 5 8715
imp 14132 89
imp 14131 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14117 14138
all 14139
spec 2411 17 3655
spec 14140 5 14141
spec 14103 1 14142
mp 2370 14143 3655
mp 2402 3655 3655
intro 14145
intro 14146
mp 2404 3655 14147
intro 14148
dne 14149
subst 12263 5 2401 14150 12302
spec 324 1 3655
spec 323 112 14152
imp 3619 317
spec 14154 1 3655
mp 2400 3655 3655
intro 14156
intro 14157
mp 2404 3655 14158
intro 14159
dne 14160
mp 2400 14155 14161
mp 317 14153 14162
mp 432 14163 3655
subst 317 2401 5 14151 14164
mp 313 3655 14165
intro 14166
gen 14167
mp 2407 14144 14168
intro 14169
dne 14170
intro 14171
gen 14172
intro 14173
gen 14174
mp 14071 14095 14175
intro 14176
gen 14177
mp 2501 14067 14178
intro 14179
+ 633 17
+ 14181 1
= 14182 135
imp 14183 89
all 14184
imp 14185 89
= 2486 14181
imp 14187 89
all 14188
imp 14189 89
s 1143
+ 14191 1
+ 635 112
= 14192 14193
imp 14194 89
all 14195
imp 14196 89
+ 14193 1
= 14198 5
imp 14199 89
all 14200
imp 14201 89
= 14192 5
imp 14203 89
all 14204
imp 14205 89
imp 14202 14206
imp 14197 14207
+ 584 127
s 14209
+ 14210 1
= 14211 17
imp 14212 89
all 14213
imp 14214 89
= 14211 5
imp 14216 89
all 14217
imp 14218 89
imp 108 14219
imp 14215 14220
all 14221
+ 371 5
s 135
spec 125 14224 3655
spec 14222 14223 14225
spec 14208 25 14226
= 14224 14223
= 2485 1
imp 14229 14206
spec 110 14224 3655
spec 14230 14223 14231
= 1 14181
s 128
= 634 14234
spec 11 112 3655
spec 14235 5 14236
refl 14223
law 14238
subst 14233 14223 14224 14237 14239
mp 14228 14232 14240
mp 14190 14227 14241
= 14198 8845
imp 14243 89
all 14244
imp 14245 89
imp 121 14246
imp 1570 14247
+ 861 17
+ 14249 1
= 14250 547
imp 14251 89
all 14252
imp 14253 89
imp 108 14254
imp 3334 14255
all 14256
+ 1048 17
+ 14258 1
= 14259 135
imp 14260 89
all 14261
imp 14262 89
imp 108 14263
imp 6306 14264
all 14265
all 14266
spec 144 371 3655
spec 14267 17 14268
spec 14257 5 14269
spec 14248 1 14270
mp 1875 14271 3655
mp 108 14272 3655
mp 14186 14242 14273
intro 14274
intro 14275
gen 14276
gen 14277
gen 14278
gen 14279
mp 2496 14180 14280
intro 14281
+ 9504 1
= 14283 148
imp 14284 89
all 14285
imp 14286 89
= 2473 9504
imp 14288 89
all 14289
imp 14290 89
* 267 112
s 14292
+ 14293 1
= 14294 9911
imp 14295 89
all 14296
imp 14297 89
+ 9911 1
= 14299 5
imp 14300 89
all 14301
imp 14302 89
= 14294 5
imp 14304 89
all 14305
imp 14306 89
imp 14303 14307
imp 14298 14308
* 584 127
s 14310
+ 14311 1
= 14312 17
imp 14313 89
all 14314
imp 14315 89
= 14312 5
imp 14317 89
all 14318
imp 14319 89
imp 108 14320
imp 14316 14321
all 14322
s 148
spec 125 14324 3655
spec 14323 3037 14325
spec 14309 70 14326
+ 146 51
+ 14328 1
= 14329 9504
imp 14330 89
all 14331
imp 14332 89
= 2473 14328
imp 14334 89
all 14335
imp 14336 89
+ 14292 51
= 14294 14338
imp 14339 89
all 14340
imp 14341 89
+ 14338 1
= 14343 5
imp 14344 89
all 14345
imp 14346 89
imp 14347 14307
imp 14342 14348
+ 148 51
spec 14323 14350 14325
spec 14349 3037 14351
= 14324 14350
= 2472 1
imp 14354 14307
spec 110 14324 3655
spec 14355 14350 14356
+ 51 2464
= 1 14328
= 14328 1
+ 2464 51
* 17 127
+ 14362 1
+ 1 14362
= 14363 14364
spec 15 2464 3655
spec 14365 51 14366
= 14328 5405
refl 14350
law 14369
subst 14368 148 2464 9853 14370
subst 14360 14361 14358 14367 14371
subst 14359 14350 14358 14372 14370
s 2464
+ 14362 51
= 1 14375
= 14375 1
+ 2464 0
s 14378
+ 14362 0
s 14380
= 14381 193
add0 2464
law 14383
refl 14379
law 14385
subst 14382 14378 2464 14384 14386
addS 2464 0
law 14388
subst 14377 14379 14374 14387 14389
refl 14361
law 14391
subst 14376 14361 14374 14390 14392
= 2472 193
refl 14324
law 14395
subst 14394 148 2464 9853 14396
subst 14354 14374 14361 14393 14397
subst 14354 14361 14358 14367 14398
subst 14354 14358 14350 14373 14399
mp 14353 14357 14400
mp 14337 14352 14401
+ 146 17
+ 14403 1
= 14404 9504
imp 14405 89
all 14406
imp 14407 89
= 14329 14403
imp 14409 89
all 14410
imp 14411 89
+ 14292 112
= 14343 14413
imp 14414 89
all 14415
imp 14416 89
+ 14413 1
= 14418 5
imp 14419 89
all 14420
imp 14421 89
imp 14422 14347
imp 14417 14423
+ 14310 51
+ 14425 1
= 14426 17
imp 14427 89
all 14428
imp 14429 89
= 14426 5
imp 14431 89
all 14432
imp 14433 89
imp 108 14434
imp 14430 14435
all 14436
+ 148 5
spec 125 14350 3655
spec 14437 14438 14439
spec 14424 3037 14440
= 147 146
imp 14442 89
all 14443
imp 14444 89
+ 14292 1
= 14446 14292
imp 14447 89
all 14448
imp 14449 89
+ 14292 5
= 14343 14451
imp 14452 89
all 14453
imp 14454 89
imp 317 14455
imp 14450 14456
+ 14310 1
= 14458 14310
imp 14459 89
all 14460
imp 14461 89
+ 14310 17
+ 14463 1
+ 14310 5
= 14464 14465
imp 14466 89
all 14467
imp 14468 89
imp 108 14469
imp 14462 14470
all 14471
+ 10322 1
= 14473 112
imp 14474 89
all 14475
imp 14476 89
+ 10322 17
+ 14478 1
= 14479 135
imp 14480 89
all 14481
imp 14482 89
imp 108 14483
imp 14477 14484
all 14485
all 14486
spec 144 148 3655
spec 14487 148 14488
spec 14472 51 14489
spec 14457 5 14490
spec 92 148 3655
mp 14445 14491 14492
mp 313 14493 3655
mp 14412 14441 14494
= 14438 3037
= 14403 1
imp 14497 14422
spec 110 14438 3655
spec 14498 3037 14499
+ 2464 5
spec 14365 5 14366
= 14403 42
refl 14438
law 14504
subst 14503 148 2464 9853 14505
subst 14497 14501 9839 14502 14506
subst 14497 9839 3037 9874 14507
mp 14496 14500 14508
mp 14408 14495 14509
mp 14333 14402 14510
mp 14291 14327 14511
= 14299 8246
imp 14513 89
all 14514
imp 14515 89
imp 121 14516
imp 1570 14517
* 861 17
+ 14519 1
= 14520 3836
imp 14521 89
all 14522
imp 14523 89
imp 108 14524
imp 3334 14525
all 14526
+ 10040 1
= 14528 148
imp 14529 89
all 14530
imp 14531 89
imp 108 14532
imp 6306 14533
all 14534
all 14535
spec 157 371 3655
spec 14536 17 14537
spec 14527 5 14538
spec 14518 1 14539
mp 1875 14540 3655
mp 108 14541 3655
mp 14287 14512 14542
intro 14543
intro 14544
intro 14545
gen 14546
gen 14547
gen 14548
gen 14549
mp 2484 14282 14550
intro 14551
* 127 584
s 14553
+ 14554 1
= 14555 2438
imp 14556 89
all 14557
imp 14558 89
+ 2443 14553
= 17 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14559 14565
imp 14566 89
imp 14567 89
imp 2436 14568
imp 14569 89
imp 14570 89
imp 247 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
= 169 1013
imp 14580 89
all 14581
imp 14582 89
imp 14583 3605
all 14584
all 14585
* 9606 5
s 14587
= 634 14588
imp 14589 89
all 14590
imp 14591 89
* 1 14588
+ 14593 127
= 17 14594
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 14592 14599
imp 14600 89
imp 14601 89
imp 14586 14602
imp 14603 89
imp 14604 89
imp 247 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
= 737 14588
imp 14614 89
all 14615
imp 14616 89
+ 14593 112
= 17 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14617 14623
imp 14624 89
imp 14625 89
imp 14586 14626
imp 14627 89
imp 14628 89
imp 247 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 104
imp 14613 14638
imp 3859 3448
imp 14640 89
imp 14641 89
imp 247 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
= 737 3434
imp 14651 89
all 14652
imp 14653 89
+ 3439 112
= 17 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14654 14660
imp 14661 89
imp 14662 89
imp 3859 14663
imp 14664 89
imp 14665 89
imp 247 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 104
imp 14650 14675
all 14676
imp 1482 3913
all 14678
all 14679
imp 14680 1536
imp 14681 89
imp 14682 89
imp 247 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14680 1501
imp 14692 89
imp 14693 89
imp 247 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 104
imp 14691 14703
all 14704
all 14705
spec 2428 112 3655
spec 14706 168 14707
spec 14677 1 14708
spec 14639 2464 14709
mp 2463 14710 3655
s 11918
+ 14712 1
= 14713 14588
imp 14714 89
all 14715
imp 14716 89
+ 14593 11918
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14717 14723
imp 14724 89
imp 14725 89
imp 14586 14726
imp 14727 89
imp 14728 89
imp 247 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 3619 14737
imp 865 3637
all 14739
all 14740
s 10075
+ 14742 1
= 14743 874
imp 14744 89
all 14745
imp 14746 89
+ 879 10075
= 17 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14747 14753
imp 14754 89
imp 14755 89
imp 14741 14756
imp 14757 89
imp 14758 89
imp 247 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 3651 14767
all 14768
spec 902 112 3655
spec 14769 17 14770
spec 14738 5 14771
mp 2423 14772 3655
mp 14579 14711 14773
intro 14774
intro 14775
gen 14776
gen 14777
gen 14778
gen 14779
mp 2471 14552 14780
intro 14781
imp 2463 104
imp 5121 14783
all 14784
all 14785
imp 2427 14786
all 14787
imp 14085 104
imp 5152 14789
all 14790
all 14791
ind 2427
spec 5245 1 5246
mp 14085 14794 3655
subst 5192 1 51 14795 5229
subst 5188 51 1 14796 5248
intro 14797
intro 14798
gen 14799
gen 14800
mp 14792 14793 14801
= 17 9850
imp 14803 89
imp 3619 14804
imp 14805 89
imp 14806 89
all 14807
imp 3886 9981
imp 14809 89
imp 14810 89
imp 247 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 14133
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14637 14824
imp 14741 1467
imp 14826 89
imp 14827 89
imp 247 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
= 5 3850
imp 14837 89
imp 14702 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14836 14843
all 14844
spec 2411 112 3655
spec 14845 17 14846
spec 14825 5 14847
mp 5121 14848 3655
= 17 8715
imp 14850 89
imp 14819 14851
imp 14852 89
imp 14853 89
all 14854
imp 4395 14838
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14674 14860
imp 865 3913
all 14862
all 14863
imp 14864 1467
imp 14865 89
imp 14866 89
imp 247 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 1482 3982
all 14876
all 14877
imp 14878 1501
imp 14879 89
imp 14880 89
imp 247 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
= 5 8234
imp 14890 89
imp 14889 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14875 14896
all 14897
spec 2411 127 3655
spec 14898 112 14899
spec 14861 5 14900
mp 14613 14901 3655
= 112 17
= 3963 1
mp 14850 3655 3655
intro 14905
intro 14906
mp 14852 3655 14907
intro 14908
dne 14909
subst 4682 17 8715 14910 5072
= 3963 3850
imp 4395 5188
imp 3927 14913
imp 3985 9429
imp 14915 89
imp 14916 89
imp 247 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 104
imp 3996 14926
all 14927
spec 14928 5 3655
spec 14914 1 14929
= 112 268
imp 14931 89
imp 3897 14932
mp 3897 3655 3655
intro 14934
intro 14935
mp 14933 3655 14936
intro 14937
dne 14938
mp 3897 14930 14939
mp 14819 3655 3655
intro 14941
intro 14942
mp 14852 3655 14943
intro 14944
dne 14945
mp 14819 14940 14946
refl 268
law 14948
subst 14912 5 1 14947 14949
subst 14904 8715 17 14911 14950
mp 14931 3655 3655
intro 14952
intro 14953
mp 14933 3655 14954
intro 14955
dne 14956
subst 3847 268 17 14951 14957
mp 14903 3655 14958
intro 14959
gen 14960
mp 14855 14902 14961
intro 14962
dne 14963
mp 37 3655 14964
intro 14965
gen 14966
mp 14808 14849 14967
intro 14968
dne 14969
intro 14970
intro 14971
gen 14972
gen 14973
intro 14974
gen 14975
mp 14788 14802 14976
gen 14977
mp 2429 14782 14978
intro 14979
imp 14808 89
= 112 8715
imp 14982 89
imp 14819 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
s 7745
= 7 14989
imp 14990 89
all 14991
imp 14992 89
* 1 14989
+ 14994 5
= 112 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14993 15000
imp 15001 89
imp 15002 89
all 15003
= 267 259
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 257 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
all 15014
spec 408 5 3655
spec 15015 1 15016
spec 406 112 15017
= 127 3850
imp 15019 89
imp 4395 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
spec 15023 1 3655
= 127 240
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 238 15031
imp 15032 89
= 584 259
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 257 15038
imp 15039 89
= 584 3597
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 3596 15045
imp 15046 89
imp 15040 15047
imp 1079 15048
all 15049
all 15050
= 169 1084
imp 15052 89
all 15053
imp 15054 89
+ 1089 17
= 127 15056
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 15055 15061
imp 15062 89
imp 15063 89
imp 15051 15064
imp 15065 89
imp 15066 89
imp 15033 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
spec 14817 17 3655
s 5431
= 232 15074
imp 15075 89
all 15076
imp 15077 89
* 1 15074
+ 15079 51
= 112 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 15078 15085
imp 15086 89
* 271 127
s 15088
= 2373 15089
imp 15090 89
all 15091
imp 15092 89
* 1 15089
+ 15094 2371
= 267 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15093 15100
imp 15101 89
imp 819 15102
imp 1482 15103
all 15104
all 15105
imp 15106 15003
imp 15107 89
imp 15108 89
imp 15087 15109
imp 15110 89
spec 15070 5 3655
mp 15087 3655 3655
= 7 456
imp 15114 89
all 15115
imp 15116 89
* 1 456
+ 15118 5
= 584 15119
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 15117 15124
imp 15125 89
s 371
* 15127 267
s 15128
= 3592 15129
imp 15130 89
all 15131
imp 15132 89
* 1 15129
+ 15134 3590
= 584 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15133 15140
imp 15141 89
imp 15126 15142
imp 6359 15143
* 271 584
s 15145
= 3624 15146
imp 15147 89
all 15148
imp 15149 89
* 1 15146
+ 15151 3622
= 591 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15150 15157
imp 15158 89
imp 600 15159
imp 3428 15160
all 15161
spec 15162 5 3655
spec 15144 1 15163
= 2756 1048
imp 15165 89
all 15166
imp 15167 89
= 737 5
imp 15169 89
all 15170
imp 15171 89
imp 3682 15172
imp 6601 15173
= 634 17
imp 15175 89
all 15176
imp 15177 89
= 634 5
imp 15179 89
all 15180
imp 15181 89
imp 108 15182
imp 15178 15183
all 15184
spec 125 6 3655
spec 15185 584 15186
spec 15174 861 15187
mp 1482 15188 3655
spec 102 584 3655
mp 15168 15189 15190
mp 2433 15164 15191
mp 819 15192 3655
intro 15193
intro 15194
gen 15195
gen 15196
mp 15106 3655 15197
mp 15002 15198 3655
intro 15199
mp 15108 15113 15200
intro 15201
mp 15111 15112 15202
intro 15203
mp 15072 15073 15204
intro 15205
mp 14819 3655 15206
* 1753 17
s 15208
= 2329 15209
imp 15210 89
all 15211
imp 15212 89
* 1 15209
+ 15214 2327
= 112 15215
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 15213 15220
imp 15221 89
= 634 15209
imp 15223 89
all 15224
imp 15225 89
+ 15214 127
= 112 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 15226 15232
imp 15233 89
* 9606 112
s 15235
= 1012 15236
imp 15237 89
all 15238
imp 15239 89
* 1 15236
+ 15241 267
= 127 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 15240 15247
imp 15248 89
= 7 15236
imp 15250 89
all 15251
imp 15252 89
+ 15241 5
= 127 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 15253 15259
imp 15260 89
imp 15261 3847
imp 15249 15262
* 3432 127
s 15264
= 169 15265
imp 15266 89
all 15267
imp 15268 89
* 1 15265
+ 15270 17
= 267 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15269 15276
imp 15277 89
= 7 15265
imp 15279 89
all 15280
imp 15281 89
+ 15270 5
= 267 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15282 15288
imp 15289 89
imp 15290 104
imp 15278 15291
all 15292
= 169 456
imp 15294 89
all 15295
imp 15296 89
+ 15118 17
= 584 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15297 15303
imp 15304 89
imp 15126 104
imp 15305 15306
all 15307
all 15308
= 591 534
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 532 15314
imp 15315 89
= 591 689
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 688 15321
imp 15322 89
imp 15323 104
imp 15316 15324
all 15325
all 15326
all 15327
spec 702 17 3655
spec 15328 5 15329
spec 15309 633 15330
spec 15293 112 15331
spec 15263 8715 15332
mp 15234 15333 3655
= 1012 635
imp 15335 89
all 15336
imp 15337 89
= 3330 861
imp 15339 89
all 15340
imp 15341 89
s 7747
= 7 15343
imp 15344 89
all 15345
imp 15346 89
* 1 15343
+ 15348 5
= 127 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15347 15354
imp 15355 89
= 832 15236
imp 15357 89
all 15358
imp 15359 89
+ 15241 830
= 127 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15360 15366
imp 15367 89
imp 15356 15368
imp 15342 15369
imp 2433 15103
all 15371
spec 15372 127 3655
spec 15370 1 15373
spec 92 633 3655
mp 15338 15374 15375
mp 15002 15376 3655
mp 15222 15334 15377
mp 14982 15207 15378
intro 15379
mp 14985 15026 15380
intro 15381
mp 15025 3655 15382
intro 15383
gen 15384
mp 15004 15018 15385
intro 15386
dne 15387
intro 15388
mp 1466 3655 3655
intro 15390
intro 15391
mp 2360 3655 15392
intro 15393
dne 15394
mp 1466 15389 15395
intro 15396
mp 868 3655 3655
intro 15398
intro 15399
mp 2360 3655 15400
intro 15401
dne 15402
mp 868 15397 15403
intro 15404
mp 2361 3655 3655
intro 15406
intro 15407
mp 2363 3655 15408
intro 15409
dne 15410
mp 2361 15405 15411
intro 15412
mp 247 3655 3655
intro 15414
intro 15415
mp 2363 3655 15416
intro 15417
dne 15418
mp 247 15413 15419
intro 15420
mp 2364 15421 3655
mp 14988 3655 15422
intro 15423
gen 15424
mp 2366 3655 15425
intro 15426
dne 15427
mp 14981 3655 15428
intro 15429
gen 15430
mp 2369 3655 15431
intro 15432
dne 15433
intro 15434
gen 15435
gen 15436
gen 15437
mp 2412 14980 15438
intro 15439
= 17 51
= 634 15074
imp 15442 89
all 15443
imp 15444 89
+ 15079 127
= 112 15446
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 15445 15451
imp 15452 89
= 7 15074
imp 15454 89
all 15455
imp 15456 89
+ 15079 5
= 112 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15457 15463
imp 15464 89
imp 15465 5404
imp 15453 15466
s 8861
= 169 15468
imp 15469 89
all 15470
imp 15471 89
* 1 15468
+ 15473 17
= 127 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
= 7 15468
imp 15482 89
all 15483
imp 15484 89
+ 15473 5
= 127 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15485 15491
imp 15492 89
imp 15493 104
imp 15481 15494
all 15495
= 584 534
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 532 15501
imp 15502 89
= 584 689
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 688 15508
imp 15509 89
imp 15510 104
imp 15503 15511
all 15512
all 15513
all 15514
spec 702 5 3655
spec 15515 1 15516
spec 700 0 15517
spec 15496 17 15518
spec 15467 51 15519
mp 1439 15520 3655
mp 247 15521 3655
intro 15522
mp 1439 3655 3655
intro 15524
intro 15525
mp 2346 3655 15526
intro 15527
dne 15528
mp 1439 15523 15529
intro 15530
mp 2345 3655 3655
intro 15532
intro 15533
mp 2346 3655 15534
intro 15535
dne 15536
mp 2345 15531 15537
intro 15538
mp 2347 3655 3655
intro 15540
intro 15541
mp 2349 3655 15542
intro 15543
dne 15544
mp 2347 15539 15545
intro 15546
mp 2349 3655 15416
intro 15548
dne 15549
mp 247 15547 15550
intro 15551
mp 2350 15552 3655
mp 15441 3655 15553
intro 15554
gen 15555
mp 2352 3655 15556
intro 15557
dne 15558
mp 12423 3655 15559
intro 15560
gen 15561
mp 2355 3655 15562
intro 15563
dne 15564
intro 15565
gen 15566
gen 15567
mp 2359 15440 15568
intro 15569
spec 988 1 3655
imp 3575 89
all 15572
imp 15573 89
imp 2727 89
all 15575
imp 12610 2192
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
spec 2201 17 3655
spec 15584 5 15585
imp 2816 2310
imp 15587 89
imp 15588 89
imp 1204 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
= 421 59
imp 15601 89
imp 2888 15602
imp 15603 89
imp 15604 89
imp 1075 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
spec 15598 59 3655
= 1012 1084
imp 15615 89
all 15616
imp 15617 89
+ 1089 267
= 17 15619
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 15618 15624
imp 15625 89
imp 15626 89
imp 1082 15627
imp 15628 89
imp 15629 89
imp 247 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
= 69 70
imp 15639 89
imp 2308 15640
imp 15641 89
imp 15642 89
imp 15638 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
spec 15611 5 3655
= 59 59
imp 15650 89
imp 2727 15651
imp 15652 89
imp 15653 89
imp 1547 15654
imp 15655 89
spec 15646 1 3655
mp 1547 3655 3655
mp 2727 3655 3655
mp 15650 15659 10001
intro 15660
mp 15653 15658 15661
intro 15662
mp 15656 15657 15663
intro 15664
mp 15648 15649 15665
intro 15666
mp 15613 15614 15667
intro 15668
mp 15600 3655 15669
intro 15670
gen 15671
mp 15576 15586 15672
intro 15673
dne 15674
mp 15574 3655 15675
intro 15676
gen 15677
mp 987 15571 15678
intro 15679
dne 15680
gen 15681
gen 15682
mp 2326 15570 15683
intro 15684
imp 2158 89
all 15686
imp 15687 89
= 304 18
imp 15688 15689
+ 2157 1
= 15691 51
imp 15692 89
all 15693
imp 15694 89
imp 15695 191
imp 15696 89
imp 15690 15697
imp 15698 89
imp 15699 89
all 15700
= 25 1002
imp 15702 89
all 15703
imp 15704 89
= 8 2157
imp 15705 15706
= 2160 17
imp 15708 89
all 15709
imp 15710 89
imp 15711 191
imp 15712 89
imp 15707 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
spec 998 8 3655
spec 15718 51 15719
imp 15576 89
imp 812 191
= 1881 267
imp 1040 1958
imp 15724 89
imp 15725 89
imp 15723 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
imp 117 15740
imp 15741 89
imp 15722 15742
imp 15743 89
imp 15744 89
all 15745
spec 2151 1 3655
spec 2150 5 15747
imp 2308 89
all 15749
imp 15750 89
spec 15749 1 3655
= 5423 2157
imp 2156 15753
imp 2164 1571
imp 15755 89
imp 15754 15756
imp 15757 89
imp 15758 15745
imp 15759 89
spec 2725 5 3655
mp 15758 3655 3655
mp 15744 15762 3655
intro 15763
mp 15760 15761 15764
intro 15765
mp 2727 15752 15766
intro 15767
mp 15751 3655 15768
intro 15769
gen 15770
mp 15746 15748 15771
intro 15772
dne 15773
mp 15721 3655 15774
intro 15775
gen 15776
mp 15701 15720 15777
intro 15778
dne 15779
gen 15780
gen 15781
mp 2202 15685 15782
intro 15783
+ 15127 1
= 15785 17
imp 15786 89
all 15787
imp 15788 89
imp 15789 191
= 25 371
imp 15791 89
all 15792
imp 15793 89
= 1143 861
= 1012 2033
imp 15796 89
all 15797
imp 15798 89
+ 2038 267
= 17 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15799 15805
imp 15806 89
imp 15807 89
imp 2030 15808
imp 15809 89
imp 15810 89
imp 247 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15819 1845
imp 15820 89
imp 15821 89
imp 15795 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15794 15836
imp 15837 89
imp 15790 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
all 15843
imp 2151 15844
all 15845
imp 313 191
= 25 0
imp 15848 89
all 15849
imp 15850 89
= 1143 0
= 1012 234
imp 15853 89
all 15854
imp 15855 89
+ 239 267
= 17 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15856 15862
imp 15863 89
imp 15864 89
imp 927 15865
imp 15866 89
imp 15867 89
imp 247 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 15876 1845
imp 15877 89
imp 15878 89
imp 15852 15879
imp 15880 89
imp 15881 89
all 15882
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
imp 15851 15893
imp 15894 89
imp 15847 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
all 15900
ind 2151
imp 317 1000
imp 216 89
all 15904
imp 15905 89
imp 15876 1118
imp 15907 89
imp 15908 89
imp 6146 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15906 15923
imp 15924 89
imp 15903 15925
imp 15926 89
spec 15898 0 3655
imp 317 15927
spec 1141 0 3655
spec 15929 1 15930
imp 9928 317
imp 97 15932
spec 210 0 3655
spec 15933 1 15934
spec 97 1 3655
mp 97 15935 15936
refl 0
law 15938
subst 191 0 1 3655 15939
mp 191 3655 15940
intro 15941
mp 9928 15937 15942
mp 317 15931 15943
mp 15927 15928 15944
intro 15945
mp 15900 3655 15946
intro 15947
imp 317 1341
imp 15876 1990
imp 15950 89
imp 15951 89
imp 6146 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15906 15966
imp 15967 89
imp 15949 15968
imp 15969 89
spec 15898 51 3655
subst 5192 1 0 3655 5229
spec 1422 0 3655
subst 15970 0 1 15972 15973
mp 15970 15971 15974
intro 15975
mp 15900 3655 15976
intro 15977
mp 192 15948 15978
intro 15979
dne 15980
gen 15981
mp 15901 15902 15982
spec 198 1 3655
mp 192 15984 3655
= 2083 112
imp 15986 89
all 15987
imp 15988 89
imp 15989 191
= 113 633
imp 15991 89
all 15992
imp 15993 89
= 1881 1048
imp 2117 1958
imp 15996 89
imp 15997 89
imp 15995 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 15994 16012
imp 16013 89
imp 15990 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 15178 191
= 1143 591
imp 1906 1845
imp 16022 89
imp 16023 89
imp 16021 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 12408 16038
imp 16039 89
imp 16020 16040
imp 16041 89
imp 16042 89
all 16043
= 1012 17
imp 16045 89
all 16046
imp 16047 89
imp 16048 191
= 1143 762
imp 1613 1845
imp 16051 89
imp 16052 89
imp 16050 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 7517 16067
imp 16068 89
imp 16049 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
spec 16074 1 3655
= 1754 127
imp 16076 89
all 16077
imp 16078 89
imp 16079 191
= 128 635
imp 16081 89
all 16082
imp 16083 89
= 1577 1013
imp 1795 2543
imp 16086 89
imp 16087 89
imp 16085 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16084 16102
imp 16103 89
imp 16080 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
= 1012 371
imp 16110 89
all 16111
imp 16112 89
imp 16113 191
= 2022 762
imp 1613 2061
imp 16116 89
imp 16117 89
imp 16115 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 2905 16132
imp 16133 89
imp 16114 16134
imp 16135 89
imp 16136 89
all 16137
imp 12292 89
all 16139
imp 16140 89
spec 16141 6 3655
= 9607 267
imp 16143 89
all 16144
imp 16145 89
imp 16146 191
= 2248 861
imp 16148 89
all 16149
imp 16150 89
= 2253 1153
imp 9641 2914
imp 16153 89
imp 16154 89
imp 16152 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16151 16169
imp 16170 89
imp 16147 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16079 216
imp 1648 1802
imp 16178 89
imp 16179 89
imp 1795 16180
imp 16181 89
imp 16182 89
imp 16085 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16084 16197
imp 16198 89
imp 16177 16199
imp 16200 89
spec 16174 8 3655
= 9607 5
imp 16203 89
all 16204
imp 16205 89
= 18 0
imp 16206 16207
= 8 861
imp 16209 89
all 16210
imp 16211 89
= 1002 1153
* 59 2227
= 16214 17
imp 16215 89
imp 1109 16216
imp 16217 89
imp 16218 89
imp 1075 16219
imp 16220 89
imp 16221 89
imp 9641 16222
imp 16223 89
imp 16224 89
imp 16213 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16212 16239
imp 16240 89
imp 16208 16241
imp 16242 89
subst 7763 112 168 3655 8196
= 1012 112
imp 16245 89
all 16246
imp 16247 89
imp 16248 1571
= 113 267
imp 16250 89
all 16251
imp 16252 89
= 1881 762
imp 1613 1933
imp 16255 89
imp 16256 89
imp 16254 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 16253 16271
imp 16272 89
imp 16249 16273
imp 16274 89
imp 13881 2655
imp 3364 2666
imp 16277 89
imp 16278 89
imp 13887 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 13886 16293
imp 16294 89
imp 16276 16295
imp 16296 89
= 3330 633
imp 16298 89
all 16299
imp 16300 89
imp 16301 191
= 1688 795
imp 3364 1731
imp 16304 89
imp 16305 89
imp 16303 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 12650 16320
imp 16321 89
imp 16302 16322
imp 16323 89
= 9607 633
imp 16325 89
all 16326
imp 16327 89
imp 16328 15848
= 634 861
imp 16330 89
all 16331
imp 16332 89
= 1688 1153
* 59 14209
= 16335 17
imp 16336 89
imp 1109 16337
imp 16338 89
imp 16339 89
imp 1724 16340
imp 16341 89
imp 16342 89
imp 9641 16343
imp 16344 89
imp 16345 89
imp 16334 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16333 16360
imp 16361 89
imp 16329 16362
imp 16363 89
imp 16324 16364
imp 16297 16365
= 1207 267
imp 16367 89
all 16368
imp 16369 89
imp 16370 1571
= 2248 591
imp 16372 89
all 16373
imp 16374 89
= 2253 1004
imp 1257 2281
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
= 1207 635
imp 16398 89
all 16399
imp 16400 89
imp 16401 191
= 6704 1004
imp 1257 6744
imp 16404 89
imp 16405 89
imp 16403 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 12704 16420
imp 16421 89
imp 16402 16422
imp 16423 89
= 9695 635
imp 16425 89
all 16426
imp 16427 89
imp 16428 216
= 1012 1048
imp 16430 89
all 16431
imp 16432 89
= 6704 1621
imp 4915 1802
imp 16435 89
imp 16436 89
imp 9725 16437
imp 16438 89
imp 16439 89
imp 16434 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16433 16454
imp 16455 89
imp 16429 16456
imp 16457 89
imp 16424 16458
imp 16397 16459
all 16460
imp 6364 1571
= 113 762
imp 16463 89
all 16464
imp 16465 89
= 1881 1145
imp 7248 1933
imp 16468 89
imp 16469 89
imp 16467 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16466 16484
imp 16485 89
imp 16462 16486
imp 16487 89
= 4145 371
imp 16489 89
all 16490
imp 16491 89
imp 16492 191
= 2022 1145
imp 7248 2061
imp 16495 89
imp 16496 89
imp 16494 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 6601 16511
imp 16512 89
imp 16493 16513
imp 16514 89
+ 3935 1
= 16516 371
imp 16517 89
all 16518
imp 16519 89
imp 16520 216
= 2022 1586
imp 10930 2120
imp 16523 89
imp 16524 89
imp 16522 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 6359 16539
imp 16540 89
imp 16521 16541
imp 16542 89
imp 16515 16543
imp 16488 16544
all 16545
all 16546
spec 2146 127 3655
spec 16547 17 16548
spec 16461 5 16549
spec 16366 1 16550
mp 16275 16551 3655
mp 16136 16552 3655
subst 16243 168 112 16244 16553
mp 16201 16202 16554
intro 16555
mp 16176 3655 16556
intro 16557
gen 16558
mp 16138 16142 16559
intro 16560
dne 16561
mp 16109 3655 16562
intro 16563
gen 16564
mp 16044 16075 16565
intro 16566
dne 16567
mp 16019 3655 16568
intro 16569
gen 16570
mp 196 15985 16571
intro 16572
dne 16573
mp 15843 3655 16574
intro 16575
+ 271 1
= 16577 5
imp 16578 89
all 16579
imp 16580 89
imp 16581 1341
= 8 168
imp 16583 89
all 16584
imp 16585 89
= 1002 635
= 1012 3937
imp 16588 89
all 16589
imp 16590 89
+ 3942 267
= 17 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16591 16597
imp 16598 89
imp 16599 89
imp 6153 16600
imp 16601 89
imp 16602 89
imp 247 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 1990
imp 16612 89
imp 16613 89
imp 16587 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16586 16628
imp 16629 89
imp 16582 16630
imp 16631 89
spec 15841 51 3655
= 15785 5
imp 16634 89
all 16635
imp 16636 89
imp 16637 1341
= 8 371
imp 16639 89
all 16640
imp 16641 89
= 1002 861
imp 15819 1990
imp 16644 89
imp 16645 89
imp 16643 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16642 16660
imp 16661 89
imp 16638 16662
imp 16663 89
spec 1422 6 3655
subst 16664 0 1 15972 16665
mp 16632 16633 16666
intro 16667
mp 15843 3655 16668
intro 16669
mp 192 16576 16670
intro 16671
dne 16672
gen 16673
intro 16674
gen 16675
mp 15846 15983 16676
mp 2152 15784 16677
intro 16678
imp 14903 89
= 17 112
imp 16681 89
imp 5404 89
imp 16683 15182
imp 707 16684
spec 210 17 3655
spec 16685 112 16686
mp 1880 16687 9895
subst 4682 17 112 3655 5072
mp 14903 3655 16689
intro 16690
mp 16682 16688 16691
imp 1758 16207
imp 1724 16219
imp 16694 89
imp 16695 89
imp 1795 16696
imp 16697 89
imp 16698 89
imp 1760 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 639 16713
imp 16714 89
imp 16693 16715
imp 16716 89
imp 1682 1571
imp 1724 1654
imp 16719 89
imp 16720 89
imp 1613 16721
imp 16722 89
imp 16723 89
imp 1689 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 1687 16738
imp 16739 89
imp 16718 16740
imp 16741 89
+ 633 5
= 16743 267
imp 3334 13113
imp 3364 13288
imp 16746 89
imp 16747 89
imp 3340 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 3339 16762
imp 16763 89
imp 16745 16764
imp 16765 89
= 3330 635
imp 16767 89
all 16768
imp 16769 89
imp 16770 191
= 1012 584
imp 16772 89
all 16773
imp 16774 89
= 6704 795
imp 3364 6744
imp 16777 89
imp 16778 89
imp 16776 16779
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
imp 16775 16793
imp 16794 89
imp 16771 16795
imp 16796 89
= 113 0
imp 9611 16798
* 59 11241
= 16800 17
imp 16801 89
imp 1109 16802
imp 16803 89
imp 16804 89
imp 4915 16805
imp 16806 89
imp 16807 89
imp 9641 16808
imp 16809 89
imp 16810 89
imp 9617 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 9616 16825
imp 16826 89
imp 16799 16827
imp 16828 89
imp 16797 16829
imp 16766 16830
imp 16744 16831
+ 635 17
= 16833 584
= 1207 861
imp 16835 89
all 16836
imp 16837 89
imp 16838 191
= 3330 591
imp 16840 89
all 16841
imp 16842 89
= 3486 1004
imp 1257 6840
imp 16845 89
imp 16846 89
imp 16844 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16843 16861
imp 16862 89
imp 16839 16863
imp 16864 89
= 9695 861
imp 16866 89
all 16867
imp 16868 89
imp 16869 216
= 3330 1048
imp 16871 89
all 16872
imp 16873 89
= 3486 1621
imp 3523 1802
imp 16876 89
imp 16877 89
imp 9725 16878
imp 16879 89
imp 16880 89
imp 16875 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 16874 16895
imp 16896 89
imp 16870 16897
imp 16898 89
imp 16865 16899
imp 7785 16900
imp 16834 16901
all 16902
= 14249 591
= 4145 1048
imp 16905 89
all 16906
imp 16907 89
imp 16908 191
= 1207 762
imp 16910 89
all 16911
imp 16912 89
= 6196 1145
imp 7248 6310
imp 16915 89
imp 16916 89
imp 16914 16917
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
imp 16913 16931
imp 16932 89
imp 16909 16933
imp 16934 89
= 16516 1048
imp 16936 89
all 16937
imp 16938 89
imp 16939 216
= 1207 1013
imp 16941 89
all 16942
imp 16943 89
= 6196 1586
imp 6232 1802
imp 16946 89
imp 16947 89
imp 10930 16948
imp 16949 89
imp 16950 89
imp 16945 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16944 16965
imp 16966 89
imp 16940 16967
imp 16968 89
imp 16935 16969
imp 13976 16970
imp 16904 16971
all 16972
all 16973
= 1565 762
= 4162 127
imp 16976 89
all 16977
imp 16978 89
imp 16979 1571
= 128 795
imp 16981 89
all 16982
imp 16983 89
= 1577 1266
imp 7318 1657
imp 16986 89
imp 16987 89
imp 16985 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 16984 17002
imp 17003 89
imp 16980 17004
imp 17005 89
= 4162 633
imp 17007 89
all 17008
imp 17009 89
imp 17010 191
= 634 795
imp 17012 89
all 17013
imp 17014 89
= 1688 1266
imp 7318 1731
imp 17017 89
imp 17018 89
imp 17016 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17015 17033
imp 17034 89
imp 17011 17035
imp 17036 89
= 10519 633
imp 17038 89
all 17039
imp 17040 89
imp 17041 216
= 634 1153
imp 17043 89
all 17044
imp 17045 89
= 1688 1267
imp 10554 1805
imp 17048 89
imp 17049 89
imp 17047 17050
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
imp 17061 89
all 17062
imp 17063 89
imp 17046 17064
imp 17065 89
imp 17042 17066
imp 17067 89
imp 17037 17068
imp 17006 17069
imp 16975 17070
all 17071
all 17072
all 17073
spec 1833 127 3655
spec 17074 112 17075
spec 16974 1 17076
spec 16903 17 17077
spec 16832 5 17078
mp 2018 17079 3655
mp 9557 17080 3655
mp 16742 17081 3655
mp 16717 3655 17082
intro 17083
gen 17084
mp 2020 16692 17085
intro 17086
dne 17087
mp 2141 3655 17088
intro 17089
= 1 18
= 13 51
= 737 112
imp 17093 89
all 17094
imp 17095 89
imp 17096 1341
= 113 112
imp 17098 89
all 17099
imp 17100 89
= 1881 584
imp 1930 1398
imp 17103 89
imp 17104 89
imp 1180 17105
imp 17106 89
imp 17107 89
imp 17102 17108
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
imp 17119 89
all 17120
imp 17121 89
imp 17101 17122
imp 17123 89
imp 17097 17124
imp 17125 89
imp 17096 1571
imp 1180 1933
imp 17128 89
imp 17129 89
imp 17102 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17101 17144
imp 17145 89
imp 17127 17146
imp 17147 89
= 634 127
imp 17149 89
all 17150
imp 17151 89
imp 17152 2655
= 128 127
imp 17154 89
all 17155
imp 17156 89
= 1577 591
imp 1906 2666
imp 17159 89
imp 17160 89
imp 17158 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17157 17175
imp 17176 89
imp 17153 17177
imp 17178 89
imp 17152 191
imp 1906 2543
imp 17181 89
imp 17182 89
imp 17158 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17157 17197
imp 17198 89
imp 17180 17199
imp 17200 89
imp 17201 5188
imp 17179 17202
= 1012 267
imp 17204 89
all 17205
imp 17206 89
imp 17207 1571
= 2248 267
imp 17209 89
all 17210
imp 17211 89
= 2253 762
imp 1613 2281
imp 17214 89
imp 17215 89
imp 17213 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17212 17230
imp 17231 89
imp 17208 17232
imp 17233 89
imp 17207 191
imp 1613 2914
imp 17236 89
imp 17237 89
imp 17213 17238
imp 17239 89
imp 17240 89
all 17241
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
imp 17212 17252
imp 17253 89
imp 17235 17254
imp 17255 89
imp 17256 104
imp 17234 17257
all 17258
imp 6964 1571
= 113 584
imp 17261 89
all 17262
imp 17263 89
= 1881 795
imp 3364 1933
imp 17266 89
imp 17267 89
imp 17265 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17264 17282
imp 17283 89
imp 17260 17284
imp 17285 89
imp 6964 191
imp 3364 1958
imp 17288 89
imp 17289 89
imp 17265 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17264 17304
imp 17305 89
imp 17287 17306
imp 17307 89
imp 17308 104
imp 17286 17309
all 17310
all 17311
spec 1984 17 3655
spec 17312 17 17313
spec 17259 5 17314
spec 17203 51 17315
subst 2687 112 17 3655 3655
mp 17148 17316 17317
spec 2011 17 3655
mp 17126 17318 17319
subst 12263 5 51 17320 12302
= 304 51
imp 1752 191
imp 1682 17323
spec 12295 168 12296
spec 17324 1 17325
subst 7763 112 17 3655 8196
spec 92 168 3655
subst 6930 17 112 17327 17328
mp 2016 17326 17329
mp 2082 17330 3655
subst 5192 1 0 17331 5229
add0 51
law 17333
subst 17322 0 1 17332 17334
subst 17092 51 5 17321 17335
refl 8
law 17337
subst 17091 8 51 17336 17338
imp 6930 1341
= 1688 127
imp 1724 1398
imp 17342 89
imp 17343 89
imp 1368 17344
imp 17345 89
imp 17346 89
imp 17341 17347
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
imp 15182 17361
imp 17362 89
imp 17340 17363
imp 17364 89
= 371 193
subst 17366 17 112 17327 9793
spec 2011 168 3655
subst 17365 168 371 17367 17368
subst 9579 51 8 17339 17369
mp 2141 3655 17370
intro 17371
mp 16680 17090 17372
intro 17373
dne 17374
mp 2141 3655 17375
intro 17376
= 13 0
= 2 0
= 113 371
imp 17380 89
all 17381
imp 17382 89
imp 707 3826
imp 1570 17384
spec 3835 17 3838
spec 17385 168 17386
mp 1875 17387 3655
spec 102 17 3655
mp 17383 17388 17389
mp 2016 17326 17390
mp 2082 17391 3655
subst 5192 1 0 17392 5229
add0 0
law 17394
subst 17379 0 1 17393 17395
subst 17378 0 5 12303 17396
subst 17091 8 0 17397 17338
imp 9760 1000
imp 1795 1118
imp 17400 89
imp 17401 89
imp 9766 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 9765 17416
imp 17417 89
imp 17399 17418
imp 17419 89
imp 9760 17420
spec 1141 371 3655
spec 17421 168 17422
mp 2087 17423 12352
subst 9579 0 8 17398 17424
mp 2141 3655 17425
intro 17426
mp 9890 17377 17427
intro 17428
dne 17429
intro 17430
intro 17431
gen 17432
gen 17433
gen 17434
gen 17435
mp 2147 16679 17436
intro 17437
= 169 17
imp 17439 89
all 17440
imp 17441 89
imp 17442 1341
= 25 17
imp 17444 89
all 17445
imp 17446 89
= 1143 267
imp 1204 1398
imp 17449 89
imp 17450 89
imp 1040 17451
imp 17452 89
imp 17453 89
imp 17448 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17447 17468
imp 17469 89
imp 17443 17470
imp 17471 89
* 52 51
= 17473 1
= 5463 5
= 7135 17
= 1393 5
imp 17477 17126
imp 1451 17478
imp 1547 17479
imp 1547 17480
imp 17476 17481
= 6117 112
imp 17152 1341
imp 1648 1398
imp 17485 89
imp 17486 89
imp 1906 17487
imp 17488 89
imp 17489 89
imp 17158 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17157 17504
imp 17505 89
imp 17484 17506
imp 17507 89
imp 1394 17508
imp 1451 17509
imp 2226 17510
imp 15638 17511
imp 17483 17512
all 17513
= 2958 127
imp 17207 1341
imp 2278 1398
imp 17517 89
imp 17518 89
imp 1613 17519
imp 17520 89
imp 17521 89
imp 17213 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17212 17536
imp 17537 89
imp 17516 17538
imp 17539 89
imp 1394 17540
imp 1451 17541
imp 1075 17542
imp 1368 17543
imp 17515 17544
all 17545
all 17546
= 3330 584
imp 17548 89
all 17549
imp 17550 89
imp 17551 1341
= 1219 795
imp 1294 1398
imp 17554 89
imp 17555 89
imp 3364 17556
imp 17557 89
imp 17558 89
imp 17553 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 4311 17573
imp 17574 89
imp 17552 17575
imp 17576 89
imp 1394 17577
imp 1109 17578
imp 1204 17579
imp 1040 17580
imp 17448 17581
all 17582
all 17583
all 17584
= 1207 591
imp 17586 89
all 17587
imp 17588 89
imp 17589 1212
= 2756 591
imp 17591 89
all 17592
imp 17593 89
= 2761 1004
imp 2786 1300
imp 17596 89
imp 17597 89
imp 1257 17598
imp 17599 89
imp 17600 89
imp 17595 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17594 17615
imp 17616 89
imp 17590 17617
imp 17618 89
imp 1206 17619
imp 1109 17620
imp 1930 17621
imp 1180 17622
imp 17102 17623
all 17624
all 17625
all 17626
all 17627
imp 13839 1212
imp 7248 1303
imp 17630 89
imp 17631 89
imp 13845 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 13844 17646
imp 17647 89
imp 17629 17648
imp 17649 89
imp 1206 17650
imp 1109 17651
imp 1204 17652
imp 1906 17653
imp 16021 17654
all 17655
all 17656
all 17657
all 17658
all 17659
spec 1335 5 3655
spec 17660 5 17661
spec 17628 51 17662
spec 17585 0 17663
spec 17547 1 17664
spec 17514 1 17665
spec 17482 51 17666
add0 5
law 17668
mp 17475 17667 17669
mp 952 17670 3655
mp 952 17671 3655
mp 938 17672 3655
* 8285 51
= 17674 1
= 17674 52
refl 17473
law 17677
subst 17676 52 1 8723 17678
subst 17675 52 1 8723 17679
mp 17474 17673 17680
mp 17472 3655 17681
intro 17682
gen 17683
mp 987 15571 17684
intro 17685
dne 17686
gen 17687
mp 2012 17438 17688
intro 17689
= 127 112
= 267 127
= 584 267
* 584 193
* 267 193
= 17694 17695
* 591 193
= 17697 17694
= 591 584
imp 17698 17699
* 762 193
= 17701 221
= 762 5
imp 17702 17703
all 17704
spec 229 584 3655
spec 17705 267 17706
spec 17700 1 17707
= 8337 3849
* 591 421
= 17710 1
* 267 69
* 69 267
* 421 584
= 17714 1
* 584 421
= 1 17716
= 17716 1
= 17716 3849
refl 17712
law 17720
subst 17719 69 5432 8238 17721
subst 17718 10060 10046 10217 17722
subst 17717 17712 10046 17723 17721
= 17714 3850
refl 17713
law 17726
subst 17725 69 5432 8238 17727
subst 17715 10305 10046 10351 17728
subst 17715 10046 17712 17724 17729
= 1 17714
imp 7288 10524
imp 3719 10560
imp 17733 89
imp 17734 89
imp 7318 17735
imp 17736 89
imp 17737 89
imp 7294 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 7293 17752
imp 17753 89
imp 17732 17754
imp 17755 89
imp 7800 10590
imp 4481 10626
imp 17758 89
imp 17759 89
imp 7389 17760
imp 17761 89
imp 17762 89
imp 7806 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 7805 17777
imp 17778 89
imp 17757 17779
imp 17780 89
* 326 584
= 17782 127
imp 9907 17783
imp 11350 17784
imp 11543 17785
imp 11519 17786
imp 17781 17787
imp 7876 10693
imp 4587 10740
imp 17790 89
imp 17791 89
imp 7917 17792
imp 17793 89
imp 17794 89
imp 7882 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 7881 17809
imp 17810 89
imp 17789 17811
imp 17812 89
= 10794 267
imp 9440 17814
imp 1294 17815
imp 11601 17816
imp 11577 17817
imp 17813 17818
all 17819
imp 7963 10807
imp 8030 10880
imp 17822 89
imp 17823 89
imp 8006 17824
imp 17825 89
imp 17826 89
imp 7971 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 7969 17841
imp 17842 89
imp 17821 17843
imp 17844 89
imp 2786 10931
imp 7248 17846
imp 11635 17847
imp 17845 17848
all 17849
all 17850
imp 11646 10943
imp 11679 11016
imp 17853 89
imp 17854 89
imp 8117 17855
imp 17856 89
imp 17857 89
imp 11655 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 11653 17872
imp 17873 89
imp 17852 17874
imp 17875 89
imp 3719 11041
imp 7318 17877
imp 7294 17878
imp 17876 17879
all 17880
all 17881
all 17882
spec 11820 267 11897
spec 17883 127 17884
spec 17851 112 17885
spec 17820 17 17886
spec 17788 5 17887
mp 17756 17888 3655
mp 11468 17889 3655
mp 11350 17890 3655
mp 1906 17891 3655
mp 1075 17892 3655
subst 17731 17713 112 17893 17727
subst 3847 17713 17712 17730 17894
subst 12030 112 17712 17895 11907
subst 8242 8232 8200 12031 8240
= 17710 8337
* 584 69
refl 17899
law 17900
subst 17898 69 5432 8238 17901
subst 17711 8324 8200 8374 17902
subst 17711 8200 8232 17897 17903
subst 17711 8232 17712 17896 17904
subst 17709 69 193 3655 17905
mp 17696 17708 17906
mp 17693 3655 17907
intro 17908
gen 17909
mp 9922 10005 17910
intro 17911
dne 17912
mp 17692 3655 17913
intro 17914
gen 17915
mp 7579 7580 17916
intro 17917
dne 17918
mp 17691 3655 17919
intro 17920
gen 17921
mp 9909 9910 17922
intro 17923
dne 17924
mp 14903 3655 17925
intro 17926
gen 17927
mp 9909 9910 17928
intro 17929
dne 17930
mp 37 3655 17931
intro 17932
gen 17933
mp 1879 9895 17934
intro 17935
dne 17936
mp 104 3655 17937
intro 17938
spec 12265 1 12297
mp 1875 17940 3655
mp 1979 17941 3655
subst 5192 1 0 17942 5229
subst 5188 0 1 17943 12300
mp 104 3655 17944
intro 17945
mp 9890 17939 17946
intro 17947
dne 17948
intro 17949
intro 17950
gen 17951
gen 17952
gen 17953
gen 17954
mp 1985 17690 17955
intro 17956
mp 1842 3655 3655
intro 17958
intro 17959
mp 1865 3655 17960
intro 17961
dne 17962
mp 1841 17963 3655
intro 17964
intro 17965
gen 17966
gen 17967
gen 17968
mp 1871 17957 17969
intro 17970
imp 1478 317
all 17972
imp 1836 17973
all 17974
imp 1451 317
all 17976
ind 1836
spec 1453 1 3655
mp 1451 17979 3655
subst 5192 1 51 17980 5229
spec 308 0 3655
subst 317 51 1 17981 17982
intro 17983
gen 17984
mp 17977 17978 17985
imp 2433 924
all 17987
all 17988
imp 17989 2452
imp 17990 89
imp 17991 89
imp 247 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
= 5 376
imp 18001 89
imp 1109 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18000 18007
spec 1522 5 3655
spec 18008 1 18009
mp 1478 18010 3655
subst 12263 5 1513 3655 12302
= 304 371
imp 18013 89
all 18014
imp 18015 89
= 304 633
imp 18017 89
all 18018
imp 18019 89
= 304 640
imp 18021 89
all 18022
imp 18023 89
imp 317 18024
imp 18020 18025
spec 324 168 3655
spec 18026 1 18027
mp 18016 18028 6931
imp 1109 317
spec 18030 1 3655
mp 1512 18031 3655
mp 317 18029 18032
subst 317 1513 5 18012 18033
intro 18034
mp 1514 3655 3655
intro 18036
intro 18037
mp 1516 3655 18038
intro 18039
dne 18040
mp 1514 18035 18041
intro 18042
mp 1512 3655 3655
intro 18044
intro 18045
mp 1516 3655 18046
intro 18047
dne 18048
mp 1512 18043 18049
intro 18050
mp 1517 18051 3655
mp 313 3655 18052
intro 18053
gen 18054
mp 1519 18011 18055
intro 18056
dne 18057
intro 18058
gen 18059
intro 18060
gen 18061
mp 17975 17986 18062
mp 1837 17971 18063
intro 18064
imp 9611 16207
imp 4915 16219
imp 18067 89
imp 18068 89
imp 9641 18069
imp 18070 89
imp 18071 89
imp 9617 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 9616 18086
imp 18087 89
imp 18066 18088
imp 18089 89
imp 16869 5395
* 59 2739
= 18092 17
imp 18093 89
imp 1109 18094
imp 18095 89
imp 18096 89
imp 3523 18097
imp 18098 89
imp 18099 89
imp 9725 18100
imp 18101 89
imp 18102 89
imp 16875 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 16874 18117
imp 18118 89
imp 18091 18119
imp 18120 89
imp 16939 6146
* 59 2734
= 18123 17
imp 18124 89
imp 1109 18125
imp 18126 89
imp 18127 89
imp 6232 18128
imp 18129 89
imp 18130 89
imp 10930 18131
imp 18132 89
imp 18133 89
imp 16945 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 16944 18148
imp 18149 89
imp 18122 18150
imp 18151 89
* 635 1
* 1083 18153
* 18154 1002
= 18155 10040
s 10037
+ 18157 1
= 18158 3937
imp 18159 89
all 18160
imp 18161 89
+ 3942 10037
= 17 18163
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18162 18168
imp 18169 89
imp 18170 89
imp 6153 18171
imp 18172 89
imp 18173 89
imp 247 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
s 10038
+ 18183 1
= 18184 2033
imp 18185 89
all 18186
imp 18187 89
+ 2038 10038
= 17 18189
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
imp 18188 18194
imp 18195 89
imp 18196 89
imp 2030 18197
imp 18198 89
imp 18199 89
imp 247 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
+ 861 635
= 18209 1048
+ 1048 861
= 18211 1013
imp 2030 4012
imp 18213 89
imp 18214 89
imp 247 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
* 10040 1
* 18224 1796
= 18225 10037
= 1796 0
imp 10523 18227
* 59 3658
= 18229 17
imp 18230 89
imp 1109 18231
imp 18232 89
imp 18233 89
imp 4741 18234
imp 18235 89
imp 18236 89
imp 10554 18237
imp 18238 89
imp 18239 89
imp 10530 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 10529 18254
imp 18255 89
imp 18228 18256
imp 18257 89
imp 18226 18258
imp 18223 18259
imp 10489 18260
imp 10516 18261
imp 18212 18262
+ 1013 1048
= 18264 1153
= 737 1699
imp 18266 89
all 18267
imp 18268 89
+ 1704 112
= 17 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18269 18275
imp 18276 89
imp 18277 89
imp 1696 18278
imp 18279 89
imp 18280 89
imp 247 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
= 16214 10038
= 2227 0
imp 10589 18291
* 59 4419
= 18293 17
imp 18294 89
imp 1109 18295
imp 18296 89
imp 18297 89
imp 4844 18298
imp 18299 89
imp 18300 89
imp 10620 18301
imp 18302 89
imp 18303 89
imp 10596 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 10595 18318
imp 18319 89
imp 18292 18320
imp 18321 89
imp 18290 18322
imp 18289 18323
imp 4915 18324
imp 10679 18325
imp 18265 18326
all 18327
+ 1153 1013
= 18329 1621
= 737 1770
imp 18331 89
all 18332
imp 18333 89
+ 1775 112
= 17 18335
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
imp 18334 18340
imp 18341 89
imp 18342 89
imp 1767 18343
imp 18344 89
imp 18345 89
imp 247 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
= 2739 0
imp 10692 18355
* 59 4525
= 18357 17
imp 18358 89
imp 1109 18359
imp 18360 89
imp 18361 89
imp 4978 18362
imp 18363 89
imp 18364 89
imp 10734 18365
imp 18366 89
imp 18367 89
imp 10699 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 10698 18382
imp 18383 89
imp 18356 18384
imp 18385 89
imp 18093 18386
imp 18354 18387
imp 3523 18388
imp 9725 18389
imp 18330 18390
all 18391
all 18392
= 2734 0
imp 10806 18394
* 59 6713
= 18396 17
imp 18397 89
imp 1109 18398
imp 18399 89
imp 18400 89
imp 10874 18401
imp 18402 89
imp 18403 89
imp 10850 18404
imp 18405 89
imp 18406 89
imp 10814 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 10812 18421
imp 18422 89
imp 18395 18423
imp 18424 89
imp 18124 18425
imp 1109 18426
imp 6232 18427
imp 10930 18428
imp 16945 18429
all 18430
all 18431
all 18432
imp 10942 1212
imp 11010 1300
imp 18435 89
imp 18436 89
imp 10986 18437
imp 18438 89
imp 18439 89
imp 10950 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 10948 18454
imp 18455 89
imp 18434 18456
imp 18457 89
imp 1206 18458
imp 1109 18459
imp 4741 18460
imp 10554 18461
imp 10530 18462
all 18463
all 18464
all 18465
all 18466
= 1143 1230
= 11049 584
imp 18469 89
all 18470
imp 18471 89
imp 18472 1212
= 1214 3488
imp 18474 89
all 18475
imp 18476 89
= 1219 4809
imp 11097 1303
imp 18479 89
imp 18480 89
imp 18478 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18477 18495
imp 18496 89
imp 18473 18497
imp 18498 89
imp 1206 18499
imp 1109 18500
imp 1204 18501
imp 10620 18502
imp 18468 18503
all 18504
all 18505
all 18506
all 18507
all 18508
spec 1335 1048 3655
spec 18509 861 18510
spec 18467 1002 18511
spec 18433 635 18512
spec 18393 10040 18513
spec 18328 1083 18514
spec 18263 18153 18515
= 18211 1
+ 861 267
s 18518
+ 1048 584
s 18520
= 18521 193
refl 18519
law 18523
subst 18522 18518 591 3655 18524
+ 51 4268
+ 51 18526
= 1 18521
= 18521 1
+ 18526 51
+ 51 4278
+ 18531 51
= 18532 1
+ 4268 51
+ 51 18534
+ 4278 51
+ 51 18536
= 18537 304
= 18536 1
+ 267 8280
+ 584 304
+ 51 1214
= 18541 18542
+ 591 8
+ 5 2756
= 18544 18545
all 18546
spec 34 267 3655
spec 18547 51 18548
spec 18543 584 18549
+ 267 3060
+ 584 3062
= 18552 1214
refl 18551
law 18554
subst 18553 3060 8280 8310 18555
+ 584 2756
= 4283 18557
+ 4334 1
= 18559 18544
all 18560
spec 23 267 3655
spec 18561 584 18562
spec 18558 51 18563
subst 18539 18551 18540 18556 18564
subst 18539 18540 18526 18550 18565
refl 18535
law 18567
subst 18538 18534 18526 18566 18568
+ 18531 1
+ 51 4283
= 18570 18571
spec 11314 4268 11315
spec 18572 51 18573
subst 18533 18535 18527 18569 18574
s 18526
= 1 18532
+ 18526 0
s 18578
+ 18531 0
s 18580
= 18581 193
add0 18526
law 18583
refl 18579
law 18585
subst 18582 18578 18526 18584 18586
addS 18526 0
law 18588
subst 18533 18579 18576 18587 18589
refl 18530
law 18591
subst 18577 18530 18576 18590 18592
= 18520 1
+ 8280 267
+ 8282 584
= 18596 1
+ 51 2227
+ 51 2739
= 18599 304
spec 8308 267 8309
refl 18598
law 18602
subst 18600 2227 4268 18601 18603
+ 8282 1
+ 51 2756
= 18605 18606
spec 11314 584 11315
spec 18607 267 18608
subst 18597 18598 18526 18604 18609
= 18520 4235
= 1048 1
= 1 3062
= 3062 1
= 10274 193
add0 584
law 18616
refl 4243
law 18618
subst 18615 4242 584 18617 18619
addS 584 0
law 18621
subst 18614 4243 861 18620 18622
refl 3060
law 18624
subst 18613 3060 861 18623 18625
subst 18612 3060 8280 8310 18626
refl 18518
law 18628
subst 18611 861 8280 18627 18629
subst 18594 18595 18526 18610 18630
subst 18522 18518 18526 18631 18524
subst 18529 18576 18530 18593 18632
subst 18529 18530 18527 18575 18633
subst 18528 18519 18527 18634 18524
+ 8280 4232
+ 8282 8280
= 18637 1
+ 584 4232
+ 51 18639
+ 591 8280
+ 51 18641
= 18642 304
= 18641 1
+ 591 304
= 18645 18606
+ 762 8
+ 5 3678
= 18647 18648
all 18649
spec 34 584 3655
spec 18650 51 18651
spec 18646 267 18652
subst 18644 18598 18526 18604 18653
refl 18640
law 18655
subst 18643 18639 18526 18654 18656
spec 18607 4232 18608
subst 18638 18640 18527 18657 18658
+ 8280 635
+ 8282 861
= 18661 18605
refl 18660
law 18663
subst 18662 635 4232 4264 18664
+ 1 861
= 18211 18666
refl 18209
law 18668
subst 18667 861 8280 18627 18669
subst 18517 18660 18636 18665 18670
subst 18517 18636 18527 18659 18671
subst 18517 18527 18519 18635 18672
subst 18517 18519 1048 18525 18673
mp 18210 18516 18674
mp 10489 18675 11461
* 1621 112
s 18677
+ 18678 1
= 18679 1699
imp 18680 89
all 18681
imp 18682 89
+ 1704 18677
= 17 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
imp 18683 18689
imp 18690 89
imp 18691 89
imp 1696 18692
imp 18693 89
imp 18694 89
imp 247 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 9963 18703
spec 984 584 3655
spec 18704 5 18705
mp 1930 18706 3655
mp 18208 18676 18707
spec 9468 1 9469
mp 9907 18709 3655
mp 18182 18708 18710
* 10040 1083
* 18712 1796
= 18713 1
* 5 18153
* 18715 127
* 861 18716
* 1083 1
* 18718 112
* 635 18719
+ 18717 18720
* 17 1083
* 18722 267
* 1048 18723
* 10041 127
* 861 18725
+ 18724 18726
= 18727 1
+ 14519 7745
* 1048 112
+ 18730 7747
* 193 112
= 18731 18732
= 1 762
= 1 18520
subst 18735 18518 591 3655 18629
refl 591
law 18737
subst 18734 591 18518 18736 18738
= 18731 1
+ 8751 3963
+ 17 18741
+ 17 18742
* 18519 17
* 18521 112
= 1 18745
= 18745 1
* 18527 17
+ 51 18531
* 18749 112
= 18750 1
* 18526 17
+ 5431 18752
* 18531 112
+ 8861 18754
= 18755 1
+ 17 18752
+ 112 18754
= 18758 113
= 18754 1
* 4268 17
+ 5431 18761
* 4278 112
+ 8861 18763
= 18764 1
+ 17 18761
+ 112 18763
= 18767 113
= 18763 1
+ 8859 3801
+ 8862 3812
= 18771 1
+ 8751 3801
+ 8805 3812
+ 8805 1
= 18774 18775
refl 18773
law 18777
subst 18776 3801 3963 8340 18778
+ 1 3812
= 18771 18780
refl 18770
law 18782
subst 18781 8859 8751 8868 18783
subst 18772 18773 18741 18779 18784
* 4278 1
+ 3849 8337
= 18786 18787
spec 10228 584 10229
spec 18788 17 18789
subst 18769 18770 18741 18785 18790
refl 18766
law 18792
subst 18768 18761 18741 18791 18793
+ 1 18763
= 18764 18795
refl 18762
law 18797
subst 18796 5431 17 8874 18798
subst 18765 18766 18742 18794 18799
* 18531 1
+ 55 18786
= 18801 18802
spec 5443 4268 5444
spec 18803 17 18804
subst 18760 18762 18742 18800 18805
refl 18757
law 18807
subst 18759 18752 18742 18806 18808
+ 1 18754
= 18755 18810
refl 18753
law 18812
subst 18811 5431 17 8874 18813
subst 18756 18757 18743 18809 18814
* 18749 1
+ 55 18801
= 18816 18817
spec 5443 18526 5444
spec 18818 17 18819
subst 18751 18753 18743 18815 18820
= 18745 2401
refl 18744
law 18823
subst 18822 18519 18527 18634 18824
subst 18747 18748 18743 18821 18825
subst 18746 18744 18743 18826 18824
+ 17 3963
+ 18828 8803
+ 112 11918
+ 18830 8806
= 18831 1
+ 3963 8803
+ 17 18833
+ 11918 8806
+ 112 18835
= 18836 113
= 18835 1
+ 3963 8751
+ 17 18839
+ 11918 8805
+ 112 18841
= 18842 113
+ 11918 1
+ 1 11918
= 18844 18845
spec 15 3963 3655
spec 18846 8751 18847
refl 18840
law 18849
subst 18843 18839 18741 18848 18850
+ 11918 113
+ 112 18844
= 18852 18853
* 127 762
+ 18855 8
+ 18855 1
+ 5 18857
= 18856 18858
all 18859
spec 34 3963 3655
spec 18860 17 18861
spec 18854 8751 18862
subst 18838 18840 18742 18851 18863
refl 18834
law 18865
subst 18837 18833 18742 18864 18866
+ 18830 1
= 18868 18853
+ 8845 1
+ 127 8
= 18870 18871
all 18872
spec 23 17 3655
spec 18873 3963 18874
spec 18869 8803 18875
subst 18832 18834 18743 18867 18876
+ 18828 7745
+ 18830 7747
= 18879 18868
refl 18878
law 18881
subst 18880 7745 8803 8889 18882
+ 1 7747
= 18731 18884
= 18730 1
* 8280 17
* 8282 112
= 18888 1
+ 5431 3801
+ 8861 3812
= 18891 1
+ 17 3801
+ 112 3812
= 18894 113
refl 18893
law 18896
subst 18895 3801 3963 8340 18897
= 18891 18780
refl 18890
law 18900
subst 18899 5431 17 8874 18901
subst 18892 18893 18828 18898 18902
spec 8387 17 8388
subst 18889 18890 18828 18903 18904
= 18730 2401
refl 14519
law 18907
subst 18906 861 8280 18627 18908
subst 18886 18887 18828 18905 18909
refl 18729
law 18911
subst 18885 14519 18828 18910 18912
subst 18740 18878 18829 18883 18913
subst 18740 18829 18743 18877 18914
subst 18740 18743 18744 18827 18915
subst 18733 18518 591 18739 18916
* 1048 1
+ 18918 18726
= 18919 18731
= 1 18723
= 3465 591
imp 7218 1212
imp 7248 17598
imp 18924 89
imp 18925 89
imp 7224 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 7223 18940
imp 18941 89
imp 18923 18942
imp 18943 89
= 3460 762
= 8775 112
imp 18223 18946
imp 1906 18947
imp 11350 18948
imp 18945 18949
imp 17756 18950
= 4688 795
= 2658 127
imp 18289 18953
imp 2278 18954
imp 11543 18955
imp 18952 18956
imp 17781 18957
all 18958
= 4683 1004
imp 18354 13115
imp 1294 18961
imp 1257 18962
imp 18960 18963
imp 17813 18964
all 18965
all 18966
imp 1109 1296
imp 2786 18968
imp 7248 18969
imp 7224 18970
imp 17845 18971
all 18972
all 18973
all 18974
imp 11646 1212
imp 11679 1300
imp 18977 89
imp 18978 89
imp 8117 18979
imp 18980 89
imp 18981 89
imp 11655 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 11653 18996
imp 18997 89
imp 18976 18998
imp 18999 89
imp 3719 1553
imp 7318 19001
imp 7294 19002
imp 19000 19003
all 19004
all 19005
all 19006
all 19007
= 11718 584
imp 19009 89
all 19010
imp 19011 89
imp 19012 1212
= 1214 1258
imp 19014 89
all 19015
imp 19016 89
= 1219 4446
imp 11764 1303
imp 19019 89
imp 19020 89
imp 19018 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19017 19035
imp 19036 89
imp 19013 19037
imp 19038 89
= 1143 1229
imp 7389 1554
imp 19040 19041
imp 19039 19042
all 19043
all 19044
all 19045
all 19046
all 19047
spec 1563 591 3655
spec 19048 584 19049
spec 19008 127 19050
spec 18975 635 19051
spec 18967 17 19052
spec 18959 5 19053
spec 18951 18153 19054
mp 18944 19055 3655
= 3460 1
subst 18735 18518 18526 18631 18629
= 3460 2756
refl 3465
law 19060
subst 19059 635 4232 4264 19061
subst 19057 18639 18526 18654 19062
subst 19057 18526 18518 19058 19063
subst 19057 18518 591 3655 19064
mp 18922 19056 19065
mp 1906 19066 3655
mp 1930 19067 3655
mp 18182 19068 18710
refl 18716
law 19070
subst 18921 18716 17 19069 19071
* 861 1
+ 18730 19073
= 19074 18731
= 1 18725
= 18518 591
imp 16908 13113
imp 6232 13119
imp 19079 89
imp 19080 89
imp 7248 19081
imp 19082 89
imp 19083 89
imp 16914 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 16913 19098
imp 19099 89
imp 19078 19100
imp 19101 89
= 4162 1013
imp 19103 89
all 19104
imp 19105 89
imp 19106 1212
= 4145 795
imp 19108 89
all 19109
imp 19110 89
= 4705 1266
imp 4741 1300
imp 19113 89
imp 19114 89
imp 7318 19115
imp 19116 89
imp 19117 89
imp 19112 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19111 19132
imp 19133 89
imp 19107 19134
imp 19135 89
= 18520 762
* 18224 127
= 19138 112
imp 9440 19139
imp 10489 19140
imp 11350 19141
imp 19137 19142
imp 19136 19143
= 4936 1153
imp 19145 89
all 19146
imp 19147 89
imp 19148 10524
= 4162 1004
imp 19150 89
all 19151
imp 19152 89
= 4807 1229
imp 4844 10560
imp 19155 89
imp 19156 89
imp 7389 19157
imp 19158 89
imp 19159 89
imp 19154 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19153 19174
imp 19175 89
imp 19149 19176
imp 19177 89
+ 1013 591
= 19179 795
= 1649 127
imp 9963 19181
imp 4915 19182
imp 11543 19183
imp 19180 19184
imp 19178 19185
all 19186
= 7872 1621
imp 19188 89
all 19189
imp 19190 89
imp 19191 10590
= 4936 1145
imp 19193 89
all 19194
imp 19195 89
= 4941 1258
imp 4978 10626
imp 19198 89
imp 19199 89
imp 7917 19200
imp 19201 89
imp 19202 89
imp 19197 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
imp 19196 19217
imp 19218 89
imp 19192 19219
imp 19220 89
+ 1153 762
= 19222 1004
imp 11430 2659
imp 3523 19224
imp 1257 19225
imp 19223 19226
imp 19221 19227
all 19228
all 19229
= 7959 1586
imp 19231 89
all 19232
imp 19233 89
imp 19234 10693
= 7872 1266
imp 19236 89
all 19237
imp 19238 89
= 10813 1221
imp 10874 10740
imp 19241 89
imp 19242 89
imp 8006 19243
imp 19244 89
imp 19245 89
imp 19240 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19239 19260
imp 19261 89
imp 19235 19262
imp 19263 89
imp 1109 13115
imp 6232 19265
imp 7248 19266
imp 16914 19267
imp 19264 19268
all 19269
all 19270
all 19271
= 8071 1267
imp 19273 89
all 19274
imp 19275 89
imp 19276 1212
= 7959 1229
imp 19278 89
all 19279
imp 19280 89
= 10949 3685
imp 8117 18437
imp 19283 89
imp 19284 89
imp 19282 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19281 19299
imp 19300 89
imp 19277 19301
imp 19302 89
imp 4741 1553
imp 7318 19304
imp 19112 19305
imp 19303 19306
all 19307
all 19308
all 19309
all 19310
spec 19048 861 19049
spec 19311 112 19312
spec 19272 267 19313
spec 19230 17 19314
spec 19187 1083 19315
spec 19144 1 19316
mp 19102 19317 3655
mp 19077 19318 3655
mp 1906 19319 3655
mp 18208 19320 18707
mp 9907 19321 3655
refl 18719
law 19323
subst 19076 18719 17 19322 19324
subst 19075 17 18719 19325 18912
subst 18920 17 18716 19072 19326
subst 18728 18729 10040 18917 19327
* 1 2464
* 5 869
* 1 19330
* 267 584
* 112 19332
* 5 19333
* 1 19334
* 5 8805
* 1 19336
* 5 127
* 1 19338
* 127 267
* 5 19340
* 1 19341
* 127 19332
* 5 19343
* 1 19344
* 5 14553
* 1 19346
+ 19345 19347
+ 19342 19348
+ 19339 19349
+ 19337 19350
+ 19335 19351
+ 19331 19352
+ 19329 19353
= 1 18727
+ 19335 19337
+ 19331 19356
+ 19329 19357
+ 19350 19358
* 17 19332
* 5 19360
* 584 591
* 267 19362
* 17 19363
* 5 19364
+ 19365 10049
+ 19361 19366
+ 10046 19367
* 5 14362
* 17 14553
* 5 19370
* 127 19362
* 17 19372
* 5 19373
* 127 591
* 17 19375
* 5 19376
+ 19374 19377
+ 19371 19378
+ 19369 19379
+ 19368 19380
= 19381 1
+ 19337 19349
+ 19335 19383
+ 19331 19384
+ 19329 19385
+ 19339 19386
+ 19377 19367
+ 19374 19388
+ 19371 19389
+ 19369 19390
+ 10046 19391
= 19392 1
+ 19339 19385
+ 19329 19394
+ 10046 19390
+ 19369 19396
+ 19369 1
= 19397 19398
= 19396 1
+ 19339 19384
+ 19331 19401
+ 10046 19389
+ 19371 19403
+ 19371 1
= 19404 19405
= 19403 1
+ 19339 19383
+ 19335 19408
+ 10046 19388
+ 19374 19410
+ 19374 1
= 19411 19412
+ 19377 1
+ 10046 19414
+ 10046 1
+ 19377 19416
= 19415 19417
+ 10068 8
+ 5 10070
= 19419 19420
all 19421
spec 34 19339 3655
spec 19422 19337 19423
spec 19418 19349 19424
refl 19409
law 19426
subst 19413 19408 19351 19425 19427
+ 10046 19412
+ 19374 19416
= 19429 19430
spec 19422 19335 19423
spec 19431 19383 19432
subst 19407 19409 19352 19428 19433
refl 19402
law 19435
subst 19406 19401 19352 19434 19436
+ 10046 19405
+ 19371 19416
= 19438 19439
spec 19422 19331 19423
spec 19440 19384 19441
subst 19400 19402 19353 19437 19442
refl 19395
law 19444
subst 19399 19394 19353 19443 19445
+ 10046 19398
+ 19369 19416
= 19447 19448
spec 19422 19329 19423
spec 19449 19385 19450
subst 19393 19395 19354 19446 19451
+ 19349 19358
+ 19339 19453
+ 19367 19380
+ 10046 19455
= 19456 19416
= 19455 1
+ 19337 19348
+ 19335 19459
+ 19331 19460
+ 19329 19461
+ 19342 19462
+ 19377 19366
+ 19374 19464
+ 19371 19465
+ 19369 19466
+ 19361 19467
= 19468 1
+ 19342 19461
+ 19329 19470
+ 19361 19466
+ 19369 19472
= 19473 19398
= 19472 1
+ 19342 19460
+ 19331 19476
+ 19361 19465
+ 19371 19478
= 19479 19405
= 19478 1
+ 19342 19459
+ 19335 19482
+ 19361 19464
+ 19374 19484
= 19485 19412
+ 19361 19414
+ 19361 1
+ 19377 19488
= 19487 19489
* 112 19362
* 17 19491
+ 19492 8
+ 19492 1
+ 5 19494
= 19493 19495
all 19496
spec 34 19342 3655
spec 19497 19337 19498
spec 19490 19348 19499
refl 19483
law 19501
subst 19486 19482 19383 19500 19502
+ 19361 19412
+ 19374 19488
= 19504 19505
spec 19497 19335 19498
spec 19506 19459 19507
subst 19481 19483 19384 19503 19508
refl 19477
law 19510
subst 19480 19476 19384 19509 19511
+ 19361 19405
+ 19371 19488
= 19513 19514
spec 19497 19331 19498
spec 19515 19460 19516
subst 19475 19477 19385 19512 19517
refl 19471
law 19519
subst 19474 19470 19385 19518 19520
+ 19361 19398
+ 19369 19488
= 19522 19523
spec 19497 19329 19498
spec 19524 19461 19525
subst 19469 19471 19386 19521 19526
+ 19348 19358
+ 19342 19528
+ 19366 19380
+ 19361 19530
= 19531 19488
= 19530 1
+ 19337 19347
+ 19335 19534
+ 19331 19535
+ 19329 19536
+ 19345 19537
+ 19377 10049
+ 19374 19539
+ 19371 19540
+ 19369 19541
+ 19365 19542
= 19543 1
+ 19345 19536
+ 19329 19545
+ 19365 19541
+ 19369 19547
= 19548 19398
= 19547 1
+ 19345 19535
+ 19331 19551
+ 19365 19540
+ 19371 19553
= 19554 19405
= 19553 1
+ 19345 19534
+ 19335 19557
+ 19365 19539
+ 19374 19559
= 19560 19412
+ 19365 19414
+ 19365 1
+ 19377 19563
= 19562 19564
* 591 762
* 584 19566
* 112 19567
* 17 19568
+ 19569 8
+ 19569 1
+ 5 19571
= 19570 19572
all 19573
spec 34 19345 3655
spec 19574 19337 19575
spec 19565 19347 19576
refl 19558
law 19578
subst 19561 19557 19459 19577 19579
+ 19365 19412
+ 19374 19563
= 19581 19582
spec 19574 19335 19575
spec 19583 19534 19584
subst 19556 19558 19460 19580 19585
refl 19552
law 19587
subst 19555 19551 19460 19586 19588
+ 19365 19405
+ 19371 19563
= 19590 19591
spec 19574 19331 19575
spec 19592 19535 19593
subst 19550 19552 19461 19589 19594
refl 19546
law 19596
subst 19549 19545 19461 19595 19597
+ 19365 19398
+ 19369 19563
= 19599 19600
spec 19574 19329 19575
spec 19601 19536 19602
subst 19544 19546 19462 19598 19603
+ 19347 19358
+ 19345 19605
+ 10049 19380
+ 19365 19607
= 19608 19563
= 19607 1
+ 19347 19357
+ 19329 19611
+ 10049 19379
+ 19369 19613
= 19614 19398
= 19613 1
+ 19347 19356
+ 19331 19617
+ 10049 19378
+ 19371 19619
= 19620 19405
= 19619 1
+ 19347 19337
+ 19335 19623
+ 10049 19377
+ 19374 19625
= 19626 19412
+ 10049 1
+ 1 10049
= 19628 19629
spec 15 19347 3655
spec 19630 19337 19631
refl 19624
law 19633
subst 19627 19623 19534 19632 19634
+ 10049 19412
+ 19374 19628
= 19636 19637
* 112 10056
* 17 19639
+ 19640 8
+ 19640 1
+ 5 19642
= 19641 19643
all 19644
spec 34 19347 3655
spec 19645 19335 19646
spec 19638 19337 19647
subst 19622 19624 19535 19635 19648
refl 19618
law 19650
subst 19621 19617 19535 19649 19651
+ 10049 19405
+ 19371 19628
= 19653 19654
spec 19645 19331 19646
spec 19655 19356 19656
subst 19616 19618 19536 19652 19657
refl 19612
law 19659
subst 19615 19611 19536 19658 19660
+ 10049 19398
+ 19369 19628
= 19662 19663
spec 19645 19329 19646
spec 19664 19357 19665
subst 19610 19612 19537 19661 19666
refl 19606
law 19668
subst 19609 19605 19537 19667 19669
+ 19366 1
+ 19365 19628
= 19671 19672
+ 19569 5
+ 19674 1
= 19675 19570
all 19676
spec 23 19345 3655
spec 19677 19347 19678
spec 19673 19358 19679
subst 19533 19606 19538 19670 19680
subst 19533 19538 19462 19604 19681
refl 19529
law 19683
subst 19532 19528 19462 19682 19684
+ 19367 1
+ 19361 19671
= 19686 19687
+ 19492 5
+ 19689 1
= 19690 19493
all 19691
spec 23 19342 3655
spec 19692 19348 19693
spec 19688 19358 19694
subst 19458 19529 19463 19685 19695
subst 19458 19463 19386 19527 19696
refl 19454
law 19698
subst 19457 19453 19386 19697 19699
+ 19368 1
+ 10046 19686
= 19701 19702
+ 10068 5
+ 19704 1
= 19705 19419
all 19706
spec 23 19339 3655
spec 19707 19349 19708
spec 19703 19358 19709
subst 19382 19454 19387 19700 19710
subst 19382 19387 19354 19452 19711
+ 19350 18720
+ 19368 18726
= 19714 19701
= 18726 1
+ 19329 19337
* 4232 19717
+ 19369 19377
* 8280 19719
= 19720 1
+ 19331 19335
+ 19717 19722
+ 19371 19374
+ 19719 19724
= 19725 1
+ 19337 19722
+ 19329 19727
+ 19377 19724
+ 19369 19729
= 19730 19398
= 19729 1
+ 19337 19335
+ 19331 19733
+ 19377 19374
+ 19371 19735
= 19736 19405
+ 1 19377
= 19414 19738
spec 15 19337 3655
spec 19739 19335 19740
refl 19734
law 19742
subst 19737 19733 19356 19741 19743
+ 19377 19405
+ 19371 19414
= 19745 19746
* 267 762
* 112 19748
* 17 19749
+ 19750 8
+ 19750 1
+ 5 19752
= 19751 19753
all 19754
spec 34 19337 3655
spec 19755 19331 19756
spec 19747 19335 19757
subst 19732 19734 19357 19744 19758
refl 19728
law 19760
subst 19731 19727 19357 19759 19761
+ 19719 1
+ 19369 19414
= 19763 19764
* 17 869
+ 19766 5
+ 19767 1
+ 19766 8
= 19768 19769
all 19770
spec 23 19329 3655
spec 19771 19337 19772
spec 19765 19722 19773
subst 19726 19728 19358 19762 19774
* 51 19717
* 267 19717
+ 19776 19777
* 51 19719
* 584 19719
+ 19779 19780
= 19781 1
+ 19717 19777
+ 19719 19780
= 19784 19763
= 19780 1
* 267 19329
* 267 19337
+ 19787 19788
* 584 19369
* 584 19377
+ 19790 19791
= 19792 1
+ 19331 19788
+ 19371 19791
= 19795 19405
= 19791 1
* 267 19336
* 1 19798
* 584 19376
* 5 19800
= 19801 59
= 19800 1
* 267 8805
* 5 19804
* 584 19375
* 17 19806
= 19807 70
= 19806 1
* 869 584
* 14553 1
* 127 3849
= 19811 19812
* 3836 1
* 267 59
= 19814 19815
all 19816
spec 86 112 3655
spec 19817 267 19818
spec 19813 584 19819
* 14292 584
* 14310 591
= 19822 8234
spec 3851 112 3852
refl 19821
law 19825
subst 19823 14292 869 19824 19826
= 1 19822
* 14310 1
* 584 8270
= 19829 19830
spec 10102 112 10103
spec 19831 584 19832
subst 19828 19821 19804 19833 19826
subst 19809 19821 19810 19827 19834
subst 19809 19810 19333 19820 19835
refl 19805
law 19837
subst 19808 19804 19333 19836 19838
* 268 8805
spec 10115 8805 10116
* 3836 8805
* 3801 19375
* 1 19375
= 19843 19844
refl 19842
law 19846
subst 19845 3836 268 3853 19847
= 1 19843
spec 10128 8805 10129
subst 19849 19842 19798 19850 19847
subst 19803 19842 19840 19848 19851
subst 19803 19840 19805 19841 19852
subst 19803 19805 19334 19839 19853
refl 19799
law 19855
subst 19802 19798 19334 19854 19856
* 8715 19336
* 2327 1
* 5 3849
= 19859 19860
spec 85 267 8772
spec 19861 19336 19862
* 8818 19336
* 8350 19376
* 1 19376
= 19865 19866
refl 19864
law 19868
subst 19867 8818 8715 8822 19869
= 1 19865
* 8350 1
* 584 59
= 19872 19873
spec 10102 1 10103
spec 19874 19336 19875
subst 19871 19864 19788 19876 19869
subst 19797 19864 19858 19870 19877
subst 19797 19858 19799 19863 19878
subst 19797 19799 19335 19857 19879
refl 19794
law 19881
subst 19796 19788 19335 19880 19882
+ 1 19791
= 19792 19884
= 19790 1
* 267 2464
* 1 19887
* 584 14362
* 5 19889
= 19890 59
= 19889 1
* 5 14292
* 17 14310
= 19894 70
refl 19893
law 19896
subst 19895 14292 869 19824 19897
* 268 112
spec 10115 112 10116
* 3836 112
* 3801 127
= 19902 9850
refl 19901
law 19904
subst 19903 3836 268 3853 19905
= 1 19902
spec 10128 112 10129
subst 19907 19901 19887 19908 19905
subst 19892 19901 19899 19906 19909
subst 19892 19899 19893 19900 19910
subst 19892 19893 19330 19898 19911
refl 19888
law 19913
subst 19891 19887 19330 19912 19914
* 8715 2464
spec 19861 2464 19862
* 8818 2464
* 8350 14362
* 1 14362
= 19919 19920
refl 19918
law 19922
subst 19921 8818 8715 8822 19923
= 1 19919
spec 19874 2464 19875
subst 19925 19918 19787 19926 19923
subst 19886 19918 19916 19924 19927
subst 19886 19916 19888 19917 19928
subst 19886 19888 19331 19915 19929
refl 19789
law 19931
subst 19885 19787 19331 19930 19932
subst 19793 19794 19722 19883 19933
* 584 19398
+ 19790 3849
= 19935 19936
spec 10261 19329 10262
spec 19937 19337 19938
subst 19786 19789 19722 19934 19939
refl 19783
law 19941
subst 19785 19777 19722 19940 19942
+ 1 19780
= 19781 19944
= 19779 1
* 51 19329
* 51 19337
+ 19947 19948
* 51 19369
* 51 19377
+ 19950 19951
= 19952 1
+ 19329 19948
+ 19369 19951
= 19955 19398
spec 56 19337 3655
refl 19954
law 19958
subst 19956 19948 19337 19957 19959
+ 1 19951
= 19952 19961
spec 56 19329 3655
refl 19949
law 19964
subst 19962 19947 19329 19963 19965
subst 19953 19954 19717 19960 19966
* 51 19398
+ 19950 55
= 19968 19969
* 51 8
+ 233 55
= 19971 19972
all 19973
spec 74 51 3655
spec 19974 19329 19975
spec 19970 19337 19976
subst 19946 19949 19717 19967 19977
refl 19778
law 19979
subst 19945 19776 19717 19978 19980
subst 19782 19783 19723 19943 19981
spec 8881 19717 8882
subst 19721 19778 19723 19982 19983
subst 19721 19723 19358 19775 19984
* 4232 18719
* 8280 18725
= 19987 8879
= 18725 1
* 1 2327
+ 64 19990
* 19991 112
* 10300 127
= 19993 1
* 64 112
* 19990 112
+ 19995 19996
* 5432 127
* 10073 127
+ 19998 19999
= 20000 1
+ 19329 19996
+ 19369 19999
= 20003 19398
= 19999 1
* 2327 112
* 1 20006
* 8206 127
* 5 20008
= 20009 59
= 20008 1
* 5 8862
* 591 127
* 17 20013
= 20014 70
spec 8338 112 8339
refl 20012
law 20017
subst 20015 8862 8805 20016 20018
spec 8347 112 8348
subst 20011 20012 19336 20019 20020
refl 20007
law 20022
subst 20010 20006 19336 20021 20023
* 10073 1
* 5 8345
= 20025 20026
spec 85 2327 8772
spec 20027 112 20028
subst 20005 20007 19337 20024 20029
refl 20002
law 20031
subst 20004 19996 19337 20030 20032
+ 1 19999
= 20000 20034
* 5432 1
* 5 70
= 20036 20037
spec 85 5 8772
spec 20038 112 20039
refl 19997
law 20041
subst 20035 19995 19329 20040 20042
subst 20001 20002 19717 20033 20043
* 10300 1
+ 20036 20025
= 20045 20046
+ 8216 5
* 20048 1
+ 8222 59
= 20049 20050
all 20051
spec 80 64 3655
spec 20052 19990 20053
spec 20047 112 20054
subst 19994 19997 19717 20044 20055
= 18725 9850
= 10041 1
* 8204 1
= 10372 1
+ 59 19859
= 10377 1
+ 64 19859
+ 5432 1
= 10381 20064
= 10376 1
* 5 3850
= 10385 1
* 64 584
spec 20038 584 20039
= 10390 8234
= 70 5409
spec 66 5 3655
spec 20072 1 20073
refl 2658
law 20075
subst 20071 59 64 20074 20076
= 1 10390
spec 8228 1 8229
spec 84 584 20079
subst 20078 2658 20067 20080 20076
subst 20068 2658 20069 20077 20081
subst 20068 20069 19990 20070 20082
= 10401 70
spec 8338 1 8339
refl 19860
law 20086
subst 20084 3849 3850 20085 20087
spec 8347 1 8348
subst 20066 19860 20067 20088 20089
subst 20066 20067 19990 20083 20090
refl 20063
law 20092
subst 20065 19859 19990 20091 20093
+ 1 10376
= 10377 20095
refl 20061
law 20097
subst 20096 59 64 20074 20098
subst 20062 20063 19991 20094 20099
* 8207 1
+ 70 8345
= 20101 20102
* 135 1
+ 326 59
= 20104 20105
all 20106
spec 80 5 3655
spec 20107 2327 20108
spec 20103 1 20109
subst 20060 20061 19991 20100 20110
= 10041 64
= 10040 1
= 10040 5409
refl 1083
law 20115
subst 20114 861 8280 18627 20116
subst 20113 8419 8204 8438 20117
refl 18718
law 20119
subst 20112 1083 8204 20118 20120
subst 20058 20059 19991 20111 20121
subst 20057 18718 19991 20122 19324
subst 19989 19992 19717 20056 20123
refl 19986
law 20125
subst 19988 18719 19717 20124 20126
* 1 18725
= 18726 20128
refl 18720
law 20130
subst 20129 635 4232 4264 20131
subst 19716 19986 19718 20127 20132
subst 19716 19718 19358 19985 20133
refl 19713
law 20135
subst 19715 18720 19358 20134 20136
+ 1 18726
= 18727 20138
= 18724 1
+ 19339 19342
* 8280 20141
+ 10046 19361
* 8282 20143
= 20144 1
+ 20141 19348
+ 20143 1
+ 10046 19488
= 20147 20148
spec 19707 19342 19708
spec 20149 19348 20150
* 51 20141
* 584 20141
+ 20152 20153
* 51 20143
* 591 20143
+ 20155 20156
= 20157 1
+ 20141 20153
+ 20143 20156
= 20160 20147
= 20156 1
+ 19347 19345
spec 19630 19345 19631
* 584 19339
* 584 19342
+ 20165 20166
* 591 10046
* 591 19361
+ 20168 20169
= 20170 1
+ 19347 20166
+ 10049 20169
= 20173 19628
= 20169 1
* 584 19341
* 1 20176
* 591 19360
* 5 20178
= 20179 59
= 20178 1
* 584 19340
* 5 20182
* 591 19332
* 17 20184
= 20185 70
= 20184 1
* 584 267
* 127 20188
* 591 584
* 267 20190
= 20191 8818
spec 8338 267 8339
refl 20189
law 20194
subst 20192 20188 19332 20193 20195
* 14553 267
* 10047 1
* 267 8337
= 20198 20199
all 19874
spec 86 127 3655
spec 20201 584 20202
spec 20200 267 20203
* 14310 267
* 10322 584
= 20206 3850
spec 8338 127 8339
refl 20205
law 20209
subst 20207 14310 14553 20208 20210
= 1 20206
* 10322 1
* 591 8818
= 20213 20214
spec 8367 127 8368
spec 20215 267 20216
subst 20212 20205 20182 20217 20210
subst 20187 20205 20197 20211 20218
subst 20187 20197 20189 20204 20219
subst 20187 20189 19343 20196 20220
refl 20183
law 20222
subst 20186 20182 19343 20221 20223
* 2327 19340
spec 8347 19340 8348
* 8350 19340
* 8352 19332
* 1 19332
= 20228 20229
refl 20227
law 20231
subst 20230 8350 2327 8355 20232
= 1 20228
spec 8362 19340 8369
subst 20234 20227 20176 20235 20232
subst 20181 20227 20225 20233 20236
subst 20181 20225 20183 20226 20237
subst 20181 20183 19344 20224 20238
refl 20177
law 20240
subst 20180 20176 19344 20239 20241
* 3850 19341
* 830 1
* 5 8337
= 20244 20245
spec 85 584 8772
spec 20246 19341 20247
* 3849 19341
* 10098 19360
* 1 19360
= 20250 20251
refl 20249
law 20253
subst 20252 3849 3850 20085 20254
= 1 20250
spec 8367 1 8368
spec 10101 19341 20257
subst 20256 20249 20166 20258 20254
subst 20175 20249 20243 20255 20259
subst 20175 20243 20177 20248 20260
subst 20175 20177 19345 20242 20261
refl 20172
law 20263
subst 20174 20166 19345 20262 20264
+ 1 20169
= 20170 20266
= 20168 1
* 584 19338
* 1 20269
* 591 8751
* 5 20271
= 20272 59
= 20271 1
* 5 14310
= 10323 70
refl 20275
law 20277
subst 20276 14310 14553 20208 20278
* 2327 127
spec 8347 127 8348
* 8350 127
* 8352 267
= 20283 8715
refl 20282
law 20285
subst 20284 8350 2327 8355 20286
= 1 20283
spec 8362 127 8369
subst 20288 20282 20269 20289 20286
subst 20274 20282 20280 20287 20290
subst 20274 20280 20275 20281 20291
subst 20274 20275 19346 20279 20292
refl 20270
law 20294
subst 20273 20269 19346 20293 20295
* 3850 19338
spec 20246 19338 20247
* 3849 19338
* 10098 8751
= 20300 8752
refl 20299
law 20302
subst 20301 3849 3850 20085 20303
= 1 20300
spec 10101 19338 20257
subst 20305 20299 20165 20306 20303
subst 20268 20299 20297 20304 20307
subst 20268 20297 20270 20298 20308
subst 20268 20270 19347 20296 20309
refl 20167
law 20311
subst 20267 20165 19347 20310 20312
subst 20171 20172 20163 20265 20313
* 591 19416
+ 20168 8337
= 20315 20316
* 762 8
+ 8363 10145
= 20318 20319
all 20320
spec 74 584 3655
spec 20321 19339 20322
spec 20317 19342 20323
subst 20162 20167 20163 20314 20324
subst 20162 20163 19348 20164 20325
refl 20159
law 20327
subst 20161 20153 19348 20326 20328
+ 1 20156
= 20157 20330
= 20155 1
* 51 19339
* 51 19342
+ 20333 20334
* 51 10046
* 51 19361
+ 20336 20337
= 20338 1
+ 19339 20334
+ 10046 20337
= 20341 19416
spec 56 19342 3655
refl 20340
law 20344
subst 20342 20334 19342 20343 20345
+ 1 20337
= 20338 20347
spec 56 19339 3655
refl 20335
law 20350
subst 20348 20333 19339 20349 20351
subst 20339 20340 20141 20346 20352
* 51 19416
+ 20336 55
= 20354 20355
spec 19974 19339 19975
spec 20356 19342 20357
subst 20332 20335 20141 20353 20358
refl 20154
law 20360
subst 20331 20152 20141 20359 20361
subst 20158 20159 20146 20329 20362
spec 8387 20141 8388
subst 20145 20154 20146 20363 20364
subst 20145 20146 19350 20151 20365
* 8280 18716
* 8282 18723
= 20368 8385
= 18723 1
* 1 268
+ 64 20371
* 20372 127
* 8201 267
= 20374 1
* 64 127
* 20371 127
+ 20376 20377
* 8200 267
+ 10305 20379
= 20380 1
+ 19339 20377
+ 10046 20379
= 20383 19416
= 20379 1
* 268 127
* 1 20386
* 3963 267
* 5 20388
= 20389 59
= 20388 1
* 267 127
* 5 20392
* 17 20188
= 20394 70
spec 3851 127 3852
refl 20393
law 20397
subst 20395 20392 19340 20396 20398
spec 10115 127 10116
subst 20391 20393 19341 20399 20400
refl 20387
law 20402
subst 20390 20386 19341 20401 20403
* 8200 1
* 5 10113
= 20405 20406
spec 85 268 8772
spec 20407 127 20408
subst 20385 20387 19342 20404 20409
refl 20382
law 20411
subst 20384 20377 19342 20410 20412
+ 1 20379
= 20380 20414
spec 20038 127 20039
refl 20378
law 20417
subst 20415 20376 19339 20416 20418
subst 20381 20382 20141 20413 20419
* 8201 1
+ 20036 20405
= 20421 20422
spec 20052 20371 20053
spec 20423 127 20424
subst 20375 20378 20141 20420 20425
= 18723 8715
= 18722 1
* 5 8716
= 8205 1
* 5 8715
+ 59 20431
= 8211 1
+ 64 20431
= 8215 20064
= 8210 1
* 64 267
spec 20038 267 20039
= 8232 3850
refl 1649
law 20440
subst 20439 59 64 20074 20441
= 1 8232
spec 84 267 20079
subst 20443 1649 20431 20444 20441
subst 20436 1649 20437 20442 20445
subst 20436 20437 20371 20438 20446
refl 20434
law 20448
subst 20435 20431 20371 20447 20449
+ 1 8210
= 8211 20451
refl 20432
law 20453
subst 20452 59 64 20074 20454
subst 20433 20434 20372 20450 20455
spec 8301 1 8302
spec 72 8715 20457
subst 20430 20432 20372 20456 20458
= 18722 70
= 1083 1
* 4232 1
= 8419 1
+ 55 8818
= 8422 1
+ 1 8818
= 8425 8
refl 20466
law 20468
subst 20467 8818 8715 8822 20469
+ 1 8350
= 8422 20471
spec 56 1 3655
refl 20464
law 20474
subst 20472 55 1 20473 20475
subst 20465 20466 8716 20470 20476
spec 8881 1 8882
subst 20463 20464 8716 20477 20478
= 1083 64
refl 18153
law 20481
subst 20480 635 4232 4264 20482
subst 20461 20462 8716 20479 20483
refl 18715
law 20485
subst 20460 18153 8716 20484 20486
subst 20428 20429 20372 20459 20487
subst 20427 18715 20372 20488 19071
subst 20370 20373 20141 20426 20489
refl 20367
law 20491
subst 20369 18716 20141 20490 20492
* 1 18723
= 18724 20494
refl 18717
law 20496
subst 20495 861 8280 18627 20497
subst 20140 20367 20142 20493 20498
subst 20140 20142 19350 20366 20499
refl 18721
law 20501
subst 20139 18717 19350 20500 20502
subst 18728 19713 19359 20137 20503
subst 18728 19359 19354 19712 20504
subst 19355 18721 19354 20505 20502
* 5 19332
* 1 20507
+ 20508 19990
+ 20371 20509
+ 64 20510
* 20511 6482
* 17 19362
* 5 20513
+ 20514 10073
+ 8200 20515
+ 5432 20516
* 20517 4304
= 20518 1
+ 19329 19339
+ 20520 19385
+ 19369 10046
+ 20522 19390
= 20523 1
+ 20522 1
= 20525 19448
spec 19771 19339 19772
spec 20526 19385 20527
subst 20524 19395 19354 19446 20528
* 64 6482
* 20510 6482
+ 20530 20531
* 5432 4304
* 20516 4304
+ 20533 20534
= 20535 1
+ 20520 20531
+ 20522 20534
= 20538 20525
= 20534 1
+ 19331 19342
+ 20541 19460
+ 19371 19361
+ 20543 19465
= 20544 1
+ 20543 1
= 20546 19514
* 112 10047
* 17 20548
+ 20549 5
+ 20550 1
+ 20549 8
= 20551 20552
all 20553
spec 23 19331 3655
spec 20554 19342 20555
spec 20547 19460 20556
subst 20545 19477 19385 19512 20557
* 20371 6482
* 20509 6482
+ 20559 20560
* 8200 4304
* 20515 4304
+ 20562 20563
= 20564 1
+ 20541 20560
+ 20543 20563
= 20567 20546
= 20563 1
+ 19335 19345
+ 20570 19534
+ 19374 19365
+ 20572 19539
= 20573 1
+ 20572 1
= 20575 19582
* 267 19566
* 112 20577
* 17 20578
+ 20579 5
+ 20580 1
+ 20579 8
= 20581 20582
all 20583
spec 23 19335 3655
spec 20584 19345 20585
spec 20576 19534 20586
subst 20574 19558 19460 19580 20587
* 20508 6482
* 19990 6482
+ 20589 20590
* 20514 4304
* 10073 4304
+ 20592 20593
= 20594 1
+ 20570 20590
+ 20572 20593
= 20597 20575
= 20593 1
* 19990 127
+ 19996 20600
+ 19999 10306
= 20602 1
+ 19337 20600
+ 19377 10306
= 20605 19414
= 10306 1
* 1 20280
= 10317 59
= 10316 1
subst 20610 20275 19346 20279 20281
refl 20608
law 20612
subst 20609 20280 19346 20611 20613
spec 20027 127 20028
subst 20607 20608 19347 20614 20615
refl 20604
law 20617
subst 20606 20600 19347 20616 20618
+ 1 10306
= 20602 20620
refl 20601
law 20622
subst 20621 19996 19337 20030 20623
subst 20603 20604 19534 20619 20624
* 10073 128
+ 19999 20025
= 20626 20627
* 10076 8
* 10076 5
+ 20630 10340
= 20629 20631
all 20632
spec 74 19990 3655
spec 20633 112 20634
spec 20628 127 20635
subst 20599 20601 19534 20625 20636
refl 20596
law 20638
subst 20598 20590 19534 20637 20639
+ 1 20593
= 20594 20641
= 20592 1
* 20508 112
* 20508 127
+ 20644 20645
* 20514 127
* 20514 267
+ 20647 20648
= 20649 1
+ 19335 20645
+ 19374 20648
= 20652 19412
= 20648 1
* 20507 127
* 1 20655
* 20513 267
* 5 20657
= 20658 59
= 20657 1
* 19332 127
* 5 20661
* 19362 267
* 17 20663
= 20664 70
= 20663 1
* 267 14553
* 584 10047
= 20668 1
* 19340 584
* 19332 1
* 267 3849
= 20671 20672
spec 20201 267 20202
spec 20673 584 20674
* 20392 584
* 20188 591
= 20677 8234
refl 20676
law 20679
subst 20678 20392 19340 20396 20680
= 1 20677
* 20188 1
* 584 8818
= 20683 20684
spec 10102 127 10103
spec 20685 584 20686
subst 20682 20676 20667 20687 20680
subst 20669 20676 20670 20681 20688
subst 20669 20670 19343 20675 20689
* 267 14310
* 584 10322
= 20692 3849
refl 20691
law 20694
subst 20693 14310 14553 20208 20695
* 19362 1
* 584 8337
= 20697 20698
spec 10102 584 10103
spec 20699 127 20700
subst 20666 20691 20667 20696 20701
subst 20666 20667 19343 20690 20702
refl 20662
law 20704
subst 20665 20661 19343 20703 20705
* 20513 1
* 17 20697
= 20707 20708
spec 8228 19332 8229
spec 20709 127 20710
subst 20660 20662 19344 20706 20711
refl 20656
law 20713
subst 20659 20655 19344 20712 20714
* 20514 1
* 5 20707
= 20716 20717
spec 85 20507 8772
spec 20718 127 20719
subst 20654 20656 19345 20715 20720
refl 20651
law 20722
subst 20653 20645 19345 20721 20723
+ 1 20648
= 20649 20725
= 20647 1
* 20507 112
* 1 20728
* 20513 127
* 5 20730
= 20731 59
= 20730 1
* 19332 112
* 5 20734
* 19362 127
* 17 20736
= 20737 70
= 20736 1
* 267 8862
* 584 20013
= 20741 3849
refl 20740
law 20743
subst 20742 8862 8805 20016 20744
spec 20699 112 20700
subst 20739 20740 19804 20745 20746
subst 20739 19804 19333 19836 20747
refl 20735
law 20749
subst 20738 20734 19333 20748 20750
spec 20709 112 20710
subst 20733 20735 19334 20751 20752
refl 20729
law 20754
subst 20732 20728 19334 20753 20755
spec 20718 112 20719
subst 20727 20729 19335 20756 20757
refl 20646
law 20759
subst 20726 20644 19335 20758 20760
subst 20650 20651 20570 20724 20761
* 20514 128
+ 20647 20716
= 20763 20764
* 112 19566
* 17 20766
* 20767 8
* 20767 5
* 20767 1
+ 20769 20770
= 20768 20771
all 20772
spec 74 20508 3655
spec 20773 112 20774
spec 20765 127 20775
subst 20643 20646 20570 20762 20776
refl 20591
law 20778
subst 20642 20589 20570 20777 20779
subst 20595 20596 20571 20640 20780
* 20515 1
+ 20716 20025
= 20782 20783
+ 20767 5
* 20785 1
+ 20770 59
= 20786 20787
all 20788
spec 80 20508 3655
spec 20789 19990 20790
spec 20784 6482 20791
subst 20569 20591 20571 20781 20792
subst 20569 20571 19460 20588 20793
refl 20566
law 20795
subst 20568 20560 19460 20794 20796
+ 1 20563
= 20564 20798
= 20562 1
* 20371 112
+ 20801 20377
* 8200 127
+ 20803 20379
= 20804 1
+ 19331 20377
+ 19371 20379
= 20807 19405
refl 20806
law 20809
subst 20808 20377 19342 20410 20810
= 20804 20414
= 20803 1
* 1 19899
* 3963 127
* 5 20815
= 20816 59
= 20815 1
subst 20818 19893 19330 19898 19900
refl 20814
law 20820
subst 20817 19899 19330 20819 20821
spec 20407 112 20408
subst 20813 20814 19331 20822 20823
refl 20802
law 20825
subst 20812 20801 19331 20824 20826
subst 20805 20806 20541 20811 20827
* 8200 128
+ 20803 20405
= 20829 20830
* 11919 8
* 11919 5
* 11919 1
+ 20833 20834
= 20832 20835
all 20836
spec 74 20371 3655
spec 20837 112 20838
spec 20831 127 20839
subst 20800 20802 20541 20828 20840
refl 20561
law 20842
subst 20799 20559 20541 20841 20843
subst 20565 20566 20542 20797 20844
* 20516 1
+ 20405 20782
= 20846 20847
+ 11919 5
* 20849 1
+ 20834 59
= 20850 20851
all 20852
spec 80 20371 3655
spec 20853 20509 20854
spec 20848 6482 20855
subst 20540 20561 20542 20845 20856
subst 20540 20542 19385 20558 20857
refl 20537
law 20859
subst 20539 20531 19385 20858 20860
+ 1 20534
= 20535 20862
= 20533 1
+ 19995 20376
+ 19998 10305
= 20866 1
+ 19329 20376
+ 19369 10305
= 20869 19398
refl 20868
law 20871
subst 20870 20376 19339 20416 20872
+ 1 10305
= 20866 20874
refl 20865
law 20876
subst 20875 19995 19329 20040 20877
subst 20867 20868 20520 20873 20878
* 5432 128
+ 19998 20036
= 20880 20881
* 8216 8
* 8216 5
+ 20884 8222
= 20883 20885
all 20886
spec 74 64 3655
spec 20887 112 20888
spec 20882 127 20889
subst 20864 20865 20520 20879 20890
refl 20532
law 20892
subst 20863 20530 20520 20891 20893
subst 20536 20537 20521 20861 20894
* 20517 1
+ 20036 20846
= 20896 20897
spec 20052 20510 20053
spec 20898 6482 20899
subst 20519 20532 20521 20895 20900
subst 20519 20521 19354 20529 20901
* 20511 1002
* 20517 1796
= 20904 20896
refl 20903
law 20906
subst 20905 1002 6482 6494 20907
* 1 1796
= 18713 20909
= 18712 1
* 8204 8716
* 8207 8204
= 20913 1
+ 20372 20509
+ 8201 1
+ 8200 1
+ 5432 20917
= 20916 20918
+ 20048 1
+ 8216 8
= 20920 20921
all 20922
spec 23 64 3655
spec 20923 20371 20924
spec 20919 20509 20925
* 2327 8716
+ 20429 20927
* 8206 8204
+ 8205 20929
= 20930 1
+ 20372 20927
+ 8201 20929
= 20933 20916
= 20929 1
+ 19990 20508
+ 10073 1
+ 1 10073
= 20937 20938
spec 15 19990 3655
spec 20939 20508 20940
* 2327 8715
+ 19859 20942
* 8206 2327
+ 10376 20944
= 20945 1
+ 19990 20942
+ 10073 20944
= 20948 20937
= 20944 1
* 5 20229
* 5 19362
* 17 20952
= 20953 1
* 64 19332
spec 20038 19332 20039
* 59 19332
* 69 19362
* 1 19362
= 20958 20959
refl 20957
law 20961
subst 20960 59 64 20074 20962
= 1 20958
spec 84 19332 20079
subst 20964 20957 20951 20965 20962
subst 20954 20957 20955 20963 20966
subst 20954 20955 20508 20956 20967
* 584 8715
* 5 20969
* 591 2327
* 17 20971
= 20972 70
= 20971 1
* 1 20188
* 5 20190
= 20976 59
refl 20975
law 20978
subst 20977 20188 19332 20193 20979
* 3850 267
spec 20246 267 20247
* 3849 267
* 10098 584
= 20984 3850
refl 20983
law 20986
subst 20985 3849 3850 20085 20987
= 1 20984
spec 10101 267 20257
subst 20989 20983 20969 20990 20987
subst 20974 20983 20981 20988 20991
subst 20974 20981 20975 20982 20992
subst 20974 20975 20229 20980 20993
refl 20970
law 20995
subst 20973 20969 20229 20994 20996
spec 8347 8715 8348
subst 20950 20970 20951 20997 20998
subst 20950 20951 20508 20968 20999
refl 20947
law 21001
subst 20949 20942 20508 21000 21002
+ 1 20944
= 20945 21004
refl 20943
law 21006
subst 21005 19859 19990 20091 21007
subst 20946 20947 20936 21003 21008
* 8206 8
+ 10376 8345
= 21010 21011
* 10075 8
* 10075 5
+ 21014 10331
= 21013 21015
all 21016
spec 74 2327 3655
spec 21017 1 21018
spec 21012 8715 21019
subst 20935 20943 20936 21009 21020
subst 20935 20936 20509 20941 21021
refl 20932
law 21023
subst 20934 20927 20509 21022 21024
+ 1 20929
= 20930 21026
refl 20928
law 21028
subst 21027 20429 20372 20459 21029
subst 20931 20932 20915 21025 21030
spec 20103 8716 20109
subst 20914 20928 20915 21031 21032
subst 20914 20915 20511 20926 21033
* 8204 18153
* 8207 1083
= 21036 20101
refl 21035
law 21038
subst 21037 18153 8716 20484 21039
* 1 1083
= 18712 21041
refl 18154
law 21043
subst 21042 1083 8204 20118 21044
subst 20911 21035 20912 21040 21045
subst 20911 20912 20511 21034 21046
refl 18155
law 21048
subst 20910 18154 20511 21047 21049
subst 18714 20903 20512 20908 21050
subst 18714 20512 19354 20902 21051
subst 18714 19354 18721 20506 21052
subst 18714 18721 10040 19328 21053
mp 18156 18711 21054
mp 18152 3655 21055
intro 21056
gen 21057
mp 9909 9910 21058
intro 21059
dne 21060
mp 18121 3655 21061
intro 21062
gen 21063
mp 9909 9910 21064
intro 21065
dne 21066
mp 18090 3655 21067
intro 21068
gen 21069
mp 9909 9910 21070
intro 21071
dne 21072
intro 21073
intro 21074
intro 21075
gen 21076
gen 21077
gen 21078
gen 21079
gen 21080
mp 1834 18065 21081
intro 21082
mp 1321 3655 3655
intro 21084
intro 21085
mp 1323 3655 21086
intro 21087
dne 21088
spec 1216 112 3655
mp 1144 21090 3655
intro 21091
mp 1218 21089 21092
= 17713 112
= 17714 127
* 13075 591
= 21096 267
* 20392 762
= 21098 584
* 20188 795
= 21100 1
= 1 591
= 4162 1232
imp 21103 89
all 21104
imp 21105 89
+ 1237 795
= 17 21107
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 21106 21112
imp 21113 89
imp 21114 89
imp 1228 21115
imp 21116 89
imp 21117 89
imp 247 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
= 4936 3694
imp 21127 89
all 21128
imp 21129 89
+ 3699 1004
= 17 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21130 21136
imp 21137 89
imp 21138 89
imp 3692 21139
imp 21140 89
imp 21141 89
imp 247 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
= 737 3694
imp 21151 89
all 21152
imp 21153 89
+ 3699 112
= 17 21155
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 21154 21160
imp 21161 89
imp 21162 89
imp 3692 21163
imp 21164 89
imp 21165 89
imp 247 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
= 591 1
imp 21174 21175
imp 21150 21176
= 737 4456
imp 21178 89
all 21179
imp 21180 89
+ 4461 112
= 17 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 21181 21187
imp 21188 89
imp 21189 89
imp 4453 21190
imp 21191 89
imp 21192 89
imp 247 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 104
imp 4481 21202
all 21203
spec 1551 1004 3655
spec 21204 584 21205
spec 21177 17 21206
mp 21126 21207 3655
mp 1257 21208 3655
refl 584
law 21210
subst 21102 584 17 21209 21211
* 8715 795
= 21213 112
= 1 584
= 4145 1269
imp 21216 89
all 21217
imp 21218 89
+ 1274 762
= 17 21220
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
imp 21219 21225
imp 21226 89
imp 21227 89
imp 1265 21228
imp 21229 89
imp 21230 89
imp 247 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
= 737 1232
imp 21240 89
all 21241
imp 21242 89
+ 1237 112
= 17 21244
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
imp 21243 21249
imp 21250 89
imp 21251 89
imp 1228 21252
imp 21253 89
imp 21254 89
imp 247 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
= 584 1
imp 21263 21264
imp 21126 21265
imp 21174 104
imp 3719 21267
all 21268
spec 1551 795 3655
spec 21269 267 21270
spec 21266 5 21271
mp 21239 21272 3655
mp 1294 21273 3655
refl 267
law 21275
subst 21215 267 5 21274 21276
* 70 795
= 21278 112
= 1 267
= 1207 1623
imp 21281 89
all 21282
imp 21283 89
+ 1628 591
= 17 21285
imp 21286 89
all 21287
imp 21288 89
imp 21289 89
imp 21284 21290
imp 21291 89
imp 21292 89
imp 1620 21293
imp 21294 89
imp 21295 89
imp 247 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
= 4145 1588
imp 21305 89
all 21306
imp 21307 89
+ 1593 762
= 17 21309
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 21308 21314
imp 21315 89
imp 21316 89
imp 1585 21317
imp 21318 89
imp 21319 89
imp 247 21320
imp 21321 89
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 11430 7744
imp 21328 21329
imp 11374 104
imp 1294 21331
all 21332
spec 1551 591 3655
spec 21333 127 21334
spec 21330 1 21335
mp 21304 21336 3655
= 634 9389
imp 21338 89
all 21339
imp 21340 89
+ 9394 127
= 17 21342
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
imp 21341 21347
imp 21348 89
imp 21349 89
imp 9388 21350
imp 21351 89
imp 21352 89
imp 247 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
+ 795 591
= 1219 21362
= 6109 10268
= 127 762
imp 21364 21365
= 6491 13
= 267 5
imp 21367 21368
all 21369
spec 46 112 3655
spec 21370 591 21371
spec 21366 795 21372
= 12826 1
+ 1004 762
= 1 21375
refl 21362
law 21377
subst 21376 21362 1004 3655 21378
subst 21374 1004 21362 21379 3655
mp 21363 21373 21380
subst 21361 112 591 21381 3655
mp 9963 21337 21382
refl 127
law 21384
subst 21280 127 1 21383 21385
subst 21279 1 127 21386 3655
subst 21214 5 267 21277 21387
subst 21101 17 584 21212 21388
intro 21389
mp 1296 3655 3655
intro 21391
intro 21392
mp 1298 3655 21393
intro 21394
dne 21395
mp 1296 21390 21396
intro 21397
mp 1109 3655 3655
intro 21399
intro 21400
mp 1298 3655 21401
intro 21402
dne 21403
mp 1109 21398 21404
intro 21405
mp 1299 3655 3655
intro 21407
intro 21408
mp 1301 3655 21409
intro 21410
dne 21411
mp 1299 21406 21412
intro 21413
mp 1294 3655 3655
intro 21415
intro 21416
mp 1301 3655 21417
intro 21418
dne 21419
mp 1294 21414 21420
intro 21421
mp 1302 3655 3655
intro 21423
intro 21424
mp 1304 3655 21425
intro 21426
dne 21427
mp 1302 21422 21428
intro 21429
mp 1257 3655 3655
intro 21431
intro 21432
mp 1304 3655 21433
intro 21434
dne 21435
mp 1257 21430 21436
intro 21437
mp 1305 3655 3655
intro 21439
intro 21440
mp 1307 3655 21441
intro 21442
dne 21443
mp 1305 21438 21444
intro 21445
mp 1220 3655 3655
intro 21447
intro 21448
mp 1307 3655 21449
intro 21450
dne 21451
mp 1220 21446 21452
intro 21453
mp 1308 21454 3655
mp 21099 3655 21455
intro 21456
gen 21457
mp 1310 3655 21458
intro 21459
dne 21460
mp 21097 3655 21461
intro 21462
gen 21463
mp 1313 3655 21464
intro 21465
dne 21466
mp 21095 3655 21467
intro 21468
gen 21469
mp 1316 3655 21470
intro 21471
dne 21472
mp 21094 3655 21473
intro 21474
gen 21475
mp 1319 21093 21476
intro 21477
dne 21478
intro 21479
intro 21480
intro 21481
intro 21482
intro 21483
gen 21484
gen 21485
gen 21486
gen 21487
gen 21488
gen 21489
gen 21490
mp 1564 21083 21491
intro 21492
imp 17989 5110
imp 21494 89
imp 21495 89
imp 247 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 18000 104
imp 21504 21505
all 21506
all 21507
imp 1551 21508
all 21509
imp 1451 104
imp 1392 21511
all 21512
all 21513
ind 1551
spec 1453 5 3655
mp 1392 21516 3655
subst 5188 51 1 17981 21517
intro 21518
intro 21519
gen 21520
gen 21521
mp 21514 21515 21522
= 17 376
imp 21524 89
imp 1109 21525
imp 21526 89
imp 21527 89
all 21528
imp 14583 924
all 21530
all 21531
imp 21532 14626
imp 21533 89
imp 21534 89
imp 247 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
= 5 643
imp 21544 89
imp 9992 21545
imp 21546 89
imp 21547 89
all 21548
imp 21549 89
imp 21543 21550
spec 1522 17 3655
spec 21551 5 21552
mp 21504 21553 3655
= 17 643
imp 21555 89
imp 9992 21556
imp 21557 89
imp 21558 89
all 21559
imp 21532 14602
imp 21561 89
imp 21562 89
imp 247 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 3431 14663
imp 21572 89
imp 21573 89
imp 247 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
= 5 18153
imp 21583 89
imp 9907 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21582 21589
spec 1522 112 3655
spec 21590 5 21591
mp 21571 21592 3655
= 7745 1
mp 21555 3655 3655
intro 21595
intro 21596
mp 21557 3655 21597
intro 21598
dne 21599
subst 4682 17 643 21600 5072
= 7745 18153
imp 9907 5188
imp 1040 21603
imp 9440 104
imp 1930 21605
all 21606
spec 21607 5 3655
spec 21604 1 21608
= 112 640
imp 21610 89
imp 1075 21611
intro 12755
intro 21613
mp 21612 3655 21614
intro 21615
dne 21616
mp 1075 21609 21617
mp 9992 3655 3655
intro 21619
intro 21620
mp 21557 3655 21621
intro 21622
dne 21623
mp 9992 21618 21624
refl 640
law 21626
subst 21602 5 1 21625 21627
subst 21594 643 17 21601 21628
mp 21610 3655 3655
intro 21630
intro 21631
mp 21612 3655 21632
intro 21633
dne 21634
subst 3847 640 17 21629 21635
mp 14903 3655 21636
intro 21637
gen 21638
mp 21560 21593 21639
intro 21640
dne 21641
mp 37 3655 21642
intro 21643
gen 21644
mp 21529 21554 21645
intro 21646
dne 21647
intro 21648
intro 21649
gen 21650
gen 21651
intro 21652
gen 21653
mp 21510 21523 21654
mp 1552 21493 21655
intro 21656
imp 21529 89
= 112 643
imp 21659 89
imp 9992 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
= 127 18153
imp 21666 89
imp 9907 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
spec 21670 1 3655
= 584 916
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 915 21678
imp 21679 89
imp 15040 21680
imp 1079 21681
all 21682
all 21683
imp 21684 15064
imp 21685 89
imp 21686 89
imp 15033 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
spec 9990 17 3655
= 911 15089
imp 21694 89
all 21695
imp 21696 89
+ 15094 909
= 267 21698
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
imp 21697 21703
imp 21704 89
imp 819 21705
imp 1482 21706
all 21707
all 21708
imp 21709 15003
imp 21710 89
imp 21711 89
imp 15087 21712
imp 21713 89
spec 21690 5 3655
+ 9389 1
= 21716 15129
imp 21717 89
all 21718
imp 21719 89
+ 15134 3037
= 584 21721
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
imp 21720 21726
imp 21727 89
imp 15126 21728
imp 6359 21729
= 911 15146
imp 21731 89
all 21732
imp 21733 89
+ 15151 909
= 591 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 21734 21740
imp 21741 89
imp 600 21742
imp 3428 21743
all 21744
spec 21745 5 3655
spec 21730 1 21746
mp 2433 21747 15191
mp 819 21748 3655
intro 21749
intro 21750
gen 21751
gen 21752
mp 21709 3655 21753
mp 15002 21754 3655
intro 21755
mp 21711 15113 21756
intro 21757
mp 21714 21715 21758
intro 21759
mp 21692 21693 21760
intro 21761
mp 9992 3655 21762
+ 1487 1
= 21764 15209
imp 21765 89
all 21766
imp 21767 89
+ 15214 1486
= 112 21769
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 21768 21774
imp 21775 89
spec 15263 643 15332
mp 15234 21777 3655
+ 1084 1
= 21779 15236
imp 21780 89
all 21781
imp 21782 89
+ 15241 1083
= 127 21784
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
imp 21783 21789
imp 21790 89
imp 15356 21791
imp 15342 21792
imp 2433 21706
all 21794
spec 21795 127 3655
spec 21793 1 21796
mp 15338 21797 15375
mp 15002 21798 3655
mp 21776 21778 21799
mp 21659 21763 21800
intro 21801
mp 21662 21673 21802
intro 21803
mp 21672 3655 21804
intro 21805
gen 21806
mp 15004 15018 21807
intro 21808
dne 21809
intro 21810
mp 1468 3655 15392
intro 21812
dne 21813
mp 1466 21811 21814
intro 21815
mp 955 3655 3655
intro 21817
intro 21818
mp 1468 3655 21819
intro 21820
dne 21821
mp 955 21816 21822
intro 21823
mp 1469 3655 3655
intro 21825
intro 21826
mp 1471 3655 21827
intro 21828
dne 21829
mp 1469 21824 21830
intro 21831
mp 1471 3655 15416
intro 21833
dne 21834
mp 247 21832 21835
intro 21836
mp 1472 21837 3655
mp 21665 3655 21838
intro 21839
gen 21840
mp 1474 3655 21841
intro 21842
dne 21843
mp 21658 3655 21844
intro 21845
gen 21846
mp 1477 3655 21847
intro 21848
dne 21849
intro 21850
gen 21851
gen 21852
mp 1523 21657 21853
intro 21854
mp 1441 3655 15526
intro 21856
dne 21857
mp 1439 15523 21858
intro 21859
mp 927 3655 3655
intro 21861
intro 21862
mp 1441 3655 21863
intro 21864
dne 21865
mp 927 21860 21866
intro 21867
mp 1442 3655 3655
intro 21869
intro 21870
mp 1444 3655 21871
intro 21872
dne 21873
mp 1442 21868 21874
intro 21875
mp 1444 3655 15416
intro 21877
dne 21878
mp 247 21876 21879
intro 21880
mp 1445 21881 3655
mp 15441 3655 21882
intro 21883
gen 21884
mp 1447 3655 21885
intro 21886
dne 21887
mp 12423 3655 21888
intro 21889
gen 21890
mp 1450 3655 21891
intro 21892
dne 21893
intro 21894
gen 21895
mp 1454 21855 21896
intro 21897
imp 204 89
spec 631 1 3655
spec 630 5 21900
mp 21899 21901 3655
mp 186 3655 21902
intro 21903
dne 21904
intro 21905
gen 21906
gen 21907
mp 1427 21898 21908
intro 21909
* 55 51
= 21911 1
+ 0 5
= 21913 5
= 4331 17
= 21911 5
imp 12427 1341
imp 1180 1401
imp 21918 89
imp 21919 89
imp 12433 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
imp 12432 21934
imp 21935 89
imp 21917 21936
imp 21937 89
imp 21916 21938
imp 1512 21939
imp 938 21940
imp 1547 21941
imp 21915 21942
= 1343 112
imp 2576 1341
imp 1906 1401
imp 21946 89
imp 21947 89
imp 2582 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 2581 21962
imp 21963 89
imp 21945 21964
imp 21965 89
imp 1394 21966
imp 1109 21967
imp 1392 21968
imp 15638 21969
imp 21944 21970
all 21971
+ 0 127
= 21973 127
imp 13700 1341
imp 1613 1401
imp 21976 89
imp 21977 89
imp 13706 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 13705 21992
imp 21993 89
imp 21975 21994
imp 21995 89
imp 1394 21996
imp 9992 21997
imp 1392 21998
imp 1368 21999
imp 21974 22000
all 22001
all 22002
imp 13746 1341
imp 3364 1401
imp 22005 89
imp 22006 89
imp 13752 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 13751 22021
imp 22022 89
imp 22004 22023
imp 22024 89
imp 1394 22025
imp 1109 22026
imp 1392 22027
imp 1040 22028
imp 13675 22029
all 22030
all 22031
all 22032
imp 13792 1212
imp 1392 1300
imp 22035 89
imp 22036 89
imp 1257 22037
imp 22038 89
imp 22039 89
imp 13798 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 13797 22054
imp 22055 89
imp 22034 22056
imp 22057 89
imp 1206 22058
imp 1109 22059
imp 1392 22060
imp 1180 22061
imp 12433 22062
all 22063
all 22064
all 22065
all 22066
spec 17660 0 17661
spec 22067 51 22068
spec 22033 5 22069
spec 22003 1 22070
spec 21972 51 22071
spec 21943 1 22072
spec 3 5 3655
mp 21914 22073 22074
mp 952 22075 3655
mp 938 22076 3655
mp 952 22077 3655
* 233 51
= 22079 1
= 22079 52
refl 21911
law 22082
subst 22081 55 1 20473 22083
subst 22080 52 1 8723 22084
mp 21912 22078 22085
mp 13696 3655 22086
intro 22087
gen 22088
mp 987 15571 22089
intro 22090
dne 22091
gen 22092
mp 1423 21910 22093
intro 22094
spec 181 584 3655
imp 2760 4218
imp 7218 22097
= 4162 17
imp 22099 89
all 22100
imp 22101 89
imp 108 4806
imp 22102 22103
all 22104
spec 125 861 3655
spec 22105 267 22106
spec 22098 584 22107
mp 1211 22108 3655
mp 1218 22109 21092
mp 17589 22096 22110
intro 22111
dne 22112
intro 22113
mp 1213 3655 22114
+ 762 584
= 22116 795
imp 9440 13116
imp 22118 89
imp 22119 89
imp 2278 22120
imp 22121 89
imp 22122 89
imp 3364 22123
imp 22124 89
imp 22125 89
imp 22117 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
spec 1318 112 3655
+ 591 267
= 22139 762
= 1207 1588
imp 22141 89
all 22142
imp 22143 89
+ 1593 591
= 17 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22144 22150
imp 22151 89
imp 22152 89
imp 1585 22153
imp 22154 89
imp 22155 89
imp 247 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
imp 18953 89
imp 9907 22165
imp 22166 89
imp 22167 89
imp 1648 22168
imp 22169 89
imp 22170 89
imp 22164 22171
imp 22172 89
imp 22173 89
imp 22140 22174
imp 22175 89
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
all 22180
imp 22181 89
spec 22135 17 3655
= 14209 591
= 3330 1623
imp 22185 89
all 22186
imp 22187 89
+ 1628 584
= 17 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22188 22194
imp 22195 89
imp 22196 89
imp 1620 22197
imp 22198 89
imp 22199 89
imp 247 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 18946 89
imp 9992 22209
imp 22210 89
imp 22211 89
imp 1180 22212
imp 22213 89
imp 22214 89
imp 22208 22215
imp 22216 89
imp 22217 89
imp 22184 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
spec 22180 5 3655
spec 22221 1 3655
mp 1144 3655 3655
mp 1180 3655 3655
mp 1206 21399 3655
intro 22228
mp 1727 13253 22229
intro 22230
mp 1844 22227 22231
intro 22232
mp 1847 22226 22233
intro 22234
mp 1850 22225 22235
intro 22236
mp 22223 22224 22237
intro 22238
mp 22182 22183 22239
intro 22240
mp 22137 22138 22241
intro 22242
intro 22243
mp 1321 22115 22244
intro 22245
intro 22246
intro 22247
intro 22248
intro 22249
intro 22250
gen 22251
gen 22252
gen 22253
gen 22254
gen 22255
gen 22256
gen 22257
mp 1336 22095 22258
intro 22259
intro 15939
mp 1001 3655 22261
spec 181 5 3655
imp 108 15172
imp 1841 22264
spec 15185 1 15186
spec 22265 5 22266
mp 186 22267 3655
mp 204 22268 3655
mp 17442 22263 22269
intro 22270
dne 22271
intro 22272
mp 1136 22262 22273
intro 22274
intro 22275
gen 22276
gen 22277
mp 1142 22260 22278
intro 22279
imp 360 352
spec 206 5 3655
spec 22281 1 22282
mp 200 22283 3655
imp 7513 89
spec 7512 1 3655
intro 3655
mp 990 3655 22287
mp 117 3655 3655
intro 22289
dne 22290
intro 22291
mp 991 22288 22292
intro 22293
mp 994 22286 22294
intro 22295
mp 22285 3655 22296
intro 22297
gen 22298
mp 203 22284 22299
intro 22300
dne 22301
mp 997 3655 22302
intro 22303
= 5461 5
imp 204 22305
imp 108 1000
imp 22307 89
imp 22306 22308
imp 22309 89
spec 995 0 3655
= 5463 1
spec 214 1 3655
spec 213 5 22313
mp 204 22314 3655
mp 108 22315 3655
subst 22312 1 5 22316 5467
intro 22317
mp 22306 3655 22318
mp 22307 22319 22261
intro 22320
mp 22310 22311 22321
intro 22322
mp 997 3655 22323
intro 22324
mp 200 22304 22325
intro 22326
dne 22327
gen 22328
gen 22329
mp 999 22280 22330
intro 22331
imp 1478 89
all 22333
imp 22334 89
imp 988 22335
all 22336
imp 1451 89
all 22338
imp 22339 89
ind 988
spec 22338 51 3655
mp 938 22342 3655
intro 22343
mp 22340 22341 22344
imp 18000 89
all 22346
imp 22347 89
spec 22346 58 3655
s 9911
+ 22350 1
= 22351 2438
imp 22352 89
all 22353
imp 22354 89
+ 2443 9911
= 17 22356
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
imp 22355 22361
imp 22362 89
imp 22363 89
imp 17989 22364
imp 22365 89
imp 22366 89
imp 247 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 1512 22375
spec 984 5 3655
spec 22376 1 22377
mp 952 22378 3655
mp 982 22349 22379
intro 22380
mp 22348 3655 22381
intro 22382
gen 22383
mp 987 3655 22384
intro 22385
dne 22386
intro 22387
gen 22388
mp 22337 22345 22389
mp 989 22332 22390
intro 22391
* 635 127
s 22393
+ 22394 1
= 22395 2438
imp 22396 89
all 22397
imp 22398 89
+ 2443 22393
= 17 22400
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 22399 22405
imp 22406 89
imp 22407 89
imp 17989 22408
imp 22409 89
imp 22410 89
imp 247 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
* 861 267
s 22420
+ 22421 1
= 22422 14588
imp 22423 89
all 22424
imp 22425 89
+ 14593 22420
= 17 22427
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
imp 22426 22432
imp 22433 89
imp 22434 89
imp 21532 22435
imp 22436 89
imp 22437 89
imp 247 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
all 22444
imp 22445 89
= 7 453
imp 22447 89
all 22448
imp 22449 89
* 1 453
+ 22451 5
= 584 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22450 22457
imp 22458 89
imp 22459 266
imp 14583 22460
all 22461
all 22462
imp 22463 89
imp 22434 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 600 266
imp 3428 22472
all 22473
all 22474
imp 22475 89
imp 14662 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
* 371 17
= 795 764
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
imp 761 22490
imp 22491 89
imp 22492 266
imp 755 22493
all 22494
all 22495
imp 22496 89
imp 751 22497
imp 22498 89
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
all 22503
imp 22504 89
all 22505
all 22506
spec 787 5 3655
spec 22507 1 22508
spec 785 371 22509
spec 22484 22485 22510
* 1048 584
s 22512
+ 22513 1
= 22514 3434
imp 22515 89
all 22516
imp 22517 89
+ 3439 22512
= 17 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22518 22524
imp 22525 89
imp 22526 89
imp 3431 22527
imp 22528 89
imp 22529 89
imp 247 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
* 1013 591
s 22539
+ 22540 1
= 22541 3937
imp 22542 89
all 22543
imp 22544 89
+ 3942 22539
= 17 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22545 22551
imp 22552 89
imp 22553 89
imp 6153 22554
imp 22555 89
imp 22556 89
imp 247 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
= 112 240
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 238 22570
imp 22571 89
= 267 916
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 915 22577
imp 22578 89
imp 15011 22579
imp 3428 22580
all 22581
all 22582
= 112 22519
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
imp 22518 22588
imp 22589 89
imp 22590 89
imp 22583 22591
imp 22592 89
imp 22593 89
imp 22572 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
spec 22563 5 3655
spec 22597 1 3655
= 232 15468
imp 22602 89
all 22603
imp 22604 89
+ 15473 51
= 127 22606
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 22605 22611
imp 22612 89
= 304 861
imp 22614 89
all 22615
imp 22616 89
= 304 1048
imp 22618 89
all 22619
imp 22620 89
* 51 127
s 22622
= 7 22623
imp 22624 89
all 22625
imp 22626 89
* 1 22623
+ 22628 5
= 267 22629
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
imp 22627 22634
imp 22635 89
imp 22636 15465
imp 22621 22637
spec 22462 0 3655
spec 22638 51 22639
spec 308 267 3655
mp 22617 22640 22641
mp 22613 22642 3655
mp 247 3655 22643
= 5 591
imp 22645 89
* 271 267
s 22647
= 911 22648
imp 22649 89
all 22650
imp 22651 89
* 1 22648
+ 22653 909
= 584 22654
imp 22655 89
all 22656
imp 22657 89
imp 22658 89
imp 22652 22659
imp 22660 89
= 16577 1013
imp 22662 89
all 22663
imp 22664 89
= 15785 1153
imp 22666 89
all 22667
imp 22668 89
* 15127 584
s 22670
= 7 22671
imp 22672 89
all 22673
imp 22674 89
* 1 22671
+ 22676 5
= 591 22677
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
imp 22675 22682
imp 22683 89
* 15127 127
s 22685
= 7 22686
imp 22687 89
all 22688
imp 22689 89
* 1 22686
+ 22691 5
= 267 22692
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
imp 22690 22697
imp 22698 89
imp 22684 22699
imp 22669 22700
imp 771 22459
imp 3931 22702
all 22703
spec 22704 6 3655
spec 22701 58 22705
= 15785 6
imp 22707 89
all 22708
imp 22709 89
imp 15172 22710
spec 175 6 3655
spec 22711 591 22712
mp 1079 22713 3655
mp 22665 22706 22714
= 737 795
imp 22716 89
all 22717
imp 22718 89
* 371 584
s 22720
= 7 22721
imp 22722 89
all 22723
imp 22724 89
* 1 22721
+ 22726 5
= 591 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22725 22732
imp 22733 89
= 21716 22671
imp 22735 89
all 22736
imp 22737 89
+ 22676 3037
= 591 22739
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
imp 22738 22744
imp 22745 89
imp 22734 22746
imp 22719 22747
* 271 591
s 22749
= 911 22750
imp 22751 89
all 22752
imp 22753 89
* 1 22750
+ 22755 909
= 762 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22754 22761
imp 22762 89
imp 771 22763
imp 1008 22764
all 22765
spec 22766 5 3655
spec 22748 1 22767
mp 1079 22768 3655
all 22704
imp 2027 805
all 22771
all 22772
= 737 1153
imp 22774 89
all 22775
imp 22776 89
imp 696 22734
imp 22777 22778
imp 22773 22779
* 168 795
s 22781
= 7 22782
imp 22783 89
all 22784
imp 22785 89
* 1 22782
+ 22787 5
= 1004 22788
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
imp 22786 22793
imp 22794 89
imp 22795 771
imp 1693 22796
all 22797
all 22798
imp 22459 771
imp 3931 22800
imp 22799 22801
all 22802
* 168 1004
s 22804
= 7 22805
imp 22806 89
all 22807
imp 22808 89
* 1 22805
+ 22810 5
= 1145 22811
imp 22812 89
all 22813
imp 22814 89
imp 22815 89
imp 22809 22816
imp 22817 89
imp 22818 804
imp 583 22819
all 22820
all 22821
imp 600 804
imp 812 22823
imp 22822 22824
all 22825
all 22826
* 168 1145
s 22828
= 7 22829
imp 22830 89
all 22831
imp 22832 89
* 1 22829
+ 22834 5
= 1266 22835
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
imp 22833 22840
imp 22841 89
= 1004 593
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 590 22847
imp 22848 89
imp 22842 22849
imp 583 22850
all 22851
all 22852
= 762 715
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 713 22858
imp 22859 89
imp 22860 22795
imp 812 22861
imp 22853 22862
all 22863
all 22864
all 22865
* 168 1266
s 22867
= 7 22868
imp 22869 89
all 22870
imp 22871 89
* 1 22868
+ 22873 5
= 1229 22874
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
imp 22872 22879
imp 22880 89
imp 22881 600
imp 583 22882
all 22883
all 22884
imp 819 22818
imp 812 22886
imp 22885 22887
all 22888
all 22889
all 22890
all 22891
= 1258 797
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 794 22897
imp 22898 89
imp 22899 600
imp 583 22900
all 22901
all 22902
= 1266 593
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 590 22908
imp 22909 89
imp 819 22910
imp 812 22911
imp 22903 22912
all 22913
all 22914
all 22915
all 22916
all 22917
spec 828 267 3655
spec 22918 127 22919
spec 22892 112 22920
spec 22866 17 22921
spec 22827 1048 22922
spec 22803 5 22923
spec 22780 1 22924
mp 22770 22925 3655
mp 14583 22926 3655
mp 266 22927 3655
mp 22459 22769 22928
mp 22661 22715 22929
intro 22930
= 25 762
imp 22932 89
all 22933
imp 22934 89
imp 5188 89
imp 22936 15172
imp 121 22937
spec 210 5 3655
spec 22938 591 22939
= 737 6
imp 22941 89
all 22942
imp 22943 89
imp 22944 121
spec 340 5 3655
spec 22945 591 22946
mp 14583 22947 3655
mp 22935 22940 22948
mp 22646 22949 3655
mp 1079 22931 22950
mp 923 3655 22951
intro 22952
s 5417
+ 22954 1
s 6
* 22956 127
s 22957
= 22955 22958
imp 22959 89
all 22960
imp 22961 89
* 1 22958
+ 22963 5417
= 267 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22962 22969
imp 22970 89
subst 12263 5 591 3655 12302
+ 1155 1
* 2031 127
s 22974
= 22973 22975
imp 22976 89
all 22977
imp 22978 89
* 1 22975
+ 22980 1154
= 267 22981
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 22979 22986
imp 22987 89
= 7 18157
imp 22989 89
all 22990
imp 22991 89
* 1 18157
+ 22993 5
= 127 22994
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 22992 22999
imp 23000 89
= 1207 18157
imp 23002 89
all 23003
imp 23004 89
+ 22993 591
= 127 23006
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
imp 23005 23011
imp 23012 89
= 4145 18183
imp 23014 89
all 23015
imp 23016 89
* 1 18183
+ 23018 762
= 267 23019
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
imp 23017 23024
imp 23025 89
= 7 18183
imp 23027 89
all 23028
imp 23029 89
+ 23018 5
= 267 23031
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
imp 23030 23036
imp 23037 89
imp 23038 21175
imp 23026 23039
= 169 10464
imp 23041 89
all 23042
imp 23043 89
* 1 10464
+ 23045 17
= 584 23046
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 23044 23051
imp 23052 89
= 7 10464
imp 23054 89
all 23055
imp 23056 89
+ 23045 5
= 584 23058
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
imp 23057 23063
imp 23064 89
imp 23065 104
imp 23053 23066
all 23067
= 169 22721
imp 23069 89
all 23070
imp 23071 89
+ 22726 17
= 591 23073
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
imp 23072 23078
imp 23079 89
imp 22734 104
imp 23080 23081
all 23082
all 23083
= 762 534
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
imp 532 23089
imp 23090 89
= 762 689
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 688 23096
imp 23097 89
imp 23098 104
imp 23091 23099
all 23100
all 23101
all 23102
spec 702 112 3655
spec 23103 17 23104
spec 23084 591 23105
spec 23068 584 23106
spec 23040 1 23107
= 1207 8897
imp 23109 89
all 23110
imp 23111 89
* 1 8897
+ 23113 591
= 584 23114
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
imp 23112 23119
imp 23120 89
= 4145 1013
imp 23122 89
all 23123
imp 23124 89
= 4162 1153
imp 23126 89
all 23127
imp 23128 89
= 7 9006
imp 23130 89
all 23131
imp 23132 89
* 1 9006
+ 23134 5
= 591 23135
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
imp 23133 23140
imp 23141 89
imp 23142 23038
imp 23129 23143
spec 22704 591 3655
spec 23144 584 23145
spec 92 1048 3655
mp 23125 23146 23147
mp 23121 23148 3655
mp 23013 23108 23149
= 169 497
imp 23151 89
all 23152
imp 23153 89
* 1 497
+ 23155 17
= 267 23156
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 23154 23161
imp 23162 89
subst 23163 5 591 3655 3655
mp 23001 23150 23164
subst 22988 584 1 23165 3655
subst 22971 591 5 22972 23166
mp 923 3655 23167
intro 23168
mp 22646 22953 23169
intro 23170
dne 23171
intro 23172
intro 23173
gen 23174
gen 23175
mp 21532 3655 23176
mp 22434 23177 3655
intro 23178
mp 22437 22644 23179
intro 23180
mp 22440 22601 23181
intro 23182
mp 22599 22600 23183
intro 23184
intro 23185
mp 22463 3655 3655
intro 23187
intro 23188
mp 22465 3655 23189
intro 23190
dne 23191
mp 22463 23186 23192
intro 23193
mp 22434 3655 3655
intro 23195
intro 23196
mp 22465 3655 23197
intro 23198
dne 23199
mp 22434 23194 23200
intro 23201
mp 22466 23202 3655
mp 22565 3655 23203
intro 23204
gen 23205
mp 22468 3655 23206
intro 23207
dne 23208
mp 22538 3655 23209
intro 23210
gen 23211
mp 22471 22511 23212
intro 23213
dne 23214
intro 23215
mp 751 3655 3655
intro 23217
intro 23218
mp 942 3655 23219
intro 23220
dne 23221
mp 751 23216 23222
intro 23223
mp 941 3655 3655
intro 23225
intro 23226
mp 942 3655 23227
intro 23228
dne 23229
mp 941 23224 23230
intro 23231
mp 943 3655 3655
intro 23233
intro 23234
mp 945 3655 23235
intro 23236
dne 23237
mp 943 23232 23238
intro 23239
mp 945 3655 15416
intro 23241
dne 23242
mp 247 23240 23243
intro 23244
mp 946 23245 3655
mp 22446 3655 23246
intro 23247
gen 23248
mp 948 3655 23249
intro 23250
dne 23251
mp 22419 3655 23252
intro 23253
gen 23254
mp 951 3655 23255
intro 23256
dne 23257
intro 23258
gen 23259
gen 23260
mp 985 22392 23261
intro 23262
= 51 240
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
imp 238 23268
imp 23269 89
= 51 259
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
imp 257 23275
imp 23276 89
= 51 916
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
imp 915 23282
imp 23283 89
imp 23277 23284
imp 251 23285
all 23286
all 23287
imp 23270 89
imp 23288 23289
imp 23290 89
imp 23291 89
imp 23270 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
spec 936 51 3655
s 13668
= 232 23299
imp 23300 89
all 23301
imp 23302 89
* 1 23299
+ 23304 51
= 51 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
* 168 51
s 23313
= 7 23314
imp 23315 89
all 23316
imp 23317 89
* 1 23314
+ 23319 5
= 51 23320
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
imp 23318 23325
imp 23326 89
* 271 51
s 23328
= 911 23329
imp 23330 89
all 23331
imp 23332 89
* 1 23329
+ 23334 909
= 51 23335
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
imp 23333 23340
imp 23341 89
imp 23327 23342
imp 251 23343
all 23344
all 23345
imp 23312 89
imp 23346 23347
imp 23348 89
imp 23349 89
imp 23312 23350
imp 23351 89
spec 23295 51 3655
+ 231 0
= 23354 23299
spec 23301 0 3655
= 23354 1
+ 51 51
= 1 23299
= 23299 1
= 1 23358
= 23358 1
+ 51 0
s 23363
= 23364 193
refl 23364
law 23366
subst 23365 23363 51 17334 23367
addS 51 0
law 23369
subst 23362 23364 231 23368 23370
refl 23358
law 23372
subst 23361 23358 231 23371 23373
= 23299 193
refl 23299
law 23376
subst 23375 13668 51 13669 23377
subst 23360 231 23358 23374 23378
subst 23359 23299 23358 23379 23377
+ 23358 0
add0 23358
law 23382
= 23354 5461
refl 23354
law 23385
subst 23384 231 23358 23374 23386
subst 23357 23381 23358 23383 23387
subst 23357 23358 23299 23380 23388
mp 23355 23356 23389
intro 23390
mp 23303 3655 23391
* 0 23299
+ 23393 51
= 51 23394
spec 23307 0 3655
= 1 23394
= 23394 1
+ 0 51
spec 3 51 3655
= 23394 5405
= 23393 1
* 0 23358
spec 49 23358 3655
= 23393 48
refl 23393
law 23406
subst 23405 23299 23358 23379 23407
subst 23402 23403 0 23404 23408
refl 23394
law 23410
subst 23401 23393 0 23409 23411
subst 23398 23399 51 23400 23412
subst 23397 23394 51 23413 23411
mp 23395 23396 23414
intro 23415
mp 23309 23392 23416
intro 23417
mp 23312 3655 23418
imp 97 15172
imp 12427 23420
spec 15185 0 15186
spec 23421 5 23422
mp 251 23423 3655
spec 97 5 3655
mp 13674 23424 23425
mp 17442 22263 23426
intro 23427
dne 23428
intro 23429
intro 23430
gen 23431
gen 23432
mp 23346 3655 23433
mp 23312 23434 23418
intro 23435
mp 23349 23419 23436
intro 23437
mp 23352 23353 23438
intro 23439
mp 23297 23298 23440
intro 23441
mp 938 23263 23442
intro 23443
imp 2370 89
all 23445
imp 23446 89
imp 906 23447
all 23448
imp 2356 89
all 23450
imp 23451 89
ind 906
spec 23450 51 3655
spec 302 1 3655
mp 302 23454 23455
intro 23456
mp 23452 23453 23457
imp 2463 89
all 23459
imp 23460 89
spec 23459 5409 3655
s 8805
+ 23463 1
= 23464 2438
imp 23465 89
all 23466
imp 23467 89
+ 2443 8805
= 17 23469
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
imp 23468 23474
imp 23475 89
imp 23476 89
imp 2436 23477
imp 23478 89
imp 23479 89
imp 247 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 2400 23488
imp 755 3605
all 23490
all 23491
imp 23492 849
imp 23493 89
imp 23494 89
imp 247 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
= 14713 874
imp 23504 89
all 23505
imp 23506 89
+ 879 11918
= 17 23508
imp 23509 89
all 23510
imp 23511 89
imp 23512 89
imp 23507 23513
imp 23514 89
imp 23515 89
imp 14106 23516
imp 23517 89
imp 23518 89
imp 247 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23503 23527
all 23528
spec 902 17 3655
spec 23529 5 23530
spec 23489 1 23531
mp 860 23532 3655
mp 899 23462 23533
intro 23534
mp 23461 3655 23535
intro 23536
gen 23537
mp 905 3655 23538
intro 23539
dne 23540
intro 23541
gen 23542
mp 23449 23458 23543
gen 23544
mp 908 23444 23545
intro 23546
s 10047
+ 23548 1
= 23549 14588
imp 23550 89
all 23551
imp 23552 89
+ 14593 10047
= 17 23554
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
imp 23553 23559
imp 23560 89
imp 23561 89
imp 14586 23562
imp 23563 89
imp 23564 89
imp 247 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23561 22464
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
spec 22484 14362 22510
s 10056
+ 23582 1
= 23583 3434
imp 23584 89
all 23585
imp 23586 89
+ 3439 10056
= 17 23588
imp 23589 89
all 23590
imp 23591 89
imp 23592 89
imp 23587 23593
imp 23594 89
imp 23595 89
imp 3859 23596
imp 23597 89
imp 23598 89
imp 247 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
s 12064
+ 23608 1
= 23609 3937
imp 23610 89
all 23611
imp 23612 89
+ 3942 12064
= 17 23614
imp 23615 89
all 23616
imp 23617 89
imp 23618 89
imp 23613 23619
imp 23620 89
imp 23621 89
imp 3934 23622
imp 23623 89
imp 23624 89
imp 247 23625
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
= 267 3629
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 3628 23638
imp 23639 89
imp 15011 23640
imp 3428 23641
all 23642
all 23643
= 112 23588
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
imp 23587 23649
imp 23650 89
imp 23651 89
imp 23644 23652
imp 23653 89
imp 23654 89
imp 22572 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
spec 23631 5 3655
spec 23658 1 3655
= 3592 22648
imp 23663 89
all 23664
imp 23665 89
+ 22653 3590
= 584 23667
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
imp 23666 23672
imp 23673 89
spec 22701 10089 22705
mp 22665 23675 22714
= 3624 22671
imp 23677 89
all 23678
imp 23679 89
+ 22676 3622
= 591 23681
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
imp 23680 23686
imp 23687 89
imp 22734 23688
imp 22719 23689
= 3900 22750
imp 23691 89
all 23692
imp 23693 89
+ 22755 3898
= 762 23695
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 23694 23700
imp 23701 89
imp 771 23702
imp 1008 23703
all 23704
spec 23705 5 3655
spec 23690 1 23706
mp 1079 23707 3655
mp 22459 23708 22928
mp 23674 23676 23709
intro 23710
mp 1079 23711 22950
mp 3604 3655 23712
intro 23713
* 17 1004
s 23715
+ 23716 1
= 23717 22958
imp 23718 89
all 23719
imp 23720 89
+ 22963 23715
= 267 23722
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
imp 23721 23727
imp 23728 89
= 3624 22975
imp 23730 89
all 23731
imp 23732 89
+ 22980 3622
= 267 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23733 23739
imp 23740 89
subst 23741 584 1 23165 3655
subst 23729 591 5 22972 23742
mp 3604 3655 23743
intro 23744
mp 22646 23714 23745
intro 23746
dne 23747
intro 23748
intro 23749
gen 23750
gen 23751
mp 14586 3655 23752
mp 23561 23753 3655
intro 23754
mp 23564 22644 23755
intro 23756
mp 23567 23662 23757
intro 23758
mp 23660 23661 23759
intro 23760
intro 23761
mp 23574 3655 23189
intro 23763
dne 23764
mp 22463 23762 23765
intro 23766
mp 23561 3655 3655
intro 23768
intro 23769
mp 23574 3655 23770
intro 23771
dne 23772
mp 23561 23767 23773
intro 23774
mp 23575 23775 3655
mp 23633 3655 23776
intro 23777
gen 23778
mp 23577 3655 23779
intro 23780
dne 23781
mp 23607 3655 23782
intro 23783
gen 23784
mp 23580 23581 23785
intro 23786
dne 23787
intro 23788
mp 850 3655 23219
intro 23790
dne 23791
mp 751 23789 23792
intro 23793
mp 848 3655 3655
intro 23795
intro 23796
mp 850 3655 23797
intro 23798
dne 23799
mp 848 23794 23800
intro 23801
mp 851 3655 3655
intro 23803
intro 23804
mp 853 3655 23805
intro 23806
dne 23807
mp 851 23802 23808
intro 23809
mp 853 3655 15416
intro 23811
dne 23812
mp 247 23810 23813
intro 23814
mp 854 23815 3655
mp 23573 3655 23816
intro 23817
gen 23818
mp 856 3655 23819
intro 23820
dne 23821
mp 14579 3655 23822
intro 23823
gen 23824
mp 859 3655 23825
intro 23826
dne 23827
intro 23828
gen 23829
gen 23830
gen 23831
mp 903 23547 23832
intro 23833
* 371 591
s 23835
= 7 23836
imp 23837 89
all 23838
imp 23839 89
* 1 23836
+ 23841 5
= 762 23842
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
imp 23840 23847
imp 23848 89
imp 23849 89
all 23850
imp 804 89
all 23852
imp 23853 89
= 1004 259
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
imp 257 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
all 23864
spec 408 584 3655
spec 23865 267 23866
spec 23854 5 23867
= 169 23836
imp 23869 89
all 23870
imp 23871 89
+ 23841 17
= 762 23873
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 23872 23878
imp 23879 89
* 633 762
s 23881
= 7 23882
imp 23883 89
all 23884
imp 23885 89
* 1 23882
+ 23887 5
= 795 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
imp 23886 23893
imp 23894 89
* 633 584
s 23896
= 169 23897
imp 23898 89
all 23899
imp 23900 89
* 1 23897
+ 23902 17
= 591 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 23901 23908
imp 23909 89
= 7 23897
imp 23911 89
all 23912
imp 23913 89
+ 23902 5
= 591 23915
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
imp 23914 23920
imp 23921 89
imp 23922 104
imp 23910 23923
* 635 591
s 23925
= 169 23926
imp 23927 89
all 23928
imp 23929 89
* 1 23926
+ 23931 17
= 762 23932
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 23930 23937
imp 23938 89
= 7 23926
imp 23940 89
all 23941
imp 23942 89
+ 23931 5
= 762 23944
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
imp 23943 23949
imp 23950 89
imp 23951 104
imp 23939 23952
all 23953
* 371 762
s 23955
= 169 23956
imp 23957 89
all 23958
imp 23959 89
* 1 23956
+ 23961 17
= 795 23962
imp 23963 89
all 23964
imp 23965 89
imp 23966 89
imp 23960 23967
imp 23968 89
= 7 23956
imp 23970 89
all 23971
imp 23972 89
+ 23961 5
= 795 23974
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
imp 23973 23979
imp 23980 89
imp 23981 104
imp 23969 23982
all 23983
all 23984
= 1004 534
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
imp 532 23990
imp 23991 89
= 1004 689
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
imp 688 23997
imp 23998 89
imp 23999 104
imp 23992 24000
all 24001
all 24002
all 24003
spec 702 267 3655
spec 24004 127 24005
spec 23985 17 24006
spec 23954 1 24007
spec 23924 5 24008
imp 23895 23922
imp 1687 24010
imp 755 22796
all 24012
spec 24013 17 3655
spec 24011 1 24014
mp 2021 24015 3655
mp 23849 24016 3655
mp 15126 24009 24017
mp 15305 24018 3655
subst 23895 1 5 24019 3655
mp 23880 3655 24020
intro 24021
gen 24022
mp 23851 23868 24023
intro 24024
dne 24025
intro 24026
intro 24027
intro 24028
gen 24029
gen 24030
gen 24031
gen 24032
gen 24033
gen 24034
gen 24035
mp 829 23834 24036
intro 24037
imp 436 356
imp 317 24039
all 24040
+ 12599 1
= 24042 5
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 24041 24047
imp 24048 89
imp 24049 89
imp 317 24050
imp 24051 89
imp 24052 89
all 24053
= 12602 5
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
imp 359 24059
imp 24060 89
imp 24061 89
imp 317 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
spec 369 113 3655
spec 24067 5 24068
imp 804 266
imp 1482 24070
all 24071
all 24072
imp 24073 89
imp 1535 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
all 24080
imp 24081 89
imp 771 722
imp 755 24083
all 24084
all 24085
imp 24086 89
all 24087
imp 7470 356
imp 317 24089
all 24090
imp 804 722
imp 1482 24092
all 24093
all 24094
imp 24095 89
all 24096
imp 24097 89
imp 2857 24098
imp 24091 24099
imp 317 24100
imp 22795 722
imp 583 24102
all 24103
all 24104
imp 24105 89
all 24106
imp 24107 89
imp 2760 24108
imp 359 24109
imp 317 24110
all 24111
= 1145 593
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
imp 590 24117
imp 24118 89
imp 24119 722
imp 583 24120
all 24121
all 24122
imp 24123 89
all 24124
imp 24125 89
imp 3682 24126
imp 359 24127
imp 317 24128
all 24129
all 24130
spec 735 127 3655
spec 24131 112 24132
spec 24112 17 24133
spec 24101 1 24134
mp 317 24135 3655
mp 24041 24136 3655
= 2248 12599
imp 24138 89
all 24139
imp 24140 89
= 1214 1881
imp 24142 89
all 24143
imp 24144 89
imp 24058 2857
imp 24145 24146
= 2756 17
imp 24148 89
all 24149
imp 24150 89
imp 108 2760
imp 24151 24152
all 24153
spec 125 127 3655
spec 24154 8845 24155
spec 24147 1 24156
= 8845 8845
spec 24139 5 3655
refl 8845
law 24160
mp 24158 24159 24161
intro 24162
mp 24141 24157 24163
mp 24046 24164 3655
mp 2252 24137 24165
imp 22795 266
imp 1079 24167
all 24168
all 24169
imp 24170 89
imp 15626 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
= 634 22350
imp 24180 89
all 24181
imp 24182 89
* 1 22350
+ 24184 127
= 5 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24183 24190
imp 24191 89
= 127 22452
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
imp 22450 24197
imp 24198 89
= 112 22452
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 22450 24204
imp 24205 89
imp 24199 24206
imp 1482 24207
all 24208
all 24209
imp 24210 89
imp 24192 24211
imp 24212 89
imp 24213 89
all 24214
imp 7470 488
imp 317 24216
all 24217
= 8 584
imp 24219 89
all 24220
imp 24221 89
imp 24222 569
imp 317 24223
all 24224
s 9914
= 169 24226
imp 24227 89
all 24228
imp 24229 89
* 1 24226
+ 24231 17
= 5 24232
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
imp 24230 24237
imp 24238 89
= 267 593
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
imp 590 24244
imp 24245 89
imp 24246 607
imp 1079 24247
all 24248
all 24249
imp 24250 89
imp 24239 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 352 24256
imp 24225 24257
imp 565 24258
imp 352 440
imp 317 24260
all 24261
= 5 15298
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 15297 24267
imp 24268 89
= 584 764
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
imp 761 24274
imp 24275 89
= 112 764
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 761 24281
imp 24282 89
imp 24276 24283
imp 583 24284
all 24285
all 24286
imp 24287 89
imp 24269 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 436 24293
imp 24262 24294
imp 432 24295
all 24296
spec 623 1 3655
spec 622 5 24298
spec 24297 112 24299
spec 24259 17 24300
mp 313 24301 3655
mp 24218 24302 3655
= 12602 17
imp 24304 89
all 24305
imp 24306 89
= 113 1881
imp 24308 89
all 24309
imp 24310 89
= 128 11241
imp 24312 89
all 24313
imp 24314 89
+ 11241 1
= 24316 5
imp 24317 89
all 24318
imp 24319 89
imp 24320 707
imp 24315 24321
imp 108 2252
imp 7522 24323
all 24324
spec 125 17 3655
spec 24325 12599 24326
spec 24322 5 24327
+ 17 267
= 24329 12599
spec 24309 267 3655
spec 7130 267 7131
mp 24330 24331 24332
intro 24333
mp 24311 24328 24334
mp 24307 24335 3655
mp 117 24303 24336
= 3330 1050
imp 24338 89
all 24339
imp 24340 89
+ 1055 584
= 17 24342
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
imp 24341 24347
imp 24348 89
imp 22818 266
imp 1044 24350
all 24351
all 24352
imp 24353 89
imp 24349 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
spec 24360 1 3655
imp 804 24206
imp 1482 24364
all 24365
all 24366
imp 24367 89
imp 24192 24368
imp 24369 89
spec 24174 17 3655
mp 24192 3655 3655
= 267 22727
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
imp 22725 24377
imp 24378 89
= 127 22727
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 22725 24384
imp 24385 89
imp 24379 24386
imp 6601 24387
= 267 764
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
imp 761 24393
imp 24394 89
imp 24276 24395
imp 1044 24396
all 24397
spec 24398 5 3655
spec 24388 1 24399
mp 1482 24400 3655
* 371 795
s 24402
= 7 24403
imp 24404 89
all 24405
imp 24406 89
* 1 24403
+ 24408 5
= 1004 24409
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
imp 24407 24414
imp 24415 89
imp 24416 24379
imp 6601 24417
imp 22818 24276
imp 1044 24419
all 24420
spec 24421 5 3655
spec 24418 1 24422
mp 1482 24423 3655
mp 804 24424 3655
mp 24199 24401 24425
intro 24426
intro 24427
gen 24428
gen 24429
mp 24367 24372 24430
intro 24431
mp 24370 24371 24432
intro 24433
mp 24176 24363 24434
intro 24435
intro 24436
mp 24210 3655 3655
intro 24438
intro 24439
mp 24212 3655 24440
intro 24441
dne 24442
mp 24210 24437 24443
intro 24444
intro 24372
intro 24446
mp 24212 3655 24447
intro 24448
dne 24449
mp 24192 24445 24450
intro 24451
mp 24213 24452 3655
mp 24362 3655 24453
intro 24454
gen 24455
mp 24215 24337 24456
intro 24457
dne 24458
mp 24179 3655 24459
intro 24460
gen 24461
mp 24088 24166 24462
intro 24463
dne 24464
intro 24465
mp 24046 3655 3655
intro 24467
intro 24468
mp 24048 3655 24469
intro 24470
dne 24471
mp 24046 24466 24472
intro 24473
mp 24041 3655 3655
intro 24475
intro 24476
mp 24048 3655 24477
intro 24478
dne 24479
mp 24041 24474 24480
intro 24481
mp 24049 3655 3655
intro 24483
intro 24484
mp 24051 3655 24485
intro 24486
dne 24487
mp 24049 24482 24488
intro 24489
mp 317 3655 3655
intro 24491
intro 24492
mp 24051 3655 24493
intro 24494
dne 24495
mp 317 24490 24496
intro 24497
mp 24052 24498 3655
mp 24082 3655 24499
intro 24500
gen 24501
mp 24054 24069 24502
intro 24503
dne 24504
gen 24505
gen 24506
gen 24507
gen 24508
mp 788 24038 24509
intro 24510
imp 771 24206
imp 13493 24512
all 24513
all 24514
imp 24515 89
all 24516
imp 24517 89
imp 352 24518
all 24519
spec 24519 5 3655
spec 92 5 3655
mp 17447 24521 24522
intro 24523
= 169 633
imp 24525 89
all 24526
imp 24527 89
imp 24528 24512
all 24529
all 24530
imp 24531 89
all 24532
imp 24533 89
imp 495 24534
imp 24519 24535
all 24536
imp 251 723
all 24538
all 24539
imp 24540 89
all 24541
imp 24542 89
imp 13674 24543
ind 24519
= 0 259
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 257 24550
imp 24551 89
imp 22459 24552
imp 251 24553
all 24554
all 24555
spec 24541 0 3655
mp 24556 24557 23433
intro 24558
intro 24559
mp 24544 24545 24560
mp 352 3655 3655
= 169 635
imp 24563 89
all 24564
imp 24565 89
imp 804 607
imp 24566 24567
all 24568
all 24569
imp 24570 89
all 24571
imp 24572 89
imp 22734 89
all 24574
imp 771 89
all 24576
imp 24577 89
= 795 259
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 257 24583
imp 24584 89
imp 24585 89
all 24586
imp 24587 89
all 24588
spec 408 267 3655
spec 24589 127 24590
spec 24578 5 24591
imp 22795 24283
imp 865 24593
all 24594
all 24595
imp 24596 89
all 24597
imp 24598 89
* 633 267
s 24600
= 169 24601
imp 24602 89
all 24603
imp 24604 89
* 1 24601
+ 24606 17
= 5 24607
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
imp 24605 24612
imp 24613 89
imp 24395 24283
imp 755 24615
all 24616
all 24617
imp 24618 89
imp 24614 24619
imp 24620 89
imp 24621 89
all 24622
= 59 584
imp 24624 89
all 24625
imp 24626 89
imp 7470 24627
imp 317 24628
all 24629
* 635 584
s 24631
= 169 24632
imp 24633 89
all 24634
imp 24635 89
* 1 24632
+ 24637 17
= 5 24638
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
imp 24636 24643
imp 24644 89
= 584 797
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 794 24650
imp 24651 89
= 112 797
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 794 24657
imp 24658 89
imp 24652 24659
imp 1482 24660
all 24661
all 24662
imp 24663 89
imp 24645 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 7470 24669
imp 24630 24670
imp 4315 24671
= 59 591
imp 24673 89
all 24674
imp 24675 89
imp 352 24676
imp 317 24677
all 24678
= 5 23873
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
imp 23872 24684
imp 24685 89
= 591 22788
imp 24687 89
all 24688
imp 24689 89
imp 24690 89
imp 22786 24691
imp 24692 89
= 112 22788
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
imp 22786 24698
imp 24699 89
imp 24693 24700
imp 583 24701
all 24702
all 24703
imp 24704 89
imp 24686 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
imp 24222 24710
imp 24679 24711
imp 4319 24712
all 24713
= 762 593
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
imp 590 24719
imp 24720 89
imp 24721 607
imp 583 24722
all 24723
all 24724
imp 24725 89
imp 579 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 352 24731
imp 572 24732
imp 565 24733
all 24734
all 24735
spec 623 5 3655
spec 24736 112 24737
spec 24714 17 24738
spec 24672 1 24739
mp 432 24740 3655
= 8 591
imp 24742 89
all 24743
imp 24744 89
imp 24745 24627
imp 317 24746
spec 24747 1 3655
mp 317 24748 3655
imp 2252 108
imp 7517 24750
spec 125 1 3655
spec 124 112 24752
spec 24751 267 24753
mp 436 24754 3655
mp 13886 24755 3655
mp 24222 24749 24756
intro 24757
intro 24758
gen 24759
mp 443 24741 24760
imp 3682 108
imp 22935 24762
spec 124 584 24752
spec 24763 112 24764
* 633 591
s 24766
= 7 24767
imp 24768 89
all 24769
imp 24770 89
* 1 24767
+ 24772 5
= 762 24773
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 24771 24778
imp 24779 89
= 8 762
imp 24781 89
all 24782
imp 24783 89
imp 24780 24784
= 8 795
imp 24786 89
all 24787
imp 24788 89
imp 804 24789
all 24790
= 8 1004
imp 24792 89
all 24793
imp 24794 89
imp 23861 24795
all 24796
all 24797
spec 628 584 3655
spec 24798 267 24799
spec 24791 17 24800
spec 24785 1 24801
mp 22734 24802 3655
mp 24745 24765 24803
mp 5753 24804 3655
mp 436 24761 24805
imp 22818 24659
imp 2433 24807
all 24808
all 24809
imp 24810 89
all 24811
imp 24812 89
spec 24811 1 3655
= 5 267
imp 24815 89
= 584 23974
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
imp 23973 24821
imp 24822 89
= 127 23974
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 23973 24828
imp 24829 89
imp 24823 24830
imp 6546 24831
= 267 22788
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 22786 24837
imp 24838 89
imp 24693 24839
imp 1079 24840
all 24841
spec 24842 5 3655
spec 24832 1 24843
mp 755 24844 3655
* 371 1004
s 24846
= 7 24847
imp 24848 89
all 24849
imp 24850 89
* 1 24847
+ 24852 5
= 1145 24853
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 24851 24858
imp 24859 89
imp 24860 24823
imp 6546 24861
imp 22842 24693
imp 1079 24863
all 24864
spec 24865 5 3655
spec 24862 1 24866
mp 755 24867 3655
mp 22795 24868 3655
mp 24395 24845 24869
intro 24870
spec 22938 267 22939
spec 22945 267 22946
mp 865 24873 3655
mp 12270 24872 24874
mp 24816 24875 3655
mp 755 24871 24876
mp 24283 3655 24877
intro 24878
* 6 762
s 24880
= 169 24881
imp 24882 89
all 24883
imp 24884 89
* 1 24881
+ 24886 17
= 127 24887
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
imp 24885 24892
imp 24893 89
subst 12263 5 267 3655 12302
* 861 795
s 24896
= 7 24897
imp 24898 89
all 24899
imp 24900 89
* 1 24897
+ 24902 5
= 1004 24903
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
imp 24901 24908
imp 24909 89
* 1048 762
s 24911
= 7 24912
imp 24913 89
all 24914
imp 24915 89
* 1 24912
+ 24917 5
= 127 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24916 24923
imp 24924 89
= 634 24897
imp 24926 89
all 24927
imp 24928 89
+ 24902 127
= 1004 24930
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
imp 24929 24935
imp 24936 89
* 1048 1004
s 24938
= 1012 24939
imp 24940 89
all 24941
imp 24942 89
* 1 24939
+ 24944 267
= 1145 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24943 24950
imp 24951 89
= 7 24939
imp 24953 89
all 24954
imp 24955 89
+ 24944 5
= 1145 24957
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 24956 24962
imp 24963 89
imp 24964 3847
imp 24952 24965
* 1013 1145
s 24967
= 169 24968
imp 24969 89
all 24970
imp 24971 89
* 1 24968
+ 24973 17
= 1266 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24972 24979
imp 24980 89
= 7 24968
imp 24982 89
all 24983
imp 24984 89
+ 24973 5
= 1266 24986
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 24985 24991
imp 24992 89
imp 24993 104
imp 24981 24994
all 24995
* 371 1266
s 24997
= 169 24998
imp 24999 89
all 25000
imp 25001 89
* 1 24998
+ 25003 17
= 1229 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 25002 25009
imp 25010 89
= 7 24998
imp 25012 89
all 25013
imp 25014 89
+ 25003 5
= 1229 25016
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
imp 25015 25021
imp 25022 89
imp 25023 104
imp 25011 25024
all 25025
all 25026
= 1258 534
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
imp 532 25032
imp 25033 89
= 1258 689
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
imp 688 25039
imp 25040 89
imp 25041 104
imp 25034 25042
all 25043
all 25044
all 25045
spec 702 795 3655
spec 25046 762 25047
spec 25027 267 25048
spec 24996 112 25049
spec 24966 1 25050
mp 24937 25051 3655
mp 24910 25052 3655
subst 24925 112 1 25053 3655
intro 25054
* 6 1004
s 25056
= 169 25057
imp 25058 89
all 25059
imp 25060 89
* 1 25057
+ 25062 17
= 1145 25063
imp 25064 89
all 25065
imp 25066 89
imp 25067 89
imp 25061 25068
imp 25069 89
subst 21215 267 5 24895 21276
subst 25070 5 267 25071 3655
mp 24910 25055 25072
subst 24894 267 5 24895 25073
mp 24283 3655 25074
intro 25075
mp 24816 24879 25076
intro 25077
dne 25078
intro 25079
intro 25080
gen 25081
gen 25082
mp 24596 24814 25083
intro 25084
intro 25085
mp 24618 3655 3655
intro 25087
intro 25088
mp 24620 3655 25089
intro 25090
dne 25091
mp 24618 25086 25092
intro 25093
mp 24614 3655 3655
intro 25095
intro 25096
mp 24620 3655 25097
intro 25098
dne 25099
mp 24614 25094 25100
intro 25101
mp 24621 25102 3655
mp 24813 3655 25103
intro 25104
gen 25105
mp 24623 24806 25106
intro 25107
dne 25108
mp 24599 3655 25109
intro 25110
gen 25111
mp 24575 24592 25112
intro 25113
dne 25114
mp 24573 3655 25115
intro 25116
gen 25117
mp 24517 24562 25118
intro 25119
dne 25120
intro 25121
= 25 168
imp 25123 89
all 25124
imp 25125 89
imp 186 108
imp 25126 25127
spec 124 193 24752
spec 25128 17 25129
spec 102 1 3655
mp 102 25130 25131
mp 495 25132 3655
mp 352 25122 25133
intro 25134
intro 25135
gen 25136
mp 24537 24561 25137
mp 24520 24524 25138
intro 25139
intro 25140
intro 25141
gen 25142
gen 25143
gen 25144
gen 25145
mp 736 24511 25146
intro 25147
+ 542 5
= 25149 267
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
imp 688 25154
imp 25155 89
+ 542 17
= 25157 267
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 532 25162
imp 25163 89
= 737 24601
imp 25165 89
all 25166
imp 25167 89
* 24601 1
+ 25169 112
= 25170 584
imp 25171 89
all 25172
imp 25173 89
imp 25174 89
imp 25168 25175
imp 25176 89
= 7 24601
imp 25178 89
all 25179
imp 25180 89
+ 25169 5
= 25182 584
imp 25183 89
all 25184
imp 25185 89
imp 25186 89
imp 25181 25187
imp 25188 89
imp 25189 5188
imp 25177 25190
* 24632 1
+ 25192 17
= 25193 591
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 24636 25198
imp 25199 89
= 7 24632
imp 25201 89
all 25202
imp 25203 89
+ 25192 5
= 25205 591
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25204 25210
imp 25211 89
imp 25212 104
imp 25200 25213
all 25214
= 659 762
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 658 25220
imp 25221 89
= 377 762
imp 25223 89
all 25224
imp 25225 89
imp 25226 89
imp 375 25227
imp 25228 89
imp 25229 104
imp 25222 25230
all 25231
all 25232
spec 678 127 3655
spec 25233 252 25234
spec 25215 5 25235
spec 25191 1 25236
+ 24606 5
= 584 25238
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
imp 25181 25243
imp 25244 89
imp 25245 25189
* 586 1
+ 25247 5
= 25248 591
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 590 25253
imp 25254 89
imp 600 25255
all 25256
= 762 259
imp 25258 89
all 25259
imp 25260 89
imp 25261 89
imp 257 25262
imp 25263 89
= 391 762
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
imp 257 25269
imp 25270 89
imp 25264 25271
all 25272
all 25273
spec 683 127 3655
spec 25274 112 25275
spec 25257 17 25276
spec 25246 5 25277
mp 541 25278 3655
mp 25164 25237 25279
spec 25246 1 25277
mp 696 25281 3655
mp 25156 25280 25282
intro 25283
intro 25284
gen 25285
gen 25286
gen 25287
gen 25288
gen 25289
mp 703 25148 25290
intro 25291
mp 257 3655 3655
intro 25293
intro 25294
mp 265 3655 25295
intro 25296
dne 25297
mp 257 3655 25298
mp 263 3655 3655
intro 25300
intro 25301
mp 265 3655 25302
intro 25303
dne 25304
spec 25159 1 3655
* 500 5
+ 25307 17
= 25308 1
subst 21280 127 259 3655 21385
= 25308 42
= 542 533
spec 66 253 3655
spec 25312 1 25313
refl 391
law 25315
subst 25311 390 258 25314 25316
subst 25309 259 127 25310 25317
mp 392 25306 25318
intro 25319
mp 25161 3655 25320
intro 25321
gen 25322
mp 262 25305 25323
intro 25324
dne 25325
mp 395 25299 25326
intro 25327
intro 25328
gen 25329
gen 25330
gen 25331
gen 25332
mp 684 25292 25333
intro 25334
imp 645 89
all 25336
+ 640 17
= 641 25338
= 6109 7129
imp 25340 17691
spec 21370 17 21371
spec 25341 640 25342
+ 7745 127
= 25344 1
+ 18153 112
+ 7745 112
= 25346 25347
imp 352 5188
imp 121 25349
spec 214 5 3655
spec 25350 1 25351
= 737 635
imp 25353 89
all 25354
imp 25355 89
+ 1486 112
= 25357 584
+ 18153 127
= 25359 584
imp 25360 204
imp 25358 25361
imp 16333 25362
+ 1083 127
= 25364 591
+ 19073 267
= 25366 591
imp 25367 204
imp 25365 25368
imp 16433 25369
all 25370
= 3330 1013
imp 25372 89
all 25373
imp 25374 89
+ 1049 267
= 25376 762
+ 18918 17
= 25378 762
imp 25379 204
imp 25377 25380
imp 25375 25381
all 25382
all 25383
+ 1014 112
= 25385 795
* 1013 1
+ 25387 17
= 25388 795
imp 25389 204
imp 25386 25390
imp 17046 25391
all 25392
all 25393
all 25394
= 641 1004
= 644 1004
imp 25397 204
imp 25396 25398
imp 639 25399
all 25400
all 25401
all 25402
all 25403
spec 653 267 3655
spec 25404 127 25405
spec 25395 17 25406
spec 25384 112 25407
spec 25371 1 25408
spec 25363 5 25409
mp 25356 25410 3655
mp 645 25411 3655
mp 642 25412 3655
mp 108 25352 25413
= 25344 584
= 25346 584
imp 25416 352
imp 25415 25417
imp 9616 25418
+ 1083 267
= 25420 591
+ 19073 127
= 25422 591
imp 25423 204
imp 25421 25424
imp 16874 25425
all 25426
+ 1049 584
= 25428 762
imp 25429 25380
imp 16944 25430
all 25431
all 25432
spec 25395 112 25406
spec 25433 17 25434
spec 25427 5 25435
spec 25419 1 25436
mp 639 25437 3655
mp 642 25438 3655
mp 645 25439 3655
mp 204 25414 25440
subst 12263 5 1 25441 12302
subst 5192 1 5 25442 5229
refl 25338
law 25444
subst 25348 5 1 25443 25445
= 1 25357
refl 644
law 25448
subst 25447 644 267 3655 25449
subst 21264 644 25338 25446 25450
subst 25345 267 25338 25451 3655
mp 25339 25343 25452
mp 14903 3655 25453
intro 25454
gen 25455
mp 25337 3655 25456
intro 25457
dne 25458
mp 37 3655 25459
intro 25460
gen 25461
mp 662 3655 25462
intro 25463
dne 25464
intro 25465
mp 670 3655 3655
intro 25467
intro 25468
mp 672 3655 25469
intro 25470
dne 25471
mp 670 25466 25472
intro 25473
mp 375 3655 3655
intro 25475
intro 25476
mp 672 3655 25477
intro 25478
dne 25479
mp 375 25474 25480
intro 25481
mp 673 25482 3655
intro 25483
mp 663 3655 3655
intro 25485
intro 25486
mp 665 3655 25487
intro 25488
dne 25489
mp 663 25484 25490
intro 25491
mp 658 3655 3655
intro 25493
intro 25494
mp 665 3655 25495
intro 25496
dne 25497
mp 658 25492 25498
intro 25499
mp 666 25500 3655
intro 25501
intro 25502
gen 25503
gen 25504
gen 25505
gen 25506
mp 679 25335 25507
intro 25508
s 25344
+ 25510 1
= 25511 25344
imp 25512 89
all 25513
imp 25514 89
spec 181 641 3655
+ 25357 1
= 25517 25344
imp 25518 89
all 25519
imp 25520 89
= 25511 25357
imp 25522 89
all 25523
imp 25524 89
+ 7747 267
s 25526
+ 25527 1
+ 14519 127
= 25528 25529
imp 25530 89
all 25531
imp 25532 89
+ 25529 1
= 25534 5
imp 25535 89
all 25536
imp 25537 89
= 25528 5
imp 25539 89
all 25540
imp 25541 89
imp 25538 25542
imp 25533 25543
* 1048 127
+ 25545 584
s 25546
+ 25547 1
= 25548 17
imp 25549 89
all 25550
imp 25551 89
= 25548 5
imp 25553 89
all 25554
imp 25555 89
imp 108 25556
imp 25552 25557
all 25558
s 641
spec 125 25560 3655
spec 25559 644 25561
spec 25544 641 25562
+ 7745 635
+ 25564 1
= 25565 25357
imp 25566 89
all 25567
imp 25568 89
= 25511 25564
imp 25570 89
all 25571
imp 25572 89
+ 7747 861
= 25528 25574
imp 25575 89
all 25576
imp 25577 89
+ 25574 1
= 25579 5
imp 25580 89
all 25581
imp 25582 89
imp 25583 25542
imp 25578 25584
+ 640 633
spec 25559 25586 25561
spec 25585 644 25587
+ 7745 633
+ 25589 1
= 25590 25564
imp 25591 89
all 25592
imp 25593 89
= 25511 25589
imp 25595 89
all 25596
imp 25597 89
+ 7747 635
= 25528 25599
imp 25600 89
all 25601
imp 25602 89
+ 25599 1
= 25604 5
imp 25605 89
all 25606
imp 25607 89
imp 25608 25542
imp 25603 25609
+ 640 371
spec 25559 25611 25561
spec 25610 25586 25612
= 25560 25611
= 25510 1
imp 25615 25542
spec 110 25560 3655
spec 25616 25611 25617
= 1 25589
addS 640 112
law 25620
refl 25611
law 25622
subst 25619 25611 25560 25621 25623
mp 25614 25618 25624
mp 25598 25613 25625
+ 7745 1
= 25627 7745
imp 25628 89
all 25629
imp 25630 89
+ 7747 1
= 25632 7747
imp 25633 89
all 25634
imp 25635 89
+ 7747 5
= 25604 25637
imp 25638 89
all 25639
imp 25640 89
imp 3826 25641
imp 25636 25642
+ 25545 1
= 25644 25545
imp 25645 89
all 25646
imp 25647 89
+ 25545 17
+ 25649 1
+ 25545 5
= 25650 25651
imp 25652 89
all 25653
imp 25654 89
imp 108 25655
imp 25648 25656
all 25657
+ 8896 1
= 25659 112
imp 25660 89
all 25661
imp 25662 89
+ 8896 17
+ 25664 1
= 25665 135
imp 25666 89
all 25667
imp 25668 89
imp 108 25669
imp 25663 25670
all 25671
all 25672
spec 144 640 3655
spec 25673 640 25674
spec 25658 371 25675
spec 25643 633 25676
spec 92 640 3655
mp 25631 25677 25678
mp 639 25679 3655
mp 25594 25626 25680
mp 25573 25588 25681
+ 1486 1
= 25683 25357
imp 25684 89
all 25685
imp 25686 89
= 25565 1486
imp 25688 89
all 25689
imp 25690 89
= 25579 14519
imp 25692 89
all 25693
imp 25694 89
= 14520 5
imp 25696 89
all 25697
imp 25698 89
imp 25699 25583
imp 25695 25700
+ 25545 1048
+ 25702 1
= 25703 17
imp 25704 89
all 25705
imp 25706 89
= 25703 5
imp 25708 89
all 25709
imp 25710 89
imp 108 25711
imp 25707 25712
all 25713
spec 125 25586 3655
spec 25714 643 25715
spec 25701 644 25716
* 635 168
+ 25718 1
= 25719 1486
imp 25720 89
all 25721
imp 25722 89
= 25565 25718
imp 25724 89
all 25725
imp 25726 89
* 861 371
= 25579 25728
imp 25729 89
all 25730
imp 25731 89
+ 25728 1
= 25733 5
imp 25734 89
all 25735
imp 25736 89
imp 25737 25583
imp 25732 25738
* 633 6
spec 25714 25740 25715
spec 25739 643 25741
= 25586 25740
= 25564 1
imp 25744 25583
spec 110 25586 3655
spec 25745 25740 25746
= 1 25718
mulS 633 5
law 25749
refl 25740
law 25751
subst 25748 25740 25586 25750 25752
mp 25743 25747 25753
mp 25727 25742 25754
= 25733 1083
imp 25756 89
all 25757
imp 25758 89
imp 15172 25759
imp 15342 25760
= 1207 1048
imp 25762 89
all 25763
imp 25764 89
= 14528 1049
imp 25766 89
all 25767
imp 25768 89
imp 108 25769
imp 25765 25770
all 25771
* 1013 17
+ 25773 1
= 25774 148
imp 25775 89
all 25776
imp 25777 89
imp 108 25778
imp 6364 25779
all 25780
all 25781
spec 157 633 3655
spec 25782 633 25783
spec 25772 6 25784
spec 25761 1 25785
mp 15338 25786 15375
mp 186 25787 3655
mp 25723 25755 25788
mp 25691 25717 25789
= 644 644
spec 25685 17 3655
mp 25791 25792 25449
intro 25793
mp 25687 25790 25794
mp 25569 25682 25795
mp 25525 25563 25796
= 644 641
= 25357 1
imp 25799 25538
spec 110 644 3655
spec 25800 641 25801
= 1 25344
refl 641
law 25804
subst 25803 641 267 3655 25805
subst 25799 267 641 25806 3655
mp 25798 25802 25807
mp 25521 25797 25808
mp 25515 25516 25809
intro 25810
mp 186 25811 21902
intro 25812
dne 25813
intro 25814
intro 25815
intro 25816
gen 25817
gen 25818
gen 25819
gen 25820
gen 25821
gen 25822
mp 654 25509 25823
intro 25824
imp 5192 89
spec 210 1 3655
spec 209 5 25827
mp 204 25828 22284
subst 5192 1 5 3655 5229
mp 104 5191 25830
mp 108 3655 25831
intro 25832
mp 25826 25829 25833
intro 25834
gen 25835
gen 25836
mp 632 25825 25837
intro 25838
+ 5 258
= 25840 127
spec 7515 258 3655
* 5 500
+ 17 25843
= 25844 1
spec 5427 258 5428
subst 25845 259 127 25310 25846
mp 25841 25842 25847
intro 25848
mp 7517 3655 25849
intro 25850
gen 25851
mp 262 25305 25852
intro 25853
dne 25854
intro 25855
gen 25856
gen 25857
gen 25858
gen 25859
mp 629 25839 25860
intro 25861
* 6 267
s 25863
* 25864 1
* 24601 17
s 25866
= 25865 25867
imp 25868 89
all 25869
imp 25870 89
imp 2654 25871
all 25872
imp 25873 89
all 25874
imp 204 440
imp 317 25876
all 25877
* 6 584
s 25879
* 25880 1
* 22721 17
s 25882
= 25881 25883
imp 25884 89
all 25885
imp 25886 89
imp 495 25887
all 25888
imp 25889 89
all 25890
imp 25891 89
imp 25878 25892
imp 432 25893
spec 514 17 3655
spec 25894 5 25895
mp 565 25896 3655
mp 572 25897 3655
+ 24606 112
= 5 25899
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
imp 25168 25904
imp 25905 89
imp 771 24283
imp 755 25907
all 25908
all 25909
imp 25910 89
imp 25906 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
s 25307
* 499 267
+ 25918 17
* 25917 25919
+ 267 25920
= 25921 534
imp 25922 89
all 25923
imp 25924 89
imp 25925 89
imp 532 25926
imp 25927 89
* 24632 112
s 25929
* 24631 591
+ 25931 127
* 25930 25932
+ 591 25933
= 25934 593
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 590 25939
imp 25940 89
imp 600 25941
imp 583 25942
all 25943
all 25944
imp 25945 89
imp 25928 25946
imp 25947 89
s 390
* 252 127
+ 25950 5
* 25949 25951
+ 127 25952
spec 25914 25953 3655
= 25 499
imp 25955 89
all 25956
imp 25957 89
imp 121 22944
spec 175 5 3655
spec 25959 252 25960
= 128 499
imp 25962 89
all 25963
imp 25964 89
imp 2252 121
imp 16253 25966
imp 108 707
imp 12413 25968
all 25969
spec 125 5 3655
spec 25970 112 25971
spec 25967 252 25972
mp 12408 25973 3655
+ 22622 1
= 25975 499
imp 25976 89
all 25977
imp 25978 89
= 128 22622
imp 25980 89
all 25981
imp 25982 89
* 51 267
= 2248 25984
imp 25985 89
all 25986
imp 25987 89
+ 25984 1
= 25989 5
imp 25990 89
all 25991
imp 25992 89
imp 25993 2252
imp 25988 25994
spec 5282 8861 5283
spec 25995 252 25996
= 112 8861
spec 5287 8861 5288
= 1 22622
spec 56 112 3655
refl 8861
law 26002
subst 26000 8861 112 26001 26003
mp 25998 25999 26004
mp 25983 25997 26005
= 25989 640
imp 26007 89
all 26008
imp 26009 89
imp 2252 26010
imp 18020 26011
= 304 635
imp 26013 89
all 26014
imp 26015 89
+ 5431 1
= 26017 1486
imp 26018 89
all 26019
imp 26020 89
imp 108 26021
imp 26016 26022
all 26023
= 26017 148
imp 26025 89
all 26026
imp 26027 89
imp 108 26028
imp 565 26029
all 26030
all 26031
spec 157 51 3655
spec 26032 168 26033
spec 26024 112 26034
spec 26012 112 26035
mp 18016 26036 6931
spec 92 112 3655
mp 17157 26037 26038
mp 25979 26006 26039
mp 25965 25974 26040
mp 25958 25961 26041
mp 532 3655 26042
* 1 25951
+ 26044 127
* 26045 253
+ 26046 5
= 25953 26047
spec 25923 26045 3655
s 542
* 26050 25919
+ 267 26051
* 1 25919
+ 26053 267
* 26054 500
+ 26055 17
= 26052 26056
s 25169
* 24600 584
+ 26059 5
* 26058 26060
+ 584 26061
* 1 26060
+ 26063 584
* 26064 24601
+ 26065 5
= 26062 26066
all 26067
s 25192
* 24631 17
+ 26070 5
* 26069 26071
+ 17 26072
* 1 26071
+ 26074 17
* 26075 24632
+ 26076 5
= 26073 26077
all 26078
all 26079
spec 527 252 3655
spec 26080 127 26081
spec 26068 5 26082
spec 26057 1 26083
mp 26048 26049 26084
intro 26085
mp 25925 26043 26086
intro 26087
mp 25928 3655 26088
= 25247 25933
imp 26090 89
all 26091
imp 26092 89
* 23836 1
= 26094 5
imp 26095 89
all 26096
imp 26097 89
= 12175 23873
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
imp 23872 26103
imp 26104 89
imp 26098 26105
imp 23880 26106
+ 26059 112
* 25867 26108
= 169 23882
imp 26110 89
all 26111
imp 26112 89
+ 23887 17
= 795 26114
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 26113 26119
imp 26120 89
* 23882 1
= 26122 5
imp 26123 89
all 26124
imp 26125 89
+ 795 5
= 26127 26114
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
imp 26113 26132
imp 26133 89
imp 26126 26134
imp 26121 26135
all 26136
= 169 24403
imp 26138 89
all 26139
imp 26140 89
+ 24408 17
= 1004 26142
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
imp 26141 26147
imp 26148 89
* 24403 1
= 26150 5
imp 26151 89
all 26152
imp 26153 89
+ 1004 5
= 26155 26142
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 26141 26160
imp 26161 89
imp 26154 26162
imp 26149 26163
all 26164
all 26165
= 1145 534
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
imp 532 26171
imp 26172 89
+ 1145 5
= 26174 534
imp 26175 89
all 26176
imp 26177 89
imp 26178 89
imp 532 26179
imp 26180 89
imp 546 26181
imp 26173 26182
all 26183
all 26184
all 26185
spec 560 584 3655
spec 26186 267 26187
spec 26166 5 26188
spec 26137 1 26189
spec 26107 26109 26190
mp 600 26191 3655
= 25247 25930
imp 26193 89
all 26194
imp 26195 89
* 861 591
s 26197
* 26198 127
s 26199
= 26094 26200
imp 26201 89
all 26202
imp 26203 89
* 26200 5
= 26094 26205
imp 26206 89
all 26207
imp 26208 89
imp 26204 26209
= 26122 17
imp 26211 89
all 26212
imp 26213 89
= 26122 69
imp 26215 89
all 26216
imp 26217 89
imp 26214 26218
all 26219
spec 337 25864 3655
spec 26220 25867 26221
spec 26210 26108 26222
* 6 591
s 26224
* 26225 1
= 26226 26200
imp 26227 89
all 26228
imp 26229 89
imp 2852 26230
spec 26231 5 3655
mp 583 26232 3655
mp 26196 26223 26233
mp 26093 26192 26234
intro 26235
intro 26236
gen 26237
gen 26238
mp 25945 26089 26239
intro 26240
mp 25948 25954 26241
intro 26242
mp 25916 3655 26243
intro 26244
gen 26245
mp 25875 25898 26246
intro 26247
dne 26248
intro 26249
intro 26250
intro 26251
gen 26252
gen 26253
gen 26254
gen 26255
mp 624 25862 26256
intro 26257
mp 532 3655 3655
intro 26259
intro 26260
mp 540 3655 26261
intro 26262
dne 26263
mp 532 3655 26264
mp 538 3655 3655
intro 26266
intro 26267
mp 540 3655 26268
intro 26269
dne 26270
= 7062 25899
imp 26272 89
all 26273
imp 26274 89
= 25169 17
imp 26276 89
all 26277
+ 24637 127
= 1577 26279
imp 26280 89
all 26281
imp 26282 89
* 8 24601
+ 26284 112
= 7062 26285
spec 26281 8 3655
* 18 24632
+ 26288 127
= 7129 26289
* 5 24601
+ 26291 112
subst 21102 584 26292 3655 21211
* 17 24632
+ 26294 127
+ 26295 1
= 26296 26289
* 24632 5
= 1 26298
refl 25169
law 26300
subst 26299 25169 17 3655 26301
subst 4682 17 25169 26302 5072
+ 26295 26298
= 26304 1
* 1 19340
+ 268 112
+ 19341 26307
+ 5 26308
+ 8715 26309
+ 26306 26310
+ 1 26311
= 1 26289
= 26289 1
+ 19341 268
+ 5 26315
+ 8715 26316
+ 26306 26317
+ 1 26318
+ 26319 112
+ 19360 3963
+ 17 26321
+ 2327 26322
+ 20507 26323
+ 5 26324
+ 26325 127
= 26326 1
+ 26318 112
+ 1 26328
+ 26324 127
+ 5 26330
= 26331 8
= 26330 1
+ 26317 112
+ 26306 26334
+ 26323 127
+ 20507 26336
+ 20507 1
= 26337 26338
= 26336 1
+ 26316 112
+ 8715 26341
+ 26322 127
+ 2327 26343
+ 2327 1
= 26344 26345
= 26343 1
+ 26315 112
+ 5 26348
+ 26321 127
+ 17 26350
= 26351 25
+ 26321 1
+ 3963 1
+ 19360 26354
= 26353 26355
+ 19491 5
+ 26357 1
+ 19491 8
= 26358 26359
all 26360
spec 23 19341 3655
spec 26361 268 26362
spec 26356 112 26363
refl 26349
law 26365
subst 26352 26348 26308 26364 26366
+ 26322 1
+ 17 26353
= 26368 26369
+ 112 8
= 159 26371
all 26372
spec 23 5 3655
spec 26373 26315 26374
spec 26370 112 26375
subst 26347 26349 26309 26367 26376
refl 26342
law 26378
subst 26346 26341 26309 26377 26379
+ 26323 1
+ 2327 26368
= 26381 26382
+ 8206 5
+ 26384 1
+ 8206 8
= 26385 26386
all 26387
spec 23 8715 3655
spec 26388 26316 26389
spec 26383 112 26390
subst 26340 26342 26310 26380 26391
refl 26335
law 26393
subst 26339 26334 26310 26392 26394
+ 26324 1
+ 20507 26381
= 26396 26397
+ 20513 5
+ 26399 1
+ 20513 8
= 26400 26401
all 26402
spec 23 26306 3655
spec 26403 26317 26404
spec 26398 112 26405
subst 26333 26335 26311 26395 26406
refl 26329
law 26408
subst 26332 26328 26311 26407 26409
+ 26325 1
+ 5 26396
= 26411 26412
spec 23 1 3655
spec 22 26318 26414
spec 26413 112 26415
subst 26327 26329 26312 26410 26416
= 26289 6109
= 26288 1
+ 19340 267
+ 51 26420
* 13 26421
+ 5 17
+ 19332 584
+ 51 26424
* 26423 26425
= 26426 1
+ 26306 8715
+ 1 26428
+ 26429 26316
+ 20507 2327
+ 5 26431
+ 26432 26322
= 26433 1
+ 26428 26316
+ 1 26435
+ 26431 26322
+ 5 26437
= 26438 8
+ 26431 1
+ 20507 26345
= 26440 26441
spec 26403 8715 26404
spec 26442 26316 26443
refl 26436
law 26445
subst 26439 26435 26318 26444 26446
+ 26432 1
+ 5 26440
= 26448 26449
spec 22 26428 26414
spec 26450 26316 26451
subst 26434 26436 26319 26447 26452
* 1 26421
* 5 26421
+ 26454 26455
* 5 26425
* 17 26425
+ 26457 26458
= 26459 1
+ 26429 26455
+ 26432 26458
= 26462 26448
= 26458 1
* 5 26420
+ 8285 26465
* 17 26424
+ 8287 26467
= 26468 1
+ 5 26465
+ 17 26467
= 26471 25
+ 19332 1
* 17 26473
+ 19360 70
= 26474 26475
spec 8301 19340 8302
spec 26476 267 26477
refl 26470
law 26479
subst 26472 26465 26315 26478 26480
+ 1 26467
= 26468 26482
refl 26466
law 26484
subst 26483 8285 5 8291 26485
subst 26469 26470 26316 26481 26486
spec 8297 26420 8303
subst 26464 26466 26316 26487 26488
refl 26461
law 26490
subst 26463 26455 26316 26489 26491
+ 1 26458
= 26459 26493
= 26457 1
* 1 26420
+ 52 26496
* 5 26424
+ 8285 26498
= 26499 1
+ 1 26496
+ 5 26498
= 26502 8
* 5 26473
+ 20507 59
= 26504 26505
spec 73 19340 8730
spec 26506 267 26507
refl 26501
law 26509
subst 26503 26496 26428 26508 26510
+ 1 26498
= 26499 26512
refl 26497
law 26514
subst 26513 52 1 8723 26515
subst 26500 26501 26429 26511 26516
spec 8729 26420 8731
subst 26495 26497 26429 26517 26518
refl 26456
law 26520
subst 26494 26454 26429 26519 26521
subst 26460 26461 26430 26492 26522
* 26423 1
+ 59 70
= 26524 26525
spec 80 1 3655
spec 79 5 26527
spec 26526 26421 26528
subst 26427 26456 26430 26523 26529
subst 26427 26430 26319 26453 26530
* 13 24601
* 26423 24632
= 26533 26524
= 24632 1
+ 26420 51
+ 26424 51
= 26537 1
+ 19340 4232
+ 19332 304
+ 51 26473
= 26540 26541
+ 19362 8
+ 19362 1
+ 5 26544
= 26543 26545
all 26546
spec 34 19340 3655
spec 26547 51 26548
spec 26542 267 26549
+ 19340 3209
+ 19332 3060
= 26552 26473
refl 26551
law 26554
subst 26553 3209 4232 4238 26555
+ 26424 1
+ 19332 1214
= 26557 26558
+ 19362 5
+ 26560 1
= 26561 26543
all 26562
spec 23 19340 3655
spec 26563 267 26564
spec 26559 51 26565
subst 26538 26551 26539 26556 26566
subst 26538 26539 26421 26550 26567
s 26420
= 1 26537
+ 26420 0
s 26571
+ 26424 0
s 26573
= 26574 193
add0 26420
law 26576
refl 26572
law 26578
subst 26575 26571 26420 26577 26579
addS 26420 0
law 26581
subst 26538 26572 26569 26580 26582
refl 26536
law 26584
subst 26570 26536 26569 26583 26585
= 24632 193
= 24631 1
* 6487 267
* 4232 584
= 26590 1
+ 267 19340
spec 4236 19340 4237
+ 25984 19340
+ 12195 19332
+ 1 19332
= 26595 26596
spec 56 267 3655
refl 26594
law 26599
subst 26597 25984 267 26598 26600
= 20462 20464
spec 5443 127 5444
spec 26602 267 26603
subst 26591 26594 26592 26601 26604
subst 26591 26592 26420 26593 26605
= 24631 3850
= 635 1
spec 6492 51 6493
= 1 3209
= 3209 1
= 4241 193
add0 127
law 26613
refl 6119
law 26615
subst 26612 2958 127 26614 26616
addS 127 0
law 26618
subst 26611 6119 633 26617 26619
refl 3046
law 26621
subst 26610 3046 633 26620 26622
subst 26608 3046 6487 26609 26623
refl 24600
law 26625
subst 26607 633 6487 26624 26626
subst 26588 26589 26420 26606 26627
refl 24601
law 26629
subst 26587 24600 26420 26628 26630
subst 26535 26569 26536 26586 26631
subst 26535 26536 26421 26568 26632
refl 26532
law 26634
subst 26534 24601 26421 26633 26635
= 26288 24637
spec 5427 1 5428
refl 26284
law 26639
subst 26637 8 13 26638 26640
subst 26419 26532 26422 26636 26641
subst 26419 26422 26319 26531 26642
refl 26285
law 26644
subst 26418 26284 26319 26643 26645
subst 26314 26320 26312 26417 26646
subst 26313 26285 26312 26647 26645
+ 26309 26429
+ 3963 127
+ 19360 26650
+ 17 26651
+ 26652 26432
= 26653 1
+ 8715 26308
+ 26306 26655
+ 1 26656
+ 5 26657
+ 2327 26651
+ 20507 26659
+ 5 26660
+ 17 26661
= 26662 1
+ 5 26656
+ 1 26664
+ 17 26660
+ 5 26666
= 26667 8
= 26666 1
+ 5 26655
+ 26306 26670
+ 17 26659
+ 20507 26672
= 26673 26338
+ 17 26345
+ 2327 25
= 26675 26676
+ 5 113
= 26371 26678
all 26679
spec 34 5 3655
spec 26680 8715 26681
spec 26677 26308 26682
refl 26671
law 26684
subst 26674 26670 26310 26683 26685
+ 17 26338
+ 20507 25
= 26687 26688
spec 26680 26306 26681
spec 26689 26655 26690
subst 26669 26671 26311 26686 26691
refl 26665
law 26693
subst 26668 26664 26311 26692 26694
spec 26680 1 26681
spec 32 26656 26696
subst 26663 26665 26312 26695 26697
+ 26308 26429
+ 5 26699
+ 26651 26432
+ 17 26701
= 26702 25
= 26701 1
+ 8715 26307
+ 26306 26705
+ 1 26706
+ 19341 26707
+ 2327 26650
+ 20507 26709
+ 5 26710
+ 19360 26711
= 26712 1
+ 19341 26706
+ 1 26714
+ 19360 26710
+ 5 26716
= 26717 8
= 26716 1
+ 19341 26705
+ 26306 26720
+ 19360 26709
+ 20507 26722
= 26723 26338
+ 19360 26345
+ 19360 1
+ 2327 26726
= 26725 26727
+ 19491 1
+ 5 26729
= 26359 26730
all 26731
spec 34 19341 3655
spec 26732 8715 26733
spec 26728 26307 26734
refl 26721
law 26736
subst 26724 26720 26655 26735 26737
+ 19360 26338
+ 20507 26726
= 26739 26740
spec 26732 26306 26733
spec 26741 26705 26742
subst 26719 26721 26656 26738 26743
refl 26715
law 26745
subst 26718 26714 26656 26744 26746
+ 19360 8
+ 5 26726
= 26748 26749
spec 26732 1 26733
spec 26750 26706 26751
subst 26713 26715 26657 26747 26752
+ 26307 26429
+ 19341 26754
+ 26650 26432
+ 19360 26756
= 26757 26726
= 26756 1
+ 8715 112
+ 26306 26760
+ 1 26761
+ 268 26762
+ 2327 127
+ 20507 26764
+ 5 26765
+ 3963 26766
= 26767 1
+ 268 26761
+ 1 26769
+ 3963 26765
+ 5 26771
= 26772 8
= 26771 1
+ 268 26760
+ 26306 26775
+ 3963 26764
+ 20507 26777
= 26778 26338
+ 3963 26345
+ 2327 26354
= 26780 26781
+ 11918 8
+ 5 18844
= 26783 26784
all 26785
spec 34 268 3655
spec 26786 8715 26787
spec 26782 112 26788
refl 26776
law 26790
subst 26779 26775 26705 26789 26791
+ 3963 26338
+ 20507 26354
= 26793 26794
spec 26786 26306 26787
spec 26795 26760 26796
subst 26774 26776 26706 26792 26797
refl 26770
law 26799
subst 26773 26769 26706 26798 26800
+ 3963 8
+ 5 26354
= 26802 26803
spec 26786 1 26787
spec 26804 26761 26805
subst 26768 26770 26707 26801 26806
+ 112 26429
+ 268 26808
+ 127 26432
+ 3963 26810
= 26811 26354
= 26810 1
+ 112 26428
+ 1 26814
+ 127 26431
+ 5 26816
= 26817 8
= 26816 1
+ 112 8715
+ 26306 26820
+ 127 2327
+ 20507 26822
= 26823 26338
spec 6110 8715 6111
refl 26821
law 26826
subst 26824 26820 26760 26825 26827
+ 127 26338
+ 20507 128
= 26829 26830
spec 7122 26306 7123
spec 26831 8715 26832
subst 26819 26821 26761 26828 26833
refl 26815
law 26835
subst 26818 26814 26761 26834 26836
+ 5 128
= 18871 26838
spec 7122 1 7123
spec 26839 26428 26840
subst 26813 26815 26762 26837 26841
refl 26809
law 26843
subst 26812 26808 26762 26842 26844
+ 26650 1
+ 3963 128
= 26846 26847
+ 11918 5
+ 26849 1
= 26850 26783
all 26851
spec 23 268 3655
spec 26852 112 26853
spec 26848 26429 26854
subst 26759 26809 26763 26845 26855
subst 26759 26763 26707 26807 26856
refl 26755
law 26858
subst 26758 26754 26707 26857 26859
+ 26651 1
+ 19360 26846
= 26861 26862
spec 26361 26307 26362
spec 26863 26429 26864
subst 26704 26755 26708 26860 26865
subst 26704 26708 26657 26753 26866
refl 26700
law 26868
subst 26703 26699 26657 26867 26869
+ 26652 1
+ 17 26861
= 26871 26872
spec 26373 26308 26374
spec 26873 26429 26874
subst 26654 26700 26658 26870 26875
subst 26654 26658 26312 26698 26876
+ 26309 25169
+ 26652 26298
= 26879 26871
= 26298 1
* 26421 1
* 26425 5
= 26883 1
* 26420 1
+ 55 26885
* 26424 5
+ 233 26887
= 26888 1
+ 1 26885
+ 5 26887
= 26891 8
= 26887 1
* 19340 1
+ 26894 8818
* 19332 5
+ 26896 8350
= 26897 1
+ 26306 8818
+ 20507 8350
= 26900 26338
refl 26899
law 26902
subst 26901 8818 8715 8822 26903
= 26897 20471
= 26896 1
* 127 8715
* 267 2327
= 26908 1
* 9850 267
* 268 1
* 5 8818
= 26911 26912
spec 85 127 8772
spec 26913 267 26914
* 8270 267
* 3836 584
= 26917 3850
= 8818 8715
spec 66 127 3655
spec 26919 1 26920
refl 26916
law 26922
subst 26918 8270 9850 26921 26923
= 1 26917
spec 20201 1 20202
spec 19816 267 26926
subst 26925 26916 26907 26927 26923
subst 26909 26916 26910 26924 26928
subst 26909 26910 26306 26915 26929
* 127 8818
* 267 8350
= 26932 8818
refl 26931
law 26934
subst 26933 8818 8715 8822 26935
spec 20673 1 20674
subst 26906 26931 26907 26936 26937
subst 26906 26907 26306 26930 26938
refl 26895
law 26940
subst 26905 26894 26306 26939 26941
subst 26898 26899 26428 26904 26942
* 26424 1
+ 20671 3849
= 26944 26945
* 26560 1
+ 20697 59
= 26947 26948
all 26949
spec 80 19340 3655
spec 26950 267 26951
spec 26946 1 26952
subst 26893 26895 26428 26943 26953
refl 26890
law 26955
subst 26892 26885 26428 26954 26956
+ 1 26887
= 26888 26958
refl 26886
law 26960
subst 26959 55 1 20473 26961
subst 26889 26890 26429 26957 26962
* 26425 1
+ 55 26944
= 26964 26965
spec 5443 26420 5444
spec 26966 1 26967
subst 26884 26886 26429 26963 26968
= 26298 64
subst 26970 24601 26421 26633 26301
subst 26881 26882 26429 26969 26971
refl 26878
law 26973
subst 26880 25169 26429 26972 26974
+ 1 26298
= 26304 26976
= 26295 1
= 26295 6109
= 26294 1
= 26294 70
refl 26291
law 26982
subst 26981 24601 26421 26633 26983
subst 26980 26455 26316 26489 26984
refl 26292
law 26986
subst 26979 26291 26316 26985 26987
subst 26978 26341 26309 26377 26988
+ 26292 25169
refl 26990
law 26991
subst 26977 26292 26309 26989 26992
subst 26305 26878 26649 26975 26993
subst 26305 26649 26312 26877 26994
subst 26305 26312 26285 26648 26995
subst 26297 25169 17 26303 26996
subst 26290 26292 584 26293 26997
mp 26286 26287 26998
intro 26999
mp 26283 3655 27000
intro 27001
gen 27002
mp 26278 3655 27003
intro 27004
dne 27005
mp 26275 3655 27006
intro 27007
gen 27008
mp 537 26271 27009
intro 27010
dne 27011
mp 551 26265 27012
intro 27013
intro 27014
intro 27015
gen 27016
gen 27017
gen 27018
gen 27019
gen 27020
mp 561 26258 27021
intro 27022
+ 13075 17
* 738 27024
+ 112 27025
= 27026 1
* 1 8216
* 112 112
* 17 27029
* 1 27030
+ 17 8216
+ 5 27032
+ 27031 27033
+ 27028 27034
+ 19329 27035
+ 64 27036
* 5 27024
+ 27038 112
* 27039 633
+ 27040 17
= 1 27041
= 27041 1
+ 27031 27032
+ 27028 27044
+ 19329 27045
+ 64 27046
+ 27047 5
* 5 10359
* 127 127
* 112 27050
* 5 27051
+ 112 10359
+ 27052 27053
+ 27049 27054
+ 19369 27055
+ 5432 27056
+ 27057 17
= 27058 1
+ 27046 5
+ 64 27060
+ 27056 17
+ 5432 27062
= 27063 20064
= 27062 1
+ 27045 5
+ 19329 27066
+ 27055 17
+ 19369 27068
= 27069 19398
= 27068 1
+ 27044 5
+ 27028 27072
+ 27054 17
+ 27049 27074
+ 27049 1
= 27075 27076
= 27074 1
+ 27032 5
+ 27031 27079
+ 27053 17
+ 27052 27081
+ 27052 1
= 27082 27083
= 27081 1
+ 5 8216
+ 17 27086
+ 112 25
+ 17 113
= 27088 27089
all 26839
spec 34 17 3655
spec 27091 5 27092
spec 27090 8216 27093
+ 17 20048
+ 10359 17
+ 112 27096
= 27097 113
+ 10359 1
+ 1 10359
= 27099 27100
spec 15 8216 3655
spec 27101 5 27102
refl 27095
law 27104
subst 27098 20048 27086 27103 27105
+ 27053 1
+ 112 27099
= 27107 27108
spec 18873 8216 18874
spec 27109 5 27110
subst 27085 27095 27087 27106 27111
subst 27085 27087 27033 27094 27112
refl 27080
law 27114
subst 27084 27079 27033 27113 27115
+ 27054 1
+ 27052 27107
= 27117 27118
* 267 267
* 127 27120
* 17 27121
+ 27122 5
+ 27123 1
+ 27122 8
= 27124 27125
all 27126
spec 23 27031 3655
spec 27127 27032 27128
spec 27119 5 27129
subst 27078 27080 27034 27116 27130
refl 27073
law 27132
subst 27077 27072 27034 27131 27133
+ 27055 1
+ 27049 27117
= 27135 27136
* 17 19340
+ 27138 5
+ 27139 1
+ 27138 8
= 27140 27141
all 27142
spec 23 27028 3655
spec 27143 27044 27144
spec 27137 5 27145
subst 27071 27073 27035 27134 27146
refl 27067
law 27148
subst 27070 27066 27035 27147 27149
+ 27056 1
+ 19369 27135
= 27151 27152
spec 19771 27045 19772
spec 27153 5 27154
subst 27065 27067 27036 27150 27155
refl 27061
law 27157
subst 27064 27060 27036 27156 27158
+ 27057 1
+ 5432 27151
= 27160 27161
spec 20923 27046 20924
spec 27162 5 27163
subst 27059 27061 27037 27159 27164
= 27041 42
= 27040 1
+ 27028 17
+ 64 27168
* 27169 6107
+ 27049 112
+ 5432 27171
* 27172 6487
= 27173 1
+ 64 19329
+ 27175 27045
+ 5432 19369
+ 27177 1
+ 5432 19398
= 27178 27179
spec 20923 19329 20924
spec 27180 27045 27181
* 64 6107
* 27168 6107
+ 27183 27184
* 5432 6487
* 27171 6487
+ 27186 27187
= 27188 1
+ 27175 27184
+ 27177 27187
= 27191 27178
= 27187 1
+ 27028 27031
+ 27194 27032
+ 27049 27052
+ 27196 1
+ 27049 27083
= 27197 27198
spec 27143 27031 27144
spec 27199 27032 27200
* 27028 6107
* 17 6107
+ 27202 27203
* 27049 6487
* 112 6487
+ 27205 27206
= 27207 1
+ 27194 27203
+ 27196 27206
= 27210 27197
= 27206 1
+ 8287 8216
* 112 51
+ 27214 10359
= 27215 27100
spec 53 17 3655
refl 27213
law 27218
subst 27216 8287 17 27217 27219
* 112 304
+ 27214 326
= 27221 27222
spec 8273 51 8274
spec 27223 112 27224
subst 27212 27213 27032 27220 27225
refl 27209
law 27227
subst 27211 27203 27032 27226 27228
+ 1 27206
= 27207 27230
= 27205 1
* 27028 51
* 27028 112
+ 27233 27234
* 27049 51
* 27049 127
+ 27236 27237
= 27238 1
+ 27028 27234
+ 27049 27237
= 27241 27076
= 27237 1
* 8216 112
* 1 27244
* 10359 127
* 5 27246
= 27247 59
* 112 8270
= 10362 27249
spec 8250 112 8251
spec 27250 112 27251
refl 27245
law 27253
subst 27248 27244 27030 27252 27254
* 27049 1
* 5 10362
= 27256 27257
spec 85 8216 8772
spec 27258 112 27259
subst 27243 27245 27031 27255 27260
refl 27240
law 27262
subst 27242 27234 27031 27261 27263
+ 1 27237
= 27238 27265
spec 53 27028 3655
refl 27235
law 27268
subst 27266 27233 27028 27267 27269
subst 27239 27240 27194 27264 27270
* 27049 304
+ 27236 27256
= 27272 27273
* 27138 8
* 27138 5
* 27138 1
+ 27276 27277
= 27275 27278
all 27279
spec 74 27028 3655
spec 27280 51 27281
spec 27274 112 27282
subst 27232 27235 27194 27271 27283
refl 27204
law 27285
subst 27231 27202 27194 27284 27286
subst 27208 27209 27195 27229 27287
* 27171 1
+ 27256 326
= 27289 27290
* 27139 1
+ 27277 59
= 27292 27293
all 27294
spec 80 27028 3655
spec 27295 17 27296
spec 27291 6107 27297
subst 27193 27204 27195 27288 27298
subst 27193 27195 27045 27201 27299
refl 27190
law 27301
subst 27192 27184 27045 27300 27302
+ 1 27187
= 27188 27304
= 27186 1
* 64 51
+ 27307 19995
* 5432 51
+ 27309 19998
= 27310 1
+ 64 19995
+ 5432 19998
= 27313 20064
refl 27312
law 27315
subst 27314 19995 19329 20040 27316
+ 1 19998
= 27310 27318
spec 53 64 3655
refl 27308
law 27321
subst 27319 27307 64 27320 27322
subst 27311 27312 27175 27317 27323
* 5432 304
+ 27309 20036
= 27325 27326
spec 20887 51 20888
spec 27327 112 27328
subst 27306 27308 27175 27324 27329
refl 27185
law 27331
subst 27305 27183 27175 27330 27332
subst 27189 27190 27176 27303 27333
* 27172 1
+ 20036 27289
= 27335 27336
spec 20052 27168 20053
spec 27337 6107 27338
subst 27174 27185 27176 27334 27339
subst 27174 27176 27047 27182 27340
* 27169 371
* 27172 633
= 27343 27335
refl 27342
law 27345
subst 27344 371 6107 6130 27346
= 27040 9663
= 27039 1
+ 64 27028
+ 27350 17
+ 5432 27049
+ 27352 1
+ 5432 27076
= 27353 27354
spec 20923 27028 20924
spec 27355 17 27356
= 27039 7129
= 27038 1
* 1 27086
* 5 25
+ 5432 59
= 27361 27362
spec 73 5 8730
spec 27363 8216 27364
= 27038 59
= 27024 1
= 27024 42
spec 9851 17 9852
refl 517
law 27370
subst 27368 421 8216 27369 27371
subst 27367 20048 27086 27103 27372
refl 520
law 27374
subst 27366 517 27086 27373 27375
subst 27359 27360 27350 27365 27376
refl 521
law 27378
subst 27358 520 27350 27377 27379
subst 27349 27351 27169 27357 27380
refl 522
law 27382
subst 27348 521 27169 27381 27383
subst 27167 27342 27170 27347 27384
subst 27167 27170 27047 27341 27385
refl 523
law 27387
subst 27166 522 27047 27386 27388
subst 27043 27048 27037 27165 27389
subst 27042 523 27037 27390 27388
+ 27031 27086
+ 27028 27392
+ 19329 27393
+ 64 27394
+ 17 27395
+ 17 10359
+ 27052 27397
+ 27049 27398
+ 19369 27399
+ 5432 27400
+ 112 27401
= 27402 1
+ 17 27394
+ 64 27404
+ 112 27400
+ 5432 27406
= 27407 20064
= 27406 1
+ 17 27393
+ 19329 27410
+ 112 27399
+ 19369 27412
= 27413 19398
= 27412 1
+ 17 27392
+ 27028 27416
+ 112 27398
+ 27049 27418
= 27419 27076
= 27418 1
+ 27031 27087
+ 112 27397
+ 27052 27423
= 27424 27083
refl 27422
law 27426
subst 27425 27087 27033 27094 27427
+ 112 27083
+ 27052 113
= 27429 27430
spec 27091 27031 27092
spec 27431 27086 27432
subst 27421 27422 27034 27428 27433
refl 27417
law 27435
subst 27420 27416 27034 27434 27436
+ 112 27076
+ 27049 113
= 27438 27439
spec 27091 27028 27092
spec 27440 27392 27441
subst 27415 27417 27035 27437 27442
refl 27411
law 27444
subst 27414 27410 27035 27443 27445
+ 112 19398
+ 19369 113
= 27447 27448
spec 27091 19329 27092
spec 27449 27393 27450
subst 27409 27411 27036 27446 27451
refl 27405
law 27453
subst 27408 27404 27036 27452 27454
+ 112 20064
+ 5432 113
= 27456 27457
spec 27091 64 27092
spec 27458 27394 27459
subst 27403 27405 27037 27455 27460
= 27026 113
= 27025 1
+ 1 2401
+ 51 27464
* 27465 27086
+ 5 19338
+ 51 27467
* 27468 27397
= 27469 1
+ 19329 27194
+ 64 27471
+ 27086 27472
+ 19369 27196
+ 5432 27474
+ 27397 27475
= 27476 1
+ 27031 8216
+ 27028 27478
+ 19329 27479
+ 64 27480
+ 5 27481
+ 27052 10359
+ 27049 27483
+ 19369 27484
+ 5432 27485
+ 17 27486
= 27487 1
+ 5 27480
+ 64 27489
+ 17 27485
+ 5432 27491
= 27492 20064
= 27491 1
+ 5 27479
+ 19329 27495
+ 17 27484
+ 19369 27497
= 27498 19398
= 27497 1
+ 5 27478
+ 27028 27501
+ 17 27483
+ 27049 27503
= 27504 27076
+ 17 27083
+ 27052 25
= 27506 27507
spec 26680 27031 26681
spec 27508 8216 27509
refl 27502
law 27511
subst 27505 27501 27392 27510 27512
+ 17 27076
+ 27049 25
= 27514 27515
spec 26680 27028 26681
spec 27516 27478 27517
subst 27500 27502 27393 27513 27518
refl 27496
law 27520
subst 27499 27495 27393 27519 27521
+ 17 19398
+ 19369 25
= 27523 27524
spec 26680 19329 26681
spec 27525 27479 27526
subst 27494 27496 27394 27522 27527
refl 27490
law 27529
subst 27493 27489 27394 27528 27530
+ 17 20064
+ 5432 25
= 27532 27533
spec 26680 64 26681
spec 27534 27480 27535
subst 27488 27490 27395 27531 27536
+ 8216 27472
+ 5 27538
+ 10359 27475
+ 17 27540
= 27541 25
= 27540 1
+ 8216 27471
+ 64 27544
+ 10359 27474
+ 5432 27546
= 27547 20064
= 27546 1
+ 8216 27194
+ 19329 27550
+ 10359 27196
+ 19369 27552
= 27553 19398
= 27552 1
+ 8216 27031
+ 27028 27556
+ 10359 27052
+ 27049 27558
= 27559 27076
spec 27101 27031 27102
refl 27557
law 27562
subst 27560 27556 27478 27561 27563
+ 10359 27076
+ 27049 27099
= 27565 27566
+ 19340 8
+ 19340 1
+ 5 27569
= 27568 27570
all 27571
spec 34 8216 3655
spec 27572 27028 27573
spec 27567 27031 27574
subst 27555 27557 27479 27564 27575
refl 27551
law 27577
subst 27554 27550 27479 27576 27578
+ 10359 19398
+ 19369 27099
= 27580 27581
spec 27572 19329 27573
spec 27582 27194 27583
subst 27549 27551 27480 27579 27584
refl 27545
law 27586
subst 27548 27544 27480 27585 27587
+ 10359 20064
+ 5432 27099
= 27589 27590
spec 27572 64 27573
spec 27591 27471 27592
subst 27543 27545 27481 27588 27593
refl 27539
law 27595
subst 27542 27538 27481 27594 27596
+ 27397 1
+ 17 27099
= 27598 27599
spec 26373 8216 26374
spec 27600 27472 27601
subst 27477 27539 27482 27597 27602
subst 27477 27482 27395 27537 27603
* 51 27086
* 27464 27086
+ 27605 27606
* 51 27397
* 27467 27397
+ 27608 27609
= 27610 1
+ 27086 27606
+ 27397 27609
= 27613 27598
= 27609 1
+ 19329 27031
+ 27350 27616
+ 19369 27052
+ 27352 27618
= 27619 1
+ 27028 27616
+ 64 27621
+ 27049 27618
+ 5432 27623
= 27624 20064
+ 27049 19398
+ 19369 27076
= 27626 27627
+ 27138 1
+ 5 27629
= 27141 27630
all 27631
spec 34 27028 3655
spec 27632 19329 27633
spec 27628 27031 27634
refl 27622
law 27636
subst 27625 27621 27471 27635 27637
spec 27355 27616 27356
subst 27620 27622 27472 27638 27639
* 2401 27086
+ 27360 27641
* 5 27397
* 19338 27397
+ 27643 27644
= 27645 1
+ 27350 27641
+ 27352 27644
= 27648 27353
= 27644 1
* 2401 5
* 2401 8216
+ 27651 27652
* 19338 17
* 19338 10359
+ 27654 27655
= 27656 1
+ 19329 27652
+ 19369 27655
= 27659 19398
= 27655 1
* 112 8216
* 1 27662
* 127 10359
* 5 27664
= 27665 59
= 27664 1
* 421 112
* 13075 127
= 27669 9850
refl 27668
law 27671
subst 27670 421 8216 27369 27672
= 1 27669
* 13075 1
* 127 326
= 27675 27676
spec 19817 17 19818
spec 27677 112 27678
subst 27674 27668 27662 27679 27672
subst 27667 27668 27244 27673 27680
subst 27667 27244 27030 27252 27681
refl 27663
law 27683
subst 27666 27662 27030 27682 27684
* 19338 1
* 5 8270
= 27686 27687
spec 85 112 8772
spec 27688 8216 27689
subst 27661 27663 27031 27685 27690
refl 27658
law 27692
subst 27660 27652 27031 27691 27693
+ 1 27655
= 27656 27695
= 27654 1
* 1 148
* 5 146
= 27699 59
refl 27698
law 27701
subst 27700 148 2464 9853 27702
spec 27688 5 27689
subst 27697 27698 19329 27703 27704
refl 27653
law 27706
subst 27696 27651 19329 27705 27707
subst 27657 27658 27616 27694 27708
* 19338 25
+ 27654 27686
= 27710 27711
* 8751 8
* 8751 5
+ 27714 8809
= 27713 27715
all 27716
spec 74 2401 3655
spec 27717 5 27718
spec 27712 8216 27719
subst 27650 27653 27616 27709 27720
refl 27647
law 27722
subst 27649 27641 27616 27721 27723
+ 1 27644
= 27645 27725
refl 27642
law 27727
subst 27726 27360 27350 27365 27728
subst 27646 27647 27617 27724 27729
* 27467 1
+ 59 27686
= 27731 27732
spec 79 2401 26527
spec 27733 27086 27734
subst 27615 27642 27617 27730 27735
subst 27615 27617 27472 27640 27736
refl 27612
law 27738
subst 27614 27606 27472 27737 27739
+ 1 27609
= 27610 27741
= 27608 1
+ 233 8326
* 51 10359
+ 5431 27745
= 27746 1
+ 5 8326
+ 17 27745
= 27749 25
spec 56 8216 3655
refl 27748
law 27752
subst 27750 8326 8216 27751 27753
+ 1 27745
= 27746 27755
refl 27744
law 27757
subst 27756 233 5 5436 27758
subst 27747 27748 27086 27754 27759
* 51 25
+ 5431 55
= 27761 27762
spec 19974 5 19975
spec 27763 8216 27764
subst 27743 27744 27086 27760 27765
refl 27607
law 27767
subst 27742 27605 27086 27766 27768
subst 27611 27612 27473 27740 27769
* 27468 1
+ 55 27731
= 27771 27772
spec 5443 27464 5444
spec 27773 27086 27774
subst 27470 27607 27473 27770 27775
subst 27470 27473 27395 27604 27776
* 27465 517
* 27468 27024
= 27779 27771
refl 27778
law 27781
subst 27780 517 27086 27373 27782
* 1 27024
= 27025 27784
= 738 1
+ 27464 51
+ 27467 51
= 27788 1
+ 51 2401
+ 1 27790
+ 5 304
= 27792 11312
spec 34 1 3655
spec 33 51 27794
spec 27793 2401 27795
+ 2401 51
+ 1 27797
+ 19338 51
+ 5 27799
= 27800 8
+ 19338 1
+ 1 19338
= 27802 27803
spec 15 2401 3655
spec 27804 51 27805
refl 27798
law 27807
subst 27801 27797 27790 27806 27808
+ 27467 1
+ 5 27802
= 27810 27811
spec 22 2401 26414
spec 27812 51 27813
subst 27789 27798 27791 27809 27814
subst 27789 27791 27465 27796 27815
s 27464
= 1 27788
+ 27464 0
s 27819
+ 27467 0
s 27821
= 27822 193
add0 27464
law 27824
refl 27820
law 27826
subst 27823 27819 27464 27825 27827
addS 27464 0
law 27829
subst 27789 27820 27817 27828 27830
refl 27787
law 27832
subst 27818 27787 27817 27831 27833
= 738 193
= 640 1
* 6107 1
* 6487 5
= 27838 1
+ 55 326
+ 233 8246
= 27841 1
+ 1 326
+ 5 8246
= 27844 8
spec 9851 1 9852
refl 27843
law 27847
subst 27845 326 2401 27846 27848
+ 1 8246
= 27841 27850
refl 27840
law 27852
subst 27851 55 1 20473 27853
subst 27842 27843 27464 27849 27854
spec 9865 1 9866
subst 27839 27840 27464 27855 27856
= 640 64
refl 376
law 27859
subst 27858 371 6107 6130 27860
subst 27836 27837 27464 27857 27861
refl 516
law 27863
subst 27835 376 27464 27862 27864
subst 27786 27817 27787 27834 27865
subst 27786 27787 27465 27816 27866
refl 518
law 27868
subst 27785 516 27465 27867 27869
subst 27463 27778 27466 27783 27870
subst 27463 27466 27395 27777 27871
refl 519
law 27873
subst 27462 518 27395 27872 27874
subst 27027 27396 27037 27461 27875
subst 27027 27037 523 27391 27876
gen 27877
gen 27878
gen 27879
gen 27880
mp 528 27023 27881
intro 27882
imp 495 25871
all 27884
imp 27885 89
all 27886
imp 27887 89
imp 204 27888
all 27889
spec 27889 1 3655
spec 92 1 3655
mp 92 27891 27892
intro 27893
imp 375 25871
all 27895
imp 27896 89
all 27897
imp 27898 89
imp 451 27899
imp 27889 27900
all 27901
imp 1340 506
all 27903
imp 27904 89
all 27905
imp 27906 89
imp 97 27907
ind 27889
* 6 112
s 27910
* 27911 1
* 253 0
s 27913
= 27912 27914
imp 27915 89
all 27916
imp 27917 89
imp 1340 27918
all 27919
spec 27905 0 3655
spec 181 1 3655
imp 97 186
imp 251 27923
all 22265
spec 125 193 3655
spec 27925 0 27926
spec 27924 1 27927
mp 1340 27928 3655
mp 97 27929 15936
mp 180 27922 27930
intro 27931
dne 27932
intro 27933
gen 27934
mp 27920 27921 27935
intro 27936
intro 27937
mp 27908 27909 27938
spec 25128 5 25129
mp 102 27940 25131
mp 451 27941 3655
mp 204 3655 27942
* 24632 17
s 27944
= 25881 27945
imp 27946 89
all 27947
imp 27948 89
imp 6930 27949
all 27950
imp 27951 89
all 27952
imp 27953 89
* 456 5
= 27955 26058
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
all 27960
* 586 5
= 27962 26069
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
all 27967
imp 27968 89
imp 2654 27969
imp 17157 27970
imp 24630 27971
imp 4315 27972
imp 24222 24676
imp 317 27974
all 27975
* 757 5
s 26094
= 27977 27978
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
imp 451 27985
imp 7517 27986
imp 27976 27987
imp 4319 27988
all 27989
= 59 762
imp 27991 89
all 27992
imp 27993 89
imp 436 27994
imp 317 27995
all 27996
* 790 5
* 23956 1
s 27999
= 27998 28000
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 451 28007
imp 447 28008
imp 27997 28009
imp 4330 28010
all 28011
all 28012
spec 472 112 3655
spec 28013 17 28014
spec 27990 17 28015
spec 27973 5 28016
mp 432 28017 3655
mp 443 28018 3655
spec 92 17 3655
mp 17101 28019 28020
mp 812 28021 3655
= 7 635
imp 28023 89
all 28024
imp 28025 89
* 26198 17
s 28027
= 26226 28028
imp 28029 89
all 28030
imp 28031 89
imp 28026 28032
all 28033
imp 28034 89
all 28035
imp 28036 89
* 24881 1
* 24912 17
s 28039
= 28038 28040
imp 28041 89
all 28042
imp 28043 89
imp 3480 28044
all 28045
imp 28046 89
all 28047
imp 28048 89
* 127 28028
+ 28050 17
* 26198 28051
s 28052
= 26226 28053
imp 28054 89
all 28055
imp 28056 89
imp 28026 28057
all 28058
* 17 26058
+ 28060 1
spec 28047 28061 3655
* 790 1
= 28063 5
imp 28064 89
all 28065
imp 28066 89
s 26298
* 25930 28068
* 112 28068
+ 28070 5
* 24632 28071
s 28072
= 1 28053
* 26198 1
s 28075
* 127 28076
+ 28077 1
* 26198 28078
s 28079
* 26200 28076
= 28080 28081
* 24912 1
s 28083
* 5 28084
+ 28085 1
* 24912 28086
s 28087
* 24912 5
s 28089
* 28090 28084
= 28088 28091
all 28092
spec 483 24632 3655
spec 28093 112 28094
spec 28082 5 28095
refl 28073
law 28097
subst 28074 28073 28069 28096 28098
imp 7763 89
* 26200 28028
= 26226 28101
imp 28102 89
all 28103
imp 28104 89
* 24912 267
s 28106
= 28063 28107
imp 28108 89
all 28109
imp 28110 89
* 28107 5
= 28063 28112
imp 28113 89
all 28114
imp 28115 89
imp 28111 28116
= 26150 17
imp 28118 89
all 28119
imp 28120 89
= 26150 69
imp 28122 89
all 28123
imp 28124 89
imp 28121 28125
all 28126
* 193 584
s 28128
spec 337 28129 3655
spec 28127 25930 28130
spec 28117 28068 28131
= 28038 28107
imp 28133 89
all 28134
imp 28135 89
imp 2852 28136
spec 28137 1 3655
spec 209 127 25827
spec 340 1 3655
spec 339 127 28140
mp 28026 28141 3655
mp 7470 28139 28142
mp 28100 28143 3655
mp 2246 28138 28144
mp 26230 28132 28145
mp 28105 3655 28146
intro 28147
* 24912 112
s 28149
* 28107 28150
= 28038 28151
imp 28152 89
all 28153
imp 28154 89
subst 5192 1 127 3655 5229
* 861 762
s 28157
* 28158 1
= 28159 5
imp 28160 89
all 28161
imp 28162 89
* 28068 25930
= 1 28101
* 26200 1
* 1 26200
= 28166 28167
spec 66 25930 3655
spec 28168 28068 28169
refl 28069
law 28171
subst 28165 28069 28164 28170 28172
* 23926 1
= 28174 28028
imp 28175 89
all 28176
imp 28177 89
= 28159 28150
imp 28179 89
all 28180
imp 28181 89
* 28150 5
= 28159 28183
imp 28184 89
all 28185
imp 28186 89
imp 28182 28187
* 1048 795
s 28189
* 28190 1
= 28191 17
imp 28192 89
all 28193
imp 28194 89
= 28191 69
imp 28196 89
all 28197
imp 28198 89
imp 28195 28199
all 28200
spec 337 23897 3655
spec 28201 28068 28202
spec 28188 25930 28203
* 23897 17
= 28205 28068
spec 28176 17 3655
mp 28206 28207 3655
intro 28208
mp 28178 28204 28209
subst 28163 28164 28069 28173 28210
subst 28155 127 1 28156 28211
mp 28105 3655 28212
intro 28213
mp 28100 28148 28214
intro 28215
dne 28216
subst 28067 28069 28073 28099 28217
intro 28218
gen 28219
mp 28059 28062 28220
intro 28221
mp 28049 3655 28222
intro 28223
gen 28224
mp 27958 3655 28225
intro 28226
dne 28227
mp 28037 3655 28228
intro 28229
gen 28230
mp 27961 28022 28231
intro 28232
dne 28233
mp 27954 3655 28234
intro 28235
gen 28236
mp 27887 27943 28237
intro 28238
dne 28239
intro 28240
intro 28241
gen 28242
mp 27902 27939 28243
mp 27890 27894 28244
intro 28245
intro 28246
gen 28247
gen 28248
mp 515 27883 28249
intro 28250
* 17 14324
+ 28252 5
* 112 28253
s 28254
= 28255 1
* 17 17
* 5 28257
* 1 28258
+ 5409 5432
+ 28259 28260
+ 51 28261
s 421
* 28263 14324
= 1 28264
= 28264 1
+ 51 5432
+ 51 5409
* 28267 28268
+ 51 8216
* 28270 14358
= 28271 1
+ 28259 5432
+ 28268 28273
* 5 27030
+ 28275 8216
+ 14358 28276
= 28277 1
+ 5409 28273
+ 51 28279
+ 2464 28276
+ 51 28281
= 28282 304
+ 28275 1
+ 2464 28284
+ 28275 8765
= 28285 28286
+ 14362 8
+ 5 14363
= 28288 28289
all 28290
spec 34 5409 3655
spec 28291 28259 28292
spec 28287 5432 28293
refl 28280
law 28295
subst 28283 28279 28261 28294 28296
+ 14358 1
+ 51 8765
= 28298 28299
spec 11314 5409 11315
spec 28300 28273 28301
subst 28278 28280 28262 28297 28302
* 51 28268
* 5432 28268
+ 28304 28305
* 51 14358
* 8216 14358
+ 28307 28308
= 28309 1
+ 28268 28305
+ 14358 28308
= 28312 28298
= 28308 1
+ 5432 28259
+ 1 8216
= 8218 28316
spec 15 5432 3655
spec 28317 28259 28318
* 5432 5409
+ 27309 28320
* 8216 51
* 8216 2464
+ 28322 28323
= 28324 1
+ 5432 28320
+ 8216 28323
= 28327 8218
= 28323 1
* 1 28257
* 5 28330
* 5 27029
* 17 28332
= 28333 1
* 64 28257
spec 20038 28257 20039
* 59 28257
* 69 27029
* 1 27029
= 28338 28339
refl 28337
law 28341
subst 28340 59 64 20074 28342
= 1 28338
spec 84 28257 20079
subst 28344 28337 28331 28345 28342
subst 28334 28337 28335 28343 28346
subst 28334 28335 28259 28336 28347
* 17 5409
* 5 28349
* 112 2464
* 17 28351
= 28352 70
= 28351 1
* 5409 17
spec 8771 17 8773
* 70 17
* 148 112
= 28358 2401
refl 28357
law 28360
subst 28359 70 5409 8778 28361
= 1 28358
spec 8227 17 8783
subst 28363 28357 28349 28364 28361
subst 28354 28357 28355 28362 28365
subst 28354 28355 28330 28356 28366
refl 28350
law 28368
subst 28353 28349 28330 28367 28369
spec 8224 5409 8230
subst 28329 28350 28331 28370 28371
subst 28329 28331 28259 28348 28372
refl 28326
law 28374
subst 28328 28320 28259 28373 28375
+ 1 28323
= 28324 28377
spec 53 5432 3655
refl 28321
law 28380
subst 28378 27309 5432 28379 28381
subst 28325 28326 28315 28376 28382
* 8216 304
+ 28322 8222
= 28384 28385
* 10359 8
* 10359 5
+ 28388 10362
= 28387 28389
all 28390
spec 74 5432 3655
spec 28391 51 28392
spec 28386 5409 28393
subst 28314 28321 28315 28383 28394
subst 28314 28315 28273 28319 28395
refl 28311
law 28397
subst 28313 28305 28273 28396 28398
+ 1 28308
= 28309 28400
= 28307 1
* 51 5409
+ 13668 28403
* 51 2464
+ 13668 28405
= 28406 1
+ 51 28403
+ 51 28405
= 28409 304
spec 56 5409 3655
refl 28408
law 28412
subst 28410 28403 5409 28411 28413
+ 1 28405
= 28406 28415
refl 28404
law 28417
subst 28416 13668 51 13669 28418
subst 28407 28408 28268 28414 28419
* 51 304
+ 13668 55
= 28421 28422
spec 19974 51 19975
spec 28423 5409 28424
subst 28402 28404 28268 28420 28425
refl 28306
law 28427
subst 28401 28304 28268 28426 28428
subst 28310 28311 28274 28399 28429
* 28270 1
+ 55 8222
= 28431 28432
spec 5443 5432 5444
spec 28433 28268 28434
subst 28272 28306 28274 28430 28435
subst 28272 28274 28262 28303 28436
* 28267 474
* 28270 14324
= 28439 28431
= 14324 1
+ 5409 51
= 8765 9517
spec 15 5409 3655
spec 28443 51 28444
s 5409
= 1 14361
= 14361 1
+ 5409 0
s 28449
= 14379 193
add0 5409
law 28452
refl 28450
law 28454
subst 28451 28449 5409 28453 28455
addS 5409 0
law 28457
subst 28448 28450 28446 28456 28458
refl 28442
law 28460
subst 28447 28442 28446 28459 28461
= 14324 193
refl 474
law 28464
subst 28463 70 5409 8778 28465
subst 28441 28446 28442 28462 28466
subst 28441 28442 28268 28445 28467
refl 28438
law 28469
subst 28440 474 28268 28468 28470
* 1 14324
= 28264 28472
= 28263 1
+ 5432 51
spec 28317 51 28318
s 5432
+ 8216 51
= 1 28478
= 28478 1
+ 5432 0
s 28481
+ 8216 0
s 28483
= 28484 193
add0 5432
law 28486
refl 28482
law 28488
subst 28485 28481 5432 28487 28489
addS 5432 0
law 28491
subst 28480 28482 28477 28490 28492
refl 28475
law 28494
subst 28479 28475 28477 28493 28495
= 28263 193
refl 479
law 28498
subst 28497 69 5432 8238 28499
subst 28474 28477 28475 28496 28500
subst 28474 28475 28267 28476 28501
refl 480
law 28503
subst 28473 479 28267 28502 28504
subst 28266 28438 28269 28471 28505
subst 28266 28269 28262 28437 28506
subst 28265 480 28262 28507 28504
+ 28261 51
+ 2464 8216
+ 28275 28510
+ 28511 51
= 28512 1
+ 51 28260
+ 28259 28514
+ 28275 304
+ 51 28284
= 28516 28517
* 17 27051
+ 28519 8
+ 28519 1
+ 5 28521
= 28520 28522
all 28523
spec 34 28259 3655
spec 28524 51 28525
spec 28518 28260 28526
+ 28260 51
+ 28259 28528
+ 28510 51
+ 28275 28530
= 28531 28284
= 28530 1
+ 5409 28267
+ 2464 304
= 28535 28299
spec 28291 51 28292
spec 28536 5432 28537
+ 5409 28475
+ 2464 28478
= 28540 8765
refl 28539
law 28542
subst 28541 28475 28267 28476 28543
+ 28510 1
+ 2464 8218
= 28545 28546
+ 14362 5
+ 28548 1
= 28549 28288
all 28550
spec 23 5409 3655
spec 28551 5432 28552
spec 28547 51 28553
subst 28533 28539 28534 28544 28554
subst 28533 28534 28514 28538 28555
refl 28529
law 28557
subst 28532 28528 28514 28556 28558
+ 28511 1
+ 28275 28545
= 28560 28561
+ 28519 5
+ 28563 1
= 28564 28520
all 28565
spec 23 28259 3655
spec 28566 28260 28567
spec 28562 51 28568
subst 28513 28529 28515 28559 28569
subst 28513 28515 28262 28527 28570
s 28261
= 1 28512
+ 28261 0
s 28574
+ 28511 0
s 28576
= 28577 193
add0 28261
law 28579
refl 28575
law 28581
subst 28578 28574 28261 28580 28582
addS 28261 0
law 28584
subst 28513 28575 28572 28583 28585
refl 28509
law 28587
subst 28573 28509 28572 28586 28588
= 28255 193
= 28254 1
* 1 5432
+ 28592 5
+ 1 28593
* 17 28594
* 5 8216
+ 28596 17
+ 5 28597
* 112 28598
= 28599 1
* 17 28593
+ 70 28601
* 112 28597
+ 148 28603
= 28604 1
+ 5409 28601
+ 2464 28603
= 28607 8765
= 28603 1
* 17 28592
+ 28610 69
* 112 28596
+ 28612 421
= 28613 1
+ 28259 69
+ 28275 421
= 28616 28284
refl 28615
law 28618
subst 28617 69 5432 8238 28619
+ 1 421
= 28613 28621
= 28612 1
* 17 5432
* 1 28624
* 5 27662
= 28626 59
= 27662 1
* 5432 17
spec 8224 17 8230
* 69 17
= 27668 2401
refl 28631
law 28633
subst 28632 69 5432 8238 28634
= 1 27668
spec 8245 17 8252
subst 28636 28631 28624 28637 28634
subst 28628 28631 28629 28635 28638
subst 28628 28629 28258 28630 28639
refl 28625
law 28641
subst 28627 28624 28258 28640 28642
* 5409 5432
spec 8771 5432 8773
* 70 5432
* 148 8216
= 28647 27028
refl 28646
law 28649
subst 28648 70 5409 8778 28650
= 1 28647
spec 8227 5432 8783
subst 28652 28646 28610 28653 28650
subst 28623 28646 28644 28651 28654
subst 28623 28644 28625 28645 28655
subst 28623 28625 28259 28643 28656
refl 28611
law 28658
subst 28622 28610 28259 28657 28659
subst 28614 28615 28273 28620 28660
+ 28596 1
* 112 28662
+ 28612 326
= 28663 28664
spec 8273 28592 8274
spec 28665 5 28666
subst 28609 28611 28273 28661 28667
refl 28606
law 28669
subst 28608 28601 28273 28668 28670
+ 1 28603
= 28604 28672
refl 28602
law 28674
subst 28673 70 5409 8778 28675
subst 28605 28606 28279 28671 28676
spec 8300 28593 8797
subst 28600 28602 28279 28677 28678
subst 28600 28279 28261 28294 28679
= 28254 326
= 28253 1
+ 28593 1
+ 28597 5
= 28684 1
+ 28592 13
+ 28596 8
+ 5 28662
= 28687 28688
* 17 10359
+ 28690 8
+ 28690 1
+ 5 28692
= 28691 28693
all 28694
spec 34 28592 3655
spec 28695 1 28696
spec 28689 5 28697
+ 28592 8
+ 28596 18
= 28700 28662
refl 28699
law 28702
subst 28701 8 13 26638 28703
+ 28597 1
+ 28596 25
= 28705 28706
+ 28690 5
+ 28708 1
= 28709 28691
all 28710
spec 23 28592 3655
spec 28711 5 28712
spec 28707 1 28713
subst 28685 28699 28686 28704 28714
subst 28685 28686 28594 28698 28715
= 28253 13
= 28252 1
* 5 28268
* 17 14358
= 28720 1
+ 5 28592
spec 5427 28592 5428
* 5 5409
+ 8285 28724
* 17 2464
+ 8287 28726
= 28727 1
+ 5 28724
+ 17 28726
= 28730 25
= 28726 1
* 64 17
spec 20038 17 20039
* 59 17
* 69 112
= 28736 2401
refl 28735
law 28738
subst 28737 59 64 20074 28739
= 1 28736
spec 84 17 20079
subst 28741 28735 28724 28742 28739
subst 28732 28735 28733 28740 28743
subst 28732 28733 28592 28734 28744
refl 28729
law 28746
subst 28731 28724 28592 28745 28747
+ 1 28726
= 28727 28749
refl 28725
law 28751
subst 28750 8285 5 8291 28752
subst 28728 28729 28722 28748 28753
spec 8297 5409 8303
subst 28721 28725 28722 28754 28755
subst 28721 28722 28593 28723 28756
= 28252 70
refl 475
law 28759
subst 28758 474 28268 28468 28760
subst 28718 28719 28593 28757 28761
refl 476
law 28763
subst 28717 475 28593 28762 28764
subst 28682 28683 28594 28716 28765
refl 477
law 28767
subst 28681 476 28594 28766 28768
subst 28591 28595 28261 28680 28769
refl 478
law 28771
subst 28590 477 28261 28770 28772
subst 28256 28572 28509 28589 28773
subst 28256 28509 28262 28571 28774
subst 28256 28262 480 28508 28775
gen 28776
gen 28777
gen 28778
mp 484 28251 28779
intro 28780
* 22721 5
* 23897 1
s 28783
= 28782 28784
imp 28785 89
all 28786
imp 28787 89
imp 28788 89
all 28789
imp 28790 89
= 58 267
imp 28792 89
all 28793
spec 24629 193 3655
spec 308 1 3655
mp 308 28795 28796
imp 707 186
imp 13493 28798
spec 27925 17 27926
spec 28799 112 28800
+ 193 5
= 28802 17
spec 493 5 3655
+ 6 17
= 28805 1
+ 51 13
+ 168 5
= 1 28808
= 28808 1
+ 7108 5
= 28811 1
+ 51 18
= 28813 304
refl 11312
law 28815
subst 28814 8 13 26638 28816
+ 7108 1
+ 51 25
= 28818 28819
spec 11314 5 11315
spec 28820 1 28821
subst 28812 11312 28807 28817 28822
= 28808 13
= 168 1
spec 5427 51 5428
= 1 3163
= 3163 1
= 7136 193
refl 5464
law 28830
subst 28829 5463 5 17669 28831
addS 5 0
law 28833
subst 28828 5464 6 28832 28834
refl 5410
law 28836
subst 28827 5410 6 28835 28837
subst 28825 5410 5423 28826 28838
refl 7
law 28840
subst 28824 6 5423 28839 28841
subst 28810 11311 28807 28823 28842
subst 28809 7 28807 28843 28841
+ 304 5
spec 11314 1 11315
spec 11313 5 28846
= 28805 42
refl 28802
law 28849
subst 28848 193 304 5477 28850
subst 28806 28845 28807 28847 28851
subst 28806 28807 7 28844 28852
subst 28806 7 17 3655 28853
mp 28803 28804 28854
intro 28855
mp 495 28801 28856
mp 1880 28857 3655
mp 2654 28797 28858
* 24767 5
s 28174
= 28860 28861
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
all 28866
imp 28867 89
* 22721 1
* 22720 22720
* 22720 28870
s 28871
= 28869 28872
imp 28873 89
all 28874
= 304 22720
imp 28876 89
all 28877
imp 28878 89
spec 419 452 3655
spec 18026 267 18027
mp 18016 28881 6931
mp 4319 28882 3655
mp 28879 28880 28883
* 635 762
s 28885
* 28886 5
s 28159
= 28887 28888
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
* 633 24766
* 9504 28896
+ 28897 5
* 24767 28898
= 28899 28861
imp 28900 89
all 28901
imp 28902 89
* 371 22720
* 3037 28904
+ 28905 1
spec 28893 28906 3655
* 22721 28906
* 23897 28905
s 28909
= 28908 28910
spec 28901 28905 3655
= 28899 1
* 22721 28905
+ 28914 28869
* 24767 28897
+ 28916 28860
= 28917 1
+ 28914 28872
* 24766 24766
* 24766 28920
s 28921
+ 28916 28922
= 28923 1
* 585 28905
s 28925
+ 28914 28926
* 23835 28897
s 28928
+ 28916 28929
= 28930 1
+ 22721 585
* 28932 28905
s 28933
+ 24767 23835
* 28935 28897
s 28936
* 1 28897
s 28938
= 28937 28939
= 1 23926
= 23926 1
+ 371 168
* 28943 584
s 28944
+ 633 371
* 28946 591
s 28947
= 28948 1
+ 22720 585
s 28950
= 1 28935
+ 24767 1
+ 24766 1
s 28954
= 28953 28955
spec 11 22720 3655
spec 28956 585 28957
refl 28932
law 28959
subst 28952 28932 28951 28958 28960
= 28948 193
* 28946 1
+ 643 376
= 28963 28964
+ 635 5
* 28966 1
+ 18153 59
= 28967 28968
all 28969
spec 80 371 3655
spec 28970 168 28971
spec 28965 584 28972
refl 28945
law 28974
subst 28962 28944 28950 28973 28975
subst 28949 28951 28932 28961 28976
s 8234
= 23926 28978
s 1565
= 1 28946
addS 371 17
law 28982
refl 28943
law 28984
subst 28981 28943 28980 28983 28985
= 635 193
+ 633 112
= 1 28988
refl 1565
law 28990
subst 28989 1565 127 3655 28991
refl 633
law 28993
subst 28987 127 1565 28992 28994
subst 26608 28980 28943 28986 28995
refl 23897
law 28997
subst 28979 633 28943 28996 28998
subst 28942 28945 28932 28977 28999
subst 28941 23897 28932 29000 28998
refl 28934
law 29002
subst 28940 28932 23897 29001 29003
+ 28914 28925
s 29005
+ 28916 28928
s 29007
= 29008 193
= 1 28936
* 28935 1
* 24767 1
* 23835 1
+ 29012 29013
= 29011 29014
+ 28886 5
* 29016 1
* 28886 1
+ 29018 59
= 29017 29019
all 29020
spec 80 22721 3655
spec 29021 585 29022
spec 29015 28905 29023
refl 28933
law 29025
subst 29010 28933 29005 29024 29026
refl 29006
law 29028
subst 29009 29005 28933 29027 29029
addS 28914 28925
law 29031
subst 28931 29006 28934 29030 29032
subst 28931 28934 28910 29004 29033
+ 28916 193
= 28923 29035
= 1 28928
= 28928 1
* 168 3037
* 584 28904
* 29039 29040
* 591 28896
* 1 29042
= 29043 28921
* 371 9504
= 1 29045
= 29045 1
* 371 909
* 633 22485
= 29049 643
refl 29048
law 29051
subst 29050 909 584 3655 29052
+ 28596 2464
+ 5432 29054
+ 5 29055
= 1 29049
= 29049 1
+ 5 5432
* 6107 29059
* 6487 27032
= 29061 1
+ 29059 29054
+ 27032 1
+ 17 8218
= 29064 29065
spec 26373 5432 26374
spec 29066 29054 29067
* 51 29059
* 112 29059
+ 29069 29070
* 51 27032
* 127 27032
+ 29072 29073
= 29074 1
+ 29059 29070
+ 27032 29073
= 29077 29064
= 29073 1
+ 2464 28596
spec 14365 28596 14366
* 112 5432
+ 148 29082
* 127 8216
+ 146 29084
= 29085 1
+ 2464 29082
+ 14362 29084
= 29088 14363
= 29084 1
* 5 421
* 17 13075
= 29092 70
refl 29091
law 29094
subst 29093 421 8216 27369 29095
* 2464 17
* 14362 1
* 17 8270
= 29098 29099
spec 8228 112 8229
spec 29100 17 29101
* 148 17
* 146 112
= 29104 2401
refl 29103
law 29106
subst 29105 148 2464 9853 29107
= 1 29104
* 146 1
* 127 70
= 29110 29111
spec 19817 5 19818
spec 29112 17 29113
subst 29109 29103 29082 29114 29107
subst 29090 29103 29097 29108 29115
subst 29090 29097 29091 29102 29116
subst 29090 29091 28596 29096 29117
refl 29087
law 29119
subst 29089 29082 28596 29118 29120
+ 1 29084
= 29085 29122
refl 29083
law 29124
subst 29123 148 2464 9853 29125
subst 29086 29087 29080 29121 29126
* 127 25
+ 146 8270
= 29128 29129
* 267 8
+ 3836 8818
= 29131 29132
all 29133
spec 74 112 3655
spec 29134 5 29135
spec 29130 5432 29136
subst 29079 29083 29080 29127 29137
subst 29079 29080 29054 29081 29138
refl 29076
law 29140
subst 29078 29070 29054 29139 29141
+ 1 29073
= 29074 29143
= 29072 1
+ 233 8323
+ 5431 8326
= 29147 1
+ 5 8323
+ 17 8326
= 29150 25
refl 29149
law 29152
subst 29151 8323 5432 8380 29153
+ 1 8326
= 29147 29155
refl 29146
law 29157
subst 29156 233 5 5436 29158
subst 29148 29149 29059 29154 29159
spec 27763 5432 27764
subst 29145 29146 29059 29160 29161
refl 29071
law 29163
subst 29144 29069 29059 29162 29164
subst 29075 29076 29063 29142 29165
spec 9865 29059 9866
subst 29062 29071 29063 29166 29167
subst 29062 29063 29056 29068 29168
* 6107 909
* 6487 22485
= 29171 9863
= 22485 1
* 7108 5
* 6107 17
= 29175 1
+ 233 69
+ 5431 421
= 29178 1
+ 5 69
+ 17 421
= 29181 25
refl 29180
law 29183
subst 29182 69 5432 8238 29184
= 29178 28621
refl 29177
law 29187
subst 29186 233 5 5436 29188
subst 29179 29180 29059 29185 29189
= 27837 27840
spec 5443 17 5444
spec 29191 5 29192
subst 29176 29177 29059 29190 29193
= 22485 5409
refl 909
law 29196
subst 29195 168 7108 7149 29197
subst 29173 29174 29059 29194 29198
refl 29170
law 29200
subst 29172 909 29059 29199 29201
* 1 22485
= 29049 29203
subst 29204 371 6107 6130 29052
subst 29058 29170 29060 29202 29205
subst 29058 29060 29056 29169 29206
subst 29057 29048 29056 29207 29052
* 7108 9839
+ 17 14362
* 6107 29210
= 29211 1
+ 5432 28596
+ 9839 29213
+ 8216 28690
+ 29210 29215
= 29216 1
+ 2464 29213
+ 5 29218
+ 14362 29215
+ 17 29220
= 29221 25
= 29220 1
+ 5432 29080
+ 14362 28690
+ 8216 29225
= 29226 8218
refl 29224
law 29228
subst 29227 29080 29054 29081 29229
+ 14362 8218
+ 8216 14363
= 29231 29232
+ 869 8
+ 869 1
+ 5 29235
= 29234 29236
all 29237
spec 34 2464 3655
spec 29238 5432 29239
spec 29233 28596 29240
subst 29223 29224 29055 29230 29241
refl 29219
law 29243
subst 29222 29218 29055 29242 29244
+ 29210 1
+ 17 14363
= 29246 29247
spec 26373 2464 26374
spec 29248 29213 29249
subst 29217 29219 29056 29245 29250
* 51 9839
* 17 9839
+ 29252 29253
* 51 29210
* 112 29210
+ 29255 29256
= 29257 1
+ 9839 29253
+ 29210 29256
= 29260 29246
= 29256 1
+ 69 28726
* 112 14362
+ 421 29264
= 29265 1
+ 5432 28726
+ 8216 29264
= 29268 8218
= 29264 1
* 5432 112
spec 8224 112 8230
* 421 127
= 29273 9850
refl 28736
law 29275
subst 29274 69 5432 8238 29276
= 1 29273
spec 8245 112 8252
subst 29278 28736 28726 29279 29276
subst 29270 28736 29271 29277 29280
subst 29270 29271 28596 29272 29281
refl 29267
law 29283
subst 29269 28726 28596 29282 29284
+ 1 29264
= 29265 29286
refl 29263
law 29288
subst 29287 69 5432 8238 29289
subst 29266 29267 29213 29285 29290
spec 8268 2464 8275
subst 29262 29263 29213 29291 29292
refl 29259
law 29294
subst 29261 29253 29213 29293 29295
+ 1 29256
= 29257 29297
= 29255 1
+ 233 28405
* 51 14362
+ 5431 29301
= 29302 1
+ 5 28405
+ 17 29301
= 29305 25
spec 56 2464 3655
refl 29304
law 29308
subst 29306 28405 2464 29307 29309
+ 1 29301
= 29302 29311
refl 29300
law 29313
subst 29312 233 5 5436 29314
subst 29303 29304 9839 29310 29315
spec 27763 2464 27764
subst 29299 29300 9839 29316 29317
refl 29254
law 29319
subst 29298 29252 9839 29318 29320
subst 29258 29259 29214 29296 29321
spec 29191 9839 29192
subst 29212 29254 29214 29322 29323
subst 29212 29214 29056 29251 29324
* 7108 3037
* 6107 9504
= 29327 27837
refl 29326
law 29329
subst 29328 3037 9839 9873 29330
* 1 9504
= 29045 29332
refl 29039
law 29334
subst 29333 168 7108 7149 29335
subst 29047 29326 29209 29331 29336
subst 29047 29209 29056 29325 29337
subst 29047 29056 29048 29208 29338
subst 29047 29048 22720 29053 29339
subst 29046 29039 22720 29340 29335
* 24766 1
= 29342 28921
= 1 29042
= 29042 1
* 584 371
* 29346 22720
* 591 633
* 29348 24766
* 1 24766
= 29349 29350
spec 8338 371 8339
refl 29347
law 29353
subst 29351 29346 22720 29352 29354
= 1 29349
* 29348 1
* 591 643
= 29357 29358
spec 8367 371 8368
spec 29359 22720 29360
subst 29356 29347 29040 29361 29354
subst 29345 29347 28870 29355 29362
refl 29040
law 29364
subst 29344 29040 28870 29363 29365
refl 28871
law 29367
subst 29343 28870 29040 29366 29368
subst 29044 22720 29039 29341 29369
* 9504 1
* 23835 29371
* 29045 8337
= 29372 29373
* 23881 59
* 640 10145
= 29375 29376
all 29377
* 7745 59
* 1486 70
= 29379 29380
all 29381
all 29382
spec 427 168 3655
spec 29383 584 29384
spec 29378 3037 29385
spec 29374 28904 29386
subst 29038 29041 28871 29370 29387
refl 28925
law 29389
subst 29037 28925 28871 29388 29390
refl 28919
law 29392
subst 29036 28871 28925 29391 29393
subst 28924 28927 28910 29034 29394
+ 28916 1
= 28917 29396
refl 28915
law 29398
subst 29397 28869 28872 3655 29399
subst 28918 28919 28910 29395 29400
+ 28897 1
* 24767 29402
+ 28916 29012
= 29403 29404
* 28886 8
+ 28887 29018
= 29406 29407
all 29408
spec 74 22721 3655
spec 29409 28905 29410
spec 29405 1 29411
subst 28913 28915 28910 29401 29412
mp 28911 28912 29413
intro 29414
mp 28903 28907 29415
intro 29416
mp 28895 3655 29417
intro 29418
gen 29419
mp 28875 28884 29420
intro 29421
dne 29422
mp 28868 3655 29423
intro 29424
gen 29425
mp 28794 28859 29426
intro 29427
dne 29428
mp 28791 3655 29429
intro 29430
gen 29431
mp 450 3655 29432
intro 29433
dne 29434
intro 29435
intro 29436
intro 29437
intro 29438
gen 29439
gen 29440
gen 29441
gen 29442
mp 473 28781 29443
intro 29444
* 13075 69
= 29446 1
* 112 83
* 112 69
* 127 29449
= 29450 1
* 112 20037
* 146 148
= 1 29453
spec 29112 70 29113
refl 423
law 29456
subst 29454 423 29452 29455 29457
= 29450 8270
= 29449 1
* 17 148
= 1 29461
= 29461 1
= 29461 70
refl 20037
law 29465
subst 29464 70 5409 8778 29466
subst 29463 28724 28592 28745 29467
subst 29462 20037 28592 29468 29466
* 17 64
= 29082 1
* 1 69
= 29091 59
refl 29472
law 29474
subst 29473 69 5432 8238 29475
* 5409 5
spec 8771 5 8773
* 70 5
= 29103 5409
refl 29479
law 29481
subst 29480 70 5409 8778 29482
= 1 29103
spec 8227 5 8783
subst 29484 29479 29470 29485 29482
subst 29471 29479 29477 29483 29486
subst 29471 29477 29472 29478 29487
subst 29471 29472 28592 29476 29488
= 29449 326
refl 83
law 29491
subst 29490 59 64 20074 29492
subst 29460 29470 28592 29489 29493
subst 29460 28592 20037 29469 29494
refl 29448
law 29496
subst 29459 83 20037 29495 29497
subst 29451 29452 423 29458 29498
spec 27677 59 27678
subst 29447 29448 423 29499 29500
gen 29501
gen 29502
gen 29503
gen 29504
mp 428 29445 29505
intro 29506
spec 410 1 3655
mp 317 29508 3655
* 17 28257
s 29510
= 1513 29511
imp 29512 89
all 29513
imp 29514 89
s 59
* 6 29516
= 29517 414
spec 29513 29516 3655
s 64
* 193 29520
* 1 1
* 1 29522
s 29523
= 29521 29524
subst 12263 5 193 3655 12302
* 6 5
s 29527
* 22956 29528
= 29529 1
+ 29522 29523
+ 29522 29531
+ 29522 29532
+ 1 29533
+ 1 29534
+ 1 29535
+ 51 29536
+ 51 29537
* 193 193
* 193 29539
s 29540
* 6 6
* 6 29542
s 29543
= 1 29544
= 29544 1
+ 29537 51
+ 412 413
+ 412 29548
+ 412 29549
+ 5 29550
+ 5 29551
+ 5 29552
+ 51 29553
+ 29554 51
= 29555 1
+ 29536 51
+ 51 29557
+ 29553 51
+ 51 29559
= 29560 304
= 29559 1
+ 51 29535
+ 1 29563
spec 27793 29535 27795
+ 29535 51
+ 1 29566
+ 29552 51
+ 5 29568
= 29569 8
= 29568 1
+ 51 29534
+ 1 29572
spec 27793 29534 27795
+ 29534 51
+ 1 29575
+ 29551 51
+ 5 29577
= 29578 8
= 29577 1
+ 51 29533
+ 1 29581
spec 27793 29533 27795
+ 29533 51
+ 1 29584
+ 29550 51
+ 5 29586
= 29587 8
= 29586 1
+ 51 29532
+ 29522 29590
+ 412 304
+ 412 1
+ 51 29593
= 29592 29594
+ 28257 8
+ 28257 1
+ 5 29597
= 29596 29598
all 29599
spec 34 29522 3655
spec 29600 51 29601
spec 29595 29532 29602
+ 29532 51
+ 29522 29604
+ 29549 51
+ 412 29606
= 29607 29593
= 29606 1
+ 51 29531
+ 29522 29610
spec 29595 29531 29602
+ 29531 51
+ 29522 29613
+ 29548 51
+ 412 29615
= 29616 29593
= 29615 1
+ 51 29523
+ 29522 29619
spec 29595 29523 29602
+ 29523 51
+ 29522 29622
+ 413 51
+ 412 29624
= 29625 29593
+ 413 1
+ 1 413
= 29627 29628
spec 15 29523 3655
spec 29629 51 29630
refl 29623
law 29632
subst 29626 29622 29619 29631 29633
+ 29548 1
+ 412 29627
= 29635 29636
+ 28257 5
+ 29638 1
= 29639 29596
all 29640
spec 23 29522 3655
spec 29641 29523 29642
spec 29637 51 29643
subst 29618 29623 29620 29634 29644
subst 29618 29620 29610 29621 29645
refl 29614
law 29647
subst 29617 29613 29610 29646 29648
+ 29549 1
+ 412 29635
= 29650 29651
spec 29641 29531 29642
spec 29652 51 29653
subst 29609 29614 29611 29649 29654
subst 29609 29611 29590 29612 29655
refl 29605
law 29657
subst 29608 29604 29590 29656 29658
+ 29550 1
+ 412 29650
= 29660 29661
spec 29641 29532 29642
spec 29662 51 29663
subst 29589 29605 29591 29659 29664
subst 29589 29591 29581 29603 29665
refl 29585
law 29667
subst 29588 29584 29581 29666 29668
+ 29551 1
+ 5 29660
= 29670 29671
spec 22 29533 26414
spec 29672 51 29673
subst 29580 29585 29582 29669 29674
subst 29580 29582 29572 29583 29675
refl 29576
law 29677
subst 29579 29575 29572 29676 29678
+ 29552 1
+ 5 29670
= 29680 29681
spec 22 29534 26414
spec 29682 51 29683
subst 29571 29576 29573 29679 29684
subst 29571 29573 29563 29574 29685
refl 29567
law 29687
subst 29570 29566 29563 29686 29688
+ 29553 1
+ 5 29680
= 29690 29691
spec 22 29535 26414
spec 29692 51 29693
subst 29562 29567 29564 29689 29694
subst 29562 29564 29537 29565 29695
refl 29558
law 29697
subst 29561 29557 29537 29696 29698
+ 29554 1
+ 51 29690
= 29700 29701
spec 11314 29536 11315
spec 29702 51 29703
subst 29556 29558 29538 29699 29704
s 29537
= 1 29555
+ 29537 0
s 29708
+ 29554 0
s 29710
= 29711 193
add0 29537
law 29713
refl 29709
law 29715
subst 29712 29708 29537 29714 29716
addS 29537 0
law 29718
subst 29556 29709 29706 29717 29719
refl 29547
law 29721
subst 29707 29547 29706 29720 29722
= 29544 193
= 29543 1
+ 1 29522
+ 1 29726
+ 51 29727
* 304 29728
+ 5 412
+ 5 29730
+ 51 29731
* 5423 29732
= 29733 1
+ 1 29532
+ 29728 29735
+ 5 29549
+ 29732 29737
= 29738 1
+ 29727 29735
+ 51 29740
+ 29731 29737
+ 51 29742
= 29743 304
= 29742 1
+ 29726 29735
+ 1 29746
+ 29730 29737
+ 5 29748
= 29749 8
= 29748 1
+ 29522 29735
+ 1 29752
+ 412 29737
+ 5 29754
= 29755 8
+ 412 8
+ 5 29593
= 29757 29758
spec 29600 1 29601
spec 29759 29532 29760
refl 29753
law 29762
subst 29756 29752 29534 29761 29763
+ 29730 1
= 29765 29758
spec 22 29522 26414
spec 29766 29735 29767
subst 29751 29753 29535 29764 29768
refl 29747
law 29770
subst 29750 29746 29535 29769 29771
+ 29731 1
+ 5 29765
= 29773 29774
spec 22 29726 26414
spec 29775 29735 29776
subst 29745 29747 29536 29772 29777
refl 29741
law 29779
subst 29744 29740 29536 29778 29780
+ 29732 1
+ 51 29773
= 29782 29783
spec 11314 29727 11315
spec 29784 29735 29785
subst 29739 29741 29537 29781 29786
* 51 29728
* 1 29728
+ 29788 29789
* 51 29732
* 5 29732
+ 29791 29792
= 29793 1
+ 29728 29789
+ 29732 29792
= 29796 29782
= 29792 1
* 1 29727
+ 52 29799
* 5 29731
+ 8285 29801
= 29802 1
+ 1 29799
+ 5 29801
= 29805 8
= 29801 1
* 1 29726
+ 29522 29808
* 5 29730
+ 412 29810
= 29811 29593
* 5 8
+ 412 59
= 29813 29814
spec 73 1 8730
spec 29815 29522 29816
refl 29809
law 29818
subst 29812 29808 29531 29817 29819
spec 29815 29726 29816
subst 29807 29809 29532 29820 29821
refl 29804
law 29823
subst 29806 29799 29532 29822 29824
+ 1 29801
= 29802 29826
refl 29800
law 29828
subst 29827 52 1 8723 29829
subst 29803 29804 29735 29825 29830
spec 8729 29727 8731
subst 29798 29800 29735 29831 29832
refl 29795
law 29834
subst 29797 29789 29735 29833 29835
+ 1 29792
= 29793 29837
= 29791 1
* 51 29727
+ 13668 29840
* 51 29731
+ 13668 29842
= 29843 1
+ 51 29840
+ 51 29842
= 29846 304
= 29842 1
* 51 29726
+ 55 29849
* 51 29730
+ 233 29851
= 29852 1
+ 1 29849
+ 5 29851
= 29855 8
= 29851 1
* 51 29522
+ 55 29858
* 51 412
+ 233 29860
= 29861 1
+ 1 29858
+ 5 29860
= 29864 8
spec 56 29522 3655
refl 29863
law 29867
subst 29865 29858 29522 29866 29868
+ 1 29860
= 29861 29870
refl 29859
law 29872
subst 29871 55 1 20473 29873
subst 29862 29863 29726 29869 29874
spec 19974 1 19975
spec 19973 29522 29876
subst 29857 29859 29726 29875 29877
refl 29854
law 29879
subst 29856 29849 29726 29878 29880
+ 1 29851
= 29852 29882
refl 29850
law 29884
subst 29883 55 1 20473 29885
subst 29853 29854 29727 29881 29886
spec 19973 29726 29876
subst 29848 29850 29727 29887 29888
refl 29845
law 29890
subst 29847 29840 29727 29889 29891
+ 1 29842
= 29843 29893
refl 29841
law 29895
subst 29894 13668 51 13669 29896
subst 29844 29845 29728 29892 29897
spec 28423 29727 28424
subst 29839 29841 29728 29898 29899
refl 29790
law 29901
subst 29838 29788 29728 29900 29902
subst 29794 29795 29736 29836 29903
spec 5442 29728 5445
subst 29734 29790 29736 29904 29905
subst 29734 29736 29537 29787 29906
* 304 29539
* 5423 29542
= 29909 5440
= 29542 1
* 304 304
* 5423 5423
= 29913 1
+ 304 29726
spec 11313 29726 28846
* 1 304
+ 28421 29917
* 51 5423
* 5 5423
+ 29919 29920
= 29921 1
+ 304 29917
+ 5423 29920
= 29924 11311
= 29920 1
+ 52 29522
+ 8285 412
+ 1 412
= 29928 29929
refl 29927
law 29931
subst 29930 52 1 8723 29932
spec 8729 1 8731
subst 29926 29927 29726 29933 29934
refl 29923
law 29936
subst 29925 29917 29726 29935 29937
+ 1 29920
= 29921 29939
= 29919 1
+ 13668 233
= 29942 1
+ 51 55
+ 51 233
= 29945 304
refl 29944
law 29947
subst 29946 55 1 20473 29948
+ 1 233
= 29942 29950
refl 28422
law 29952
subst 29951 13668 51 13669 29953
subst 29943 29944 304 29949 29954
spec 28423 1 28424
subst 29941 28422 304 29955 29956
refl 29918
law 29958
subst 29940 28421 304 29957 29959
subst 29922 29923 29915 29938 29960
spec 5442 304 5445
subst 29914 29918 29915 29961 29962
subst 29914 29915 29728 29916 29963
* 304 193
* 5423 6
= 29966 5440
refl 29965
law 29968
subst 29967 193 304 5477 29969
* 1 6
= 29542 29971
refl 29539
law 29973
subst 29972 193 304 5477 29974
subst 29911 29965 29912 29970 29975
subst 29911 29912 29728 29964 29976
refl 29908
law 29978
subst 29910 29539 29728 29977 29979
* 1 29542
= 29543 29981
refl 29540
law 29983
subst 29982 193 304 5477 29984
subst 29725 29908 29729 29980 29985
subst 29725 29729 29537 29907 29986
refl 29541
law 29988
subst 29724 29540 29537 29987 29989
subst 29546 29706 29547 29723 29990
subst 29546 29547 29538 29705 29991
subst 29545 29541 29538 29992 29989
+ 51 304
+ 51 29726
* 29994 29995
+ 51 5423
+ 51 29730
* 29997 29998
= 29999 1
+ 1 29735
+ 51 30001
+ 29995 30002
+ 5 29737
+ 51 30004
+ 29998 30005
= 30006 1
+ 29726 30002
+ 51 30008
+ 29730 30005
+ 51 30010
= 30011 304
= 30010 1
+ 29522 30002
+ 1 30014
+ 412 30005
+ 5 30016
= 30017 8
= 30016 1
+ 29522 30001
+ 51 30020
+ 412 30004
+ 51 30022
= 30023 304
= 30022 1
spec 29759 29735 29760
subst 30025 29753 29535 29764 30026
refl 30021
law 30028
subst 30024 30020 29535 30027 30029
spec 29595 30001 29602
subst 30019 30021 29563 30030 30031
refl 30015
law 30033
subst 30018 30014 29563 30032 30034
spec 29766 30002 29767
subst 30013 30015 29564 30035 30036
subst 30013 29564 29537 29565 30037
refl 30009
law 30039
subst 30012 30008 29537 30038 30040
+ 29998 1
+ 51 29765
= 30042 30043
spec 11314 29726 11315
spec 30044 30002 30045
subst 30007 30009 29538 30041 30046
* 51 29995
* 304 29995
+ 30048 30049
* 51 29998
* 5423 29998
+ 30051 30052
= 30053 1
+ 29995 30049
+ 29998 30052
= 30056 30042
= 30052 1
+ 1 29531
+ 29995 30059
+ 5 29548
+ 29998 30061
= 30062 1
+ 29726 30059
+ 51 30064
+ 29730 30061
+ 51 30066
= 30067 304
= 30066 1
+ 29522 30059
+ 1 30070
+ 412 30061
+ 5 30072
= 30073 8
spec 29759 29531 29760
refl 30071
law 30076
subst 30074 30070 29735 30075 30077
spec 29766 30059 29767
subst 30069 30071 30001 30078 30079
refl 30065
law 30081
subst 30068 30064 30001 30080 30082
spec 30044 30059 30045
subst 30063 30065 30002 30083 30084
* 1 29995
+ 30048 30086
* 5 29998
+ 30051 30088
= 30089 1
+ 29995 30086
+ 29998 30088
= 30092 30042
= 30088 1
+ 52 29808
+ 8285 29810
= 30096 1
+ 1 29808
+ 5 29810
= 30099 8
refl 30098
law 30101
subst 30100 29808 29531 29817 30102
+ 1 29810
= 30096 30104
refl 30095
law 30106
subst 30105 52 1 8723 30107
subst 30097 30098 30059 30103 30108
spec 8729 29726 8731
subst 30094 30095 30059 30109 30110
refl 30091
law 30112
subst 30093 30086 30059 30111 30113
+ 1 30088
= 30089 30115
= 30051 1
+ 13668 29849
+ 13668 29851
= 30119 1
+ 51 29849
+ 51 29851
= 30122 304
refl 30121
law 30124
subst 30123 29849 29726 29878 30125
= 30119 29882
refl 30118
law 30128
subst 30127 13668 51 13669 30129
subst 30120 30121 29995 30126 30130
spec 28423 29726 28424
subst 30117 30118 29995 30131 30132
refl 30087
law 30134
subst 30116 30048 29995 30133 30135
subst 30090 30091 30060 30114 30136
spec 5442 29995 5445
subst 30058 30087 30060 30137 30138
subst 30058 30060 30002 30085 30139
refl 30055
law 30141
subst 30057 30049 30002 30140 30142
+ 1 30052
= 30053 30144
refl 30050
law 30146
subst 30145 30048 29995 30133 30147
subst 30054 30055 30003 30143 30148
* 29997 1
+ 55 5440
= 30150 30151
spec 5443 304 5444
spec 30152 29995 30153
subst 30000 30050 30003 30149 30154
subst 30000 30003 29538 30047 30155
* 193 1
s 30157
* 29994 30158
* 29997 29528
= 30160 30150
= 29528 1
+ 29726 51
+ 29730 51
= 30164 1
+ 51 29522
+ 1 30166
spec 27793 29522 27795
+ 29522 51
+ 1 30169
+ 412 51
+ 5 30171
= 30172 8
= 29593 29929
spec 15 29522 3655
spec 30174 51 30175
refl 30170
law 30177
subst 30173 30169 30166 30176 30178
spec 29766 51 29767
subst 30165 30170 30167 30179 30180
subst 30165 30167 29995 30168 30181
s 29726
= 1 30164
+ 29726 0
s 30185
+ 29730 0
s 30187
= 30188 193
add0 29726
law 30190
refl 30186
law 30192
subst 30189 30185 29726 30191 30193
addS 29726 0
law 30195
subst 30165 30186 30183 30194 30196
refl 30163
law 30198
subst 30184 30163 30183 30197 30199
= 29528 193
= 29527 1
* 304 1
* 5423 5
= 30204 1
+ 55 29522
+ 233 412
= 30207 29929
refl 30206
law 30209
subst 30208 55 1 20473 30210
spec 5442 1 5445
subst 30205 30206 29726 30211 30212
= 29527 64
refl 30157
law 30215
subst 30214 193 304 5477 30216
subst 30202 30203 29726 30213 30217
refl 30158
law 30219
subst 30201 30157 29726 30218 30220
subst 30162 30183 30163 30200 30221
subst 30162 30163 29995 30182 30222
refl 30159
law 30224
subst 30161 30158 29995 30223 30225
* 1 29528
= 29529 30227
s 193
= 22956 1
+ 304 51
+ 5423 51
= 30232 1
+ 51 5405
+ 51 5410
= 30235 304
refl 30234
law 30237
subst 30236 5405 304 5451 30238
spec 11313 51 28846
subst 30233 30234 29994 30239 30240
s 304
= 1 30232
+ 304 0
s 30244
+ 5423 0
s 30246
= 30247 193
add0 304
law 30249
refl 30245
law 30251
subst 30248 30244 304 30250 30252
addS 304 0
law 30254
subst 30233 30245 30242 30253 30255
refl 30231
law 30257
subst 30243 30231 30242 30256 30258
= 22956 193
refl 30229
law 30261
subst 30260 193 304 5477 30262
subst 30230 30242 30231 30259 30263
subst 30230 30231 29994 30241 30264
* 30229 30158
refl 30266
law 30267
subst 30228 30229 29994 30265 30268
subst 29530 30159 29996 30226 30269
subst 29530 29996 29538 30156 30270
subst 29530 29538 29541 29993 30271
subst 29525 193 5 29526 30272
mp 29518 29519 30273
intro 30274
mp 29515 3655 30275
intro 30276
gen 30277
mp 196 29509 30278
intro 30279
dne 30280
intro 30281
gen 30282
mp 420 29507 30283
intro 30284
spec 9929 1 9930
mp 317 30286 3655
mp 9927 30287 15972
intro 30288
mp 192 15984 30289
intro 30290
gen 30291
mp 411 30285 30292
intro 30293
imp 398 89
all 30295
= 25149 17
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
imp 688 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
spec 388 5478 3655
spec 30306 17 30307
imp 696 89
all 30309
imp 30310 89
spec 30309 1 3655
imp 25156 696
* 453 1
+ 30314 5
= 30315 584
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
imp 22450 30320
imp 30321 89
imp 30322 22459
all 30323
= 391 591
imp 30325 89
all 30326
imp 30327 89
imp 30328 89
imp 257 30329
imp 30330 89
= 591 259
imp 30332 89
all 30333
imp 30334 89
imp 30335 89
imp 257 30336
imp 30337 89
imp 30331 30338
all 30339
all 30340
spec 402 112 3655
spec 30341 17 30342
spec 30324 5 30343
spec 30313 1 30344
mp 398 30345 3655
mp 266 30312 30346
intro 30347
mp 30311 3655 30348
intro 30349
gen 30350
mp 30296 30308 30351
intro 30352
dne 30353
gen 30354
gen 30355
gen 30356
mp 409 30294 30357
intro 30358
mp 397 3655 25295
intro 30360
dne 30361
mp 257 3655 30362
mp 395 3655 3655
intro 30364
intro 30365
mp 397 3655 30366
intro 30367
dne 30368
spec 536 1 3655
= 1 25308
subst 30371 391 127 3655 25316
subst 7744 391 259 25317 30372
mp 260 30370 30373
intro 30374
mp 538 3655 30375
intro 30376
gen 30377
mp 394 30369 30378
intro 30379
dne 30380
mp 263 30363 30381
intro 30382
intro 30383
gen 30384
gen 30385
gen 30386
gen 30387
mp 403 30359 30388
intro 30389
= 377 168
imp 30391 89
all 30392
imp 30393 89
imp 30394 89
imp 375 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
imp 387 30400
all 30401
= 7 168
imp 30403 89
all 30404
imp 30405 89
+ 1513 5
= 30407 0
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
imp 30406 30412
imp 30413 89
imp 30414 89
all 30415
imp 30416 89
ind 387
+ 58 0
= 30419 0
imp 30420 89
all 30421
imp 30422 89
imp 30423 89
imp 308 30424
imp 30425 89
spec 30415 0 3655
mp 308 3655 28796
* 193 0
+ 30429 0
= 30430 0
spec 30421 0 3655
* 6 0
+ 30433 0
= 30434 1
mul0 193
law 30436
add0 30429
law 30438
subst 30435 30429 0 30437 30439
mp 30431 30432 30440
intro 30441
mp 30423 30428 30442
intro 30443
mp 30426 30427 30444
intro 30445
mp 30417 30418 30446
+ 643 5
= 30448 371
imp 30449 89
all 30450
imp 30451 89
imp 30452 89
imp 6930 30453
imp 30454 89
imp 30455 89
all 30456
imp 30457 89
mp 381 3655 3655
intro 30459
intro 30460
mp 383 3655 30461
intro 30462
dne 30463
+ 18153 5
= 30465 633
imp 30466 89
all 30467
imp 30468 89
imp 30469 89
imp 28026 30470
imp 30471 89
imp 30472 89
all 30473
imp 30474 89
= 6 371
imp 30476 89
= 16577 633
imp 30478 89
all 30479
imp 30480 89
+ 643 168
= 30482 371
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
imp 30481 30487
imp 30488 89
spec 30473 6 3655
imp 28825 89
imp 30491 16637
imp 15172 30492
spec 210 6 3655
spec 30493 371 30494
mp 24528 30495 3655
mp 30477 30496 3655
mp 30481 3655 30497
+ 376 6
= 30499 168
spec 30484 1 3655
+ 640 168
= 30502 1
s 377
s 25338
= 30505 193
refl 30504
law 30507
subst 30506 377 17 3655 30508
addS 376 5
law 30510
subst 30503 30504 168 30509 30511
mp 30500 30501 30512
intro 30513
mp 30486 30498 30514
intro 30515
mp 30489 30490 30516
intro 30517
mp 30475 3655 30518
intro 30519
+ 643 0
= 30521 371
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
imp 18020 30526
imp 30527 89
spec 30473 0 3655
spec 308 112 3655
mp 18020 3655 30530
* 371 193
+ 30532 0
= 30533 168
spec 30523 193 3655
+ 25740 0
= 30536 1
+ 376 371
= 25586 1
+ 64 1
+ 64 168
= 30540 30541
= 1 168
refl 6
law 30544
subst 30543 6 371 3655 30545
subst 9832 371 6 30546 4085
+ 58 6
refl 30548
law 30549
subst 30542 6 371 30547 30550
subst 30539 30499 168 30512 30551
mulS 371 1
law 30553
add0 30532
law 30555
subst 30537 30532 30538 30554 30556
subst 30537 30538 168 30552 30557
mp 30534 30535 30558
intro 30559
mp 30525 30531 30560
intro 30561
mp 30528 30529 30562
intro 30563
mp 30475 3655 30564
intro 30565
mp 30477 30520 30566
intro 30567
dne 30568
mp 30475 3655 30569
intro 30570
gen 30571
mp 380 30464 30572
intro 30573
dne 30574
intro 30575
mp 383 3655 25477
intro 30577
dne 30578
mp 375 30576 30579
mp 30458 3655 30580
intro 30581
gen 30582
mp 386 3655 30583
intro 30584
dne 30585
intro 30586
gen 30587
mp 30402 30447 30588
gen 30589
mp 389 30390 30590
intro 30591
imp 16642 356
imp 317 30593
all 30594
imp 30595 360
imp 30596 89
imp 30597 89
imp 317 30598
imp 30599 89
imp 30600 89
all 30601
imp 30602 89
imp 368 30603
all 30604
imp 15906 356
imp 317 30606
all 30607
imp 30608 200
imp 30609 89
imp 30610 89
imp 317 30611
imp 30612 89
imp 30613 89
all 30614
imp 30615 89
ind 368
= 59 168
imp 30618 89
all 30619
imp 30620 89
imp 15906 30621
imp 317 30622
all 30623
imp 102 89
imp 30624 30625
imp 30626 89
imp 30627 89
imp 308 30628
imp 30629 89
spec 30614 193 3655
= 304 0
imp 30632 89
all 30633
imp 30634 89
spec 181 0 3655
imp 108 317
imp 313 30637
all 30638
spec 125 51 3655
spec 30639 1 30640
spec 30638 0 30641
mp 317 30642 3655
mp 15906 30643 3655
mp 30635 30636 30644
intro 30645
dne 30646
intro 30647
intro 30648
gen 30649
mp 30624 3655 30650
mp 102 30651 25131
intro 30652
mp 30627 30428 30653
intro 30654
mp 30630 30631 30655
intro 30656
mp 30616 30617 30657
= 8 633
imp 30659 89
all 30660
imp 30661 89
imp 30662 356
imp 317 30663
all 30664
imp 707 89
imp 30665 30666
imp 30667 89
imp 30668 89
imp 317 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
* 5 168
= 304 30675
imp 30676 89
all 30677
imp 30678 89
* 17 371
= 59 30680
imp 30681 89
all 30682
imp 30683 89
imp 16642 30684
imp 317 30685
all 30686
= 113 30675
imp 30688 89
all 30689
imp 30690 89
imp 30691 89
imp 30687 30692
imp 30693 89
imp 30694 89
imp 30679 30695
imp 30696 89
spec 30672 29971 3655
= 304 168
imp 30699 89
all 30700
imp 30701 89
spec 323 6 14152
mp 317 30703 3655
spec 308 5 3655
mp 30702 30704 30705
mp 30679 3655 30706
imp 30543 89
= 70 112
imp 30709 89
all 30710
imp 30711 89
= 70 148
imp 30713 89
all 30714
imp 30715 89
imp 30712 30716
spec 337 1 3655
spec 336 5 30718
spec 30717 168 30719
imp 436 488
imp 317 30721
spec 30722 1 3655
mp 317 30723 3655
spec 339 17 28140
spec 209 168 25827
mp 16642 30726 3655
mp 30708 30727 3655
mp 375 30725 30728
mp 352 30724 30729
mp 356 30720 30730
mp 30684 3655 30731
intro 30732
= 64 30675
spec 30682 5 3655
= 5409 30680
subst 5192 1 168 3655 5229
= 376 9580
spec 66 168 3655
spec 30738 5 30739
subst 30736 168 1 30737 30740
mp 30734 30735 30741
intro 30742
mp 30684 3655 30743
intro 30744
mp 30708 30733 30745
intro 30746
dne 30747
intro 30748
intro 30749
gen 30750
mp 30687 3655 30751
= 8 30675
imp 30753 89
all 30754
imp 30755 89
spec 24325 1 24326
spec 25969 29971 30757
mp 121 30758 3655
spec 347 1 3655
spec 346 6 30760
mp 30702 30761 30705
mp 30756 30759 30762
mp 30691 30752 30763
intro 30764
mp 30694 30707 30765
intro 30766
mp 30697 30698 30767
intro 30768
intro 30769
mp 121 3655 3655
intro 30771
intro 30772
mp 361 3655 30773
intro 30774
dne 30775
mp 121 30770 30776
intro 30777
mp 359 3655 3655
intro 30779
intro 30780
mp 361 3655 30781
intro 30782
dne 30783
mp 359 30778 30784
intro 30785
mp 362 3655 3655
intro 30787
intro 30788
mp 364 3655 30789
intro 30790
dne 30791
mp 362 30786 30792
intro 30793
mp 364 3655 24493
intro 30795
dne 30796
mp 317 30794 30797
intro 30798
mp 365 30799 3655
mp 30674 3655 30800
intro 30801
gen 30802
mp 367 3655 30803
intro 30804
dne 30805
intro 30806
gen 30807
mp 30605 30658 30808
gen 30809
mp 370 30592 30810
intro 30811
+ 8287 1
= 30813 69
imp 30814 89
all 30815
imp 30816 89
= 25 8287
imp 30818 89
all 30819
imp 30820 89
= 113 27214
imp 30822 89
all 30823
imp 30824 89
+ 27214 1
= 30826 5
imp 30827 89
all 30828
imp 30829 89
imp 30830 121
imp 30825 30831
spec 25970 8285 25971
spec 30832 59 30833
= 5 8285
spec 5189 8285 5190
= 1 8287
refl 8285
law 30838
subst 30837 8285 5 8291 30839
mp 30835 30836 30840
mp 30821 30834 30841
= 30826 148
imp 30843 89
all 30844
imp 30845 89
imp 317 30846
imp 17101 30847
= 147 8246
imp 30849 89
all 30850
imp 30851 89
imp 108 30852
imp 17157 30853
all 30854
+ 8859 1
= 30856 148
imp 30857 89
all 30858
imp 30859 89
imp 108 30860
imp 2910 30861
all 30862
all 30863
spec 157 5 3655
spec 30864 5 30865
spec 30855 51 30866
spec 30848 1 30867
mp 17447 30868 24522
mp 317 30869 3655
mp 30817 30842 30870
intro 30871
gen 30872
gen 30873
mp 348 30812 30874
intro 30875
+ 3163 1
= 30877 5410
imp 30878 89
all 30879
imp 30880 89
= 18870 18
imp 30882 89
all 30883
imp 30884 89
imp 30885 12413
all 30886
spec 166 5 3655
spec 30887 1 30888
spec 164 51 30889
= 169 5410
imp 30891 89
all 30892
imp 30893 89
= 30877 168
imp 30895 89
all 30896
imp 30897 89
= 3055 371
imp 30899 89
all 30900
imp 30901 89
= 3055 5
imp 30903 89
all 30904
imp 30905 89
imp 15172 30906
imp 30902 30907
= 9801 17
imp 30909 89
all 30910
imp 30911 89
imp 108 9805
imp 30912 30913
all 30914
spec 125 5410 3655
spec 30915 6 30916
spec 30908 5405 30917
= 5410 6
imp 28828 30906
spec 110 5410 3655
spec 30920 6 30921
subst 30543 6 5423 28839 30545
subst 28828 5423 6 30923 28826
mp 30919 30922 30924
mp 30898 30918 30925
= 7 5410
imp 30927 89
all 30928
imp 30929 89
= 737 168
imp 30931 89
all 30932
imp 30933 89
imp 186 15172
imp 30934 30935
spec 15185 193 15186
spec 30936 5405 30937
mp 173 30938 3655
= 193 5405
imp 5458 186
spec 110 193 3655
spec 30941 5405 30942
mp 30940 30943 6024
mp 30930 30939 30944
mp 30894 30926 30945
mp 30881 30890 30946
intro 30947
gen 30948
gen 30949
mp 341 30876 30950
intro 30951
= 8270 421
imp 30953 89
all 30954
imp 30955 89
* 112 64
= 30957 69
spec 30954 64 3655
* 127 5432
= 30960 1
* 326 5
* 8246 17
= 30963 5409
refl 30962
law 30965
subst 30964 326 17 3655 30966
= 1 30963
spec 19817 1 19818
spec 8249 5 30969
subst 30968 30962 30957 30970 30966
subst 30961 30962 69 30967 30971
mp 30958 30959 30972
intro 30973
mp 30956 3655 30974
intro 30975
gen 30976
mp 329 3655 30977
intro 30978
dne 30979
intro 30980
gen 30981
gen 30982
gen 30983
mp 338 30952 30984
intro 30985
+ 13668 1
= 30987 69
imp 30988 89
all 30989
imp 30990 89
= 304 13668
imp 30992 89
all 30993
imp 30994 89
= 30987 5
imp 30996 89
all 30997
imp 30998 89
imp 30999 317
imp 30995 31000
spec 30639 13668 30640
spec 31001 59 31002
= 51 13668
= 51 1
imp 31005 317
spec 110 51 3655
spec 31006 13668 31007
= 1 13668
refl 13668
law 31010
subst 31009 13668 51 13669 31011
mp 31004 31008 31012
mp 30995 31003 31013
= 30987 148
imp 31015 89
all 31016
imp 31017 89
imp 317 31018
imp 565 31019
= 26017 8246
imp 31021 89
all 31022
imp 31023 89
imp 108 31024
imp 432 31025
all 31026
spec 26032 5 26033
spec 31027 51 31028
spec 31020 1 31029
mp 313 31030 3655
mp 317 31031 3655
mp 30991 31014 31032
intro 31033
intro 31034
gen 31035
gen 31036
mp 325 30986 31037
intro 31038
imp 97 308
spec 175 0 3655
spec 31040 1 31041
mp 97 31042 15936
gen 31043
mp 309 31039 31044
intro 31045
s 19338
+ 31047 1
= 31048 273
imp 31049 89
all 31050
imp 31051 89
+ 278 19338
= 51 31053
imp 31054 89
all 31055
imp 31056 89
imp 31057 89
imp 31052 31058
imp 31059 89
imp 23277 31060
imp 251 31061
all 31062
all 31063
imp 31064 23289
imp 31065 89
imp 31066 89
imp 23270 31067
imp 31068 89
imp 31069 89
all 31070
imp 31071 89
spec 300 51 3655
+ 14374 1
= 31074 23329
imp 31075 89
all 31076
imp 31077 89
+ 23334 2464
= 51 31079
imp 31080 89
all 31081
imp 31082 89
imp 31083 89
imp 31078 31084
imp 31085 89
imp 23327 31086
imp 251 31087
all 31088
all 31089
imp 31090 23347
imp 31091 89
imp 31092 89
imp 23312 31093
imp 31094 89
spec 31070 51 3655
mp 31090 3655 23433
mp 23312 31097 23418
intro 31098
mp 31092 23419 31099
intro 31100
mp 31095 31096 31101
intro 31102
mp 31072 31073 31103
intro 31104
gen 31105
mp 303 31046 31106
intro 31107
imp 117 89
= 221 220
* 112 193
= 220 31111
imp 31112 16681
imp 1880 31113
= 31111 221
imp 31115 13611
imp 12413 31116
all 31117
spec 226 5 3655
spec 31118 17 31119
spec 31114 1 31120
imp 30666 436
spec 206 17 3655
spec 31122 5 31123
mp 31109 31124 3655
mp 447 31121 31125
* 112 6
= 1 31127
refl 220
law 31129
subst 31128 220 221 3655 31130
mp 31110 31126 31131
subst 12263 5 17 31132 12302
mp 37 3655 31133
intro 31134
= 31111 220
imp 31136 14903
imp 132 31137
* 127 193
= 31139 221
= 127 5
imp 31140 31141
imp 7522 31142
all 31143
spec 226 17 3655
spec 31144 5 31145
spec 31138 1 31146
mp 117 31147 3655
mp 222 31148 3655
mp 37 3655 31149
intro 31150
mp 31109 31135 31151
intro 31152
dne 31153
intro 31154
gen 31155
gen 31156
gen 31157
mp 230 31108 31158
intro 31159
= 29971 0
= 127 128
= 1 2958
refl 6117
law 31164
subst 31163 6117 112 6122 31165
subst 31162 0 1 15972 31166
subst 3847 113 17 3655 31167
intro 31168
= 30540 0
= 20064 0
imp 31171 191
spec 218 64 3655
spec 31172 1 31173
+ 5432 5
= 31175 1
= 1 30675
mulS 1 5
law 31178
refl 29971
law 31180
subst 31177 29971 30540 31179 31181
subst 31176 29971 0 3655 31182
mp 31170 31174 31183
mp 191 31169 31184
intro 31185
+ 31127 29971
+ 31127 0
= 31187 31188
+ 1 30675
= 31190 5461
= 30675 0
imp 31191 31192
+ 1 30680
= 31194 13
= 30680 5
imp 31195 31196
all 31197
spec 46 29971 3655
spec 31198 0 31199
spec 31193 31127 31200
* 127 168
+ 31202 30675
= 31203 1
* 113 6
* 8845 168
= 31206 1
* 17 6
* 112 168
= 31209 1
+ 31202 0
= 1 31211
add0 31127
law 31213
refl 31188
law 31215
subst 31212 31188 31127 31214 31216
= 1 31202
refl 31127
law 31219
subst 31218 31127 31208 3655 31220
subst 31210 31127 31188 31217 31221
= 31206 3038
refl 31205
law 31224
subst 31223 113 17 3655 31225
subst 31207 31208 31188 31222 31226
+ 2464 112
+ 64 31228
+ 1 31229
= 1 31206
* 7129 5423
+ 5 127
* 31233 7108
= 31234 1
+ 1 64
+ 31236 31228
+ 29059 1
+ 5 20064
= 31238 31239
spec 22 64 26414
spec 31240 31228 31241
* 1 5423
* 112 5423
+ 31243 31244
* 5 7108
* 127 7108
+ 31246 31247
= 31248 1
+ 31236 31244
+ 29059 31247
= 31251 31238
= 31247 1
+ 112 2464
spec 6110 2464 6111
+ 27214 148
* 127 51
+ 31257 146
= 31258 1
+ 112 148
+ 127 146
= 31261 128
refl 31260
law 31263
subst 31262 148 2464 9853 31264
= 31258 9857
spec 53 112 3655
refl 31256
law 31268
subst 31266 27214 112 31267 31269
subst 31259 31260 31254 31265 31270
* 127 304
+ 31257 8270
= 31272 31273
spec 29134 51 29135
spec 31274 5 31275
subst 31253 31256 31254 31271 31276
subst 31253 31254 31228 31255 31277
refl 31250
law 31279
subst 31252 31244 31228 31278 31280
+ 1 31247
= 31248 31282
= 31246 1
+ 52 64
+ 8285 5432
= 31286 5434
refl 31285
law 31288
subst 31287 52 1 8723 31289
spec 8729 5 8731
subst 31284 31285 31236 31290 31291
refl 31245
law 31293
subst 31283 31243 31236 31292 31294
subst 31249 31250 31237 31281 31295
* 31233 1
+ 59 8270
= 31297 31298
spec 79 112 26527
spec 31299 5423 31300
subst 31235 31245 31237 31296 31301
subst 31235 31237 31230 31242 31302
* 7129 6
* 31233 168
= 31305 31297
refl 31304
law 31307
subst 31306 6 5423 28839 31308
spec 6110 1 6111
subst 31223 113 7129 31310 31225
subst 31207 31304 31232 31309 31311
subst 31207 31232 31230 31303 31312
subst 31231 31205 31230 31313 31225
+ 31228 31236
+ 14362 127
+ 31316 29059
= 31317 1
+ 64 112
+ 1 31319
+ 2464 31320
+ 5432 127
+ 5 31322
+ 14362 31323
= 31324 1
+ 2464 31319
+ 1 31326
+ 14362 31322
+ 5 31328
= 31329 8
+ 14362 20064
+ 5432 14363
= 31331 31332
spec 29238 64 29239
spec 31333 112 31334
refl 31327
law 31336
subst 31330 31326 31229 31335 31337
spec 29238 1 29239
spec 28290 31319 31339
subst 31325 31327 31230 31338 31340
+ 112 31236
+ 2464 31342
+ 127 29059
+ 14362 31344
= 31345 14363
= 31344 1
+ 112 64
+ 1 31348
+ 127 5432
+ 5 31350
= 31351 8
spec 6110 64 6111
refl 31349
law 31354
subst 31352 31348 31319 31353 31355
spec 26839 64 26840
subst 31347 31349 31320 31356 31357
refl 31343
law 31359
subst 31346 31342 31320 31358 31360
+ 31316 1
+ 14362 128
= 31362 31363
+ 869 5
+ 31365 1
= 31366 29234
all 31367
spec 23 2464 3655
spec 31368 112 31369
spec 31364 31236 31370
subst 31318 31343 31321 31361 31371
subst 31318 31321 31230 31341 31372
+ 31228 29971
+ 31316 30675
= 31375 31362
= 30675 1
= 30675 59
subst 31378 6 5423 28839 31181
subst 31377 31243 31236 31292 31379
refl 31374
law 31381
subst 31376 29971 31236 31380 31382
= 31203 31190
= 31202 1
= 31202 8270
subst 31386 6 5423 28839 31220
subst 31385 31244 31228 31278 31387
refl 31187
law 31389
subst 31384 31127 31228 31388 31390
subst 31204 31374 31315 31383 31391
subst 31204 31315 31230 31373 31392
subst 31204 31230 31205 31314 31393
subst 31204 31205 31188 31227 31394
mp 31189 31201 31395
mp 31161 31186 31396
mp 14903 3655 31397
intro 31398
gen 31399
mp 116 3655 31400
intro 31401
dne 31402
intro 31403
intro 31404
gen 31405
gen 31406
gen 31407
mp 227 31160 31408
intro 31409
+ 5 193
= 31411 0
= 193 0
imp 31412 31413
imp 217 31414
all 31415
= 5461 0
imp 31417 1000
ind 217
mp 31418 31419 22261
= 9 0
nz 8
law 31422
s 18
= 31424 1
+ 17 6
= 1 31426
addS 5 1
law 31428
refl 31411
law 31430
subst 31427 31411 9 31429 31431
subst 31425 31411 0 3655 31432
mp 31421 31423 31433
intro 31434
dne 31435
intro 31436
intro 31437
gen 31438
mp 31416 31420 31439
gen 31440
mp 219 31410 31441
intro 31442
spec 22938 1 22939
mp 108 31444 3655
mp 187 31445 3655
mp 186 22267 31446
mp 204 31447 3655
mp 17442 22263 31448
intro 31449
dne 31450
intro 31451
intro 31452
gen 31453
gen 31454
mp 215 31443 31455
intro 31456
spec 1873 1 3655
= 16743 1
= 1 133
refl 135
law 31461
subst 31460 135 17 3655 31462
subst 4682 17 135 31463 5072
= 16743 128
+ 51 7129
+ 112 193
+ 127 6
= 1 31468
= 31468 1
+ 112 304
+ 127 5423
= 31472 1
+ 51 113
+ 51 8845
= 31475 304
refl 31474
law 31477
subst 31476 113 7129 31310 31478
spec 7118 1 7124
subst 31473 31474 31466 31479 31480
= 31468 128
refl 31467
law 31483
subst 31482 193 304 5477 31484
subst 31470 31471 31466 31481 31485
subst 31469 31467 31466 31486 31484
+ 6107 1
+ 6487 5
= 31489 1
+ 6487 1
= 31491 7117
spec 11314 112 11315
spec 31492 1 31493
subst 31490 31474 31466 31479 31494
= 16743 13
refl 737
law 31497
subst 31496 371 6107 6130 31498
subst 31459 31488 31466 31495 31499
subst 31459 31466 31467 31487 31500
subst 31465 193 5 29526 31501
subst 31459 135 17 31464 31502
mp 1838 31458 31503
intro 31504
mp 1875 3655 31505
intro 31506
gen 31507
mp 196 15985 31508
intro 31509
dne 31510
mp 1841 3655 31511
intro 31512
= 112 113
subst 31514 0 1 15972 12632
subst 5404 25 5 3655 31515
mp 37 3655 31516
intro 31517
dne 31518
mp 1841 3655 31519
intro 31520
mp 192 31513 31521
intro 31522
dne 31523
mp 1841 3655 31524
intro 31525
gen 31526
mp 107 3655 31527
intro 31528
dne 31529
intro 31530
intro 31531
gen 31532
gen 31533
mp 211 31457 31534
intro 31535
imp 1424 16586
all 31537
imp 206 31538
all 31539
imp 97 89
imp 31541 15906
all 31542
ind 206
mp 97 3655 15936
intro 31545
dne 31546
intro 31547
gen 31548
mp 31543 31544 31549
spec 175 1 3655
spec 174 17 31551
spec 31122 1 3655
= 634 6
imp 31554 89
all 31555
imp 31556 89
imp 707 31557
spec 175 17 3655
spec 31558 1 31559
mp 121 31560 3655
subst 15182 193 5 29526 31561
mp 1841 3655 31562
intro 31563
mp 360 31553 31564
mp 352 31552 31565
subst 30662 193 5 29526 31566
mp 15794 3655 31567
intro 31568
gen 31569
mp 196 15985 31570
intro 31571
dne 31572
mp 16586 3655 31573
intro 31574
spec 97 6 3655
subst 16642 0 1 15972 31576
mp 16586 3655 31577
intro 31578
mp 192 31575 31579
intro 31580
dne 31581
intro 31582
gen 31583
intro 31584
gen 31585
mp 31540 31550 31586
mp 207 31536 31587
intro 31588
imp 31413 89
= 6 193
imp 31591 89
all 31592
imp 31593 89
imp 31590 31594
imp 198 31595
all 31596
imp 1000 89
= 0 193
imp 31599 89
all 31600
imp 31601 89
imp 31598 31602
ind 198
mp 1000 3655 15939
intro 31605
dne 31606
intro 31607
mp 31603 31604 31608
= 193 193
spec 31592 1 3655
refl 193
law 31612
mp 31610 31611 31613
intro 31614
intro 31615
intro 31616
gen 31617
mp 31597 31609 31618
mp 199 31589 31619
intro 31620
spec 110 1 3655
spec 109 5 31622
subst 12263 5 1 3655 12302
mp 5192 31623 31624
mp 204 22268 31625
mp 17442 22263 31626
intro 31627
intro 31628
gen 31629
gen 31630
mp 190 31621 31631
intro 31632
nz 1
law 31634
= 31411 5463
+ 1 6
= 31637 5461
= 6 0
imp 31638 31639
+ 1 168
= 31641 13
= 168 5
imp 31642 31643
all 31644
spec 46 193 3655
spec 31645 0 31646
spec 31640 5 31647
= 31426 1
= 1 7135
refl 5463
law 31651
subst 31650 5463 5 17669 31652
subst 28810 5 5463 31653 3655
+ 17 5423
= 31655 1
+ 17 304
= 31657 28819
spec 26680 51 26681
spec 31658 1 31659
subst 31656 11312 28807 28817 31660
= 31426 25
subst 31662 193 304 5477 31431
subst 31649 27792 28807 31661 31663
subst 31649 28807 7 28844 31664
subst 31649 7 5463 31654 31665
mp 31636 31648 31666
mp 31413 31635 31667
mp 89 3655 31668
intro 31669
gen 31670
mp 179 3655 31671
intro 31672
dne 31673
intro 31674
gen 31675
mp 182 31633 31676
intro 31677
spec 30932 1 3655
= 14223 193
subst 13618 25 5 3655 13626
subst 12263 5 25 31681 12302
= 14223 1
+ 51 42
s 25
= 1 14224
= 14224 1
+ 42 51
+ 5 112
+ 31689 51
= 31690 1
+ 1 7108
spec 27793 17 27795
+ 1 3163
+ 5 3049
= 31695 8
refl 31694
law 31697
subst 31696 3163 7108 7132 31698
+ 31689 1
= 31700 26678
spec 22 17 26414
spec 31701 51 31702
subst 31691 31694 31692 31699 31703
subst 31691 31692 31684 31693 31704
s 42
= 1 31690
+ 42 0
s 31708
+ 31689 0
s 31710
= 31711 193
add0 42
law 31713
refl 31709
law 31715
subst 31712 31708 42 31714 31716
addS 42 0
law 31718
subst 31691 31709 31706 31717 31719
refl 31688
law 31721
subst 31707 31688 31706 31720 31722
= 14224 193
spec 7130 1 7131
refl 31685
law 31726
subst 31724 25 42 31725 31727
subst 31687 31706 31688 31723 31728
subst 31687 31688 31684 31705 31729
subst 31686 31685 31684 31730 31727
+ 6107 5
= 31732 1
+ 51 135
= 31734 304
refl 28819
law 31736
subst 31735 25 42 31725 31737
= 31488 31474
spec 11314 17 11315
spec 31739 1 31740
subst 31733 28819 31684 31738 31741
= 14223 13
refl 169
law 31744
subst 31743 168 7108 7149 31745
subst 31683 28818 31684 31742 31746
subst 31683 31684 31685 31731 31747
subst 31680 25 5 31682 31748
mp 170 31679 31749
intro 31750
mp 30934 3655 31751
intro 31752
gen 31753
mp 107 3655 31754
intro 31755
dne 31756
intro 31757
gen 31758
gen 31759
mp 176 31678 31760
intro 31761
spec 130 1 3655
+ 113 5
= 31764 18
= 18870 113
= 8845 112
imp 31766 31767
= 24042 8
= 12599 5
imp 31769 31770
all 31771
spec 40 113 3655
spec 31772 17 31773
spec 31768 5 31774
+ 8845 17
= 31776 1
+ 1 31689
+ 133 5
= 1 31779
= 31779 1
+ 17 127
+ 31782 5
= 31783 1
+ 5 7129
spec 32 112 26696
+ 17 8845
= 31787 25
refl 26678
law 31789
subst 31788 113 7129 31310 31790
+ 31782 1
+ 17 128
= 31792 31793
spec 26373 112 26374
spec 31794 1 31795
subst 31784 26678 31785 31791 31796
subst 31784 31785 31778 31786 31797
= 31779 13
spec 6110 5 6111
refl 159
law 31801
subst 31799 135 31689 31800 31802
subst 31781 31700 31778 31798 31803
subst 31780 159 31778 31804 31802
+ 7129 5
+ 31233 17
= 31807 1
+ 1 135
+ 5 133
= 31810 8
refl 31809
law 31812
subst 31811 135 31689 31800 31813
+ 31233 1
= 31815 26838
spec 22 112 26414
spec 31816 5 31817
subst 31808 31809 31778 31814 31818
= 31776 42
refl 31764
law 31821
subst 31820 113 7129 31310 31822
subst 31777 31806 31778 31819 31823
subst 31777 31778 159 31805 31824
subst 31777 159 18 3655 31825
mp 31765 31775 31826
mp 114 31763 31827
intro 31828
mp 132 3655 31829
intro 31830
gen 31831
mp 162 3655 31832
intro 31833
dne 31834
intro 31835
gen 31836
gen 31837
gen 31838
mp 167 31762 31839
intro 31840
= 14446 146
imp 31842 89
all 31843
imp 31844 89
= 14458 14292
imp 31846 89
all 31847
imp 31848 89
+ 2464 8270
+ 14292 31850
= 31851 146
spec 31847 31850 3655
+ 14362 64
+ 14310 31854
= 31855 2401
= 1 7062
refl 547
law 31858
subst 31857 547 127 3655 31859
subst 21280 127 547 31860 21385
* 7062 5
+ 14362 31862
+ 14310 31863
* 7062 1
= 31864 31865
= 1 8845
refl 113
law 31868
subst 31867 113 17 3655 31869
subst 4682 17 113 31870 5072
= 31864 1
+ 2464 869
+ 8715 31873
+ 64 31874
* 547 113
* 7062 8845
= 1 31877
= 31877 1
+ 5 267
* 31880 7129
+ 17 584
* 31882 31233
= 31883 1
+ 64 2464
+ 8715 869
+ 31885 31886
+ 5432 14362
+ 2327 14553
+ 31888 31889
= 31890 1
+ 2464 31886
+ 64 31892
+ 14362 31889
+ 5432 31894
= 31895 20064
+ 14362 26345
+ 2327 14363
= 31897 31898
spec 29238 8715 29239
spec 31899 869 31900
refl 31893
law 31902
subst 31896 31892 31874 31901 31903
+ 31888 1
= 31905 31332
spec 20923 2464 20924
spec 31906 31886 31907
subst 31891 31893 31875 31904 31908
* 5 7129
* 267 7129
+ 31910 31911
* 17 31233
* 584 31233
+ 31913 31914
= 31915 1
+ 31885 31911
+ 31888 31914
= 31918 31905
= 31914 1
+ 8818 14292
+ 8350 14310
= 31922 1
+ 8715 14292
+ 2327 14310
= 31925 26345
refl 31924
law 31927
subst 31926 14292 869 19824 31928
+ 1 14310
= 31922 31930
refl 31921
law 31932
subst 31931 8818 8715 8822 31933
subst 31923 31924 31886 31929 31934
* 584 8
+ 8350 3849
= 31936 31937
spec 10261 1 10262
spec 31938 112 31939
subst 31920 31921 31886 31935 31940
refl 31917
law 31942
subst 31919 31911 31886 31941 31943
+ 1 31914
= 31915 31945
= 31913 1
+ 59 2464
+ 69 14362
= 31949 14364
refl 31948
law 31951
subst 31950 59 64 20074 31952
spec 72 112 20457
subst 31947 31948 31885 31953 31954
refl 31912
law 31956
subst 31946 31910 31885 31955 31957
subst 31916 31917 31887 31944 31958
* 31882 1
+ 70 3849
= 31960 31961
spec 20107 267 20108
spec 31962 7129 31963
subst 31884 31912 31887 31959 31964
subst 31884 31887 31875 31909 31965
* 31880 113
* 31882 8845
= 31968 31960
refl 31967
law 31970
subst 31969 113 7129 31310 31971
* 1 8845
= 31877 31973
spec 4236 5 4237
refl 31876
law 31976
subst 31974 547 31880 31975 31977
subst 31879 31967 31881 31972 31978
subst 31879 31881 31875 31966 31979
subst 31878 31876 31875 31980 31977
+ 8715 2464
+ 64 31982
+ 869 31983
+ 2327 14362
+ 5432 31985
+ 14553 31986
= 31987 1
+ 869 31982
+ 64 31989
+ 14553 31985
+ 5432 31991
= 31992 20064
= 31991 1
+ 869 2464
+ 8715 31995
+ 14553 14362
+ 2327 31997
= 31998 26345
+ 14553 1
+ 1 14553
= 32000 32001
spec 15 869 3655
spec 32002 2464 32003
refl 31996
law 32005
subst 31999 31995 31873 32004 32006
+ 14553 26345
+ 2327 32000
= 32008 32009
+ 10047 8
+ 10047 1
+ 5 32012
= 32011 32013
all 32014
spec 34 869 3655
spec 32015 8715 32016
spec 32010 2464 32017
subst 31994 31996 31874 32007 32018
refl 31990
law 32020
subst 31993 31989 31874 32019 32021
+ 14553 20064
+ 5432 32000
= 32023 32024
spec 32015 64 32016
spec 32025 31982 32026
subst 31988 31990 31875 32022 32027
* 547 1
+ 2464 32029
+ 869 32030
+ 14553 31863
= 32032 32000
= 31863 1
+ 64 8715
+ 2464 32035
+ 5432 2327
+ 14362 32037
= 32038 1
+ 2464 8715
+ 64 32040
+ 14362 2327
+ 5432 32042
= 32043 20064
spec 14365 8715 14366
refl 32041
law 32046
subst 32044 32040 31982 32045 32047
spec 31333 8715 31334
subst 32039 32041 31983 32048 32049
= 31863 14363
= 31862 1
* 31880 1
* 31882 5
= 32054 1
+ 59 8818
+ 69 8350
= 32057 1
+ 64 8818
+ 5432 8350
= 32060 20064
refl 32059
law 32062
subst 32061 8818 8715 8822 32063
= 32057 20471
refl 32056
law 32066
subst 32065 59 64 20074 32067
subst 32058 32059 32035 32064 32068
spec 31962 1 31963
subst 32055 32056 32035 32069 32070
= 31862 64
refl 32029
law 32073
subst 32072 547 31880 31975 32074
subst 32052 32053 32035 32071 32075
refl 32030
law 32077
subst 32051 32029 32035 32076 32078
subst 32034 32036 31983 32050 32079
refl 32031
law 32081
subst 32033 32030 31983 32080 32082
+ 1 31863
= 31864 32084
+ 14292 32030
refl 32086
law 32087
subst 32085 14292 869 19824 32088
subst 31872 32031 31984 32083 32089
subst 31872 31984 31875 32028 32090
subst 31872 31875 31876 31981 32091
subst 31866 113 17 31871 32092
subst 31856 547 127 31861 32093
mp 31852 31853 32094
intro 32095
mp 31849 3655 32096
intro 32097
gen 32098
mp 116 3655 32099
intro 32100
dne 32101
mp 31845 3655 32102
intro 32103
gen 32104
mp 131 3655 32105
intro 32106
dne 32107
intro 32108
intro 32109
gen 32110
gen 32111
gen 32112
gen 32113
mp 158 31841 32114
intro 32115
+ 1143 1
= 32117 133
imp 32118 89
all 32119
imp 32120 89
+ 14209 1
= 32122 1143
imp 32123 89
all 32124
imp 32125 89
+ 1143 8
= 32127 133
spec 32124 8 3655
+ 14209 18
= 32130 7129
+ 7062 1
= 32130 32132
= 32130 1
+ 112 267
+ 5 32135
+ 1 32136
+ 547 113
+ 7062 8845
= 1 32139
= 32139 1
+ 31880 7129
+ 31882 31233
= 32143 1
+ 1 32135
+ 5 32145
spec 32 32135 26696
+ 267 7129
+ 5 32148
+ 584 31233
+ 17 32150
= 32151 25
= 32150 1
+ 1 1143
+ 5 14209
= 32155 8
spec 4236 112 4237
refl 32154
law 32158
subst 32156 1143 32135 32157 32159
spec 18547 1 18548
spec 6503 112 32161
subst 32153 32154 32145 32160 32162
refl 32149
law 32164
subst 32152 32148 32145 32163 32165
+ 31882 1
+ 17 1214
= 32167 32168
spec 26373 267 26374
spec 32169 7129 32170
subst 32144 32149 32146 32166 32171
subst 32144 32146 32137 32147 32172
+ 31880 113
+ 31882 8845
= 32175 32167
refl 32174
law 32177
subst 32176 113 7129 31310 32178
+ 1 8845
= 32139 32180
refl 32138
law 32182
subst 32181 547 31880 31975 32183
subst 32141 32174 32142 32179 32184
subst 32141 32142 32137 32173 32185
subst 32140 32138 32137 32186 32183
+ 32135 13
+ 127 584
+ 32189 26423
= 32190 1
+ 1 31880
+ 112 32192
+ 5 31882
+ 127 32194
= 32195 1
+ 112 31880
+ 1 32197
+ 127 31882
+ 5 32199
= 32200 8
+ 127 25
= 32202 31793
spec 7122 5 7123
spec 32203 267 32204
refl 32198
law 32206
subst 32201 32197 32136 32205 32207
spec 26839 31880 26840
subst 32196 32198 32137 32208 32209
+ 267 13
+ 112 32211
+ 584 26423
+ 127 32213
= 32214 128
= 32213 1
+ 1 547
+ 5 7062
= 32218 8
refl 32217
law 32220
subst 32219 547 31880 31975 32221
spec 6503 5 32161
subst 32216 32217 32192 32222 32223
refl 32212
law 32225
subst 32215 32211 32192 32224 32226
+ 32189 1
+ 127 1214
= 32228 32229
+ 547 1
= 32231 7119
all 32232
spec 23 112 3655
spec 32233 267 32234
spec 32230 13 32235
subst 32191 32212 32193 32227 32236
subst 32191 32193 32137 32210 32237
+ 32135 8
+ 32189 18
= 32240 32228
refl 32239
law 32242
subst 32241 8 13 26638 32243
+ 1 18
= 32130 32245
refl 32127
law 32247
subst 32246 1143 32135 32157 32248
subst 32134 32239 32188 32244 32249
subst 32134 32188 32137 32238 32250
subst 32134 32137 32138 32187 32251
subst 32133 113 17 31871 32252
subst 32131 547 127 31861 32253
mp 32128 32129 32254
intro 32255
mp 32126 3655 32256
intro 32257
gen 32258
mp 116 3655 32259
intro 32260
dne 32261
mp 32121 3655 32262
intro 32263
gen 32264
mp 131 3655 32265
intro 32266
dne 32267
intro 32268
intro 32269
gen 32270
gen 32271
gen 32272
gen 32273
mp 145 32116 32274
intro 32275
= 18871 17
spec 2908 8 3655
+ 267 18
= 32279 1
= 32279 13
= 1 12599
subst 32282 8845 112 3655 24161
subst 7763 112 8845 32283 8196
+ 1 31233
+ 12599 5
= 1 32286
= 32286 1
+ 24329 5
= 32289 1
+ 5 6109
spec 32 127 26696
+ 17 547
= 32293 25
spec 6492 1 6493
refl 26838
law 32296
subst 32294 128 6109 32295 32297
+ 24329 1
+ 17 2248
= 32299 32300
spec 26373 127 26374
spec 32301 1 32302
subst 32290 26838 32291 32298 32303
subst 32290 32291 32285 32292 32304
= 32286 13
spec 6492 5 6493
refl 18870
law 32308
subst 32306 8845 31233 32307 32309
subst 32288 31815 32285 32305 32310
subst 32287 18870 32285 32311 32309
+ 127 13
+ 267 26423
= 32314 1
+ 5 12599
= 32316 8
refl 32180
law 32318
subst 32317 8845 31233 32307 32319
spec 6504 1 6505
spec 7121 5 32321
subst 32315 32180 32285 32320 32322
= 32279 2248
refl 18871
law 32325
subst 32324 8 13 26638 32326
subst 32280 32313 32285 32323 32327
subst 32280 32285 18870 32312 32328
subst 32281 8845 112 32284 32329
subst 32280 113 17 31871 32330
mp 32277 32278 32331
intro 32332
mp 2910 3655 32333
intro 32334
gen 32335
mp 116 3655 32336
intro 32337
dne 32338
mp 12413 3655 32339
intro 32340
gen 32341
mp 116 3655 32342
intro 32343
dne 32344
intro 32345
intro 32346
gen 32347
gen 32348
gen 32349
mp 126 32276 32350
intro 32351
spec 106 0 3655
= 7135 1
subst 32354 5 1 3655 17669
mp 22312 32353 32355
intro 32356
intro 32357
gen 32358
gen 32359
mp 111 32352 32360
intro 32361
= 5405 193
spec 100 51 3655
= 1 6
subst 32365 193 304 5477 31613
subst 5460 304 193 32366 5451
mp 32363 32364 32367
intro 32368
gen 32369
mp 103 32362 32370
intro 32371
spec 95 1 3655
spec 3 1 3655
mp 3 32373 32374
intro 32375
gen 32376
mp 98 32372 32377
intro 32378
= 5461 1
spec 90 0 3655
mp 32380 32381 5467
intro 32382
gen 32383
mp 93 32379 32384
intro 32385
* 69 193
* 17 221
= 32387 32388
imp 84 32389
all 32390
* 5 7176
= 1110 32392
ind 84
* 69 0
= 32395 1
* 5 0
* 17 0
= 32398 70
= 1 32397
refl 7176
law 32401
subst 32400 7176 0 7178 32402
refl 32397
law 32404
subst 32399 0 7176 32403 32405
= 1 32398
mul0 5
law 32408
subst 32407 32397 0 32409 32405
subst 9927 32397 32392 32406 32410
mul0 59
law 32412
subst 32396 0 32392 32411 32413
mp 32393 32394 32414
* 421 6
= 32416 1
+ 82 69
* 421 5
+ 32419 421
= 32420 1
+ 83 69
+ 29449 421
= 32423 1
+ 59 5
* 17 32425
+ 69 17
* 112 32427
= 32428 326
= 1 31208
mulS 5 1
law 32431
refl 221
law 32433
subst 32430 221 32425 32432 32434
refl 32426
law 32436
subst 32429 32425 221 32435 32437
= 1 32428
+ 69 1
* 112 32440
+ 29449 326
= 32441 32442
spec 8273 59 8274
spec 32443 5 32444
subst 32439 32426 32422 32445 32437
subst 32424 32426 32388 32438 32446
= 32420 28621
refl 32418
law 32449
subst 32448 82 83 3655 32450
subst 32421 32422 32388 32447 32451
mulS 69 1
law 32453
subst 32417 32418 32388 32452 32454
intro 32455
gen 32456
mp 32391 32415 32457
gen 32458
gen 32459
mp 87 32386 32460
intro 32461
* 2157 5
= 32463 1
* 1 18
* 5 2157
= 32466 1
+ 5409 64
+ 2464 5432
= 32469 1
+ 70 64
+ 148 5432
+ 148 1
= 32472 32473
spec 66 1 3655
spec 65 5 32475
refl 32471
law 32477
subst 32474 64 59 32476 32478
= 32469 5434
spec 65 17 32475
refl 32468
law 32482
subst 32480 5409 70 32481 32483
subst 32470 32471 77 32479 32484
* 5 113
+ 2464 59
= 32486 32487
spec 73 17 8730
spec 32488 5 32489
subst 32467 32468 77 32485 32490
* 1 2157
= 3576 32492
spec 66 18 3655
spec 32493 1 32494
subst 32464 32465 77 32491 32495
gen 32496
gen 32497
gen 32498
mp 81 32462 32499
intro 32500
* 17 31411
+ 69 220
= 32502 32503
imp 72 32504
all 32505
* 5 5461
+ 59 32397
= 32507 32508
ind 72
* 17 5463
= 32511 1
= 69 1
+ 59 0
+ 69 0
= 32515 32440
refl 32514
law 32517
subst 32516 0 32397 32410 32518
= 1 32515
add0 59
law 32521
subst 32520 32514 59 32522 32518
subst 32513 32514 32508 32519 32523
= 32511 70
refl 32507
law 32526
subst 32525 5461 1 5467 32527
subst 32512 59 32508 32524 32528
mp 32509 32510 32529
* 112 31426
= 32531 1
* 17 9
* 112 31424
= 32534 1
+ 68 17
* 112 18
+ 32537 112
= 32538 1
+ 71 17
+ 421 148
+ 32541 112
= 32542 1
+ 70 17
+ 69 32544
+ 148 112
+ 421 32546
+ 421 1
= 32547 32548
mulS 17 1
law 32550
subst 31128 220 32544 32551 31130
refl 32545
law 32553
subst 32549 32544 220 32552 32554
+ 32541 1
+ 421 32473
= 32556 32557
+ 13075 5
+ 32559 1
+ 13075 8
= 32560 32561
all 32562
spec 23 69 3655
spec 32563 70 32564
spec 32558 17 32565
subst 32543 32545 32503 32555 32566
= 32538 7129
refl 32536
law 32569
subst 32568 68 71 3655 32570
subst 32539 32540 32503 32567 32571
mulS 17 8
law 32573
subst 32535 32536 32503 32572 32574
= 32531 326
refl 32502
law 32577
subst 32576 31411 9 31429 32578
subst 32532 32533 32503 32575 32579
intro 32580
gen 32581
mp 32506 32530 32582
gen 32583
gen 32584
mp 75 32501 32585
intro 32586
= 221 5478
imp 65 32588
all 32589
= 7176 48
ind 65
= 32397 1
* 0 5
= 1 32594
refl 48
law 32596
subst 32595 48 0 6688 32597
subst 32593 0 48 32598 7178
mp 32591 32592 32599
= 31208 1
= 32427 1
= 1 5417
spec 62 1 3655
spec 61 5 32604
subst 32603 5478 5419 32605 5480
= 32427 42
refl 32425
law 32608
subst 32607 59 64 3655 32609
subst 32602 5419 5478 32606 32610
subst 32601 32425 5478 32611 32432
intro 32612
gen 32613
mp 32590 32600 32614
gen 32615
mp 67 32587 32616
intro 32617
* 6 193
+ 221 193
= 32619 32620
imp 61 32621
all 32622
+ 7176 0
= 30429 32624
ind 61
= 30433 1
+ 32397 0
= 1 32628
add0 7176
law 32630
refl 32624
law 32632
subst 32629 32624 7176 32631 32633
subst 9927 7176 32624 32634 32403
subst 32627 0 32624 32635 30437
mp 32625 32626 32636
* 168 6
= 32638 1
+ 909 168
= 32640 1
+ 60 6
+ 69 5
+ 32643 168
= 32644 1
+ 60 5
s 32646
+ 32643 17
s 32648
= 32649 1
+ 32425 1
s 32651
+ 32427 5
s 32653
= 32654 1
+ 32425 193
+ 32427 6
= 32657 31637
refl 32656
law 32659
subst 32658 32425 221 32435 32660
= 1 32657
addS 32425 1
law 32663
subst 32662 32656 32652 32664 32660
subst 32655 32656 32620 32661 32665
= 32649 193
+ 32643 1
+ 32440 5
= 32668 32669
+ 517 1
+ 32548 5
= 32671 32672
all 32673
spec 29 59 3655
spec 32674 1 32675
spec 32670 5 32676
refl 32647
law 32678
subst 32667 32646 32651 32677 32679
subst 32650 32652 32620 32666 32680
addS 60 5
law 32682
subst 32645 32647 32620 32681 32683
= 32640 31641
subst 32685 58 60 3655 30550
subst 32641 32642 32620 32684 32686
mulS 6 1
law 32688
subst 32639 30548 32620 32687 32689
intro 32690
gen 32691
mp 32623 32637 32692
gen 32693
mp 63 32618 32694
intro 32695
* 51 193
= 32697 193
imp 56 32698
all 32699
* 51 0
= 32701 0
ind 56
mul0 51
law 32704
mp 32702 32703 32705
* 51 6
= 32707 1
+ 55 51
+ 233 51
= 32710 1
+ 55 0
s 32712
+ 233 0
s 32714
= 32715 1
s 55
= 234 193
refl 32717
law 32719
subst 32718 55 1 3655 32720
= 32715 193
add0 55
law 32723
refl 32713
law 32725
subst 32722 32712 55 32724 32726
subst 32716 32717 193 32721 32727
addS 55 0
law 32729
subst 32711 32713 193 32728 32730
mulS 51 1
law 32732
subst 32708 32709 193 32731 32733
intro 32734
gen 32735
mp 32700 32706 32736
mp 57 32696 32737
intro 32738
= 8285 1
+ 7176 1
+ 32397 5
= 32742 1
= 32742 13
refl 32741
law 32745
subst 32744 7176 0 7178 32746
subst 32743 2 1 32374 32747
mulS 1 0
law 32749
subst 32740 32741 1 32748 32750
gen 32751
mp 54 32739 32752
intro 32753
* 0 193
= 32755 0
imp 49 32756
all 32757
* 0 0
= 32759 0
ind 49
mul0 0
law 32762
mp 32760 32761 32763
* 0 6
= 32765 1
+ 48 0
+ 32594 0
= 32768 1
add0 48
law 32770
subst 32769 48 0 3655 32771
mulS 0 1
law 32773
subst 32766 32767 0 32772 32774
intro 32775
gen 32776
mp 32758 32764 32777
mp 50 32754 32778
intro 32779
= 113 25
imp 32781 14903
= 128 8
imp 32783 31141
all 32784
spec 40 17 3655
spec 32785 5 32786
spec 32782 1 32787
= 31689 1
spec 14 5 5450
subst 32789 13 8 32790 3655
subst 7548 42 8 32791 31725
mp 36 32788 32792
intro 32793
gen 32794
gen 32795
gen 32796
mp 47 32780 32797
intro 32798
+ 17 193
= 32800 31411
imp 32801 37
imp 38 32802
all 32803
= 5463 5461
imp 32805 104
ind 38
subst 32354 5461 1 5467 3655
subst 5188 5463 1 32808 31653
intro 32809
mp 32806 32807 32810
= 31685 9
inj 25 8
law 32813
+ 112 6
= 32815 1
subst 32816 31411 9 31429 3655
= 1 32815
addS 17 1
law 32819
refl 32800
law 32821
subst 32818 32800 31685 32820 32822
subst 31687 32800 9 32817 32823
mp 32812 32814 32824
mp 36 3655 32825
intro 32826
intro 32827
gen 32828
mp 32804 32811 32829
gen 32830
gen 32831
mp 41 32799 32832
intro 32833
+ 112 18
= 32835 1
+ 2157 5
= 32837 1
+ 26423 1
+ 7104 1
= 32840 27089
spec 26373 17 26374
spec 32841 1 32842
= 32837 13
spec 7130 5 7131
refl 19
law 32846
subst 32844 18 26423 32845 32847
subst 32838 32839 31 32843 32848
= 1 32837
= 15691 27088
spec 18873 5 18874
spec 32851 1 32852
subst 32850 19 20 32853 32847
subst 32836 19 31 32849 32854
gen 32855
gen 32856
gen 32857
mp 35 32834 32858
intro 32859
+ 17 13
+ 135 17
= 1 32862
spec 18873 1 18874
spec 26372 5 32864
refl 26
law 32866
subst 32863 26 32861 32865 32867
= 32835 113
refl 20
law 32870
subst 32869 8 13 26638 32871
subst 32836 32861 26 32868 32872
subst 32838 20 26 32873 32853
gen 32874
gen 32875
gen 32876
mp 30 32860 32877
intro 32878
+ 18 193
+ 17 31411
= 32880 32881
imp 21 32882
all 32883
+ 8 0
+ 5 5461
= 32885 32886
ind 21
+ 18 0
= 32889 1
= 1 5463
refl 5461
law 32892
subst 32891 5461 1 5467 32893
subst 13609 1 5461 32894 17338
add0 8
law 32896
subst 32890 8 32886 32895 32897
mp 32887 32888 32898
+ 2157 6
= 32900 1
s 19
s 32837
= 32903 1
s 20
s 32835
= 32906 1
+ 17 9
+ 112 31424
= 32909 113
refl 32908
law 32911
subst 32910 9 31411 31432 32912
= 1 32909
addS 17 8
law 32915
subst 32914 32908 32905 32916 32912
subst 32907 32908 32881 32913 32917
= 32903 193
refl 32902
law 32920
subst 32919 19 20 3655 32921
subst 32904 32905 32881 32918 32922
addS 18 1
law 32924
subst 32901 32902 32881 32923 32925
intro 32926
gen 32927
mp 32884 32899 32928
gen 32929
gen 32930
mp 24 32879 32931
intro 32932
= 31411 28802
imp 14 32934
all 32935
= 5461 2
ind 14
= 1 21913
refl 2
law 32940
subst 32939 2 1 32374 32941
subst 22312 1 2 32942 5467
mp 32937 32938 32943
s 13
= 1 28805
spec 11 1 3655
spec 10 5 32947
subst 32946 28802 32945 32948 28850
= 31424 193
refl 9
law 32951
subst 32950 8 13 3655 32952
subst 31425 32945 28802 32949 32953
subst 31649 9 28802 32954 31429
intro 32955
gen 32956
mp 32936 32944 32957
gen 32958
mp 16 32933 32959
intro 32960
+ 6 193
s 31411
= 32962 32963
imp 10 32964
all 32965
+ 193 0
= 32967 5462
ind 10
+ 6 0
= 32970 1
subst 31591 1 5461 32894 31613
add0 193
law 32973
subst 32971 193 5462 32972 32974
mp 32968 32969 32975
+ 168 6
= 32977 1
s 7
s 28808
= 32980 1
s 9
s 31424
= 32983 193
refl 32982
law 32985
subst 32984 9 31411 31432 32986
= 32980 193
refl 32979
law 32989
subst 32988 7 9 3655 32990
subst 32981 32982 32963 32987 32991
addS 6 1
law 32993
subst 32978 32979 32963 32992 32994
intro 32995
gen 32996
mp 32966 32976 32997
gen 32998
mp 12 32961 32999
intro 33000
+ 0 193
= 33002 193
imp 3 33003
all 33004
+ 0 0
= 33006 0
ind 3
mp 33007 33008 17395
+ 0 6
= 33010 1
s 2
s 21913
= 33013 193
refl 33012
law 33015
subst 33014 2 1 3655 33016
addS 0 1
law 33018
subst 33011 33012 193 33017 33019
intro 33020
gen 33021
mp 33005 33009 33022
mp 4 33001 33023"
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
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ n1))) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + (Nat.succ n1)))) → ((((∀ n7 : Nat, ((((n0 + (Nat.succ n1)) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((Nat.succ n1) + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ n1)))) → (((Nat.succ 0) + n6) = (n0 + (Nat.succ n1)))) ∧ ((∃ n7 : Nat, (((n0 + (Nat.succ n1)) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((Nat.succ n1) + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n1))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
