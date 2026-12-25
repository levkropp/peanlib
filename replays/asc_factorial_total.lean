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
imp 287 9
all 288
imp 289 9
all 290
all 291"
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
hyp
spec 888 1 2103
+ 590 583
= 302 2105
imp 2106 89
all 2107
imp 2108 89
+ 583 435
= 302 2110
imp 2109 2111
+ 2105 1
= 2113 51
imp 2114 89
all 2115
imp 2116 89
imp 2117 191
imp 2118 89
imp 2112 2119
imp 2120 89
= 7 583
imp 2122 89
all 2123
imp 2124 89
imp 2125 1471
= 1114 5
imp 2127 89
all 2128
imp 2129 89
= 1119 127
imp 1194 1554
imp 2132 89
imp 2133 89
imp 1268 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2130 2151
imp 2152 89
imp 2126 2153
imp 2154 89
imp 2155 89
imp 2121 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 17 59
imp 2162 89
imp 2161 2163
imp 2164 89
imp 2165 89
imp 975 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 302 1696
imp 2178 89
all 2179
imp 2180 89
imp 2181 2053
+ 1696 1
= 2183 51
imp 2184 89
all 2185
imp 2186 89
imp 2187 191
imp 2188 89
imp 2182 2189
imp 2190 89
= 7 127
imp 2192 89
all 2193
imp 2194 89
imp 2195 1471
= 1477 127
imp 1268 1557
imp 2198 89
imp 2199 89
imp 2197 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 706 2214
imp 2215 89
imp 2196 2216
imp 2217 89
imp 2218 89
imp 2191 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
= 302 1781
imp 2227 89
all 2228
imp 2229 89
+ 435 17
= 302 2231
imp 2230 2232
+ 1781 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 2092
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
spec 2101 17 2103
spec 2250 5 2251
+ 761 590
= 302 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2106
+ 2253 1
= 2259 51
imp 2260 89
all 2261
imp 2262 89
imp 2263 191
imp 2264 89
imp 2258 2265
imp 2266 89
= 7 590
imp 2268 89
all 2269
imp 2270 89
imp 2271 1471
+ 590 1
= 2273 5
imp 2274 89
all 2275
imp 2276 89
+ 904 112
= 2278 127
= 633 1132
imp 2280 89
all 2281
imp 2282 89
+ 1137 127
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 2291 89
imp 1128 2292
imp 2293 89
imp 2294 89
imp 247 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 1554
imp 2304 89
imp 2305 89
imp 1268 2306
imp 2307 89
imp 2308 89
imp 2279 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2277 2323
imp 2324 89
imp 2272 2325
imp 2326 89
imp 2327 89
imp 2267 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 2163
imp 2334 89
imp 2335 89
imp 1104 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 419 59
imp 2348 89
imp 2161 2349
imp 2350 89
imp 2351 89
imp 975 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
spec 2345 59 2103
= 912 984
imp 2362 89
all 2363
imp 2364 89
+ 989 435
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 89
imp 982 2374
imp 2375 89
imp 2376 89
imp 247 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2111 89
all 2386
imp 2387 89
imp 2388 2178
+ 2110 1
= 2390 51
imp 2391 89
all 2392
imp 2393 89
imp 2394 191
imp 2395 89
imp 2389 2396
imp 2397 89
= 7 435
imp 2399 89
all 2400
imp 2401 89
imp 2402 1471
+ 435 1
= 2404 5
imp 2405 89
all 2406
imp 2407 89
+ 761 112
= 2409 127
= 633 1488
imp 2411 89
all 2412
imp 2413 89
+ 1493 127
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
imp 2422 89
imp 1485 2423
imp 2424 89
imp 2425 89
imp 247 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 1554
imp 2435 89
imp 2436 89
imp 1268 2437
imp 2438 89
imp 2439 89
imp 2410 2440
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
imp 2451 89
all 2452
imp 2453 89
imp 2408 2454
imp 2455 89
imp 2403 2456
imp 2457 89
imp 2458 89
imp 2398 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
= 69 70
imp 2465 89
imp 2464 2466
imp 2467 89
imp 2468 89
imp 2385 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
spec 2358 5 2103
= 59 59
imp 2476 89
imp 2224 2477
imp 2478 89
imp 2479 89
imp 1447 2480
imp 2481 89
spec 2472 1 2103
mp 1447 2103 2103
mp 2224 2103 2103
refl 59
law 2486
mp 2476 2485 2487
intro 2488
mp 2479 2484 2489
intro 2490
mp 2482 2483 2491
intro 2492
mp 2474 2475 2493
intro 2494
mp 2360 2361 2495
intro 2496
mp 2347 2103 2497
intro 2498
gen 2499
mp 2226 2252 2500
intro 2501
dne 2502
mp 2177 2103 2503
intro 2504
gen 2505
mp 887 2104 2506
intro 2507
dne 2508
gen 2509
gen 2510
intro 2511
imp 2058 89
all 2513
imp 2514 89
= 302 18
imp 2515 2516
+ 2057 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 191
imp 2523 89
imp 2517 2524
imp 2525 89
imp 2526 89
all 2527
= 25 902
imp 2529 89
all 2530
imp 2531 89
= 8 2057
imp 2532 2533
= 2060 17
imp 2535 89
all 2536
imp 2537 89
imp 2538 191
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
spec 898 8 2103
spec 2545 51 2546
imp 2226 89
imp 811 191
= 1781 435
imp 940 1858
imp 2551 89
imp 2552 89
imp 2550 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 117 2567
imp 2568 89
imp 2549 2569
imp 2570 89
imp 2571 89
all 2572
spec 2051 1 2103
spec 2050 5 2574
imp 2464 89
all 2576
imp 2577 89
spec 2576 1 2103
+ 51 5
= 2580 2057
imp 2056 2581
imp 2064 1471
imp 2583 89
imp 2582 2584
imp 2585 89
imp 2586 2572
imp 2587 89
spec 2222 5 2103
mp 2586 2103 2103
mp 2571 2590 2103
intro 2591
mp 2588 2589 2592
intro 2593
mp 2224 2579 2594
intro 2595
mp 2578 2103 2596
intro 2597
gen 2598
mp 2573 2575 2599
intro 2600
dne 2601
mp 2548 2103 2602
intro 2603
gen 2604
mp 2528 2547 2605
intro 2606
dne 2607
gen 2608
gen 2609
mp 2102 2512 2610
intro 2611
s 369
+ 2613 1
= 2614 17
imp 2615 89
all 2616
imp 2617 89
imp 2618 191
= 25 369
imp 2620 89
all 2621
imp 2622 89
= 1043 844
= 912 1933
imp 2625 89
all 2626
imp 2627 89
+ 1938 435
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 2636 89
imp 1930 2637
imp 2638 89
imp 2639 89
imp 247 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 1745
imp 2649 89
imp 2650 89
imp 2624 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2623 2665
imp 2666 89
imp 2619 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
all 2672
imp 2051 2673
all 2674
imp 311 191
= 25 0
imp 2677 89
all 2678
imp 2679 89
= 1043 0
= 912 234
imp 2682 89
all 2683
imp 2684 89
+ 239 435
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 2693 89
imp 289 2694
imp 2695 89
imp 2696 89
imp 247 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 1745
imp 2706 89
imp 2707 89
imp 2681 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2680 2722
imp 2723 89
imp 2676 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
all 2729
ind 2051
imp 315 900
imp 216 89
all 2733
imp 2734 89
= 902 0
imp 2705 1018
imp 2737 89
imp 2738 89
imp 2736 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2735 2753
imp 2754 89
imp 2732 2755
imp 2756 89
spec 2727 0 2103
imp 315 2757
spec 1041 0 2103
spec 2759 1 2760
= 0 1
imp 2762 89
imp 2763 315
imp 97 2764
spec 210 0 2103
spec 2765 1 2766
spec 97 1 2103
mp 97 2767 2768
refl 0
law 2770
subst 191 0 1 2103 2771
mp 191 2103 2772
intro 2773
mp 2763 2769 2774
mp 315 2761 2775
mp 2757 2758 2776
intro 2777
mp 2729 2103 2778
intro 2779
imp 315 1241
imp 2705 1890
imp 2782 89
imp 2783 89
imp 2736 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2735 2798
imp 2799 89
imp 2781 2800
imp 2801 89
spec 2727 51 2103
= 1 5
refl 1
law 2805
subst 2804 1 0 2103 2806
spec 1322 0 2103
subst 2802 0 1 2807 2808
mp 2802 2803 2809
intro 2810
mp 2729 2103 2811
intro 2812
mp 192 2780 2813
intro 2814
dne 2815
gen 2816
mp 2730 2731 2817
spec 198 1 2103
mp 192 2819 2103
= 1983 112
imp 2821 89
all 2822
imp 2823 89
imp 2824 191
= 113 632
imp 2826 89
all 2827
imp 2828 89
= 1781 948
imp 2017 1858
imp 2831 89
imp 2832 89
imp 2830 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2829 2847
imp 2848 89
imp 2825 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 633 17
imp 2855 89
all 2856
imp 2857 89
imp 2858 191
= 25 127
imp 2860 89
all 2861
imp 2862 89
= 1043 590
imp 1806 1745
imp 2865 89
imp 2866 89
imp 2864 2867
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
imp 2878 89
all 2879
imp 2880 89
imp 2863 2881
imp 2882 89
imp 2859 2883
imp 2884 89
imp 2885 89
all 2886
= 912 17
imp 2888 89
all 2889
imp 2890 89
imp 2891 191
= 25 435
imp 2893 89
all 2894
imp 2895 89
= 1043 761
imp 1513 1745
imp 2898 89
imp 2899 89
imp 2897 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2896 2914
imp 2915 89
imp 2892 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
spec 2921 1 2103
= 1654 127
imp 2923 89
all 2924
imp 2925 89
imp 2926 191
= 128 634
imp 2928 89
all 2929
imp 2930 89
= 1477 913
imp 1548 1628
imp 2933 89
imp 2934 89
imp 1695 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2931 2952
imp 2953 89
imp 2927 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
= 912 369
imp 2960 89
all 2961
imp 2962 89
imp 2963 191
= 736 435
imp 2965 89
all 2966
imp 2967 89
= 1922 761
imp 1513 1961
imp 2970 89
imp 2971 89
imp 2969 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2968 2986
imp 2987 89
imp 2964 2988
imp 2989 89
imp 2990 89
all 2991
+ 844 1
= 2993 17
imp 2994 89
all 2995
imp 2996 89
imp 2997 191
= 25 583
imp 2999 89
all 3000
imp 3001 89
= 1043 794
= 912 1169
imp 3004 89
all 3005
imp 3006 89
+ 1174 435
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 3015 89
imp 1165 3016
imp 3017 89
imp 3018 89
imp 247 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 1745
imp 3028 89
imp 3029 89
imp 3003 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3002 3044
imp 3045 89
imp 2998 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
spec 3051 6 2103
s 844
+ 3053 1
= 3054 435
imp 3055 89
all 3056
imp 3057 89
imp 3058 191
= 2404 844
imp 3060 89
all 3061
imp 3062 89
= 2409 1053
s 1158
= 169 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 286
all 3070
all 3071
s 1167
* 3073 5
s 3074
= 912 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 435
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3072 3089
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
imp 2434 1628
imp 3101 89
imp 3102 89
imp 3100 3103
imp 3104 89
imp 3105 89
imp 3064 3106
imp 3107 89
imp 3108 89
all 3109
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
imp 3063 3120
imp 3121 89
imp 3059 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2926 216
imp 1548 1702
imp 3129 89
imp 3130 89
imp 1695 3131
imp 3132 89
imp 3133 89
imp 2932 3134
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
imp 2931 3148
imp 3149 89
imp 3128 3150
imp 3151 89
spec 3125 8 2103
= 3054 5
imp 3154 89
all 3155
imp 3156 89
= 18 0
imp 3157 3158
= 8 844
imp 3160 89
all 3161
imp 3162 89
= 902 1053
* 59 2110
= 3165 17
imp 3166 89
imp 1009 3167
imp 3168 89
imp 3169 89
imp 975 3170
imp 3171 89
imp 3172 89
imp 3100 3173
imp 3174 89
imp 3175 89
imp 3164 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3163 3190
imp 3191 89
imp 3159 3192
imp 3193 89
= 1 127
refl 112
law 3196
subst 3195 112 168 2103 3197
= 912 112
imp 3199 89
all 3200
imp 3201 89
imp 3202 1471
= 113 435
imp 3204 89
all 3205
imp 3206 89
= 1781 761
imp 1513 1833
imp 3209 89
imp 3210 89
imp 3208 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3207 3225
imp 3226 89
imp 3203 3227
imp 3228 89
= 2993 127
imp 3230 89
all 3231
imp 3232 89
= 17 0
imp 3233 3234
= 128 583
imp 3236 89
all 3237
imp 3238 89
= 1477 794
* 59 583
= 3241 17
imp 3242 89
imp 1009 3243
imp 3244 89
imp 3245 89
imp 1548 3246
imp 3247 89
imp 3248 89
imp 3027 3249
imp 3250 89
imp 3251 89
imp 3240 3252
imp 3253 89
imp 3254 89
all 3255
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
imp 3239 3266
imp 3267 89
imp 3235 3268
imp 3269 89
= 2993 632
imp 3271 89
all 3272
imp 3273 89
imp 3274 191
= 633 583
imp 3276 89
all 3277
imp 3278 89
= 1588 794
imp 3027 1631
imp 3281 89
imp 3282 89
imp 3280 3283
imp 3284 89
imp 3285 89
all 3286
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
imp 3279 3297
imp 3298 89
imp 3275 3299
imp 3300 89
= 3054 632
imp 3302 89
all 3303
imp 3304 89
imp 3305 2677
= 633 844
imp 3307 89
all 3308
imp 3309 89
= 1588 1053
+ 583 127
* 59 3312
= 3313 17
imp 3314 89
imp 1009 3315
imp 3316 89
imp 3317 89
imp 1624 3318
imp 3319 89
imp 3320 89
imp 3100 3321
imp 3322 89
imp 3323 89
imp 3311 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3310 3338
imp 3339 89
imp 3306 3340
imp 3341 89
imp 3301 3342
imp 3270 3343
= 1107 435
imp 3345 89
all 3346
imp 3347 89
imp 3348 1471
= 2404 590
imp 3350 89
all 3351
imp 3352 89
= 2409 904
imp 1157 2437
imp 3355 89
imp 3356 89
imp 3354 3357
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
imp 3368 89
all 3369
imp 3370 89
imp 3353 3371
imp 3372 89
imp 3349 3373
imp 3374 89
= 1107 634
imp 3376 89
all 3377
imp 3378 89
imp 3379 191
= 912 590
imp 3381 89
all 3382
imp 3383 89
+ 913 112
= 3385 904
= 633 1670
imp 3387 89
all 3388
imp 3389 89
+ 1675 127
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3390 3396
imp 3397 89
imp 3398 89
imp 1667 3399
imp 3400 89
imp 3401 89
imp 247 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 1628
imp 3411 89
imp 3412 89
imp 1157 3413
imp 3414 89
imp 3415 89
imp 3386 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3384 3430
imp 3431 89
imp 3380 3432
imp 3433 89
s 948
+ 3435 1
= 3436 634
imp 3437 89
all 3438
imp 3439 89
imp 3440 216
= 912 948
imp 3442 89
all 3443
imp 3444 89
= 3385 1521
s 1121
= 169 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 286
all 3452
all 3453
s 1130
* 3455 5
s 3456
= 912 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 435
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
imp 3470 89
imp 3454 3471
imp 3472 89
imp 3473 89
imp 247 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3410 1702
imp 3483 89
imp 3484 89
imp 3482 3485
imp 3486 89
imp 3487 89
imp 3446 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3445 3502
imp 3503 89
imp 3441 3504
imp 3505 89
imp 3434 3506
imp 3375 3507
all 3508
+ 913 1
= 3510 112
imp 3511 89
all 3512
imp 3513 89
imp 3514 1471
= 113 761
imp 3516 89
all 3517
imp 3518 89
= 1781 1045
v n16
= 169 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 286
all 3526
all 3527
* 3065 5
s 3529
= 912 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 435
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 89
imp 3528 3544
imp 3545 89
imp 3546 89
imp 247 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 1833
imp 3556 89
imp 3557 89
imp 3520 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3519 3572
imp 3573 89
imp 3515 3574
imp 3575 89
= 3510 369
imp 3577 89
all 3578
imp 3579 89
imp 3580 191
= 736 761
imp 3582 89
all 3583
imp 3584 89
= 1922 1045
imp 3555 1961
imp 3587 89
imp 3588 89
imp 3586 3589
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
imp 3600 89
all 3601
imp 3602 89
imp 3585 3603
imp 3604 89
imp 3581 3605
imp 3606 89
s 913
+ 3608 1
= 3609 369
imp 3610 89
all 3611
imp 3612 89
imp 3613 216
= 736 913
imp 3615 89
all 3616
imp 3617 89
= 1922 1486
s 3521
= 169 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 286
all 3625
all 3626
s 3065
* 3628 5
s 3629
= 912 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 435
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 3627 3644
imp 3645 89
imp 3646 89
imp 247 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 2020
imp 3656 89
imp 3657 89
imp 3619 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3618 3672
imp 3673 89
imp 3614 3674
imp 3675 89
imp 3607 3676
imp 3576 3677
all 3678
all 3679
spec 2046 127 2103
spec 3680 17 3681
spec 3509 5 3682
spec 3344 1 3683
mp 3229 3684 2103
mp 2990 3685 2103
subst 3194 168 112 3198 3686
mp 3152 3153 3687
intro 3688
mp 3127 2103 3689
intro 3690
gen 3691
mp 2992 3052 3692
intro 3693
dne 3694
mp 2959 2103 3695
intro 3696
gen 3697
mp 2887 2922 3698
intro 3699
dne 3700
mp 2854 2103 3701
intro 3702
gen 3703
mp 196 2820 3704
intro 3705
dne 3706
mp 2672 2103 3707
intro 3708
+ 270 1
= 3710 5
imp 3711 89
all 3712
imp 3713 89
imp 3714 1241
= 8 168
imp 3716 89
all 3717
imp 3718 89
= 902 634
= 169 1521
imp 3721 89
all 3722
imp 3723 89
imp 3724 286
all 3725
all 3726
* 3608 5
s 3728
= 912 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 435
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3742 89
imp 3727 3743
imp 3744 89
imp 3745 89
imp 247 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 1890
imp 3755 89
imp 3756 89
imp 3720 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3719 3771
imp 3772 89
imp 3715 3773
imp 3774 89
spec 2670 51 2103
= 2614 5
imp 3777 89
all 3778
imp 3779 89
imp 3780 1241
= 8 369
imp 3782 89
all 3783
imp 3784 89
= 902 844
imp 2648 1890
imp 3787 89
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3785 3803
imp 3804 89
imp 3781 3805
imp 3806 89
spec 1322 6 2103
subst 3807 0 1 2807 3808
mp 3775 3776 3809
intro 3810
mp 2672 2103 3811
intro 3812
mp 192 3709 3813
intro 3814
dne 3815
gen 3816
intro 3817
gen 3818
mp 2675 2818 3819
mp 2052 2612 3820
intro 3821
imp 1775 89
= 112 17
imp 3824 89
= 17 112
imp 3826 89
= 112 1
imp 3828 89
= 633 5
imp 3830 89
all 3831
imp 3832 89
imp 3829 3833
imp 706 3834
spec 210 17 2103
spec 3835 112 3836
= 912 5
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
= 8 435
imp 3843 89
all 3844
imp 3845 89
imp 3842 3846
spec 1326 112 2103
spec 3847 17 3848
mp 3823 3849 2103
mp 1780 3837 3850
= 1 112
refl 17
law 3853
subst 3852 17 112 2103 3854
mp 3824 2103 3855
intro 3856
mp 3827 3851 3857
imp 1658 3158
imp 1624 3170
imp 3860 89
imp 3861 89
imp 1695 3862
imp 3863 89
imp 3864 89
imp 1660 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 638 3879
imp 3880 89
imp 3859 3881
imp 3882 89
imp 1582 1471
imp 1624 1554
imp 3885 89
imp 3886 89
imp 1513 3887
imp 3888 89
imp 3889 89
imp 1589 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 1587 3904
imp 3905 89
imp 3884 3906
imp 3907 89
imp 1470 3234
imp 1513 3249
imp 3910 89
imp 3911 89
imp 1478 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 1476 3926
imp 3927 89
imp 3909 3928
imp 3929 89
+ 632 5
= 3931 435
= 2993 435
imp 3933 89
all 3934
imp 3935 89
= 112 0
imp 3936 3937
= 2404 583
imp 3939 89
all 3940
imp 3941 89
= 2409 794
* 59 590
= 3944 17
imp 3945 89
imp 1009 3946
imp 3947 89
imp 3948 89
imp 2434 3949
imp 3950 89
imp 3951 89
imp 3027 3952
imp 3953 89
imp 3954 89
imp 3943 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3942 3969
imp 3970 89
imp 3938 3971
imp 3972 89
= 2993 634
imp 3974 89
all 3975
imp 3976 89
imp 3977 191
= 912 583
imp 3979 89
all 3980
imp 3981 89
= 3385 794
imp 3027 3413
imp 3984 89
imp 3985 89
imp 3983 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 3982 4000
imp 4001 89
imp 3978 4002
imp 4003 89
= 3054 634
imp 4005 89
all 4006
imp 4007 89
= 113 0
imp 4008 4009
= 912 844
imp 4011 89
all 4012
imp 4013 89
= 3385 1053
+ 590 127
* 59 4016
= 4017 17
imp 4018 89
imp 1009 4019
imp 4020 89
imp 4021 89
imp 3410 4022
imp 4023 89
imp 4024 89
imp 3100 4025
imp 4026 89
imp 4027 89
imp 4015 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4014 4042
imp 4043 89
imp 4010 4044
imp 4045 89
imp 4004 4046
imp 3973 4047
imp 3932 4048
+ 634 17
= 4050 583
imp 1111 1471
imp 1157 2134
imp 4053 89
imp 4054 89
imp 1120 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 1118 4069
imp 4070 89
imp 4052 4071
imp 4072 89
= 1107 844
imp 4074 89
all 4075
imp 4076 89
imp 4077 191
= 2993 590
imp 4079 89
all 4080
imp 4081 89
+ 1053 112
= 4083 904
= 633 3075
imp 4085 89
all 4086
imp 4087 89
+ 3080 127
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 3072 4097
imp 4098 89
imp 4099 89
imp 247 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 1628
imp 4109 89
imp 4110 89
imp 1157 4111
imp 4112 89
imp 4113 89
imp 4084 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4082 4128
imp 4129 89
imp 4078 4130
imp 4131 89
= 3436 844
imp 4133 89
all 4134
imp 4135 89
imp 4136 216
= 2993 948
imp 4138 89
all 4139
imp 4140 89
= 4083 1521
imp 4108 1702
imp 4143 89
imp 4144 89
imp 3482 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4141 4162
imp 4163 89
imp 4137 4164
imp 4165 89
imp 4132 4166
imp 4073 4167
imp 4051 4168
all 4169
+ 844 17
= 4171 590
= 3510 590
imp 4173 89
all 4174
imp 4175 89
imp 4176 1471
= 2273 761
imp 4178 89
all 4179
imp 4180 89
= 2278 1045
imp 3555 2306
imp 4183 89
imp 4184 89
imp 4182 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4181 4199
imp 4200 89
imp 4177 4201
imp 4202 89
= 3510 948
imp 4204 89
all 4205
imp 4206 89
imp 4207 191
= 1107 761
imp 4209 89
all 4210
imp 4211 89
+ 1521 112
= 4213 1045
= 633 3457
imp 4215 89
all 4216
imp 4217 89
+ 3462 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 3454 4227
imp 4228 89
imp 4229 89
imp 247 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 1628
imp 4239 89
imp 4240 89
imp 3555 4241
imp 4242 89
imp 4243 89
imp 4214 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4212 4258
imp 4259 89
imp 4208 4260
imp 4261 89
= 3609 948
imp 4263 89
all 4264
imp 4265 89
imp 4266 216
= 1107 913
imp 4268 89
all 4269
imp 4270 89
= 4213 1486
imp 4238 1702
imp 4273 89
imp 4274 89
imp 3655 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4271 4292
imp 4293 89
imp 4267 4294
imp 4295 89
imp 4262 4296
imp 4203 4297
imp 4172 4298
all 4299
all 4300
= 1465 761
+ 1053 1
= 4303 127
imp 4304 89
all 4305
imp 4306 89
imp 4307 1471
= 128 794
imp 4309 89
all 4310
imp 4311 89
= 1477 1166
v n17
= 169 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 286
all 4319
all 4320
* 3447 5
s 4322
= 912 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 435
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 89
imp 4321 4337
imp 4338 89
imp 4339 89
imp 247 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 1557
imp 4349 89
imp 4350 89
imp 4313 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4312 4365
imp 4366 89
imp 4308 4367
imp 4368 89
= 4303 632
imp 4370 89
all 4371
imp 4372 89
imp 4373 191
= 633 794
imp 4375 89
all 4376
imp 4377 89
= 1588 1166
imp 4348 1631
imp 4380 89
imp 4381 89
imp 4379 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4378 4396
imp 4397 89
imp 4374 4398
imp 4399 89
+ 1931 1
= 4401 632
imp 4402 89
all 4403
imp 4404 89
imp 4405 216
= 633 1053
imp 4407 89
all 4408
imp 4409 89
= 1588 1167
s 4314
= 169 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 286
all 4417
all 4418
s 3447
* 4420 5
s 4421
= 912 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 435
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4419 4436
imp 4437 89
imp 4438 89
imp 247 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 1705
imp 4448 89
imp 4449 89
imp 4411 4450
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
imp 4410 4464
imp 4465 89
imp 4406 4466
imp 4467 89
imp 4400 4468
imp 4369 4469
imp 4302 4470
all 4471
all 4472
all 4473
spec 1733 127 2103
spec 4474 112 4475
spec 4301 1 4476
spec 4170 17 4477
spec 4049 5 4478
mp 1918 4479 2103
mp 3930 4480 2103
mp 3908 4481 2103
mp 3883 2103 4482
intro 4483
gen 4484
mp 1920 3858 4485
intro 4486
dne 4487
mp 2041 2103 4488
intro 4489
imp 1658 191
imp 1695 1631
imp 4492 89
imp 4493 89
imp 1660 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 638 4508
imp 4509 89
imp 4491 4510
imp 4511 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 4516 89
all 4517
imp 4518 89
imp 4519 1241
= 113 112
imp 4521 89
all 4522
imp 4523 89
= 1781 583
imp 1830 1298
imp 4526 89
imp 4527 89
imp 1080 4528
imp 4529 89
imp 4530 89
imp 4525 4531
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
imp 4542 89
all 4543
imp 4544 89
imp 4524 4545
imp 4546 89
imp 4520 4547
imp 4548 89
imp 4519 1471
imp 1080 1833
imp 4551 89
imp 4552 89
imp 4525 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4524 4567
imp 4568 89
imp 4550 4569
imp 4570 89
= 633 127
imp 4572 89
all 4573
imp 4574 89
imp 4575 3234
= 128 127
imp 4577 89
all 4578
imp 4579 89
= 1477 590
imp 1806 3249
imp 4582 89
imp 4583 89
imp 4581 4584
imp 4585 89
imp 4586 89
all 4587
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
imp 4580 4598
imp 4599 89
imp 4576 4600
imp 4601 89
imp 4575 191
imp 1806 2935
imp 4604 89
imp 4605 89
imp 4581 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4580 4620
imp 4621 89
imp 4603 4622
imp 4623 89
= 17 1
imp 4624 4625
imp 4602 4626
= 912 435
imp 4628 89
all 4629
imp 4630 89
imp 4631 1471
= 2404 435
imp 4633 89
all 4634
imp 4635 89
= 2409 761
imp 1513 2437
imp 4638 89
imp 4639 89
imp 4637 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4636 4654
imp 4655 89
imp 4632 4656
imp 4657 89
imp 4631 191
imp 1513 3103
imp 4660 89
imp 4661 89
imp 4637 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4636 4676
imp 4677 89
imp 4659 4678
imp 4679 89
imp 4680 104
imp 4658 4681
all 4682
= 2993 112
imp 4684 89
all 4685
imp 4686 89
imp 4687 1471
= 113 583
imp 4689 89
all 4690
imp 4691 89
= 1781 794
imp 3027 1833
imp 4694 89
imp 4695 89
imp 4693 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4692 4710
imp 4711 89
imp 4688 4712
imp 4713 89
imp 4687 191
imp 3027 1858
imp 4716 89
imp 4717 89
imp 4693 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4692 4732
imp 4733 89
imp 4715 4734
imp 4735 89
imp 4736 104
imp 4714 4737
all 4738
all 4739
spec 1884 17 2103
spec 4740 17 4741
spec 4683 5 4742
spec 4627 51 4743
imp 2195 3234
imp 1268 3249
imp 4746 89
imp 4747 89
imp 2197 4748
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
imp 706 4762
imp 4763 89
imp 4745 4764
imp 4765 89
subst 4766 112 17 2103 2103
mp 4571 4744 4767
spec 1911 17 2103
mp 4549 4768 4769
refl 5
law 4771
subst 4515 5 51 4770 4772
= 302 51
imp 1652 191
imp 1582 4775
imp 3048 191
imp 2997 4777
all 4778
spec 1770 112 2103
spec 4779 168 4780
spec 4776 1 4781
= 7 632
imp 4783 89
all 4784
imp 4785 89
subst 3195 112 17 2103 3197
spec 92 168 2103
subst 4786 17 112 4787 4788
mp 1916 4782 4789
mp 1982 4790 2103
subst 2804 1 0 4791 2806
add0 51
law 4793
subst 4774 0 1 4792 4794
subst 4514 51 5 4773 4795
refl 8
law 4797
subst 4513 8 51 4796 4798
imp 4786 1241
= 1588 127
imp 1624 1298
imp 4802 89
imp 4803 89
imp 1268 4804
imp 4805 89
imp 4806 89
imp 4801 4807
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
imp 4818 89
all 4819
imp 4820 89
imp 3833 4821
imp 4822 89
imp 4800 4823
imp 4824 89
= 369 193
refl 168
law 4827
subst 4826 17 112 4787 4828
spec 1911 168 2103
subst 4825 168 369 4829 4830
subst 4512 51 8 4799 4831
mp 2041 2103 4832
intro 4833
mp 3825 4490 4834
intro 4835
dne 4836
mp 2041 2103 4837
intro 4838
= 13 0
imp 1470 191
imp 1513 2935
imp 4842 89
imp 4843 89
imp 1478 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 1476 4858
imp 4859 89
imp 4841 4860
imp 4861 89
imp 4862 191
imp 1470 4863
spec 4779 17 4780
spec 4864 5 4865
mp 1775 4866 2103
mp 1854 4867 2103
subst 4515 5 0 4868 4772
= 2 0
= 113 369
imp 4871 89
all 4872
imp 4873 89
imp 706 3841
imp 1470 4875
= 2993 5
imp 4877 89
all 4878
imp 4879 89
imp 108 4880
imp 2997 4881
all 4882
spec 125 369 2103
spec 4883 17 4884
spec 4876 168 4885
mp 1775 4886 2103
spec 102 17 2103
mp 4874 4887 4888
mp 1916 4782 4889
mp 1982 4890 2103
subst 2804 1 0 4891 2806
add0 0
law 4893
subst 4870 0 1 4892 4894
subst 4840 0 5 4869 4895
subst 4513 8 0 4896 4798
= 1654 5
imp 4898 89
all 4899
imp 4900 89
imp 4901 900
= 8 634
imp 4903 89
all 4904
imp 4905 89
= 902 913
imp 1695 1018
imp 4908 89
imp 4909 89
imp 4907 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4906 4924
imp 4925 89
imp 4902 4926
imp 4927 89
imp 4901 4928
spec 1041 369 2103
spec 4929 168 4930
= 1654 6
imp 4932 89
all 4933
imp 4934 89
imp 3841 4935
spec 175 369 2103
spec 4936 17 4937
mp 1775 4938 2103
mp 1987 4931 4939
subst 4512 0 8 4897 4940
mp 2041 2103 4941
intro 4942
mp 3823 4839 4943
intro 4944
dne 4945
intro 4946
intro 4947
gen 4948
gen 4949
gen 4950
gen 4951
mp 2047 3822 4952
intro 4953
= 169 17
imp 4955 89
all 4956
imp 4957 89
imp 4958 1241
= 25 17
imp 4960 89
all 4961
imp 4962 89
= 1043 435
imp 1104 1298
imp 4965 89
imp 4966 89
imp 940 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4963 4984
imp 4985 89
imp 4959 4986
imp 4987 89
* 52 51
= 4989 1
+ 5 0
= 4991 5
+ 17 0
= 4993 17
= 1293 5
imp 4995 4549
imp 1351 4996
imp 1447 4997
imp 1447 4998
imp 4994 4999
+ 112 0
= 5001 112
= 633 984
imp 5003 89
all 5004
imp 5005 89
+ 989 127
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5014 89
imp 982 5015
imp 5016 89
imp 5017 89
imp 247 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 4575 1241
imp 1548 1298
imp 5028 89
imp 5029 89
imp 1806 5030
imp 5031 89
imp 5032 89
imp 4581 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 4580 5047
imp 5048 89
imp 5027 5049
imp 5050 89
imp 1294 5051
imp 1351 5052
imp 5026 5053
imp 2385 5054
imp 5002 5055
all 5056
+ 127 0
= 5058 127
imp 4631 1241
imp 2434 1298
imp 5061 89
imp 5062 89
imp 1513 5063
imp 5064 89
imp 5065 89
imp 4637 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 4636 5080
imp 5081 89
imp 5060 5082
imp 5083 89
imp 1294 5084
imp 1351 5085
imp 975 5086
imp 1268 5087
imp 5059 5088
all 5089
all 5090
= 2993 583
imp 5092 89
all 5093
imp 5094 89
imp 5095 1241
= 1114 583
imp 5097 89
all 5098
imp 5099 89
= 1119 794
imp 1194 1298
imp 5102 89
imp 5103 89
imp 3027 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5100 5121
imp 5122 89
imp 5096 5123
imp 5124 89
imp 1294 5125
imp 1009 5126
imp 1104 5127
imp 940 5128
imp 4964 5129
all 5130
all 5131
all 5132
= 1107 590
imp 5134 89
all 5135
imp 5136 89
imp 5137 1112
= 2273 590
imp 5139 89
all 5140
imp 5141 89
= 2278 904
imp 2303 1200
imp 5144 89
imp 5145 89
imp 1157 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5142 5163
imp 5164 89
imp 5138 5165
imp 5166 89
imp 1106 5167
imp 1009 5168
imp 1830 5169
imp 1080 5170
imp 4525 5171
all 5172
all 5173
all 5174
all 5175
= 3510 583
imp 5177 89
all 5178
imp 5179 89
imp 5180 1112
= 1114 761
imp 5182 89
all 5183
imp 5184 89
= 1119 1045
imp 3555 1203
imp 5187 89
imp 5188 89
imp 5186 5189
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
imp 5200 89
all 5201
imp 5202 89
imp 5185 5203
imp 5204 89
imp 5181 5205
imp 5206 89
imp 1106 5207
imp 1009 5208
imp 1104 5209
imp 1806 5210
imp 2864 5211
all 5212
all 5213
all 5214
all 5215
all 5216
spec 1235 5 2103
spec 5217 5 5218
spec 5176 51 5219
spec 5133 0 5220
spec 5091 1 5221
spec 5057 1 5222
spec 5000 51 5223
add0 5
law 5225
mp 4992 5224 5226
mp 843 5227 2103
mp 843 5228 2103
mp 301 5229 2103
* 5 51
* 5231 51
= 5232 1
spec 53 1 2103
= 5232 52
refl 4989
law 5236
subst 5235 52 1 5234 5237
subst 5233 52 1 5234 5238
mp 4990 5230 5239
mp 4988 2103 5240
intro 5241
gen 5242
mp 887 2104 5243
intro 5244
dne 5245
gen 5246
mp 1912 4954 5247
intro 5248
= 736 915
imp 5250 89
all 5251
imp 5252 89
+ 920 112
= 17 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 5261 89
imp 911 5262
imp 5263 89
imp 5264 89
imp 247 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
spec 888 127 2103
= 127 112
imp 1009 89
all 5278
spec 888 17 2103
= 435 127
= 69 193
imp 5282 89
all 5283
= 59 0
imp 5285 89
spec 198 59 2103
= 0 59
imp 315 2763
spec 189 0 2103
spec 5289 59 5290
= 302 148
imp 5292 89
all 5293
imp 5294 89
imp 315 5295
imp 564 5296
spec 322 5 2103
spec 5297 1 5298
= 736 1523
imp 5300 89
all 5301
imp 5302 89
+ 1528 112
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 1520 5312
imp 5313 89
imp 5314 89
imp 247 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 315
spec 1736 583 2103
spec 5324 5 5325
mp 1830 5326 2103
mp 311 5299 5327
= 736 950
imp 5329 89
all 5330
imp 5331 89
+ 955 112
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 89
imp 947 5341
imp 5342 89
imp 5343 89
imp 247 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 315
spec 1736 112 2103
spec 5353 1 5354
mp 1009 5355 2103
mp 315 5328 5356
mp 319 5291 5357
= 1 69
subst 5359 59 0 2103 2487
mp 5288 5358 5360
intro 5361
mp 5286 5287 5362
= 583 435
* 583 193
* 435 193
= 5365 5366
* 590 193
= 5368 5365
= 590 583
imp 5369 5370
* 761 193
= 5372 221
= 761 5
imp 5373 5374
all 5375
spec 229 583 2103
spec 5376 435 5377
spec 5371 1 5378
* 590 1
* 583 1
= 5380 5381
* 590 419
= 5383 1
* 69 583
* 435 69
* 419 590
= 5387 1
= 127 1
* 69 435
* 419 583
= 5391 1
* 17 435
* 5 5393
* 583 419
= 1 5395
= 5395 1
* 5 17
* 435 5398
* 17 112
* 583 5400
= 5401 1
* 435 17
* 5 5403
* 583 112
* 17 5405
= 5406 70
* 1 583
= 5381 5408
spec 66 435 2103
spec 5409 17 5410
refl 5404
law 5412
subst 5407 5403 5393 5411 5413
* 5 435
* 5415 17
* 17 583
* 5417 1
* 17 5381
= 5418 5419
* 148 1
* 112 59
= 5421 5422
all 5423
spec 86 5 2103
spec 5424 435 5425
spec 5420 17 5426
* 435 5
* 5428 17
* 583 17
* 5430 112
* 1 112
= 5431 5432
spec 5409 5 5410
refl 5429
law 5435
subst 5433 5428 5415 5434 5436
= 1 5431
* 5430 1
* 583 70
= 5439 5440
* 590 5
* 5442 1
* 590 59
= 5443 5444
all 5445
spec 86 435 2103
spec 5446 5 5447
spec 5441 17 5448
subst 5438 5429 5399 5449 5436
subst 5402 5429 5416 5437 5450
subst 5402 5416 5404 5427 5451
subst 5402 5404 5394 5414 5452
= 5395 5381
= 324 5432
spec 66 17 2103
spec 5455 5 5456
refl 5386
law 5458
subst 5454 69 5398 5457 5459
subst 5397 5399 5394 5453 5460
subst 5396 5386 5394 5461 5459
* 5398 435
* 5400 1
* 17 324
= 5464 5465
spec 5424 17 5425
spec 5466 435 5467
= 5391 5408
refl 5390
law 5470
subst 5469 69 5398 5457 5471
subst 5392 5463 5394 5468 5472
subst 5392 5394 5386 5462 5473
= 1 5391
= 2993 1488
imp 5476 89
all 5477
imp 5478 89
+ 1493 583
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 1485 5488
imp 5489 89
imp 5490 89
imp 247 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 4016 761
= 4303 761
imp 5501 89
all 5502
imp 5503 89
= 435 0
imp 5504 5505
+ 761 1
= 5507 794
imp 5508 89
all 5509
imp 5510 89
+ 1045 112
= 5512 1166
= 633 3530
imp 5514 89
all 5515
imp 5516 89
+ 3535 127
= 17 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 89
imp 3528 5526
imp 5527 89
imp 5528 89
imp 247 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
* 59 794
= 5538 17
imp 5539 89
imp 1009 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 89
imp 4348 5546
imp 5547 89
imp 5548 89
imp 5513 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5511 5563
imp 5564 89
imp 5506 5565
imp 5566 89
+ 1521 1
= 5568 794
imp 5569 89
all 5570
imp 5571 89
= 583 0
imp 5572 5573
+ 794 1
= 5575 904
imp 5576 89
all 5577
imp 5578 89
+ 1166 112
= 5580 1129
v n18
= 169 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 286
all 5587
all 5588
* 3620 5
s 5590
= 912 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 435
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5589 5605
imp 5606 89
imp 5607 89
imp 247 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
= 633 4323
imp 5617 89
all 5618
imp 5619 89
+ 4328 127
= 17 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5620 5626
imp 5627 89
imp 5628 89
imp 4321 5629
imp 5630 89
imp 5631 89
imp 247 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
* 59 904
= 5641 17
imp 5642 89
imp 1009 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 5616 5649
imp 5650 89
imp 5651 89
imp 5581 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5579 5666
imp 5667 89
imp 5574 5668
imp 5669 89
+ 761 435
= 5671 794
= 1107 1169
imp 5673 89
all 5674
imp 5675 89
+ 1174 590
= 17 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5676 5682
imp 5683 89
imp 5684 89
imp 1165 5685
imp 5686 89
imp 5687 89
imp 247 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
* 324 583
= 5697 127
imp 5273 5698
imp 5499 5699
imp 5696 5700
imp 5672 5701
imp 5670 5702
+ 1486 1
= 5704 904
imp 5705 89
all 5706
imp 5707 89
= 590 0
imp 5708 5709
+ 904 1
= 5711 1045
imp 5712 89
all 5713
imp 5714 89
+ 1129 112
= 5716 1158
v n19
= 169 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 286
all 5723
all 5724
* 4412 5
s 5726
= 912 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 435
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 89
imp 5725 5741
imp 5742 89
imp 5743 89
imp 247 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 633 5591
imp 5753 89
all 5754
imp 5755 89
+ 5596 127
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5589 5765
imp 5766 89
imp 5767 89
imp 247 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
* 59 1045
= 5777 17
imp 5778 89
imp 1009 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 89
imp 5752 5785
imp 5786 89
imp 5787 89
imp 5717 5788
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
imp 5715 5802
imp 5803 89
imp 5710 5804
imp 5805 89
+ 794 583
= 5807 904
= 3510 1132
imp 5809 89
all 5810
imp 5811 89
+ 1137 761
= 17 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5812 5818
imp 5819 89
imp 5820 89
imp 1128 5821
imp 5822 89
imp 5823 89
imp 247 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
= 736 1055
imp 5833 89
all 5834
imp 5835 89
+ 1060 112
= 17 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
imp 5844 89
imp 1052 5845
imp 5846 89
imp 5847 89
imp 247 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
= 3944 435
imp 5856 5857
imp 1194 5858
imp 5832 5859
imp 5808 5860
imp 5806 5861
all 5862
+ 1167 1
= 5864 1045
imp 5865 89
all 5866
imp 5867 89
= 761 0
imp 5868 5869
+ 1045 1
= 5871 1166
imp 5872 89
all 5873
imp 5874 89
+ 1158 112
= 5876 1121
v n20
= 169 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 286
all 5883
all 5884
s 5582
* 5886 5
s 5887
= 912 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 435
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 89
imp 5885 5902
imp 5903 89
imp 5904 89
imp 247 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
= 633 5727
imp 5914 89
all 5915
imp 5916 89
+ 5732 127
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
imp 5925 89
imp 5725 5926
imp 5927 89
imp 5928 89
imp 247 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
* 59 1166
= 5938 17
imp 5939 89
imp 1009 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 89
imp 5913 5946
imp 5947 89
imp 5948 89
imp 5877 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5875 5963
imp 5964 89
imp 5870 5965
imp 5966 89
+ 904 590
= 5968 1045
imp 5323 1196
imp 2303 5970
imp 3555 5971
imp 5969 5972
imp 5967 5973
all 5974
all 5975
+ 1130 1
= 5977 1166
imp 5978 89
all 5979
imp 5980 89
= 794 0
imp 5981 5982
+ 1166 1
= 5984 1129
imp 5985 89
all 5986
imp 5987 89
+ 1121 112
= 5989 3521
v n21
= 169 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 286
all 5996
all 5997
s 5718
* 5999 5
s 6000
= 912 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 435
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
imp 5998 6015
imp 6016 89
imp 6017 89
imp 247 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
= 633 5888
imp 6027 89
all 6028
imp 6029 89
+ 5893 127
= 17 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 6038 89
imp 5885 6039
imp 6040 89
imp 6041 89
imp 247 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
* 59 1129
= 6051 17
imp 6052 89
imp 1009 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 6026 6059
imp 6060 89
imp 6061 89
imp 5990 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5988 6076
imp 6077 89
imp 5983 6078
imp 6079 89
imp 1009 5539
imp 5537 6081
imp 4348 6082
imp 5513 6083
imp 6080 6084
all 6085
all 6086
all 6087
+ 3065 1
= 6089 1129
imp 6090 89
all 6091
imp 6092 89
imp 6093 1112
+ 1129 1
= 6095 1158
imp 6096 89
all 6097
imp 6098 89
+ 3521 112
= 6100 4314
v n22
= 169 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 286
all 6107
all 6108
s 5878
* 6110 5
s 6111
= 912 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 435
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 89
imp 6109 6126
imp 6127 89
imp 6128 89
imp 247 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
= 633 6001
imp 6138 89
all 6139
imp 6140 89
+ 6006 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
imp 5998 6150
imp 6151 89
imp 6152 89
imp 247 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 1200
imp 6162 89
imp 6163 89
imp 6137 6164
imp 6165 89
imp 6166 89
imp 6101 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6099 6181
imp 6182 89
imp 6094 6183
imp 6184 89
imp 5640 1453
imp 5616 6186
imp 5581 6187
imp 6185 6188
all 6189
all 6190
all 6191
all 6192
+ 3447 1
= 6194 583
imp 6195 89
all 6196
imp 6197 89
imp 6198 1112
= 1114 1121
imp 6200 89
all 6201
imp 6202 89
= 1119 5582
v n23
= 169 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 286
all 6210
all 6211
s 5991
* 6213 5
s 6214
= 912 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 435
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
imp 6228 89
imp 6212 6229
imp 6230 89
imp 6231 89
imp 247 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 1203
imp 6241 89
imp 6242 89
imp 6204 6243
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
imp 6203 6257
imp 6258 89
imp 6199 6259
imp 6260 89
= 1043 1158
imp 5752 1454
imp 6262 6263
imp 6261 6264
all 6265
all 6266
all 6267
all 6268
all 6269
spec 1463 761 2103
spec 6270 590 6271
spec 6193 435 6272
spec 6088 127 6273
spec 5976 112 6274
spec 5863 17 6275
spec 5703 5 6276
mp 5567 6277 2103
mp 5500 6278 2103
mp 5499 6279 2103
mp 1806 6280 2103
mp 975 6281 2103
subst 5475 5390 112 6282 5471
subst 5389 5390 5386 5474 6283
imp 5504 5573
imp 5537 5646
imp 6286 89
imp 6287 89
imp 4348 6288
imp 6289 89
imp 6290 89
imp 5513 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 5511 6305
imp 6306 89
imp 6285 6307
imp 6308 89
imp 5572 5709
imp 5640 5782
imp 6311 89
imp 6312 89
imp 5616 6313
imp 6314 89
imp 6315 89
imp 5581 6316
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
imp 6327 89
all 6328
imp 6329 89
imp 5579 6330
imp 6331 89
imp 6310 6332
imp 6333 89
* 324 590
= 6335 127
imp 5273 6336
imp 5499 6337
imp 5696 6338
imp 5672 6339
imp 6334 6340
imp 5708 5869
imp 5776 5943
imp 6343 89
imp 6344 89
imp 5752 6345
imp 6346 89
imp 6347 89
imp 5717 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 5715 6362
imp 6363 89
imp 6342 6364
imp 6365 89
= 1195 435
imp 5856 6367
imp 1194 6368
imp 5832 6369
imp 5808 6370
imp 6366 6371
all 6372
imp 5868 5982
imp 5937 6056
imp 6375 89
imp 6376 89
imp 5913 6377
imp 6378 89
imp 6379 89
imp 5877 6380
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
imp 5875 6394
imp 6395 89
imp 6374 6396
imp 6397 89
imp 5323 5539
imp 2303 6399
imp 3555 6400
imp 5969 6401
imp 6398 6402
all 6403
all 6404
= 904 0
imp 5981 6406
* 59 1158
= 6408 17
imp 6409 89
imp 1009 6410
imp 6411 89
imp 6412 89
imp 6050 6413
imp 6414 89
imp 6415 89
imp 6026 6416
imp 6417 89
imp 6418 89
imp 5990 6419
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
imp 5988 6433
imp 6434 89
imp 6407 6435
imp 6436 89
imp 1009 5642
imp 5537 6438
imp 4348 6439
imp 5513 6440
imp 6437 6441
all 6442
all 6443
all 6444
spec 6193 583 6272
spec 6445 127 6446
spec 6405 112 6447
spec 6373 17 6448
spec 6341 5 6449
mp 6309 6450 2103
mp 5500 6451 2103
mp 5499 6452 2103
mp 1806 6453 2103
mp 975 6454 2103
subst 5388 112 5386 6284 6455
* 5 5417
= 1 5387
* 5398 583
spec 5466 583 5467
* 1 590
= 5387 6461
refl 5385
law 6463
subst 6462 69 5398 5457 6464
subst 5388 6459 6457 6460 6465
subst 6458 5385 6457 6466 6464
* 583 5398
* 590 5400
= 6469 1
* 5 5430
* 590 112
* 17 6472
= 6473 70
= 5380 6461
spec 66 583 2103
spec 6475 17 6476
refl 6471
law 6478
subst 6474 5430 5417 6477 6479
* 5 583
* 6481 17
* 17 590
* 6483 1
* 17 5380
= 6484 6485
spec 5424 583 5425
spec 6486 17 6487
* 583 5
* 6489 17
* 590 17
* 6491 112
= 6492 5432
spec 6475 5 6476
refl 6490
law 6495
subst 6493 6489 6481 6494 6496
= 1 6492
* 6491 1
* 590 70
= 6499 6500
* 761 5
* 6502 1
* 761 59
= 6503 6504
all 6505
spec 86 583 2103
spec 6506 5 6507
spec 6501 17 6508
subst 6498 6490 6468 6509 6496
subst 6470 6490 6482 6497 6510
subst 6470 6482 6471 6488 6511
subst 6470 6471 6457 6480 6512
= 5383 5380
* 583 69
refl 6515
law 6516
subst 6514 69 5398 5457 6517
subst 5384 6468 6457 6513 6518
subst 5384 6457 5385 6467 6519
subst 5384 5385 5386 6456 6520
subst 5382 69 193 2103 6521
mp 5367 5379 6522
mp 5364 2103 6523
intro 6524
gen 6525
mp 5284 5363 6526
intro 6527
dne 6528
mp 5281 2103 6529
intro 6530
gen 6531
mp 5279 5280 6532
intro 6533
dne 6534
mp 5277 2103 6535
intro 6536
gen 6537
mp 5275 5276 6538
intro 6539
dne 6540
mp 3824 2103 6541
intro 6542
gen 6543
mp 5275 5276 6544
intro 6545
dne 6546
mp 37 2103 6547
intro 6548
gen 6549
mp 1779 3850 6550
intro 6551
dne 6552
mp 104 2103 6553
intro 6554
spec 4864 1 4865
mp 1775 6556 2103
mp 1879 6557 2103
subst 2804 1 0 6558 2806
subst 4625 0 1 6559 4868
mp 104 2103 6560
intro 6561
mp 3823 6555 6562
intro 6563
dne 6564
intro 6565
intro 6566
gen 6567
gen 6568
gen 6569
gen 6570
mp 1885 5249 6571
intro 6572
mp 1742 2103 2103
intro 6574
intro 6575
mp 1765 2103 6576
intro 6577
dne 6578
mp 1741 6579 2103
intro 6580
intro 6581
gen 6582
gen 6583
gen 6584
mp 1771 6573 6585
intro 6586
imp 1378 315
all 6588
imp 1736 6589
all 6590
imp 1351 315
all 6592
ind 1736
spec 1353 1 2103
mp 1351 6595 2103
subst 2804 1 51 6596 2806
spec 306 0 2103
subst 315 51 1 6597 6598
intro 6599
gen 6600
mp 6593 6594 6601
= 169 948
imp 6603 89
all 6604
imp 6605 89
imp 6606 286
all 6607
all 6608
* 1653 5
s 6610
= 736 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 112
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 6609 6625
imp 6626 89
imp 6627 89
imp 247 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 5 374
imp 6637 89
imp 1009 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6636 6643
spec 1422 5 2103
spec 6644 1 6645
mp 1378 6646 2103
subst 4515 5 1413 2103 4772
= 302 369
imp 6649 89
all 6650
imp 6651 89
= 302 632
imp 6653 89
all 6654
imp 6655 89
= 302 639
imp 6657 89
all 6658
imp 6659 89
imp 315 6660
imp 6656 6661
spec 322 168 2103
spec 6662 1 6663
spec 306 17 2103
mp 6652 6664 6665
imp 1009 315
spec 6667 1 2103
mp 1412 6668 2103
mp 315 6666 6669
subst 315 1413 5 6648 6670
intro 6671
mp 1414 2103 2103
intro 6673
intro 6674
mp 1416 2103 6675
intro 6676
dne 6677
mp 1414 6672 6678
intro 6679
mp 1412 2103 2103
intro 6681
intro 6682
mp 1416 2103 6683
intro 6684
dne 6685
mp 1412 6680 6686
intro 6687
mp 1417 6688 2103
mp 311 2103 6689
intro 6690
gen 6691
mp 1419 6647 6692
intro 6693
dne 6694
intro 6695
gen 6696
intro 6697
gen 6698
mp 6591 6602 6699
mp 1737 6587 6700
intro 6701
imp 4008 3158
imp 3410 3170
imp 6704 89
imp 6705 89
imp 3100 6706
imp 6707 89
imp 6708 89
imp 4015 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 4014 6723
imp 6724 89
imp 6703 6725
imp 6726 89
= 2057 0
imp 4136 6728
* 59 2105
= 6730 17
imp 6731 89
imp 1009 6732
imp 6733 89
imp 6734 89
imp 4108 6735
imp 6736 89
imp 6737 89
imp 3482 6738
imp 6739 89
imp 6740 89
imp 4142 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 4141 6755
imp 6756 89
imp 6729 6757
imp 6758 89
imp 4266 2736
* 59 2253
= 6761 17
imp 6762 89
imp 1009 6763
imp 6764 89
imp 6765 89
imp 4238 6766
imp 6767 89
imp 6768 89
imp 3655 6769
imp 6770 89
imp 6771 89
imp 4272 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 4271 6786
imp 6787 89
imp 6760 6788
imp 6789 89
* 634 1
* 983 6791
* 6792 902
* 948 17
= 6793 6794
* 913 112
s 6796
+ 6797 1
= 6798 3729
imp 6799 89
all 6800
imp 6801 89
+ 3734 6796
= 17 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
imp 6810 89
imp 3727 6811
imp 6812 89
imp 6813 89
imp 247 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
* 1053 127
s 6823
+ 6824 1
= 6825 1933
imp 6826 89
all 6827
imp 6828 89
+ 1938 6823
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6837 89
imp 1930 6838
imp 6839 89
imp 6840 89
imp 247 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
* 1521 435
s 6850
+ 6851 1
= 6852 1599
imp 6853 89
all 6854
imp 6855 89
+ 1604 6850
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 1596 6865
imp 6866 89
imp 6867 89
imp 247 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
+ 844 634
= 6877 948
+ 948 844
= 6879 913
* 1486 583
s 6881
+ 6882 1
= 6883 1670
imp 6884 89
all 6885
imp 6886 89
+ 1675 6881
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 1667 6896
imp 6897 89
imp 6898 89
imp 247 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 736 1933
imp 6908 89
all 6909
imp 6910 89
+ 1938 112
= 17 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6911 6917
imp 6918 89
imp 6919 89
imp 1930 6920
imp 6921 89
imp 6922 89
imp 247 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
* 6794 1
* 6932 1696
= 6933 6796
= 4401 913
imp 6935 89
all 6936
imp 6937 89
= 1696 0
imp 6938 6939
= 3510 1053
imp 6941 89
all 6942
imp 6943 89
+ 1486 112
= 6945 1167
= 633 3630
imp 6947 89
all 6948
imp 6949 89
+ 3635 127
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
imp 3627 6959
imp 6960 89
imp 6961 89
imp 247 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
+ 794 761
* 59 6971
= 6972 17
imp 6973 89
imp 1009 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 6979 89
imp 4447 6980
imp 6981 89
imp 6982 89
imp 6946 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6944 6997
imp 6998 89
imp 6940 6999
imp 7000 89
imp 6934 7001
imp 6931 7002
imp 6876 7003
imp 6907 7004
imp 6880 7005
+ 913 948
= 7007 1053
* 1167 590
s 7009
+ 7010 1
= 7011 3075
imp 7012 89
all 7013
imp 7014 89
+ 3080 7009
= 17 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
imp 7023 89
imp 3072 7024
imp 7025 89
imp 7026 89
imp 247 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
= 736 1599
imp 7036 89
all 7037
imp 7038 89
+ 1604 112
= 17 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 7047 89
imp 1596 7048
imp 7049 89
imp 7050 89
imp 247 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
= 3165 6823
+ 1597 1
= 7061 1053
imp 7062 89
all 7063
imp 7064 89
= 2110 0
imp 7065 7066
= 4303 1521
imp 7068 89
all 7069
imp 7070 89
+ 1167 112
= 7072 1130
= 169 5886
imp 7074 89
all 7075
imp 7076 89
imp 7077 286
all 7078
all 7079
s 3620
* 7081 5
s 7082
= 912 7083
imp 7084 89
all 7085
imp 7086 89
* 1 7083
+ 7088 435
= 17 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
imp 7096 89
imp 7080 7097
imp 7098 89
imp 7099 89
imp 247 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
= 633 4422
imp 7109 89
all 7110
imp 7111 89
+ 4427 127
= 17 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7112 7118
imp 7119 89
imp 7120 89
imp 4419 7121
imp 7122 89
imp 7123 89
imp 247 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
+ 904 794
* 59 7133
= 7134 17
imp 7135 89
imp 1009 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
imp 7141 89
imp 7108 7142
imp 7143 89
imp 7144 89
imp 7073 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7071 7159
imp 7160 89
imp 7067 7161
imp 7162 89
imp 7060 7163
imp 7059 7164
imp 3410 7165
imp 7035 7166
imp 7008 7167
all 7168
+ 1053 913
= 7170 1521
= 736 1670
imp 7172 89
all 7173
imp 7174 89
+ 1675 112
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 1667 7184
imp 7185 89
imp 7186 89
imp 247 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
+ 1668 1
= 7196 1521
imp 7197 89
all 7198
imp 7199 89
= 2105 0
imp 7200 7201
= 5568 1486
imp 7203 89
all 7204
imp 7205 89
+ 1130 112
= 7207 3065
= 169 5999
imp 7209 89
all 7210
imp 7211 89
imp 7212 286
all 7213
all 7214
s 4412
* 7216 5
s 7217
= 912 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 435
= 17 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7231 89
imp 7215 7232
imp 7233 89
imp 7234 89
imp 247 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
= 633 7083
imp 7244 89
all 7245
imp 7246 89
+ 7088 127
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 7080 7256
imp 7257 89
imp 7258 89
imp 247 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
+ 1045 904
* 59 7268
= 7269 17
imp 7270 89
imp 1009 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
imp 7276 89
imp 7243 7277
imp 7278 89
imp 7279 89
imp 7208 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7206 7294
imp 7295 89
imp 7202 7296
imp 7297 89
imp 6731 7298
imp 7195 7299
imp 4108 7300
imp 3482 7301
imp 7171 7302
all 7303
all 7304
+ 3073 1
= 7306 1486
imp 7307 89
all 7308
imp 7309 89
= 2253 0
imp 7310 7311
= 5704 1167
imp 7313 89
all 7314
imp 7315 89
+ 3065 112
= 7317 3447
= 169 6110
imp 7319 89
all 7320
imp 7321 89
imp 7322 286
all 7323
all 7324
s 5886
* 7326 5
s 7327
= 912 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 435
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 89
imp 7325 7342
imp 7343 89
imp 7344 89
imp 247 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
= 633 7218
imp 7354 89
all 7355
imp 7356 89
+ 7223 127
= 17 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 7357 7363
imp 7364 89
imp 7365 89
imp 7215 7366
imp 7367 89
imp 7368 89
imp 247 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
+ 1166 1045
* 59 7378
= 7379 17
imp 7380 89
imp 1009 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 89
imp 7353 7387
imp 7388 89
imp 7389 89
imp 7318 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7316 7404
imp 7405 89
imp 7312 7406
imp 7407 89
imp 6762 7408
imp 1009 7409
imp 4238 7410
imp 3655 7411
imp 4272 7412
all 7413
all 7414
all 7415
+ 3455 1
= 7417 1167
imp 7418 89
all 7419
imp 7420 89
imp 7421 1112
= 5864 1130
imp 7423 89
all 7424
imp 7425 89
+ 3447 112
= 7427 3620
= 169 6213
imp 7429 89
all 7430
imp 7431 89
imp 7432 286
all 7433
all 7434
s 5999
* 7436 5
s 7437
= 912 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 435
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
imp 7451 89
imp 7435 7452
imp 7453 89
imp 7454 89
imp 247 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
= 633 7328
imp 7464 89
all 7465
imp 7466 89
+ 7333 127
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
imp 7475 89
imp 7325 7476
imp 7477 89
imp 7478 89
imp 247 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 1200
imp 7488 89
imp 7489 89
imp 7463 7490
imp 7491 89
imp 7492 89
imp 7428 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7426 7507
imp 7508 89
imp 7422 7509
imp 7510 89
imp 1106 7511
imp 1009 7512
imp 6970 7513
imp 4447 7514
imp 6946 7515
all 7516
all 7517
all 7518
all 7519
= 1043 1130
+ 3628 1
= 7522 583
imp 7523 89
all 7524
imp 7525 89
imp 7526 1112
= 1114 3065
imp 7528 89
all 7529
imp 7530 89
= 1119 4412
s 6102
= 169 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 286
all 7538
all 7539
s 6110
* 7541 5
s 7542
= 912 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 435
= 17 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
imp 7556 89
imp 7540 7557
imp 7558 89
imp 7559 89
imp 247 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 1203
imp 7569 89
imp 7570 89
imp 7532 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7531 7585
imp 7586 89
imp 7527 7587
imp 7588 89
imp 1106 7589
imp 1009 7590
imp 1104 7591
imp 7108 7592
imp 7521 7593
all 7594
all 7595
all 7596
all 7597
all 7598
spec 1235 948 2103
spec 7599 844 7600
spec 7520 902 7601
spec 7416 634 7602
spec 7305 6794 7603
spec 7169 983 7604
spec 7006 6791 7605
= 6879 1
+ 844 435
s 7608
+ 948 583
s 7610
= 7611 193
refl 7609
law 7613
subst 7612 7608 590 2103 7614
+ 435 583
+ 51 7616
+ 51 7617
= 1 7611
= 7611 1
+ 7617 51
+ 583 590
+ 51 7622
+ 7623 51
= 7624 1
+ 7616 51
+ 51 7626
+ 7622 51
+ 51 7628
= 7629 302
= 7628 1
+ 51 583
+ 435 7632
+ 583 302
+ 51 1114
= 7634 7635
+ 590 8
+ 5 2273
= 7637 7638
all 7639
spec 34 435 2103
spec 7640 51 7641
spec 7636 583 7642
+ 583 51
+ 435 7644
+ 590 51
+ 583 7646
= 7647 1114
+ 1 590
= 2273 7649
spec 15 583 2103
spec 7650 51 7651
refl 7645
law 7653
subst 7648 7644 7632 7652 7654
+ 7622 1
+ 583 2273
= 7656 7657
+ 590 5
+ 7659 1
= 7660 7637
all 7661
spec 23 435 2103
spec 7662 583 7663
spec 7658 51 7664
subst 7631 7645 7633 7655 7665
subst 7631 7633 7617 7643 7666
refl 7627
law 7668
subst 7630 7626 7617 7667 7669
+ 7623 1
+ 51 7656
= 7671 7672
+ 2580 1
+ 51 8
= 7674 7675
all 7676
spec 23 51 2103
spec 7677 7616 7678
spec 7673 51 7679
subst 7625 7627 7618 7670 7680
s 7617
= 1 7624
+ 7617 0
s 7684
+ 7623 0
s 7686
= 7687 193
add0 7617
law 7689
refl 7685
law 7691
subst 7688 7684 7617 7690 7692
addS 7617 0
law 7694
subst 7625 7685 7682 7693 7695
refl 7621
law 7697
subst 7683 7621 7682 7696 7698
= 7610 1
+ 7632 435
+ 51 590
+ 7702 583
= 7703 1
+ 51 2110
+ 51 2105
= 7706 302
spec 7650 435 7651
refl 7705
law 7709
subst 7707 2110 7616 7708 7710
+ 7702 1
+ 51 2273
= 7712 7713
spec 7677 583 7678
spec 7714 435 7715
subst 7704 7705 7617 7711 7716
+ 1 583
= 7610 7718
= 948 1
= 1 7646
= 7646 1
+ 583 0
s 7723
+ 590 0
s 7725
= 7726 193
add0 583
law 7728
refl 7724
law 7730
subst 7727 7723 583 7729 7731
addS 583 0
law 7733
subst 7722 7724 844 7732 7734
refl 7644
law 7736
subst 7721 7644 844 7735 7737
subst 7720 7644 7632 7652 7738
refl 7608
law 7740
subst 7719 844 7632 7739 7741
subst 7700 7701 7617 7717 7742
subst 7612 7608 7617 7743 7614
subst 7620 7682 7621 7699 7744
subst 7620 7621 7618 7681 7745
subst 7619 7609 7618 7746 7614
+ 51 435
+ 7632 7748
+ 7702 7632
= 7750 1
+ 583 7748
+ 51 7752
+ 590 7632
+ 51 7754
= 7755 302
= 7754 1
+ 590 302
= 7758 7713
+ 761 8
+ 5 5507
= 7760 7761
all 7762
spec 34 583 2103
spec 7763 51 7764
spec 7759 435 7765
subst 7757 7705 7617 7711 7766
refl 7753
law 7768
subst 7756 7752 7617 7767 7769
spec 7714 7748 7715
subst 7751 7753 7618 7770 7771
+ 7632 634
+ 7702 844
= 7774 7712
= 844 1
+ 435 51
= 1114 7718
spec 15 435 2103
spec 7778 51 7779
= 1 7644
= 7644 1
+ 435 0
s 7783
= 7724 193
add0 435
law 7786
refl 7784
law 7788
subst 7785 7783 435 7787 7789
addS 435 0
law 7791
subst 7782 7784 634 7790 7792
refl 7777
law 7794
subst 7781 7777 634 7793 7795
subst 7776 7777 7748 7780 7796
refl 7773
law 7798
subst 7775 634 7748 7797 7799
+ 1 844
= 6879 7801
refl 6877
law 7803
subst 7802 844 7632 7739 7804
subst 7607 7773 7749 7800 7805
subst 7607 7749 7618 7772 7806
subst 7607 7618 7609 7747 7807
subst 7607 7609 948 7615 7808
mp 6878 7606 7809
= 736 1488
imp 7811 89
all 7812
imp 7813 89
+ 1493 112
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 89
imp 1485 7823
imp 7824 89
imp 7825 89
imp 247 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
* 1486 112
s 7835
+ 7836 1
= 7837 1670
imp 7838 89
all 7839
imp 7840 89
+ 1675 7835
= 17 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
imp 7849 89
imp 1667 7850
imp 7851 89
imp 7852 89
imp 247 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7834 7861
spec 884 590 2103
spec 7862 17 7863
mp 1806 7864 2103
mp 6876 7810 7865
* 1521 112
s 7867
+ 7868 1
= 7869 1599
imp 7870 89
all 7871
imp 7872 89
+ 1604 7867
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 89
imp 1596 7882
imp 7883 89
imp 7884 89
imp 247 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 5323 7893
spec 884 583 2103
spec 7894 5 7895
mp 1830 7896 2103
mp 6849 7866 7897
* 1053 112
s 7899
+ 7900 1
= 7901 1933
imp 7902 89
all 7903
imp 7904 89
+ 1938 7899
= 17 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7905 7911
imp 7912 89
imp 7913 89
imp 1930 7914
imp 7915 89
imp 7916 89
imp 247 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 5856 7925
spec 884 435 2103
spec 7926 1 7927
mp 5273 7928 2103
mp 6822 7898 7929
* 6794 983
* 7931 1696
= 7932 1
* 5 6791
* 7934 127
* 844 7935
* 983 1
* 7937 112
* 634 7938
+ 7936 7939
* 17 983
* 7941 435
* 948 7942
* 6794 5
* 7944 127
* 844 7945
+ 7943 7946
= 7947 1
* 844 17
* 634 17
+ 7949 7950
* 948 112
* 844 112
+ 7952 7953
* 193 112
= 7954 7955
= 1 761
= 1 7610
subst 7958 7608 590 2103 7741
refl 590
law 7960
subst 7957 590 7608 7959 7961
= 7954 1
+ 5393 5417
+ 17 7964
+ 17 7965
* 7609 17
* 7611 112
= 1 7968
= 7968 1
* 7618 17
+ 51 7623
* 7972 112
= 7973 1
* 51 17
* 7617 17
+ 7975 7976
* 51 112
* 7623 112
+ 7978 7979
= 7980 1
+ 17 7976
+ 112 7979
= 7983 113
= 7979 1
* 7616 17
+ 7975 7986
* 7622 112
+ 7978 7988
= 7989 1
+ 17 7986
+ 112 7988
= 7992 113
= 7988 1
+ 5403 5430
+ 5405 6472
= 7996 1
+ 5393 5430
* 112 583
+ 7999 6472
+ 7999 1
= 8000 8001
refl 7998
law 8003
subst 8002 5430 5417 6477 8004
+ 1 6472
= 7996 8006
refl 7995
law 8008
subst 8007 5403 5393 5411 8009
subst 7997 7998 7964 8005 8010
* 7622 1
+ 5381 5380
= 8012 8013
* 7659 1
+ 5380 59
= 8015 8016
all 8017
spec 80 435 2103
spec 8018 583 8019
spec 8014 17 8020
subst 7994 7995 7964 8011 8021
refl 7991
law 8023
subst 7993 7986 7964 8022 8024
+ 1 7988
= 7989 8026
spec 56 17 2103
refl 7987
law 8029
subst 8027 7975 17 8028 8030
subst 7990 7991 7965 8025 8031
* 7623 1
+ 55 8012
= 8033 8034
* 2580 1
+ 55 59
= 8036 8037
all 8038
spec 80 51 2103
spec 8039 7616 8040
spec 8035 17 8041
subst 7985 7987 7965 8032 8042
refl 7982
law 8044
subst 7984 7976 7965 8043 8045
+ 1 7979
= 7980 8047
refl 7977
law 8049
subst 8048 7975 17 8028 8050
subst 7981 7982 7966 8046 8051
* 7972 1
+ 55 8033
= 8053 8054
spec 8039 7617 8040
spec 8055 17 8056
subst 7974 7977 7966 8052 8057
= 7968 5432
refl 7967
law 8060
subst 8059 7609 7618 7746 8061
subst 7970 7971 7966 8058 8062
subst 7969 7967 7966 8063 8061
+ 17 5417
+ 17 5393
+ 8065 8066
* 112 590
+ 112 8068
+ 112 7999
+ 8069 8070
= 8071 1
+ 5417 8066
+ 17 8073
+ 8068 8070
+ 112 8075
= 8076 113
= 8075 1
+ 5417 5393
+ 17 8079
+ 8068 7999
+ 112 8081
= 8082 113
+ 8068 1
+ 1 8068
= 8084 8085
spec 15 5417 2103
spec 8086 5393 8087
refl 8080
law 8089
subst 8083 8079 7964 8088 8090
+ 8068 113
+ 112 8084
= 8092 8093
* 127 761
+ 8095 8
+ 8095 1
+ 5 8097
= 8096 8098
all 8099
spec 34 5417 2103
spec 8100 17 8101
spec 8094 5393 8102
subst 8078 8080 7965 8091 8103
refl 8074
law 8105
subst 8077 8073 7965 8104 8106
+ 8069 1
= 8108 8093
+ 127 5
+ 8110 1
+ 127 8
= 8111 8112
all 8113
spec 23 17 2103
spec 8114 5417 8115
spec 8109 8066 8116
subst 8072 8074 7966 8107 8117
+ 8065 7950
+ 8069 7953
= 8120 8108
= 7953 1
* 7748 17
* 7632 112
= 8124 1
+ 7975 5403
+ 7978 5405
= 8127 1
+ 17 5403
+ 112 5405
= 8130 113
refl 8129
law 8132
subst 8131 5403 5393 5411 8133
+ 1 5405
= 8127 8135
refl 8126
law 8137
subst 8136 7975 17 8028 8138
subst 8128 8129 8066 8134 8139
* 7632 1
+ 55 5381
= 8141 8142
spec 8039 435 8040
spec 8143 17 8144
subst 8125 8126 8066 8140 8145
= 7953 5432
refl 7950
law 8148
subst 8147 634 7748 7797 8149
subst 8122 8123 8066 8146 8150
refl 8119
law 8152
subst 8121 7950 8066 8151 8153
+ 1 7953
= 7954 8155
= 7952 1
* 7632 17
* 7702 112
= 8159 1
+ 7975 5430
+ 7978 6472
= 8162 1
+ 17 5430
+ 112 6472
= 8165 113
refl 8164
law 8167
subst 8166 5430 5417 6477 8168
= 8162 8006
refl 8161
law 8171
subst 8170 7975 17 8028 8172
subst 8163 8164 8065 8169 8173
* 7702 1
+ 55 5380
= 8175 8176
spec 8039 583 8040
spec 8177 17 8178
subst 8160 8161 8065 8174 8179
= 7952 5432
refl 7949
law 8182
subst 8181 844 7632 7739 8183
subst 8157 8158 8065 8180 8184
refl 7951
law 8186
subst 8156 7949 8065 8185 8187
subst 7963 8119 8067 8154 8188
subst 7963 8067 7966 8118 8189
subst 7963 7966 7967 8064 8190
subst 7956 7608 590 7962 8191
* 948 1
+ 8193 7946
= 8194 7954
= 1 7942
+ 583 634
= 8197 590
imp 4176 1112
imp 3555 5146
imp 8200 89
imp 8201 89
imp 4182 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 4181 8216
imp 8217 89
imp 8199 8218
imp 8219 89
+ 590 844
= 8221 761
* 70 435
= 8223 112
imp 6931 8224
imp 1806 8225
imp 5499 8226
imp 8222 8227
imp 5567 8228
+ 761 948
= 8230 794
= 3241 127
imp 7059 8232
imp 2434 8233
imp 5696 8234
imp 8231 8235
imp 5670 8236
all 8237
+ 794 913
= 8239 904
imp 7195 3945
imp 1194 8241
imp 1157 8242
imp 8240 8243
imp 5806 8244
all 8245
all 8246
imp 1009 1196
imp 2303 8248
imp 3555 8249
imp 4182 8250
imp 5967 8251
all 8252
all 8253
all 8254
imp 5981 1112
imp 6050 1200
imp 8257 89
imp 8258 89
imp 6026 8259
imp 8260 89
imp 8261 89
imp 5990 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 5988 8276
imp 8277 89
imp 8256 8278
imp 8279 89
imp 5537 1453
imp 4348 8281
imp 5513 8282
imp 8280 8283
all 8284
all 8285
all 8286
all 8287
= 6089 583
imp 8289 89
all 8290
imp 8291 89
imp 8292 1112
= 1114 1158
imp 8294 89
all 8295
imp 8296 89
= 1119 4314
imp 6137 1203
imp 8299 89
imp 8300 89
imp 8298 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8297 8315
imp 8316 89
imp 8293 8317
imp 8318 89
= 1043 1129
imp 5616 1454
imp 8320 8321
imp 8319 8322
all 8323
all 8324
all 8325
all 8326
all 8327
spec 1463 590 2103
spec 8328 583 8329
spec 8288 127 8330
spec 8255 634 8331
spec 8247 17 8332
spec 8238 5 8333
spec 8229 6791 8334
mp 8220 8335 2103
= 8221 1
subst 7958 7608 7617 7743 7741
= 8221 2273
refl 8197
law 8340
subst 8339 634 7748 7797 8341
subst 8337 7752 7617 7767 8342
subst 8337 7617 7608 8338 8343
subst 8337 7608 590 2103 8344
mp 8198 8336 8345
mp 1806 8346 2103
mp 1830 8347 2103
mp 6822 8348 7929
refl 7935
law 8350
subst 8196 7935 17 8349 8351
* 844 1
+ 7952 8353
= 8354 7954
= 1 7945
= 7608 590
imp 4207 3937
imp 4238 3949
imp 8359 89
imp 8360 89
imp 3555 8361
imp 8362 89
imp 8363 89
imp 4214 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 4212 8378
imp 8379 89
imp 8358 8380
imp 8381 89
= 4303 913
imp 8383 89
all 8384
imp 8385 89
imp 8386 1112
= 3510 794
imp 8388 89
all 8389
imp 8390 89
= 6945 1166
imp 6970 1200
imp 8393 89
imp 8394 89
imp 4348 8395
imp 8396 89
imp 8397 89
imp 8392 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8391 8412
imp 8413 89
imp 8387 8414
imp 8415 89
= 7610 761
* 6932 127
= 8418 112
imp 5856 8419
imp 6876 8420
imp 5499 8421
imp 8417 8422
imp 8416 8423
= 5568 1053
imp 8425 89
all 8426
imp 8427 89
imp 8428 5505
= 4303 904
imp 8430 89
all 8431
imp 8432 89
= 7072 1129
imp 7132 5543
imp 8435 89
imp 8436 89
imp 5616 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8433 8454
imp 8455 89
imp 8429 8456
imp 8457 89
+ 913 590
= 8459 794
= 1549 127
imp 5323 8461
imp 3410 8462
imp 5696 8463
imp 8460 8464
imp 8458 8465
all 8466
= 5704 1521
imp 8468 89
all 8469
imp 8470 89
imp 8471 5573
= 5568 1045
imp 8473 89
all 8474
imp 8475 89
= 7207 1158
imp 7267 5646
imp 8478 89
imp 8479 89
imp 5752 8480
imp 8481 89
imp 8482 89
imp 8477 8483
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
imp 8476 8497
imp 8498 89
imp 8472 8499
imp 8500 89
+ 1053 761
= 8502 904
imp 7834 3242
imp 4108 8504
imp 1157 8505
imp 8503 8506
imp 8501 8507
all 8508
all 8509
= 5864 1486
imp 8511 89
all 8512
imp 8513 89
imp 8514 5709
= 5704 1166
imp 8516 89
all 8517
imp 8518 89
= 7317 1121
imp 7377 5782
imp 8521 89
imp 8522 89
imp 5913 8523
imp 8524 89
imp 8525 89
imp 8520 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8519 8540
imp 8541 89
imp 8515 8542
imp 8543 89
imp 1009 3945
imp 4238 8545
imp 3555 8546
imp 4214 8547
imp 8544 8548
all 8549
all 8550
all 8551
= 5977 1167
imp 8553 89
all 8554
imp 8555 89
imp 8556 1112
= 5864 1129
imp 8558 89
all 8559
imp 8560 89
= 7427 3521
imp 6026 7490
imp 8563 89
imp 8564 89
imp 8562 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8561 8579
imp 8580 89
imp 8557 8581
imp 8582 89
imp 6970 1453
imp 4348 8584
imp 8392 8585
imp 8583 8586
all 8587
all 8588
all 8589
all 8590
spec 8328 844 8329
spec 8591 112 8592
spec 8552 435 8593
spec 8510 17 8594
spec 8467 983 8595
spec 8424 1 8596
mp 8382 8597 2103
mp 8357 8598 2103
mp 1806 8599 2103
mp 6849 8600 7897
mp 5273 8601 2103
refl 7938
law 8603
subst 8356 7938 17 8602 8604
subst 8355 17 7938 8605 8187
subst 8195 17 7935 8352 8606
subst 7948 7951 6794 8192 8607
* 5 112
* 1 8609
* 112 435
* 5 8611
* 1 8612
* 435 583
* 112 8614
* 5 8615
* 1 8616
* 5 7999
* 1 8618
* 5 127
* 1 8620
* 127 435
* 5 8622
* 1 8623
* 127 8614
* 5 8625
* 1 8626
* 127 583
* 5 8628
* 1 8629
+ 8627 8630
+ 8624 8631
+ 8621 8632
+ 8619 8633
+ 8617 8634
+ 8613 8635
+ 8610 8636
= 1 7947
+ 8617 8619
+ 8613 8639
+ 8610 8640
+ 8633 8641
* 17 8614
* 5 8643
* 583 590
* 435 8645
* 17 8646
* 5 8647
* 435 590
* 17 8649
* 5 8650
+ 8648 8651
+ 8644 8652
+ 5394 8653
* 17 127
* 5 8655
* 17 8628
* 5 8657
* 127 8645
* 17 8659
* 5 8660
* 127 590
* 17 8662
* 5 8663
+ 8661 8664
+ 8658 8665
+ 8656 8666
+ 8654 8667
= 8668 1
+ 8619 8632
+ 8617 8670
+ 8613 8671
+ 8610 8672
+ 8621 8673
+ 8664 8653
+ 8661 8675
+ 8658 8676
+ 8656 8677
+ 5394 8678
= 8679 1
+ 8621 8672
+ 8610 8681
+ 5394 8677
+ 8656 8683
+ 8656 1
= 8684 8685
= 8683 1
+ 8621 8671
+ 8613 8688
+ 5394 8676
+ 8658 8690
+ 8658 1
= 8691 8692
= 8690 1
+ 8621 8670
+ 8617 8695
+ 5394 8675
+ 8661 8697
+ 8661 1
= 8698 8699
+ 8664 1
+ 5394 8701
+ 5394 1
+ 8664 8703
= 8702 8704
* 17 7999
+ 8706 8
+ 8706 1
+ 5 8708
= 8707 8709
all 8710
spec 34 8621 2103
spec 8711 8619 8712
spec 8705 8632 8713
refl 8696
law 8715
subst 8700 8695 8634 8714 8716
+ 5394 8699
+ 8661 8703
= 8718 8719
spec 8711 8617 8712
spec 8720 8670 8721
subst 8694 8696 8635 8717 8722
refl 8689
law 8724
subst 8693 8688 8635 8723 8725
+ 5394 8692
+ 8658 8703
= 8727 8728
spec 8711 8613 8712
spec 8729 8671 8730
subst 8687 8689 8636 8726 8731
refl 8682
law 8733
subst 8686 8681 8636 8732 8734
+ 5394 8685
+ 8656 8703
= 8736 8737
spec 8711 8610 8712
spec 8738 8672 8739
subst 8680 8682 8637 8735 8740
+ 8632 8641
+ 8621 8742
+ 8653 8667
+ 5394 8744
= 8745 8703
= 8744 1
+ 8619 8631
+ 8617 8748
+ 8613 8749
+ 8610 8750
+ 8624 8751
+ 8664 8652
+ 8661 8753
+ 8658 8754
+ 8656 8755
+ 8644 8756
= 8757 1
+ 8624 8750
+ 8610 8759
+ 8644 8755
+ 8656 8761
= 8762 8685
= 8761 1
+ 8624 8749
+ 8613 8765
+ 8644 8754
+ 8658 8767
= 8768 8692
= 8767 1
+ 8624 8748
+ 8617 8771
+ 8644 8753
+ 8661 8773
= 8774 8699
+ 8644 8701
+ 8644 1
+ 8664 8777
= 8776 8778
* 112 8645
* 17 8780
+ 8781 8
+ 8781 1
+ 5 8783
= 8782 8784
all 8785
spec 34 8624 2103
spec 8786 8619 8787
spec 8779 8631 8788
refl 8772
law 8790
subst 8775 8771 8670 8789 8791
+ 8644 8699
+ 8661 8777
= 8793 8794
spec 8786 8617 8787
spec 8795 8748 8796
subst 8770 8772 8671 8792 8797
refl 8766
law 8799
subst 8769 8765 8671 8798 8800
+ 8644 8692
+ 8658 8777
= 8802 8803
spec 8786 8613 8787
spec 8804 8749 8805
subst 8764 8766 8672 8801 8806
refl 8760
law 8808
subst 8763 8759 8672 8807 8809
+ 8644 8685
+ 8656 8777
= 8811 8812
spec 8786 8610 8787
spec 8813 8750 8814
subst 8758 8760 8673 8810 8815
+ 8631 8641
+ 8624 8817
+ 8652 8667
+ 8644 8819
= 8820 8777
= 8819 1
+ 8619 8630
+ 8617 8823
+ 8613 8824
+ 8610 8825
+ 8627 8826
+ 8664 8651
+ 8661 8828
+ 8658 8829
+ 8656 8830
+ 8648 8831
= 8832 1
+ 8627 8825
+ 8610 8834
+ 8648 8830
+ 8656 8836
= 8837 8685
= 8836 1
+ 8627 8824
+ 8613 8840
+ 8648 8829
+ 8658 8842
= 8843 8692
= 8842 1
+ 8627 8823
+ 8617 8846
+ 8648 8828
+ 8661 8848
= 8849 8699
+ 8648 8701
+ 8648 1
+ 8664 8852
= 8851 8853
* 590 761
* 583 8855
* 112 8856
* 17 8857
+ 8858 8
+ 8858 1
+ 5 8860
= 8859 8861
all 8862
spec 34 8627 2103
spec 8863 8619 8864
spec 8854 8630 8865
refl 8847
law 8867
subst 8850 8846 8748 8866 8868
+ 8648 8699
+ 8661 8852
= 8870 8871
spec 8863 8617 8864
spec 8872 8823 8873
subst 8845 8847 8749 8869 8874
refl 8841
law 8876
subst 8844 8840 8749 8875 8877
+ 8648 8692
+ 8658 8852
= 8879 8880
spec 8863 8613 8864
spec 8881 8824 8882
subst 8839 8841 8750 8878 8883
refl 8835
law 8885
subst 8838 8834 8750 8884 8886
+ 8648 8685
+ 8656 8852
= 8888 8889
spec 8863 8610 8864
spec 8890 8825 8891
subst 8833 8835 8751 8887 8892
+ 8630 8641
+ 8627 8894
+ 8651 8667
+ 8648 8896
= 8897 8852
= 8896 1
+ 8630 8640
+ 8610 8900
+ 8651 8666
+ 8656 8902
= 8903 8685
= 8902 1
+ 8630 8639
+ 8613 8906
+ 8651 8665
+ 8658 8908
= 8909 8692
= 8908 1
+ 8630 8619
+ 8617 8912
+ 8651 8664
+ 8661 8914
= 8915 8699
+ 8651 1
+ 1 8651
= 8917 8918
spec 15 8630 2103
spec 8919 8619 8920
refl 8913
law 8922
subst 8916 8912 8823 8921 8923
+ 8651 8699
+ 8661 8917
= 8925 8926
* 583 761
* 112 8928
* 17 8929
+ 8930 8
+ 8930 1
+ 5 8932
= 8931 8933
all 8934
spec 34 8630 2103
spec 8935 8617 8936
spec 8927 8619 8937
subst 8911 8913 8824 8924 8938
refl 8907
law 8940
subst 8910 8906 8824 8939 8941
+ 8651 8692
+ 8658 8917
= 8943 8944
spec 8935 8613 8936
spec 8945 8639 8946
subst 8905 8907 8825 8942 8947
refl 8901
law 8949
subst 8904 8900 8825 8948 8950
+ 8651 8685
+ 8656 8917
= 8952 8953
spec 8935 8610 8936
spec 8954 8640 8955
subst 8899 8901 8826 8951 8956
refl 8895
law 8958
subst 8898 8894 8826 8957 8959
+ 8652 1
+ 8648 8917
= 8961 8962
+ 8858 5
+ 8964 1
= 8965 8859
all 8966
spec 23 8627 2103
spec 8967 8630 8968
spec 8963 8641 8969
subst 8822 8895 8827 8960 8970
subst 8822 8827 8751 8893 8971
refl 8818
law 8973
subst 8821 8817 8751 8972 8974
+ 8653 1
+ 8644 8961
= 8976 8977
+ 8781 5
+ 8979 1
= 8980 8782
all 8981
spec 23 8624 2103
spec 8982 8631 8983
spec 8978 8641 8984
subst 8747 8818 8752 8975 8985
subst 8747 8752 8673 8816 8986
refl 8743
law 8988
subst 8746 8742 8673 8987 8989
+ 8654 1
+ 5394 8976
= 8991 8992
+ 8706 5
+ 8994 1
= 8995 8707
all 8996
spec 23 8621 2103
spec 8997 8632 8998
spec 8993 8641 8999
subst 8669 8743 8674 8990 9000
subst 8669 8674 8637 8741 9001
+ 8633 7939
+ 8654 7946
= 9004 8991
= 7946 1
+ 8610 8619
* 7748 9007
+ 8656 8664
* 7632 9009
= 9010 1
+ 8613 8617
+ 9007 9012
+ 8658 8661
+ 9009 9014
= 9015 1
+ 8619 9012
+ 8610 9017
+ 8664 9014
+ 8656 9019
= 9020 8685
= 9019 1
+ 8619 8617
+ 8613 9023
+ 8664 8661
+ 8658 9025
= 9026 8692
+ 1 8664
= 8701 9028
spec 15 8619 2103
spec 9029 8617 9030
refl 9024
law 9032
subst 9027 9023 8639 9031 9033
+ 8664 8692
+ 8658 8701
= 9035 9036
* 435 761
* 112 9038
* 17 9039
+ 9040 8
+ 9040 1
+ 5 9042
= 9041 9043
all 9044
spec 34 8619 2103
spec 9045 8613 9046
spec 9037 8617 9047
subst 9022 9024 8640 9034 9048
refl 9018
law 9050
subst 9021 9017 8640 9049 9051
+ 9009 1
+ 8656 8701
= 9053 9054
* 17 8611
+ 9056 5
+ 9057 1
+ 9056 8
= 9058 9059
all 9060
spec 23 8610 2103
spec 9061 8619 9062
spec 9055 9012 9063
subst 9016 9018 8641 9052 9064
* 51 9007
* 435 9007
+ 9066 9067
* 51 9009
* 583 9009
+ 9069 9070
= 9071 1
+ 9007 9067
+ 9009 9070
= 9074 9053
= 9070 1
* 435 8610
* 435 8619
+ 9077 9078
* 583 8656
* 583 8664
+ 9080 9081
= 9082 1
+ 8613 9078
+ 8658 9081
= 9085 8692
= 9081 1
* 435 8618
* 1 9088
* 583 8663
* 5 9090
= 9091 59
= 9090 1
* 435 7999
* 5 9094
* 583 8662
* 17 9096
= 9097 70
= 9096 1
* 8611 583
* 8628 1
* 127 5381
= 9101 9102
* 5428 1
* 435 59
= 9104 9105
all 9106
spec 86 112 2103
spec 9107 435 9108
spec 9103 583 9109
* 435 112
* 9111 583
* 583 127
* 9113 590
= 9114 6461
spec 5409 112 5410
refl 9112
law 9117
subst 9115 9111 8611 9116 9118
= 1 9114
* 9113 1
* 127 1
* 583 9122
= 9121 9123
spec 5446 112 5447
spec 9124 583 9125
subst 9120 9112 9094 9126 9118
subst 9099 9112 9100 9119 9127
subst 9099 9100 8615 9110 9128
refl 9095
law 9130
subst 9098 9094 8615 9129 9131
* 5415 7999
spec 5420 7999 5426
* 5428 7999
* 5430 8662
* 1 8662
= 9136 9137
refl 9135
law 9139
subst 9138 5428 5415 5434 9140
= 1 9136
spec 5441 7999 5448
subst 9142 9135 9088 9143 9140
subst 9093 9135 9133 9141 9144
subst 9093 9133 9095 9134 9145
subst 9093 9095 8616 9132 9146
refl 9089
law 9148
subst 9092 9088 8616 9147 9149
* 1 435
* 9151 8618
* 6481 1
* 5 5381
= 9153 9154
spec 86 1 2103
spec 85 435 9156
spec 9155 8618 9157
* 435 1
* 9159 8618
* 6489 8663
* 1 8663
= 9161 9162
spec 5409 1 5410
refl 9160
law 9165
subst 9163 9159 9151 9164 9166
= 1 9161
* 6489 1
* 583 59
= 9169 9170
spec 5446 1 5447
spec 9171 8618 9172
subst 9168 9160 9078 9173 9166
subst 9087 9160 9152 9167 9174
subst 9087 9152 9089 9158 9175
subst 9087 9089 8617 9150 9176
refl 9084
law 9178
subst 9086 9078 8617 9177 9179
+ 1 9081
= 9082 9181
= 9080 1
* 435 8609
* 1 9184
* 583 8655
* 5 9186
= 9187 59
= 9186 1
* 5 9111
* 17 9113
= 9191 70
refl 9190
law 9193
subst 9192 9111 8611 9116 9194
* 5415 112
spec 5420 112 5426
* 5428 112
* 5430 127
* 1 127
= 9199 9200
refl 9198
law 9202
subst 9201 5428 5415 5434 9203
= 1 9199
spec 5441 112 5448
subst 9205 9198 9184 9206 9203
subst 9189 9198 9196 9204 9207
subst 9189 9196 9190 9197 9208
subst 9189 9190 8612 9195 9209
refl 9185
law 9211
subst 9188 9184 8612 9210 9212
* 9151 8609
spec 9155 8609 9157
* 9159 8609
* 6489 8655
* 1 8655
= 9217 9218
refl 9216
law 9220
subst 9219 9159 9151 9164 9221
= 1 9217
spec 9171 8609 9172
subst 9223 9216 9077 9224 9221
subst 9183 9216 9214 9222 9225
subst 9183 9214 9185 9215 9226
subst 9183 9185 8613 9213 9227
refl 9079
law 9229
subst 9182 9077 8613 9228 9230
subst 9083 9084 9012 9180 9231
* 583 8685
+ 9080 5381
= 9233 9234
* 590 8
+ 5442 5380
= 9236 9237
all 9238
spec 74 435 2103
spec 9239 8610 9240
spec 9235 8619 9241
subst 9076 9079 9012 9232 9242
refl 9073
law 9244
subst 9075 9067 9012 9243 9245
+ 1 9070
= 9071 9247
= 9069 1
* 51 8610
* 51 8619
+ 9250 9251
* 51 8656
* 51 8664
+ 9253 9254
= 9255 1
+ 8610 9251
+ 8656 9254
= 9258 8685
spec 56 8619 2103
refl 9257
law 9261
subst 9259 9251 8619 9260 9262
+ 1 9254
= 9255 9264
spec 56 8610 2103
refl 9252
law 9267
subst 9265 9250 8610 9266 9268
subst 9256 9257 9007 9263 9269
* 51 8685
+ 9253 55
= 9271 9272
* 51 8
+ 233 55
= 9274 9275
all 9276
spec 74 51 2103
spec 9277 8610 9278
spec 9273 8619 9279
subst 9249 9252 9007 9270 9280
refl 9068
law 9282
subst 9248 9066 9007 9281 9283
subst 9072 9073 9013 9246 9284
spec 8143 9007 8144
subst 9011 9068 9013 9285 9286
subst 9011 9013 8641 9065 9287
* 7748 7938
* 7632 7945
= 9290 8141
= 7945 1
* 1 6481
+ 64 9293
* 9294 112
* 5 6483
+ 5398 9296
* 9297 127
= 9298 1
* 64 112
* 9293 112
+ 9300 9301
* 5398 127
* 9296 127
+ 9303 9304
= 9305 1
+ 8610 9301
+ 8656 9304
= 9308 8685
= 9304 1
* 6481 112
* 1 9311
* 6483 127
* 5 9313
= 9314 59
= 9313 1
* 5 5405
* 590 127
* 17 9318
= 9319 70
spec 6475 112 6476
refl 9317
law 9322
subst 9320 5405 7999 9321 9323
spec 6486 112 6487
subst 9316 9317 8618 9324 9325
refl 9312
law 9327
subst 9315 9311 8618 9326 9328
* 9296 1
* 5 6484
= 9330 9331
spec 85 6481 9156
spec 9332 112 9333
subst 9310 9312 8619 9329 9334
refl 9307
law 9336
subst 9309 9301 8619 9335 9337
+ 1 9304
= 9305 9339
* 5398 1
* 5 70
= 9341 9342
spec 85 5 9156
spec 9343 112 9344
refl 9302
law 9346
subst 9340 9300 8610 9345 9347
subst 9306 9307 9007 9338 9348
* 9297 1
+ 9341 9330
= 9350 9351
+ 5400 5
* 9353 1
+ 5464 59
= 9354 9355
all 9356
spec 80 64 2103
spec 9357 9293 9358
spec 9352 112 9359
subst 9299 9302 9007 9349 9360
= 7945 9200
= 7944 1
+ 5 6481
* 9364 1
+ 17 6483
* 9366 5
= 9367 1
+ 59 9153
* 6483 5
+ 69 9370
= 9371 1
+ 64 9153
+ 5398 9370
+ 5398 1
= 9374 9375
= 9370 1
* 5 5408
* 5 590
* 17 9379
= 9380 1
* 64 583
spec 9343 583 9344
* 69 590
= 9384 6461
* 1 17
= 70 9386
spec 66 5 2103
spec 9387 1 9388
refl 3241
law 9390
subst 9385 59 64 9389 9391
= 1 9384
spec 5424 1 5425
spec 84 583 9394
subst 9393 3241 9378 9395 9391
subst 9381 3241 9382 9392 9396
subst 9381 9382 9293 9383 9397
* 17 5442
= 9399 70
spec 6475 1 6476
refl 9154
law 9402
subst 9400 5381 5408 9401 9403
spec 6486 1 6487
subst 9377 9154 9378 9404 9405
subst 9377 9378 9293 9398 9406
refl 9373
law 9408
subst 9376 9153 9293 9407 9409
+ 1 9370
= 9371 9411
refl 9369
law 9413
subst 9412 59 64 9389 9414
subst 9372 9373 9294 9410 9415
* 9366 1
+ 70 6484
= 9417 9418
* 135 1
+ 324 59
= 9420 9421
all 9422
spec 80 5 2103
spec 9423 6481 9424
spec 9419 1 9425
subst 9368 9369 9294 9416 9426
= 7944 64
= 6794 1
* 7632 5
* 7702 17
= 9431 1
+ 233 6489
+ 7975 6491
= 9434 1
+ 5 6489
+ 17 6491
= 9437 25
refl 9436
law 9439
subst 9438 6489 6481 6494 9440
+ 1 6491
= 9434 9442
spec 56 5 2103
refl 9433
law 9445
subst 9443 233 5 9444 9446
subst 9435 9436 9364 9441 9447
spec 8177 5 8178
subst 9432 9433 9364 9448 9449
= 6794 9386
refl 983
law 9452
subst 9451 844 7632 7739 9453
subst 9429 9430 9364 9450 9454
refl 7937
law 9456
subst 9428 983 9364 9455 9457
subst 9363 9365 9294 9427 9458
subst 9362 7937 9294 9459 8604
subst 9292 9295 9007 9361 9460
refl 9289
law 9462
subst 9291 7938 9007 9461 9463
* 1 7945
= 7946 9465
refl 7939
law 9467
subst 9466 634 7748 7797 9468
subst 9006 9289 9008 9464 9469
subst 9006 9008 8641 9288 9470
refl 9003
law 9472
subst 9005 7939 8641 9471 9473
+ 1 7946
= 7947 9475
= 7943 1
+ 8621 8624
* 7632 9478
+ 5394 8644
* 7702 9480
= 9481 1
+ 9478 8631
+ 9480 1
+ 5394 8777
= 9484 9485
spec 8997 8624 8998
spec 9486 8631 9487
* 51 9478
* 583 9478
+ 9489 9490
* 51 9480
* 590 9480
+ 9492 9493
= 9494 1
+ 9478 9490
+ 9480 9493
= 9497 9484
= 9493 1
+ 8630 8627
spec 8919 8627 8920
* 583 8621
* 583 8624
+ 9502 9503
* 590 5394
* 590 8644
+ 9505 9506
= 9507 1
+ 8630 9503
+ 8651 9506
= 9510 8917
= 9506 1
* 583 8623
* 1 9513
* 590 8643
* 5 9515
= 9516 59
= 9515 1
* 583 8622
* 5 9519
* 590 8614
* 17 9521
= 9522 70
= 9521 1
* 583 435
* 127 9525
* 590 583
* 435 9527
= 9528 9159
spec 6475 435 6476
refl 9526
law 9531
subst 9529 9525 8614 9530 9532
* 8628 435
* 8649 1
* 435 5380
= 9535 9536
all 9171
spec 86 127 2103
spec 9538 583 9539
spec 9537 435 9540
* 9113 435
* 590 435
* 9543 583
= 9544 5408
spec 6475 127 6476
refl 9542
law 9547
subst 9545 9113 8628 9546 9548
= 1 9544
* 9543 1
* 590 9159
= 9551 9552
spec 6506 127 6507
spec 9553 435 9554
subst 9550 9542 9519 9555 9548
subst 9524 9542 9534 9549 9556
subst 9524 9534 9526 9541 9557
subst 9524 9526 8625 9533 9558
refl 9520
law 9560
subst 9523 9519 8625 9559 9561
* 6481 8622
spec 6486 8622 6487
* 6489 8622
* 6491 8614
* 1 8614
= 9566 9567
refl 9565
law 9569
subst 9568 6489 6481 6494 9570
= 1 9566
spec 6501 8622 6508
subst 9572 9565 9513 9573 9570
subst 9518 9565 9563 9571 9574
subst 9518 9563 9520 9564 9575
subst 9518 9520 8626 9562 9576
refl 9514
law 9578
subst 9517 9513 8626 9577 9579
* 5408 8623
* 9379 1
* 5 5380
= 9582 9583
spec 85 583 9156
spec 9584 8623 9585
* 5381 8623
* 5442 8643
* 1 8643
= 9588 9589
refl 9587
law 9591
subst 9590 5381 5408 9401 9592
= 1 9588
spec 6506 1 6507
spec 5445 8623 9595
subst 9594 9587 9503 9596 9592
subst 9512 9587 9581 9593 9597
subst 9512 9581 9514 9586 9598
subst 9512 9514 8627 9580 9599
refl 9509
law 9601
subst 9511 9503 8627 9600 9602
+ 1 9506
= 9507 9604
= 9505 1
* 583 8620
* 1 9607
* 590 5393
* 5 9609
= 9610 59
= 9609 1
* 5 9113
* 17 9543
= 9614 70
refl 9613
law 9616
subst 9615 9113 8628 9546 9617
* 6481 127
spec 6486 127 6487
* 6489 127
* 6491 435
= 9622 9151
refl 9621
law 9624
subst 9623 6489 6481 6494 9625
= 1 9622
spec 6501 127 6508
subst 9627 9621 9607 9628 9625
subst 9612 9621 9619 9626 9629
subst 9612 9619 9613 9620 9630
subst 9612 9613 8629 9618 9631
refl 9608
law 9633
subst 9611 9607 8629 9632 9634
* 5408 8620
spec 9584 8620 9585
* 5381 8620
* 5442 5393
* 1 5393
= 9639 9640
refl 9638
law 9642
subst 9641 5381 5408 9401 9643
= 1 9639
spec 5445 8620 9595
subst 9645 9638 9502 9646 9643
subst 9606 9638 9636 9644 9647
subst 9606 9636 9608 9637 9648
subst 9606 9608 8630 9635 9649
refl 9504
law 9651
subst 9605 9502 8630 9650 9652
subst 9508 9509 9500 9603 9653
* 590 8703
+ 9505 5380
= 9655 9656
* 761 8
* 761 1
+ 6502 9659
= 9658 9660
all 9661
spec 74 583 2103
spec 9662 8621 9663
spec 9657 8624 9664
subst 9499 9504 9500 9654 9665
subst 9499 9500 8631 9501 9666
refl 9496
law 9668
subst 9498 9490 8631 9667 9669
+ 1 9493
= 9494 9671
= 9492 1
* 51 8621
* 51 8624
+ 9674 9675
* 51 5394
* 51 8644
+ 9677 9678
= 9679 1
+ 8621 9675
+ 5394 9678
= 9682 8703
spec 56 8624 2103
refl 9681
law 9685
subst 9683 9675 8624 9684 9686
+ 1 9678
= 9679 9688
spec 56 8621 2103
refl 9676
law 9691
subst 9689 9674 8621 9690 9692
subst 9680 9681 9478 9687 9693
* 51 8703
+ 9677 55
= 9695 9696
spec 9277 8621 9278
spec 9697 8624 9698
subst 9673 9676 9478 9694 9699
refl 9491
law 9701
subst 9672 9489 9478 9700 9702
subst 9495 9496 9483 9670 9703
spec 8177 9478 8178
subst 9482 9491 9483 9704 9705
subst 9482 9483 8633 9488 9706
* 7632 7935
* 7702 7942
= 9709 8175
= 7942 1
* 1 5415
+ 64 9712
* 9713 127
+ 5398 6457
* 9715 435
= 9716 1
* 64 127
* 9712 127
+ 9718 9719
* 6457 435
+ 5463 9721
= 9722 1
+ 8621 9719
+ 5394 9721
= 9725 8703
= 9721 1
* 5415 127
* 1 9728
* 5417 435
* 5 9730
= 9731 59
= 9730 1
* 435 127
* 5 9734
* 17 9525
= 9736 70
spec 5409 127 5410
refl 9735
law 9739
subst 9737 9734 8622 9738 9740
spec 5420 127 5426
subst 9733 9735 8623 9741 9742
refl 9729
law 9744
subst 9732 9728 8623 9743 9745
* 6457 1
* 5 5418
= 9747 9748
spec 85 5415 9156
spec 9749 127 9750
subst 9727 9729 8624 9746 9751
refl 9724
law 9753
subst 9726 9719 8624 9752 9754
+ 1 9721
= 9722 9756
spec 9343 127 9344
refl 9720
law 9759
subst 9757 9718 8621 9758 9760
subst 9723 9724 9478 9755 9761
* 9715 1
+ 9341 9747
= 9763 9764
spec 9357 9712 9358
spec 9765 127 9766
subst 9717 9720 9478 9762 9767
= 7942 9151
= 7941 1
+ 1 9151
* 5 9771
* 17 9364
= 9773 1
* 5 9151
+ 59 9775
* 17 6481
+ 69 9777
= 9778 1
+ 64 9775
+ 5398 9777
= 9781 9375
= 9777 1
* 64 435
spec 9343 435 9344
= 5385 5408
refl 1549
law 9787
subst 9786 59 64 9389 9788
= 1 5385
spec 84 435 9394
subst 9790 1549 9775 9791 9788
subst 9783 1549 9784 9789 9792
subst 9783 9784 9712 9785 9793
refl 9780
law 9795
subst 9782 9775 9712 9794 9796
+ 1 9777
= 9778 9798
refl 9776
law 9800
subst 9799 59 64 9389 9801
subst 9779 9780 9713 9797 9802
* 112 8
+ 148 324
= 9804 9805
all 9806
spec 74 5 2103
spec 9807 1 9808
spec 72 9151 9809
subst 9774 9776 9713 9803 9810
= 7941 70
= 983 1
* 7748 1
= 9430 1
+ 55 9159
= 9433 1
+ 1 9159
= 9436 8
refl 9818
law 9820
subst 9819 9159 9151 9164 9821
+ 1 6489
= 9433 9823
spec 56 1 2103
refl 9816
law 9826
subst 9824 55 1 9825 9827
subst 9817 9818 9771 9822 9828
spec 8143 1 8144
subst 9815 9816 9771 9829 9830
= 983 64
refl 6791
law 9833
subst 9832 634 7748 7797 9834
subst 9813 9814 9771 9831 9835
refl 7934
law 9837
subst 9812 6791 9771 9836 9838
subst 9770 9772 9713 9811 9839
subst 9769 7934 9713 9840 8351
subst 9711 9714 9478 9768 9841
refl 9708
law 9843
subst 9710 7935 9478 9842 9844
* 1 7942
= 7943 9846
refl 7936
law 9848
subst 9847 844 7632 7739 9849
subst 9477 9708 9479 9845 9850
subst 9477 9479 8633 9707 9851
refl 7940
law 9853
subst 9476 7936 8633 9852 9854
subst 7948 9003 8642 9474 9855
subst 7948 8642 8637 9002 9856
subst 8638 7940 8637 9857 9854
* 5 8614
* 1 9859
+ 9860 9293
+ 9712 9861
+ 64 9862
+ 112 127
* 9863 9864
* 17 8645
* 5 9866
+ 9867 9296
+ 6457 9868
+ 5398 9869
+ 127 435
* 9870 9871
= 9872 1
+ 8610 8621
+ 9874 8672
+ 8656 5394
+ 9876 8677
= 9877 1
+ 9876 1
= 9879 8737
spec 9061 8621 9062
spec 9880 8672 9881
subst 9878 8682 8637 8735 9882
* 64 9864
* 9862 9864
+ 9884 9885
* 5398 9871
* 9869 9871
+ 9887 9888
= 9889 1
+ 9874 9885
+ 9876 9888
= 9892 9879
= 9888 1
+ 8613 8624
+ 9895 8749
+ 8658 8644
+ 9897 8754
= 9898 1
+ 9897 1
= 9900 8803
* 112 8649
* 17 9902
+ 9903 5
+ 9904 1
+ 9903 8
= 9905 9906
all 9907
spec 23 8613 2103
spec 9908 8624 9909
spec 9901 8749 9910
subst 9899 8766 8672 8801 9911
* 9712 9864
* 9861 9864
+ 9913 9914
* 6457 9871
* 9868 9871
+ 9916 9917
= 9918 1
+ 9895 9914
+ 9897 9917
= 9921 9900
= 9917 1
+ 8617 8627
+ 9924 8823
+ 8661 8648
+ 9926 8828
= 9927 1
+ 9926 1
= 9929 8871
* 435 8855
* 112 9931
* 17 9932
+ 9933 5
+ 9934 1
+ 9933 8
= 9935 9936
all 9937
spec 23 8617 2103
spec 9938 8627 9939
spec 9930 8823 9940
subst 9928 8847 8749 8869 9941
* 9860 9864
* 9293 9864
+ 9943 9944
* 9867 9871
* 9296 9871
+ 9946 9947
= 9948 1
+ 9924 9944
+ 9926 9947
= 9951 9929
= 9947 1
* 9293 127
+ 9301 9954
* 9296 435
+ 9304 9956
= 9957 1
+ 8619 9954
+ 8664 9956
= 9960 8701
= 9956 1
* 1 9619
* 6483 435
* 5 9964
= 9965 59
= 9964 1
subst 9967 9613 8629 9618 9620
refl 9963
law 9969
subst 9966 9619 8629 9968 9970
spec 9332 127 9333
subst 9962 9963 8630 9971 9972
refl 9959
law 9974
subst 9961 9954 8630 9973 9975
+ 1 9956
= 9957 9977
refl 9955
law 9979
subst 9978 9301 8619 9335 9980
subst 9958 9959 8823 9976 9981
* 9296 128
+ 9304 9330
= 9983 9984
* 112 761
* 17 9986
* 9987 8
* 9987 5
* 9987 1
+ 9989 9990
= 9988 9991
all 9992
spec 74 9293 2103
spec 9993 112 9994
spec 9985 127 9995
subst 9953 9955 8823 9982 9996
refl 9950
law 9998
subst 9952 9944 8823 9997 9999
+ 1 9947
= 9948 10001
= 9946 1
* 9860 112
* 9860 127
+ 10004 10005
* 9867 127
* 9867 435
+ 10007 10008
= 10009 1
+ 8617 10005
+ 8661 10008
= 10012 8699
= 10008 1
* 9859 127
* 1 10015
* 9866 435
* 5 10017
= 10018 59
= 10017 1
* 8614 127
* 5 10021
* 8645 435
* 17 10023
= 10024 70
= 10023 1
* 435 8628
* 583 8649
= 10028 1
* 8622 583
* 8614 1
* 435 5381
= 10031 10032
spec 9538 435 9539
spec 10033 583 10034
* 9734 583
* 9525 590
= 10037 6461
refl 10036
law 10039
subst 10038 9734 8622 9738 10040
= 1 10037
* 9525 1
* 583 9159
= 10043 10044
spec 5446 127 5447
spec 10045 583 10046
subst 10042 10036 10027 10047 10040
subst 10029 10036 10030 10041 10048
subst 10029 10030 8625 10035 10049
* 435 9113
* 583 9543
= 10052 5381
refl 10051
law 10054
subst 10053 9113 8628 9546 10055
* 8645 1
* 583 5380
= 10057 10058
spec 5446 583 5447
spec 10059 127 10060
subst 10026 10051 10027 10056 10061
subst 10026 10027 8625 10050 10062
refl 10022
law 10064
subst 10025 10021 8625 10063 10065
* 9866 1
* 17 10057
= 10067 10068
spec 5424 8614 5425
spec 10069 127 10070
subst 10020 10022 8626 10066 10071
refl 10016
law 10073
subst 10019 10015 8626 10072 10074
* 9867 1
* 5 10067
= 10076 10077
spec 85 9859 9156
spec 10078 127 10079
subst 10014 10016 8627 10075 10080
refl 10011
law 10082
subst 10013 10005 8627 10081 10083
+ 1 10008
= 10009 10085
= 10007 1
* 9859 112
* 1 10088
* 9866 127
* 5 10090
= 10091 59
= 10090 1
* 8614 112
* 5 10094
* 8645 127
* 17 10096
= 10097 70
= 10096 1
* 435 5405
* 583 9318
= 10101 5381
refl 10100
law 10103
subst 10102 5405 7999 9321 10104
spec 10059 112 10060
subst 10099 10100 9094 10105 10106
subst 10099 9094 8615 9129 10107
refl 10095
law 10109
subst 10098 10094 8615 10108 10110
spec 10069 112 10070
subst 10093 10095 8616 10111 10112
refl 10089
law 10114
subst 10092 10088 8616 10113 10115
spec 10078 112 10079
subst 10087 10089 8617 10116 10117
refl 10006
law 10119
subst 10086 10004 8617 10118 10120
subst 10010 10011 9924 10084 10121
* 9867 128
+ 10007 10076
= 10123 10124
* 112 8855
* 17 10126
* 10127 8
* 10127 5
* 10127 1
+ 10129 10130
= 10128 10131
all 10132
spec 74 9860 2103
spec 10133 112 10134
spec 10125 127 10135
subst 10003 10006 9924 10122 10136
refl 9945
law 10138
subst 10002 9943 9924 10137 10139
subst 9949 9950 9925 10000 10140
* 9868 1
+ 10076 9330
= 10142 10143
+ 10127 5
* 10145 1
+ 10130 59
= 10146 10147
all 10148
spec 80 9860 2103
spec 10149 9293 10150
spec 10144 9864 10151
subst 9923 9945 9925 10141 10152
subst 9923 9925 8749 9942 10153
refl 9920
law 10155
subst 9922 9914 8749 10154 10156
+ 1 9917
= 9918 10158
= 9916 1
* 9712 112
+ 10161 9719
* 6457 127
+ 10163 9721
= 10164 1
+ 8613 9719
+ 8658 9721
= 10167 8692
refl 10166
law 10169
subst 10168 9719 8624 9752 10170
= 10164 9756
= 10163 1
* 1 9196
* 5417 127
* 5 10175
= 10176 59
= 10175 1
subst 10178 9190 8612 9195 9197
refl 10174
law 10180
subst 10177 9196 8612 10179 10181
spec 9749 112 9750
subst 10173 10174 8613 10182 10183
refl 10162
law 10185
subst 10172 10161 8613 10184 10186
subst 10165 10166 9895 10171 10187
* 6457 128
+ 10163 9747
= 10189 10190
* 17 8068
* 10192 8
* 10192 5
* 10192 1
+ 10194 10195
= 10193 10196
all 10197
spec 74 9712 2103
spec 10198 112 10199
spec 10191 127 10200
subst 10160 10162 9895 10188 10201
refl 9915
law 10203
subst 10159 9913 9895 10202 10204
subst 9919 9920 9896 10157 10205
* 9869 1
+ 9747 10142
= 10207 10208
+ 10192 5
* 10210 1
+ 10195 59
= 10211 10212
all 10213
spec 80 9712 2103
spec 10214 9861 10215
spec 10209 9864 10216
subst 9894 9915 9896 10206 10217
subst 9894 9896 8672 9912 10218
refl 9891
law 10220
subst 9893 9885 8672 10219 10221
+ 1 9888
= 9889 10223
= 9887 1
+ 9300 9718
+ 9303 5463
= 10227 1
+ 8610 9718
+ 8656 5463
= 10230 8685
refl 10229
law 10232
subst 10231 9718 8621 9758 10233
+ 1 5463
= 10227 10235
refl 10226
law 10237
subst 10236 9300 8610 9345 10238
subst 10228 10229 9874 10234 10239
* 5398 128
+ 9303 9341
= 10241 10242
* 5400 8
* 5400 5
+ 10245 5464
= 10244 10246
all 10247
spec 74 64 2103
spec 10248 112 10249
spec 10243 127 10250
subst 10225 10226 9874 10240 10251
refl 9886
law 10253
subst 10224 9884 9874 10252 10254
subst 9890 9891 9875 10222 10255
* 9870 1
+ 9341 10207
= 10257 10258
spec 9357 9862 9358
spec 10259 9864 10260
subst 9873 9886 9875 10256 10261
subst 9873 9875 8637 9883 10262
* 9863 902
* 9870 1696
= 10265 10257
+ 1 435
= 2404 10267
spec 15 127 2103
spec 10268 112 10269
refl 10264
law 10271
subst 10266 902 9864 10270 10272
* 1 1696
= 7932 10274
= 7931 1
* 9364 9771
* 9366 9364
= 10278 1
+ 9713 9861
+ 9715 1
+ 6457 1
+ 5398 10282
= 10281 10283
+ 9353 1
+ 5400 8
= 10285 10286
all 10287
spec 23 64 2103
spec 10288 9712 10289
spec 10284 9861 10290
* 6481 9771
+ 9772 10292
* 6483 9364
+ 9773 10294
= 10295 1
+ 9713 10292
+ 9715 10294
= 10298 10281
= 10294 1
+ 9293 9860
+ 9296 1
+ 1 9296
= 10302 10303
spec 15 9293 2103
spec 10304 9860 10305
* 6481 9151
+ 9153 10307
* 6483 6481
+ 9370 10309
= 10310 1
+ 9293 10307
+ 9296 10309
= 10313 10302
= 10309 1
* 5 9567
* 5 8645
* 17 10317
= 10318 1
* 64 8614
spec 9343 8614 9344
* 59 8614
* 69 8645
* 1 8645
= 10323 10324
refl 10322
law 10326
subst 10325 59 64 9389 10327
= 1 10323
spec 84 8614 9394
subst 10329 10322 10316 10330 10327
subst 10319 10322 10320 10328 10331
subst 10319 10320 9860 10321 10332
* 583 9151
* 5 10334
* 590 6481
* 17 10336
= 10337 70
= 10336 1
* 1 9525
* 5 9527
= 10341 59
refl 10340
law 10343
subst 10342 9525 8614 9530 10344
* 5408 435
spec 9584 435 9585
* 5381 435
* 5442 583
= 10349 5408
refl 10348
law 10351
subst 10350 5381 5408 9401 10352
= 1 10349
spec 5445 435 9595
subst 10354 10348 10334 10355 10352
subst 10339 10348 10346 10353 10356
subst 10339 10346 10340 10347 10357
subst 10339 10340 9567 10345 10358
refl 10335
law 10360
subst 10338 10334 9567 10359 10361
spec 6486 9151 6487
subst 10315 10335 10316 10362 10363
subst 10315 10316 9860 10333 10364
refl 10312
law 10366
subst 10314 10307 9860 10365 10367
+ 1 10309
= 10310 10369
refl 10308
law 10371
subst 10370 9153 9293 9407 10372
subst 10311 10312 10301 10368 10373
* 6483 8
+ 9370 6484
= 10375 10376
* 9986 8
* 9986 5
* 9986 1
+ 10379 10380
= 10378 10381
all 10382
spec 74 6481 2103
spec 10383 1 10384
spec 10377 9151 10385
subst 10300 10308 10301 10374 10386
subst 10300 10301 9861 10306 10387
refl 10297
law 10389
subst 10299 10292 9861 10388 10390
+ 1 10294
= 10295 10392
refl 10293
law 10394
subst 10393 9772 9713 9811 10395
subst 10296 10297 10280 10391 10396
spec 9419 9771 9425
subst 10279 10293 10280 10397 10398
subst 10279 10280 9863 10291 10399
* 9364 6791
* 9366 983
= 10402 9417
refl 10401
law 10404
subst 10403 6791 9771 9836 10405
* 1 983
= 7931 10407
refl 6792
law 10409
subst 10408 983 9364 9455 10410
subst 10276 10401 10277 10406 10411
subst 10276 10277 9863 10400 10412
refl 6793
law 10414
subst 10275 6792 9863 10413 10415
subst 7933 10264 9865 10273 10416
subst 7933 9865 8637 10263 10417
subst 7933 8637 7940 9858 10418
subst 7933 7940 6794 8608 10419
mp 6795 7930 10420
mp 6790 2103 10421
intro 10422
gen 10423
mp 5275 5276 10424
intro 10425
dne 10426
mp 6759 2103 10427
intro 10428
gen 10429
mp 5275 5276 10430
intro 10431
dne 10432
mp 6727 2103 10433
intro 10434
gen 10435
mp 5275 5276 10436
intro 10437
dne 10438
intro 10439
intro 10440
intro 10441
gen 10442
gen 10443
gen 10444
gen 10445
gen 10446
mp 1734 6702 10447
intro 10448
mp 1221 2103 2103
intro 10450
intro 10451
mp 1223 2103 10452
intro 10453
dne 10454
spec 1116 112 2103
mp 1044 10456 2103
intro 10457
mp 1118 10455 10458
= 5390 112
= 5391 127
* 127 112
* 10462 590
= 10463 435
* 9734 761
= 10465 583
* 9525 794
= 10467 1
= 1 590
= 4303 1132
imp 10470 89
all 10471
imp 10472 89
+ 1137 794
= 17 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10473 10479
imp 10480 89
imp 10481 89
imp 1128 10482
imp 10483 89
imp 10484 89
imp 247 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
= 5568 3530
imp 10494 89
all 10495
imp 10496 89
+ 3535 904
= 17 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10497 10503
imp 10504 89
imp 10505 89
imp 3528 10506
imp 10507 89
imp 10508 89
imp 247 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
= 736 3530
imp 10518 89
all 10519
imp 10520 89
+ 3535 112
= 17 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10521 10527
imp 10528 89
imp 10529 89
imp 3528 10530
imp 10531 89
imp 10532 89
imp 247 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
= 590 1
imp 10541 10542
imp 10517 10543
= 736 4323
imp 10545 89
all 10546
imp 10547 89
+ 4328 112
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10556 89
imp 4321 10557
imp 10558 89
imp 10559 89
imp 247 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 104
imp 5640 10569
all 10570
spec 1451 904 2103
spec 10571 583 10572
spec 10544 17 10573
mp 10493 10574 2103
mp 1157 10575 2103
refl 583
law 10577
subst 10469 583 17 10576 10578
* 9151 794
= 10580 112
= 1 583
= 3510 1169
imp 10583 89
all 10584
imp 10585 89
+ 1174 761
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
imp 10594 89
imp 1165 10595
imp 10596 89
imp 10597 89
imp 247 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
= 736 1132
imp 10607 89
all 10608
imp 10609 89
+ 1137 112
= 17 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 10618 89
imp 1128 10619
imp 10620 89
imp 10621 89
imp 247 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
= 583 1
imp 10630 10631
imp 10493 10632
imp 10541 104
imp 5537 10634
all 10635
spec 1451 794 2103
spec 10636 435 10637
spec 10633 5 10638
mp 10606 10639 2103
mp 1194 10640 2103
refl 435
law 10642
subst 10582 435 5 10641 10643
* 70 794
= 10645 112
= 1 435
= 1107 1523
imp 10648 89
all 10649
imp 10650 89
+ 1528 590
= 17 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 89
imp 1520 10660
imp 10661 89
imp 10662 89
imp 247 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
= 3510 1488
imp 10672 89
all 10673
imp 10674 89
+ 1493 761
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 10683 89
imp 1485 10684
imp 10685 89
imp 10686 89
imp 247 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
= 435 1
imp 7834 10696
imp 10695 10697
= 736 1169
imp 10699 89
all 10700
imp 10701 89
+ 1174 112
= 17 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10710 89
imp 1165 10711
imp 10712 89
imp 10713 89
imp 247 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 104
imp 1194 10723
all 10724
spec 1451 590 2103
spec 10725 127 10726
spec 10698 1 10727
mp 10671 10728 2103
imp 582 286
all 10730
all 10731
* 369 5
s 10733
= 633 10734
imp 10735 89
all 10736
imp 10737 89
* 1 10734
+ 10739 127
= 17 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10738 10745
imp 10746 89
imp 10747 89
imp 10732 10748
imp 10749 89
imp 10750 89
imp 247 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
+ 794 590
= 1119 10760
+ 1 127
+ 1 761
= 10762 10763
= 127 761
imp 10764 10765
= 10267 13
= 435 5
imp 10767 10768
all 10769
spec 46 112 2103
spec 10770 590 10771
spec 10766 794 10772
+ 904 127
= 10774 1
+ 904 761
= 1 10776
refl 10760
law 10778
subst 10777 10760 904 2103 10779
subst 10775 904 10760 10780 2103
mp 10761 10773 10781
subst 10759 112 590 10782 2103
mp 5323 10729 10783
refl 127
law 10785
subst 10647 127 1 10784 10786
subst 10646 1 127 10787 2103
subst 10581 5 435 10644 10788
subst 10468 17 583 10579 10789
intro 10790
mp 1196 2103 2103
intro 10792
intro 10793
mp 1198 2103 10794
intro 10795
dne 10796
mp 1196 10791 10797
intro 10798
mp 1009 2103 2103
intro 10800
intro 10801
mp 1198 2103 10802
intro 10803
dne 10804
mp 1009 10799 10805
intro 10806
mp 1199 2103 2103
intro 10808
intro 10809
mp 1201 2103 10810
intro 10811
dne 10812
mp 1199 10807 10813
intro 10814
mp 1194 2103 2103
intro 10816
intro 10817
mp 1201 2103 10818
intro 10819
dne 10820
mp 1194 10815 10821
intro 10822
mp 1202 2103 2103
intro 10824
intro 10825
mp 1204 2103 10826
intro 10827
dne 10828
mp 1202 10823 10829
intro 10830
mp 1157 2103 2103
intro 10832
intro 10833
mp 1204 2103 10834
intro 10835
dne 10836
mp 1157 10831 10837
intro 10838
mp 1205 2103 2103
intro 10840
intro 10841
mp 1207 2103 10842
intro 10843
dne 10844
mp 1205 10839 10845
intro 10846
mp 1120 2103 2103
intro 10848
intro 10849
mp 1207 2103 10850
intro 10851
dne 10852
mp 1120 10847 10853
intro 10854
mp 1208 10855 2103
mp 10466 2103 10856
intro 10857
gen 10858
mp 1210 2103 10859
intro 10860
dne 10861
mp 10464 2103 10862
intro 10863
gen 10864
mp 1213 2103 10865
intro 10866
dne 10867
mp 10461 2103 10868
intro 10869
gen 10870
mp 1216 2103 10871
intro 10872
dne 10873
mp 10460 2103 10874
intro 10875
gen 10876
mp 1219 10459 10877
intro 10878
dne 10879
intro 10880
intro 10881
intro 10882
intro 10883
intro 10884
gen 10885
gen 10886
gen 10887
gen 10888
gen 10889
gen 10890
gen 10891
mp 1464 10449 10892
intro 10893
= 633 6611
imp 10895 89
all 10896
imp 10897 89
+ 6616 127
= 17 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10898 10904
imp 10905 89
imp 10906 89
imp 6609 10907
imp 10908 89
imp 10909 89
imp 247 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 6636 104
imp 10918 10919
all 10920
all 10921
imp 1451 10922
all 10923
imp 1351 104
imp 1292 10925
all 10926
all 10927
ind 1451
spec 1353 5 2103
mp 1292 10930 2103
subst 4625 51 1 6597 10931
intro 10932
intro 10933
gen 10934
gen 10935
mp 10928 10929 10936
= 17 374
imp 10938 89
imp 1009 10939
imp 10940 89
imp 10941 89
all 10942
= 169 913
imp 10944 89
all 10945
imp 10946 89
imp 10947 286
all 10948
all 10949
* 3053 5
s 10951
= 736 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 112
= 17 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
imp 10965 89
imp 10950 10966
imp 10967 89
imp 10968 89
imp 247 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
= 5 642
imp 10978 89
imp 5352 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10977 10984
spec 1422 17 2103
spec 10985 5 10986
mp 10918 10987 2103
= 17 642
imp 10989 89
imp 5352 10990
imp 10991 89
imp 10992 89
all 10993
= 633 10952
imp 10995 89
all 10996
imp 10997 89
+ 10957 127
= 17 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10998 11004
imp 11005 89
imp 11006 89
imp 10950 11007
imp 11008 89
imp 11009 89
imp 247 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
= 169 1053
imp 11019 89
all 11020
imp 11021 89
imp 11022 286
all 11023
all 11024
* 3435 5
s 11026
= 736 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 112
= 17 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
imp 11040 89
imp 11025 11041
imp 11042 89
imp 11043 89
imp 247 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
= 5 6791
imp 11053 89
imp 5273 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11052 11059
spec 1422 112 2103
spec 11060 5 11061
mp 11018 11062 2103
= 7950 1
mp 10989 2103 2103
intro 11065
intro 11066
mp 10991 2103 11067
intro 11068
dne 11069
subst 3852 17 642 11070 3854
= 7950 6791
imp 5273 4625
imp 940 11073
imp 5856 104
imp 1830 11075
all 11076
spec 11077 5 2103
spec 11074 1 11078
= 112 639
imp 11080 89
imp 975 11081
mp 975 2103 2103
intro 11083
intro 11084
mp 11082 2103 11085
intro 11086
dne 11087
mp 975 11079 11088
mp 5352 2103 2103
intro 11090
intro 11091
mp 10991 2103 11092
intro 11093
dne 11094
mp 5352 11089 11095
refl 639
law 11097
subst 11072 5 1 11096 11098
subst 11064 642 17 11071 11099
mp 11080 2103 2103
intro 11101
intro 11102
mp 11082 2103 11103
intro 11104
dne 11105
subst 5389 639 17 11100 11106
mp 3824 2103 11107
intro 11108
gen 11109
mp 10994 11063 11110
intro 11111
dne 11112
mp 37 2103 11113
intro 11114
gen 11115
mp 10943 10988 11116
intro 11117
dne 11118
intro 11119
intro 11120
gen 11121
gen 11122
intro 11123
gen 11124
mp 10924 10937 11125
mp 1452 10894 11126
intro 11127
imp 10943 89
= 112 642
imp 11130 89
imp 5352 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
s 7950
= 7 11137
imp 11138 89
all 11139
imp 11140 89
* 1 11137
+ 11142 5
= 112 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
imp 11150 89
all 11151
= 435 259
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 257 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
all 11162
spec 406 5 2103
spec 11163 1 11164
spec 404 112 11165
= 127 6791
imp 11167 89
imp 5273 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
spec 11171 1 2103
= 127 240
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 238 11179
imp 11180 89
= 583 259
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 257 11186
imp 11187 89
= 583 278
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 276 11193
imp 11194 89
imp 11188 11195
imp 979 11196
all 11197
all 11198
= 169 984
imp 11200 89
all 11201
imp 11202 89
+ 989 17
= 127 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11203 11209
imp 11210 89
imp 11211 89
imp 11199 11212
imp 11213 89
imp 11214 89
imp 11181 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
spec 5350 17 2103
s 7975
= 232 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 51
= 112 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
* 270 127
s 11236
= 269 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 267
= 435 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
imp 818 11250
imp 1382 11251
all 11252
all 11253
imp 11254 11151
imp 11255 89
imp 11256 89
imp 11235 11257
imp 11258 89
spec 11218 5 2103
mp 11235 2103 2103
= 7 455
imp 11262 89
all 11263
imp 11264 89
* 1 455
+ 11266 5
= 583 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11265 11272
imp 11273 89
+ 10734 1
* 2613 435
s 11276
= 11275 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 10733
= 583 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
imp 11274 11290
imp 3618 11291
* 270 583
s 11293
= 269 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 267
= 590 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
imp 599 11307
imp 11022 11308
all 11309
spec 11310 5 2103
spec 11292 1 11311
= 2273 948
imp 11313 89
all 11314
imp 11315 89
= 5507 5
imp 11317 89
all 11318
imp 11319 89
= 736 5
imp 11321 89
all 11322
imp 11323 89
imp 11320 11324
imp 3585 11325
imp 108 3833
imp 2858 11327
all 11328
spec 125 6 2103
spec 11329 583 11330
spec 11326 844 11331
mp 1382 11332 2103
spec 102 583 2103
mp 11316 11333 11334
mp 6606 11312 11335
mp 818 11336 2103
intro 11337
intro 11338
gen 11339
gen 11340
mp 11254 2103 11341
mp 11150 11342 2103
intro 11343
mp 11256 11261 11344
intro 11345
mp 11259 11260 11346
intro 11347
mp 11220 11221 11348
intro 11349
mp 5352 2103 11350
+ 1387 1
* 1653 17
s 11353
= 11352 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 1386
= 112 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
= 633 11354
imp 11368 89
all 11369
imp 11370 89
+ 11359 127
= 112 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
* 3053 112
s 11380
= 912 11381
imp 11382 89
all 11383
imp 11384 89
* 1 11381
+ 11386 435
= 127 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11385 11392
imp 11393 89
= 7 11381
imp 11395 89
all 11396
imp 11397 89
+ 11386 5
= 127 11399
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 11398 11404
imp 11405 89
imp 11406 5389
imp 11394 11407
* 3435 127
s 11409
= 169 11410
imp 11411 89
all 11412
imp 11413 89
* 1 11410
+ 11415 17
= 435 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11414 11421
imp 11422 89
= 7 11410
imp 11424 89
all 11425
imp 11426 89
+ 11415 5
= 435 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 104
imp 11423 11436
all 11437
= 169 455
imp 11439 89
all 11440
imp 11441 89
+ 11266 17
= 583 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
imp 11274 104
imp 11450 11451
all 11452
all 11453
= 590 533
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 531 11459
imp 11460 89
= 590 688
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 687 11466
imp 11467 89
imp 11468 104
imp 11461 11469
all 11470
all 11471
all 11472
spec 701 17 2103
spec 11473 5 11474
spec 11454 632 11475
spec 11438 112 11476
spec 11408 642 11477
mp 11379 11478 2103
= 912 634
imp 11480 89
all 11481
imp 11482 89
= 2993 844
imp 11484 89
all 11485
imp 11486 89
s 7953
= 7 11488
imp 11489 89
all 11490
imp 11491 89
* 1 11488
+ 11493 5
= 127 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11492 11499
imp 11500 89
+ 984 1
= 11502 11381
imp 11503 89
all 11504
imp 11505 89
+ 11386 983
= 127 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11506 11512
imp 11513 89
imp 11501 11514
imp 11487 11515
imp 6606 11251
all 11517
spec 11518 127 2103
spec 11516 1 11519
spec 92 632 2103
mp 11483 11520 11521
mp 11150 11522 2103
mp 11367 11479 11523
mp 11130 11351 11524
intro 11525
mp 11133 11174 11526
intro 11527
mp 11173 2103 11528
intro 11529
gen 11530
mp 11152 11166 11531
intro 11532
dne 11533
intro 11534
mp 1366 2103 2103
intro 11536
intro 11537
mp 1368 2103 11538
intro 11539
dne 11540
mp 1366 11535 11541
intro 11542
mp 851 2103 2103
intro 11544
intro 11545
mp 1368 2103 11546
intro 11547
dne 11548
mp 851 11543 11549
intro 11550
mp 1369 2103 2103
intro 11552
intro 11553
mp 1371 2103 11554
intro 11555
dne 11556
mp 1369 11551 11557
intro 11558
mp 247 2103 2103
intro 11560
intro 11561
mp 1371 2103 11562
intro 11563
dne 11564
mp 247 11559 11565
intro 11566
mp 1372 11567 2103
mp 11136 2103 11568
intro 11569
gen 11570
mp 1374 2103 11571
intro 11572
dne 11573
mp 11129 2103 11574
intro 11575
gen 11576
mp 1377 2103 11577
intro 11578
dne 11579
intro 11580
gen 11581
gen 11582
mp 1423 11128 11583
intro 11584
= 5 51
= 17 51
= 633 11222
imp 11588 89
all 11589
imp 11590 89
+ 11227 127
= 112 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
= 7 11222
imp 11600 89
all 11601
imp 11602 89
+ 11227 5
= 112 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11611 3828
imp 11599 11612
s 7978
= 169 11614
imp 11615 89
all 11616
imp 11617 89
* 1 11614
+ 11619 17
= 127 11620
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 11618 11625
imp 11626 89
= 7 11614
imp 11628 89
all 11629
imp 11630 89
+ 11619 5
= 127 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 104
imp 11627 11640
all 11641
= 583 533
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 531 11647
imp 11648 89
= 583 688
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 687 11654
imp 11655 89
imp 11656 104
imp 11649 11657
all 11658
all 11659
all 11660
spec 701 5 2103
spec 11661 1 11662
spec 699 0 11663
spec 11642 17 11664
spec 11613 51 11665
mp 1339 11666 2103
mp 247 11667 2103
intro 11668
mp 1339 2103 2103
intro 11670
intro 11671
mp 1341 2103 11672
intro 11673
dne 11674
mp 1339 11669 11675
intro 11676
mp 289 2103 2103
intro 11678
intro 11679
mp 1341 2103 11680
intro 11681
dne 11682
mp 289 11677 11683
intro 11684
mp 1342 2103 2103
intro 11686
intro 11687
mp 1344 2103 11688
intro 11689
dne 11690
mp 1342 11685 11691
intro 11692
mp 1344 2103 11562
intro 11694
dne 11695
mp 247 11693 11696
intro 11697
mp 1345 11698 2103
mp 11587 2103 11699
intro 11700
gen 11701
mp 1347 2103 11702
intro 11703
dne 11704
mp 11586 2103 11705
intro 11706
gen 11707
mp 1350 2103 11708
intro 11709
dne 11710
intro 11711
gen 11712
mp 1354 11585 11713
intro 11714
imp 204 89
spec 630 1 2103
spec 629 5 11717
mp 11716 11718 2103
mp 186 2103 11719
intro 11720
dne 11721
intro 11722
gen 11723
gen 11724
mp 1327 11715 11725
intro 11726
imp 251 1241
= 2 17
imp 11729 89
all 11730
imp 11731 89
= 1243 435
imp 940 1301
imp 11734 89
imp 11735 89
imp 11733 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11732 11750
imp 11751 89
imp 11728 11752
imp 11753 89
* 55 51
= 11755 1
+ 0 5
= 11757 5
+ 0 17
= 11759 17
= 11755 5
= 736 0
imp 11762 89
all 11763
imp 11764 89
imp 11765 1241
= 2 112
imp 11767 89
all 11768
imp 11769 89
= 1243 583
imp 1080 1301
imp 11772 89
imp 11773 89
imp 11771 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11770 11788
imp 11789 89
imp 11766 11790
imp 11791 89
imp 11761 11792
imp 1412 11793
imp 301 11794
imp 1447 11795
imp 11760 11796
= 1243 112
= 633 0
imp 11799 89
all 11800
imp 11801 89
imp 11802 1241
= 2 127
imp 11804 89
all 11805
imp 11806 89
= 1243 590
imp 1806 1301
imp 11809 89
imp 11810 89
imp 11808 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11807 11825
imp 11826 89
imp 11803 11827
imp 11828 89
imp 1294 11829
imp 1009 11830
imp 1292 11831
imp 2385 11832
imp 11798 11833
all 11834
+ 0 127
= 11836 127
= 912 0
imp 11838 89
all 11839
imp 11840 89
imp 11841 1241
= 2 435
imp 11843 89
all 11844
imp 11845 89
= 1243 761
imp 1513 1301
imp 11848 89
imp 11849 89
imp 11847 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11846 11864
imp 11865 89
imp 11842 11866
imp 11867 89
imp 1294 11868
imp 5352 11869
imp 1292 11870
imp 1268 11871
imp 11837 11872
all 11873
all 11874
= 2993 0
imp 11876 89
all 11877
imp 11878 89
imp 11879 1241
= 2 583
imp 11881 89
all 11882
imp 11883 89
= 1243 794
imp 3027 1301
imp 11886 89
imp 11887 89
imp 11885 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11884 11902
imp 11903 89
imp 11880 11904
imp 11905 89
imp 1294 11906
imp 1009 11907
imp 1292 11908
imp 940 11909
imp 11733 11910
all 11911
all 11912
all 11913
= 1107 0
imp 11915 89
all 11916
imp 11917 89
imp 11918 1112
= 2 590
imp 11920 89
all 11921
imp 11922 89
= 1243 904
imp 1292 1200
imp 11925 89
imp 11926 89
imp 1157 11927
imp 11928 89
imp 11929 89
imp 11924 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11923 11944
imp 11945 89
imp 11919 11946
imp 11947 89
imp 1106 11948
imp 1009 11949
imp 1292 11950
imp 1080 11951
imp 11771 11952
all 11953
all 11954
all 11955
all 11956
spec 5217 0 5218
spec 11957 51 11958
spec 11914 5 11959
spec 11875 1 11960
spec 11835 51 11961
spec 11797 1 11962
spec 3 5 2103
mp 11758 11963 11964
mp 843 11965 2103
mp 301 11966 2103
mp 843 11967 2103
* 233 51
= 11969 1
= 11969 52
refl 11755
law 11972
subst 11971 55 1 9825 11973
subst 11970 52 1 5234 11974
mp 11756 11968 11975
mp 11754 2103 11976
intro 11977
gen 11978
mp 887 2104 11979
intro 11980
dne 11981
gen 11982
mp 1323 11727 11983
intro 11984
spec 181 583 2103
= 3510 5
imp 11987 89
all 11988
imp 11989 89
imp 2277 11990
imp 4176 11991
= 4303 17
imp 11993 89
all 11994
imp 11995 89
= 4303 5
imp 11997 89
all 11998
imp 11999 89
imp 108 12000
imp 11996 12001
all 12002
spec 125 844 2103
spec 12003 435 12004
spec 11992 583 12005
mp 1111 12006 2103
mp 1118 12007 10458
mp 5137 11986 12008
intro 12009
dne 12010
intro 12011
mp 1113 2103 12012
+ 761 583
= 12014 794
imp 5856 3946
imp 12016 89
imp 12017 89
imp 2434 12018
imp 12019 89
imp 12020 89
imp 3027 12021
imp 12022 89
imp 12023 89
imp 12015 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
spec 1218 112 2103
+ 590 435
= 12037 761
= 1107 1488
imp 12039 89
all 12040
imp 12041 89
+ 1493 590
= 17 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
imp 12050 89
imp 1485 12051
imp 12052 89
imp 12053 89
imp 247 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 8232 89
imp 5273 12063
imp 12064 89
imp 12065 89
imp 1548 12066
imp 12067 89
imp 12068 89
imp 12062 12069
imp 12070 89
imp 12071 89
imp 12038 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
spec 12033 17 2103
= 3312 590
= 2993 1523
imp 12083 89
all 12084
imp 12085 89
+ 1528 583
= 17 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12086 12092
imp 12093 89
imp 12094 89
imp 1520 12095
imp 12096 89
imp 12097 89
imp 247 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 8224 89
imp 5352 12107
imp 12108 89
imp 12109 89
imp 1080 12110
imp 12111 89
imp 12112 89
imp 12106 12113
imp 12114 89
imp 12115 89
imp 12082 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
spec 12078 5 2103
spec 12119 1 2103
mp 1044 2103 2103
mp 1080 2103 2103
mp 1104 2103 2103
mp 1106 10800 2103
intro 12127
mp 1627 12126 12128
intro 12129
mp 1744 12125 12130
intro 12131
mp 1747 12124 12132
intro 12133
mp 1750 12123 12134
intro 12135
mp 12121 12122 12136
intro 12137
mp 12080 12081 12138
intro 12139
mp 12035 12036 12140
intro 12141
intro 12142
mp 1221 12013 12143
intro 12144
intro 12145
intro 12146
intro 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
gen 12153
gen 12154
gen 12155
gen 12156
mp 1236 11985 12157
intro 12158
intro 2771
mp 901 2103 12160
spec 181 5 2103
imp 108 11324
imp 1741 12163
spec 11329 1 11330
spec 12164 5 12165
mp 186 12166 2103
mp 204 12167 2103
mp 4958 12162 12168
intro 12169
dne 12170
intro 12171
mp 1036 12161 12172
intro 12173
intro 12174
gen 12175
gen 12176
mp 1042 12159 12177
intro 12178
imp 358 350
spec 206 5 2103
spec 12180 1 12181
mp 200 12182 2103
imp 1780 443
imp 132 191
imp 12185 89
imp 12184 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
spec 12189 1 2103
intro 2103
mp 890 2103 12193
mp 117 2103 2103
intro 12195
dne 12196
intro 12197
mp 891 12194 12198
intro 12199
mp 894 12192 12200
intro 12201
mp 12191 2103 12202
intro 12203
gen 12204
mp 203 12183 12205
intro 12206
dne 12207
mp 897 2103 12208
intro 12209
+ 1 0
= 12211 5
imp 204 12212
imp 108 900
imp 12214 89
imp 12213 12215
imp 12216 89
spec 895 0 2103
= 4991 1
spec 214 1 2103
spec 213 5 12220
mp 204 12221 2103
mp 108 12222 2103
add0 1
law 12224
subst 12219 1 5 12223 12225
intro 12226
mp 12213 2103 12227
mp 12214 12228 12160
intro 12229
mp 12217 12218 12230
intro 12231
mp 897 2103 12232
intro 12233
mp 200 12210 12234
intro 12235
dne 12236
gen 12237
gen 12238
mp 899 12179 12239
intro 12240
imp 1378 89
all 12242
imp 12243 89
imp 888 12244
all 12245
imp 1351 89
all 12247
imp 12248 89
ind 888
spec 12247 51 2103
mp 301 12251 2103
intro 12252
mp 12249 12250 12253
imp 6636 89
all 12255
imp 12256 89
spec 12255 58 2103
* 634 112
s 12259
+ 12260 1
= 12261 6611
imp 12262 89
all 12263
imp 12264 89
+ 6616 12259
= 17 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 12273 89
imp 6609 12274
imp 12275 89
imp 12276 89
imp 247 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 1412 12285
spec 884 5 2103
spec 12286 1 12287
mp 843 12288 2103
mp 882 12258 12289
intro 12290
mp 12257 2103 12291
intro 12292
gen 12293
mp 887 2103 12294
intro 12295
dne 12296
intro 12297
gen 12298
mp 12246 12254 12299
mp 889 12241 12300
intro 12301
* 634 127
s 12303
+ 12304 1
= 12305 6611
imp 12306 89
all 12307
imp 12308 89
+ 6616 12303
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12317 89
imp 6609 12318
imp 12319 89
imp 12320 89
imp 247 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
* 844 435
s 12330
+ 12331 1
= 12332 10952
imp 12333 89
all 12334
imp 12335 89
+ 10957 12330
= 17 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12336 12342
imp 12343 89
imp 12344 89
imp 10950 12345
imp 12346 89
imp 12347 89
imp 247 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
= 7 452
imp 12357 89
all 12358
imp 12359 89
* 1 452
+ 12361 5
= 583 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 266
imp 10947 12370
all 12371
all 12372
imp 12373 89
imp 12344 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 599 266
imp 11022 12382
all 12383
all 12384
imp 12385 89
imp 11040 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
* 369 17
= 794 763
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 760 12400
imp 12401 89
imp 12402 266
imp 754 12403
all 12404
all 12405
imp 12406 89
imp 750 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
all 12415
all 12416
spec 786 5 2103
spec 12417 1 12418
spec 784 369 12419
spec 12394 12395 12420
* 948 583
s 12422
+ 12423 1
= 12424 11027
imp 12425 89
all 12426
imp 12427 89
+ 11032 12422
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 89
imp 11025 12437
imp 12438 89
imp 12439 89
imp 247 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
* 913 590
s 12449
+ 12450 1
= 12451 3729
imp 12452 89
all 12453
imp 12454 89
+ 3734 12449
= 17 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12455 12461
imp 12462 89
imp 12463 89
imp 3727 12464
imp 12465 89
imp 12466 89
imp 247 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
= 112 240
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 238 12480
imp 12481 89
= 435 278
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 276 12487
imp 12488 89
imp 11159 12489
imp 11022 12490
all 12491
all 12492
= 112 12429
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12428 12498
imp 12499 89
imp 12500 89
imp 12493 12501
imp 12502 89
imp 12503 89
imp 12482 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
spec 12473 5 2103
spec 12507 1 2103
= 232 11614
imp 12512 89
all 12513
imp 12514 89
+ 11619 51
= 127 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
= 302 844
imp 12524 89
all 12525
imp 12526 89
= 302 948
imp 12528 89
all 12529
imp 12530 89
* 51 127
s 12532
= 7 12533
imp 12534 89
all 12535
imp 12536 89
* 1 12533
+ 12538 5
= 435 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12537 12544
imp 12545 89
imp 12546 11611
imp 12531 12547
spec 12372 0 2103
spec 12548 51 12549
spec 306 435 2103
mp 12527 12550 12551
mp 12523 12552 2103
mp 247 2103 12553
= 5 590
imp 12555 89
* 270 435
s 12557
= 269 12558
imp 12559 89
all 12560
imp 12561 89
* 1 12558
+ 12563 267
= 583 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12562 12569
imp 12570 89
= 3710 913
imp 12572 89
all 12573
imp 12574 89
= 2614 1053
imp 12576 89
all 12577
imp 12578 89
* 2613 583
s 12580
= 7 12581
imp 12582 89
all 12583
imp 12584 89
* 1 12581
+ 12586 5
= 590 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12585 12592
imp 12593 89
* 2613 127
s 12595
= 7 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 5
= 435 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
imp 12594 12609
imp 12579 12610
imp 770 12369
imp 3724 12612
all 12613
spec 12614 6 2103
spec 12611 58 12615
= 2614 6
imp 12617 89
all 12618
imp 12619 89
imp 11324 12620
spec 175 6 2103
spec 12621 590 12622
mp 979 12623 2103
mp 12575 12616 12624
= 736 794
imp 12626 89
all 12627
imp 12628 89
* 369 583
s 12630
= 7 12631
imp 12632 89
all 12633
imp 12634 89
* 1 12631
+ 12636 5
= 590 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12635 12642
imp 12643 89
= 11275 12581
imp 12645 89
all 12646
imp 12647 89
+ 12586 10733
= 590 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12648 12654
imp 12655 89
imp 12644 12656
imp 12629 12657
* 270 590
s 12659
= 269 12660
imp 12661 89
all 12662
imp 12663 89
* 1 12660
+ 12665 267
= 761 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12664 12671
imp 12672 89
imp 770 12673
imp 908 12674
all 12675
spec 12676 5 2103
spec 12658 1 12677
mp 979 12678 2103
all 12614
imp 1927 804
all 12681
all 12682
= 736 1053
imp 12684 89
all 12685
imp 12686 89
imp 695 12644
imp 12687 12688
imp 12683 12689
* 168 794
s 12691
= 7 12692
imp 12693 89
all 12694
imp 12695 89
* 1 12692
+ 12697 5
= 904 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12696 12703
imp 12704 89
imp 12705 770
imp 1593 12706
all 12707
all 12708
imp 12369 770
imp 3724 12710
imp 12709 12711
all 12712
* 168 904
s 12714
= 7 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 5
= 1045 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
imp 12728 803
imp 582 12729
all 12730
all 12731
imp 599 803
imp 811 12733
imp 12732 12734
all 12735
all 12736
* 168 1045
s 12738
= 7 12739
imp 12740 89
all 12741
imp 12742 89
* 1 12739
+ 12744 5
= 1166 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12743 12750
imp 12751 89
= 904 592
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 589 12757
imp 12758 89
imp 12752 12759
imp 582 12760
all 12761
all 12762
= 761 714
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 712 12768
imp 12769 89
imp 12770 12705
imp 811 12771
imp 12763 12772
all 12773
all 12774
all 12775
* 168 1166
s 12777
= 7 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 5
= 1129 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 12791 599
imp 582 12792
all 12793
all 12794
imp 818 12728
imp 811 12796
imp 12795 12797
all 12798
all 12799
all 12800
all 12801
= 1158 796
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 793 12807
imp 12808 89
imp 12809 599
imp 582 12810
all 12811
all 12812
= 1166 592
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 589 12818
imp 12819 89
imp 818 12820
imp 811 12821
imp 12813 12822
all 12823
all 12824
all 12825
all 12826
all 12827
spec 827 435 2103
spec 12828 127 12829
spec 12802 112 12830
spec 12776 17 12831
spec 12737 948 12832
spec 12713 5 12833
spec 12690 1 12834
mp 12680 12835 2103
mp 10947 12836 2103
mp 266 12837 2103
mp 12369 12679 12838
mp 12571 12625 12839
intro 12840
= 25 761
imp 12842 89
all 12843
imp 12844 89
imp 4625 89
imp 12846 11324
imp 121 12847
spec 210 5 2103
spec 12848 590 12849
= 736 6
imp 12851 89
all 12852
imp 12853 89
imp 12854 121
spec 338 5 2103
spec 12855 590 12856
mp 10947 12857 2103
mp 12845 12850 12858
mp 12556 12859 2103
mp 979 12841 12860
mp 285 2103 12861
intro 12862
* 6 17
s 12864
+ 12865 1
s 6
* 12867 127
s 12868
= 12866 12869
imp 12870 89
all 12871
imp 12872 89
* 1 12869
+ 12874 12864
= 435 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12873 12880
imp 12881 89
subst 4515 5 590 2103 4772
+ 1055 1
* 1931 127
s 12885
= 12884 12886
imp 12887 89
all 12888
imp 12889 89
* 1 12886
+ 12891 1054
= 435 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12890 12897
imp 12898 89
= 7 6797
imp 12900 89
all 12901
imp 12902 89
* 1 6797
+ 12904 5
= 127 12905
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12903 12910
imp 12911 89
= 1107 6797
imp 12913 89
all 12914
imp 12915 89
+ 12904 590
= 127 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12916 12922
imp 12923 89
= 3510 6824
imp 12925 89
all 12926
imp 12927 89
* 1 6824
+ 12929 761
= 435 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12928 12935
imp 12936 89
= 7 6824
imp 12938 89
all 12939
imp 12940 89
+ 12929 5
= 435 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
imp 12949 10542
imp 12937 12950
= 169 6851
imp 12952 89
all 12953
imp 12954 89
* 1 6851
+ 12956 17
= 583 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12955 12962
imp 12963 89
= 7 6851
imp 12965 89
all 12966
imp 12967 89
+ 12956 5
= 583 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12968 12974
imp 12975 89
imp 12976 104
imp 12964 12977
all 12978
= 169 12631
imp 12980 89
all 12981
imp 12982 89
+ 12636 17
= 590 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12983 12989
imp 12990 89
imp 12644 104
imp 12991 12992
all 12993
all 12994
= 761 533
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 531 13000
imp 13001 89
= 761 688
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 687 13007
imp 13008 89
imp 13009 104
imp 13002 13010
all 13011
all 13012
all 13013
spec 701 112 2103
spec 13014 17 13015
spec 12995 590 13016
spec 12979 583 13017
spec 12951 1 13018
* 913 435
s 13020
= 1107 13021
imp 13022 89
all 13023
imp 13024 89
* 1 13021
+ 13026 590
= 583 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13025 13032
imp 13033 89
= 3510 913
imp 13035 89
all 13036
imp 13037 89
= 4303 1053
imp 13039 89
all 13040
imp 13041 89
* 1053 583
s 13043
= 7 13044
imp 13045 89
all 13046
imp 13047 89
* 1 13044
+ 13049 5
= 590 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13048 13055
imp 13056 89
imp 13057 12949
imp 13042 13058
spec 12614 590 2103
spec 13059 583 13060
spec 92 948 2103
mp 13038 13061 13062
mp 13034 13063 2103
mp 12924 13019 13064
= 169 496
imp 13066 89
all 13067
imp 13068 89
* 1 496
+ 13070 17
= 435 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13069 13076
imp 13077 89
subst 13078 5 590 2103 2103
mp 12912 13065 13079
subst 12899 583 1 13080 2103
subst 12882 590 5 12883 13081
mp 285 2103 13082
intro 13083
mp 12556 12863 13084
intro 13085
dne 13086
intro 13087
intro 13088
gen 13089
gen 13090
mp 10950 2103 13091
mp 12344 13092 2103
intro 13093
mp 12347 12554 13094
intro 13095
mp 12350 12511 13096
intro 13097
mp 12509 12510 13098
intro 13099
intro 13100
mp 12373 2103 2103
intro 13102
intro 13103
mp 12375 2103 13104
intro 13105
dne 13106
mp 12373 13101 13107
intro 13108
mp 12344 2103 2103
intro 13110
intro 13111
mp 12375 2103 13112
intro 13113
dne 13114
mp 12344 13109 13115
intro 13116
mp 12376 13117 2103
mp 12475 2103 13118
intro 13119
gen 13120
mp 12378 2103 13121
intro 13122
dne 13123
mp 12448 2103 13124
intro 13125
gen 13126
mp 12381 12421 13127
intro 13128
dne 13129
intro 13130
mp 750 2103 2103
intro 13132
intro 13133
mp 833 2103 13134
intro 13135
dne 13136
mp 750 13131 13137
intro 13138
mp 831 2103 2103
intro 13140
intro 13141
mp 833 2103 13142
intro 13143
dne 13144
mp 831 13139 13145
intro 13146
mp 834 2103 2103
intro 13148
intro 13149
mp 836 2103 13150
intro 13151
dne 13152
mp 834 13147 13153
intro 13154
mp 836 2103 11562
intro 13156
dne 13157
mp 247 13155 13158
intro 13159
mp 837 13160 2103
mp 12356 2103 13161
intro 13162
gen 13163
mp 839 2103 13164
intro 13165
dne 13166
mp 12329 2103 13167
intro 13168
gen 13169
mp 842 2103 13170
intro 13171
dne 13172
intro 13173
gen 13174
gen 13175
mp 885 12302 13176
intro 13177
* 369 590
s 13179
= 7 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 5
= 761 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
imp 13193 89
all 13194
imp 803 89
all 13196
imp 13197 89
= 904 259
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 257 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
all 13208
spec 406 583 2103
spec 13209 435 13210
spec 13198 5 13211
= 169 13180
imp 13213 89
all 13214
imp 13215 89
+ 13185 17
= 761 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
* 632 761
s 13225
= 7 13226
imp 13227 89
all 13228
imp 13229 89
* 1 13226
+ 13231 5
= 794 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13230 13237
imp 13238 89
* 632 583
s 13240
= 169 13241
imp 13242 89
all 13243
imp 13244 89
* 1 13241
+ 13246 17
= 590 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
= 7 13241
imp 13255 89
all 13256
imp 13257 89
+ 13246 5
= 590 13259
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13258 13264
imp 13265 89
imp 13266 104
imp 13254 13267
* 634 590
s 13269
= 169 13270
imp 13271 89
all 13272
imp 13273 89
* 1 13270
+ 13275 17
= 761 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 13274 13281
imp 13282 89
= 7 13270
imp 13284 89
all 13285
imp 13286 89
+ 13275 5
= 761 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13287 13293
imp 13294 89
imp 13295 104
imp 13283 13296
all 13297
* 369 761
s 13299
= 169 13300
imp 13301 89
all 13302
imp 13303 89
* 1 13300
+ 13305 17
= 794 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13304 13311
imp 13312 89
= 7 13300
imp 13314 89
all 13315
imp 13316 89
+ 13305 5
= 794 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 104
imp 13313 13326
all 13327
all 13328
= 904 533
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 531 13334
imp 13335 89
= 904 688
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 687 13341
imp 13342 89
imp 13343 104
imp 13336 13344
all 13345
all 13346
all 13347
spec 701 435 2103
spec 13348 127 13349
spec 13329 17 13350
spec 13298 1 13351
spec 13268 5 13352
imp 13239 13266
imp 1587 13354
imp 754 12706
all 13356
spec 13357 17 2103
spec 13355 1 13358
mp 1921 13359 2103
mp 13193 13360 2103
mp 11274 13353 13361
mp 11450 13362 2103
subst 13239 1 5 13363 2103
mp 13224 2103 13364
intro 13365
gen 13366
mp 13195 13212 13367
intro 13368
dne 13369
intro 13370
intro 13371
intro 13372
gen 13373
gen 13374
gen 13375
gen 13376
gen 13377
gen 13378
gen 13379
mp 828 13178 13380
intro 13381
imp 434 354
imp 315 13383
all 13384
+ 2231 1
= 13386 5
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13385 13391
imp 13392 89
imp 13393 89
imp 315 13394
imp 13395 89
imp 13396 89
all 13397
= 2234 5
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 357 13403
imp 13404 89
imp 13405 89
imp 315 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
spec 367 113 2103
spec 13411 5 13412
imp 803 266
imp 1382 13414
all 13415
all 13416
imp 13417 89
imp 1435 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 770 721
imp 754 13427
all 13428
all 13429
imp 13430 89
all 13431
imp 3846 354
imp 315 13433
all 13434
imp 803 721
imp 1382 13436
all 13437
all 13438
imp 13439 89
all 13440
imp 13441 89
imp 2130 13442
imp 13435 13443
imp 315 13444
imp 12705 721
imp 582 13446
all 13447
all 13448
imp 13449 89
all 13450
imp 13451 89
imp 2277 13452
imp 357 13453
imp 315 13454
all 13455
= 1045 592
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 589 13461
imp 13462 89
imp 13463 721
imp 582 13464
all 13465
all 13466
imp 13467 89
all 13468
imp 13469 89
imp 11320 13470
imp 357 13471
imp 315 13472
all 13473
all 13474
spec 734 127 2103
spec 13475 112 13476
spec 13456 17 13477
spec 13445 1 13478
mp 315 13479 2103
mp 13385 13480 2103
= 2404 2231
imp 13482 89
all 13483
imp 13484 89
= 1114 1781
imp 13486 89
all 13487
imp 13488 89
imp 13402 2130
imp 13489 13490
= 2273 17
imp 13492 89
all 13493
imp 13494 89
imp 108 2277
imp 13495 13496
all 13497
spec 125 127 2103
spec 13498 8110 13499
spec 13491 1 13500
= 8110 8110
spec 13483 5 2103
refl 8110
law 13504
mp 13502 13503 13505
intro 13506
mp 13485 13501 13507
mp 13390 13508 2103
mp 2408 13481 13509
imp 12705 266
imp 979 13511
all 13512
all 13513
imp 13514 89
imp 2373 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
= 633 12260
imp 13524 89
all 13525
imp 13526 89
* 1 12260
+ 13528 127
= 5 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
= 127 12362
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 12360 13541
imp 13542 89
= 112 12362
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 12360 13548
imp 13549 89
imp 13543 13550
imp 1382 13551
all 13552
all 13553
imp 13554 89
imp 13536 13555
imp 13556 89
imp 13557 89
all 13558
imp 3846 487
imp 315 13560
all 13561
= 8 583
imp 13563 89
all 13564
imp 13565 89
imp 13566 568
imp 315 13567
all 13568
* 844 127
s 13570
= 169 13571
imp 13572 89
all 13573
imp 13574 89
* 1 13571
+ 13576 17
= 5 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13575 13582
imp 13583 89
= 435 592
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 589 13589
imp 13590 89
imp 13591 606
imp 979 13592
all 13593
all 13594
imp 13595 89
imp 13584 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 350 13601
imp 13569 13602
imp 564 13603
imp 350 439
imp 315 13605
all 13606
= 5 11443
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 11442 13612
imp 13613 89
= 583 763
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 760 13619
imp 13620 89
= 112 763
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 760 13626
imp 13627 89
imp 13621 13628
imp 582 13629
all 13630
all 13631
imp 13632 89
imp 13614 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 434 13638
imp 13607 13639
imp 430 13640
all 13641
spec 622 1 2103
spec 621 5 13643
spec 13642 112 13644
spec 13604 17 13645
mp 311 13646 2103
mp 13562 13647 2103
= 2234 17
imp 13649 89
all 13650
imp 13651 89
= 113 1781
imp 13653 89
all 13654
imp 13655 89
= 128 4016
imp 13657 89
all 13658
imp 13659 89
+ 4016 1
= 13661 5
imp 13662 89
all 13663
imp 13664 89
imp 13665 706
imp 13660 13666
= 2404 17
imp 13668 89
all 13669
imp 13670 89
imp 108 2408
imp 13671 13672
all 13673
spec 125 17 2103
spec 13674 2231 13675
spec 13667 5 13676
+ 17 435
= 13678 2231
spec 13654 435 2103
+ 1 112
= 113 13681
spec 15 17 2103
spec 13682 435 13683
mp 13679 13680 13684
intro 13685
mp 13656 13677 13686
mp 13652 13687 2103
mp 117 13648 13688
= 2993 950
imp 13690 89
all 13691
imp 13692 89
+ 955 583
= 17 13694
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 13693 13699
imp 13700 89
imp 12728 266
imp 944 13702
all 13703
all 13704
imp 13705 89
imp 13701 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
spec 13712 1 2103
imp 803 13550
imp 1382 13716
all 13717
all 13718
imp 13719 89
imp 13536 13720
imp 13721 89
spec 13518 17 2103
mp 13536 2103 2103
= 435 12637
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 12635 13729
imp 13730 89
= 127 12637
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 12635 13736
imp 13737 89
imp 13731 13738
imp 3585 13739
= 435 763
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 760 13745
imp 13746 89
imp 13621 13747
imp 944 13748
all 13749
spec 13750 5 2103
spec 13740 1 13751
mp 1382 13752 2103
* 369 794
s 13754
= 7 13755
imp 13756 89
all 13757
imp 13758 89
* 1 13755
+ 13760 5
= 904 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 13759 13766
imp 13767 89
imp 13768 13731
imp 3585 13769
imp 12728 13621
imp 944 13771
all 13772
spec 13773 5 2103
spec 13770 1 13774
mp 1382 13775 2103
mp 803 13776 2103
mp 13543 13753 13777
intro 13778
intro 13779
gen 13780
gen 13781
mp 13719 13724 13782
intro 13783
mp 13722 13723 13784
intro 13785
mp 13520 13715 13786
intro 13787
intro 13788
mp 13554 2103 2103
intro 13790
intro 13791
mp 13556 2103 13792
intro 13793
dne 13794
mp 13554 13789 13795
intro 13796
intro 13724
intro 13798
mp 13556 2103 13799
intro 13800
dne 13801
mp 13536 13797 13802
intro 13803
mp 13557 13804 2103
mp 13714 2103 13805
intro 13806
gen 13807
mp 13559 13689 13808
intro 13809
dne 13810
mp 13523 2103 13811
intro 13812
gen 13813
mp 13432 13510 13814
intro 13815
dne 13816
intro 13817
mp 13390 2103 2103
intro 13819
intro 13820
mp 13392 2103 13821
intro 13822
dne 13823
mp 13390 13818 13824
intro 13825
mp 13385 2103 2103
intro 13827
intro 13828
mp 13392 2103 13829
intro 13830
dne 13831
mp 13385 13826 13832
intro 13833
mp 13393 2103 2103
intro 13835
intro 13836
mp 13395 2103 13837
intro 13838
dne 13839
mp 13393 13834 13840
intro 13841
mp 315 2103 2103
intro 13843
intro 13844
mp 13395 2103 13845
intro 13846
dne 13847
mp 315 13842 13848
intro 13849
mp 13396 13850 2103
mp 13426 2103 13851
intro 13852
gen 13853
mp 13398 13413 13854
intro 13855
dne 13856
gen 13857
gen 13858
gen 13859
gen 13860
mp 787 13382 13861
intro 13862
= 169 127
imp 13864 89
all 13865
imp 13866 89
imp 770 13550
imp 13867 13868
all 13869
all 13870
imp 13871 89
all 13872
imp 13873 89
imp 350 13874
all 13875
spec 13875 5 2103
spec 92 5 2103
mp 4963 13877 13878
intro 13879
= 169 632
imp 13881 89
all 13882
imp 13883 89
imp 13884 13868
all 13885
all 13886
imp 13887 89
all 13888
imp 13889 89
imp 494 13890
imp 13875 13891
all 13892
imp 251 722
all 13894
all 13895
imp 13896 89
all 13897
imp 13898 89
imp 11732 13899
ind 13875
= 0 259
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 257 13906
imp 13907 89
imp 12369 13908
imp 251 13909
all 13910
all 13911
spec 13897 0 2103
imp 97 11324
imp 11765 13914
spec 11329 0 11330
spec 13915 5 13916
mp 251 13917 2103
spec 97 5 2103
mp 11732 13918 13919
mp 4958 12162 13920
intro 13921
dne 13922
intro 13923
intro 13924
gen 13925
gen 13926
mp 13912 13913 13927
intro 13928
intro 13929
mp 13900 13901 13930
mp 350 2103 2103
= 169 634
imp 13933 89
all 13934
imp 13935 89
imp 803 606
imp 13936 13937
all 13938
all 13939
imp 13940 89
all 13941
imp 13942 89
imp 12644 89
all 13944
imp 770 89
all 13946
imp 13947 89
= 794 259
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 257 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
all 13958
spec 406 435 2103
spec 13959 127 13960
spec 13948 5 13961
imp 12705 13628
imp 848 13963
all 13964
all 13965
imp 13966 89
all 13967
imp 13968 89
* 632 435
s 13970
= 169 13971
imp 13972 89
all 13973
imp 13974 89
* 1 13971
+ 13976 17
= 5 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13975 13982
imp 13983 89
imp 13747 13628
imp 754 13985
all 13986
all 13987
imp 13988 89
imp 13984 13989
imp 13990 89
imp 13991 89
all 13992
= 302 435
imp 13994 89
all 13995
imp 13996 89
= 59 583
imp 13998 89
all 13999
imp 14000 89
imp 3846 14001
imp 315 14002
all 14003
* 634 583
s 14005
= 169 14006
imp 14007 89
all 14008
imp 14009 89
* 1 14006
+ 14011 17
= 5 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14010 14017
imp 14018 89
= 583 796
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 793 14024
imp 14025 89
= 112 796
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 793 14031
imp 14032 89
imp 14026 14033
imp 1382 14034
all 14035
all 14036
imp 14037 89
imp 14019 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 3846 14043
imp 14004 14044
imp 13997 14045
= 302 583
imp 14047 89
all 14048
imp 14049 89
= 59 590
imp 14051 89
all 14052
imp 14053 89
imp 350 14054
imp 315 14055
all 14056
= 5 13217
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 13216 14062
imp 14063 89
= 590 12698
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 12696 14069
imp 14070 89
= 112 12698
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 12696 14076
imp 14077 89
imp 14071 14078
imp 582 14079
all 14080
all 14081
imp 14082 89
imp 14064 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 13566 14088
imp 14057 14089
imp 14050 14090
all 14091
= 761 592
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 589 14097
imp 14098 89
imp 14099 606
imp 582 14100
all 14101
all 14102
imp 14103 89
imp 578 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 350 14109
imp 571 14110
imp 564 14111
all 14112
all 14113
spec 622 5 2103
spec 14114 112 14115
spec 14092 17 14116
spec 14046 1 14117
mp 430 14118 2103
= 8 590
imp 14120 89
all 14121
imp 14122 89
imp 14123 14001
imp 315 14124
spec 14125 1 2103
mp 315 14126 2103
imp 2408 108
imp 2896 14128
spec 125 1 2103
spec 124 112 14130
spec 14129 435 14131
mp 434 14132 2103
mp 3239 14133 2103
mp 13566 14127 14134
intro 14135
intro 14136
gen 14137
mp 442 14119 14138
= 2273 127
imp 14140 89
all 14141
imp 14142 89
imp 11320 108
imp 12845 14144
spec 124 583 14130
spec 14145 112 14146
* 632 590
s 14148
= 7 14149
imp 14150 89
all 14151
imp 14152 89
* 1 14149
+ 14154 5
= 761 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14153 14160
imp 14161 89
= 8 761
imp 14163 89
all 14164
imp 14165 89
imp 14162 14166
= 8 794
imp 14168 89
all 14169
imp 14170 89
imp 803 14171
all 14172
= 8 904
imp 14174 89
all 14175
imp 14176 89
imp 13205 14177
all 14178
all 14179
spec 627 583 2103
spec 14180 435 14181
spec 14173 17 14182
spec 14167 1 14183
mp 12644 14184 2103
mp 14123 14147 14185
mp 14143 14186 2103
mp 434 14139 14187
imp 12728 14033
imp 6606 14189
all 14190
all 14191
imp 14192 89
all 14193
imp 14194 89
spec 14193 1 2103
= 5 435
imp 14197 89
= 736 590
imp 14199 89
all 14200
imp 14201 89
= 583 13318
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 13317 14207
imp 14208 89
= 127 13318
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 13317 14214
imp 14215 89
imp 14209 14216
imp 14202 14217
= 435 12698
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 12696 14223
imp 14224 89
imp 14071 14225
imp 979 14226
all 14227
spec 14228 5 2103
spec 14218 1 14229
mp 754 14230 2103
* 369 904
s 14232
= 7 14233
imp 14234 89
all 14235
imp 14236 89
* 1 14233
+ 14238 5
= 1045 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14237 14244
imp 14245 89
imp 14246 14209
imp 14202 14247
imp 12752 14071
imp 979 14249
all 14250
spec 14251 5 2103
spec 14248 1 14252
mp 754 14253 2103
mp 12705 14254 2103
mp 13747 14231 14255
intro 14256
spec 12848 435 12849
spec 12855 435 12856
mp 848 14259 2103
mp 3002 14258 14260
mp 14198 14261 2103
mp 754 14257 14262
mp 13628 2103 14263
intro 14264
* 6 761
s 14266
= 169 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 17
= 127 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
subst 4515 5 435 2103 4772
* 844 794
s 14282
= 7 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 5
= 904 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
* 948 761
s 14297
= 7 14298
imp 14299 89
all 14300
imp 14301 89
* 1 14298
+ 14303 5
= 127 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14302 14309
imp 14310 89
= 633 14283
imp 14312 89
all 14313
imp 14314 89
+ 14288 127
= 904 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14315 14321
imp 14322 89
* 948 904
s 14324
= 912 14325
imp 14326 89
all 14327
imp 14328 89
* 1 14325
+ 14330 435
= 1045 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 14329 14336
imp 14337 89
= 7 14325
imp 14339 89
all 14340
imp 14341 89
+ 14330 5
= 1045 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 5389
imp 14338 14351
* 913 1045
s 14353
= 169 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 17
= 1166 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
= 7 14354
imp 14368 89
all 14369
imp 14370 89
+ 14359 5
= 1166 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14371 14377
imp 14378 89
imp 14379 104
imp 14367 14380
all 14381
* 369 1166
s 14383
= 169 14384
imp 14385 89
all 14386
imp 14387 89
* 1 14384
+ 14389 17
= 1129 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14388 14395
imp 14396 89
= 7 14384
imp 14398 89
all 14399
imp 14400 89
+ 14389 5
= 1129 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 14401 14407
imp 14408 89
imp 14409 104
imp 14397 14410
all 14411
all 14412
= 1158 533
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 531 14418
imp 14419 89
= 1158 688
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 687 14425
imp 14426 89
imp 14427 104
imp 14420 14428
all 14429
all 14430
all 14431
spec 701 794 2103
spec 14432 761 14433
spec 14413 435 14434
spec 14382 112 14435
spec 14352 1 14436
mp 14323 14437 2103
mp 14296 14438 2103
subst 14311 112 1 14439 2103
intro 14440
* 6 904
s 14442
= 169 14443
imp 14444 89
all 14445
imp 14446 89
* 1 14443
+ 14448 17
= 1045 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14447 14454
imp 14455 89
subst 10582 435 5 14281 10643
subst 14456 5 435 14457 2103
mp 14296 14441 14458
subst 14280 435 5 14281 14459
mp 13628 2103 14460
intro 14461
mp 14198 14265 14462
intro 14463
dne 14464
intro 14465
intro 14466
gen 14467
gen 14468
mp 13966 14196 14469
intro 14470
intro 14471
mp 13988 2103 2103
intro 14473
intro 14474
mp 13990 2103 14475
intro 14476
dne 14477
mp 13988 14472 14478
intro 14479
mp 13984 2103 2103
intro 14481
intro 14482
mp 13990 2103 14483
intro 14484
dne 14485
mp 13984 14480 14486
intro 14487
mp 13991 14488 2103
mp 14195 2103 14489
intro 14490
gen 14491
mp 13993 14188 14492
intro 14493
dne 14494
mp 13969 2103 14495
intro 14496
gen 14497
mp 13945 13962 14498
intro 14499
dne 14500
mp 13943 2103 14501
intro 14502
gen 14503
mp 13873 13932 14504
intro 14505
dne 14506
intro 14507
= 25 168
imp 14509 89
all 14510
imp 14511 89
imp 186 108
imp 14512 14513
spec 124 193 14130
spec 14514 17 14515
spec 102 1 2103
mp 102 14516 14517
mp 494 14518 2103
mp 350 14508 14519
intro 14520
intro 14521
gen 14522
mp 13893 13931 14523
mp 13876 13880 14524
intro 14525
intro 14526
intro 14527
gen 14528
gen 14529
gen 14530
gen 14531
mp 735 13863 14532
intro 14533
+ 541 5
= 14535 435
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 687 14540
imp 14541 89
+ 541 17
= 14543 435
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 531 14548
imp 14549 89
= 736 13971
imp 14551 89
all 14552
imp 14553 89
* 13971 1
+ 14555 112
= 14556 583
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14554 14561
imp 14562 89
= 7 13971
imp 14564 89
all 14565
imp 14566 89
+ 14555 5
= 14568 583
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14567 14573
imp 14574 89
imp 14575 4625
imp 14563 14576
* 14006 1
+ 14578 17
= 14579 590
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14010 14584
imp 14585 89
= 7 14006
imp 14587 89
all 14588
imp 14589 89
+ 14578 5
= 14591 590
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14590 14596
imp 14597 89
imp 14598 104
imp 14586 14599
all 14600
= 658 761
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 657 14606
imp 14607 89
= 375 761
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 373 14613
imp 14614 89
imp 14615 104
imp 14608 14616
all 14617
all 14618
spec 677 127 2103
spec 14619 252 14620
spec 14601 5 14621
spec 14577 1 14622
+ 13976 5
= 583 14624
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14567 14629
imp 14630 89
imp 14631 14575
* 585 1
+ 14633 5
= 14634 590
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 589 14639
imp 14640 89
imp 599 14641
all 14642
= 761 259
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 257 14648
imp 14649 89
= 389 761
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 257 14655
imp 14656 89
imp 14650 14657
all 14658
all 14659
spec 682 127 2103
spec 14660 112 14661
spec 14643 17 14662
spec 14632 5 14663
mp 540 14664 2103
mp 14550 14623 14665
spec 14632 1 14663
mp 695 14667 2103
mp 14542 14666 14668
intro 14669
intro 14670
gen 14671
gen 14672
gen 14673
gen 14674
gen 14675
mp 702 14534 14676
intro 14677
mp 257 2103 2103
intro 14679
intro 14680
mp 265 2103 14681
intro 14682
dne 14683
mp 257 2103 14684
mp 263 2103 2103
intro 14686
intro 14687
mp 265 2103 14688
intro 14689
dne 14690
spec 14545 1 2103
* 499 5
+ 14693 17
= 14694 1
subst 10647 127 259 2103 10786
= 14694 42
= 541 532
spec 66 253 2103
spec 14698 1 14699
refl 389
law 14701
subst 14697 388 258 14700 14702
subst 14695 259 127 14696 14703
mp 390 14692 14704
intro 14705
mp 14547 2103 14706
intro 14707
gen 14708
mp 262 14691 14709
intro 14710
dne 14711
mp 393 14685 14712
intro 14713
intro 14714
gen 14715
gen 14716
gen 14717
gen 14718
mp 683 14678 14719
intro 14720
imp 644 89
all 14722
+ 639 17
= 640 14724
= 10762 13681
imp 14726 5277
spec 10770 17 10771
spec 14727 639 14728
+ 7950 127
= 14730 1
+ 6791 112
+ 7950 112
= 14732 14733
imp 350 4625
imp 121 14735
spec 214 5 2103
spec 14736 1 14737
= 736 634
imp 14739 89
all 14740
imp 14741 89
+ 1386 112
= 14743 583
+ 6791 127
= 14745 583
imp 14746 204
imp 14744 14747
imp 3310 14748
+ 983 127
= 14750 590
+ 8353 435
= 14752 590
imp 14753 204
imp 14751 14754
imp 3445 14755
all 14756
= 2993 913
imp 14758 89
all 14759
imp 14760 89
+ 949 435
= 14762 761
+ 8193 17
= 14764 761
imp 14765 204
imp 14763 14766
imp 14761 14767
all 14768
all 14769
+ 914 112
= 14771 794
* 913 1
+ 14773 17
= 14774 794
imp 14775 204
imp 14772 14776
imp 4410 14777
all 14778
all 14779
all 14780
= 640 904
= 643 904
imp 14783 204
imp 14782 14784
imp 638 14785
all 14786
all 14787
all 14788
all 14789
spec 652 435 2103
spec 14790 127 14791
spec 14781 17 14792
spec 14770 112 14793
spec 14757 1 14794
spec 14749 5 14795
mp 14742 14796 2103
mp 644 14797 2103
mp 641 14798 2103
mp 108 14738 14799
= 14730 583
= 14732 583
imp 14802 350
imp 14801 14803
imp 4014 14804
+ 983 435
= 14806 590
+ 8353 127
= 14808 590
imp 14809 204
imp 14807 14810
imp 4141 14811
all 14812
+ 949 583
= 14814 761
imp 14815 14766
imp 4271 14816
all 14817
all 14818
spec 14781 112 14792
spec 14819 17 14820
spec 14813 5 14821
spec 14805 1 14822
mp 638 14823 2103
mp 641 14824 2103
mp 644 14825 2103
mp 204 14800 14826
subst 4515 5 1 14827 4772
subst 2804 1 5 14828 2806
refl 14724
law 14830
subst 14734 5 1 14829 14831
= 1 14743
refl 643
law 14834
subst 14833 643 435 2103 14835
subst 10631 643 14724 14832 14836
subst 14731 435 14724 14837 2103
mp 14725 14729 14838
mp 3824 2103 14839
intro 14840
gen 14841
mp 14723 2103 14842
intro 14843
dne 14844
mp 37 2103 14845
intro 14846
gen 14847
mp 661 2103 14848
intro 14849
dne 14850
intro 14851
mp 669 2103 2103
intro 14853
intro 14854
mp 671 2103 14855
intro 14856
dne 14857
mp 669 14852 14858
intro 14859
mp 373 2103 2103
intro 14861
intro 14862
mp 671 2103 14863
intro 14864
dne 14865
mp 373 14860 14866
intro 14867
mp 672 14868 2103
intro 14869
mp 662 2103 2103
intro 14871
intro 14872
mp 664 2103 14873
intro 14874
dne 14875
mp 662 14870 14876
intro 14877
mp 657 2103 2103
intro 14879
intro 14880
mp 664 2103 14881
intro 14882
dne 14883
mp 657 14878 14884
intro 14885
mp 665 14886 2103
intro 14887
intro 14888
gen 14889
gen 14890
gen 14891
gen 14892
mp 678 14721 14893
intro 14894
s 14730
+ 14896 1
= 14897 14730
imp 14898 89
all 14899
imp 14900 89
spec 181 640 2103
+ 14743 1
= 14903 14730
imp 14904 89
all 14905
imp 14906 89
= 14897 14743
imp 14908 89
all 14909
imp 14910 89
+ 7953 435
s 14912
+ 14913 1
+ 7949 127
= 14914 14915
imp 14916 89
all 14917
imp 14918 89
+ 14915 1
= 14920 5
imp 14921 89
all 14922
imp 14923 89
= 14914 5
imp 14925 89
all 14926
imp 14927 89
imp 14924 14928
imp 14919 14929
* 948 127
+ 14931 583
s 14932
+ 14933 1
= 14934 17
imp 14935 89
all 14936
imp 14937 89
= 14934 5
imp 14939 89
all 14940
imp 14941 89
imp 108 14942
imp 14938 14943
all 14944
s 640
spec 125 14946 2103
spec 14945 643 14947
spec 14930 640 14948
+ 7950 634
+ 14950 1
= 14951 14743
imp 14952 89
all 14953
imp 14954 89
= 14897 14950
imp 14956 89
all 14957
imp 14958 89
+ 7953 844
= 14914 14960
imp 14961 89
all 14962
imp 14963 89
+ 14960 1
= 14965 5
imp 14966 89
all 14967
imp 14968 89
imp 14969 14928
imp 14964 14970
+ 639 632
spec 14945 14972 14947
spec 14971 643 14973
+ 7950 632
+ 14975 1
= 14976 14950
imp 14977 89
all 14978
imp 14979 89
= 14897 14975
imp 14981 89
all 14982
imp 14983 89
+ 7953 634
= 14914 14985
imp 14986 89
all 14987
imp 14988 89
+ 14985 1
= 14990 5
imp 14991 89
all 14992
imp 14993 89
imp 14994 14928
imp 14989 14995
+ 639 369
spec 14945 14997 14947
spec 14996 14972 14998
= 14946 14997
= 14896 1
imp 15001 14928
spec 110 14946 2103
spec 15002 14997 15003
= 1 14975
addS 639 112
law 15006
refl 14997
law 15008
subst 15005 14997 14946 15007 15009
mp 15000 15004 15010
mp 14984 14999 15011
+ 7950 1
= 15013 7950
imp 15014 89
all 15015
imp 15016 89
+ 7953 1
= 15018 7953
imp 15019 89
all 15020
imp 15021 89
+ 7953 5
= 14990 15023
imp 15024 89
all 15025
imp 15026 89
imp 3841 15027
imp 15022 15028
+ 14931 1
= 15030 14931
imp 15031 89
all 15032
imp 15033 89
+ 14931 17
+ 15035 1
+ 14931 5
= 15036 15037
imp 15038 89
all 15039
imp 15040 89
imp 108 15041
imp 15034 15042
all 15043
+ 13020 1
= 15045 112
imp 15046 89
all 15047
imp 15048 89
+ 13020 17
+ 15050 1
= 15051 135
imp 15052 89
all 15053
imp 15054 89
imp 108 15055
imp 15049 15056
all 15057
all 15058
spec 144 639 2103
spec 15059 639 15060
spec 15044 369 15061
spec 15029 632 15062
spec 92 639 2103
mp 15017 15063 15064
mp 638 15065 2103
mp 14980 15012 15066
mp 14959 14974 15067
+ 1386 1
= 15069 14743
imp 15070 89
all 15071
imp 15072 89
= 14951 1386
imp 15074 89
all 15075
imp 15076 89
= 14965 7949
imp 15078 89
all 15079
imp 15080 89
+ 7949 1
= 15082 5
imp 15083 89
all 15084
imp 15085 89
imp 15086 14969
imp 15081 15087
+ 14931 948
+ 15089 1
= 15090 17
imp 15091 89
all 15092
imp 15093 89
= 15090 5
imp 15095 89
all 15096
imp 15097 89
imp 108 15098
imp 15094 15099
all 15100
spec 125 14972 2103
spec 15101 642 15102
spec 15088 643 15103
* 634 168
+ 15105 1
= 15106 1386
imp 15107 89
all 15108
imp 15109 89
= 14951 15105
imp 15111 89
all 15112
imp 15113 89
* 844 369
= 14965 15115
imp 15116 89
all 15117
imp 15118 89
+ 15115 1
= 15120 5
imp 15121 89
all 15122
imp 15123 89
imp 15124 14969
imp 15119 15125
* 632 6
spec 15101 15127 15102
spec 15126 642 15128
= 14972 15127
= 14950 1
imp 15131 14969
spec 110 14972 2103
spec 15132 15127 15133
= 1 15105
mulS 632 5
law 15136
refl 15127
law 15138
subst 15135 15127 14972 15137 15139
mp 15130 15134 15140
mp 15114 15129 15141
= 15120 983
imp 15143 89
all 15144
imp 15145 89
imp 11324 15146
imp 11487 15147
= 1107 948
imp 15149 89
all 15150
imp 15151 89
+ 6794 1
= 15153 949
imp 15154 89
all 15155
imp 15156 89
imp 108 15157
imp 15152 15158
all 15159
* 913 17
+ 15161 1
= 15162 148
imp 15163 89
all 15164
imp 15165 89
imp 108 15166
imp 3514 15167
all 15168
all 15169
spec 157 632 2103
spec 15170 632 15171
spec 15160 6 15172
spec 15148 1 15173
mp 11483 15174 11521
mp 186 15175 2103
mp 15110 15142 15176
mp 15077 15104 15177
= 643 643
spec 15071 17 2103
mp 15179 15180 14835
intro 15181
mp 15073 15178 15182
mp 14955 15068 15183
mp 14911 14949 15184
= 643 640
= 14743 1
imp 15187 14924
spec 110 643 2103
spec 15188 640 15189
= 1 14730
refl 640
law 15192
subst 15191 640 435 2103 15193
subst 15187 435 640 15194 2103
mp 15186 15190 15195
mp 14907 15185 15196
mp 14901 14902 15197
intro 15198
mp 186 15199 11719
intro 15200
dne 15201
intro 15202
intro 15203
intro 15204
gen 15205
gen 15206
gen 15207
gen 15208
gen 15209
gen 15210
mp 653 14895 15211
intro 15212
imp 2804 89
spec 210 1 2103
spec 209 5 15215
mp 204 15216 12183
imp 4625 121
spec 110 5 2103
spec 15218 1 15219
subst 2804 1 5 2103 2806
mp 104 15220 15221
mp 108 2103 15222
intro 15223
mp 15214 15217 15224
intro 15225
gen 15226
gen 15227
mp 631 15213 15228
intro 15229
+ 5 258
= 15231 127
spec 2894 258 2103
* 5 499
+ 17 15234
= 15235 1
= 25 42
spec 15 5 2103
spec 15237 258 15238
subst 15236 259 127 14696 15239
mp 15232 15233 15240
intro 15241
mp 2896 2103 15242
intro 15243
gen 15244
mp 262 14691 15245
intro 15246
dne 15247
intro 15248
gen 15249
gen 15250
gen 15251
gen 15252
mp 628 15230 15253
intro 15254
* 6 435
s 15256
* 15257 1
* 13971 17
s 15259
= 15258 15260
imp 15261 89
all 15262
imp 15263 89
imp 2195 15264
all 15265
imp 15266 89
all 15267
imp 204 439
imp 315 15269
all 15270
* 6 583
s 15272
* 15273 1
* 12631 17
s 15275
= 15274 15276
imp 15277 89
all 15278
imp 15279 89
imp 494 15280
all 15281
imp 15282 89
all 15283
imp 15284 89
imp 15271 15285
imp 430 15286
spec 513 17 2103
spec 15287 5 15288
mp 564 15289 2103
mp 571 15290 2103
+ 13976 112
= 5 15292
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 14554 15297
imp 15298 89
imp 770 13628
imp 754 15300
all 15301
all 15302
imp 15303 89
imp 15299 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
s 14693
* 498 435
+ 15311 17
* 15310 15312
+ 435 15313
= 15314 533
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 531 15319
imp 15320 89
* 14006 112
s 15322
* 14005 590
+ 15324 127
* 15323 15325
+ 590 15326
= 15327 592
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 589 15332
imp 15333 89
imp 599 15334
imp 582 15335
all 15336
all 15337
imp 15338 89
imp 15321 15339
imp 15340 89
s 388
* 252 127
+ 15343 5
* 15342 15344
+ 127 15345
spec 15307 15346 2103
= 25 498
imp 15348 89
all 15349
imp 15350 89
imp 121 12854
spec 175 5 2103
spec 15352 252 15353
= 128 498
imp 15355 89
all 15356
imp 15357 89
imp 2408 121
imp 3207 15359
= 128 17
imp 15361 89
all 15362
imp 15363 89
imp 108 706
imp 15364 15365
all 15366
spec 125 5 2103
spec 15367 112 15368
spec 15360 252 15369
mp 2863 15370 2103
+ 12532 1
= 15372 498
imp 15373 89
all 15374
imp 15375 89
= 128 12532
imp 15377 89
all 15378
imp 15379 89
* 51 435
= 2404 15381
imp 15382 89
all 15383
imp 15384 89
+ 15381 1
= 15386 5
imp 15387 89
all 15388
imp 15389 89
imp 15390 2408
imp 15385 15391
= 1114 17
imp 15393 89
all 15394
imp 15395 89
imp 108 2130
imp 15396 15397
all 15398
spec 125 112 2103
spec 15399 7978 15400
spec 15392 252 15401
= 112 7978
imp 5389 2408
spec 110 112 2103
spec 15404 7978 15405
= 1 12532
spec 56 112 2103
refl 7978
law 15409
subst 15407 7978 112 15408 15410
mp 15403 15406 15411
mp 15380 15402 15412
= 15386 639
imp 15414 89
all 15415
imp 15416 89
imp 2408 15417
imp 6656 15418
= 302 634
imp 15420 89
all 15421
imp 15422 89
+ 7975 1
= 15424 1386
imp 15425 89
all 15426
imp 15427 89
imp 108 15428
imp 15423 15429
all 15430
= 15424 148
imp 15432 89
all 15433
imp 15434 89
imp 108 15435
imp 564 15436
all 15437
all 15438
spec 157 51 2103
spec 15439 168 15440
spec 15431 112 15441
spec 15419 112 15442
mp 6652 15443 6665
spec 92 112 2103
mp 4580 15444 15445
mp 15376 15413 15446
mp 15358 15371 15447
mp 15351 15354 15448
mp 531 2103 15449
* 1 15344
+ 15451 127
* 15452 253
+ 15453 5
= 15346 15454
spec 15316 15452 2103
s 541
* 15457 15312
+ 435 15458
* 1 15312
+ 15460 435
* 15461 499
+ 15462 17
= 15459 15463
s 14555
* 13970 583
+ 15466 5
* 15465 15467
+ 583 15468
* 1 15467
+ 15470 583
* 15471 13971
+ 15472 5
= 15469 15473
all 15474
s 14578
* 14005 17
+ 15477 5
* 15476 15478
+ 17 15479
* 1 15478
+ 15481 17
* 15482 14006
+ 15483 5
= 15480 15484
all 15485
all 15486
spec 526 252 2103
spec 15487 127 15488
spec 15475 5 15489
spec 15464 1 15490
mp 15455 15456 15491
intro 15492
mp 15318 15450 15493
intro 15494
mp 15321 2103 15495
= 14633 15326
imp 15497 89
all 15498
imp 15499 89
* 13180 1
= 15501 5
imp 15502 89
all 15503
imp 15504 89
+ 761 5
= 15506 13217
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 13216 15511
imp 15512 89
imp 15505 15513
imp 13224 15514
+ 15466 112
* 15260 15516
= 169 13226
imp 15518 89
all 15519
imp 15520 89
+ 13231 17
= 794 15522
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
imp 15521 15527
imp 15528 89
* 13226 1
= 15530 5
imp 15531 89
all 15532
imp 15533 89
+ 794 5
= 15535 15522
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15521 15540
imp 15541 89
imp 15534 15542
imp 15529 15543
all 15544
= 169 13755
imp 15546 89
all 15547
imp 15548 89
+ 13760 17
= 904 15550
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 15549 15555
imp 15556 89
* 13755 1
= 15558 5
imp 15559 89
all 15560
imp 15561 89
+ 904 5
= 15563 15550
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15549 15568
imp 15569 89
imp 15562 15570
imp 15557 15571
all 15572
all 15573
= 1045 533
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 531 15579
imp 15580 89
+ 1045 5
= 15582 533
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 531 15587
imp 15588 89
imp 545 15589
imp 15581 15590
all 15591
all 15592
all 15593
spec 559 583 2103
spec 15594 435 15595
spec 15574 5 15596
spec 15545 1 15597
spec 15515 15517 15598
mp 599 15599 2103
= 14633 15323
imp 15601 89
all 15602
imp 15603 89
* 844 590
s 15605
* 15606 127
s 15607
= 15501 15608
imp 15609 89
all 15610
imp 15611 89
* 15608 5
= 15501 15613
imp 15614 89
all 15615
imp 15616 89
imp 15612 15617
= 15530 17
imp 15619 89
all 15620
imp 15621 89
= 15530 69
imp 15623 89
all 15624
imp 15625 89
imp 15622 15626
all 15627
spec 335 15257 2103
spec 15628 15260 15629
spec 15618 15516 15630
* 6 590
s 15632
* 15633 1
= 15634 15608
imp 15635 89
all 15636
imp 15637 89
imp 2125 15638
spec 15639 5 2103
mp 582 15640 2103
mp 15604 15631 15641
mp 15500 15600 15642
intro 15643
intro 15644
gen 15645
gen 15646
mp 15338 15496 15647
intro 15648
mp 15341 15347 15649
intro 15650
mp 15309 2103 15651
intro 15652
gen 15653
mp 15268 15291 15654
intro 15655
dne 15656
intro 15657
intro 15658
intro 15659
gen 15660
gen 15661
gen 15662
gen 15663
mp 623 15255 15664
intro 15665
mp 531 2103 2103
intro 15667
intro 15668
mp 539 2103 15669
intro 15670
dne 15671
mp 531 2103 15672
mp 537 2103 2103
intro 15674
intro 15675
mp 539 2103 15676
intro 15677
dne 15678
+ 583 17
= 15680 15292
imp 15681 89
all 15682
imp 15683 89
= 14555 17
imp 15685 89
all 15686
+ 14011 127
= 1477 15688
imp 15689 89
all 15690
imp 15691 89
* 8 13971
+ 15693 112
= 15680 15694
spec 15690 8 2103
* 18 14006
+ 15697 127
= 13681 15698
* 5 13971
+ 15700 112
subst 10469 583 15701 2103 10578
* 17 14006
+ 15703 127
+ 15704 1
= 15705 15698
* 14006 5
= 1 15707
refl 14555
law 15709
subst 15708 14555 17 2103 15710
subst 3852 17 14555 15711 3854
+ 15704 15707
= 15713 1
* 1 8622
+ 5415 112
+ 8623 15716
+ 5 15717
+ 9151 15718
+ 15715 15719
+ 1 15720
= 1 15698
= 15698 1
+ 8623 5415
+ 5 15724
+ 9151 15725
+ 15715 15726
+ 1 15727
+ 15728 112
+ 8643 5417
+ 17 15730
+ 6481 15731
+ 9859 15732
+ 5 15733
+ 15734 127
= 15735 1
+ 15727 112
+ 1 15737
+ 15733 127
+ 5 15739
= 15740 8
= 15739 1
+ 15726 112
+ 15715 15743
+ 15732 127
+ 9859 15745
+ 9859 1
= 15746 15747
= 15745 1
+ 15725 112
+ 9151 15750
+ 15731 127
+ 6481 15752
+ 6481 1
= 15753 15754
= 15752 1
+ 15724 112
+ 5 15757
+ 15730 127
+ 17 15759
= 15760 25
+ 15730 1
+ 5417 1
+ 8643 15763
= 15762 15764
+ 8780 5
+ 15766 1
+ 8780 8
= 15767 15768
all 15769
spec 23 8623 2103
spec 15770 5415 15771
spec 15765 112 15772
refl 15758
law 15774
subst 15761 15757 15717 15773 15775
+ 15731 1
+ 17 15762
= 15777 15778
+ 112 8
= 159 15780
all 15781
spec 23 5 2103
spec 15782 15724 15783
spec 15779 112 15784
subst 15756 15758 15718 15776 15785
refl 15751
law 15787
subst 15755 15750 15718 15786 15788
+ 15732 1
+ 6481 15777
= 15790 15791
+ 6483 5
+ 15793 1
+ 6483 8
= 15794 15795
all 15796
spec 23 9151 2103
spec 15797 15725 15798
spec 15792 112 15799
subst 15749 15751 15719 15789 15800
refl 15744
law 15802
subst 15748 15743 15719 15801 15803
+ 15733 1
+ 9859 15790
= 15805 15806
+ 9866 5
+ 15808 1
+ 9866 8
= 15809 15810
all 15811
spec 23 15715 2103
spec 15812 15726 15813
spec 15807 112 15814
subst 15742 15744 15720 15804 15815
refl 15738
law 15817
subst 15741 15737 15720 15816 15818
+ 15734 1
+ 5 15805
= 15820 15821
spec 23 1 2103
spec 22 15727 15823
spec 15822 112 15824
subst 15736 15738 15721 15819 15825
= 15698 10762
= 15697 1
+ 8622 435
+ 51 15829
* 13 15830
+ 5 17
+ 8614 583
+ 51 15833
* 15832 15834
= 15835 1
+ 15715 9151
+ 1 15837
+ 15838 15725
+ 9859 6481
+ 5 15840
+ 15841 15731
= 15842 1
+ 15837 15725
+ 1 15844
+ 15840 15731
+ 5 15846
= 15847 8
+ 15840 1
+ 9859 15754
= 15849 15850
spec 15812 9151 15813
spec 15851 15725 15852
refl 15845
law 15854
subst 15848 15844 15727 15853 15855
+ 15841 1
+ 5 15849
= 15857 15858
spec 22 15837 15823
spec 15859 15725 15860
subst 15843 15845 15728 15856 15861
* 1 15830
* 5 15830
+ 15863 15864
* 5 15834
* 17 15834
+ 15866 15867
= 15868 1
+ 15838 15864
+ 15841 15867
= 15871 15857
= 15867 1
* 5 15829
+ 5231 15874
* 17 51
* 17 15833
+ 15876 15877
= 15878 1
+ 5 15874
+ 17 15877
= 15881 25
+ 8614 1
* 17 15883
+ 8643 70
= 15884 15885
spec 9807 8622 9808
spec 15886 435 15887
refl 15880
law 15889
subst 15882 15874 15724 15888 15890
+ 1 15877
= 15878 15892
spec 53 5 2103
refl 15875
law 15895
subst 15893 5231 5 15894 15896
subst 15879 15880 15725 15891 15897
* 17 302
+ 15876 70
= 15899 15900
spec 9807 51 9808
spec 15901 15829 15902
subst 15873 15875 15725 15898 15903
refl 15870
law 15905
subst 15872 15864 15725 15904 15906
+ 1 15867
= 15868 15908
= 15866 1
* 1 15829
+ 52 15911
* 5 15833
+ 5231 15913
= 15914 1
+ 1 15911
+ 5 15913
= 15917 8
* 5 15883
+ 9859 59
= 15919 15920
spec 74 1 2103
spec 73 8622 15922
spec 15921 435 15923
refl 15916
law 15925
subst 15918 15911 15837 15924 15926
+ 1 15913
= 15914 15928
refl 15912
law 15930
subst 15929 52 1 5234 15931
subst 15915 15916 15838 15927 15932
* 5 302
+ 5231 59
= 15934 15935
spec 73 51 15922
spec 15936 15829 15937
subst 15910 15912 15838 15933 15938
refl 15865
law 15940
subst 15909 15863 15838 15939 15941
subst 15869 15870 15839 15907 15942
* 15832 1
+ 59 70
= 15944 15945
spec 80 1 2103
spec 79 5 15947
spec 15946 15830 15948
subst 15836 15865 15839 15943 15949
subst 15836 15839 15728 15862 15950
* 13 13971
* 15832 14006
= 15953 15944
= 14006 1
+ 15829 51
+ 15833 51
= 15957 1
+ 8622 7748
+ 8614 302
+ 51 15883
= 15960 15961
+ 8645 8
+ 8645 1
+ 5 15964
= 15963 15965
all 15966
spec 34 8622 2103
spec 15967 51 15968
spec 15962 435 15969
+ 8622 7777
+ 8614 7644
= 15972 15883
refl 15971
law 15974
subst 15973 7777 7748 7780 15975
+ 15833 1
+ 8614 1114
= 15977 15978
+ 8645 5
+ 15980 1
= 15981 15963
all 15982
spec 23 8622 2103
spec 15983 435 15984
spec 15979 51 15985
subst 15958 15971 15959 15976 15986
subst 15958 15959 15830 15970 15987
s 15829
= 1 15957
+ 15829 0
s 15991
+ 15833 0
s 15993
= 15994 193
add0 15829
law 15996
refl 15992
law 15998
subst 15995 15991 15829 15997 15999
addS 15829 0
law 16001
subst 15958 15992 15989 16000 16002
refl 15956
law 16004
subst 15990 15956 15989 16003 16005
= 14006 193
= 14005 1
+ 51 127
* 16009 435
* 7748 583
= 16011 1
+ 435 8622
spec 7778 8622 7779
+ 15381 8622
* 51 583
+ 16016 8614
+ 1 8614
= 16017 16018
spec 56 435 2103
refl 16015
law 16021
subst 16019 15381 435 16020 16022
= 9814 9816
spec 8039 127 8040
spec 16024 435 16025
subst 16012 16015 16013 16023 16026
subst 16012 16013 15829 16014 16027
= 14005 5408
= 634 1
+ 127 51
spec 10268 51 10269
= 1 7777
= 7777 1
s 5058
= 7784 193
add0 127
law 16037
refl 16035
law 16039
subst 16036 5058 127 16038 16040
addS 127 0
law 16042
subst 16034 16035 632 16041 16043
refl 16031
law 16045
subst 16033 16031 632 16044 16046
subst 16030 16031 16009 16032 16047
refl 13970
law 16049
subst 16029 632 16009 16048 16050
subst 16008 16010 15829 16028 16051
refl 13971
law 16053
subst 16007 13970 15829 16052 16054
subst 15955 15989 15956 16006 16055
subst 15955 15956 15830 15988 16056
refl 15952
law 16058
subst 15954 13971 15830 16057 16059
= 15697 14011
spec 15237 1 15238
refl 15693
law 16063
subst 16061 8 13 16062 16064
subst 15828 15952 15831 16060 16065
subst 15828 15831 15728 15951 16066
refl 15694
law 16068
subst 15827 15693 15728 16067 16069
subst 15723 15729 15721 15826 16070
subst 15722 15694 15721 16071 16069
+ 15718 15838
+ 5417 127
+ 8643 16074
+ 17 16075
+ 16076 15841
= 16077 1
+ 9151 15717
+ 15715 16079
+ 1 16080
+ 5 16081
+ 6481 16075
+ 9859 16083
+ 5 16084
+ 17 16085
= 16086 1
+ 5 16080
+ 1 16088
+ 17 16084
+ 5 16090
= 16091 8
= 16090 1
+ 5 16079
+ 15715 16094
+ 17 16083
+ 9859 16096
= 16097 15747
+ 17 15754
+ 6481 25
= 16099 16100
+ 5 113
= 15780 16102
all 16103
spec 34 5 2103
spec 16104 9151 16105
spec 16101 15717 16106
refl 16095
law 16108
subst 16098 16094 15719 16107 16109
+ 17 15747
+ 9859 25
= 16111 16112
spec 16104 15715 16105
spec 16113 16079 16114
subst 16093 16095 15720 16110 16115
refl 16089
law 16117
subst 16092 16088 15720 16116 16118
spec 16104 1 16105
spec 32 16080 16120
subst 16087 16089 15721 16119 16121
+ 15717 15838
+ 5 16123
+ 16075 15841
+ 17 16125
= 16126 25
= 16125 1
+ 9151 15716
+ 15715 16129
+ 1 16130
+ 8623 16131
+ 6481 16074
+ 9859 16133
+ 5 16134
+ 8643 16135
= 16136 1
+ 8623 16130
+ 1 16138
+ 8643 16134
+ 5 16140
= 16141 8
= 16140 1
+ 8623 16129
+ 15715 16144
+ 8643 16133
+ 9859 16146
= 16147 15747
+ 8643 15754
+ 8643 1
+ 6481 16150
= 16149 16151
+ 8780 1
+ 5 16153
= 15768 16154
all 16155
spec 34 8623 2103
spec 16156 9151 16157
spec 16152 15716 16158
refl 16145
law 16160
subst 16148 16144 16079 16159 16161
+ 8643 15747
+ 9859 16150
= 16163 16164
spec 16156 15715 16157
spec 16165 16129 16166
subst 16143 16145 16080 16162 16167
refl 16139
law 16169
subst 16142 16138 16080 16168 16170
+ 8643 8
+ 5 16150
= 16172 16173
spec 16156 1 16157
spec 16174 16130 16175
subst 16137 16139 16081 16171 16176
+ 15716 15838
+ 8623 16178
+ 16074 15841
+ 8643 16180
= 16181 16150
= 16180 1
+ 9151 112
+ 15715 16184
+ 1 16185
+ 5415 16186
+ 6481 127
+ 9859 16188
+ 5 16189
+ 5417 16190
= 16191 1
+ 5415 16185
+ 1 16193
+ 5417 16189
+ 5 16195
= 16196 8
= 16195 1
+ 5415 16184
+ 15715 16199
+ 5417 16188
+ 9859 16201
= 16202 15747
+ 5417 15754
+ 6481 15763
= 16204 16205
+ 8068 8
+ 5 8084
= 16207 16208
all 16209
spec 34 5415 2103
spec 16210 9151 16211
spec 16206 112 16212
refl 16200
law 16214
subst 16203 16199 16129 16213 16215
+ 5417 15747
+ 9859 15763
= 16217 16218
spec 16210 15715 16211
spec 16219 16184 16220
subst 16198 16200 16130 16216 16221
refl 16194
law 16223
subst 16197 16193 16130 16222 16224
+ 5417 8
+ 5 15763
= 16226 16227
spec 16210 1 16211
spec 16228 16185 16229
subst 16192 16194 16131 16225 16230
+ 112 15838
+ 5415 16232
+ 127 15841
+ 5417 16234
= 16235 15763
= 16234 1
+ 112 15837
+ 1 16238
+ 127 15840
+ 5 16240
= 16241 8
= 16240 1
+ 112 9151
+ 15715 16244
+ 127 6481
+ 9859 16246
= 16247 15747
= 128 10762
spec 15 112 2103
spec 16249 9151 16250
refl 16245
law 16252
subst 16248 16244 16184 16251 16253
+ 127 15747
+ 9859 128
= 16255 16256
+ 435 8
+ 5 2404
= 16258 16259
all 16260
spec 34 112 2103
spec 16261 15715 16262
spec 16257 9151 16263
subst 16243 16245 16185 16254 16264
refl 16239
law 16266
subst 16242 16238 16185 16265 16267
+ 5 128
= 8112 16269
spec 16261 1 16262
spec 16270 15837 16271
subst 16237 16239 16186 16268 16272
refl 16233
law 16274
subst 16236 16232 16186 16273 16275
+ 16074 1
+ 5417 128
= 16277 16278
+ 8068 5
+ 16280 1
= 16281 16207
all 16282
spec 23 5415 2103
spec 16283 112 16284
spec 16279 15838 16285
subst 16183 16233 16187 16276 16286
subst 16183 16187 16131 16231 16287
refl 16179
law 16289
subst 16182 16178 16131 16288 16290
+ 16075 1
+ 8643 16277
= 16292 16293
spec 15770 15716 15771
spec 16294 15838 16295
subst 16128 16179 16132 16291 16296
subst 16128 16132 16081 16177 16297
refl 16124
law 16299
subst 16127 16123 16081 16298 16300
+ 16076 1
+ 17 16292
= 16302 16303
spec 15782 15717 15783
spec 16304 15838 16305
subst 16078 16124 16082 16301 16306
subst 16078 16082 15721 16122 16307
+ 15718 14555
+ 16076 15707
= 16310 16302
= 15707 1
* 15830 1
* 15834 5
= 16314 1
* 15829 1
+ 55 16316
* 15833 5
+ 233 16318
= 16319 1
+ 1 16316
+ 5 16318
= 16322 8
= 16318 1
* 8622 1
+ 16325 9159
* 8614 5
+ 16327 6489
= 16328 1
+ 15715 9159
+ 9859 6489
= 16331 15747
refl 16330
law 16333
subst 16332 9159 9151 9164 16334
= 16328 9823
= 16327 1
* 127 9151
* 435 6481
= 16339 1
* 9200 435
* 5415 1
* 5 9159
= 16342 16343
spec 85 127 9156
spec 16344 435 16345
* 9122 435
* 5428 583
= 16348 5408
= 9159 9151
spec 66 127 2103
spec 16350 1 16351
refl 16347
law 16353
subst 16349 9122 9200 16352 16354
= 1 16348
spec 9538 1 9539
spec 9106 435 16357
subst 16356 16347 16338 16358 16354
subst 16340 16347 16341 16355 16359
subst 16340 16341 15715 16346 16360
* 127 9159
* 435 6489
= 16363 9159
refl 16362
law 16365
subst 16364 9159 9151 9164 16366
spec 10033 1 10034
subst 16337 16362 16338 16367 16368
subst 16337 16338 15715 16361 16369
refl 16326
law 16371
subst 16336 16325 15715 16370 16372
subst 16329 16330 15837 16335 16373
* 15833 1
+ 10031 5381
= 16375 16376
* 15980 1
+ 10057 59
= 16378 16379
all 16380
spec 80 8622 2103
spec 16381 435 16382
spec 16377 1 16383
subst 16324 16326 15837 16374 16384
refl 16321
law 16386
subst 16323 16316 15837 16385 16387
+ 1 16318
= 16319 16389
refl 16317
law 16391
subst 16390 55 1 9825 16392
subst 16320 16321 15838 16388 16393
* 15834 1
+ 55 16375
= 16395 16396
spec 8039 15829 8040
spec 16397 1 16398
subst 16315 16317 15838 16394 16399
= 15707 64
subst 16401 13971 15830 16057 15710
subst 16312 16313 15838 16400 16402
refl 16309
law 16404
subst 16311 14555 15838 16403 16405
+ 1 15707
= 15713 16407
= 15704 1
= 15704 10762
= 15703 1
= 15703 70
refl 15700
law 16413
subst 16412 13971 15830 16057 16414
subst 16411 15864 15725 15904 16415
refl 15701
law 16417
subst 16410 15700 15725 16416 16418
subst 16409 15750 15718 15786 16419
+ 15701 14555
refl 16421
law 16422
subst 16408 15701 15718 16420 16423
subst 15714 16309 16073 16406 16424
subst 15714 16073 15721 16308 16425
subst 15714 15721 15694 16072 16426
subst 15706 14555 17 15712 16427
subst 15699 15701 583 15702 16428
mp 15695 15696 16429
intro 16430
mp 15692 2103 16431
intro 16432
gen 16433
mp 15687 2103 16434
intro 16435
dne 16436
mp 15684 2103 16437
intro 16438
gen 16439
mp 536 15679 16440
intro 16441
dne 16442
mp 550 15673 16443
intro 16444
intro 16445
intro 16446
gen 16447
gen 16448
gen 16449
gen 16450
gen 16451
mp 560 15666 16452
intro 16453
+ 10462 17
* 737 16455
+ 112 16456
= 16457 1
* 1 5400
* 112 112
* 17 16460
* 1 16461
+ 17 5400
+ 5 16463
+ 16462 16464
+ 16459 16465
+ 8610 16466
+ 64 16467
* 5 16455
+ 16469 112
* 16470 632
+ 16471 17
= 1 16472
= 16472 1
+ 16462 16463
+ 16459 16475
+ 8610 16476
+ 64 16477
+ 16478 5
* 112 127
* 5 16480
* 127 127
* 112 16482
* 5 16483
+ 112 16480
+ 16484 16485
+ 16481 16486
+ 8656 16487
+ 5398 16488
+ 16489 17
= 16490 1
+ 16477 5
+ 64 16492
+ 16488 17
+ 5398 16494
= 16495 9375
= 16494 1
+ 16476 5
+ 8610 16498
+ 16487 17
+ 8656 16500
= 16501 8685
= 16500 1
+ 16475 5
+ 16459 16504
+ 16486 17
+ 16481 16506
+ 16481 1
= 16507 16508
= 16506 1
+ 16463 5
+ 16462 16511
+ 16485 17
+ 16484 16513
+ 16484 1
= 16514 16515
= 16513 1
+ 5 5400
+ 17 16518
+ 112 25
+ 17 113
= 16520 16521
all 16270
spec 34 17 2103
spec 16523 5 16524
spec 16522 5400 16525
+ 17 9353
+ 16480 17
+ 112 16528
= 16529 113
+ 16480 1
+ 1 16480
= 16531 16532
spec 15 5400 2103
spec 16533 5 16534
refl 16527
law 16536
subst 16530 9353 16518 16535 16537
+ 16485 1
+ 112 16531
= 16539 16540
spec 8114 5400 8115
spec 16541 5 16542
subst 16517 16527 16519 16538 16543
subst 16517 16519 16464 16526 16544
refl 16512
law 16546
subst 16516 16511 16464 16545 16547
+ 16486 1
+ 16484 16539
= 16549 16550
* 435 435
* 127 16552
* 17 16553
+ 16554 5
+ 16555 1
+ 16554 8
= 16556 16557
all 16558
spec 23 16462 2103
spec 16559 16463 16560
spec 16551 5 16561
subst 16510 16512 16465 16548 16562
refl 16505
law 16564
subst 16509 16504 16465 16563 16565
+ 16487 1
+ 16481 16549
= 16567 16568
* 17 8622
+ 16570 5
+ 16571 1
+ 16570 8
= 16572 16573
all 16574
spec 23 16459 2103
spec 16575 16475 16576
spec 16569 5 16577
subst 16503 16505 16466 16566 16578
refl 16499
law 16580
subst 16502 16498 16466 16579 16581
+ 16488 1
+ 8656 16567
= 16583 16584
spec 9061 16476 9062
spec 16585 5 16586
subst 16497 16499 16467 16582 16587
refl 16493
law 16589
subst 16496 16492 16467 16588 16590
+ 16489 1
+ 5398 16583
= 16592 16593
spec 10288 16477 10289
spec 16594 5 16595
subst 16491 16493 16468 16591 16596
= 16472 42
= 16471 1
+ 16459 17
+ 64 16600
+ 51 112
* 16601 16602
+ 16481 112
+ 5398 16604
* 16605 16009
= 16606 1
+ 64 8610
+ 16608 16476
+ 5398 8656
+ 16610 1
+ 5398 8685
= 16611 16612
spec 10288 8610 10289
spec 16613 16476 16614
* 64 16602
* 16600 16602
+ 16616 16617
* 5398 16009
* 16604 16009
+ 16619 16620
= 16621 1
+ 16608 16617
+ 16610 16620
= 16624 16611
= 16620 1
+ 16459 16462
+ 16627 16463
+ 16481 16484
+ 16629 1
+ 16481 16515
= 16630 16631
spec 16575 16462 16576
spec 16632 16463 16633
* 16459 16602
* 17 16602
+ 16635 16636
* 16481 16009
* 112 16009
+ 16638 16639
= 16640 1
+ 16627 16636
+ 16629 16639
= 16643 16630
= 16639 1
+ 15876 5400
* 112 51
+ 16647 16480
= 16648 16532
spec 53 17 2103
refl 16646
law 16651
subst 16649 15876 17 16650 16652
* 112 302
+ 16647 324
= 16654 16655
* 127 8
* 127 5
+ 16658 9122
= 16657 16659
all 16660
spec 74 17 2103
spec 16661 51 16662
spec 16656 112 16663
subst 16645 16646 16463 16653 16664
refl 16642
law 16666
subst 16644 16636 16463 16665 16667
+ 1 16639
= 16640 16669
= 16638 1
* 16459 51
* 16459 112
+ 16672 16673
* 16481 51
* 16481 127
+ 16675 16676
= 16677 1
+ 16459 16673
+ 16481 16676
= 16680 16508
= 16676 1
* 5400 112
* 1 16683
* 16480 127
* 5 16685
= 16686 59
* 16480 1
* 112 9122
= 16688 16689
* 16658 1
* 127 59
= 16691 16692
all 16693
spec 86 17 2103
spec 16694 112 16695
spec 16690 112 16696
refl 16684
law 16698
subst 16687 16683 16461 16697 16699
* 16481 1
* 5 16688
= 16701 16702
spec 85 5400 9156
spec 16703 112 16704
subst 16682 16684 16462 16700 16705
refl 16679
law 16707
subst 16681 16673 16462 16706 16708
+ 1 16676
= 16677 16710
spec 53 16459 2103
refl 16674
law 16713
subst 16711 16672 16459 16712 16714
subst 16678 16679 16627 16709 16715
* 16481 302
+ 16675 16701
= 16717 16718
* 16570 8
* 16570 5
* 16570 1
+ 16721 16722
= 16720 16723
all 16724
spec 74 16459 2103
spec 16725 51 16726
spec 16719 112 16727
subst 16671 16674 16627 16716 16728
refl 16637
law 16730
subst 16670 16635 16627 16729 16731
subst 16641 16642 16628 16668 16732
* 16604 1
+ 16701 324
= 16734 16735
* 16571 1
+ 16722 59
= 16737 16738
all 16739
spec 80 16459 2103
spec 16740 17 16741
spec 16736 16602 16742
subst 16626 16637 16628 16733 16743
subst 16626 16628 16476 16634 16744
refl 16623
law 16746
subst 16625 16617 16476 16745 16747
+ 1 16620
= 16621 16749
= 16619 1
* 64 51
+ 16752 9300
* 5398 51
+ 16754 9303
= 16755 1
+ 64 9300
+ 5398 9303
= 16758 9375
refl 16757
law 16760
subst 16759 9300 8610 9345 16761
+ 1 9303
= 16755 16763
spec 53 64 2103
refl 16753
law 16766
subst 16764 16752 64 16765 16767
subst 16756 16757 16608 16762 16768
* 5398 302
+ 16754 9341
= 16770 16771
spec 10248 51 10249
spec 16772 112 16773
subst 16751 16753 16608 16769 16774
refl 16618
law 16776
subst 16750 16616 16608 16775 16777
subst 16622 16623 16609 16748 16778
* 16605 1
+ 9341 16734
= 16780 16781
spec 9357 16600 9358
spec 16782 16602 16783
subst 16607 16618 16609 16779 16784
subst 16607 16609 16478 16615 16785
* 16601 369
* 16605 632
= 16788 16780
= 632 1
+ 112 51
spec 16249 51 16250
= 1 16031
= 16031 1
s 5001
= 16035 193
add0 112
law 16797
refl 16795
law 16799
subst 16796 5001 112 16798 16800
addS 112 0
law 16802
subst 16794 16795 369 16801 16803
refl 16791
law 16805
subst 16793 16791 369 16804 16806
subst 16790 16791 16602 16792 16807
refl 16787
law 16809
subst 16789 369 16602 16808 16810
* 1 632
= 16471 16812
= 16470 1
+ 64 16459
+ 16815 17
+ 5398 16481
+ 16817 1
+ 5398 16508
= 16818 16819
spec 10288 16459 10289
spec 16820 17 16821
= 16470 13681
= 16469 1
* 1 16518
* 5 25
+ 5398 59
= 16826 16827
spec 73 5 15922
spec 16828 5400 16829
= 16469 59
= 16455 1
= 16455 42
= 9122 9200
spec 66 112 2103
spec 16834 17 16835
refl 516
law 16837
subst 16833 419 5400 16836 16838
subst 16832 9353 16518 16535 16839
refl 519
law 16841
subst 16831 516 16518 16840 16842
subst 16824 16825 16815 16830 16843
refl 520
law 16845
subst 16823 519 16815 16844 16846
subst 16814 16816 16601 16822 16847
refl 521
law 16849
subst 16813 520 16601 16848 16850
subst 16599 16787 16603 16811 16851
subst 16599 16603 16478 16786 16852
refl 522
law 16854
subst 16598 521 16478 16853 16855
subst 16474 16479 16468 16597 16856
subst 16473 522 16468 16857 16855
+ 16462 16518
+ 16459 16859
+ 8610 16860
+ 64 16861
+ 17 16862
+ 17 16480
+ 16484 16864
+ 16481 16865
+ 8656 16866
+ 5398 16867
+ 112 16868
= 16869 1
+ 17 16861
+ 64 16871
+ 112 16867
+ 5398 16873
= 16874 9375
= 16873 1
+ 17 16860
+ 8610 16877
+ 112 16866
+ 8656 16879
= 16880 8685
= 16879 1
+ 17 16859
+ 16459 16883
+ 112 16865
+ 16481 16885
= 16886 16508
= 16885 1
+ 16462 16519
+ 112 16864
+ 16484 16890
= 16891 16515
refl 16889
law 16893
subst 16892 16519 16464 16526 16894
+ 112 16515
+ 16484 113
= 16896 16897
spec 16523 16462 16524
spec 16898 16518 16899
subst 16888 16889 16465 16895 16900
refl 16884
law 16902
subst 16887 16883 16465 16901 16903
+ 112 16508
+ 16481 113
= 16905 16906
spec 16523 16459 16524
spec 16907 16859 16908
subst 16882 16884 16466 16904 16909
refl 16878
law 16911
subst 16881 16877 16466 16910 16912
+ 112 8685
+ 8656 113
= 16914 16915
spec 16523 8610 16524
spec 16916 16860 16917
subst 16876 16878 16467 16913 16918
refl 16872
law 16920
subst 16875 16871 16467 16919 16921
+ 112 9375
+ 5398 113
= 16923 16924
spec 16523 64 16524
spec 16925 16861 16926
subst 16870 16872 16468 16922 16927
= 16457 113
= 16456 1
+ 1 5432
+ 51 16931
* 16932 16518
+ 5 8620
+ 51 16934
* 16935 16864
= 16936 1
+ 8610 16627
+ 64 16938
+ 16518 16939
+ 8656 16629
+ 5398 16941
+ 16864 16942
= 16943 1
+ 16462 5400
+ 16459 16945
+ 8610 16946
+ 64 16947
+ 5 16948
+ 16484 16480
+ 16481 16950
+ 8656 16951
+ 5398 16952
+ 17 16953
= 16954 1
+ 5 16947
+ 64 16956
+ 17 16952
+ 5398 16958
= 16959 9375
= 16958 1
+ 5 16946
+ 8610 16962
+ 17 16951
+ 8656 16964
= 16965 8685
= 16964 1
+ 5 16945
+ 16459 16968
+ 17 16950
+ 16481 16970
= 16971 16508
+ 17 16515
+ 16484 25
= 16973 16974
spec 16104 16462 16105
spec 16975 5400 16976
refl 16969
law 16978
subst 16972 16968 16859 16977 16979
+ 17 16508
+ 16481 25
= 16981 16982
spec 16104 16459 16105
spec 16983 16945 16984
subst 16967 16969 16860 16980 16985
refl 16963
law 16987
subst 16966 16962 16860 16986 16988
+ 17 8685
+ 8656 25
= 16990 16991
spec 16104 8610 16105
spec 16992 16946 16993
subst 16961 16963 16861 16989 16994
refl 16957
law 16996
subst 16960 16956 16861 16995 16997
+ 17 9375
+ 5398 25
= 16999 17000
spec 16104 64 16105
spec 17001 16947 17002
subst 16955 16957 16862 16998 17003
+ 5400 16939
+ 5 17005
+ 16480 16942
+ 17 17007
= 17008 25
= 17007 1
+ 5400 16938
+ 64 17011
+ 16480 16941
+ 5398 17013
= 17014 9375
= 17013 1
+ 5400 16627
+ 8610 17017
+ 16480 16629
+ 8656 17019
= 17020 8685
= 17019 1
+ 5400 16462
+ 16459 17023
+ 16480 16484
+ 16481 17025
= 17026 16508
spec 16533 16462 16534
refl 17024
law 17029
subst 17027 17023 16945 17028 17030
+ 16480 16508
+ 16481 16531
= 17032 17033
+ 8622 8
+ 8622 1
+ 5 17036
= 17035 17037
all 17038
spec 34 5400 2103
spec 17039 16459 17040
spec 17034 16462 17041
subst 17022 17024 16946 17031 17042
refl 17018
law 17044
subst 17021 17017 16946 17043 17045
+ 16480 8685
+ 8656 16531
= 17047 17048
spec 17039 8610 17040
spec 17049 16627 17050
subst 17016 17018 16947 17046 17051
refl 17012
law 17053
subst 17015 17011 16947 17052 17054
+ 16480 9375
+ 5398 16531
= 17056 17057
spec 17039 64 17040
spec 17058 16938 17059
subst 17010 17012 16948 17055 17060
refl 17006
law 17062
subst 17009 17005 16948 17061 17063
+ 16864 1
+ 17 16531
= 17065 17066
spec 15782 5400 15783
spec 17067 16939 17068
subst 16944 17006 16949 17064 17069
subst 16944 16949 16862 17004 17070
* 51 16518
* 16931 16518
+ 17072 17073
* 51 16864
* 16934 16864
+ 17075 17076
= 17077 1
+ 16518 17073
+ 16864 17076
= 17080 17065
= 17076 1
+ 8610 16462
+ 16815 17083
+ 8656 16484
+ 16817 17085
= 17086 1
+ 16459 17083
+ 64 17088
+ 16481 17085
+ 5398 17090
= 17091 9375
+ 16481 8685
+ 8656 16508
= 17093 17094
+ 16570 1
+ 5 17096
= 16573 17097
all 17098
spec 34 16459 2103
spec 17099 8610 17100
spec 17095 16462 17101
refl 17089
law 17103
subst 17092 17088 16938 17102 17104
spec 16820 17083 16821
subst 17087 17089 16939 17105 17106
* 5432 16518
+ 16825 17108
* 5 16864
* 8620 16864
+ 17110 17111
= 17112 1
+ 16815 17108
+ 16817 17111
= 17115 16818
= 17111 1
* 5432 5
* 5432 5400
+ 17118 17119
* 8620 17
* 8620 16480
+ 17121 17122
= 17123 1
+ 8610 17119
+ 8656 17122
= 17126 8685
= 17122 1
* 112 5400
* 1 17129
* 127 16480
* 5 17131
= 17132 59
= 17131 1
* 419 112
* 10462 127
= 17136 9200
refl 17135
law 17138
subst 17137 419 5400 16836 17139
= 1 17136
* 10462 1
* 127 324
= 17142 17143
spec 9107 17 9108
spec 17144 112 17145
subst 17141 17135 17129 17146 17139
subst 17134 17135 16683 17140 17147
subst 17134 16683 16461 16697 17148
refl 17130
law 17150
subst 17133 17129 16461 17149 17151
* 8620 1
* 5 9122
= 17153 17154
spec 85 112 9156
spec 17155 5400 17156
subst 17128 17130 16462 17152 17157
refl 17125
law 17159
subst 17127 17119 16462 17158 17160
+ 1 17122
= 17123 17162
= 17121 1
* 1 148
* 5 146
= 17166 59
spec 16834 5 16835
refl 17165
law 17169
subst 17167 148 8609 17168 17170
spec 17155 5 17156
subst 17164 17165 8610 17171 17172
refl 17120
law 17174
subst 17163 17118 8610 17173 17175
subst 17124 17125 17083 17161 17176
* 8620 25
+ 17121 17153
= 17178 17179
* 5393 8
* 5393 5
* 5393 1
+ 17182 17183
= 17181 17184
all 17185
spec 74 5432 2103
spec 17186 5 17187
spec 17180 5400 17188
subst 17117 17120 17083 17177 17189
refl 17114
law 17191
subst 17116 17108 17083 17190 17192
+ 1 17111
= 17112 17194
refl 17109
law 17196
subst 17195 16825 16815 16830 17197
subst 17113 17114 17084 17193 17198
* 16934 1
+ 59 17153
= 17200 17201
spec 79 5432 15947
spec 17202 16518 17203
subst 17082 17109 17084 17199 17204
subst 17082 17084 16939 17107 17205
refl 17079
law 17207
subst 17081 17073 16939 17206 17208
+ 1 17076
= 17077 17210
= 17075 1
* 51 5400
+ 233 17213
* 51 16480
+ 7975 17215
= 17216 1
+ 5 17213
+ 17 17215
= 17219 25
spec 56 5400 2103
refl 17218
law 17222
subst 17220 17213 5400 17221 17223
+ 1 17215
= 17216 17225
refl 17214
law 17227
subst 17226 233 5 9444 17228
subst 17217 17218 16518 17224 17229
* 51 25
+ 7975 55
= 17231 17232
spec 9277 5 9278
spec 17233 5400 17234
subst 17212 17214 16518 17230 17235
refl 17074
law 17237
subst 17211 17072 16518 17236 17238
subst 17078 17079 16940 17209 17239
* 16935 1
+ 55 17200
= 17241 17242
spec 8039 16931 8040
spec 17243 16518 17244
subst 16937 17074 16940 17240 17245
subst 16937 16940 16862 17071 17246
* 16932 516
* 16935 16455
= 17249 17241
refl 17248
law 17251
subst 17250 516 16518 16840 17252
* 1 16455
= 16456 17254
= 737 1
+ 16931 51
+ 16934 51
= 17258 1
+ 51 5432
+ 1 17260
+ 5 302
= 17262 7675
spec 34 1 2103
spec 33 51 17264
spec 17263 5432 17265
+ 5432 51
+ 1 17267
+ 8620 51
+ 5 17269
= 17270 8
+ 8620 1
+ 1 8620
= 17272 17273
spec 15 5432 2103
spec 17274 51 17275
refl 17268
law 17277
subst 17271 17267 17260 17276 17278
+ 16934 1
+ 5 17272
= 17280 17281
spec 22 5432 15823
spec 17282 51 17283
subst 17259 17268 17261 17279 17284
subst 17259 17261 16932 17266 17285
s 16931
= 1 17258
+ 16931 0
s 17289
+ 16934 0
s 17291
= 17292 193
add0 16931
law 17294
refl 17290
law 17296
subst 17293 17289 16931 17295 17297
addS 16931 0
law 17299
subst 17259 17290 17287 17298 17300
refl 17257
law 17302
subst 17288 17257 17287 17301 17303
= 737 193
= 639 1
* 16602 1
* 16009 5
= 17308 1
+ 55 324
+ 233 16658
= 17311 1
+ 1 324
+ 5 16658
= 17314 8
spec 16834 1 16835
refl 17313
law 17317
subst 17315 324 5432 17316 17318
+ 1 16658
= 17311 17320
refl 17310
law 17322
subst 17321 55 1 9825 17323
subst 17312 17313 16931 17319 17324
* 16009 1
+ 55 9122
= 17326 17327
spec 8039 112 8040
spec 17328 1 17329
subst 17309 17310 16931 17325 17330
= 639 64
refl 374
law 17333
subst 17332 369 16602 16808 17334
subst 17306 17307 16931 17331 17335
refl 515
law 17337
subst 17305 374 16931 17336 17338
subst 17256 17287 17257 17304 17339
subst 17256 17257 16932 17286 17340
refl 517
law 17342
subst 17255 515 16932 17341 17343
subst 16930 17248 16933 17253 17344
subst 16930 16933 16862 17247 17345
refl 518
law 17347
subst 16929 517 16862 17346 17348
subst 16458 16863 16468 16928 17349
subst 16458 16468 522 16858 17350
gen 17351
gen 17352
gen 17353
gen 17354
mp 527 16454 17355
intro 17356
imp 494 15264
all 17358
imp 17359 89
all 17360
imp 17361 89
imp 204 17362
all 17363
spec 17363 1 2103
spec 92 1 2103
mp 92 17365 17366
intro 17367
imp 373 15264
all 17369
imp 17370 89
all 17371
imp 17372 89
imp 450 17373
imp 17363 17374
all 17375
imp 1240 505
all 17377
imp 17378 89
all 17379
imp 17380 89
imp 97 17381
ind 17363
* 6 112
s 17384
* 17385 1
* 253 0
s 17387
= 17386 17388
imp 17389 89
all 17390
imp 17391 89
imp 1240 17392
all 17393
spec 17379 0 2103
spec 181 1 2103
imp 97 186
imp 251 17397
all 12164
spec 125 193 2103
spec 17399 0 17400
spec 17398 1 17401
mp 1240 17402 2103
mp 97 17403 2768
mp 180 17396 17404
intro 17405
dne 17406
intro 17407
gen 17408
mp 17394 17395 17409
intro 17410
intro 17411
mp 17382 17383 17412
spec 14514 5 14515
mp 102 17414 14517
mp 450 17415 2103
mp 204 2103 17416
* 14006 17
s 17418
= 15274 17419
imp 17420 89
all 17421
imp 17422 89
imp 4786 17423
all 17424
imp 17425 89
all 17426
imp 17427 89
* 455 5
= 17429 15465
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
* 585 5
= 17436 15476
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 2195 17443
imp 4580 17444
imp 14004 17445
imp 13997 17446
imp 13566 14054
imp 315 17448
all 17449
* 756 5
s 15501
= 17451 17452
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 450 17459
imp 2896 17460
imp 17450 17461
imp 14050 17462
all 17463
= 302 590
imp 17465 89
all 17466
imp 17467 89
= 59 761
imp 17469 89
all 17470
imp 17471 89
imp 434 17472
imp 315 17473
all 17474
* 789 5
* 13300 1
s 17477
= 17476 17478
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 450 17485
imp 446 17486
imp 17475 17487
imp 17468 17488
all 17489
all 17490
spec 471 112 2103
spec 17491 17 17492
spec 17464 17 17493
spec 17447 5 17494
mp 430 17495 2103
mp 442 17496 2103
spec 92 17 2103
mp 4524 17497 17498
mp 811 17499 2103
= 7 634
imp 17501 89
all 17502
imp 17503 89
* 15606 17
s 17505
= 15634 17506
imp 17507 89
all 17508
imp 17509 89
imp 17504 17510
all 17511
imp 17512 89
all 17513
imp 17514 89
= 7 844
imp 17516 89
all 17517
imp 17518 89
* 14267 1
* 14298 17
s 17521
= 17520 17522
imp 17523 89
all 17524
imp 17525 89
imp 17519 17526
all 17527
imp 17528 89
all 17529
imp 17530 89
* 127 17506
+ 17532 17
* 15606 17533
s 17534
= 15634 17535
imp 17536 89
all 17537
imp 17538 89
imp 17504 17539
all 17540
* 17 15465
+ 17542 1
spec 17529 17543 2103
* 789 1
= 17545 5
imp 17546 89
all 17547
imp 17548 89
s 15707
* 15323 17550
* 112 17550
+ 17552 5
* 14006 17553
s 17554
= 1 17535
* 15606 1
s 17557
* 127 17558
+ 17559 1
* 15606 17560
s 17561
* 15608 17558
= 17562 17563
* 14298 1
s 17565
* 5 17566
+ 17567 1
* 14298 17568
s 17569
* 14298 5
s 17571
* 17572 17566
= 17570 17573
all 17574
spec 482 14006 2103
spec 17575 112 17576
spec 17564 5 17577
refl 17555
law 17579
subst 17556 17555 17551 17578 17580
imp 3195 89
* 15608 17506
= 15634 17583
imp 17584 89
all 17585
imp 17586 89
* 14298 435
s 17588
= 17545 17589
imp 17590 89
all 17591
imp 17592 89
* 17589 5
= 17545 17594
imp 17595 89
all 17596
imp 17597 89
imp 17593 17598
= 15558 17
imp 17600 89
all 17601
imp 17602 89
= 15558 69
imp 17604 89
all 17605
imp 17606 89
imp 17603 17607
all 17608
* 193 583
s 17610
spec 335 17611 2103
spec 17609 15323 17612
spec 17599 17550 17613
= 17520 17589
imp 17615 89
all 17616
imp 17617 89
imp 2125 17618
spec 17619 1 2103
spec 209 127 15215
spec 338 1 2103
spec 337 127 17622
mp 17504 17623 2103
mp 3846 17621 17624
mp 17582 17625 2103
mp 2402 17620 17626
mp 15638 17614 17627
mp 17587 2103 17628
intro 17629
* 14298 112
s 17631
* 17589 17632
= 17520 17633
imp 17634 89
all 17635
imp 17636 89
subst 2804 1 127 2103 2806
* 844 761
s 17639
* 17640 1
= 17641 5
imp 17642 89
all 17643
imp 17644 89
* 17550 15323
= 1 17583
* 15608 1
* 1 15608
= 17648 17649
spec 66 15323 2103
spec 17650 17550 17651
refl 17551
law 17653
subst 17647 17551 17646 17652 17654
* 13270 1
= 17656 17506
imp 17657 89
all 17658
imp 17659 89
= 17641 17632
imp 17661 89
all 17662
imp 17663 89
* 17632 5
= 17641 17665
imp 17666 89
all 17667
imp 17668 89
imp 17664 17669
* 948 794
s 17671
* 17672 1
= 17673 17
imp 17674 89
all 17675
imp 17676 89
= 17673 69
imp 17678 89
all 17679
imp 17680 89
imp 17677 17681
all 17682
spec 335 13241 2103
spec 17683 17550 17684
spec 17670 15323 17685
* 13241 17
= 17687 17550
spec 17658 17 2103
mp 17688 17689 2103
intro 17690
mp 17660 17686 17691
subst 17645 17646 17551 17655 17692
subst 17637 127 1 17638 17693
mp 17587 2103 17694
intro 17695
mp 17582 17630 17696
intro 17697
dne 17698
subst 17549 17551 17555 17581 17699
intro 17700
gen 17701
mp 17541 17544 17702
intro 17703
mp 17531 2103 17704
intro 17705
gen 17706
mp 17432 2103 17707
intro 17708
dne 17709
mp 17515 2103 17710
intro 17711
gen 17712
mp 17435 17500 17713
intro 17714
dne 17715
mp 17428 2103 17716
intro 17717
gen 17718
mp 17361 17417 17719
intro 17720
dne 17721
intro 17722
intro 17723
gen 17724
mp 17376 17413 17725
mp 17364 17368 17726
intro 17727
intro 17728
gen 17729
gen 17730
mp 514 17357 17731
intro 17732
s 148
* 17 17734
+ 17735 5
* 112 17736
s 17737
= 17738 1
* 17 17
* 5 17740
* 1 17741
+ 9386 5398
+ 17742 17743
+ 51 17744
s 419
* 17746 17734
= 1 17747
= 17747 1
+ 51 5398
+ 51 9386
* 17750 17751
+ 51 5400
+ 51 8609
* 17753 17754
= 17755 1
+ 17742 5398
+ 17751 17757
* 5 16461
+ 17759 5400
+ 17754 17760
= 17761 1
+ 9386 17757
+ 51 17763
+ 8609 17760
+ 51 17765
= 17766 302
+ 17759 1
+ 8609 17768
+ 8609 1
+ 17759 17770
= 17769 17771
+ 8655 8
+ 8655 1
+ 5 17774
= 17773 17775
all 17776
spec 34 9386 2103
spec 17777 17742 17778
spec 17772 5398 17779
refl 17764
law 17781
subst 17767 17763 17744 17780 17782
+ 17754 1
+ 51 17770
= 17784 17785
spec 7677 9386 7678
spec 17786 17757 17787
subst 17762 17764 17745 17783 17788
* 51 17751
* 5398 17751
+ 17790 17791
* 51 17754
* 5400 17754
+ 17793 17794
= 17795 1
+ 17751 17791
+ 17754 17794
= 17798 17784
= 17794 1
+ 5398 17742
+ 5400 1
+ 1 5400
= 17802 17803
spec 15 5398 2103
spec 17804 17742 17805
* 5398 9386
+ 16754 17807
* 5400 51
* 5400 8609
+ 17809 17810
= 17811 1
+ 5398 17807
+ 5400 17810
= 17814 17802
= 17810 1
* 1 17740
* 5 17817
* 5 16460
* 17 17819
= 17820 1
* 64 17740
spec 9343 17740 9344
* 59 17740
* 69 16460
* 1 16460
= 17825 17826
refl 17824
law 17828
subst 17827 59 64 9389 17829
= 1 17825
spec 84 17740 9394
subst 17831 17824 17818 17832 17829
subst 17821 17824 17822 17830 17833
subst 17821 17822 17742 17823 17834
* 17 9386
* 5 17836
* 112 8609
* 17 17838
= 17839 70
= 17838 1
* 9386 17
* 8609 1
* 5 324
= 17843 17844
spec 85 17 9156
spec 17845 17 17846
* 70 17
* 148 112
= 17849 5432
spec 5455 1 5456
refl 17848
law 17852
subst 17850 70 9386 17851 17853
= 1 17849
spec 16694 1 16695
spec 5423 17 17856
subst 17855 17848 17836 17857 17853
subst 17841 17848 17842 17854 17858
subst 17841 17842 17817 17847 17859
refl 17837
law 17861
subst 17840 17836 17817 17860 17862
spec 5466 9386 5467
subst 17816 17837 17818 17863 17864
subst 17816 17818 17742 17835 17865
refl 17813
law 17867
subst 17815 17807 17742 17866 17868
+ 1 17810
= 17811 17870
spec 53 5398 2103
refl 17808
law 17873
subst 17871 16754 5398 17872 17874
subst 17812 17813 17801 17869 17875
* 5400 302
+ 17809 5464
= 17877 17878
* 16480 8
* 16480 5
+ 17881 16688
= 17880 17882
all 17883
spec 74 5398 2103
spec 17884 51 17885
spec 17879 9386 17886
subst 17800 17808 17801 17876 17887
subst 17800 17801 17757 17806 17888
refl 17797
law 17890
subst 17799 17791 17757 17889 17891
+ 1 17794
= 17795 17893
= 17793 1
* 51 51
* 51 9386
+ 17896 17897
* 51 8609
+ 17896 17899
= 17900 1
+ 51 17897
+ 51 17899
= 17903 302
spec 56 9386 2103
refl 17902
law 17906
subst 17904 17897 9386 17905 17907
+ 1 17899
= 17900 17909
spec 56 51 2103
refl 17898
law 17912
subst 17910 17896 51 17911 17913
subst 17901 17902 17751 17908 17914
* 51 302
+ 17896 55
= 17916 17917
spec 9277 51 9278
spec 17918 9386 17919
subst 17895 17898 17751 17915 17920
refl 17792
law 17922
subst 17894 17790 17751 17921 17923
subst 17796 17797 17758 17892 17924
* 17753 1
+ 55 5464
= 17926 17927
spec 8039 5398 8040
spec 17928 17751 17929
subst 17756 17792 17758 17925 17930
subst 17756 17758 17745 17789 17931
* 17750 473
* 17753 17734
= 17934 17926
= 17734 1
+ 9386 51
+ 1 8609
= 17770 17938
spec 15 9386 2103
spec 17939 51 17940
s 9386
+ 8609 51
= 1 17943
= 17943 1
+ 9386 0
s 17946
+ 8609 0
s 17948
= 17949 193
add0 9386
law 17951
refl 17947
law 17953
subst 17950 17946 9386 17952 17954
addS 9386 0
law 17956
subst 17945 17947 17942 17955 17957
refl 17937
law 17959
subst 17944 17937 17942 17958 17960
= 17734 193
refl 473
law 17963
subst 17962 70 9386 17851 17964
subst 17936 17942 17937 17961 17965
subst 17936 17937 17751 17941 17966
refl 17933
law 17968
subst 17935 473 17751 17967 17969
* 1 17734
= 17747 17971
= 17746 1
+ 5398 51
spec 17804 51 17805
s 5398
+ 5400 51
= 1 17977
= 17977 1
+ 5398 0
s 17980
+ 5400 0
s 17982
= 17983 193
add0 5398
law 17985
refl 17981
law 17987
subst 17984 17980 5398 17986 17988
addS 5398 0
law 17990
subst 17979 17981 17976 17989 17991
refl 17974
law 17993
subst 17978 17974 17976 17992 17994
= 17746 193
refl 478
law 17997
subst 17996 69 5398 5457 17998
subst 17973 17976 17974 17995 17999
subst 17973 17974 17750 17975 18000
refl 479
law 18002
subst 17972 478 17750 18001 18003
subst 17749 17933 17752 17970 18004
subst 17749 17752 17745 17932 18005
subst 17748 479 17745 18006 18003
+ 17744 51
+ 8609 5400
+ 17759 18009
+ 18010 51
= 18011 1
+ 51 17743
+ 17742 18013
+ 17759 302
+ 51 17768
= 18015 18016
* 17 16483
+ 18018 8
+ 18018 1
+ 5 18020
= 18019 18021
all 18022
spec 34 17742 2103
spec 18023 51 18024
spec 18017 17743 18025
+ 17743 51
+ 17742 18027
+ 18009 51
+ 17759 18029
= 18030 17768
= 18029 1
+ 9386 17750
+ 8609 302
= 18034 17785
spec 17777 51 17778
spec 18035 5398 18036
+ 9386 17974
+ 8609 17977
= 18039 17770
refl 18038
law 18041
subst 18040 17974 17750 17975 18042
+ 18009 1
+ 8609 17802
= 18044 18045
+ 8655 5
+ 18047 1
= 18048 17773
all 18049
spec 23 9386 2103
spec 18050 5398 18051
spec 18046 51 18052
subst 18032 18038 18033 18043 18053
subst 18032 18033 18013 18037 18054
refl 18028
law 18056
subst 18031 18027 18013 18055 18057
+ 18010 1
+ 17759 18044
= 18059 18060
+ 18018 5
+ 18062 1
= 18063 18019
all 18064
spec 23 17742 2103
spec 18065 17743 18066
spec 18061 51 18067
subst 18012 18028 18014 18058 18068
subst 18012 18014 17745 18026 18069
s 17744
= 1 18011
+ 17744 0
s 18073
+ 18010 0
s 18075
= 18076 193
add0 17744
law 18078
refl 18074
law 18080
subst 18077 18073 17744 18079 18081
addS 17744 0
law 18083
subst 18012 18074 18071 18082 18084
refl 18008
law 18086
subst 18072 18008 18071 18085 18087
= 17738 193
= 17737 1
* 1 5398
+ 18091 5
+ 1 18092
* 17 18093
* 5 5400
+ 18095 17
+ 5 18096
* 112 18097
= 18098 1
* 17 18092
+ 70 18100
* 112 18096
+ 148 18102
= 18103 1
+ 9386 18100
+ 8609 18102
= 18106 17770
= 18102 1
* 17 18091
+ 18109 69
* 112 18095
+ 18111 419
= 18112 1
+ 17742 69
+ 17759 419
= 18115 17768
refl 18114
law 18117
subst 18116 69 5398 5457 18118
+ 1 419
= 18112 18120
= 18111 1
* 17 5398
* 1 18123
* 5 17129
= 18125 59
= 17129 1
* 5398 17
spec 5466 17 5467
* 69 17
= 17135 5432
refl 18130
law 18132
subst 18131 69 5398 5457 18133
= 1 17135
* 419 1
* 112 70
= 18136 18137
spec 16694 5 16695
spec 18138 17 18139
subst 18135 18130 18123 18140 18133
subst 18127 18130 18128 18134 18141
subst 18127 18128 17741 18129 18142
refl 18124
law 18144
subst 18126 18123 17741 18143 18145
* 9386 5398
spec 17845 5398 17846
* 70 5398
* 148 5400
= 18150 16459
refl 18149
law 18152
subst 18151 70 9386 17851 18153
= 1 18150
spec 5423 5398 17856
subst 18155 18149 18109 18156 18153
subst 18122 18149 18147 18154 18157
subst 18122 18147 18124 18148 18158
subst 18122 18124 17742 18146 18159
refl 18110
law 18161
subst 18121 18109 17742 18160 18162
subst 18113 18114 17757 18119 18163
+ 18095 1
* 112 18165
+ 18111 324
= 18166 18167
spec 16661 18091 16662
spec 18168 5 18169
subst 18108 18110 17757 18164 18170
refl 18105
law 18172
subst 18107 18100 17757 18171 18173
+ 1 18102
= 18103 18175
refl 18101
law 18177
subst 18176 70 9386 17851 18178
subst 18104 18105 17763 18174 18179
spec 16661 1 16662
spec 9806 18092 18181
subst 18099 18101 17763 18180 18182
subst 18099 17763 17744 17780 18183
= 17737 324
= 17736 1
+ 18092 1
+ 18096 5
= 18188 1
+ 18091 13
+ 18095 8
+ 5 18165
= 18191 18192
* 17 16480
+ 18194 8
+ 18194 1
+ 5 18196
= 18195 18197
all 18198
spec 34 18091 2103
spec 18199 1 18200
spec 18193 5 18201
+ 18091 8
+ 18095 18
= 18204 18165
refl 18203
law 18206
subst 18205 8 13 16062 18207
+ 18096 1
+ 18095 25
= 18209 18210
+ 18194 5
+ 18212 1
= 18213 18195
all 18214
spec 23 18091 2103
spec 18215 5 18216
spec 18211 1 18217
subst 18189 18203 18190 18208 18218
subst 18189 18190 18093 18202 18219
= 17736 13
= 17735 1
* 5 17751
* 17 17754
= 18224 1
+ 5 18091
spec 15237 18091 15238
* 5 9386
+ 5231 18228
* 17 8609
+ 15876 18230
= 18231 1
+ 5 18228
+ 17 18230
= 18234 25
= 18230 1
* 64 17
spec 9343 17 9344
* 59 17
* 69 112
= 18240 5432
refl 18239
law 18242
subst 18241 59 64 9389 18243
= 1 18240
spec 84 17 9394
subst 18245 18239 18228 18246 18243
subst 18236 18239 18237 18244 18247
subst 18236 18237 18091 18238 18248
refl 18233
law 18250
subst 18235 18228 18091 18249 18251
+ 1 18230
= 18231 18253
refl 18229
law 18255
subst 18254 5231 5 15894 18256
subst 18232 18233 18226 18252 18257
spec 15901 9386 15902
subst 18225 18229 18226 18258 18259
subst 18225 18226 18092 18227 18260
= 17735 70
refl 474
law 18263
subst 18262 473 17751 17967 18264
subst 18222 18223 18092 18261 18265
refl 475
law 18267
subst 18221 474 18092 18266 18268
subst 18186 18187 18093 18220 18269
refl 476
law 18271
subst 18185 475 18093 18270 18272
subst 18090 18094 17744 18184 18273
refl 477
law 18275
subst 18089 476 17744 18274 18276
subst 17739 18071 18008 18088 18277
subst 17739 18008 17745 18070 18278
subst 17739 17745 479 18007 18279
gen 18280
gen 18281
gen 18282
mp 483 17733 18283
intro 18284
* 12631 5
* 13241 1
s 18287
= 18286 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
= 58 435
imp 18296 89
all 18297
spec 14003 193 2103
spec 306 1 2103
mp 306 18299 18300
imp 706 186
imp 13867 18302
spec 17399 17 17400
spec 18303 112 18304
+ 193 5
= 18306 17
spec 492 5 2103
+ 6 17
= 18309 1
+ 51 13
+ 168 5
= 1 18312
= 18312 1
+ 51 17
+ 18315 5
= 18316 1
+ 51 18
= 18318 302
refl 7675
law 18320
subst 18319 8 13 16062 18321
+ 18315 1
+ 51 25
= 18323 18324
spec 7677 5 7678
spec 18325 1 18326
subst 18317 7675 18311 18322 18327
= 18312 13
= 168 1
+ 5 51
spec 15237 51 15238
+ 17 51
= 1 18333
= 18333 1
s 4991
s 4993
= 18337 193
refl 18336
law 18339
subst 18338 4991 5 5226 18340
addS 5 0
law 18342
subst 18335 18336 6 18341 18343
refl 18331
law 18345
subst 18334 18331 6 18344 18346
subst 18330 18331 2580 18332 18347
refl 7
law 18349
subst 18329 6 2580 18348 18350
subst 18314 7674 18311 18328 18351
subst 18313 7 18311 18352 18350
+ 302 5
spec 7677 1 7678
spec 7676 5 18355
= 18309 42
= 6 1
+ 1 51
spec 15 1 2103
spec 14 51 18360
= 1 18331
= 18331 1
s 12211
= 18336 193
refl 18364
law 18366
subst 18365 12211 1 12225 18367
addS 1 0
law 18369
subst 18363 18364 193 18368 18370
refl 18359
law 18372
subst 18362 18359 193 18371 18373
subst 18358 18359 302 18361 18374
refl 18306
law 18376
subst 18357 193 302 18375 18377
subst 18310 18354 18311 18356 18378
subst 18310 18311 7 18353 18379
subst 18310 7 17 2103 18380
mp 18307 18308 18381
intro 18382
mp 494 18305 18383
mp 1780 18384 2103
mp 2195 18301 18385
* 14149 5
s 17656
= 18387 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
* 12631 1
* 12630 12630
* 12630 18397
s 18398
= 18396 18399
imp 18400 89
all 18401
= 302 12630
imp 18403 89
all 18404
imp 18405 89
spec 417 451 2103
spec 6662 435 6663
mp 6652 18408 6665
mp 14050 18409 2103
mp 18406 18407 18410
* 634 761
s 18412
* 18413 5
s 17641
= 18414 18415
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
* 632 17
* 632 14148
* 18423 18424
+ 18425 5
* 14149 18426
= 18427 18388
imp 18428 89
all 18429
imp 18430 89
* 369 12630
* 10733 18432
+ 18433 1
spec 18420 18434 2103
* 12631 18434
* 13241 18433
s 18437
= 18436 18438
spec 18429 18433 2103
= 18427 1
* 12631 18433
+ 18442 18396
* 14149 18425
+ 18444 18387
= 18445 1
+ 18442 18399
* 14148 14148
* 14148 18448
s 18449
+ 18444 18450
= 18451 1
* 584 18433
s 18453
+ 18442 18454
* 13179 18425
s 18456
+ 18444 18457
= 18458 1
+ 12631 584
* 18460 18433
s 18461
+ 14149 13179
* 18463 18425
s 18464
* 1 18425
s 18466
= 18465 18467
= 1 13270
= 13270 1
+ 369 168
* 18471 583
s 18472
+ 632 369
* 18474 590
s 18475
= 18476 1
+ 12630 584
s 18478
= 1 18463
+ 14149 1
+ 14148 1
s 18482
= 18481 18483
spec 11 12630 2103
spec 18484 584 18485
refl 18460
law 18487
subst 18480 18460 18479 18486 18488
= 18476 193
* 18474 1
+ 642 374
= 18491 18492
+ 634 5
* 18494 1
+ 6791 59
= 18495 18496
all 18497
spec 80 369 2103
spec 18498 168 18499
spec 18493 583 18500
refl 18473
law 18502
subst 18490 18472 18478 18501 18503
subst 18477 18479 18460 18489 18504
s 6461
= 13270 18506
s 1465
= 1 18474
addS 369 17
law 18510
refl 18471
law 18512
subst 18509 18471 18508 18511 18513
= 634 193
+ 632 112
= 1 18516
refl 1465
law 18518
subst 18517 1465 127 2103 18519
refl 632
law 18521
subst 18515 127 1465 18520 18522
subst 16030 18508 18471 18514 18523
refl 13241
law 18525
subst 18507 632 18471 18524 18526
subst 18470 18473 18460 18505 18527
subst 18469 13241 18460 18528 18526
refl 18462
law 18530
subst 18468 18460 13241 18529 18531
+ 18442 18453
s 18533
+ 18444 18456
s 18535
= 18536 193
= 1 18464
* 18463 1
* 14149 1
* 13179 1
+ 18540 18541
= 18539 18542
+ 18413 5
* 18544 1
* 18413 1
+ 18546 59
= 18545 18547
all 18548
spec 80 12631 2103
spec 18549 584 18550
spec 18543 18433 18551
refl 18461
law 18553
subst 18538 18461 18533 18552 18554
refl 18534
law 18556
subst 18537 18533 18461 18555 18557
addS 18442 18453
law 18559
subst 18459 18534 18462 18558 18560
subst 18459 18462 18438 18532 18561
+ 18444 193
= 18451 18563
= 1 18456
= 18456 1
* 168 10733
* 583 18432
* 18567 18568
* 590 18424
* 1 18570
= 18571 18449
* 369 18423
= 1 18573
= 18573 1
* 369 267
* 632 12395
= 18577 642
refl 18576
law 18579
subst 18578 267 583 2103 18580
+ 18095 8609
+ 5398 18582
+ 5 18583
= 1 18577
= 18577 1
+ 5 5398
* 16602 18587
* 16009 16463
= 18589 1
+ 18587 18582
+ 16463 1
+ 17 17802
= 18592 18593
spec 15782 5398 15783
spec 18594 18582 18595
* 51 18587
* 112 18587
+ 18597 18598
* 51 16463
* 127 16463
+ 18600 18601
= 18602 1
+ 18587 18598
+ 16463 18601
= 18605 18592
= 18601 1
+ 8609 18095
+ 1 8655
= 17774 18609
spec 15 8609 2103
spec 18610 18095 18611
* 112 5398
+ 148 18613
* 127 5400
+ 146 18615
= 18616 1
+ 8609 18613
+ 8655 18615
= 18619 17774
= 18615 1
* 5 419
* 17 10462
= 18623 70
refl 18622
law 18625
subst 18624 419 5400 16836 18626
* 8609 17
* 8655 1
* 17 9122
= 18629 18630
spec 5424 112 5425
spec 18631 17 18632
* 148 17
* 146 112
= 18635 5432
refl 18634
law 18637
subst 18636 148 8609 17168 18638
= 1 18635
* 146 1
* 127 70
= 18641 18642
spec 9107 5 9108
spec 18643 17 18644
subst 18640 18634 18613 18645 18638
subst 18621 18634 18628 18639 18646
subst 18621 18628 18622 18633 18647
subst 18621 18622 18095 18627 18648
refl 18618
law 18650
subst 18620 18613 18095 18649 18651
+ 1 18615
= 18616 18653
refl 18614
law 18655
subst 18654 148 8609 17168 18656
subst 18617 18618 18608 18652 18657
* 127 25
+ 146 9122
= 18659 18660
* 435 8
+ 5428 9159
= 18662 18663
all 18664
spec 74 112 2103
spec 18665 5 18666
spec 18661 5398 18667
subst 18607 18614 18608 18658 18668
subst 18607 18608 18582 18612 18669
refl 18604
law 18671
subst 18606 18598 18582 18670 18672
+ 1 18601
= 18602 18674
= 18600 1
* 51 5398
+ 233 18677
+ 7975 17213
= 18679 1
+ 5 18677
+ 17 17213
= 18682 25
spec 56 5398 2103
refl 18681
law 18685
subst 18683 18677 5398 18684 18686
+ 1 17213
= 18679 18688
refl 18678
law 18690
subst 18689 233 5 9444 18691
subst 18680 18681 18587 18687 18692
spec 17233 5398 17234
subst 18676 18678 18587 18693 18694
refl 18599
law 18696
subst 18675 18597 18587 18695 18697
subst 18603 18604 18591 18673 18698
spec 17328 18587 17329
subst 18590 18599 18591 18699 18700
subst 18590 18591 18584 18596 18701
* 16602 267
* 16009 12395
= 18704 17326
= 12395 1
* 18315 5
* 16602 17
= 18708 1
+ 233 69
+ 7975 419
= 18711 1
+ 5 69
+ 17 419
= 18714 25
refl 18713
law 18716
subst 18715 69 5398 5457 18717
= 18711 18120
refl 18710
law 18720
subst 18719 233 5 9444 18721
subst 18712 18713 18587 18718 18722
= 17307 17310
spec 8039 17 8040
spec 18724 5 18725
subst 18709 18710 18587 18723 18726
= 12395 9386
= 369 1
spec 13682 51 13683
= 1 16791
= 16791 1
= 16795 193
add0 17
law 18734
refl 18337
law 18736
subst 18733 4993 17 18735 18737
addS 17 0
law 18739
subst 18732 18337 168 18738 18740
refl 18333
law 18742
subst 18731 18333 168 18741 18743
subst 18729 18333 18315 18730 18744
refl 267
law 18746
subst 18728 168 18315 18745 18747
subst 18706 18707 18587 18727 18748
refl 18703
law 18750
subst 18705 267 18587 18749 18751
* 1 12395
= 18577 18753
subst 18754 369 16602 16808 18580
subst 18586 18703 18588 18752 18755
subst 18586 18588 18584 18702 18756
subst 18585 18576 18584 18757 18580
+ 5 8609
* 18315 18759
+ 17 8655
* 16602 18761
= 18762 1
+ 5398 18095
+ 18759 18764
+ 5400 18194
+ 18761 18766
= 18767 1
+ 8609 18764
+ 5 18769
+ 8655 18766
+ 17 18771
= 18772 25
= 18771 1
+ 5398 18608
+ 8655 18194
+ 5400 18776
= 18777 17802
refl 18775
law 18779
subst 18778 18608 18582 18612 18780
+ 8655 17802
+ 5400 17774
= 18782 18783
+ 8611 8
+ 8611 1
+ 5 18786
= 18785 18787
all 18788
spec 34 8609 2103
spec 18789 5398 18790
spec 18784 18095 18791
subst 18774 18775 18583 18781 18792
refl 18770
law 18794
subst 18773 18769 18583 18793 18795
+ 18761 1
+ 17 17774
= 18797 18798
spec 15782 8609 15783
spec 18799 18764 18800
subst 18768 18770 18584 18796 18801
* 51 18759
* 17 18759
+ 18803 18804
* 51 18761
* 112 18761
+ 18806 18807
= 18808 1
+ 18759 18804
+ 18761 18807
= 18811 18797
= 18807 1
+ 69 18230
* 112 8655
+ 419 18815
= 18816 1
+ 5398 18230
+ 5400 18815
= 18819 17802
= 18815 1
* 5398 112
spec 5466 112 5467
* 419 127
= 18824 9200
refl 18240
law 18826
subst 18825 69 5398 5457 18827
= 1 18824
spec 18138 112 18139
subst 18829 18240 18230 18830 18827
subst 18821 18240 18822 18828 18831
subst 18821 18822 18095 18823 18832
refl 18818
law 18834
subst 18820 18230 18095 18833 18835
+ 1 18815
= 18816 18837
refl 18814
law 18839
subst 18838 69 5398 5457 18840
subst 18817 18818 18764 18836 18841
* 112 25
+ 419 324
= 18843 18844
spec 16661 5 16662
spec 18845 8609 18846
subst 18813 18814 18764 18842 18847
refl 18810
law 18849
subst 18812 18804 18764 18848 18850
+ 1 18807
= 18808 18852
= 18806 1
+ 233 17899
* 51 8655
+ 7975 18856
= 18857 1
+ 5 17899
+ 17 18856
= 18860 25
spec 56 8609 2103
refl 18859
law 18863
subst 18861 17899 8609 18862 18864
+ 1 18856
= 18857 18866
refl 18855
law 18868
subst 18867 233 5 9444 18869
subst 18858 18859 18759 18865 18870
spec 17233 8609 17234
subst 18854 18855 18759 18871 18872
refl 18805
law 18874
subst 18853 18803 18759 18873 18875
subst 18809 18810 18765 18851 18876
spec 18724 18759 18725
subst 18763 18805 18765 18877 18878
subst 18763 18765 18584 18802 18879
* 18315 10733
* 16602 18423
= 18882 17307
= 18423 1
* 16602 5
* 16009 17
= 18886 1
+ 233 148
+ 7975 146
= 18889 1
+ 5 148
+ 17 146
= 18892 25
refl 18891
law 18894
subst 18893 148 8609 17168 18895
+ 1 146
= 18889 18897
refl 18888
law 18899
subst 18898 233 5 9444 18900
subst 18890 18891 18759 18896 18901
spec 17328 5 17329
subst 18887 18888 18759 18902 18903
= 18423 9386
refl 10733
law 18906
subst 18905 369 16602 16808 18907
subst 18884 18885 18759 18904 18908
refl 18881
law 18910
subst 18883 10733 18759 18909 18911
* 1 18423
= 18573 18913
refl 18567
law 18915
subst 18914 168 18315 18745 18916
subst 18575 18881 18760 18912 18917
subst 18575 18760 18584 18880 18918
subst 18575 18584 18576 18758 18919
subst 18575 18576 12630 18581 18920
subst 18574 18567 12630 18921 18916
* 14148 1
= 18923 18449
= 1 18570
= 18570 1
* 583 369
* 18927 12630
* 590 632
* 18929 14148
* 1 14148
= 18930 18931
spec 6475 369 6476
refl 18928
law 18934
subst 18932 18927 12630 18933 18935
= 1 18930
* 18929 1
* 590 642
= 18938 18939
spec 6506 369 6507
spec 18940 12630 18941
subst 18937 18928 18568 18942 18935
subst 18926 18928 18397 18936 18943
refl 18568
law 18945
subst 18925 18568 18397 18944 18946
refl 18398
law 18948
subst 18924 18397 18568 18947 18949
subst 18572 12630 18567 18922 18950
* 18423 1
* 13179 18952
* 18573 5380
= 18953 18954
* 13225 59
* 639 9659
= 18956 18957
all 18958
* 7950 59
* 1386 70
= 18960 18961
all 18962
all 18963
spec 425 168 2103
spec 18964 583 18965
spec 18959 10733 18966
spec 18955 18432 18967
subst 18566 18569 18398 18951 18968
refl 18453
law 18970
subst 18565 18453 18398 18969 18971
refl 18447
law 18973
subst 18564 18398 18453 18972 18974
subst 18452 18455 18438 18562 18975
+ 18444 1
= 18445 18977
refl 18443
law 18979
subst 18978 18396 18399 2103 18980
subst 18446 18447 18438 18976 18981
+ 18425 1
* 14149 18983
+ 18444 18540
= 18984 18985
* 18413 8
+ 18414 18546
= 18987 18988
all 18989
spec 74 12631 2103
spec 18990 18433 18991
spec 18986 1 18992
subst 18441 18443 18438 18982 18993
mp 18439 18440 18994
intro 18995
mp 18431 18435 18996
intro 18997
mp 18422 2103 18998
intro 18999
gen 19000
mp 18402 18411 19001
intro 19002
dne 19003
mp 18395 2103 19004
intro 19005
gen 19006
mp 18298 18386 19007
intro 19008
dne 19009
mp 18295 2103 19010
intro 19011
gen 19012
mp 449 2103 19013
intro 19014
dne 19015
intro 19016
intro 19017
intro 19018
intro 19019
gen 19020
gen 19021
gen 19022
gen 19023
mp 472 18285 19024
intro 19025
* 10462 69
= 19027 1
* 112 83
* 112 69
* 127 19030
= 19031 1
* 112 9342
* 146 148
= 1 19034
spec 18643 70 18644
refl 421
law 19037
subst 19035 421 19033 19036 19038
= 19031 9122
= 19030 1
* 17 148
= 1 19042
= 19042 1
= 19042 70
refl 9342
law 19046
subst 19045 70 9386 17851 19047
subst 19044 18228 18091 18249 19048
subst 19043 9342 18091 19049 19047
* 17 64
= 18613 1
* 1 69
= 18622 59
refl 19053
law 19055
subst 19054 69 5398 5457 19056
* 9386 5
spec 17845 5 17846
* 70 5
= 18634 9386
refl 19060
law 19062
subst 19061 70 9386 17851 19063
= 1 18634
spec 5423 5 17856
subst 19065 19060 19051 19066 19063
subst 19052 19060 19058 19064 19067
subst 19052 19058 19053 19059 19068
subst 19052 19053 18091 19057 19069
= 19030 324
refl 83
law 19072
subst 19071 59 64 9389 19073
subst 19041 19051 18091 19070 19074
subst 19041 18091 9342 19050 19075
refl 19029
law 19077
subst 19040 83 9342 19076 19078
subst 19032 19033 421 19039 19079
spec 17144 59 17145
subst 19028 19029 421 19080 19081
gen 19082
gen 19083
gen 19084
gen 19085
mp 426 19026 19086
intro 19087
spec 408 1 2103
mp 315 19089 2103
* 17 17740
s 19091
= 1413 19092
imp 19093 89
all 19094
imp 19095 89
s 59
* 6 19097
= 19098 412
spec 19094 19097 2103
s 64
* 193 19101
* 1 1
* 1 19103
s 19104
= 19102 19105
subst 4515 5 193 2103 4772
* 6 5
s 19108
* 12867 19109
= 19110 1
+ 19103 19104
+ 19103 19112
+ 19103 19113
+ 1 19114
+ 1 19115
+ 1 19116
+ 51 19117
+ 51 19118
* 193 193
* 193 19120
s 19121
* 6 6
* 6 19123
s 19124
= 1 19125
= 19125 1
+ 19118 51
+ 410 411
+ 410 19129
+ 410 19130
+ 5 19131
+ 5 19132
+ 5 19133
+ 51 19134
+ 19135 51
= 19136 1
+ 19117 51
+ 51 19138
+ 19134 51
+ 51 19140
= 19141 302
= 19140 1
+ 51 19116
+ 1 19144
spec 17263 19116 17265
+ 19116 51
+ 1 19147
+ 19133 51
+ 5 19149
= 19150 8
= 19149 1
+ 51 19115
+ 1 19153
spec 17263 19115 17265
+ 19115 51
+ 1 19156
+ 19132 51
+ 5 19158
= 19159 8
= 19158 1
+ 51 19114
+ 1 19162
spec 17263 19114 17265
+ 19114 51
+ 1 19165
+ 19131 51
+ 5 19167
= 19168 8
= 19167 1
+ 51 19113
+ 19103 19171
+ 410 302
+ 410 1
+ 51 19174
= 19173 19175
+ 17740 8
+ 17740 1
+ 5 19178
= 19177 19179
all 19180
spec 34 19103 2103
spec 19181 51 19182
spec 19176 19113 19183
+ 19113 51
+ 19103 19185
+ 19130 51
+ 410 19187
= 19188 19174
= 19187 1
+ 51 19112
+ 19103 19191
spec 19176 19112 19183
+ 19112 51
+ 19103 19194
+ 19129 51
+ 410 19196
= 19197 19174
= 19196 1
+ 51 19104
+ 19103 19200
spec 19176 19104 19183
+ 19104 51
+ 19103 19203
+ 411 51
+ 410 19205
= 19206 19174
+ 411 1
+ 1 411
= 19208 19209
spec 15 19104 2103
spec 19210 51 19211
refl 19204
law 19213
subst 19207 19203 19200 19212 19214
+ 19129 1
+ 410 19208
= 19216 19217
+ 17740 5
+ 19219 1
= 19220 19177
all 19221
spec 23 19103 2103
spec 19222 19104 19223
spec 19218 51 19224
subst 19199 19204 19201 19215 19225
subst 19199 19201 19191 19202 19226
refl 19195
law 19228
subst 19198 19194 19191 19227 19229
+ 19130 1
+ 410 19216
= 19231 19232
spec 19222 19112 19223
spec 19233 51 19234
subst 19190 19195 19192 19230 19235
subst 19190 19192 19171 19193 19236
refl 19186
law 19238
subst 19189 19185 19171 19237 19239
+ 19131 1
+ 410 19231
= 19241 19242
spec 19222 19113 19223
spec 19243 51 19244
subst 19170 19186 19172 19240 19245
subst 19170 19172 19162 19184 19246
refl 19166
law 19248
subst 19169 19165 19162 19247 19249
+ 19132 1
+ 5 19241
= 19251 19252
spec 22 19114 15823
spec 19253 51 19254
subst 19161 19166 19163 19250 19255
subst 19161 19163 19153 19164 19256
refl 19157
law 19258
subst 19160 19156 19153 19257 19259
+ 19133 1
+ 5 19251
= 19261 19262
spec 22 19115 15823
spec 19263 51 19264
subst 19152 19157 19154 19260 19265
subst 19152 19154 19144 19155 19266
refl 19148
law 19268
subst 19151 19147 19144 19267 19269
+ 19134 1
+ 5 19261
= 19271 19272
spec 22 19116 15823
spec 19273 51 19274
subst 19143 19148 19145 19270 19275
subst 19143 19145 19118 19146 19276
refl 19139
law 19278
subst 19142 19138 19118 19277 19279
+ 19135 1
+ 51 19271
= 19281 19282
spec 7677 19117 7678
spec 19283 51 19284
subst 19137 19139 19119 19280 19285
s 19118
= 1 19136
+ 19118 0
s 19289
+ 19135 0
s 19291
= 19292 193
add0 19118
law 19294
refl 19290
law 19296
subst 19293 19289 19118 19295 19297
addS 19118 0
law 19299
subst 19137 19290 19287 19298 19300
refl 19128
law 19302
subst 19288 19128 19287 19301 19303
= 19125 193
= 19124 1
+ 1 19103
+ 1 19307
+ 51 19308
* 302 19309
+ 5 410
+ 5 19311
+ 51 19312
* 2580 19313
= 19314 1
+ 1 19113
+ 19309 19316
+ 5 19130
+ 19313 19318
= 19319 1
+ 19308 19316
+ 51 19321
+ 19312 19318
+ 51 19323
= 19324 302
= 19323 1
+ 19307 19316
+ 1 19327
+ 19311 19318
+ 5 19329
= 19330 8
= 19329 1
+ 19103 19316
+ 1 19333
+ 410 19318
+ 5 19335
= 19336 8
+ 410 8
+ 5 19174
= 19338 19339
spec 19181 1 19182
spec 19340 19113 19341
refl 19334
law 19343
subst 19337 19333 19115 19342 19344
+ 19311 1
= 19346 19339
spec 22 19103 15823
spec 19347 19316 19348
subst 19332 19334 19116 19345 19349
refl 19328
law 19351
subst 19331 19327 19116 19350 19352
+ 19312 1
+ 5 19346
= 19354 19355
spec 22 19307 15823
spec 19356 19316 19357
subst 19326 19328 19117 19353 19358
refl 19322
law 19360
subst 19325 19321 19117 19359 19361
+ 19313 1
+ 51 19354
= 19363 19364
spec 7677 19308 7678
spec 19365 19316 19366
subst 19320 19322 19118 19362 19367
* 51 19309
* 1 19309
+ 19369 19370
* 51 19313
* 5 19313
+ 19372 19373
= 19374 1
+ 19309 19370
+ 19313 19373
= 19377 19363
= 19373 1
* 1 19308
+ 52 19380
* 5 19312
+ 5231 19382
= 19383 1
+ 1 19380
+ 5 19382
= 19386 8
= 19382 1
* 1 19307
+ 19103 19389
* 5 19311
+ 410 19391
= 19392 19174
* 5 8
+ 410 59
= 19394 19395
spec 73 1 15922
spec 19396 19103 19397
refl 19390
law 19399
subst 19393 19389 19112 19398 19400
spec 19396 19307 19397
subst 19388 19390 19113 19401 19402
refl 19385
law 19404
subst 19387 19380 19113 19403 19405
+ 1 19382
= 19383 19407
refl 19381
law 19409
subst 19408 52 1 5234 19410
subst 19384 19385 19316 19406 19411
spec 15936 19308 15937
subst 19379 19381 19316 19412 19413
refl 19376
law 19415
subst 19378 19370 19316 19414 19416
+ 1 19373
= 19374 19418
= 19372 1
* 51 19308
+ 17896 19421
* 51 19312
+ 17896 19423
= 19424 1
+ 51 19421
+ 51 19423
= 19427 302
= 19423 1
* 51 19307
+ 55 19430
* 51 19311
+ 233 19432
= 19433 1
+ 1 19430
+ 5 19432
= 19436 8
= 19432 1
* 51 19103
+ 55 19439
* 51 410
+ 233 19441
= 19442 1
+ 1 19439
+ 5 19441
= 19445 8
spec 56 19103 2103
refl 19444
law 19448
subst 19446 19439 19103 19447 19449
+ 1 19441
= 19442 19451
refl 19440
law 19453
subst 19452 55 1 9825 19454
subst 19443 19444 19307 19450 19455
spec 9277 1 9278
spec 9276 19103 19457
subst 19438 19440 19307 19456 19458
refl 19435
law 19460
subst 19437 19430 19307 19459 19461
+ 1 19432
= 19433 19463
refl 19431
law 19465
subst 19464 55 1 9825 19466
subst 19434 19435 19308 19462 19467
spec 9276 19307 19457
subst 19429 19431 19308 19468 19469
refl 19426
law 19471
subst 19428 19421 19308 19470 19472
+ 1 19423
= 19424 19474
refl 19422
law 19476
subst 19475 17896 51 17911 19477
subst 19425 19426 19309 19473 19478
spec 17918 19308 17919
subst 19420 19422 19309 19479 19480
refl 19371
law 19482
subst 19419 19369 19309 19481 19483
subst 19375 19376 19317 19417 19484
spec 8039 1 8040
spec 8038 19309 19486
subst 19315 19371 19317 19485 19487
subst 19315 19317 19118 19368 19488
* 302 19120
* 2580 19123
= 19491 8036
= 19123 1
* 302 302
* 2580 2580
= 19495 1
+ 302 19307
spec 7676 19307 18355
* 1 302
+ 17916 19499
* 51 2580
* 5 2580
+ 19501 19502
= 19503 1
+ 302 19499
+ 2580 19502
= 19506 7674
= 19502 1
+ 52 19103
+ 5231 410
+ 1 410
= 19510 19511
refl 19509
law 19513
subst 19512 52 1 5234 19514
spec 15936 1 15937
subst 19508 19509 19307 19515 19516
refl 19505
law 19518
subst 19507 19499 19307 19517 19519
+ 1 19502
= 19503 19521
= 19501 1
+ 17896 233
= 19524 1
+ 51 55
+ 51 233
= 19527 302
refl 19526
law 19529
subst 19528 55 1 9825 19530
+ 1 233
= 19524 19532
refl 17917
law 19534
subst 19533 17896 51 17911 19535
subst 19525 19526 302 19531 19536
spec 17918 1 17919
subst 19523 17917 302 19537 19538
refl 19500
law 19540
subst 19522 17916 302 19539 19541
subst 19504 19505 19497 19520 19542
spec 8038 302 19486
subst 19496 19500 19497 19543 19544
subst 19496 19497 19309 19498 19545
* 302 193
* 2580 6
= 19548 8036
refl 19547
law 19550
subst 19549 193 302 18375 19551
* 1 6
= 19123 19553
refl 19120
law 19555
subst 19554 193 302 18375 19556
subst 19493 19547 19494 19552 19557
subst 19493 19494 19309 19546 19558
refl 19490
law 19560
subst 19492 19120 19309 19559 19561
* 1 19123
= 19124 19563
refl 19121
law 19565
subst 19564 193 302 18375 19566
subst 19306 19490 19310 19562 19567
subst 19306 19310 19118 19489 19568
refl 19122
law 19570
subst 19305 19121 19118 19569 19571
subst 19127 19287 19128 19304 19572
subst 19127 19128 19119 19286 19573
subst 19126 19122 19119 19574 19571
+ 51 302
+ 51 19307
* 19576 19577
+ 51 2580
+ 51 19311
* 19579 19580
= 19581 1
+ 1 19316
+ 51 19583
+ 19577 19584
+ 5 19318
+ 51 19586
+ 19580 19587
= 19588 1
+ 19307 19584
+ 51 19590
+ 19311 19587
+ 51 19592
= 19593 302
= 19592 1
+ 19103 19584
+ 1 19596
+ 410 19587
+ 5 19598
= 19599 8
= 19598 1
+ 19103 19583
+ 51 19602
+ 410 19586
+ 51 19604
= 19605 302
= 19604 1
spec 19340 19316 19341
subst 19607 19334 19116 19345 19608
refl 19603
law 19610
subst 19606 19602 19116 19609 19611
spec 19176 19583 19183
subst 19601 19603 19144 19612 19613
refl 19597
law 19615
subst 19600 19596 19144 19614 19616
spec 19347 19584 19348
subst 19595 19597 19145 19617 19618
subst 19595 19145 19118 19146 19619
refl 19591
law 19621
subst 19594 19590 19118 19620 19622
+ 19580 1
+ 51 19346
= 19624 19625
spec 7677 19307 7678
spec 19626 19584 19627
subst 19589 19591 19119 19623 19628
* 51 19577
* 302 19577
+ 19630 19631
* 51 19580
* 2580 19580
+ 19633 19634
= 19635 1
+ 19577 19631
+ 19580 19634
= 19638 19624
= 19634 1
+ 1 19112
+ 19577 19641
+ 5 19129
+ 19580 19643
= 19644 1
+ 19307 19641
+ 51 19646
+ 19311 19643
+ 51 19648
= 19649 302
= 19648 1
+ 19103 19641
+ 1 19652
+ 410 19643
+ 5 19654
= 19655 8
spec 19340 19112 19341
refl 19653
law 19658
subst 19656 19652 19316 19657 19659
spec 19347 19641 19348
subst 19651 19653 19583 19660 19661
refl 19647
law 19663
subst 19650 19646 19583 19662 19664
spec 19626 19641 19627
subst 19645 19647 19584 19665 19666
* 1 19577
+ 19630 19668
* 5 19580
+ 19633 19670
= 19671 1
+ 19577 19668
+ 19580 19670
= 19674 19624
= 19670 1
+ 52 19389
+ 5231 19391
= 19678 1
+ 1 19389
+ 5 19391
= 19681 8
refl 19680
law 19683
subst 19682 19389 19112 19398 19684
+ 1 19391
= 19678 19686
refl 19677
law 19688
subst 19687 52 1 5234 19689
subst 19679 19680 19641 19685 19690
spec 15936 19307 15937
subst 19676 19677 19641 19691 19692
refl 19673
law 19694
subst 19675 19668 19641 19693 19695
+ 1 19670
= 19671 19697
= 19633 1
+ 17896 19430
+ 17896 19432
= 19701 1
+ 51 19430
+ 51 19432
= 19704 302
refl 19703
law 19706
subst 19705 19430 19307 19459 19707
= 19701 19463
refl 19700
law 19710
subst 19709 17896 51 17911 19711
subst 19702 19703 19577 19708 19712
spec 17918 19307 17919
subst 19699 19700 19577 19713 19714
refl 19669
law 19716
subst 19698 19630 19577 19715 19717
subst 19672 19673 19642 19696 19718
spec 8038 19577 19486
subst 19640 19669 19642 19719 19720
subst 19640 19642 19584 19667 19721
refl 19637
law 19723
subst 19639 19631 19584 19722 19724
+ 1 19634
= 19635 19726
refl 19632
law 19728
subst 19727 19630 19577 19715 19729
subst 19636 19637 19585 19725 19730
* 19579 1
+ 55 8036
= 19732 19733
spec 8039 302 8040
spec 19734 19577 19735
subst 19582 19632 19585 19731 19736
subst 19582 19585 19119 19629 19737
* 193 1
s 19739
* 19576 19740
* 19579 19109
= 19742 19732
= 19109 1
+ 19307 51
+ 19311 51
= 19746 1
+ 51 19103
+ 1 19748
spec 17263 19103 17265
+ 19103 51
+ 1 19751
+ 410 51
+ 5 19753
= 19754 8
= 19174 19511
spec 15 19103 2103
spec 19756 51 19757
refl 19752
law 19759
subst 19755 19751 19748 19758 19760
spec 19347 51 19348
subst 19747 19752 19749 19761 19762
subst 19747 19749 19577 19750 19763
s 19307
= 1 19746
+ 19307 0
s 19767
+ 19311 0
s 19769
= 19770 193
add0 19307
law 19772
refl 19768
law 19774
subst 19771 19767 19307 19773 19775
addS 19307 0
law 19777
subst 19747 19768 19765 19776 19778
refl 19745
law 19780
subst 19766 19745 19765 19779 19781
= 19109 193
= 19108 1
* 302 1
* 2580 5
= 19786 1
+ 55 19103
+ 233 410
= 19789 19511
refl 19788
law 19791
subst 19790 55 1 9825 19792
spec 8038 1 19486
subst 19787 19788 19307 19793 19794
= 19108 64
refl 19739
law 19797
subst 19796 193 302 18375 19798
subst 19784 19785 19307 19795 19799
refl 19740
law 19801
subst 19783 19739 19307 19800 19802
subst 19744 19765 19745 19782 19803
subst 19744 19745 19577 19764 19804
refl 19741
law 19806
subst 19743 19740 19577 19805 19807
* 1 19109
= 19110 19809
s 193
= 12867 1
+ 302 51
+ 2580 51
= 19814 1
+ 51 18359
+ 51 18331
= 19817 302
refl 19816
law 19819
subst 19818 18359 302 18361 19820
spec 7676 51 18355
subst 19815 19816 19576 19821 19822
s 302
= 1 19814
+ 302 0
s 19826
+ 2580 0
s 19828
= 19829 193
add0 302
law 19831
refl 19827
law 19833
subst 19830 19826 302 19832 19834
addS 302 0
law 19836
subst 19815 19827 19824 19835 19837
refl 19813
law 19839
subst 19825 19813 19824 19838 19840
= 12867 193
refl 19811
law 19843
subst 19842 193 302 18375 19844
subst 19812 19824 19813 19841 19845
subst 19812 19813 19576 19823 19846
* 19811 19740
refl 19848
law 19849
subst 19810 19811 19576 19847 19850
subst 19111 19741 19578 19808 19851
subst 19111 19578 19119 19738 19852
subst 19111 19119 19122 19575 19853
subst 19106 193 5 19107 19854
mp 19099 19100 19855
intro 19856
mp 19096 2103 19857
intro 19858
gen 19859
mp 196 19090 19860
intro 19861
dne 19862
intro 19863
gen 19864
mp 418 19088 19865
intro 19866
spec 5289 1 5290
mp 315 19868 2103
mp 2762 19869 2807
intro 19870
mp 192 2819 19871
intro 19872
gen 19873
mp 409 19867 19874
intro 19875
imp 396 89
all 19877
= 14535 17
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 687 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
* 193 5
spec 386 19889 2103
spec 19888 17 19890
imp 695 89
all 19892
imp 19893 89
spec 19892 1 2103
imp 14542 695
* 452 1
+ 19897 5
= 19898 583
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 12360 19903
imp 19904 89
imp 19905 12369
all 19906
= 389 590
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 257 19912
imp 19913 89
= 590 259
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 257 19919
imp 19920 89
imp 19914 19921
all 19922
all 19923
spec 400 112 2103
spec 19924 17 19925
spec 19907 5 19926
spec 19896 1 19927
mp 396 19928 2103
mp 266 19895 19929
intro 19930
mp 19894 2103 19931
intro 19932
gen 19933
mp 19878 19891 19934
intro 19935
dne 19936
gen 19937
gen 19938
gen 19939
mp 407 19876 19940
intro 19941
mp 395 2103 14681
intro 19943
dne 19944
mp 257 2103 19945
mp 393 2103 2103
intro 19947
intro 19948
mp 395 2103 19949
intro 19950
dne 19951
spec 535 1 2103
= 1 14694
subst 19954 389 127 2103 14702
subst 10696 389 259 14703 19955
mp 260 19953 19956
intro 19957
mp 537 2103 19958
intro 19959
gen 19960
mp 392 19952 19961
intro 19962
dne 19963
mp 263 19946 19964
intro 19965
intro 19966
gen 19967
gen 19968
gen 19969
gen 19970
mp 401 19942 19971
intro 19972
= 375 168
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
imp 373 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 385 19983
all 19984
= 7 168
imp 19986 89
all 19987
imp 19988 89
+ 1413 5
= 19990 0
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 19989 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
ind 385
+ 58 0
= 20002 0
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 306 20007
imp 20008 89
spec 19998 0 2103
mp 306 2103 18300
* 193 0
+ 20012 0
= 20013 0
spec 20004 0 2103
* 6 0
+ 20016 0
= 20017 1
mul0 193
law 20019
add0 20012
law 20021
subst 20018 20012 0 20020 20022
mp 20014 20015 20023
intro 20024
mp 20006 20011 20025
intro 20026
mp 20009 20010 20027
intro 20028
mp 20000 20001 20029
+ 642 5
= 20031 369
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
imp 4786 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
mp 379 2103 2103
intro 20042
intro 20043
mp 381 2103 20044
intro 20045
dne 20046
+ 6791 5
= 20048 632
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 17504 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
= 6 369
imp 20059 89
= 3710 632
imp 20061 89
all 20062
imp 20063 89
+ 642 168
= 20065 369
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 20064 20070
imp 20071 89
spec 20056 6 2103
imp 18330 89
imp 20074 3780
imp 11324 20075
spec 210 6 2103
spec 20076 369 20077
mp 13884 20078 2103
mp 20060 20079 2103
mp 20064 2103 20080
+ 374 6
= 20082 168
spec 20067 1 2103
+ 639 168
= 20085 1
s 375
s 14724
= 20088 193
refl 20087
law 20090
subst 20089 375 17 2103 20091
addS 374 5
law 20093
subst 20086 20087 168 20092 20094
mp 20083 20084 20095
intro 20096
mp 20069 20081 20097
intro 20098
mp 20072 20073 20099
intro 20100
mp 20058 2103 20101
intro 20102
+ 642 0
= 20104 369
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 6656 20109
imp 20110 89
spec 20056 0 2103
spec 306 112 2103
mp 6656 2103 20113
* 369 193
+ 20115 0
= 20116 168
spec 20106 193 2103
+ 15127 0
= 20119 1
+ 374 369
= 14972 1
+ 64 1
+ 64 168
= 20123 20124
= 1 632
= 1 168
refl 6
law 20128
subst 20127 6 369 2103 20129
refl 369
law 20131
subst 20126 369 6 20130 20132
+ 58 6
refl 20134
law 20135
subst 20125 6 369 20133 20136
subst 20122 20082 168 20095 20137
mulS 369 1
law 20139
add0 20115
law 20141
subst 20120 20115 20121 20140 20142
subst 20120 20121 168 20138 20143
mp 20117 20118 20144
intro 20145
mp 20108 20114 20146
intro 20147
mp 20111 20112 20148
intro 20149
mp 20058 2103 20150
intro 20151
mp 20060 20103 20152
intro 20153
dne 20154
mp 20058 2103 20155
intro 20156
gen 20157
mp 378 20047 20158
intro 20159
dne 20160
intro 20161
mp 381 2103 14863
intro 20163
dne 20164
mp 373 20162 20165
mp 20041 2103 20166
intro 20167
gen 20168
mp 384 2103 20169
intro 20170
dne 20171
intro 20172
gen 20173
mp 19985 20030 20174
gen 20175
mp 387 19973 20176
intro 20177
imp 3785 354
imp 315 20179
all 20180
imp 20181 358
imp 20182 89
imp 20183 89
imp 315 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 366 20189
all 20190
imp 2735 354
imp 315 20192
all 20193
imp 20194 200
imp 20195 89
imp 20196 89
imp 315 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
ind 366
= 59 168
imp 20204 89
all 20205
imp 20206 89
imp 2735 20207
imp 315 20208
all 20209
imp 102 89
imp 20210 20211
imp 20212 89
imp 20213 89
imp 306 20214
imp 20215 89
spec 20200 193 2103
= 302 0
imp 20218 89
all 20219
imp 20220 89
spec 181 0 2103
imp 108 315
imp 311 20223
all 20224
spec 125 51 2103
spec 20225 1 20226
spec 20224 0 20227
mp 315 20228 2103
mp 2735 20229 2103
mp 20221 20222 20230
intro 20231
dne 20232
intro 20233
intro 20234
gen 20235
mp 20210 2103 20236
mp 102 20237 14517
intro 20238
mp 20213 20011 20239
intro 20240
mp 20216 20217 20241
intro 20242
mp 20202 20203 20243
= 8 632
imp 20245 89
all 20246
imp 20247 89
imp 20248 354
imp 315 20249
all 20250
imp 706 89
imp 20251 20252
imp 20253 89
imp 20254 89
imp 315 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
* 5 168
= 302 20261
imp 20262 89
all 20263
imp 20264 89
* 17 369
= 59 20266
imp 20267 89
all 20268
imp 20269 89
imp 3785 20270
imp 315 20271
all 20272
= 113 20261
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 20273 20278
imp 20279 89
imp 20280 89
imp 20265 20281
imp 20282 89
spec 20258 19553 2103
= 302 168
imp 20285 89
all 20286
imp 20287 89
spec 322 1 2103
spec 321 6 20289
mp 315 20290 2103
spec 306 5 2103
mp 20288 20291 20292
mp 20265 2103 20293
imp 20127 89
= 70 112
imp 20296 89
all 20297
imp 20298 89
= 70 148
imp 20300 89
all 20301
imp 20302 89
imp 20299 20303
spec 335 1 2103
spec 334 5 20305
spec 20304 168 20306
imp 434 487
imp 315 20308
spec 20309 1 2103
mp 315 20310 2103
spec 337 17 17622
spec 209 168 15215
mp 3785 20313 2103
mp 20295 20314 2103
mp 373 20312 20315
mp 350 20311 20316
mp 354 20307 20317
mp 20270 2103 20318
intro 20319
= 64 20261
spec 20268 5 2103
= 9386 20266
subst 2804 1 168 2103 2806
* 1 369
= 374 20325
spec 66 168 2103
spec 20326 5 20327
subst 20323 168 1 20324 20328
mp 20321 20322 20329
intro 20330
mp 20270 2103 20331
intro 20332
mp 20295 20320 20333
intro 20334
dne 20335
intro 20336
intro 20337
gen 20338
mp 20273 2103 20339
= 8 20261
imp 20341 89
all 20342
imp 20343 89
spec 13674 1 13675
spec 15366 19553 20345
mp 121 20346 2103
spec 345 1 2103
spec 344 6 20348
mp 20288 20349 20292
mp 20344 20347 20350
mp 20277 20340 20351
intro 20352
mp 20280 20294 20353
intro 20354
mp 20283 20284 20355
intro 20356
intro 20357
mp 121 2103 2103
intro 20359
intro 20360
mp 359 2103 20361
intro 20362
dne 20363
mp 121 20358 20364
intro 20365
mp 357 2103 2103
intro 20367
intro 20368
mp 359 2103 20369
intro 20370
dne 20371
mp 357 20366 20372
intro 20373
mp 360 2103 2103
intro 20375
intro 20376
mp 362 2103 20377
intro 20378
dne 20379
mp 360 20374 20380
intro 20381
mp 362 2103 13845
intro 20383
dne 20384
mp 315 20382 20385
intro 20386
mp 363 20387 2103
mp 20260 2103 20388
intro 20389
gen 20390
mp 365 2103 20391
intro 20392
dne 20393
intro 20394
gen 20395
mp 20191 20244 20396
gen 20397
mp 368 20178 20398
intro 20399
+ 15876 1
= 20401 69
imp 20402 89
all 20403
imp 20404 89
= 25 15876
imp 20406 89
all 20407
imp 20408 89
= 113 16647
imp 20410 89
all 20411
imp 20412 89
+ 16647 1
= 20414 5
imp 20415 89
all 20416
imp 20417 89
imp 20418 121
imp 20413 20419
spec 15367 5231 15368
spec 20420 59 20421
= 5 5231
spec 15218 5231 15219
= 1 15876
refl 5231
law 20426
subst 20425 5231 5 15894 20427
mp 20423 20424 20428
mp 20409 20422 20429
= 20414 148
imp 20431 89
all 20432
imp 20433 89
imp 315 20434
imp 4524 20435
= 147 16658
imp 20437 89
all 20438
imp 20439 89
imp 108 20440
imp 4580 20441
all 20442
= 2404 112
imp 20444 89
all 20445
imp 20446 89
+ 5403 1
= 20448 148
imp 20449 89
all 20450
imp 20451 89
imp 108 20452
imp 20447 20453
all 20454
all 20455
spec 157 5 2103
spec 20456 5 20457
spec 20443 51 20458
spec 20436 1 20459
mp 4963 20460 13878
mp 315 20461 2103
mp 20405 20430 20462
intro 20463
gen 20464
gen 20465
mp 346 20400 20466
intro 20467
+ 18333 1
= 20469 18331
imp 20470 89
all 20471
imp 20472 89
= 8111 18
imp 20474 89
all 20475
imp 20476 89
imp 20477 15364
all 20478
spec 166 5 2103
spec 20479 1 20480
spec 164 51 20481
= 169 18331
imp 20483 89
all 20484
imp 20485 89
= 20469 168
imp 20487 89
all 20488
imp 20489 89
+ 16791 1
= 20491 369
imp 20492 89
all 20493
imp 20494 89
= 20491 5
imp 20496 89
all 20497
imp 20498 89
imp 11324 20499
imp 20495 20500
+ 16031 1
= 20502 17
imp 20503 89
all 20504
imp 20505 89
= 20502 5
imp 20507 89
all 20508
imp 20509 89
imp 108 20510
imp 20506 20511
all 20512
spec 125 18331 2103
spec 20513 6 20514
spec 20501 18359 20515
= 18331 6
imp 18335 20499
spec 110 18331 2103
spec 20518 6 20519
subst 20127 6 2580 18348 20129
subst 18335 2580 6 20521 18332
mp 20517 20520 20522
mp 20490 20516 20523
= 7 18331
imp 20525 89
all 20526
imp 20527 89
= 736 168
imp 20529 89
all 20530
imp 20531 89
imp 186 11324
imp 20532 20533
spec 11329 193 11330
spec 20534 18359 20535
mp 173 20536 2103
= 193 18359
imp 18358 186
spec 110 193 2103
spec 20539 18359 20540
subst 18362 18359 302 18361 18373
subst 18358 302 18359 20542 18375
mp 20538 20541 20543
mp 20528 20537 20544
mp 20486 20524 20545
mp 20473 20482 20546
intro 20547
gen 20548
gen 20549
mp 339 20468 20550
intro 20551
= 9122 419
imp 20553 89
all 20554
imp 20555 89
* 112 64
= 20557 69
spec 20554 64 2103
* 127 5398
= 20560 1
* 324 5
* 16658 17
= 20563 9386
refl 20562
law 20565
subst 20564 324 17 2103 20566
= 1 20563
spec 9107 1 9108
spec 16693 5 20569
subst 20568 20562 20557 20570 20566
subst 20561 20562 69 20567 20571
mp 20558 20559 20572
intro 20573
mp 20556 2103 20574
intro 20575
gen 20576
mp 327 2103 20577
intro 20578
dne 20579
intro 20580
gen 20581
gen 20582
gen 20583
mp 336 20552 20584
intro 20585
+ 17896 1
= 20587 69
imp 20588 89
all 20589
imp 20590 89
= 302 17896
imp 20592 89
all 20593
imp 20594 89
= 20587 5
imp 20596 89
all 20597
imp 20598 89
imp 20599 315
imp 20595 20600
spec 20225 17896 20226
spec 20601 59 20602
= 51 17896
= 51 1
imp 20605 315
spec 110 51 2103
spec 20606 17896 20607
= 1 17896
refl 17896
law 20610
subst 20609 17896 51 17911 20611
mp 20604 20608 20612
mp 20595 20603 20613
= 20587 148
imp 20615 89
all 20616
imp 20617 89
imp 315 20618
imp 564 20619
= 15424 16658
imp 20621 89
all 20622
imp 20623 89
imp 108 20624
imp 430 20625
all 20626
spec 15439 5 15440
spec 20627 51 20628
spec 20620 1 20629
mp 311 20630 2103
mp 315 20631 2103
mp 20591 20614 20632
intro 20633
intro 20634
gen 20635
gen 20636
mp 323 20586 20637
intro 20638
imp 97 306
spec 175 0 2103
spec 20640 1 20641
mp 97 20642 2768
gen 20643
mp 307 20639 20644
intro 20645
= 51 240
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 238 20651
imp 20652 89
= 51 259
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
imp 257 20658
imp 20659 89
= 51 278
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 276 20665
imp 20666 89
imp 20660 20667
imp 251 20668
all 20669
all 20670
imp 20653 89
imp 20671 20672
imp 20673 89
imp 20674 89
imp 20653 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
spec 299 51 2103
s 17896
= 232 20682
imp 20683 89
all 20684
imp 20685 89
* 1 20682
+ 20687 51
= 51 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 20686 20693
imp 20694 89
* 168 51
s 20696
= 7 20697
imp 20698 89
all 20699
imp 20700 89
* 1 20697
+ 20702 5
= 51 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
* 270 51
s 20711
= 269 20712
imp 20713 89
all 20714
imp 20715 89
* 1 20712
+ 20717 267
= 51 20718
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20716 20723
imp 20724 89
imp 20710 20725
imp 251 20726
all 20727
all 20728
imp 20695 89
imp 20729 20730
imp 20731 89
imp 20732 89
imp 20695 20733
imp 20734 89
spec 20678 51 2103
+ 231 0
= 20737 20682
spec 20684 0 2103
= 20737 1
+ 51 51
= 1 20682
= 20682 1
= 1 20741
= 20741 1
+ 51 0
s 20746
= 20747 193
refl 20747
law 20749
subst 20748 20746 51 4794 20750
addS 51 0
law 20752
subst 20745 20747 231 20751 20753
refl 20741
law 20755
subst 20744 20741 231 20754 20756
= 20682 193
refl 20682
law 20759
subst 20758 17896 51 17911 20760
subst 20743 231 20741 20757 20761
subst 20742 20682 20741 20762 20760
+ 20741 0
add0 20741
law 20765
= 20737 12211
refl 20737
law 20768
subst 20767 231 20741 20757 20769
subst 20740 20764 20741 20766 20770
subst 20740 20741 20682 20763 20771
mp 20738 20739 20772
intro 20773
mp 20686 2103 20774
* 0 20682
+ 20776 51
= 51 20777
spec 20690 0 2103
= 1 20777
= 20777 1
+ 0 51
spec 3 51 2103
= 20777 18359
= 20776 1
* 0 20741
spec 49 20741 2103
= 20776 48
refl 20776
law 20789
subst 20788 20682 20741 20762 20790
subst 20785 20786 0 20787 20791
refl 20777
law 20793
subst 20784 20776 0 20792 20794
subst 20781 20782 51 20783 20795
subst 20780 20777 51 20796 20794
mp 20778 20779 20797
intro 20798
mp 20692 20775 20799
intro 20800
mp 20695 2103 20801
mp 20729 2103 13927
mp 20695 20803 20801
intro 20804
mp 20732 20802 20805
intro 20806
mp 20735 20736 20807
intro 20808
mp 20680 20681 20809
intro 20810
mp 301 20646 20811
intro 20812
imp 117 89
= 221 220
* 112 193
= 220 20816
imp 20817 3826
imp 1780 20818
= 20816 221
= 112 5
imp 20820 20821
imp 15364 20822
all 20823
spec 226 5 2103
spec 20824 17 20825
spec 20819 1 20826
imp 20252 434
spec 206 17 2103
spec 20828 5 20829
mp 20814 20830 2103
mp 446 20827 20831
* 112 6
= 1 20833
refl 220
law 20835
subst 20834 220 221 2103 20836
mp 20815 20832 20837
subst 4515 5 17 20838 4772
mp 37 2103 20839
intro 20840
= 20816 220
imp 20842 3824
imp 132 20843
* 127 193
= 20845 221
= 127 5
imp 20846 20847
imp 13671 20848
all 20849
spec 226 17 2103
spec 20850 5 20851
spec 20844 1 20852
mp 117 20853 2103
mp 222 20854 2103
mp 37 2103 20855
intro 20856
mp 20814 20841 20857
intro 20858
dne 20859
intro 20860
gen 20861
gen 20862
gen 20863
mp 230 20813 20864
intro 20865
= 19553 0
= 127 128
= 1 5058
refl 5001
law 20870
subst 20869 5001 112 16798 20871
subst 20868 0 1 2807 20872
subst 5389 113 17 2103 20873
intro 20874
= 20123 0
= 9375 0
imp 20877 191
spec 218 64 2103
spec 20878 1 20879
+ 5398 5
= 20881 1
= 1 20261
mulS 1 5
law 20884
refl 19553
law 20886
subst 20883 19553 20123 20885 20887
subst 20882 19553 0 2103 20888
mp 20876 20880 20889
mp 191 20875 20890
intro 20891
+ 20833 19553
+ 20833 0
= 20893 20894
+ 1 20261
= 20896 12211
= 20261 0
imp 20897 20898
+ 1 20266
= 20900 13
= 20266 5
imp 20901 20902
all 20903
spec 46 19553 2103
spec 20904 0 20905
spec 20899 20833 20906
* 127 168
+ 20908 20261
= 20909 1
* 113 6
* 8110 168
= 20912 1
* 17 6
* 112 168
= 20915 1
+ 20908 0
= 1 20917
add0 20833
law 20919
refl 20894
law 20921
subst 20918 20894 20833 20920 20922
= 1 20908
refl 20833
law 20925
subst 20924 20833 20914 2103 20926
subst 20916 20833 20894 20923 20927
* 1 168
= 20912 20929
refl 20911
law 20931
subst 20930 113 17 2103 20932
subst 20913 20914 20894 20928 20933
+ 8609 112
+ 64 20935
+ 1 20936
= 1 20912
* 13681 2580
+ 5 127
* 20940 18315
= 20941 1
+ 1 64
+ 20943 20935
+ 18587 1
+ 5 9375
= 20945 20946
spec 22 64 15823
spec 20947 20935 20948
* 1 2580
* 112 2580
+ 20950 20951
* 5 18315
* 127 18315
+ 20953 20954
= 20955 1
+ 20943 20951
+ 18587 20954
= 20958 20945
= 20954 1
+ 112 8609
spec 16249 8609 16250
+ 16647 148
* 127 51
+ 20964 146
= 20965 1
+ 112 148
+ 127 146
= 20968 128
refl 20967
law 20970
subst 20969 148 8609 17168 20971
= 20965 18897
spec 53 112 2103
refl 20963
law 20975
subst 20973 16647 112 20974 20976
subst 20966 20967 20961 20972 20977
* 127 302
+ 20964 9122
= 20979 20980
spec 18665 51 18666
spec 20981 5 20982
subst 20960 20963 20961 20978 20983
subst 20960 20961 20935 20962 20984
refl 20957
law 20986
subst 20959 20951 20935 20985 20987
+ 1 20954
= 20955 20989
= 20953 1
+ 52 64
+ 5231 5398
+ 1 5398
= 20993 20994
refl 20992
law 20996
subst 20995 52 1 5234 20997
spec 15936 5 15937
subst 20991 20992 20943 20998 20999
refl 20952
law 21001
subst 20990 20950 20943 21000 21002
subst 20956 20957 20944 20988 21003
* 20940 1
+ 59 9122
= 21005 21006
spec 79 112 15947
spec 21007 2580 21008
subst 20942 20952 20944 21004 21009
subst 20942 20944 20937 20949 21010
* 13681 6
* 20940 168
= 21013 21005
refl 21012
law 21015
subst 21014 6 2580 18348 21016
spec 16249 1 16250
subst 20930 113 13681 21018 20932
subst 20913 21012 20939 21017 21019
subst 20913 20939 20937 21011 21020
subst 20938 20911 20937 21021 20932
+ 20935 20943
+ 8655 127
+ 21024 18587
= 21025 1
+ 64 112
+ 1 21027
+ 8609 21028
+ 5398 127
+ 5 21030
+ 8655 21031
= 21032 1
+ 8609 21027
+ 1 21034
+ 8655 21030
+ 5 21036
= 21037 8
+ 8655 9375
+ 5398 17774
= 21039 21040
spec 18789 64 18790
spec 21041 112 21042
refl 21035
law 21044
subst 21038 21034 20936 21043 21045
spec 18789 1 18790
spec 17776 21027 21047
subst 21033 21035 20937 21046 21048
+ 112 20943
+ 8609 21050
+ 127 18587
+ 8655 21052
= 21053 17774
= 21052 1
+ 112 64
+ 1 21056
+ 127 5398
+ 5 21058
= 21059 8
spec 16249 64 16250
refl 21057
law 21062
subst 21060 21056 21027 21061 21063
spec 16270 64 16271
subst 21055 21057 21028 21064 21065
refl 21051
law 21067
subst 21054 21050 21028 21066 21068
+ 21024 1
+ 8655 128
= 21070 21071
+ 8611 5
+ 21073 1
= 21074 18785
all 21075
spec 23 8609 2103
spec 21076 112 21077
spec 21072 20943 21078
subst 21026 21051 21029 21069 21079
subst 21026 21029 20937 21049 21080
+ 20935 19553
+ 21024 20261
= 21083 21070
= 20261 1
= 20261 59
subst 21086 6 2580 18348 20887
subst 21085 20950 20943 21000 21087
refl 21082
law 21089
subst 21084 19553 20943 21088 21090
= 20909 20896
= 20908 1
= 20908 9122
subst 21094 6 2580 18348 20926
subst 21093 20951 20935 20985 21095
refl 20893
law 21097
subst 21092 20833 20935 21096 21098
subst 20910 21082 21023 21091 21099
subst 20910 21023 20937 21081 21100
subst 20910 20937 20911 21022 21101
subst 20910 20911 20894 20934 21102
mp 20895 20907 21103
mp 20867 20892 21104
mp 3824 2103 21105
intro 21106
gen 21107
mp 116 2103 21108
intro 21109
dne 21110
intro 21111
intro 21112
gen 21113
gen 21114
gen 21115
mp 227 20866 21116
intro 21117
+ 5 193
= 21119 0
= 193 0
imp 21120 21121
imp 217 21122
all 21123
= 12211 0
imp 21125 900
ind 217
mp 21126 21127 12160
= 9 0
nz 8
law 21130
s 18
= 21132 1
+ 17 6
= 1 21134
addS 5 1
law 21136
refl 21119
law 21138
subst 21135 21119 9 21137 21139
subst 21133 21119 0 2103 21140
mp 21129 21131 21141
intro 21142
dne 21143
intro 21144
intro 21145
gen 21146
mp 21124 21128 21147
gen 21148
mp 219 21118 21149
intro 21150
spec 12848 1 12849
mp 108 21152 2103
mp 187 21153 2103
mp 186 12166 21154
mp 204 21155 2103
mp 4958 12162 21156
intro 21157
dne 21158
intro 21159
intro 21160
gen 21161
gen 21162
mp 215 21151 21163
intro 21164
spec 1773 1 2103
= 3931 1
= 1 133
refl 135
law 21169
subst 21168 135 17 2103 21170
subst 3852 17 135 21171 3854
= 3931 128
+ 51 13681
+ 112 193
+ 127 6
= 1 21176
= 21176 1
+ 112 302
+ 127 2580
= 21180 1
+ 51 113
+ 51 8110
= 21183 302
refl 21182
law 21185
subst 21184 113 13681 21018 21186
+ 127 302
+ 51 128
= 21188 21189
spec 16261 51 16262
spec 21190 1 21191
subst 21181 21182 21174 21187 21192
= 21176 128
refl 21175
law 21195
subst 21194 193 302 18375 21196
subst 21178 21179 21174 21193 21197
subst 21177 21175 21174 21198 21196
+ 16602 1
+ 16009 5
= 21201 1
+ 16009 1
= 21203 21189
spec 7677 112 7678
spec 21204 1 21205
subst 21202 21182 21174 21187 21206
= 3931 13
refl 736
law 21209
subst 21208 369 16602 16808 21210
subst 21167 21200 21174 21207 21211
subst 21167 21174 21175 21199 21212
subst 21173 193 5 19107 21213
subst 21167 135 17 21172 21214
mp 1738 21166 21215
intro 21216
mp 1775 2103 21217
intro 21218
gen 21219
mp 196 2820 21220
intro 21221
dne 21222
mp 1741 2103 21223
intro 21224
= 112 113
= 1 5001
refl 4993
law 21228
subst 21227 4993 17 18735 21229
subst 21226 0 1 2807 21230
subst 3828 25 5 2103 21231
mp 37 2103 21232
intro 21233
dne 21234
mp 1741 2103 21235
intro 21236
mp 192 21225 21237
intro 21238
dne 21239
mp 1741 2103 21240
intro 21241
gen 21242
mp 107 2103 21243
intro 21244
dne 21245
intro 21246
intro 21247
gen 21248
gen 21249
mp 211 21165 21250
intro 21251
imp 1324 3719
all 21253
imp 206 21254
all 21255
imp 97 89
imp 21257 2735
all 21258
ind 206
mp 97 2103 2768
intro 21261
dne 21262
intro 21263
gen 21264
mp 21259 21260 21265
spec 175 1 2103
spec 174 17 21267
spec 20828 1 2103
= 633 6
imp 21270 89
all 21271
imp 21272 89
imp 706 21273
spec 175 17 2103
spec 21274 1 21275
mp 121 21276 2103
subst 3833 193 5 19107 21277
mp 1741 2103 21278
intro 21279
mp 358 21269 21280
mp 350 21268 21281
subst 20248 193 5 19107 21282
mp 2623 2103 21283
intro 21284
gen 21285
mp 196 2820 21286
intro 21287
dne 21288
mp 3719 2103 21289
intro 21290
spec 97 6 2103
subst 3785 0 1 2807 21292
mp 3719 2103 21293
intro 21294
mp 192 21291 21295
intro 21296
dne 21297
intro 21298
gen 21299
intro 21300
gen 21301
mp 21256 21266 21302
mp 207 21252 21303
intro 21304
imp 21121 89
= 6 193
imp 21307 89
all 21308
imp 21309 89
imp 21306 21310
imp 198 21311
all 21312
imp 900 89
= 0 193
imp 21315 89
all 21316
imp 21317 89
imp 21314 21318
ind 198
mp 900 2103 2771
intro 21321
dne 21322
intro 21323
mp 21319 21320 21324
= 193 193
spec 21308 1 2103
refl 193
law 21328
mp 21326 21327 21329
intro 21330
intro 21331
intro 21332
gen 21333
mp 21313 21325 21334
mp 199 21305 21335
intro 21336
spec 110 1 2103
spec 109 5 21338
subst 4515 5 1 2103 4772
mp 2804 21339 21340
mp 204 12167 21341
mp 4958 12162 21342
intro 21343
intro 21344
gen 21345
gen 21346
mp 190 21337 21347
intro 21348
nz 1
law 21350
= 21119 4991
+ 1 6
= 21353 12211
= 6 0
imp 21354 21355
+ 1 168
= 21357 13
= 168 5
imp 21358 21359
all 21360
spec 46 193 2103
spec 21361 0 21362
spec 21356 5 21363
= 21134 1
= 1 4993
refl 4991
law 21367
subst 21366 4991 5 5226 21368
subst 18314 5 4991 21369 2103
+ 17 2580
= 21371 1
+ 17 302
= 21373 18324
spec 16104 51 16105
spec 21374 1 21375
subst 21372 7675 18311 18322 21376
= 21134 25
subst 21378 193 302 18375 21139
subst 21365 17262 18311 21377 21379
subst 21365 18311 7 18353 21380
subst 21365 7 4991 21370 21381
mp 21352 21364 21382
mp 21121 21351 21383
mp 89 2103 21384
intro 21385
gen 21386
mp 179 2103 21387
intro 21388
dne 21389
intro 21390
gen 21391
mp 182 21349 21392
intro 21393
spec 20530 1 2103
+ 369 5
= 21396 193
= 1 135
refl 25
law 21399
subst 21398 25 5 2103 21400
subst 4515 5 25 21401 4772
= 21396 1
+ 51 42
s 25
s 135
= 1 21406
= 21406 1
+ 42 51
+ 5 112
+ 21410 51
= 21411 1
+ 1 18315
spec 17263 17 17265
+ 1 18333
+ 5 16791
= 21416 8
refl 21415
law 21418
subst 21417 18333 18315 18730 21419
+ 21410 1
= 21421 16102
spec 22 17 15823
spec 21422 51 21423
subst 21412 21415 21413 21420 21424
subst 21412 21413 21404 21414 21425
s 42
= 1 21411
+ 42 0
s 21429
+ 21410 0
s 21431
= 21432 193
add0 42
law 21434
refl 21430
law 21436
subst 21433 21429 42 21435 21437
addS 42 0
law 21439
subst 21412 21430 21427 21438 21440
refl 21409
law 21442
subst 21428 21409 21427 21441 21443
= 21406 193
spec 13682 1 13683
refl 21405
law 21447
subst 21445 25 42 21446 21448
subst 21408 21427 21409 21444 21449
subst 21408 21409 21404 21426 21450
subst 21407 21405 21404 21451 21448
+ 16602 5
= 21453 1
+ 51 135
= 21455 302
refl 18324
law 21457
subst 21456 25 42 21446 21458
= 21200 21182
spec 7677 17 7678
spec 21460 1 21461
subst 21454 18324 21404 21459 21462
= 21396 13
refl 169
law 21465
subst 21464 168 18315 18745 21466
subst 21403 18323 21404 21463 21467
subst 21403 21404 21405 21452 21468
subst 21397 25 5 21402 21469
mp 170 21395 21470
intro 21471
mp 20532 2103 21472
intro 21473
gen 21474
mp 107 2103 21475
intro 21476
dne 21477
intro 21478
gen 21479
gen 21480
mp 176 21394 21481
intro 21482
spec 130 1 2103
+ 113 5
= 21485 18
= 8111 113
= 8110 112
imp 21487 21488
= 13386 8
= 2231 5
imp 21490 21491
all 21492
spec 40 113 2103
spec 21493 17 21494
spec 21489 5 21495
+ 8110 17
= 21497 1
+ 1 21410
+ 133 5
= 1 21500
= 21500 1
+ 17 127
+ 21503 5
= 21504 1
+ 5 13681
spec 32 112 16120
+ 17 8110
= 21508 25
refl 16102
law 21510
subst 21509 113 13681 21018 21511
+ 21503 1
+ 17 128
= 21513 21514
spec 15782 112 15783
spec 21515 1 21516
subst 21505 16102 21506 21512 21517
subst 21505 21506 21499 21507 21518
= 21500 13
spec 16249 5 16250
refl 159
law 21522
subst 21520 135 21410 21521 21523
subst 21502 21421 21499 21519 21524
subst 21501 159 21499 21525 21523
+ 13681 5
+ 20940 17
= 21528 1
+ 1 135
+ 5 133
= 21531 8
refl 21530
law 21533
subst 21532 135 21410 21521 21534
+ 20940 1
= 21536 16269
spec 22 112 15823
spec 21537 5 21538
subst 21529 21530 21499 21535 21539
= 21497 42
refl 21485
law 21542
subst 21541 113 13681 21018 21543
subst 21498 21527 21499 21540 21544
subst 21498 21499 159 21526 21545
subst 21498 159 18 2103 21546
mp 21486 21496 21547
mp 114 21484 21548
intro 21549
mp 132 2103 21550
intro 21551
gen 21552
mp 162 2103 21553
intro 21554
dne 21555
intro 21556
gen 21557
gen 21558
gen 21559
mp 167 21483 21560
intro 21561
+ 9111 1
= 21563 146
imp 21564 89
all 21565
imp 21566 89
+ 9113 1
= 21568 9111
imp 21569 89
all 21570
imp 21571 89
+ 8609 9122
+ 9111 21573
= 21574 146
spec 21570 21573 2103
+ 8655 64
+ 9113 21577
= 21578 5432
= 1 15680
refl 546
law 21581
subst 21580 546 127 2103 21582
subst 10647 127 546 21583 10786
* 15680 5
+ 8655 21585
+ 9113 21586
* 15680 1
= 21587 21588
= 1 8110
refl 113
law 21591
subst 21590 113 17 2103 21592
subst 3852 17 113 21593 3854
= 21587 1
+ 8609 8611
+ 9151 21596
+ 64 21597
* 546 113
* 15680 8110
= 1 21600
= 21600 1
+ 5 435
* 21603 13681
+ 17 583
* 21605 20940
= 21606 1
+ 64 8609
+ 9151 8611
+ 21608 21609
+ 5398 8655
+ 6481 8628
+ 21611 21612
= 21613 1
+ 8609 21609
+ 64 21615
+ 8655 21612
+ 5398 21617
= 21618 9375
+ 8655 15754
+ 6481 17774
= 21620 21621
spec 18789 9151 18790
spec 21622 8611 21623
refl 21616
law 21625
subst 21619 21615 21597 21624 21626
+ 21611 1
= 21628 21040
spec 10288 8609 10289
spec 21629 21609 21630
subst 21614 21616 21598 21627 21631
* 5 13681
* 435 13681
+ 21633 21634
* 17 20940
* 583 20940
+ 21636 21637
= 21638 1
+ 21608 21634
+ 21611 21637
= 21641 21628
= 21637 1
+ 9159 9111
+ 6489 9113
= 21645 1
+ 9151 9111
+ 6481 9113
= 21648 15754
refl 21647
law 21650
subst 21649 9111 8611 9116 21651
+ 1 9113
= 21645 21653
refl 21644
law 21655
subst 21654 9159 9151 9164 21656
subst 21646 21647 21609 21652 21657
* 583 8
+ 6489 5381
= 21659 21660
spec 9239 1 9240
spec 21661 112 21662
subst 21643 21644 21609 21658 21663
refl 21640
law 21665
subst 21642 21634 21609 21664 21666
+ 1 21637
= 21638 21668
= 21636 1
+ 59 8609
+ 69 8655
= 21672 18609
refl 21671
law 21674
subst 21673 59 64 9389 21675
spec 72 112 9809
subst 21670 21671 21608 21676 21677
refl 21635
law 21679
subst 21669 21633 21608 21678 21680
subst 21639 21640 21610 21667 21681
* 21605 1
+ 70 5381
= 21683 21684
spec 9423 435 9424
spec 21685 13681 21686
subst 21607 21635 21610 21682 21687
subst 21607 21610 21598 21632 21688
* 21603 113
* 21605 8110
= 21691 21683
refl 21690
law 21693
subst 21692 113 13681 21018 21694
* 1 8110
= 21600 21696
spec 7778 5 7779
refl 21599
law 21699
subst 21697 546 21603 21698 21700
subst 21602 21690 21604 21695 21701
subst 21602 21604 21598 21689 21702
subst 21601 21599 21598 21703 21700
+ 9151 8609
+ 64 21705
+ 8611 21706
+ 6481 8655
+ 5398 21708
+ 8628 21709
= 21710 1
+ 8611 21705
+ 64 21712
+ 8628 21708
+ 5398 21714
= 21715 9375
= 21714 1
+ 8611 8609
+ 9151 21718
+ 8628 8655
+ 6481 21720
= 21721 15754
+ 8628 1
+ 1 8628
= 21723 21724
spec 15 8611 2103
spec 21725 8609 21726
refl 21719
law 21728
subst 21722 21718 21596 21727 21729
+ 8628 15754
+ 6481 21723
= 21731 21732
+ 8649 8
+ 8649 1
+ 5 21735
= 21734 21736
all 21737
spec 34 8611 2103
spec 21738 9151 21739
spec 21733 8609 21740
subst 21717 21719 21597 21730 21741
refl 21713
law 21743
subst 21716 21712 21597 21742 21744
+ 8628 9375
+ 5398 21723
= 21746 21747
spec 21738 64 21739
spec 21748 21705 21749
subst 21711 21713 21598 21745 21750
* 546 1
+ 8609 21752
+ 8611 21753
+ 8628 21586
= 21755 21723
= 21586 1
+ 64 9151
+ 8609 21758
+ 5398 6481
+ 8655 21760
= 21761 1
+ 8609 9151
+ 64 21763
+ 8655 6481
+ 5398 21765
= 21766 9375
spec 18610 9151 18611
refl 21764
law 21769
subst 21767 21763 21705 21768 21770
spec 21041 9151 21042
subst 21762 21764 21706 21771 21772
= 21586 17774
= 21585 1
* 21603 1
* 21605 5
= 21777 1
+ 59 9159
+ 69 6489
= 21780 1
+ 64 9159
+ 5398 6489
= 21783 9375
refl 21782
law 21785
subst 21784 9159 9151 9164 21786
= 21780 9823
refl 21779
law 21789
subst 21788 59 64 9389 21790
subst 21781 21782 21758 21787 21791
spec 21685 1 21686
subst 21778 21779 21758 21792 21793
= 21585 64
refl 21752
law 21796
subst 21795 546 21603 21698 21797
subst 21775 21776 21758 21794 21798
refl 21753
law 21800
subst 21774 21752 21758 21799 21801
subst 21757 21759 21706 21773 21802
refl 21754
law 21804
subst 21756 21753 21706 21803 21805
+ 1 21586
= 21587 21807
+ 9111 21753
refl 21809
law 21810
subst 21808 9111 8611 9116 21811
subst 21595 21754 21707 21806 21812
subst 21595 21707 21598 21751 21813
subst 21595 21598 21599 21704 21814
subst 21589 113 17 21594 21815
subst 21579 546 127 21584 21816
mp 21575 21576 21817
intro 21818
mp 21572 2103 21819
intro 21820
gen 21821
mp 116 2103 21822
intro 21823
dne 21824
mp 21567 2103 21825
intro 21826
gen 21827
mp 131 2103 21828
intro 21829
dne 21830
intro 21831
intro 21832
gen 21833
gen 21834
gen 21835
gen 21836
mp 158 21562 21837
intro 21838
+ 1043 1
= 21840 133
imp 21841 89
all 21842
imp 21843 89
+ 3312 1
= 21845 1043
imp 21846 89
all 21847
imp 21848 89
+ 1043 8
= 21850 133
spec 21847 8 2103
+ 3312 18
= 21853 13681
+ 15680 1
= 21853 21855
= 21853 1
+ 112 435
+ 5 21858
+ 1 21859
+ 546 113
+ 15680 8110
= 1 21862
= 21862 1
+ 21603 13681
+ 21605 20940
= 21866 1
+ 1 21858
+ 5 21868
spec 32 21858 16120
+ 435 13681
+ 5 21871
+ 583 20940
+ 17 21873
= 21874 25
= 21873 1
+ 1 1043
+ 5 3312
= 21878 8
spec 7778 112 7779
refl 21877
law 21881
subst 21879 1043 21858 21880 21882
+ 583 8
+ 5 1114
= 21884 21885
spec 7640 1 7641
spec 21886 112 21887
subst 21876 21877 21868 21883 21888
refl 21872
law 21890
subst 21875 21871 21868 21889 21891
+ 21605 1
+ 17 1114
= 21893 21894
spec 15782 435 15783
spec 21895 13681 21896
subst 21867 21872 21869 21892 21897
subst 21867 21869 21860 21870 21898
+ 21603 113
+ 21605 8110
= 21901 21893
refl 21900
law 21903
subst 21902 113 13681 21018 21904
+ 1 8110
= 21862 21906
refl 21861
law 21908
subst 21907 546 21603 21698 21909
subst 21864 21900 21865 21905 21910
subst 21864 21865 21860 21899 21911
subst 21863 21861 21860 21912 21909
+ 21858 13
+ 127 583
+ 21915 15832
= 21916 1
+ 1 21603
+ 112 21918
+ 5 21605
+ 127 21920
= 21921 1
+ 112 21603
+ 1 21923
+ 127 21605
+ 5 21925
= 21926 8
+ 127 25
= 21928 21514
spec 16261 5 16262
spec 21929 435 21930
refl 21924
law 21932
subst 21927 21923 21859 21931 21933
spec 16270 21603 16271
subst 21922 21924 21860 21934 21935
+ 435 13
+ 112 21937
+ 583 15832
+ 127 21939
= 21940 128
= 21939 1
+ 1 546
+ 5 15680
= 21944 8
refl 21943
law 21946
subst 21945 546 21603 21698 21947
spec 21886 5 21887
subst 21942 21943 21918 21948 21949
refl 21938
law 21951
subst 21941 21937 21918 21950 21952
+ 21915 1
+ 127 1114
= 21954 21955
+ 546 1
= 21957 16258
all 21958
spec 23 112 2103
spec 21959 435 21960
spec 21956 13 21961
subst 21917 21938 21919 21953 21962
subst 21917 21919 21860 21936 21963
+ 21858 8
+ 21915 18
= 21966 21954
refl 21965
law 21968
subst 21967 8 13 16062 21969
+ 1 18
= 21853 21971
refl 21850
law 21973
subst 21972 1043 21858 21880 21974
subst 21857 21965 21914 21970 21975
subst 21857 21914 21860 21964 21976
subst 21857 21860 21861 21913 21977
subst 21856 113 17 21594 21978
subst 21854 546 127 21584 21979
mp 21851 21852 21980
intro 21981
mp 21849 2103 21982
intro 21983
gen 21984
mp 116 2103 21985
intro 21986
dne 21987
mp 21844 2103 21988
intro 21989
gen 21990
mp 131 2103 21991
intro 21992
dne 21993
intro 21994
intro 21995
gen 21996
gen 21997
gen 21998
gen 21999
mp 145 21839 22000
intro 22001
= 8112 17
spec 20445 8 2103
+ 435 18
= 22005 1
= 22005 13
= 1 2231
subst 22008 8110 112 2103 13505
subst 3195 112 8110 22009 3197
+ 1 20940
+ 2231 5
= 1 22012
= 22012 1
+ 13678 5
= 22015 1
+ 5 10762
spec 32 127 16120
+ 17 546
= 22019 25
spec 10268 1 10269
refl 16269
law 22022
subst 22020 128 10762 22021 22023
+ 13678 1
+ 17 2404
= 22025 22026
spec 15782 127 15783
spec 22027 1 22028
subst 22016 16269 22017 22024 22029
subst 22016 22017 22011 22018 22030
= 22012 13
spec 10268 5 10269
refl 8111
law 22034
subst 22032 8110 20940 22033 22035
subst 22014 21536 22011 22031 22036
subst 22013 8111 22011 22037 22035
+ 127 13
+ 435 15832
= 22040 1
+ 5 2231
= 22042 8
refl 21906
law 22044
subst 22043 8110 20940 22033 22045
all 21886
spec 34 127 2103
spec 22047 1 22048
spec 16260 5 22049
subst 22041 21906 22011 22046 22050
= 22005 2404
refl 8112
law 22053
subst 22052 8 13 16062 22054
subst 22006 22039 22011 22051 22055
subst 22006 22011 8111 22038 22056
subst 22007 8110 112 22010 22057
subst 22006 113 17 21594 22058
mp 22003 22004 22059
intro 22060
mp 20447 2103 22061
intro 22062
gen 22063
mp 116 2103 22064
intro 22065
dne 22066
mp 15364 2103 22067
intro 22068
gen 22069
mp 116 2103 22070
intro 22071
dne 22072
intro 22073
intro 22074
gen 22075
gen 22076
gen 22077
mp 126 22002 22078
intro 22079
spec 106 0 2103
= 4993 1
subst 22082 5 1 2103 5226
mp 12219 22081 22083
intro 22084
intro 22085
gen 22086
gen 22087
mp 111 22080 22088
intro 22089
= 18359 193
spec 100 51 2103
= 1 6
subst 22093 193 302 18375 21329
subst 18363 302 193 22094 18361
mp 22091 22092 22095
intro 22096
gen 22097
mp 103 22090 22098
intro 22099
spec 95 1 2103
spec 3 1 2103
mp 3 22101 22102
intro 22103
gen 22104
mp 98 22100 22105
intro 22106
= 12211 1
spec 90 0 2103
mp 22108 22109 12225
intro 22110
gen 22111
mp 93 22107 22112
intro 22113
* 69 193
* 17 221
= 22115 22116
imp 84 22117
all 22118
* 1 0
* 5 22120
= 1010 22121
ind 84
* 69 0
= 22124 1
* 5 0
* 17 0
= 22127 70
= 1 22126
mul0 1
law 22130
refl 22120
law 22132
subst 22129 22120 0 22131 22133
refl 22126
law 22135
subst 22128 0 22120 22134 22136
= 1 22127
mul0 5
law 22139
subst 22138 22126 0 22140 22136
subst 2762 22126 22121 22137 22141
mul0 59
law 22143
subst 22125 0 22121 22142 22144
mp 22122 22123 22145
* 419 6
= 22147 1
+ 82 69
* 419 5
+ 22150 419
= 22151 1
+ 83 69
+ 19030 419
= 22154 1
+ 59 5
* 17 22156
+ 69 17
* 112 22158
= 22159 324
= 1 20914
mulS 5 1
law 22162
refl 221
law 22164
subst 22161 221 22156 22163 22165
refl 22157
law 22167
subst 22160 22156 221 22166 22168
= 1 22159
+ 69 1
* 112 22171
+ 19030 324
= 22172 22173
spec 16661 59 16662
spec 22174 5 22175
subst 22170 22157 22153 22176 22168
subst 22155 22157 22116 22169 22177
= 22151 18120
refl 22149
law 22180
subst 22179 82 83 2103 22181
subst 22152 22153 22116 22178 22182
mulS 69 1
law 22184
subst 22148 22149 22116 22183 22185
intro 22186
gen 22187
mp 22119 22146 22188
gen 22189
gen 22190
mp 87 22114 22191
intro 22192
* 2057 5
= 22194 1
* 1 18
* 5 2057
= 22197 1
+ 9386 64
+ 8609 5398
= 22200 1
+ 70 64
+ 148 5398
+ 148 1
= 22203 22204
spec 66 1 2103
spec 65 5 22206
refl 22202
law 22208
subst 22205 64 59 22207 22209
= 22200 20994
spec 65 17 22206
refl 22199
law 22213
subst 22211 9386 70 22212 22214
subst 22201 22202 77 22210 22215
* 5 113
+ 8609 59
= 22217 22218
spec 73 17 15922
spec 22219 5 22220
subst 22198 22199 77 22216 22221
* 2057 1
* 1 2057
= 22223 22224
spec 66 18 2103
spec 22225 1 22226
subst 22195 22196 77 22222 22227
gen 22228
gen 22229
gen 22230
mp 81 22193 22231
intro 22232
* 17 21119
+ 69 220
= 22234 22235
imp 72 22236
all 22237
* 5 12211
+ 59 22126
= 22239 22240
ind 72
* 17 4991
= 22243 1
= 69 1
+ 59 0
+ 69 0
= 22247 22171
refl 22246
law 22249
subst 22248 0 22126 22141 22250
= 1 22247
add0 59
law 22253
subst 22252 22246 59 22254 22250
subst 22245 22246 22240 22251 22255
= 22243 70
refl 22239
law 22258
subst 22257 12211 1 12225 22259
subst 22244 59 22240 22256 22260
mp 22241 22242 22261
* 112 21134
= 22263 1
* 17 9
* 112 21132
= 22266 1
+ 68 17
* 112 18
+ 22269 112
= 22270 1
+ 71 17
+ 419 148
+ 22273 112
= 22274 1
+ 70 17
+ 69 22276
+ 148 112
+ 419 22278
+ 419 1
= 22279 22280
mulS 17 1
law 22282
subst 20834 220 22276 22283 20836
refl 22277
law 22285
subst 22281 22276 220 22284 22286
+ 22273 1
+ 419 22204
= 22288 22289
+ 10462 5
+ 22291 1
+ 10462 8
= 22292 22293
all 22294
spec 23 69 2103
spec 22295 70 22296
spec 22290 17 22297
subst 22275 22277 22235 22287 22298
= 22270 13681
refl 22268
law 22301
subst 22300 68 71 2103 22302
subst 22271 22272 22235 22299 22303
mulS 17 8
law 22305
subst 22267 22268 22235 22304 22306
= 22263 324
refl 22234
law 22309
subst 22308 21119 9 21137 22310
subst 22264 22265 22235 22307 22311
intro 22312
gen 22313
mp 22238 22262 22314
gen 22315
gen 22316
mp 75 22233 22317
intro 22318
= 221 19889
imp 65 22320
all 22321
= 22120 48
ind 65
= 22126 1
* 0 5
= 1 22326
spec 49 1 2103
refl 48
law 22329
subst 22327 48 0 22328 22330
subst 22325 0 48 22331 22131
mp 22323 22324 22332
= 20914 1
= 22158 1
+ 64 5
= 1 12864
spec 62 1 2103
spec 61 5 22338
refl 19889
law 22340
subst 22337 19889 22336 22339 22341
= 22158 42
refl 22156
law 22344
subst 22343 59 64 2103 22345
subst 22335 22336 19889 22342 22346
subst 22334 22156 19889 22347 22163
intro 22348
gen 22349
mp 22322 22333 22350
gen 22351
mp 67 22319 22352
intro 22353
* 6 193
+ 221 193
= 22355 22356
imp 61 22357
all 22358
+ 22120 0
= 20012 22360
ind 61
= 20016 1
+ 22126 0
= 1 22364
add0 22120
law 22366
refl 22360
law 22368
subst 22365 22360 22120 22367 22369
subst 2762 22120 22360 22370 22134
subst 22363 0 22360 22371 20020
mp 22361 22362 22372
* 168 6
= 22374 1
+ 267 168
= 22376 1
+ 60 6
+ 69 5
+ 22379 168
= 22380 1
+ 60 5
s 22382
+ 22379 17
s 22384
= 22385 1
+ 22156 1
s 22387
+ 22158 5
s 22389
= 22390 1
+ 22156 193
+ 22158 6
= 22393 21353
refl 22392
law 22395
subst 22394 22156 221 22166 22396
= 1 22393
addS 22156 1
law 22399
subst 22398 22392 22388 22400 22396
subst 22391 22392 22356 22397 22401
= 22385 193
+ 22379 1
+ 22171 5
= 22404 22405
+ 516 1
+ 22280 5
= 22407 22408
all 22409
spec 29 59 2103
spec 22410 1 22411
spec 22406 5 22412
refl 22383
law 22414
subst 22403 22382 22387 22413 22415
subst 22386 22388 22356 22402 22416
addS 60 5
law 22418
subst 22381 22383 22356 22417 22419
= 22376 21357
subst 22421 58 60 2103 20136
subst 22377 22378 22356 22420 22422
mulS 6 1
law 22424
subst 22375 20134 22356 22423 22425
intro 22426
gen 22427
mp 22359 22373 22428
gen 22429
mp 63 22354 22430
intro 22431
* 51 193
= 22433 193
imp 56 22434
all 22435
* 51 0
= 22437 0
ind 56
mul0 51
law 22440
mp 22438 22439 22441
* 51 6
= 22443 1
+ 55 51
+ 233 51
= 22446 1
+ 55 0
s 22448
+ 233 0
s 22450
= 22451 1
s 55
= 234 193
refl 22453
law 22455
subst 22454 55 1 2103 22456
= 22451 193
add0 55
law 22459
refl 22449
law 22461
subst 22458 22448 55 22460 22462
subst 22452 22453 193 22457 22463
addS 55 0
law 22465
subst 22447 22449 193 22464 22466
mulS 51 1
law 22468
subst 22444 22445 193 22467 22469
intro 22470
gen 22471
mp 22436 22442 22472
mp 57 22432 22473
intro 22474
= 5231 1
+ 22120 1
+ 22126 5
= 22478 1
= 22478 13
refl 22477
law 22481
subst 22480 22120 0 22131 22482
subst 22479 2 1 22102 22483
mulS 1 0
law 22485
subst 22476 22477 1 22484 22486
gen 22487
mp 54 22475 22488
intro 22489
* 0 193
= 22491 0
imp 49 22492
all 22493
* 0 0
= 22495 0
ind 49
mul0 0
law 22498
mp 22496 22497 22499
* 0 6
= 22501 1
+ 48 0
+ 22326 0
= 22504 1
add0 48
law 22506
subst 22505 48 0 2103 22507
mulS 0 1
law 22509
subst 22502 22503 0 22508 22510
intro 22511
gen 22512
mp 22494 22500 22513
mp 50 22490 22514
intro 22515
= 113 25
imp 22517 3824
= 128 8
imp 22519 20847
all 22520
spec 40 17 2103
spec 22521 5 22522
spec 22518 1 22523
= 135 1
= 21410 1
spec 14 5 18360
subst 22526 13 8 22527 2103
subst 22525 42 8 22528 21446
mp 36 22524 22529
intro 22530
gen 22531
gen 22532
gen 22533
mp 47 22516 22534
intro 22535
+ 17 193
= 22537 21119
imp 22538 37
imp 38 22539
all 22540
= 4991 12211
imp 22542 104
ind 38
subst 22082 12211 1 12225 2103
subst 4625 4991 1 22545 21369
intro 22546
mp 22543 22544 22547
= 21405 9
inj 25 8
law 22550
+ 112 6
= 22552 1
subst 22553 21119 9 21137 2103
= 1 22552
addS 17 1
law 22556
refl 22537
law 22558
subst 22555 22537 21405 22557 22559
subst 21408 22537 9 22554 22560
mp 22549 22551 22561
mp 36 2103 22562
intro 22563
intro 22564
gen 22565
mp 22541 22548 22566
gen 22567
gen 22568
mp 41 22536 22569
intro 22570
+ 112 18
= 22572 1
+ 2057 5
= 22574 1
+ 15832 1
+ 17 112
+ 22577 1
= 22578 16521
spec 15782 17 15783
spec 22579 1 22580
= 22574 13
spec 13682 5 13683
refl 19
law 22584
subst 22582 18 15832 22583 22585
subst 22575 22576 31 22581 22586
= 1 22574
= 2518 16520
spec 8114 5 8115
spec 22589 1 22590
subst 22588 19 20 22591 22585
subst 22573 19 31 22587 22592
gen 22593
gen 22594
gen 22595
mp 35 22571 22596
intro 22597
+ 17 13
+ 135 17
= 1 22600
spec 8114 1 8115
spec 15781 5 22602
refl 26
law 22604
subst 22601 26 22599 22603 22605
= 22572 113
refl 20
law 22608
subst 22607 8 13 16062 22609
subst 22573 22599 26 22606 22610
subst 22575 20 26 22611 22591
gen 22612
gen 22613
gen 22614
mp 30 22598 22615
intro 22616
+ 18 193
+ 17 21119
= 22618 22619
imp 21 22620
all 22621
+ 8 0
+ 5 12211
= 22623 22624
ind 21
+ 18 0
= 22627 1
= 18 25
= 1 4991
refl 12211
law 22631
subst 22630 12211 1 12225 22632
subst 22629 1 12211 22633 4798
add0 8
law 22635
subst 22628 8 22624 22634 22636
mp 22625 22626 22637
+ 2057 6
= 22639 1
s 19
s 22574
= 22642 1
s 20
s 22572
= 22645 1
+ 17 9
+ 112 21132
= 22648 113
refl 22647
law 22650
subst 22649 9 21119 21140 22651
= 1 22648
addS 17 8
law 22654
subst 22653 22647 22644 22655 22651
subst 22646 22647 22619 22652 22656
= 22642 193
refl 22641
law 22659
subst 22658 19 20 2103 22660
subst 22643 22644 22619 22657 22661
addS 18 1
law 22663
subst 22640 22641 22619 22662 22664
intro 22665
gen 22666
mp 22622 22638 22667
gen 22668
gen 22669
mp 24 22617 22670
intro 22671
= 21119 18306
imp 14 22673
all 22674
= 12211 2
ind 14
= 1 11757
refl 2
law 22679
subst 22678 2 1 22102 22680
subst 12219 1 2 22681 12225
mp 22676 22677 22682
s 13
= 1 18309
spec 11 1 2103
spec 10 5 22686
subst 22685 18306 22684 22687 18377
= 21132 193
refl 9
law 22690
subst 22689 8 13 2103 22691
subst 21133 22684 18306 22688 22692
subst 21365 9 18306 22693 21137
intro 22694
gen 22695
mp 22675 22683 22696
gen 22697
mp 16 22672 22698
intro 22699
+ 6 193
s 21119
= 22701 22702
imp 10 22703
all 22704
+ 193 0
= 22706 18364
ind 10
+ 6 0
= 22709 1
subst 21307 1 12211 22633 21329
add0 193
law 22712
subst 22710 193 18364 22711 22713
mp 22707 22708 22714
+ 168 6
= 22716 1
s 7
s 18312
= 22719 1
s 9
s 21132
= 22722 193
refl 22721
law 22724
subst 22723 9 21119 21140 22725
= 22719 193
refl 22718
law 22728
subst 22727 7 9 2103 22729
subst 22720 22721 22702 22726 22730
addS 6 1
law 22732
subst 22717 22718 22702 22731 22733
intro 22734
gen 22735
mp 22705 22715 22736
gen 22737
mp 12 22700 22738
intro 22739
+ 0 193
= 22741 193
imp 3 22742
all 22743
+ 0 0
= 22745 0
ind 3
mp 22746 22747 4894
+ 0 6
= 22749 1
s 2
s 11757
= 22752 193
refl 22751
law 22754
subst 22753 2 1 2103 22755
addS 0 1
law 22757
subst 22750 22751 193 22756 22758
intro 22759
gen 22760
mp 22744 22748 22761
mp 4 22740 22762"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n6 : Nat, ((((n0 + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n6 : Nat, (((n0 + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) ∧ (n2 = (n3 * n4))))))))) :=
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
