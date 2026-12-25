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
= 13 238
imp 288 9
imp 274 289
imp 290 9
imp 291 9
imp 102 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
= 5 3
imp 300 301
imp 287 302
all 303
all 304
all 305
all 306"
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
imp 2223 89
all 2431
imp 2432 89
imp 2433 2338
+ 2222 1
= 2435 51
imp 2436 89
all 2437
imp 2438 89
imp 2439 191
imp 2440 89
imp 2434 2441
imp 2442 89
= 7 583
imp 2444 89
all 2445
imp 2446 89
imp 2447 1471
= 1114 5
imp 2449 89
all 2450
imp 2451 89
= 1119 127
imp 1194 1554
imp 2454 89
imp 2455 89
imp 1268 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2452 2473
imp 2474 89
imp 2448 2475
imp 2476 89
imp 2477 89
imp 2443 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
= 302 2362
imp 2486 89
all 2487
imp 2488 89
+ 590 17
= 302 2490
imp 2489 2491
+ 2362 1
= 2493 51
imp 2494 89
all 2495
imp 2496 89
imp 2497 191
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 2092
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
spec 2101 127 2429
spec 2509 112 2510
= 112 17
= 127 1
= 1 112
+ 794 761
= 302 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 2218
+ 2515 1
= 2521 51
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
imp 2526 89
imp 2520 2527
imp 2528 89
= 7 761
imp 2530 89
all 2531
imp 2532 89
imp 2533 1471
+ 761 1
= 2535 5
imp 2536 89
all 2537
imp 2538 89
+ 1045 112
= 2540 127
v n16
= 169 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 286
all 2547
all 2548
s 1158
* 2550 5
s 2551
= 633 2552
imp 2553 89
all 2554
imp 2555 89
* 1 2552
+ 2557 127
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
imp 2565 89
imp 2549 2566
imp 2567 89
imp 2568 89
imp 247 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 1554
imp 2578 89
imp 2579 89
imp 1268 2580
imp 2581 89
imp 2582 89
imp 2541 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2539 2597
imp 2598 89
imp 2534 2599
imp 2600 89
imp 2601 89
imp 2529 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 2301
imp 2608 89
imp 2609 89
imp 1830 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
+ 904 794
= 302 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 2516
+ 2619 1
= 2625 51
imp 2626 89
all 2627
imp 2628 89
imp 2629 191
imp 2630 89
imp 2624 2631
imp 2632 89
= 7 794
imp 2634 89
all 2635
imp 2636 89
imp 2637 1471
+ 794 1
= 2639 5
imp 2640 89
all 2641
imp 2642 89
+ 1166 112
= 2644 127
v n17
= 169 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 286
all 2651
all 2652
s 1121
* 2654 5
s 2655
= 633 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2653 2670
imp 2671 89
imp 2672 89
imp 247 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 1554
imp 2682 89
imp 2683 89
imp 1268 2684
imp 2685 89
imp 2686 89
imp 2645 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2643 2701
imp 2702 89
imp 2638 2703
imp 2704 89
imp 2705 89
imp 2633 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 435 59
imp 2712 89
imp 2711 2713
imp 2714 89
imp 2715 89
imp 1548 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 112 70
imp 2299 2725
imp 940 2726
imp 2724 2727
+ 1045 904
= 302 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 2620
+ 2729 1
= 2735 51
imp 2736 89
all 2737
imp 2738 89
imp 2739 191
imp 2740 89
imp 2734 2741
imp 2742 89
= 7 904
imp 2744 89
all 2745
imp 2746 89
imp 2747 1471
+ 904 1
= 2749 5
imp 2750 89
all 2751
imp 2752 89
+ 1129 112
= 2754 127
v n18
= 169 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 286
all 2761
all 2762
s 2542
* 2764 5
s 2765
= 633 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 127
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2779 89
imp 2763 2780
imp 2781 89
imp 2782 89
imp 247 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 1554
imp 2792 89
imp 2793 89
imp 1268 2794
imp 2795 89
imp 2796 89
imp 2755 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2753 2811
imp 2812 89
imp 2748 2813
imp 2814 89
imp 2815 89
imp 2743 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
= 583 59
imp 2822 89
imp 2821 2823
imp 2824 89
imp 2825 89
imp 2387 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2607 2300
imp 1830 2835
imp 2834 2836
all 2837
+ 1166 1045
= 302 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 2730
+ 2839 1
= 2845 51
imp 2846 89
all 2847
imp 2848 89
imp 2849 191
imp 2850 89
imp 2844 2851
imp 2852 89
= 7 1045
imp 2854 89
all 2855
imp 2856 89
imp 2857 1471
+ 1045 1
= 2859 5
imp 2860 89
all 2861
imp 2862 89
+ 1158 112
= 2864 127
v n19
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 286
all 2871
all 2872
s 2646
* 2874 5
s 2875
= 633 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 127
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 247 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 1554
imp 2902 89
imp 2903 89
imp 1268 2904
imp 2905 89
imp 2906 89
imp 2865 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2863 2921
imp 2922 89
imp 2858 2923
imp 2924 89
imp 2925 89
imp 2853 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 2301
imp 2932 89
imp 2933 89
imp 1194 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2711 2418
imp 1548 2943
imp 2942 2944
all 2945
all 2946
+ 1129 590
= 302 2948
imp 2949 89
all 2950
imp 2951 89
+ 1166 583
= 302 2953
imp 2952 2954
+ 2948 1
= 2956 51
imp 2957 89
all 2958
imp 2959 89
imp 2960 191
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 2294
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 2301
imp 2970 89
imp 2971 89
imp 1104 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
+ 1045 435
= 302 2981
imp 2982 89
all 2983
imp 2984 89
+ 904 127
= 302 2986
imp 2985 2987
+ 2981 1
= 2989 51
imp 2990 89
all 2991
imp 2992 89
imp 2993 191
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 2412
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 2418
imp 2336 3003
imp 2980 3004
all 3005
all 3006
all 3007
spec 2425 435 2429
spec 3008 127 3009
spec 2947 17 3010
spec 2838 5 3011
spec 2728 1 3012
mp 2618 3013 2429
mp 975 3014 2429
mp 2483 3015 2429
refl 17
law 3017
subst 2514 17 59 3016 3018
imp 2607 2713
imp 3020 89
imp 3021 89
imp 1830 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 2711 2823
imp 3031 89
imp 3032 89
imp 1548 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
= 127 70
imp 2299 3042
imp 940 3043
imp 3041 3044
= 590 59
imp 3046 89
imp 2821 3047
imp 3048 89
imp 3049 89
imp 2387 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 2607 2712
imp 1830 3059
imp 3058 3060
all 3061
spec 2947 112 3010
spec 3062 5 3063
spec 3045 1 3064
mp 3030 3065 2429
mp 975 3066 2429
mp 2483 3067 2429
subst 2513 59 17 3019 3068
mp 2512 2429 3069
intro 3070
gen 3071
mp 2485 2511 3072
intro 3073
dne 3074
mp 37 2429 3075
intro 3076
gen 3077
mp 2428 2430 3078
intro 3079
dne 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
intro 3087
= 112 69
= 127 419
= 435 1
* 127 112
= 64 3092
= 1 17
+ 844 1
= 3095 915
imp 3096 89
all 3097
imp 3098 89
+ 920 583
= 17 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 3107 89
imp 911 3108
imp 3109 89
imp 3110 89
imp 247 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 736 1055
imp 3120 89
all 3121
imp 3122 89
+ 1060 112
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3123 3129
imp 3130 89
imp 3131 89
imp 1052 3132
imp 3133 89
imp 3134 89
imp 247 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
= 17 1
imp 3143 3144
imp 1080 3145
= 736 1523
imp 3147 89
all 3148
imp 3149 89
+ 1528 112
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 1520 3159
imp 3160 89
imp 3161 89
imp 247 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 104
imp 1548 3171
all 3172
spec 1451 435 2429
spec 3173 5 3174
spec 3146 112 3175
mp 1104 3176 2429
mp 3119 3177 2429
refl 5
law 3179
subst 3094 5 112 3178 3180
* 127 1
= 3182 3092
= 1 5
= 112 0
imp 2237 3185
* 59 590
= 3187 17
imp 3188 89
imp 1009 3189
imp 3190 89
imp 3191 89
imp 2269 3192
imp 3193 89
imp 3194 89
imp 1268 3195
imp 3196 89
imp 3197 89
imp 2245 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 2243 3212
imp 3213 89
imp 3186 3214
imp 3215 89
imp 3216 89
imp 2233 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2533 2138
imp 2577 2146
imp 3224 89
imp 3225 89
imp 1268 3226
imp 3227 89
imp 3228 89
imp 2541 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2539 3243
imp 3244 89
imp 3223 3245
imp 3246 89
imp 3247 89
imp 2529 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 2607 104
imp 3253 3254
imp 2637 2138
imp 2681 2146
imp 3257 89
imp 3258 89
imp 1268 3259
imp 3260 89
imp 3261 89
imp 2645 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 2643 3276
imp 3277 89
imp 3256 3278
imp 3279 89
imp 3280 89
imp 2633 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2711 104
imp 3286 3287
all 3288
+ 1045 127
= 302 3290
imp 3291 89
all 3292
imp 3293 89
= 302 2244
imp 3294 3295
+ 3290 1
= 3297 51
imp 3298 89
all 3299
imp 3300 89
imp 3301 191
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 2171
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3305 2205
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 104
imp 3310 3316
all 3317
all 3318
spec 2215 583 2429
spec 3319 435 3320
spec 3289 1 3321
spec 3255 17 3322
mp 2299 3323 2429
mp 3222 3324 2429
refl 1
law 3326
subst 3184 1 17 3325 3327
refl 419
law 3329
subst 3183 17 1 3328 3330
subst 3093 112 5 3181 3331
subst 3091 59 419 3332 2429
intro 3333
mp 2300 2429 2429
intro 3335
intro 3336
mp 2302 2429 3337
intro 3338
dne 3339
mp 2300 3334 3340
intro 3341
mp 2299 2429 2429
intro 3343
intro 3344
mp 2302 2429 3345
intro 3346
dne 3347
mp 2299 3342 3348
intro 3349
mp 2303 2429 2429
intro 3351
intro 3352
mp 2305 2429 3353
intro 3354
dne 3355
mp 2303 3350 3356
intro 3357
mp 1104 2429 2429
intro 3359
intro 3360
mp 2305 2429 3361
intro 3362
dne 3363
mp 1104 3358 3364
intro 3365
mp 2306 3366 2429
mp 3090 2429 3367
intro 3368
gen 3369
mp 2308 2429 3370
intro 3371
dne 3372
mp 3089 2429 3373
intro 3374
gen 3375
mp 2311 2429 3376
intro 3377
dne 3378
intro 3379
intro 3380
intro 3381
gen 3382
gen 3383
gen 3384
gen 3385
gen 3386
mp 2426 3088 3387
intro 3388
imp 582 3185
= 2357 17
imp 3391 89
all 3392
imp 3393 89
= 2362 435
imp 2387 3192
imp 3396 89
imp 3397 89
imp 940 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3394 3415
imp 3416 89
imp 3390 3417
imp 3418 89
imp 582 191
imp 2387 1628
imp 3421 89
imp 3422 89
imp 940 3423
imp 3424 89
imp 3425 89
imp 3395 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3394 3440
imp 3441 89
imp 3420 3442
imp 3443 89
= 112 1
imp 3444 3445
imp 3419 3446
= 736 583
imp 3448 89
all 3449
imp 3450 89
imp 3451 1471
= 1114 112
imp 3453 89
all 3454
imp 3455 89
= 1119 583
imp 1080 2456
imp 3458 89
imp 3459 89
imp 3457 3460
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
imp 3456 3474
imp 3475 89
imp 3452 3476
imp 3477 89
imp 3451 191
imp 1194 1628
imp 3480 89
imp 3481 89
imp 1080 3482
imp 3483 89
imp 3484 89
imp 3457 3485
imp 3486 89
imp 3487 89
all 3488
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
imp 3456 3499
imp 3500 89
imp 3479 3501
imp 3502 89
imp 3503 104
imp 3478 3504
all 3505
spec 1884 1 2429
spec 1883 112 3507
spec 3506 17 3508
spec 3447 5 3509
mp 2170 3510 2429
imp 2355 2138
imp 2387 2146
imp 3513 89
imp 3514 89
imp 1268 3515
imp 3516 89
imp 3517 89
imp 2363 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 2361 3532
imp 3533 89
imp 3512 3534
imp 3535 89
imp 3536 89
imp 2351 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 2447 3185
imp 1194 3192
imp 3544 89
imp 3545 89
imp 1268 3546
imp 3547 89
imp 3548 89
imp 2453 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 2452 3563
imp 3564 89
imp 3543 3565
imp 3566 89
imp 3567 89
imp 2443 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 2351 3536
imp 3573 3574
imp 2237 2138
imp 2269 2146
imp 3577 89
imp 3578 89
imp 1268 3579
imp 3580 89
imp 3581 89
imp 2245 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 2243 3596
imp 3597 89
imp 3576 3598
imp 3599 89
imp 3600 89
imp 2233 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 2443 2477
imp 3606 3607
all 3608
+ 794 127
= 302 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 2486
+ 3610 1
= 3616 51
imp 3617 89
all 3618
imp 3619 89
imp 3620 191
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3624 2171
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 2501 2091
imp 3629 3630
all 3631
all 3632
spec 2181 127 2429
spec 3633 112 3634
spec 3609 5 3635
spec 3575 1 3636
mp 3542 3637 2429
mp 2133 3638 2429
mp 2204 3511 3639
intro 3640
mp 2170 2429 2429
intro 3642
intro 3643
mp 2172 2429 3644
intro 3645
dne 3646
mp 2170 3641 3647
intro 3648
mp 2133 2429 2429
intro 3650
intro 3651
mp 2172 2429 3652
intro 3653
dne 3654
mp 2133 3649 3655
intro 3656
mp 2173 3657 2429
mp 37 2429 3658
intro 3659
gen 3660
mp 2175 2429 3661
intro 3662
dne 3663
intro 3664
intro 3665
gen 3666
gen 3667
gen 3668
gen 3669
mp 2216 3389 3670
intro 3671
= 169 127
imp 3673 89
all 3674
imp 3675 89
imp 3676 2138
= 128 17
imp 3678 89
all 3679
imp 3680 89
= 1477 435
imp 940 2149
imp 3683 89
imp 3684 89
imp 3682 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3681 3699
imp 3700 89
imp 3677 3701
imp 3702 89
imp 2355 3185
imp 1268 3398
imp 3705 89
imp 3706 89
imp 2363 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 2361 3721
imp 3722 89
imp 3704 3723
imp 3724 89
+ 51 5
= 3726 902
imp 2123 3727
imp 2129 1471
imp 3729 89
imp 3728 3730
imp 3731 89
= 3726 1696
imp 2341 3733
imp 2347 1471
imp 3735 89
imp 3734 3736
imp 3737 89
imp 2351 104
imp 3738 3739
= 3726 2337
imp 2433 3741
imp 2439 1471
imp 3743 89
imp 3742 3744
imp 3745 89
imp 2443 104
imp 3746 3747
all 3748
= 113 2217
imp 3750 89
all 3751
imp 3752 89
= 18 2222
imp 3753 3754
= 2225 112
imp 3756 89
all 3757
imp 3758 89
imp 3759 1471
imp 3760 89
imp 3755 3761
imp 3762 89
= 25 2222
imp 3753 3764
imp 3759 191
imp 3766 89
imp 3765 3767
imp 3768 89
imp 3769 104
imp 3763 3770
all 3771
all 3772
spec 2118 902 2429
spec 3773 51 3774
spec 3749 1 3775
spec 3740 5 3776
mp 2133 3777 2429
mp 3732 3778 2429
subst 3725 1 5 3779 2429
intro 3780
mp 2170 3781 3647
intro 3782
mp 2133 3783 3655
intro 3784
mp 2173 3785 2429
mp 3703 2429 3786
intro 3787
gen 3788
mp 2175 2429 3789
intro 3790
dne 3791
intro 3792
intro 3793
gen 3794
gen 3795
gen 3796
gen 3797
mp 2182 3672 3798
intro 3799
imp 132 89
= 18 25
+ 1 112
= 3803 13
= 112 5
imp 3804 3805
all 3806
spec 46 5 2429
spec 3807 1 3808
spec 44 17 3809
= 2057 1
= 1 135
mp 2109 2429 2429
intro 3813
intro 3814
mp 2112 2429 3815
intro 3816
dne 3817
imp 2361 89
= 8 435
imp 3820 89
all 3821
imp 3822 89
imp 3819 3823
spec 206 112 2429
spec 3824 17 3825
mp 3801 3826 2429
mp 1780 3818 3827
refl 25
law 3829
subst 3812 25 112 3828 3830
mp 2104 2429 2429
intro 3832
intro 3833
mp 2107 2429 3834
intro 3835
dne 3836
mp 1780 3837 3827
subst 3811 112 25 3831 3838
mp 3802 3810 3839
mp 104 2429 3840
intro 3841
mp 2110 2429 2429
intro 3843
intro 3844
mp 2112 2429 3845
intro 3846
dne 3847
mp 132 3848 2429
subst 3184 1 0 3849 3327
mp 2105 2429 2429
intro 3851
intro 3852
mp 2107 2429 3853
intro 3854
dne 3855
mp 132 3856 2429
subst 3144 0 1 3850 3857
mp 104 2429 3858
intro 3859
mp 3801 3842 3860
intro 3861
dne 3862
intro 3863
intro 3864
gen 3865
gen 3866
gen 3867
gen 3868
mp 2119 3800 3869
intro 3870
imp 2058 89
all 3872
imp 3873 89
= 302 18
imp 3874 3875
+ 2057 1
= 3877 51
imp 3878 89
all 3879
imp 3880 89
imp 3881 191
imp 3882 89
imp 3876 3883
imp 3884 89
imp 3885 89
all 3886
= 25 902
imp 3888 89
all 3889
imp 3890 89
= 8 2057
imp 3891 3892
= 2060 17
imp 3894 89
all 3895
imp 3896 89
imp 3897 191
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
spec 898 8 2429
spec 3904 51 3905
imp 2210 89
all 3907
imp 3908 89
imp 811 191
= 1781 435
imp 940 1858
imp 3912 89
imp 3913 89
imp 3911 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 117 3928
imp 3929 89
imp 3910 3930
imp 3931 89
imp 3932 89
all 3933
spec 2051 1 2429
spec 2050 5 3935
imp 2417 89
all 3937
imp 3938 89
spec 3937 1 2429
= 3726 2057
imp 2056 3941
imp 2064 1471
imp 3943 89
imp 3942 3944
imp 3945 89
imp 3946 3933
imp 3947 89
spec 2208 5 2429
mp 3946 2429 2429
mp 3932 3950 2429
intro 3951
mp 3948 3949 3952
intro 3953
mp 2210 3940 3954
intro 3955
mp 3939 2429 3956
intro 3957
gen 3958
mp 3934 3936 3959
intro 3960
dne 3961
mp 3909 2429 3962
intro 3963
gen 3964
mp 3887 3906 3965
intro 3966
dne 3967
gen 3968
gen 3969
mp 2102 3871 3970
intro 3971
s 369
+ 3973 1
= 3974 17
imp 3975 89
all 3976
imp 3977 89
imp 3978 191
= 25 369
imp 3980 89
all 3981
imp 3982 89
= 1043 844
= 912 1933
imp 3985 89
all 3986
imp 3987 89
+ 1938 435
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 89
imp 1930 3997
imp 3998 89
imp 3999 89
imp 247 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 1745
imp 4009 89
imp 4010 89
imp 3984 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3983 4025
imp 4026 89
imp 3979 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
all 4032
imp 2051 4033
all 4034
imp 311 191
= 25 0
imp 4037 89
all 4038
imp 4039 89
= 1043 0
= 912 234
imp 4042 89
all 4043
imp 4044 89
+ 239 435
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 289 4054
imp 4055 89
imp 4056 89
imp 247 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 1745
imp 4066 89
imp 4067 89
imp 4041 4068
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
imp 4040 4082
imp 4083 89
imp 4036 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
all 4089
ind 2051
imp 315 900
imp 216 89
all 4093
imp 4094 89
= 902 0
imp 4065 1018
imp 4097 89
imp 4098 89
imp 4096 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4095 4113
imp 4114 89
imp 4092 4115
imp 4116 89
spec 4087 0 2429
imp 315 4117
spec 1041 0 2429
spec 4119 1 4120
= 0 1
imp 4122 89
imp 4123 315
imp 97 4124
spec 210 0 2429
spec 4125 1 4126
spec 97 1 2429
mp 97 4127 4128
refl 0
law 4130
subst 191 0 1 2429 4131
mp 191 2429 4132
intro 4133
mp 4123 4129 4134
mp 315 4121 4135
mp 4117 4118 4136
intro 4137
mp 4089 2429 4138
intro 4139
imp 315 1241
imp 4065 1890
imp 4142 89
imp 4143 89
imp 4096 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4095 4158
imp 4159 89
imp 4141 4160
imp 4161 89
spec 4087 51 2429
subst 3184 1 0 2429 3327
spec 1322 0 2429
subst 4162 0 1 4164 4165
mp 4162 4163 4166
intro 4167
mp 4089 2429 4168
intro 4169
mp 192 4140 4170
intro 4171
dne 4172
gen 4173
mp 4090 4091 4174
spec 198 1 2429
mp 192 4176 2429
= 1983 112
imp 4178 89
all 4179
imp 4180 89
imp 4181 191
= 113 632
imp 4183 89
all 4184
imp 4185 89
= 1781 948
imp 2017 1858
imp 4188 89
imp 4189 89
imp 4187 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4186 4204
imp 4205 89
imp 4182 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 633 17
imp 4212 89
all 4213
imp 4214 89
imp 4215 191
= 25 127
imp 4217 89
all 4218
imp 4219 89
= 1043 590
imp 1806 1745
imp 4222 89
imp 4223 89
imp 4221 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4220 4238
imp 4239 89
imp 4216 4240
imp 4241 89
imp 4242 89
all 4243
= 912 17
imp 4245 89
all 4246
imp 4247 89
imp 4248 191
= 25 435
imp 4250 89
all 4251
imp 4252 89
= 1043 761
imp 1513 1745
imp 4255 89
imp 4256 89
imp 4254 4257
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
imp 4253 4271
imp 4272 89
imp 4249 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
spec 4278 1 2429
= 1654 127
imp 4280 89
all 4281
imp 4282 89
imp 4283 191
= 128 634
imp 4285 89
all 4286
imp 4287 89
= 1477 913
imp 1548 1628
imp 4290 89
imp 4291 89
imp 1695 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4288 4309
imp 4310 89
imp 4284 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 912 369
imp 4317 89
all 4318
imp 4319 89
imp 4320 191
= 736 435
imp 4322 89
all 4323
imp 4324 89
= 1922 761
imp 1513 1961
imp 4327 89
imp 4328 89
imp 4326 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4325 4343
imp 4344 89
imp 4321 4345
imp 4346 89
imp 4347 89
all 4348
= 3095 17
imp 4350 89
all 4351
imp 4352 89
imp 4353 191
= 25 583
imp 4355 89
all 4356
imp 4357 89
= 1043 794
= 912 1169
imp 4360 89
all 4361
imp 4362 89
+ 1174 435
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 89
imp 1165 4372
imp 4373 89
imp 4374 89
imp 247 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 1745
imp 4384 89
imp 4385 89
imp 4359 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4358 4400
imp 4401 89
imp 4354 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
spec 4407 6 2429
s 844
+ 4409 1
= 4410 435
imp 4411 89
all 4412
imp 4413 89
imp 4414 191
= 2357 844
imp 4416 89
all 4417
imp 4418 89
= 2362 1053
= 169 2550
imp 4421 89
all 4422
imp 4423 89
imp 4424 286
all 4425
all 4426
s 1167
* 4428 5
s 4429
= 912 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 435
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 89
imp 4427 4444
imp 4445 89
imp 4446 89
imp 247 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 3423
imp 4456 89
imp 4457 89
imp 4420 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4419 4472
imp 4473 89
imp 4415 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4283 216
imp 1548 1702
imp 4481 89
imp 4482 89
imp 1695 4483
imp 4484 89
imp 4485 89
imp 4289 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4288 4500
imp 4501 89
imp 4480 4502
imp 4503 89
spec 4477 8 2429
= 4410 5
imp 4506 89
all 4507
imp 4508 89
= 18 0
imp 4509 4510
= 8 844
imp 4512 89
all 4513
imp 4514 89
= 902 1053
* 59 2337
= 4517 17
imp 4518 89
imp 1009 4519
imp 4520 89
imp 4521 89
imp 975 4522
imp 4523 89
imp 4524 89
imp 4455 4525
imp 4526 89
imp 4527 89
imp 4516 4528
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
imp 4515 4542
imp 4543 89
imp 4511 4544
imp 4545 89
= 1 127
refl 112
law 4548
subst 4547 112 168 2429 4549
= 912 112
imp 4551 89
all 4552
imp 4553 89
imp 4554 1471
= 113 435
imp 4556 89
all 4557
imp 4558 89
= 1781 761
imp 1513 1833
imp 4561 89
imp 4562 89
imp 4560 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4559 4577
imp 4578 89
imp 4555 4579
imp 4580 89
= 3095 127
imp 4582 89
all 4583
imp 4584 89
imp 4585 2138
= 128 583
imp 4587 89
all 4588
imp 4589 89
= 1477 794
imp 4383 2149
imp 4592 89
imp 4593 89
imp 4591 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4590 4608
imp 4609 89
imp 4586 4610
imp 4611 89
= 3095 632
imp 4613 89
all 4614
imp 4615 89
imp 4616 191
= 633 583
imp 4618 89
all 4619
imp 4620 89
= 1588 794
imp 4383 1631
imp 4623 89
imp 4624 89
imp 4622 4625
imp 4626 89
imp 4627 89
all 4628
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
imp 4621 4639
imp 4640 89
imp 4617 4641
imp 4642 89
= 4410 632
imp 4644 89
all 4645
imp 4646 89
imp 4647 4037
= 633 844
imp 4649 89
all 4650
imp 4651 89
= 1588 1053
+ 583 127
* 59 4654
= 4655 17
imp 4656 89
imp 1009 4657
imp 4658 89
imp 4659 89
imp 1624 4660
imp 4661 89
imp 4662 89
imp 4455 4663
imp 4664 89
imp 4665 89
imp 4653 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4652 4680
imp 4681 89
imp 4648 4682
imp 4683 89
imp 4643 4684
imp 4612 4685
= 1107 435
imp 4687 89
all 4688
imp 4689 89
imp 4690 1471
= 2357 590
imp 4692 89
all 4693
imp 4694 89
= 2362 904
imp 1157 2390
imp 4697 89
imp 4698 89
imp 4696 4699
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
imp 4710 89
all 4711
imp 4712 89
imp 4695 4713
imp 4714 89
imp 4691 4715
imp 4716 89
= 1107 634
imp 4718 89
all 4719
imp 4720 89
imp 4721 191
= 912 590
imp 4723 89
all 4724
imp 4725 89
+ 913 112
= 4727 904
= 633 1670
imp 4729 89
all 4730
imp 4731 89
+ 1675 127
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 1667 4741
imp 4742 89
imp 4743 89
imp 247 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 1628
imp 4753 89
imp 4754 89
imp 1157 4755
imp 4756 89
imp 4757 89
imp 4728 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4726 4772
imp 4773 89
imp 4722 4774
imp 4775 89
s 948
+ 4777 1
= 4778 634
imp 4779 89
all 4780
imp 4781 89
imp 4782 216
= 912 948
imp 4784 89
all 4785
imp 4786 89
= 4727 1521
= 169 2654
imp 4789 89
all 4790
imp 4791 89
imp 4792 286
all 4793
all 4794
s 1130
* 4796 5
s 4797
= 912 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 435
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4795 4812
imp 4813 89
imp 4814 89
imp 247 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4752 1702
imp 4824 89
imp 4825 89
imp 4823 4826
imp 4827 89
imp 4828 89
imp 4788 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4787 4843
imp 4844 89
imp 4783 4845
imp 4846 89
imp 4776 4847
imp 4717 4848
all 4849
+ 913 1
= 4851 112
imp 4852 89
all 4853
imp 4854 89
imp 4855 1471
= 113 761
imp 4857 89
all 4858
imp 4859 89
= 1781 1045
= 912 2552
imp 4862 89
all 4863
imp 4864 89
+ 2557 435
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
imp 4873 89
imp 2549 4874
imp 4875 89
imp 4876 89
imp 247 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 1833
imp 4886 89
imp 4887 89
imp 4861 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4860 4902
imp 4903 89
imp 4856 4904
imp 4905 89
= 4851 369
imp 4907 89
all 4908
imp 4909 89
imp 4910 191
= 736 761
imp 4912 89
all 4913
imp 4914 89
= 1922 1045
imp 4885 1961
imp 4917 89
imp 4918 89
imp 4916 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4915 4933
imp 4934 89
imp 4911 4935
imp 4936 89
s 913
+ 4938 1
= 4939 369
imp 4940 89
all 4941
imp 4942 89
imp 4943 216
= 736 913
imp 4945 89
all 4946
imp 4947 89
= 1922 1486
= 169 2764
imp 4950 89
all 4951
imp 4952 89
imp 4953 286
all 4954
all 4955
s 2550
* 4957 5
s 4958
= 912 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 435
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4956 4973
imp 4974 89
imp 4975 89
imp 247 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 2020
imp 4985 89
imp 4986 89
imp 4949 4987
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
imp 4998 89
all 4999
imp 5000 89
imp 4948 5001
imp 5002 89
imp 4944 5003
imp 5004 89
imp 4937 5005
imp 4906 5006
all 5007
all 5008
spec 2046 127 2429
spec 5009 17 5010
spec 4850 5 5011
spec 4686 1 5012
mp 4581 5013 2429
mp 4347 5014 2429
subst 4546 168 112 4550 5015
mp 4504 4505 5016
intro 5017
mp 4479 2429 5018
intro 5019
gen 5020
mp 4349 4408 5021
intro 5022
dne 5023
mp 4316 2429 5024
intro 5025
gen 5026
mp 4244 4279 5027
intro 5028
dne 5029
mp 4211 2429 5030
intro 5031
gen 5032
mp 196 4177 5033
intro 5034
dne 5035
mp 4032 2429 5036
intro 5037
+ 270 1
= 5039 5
imp 5040 89
all 5041
imp 5042 89
imp 5043 1241
= 8 168
imp 5045 89
all 5046
imp 5047 89
= 902 634
= 169 1521
imp 5050 89
all 5051
imp 5052 89
imp 5053 286
all 5054
all 5055
* 4938 5
s 5057
= 912 5058
imp 5059 89
all 5060
imp 5061 89
* 1 5058
+ 5063 435
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5062 5069
imp 5070 89
imp 5071 89
imp 5056 5072
imp 5073 89
imp 5074 89
imp 247 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 1890
imp 5084 89
imp 5085 89
imp 5049 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5048 5100
imp 5101 89
imp 5044 5102
imp 5103 89
spec 4030 51 2429
= 3974 5
imp 5106 89
all 5107
imp 5108 89
imp 5109 1241
= 8 369
imp 5111 89
all 5112
imp 5113 89
= 902 844
imp 4008 1890
imp 5116 89
imp 5117 89
imp 5115 5118
imp 5119 89
imp 5120 89
all 5121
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
imp 5114 5132
imp 5133 89
imp 5110 5134
imp 5135 89
spec 1322 6 2429
subst 5136 0 1 4164 5137
mp 5104 5105 5138
intro 5139
mp 4032 2429 5140
intro 5141
mp 192 5038 5142
intro 5143
dne 5144
gen 5145
intro 5146
gen 5147
mp 4035 4175 5148
mp 2052 3972 5149
intro 5150
imp 1775 89
imp 2512 89
= 17 112
imp 5154 89
imp 3445 89
= 633 5
imp 5157 89
all 5158
imp 5159 89
imp 5156 5160
imp 706 5161
spec 210 17 2429
spec 5162 112 5163
= 912 5
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5169 3823
spec 1326 112 2429
spec 5170 17 5171
mp 5152 5172 2429
mp 1780 5164 5173
subst 2514 17 112 2429 3018
mp 2512 2429 5175
intro 5176
mp 5155 5174 5177
imp 1658 4510
imp 1624 4522
imp 5180 89
imp 5181 89
imp 1695 5182
imp 5183 89
imp 5184 89
imp 1660 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 638 5199
imp 5200 89
imp 5179 5201
imp 5202 89
imp 1582 1471
imp 1624 1554
imp 5205 89
imp 5206 89
imp 1513 5207
imp 5208 89
imp 5209 89
imp 1589 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 1587 5224
imp 5225 89
imp 5204 5226
imp 5227 89
imp 1470 2138
imp 1513 2149
imp 5230 89
imp 5231 89
imp 1478 5232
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
imp 1476 5246
imp 5247 89
imp 5229 5248
imp 5249 89
+ 632 5
= 5251 435
= 3095 435
imp 5253 89
all 5254
imp 5255 89
imp 5256 3185
= 2357 583
imp 5258 89
all 5259
imp 5260 89
= 2362 794
imp 4383 3398
imp 5263 89
imp 5264 89
imp 5262 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5261 5279
imp 5280 89
imp 5257 5281
imp 5282 89
= 3095 634
imp 5284 89
all 5285
imp 5286 89
imp 5287 191
= 912 583
imp 5289 89
all 5290
imp 5291 89
= 4727 794
imp 4383 4755
imp 5294 89
imp 5295 89
imp 5293 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5292 5310
imp 5311 89
imp 5288 5312
imp 5313 89
= 4410 634
imp 5315 89
all 5316
imp 5317 89
= 113 0
imp 5318 5319
= 912 844
imp 5321 89
all 5322
imp 5323 89
= 4727 1053
+ 590 127
* 59 5326
= 5327 17
imp 5328 89
imp 1009 5329
imp 5330 89
imp 5331 89
imp 4752 5332
imp 5333 89
imp 5334 89
imp 4455 5335
imp 5336 89
imp 5337 89
imp 5325 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5324 5352
imp 5353 89
imp 5320 5354
imp 5355 89
imp 5314 5356
imp 5283 5357
imp 5252 5358
+ 634 17
= 5360 583
imp 1111 1471
imp 1157 2456
imp 5363 89
imp 5364 89
imp 1120 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 1118 5379
imp 5380 89
imp 5362 5381
imp 5382 89
= 1107 844
imp 5384 89
all 5385
imp 5386 89
imp 5387 191
= 3095 590
imp 5389 89
all 5390
imp 5391 89
+ 1053 112
= 5393 904
= 633 4430
imp 5395 89
all 5396
imp 5397 89
+ 4435 127
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5406 89
imp 4427 5407
imp 5408 89
imp 5409 89
imp 247 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 1628
imp 5419 89
imp 5420 89
imp 1157 5421
imp 5422 89
imp 5423 89
imp 5394 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5392 5438
imp 5439 89
imp 5388 5440
imp 5441 89
= 4778 844
imp 5443 89
all 5444
imp 5445 89
imp 5446 216
= 3095 948
imp 5448 89
all 5449
imp 5450 89
= 5393 1521
imp 5418 1702
imp 5453 89
imp 5454 89
imp 4823 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5451 5472
imp 5473 89
imp 5447 5474
imp 5475 89
imp 5442 5476
imp 5383 5477
imp 5361 5478
all 5479
+ 844 17
= 5481 590
= 4851 590
imp 5483 89
all 5484
imp 5485 89
imp 5486 1471
= 2239 761
imp 5488 89
all 5489
imp 5490 89
= 2244 1045
imp 4885 2272
imp 5493 89
imp 5494 89
imp 5492 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5491 5509
imp 5510 89
imp 5487 5511
imp 5512 89
= 4851 948
imp 5514 89
all 5515
imp 5516 89
imp 5517 191
= 1107 761
imp 5519 89
all 5520
imp 5521 89
+ 1521 112
= 5523 1045
= 633 4798
imp 5525 89
all 5526
imp 5527 89
+ 4803 127
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 5536 89
imp 4795 5537
imp 5538 89
imp 5539 89
imp 247 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 1628
imp 5549 89
imp 5550 89
imp 4885 5551
imp 5552 89
imp 5553 89
imp 5524 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5522 5568
imp 5569 89
imp 5518 5570
imp 5571 89
= 4939 948
imp 5573 89
all 5574
imp 5575 89
imp 5576 216
= 1107 913
imp 5578 89
all 5579
imp 5580 89
= 5523 1486
imp 5548 1702
imp 5583 89
imp 5584 89
imp 4984 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5581 5602
imp 5603 89
imp 5577 5604
imp 5605 89
imp 5572 5606
imp 5513 5607
imp 5482 5608
all 5609
all 5610
= 1465 761
+ 1053 1
= 5613 127
imp 5614 89
all 5615
imp 5616 89
imp 5617 1471
= 128 794
imp 5619 89
all 5620
imp 5621 89
= 1477 1166
= 912 2656
imp 5624 89
all 5625
imp 5626 89
+ 2661 435
= 17 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5627 5633
imp 5634 89
imp 5635 89
imp 2653 5636
imp 5637 89
imp 5638 89
imp 247 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 1557
imp 5648 89
imp 5649 89
imp 5623 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5622 5664
imp 5665 89
imp 5618 5666
imp 5667 89
= 5613 632
imp 5669 89
all 5670
imp 5671 89
imp 5672 191
= 633 794
imp 5674 89
all 5675
imp 5676 89
= 1588 1166
imp 5647 1631
imp 5679 89
imp 5680 89
imp 5678 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5677 5695
imp 5696 89
imp 5673 5697
imp 5698 89
+ 1931 1
= 5700 632
imp 5701 89
all 5702
imp 5703 89
imp 5704 216
= 633 1053
imp 5706 89
all 5707
imp 5708 89
= 1588 1167
= 169 2874
imp 5711 89
all 5712
imp 5713 89
imp 5714 286
all 5715
all 5716
s 2654
* 5718 5
s 5719
= 912 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 435
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5717 5734
imp 5735 89
imp 5736 89
imp 247 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 1705
imp 5746 89
imp 5747 89
imp 5710 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5709 5762
imp 5763 89
imp 5705 5764
imp 5765 89
imp 5699 5766
imp 5668 5767
imp 5612 5768
all 5769
all 5770
all 5771
spec 1733 127 2429
spec 5772 112 5773
spec 5611 1 5774
spec 5480 17 5775
spec 5359 5 5776
mp 1918 5777 2429
mp 5250 5778 2429
mp 5228 5779 2429
mp 5203 2429 5780
intro 5781
gen 5782
mp 1920 5178 5783
intro 5784
dne 5785
mp 2041 2429 5786
intro 5787
imp 1658 191
imp 1695 1631
imp 5790 89
imp 5791 89
imp 1660 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 638 5806
imp 5807 89
imp 5789 5808
imp 5809 89
= 1 18
= 13 51
= 736 112
imp 5813 89
all 5814
imp 5815 89
imp 5816 1241
= 113 112
imp 5818 89
all 5819
imp 5820 89
= 1781 583
imp 1830 1298
imp 5823 89
imp 5824 89
imp 1080 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5821 5842
imp 5843 89
imp 5817 5844
imp 5845 89
imp 5816 1471
imp 1080 1833
imp 5848 89
imp 5849 89
imp 5822 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5821 5864
imp 5865 89
imp 5847 5866
imp 5867 89
= 633 127
imp 5869 89
all 5870
imp 5871 89
imp 5872 2138
= 128 127
imp 5874 89
all 5875
imp 5876 89
= 1477 590
imp 1806 2149
imp 5879 89
imp 5880 89
imp 5878 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5877 5895
imp 5896 89
imp 5873 5897
imp 5898 89
imp 5872 191
imp 1806 4292
imp 5901 89
imp 5902 89
imp 5878 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5877 5917
imp 5918 89
imp 5900 5919
imp 5920 89
imp 5921 3144
imp 5899 5922
= 912 435
imp 5924 89
all 5925
imp 5926 89
imp 5927 1471
= 2357 435
imp 5929 89
all 5930
imp 5931 89
= 2362 761
imp 1513 2390
imp 5934 89
imp 5935 89
imp 5933 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5932 5950
imp 5951 89
imp 5928 5952
imp 5953 89
imp 5927 191
imp 1513 3423
imp 5956 89
imp 5957 89
imp 5933 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5932 5972
imp 5973 89
imp 5955 5974
imp 5975 89
imp 5976 104
imp 5954 5977
all 5978
= 3095 112
imp 5980 89
all 5981
imp 5982 89
imp 5983 1471
= 113 583
imp 5985 89
all 5986
imp 5987 89
= 1781 794
imp 4383 1833
imp 5990 89
imp 5991 89
imp 5989 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 5988 6006
imp 6007 89
imp 5984 6008
imp 6009 89
imp 5983 191
imp 4383 1858
imp 6012 89
imp 6013 89
imp 5989 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 5988 6028
imp 6029 89
imp 6011 6030
imp 6031 89
imp 6032 104
imp 6010 6033
all 6034
all 6035
spec 1884 17 2429
spec 6036 17 6037
spec 5979 5 6038
spec 5923 51 6039
subst 2170 112 17 2429 2429
mp 5868 6040 6041
spec 1911 17 2429
mp 5846 6042 6043
subst 3094 5 51 6044 3180
= 302 51
imp 1652 191
imp 1582 6047
imp 4404 191
imp 4353 6049
all 6050
spec 1770 112 2429
spec 6051 168 6052
spec 6048 1 6053
= 7 632
imp 6055 89
all 6056
imp 6057 89
subst 4547 112 17 2429 4549
spec 92 168 2429
subst 6058 17 112 6059 6060
mp 1916 6054 6061
mp 1982 6062 2429
subst 3184 1 0 6063 3327
add0 51
law 6065
subst 6046 0 1 6064 6066
subst 5812 51 5 6045 6067
refl 8
law 6069
subst 5811 8 51 6068 6070
imp 6058 1241
= 1588 127
imp 1624 1298
imp 6074 89
imp 6075 89
imp 1268 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 5160 6093
imp 6094 89
imp 6072 6095
imp 6096 89
= 369 193
refl 168
law 6099
subst 6098 17 112 6059 6100
spec 1911 168 2429
subst 6097 168 369 6101 6102
subst 5810 51 8 6071 6103
mp 2041 2429 6104
intro 6105
mp 5153 5788 6106
intro 6107
dne 6108
mp 2041 2429 6109
intro 6110
= 13 0
imp 1470 191
imp 1513 4292
imp 6114 89
imp 6115 89
imp 1478 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 1476 6130
imp 6131 89
imp 6113 6132
imp 6133 89
imp 6134 191
imp 1470 6135
spec 6051 17 6052
spec 6136 5 6137
mp 1775 6138 2429
mp 1854 6139 2429
subst 3094 5 0 6140 3180
= 2 0
= 113 369
imp 6143 89
all 6144
imp 6145 89
imp 706 5168
imp 1470 6147
= 3095 5
imp 6149 89
all 6150
imp 6151 89
imp 108 6152
imp 4353 6153
all 6154
spec 125 369 2429
spec 6155 17 6156
spec 6148 168 6157
mp 1775 6158 2429
spec 102 17 2429
mp 6146 6159 6160
mp 1916 6054 6161
mp 1982 6162 2429
subst 3184 1 0 6163 3327
add0 0
law 6165
subst 6142 0 1 6164 6166
subst 6112 0 5 6141 6167
subst 5811 8 0 6168 6070
= 1654 5
imp 6170 89
all 6171
imp 6172 89
imp 6173 900
= 8 634
imp 6175 89
all 6176
imp 6177 89
= 902 913
imp 1695 1018
imp 6180 89
imp 6181 89
imp 6179 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6178 6196
imp 6197 89
imp 6174 6198
imp 6199 89
imp 6173 6200
spec 1041 369 2429
spec 6201 168 6202
= 1654 6
imp 6204 89
all 6205
imp 6206 89
imp 5168 6207
spec 175 369 2429
spec 6208 17 6209
mp 1775 6210 2429
mp 1987 6203 6211
subst 5810 0 8 6169 6212
mp 2041 2429 6213
intro 6214
mp 5152 6111 6215
intro 6216
dne 6217
intro 6218
intro 6219
gen 6220
gen 6221
gen 6222
gen 6223
mp 2047 5151 6224
intro 6225
spec 888 1 2429
= 169 17
imp 6228 89
all 6229
imp 6230 89
imp 6231 1241
= 25 17
imp 6233 89
all 6234
imp 6235 89
= 1043 435
imp 1104 1298
imp 6238 89
imp 6239 89
imp 940 6240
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
* 52 51
= 6262 1
+ 5 0
= 6264 5
+ 17 0
= 6266 17
= 1293 5
imp 6268 5846
imp 1351 6269
imp 1447 6270
imp 1447 6271
imp 6267 6272
+ 112 0
= 6274 112
= 912 984
imp 6276 89
all 6277
imp 6278 89
+ 989 435
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 89
imp 982 6288
imp 6289 89
imp 6290 89
imp 247 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 5872 1241
imp 1548 1298
imp 6301 89
imp 6302 89
imp 1806 6303
imp 6304 89
imp 6305 89
imp 5878 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 5877 6320
imp 6321 89
imp 6300 6322
imp 6323 89
imp 1294 6324
imp 1351 6325
imp 2336 6326
imp 6299 6327
imp 6275 6328
all 6329
+ 127 0
= 6331 127
imp 5927 1241
imp 2387 1298
imp 6334 89
imp 6335 89
imp 1513 6336
imp 6337 89
imp 6338 89
imp 5933 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 5932 6353
imp 6354 89
imp 6333 6355
imp 6356 89
imp 1294 6357
imp 1351 6358
imp 975 6359
imp 1268 6360
imp 6332 6361
all 6362
all 6363
= 3095 583
imp 6365 89
all 6366
imp 6367 89
imp 6368 1241
= 1114 583
imp 6370 89
all 6371
imp 6372 89
= 1119 794
imp 1194 1298
imp 6375 89
imp 6376 89
imp 4383 6377
imp 6378 89
imp 6379 89
imp 6374 6380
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
imp 6373 6394
imp 6395 89
imp 6369 6396
imp 6397 89
imp 1294 6398
imp 1009 6399
imp 1104 6400
imp 940 6401
imp 6237 6402
all 6403
all 6404
all 6405
= 1107 590
imp 6407 89
all 6408
imp 6409 89
imp 6410 1112
= 2239 590
imp 6412 89
all 6413
imp 6414 89
= 2244 904
imp 2269 1200
imp 6417 89
imp 6418 89
imp 1157 6419
imp 6420 89
imp 6421 89
imp 6416 6422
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
imp 6433 89
all 6434
imp 6435 89
imp 6415 6436
imp 6437 89
imp 6411 6438
imp 6439 89
imp 1106 6440
imp 1009 6441
imp 1830 6442
imp 1080 6443
imp 5822 6444
all 6445
all 6446
all 6447
all 6448
= 4851 583
imp 6450 89
all 6451
imp 6452 89
imp 6453 1112
= 1114 761
imp 6455 89
all 6456
imp 6457 89
= 1119 1045
imp 4885 1203
imp 6460 89
imp 6461 89
imp 6459 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6458 6476
imp 6477 89
imp 6454 6478
imp 6479 89
imp 1106 6480
imp 1009 6481
imp 1104 6482
imp 1806 6483
imp 4221 6484
all 6485
all 6486
all 6487
all 6488
all 6489
spec 1235 5 2429
spec 6490 5 6491
spec 6449 51 6492
spec 6406 0 6493
spec 6364 1 6494
spec 6330 1 6495
spec 6273 51 6496
add0 5
law 6498
mp 6265 6497 6499
mp 843 6500 2429
mp 843 6501 2429
mp 301 6502 2429
* 5 51
* 6504 51
= 6505 1
spec 53 1 2429
= 6505 52
refl 6262
law 6509
subst 6508 52 1 6507 6510
subst 6506 52 1 6507 6511
mp 6263 6503 6512
mp 6261 2429 6513
intro 6514
gen 6515
mp 887 6227 6516
intro 6517
dne 6518
gen 6519
mp 1912 6226 6520
intro 6521
= 736 915
imp 6523 89
all 6524
imp 6525 89
+ 920 112
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6534 89
imp 911 6535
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
imp 6546 89
all 6547
spec 888 127 2429
= 127 112
= 435 127
= 69 193
imp 6552 89
all 6553
= 59 0
imp 6555 89
spec 198 59 2429
= 0 59
imp 315 4123
spec 189 0 2429
spec 6559 59 6560
= 302 148
imp 6562 89
all 6563
imp 6564 89
imp 315 6565
imp 564 6566
spec 322 5 2429
spec 6567 1 6568
imp 3170 315
spec 1736 583 2429
spec 6570 5 6571
mp 1830 6572 2429
mp 311 6569 6573
= 736 950
imp 6575 89
all 6576
imp 6577 89
+ 955 112
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 89
imp 947 6587
imp 6588 89
imp 6589 89
imp 247 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 315
spec 1736 112 2429
spec 6599 1 6600
mp 1009 6601 2429
mp 315 6574 6602
mp 319 6561 6603
= 1 69
refl 59
law 6606
subst 6605 59 0 2429 6607
mp 6558 6604 6608
intro 6609
mp 6556 6557 6610
= 583 435
* 583 193
* 435 193
= 6613 6614
* 590 193
= 6616 6613
= 590 583
imp 6617 6618
* 761 193
= 6620 221
= 761 5
imp 6621 6622
all 6623
spec 229 583 2429
spec 6624 435 6625
spec 6619 1 6626
* 590 1
* 583 1
= 6628 6629
* 590 419
= 6631 1
* 69 583
* 435 69
* 419 590
= 6635 1
* 69 435
* 419 583
= 6638 1
* 17 435
* 5 6640
* 583 419
= 1 6642
= 6642 1
* 5 17
* 435 6645
* 17 112
* 583 6647
= 6648 1
* 435 17
* 5 6650
* 583 112
* 17 6652
= 6653 70
* 1 583
= 6629 6655
spec 66 435 2429
spec 6656 17 6657
refl 6651
law 6659
subst 6654 6650 6640 6658 6660
* 5 435
* 6662 17
* 17 583
* 6664 1
* 17 6629
= 6665 6666
* 148 1
* 112 59
= 6668 6669
all 6670
spec 86 5 2429
spec 6671 435 6672
spec 6667 17 6673
* 435 5
* 6675 17
* 583 17
* 6677 112
* 1 112
= 6678 6679
spec 6656 5 6657
refl 6676
law 6682
subst 6680 6675 6662 6681 6683
= 1 6678
* 6677 1
* 583 70
= 6686 6687
* 590 5
* 6689 1
* 590 59
= 6690 6691
all 6692
spec 86 435 2429
spec 6693 5 6694
spec 6688 17 6695
subst 6685 6676 6646 6696 6683
subst 6649 6676 6663 6684 6697
subst 6649 6663 6651 6674 6698
subst 6649 6651 6641 6661 6699
= 6642 6629
= 324 6679
spec 66 17 2429
spec 6702 5 6703
refl 6634
law 6705
subst 6701 69 6645 6704 6706
subst 6644 6646 6641 6700 6707
subst 6643 6634 6641 6708 6706
* 6645 435
* 6647 1
* 17 324
= 6711 6712
spec 6671 17 6672
spec 6713 435 6714
= 6638 6655
refl 6637
law 6717
subst 6716 69 6645 6704 6718
subst 6639 6710 6641 6715 6719
subst 6639 6641 6634 6709 6720
= 1 6638
= 3095 1488
imp 6723 89
all 6724
imp 6725 89
+ 1493 583
= 17 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6726 6732
imp 6733 89
imp 6734 89
imp 1485 6735
imp 6736 89
imp 6737 89
imp 247 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
= 5326 761
= 5613 761
imp 6748 89
all 6749
imp 6750 89
= 435 0
imp 6751 6752
= 2535 794
imp 6754 89
all 6755
imp 6756 89
= 2540 1166
* 59 794
= 6759 17
imp 6760 89
imp 1009 6761
imp 6762 89
imp 6763 89
imp 2577 6764
imp 6765 89
imp 6766 89
imp 5647 6767
imp 6768 89
imp 6769 89
imp 6758 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6757 6784
imp 6785 89
imp 6753 6786
imp 6787 89
+ 1521 1
= 6789 794
imp 6790 89
all 6791
imp 6792 89
= 583 0
imp 6793 6794
= 2639 904
imp 6796 89
all 6797
imp 6798 89
= 2644 1129
= 912 2766
imp 6801 89
all 6802
imp 6803 89
+ 2771 435
= 17 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6804 6810
imp 6811 89
imp 6812 89
imp 2763 6813
imp 6814 89
imp 6815 89
imp 247 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
* 59 904
= 6825 17
imp 6826 89
imp 1009 6827
imp 6828 89
imp 6829 89
imp 2681 6830
imp 6831 89
imp 6832 89
imp 6824 6833
imp 6834 89
imp 6835 89
imp 6800 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6799 6850
imp 6851 89
imp 6795 6852
imp 6853 89
+ 761 435
= 6855 794
= 1107 1169
imp 6857 89
all 6858
imp 6859 89
+ 1174 590
= 17 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
imp 6868 89
imp 1165 6869
imp 6870 89
imp 6871 89
imp 247 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
* 324 583
= 6881 127
imp 6546 6882
imp 6746 6883
imp 6880 6884
imp 6856 6885
imp 6854 6886
+ 1486 1
= 6888 904
imp 6889 89
all 6890
imp 6891 89
= 590 0
imp 6892 6893
= 2749 1045
imp 6895 89
all 6896
imp 6897 89
= 2754 1158
= 912 2876
imp 6900 89
all 6901
imp 6902 89
+ 2881 435
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 2873 6912
imp 6913 89
imp 6914 89
imp 247 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
* 59 1045
= 6924 17
imp 6925 89
imp 1009 6926
imp 6927 89
imp 6928 89
imp 2791 6929
imp 6930 89
imp 6931 89
imp 6923 6932
imp 6933 89
imp 6934 89
imp 6899 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6898 6949
imp 6950 89
imp 6894 6951
imp 6952 89
+ 794 583
= 6954 904
= 4851 1132
imp 6956 89
all 6957
imp 6958 89
+ 1137 761
= 17 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6959 6965
imp 6966 89
imp 6967 89
imp 1128 6968
imp 6969 89
imp 6970 89
imp 247 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
= 3187 435
imp 3143 6980
imp 1194 6981
imp 6979 6982
imp 6955 6983
imp 6953 6984
all 6985
+ 1167 1
= 6987 1045
imp 6988 89
all 6989
imp 6990 89
= 761 0
imp 6991 6992
= 2859 1166
imp 6994 89
all 6995
imp 6996 89
= 2864 1121
v n20
= 169 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 286
all 7004
all 7005
s 2756
* 7007 5
s 7008
= 912 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 435
= 17 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
imp 7022 89
imp 7006 7023
imp 7024 89
imp 7025 89
imp 247 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
* 59 1166
= 7035 17
imp 7036 89
imp 1009 7037
imp 7038 89
imp 7039 89
imp 2901 7040
imp 7041 89
imp 7042 89
imp 7034 7043
imp 7044 89
imp 7045 89
imp 6998 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 6997 7060
imp 7061 89
imp 6993 7062
imp 7063 89
+ 904 590
= 7065 1045
imp 3170 1196
imp 2269 7067
imp 4885 7068
imp 7066 7069
imp 7064 7070
all 7071
all 7072
+ 1130 1
= 7074 1166
imp 7075 89
all 7076
imp 7077 89
= 794 0
imp 7078 7079
+ 1166 1
= 7081 1129
imp 7082 89
all 7083
imp 7084 89
+ 1121 112
= 7086 2542
v n21
= 169 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 286
all 7093
all 7094
s 2866
* 7096 5
s 7097
= 912 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 435
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 89
imp 7095 7112
imp 7113 89
imp 7114 89
imp 247 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
= 633 7009
imp 7124 89
all 7125
imp 7126 89
+ 7014 127
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 7006 7136
imp 7137 89
imp 7138 89
imp 247 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
* 59 1129
= 7148 17
imp 7149 89
imp 1009 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 7155 89
imp 7123 7156
imp 7157 89
imp 7158 89
imp 7087 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7085 7173
imp 7174 89
imp 7080 7175
imp 7176 89
imp 1009 6760
imp 2577 7178
imp 5647 7179
imp 6758 7180
imp 7177 7181
all 7182
all 7183
all 7184
+ 2550 1
= 7186 1129
imp 7187 89
all 7188
imp 7189 89
imp 7190 1112
+ 1129 1
= 7192 1158
imp 7193 89
all 7194
imp 7195 89
+ 2542 112
= 7197 2646
v n22
= 169 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 286
all 7204
all 7205
s 6999
* 7207 5
s 7208
= 912 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 435
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7206 7223
imp 7224 89
imp 7225 89
imp 247 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
= 633 7098
imp 7235 89
all 7236
imp 7237 89
+ 7103 127
= 17 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
imp 7246 89
imp 7095 7247
imp 7248 89
imp 7249 89
imp 247 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 1200
imp 7259 89
imp 7260 89
imp 7234 7261
imp 7262 89
imp 7263 89
imp 7198 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7196 7278
imp 7279 89
imp 7191 7280
imp 7281 89
imp 2681 1453
imp 6824 7283
imp 6800 7284
imp 7282 7285
all 7286
all 7287
all 7288
all 7289
+ 2654 1
= 7291 583
imp 7292 89
all 7293
imp 7294 89
imp 7295 1112
= 1114 1121
imp 7297 89
all 7298
imp 7299 89
= 1119 2756
v n23
= 169 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 286
all 7307
all 7308
s 7088
* 7310 5
s 7311
= 912 7312
imp 7313 89
all 7314
imp 7315 89
* 1 7312
+ 7317 435
= 17 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7316 7323
imp 7324 89
imp 7325 89
imp 7309 7326
imp 7327 89
imp 7328 89
imp 247 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 1203
imp 7338 89
imp 7339 89
imp 7301 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7300 7354
imp 7355 89
imp 7296 7356
imp 7357 89
= 1043 1158
imp 6923 1454
imp 7359 7360
imp 7358 7361
all 7362
all 7363
all 7364
all 7365
all 7366
spec 1463 761 2429
spec 7367 590 7368
spec 7290 435 7369
spec 7185 127 7370
spec 7073 112 7371
spec 6986 17 7372
spec 6887 5 7373
mp 6788 7374 2429
mp 6747 7375 2429
mp 6746 7376 2429
mp 1806 7377 2429
mp 975 7378 2429
subst 6722 6637 112 7379 6718
subst 2513 6637 6634 6721 7380
imp 6751 6794
imp 2577 6830
imp 7383 89
imp 7384 89
imp 5647 7385
imp 7386 89
imp 7387 89
imp 6758 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 6757 7402
imp 7403 89
imp 7382 7404
imp 7405 89
imp 6793 6893
imp 2681 6929
imp 7408 89
imp 7409 89
imp 6824 7410
imp 7411 89
imp 7412 89
imp 6800 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 6799 7427
imp 7428 89
imp 7407 7429
imp 7430 89
* 324 590
= 7432 127
imp 6546 7433
imp 6746 7434
imp 6880 7435
imp 6856 7436
imp 7431 7437
imp 6892 6992
imp 2791 7040
imp 7440 89
imp 7441 89
imp 6923 7442
imp 7443 89
imp 7444 89
imp 6899 7445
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
imp 6898 7459
imp 7460 89
imp 7439 7461
imp 7462 89
= 1195 435
imp 3143 7464
imp 1194 7465
imp 6979 7466
imp 6955 7467
imp 7463 7468
all 7469
imp 6991 7079
imp 2901 7153
imp 7472 89
imp 7473 89
imp 7034 7474
imp 7475 89
imp 7476 89
imp 6998 7477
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
imp 7488 89
all 7489
imp 7490 89
imp 6997 7491
imp 7492 89
imp 7471 7493
imp 7494 89
imp 3170 6760
imp 2269 7496
imp 4885 7497
imp 7066 7498
imp 7495 7499
all 7500
all 7501
= 904 0
imp 7078 7503
* 59 1158
= 7505 17
imp 7506 89
imp 1009 7507
imp 7508 89
imp 7509 89
imp 7147 7510
imp 7511 89
imp 7512 89
imp 7123 7513
imp 7514 89
imp 7515 89
imp 7087 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7085 7530
imp 7531 89
imp 7504 7532
imp 7533 89
imp 1009 6826
imp 2577 7535
imp 5647 7536
imp 6758 7537
imp 7534 7538
all 7539
all 7540
all 7541
spec 7290 583 7369
spec 7542 127 7543
spec 7502 112 7544
spec 7470 17 7545
spec 7438 5 7546
mp 7406 7547 2429
mp 6747 7548 2429
mp 6746 7549 2429
mp 1806 7550 2429
mp 975 7551 2429
subst 6636 112 6634 7381 7552
* 5 6664
= 1 6635
* 6645 583
spec 6713 583 6714
* 1 590
= 6635 7558
refl 6633
law 7560
subst 7559 69 6645 6704 7561
subst 6636 7556 7554 7557 7562
subst 7555 6633 7554 7563 7561
* 583 6645
* 590 6647
= 7566 1
* 5 6677
* 590 112
* 17 7569
= 7570 70
= 6628 7558
spec 66 583 2429
spec 7572 17 7573
refl 7568
law 7575
subst 7571 6677 6664 7574 7576
* 5 583
* 7578 17
* 17 590
* 7580 1
* 17 6628
= 7581 7582
spec 6671 583 6672
spec 7583 17 7584
* 583 5
* 7586 17
* 590 17
* 7588 112
= 7589 6679
spec 7572 5 7573
refl 7587
law 7592
subst 7590 7586 7578 7591 7593
= 1 7589
* 7588 1
* 590 70
= 7596 7597
* 761 5
* 7599 1
* 761 59
= 7600 7601
all 7602
spec 86 583 2429
spec 7603 5 7604
spec 7598 17 7605
subst 7595 7587 7565 7606 7593
subst 7567 7587 7579 7594 7607
subst 7567 7579 7568 7585 7608
subst 7567 7568 7554 7577 7609
= 6631 6628
* 583 69
refl 7612
law 7613
subst 7611 69 6645 6704 7614
subst 6632 7565 7554 7610 7615
subst 6632 7554 6633 7564 7616
subst 6632 6633 6634 7553 7617
subst 6630 69 193 2429 7618
mp 6615 6627 7619
mp 6612 2429 7620
intro 7621
gen 7622
mp 6554 6611 7623
intro 7624
dne 7625
mp 6551 2429 7626
intro 7627
gen 7628
mp 2428 2430 7629
intro 7630
dne 7631
mp 6550 2429 7632
intro 7633
gen 7634
mp 6548 6549 7635
intro 7636
dne 7637
mp 2512 2429 7638
intro 7639
gen 7640
mp 6548 6549 7641
intro 7642
dne 7643
mp 37 2429 7644
intro 7645
gen 7646
mp 1779 5173 7647
intro 7648
dne 7649
mp 104 2429 7650
intro 7651
spec 6136 1 6137
mp 1775 7653 2429
mp 1879 7654 2429
subst 3184 1 0 7655 3327
subst 3144 0 1 7656 6140
mp 104 2429 7657
intro 7658
mp 5152 7652 7659
intro 7660
dne 7661
intro 7662
intro 7663
gen 7664
gen 7665
gen 7666
gen 7667
mp 1885 6522 7668
intro 7669
mp 1742 2429 2429
intro 7671
intro 7672
mp 1765 2429 7673
intro 7674
dne 7675
mp 1741 7676 2429
intro 7677
intro 7678
gen 7679
gen 7680
gen 7681
mp 1771 7670 7682
intro 7683
imp 1378 315
all 7685
imp 1736 7686
all 7687
imp 1351 315
all 7689
ind 1736
spec 1353 1 2429
mp 1351 7692 2429
subst 3184 1 51 7693 3327
spec 306 0 2429
subst 315 51 1 7694 7695
intro 7696
gen 7697
mp 7690 7691 7698
= 169 948
imp 7700 89
all 7701
imp 7702 89
imp 7703 286
all 7704
all 7705
* 1653 5
s 7707
= 736 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 112
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
imp 7721 89
imp 7706 7722
imp 7723 89
imp 7724 89
imp 247 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
= 5 374
imp 7734 89
imp 1009 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7733 7740
spec 1422 5 2429
spec 7741 1 7742
mp 1378 7743 2429
subst 3094 5 1413 2429 3180
= 302 369
imp 7746 89
all 7747
imp 7748 89
= 302 632
imp 7750 89
all 7751
imp 7752 89
= 302 639
imp 7754 89
all 7755
imp 7756 89
imp 315 7757
imp 7753 7758
spec 322 168 2429
spec 7759 1 7760
spec 306 17 2429
mp 7749 7761 7762
imp 1009 315
spec 7764 1 2429
mp 1412 7765 2429
mp 315 7763 7766
subst 315 1413 5 7745 7767
intro 7768
mp 1414 2429 2429
intro 7770
intro 7771
mp 1416 2429 7772
intro 7773
dne 7774
mp 1414 7769 7775
intro 7776
mp 1412 2429 2429
intro 7778
intro 7779
mp 1416 2429 7780
intro 7781
dne 7782
mp 1412 7777 7783
intro 7784
mp 1417 7785 2429
mp 311 2429 7786
intro 7787
gen 7788
mp 1419 7744 7789
intro 7790
dne 7791
intro 7792
gen 7793
intro 7794
gen 7795
mp 7688 7699 7796
mp 1737 7684 7797
intro 7798
imp 5318 4510
imp 4752 4522
imp 7801 89
imp 7802 89
imp 4455 7803
imp 7804 89
imp 7805 89
imp 5325 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 5324 7820
imp 7821 89
imp 7800 7822
imp 7823 89
= 2057 0
imp 5446 7825
* 59 2222
= 7827 17
imp 7828 89
imp 1009 7829
imp 7830 89
imp 7831 89
imp 5418 7832
imp 7833 89
imp 7834 89
imp 4823 7835
imp 7836 89
imp 7837 89
imp 5452 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 5451 7852
imp 7853 89
imp 7826 7854
imp 7855 89
imp 5576 4096
* 59 2217
= 7858 17
imp 7859 89
imp 1009 7860
imp 7861 89
imp 7862 89
imp 5548 7863
imp 7864 89
imp 7865 89
imp 4984 7866
imp 7867 89
imp 7868 89
imp 5582 7869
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
imp 5581 7883
imp 7884 89
imp 7857 7885
imp 7886 89
* 634 1
* 983 7888
* 7889 902
* 948 17
= 7890 7891
* 913 112
s 7893
+ 7894 1
= 7895 5058
imp 7896 89
all 7897
imp 7898 89
+ 5063 7893
= 17 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7899 7905
imp 7906 89
imp 7907 89
imp 5056 7908
imp 7909 89
imp 7910 89
imp 247 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
* 1053 127
s 7920
+ 7921 1
= 7922 1933
imp 7923 89
all 7924
imp 7925 89
+ 1938 7920
= 17 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7934 89
imp 1930 7935
imp 7936 89
imp 7937 89
imp 247 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
* 1521 435
s 7947
+ 7948 1
= 7949 1599
imp 7950 89
all 7951
imp 7952 89
+ 1604 7947
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
imp 1596 7962
imp 7963 89
imp 7964 89
imp 247 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
+ 844 634
= 7974 948
+ 948 844
= 7976 913
* 1486 583
s 7978
+ 7979 1
= 7980 1670
imp 7981 89
all 7982
imp 7983 89
+ 1675 7978
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7984 7990
imp 7991 89
imp 7992 89
imp 1667 7993
imp 7994 89
imp 7995 89
imp 247 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
= 736 1933
imp 8005 89
all 8006
imp 8007 89
+ 1938 112
= 17 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 89
imp 1930 8017
imp 8018 89
imp 8019 89
imp 247 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
* 7891 1
* 8029 1696
= 8030 7893
= 5700 913
imp 8032 89
all 8033
imp 8034 89
= 1696 0
imp 8035 8036
= 4851 1053
imp 8038 89
all 8039
imp 8040 89
+ 1486 112
= 8042 1167
= 633 4959
imp 8044 89
all 8045
imp 8046 89
+ 4964 127
= 17 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 8055 89
imp 4956 8056
imp 8057 89
imp 8058 89
imp 247 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
* 59 2515
= 8068 17
imp 8069 89
imp 1009 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 5745 8076
imp 8077 89
imp 8078 89
imp 8043 8079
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
imp 8090 89
all 8091
imp 8092 89
imp 8041 8093
imp 8094 89
imp 8037 8095
imp 8096 89
imp 8031 8097
imp 8028 8098
imp 7973 8099
imp 8004 8100
imp 7977 8101
+ 913 948
= 8103 1053
* 1167 590
s 8105
+ 8106 1
= 8107 4430
imp 8108 89
all 8109
imp 8110 89
+ 4435 8105
= 17 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
imp 8119 89
imp 4427 8120
imp 8121 89
imp 8122 89
imp 247 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
= 736 1599
imp 8132 89
all 8133
imp 8134 89
+ 1604 112
= 17 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8135 8141
imp 8142 89
imp 8143 89
imp 1596 8144
imp 8145 89
imp 8146 89
imp 247 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
= 4517 7920
+ 1597 1
= 8157 1053
imp 8158 89
all 8159
imp 8160 89
= 2337 0
imp 8161 8162
= 5613 1521
imp 8164 89
all 8165
imp 8166 89
+ 1167 112
= 8168 1130
= 169 7007
imp 8170 89
all 8171
imp 8172 89
imp 8173 286
all 8174
all 8175
s 2764
* 8177 5
s 8178
= 912 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 435
= 17 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 89
imp 8176 8193
imp 8194 89
imp 8195 89
imp 247 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
= 633 5720
imp 8205 89
all 8206
imp 8207 89
+ 5725 127
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 89
imp 5717 8217
imp 8218 89
imp 8219 89
imp 247 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
* 59 2619
= 8229 17
imp 8230 89
imp 1009 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 8204 8237
imp 8238 89
imp 8239 89
imp 8169 8240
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
imp 8167 8254
imp 8255 89
imp 8163 8256
imp 8257 89
imp 8156 8258
imp 8155 8259
imp 4752 8260
imp 8131 8261
imp 8104 8262
all 8263
+ 1053 913
= 8265 1521
= 736 1670
imp 8267 89
all 8268
imp 8269 89
+ 1675 112
= 17 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8270 8276
imp 8277 89
imp 8278 89
imp 1667 8279
imp 8280 89
imp 8281 89
imp 247 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
+ 1668 1
= 8291 1521
imp 8292 89
all 8293
imp 8294 89
= 2222 0
imp 8295 8296
= 6789 1486
imp 8298 89
all 8299
imp 8300 89
+ 1130 112
= 8302 2550
= 169 7096
imp 8304 89
all 8305
imp 8306 89
imp 8307 286
all 8308
all 8309
s 2874
* 8311 5
s 8312
= 912 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 435
= 17 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
imp 8326 89
imp 8310 8327
imp 8328 89
imp 8329 89
imp 247 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
= 633 8179
imp 8339 89
all 8340
imp 8341 89
+ 8184 127
= 17 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8342 8348
imp 8349 89
imp 8350 89
imp 8176 8351
imp 8352 89
imp 8353 89
imp 247 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
* 59 2729
= 8363 17
imp 8364 89
imp 1009 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 8338 8371
imp 8372 89
imp 8373 89
imp 8303 8374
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
imp 8301 8388
imp 8389 89
imp 8297 8390
imp 8391 89
imp 7828 8392
imp 8290 8393
imp 5418 8394
imp 4823 8395
imp 8266 8396
all 8397
all 8398
+ 4428 1
= 8400 1486
imp 8401 89
all 8402
imp 8403 89
= 2217 0
imp 8404 8405
= 6888 1167
imp 8407 89
all 8408
imp 8409 89
+ 2550 112
= 8411 2654
= 169 7207
imp 8413 89
all 8414
imp 8415 89
imp 8416 286
all 8417
all 8418
s 7007
* 8420 5
s 8421
= 912 8422
imp 8423 89
all 8424
imp 8425 89
* 1 8422
+ 8427 435
= 17 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8426 8433
imp 8434 89
imp 8435 89
imp 8419 8436
imp 8437 89
imp 8438 89
imp 247 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
= 633 8313
imp 8448 89
all 8449
imp 8450 89
+ 8318 127
= 17 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8451 8457
imp 8458 89
imp 8459 89
imp 8310 8460
imp 8461 89
imp 8462 89
imp 247 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
* 59 2839
= 8472 17
imp 8473 89
imp 1009 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
imp 8479 89
imp 8447 8480
imp 8481 89
imp 8482 89
imp 8412 8483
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
imp 8410 8497
imp 8498 89
imp 8406 8499
imp 8500 89
imp 7859 8501
imp 1009 8502
imp 5548 8503
imp 4984 8504
imp 5582 8505
all 8506
all 8507
all 8508
+ 4796 1
= 8510 1167
imp 8511 89
all 8512
imp 8513 89
imp 8514 1112
= 6987 1130
imp 8516 89
all 8517
imp 8518 89
+ 2654 112
= 8520 2764
= 169 7310
imp 8522 89
all 8523
imp 8524 89
imp 8525 286
all 8526
all 8527
s 7096
* 8529 5
s 8530
= 912 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 435
= 17 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 89
imp 8528 8545
imp 8546 89
imp 8547 89
imp 247 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
= 633 8422
imp 8557 89
all 8558
imp 8559 89
+ 8427 127
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 8568 89
imp 8419 8569
imp 8570 89
imp 8571 89
imp 247 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 1200
imp 8581 89
imp 8582 89
imp 8556 8583
imp 8584 89
imp 8585 89
imp 8521 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8519 8600
imp 8601 89
imp 8515 8602
imp 8603 89
imp 1106 8604
imp 1009 8605
imp 8067 8606
imp 5745 8607
imp 8043 8608
all 8609
all 8610
all 8611
all 8612
= 1043 1130
+ 4957 1
= 8615 583
imp 8616 89
all 8617
imp 8618 89
imp 8619 1112
= 1114 2550
imp 8621 89
all 8622
imp 8623 89
= 1119 2874
s 7199
= 169 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 286
all 8631
all 8632
s 7207
* 8634 5
s 8635
= 912 8636
imp 8637 89
all 8638
imp 8639 89
* 1 8636
+ 8641 435
= 17 8642
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8640 8647
imp 8648 89
imp 8649 89
imp 8633 8650
imp 8651 89
imp 8652 89
imp 247 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 1203
imp 8662 89
imp 8663 89
imp 8625 8664
imp 8665 89
imp 8666 89
all 8667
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
imp 8624 8678
imp 8679 89
imp 8620 8680
imp 8681 89
imp 1106 8682
imp 1009 8683
imp 1104 8684
imp 8204 8685
imp 8614 8686
all 8687
all 8688
all 8689
all 8690
all 8691
spec 1235 948 2429
spec 8692 844 8693
spec 8613 902 8694
spec 8509 634 8695
spec 8399 7891 8696
spec 8264 983 8697
spec 8102 7888 8698
= 7976 1
+ 844 435
s 8701
+ 948 583
s 8703
= 8704 193
refl 8702
law 8706
subst 8705 8701 590 2429 8707
+ 435 583
+ 51 8709
+ 51 8710
= 1 8704
= 8704 1
+ 8710 51
+ 583 590
+ 51 8715
+ 8716 51
= 8717 1
+ 8709 51
+ 51 8719
+ 8715 51
+ 51 8721
= 8722 302
= 8721 1
+ 51 583
+ 435 8725
+ 583 302
+ 51 1114
= 8727 8728
+ 590 8
+ 5 2239
= 8730 8731
all 8732
spec 34 435 2429
spec 8733 51 8734
spec 8729 583 8735
+ 583 51
+ 435 8737
+ 590 51
+ 583 8739
= 8740 1114
+ 1 590
= 2239 8742
spec 15 583 2429
spec 8743 51 8744
refl 8738
law 8746
subst 8741 8737 8725 8745 8747
+ 8715 1
+ 583 2239
= 8749 8750
+ 590 5
+ 8752 1
= 8753 8730
all 8754
spec 23 435 2429
spec 8755 583 8756
spec 8751 51 8757
subst 8724 8738 8726 8748 8758
subst 8724 8726 8710 8736 8759
refl 8720
law 8761
subst 8723 8719 8710 8760 8762
+ 8716 1
+ 51 8749
= 8764 8765
+ 3726 1
+ 51 8
= 8767 8768
all 8769
spec 23 51 2429
spec 8770 8709 8771
spec 8766 51 8772
subst 8718 8720 8711 8763 8773
s 8710
= 1 8717
+ 8710 0
s 8777
+ 8716 0
s 8779
= 8780 193
add0 8710
law 8782
refl 8778
law 8784
subst 8781 8777 8710 8783 8785
addS 8710 0
law 8787
subst 8718 8778 8775 8786 8788
refl 8714
law 8790
subst 8776 8714 8775 8789 8791
= 8703 1
+ 8725 435
+ 51 590
+ 8795 583
= 8796 1
+ 51 2337
+ 51 2222
= 8799 302
spec 8743 435 8744
refl 8798
law 8802
subst 8800 2337 8709 8801 8803
+ 8795 1
+ 51 2239
= 8805 8806
spec 8770 583 8771
spec 8807 435 8808
subst 8797 8798 8710 8804 8809
+ 1 583
= 8703 8811
= 948 1
= 1 8739
= 8739 1
+ 583 0
s 8816
+ 590 0
s 8818
= 8819 193
add0 583
law 8821
refl 8817
law 8823
subst 8820 8816 583 8822 8824
addS 583 0
law 8826
subst 8815 8817 844 8825 8827
refl 8737
law 8829
subst 8814 8737 844 8828 8830
subst 8813 8737 8725 8745 8831
refl 8701
law 8833
subst 8812 844 8725 8832 8834
subst 8793 8794 8710 8810 8835
subst 8705 8701 8710 8836 8707
subst 8713 8775 8714 8792 8837
subst 8713 8714 8711 8774 8838
subst 8712 8702 8711 8839 8707
+ 51 435
+ 8725 8841
+ 8795 8725
= 8843 1
+ 583 8841
+ 51 8845
+ 590 8725
+ 51 8847
= 8848 302
= 8847 1
+ 590 302
= 8851 8806
+ 761 8
+ 5 2535
= 8853 8854
all 8855
spec 34 583 2429
spec 8856 51 8857
spec 8852 435 8858
subst 8850 8798 8710 8804 8859
refl 8846
law 8861
subst 8849 8845 8710 8860 8862
spec 8807 8841 8808
subst 8844 8846 8711 8863 8864
+ 8725 634
+ 8795 844
= 8867 8805
= 844 1
+ 435 51
= 1114 8811
spec 15 435 2429
spec 8871 51 8872
= 1 8737
= 8737 1
+ 435 0
s 8876
= 8817 193
add0 435
law 8879
refl 8877
law 8881
subst 8878 8876 435 8880 8882
addS 435 0
law 8884
subst 8875 8877 634 8883 8885
refl 8870
law 8887
subst 8874 8870 634 8886 8888
subst 8869 8870 8841 8873 8889
refl 8866
law 8891
subst 8868 634 8841 8890 8892
+ 1 844
= 7976 8894
refl 7974
law 8896
subst 8895 844 8725 8832 8897
subst 8700 8866 8842 8893 8898
subst 8700 8842 8711 8865 8899
subst 8700 8711 8702 8840 8900
subst 8700 8702 948 8708 8901
mp 7975 8699 8902
= 736 1488
imp 8904 89
all 8905
imp 8906 89
+ 1493 112
= 17 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8907 8913
imp 8914 89
imp 8915 89
imp 1485 8916
imp 8917 89
imp 8918 89
imp 247 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
* 1486 112
s 8928
+ 8929 1
= 8930 1670
imp 8931 89
all 8932
imp 8933 89
+ 1675 8928
= 17 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8934 8940
imp 8941 89
imp 8942 89
imp 1667 8943
imp 8944 89
imp 8945 89
imp 247 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8927 8954
spec 884 590 2429
spec 8955 17 8956
mp 1806 8957 2429
mp 7973 8903 8958
* 1521 112
s 8960
+ 8961 1
= 8962 1599
imp 8963 89
all 8964
imp 8965 89
+ 1604 8960
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
imp 8974 89
imp 1596 8975
imp 8976 89
imp 8977 89
imp 247 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 3170 8986
spec 884 583 2429
spec 8987 5 8988
mp 1830 8989 2429
mp 7946 8959 8990
* 1053 112
s 8992
+ 8993 1
= 8994 1933
imp 8995 89
all 8996
imp 8997 89
+ 1938 8992
= 17 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 9006 89
imp 1930 9007
imp 9008 89
imp 9009 89
imp 247 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 3143 9018
spec 884 435 2429
spec 9019 1 9020
mp 6546 9021 2429
mp 7919 8991 9022
* 7891 983
* 9024 1696
= 9025 1
* 5 7888
* 9027 127
* 844 9028
* 983 1
* 9030 112
* 634 9031
+ 9029 9032
* 17 983
* 9034 435
* 948 9035
* 7891 5
* 9037 127
* 844 9038
+ 9036 9039
= 9040 1
* 844 17
* 634 17
+ 9042 9043
* 948 112
* 844 112
+ 9045 9046
* 193 112
= 9047 9048
= 1 761
= 1 8703
subst 9051 8701 590 2429 8834
refl 590
law 9053
subst 9050 590 8701 9052 9054
= 9047 1
+ 6640 6664
+ 17 9057
+ 17 9058
* 8702 17
* 8704 112
= 1 9061
= 9061 1
* 8711 17
+ 51 8716
* 9065 112
= 9066 1
* 51 17
* 8710 17
+ 9068 9069
* 51 112
* 8716 112
+ 9071 9072
= 9073 1
+ 17 9069
+ 112 9072
= 9076 113
= 9072 1
* 8709 17
+ 9068 9079
* 8715 112
+ 9071 9081
= 9082 1
+ 17 9079
+ 112 9081
= 9085 113
= 9081 1
+ 6650 6677
+ 6652 7569
= 9089 1
+ 6640 6677
* 112 583
+ 9092 7569
+ 9092 1
= 9093 9094
refl 9091
law 9096
subst 9095 6677 6664 7574 9097
+ 1 7569
= 9089 9099
refl 9088
law 9101
subst 9100 6650 6640 6658 9102
subst 9090 9091 9057 9098 9103
* 8715 1
+ 6629 6628
= 9105 9106
* 8752 1
+ 6628 59
= 9108 9109
all 9110
spec 80 435 2429
spec 9111 583 9112
spec 9107 17 9113
subst 9087 9088 9057 9104 9114
refl 9084
law 9116
subst 9086 9079 9057 9115 9117
+ 1 9081
= 9082 9119
spec 56 17 2429
refl 9080
law 9122
subst 9120 9068 17 9121 9123
subst 9083 9084 9058 9118 9124
* 8716 1
+ 55 9105
= 9126 9127
* 3726 1
+ 55 59
= 9129 9130
all 9131
spec 80 51 2429
spec 9132 8709 9133
spec 9128 17 9134
subst 9078 9080 9058 9125 9135
refl 9075
law 9137
subst 9077 9069 9058 9136 9138
+ 1 9072
= 9073 9140
refl 9070
law 9142
subst 9141 9068 17 9121 9143
subst 9074 9075 9059 9139 9144
* 9065 1
+ 55 9126
= 9146 9147
spec 9132 8710 9133
spec 9148 17 9149
subst 9067 9070 9059 9145 9150
= 9061 6679
refl 9060
law 9153
subst 9152 8702 8711 8839 9154
subst 9063 9064 9059 9151 9155
subst 9062 9060 9059 9156 9154
+ 17 6664
+ 17 6640
+ 9158 9159
* 112 590
+ 112 9161
+ 112 9092
+ 9162 9163
= 9164 1
+ 6664 9159
+ 17 9166
+ 9161 9163
+ 112 9168
= 9169 113
= 9168 1
+ 6664 6640
+ 17 9172
+ 9161 9092
+ 112 9174
= 9175 113
+ 9161 1
+ 1 9161
= 9177 9178
spec 15 6664 2429
spec 9179 6640 9180
refl 9173
law 9182
subst 9176 9172 9057 9181 9183
+ 9161 113
+ 112 9177
= 9185 9186
* 127 761
+ 9188 8
+ 9188 1
+ 5 9190
= 9189 9191
all 9192
spec 34 6664 2429
spec 9193 17 9194
spec 9187 6640 9195
subst 9171 9173 9058 9184 9196
refl 9167
law 9198
subst 9170 9166 9058 9197 9199
+ 9162 1
= 9201 9186
+ 127 5
+ 9203 1
+ 127 8
= 9204 9205
all 9206
spec 23 17 2429
spec 9207 6664 9208
spec 9202 9159 9209
subst 9165 9167 9059 9200 9210
+ 9158 9043
+ 9162 9046
= 9213 9201
= 9046 1
* 8841 17
* 8725 112
= 9217 1
+ 9068 6650
+ 9071 6652
= 9220 1
+ 17 6650
+ 112 6652
= 9223 113
refl 9222
law 9225
subst 9224 6650 6640 6658 9226
+ 1 6652
= 9220 9228
refl 9219
law 9230
subst 9229 9068 17 9121 9231
subst 9221 9222 9159 9227 9232
* 8725 1
+ 55 6629
= 9234 9235
spec 9132 435 9133
spec 9236 17 9237
subst 9218 9219 9159 9233 9238
= 9046 6679
refl 9043
law 9241
subst 9240 634 8841 8890 9242
subst 9215 9216 9159 9239 9243
refl 9212
law 9245
subst 9214 9043 9159 9244 9246
+ 1 9046
= 9047 9248
= 9045 1
* 8725 17
* 8795 112
= 9252 1
+ 9068 6677
+ 9071 7569
= 9255 1
+ 17 6677
+ 112 7569
= 9258 113
refl 9257
law 9260
subst 9259 6677 6664 7574 9261
= 9255 9099
refl 9254
law 9264
subst 9263 9068 17 9121 9265
subst 9256 9257 9158 9262 9266
* 8795 1
+ 55 6628
= 9268 9269
spec 9132 583 9133
spec 9270 17 9271
subst 9253 9254 9158 9267 9272
= 9045 6679
refl 9042
law 9275
subst 9274 844 8725 8832 9276
subst 9250 9251 9158 9273 9277
refl 9044
law 9279
subst 9249 9042 9158 9278 9280
subst 9056 9212 9160 9247 9281
subst 9056 9160 9059 9211 9282
subst 9056 9059 9060 9157 9283
subst 9049 8701 590 9055 9284
* 948 1
+ 9286 9039
= 9287 9047
= 1 9035
+ 583 634
= 9290 590
imp 5486 1112
imp 4885 6419
imp 9293 89
imp 9294 89
imp 5492 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 5491 9309
imp 9310 89
imp 9292 9311
imp 9312 89
+ 590 844
= 9314 761
* 70 435
= 9316 112
imp 8028 9317
imp 1806 9318
imp 6746 9319
imp 9315 9320
imp 6788 9321
+ 761 948
= 9323 794
= 2141 127
imp 8155 9325
imp 2387 9326
imp 6880 9327
imp 9324 9328
imp 6854 9329
all 9330
+ 794 913
= 9332 904
imp 8290 3188
imp 1194 9334
imp 1157 9335
imp 9333 9336
imp 6953 9337
all 9338
all 9339
imp 1009 1196
imp 2269 9341
imp 4885 9342
imp 5492 9343
imp 7064 9344
all 9345
all 9346
all 9347
imp 7078 1112
imp 7147 1200
imp 9350 89
imp 9351 89
imp 7123 9352
imp 9353 89
imp 9354 89
imp 7087 9355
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
imp 7085 9369
imp 9370 89
imp 9349 9371
imp 9372 89
imp 2577 1453
imp 5647 9374
imp 6758 9375
imp 9373 9376
all 9377
all 9378
all 9379
all 9380
= 7186 583
imp 9382 89
all 9383
imp 9384 89
imp 9385 1112
= 1114 1158
imp 9387 89
all 9388
imp 9389 89
= 1119 2646
imp 7234 1203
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
= 1043 1129
imp 6824 1454
imp 9413 9414
imp 9412 9415
all 9416
all 9417
all 9418
all 9419
all 9420
spec 1463 590 2429
spec 9421 583 9422
spec 9381 127 9423
spec 9348 634 9424
spec 9340 17 9425
spec 9331 5 9426
spec 9322 7888 9427
mp 9313 9428 2429
= 9314 1
subst 9051 8701 8710 8836 8834
= 9314 2239
refl 9290
law 9433
subst 9432 634 8841 8890 9434
subst 9430 8845 8710 8860 9435
subst 9430 8710 8701 9431 9436
subst 9430 8701 590 2429 9437
mp 9291 9429 9438
mp 1806 9439 2429
mp 1830 9440 2429
mp 7919 9441 9022
refl 9028
law 9443
subst 9289 9028 17 9442 9444
* 844 1
+ 9045 9446
= 9447 9047
= 1 9038
= 8701 590
imp 5517 3185
imp 5548 3192
imp 9452 89
imp 9453 89
imp 4885 9454
imp 9455 89
imp 9456 89
imp 5524 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 5522 9471
imp 9472 89
imp 9451 9473
imp 9474 89
= 5613 913
imp 9476 89
all 9477
imp 9478 89
imp 9479 1112
= 4851 794
imp 9481 89
all 9482
imp 9483 89
= 8042 1166
imp 8067 1200
imp 9486 89
imp 9487 89
imp 5647 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 89
all 9494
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
imp 9484 9505
imp 9506 89
imp 9480 9507
imp 9508 89
= 8703 761
* 8029 127
= 9511 112
imp 3143 9512
imp 7973 9513
imp 6746 9514
imp 9510 9515
imp 9509 9516
= 6789 1053
imp 9518 89
all 9519
imp 9520 89
imp 9521 6752
= 5613 904
imp 9523 89
all 9524
imp 9525 89
= 8168 1129
imp 8228 6764
imp 9528 89
imp 9529 89
imp 6824 9530
imp 9531 89
imp 9532 89
imp 9527 9533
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
imp 9526 9547
imp 9548 89
imp 9522 9549
imp 9550 89
+ 913 590
= 9552 794
= 1549 127
imp 3170 9554
imp 4752 9555
imp 6880 9556
imp 9553 9557
imp 9551 9558
all 9559
= 6888 1521
imp 9561 89
all 9562
imp 9563 89
imp 9564 6794
= 6789 1045
imp 9566 89
all 9567
imp 9568 89
= 8302 1158
imp 8362 6830
imp 9571 89
imp 9572 89
imp 6923 9573
imp 9574 89
imp 9575 89
imp 9570 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9569 9590
imp 9591 89
imp 9565 9592
imp 9593 89
+ 1053 761
= 9595 904
imp 8927 2142
imp 5418 9597
imp 1157 9598
imp 9596 9599
imp 9594 9600
all 9601
all 9602
= 6987 1486
imp 9604 89
all 9605
imp 9606 89
imp 9607 6893
= 6888 1166
imp 9609 89
all 9610
imp 9611 89
= 8411 1121
imp 8471 6929
imp 9614 89
imp 9615 89
imp 7034 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9612 9633
imp 9634 89
imp 9608 9635
imp 9636 89
imp 1009 3188
imp 5548 9638
imp 4885 9639
imp 5524 9640
imp 9637 9641
all 9642
all 9643
all 9644
= 7074 1167
imp 9646 89
all 9647
imp 9648 89
imp 9649 1112
= 6987 1129
imp 9651 89
all 9652
imp 9653 89
= 8520 2542
imp 7123 8583
imp 9656 89
imp 9657 89
imp 9655 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9654 9672
imp 9673 89
imp 9650 9674
imp 9675 89
imp 8067 1453
imp 5647 9677
imp 9485 9678
imp 9676 9679
all 9680
all 9681
all 9682
all 9683
spec 9421 844 9422
spec 9684 112 9685
spec 9645 435 9686
spec 9603 17 9687
spec 9560 983 9688
spec 9517 1 9689
mp 9475 9690 2429
mp 9450 9691 2429
mp 1806 9692 2429
mp 7946 9693 8990
mp 6546 9694 2429
refl 9031
law 9696
subst 9449 9031 17 9695 9697
subst 9448 17 9031 9698 9280
subst 9288 17 9028 9445 9699
subst 9041 9044 7891 9285 9700
* 5 112
* 1 9702
* 112 435
* 5 9704
* 1 9705
* 435 583
* 112 9707
* 5 9708
* 1 9709
* 5 9092
* 1 9711
* 5 127
* 1 9713
* 127 435
* 5 9715
* 1 9716
* 127 9707
* 5 9718
* 1 9719
* 127 583
* 5 9721
* 1 9722
+ 9720 9723
+ 9717 9724
+ 9714 9725
+ 9712 9726
+ 9710 9727
+ 9706 9728
+ 9703 9729
= 1 9040
+ 9710 9712
+ 9706 9732
+ 9703 9733
+ 9726 9734
* 17 9707
* 5 9736
* 583 590
* 435 9738
* 17 9739
* 5 9740
* 435 590
* 17 9742
* 5 9743
+ 9741 9744
+ 9737 9745
+ 6641 9746
* 17 127
* 5 9748
* 17 9721
* 5 9750
* 127 9738
* 17 9752
* 5 9753
* 127 590
* 17 9755
* 5 9756
+ 9754 9757
+ 9751 9758
+ 9749 9759
+ 9747 9760
= 9761 1
+ 9712 9725
+ 9710 9763
+ 9706 9764
+ 9703 9765
+ 9714 9766
+ 9757 9746
+ 9754 9768
+ 9751 9769
+ 9749 9770
+ 6641 9771
= 9772 1
+ 9714 9765
+ 9703 9774
+ 6641 9770
+ 9749 9776
+ 9749 1
= 9777 9778
= 9776 1
+ 9714 9764
+ 9706 9781
+ 6641 9769
+ 9751 9783
+ 9751 1
= 9784 9785
= 9783 1
+ 9714 9763
+ 9710 9788
+ 6641 9768
+ 9754 9790
+ 9754 1
= 9791 9792
+ 9757 1
+ 6641 9794
+ 6641 1
+ 9757 9796
= 9795 9797
* 17 9092
+ 9799 8
+ 9799 1
+ 5 9801
= 9800 9802
all 9803
spec 34 9714 2429
spec 9804 9712 9805
spec 9798 9725 9806
refl 9789
law 9808
subst 9793 9788 9727 9807 9809
+ 6641 9792
+ 9754 9796
= 9811 9812
spec 9804 9710 9805
spec 9813 9763 9814
subst 9787 9789 9728 9810 9815
refl 9782
law 9817
subst 9786 9781 9728 9816 9818
+ 6641 9785
+ 9751 9796
= 9820 9821
spec 9804 9706 9805
spec 9822 9764 9823
subst 9780 9782 9729 9819 9824
refl 9775
law 9826
subst 9779 9774 9729 9825 9827
+ 6641 9778
+ 9749 9796
= 9829 9830
spec 9804 9703 9805
spec 9831 9765 9832
subst 9773 9775 9730 9828 9833
+ 9725 9734
+ 9714 9835
+ 9746 9760
+ 6641 9837
= 9838 9796
= 9837 1
+ 9712 9724
+ 9710 9841
+ 9706 9842
+ 9703 9843
+ 9717 9844
+ 9757 9745
+ 9754 9846
+ 9751 9847
+ 9749 9848
+ 9737 9849
= 9850 1
+ 9717 9843
+ 9703 9852
+ 9737 9848
+ 9749 9854
= 9855 9778
= 9854 1
+ 9717 9842
+ 9706 9858
+ 9737 9847
+ 9751 9860
= 9861 9785
= 9860 1
+ 9717 9841
+ 9710 9864
+ 9737 9846
+ 9754 9866
= 9867 9792
+ 9737 9794
+ 9737 1
+ 9757 9870
= 9869 9871
* 112 9738
* 17 9873
+ 9874 8
+ 9874 1
+ 5 9876
= 9875 9877
all 9878
spec 34 9717 2429
spec 9879 9712 9880
spec 9872 9724 9881
refl 9865
law 9883
subst 9868 9864 9763 9882 9884
+ 9737 9792
+ 9754 9870
= 9886 9887
spec 9879 9710 9880
spec 9888 9841 9889
subst 9863 9865 9764 9885 9890
refl 9859
law 9892
subst 9862 9858 9764 9891 9893
+ 9737 9785
+ 9751 9870
= 9895 9896
spec 9879 9706 9880
spec 9897 9842 9898
subst 9857 9859 9765 9894 9899
refl 9853
law 9901
subst 9856 9852 9765 9900 9902
+ 9737 9778
+ 9749 9870
= 9904 9905
spec 9879 9703 9880
spec 9906 9843 9907
subst 9851 9853 9766 9903 9908
+ 9724 9734
+ 9717 9910
+ 9745 9760
+ 9737 9912
= 9913 9870
= 9912 1
+ 9712 9723
+ 9710 9916
+ 9706 9917
+ 9703 9918
+ 9720 9919
+ 9757 9744
+ 9754 9921
+ 9751 9922
+ 9749 9923
+ 9741 9924
= 9925 1
+ 9720 9918
+ 9703 9927
+ 9741 9923
+ 9749 9929
= 9930 9778
= 9929 1
+ 9720 9917
+ 9706 9933
+ 9741 9922
+ 9751 9935
= 9936 9785
= 9935 1
+ 9720 9916
+ 9710 9939
+ 9741 9921
+ 9754 9941
= 9942 9792
+ 9741 9794
+ 9741 1
+ 9757 9945
= 9944 9946
* 590 761
* 583 9948
* 112 9949
* 17 9950
+ 9951 8
+ 9951 1
+ 5 9953
= 9952 9954
all 9955
spec 34 9720 2429
spec 9956 9712 9957
spec 9947 9723 9958
refl 9940
law 9960
subst 9943 9939 9841 9959 9961
+ 9741 9792
+ 9754 9945
= 9963 9964
spec 9956 9710 9957
spec 9965 9916 9966
subst 9938 9940 9842 9962 9967
refl 9934
law 9969
subst 9937 9933 9842 9968 9970
+ 9741 9785
+ 9751 9945
= 9972 9973
spec 9956 9706 9957
spec 9974 9917 9975
subst 9932 9934 9843 9971 9976
refl 9928
law 9978
subst 9931 9927 9843 9977 9979
+ 9741 9778
+ 9749 9945
= 9981 9982
spec 9956 9703 9957
spec 9983 9918 9984
subst 9926 9928 9844 9980 9985
+ 9723 9734
+ 9720 9987
+ 9744 9760
+ 9741 9989
= 9990 9945
= 9989 1
+ 9723 9733
+ 9703 9993
+ 9744 9759
+ 9749 9995
= 9996 9778
= 9995 1
+ 9723 9732
+ 9706 9999
+ 9744 9758
+ 9751 10001
= 10002 9785
= 10001 1
+ 9723 9712
+ 9710 10005
+ 9744 9757
+ 9754 10007
= 10008 9792
+ 9744 1
+ 1 9744
= 10010 10011
spec 15 9723 2429
spec 10012 9712 10013
refl 10006
law 10015
subst 10009 10005 9916 10014 10016
+ 9744 9792
+ 9754 10010
= 10018 10019
* 583 761
* 112 10021
* 17 10022
+ 10023 8
+ 10023 1
+ 5 10025
= 10024 10026
all 10027
spec 34 9723 2429
spec 10028 9710 10029
spec 10020 9712 10030
subst 10004 10006 9917 10017 10031
refl 10000
law 10033
subst 10003 9999 9917 10032 10034
+ 9744 9785
+ 9751 10010
= 10036 10037
spec 10028 9706 10029
spec 10038 9732 10039
subst 9998 10000 9918 10035 10040
refl 9994
law 10042
subst 9997 9993 9918 10041 10043
+ 9744 9778
+ 9749 10010
= 10045 10046
spec 10028 9703 10029
spec 10047 9733 10048
subst 9992 9994 9919 10044 10049
refl 9988
law 10051
subst 9991 9987 9919 10050 10052
+ 9745 1
+ 9741 10010
= 10054 10055
+ 9951 5
+ 10057 1
= 10058 9952
all 10059
spec 23 9720 2429
spec 10060 9723 10061
spec 10056 9734 10062
subst 9915 9988 9920 10053 10063
subst 9915 9920 9844 9986 10064
refl 9911
law 10066
subst 9914 9910 9844 10065 10067
+ 9746 1
+ 9737 10054
= 10069 10070
+ 9874 5
+ 10072 1
= 10073 9875
all 10074
spec 23 9717 2429
spec 10075 9724 10076
spec 10071 9734 10077
subst 9840 9911 9845 10068 10078
subst 9840 9845 9766 9909 10079
refl 9836
law 10081
subst 9839 9835 9766 10080 10082
+ 9747 1
+ 6641 10069
= 10084 10085
+ 9799 5
+ 10087 1
= 10088 9800
all 10089
spec 23 9714 2429
spec 10090 9725 10091
spec 10086 9734 10092
subst 9762 9836 9767 10083 10093
subst 9762 9767 9730 9834 10094
+ 9726 9032
+ 9747 9039
= 10097 10084
= 9039 1
+ 9703 9712
* 8841 10100
+ 9749 9757
* 8725 10102
= 10103 1
+ 9706 9710
+ 10100 10105
+ 9751 9754
+ 10102 10107
= 10108 1
+ 9712 10105
+ 9703 10110
+ 9757 10107
+ 9749 10112
= 10113 9778
= 10112 1
+ 9712 9710
+ 9706 10116
+ 9757 9754
+ 9751 10118
= 10119 9785
+ 1 9757
= 9794 10121
spec 15 9712 2429
spec 10122 9710 10123
refl 10117
law 10125
subst 10120 10116 9732 10124 10126
+ 9757 9785
+ 9751 9794
= 10128 10129
* 435 761
* 112 10131
* 17 10132
+ 10133 8
+ 10133 1
+ 5 10135
= 10134 10136
all 10137
spec 34 9712 2429
spec 10138 9706 10139
spec 10130 9710 10140
subst 10115 10117 9733 10127 10141
refl 10111
law 10143
subst 10114 10110 9733 10142 10144
+ 10102 1
+ 9749 9794
= 10146 10147
* 17 9704
+ 10149 5
+ 10150 1
+ 10149 8
= 10151 10152
all 10153
spec 23 9703 2429
spec 10154 9712 10155
spec 10148 10105 10156
subst 10109 10111 9734 10145 10157
* 51 10100
* 435 10100
+ 10159 10160
* 51 10102
* 583 10102
+ 10162 10163
= 10164 1
+ 10100 10160
+ 10102 10163
= 10167 10146
= 10163 1
* 435 9703
* 435 9712
+ 10170 10171
* 583 9749
* 583 9757
+ 10173 10174
= 10175 1
+ 9706 10171
+ 9751 10174
= 10178 9785
= 10174 1
* 435 9711
* 1 10181
* 583 9756
* 5 10183
= 10184 59
= 10183 1
* 435 9092
* 5 10187
* 583 9755
* 17 10189
= 10190 70
= 10189 1
* 9704 583
* 9721 1
* 127 6629
= 10194 10195
* 6675 1
* 435 59
= 10197 10198
all 10199
spec 86 112 2429
spec 10200 435 10201
spec 10196 583 10202
* 435 112
* 10204 583
* 583 127
* 10206 590
= 10207 7558
spec 6656 112 6657
refl 10205
law 10210
subst 10208 10204 9704 10209 10211
= 1 10207
* 10206 1
* 583 3182
= 10214 10215
spec 6693 112 6694
spec 10216 583 10217
subst 10213 10205 10187 10218 10211
subst 10192 10205 10193 10212 10219
subst 10192 10193 9708 10203 10220
refl 10188
law 10222
subst 10191 10187 9708 10221 10223
* 6662 9092
spec 6667 9092 6673
* 6675 9092
* 6677 9755
* 1 9755
= 10228 10229
refl 10227
law 10231
subst 10230 6675 6662 6681 10232
= 1 10228
spec 6688 9092 6695
subst 10234 10227 10181 10235 10232
subst 10186 10227 10225 10233 10236
subst 10186 10225 10188 10226 10237
subst 10186 10188 9709 10224 10238
refl 10182
law 10240
subst 10185 10181 9709 10239 10241
* 1 435
* 10243 9711
* 7578 1
* 5 6629
= 10245 10246
spec 86 1 2429
spec 85 435 10248
spec 10247 9711 10249
* 435 1
* 10251 9711
* 7586 9756
* 1 9756
= 10253 10254
spec 6656 1 6657
refl 10252
law 10257
subst 10255 10251 10243 10256 10258
= 1 10253
* 7586 1
* 583 59
= 10261 10262
spec 6693 1 6694
spec 10263 9711 10264
subst 10260 10252 10171 10265 10258
subst 10180 10252 10244 10259 10266
subst 10180 10244 10182 10250 10267
subst 10180 10182 9710 10242 10268
refl 10177
law 10270
subst 10179 10171 9710 10269 10271
+ 1 10174
= 10175 10273
= 10173 1
* 435 9702
* 1 10276
* 583 9748
* 5 10278
= 10279 59
= 10278 1
* 5 10204
* 17 10206
= 10283 70
refl 10282
law 10285
subst 10284 10204 9704 10209 10286
* 6662 112
spec 6667 112 6673
* 6675 112
* 6677 127
* 1 127
= 10291 10292
refl 10290
law 10294
subst 10293 6675 6662 6681 10295
= 1 10291
spec 6688 112 6695
subst 10297 10290 10276 10298 10295
subst 10281 10290 10288 10296 10299
subst 10281 10288 10282 10289 10300
subst 10281 10282 9705 10287 10301
refl 10277
law 10303
subst 10280 10276 9705 10302 10304
* 10243 9702
spec 10247 9702 10249
* 10251 9702
* 7586 9748
* 1 9748
= 10309 10310
refl 10308
law 10312
subst 10311 10251 10243 10256 10313
= 1 10309
spec 10263 9702 10264
subst 10315 10308 10170 10316 10313
subst 10275 10308 10306 10314 10317
subst 10275 10306 10277 10307 10318
subst 10275 10277 9706 10305 10319
refl 10172
law 10321
subst 10274 10170 9706 10320 10322
subst 10176 10177 10105 10272 10323
* 583 9778
+ 10173 6629
= 10325 10326
* 590 8
+ 6689 6628
= 10328 10329
all 10330
spec 74 435 2429
spec 10331 9703 10332
spec 10327 9712 10333
subst 10169 10172 10105 10324 10334
refl 10166
law 10336
subst 10168 10160 10105 10335 10337
+ 1 10163
= 10164 10339
= 10162 1
* 51 9703
* 51 9712
+ 10342 10343
* 51 9749
* 51 9757
+ 10345 10346
= 10347 1
+ 9703 10343
+ 9749 10346
= 10350 9778
spec 56 9712 2429
refl 10349
law 10353
subst 10351 10343 9712 10352 10354
+ 1 10346
= 10347 10356
spec 56 9703 2429
refl 10344
law 10359
subst 10357 10342 9703 10358 10360
subst 10348 10349 10100 10355 10361
* 51 9778
+ 10345 55
= 10363 10364
* 51 8
+ 233 55
= 10366 10367
all 10368
spec 74 51 2429
spec 10369 9703 10370
spec 10365 9712 10371
subst 10341 10344 10100 10362 10372
refl 10161
law 10374
subst 10340 10159 10100 10373 10375
subst 10165 10166 10106 10338 10376
spec 9236 10100 9237
subst 10104 10161 10106 10377 10378
subst 10104 10106 9734 10158 10379
* 8841 9031
* 8725 9038
= 10382 9234
= 9038 1
* 1 7578
+ 64 10385
* 10386 112
* 5 7580
+ 6645 10388
* 10389 127
= 10390 1
* 64 112
* 10385 112
+ 10392 10393
* 6645 127
* 10388 127
+ 10395 10396
= 10397 1
+ 9703 10393
+ 9749 10396
= 10400 9778
= 10396 1
* 7578 112
* 1 10403
* 7580 127
* 5 10405
= 10406 59
= 10405 1
* 5 6652
* 590 127
* 17 10410
= 10411 70
spec 7572 112 7573
refl 10409
law 10414
subst 10412 6652 9092 10413 10415
spec 7583 112 7584
subst 10408 10409 9711 10416 10417
refl 10404
law 10419
subst 10407 10403 9711 10418 10420
* 10388 1
* 5 7581
= 10422 10423
spec 85 7578 10248
spec 10424 112 10425
subst 10402 10404 9712 10421 10426
refl 10399
law 10428
subst 10401 10393 9712 10427 10429
+ 1 10396
= 10397 10431
* 6645 1
* 5 70
= 10433 10434
spec 85 5 10248
spec 10435 112 10436
refl 10394
law 10438
subst 10432 10392 9703 10437 10439
subst 10398 10399 10100 10430 10440
* 10389 1
+ 10433 10422
= 10442 10443
+ 6647 5
* 10445 1
+ 6711 59
= 10446 10447
all 10448
spec 80 64 2429
spec 10449 10385 10450
spec 10444 112 10451
subst 10391 10394 10100 10441 10452
= 9038 10292
= 9037 1
+ 5 7578
* 10456 1
+ 17 7580
* 10458 5
= 10459 1
+ 59 10245
* 7580 5
+ 69 10462
= 10463 1
+ 64 10245
+ 6645 10462
+ 6645 1
= 10466 10467
= 10462 1
* 5 6655
* 5 590
* 17 10471
= 10472 1
* 64 583
spec 10435 583 10436
* 69 590
= 10476 7558
* 1 17
= 70 10478
spec 66 5 2429
spec 10479 1 10480
refl 2141
law 10482
subst 10477 59 64 10481 10483
= 1 10476
spec 6671 1 6672
spec 84 583 10486
subst 10485 2141 10470 10487 10483
subst 10473 2141 10474 10484 10488
subst 10473 10474 10385 10475 10489
* 17 6689
= 10491 70
spec 7572 1 7573
refl 10246
law 10494
subst 10492 6629 6655 10493 10495
spec 7583 1 7584
subst 10469 10246 10470 10496 10497
subst 10469 10470 10385 10490 10498
refl 10465
law 10500
subst 10468 10245 10385 10499 10501
+ 1 10462
= 10463 10503
refl 10461
law 10505
subst 10504 59 64 10481 10506
subst 10464 10465 10386 10502 10507
* 10458 1
+ 70 7581
= 10509 10510
* 135 1
+ 324 59
= 10512 10513
all 10514
spec 80 5 2429
spec 10515 7578 10516
spec 10511 1 10517
subst 10460 10461 10386 10508 10518
= 9037 64
= 7891 1
* 8725 5
* 8795 17
= 10523 1
+ 233 7586
+ 9068 7588
= 10526 1
+ 5 7586
+ 17 7588
= 10529 25
refl 10528
law 10531
subst 10530 7586 7578 7591 10532
+ 1 7588
= 10526 10534
spec 56 5 2429
refl 10525
law 10537
subst 10535 233 5 10536 10538
subst 10527 10528 10456 10533 10539
spec 9270 5 9271
subst 10524 10525 10456 10540 10541
= 7891 10478
refl 983
law 10544
subst 10543 844 8725 8832 10545
subst 10521 10522 10456 10542 10546
refl 9030
law 10548
subst 10520 983 10456 10547 10549
subst 10455 10457 10386 10519 10550
subst 10454 9030 10386 10551 9697
subst 10384 10387 10100 10453 10552
refl 10381
law 10554
subst 10383 9031 10100 10553 10555
* 1 9038
= 9039 10557
refl 9032
law 10559
subst 10558 634 8841 8890 10560
subst 10099 10381 10101 10556 10561
subst 10099 10101 9734 10380 10562
refl 10096
law 10564
subst 10098 9032 9734 10563 10565
+ 1 9039
= 9040 10567
= 9036 1
+ 9714 9717
* 8725 10570
+ 6641 9737
* 8795 10572
= 10573 1
+ 10570 9724
+ 10572 1
+ 6641 9870
= 10576 10577
spec 10090 9717 10091
spec 10578 9724 10579
* 51 10570
* 583 10570
+ 10581 10582
* 51 10572
* 590 10572
+ 10584 10585
= 10586 1
+ 10570 10582
+ 10572 10585
= 10589 10576
= 10585 1
+ 9723 9720
spec 10012 9720 10013
* 583 9714
* 583 9717
+ 10594 10595
* 590 6641
* 590 9737
+ 10597 10598
= 10599 1
+ 9723 10595
+ 9744 10598
= 10602 10010
= 10598 1
* 583 9716
* 1 10605
* 590 9736
* 5 10607
= 10608 59
= 10607 1
* 583 9715
* 5 10611
* 590 9707
* 17 10613
= 10614 70
= 10613 1
* 583 435
* 127 10617
* 590 583
* 435 10619
= 10620 10251
spec 7572 435 7573
refl 10618
law 10623
subst 10621 10617 9707 10622 10624
* 9721 435
* 9742 1
* 435 6628
= 10627 10628
all 10263
spec 86 127 2429
spec 10630 583 10631
spec 10629 435 10632
* 10206 435
* 590 435
* 10635 583
= 10636 6655
spec 7572 127 7573
refl 10634
law 10639
subst 10637 10206 9721 10638 10640
= 1 10636
* 10635 1
* 590 10251
= 10643 10644
spec 7603 127 7604
spec 10645 435 10646
subst 10642 10634 10611 10647 10640
subst 10616 10634 10626 10641 10648
subst 10616 10626 10618 10633 10649
subst 10616 10618 9718 10625 10650
refl 10612
law 10652
subst 10615 10611 9718 10651 10653
* 7578 9715
spec 7583 9715 7584
* 7586 9715
* 7588 9707
* 1 9707
= 10658 10659
refl 10657
law 10661
subst 10660 7586 7578 7591 10662
= 1 10658
spec 7598 9715 7605
subst 10664 10657 10605 10665 10662
subst 10610 10657 10655 10663 10666
subst 10610 10655 10612 10656 10667
subst 10610 10612 9719 10654 10668
refl 10606
law 10670
subst 10609 10605 9719 10669 10671
* 6655 9716
* 10471 1
* 5 6628
= 10674 10675
spec 85 583 10248
spec 10676 9716 10677
* 6629 9716
* 6689 9736
* 1 9736
= 10680 10681
refl 10679
law 10683
subst 10682 6629 6655 10493 10684
= 1 10680
spec 7603 1 7604
spec 6692 9716 10687
subst 10686 10679 10595 10688 10684
subst 10604 10679 10673 10685 10689
subst 10604 10673 10606 10678 10690
subst 10604 10606 9720 10672 10691
refl 10601
law 10693
subst 10603 10595 9720 10692 10694
+ 1 10598
= 10599 10696
= 10597 1
* 583 9713
* 1 10699
* 590 6640
* 5 10701
= 10702 59
= 10701 1
* 5 10206
* 17 10635
= 10706 70
refl 10705
law 10708
subst 10707 10206 9721 10638 10709
* 7578 127
spec 7583 127 7584
* 7586 127
* 7588 435
= 10714 10243
refl 10713
law 10716
subst 10715 7586 7578 7591 10717
= 1 10714
spec 7598 127 7605
subst 10719 10713 10699 10720 10717
subst 10704 10713 10711 10718 10721
subst 10704 10711 10705 10712 10722
subst 10704 10705 9722 10710 10723
refl 10700
law 10725
subst 10703 10699 9722 10724 10726
* 6655 9713
spec 10676 9713 10677
* 6629 9713
* 6689 6640
* 1 6640
= 10731 10732
refl 10730
law 10734
subst 10733 6629 6655 10493 10735
= 1 10731
spec 6692 9713 10687
subst 10737 10730 10594 10738 10735
subst 10698 10730 10728 10736 10739
subst 10698 10728 10700 10729 10740
subst 10698 10700 9723 10727 10741
refl 10596
law 10743
subst 10697 10594 9723 10742 10744
subst 10600 10601 10592 10695 10745
* 590 9796
+ 10597 6628
= 10747 10748
* 761 8
* 761 1
+ 7599 10751
= 10750 10752
all 10753
spec 74 583 2429
spec 10754 9714 10755
spec 10749 9717 10756
subst 10591 10596 10592 10746 10757
subst 10591 10592 9724 10593 10758
refl 10588
law 10760
subst 10590 10582 9724 10759 10761
+ 1 10585
= 10586 10763
= 10584 1
* 51 9714
* 51 9717
+ 10766 10767
* 51 6641
* 51 9737
+ 10769 10770
= 10771 1
+ 9714 10767
+ 6641 10770
= 10774 9796
spec 56 9717 2429
refl 10773
law 10777
subst 10775 10767 9717 10776 10778
+ 1 10770
= 10771 10780
spec 56 9714 2429
refl 10768
law 10783
subst 10781 10766 9714 10782 10784
subst 10772 10773 10570 10779 10785
* 51 9796
+ 10769 55
= 10787 10788
spec 10369 9714 10370
spec 10789 9717 10790
subst 10765 10768 10570 10786 10791
refl 10583
law 10793
subst 10764 10581 10570 10792 10794
subst 10587 10588 10575 10762 10795
spec 9270 10570 9271
subst 10574 10583 10575 10796 10797
subst 10574 10575 9726 10580 10798
* 8725 9028
* 8795 9035
= 10801 9268
= 9035 1
* 1 6662
+ 64 10804
* 10805 127
+ 6645 7554
* 10807 435
= 10808 1
* 64 127
* 10804 127
+ 10810 10811
* 7554 435
+ 6710 10813
= 10814 1
+ 9714 10811
+ 6641 10813
= 10817 9796
= 10813 1
* 6662 127
* 1 10820
* 6664 435
* 5 10822
= 10823 59
= 10822 1
* 435 127
* 5 10826
* 17 10617
= 10828 70
spec 6656 127 6657
refl 10827
law 10831
subst 10829 10826 9715 10830 10832
spec 6667 127 6673
subst 10825 10827 9716 10833 10834
refl 10821
law 10836
subst 10824 10820 9716 10835 10837
* 7554 1
* 5 6665
= 10839 10840
spec 85 6662 10248
spec 10841 127 10842
subst 10819 10821 9717 10838 10843
refl 10816
law 10845
subst 10818 10811 9717 10844 10846
+ 1 10813
= 10814 10848
spec 10435 127 10436
refl 10812
law 10851
subst 10849 10810 9714 10850 10852
subst 10815 10816 10570 10847 10853
* 10807 1
+ 10433 10839
= 10855 10856
spec 10449 10804 10450
spec 10857 127 10858
subst 10809 10812 10570 10854 10859
= 9035 10243
= 9034 1
+ 1 10243
* 5 10863
* 17 10456
= 10865 1
* 5 10243
+ 59 10867
* 17 7578
+ 69 10869
= 10870 1
+ 64 10867
+ 6645 10869
= 10873 10467
= 10869 1
* 64 435
spec 10435 435 10436
= 6633 6655
refl 1549
law 10879
subst 10878 59 64 10481 10880
= 1 6633
spec 84 435 10486
subst 10882 1549 10867 10883 10880
subst 10875 1549 10876 10881 10884
subst 10875 10876 10804 10877 10885
refl 10872
law 10887
subst 10874 10867 10804 10886 10888
+ 1 10869
= 10870 10890
refl 10868
law 10892
subst 10891 59 64 10481 10893
subst 10871 10872 10805 10889 10894
* 112 8
+ 148 324
= 10896 10897
all 10898
spec 74 5 2429
spec 10899 1 10900
spec 72 10243 10901
subst 10866 10868 10805 10895 10902
= 9034 70
= 983 1
* 8841 1
= 10522 1
+ 55 10251
= 10525 1
+ 1 10251
= 10528 8
refl 10910
law 10912
subst 10911 10251 10243 10256 10913
+ 1 7586
= 10525 10915
spec 56 1 2429
refl 10908
law 10918
subst 10916 55 1 10917 10919
subst 10909 10910 10863 10914 10920
spec 9236 1 9237
subst 10907 10908 10863 10921 10922
= 983 64
refl 7888
law 10925
subst 10924 634 8841 8890 10926
subst 10905 10906 10863 10923 10927
refl 9027
law 10929
subst 10904 7888 10863 10928 10930
subst 10862 10864 10805 10903 10931
subst 10861 9027 10805 10932 9444
subst 10803 10806 10570 10860 10933
refl 10800
law 10935
subst 10802 9028 10570 10934 10936
* 1 9035
= 9036 10938
refl 9029
law 10940
subst 10939 844 8725 8832 10941
subst 10569 10800 10571 10937 10942
subst 10569 10571 9726 10799 10943
refl 9033
law 10945
subst 10568 9029 9726 10944 10946
subst 9041 10096 9735 10566 10947
subst 9041 9735 9730 10095 10948
subst 9731 9033 9730 10949 10946
* 5 9707
* 1 10951
+ 10952 10385
+ 10804 10953
+ 64 10954
+ 112 127
* 10955 10956
* 17 9738
* 5 10958
+ 10959 10388
+ 7554 10960
+ 6645 10961
+ 127 435
* 10962 10963
= 10964 1
+ 9703 9714
+ 10966 9765
+ 9749 6641
+ 10968 9770
= 10969 1
+ 10968 1
= 10971 9830
spec 10154 9714 10155
spec 10972 9765 10973
subst 10970 9775 9730 9828 10974
* 64 10956
* 10954 10956
+ 10976 10977
* 6645 10963
* 10961 10963
+ 10979 10980
= 10981 1
+ 10966 10977
+ 10968 10980
= 10984 10971
= 10980 1
+ 9706 9717
+ 10987 9842
+ 9751 9737
+ 10989 9847
= 10990 1
+ 10989 1
= 10992 9896
* 112 9742
* 17 10994
+ 10995 5
+ 10996 1
+ 10995 8
= 10997 10998
all 10999
spec 23 9706 2429
spec 11000 9717 11001
spec 10993 9842 11002
subst 10991 9859 9765 9894 11003
* 10804 10956
* 10953 10956
+ 11005 11006
* 7554 10963
* 10960 10963
+ 11008 11009
= 11010 1
+ 10987 11006
+ 10989 11009
= 11013 10992
= 11009 1
+ 9710 9720
+ 11016 9916
+ 9754 9741
+ 11018 9921
= 11019 1
+ 11018 1
= 11021 9964
* 435 9948
* 112 11023
* 17 11024
+ 11025 5
+ 11026 1
+ 11025 8
= 11027 11028
all 11029
spec 23 9710 2429
spec 11030 9720 11031
spec 11022 9916 11032
subst 11020 9940 9842 9962 11033
* 10952 10956
* 10385 10956
+ 11035 11036
* 10959 10963
* 10388 10963
+ 11038 11039
= 11040 1
+ 11016 11036
+ 11018 11039
= 11043 11021
= 11039 1
* 10385 127
+ 10393 11046
* 10388 435
+ 10396 11048
= 11049 1
+ 9712 11046
+ 9757 11048
= 11052 9794
= 11048 1
* 1 10711
* 7580 435
* 5 11056
= 11057 59
= 11056 1
subst 11059 10705 9722 10710 10712
refl 11055
law 11061
subst 11058 10711 9722 11060 11062
spec 10424 127 10425
subst 11054 11055 9723 11063 11064
refl 11051
law 11066
subst 11053 11046 9723 11065 11067
+ 1 11048
= 11049 11069
refl 11047
law 11071
subst 11070 10393 9712 10427 11072
subst 11050 11051 9916 11068 11073
* 10388 128
+ 10396 10422
= 11075 11076
* 112 761
* 17 11078
* 11079 8
* 11079 5
* 11079 1
+ 11081 11082
= 11080 11083
all 11084
spec 74 10385 2429
spec 11085 112 11086
spec 11077 127 11087
subst 11045 11047 9916 11074 11088
refl 11042
law 11090
subst 11044 11036 9916 11089 11091
+ 1 11039
= 11040 11093
= 11038 1
* 10952 112
* 10952 127
+ 11096 11097
* 10959 127
* 10959 435
+ 11099 11100
= 11101 1
+ 9710 11097
+ 9754 11100
= 11104 9792
= 11100 1
* 10951 127
* 1 11107
* 10958 435
* 5 11109
= 11110 59
= 11109 1
* 9707 127
* 5 11113
* 9738 435
* 17 11115
= 11116 70
= 11115 1
* 435 9721
* 583 9742
= 11120 1
* 9715 583
* 9707 1
* 435 6629
= 11123 11124
spec 10630 435 10631
spec 11125 583 11126
* 10826 583
* 10617 590
= 11129 7558
refl 11128
law 11131
subst 11130 10826 9715 10830 11132
= 1 11129
* 10617 1
* 583 10251
= 11135 11136
spec 6693 127 6694
spec 11137 583 11138
subst 11134 11128 11119 11139 11132
subst 11121 11128 11122 11133 11140
subst 11121 11122 9718 11127 11141
* 435 10206
* 583 10635
= 11144 6629
refl 11143
law 11146
subst 11145 10206 9721 10638 11147
* 9738 1
* 583 6628
= 11149 11150
spec 6693 583 6694
spec 11151 127 11152
subst 11118 11143 11119 11148 11153
subst 11118 11119 9718 11142 11154
refl 11114
law 11156
subst 11117 11113 9718 11155 11157
* 10958 1
* 17 11149
= 11159 11160
spec 6671 9707 6672
spec 11161 127 11162
subst 11112 11114 9719 11158 11163
refl 11108
law 11165
subst 11111 11107 9719 11164 11166
* 10959 1
* 5 11159
= 11168 11169
spec 85 10951 10248
spec 11170 127 11171
subst 11106 11108 9720 11167 11172
refl 11103
law 11174
subst 11105 11097 9720 11173 11175
+ 1 11100
= 11101 11177
= 11099 1
* 10951 112
* 1 11180
* 10958 127
* 5 11182
= 11183 59
= 11182 1
* 9707 112
* 5 11186
* 9738 127
* 17 11188
= 11189 70
= 11188 1
* 435 6652
* 583 10410
= 11193 6629
refl 11192
law 11195
subst 11194 6652 9092 10413 11196
spec 11151 112 11152
subst 11191 11192 10187 11197 11198
subst 11191 10187 9708 10221 11199
refl 11187
law 11201
subst 11190 11186 9708 11200 11202
spec 11161 112 11162
subst 11185 11187 9709 11203 11204
refl 11181
law 11206
subst 11184 11180 9709 11205 11207
spec 11170 112 11171
subst 11179 11181 9710 11208 11209
refl 11098
law 11211
subst 11178 11096 9710 11210 11212
subst 11102 11103 11016 11176 11213
* 10959 128
+ 11099 11168
= 11215 11216
* 112 9948
* 17 11218
* 11219 8
* 11219 5
* 11219 1
+ 11221 11222
= 11220 11223
all 11224
spec 74 10952 2429
spec 11225 112 11226
spec 11217 127 11227
subst 11095 11098 11016 11214 11228
refl 11037
law 11230
subst 11094 11035 11016 11229 11231
subst 11041 11042 11017 11092 11232
* 10960 1
+ 11168 10422
= 11234 11235
+ 11219 5
* 11237 1
+ 11222 59
= 11238 11239
all 11240
spec 80 10952 2429
spec 11241 10385 11242
spec 11236 10956 11243
subst 11015 11037 11017 11233 11244
subst 11015 11017 9842 11034 11245
refl 11012
law 11247
subst 11014 11006 9842 11246 11248
+ 1 11009
= 11010 11250
= 11008 1
* 10804 112
+ 11253 10811
* 7554 127
+ 11255 10813
= 11256 1
+ 9706 10811
+ 9751 10813
= 11259 9785
refl 11258
law 11261
subst 11260 10811 9717 10844 11262
= 11256 10848
= 11255 1
* 1 10288
* 6664 127
* 5 11267
= 11268 59
= 11267 1
subst 11270 10282 9705 10287 10289
refl 11266
law 11272
subst 11269 10288 9705 11271 11273
spec 10841 112 10842
subst 11265 11266 9706 11274 11275
refl 11254
law 11277
subst 11264 11253 9706 11276 11278
subst 11257 11258 10987 11263 11279
* 7554 128
+ 11255 10839
= 11281 11282
* 17 9161
* 11284 8
* 11284 5
* 11284 1
+ 11286 11287
= 11285 11288
all 11289
spec 74 10804 2429
spec 11290 112 11291
spec 11283 127 11292
subst 11252 11254 10987 11280 11293
refl 11007
law 11295
subst 11251 11005 10987 11294 11296
subst 11011 11012 10988 11249 11297
* 10961 1
+ 10839 11234
= 11299 11300
+ 11284 5
* 11302 1
+ 11287 59
= 11303 11304
all 11305
spec 80 10804 2429
spec 11306 10953 11307
spec 11301 10956 11308
subst 10986 11007 10988 11298 11309
subst 10986 10988 9765 11004 11310
refl 10983
law 11312
subst 10985 10977 9765 11311 11313
+ 1 10980
= 10981 11315
= 10979 1
+ 10392 10810
+ 10395 6710
= 11319 1
+ 9703 10810
+ 9749 6710
= 11322 9778
refl 11321
law 11324
subst 11323 10810 9714 10850 11325
+ 1 6710
= 11319 11327
refl 11318
law 11329
subst 11328 10392 9703 10437 11330
subst 11320 11321 10966 11326 11331
* 6645 128
+ 10395 10433
= 11333 11334
* 6647 8
* 6647 5
+ 11337 6711
= 11336 11338
all 11339
spec 74 64 2429
spec 11340 112 11341
spec 11335 127 11342
subst 11317 11318 10966 11332 11343
refl 10978
law 11345
subst 11316 10976 10966 11344 11346
subst 10982 10983 10967 11314 11347
* 10962 1
+ 10433 11299
= 11349 11350
spec 10449 10954 10450
spec 11351 10956 11352
subst 10965 10978 10967 11348 11353
subst 10965 10967 9730 10975 11354
* 10955 902
* 10962 1696
= 11357 11349
+ 1 435
= 2357 11359
spec 15 127 2429
spec 11360 112 11361
refl 11356
law 11363
subst 11358 902 10956 11362 11364
* 1 1696
= 9025 11366
= 9024 1
* 10456 10863
* 10458 10456
= 11370 1
+ 10805 10953
+ 10807 1
+ 7554 1
+ 6645 11374
= 11373 11375
+ 10445 1
+ 6647 8
= 11377 11378
all 11379
spec 23 64 2429
spec 11380 10804 11381
spec 11376 10953 11382
* 7578 10863
+ 10864 11384
* 7580 10456
+ 10865 11386
= 11387 1
+ 10805 11384
+ 10807 11386
= 11390 11373
= 11386 1
+ 10385 10952
+ 10388 1
+ 1 10388
= 11394 11395
spec 15 10385 2429
spec 11396 10952 11397
* 7578 10243
+ 10245 11399
* 7580 7578
+ 10462 11401
= 11402 1
+ 10385 11399
+ 10388 11401
= 11405 11394
= 11401 1
* 5 10659
* 5 9738
* 17 11409
= 11410 1
* 64 9707
spec 10435 9707 10436
* 59 9707
* 69 9738
* 1 9738
= 11415 11416
refl 11414
law 11418
subst 11417 59 64 10481 11419
= 1 11415
spec 84 9707 10486
subst 11421 11414 11408 11422 11419
subst 11411 11414 11412 11420 11423
subst 11411 11412 10952 11413 11424
* 583 10243
* 5 11426
* 590 7578
* 17 11428
= 11429 70
= 11428 1
* 1 10617
* 5 10619
= 11433 59
refl 11432
law 11435
subst 11434 10617 9707 10622 11436
* 6655 435
spec 10676 435 10677
* 6629 435
* 6689 583
= 11441 6655
refl 11440
law 11443
subst 11442 6629 6655 10493 11444
= 1 11441
spec 6692 435 10687
subst 11446 11440 11426 11447 11444
subst 11431 11440 11438 11445 11448
subst 11431 11438 11432 11439 11449
subst 11431 11432 10659 11437 11450
refl 11427
law 11452
subst 11430 11426 10659 11451 11453
spec 7583 10243 7584
subst 11407 11427 11408 11454 11455
subst 11407 11408 10952 11425 11456
refl 11404
law 11458
subst 11406 11399 10952 11457 11459
+ 1 11401
= 11402 11461
refl 11400
law 11463
subst 11462 10245 10385 10499 11464
subst 11403 11404 11393 11460 11465
* 7580 8
+ 10462 7581
= 11467 11468
* 11078 8
* 11078 5
* 11078 1
+ 11471 11472
= 11470 11473
all 11474
spec 74 7578 2429
spec 11475 1 11476
spec 11469 10243 11477
subst 11392 11400 11393 11466 11478
subst 11392 11393 10953 11398 11479
refl 11389
law 11481
subst 11391 11384 10953 11480 11482
+ 1 11386
= 11387 11484
refl 11385
law 11486
subst 11485 10864 10805 10903 11487
subst 11388 11389 11372 11483 11488
spec 10511 10863 10517
subst 11371 11385 11372 11489 11490
subst 11371 11372 10955 11383 11491
* 10456 7888
* 10458 983
= 11494 10509
refl 11493
law 11496
subst 11495 7888 10863 10928 11497
* 1 983
= 9024 11499
refl 7889
law 11501
subst 11500 983 10456 10547 11502
subst 11368 11493 11369 11498 11503
subst 11368 11369 10955 11492 11504
refl 7890
law 11506
subst 11367 7889 10955 11505 11507
subst 9026 11356 10957 11365 11508
subst 9026 10957 9730 11355 11509
subst 9026 9730 9033 10950 11510
subst 9026 9033 7891 9701 11511
mp 7892 9023 11512
mp 7887 2429 11513
intro 11514
gen 11515
mp 6548 6549 11516
intro 11517
dne 11518
mp 7856 2429 11519
intro 11520
gen 11521
mp 6548 6549 11522
intro 11523
dne 11524
mp 7824 2429 11525
intro 11526
gen 11527
mp 6548 6549 11528
intro 11529
dne 11530
intro 11531
intro 11532
intro 11533
gen 11534
gen 11535
gen 11536
gen 11537
gen 11538
mp 1734 7799 11539
intro 11540
mp 1221 2429 2429
intro 11542
intro 11543
mp 1223 2429 11544
intro 11545
dne 11546
spec 1116 112 2429
mp 1044 11548 2429
intro 11549
mp 1118 11547 11550
= 6637 112
= 6638 127
* 3092 590
= 11554 435
* 10826 761
= 11556 583
* 10617 794
= 11558 1
= 1 590
= 5613 1132
imp 11561 89
all 11562
imp 11563 89
+ 1137 794
= 17 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 89
imp 1128 11573
imp 11574 89
imp 11575 89
imp 247 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
= 6789 2552
imp 11585 89
all 11586
imp 11587 89
+ 2557 904
= 17 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
imp 11596 89
imp 2549 11597
imp 11598 89
imp 11599 89
imp 247 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
= 736 2552
imp 11609 89
all 11610
imp 11611 89
+ 2557 112
= 17 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
imp 11620 89
imp 2549 11621
imp 11622 89
imp 11623 89
imp 247 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
= 590 1
imp 11632 11633
imp 11608 11634
= 736 2656
imp 11636 89
all 11637
imp 11638 89
+ 2661 112
= 17 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11639 11645
imp 11646 89
imp 11647 89
imp 2653 11648
imp 11649 89
imp 11650 89
imp 247 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 104
imp 2681 11660
all 11661
spec 1451 904 2429
spec 11662 583 11663
spec 11635 17 11664
mp 11584 11665 2429
mp 1157 11666 2429
refl 583
law 11668
subst 11560 583 17 11667 11669
* 10243 794
= 11671 112
= 1 583
= 4851 1169
imp 11674 89
all 11675
imp 11676 89
+ 1174 761
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11677 11683
imp 11684 89
imp 11685 89
imp 1165 11686
imp 11687 89
imp 11688 89
imp 247 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
= 736 1132
imp 11698 89
all 11699
imp 11700 89
+ 1137 112
= 17 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11701 11707
imp 11708 89
imp 11709 89
imp 1128 11710
imp 11711 89
imp 11712 89
imp 247 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
= 583 1
imp 11721 11722
imp 11584 11723
imp 11632 104
imp 2577 11725
all 11726
spec 1451 794 2429
spec 11727 435 11728
spec 11724 5 11729
mp 11697 11730 2429
mp 1194 11731 2429
refl 435
law 11733
subst 11673 435 5 11732 11734
* 70 794
= 11736 112
= 1 435
= 1107 1523
imp 11739 89
all 11740
imp 11741 89
+ 1528 590
= 17 11743
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 11742 11748
imp 11749 89
imp 11750 89
imp 1520 11751
imp 11752 89
imp 11753 89
imp 247 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
= 4851 1488
imp 11763 89
all 11764
imp 11765 89
+ 1493 761
= 17 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 11774 89
imp 1485 11775
imp 11776 89
imp 11777 89
imp 247 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 8927 3091
imp 11786 11787
= 736 1169
imp 11789 89
all 11790
imp 11791 89
+ 1174 112
= 17 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 89
imp 1165 11801
imp 11802 89
imp 11803 89
imp 247 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 104
imp 1194 11813
all 11814
spec 1451 590 2429
spec 11815 127 11816
spec 11788 1 11817
mp 11762 11818 2429
imp 582 286
all 11820
all 11821
* 369 5
s 11823
= 633 11824
imp 11825 89
all 11826
imp 11827 89
* 1 11824
+ 11829 127
= 17 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11828 11835
imp 11836 89
imp 11837 89
imp 11822 11838
imp 11839 89
imp 11840 89
imp 247 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
+ 794 590
= 1119 11850
+ 1 127
+ 1 761
= 11852 11853
= 127 761
imp 11854 11855
= 11359 13
= 435 5
imp 11857 11858
all 11859
spec 46 112 2429
spec 11860 590 11861
spec 11856 794 11862
= 2986 1
+ 904 761
= 1 11865
refl 11850
law 11867
subst 11866 11850 904 2429 11868
subst 11864 904 11850 11869 2429
mp 11851 11863 11870
subst 11849 112 590 11871 2429
mp 3170 11819 11872
refl 127
law 11874
subst 11738 127 1 11873 11875
subst 11737 1 127 11876 2429
subst 11672 5 435 11735 11877
subst 11559 17 583 11670 11878
intro 11879
mp 1196 2429 2429
intro 11881
intro 11882
mp 1198 2429 11883
intro 11884
dne 11885
mp 1196 11880 11886
intro 11887
mp 1009 2429 2429
intro 11889
intro 11890
mp 1198 2429 11891
intro 11892
dne 11893
mp 1009 11888 11894
intro 11895
mp 1199 2429 2429
intro 11897
intro 11898
mp 1201 2429 11899
intro 11900
dne 11901
mp 1199 11896 11902
intro 11903
mp 1194 2429 2429
intro 11905
intro 11906
mp 1201 2429 11907
intro 11908
dne 11909
mp 1194 11904 11910
intro 11911
mp 1202 2429 2429
intro 11913
intro 11914
mp 1204 2429 11915
intro 11916
dne 11917
mp 1202 11912 11918
intro 11919
mp 1157 2429 2429
intro 11921
intro 11922
mp 1204 2429 11923
intro 11924
dne 11925
mp 1157 11920 11926
intro 11927
mp 1205 2429 2429
intro 11929
intro 11930
mp 1207 2429 11931
intro 11932
dne 11933
mp 1205 11928 11934
intro 11935
mp 1120 2429 2429
intro 11937
intro 11938
mp 1207 2429 11939
intro 11940
dne 11941
mp 1120 11936 11942
intro 11943
mp 1208 11944 2429
mp 11557 2429 11945
intro 11946
gen 11947
mp 1210 2429 11948
intro 11949
dne 11950
mp 11555 2429 11951
intro 11952
gen 11953
mp 1213 2429 11954
intro 11955
dne 11956
mp 11553 2429 11957
intro 11958
gen 11959
mp 1216 2429 11960
intro 11961
dne 11962
mp 11552 2429 11963
intro 11964
gen 11965
mp 1219 11551 11966
intro 11967
dne 11968
intro 11969
intro 11970
intro 11971
intro 11972
intro 11973
gen 11974
gen 11975
gen 11976
gen 11977
gen 11978
gen 11979
gen 11980
mp 1464 11541 11981
intro 11982
= 633 7708
imp 11984 89
all 11985
imp 11986 89
+ 7713 127
= 17 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
imp 11995 89
imp 7706 11996
imp 11997 89
imp 11998 89
imp 247 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 7733 104
imp 12007 12008
all 12009
all 12010
imp 1451 12011
all 12012
imp 1351 104
imp 1292 12014
all 12015
all 12016
ind 1451
spec 1353 5 2429
mp 1292 12019 2429
subst 3144 51 1 7694 12020
intro 12021
intro 12022
gen 12023
gen 12024
mp 12017 12018 12025
= 17 374
imp 12027 89
imp 1009 12028
imp 12029 89
imp 12030 89
all 12031
= 169 913
imp 12033 89
all 12034
imp 12035 89
imp 12036 286
all 12037
all 12038
* 4409 5
s 12040
= 736 12041
imp 12042 89
all 12043
imp 12044 89
* 1 12041
+ 12046 112
= 17 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12045 12052
imp 12053 89
imp 12054 89
imp 12039 12055
imp 12056 89
imp 12057 89
imp 247 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
= 5 642
imp 12067 89
imp 6598 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12066 12073
spec 1422 17 2429
spec 12074 5 12075
mp 12007 12076 2429
= 17 642
imp 12078 89
imp 6598 12079
imp 12080 89
imp 12081 89
all 12082
= 633 12041
imp 12084 89
all 12085
imp 12086 89
+ 12046 127
= 17 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
imp 12095 89
imp 12039 12096
imp 12097 89
imp 12098 89
imp 247 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
= 169 1053
imp 12108 89
all 12109
imp 12110 89
imp 12111 286
all 12112
all 12113
* 4777 5
s 12115
= 736 12116
imp 12117 89
all 12118
imp 12119 89
* 1 12116
+ 12121 112
= 17 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12120 12127
imp 12128 89
imp 12129 89
imp 12114 12130
imp 12131 89
imp 12132 89
imp 247 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
= 5 7888
imp 12142 89
imp 6546 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12141 12148
spec 1422 112 2429
spec 12149 5 12150
mp 12107 12151 2429
= 9043 1
mp 12078 2429 2429
intro 12154
intro 12155
mp 12080 2429 12156
intro 12157
dne 12158
subst 2514 17 642 12159 3018
= 9043 7888
imp 6546 3144
imp 940 12162
imp 3143 104
imp 1830 12164
all 12165
spec 12166 5 2429
spec 12163 1 12167
= 112 639
imp 12169 89
imp 975 12170
mp 975 2429 2429
intro 12172
intro 12173
mp 12171 2429 12174
intro 12175
dne 12176
mp 975 12168 12177
mp 6598 2429 2429
intro 12179
intro 12180
mp 12080 2429 12181
intro 12182
dne 12183
mp 6598 12178 12184
refl 639
law 12186
subst 12161 5 1 12185 12187
subst 12153 642 17 12160 12188
mp 12169 2429 2429
intro 12190
intro 12191
mp 12171 2429 12192
intro 12193
dne 12194
subst 2513 639 17 12189 12195
mp 2512 2429 12196
intro 12197
gen 12198
mp 12083 12152 12199
intro 12200
dne 12201
mp 37 2429 12202
intro 12203
gen 12204
mp 12032 12077 12205
intro 12206
dne 12207
intro 12208
intro 12209
gen 12210
gen 12211
intro 12212
gen 12213
mp 12013 12026 12214
mp 1452 11983 12215
intro 12216
imp 12032 89
= 112 642
imp 12219 89
imp 6598 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
s 9043
= 7 12226
imp 12227 89
all 12228
imp 12229 89
* 1 12226
+ 12231 5
= 112 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12230 12237
imp 12238 89
imp 12239 89
all 12240
= 435 259
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 257 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
all 12251
spec 406 5 2429
spec 12252 1 12253
spec 404 112 12254
= 127 7888
imp 12256 89
imp 6546 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
spec 12260 1 2429
= 127 240
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 238 12268
imp 12269 89
= 583 259
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 257 12275
imp 12276 89
= 583 278
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 276 12282
imp 12283 89
imp 12277 12284
imp 979 12285
all 12286
all 12287
= 169 984
imp 12289 89
all 12290
imp 12291 89
+ 989 17
= 127 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 12292 12298
imp 12299 89
imp 12300 89
imp 12288 12301
imp 12302 89
imp 12303 89
imp 12270 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
spec 6596 17 2429
s 9068
= 232 12311
imp 12312 89
all 12313
imp 12314 89
* 1 12311
+ 12316 51
= 112 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 12315 12322
imp 12323 89
* 270 127
s 12325
= 269 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 267
= 435 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
imp 818 12339
imp 1382 12340
all 12341
all 12342
imp 12343 12240
imp 12344 89
imp 12345 89
imp 12324 12346
imp 12347 89
spec 12307 5 2429
mp 12324 2429 2429
= 7 455
imp 12351 89
all 12352
imp 12353 89
* 1 455
+ 12355 5
= 583 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
+ 11824 1
* 3973 435
s 12365
= 12364 12366
imp 12367 89
all 12368
imp 12369 89
* 1 12366
+ 12371 11823
= 583 12372
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
imp 12370 12377
imp 12378 89
imp 12363 12379
imp 4948 12380
* 270 583
s 12382
= 269 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 267
= 590 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
imp 599 12396
imp 12111 12397
all 12398
spec 12399 5 2429
spec 12381 1 12400
= 2239 948
imp 12402 89
all 12403
imp 12404 89
= 736 5
imp 12406 89
all 12407
imp 12408 89
imp 2539 12409
imp 4915 12410
imp 108 5160
imp 4215 12412
all 12413
spec 125 6 2429
spec 12414 583 12415
spec 12411 844 12416
mp 1382 12417 2429
spec 102 583 2429
mp 12405 12418 12419
mp 7703 12401 12420
mp 818 12421 2429
intro 12422
intro 12423
gen 12424
gen 12425
mp 12343 2429 12426
mp 12239 12427 2429
intro 12428
mp 12345 12350 12429
intro 12430
mp 12348 12349 12431
intro 12432
mp 12309 12310 12433
intro 12434
mp 6598 2429 12435
+ 1387 1
* 1653 17
s 12438
= 12437 12439
imp 12440 89
all 12441
imp 12442 89
* 1 12439
+ 12444 1386
= 112 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12443 12450
imp 12451 89
= 633 12439
imp 12453 89
all 12454
imp 12455 89
+ 12444 127
= 112 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12456 12462
imp 12463 89
* 4409 112
s 12465
= 912 12466
imp 12467 89
all 12468
imp 12469 89
* 1 12466
+ 12471 435
= 127 12472
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 12470 12477
imp 12478 89
= 7 12466
imp 12480 89
all 12481
imp 12482 89
+ 12471 5
= 127 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
imp 12491 2513
imp 12479 12492
* 4777 127
s 12494
= 169 12495
imp 12496 89
all 12497
imp 12498 89
* 1 12495
+ 12500 17
= 435 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12499 12506
imp 12507 89
= 7 12495
imp 12509 89
all 12510
imp 12511 89
+ 12500 5
= 435 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
imp 12520 104
imp 12508 12521
all 12522
= 169 455
imp 12524 89
all 12525
imp 12526 89
+ 12355 17
= 583 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
imp 12363 104
imp 12535 12536
all 12537
all 12538
= 590 533
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 531 12544
imp 12545 89
= 590 688
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 687 12551
imp 12552 89
imp 12553 104
imp 12546 12554
all 12555
all 12556
all 12557
spec 701 17 2429
spec 12558 5 12559
spec 12539 632 12560
spec 12523 112 12561
spec 12493 642 12562
mp 12464 12563 2429
= 912 634
imp 12565 89
all 12566
imp 12567 89
= 3095 844
imp 12569 89
all 12570
imp 12571 89
s 9046
= 7 12573
imp 12574 89
all 12575
imp 12576 89
* 1 12573
+ 12578 5
= 127 12579
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 12577 12584
imp 12585 89
+ 984 1
= 12587 12466
imp 12588 89
all 12589
imp 12590 89
+ 12471 983
= 127 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12591 12597
imp 12598 89
imp 12586 12599
imp 12572 12600
imp 7703 12340
all 12602
spec 12603 127 2429
spec 12601 1 12604
spec 92 632 2429
mp 12568 12605 12606
mp 12239 12607 2429
mp 12452 12564 12608
mp 12219 12436 12609
intro 12610
mp 12222 12263 12611
intro 12612
mp 12262 2429 12613
intro 12614
gen 12615
mp 12241 12255 12616
intro 12617
dne 12618
intro 12619
mp 1366 2429 2429
intro 12621
intro 12622
mp 1368 2429 12623
intro 12624
dne 12625
mp 1366 12620 12626
intro 12627
mp 851 2429 2429
intro 12629
intro 12630
mp 1368 2429 12631
intro 12632
dne 12633
mp 851 12628 12634
intro 12635
mp 1369 2429 2429
intro 12637
intro 12638
mp 1371 2429 12639
intro 12640
dne 12641
mp 1369 12636 12642
intro 12643
mp 247 2429 2429
intro 12645
intro 12646
mp 1371 2429 12647
intro 12648
dne 12649
mp 247 12644 12650
intro 12651
mp 1372 12652 2429
mp 12225 2429 12653
intro 12654
gen 12655
mp 1374 2429 12656
intro 12657
dne 12658
mp 12218 2429 12659
intro 12660
gen 12661
mp 1377 2429 12662
intro 12663
dne 12664
intro 12665
gen 12666
gen 12667
mp 1423 12217 12668
intro 12669
= 5 51
= 17 51
= 633 12311
imp 12673 89
all 12674
imp 12675 89
+ 12316 127
= 112 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
= 7 12311
imp 12685 89
all 12686
imp 12687 89
+ 12316 5
= 112 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 3445
imp 12684 12697
s 9071
= 169 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 17
= 127 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
= 7 12699
imp 12713 89
all 12714
imp 12715 89
+ 12704 5
= 127 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
imp 12724 104
imp 12712 12725
all 12726
= 583 533
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 531 12732
imp 12733 89
= 583 688
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 687 12739
imp 12740 89
imp 12741 104
imp 12734 12742
all 12743
all 12744
all 12745
spec 701 5 2429
spec 12746 1 12747
spec 699 0 12748
spec 12727 17 12749
spec 12698 51 12750
mp 1339 12751 2429
mp 247 12752 2429
intro 12753
mp 1339 2429 2429
intro 12755
intro 12756
mp 1341 2429 12757
intro 12758
dne 12759
mp 1339 12754 12760
intro 12761
mp 289 2429 2429
intro 12763
intro 12764
mp 1341 2429 12765
intro 12766
dne 12767
mp 289 12762 12768
intro 12769
mp 1342 2429 2429
intro 12771
intro 12772
mp 1344 2429 12773
intro 12774
dne 12775
mp 1342 12770 12776
intro 12777
mp 1344 2429 12647
intro 12779
dne 12780
mp 247 12778 12781
intro 12782
mp 1345 12783 2429
mp 12672 2429 12784
intro 12785
gen 12786
mp 1347 2429 12787
intro 12788
dne 12789
mp 12671 2429 12790
intro 12791
gen 12792
mp 1350 2429 12793
intro 12794
dne 12795
intro 12796
gen 12797
mp 1354 12670 12798
intro 12799
imp 204 89
spec 630 1 2429
spec 629 5 12802
mp 12801 12803 2429
mp 186 2429 12804
intro 12805
dne 12806
intro 12807
gen 12808
gen 12809
mp 1327 12800 12810
intro 12811
imp 251 1241
= 2 17
imp 12814 89
all 12815
imp 12816 89
= 1243 435
imp 940 1301
imp 12819 89
imp 12820 89
imp 12818 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12817 12835
imp 12836 89
imp 12813 12837
imp 12838 89
* 55 51
= 12840 1
+ 0 5
= 12842 5
+ 0 17
= 12844 17
= 12840 5
= 736 0
imp 12847 89
all 12848
imp 12849 89
imp 12850 1241
= 2 112
imp 12852 89
all 12853
imp 12854 89
= 1243 583
imp 1080 1301
imp 12857 89
imp 12858 89
imp 12856 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12855 12873
imp 12874 89
imp 12851 12875
imp 12876 89
imp 12846 12877
imp 1412 12878
imp 301 12879
imp 1447 12880
imp 12845 12881
= 1243 112
= 633 0
imp 12884 89
all 12885
imp 12886 89
imp 12887 1241
= 2 127
imp 12889 89
all 12890
imp 12891 89
= 1243 590
imp 1806 1301
imp 12894 89
imp 12895 89
imp 12893 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12892 12910
imp 12911 89
imp 12888 12912
imp 12913 89
imp 1294 12914
imp 1009 12915
imp 1292 12916
imp 6299 12917
imp 12883 12918
all 12919
+ 0 127
= 12921 127
= 912 0
imp 12923 89
all 12924
imp 12925 89
imp 12926 1241
= 2 435
imp 12928 89
all 12929
imp 12930 89
= 1243 761
imp 1513 1301
imp 12933 89
imp 12934 89
imp 12932 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12931 12949
imp 12950 89
imp 12927 12951
imp 12952 89
imp 1294 12953
imp 6598 12954
imp 1292 12955
imp 1268 12956
imp 12922 12957
all 12958
all 12959
= 3095 0
imp 12961 89
all 12962
imp 12963 89
imp 12964 1241
= 2 583
imp 12966 89
all 12967
imp 12968 89
= 1243 794
imp 4383 1301
imp 12971 89
imp 12972 89
imp 12970 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12969 12987
imp 12988 89
imp 12965 12989
imp 12990 89
imp 1294 12991
imp 1009 12992
imp 1292 12993
imp 940 12994
imp 12818 12995
all 12996
all 12997
all 12998
= 1107 0
imp 13000 89
all 13001
imp 13002 89
imp 13003 1112
= 2 590
imp 13005 89
all 13006
imp 13007 89
= 1243 904
imp 1292 1200
imp 13010 89
imp 13011 89
imp 1157 13012
imp 13013 89
imp 13014 89
imp 13009 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 13008 13029
imp 13030 89
imp 13004 13031
imp 13032 89
imp 1106 13033
imp 1009 13034
imp 1292 13035
imp 1080 13036
imp 12856 13037
all 13038
all 13039
all 13040
all 13041
spec 6490 0 6491
spec 13042 51 13043
spec 12999 5 13044
spec 12960 1 13045
spec 12920 51 13046
spec 12882 1 13047
spec 3 5 2429
mp 12843 13048 13049
mp 843 13050 2429
mp 301 13051 2429
mp 843 13052 2429
* 233 51
= 13054 1
= 13054 52
refl 12840
law 13057
subst 13056 55 1 10917 13058
subst 13055 52 1 6507 13059
mp 12841 13053 13060
mp 12839 2429 13061
intro 13062
gen 13063
mp 887 6227 13064
intro 13065
dne 13066
gen 13067
mp 1323 12812 13068
intro 13069
spec 181 583 2429
= 4851 5
imp 13072 89
all 13073
imp 13074 89
imp 2243 13075
imp 5486 13076
= 5613 17
imp 13078 89
all 13079
imp 13080 89
= 5613 5
imp 13082 89
all 13083
imp 13084 89
imp 108 13085
imp 13081 13086
all 13087
spec 125 844 2429
spec 13088 435 13089
spec 13077 583 13090
mp 1111 13091 2429
mp 1118 13092 11550
mp 6410 13071 13093
intro 13094
dne 13095
intro 13096
mp 1113 2429 13097
+ 761 583
= 13099 794
imp 3143 3189
imp 13101 89
imp 13102 89
imp 2387 13103
imp 13104 89
imp 13105 89
imp 4383 13106
imp 13107 89
imp 13108 89
imp 13100 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
spec 1218 112 2429
+ 590 435
= 13122 761
= 1107 1488
imp 13124 89
all 13125
imp 13126 89
+ 1493 590
= 17 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
imp 13135 89
imp 1485 13136
imp 13137 89
imp 13138 89
imp 247 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 9325 89
imp 6546 13148
imp 13149 89
imp 13150 89
imp 1548 13151
imp 13152 89
imp 13153 89
imp 13147 13154
imp 13155 89
imp 13156 89
imp 13123 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
spec 13118 17 2429
= 4654 590
= 3095 1523
imp 13168 89
all 13169
imp 13170 89
+ 1528 583
= 17 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13171 13177
imp 13178 89
imp 13179 89
imp 1520 13180
imp 13181 89
imp 13182 89
imp 247 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 9317 89
imp 6598 13192
imp 13193 89
imp 13194 89
imp 1080 13195
imp 13196 89
imp 13197 89
imp 13191 13198
imp 13199 89
imp 13200 89
imp 13167 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
spec 13163 5 2429
spec 13204 1 2429
mp 1044 2429 2429
mp 1080 2429 2429
mp 1106 11889 2429
intro 13211
mp 1627 3359 13212
intro 13213
mp 1744 13210 13214
intro 13215
mp 1747 13209 13216
intro 13217
mp 1750 13208 13218
intro 13219
mp 13206 13207 13220
intro 13221
mp 13165 13166 13222
intro 13223
mp 13120 13121 13224
intro 13225
intro 13226
mp 1221 13098 13227
intro 13228
intro 13229
intro 13230
intro 13231
intro 13232
intro 13233
gen 13234
gen 13235
gen 13236
gen 13237
gen 13238
gen 13239
gen 13240
mp 1236 13070 13241
intro 13242
intro 4131
mp 901 2429 13244
spec 181 5 2429
imp 108 12409
imp 1741 13247
spec 12414 1 12415
spec 13248 5 13249
mp 186 13250 2429
mp 204 13251 2429
mp 6231 13246 13252
intro 13253
dne 13254
intro 13255
mp 1036 13245 13256
intro 13257
intro 13258
gen 13259
gen 13260
mp 1042 13243 13261
intro 13262
imp 358 350
spec 206 5 2429
spec 13264 1 13265
mp 200 13266 2429
imp 2113 89
all 13268
imp 13269 89
spec 13268 1 2429
intro 2429
mp 890 2429 13272
mp 117 2429 2429
intro 13274
dne 13275
intro 13276
mp 891 13273 13277
intro 13278
mp 894 13271 13279
intro 13280
mp 13270 2429 13281
intro 13282
gen 13283
mp 203 13267 13284
intro 13285
dne 13286
mp 897 2429 13287
intro 13288
+ 1 0
= 13290 5
imp 204 13291
imp 108 900
imp 13293 89
imp 13292 13294
imp 13295 89
spec 895 0 2429
= 6264 1
spec 214 1 2429
spec 213 5 13299
mp 204 13300 2429
mp 108 13301 2429
add0 1
law 13303
subst 13298 1 5 13302 13304
intro 13305
mp 13292 2429 13306
mp 13293 13307 13244
intro 13308
mp 13296 13297 13309
intro 13310
mp 897 2429 13311
intro 13312
mp 200 13289 13313
intro 13314
dne 13315
gen 13316
gen 13317
mp 899 13263 13318
intro 13319
imp 1378 89
all 13321
imp 13322 89
imp 888 13323
all 13324
imp 1351 89
all 13326
imp 13327 89
ind 888
spec 13326 51 2429
mp 301 13330 2429
intro 13331
mp 13328 13329 13332
imp 7733 89
all 13334
imp 13335 89
spec 13334 58 2429
* 634 112
s 13338
+ 13339 1
= 13340 7708
imp 13341 89
all 13342
imp 13343 89
+ 7713 13338
= 17 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13344 13350
imp 13351 89
imp 13352 89
imp 7706 13353
imp 13354 89
imp 13355 89
imp 247 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 1412 13364
spec 884 5 2429
spec 13365 1 13366
mp 843 13367 2429
mp 882 13337 13368
intro 13369
mp 13336 2429 13370
intro 13371
gen 13372
mp 887 2429 13373
intro 13374
dne 13375
intro 13376
gen 13377
mp 13325 13333 13378
mp 889 13320 13379
intro 13380
* 634 127
s 13382
+ 13383 1
= 13384 7708
imp 13385 89
all 13386
imp 13387 89
+ 7713 13382
= 17 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 13396 89
imp 7706 13397
imp 13398 89
imp 13399 89
imp 247 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
* 844 435
s 13409
+ 13410 1
= 13411 12041
imp 13412 89
all 13413
imp 13414 89
+ 12046 13409
= 17 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
imp 13423 89
imp 12039 13424
imp 13425 89
imp 13426 89
imp 247 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
= 7 452
imp 13436 89
all 13437
imp 13438 89
* 1 452
+ 13440 5
= 583 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13439 13446
imp 13447 89
imp 13448 266
imp 12036 13449
all 13450
all 13451
imp 13452 89
imp 13423 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 599 266
imp 12111 13461
all 13462
all 13463
imp 13464 89
imp 12129 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
* 369 17
= 794 763
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 760 13479
imp 13480 89
imp 13481 266
imp 754 13482
all 13483
all 13484
imp 13485 89
imp 750 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
all 13494
all 13495
spec 786 5 2429
spec 13496 1 13497
spec 784 369 13498
spec 13473 13474 13499
* 948 583
s 13501
+ 13502 1
= 13503 12116
imp 13504 89
all 13505
imp 13506 89
+ 12121 13501
= 17 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13507 13513
imp 13514 89
imp 13515 89
imp 12114 13516
imp 13517 89
imp 13518 89
imp 247 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
* 913 590
s 13528
+ 13529 1
= 13530 5058
imp 13531 89
all 13532
imp 13533 89
+ 5063 13528
= 17 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13534 13540
imp 13541 89
imp 13542 89
imp 5056 13543
imp 13544 89
imp 13545 89
imp 247 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
= 112 240
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 238 13559
imp 13560 89
= 435 278
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 276 13566
imp 13567 89
imp 12248 13568
imp 12111 13569
all 13570
all 13571
= 112 13508
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13507 13577
imp 13578 89
imp 13579 89
imp 13572 13580
imp 13581 89
imp 13582 89
imp 13561 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
spec 13552 5 2429
spec 13586 1 2429
= 232 12699
imp 13591 89
all 13592
imp 13593 89
+ 12704 51
= 127 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
= 302 844
imp 13603 89
all 13604
imp 13605 89
= 302 948
imp 13607 89
all 13608
imp 13609 89
* 51 127
s 13611
= 7 13612
imp 13613 89
all 13614
imp 13615 89
* 1 13612
+ 13617 5
= 435 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13616 13623
imp 13624 89
imp 13625 12696
imp 13610 13626
spec 13451 0 2429
spec 13627 51 13628
spec 306 435 2429
mp 13606 13629 13630
mp 13602 13631 2429
mp 247 2429 13632
= 5 590
imp 13634 89
* 270 435
s 13636
= 269 13637
imp 13638 89
all 13639
imp 13640 89
* 1 13637
+ 13642 267
= 583 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13641 13648
imp 13649 89
= 5039 913
imp 13651 89
all 13652
imp 13653 89
= 3974 1053
imp 13655 89
all 13656
imp 13657 89
* 3973 583
s 13659
= 7 13660
imp 13661 89
all 13662
imp 13663 89
* 1 13660
+ 13665 5
= 590 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13664 13671
imp 13672 89
* 3973 127
s 13674
= 7 13675
imp 13676 89
all 13677
imp 13678 89
* 1 13675
+ 13680 5
= 435 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13679 13686
imp 13687 89
imp 13673 13688
imp 13658 13689
imp 770 13448
imp 5053 13691
all 13692
spec 13693 6 2429
spec 13690 58 13694
= 3974 6
imp 13696 89
all 13697
imp 13698 89
imp 12409 13699
spec 175 6 2429
spec 13700 590 13701
mp 979 13702 2429
mp 13654 13695 13703
= 736 794
imp 13705 89
all 13706
imp 13707 89
* 369 583
s 13709
= 7 13710
imp 13711 89
all 13712
imp 13713 89
* 1 13710
+ 13715 5
= 590 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13714 13721
imp 13722 89
= 12364 13660
imp 13724 89
all 13725
imp 13726 89
+ 13665 11823
= 590 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13727 13733
imp 13734 89
imp 13723 13735
imp 13708 13736
* 270 590
s 13738
= 269 13739
imp 13740 89
all 13741
imp 13742 89
* 1 13739
+ 13744 267
= 761 13745
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 13743 13750
imp 13751 89
imp 770 13752
imp 908 13753
all 13754
spec 13755 5 2429
spec 13737 1 13756
mp 979 13757 2429
all 13693
imp 1927 804
all 13760
all 13761
= 736 1053
imp 13763 89
all 13764
imp 13765 89
imp 695 13723
imp 13766 13767
imp 13762 13768
* 168 794
s 13770
= 7 13771
imp 13772 89
all 13773
imp 13774 89
* 1 13771
+ 13776 5
= 904 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13775 13782
imp 13783 89
imp 13784 770
imp 1593 13785
all 13786
all 13787
imp 13448 770
imp 5053 13789
imp 13788 13790
all 13791
* 168 904
s 13793
= 7 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 5
= 1045 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
imp 13807 803
imp 582 13808
all 13809
all 13810
imp 599 803
imp 811 13812
imp 13811 13813
all 13814
all 13815
* 168 1045
s 13817
= 7 13818
imp 13819 89
all 13820
imp 13821 89
* 1 13818
+ 13823 5
= 1166 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13822 13829
imp 13830 89
= 904 592
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 589 13836
imp 13837 89
imp 13831 13838
imp 582 13839
all 13840
all 13841
= 761 714
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 712 13847
imp 13848 89
imp 13849 13784
imp 811 13850
imp 13842 13851
all 13852
all 13853
all 13854
* 168 1166
s 13856
= 7 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 5
= 1129 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13870 599
imp 582 13871
all 13872
all 13873
imp 818 13807
imp 811 13875
imp 13874 13876
all 13877
all 13878
all 13879
all 13880
= 1158 796
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 793 13886
imp 13887 89
imp 13888 599
imp 582 13889
all 13890
all 13891
= 1166 592
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 589 13897
imp 13898 89
imp 818 13899
imp 811 13900
imp 13892 13901
all 13902
all 13903
all 13904
all 13905
all 13906
spec 827 435 2429
spec 13907 127 13908
spec 13881 112 13909
spec 13855 17 13910
spec 13816 948 13911
spec 13792 5 13912
spec 13769 1 13913
mp 13759 13914 2429
mp 12036 13915 2429
mp 266 13916 2429
mp 13448 13758 13917
mp 13650 13704 13918
intro 13919
= 25 761
imp 13921 89
all 13922
imp 13923 89
imp 3144 89
imp 13925 12409
imp 121 13926
spec 210 5 2429
spec 13927 590 13928
= 736 6
imp 13930 89
all 13931
imp 13932 89
imp 13933 121
spec 338 5 2429
spec 13934 590 13935
mp 12036 13936 2429
mp 13924 13929 13937
mp 13635 13938 2429
mp 979 13920 13939
mp 285 2429 13940
intro 13941
* 6 17
s 13943
+ 13944 1
s 6
* 13946 127
s 13947
= 13945 13948
imp 13949 89
all 13950
imp 13951 89
* 1 13948
+ 13953 13943
= 435 13954
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 13952 13959
imp 13960 89
subst 3094 5 590 2429 3180
+ 1055 1
* 1931 127
s 13964
= 13963 13965
imp 13966 89
all 13967
imp 13968 89
* 1 13965
+ 13970 1054
= 435 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13969 13976
imp 13977 89
= 7 7894
imp 13979 89
all 13980
imp 13981 89
* 1 7894
+ 13983 5
= 127 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13982 13989
imp 13990 89
= 1107 7894
imp 13992 89
all 13993
imp 13994 89
+ 13983 590
= 127 13996
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13995 14001
imp 14002 89
= 4851 7921
imp 14004 89
all 14005
imp 14006 89
* 1 7921
+ 14008 761
= 435 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
= 7 7921
imp 14017 89
all 14018
imp 14019 89
+ 14008 5
= 435 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
imp 14028 11633
imp 14016 14029
= 169 7948
imp 14031 89
all 14032
imp 14033 89
* 1 7948
+ 14035 17
= 583 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14034 14041
imp 14042 89
= 7 7948
imp 14044 89
all 14045
imp 14046 89
+ 14035 5
= 583 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14047 14053
imp 14054 89
imp 14055 104
imp 14043 14056
all 14057
= 169 13710
imp 14059 89
all 14060
imp 14061 89
+ 13715 17
= 590 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14062 14068
imp 14069 89
imp 13723 104
imp 14070 14071
all 14072
all 14073
= 761 533
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 531 14079
imp 14080 89
= 761 688
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 687 14086
imp 14087 89
imp 14088 104
imp 14081 14089
all 14090
all 14091
all 14092
spec 701 112 2429
spec 14093 17 14094
spec 14074 590 14095
spec 14058 583 14096
spec 14030 1 14097
* 913 435
s 14099
= 1107 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 590
= 583 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
= 4851 913
imp 14114 89
all 14115
imp 14116 89
= 5613 1053
imp 14118 89
all 14119
imp 14120 89
* 1053 583
s 14122
= 7 14123
imp 14124 89
all 14125
imp 14126 89
* 1 14123
+ 14128 5
= 590 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14127 14134
imp 14135 89
imp 14136 14028
imp 14121 14137
spec 13693 590 2429
spec 14138 583 14139
spec 92 948 2429
mp 14117 14140 14141
mp 14113 14142 2429
mp 14003 14098 14143
= 169 496
imp 14145 89
all 14146
imp 14147 89
* 1 496
+ 14149 17
= 435 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14148 14155
imp 14156 89
subst 14157 5 590 2429 2429
mp 13991 14144 14158
subst 13978 583 1 14159 2429
subst 13961 590 5 13962 14160
mp 285 2429 14161
intro 14162
mp 13635 13942 14163
intro 14164
dne 14165
intro 14166
intro 14167
gen 14168
gen 14169
mp 12039 2429 14170
mp 13423 14171 2429
intro 14172
mp 13426 13633 14173
intro 14174
mp 13429 13590 14175
intro 14176
mp 13588 13589 14177
intro 14178
intro 14179
mp 13452 2429 2429
intro 14181
intro 14182
mp 13454 2429 14183
intro 14184
dne 14185
mp 13452 14180 14186
intro 14187
mp 13423 2429 2429
intro 14189
intro 14190
mp 13454 2429 14191
intro 14192
dne 14193
mp 13423 14188 14194
intro 14195
mp 13455 14196 2429
mp 13554 2429 14197
intro 14198
gen 14199
mp 13457 2429 14200
intro 14201
dne 14202
mp 13527 2429 14203
intro 14204
gen 14205
mp 13460 13500 14206
intro 14207
dne 14208
intro 14209
mp 750 2429 2429
intro 14211
intro 14212
mp 833 2429 14213
intro 14214
dne 14215
mp 750 14210 14216
intro 14217
mp 831 2429 2429
intro 14219
intro 14220
mp 833 2429 14221
intro 14222
dne 14223
mp 831 14218 14224
intro 14225
mp 834 2429 2429
intro 14227
intro 14228
mp 836 2429 14229
intro 14230
dne 14231
mp 834 14226 14232
intro 14233
mp 836 2429 12647
intro 14235
dne 14236
mp 247 14234 14237
intro 14238
mp 837 14239 2429
mp 13435 2429 14240
intro 14241
gen 14242
mp 839 2429 14243
intro 14244
dne 14245
mp 13408 2429 14246
intro 14247
gen 14248
mp 842 2429 14249
intro 14250
dne 14251
intro 14252
gen 14253
gen 14254
mp 885 13381 14255
intro 14256
* 369 590
s 14258
= 7 14259
imp 14260 89
all 14261
imp 14262 89
* 1 14259
+ 14264 5
= 761 14265
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 14263 14270
imp 14271 89
imp 14272 89
all 14273
imp 803 89
all 14275
imp 14276 89
= 904 259
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 257 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
all 14287
spec 406 583 2429
spec 14288 435 14289
spec 14277 5 14290
= 169 14259
imp 14292 89
all 14293
imp 14294 89
+ 14264 17
= 761 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
* 632 761
s 14304
= 7 14305
imp 14306 89
all 14307
imp 14308 89
* 1 14305
+ 14310 5
= 794 14311
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 14309 14316
imp 14317 89
* 632 583
s 14319
= 169 14320
imp 14321 89
all 14322
imp 14323 89
* 1 14320
+ 14325 17
= 590 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14324 14331
imp 14332 89
= 7 14320
imp 14334 89
all 14335
imp 14336 89
+ 14325 5
= 590 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14337 14343
imp 14344 89
imp 14345 104
imp 14333 14346
* 634 590
s 14348
= 169 14349
imp 14350 89
all 14351
imp 14352 89
* 1 14349
+ 14354 17
= 761 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14353 14360
imp 14361 89
= 7 14349
imp 14363 89
all 14364
imp 14365 89
+ 14354 5
= 761 14367
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 14366 14372
imp 14373 89
imp 14374 104
imp 14362 14375
all 14376
* 369 761
s 14378
= 169 14379
imp 14380 89
all 14381
imp 14382 89
* 1 14379
+ 14384 17
= 794 14385
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 14383 14390
imp 14391 89
= 7 14379
imp 14393 89
all 14394
imp 14395 89
+ 14384 5
= 794 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14396 14402
imp 14403 89
imp 14404 104
imp 14392 14405
all 14406
all 14407
= 904 533
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 531 14413
imp 14414 89
= 904 688
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 687 14420
imp 14421 89
imp 14422 104
imp 14415 14423
all 14424
all 14425
all 14426
spec 701 435 2429
spec 14427 127 14428
spec 14408 17 14429
spec 14377 1 14430
spec 14347 5 14431
imp 14318 14345
imp 1587 14433
imp 754 13785
all 14435
spec 14436 17 2429
spec 14434 1 14437
mp 1921 14438 2429
mp 14272 14439 2429
mp 12363 14432 14440
mp 12535 14441 2429
subst 14318 1 5 14442 2429
mp 14303 2429 14443
intro 14444
gen 14445
mp 14274 14291 14446
intro 14447
dne 14448
intro 14449
intro 14450
intro 14451
gen 14452
gen 14453
gen 14454
gen 14455
gen 14456
gen 14457
gen 14458
mp 828 14257 14459
intro 14460
imp 434 354
imp 315 14462
all 14463
+ 435 17
+ 14465 1
= 14466 5
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
imp 14473 89
imp 315 14474
imp 14475 89
imp 14476 89
all 14477
+ 1781 1
= 14479 5
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 357 14484
imp 14485 89
imp 14486 89
imp 315 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
spec 367 113 2429
spec 14492 5 14493
imp 803 266
imp 1382 14495
all 14496
all 14497
imp 14498 89
imp 1435 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 770 721
imp 754 14508
all 14509
all 14510
imp 14511 89
all 14512
imp 3823 354
imp 315 14514
all 14515
imp 803 721
imp 1382 14517
all 14518
all 14519
imp 14520 89
all 14521
imp 14522 89
imp 2452 14523
imp 14516 14524
imp 315 14525
imp 13784 721
imp 582 14527
all 14528
all 14529
imp 14530 89
all 14531
imp 14532 89
imp 2243 14533
imp 357 14534
imp 315 14535
all 14536
= 1045 592
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 589 14542
imp 14543 89
imp 14544 721
imp 582 14545
all 14546
all 14547
imp 14548 89
all 14549
imp 14550 89
imp 2539 14551
imp 357 14552
imp 315 14553
all 14554
all 14555
spec 734 127 2429
spec 14556 112 14557
spec 14537 17 14558
spec 14526 1 14559
mp 315 14560 2429
mp 14464 14561 2429
= 2357 14465
imp 14563 89
all 14564
imp 14565 89
= 1114 1781
imp 14567 89
all 14568
imp 14569 89
imp 14483 2452
imp 14570 14571
= 2239 17
imp 14573 89
all 14574
imp 14575 89
imp 108 2243
imp 14576 14577
all 14578
spec 125 127 2429
spec 14579 9203 14580
spec 14572 1 14581
= 9203 9203
spec 14564 5 2429
refl 9203
law 14585
mp 14583 14584 14586
intro 14587
mp 14566 14582 14588
mp 14470 14589 2429
mp 2361 14562 14590
imp 13784 266
imp 979 14592
all 14593
all 14594
imp 14595 89
imp 6287 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
= 633 13339
imp 14605 89
all 14606
imp 14607 89
* 1 13339
+ 14609 127
= 5 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
= 127 13441
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 13439 14622
imp 14623 89
= 112 13441
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 13439 14629
imp 14630 89
imp 14624 14631
imp 1382 14632
all 14633
all 14634
imp 14635 89
imp 14617 14636
imp 14637 89
imp 14638 89
all 14639
imp 3823 487
imp 315 14641
all 14642
= 8 583
imp 14644 89
all 14645
imp 14646 89
imp 14647 568
imp 315 14648
all 14649
* 844 127
s 14651
= 169 14652
imp 14653 89
all 14654
imp 14655 89
* 1 14652
+ 14657 17
= 5 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
= 435 592
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 589 14670
imp 14671 89
imp 14672 606
imp 979 14673
all 14674
all 14675
imp 14676 89
imp 14665 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 350 14682
imp 14650 14683
imp 564 14684
imp 350 439
imp 315 14686
all 14687
= 5 12528
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 12527 14693
imp 14694 89
= 583 763
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 760 14700
imp 14701 89
= 112 763
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 760 14707
imp 14708 89
imp 14702 14709
imp 582 14710
all 14711
all 14712
imp 14713 89
imp 14695 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 434 14719
imp 14688 14720
imp 430 14721
all 14722
spec 622 1 2429
spec 621 5 14724
spec 14723 112 14725
spec 14685 17 14726
mp 311 14727 2429
mp 14643 14728 2429
= 14479 17
imp 14730 89
all 14731
imp 14732 89
= 113 1781
imp 14734 89
all 14735
imp 14736 89
= 128 5326
imp 14738 89
all 14739
imp 14740 89
+ 5326 1
= 14742 5
imp 14743 89
all 14744
imp 14745 89
imp 14746 706
imp 14741 14747
imp 108 2361
imp 3394 14749
all 14750
spec 125 17 2429
spec 14751 14465 14752
spec 14748 5 14753
+ 17 435
= 14755 14465
spec 14735 435 2429
= 113 3803
spec 15 17 2429
spec 14758 435 14759
mp 14756 14757 14760
intro 14761
mp 14737 14754 14762
mp 14733 14763 2429
mp 117 14729 14764
= 3095 950
imp 14766 89
all 14767
imp 14768 89
+ 955 583
= 17 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14769 14775
imp 14776 89
imp 13807 266
imp 944 14778
all 14779
all 14780
imp 14781 89
imp 14777 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
spec 14788 1 2429
imp 803 14631
imp 1382 14792
all 14793
all 14794
imp 14795 89
imp 14617 14796
imp 14797 89
spec 14599 17 2429
mp 14617 2429 2429
= 435 13716
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 13714 14805
imp 14806 89
= 127 13716
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 13714 14812
imp 14813 89
imp 14807 14814
imp 4915 14815
= 435 763
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 760 14821
imp 14822 89
imp 14702 14823
imp 944 14824
all 14825
spec 14826 5 2429
spec 14816 1 14827
mp 1382 14828 2429
* 369 794
s 14830
= 7 14831
imp 14832 89
all 14833
imp 14834 89
* 1 14831
+ 14836 5
= 904 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14835 14842
imp 14843 89
imp 14844 14807
imp 4915 14845
imp 13807 14702
imp 944 14847
all 14848
spec 14849 5 2429
spec 14846 1 14850
mp 1382 14851 2429
mp 803 14852 2429
mp 14624 14829 14853
intro 14854
intro 14855
gen 14856
gen 14857
mp 14795 14800 14858
intro 14859
mp 14798 14799 14860
intro 14861
mp 14601 14791 14862
intro 14863
intro 14864
mp 14635 2429 2429
intro 14866
intro 14867
mp 14637 2429 14868
intro 14869
dne 14870
mp 14635 14865 14871
intro 14872
intro 14800
intro 14874
mp 14637 2429 14875
intro 14876
dne 14877
mp 14617 14873 14878
intro 14879
mp 14638 14880 2429
mp 14790 2429 14881
intro 14882
gen 14883
mp 14640 14765 14884
intro 14885
dne 14886
mp 14604 2429 14887
intro 14888
gen 14889
mp 14513 14591 14890
intro 14891
dne 14892
intro 14893
mp 14470 2429 2429
intro 14895
intro 14896
mp 14472 2429 14897
intro 14898
dne 14899
mp 14470 14894 14900
intro 14901
mp 14464 2429 2429
intro 14903
intro 14904
mp 14472 2429 14905
intro 14906
dne 14907
mp 14464 14902 14908
intro 14909
mp 14473 2429 2429
intro 14911
intro 14912
mp 14475 2429 14913
intro 14914
dne 14915
mp 14473 14910 14916
intro 14917
mp 315 2429 2429
intro 14919
intro 14920
mp 14475 2429 14921
intro 14922
dne 14923
mp 315 14918 14924
intro 14925
mp 14476 14926 2429
mp 14507 2429 14927
intro 14928
gen 14929
mp 14478 14494 14930
intro 14931
dne 14932
gen 14933
gen 14934
gen 14935
gen 14936
mp 787 14461 14937
intro 14938
imp 770 14631
imp 3676 14940
all 14941
all 14942
imp 14943 89
all 14944
imp 14945 89
imp 350 14946
all 14947
spec 14947 5 2429
spec 92 5 2429
mp 6236 14949 14950
intro 14951
= 169 632
imp 14953 89
all 14954
imp 14955 89
imp 14956 14940
all 14957
all 14958
imp 14959 89
all 14960
imp 14961 89
imp 494 14962
imp 14947 14963
all 14964
imp 251 722
all 14966
all 14967
imp 14968 89
all 14969
imp 14970 89
imp 12817 14971
ind 14947
= 0 259
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 257 14978
imp 14979 89
imp 13448 14980
imp 251 14981
all 14982
all 14983
spec 14969 0 2429
imp 97 12409
imp 12850 14986
spec 12414 0 12415
spec 14987 5 14988
mp 251 14989 2429
spec 97 5 2429
mp 12817 14990 14991
mp 6231 13246 14992
intro 14993
dne 14994
intro 14995
intro 14996
gen 14997
gen 14998
mp 14984 14985 14999
intro 15000
intro 15001
mp 14972 14973 15002
mp 350 2429 2429
= 169 634
imp 15005 89
all 15006
imp 15007 89
imp 803 606
imp 15008 15009
all 15010
all 15011
imp 15012 89
all 15013
imp 15014 89
imp 13723 89
all 15016
imp 770 89
all 15018
imp 15019 89
= 794 259
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 257 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
all 15030
spec 406 435 2429
spec 15031 127 15032
spec 15020 5 15033
imp 13784 14709
imp 848 15035
all 15036
all 15037
imp 15038 89
all 15039
imp 15040 89
* 632 435
s 15042
= 169 15043
imp 15044 89
all 15045
imp 15046 89
* 1 15043
+ 15048 17
= 5 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 15047 15054
imp 15055 89
imp 14823 14709
imp 754 15057
all 15058
all 15059
imp 15060 89
imp 15056 15061
imp 15062 89
imp 15063 89
all 15064
= 302 435
imp 15066 89
all 15067
imp 15068 89
= 59 583
imp 15070 89
all 15071
imp 15072 89
imp 3823 15073
imp 315 15074
all 15075
* 634 583
s 15077
= 169 15078
imp 15079 89
all 15080
imp 15081 89
* 1 15078
+ 15083 17
= 5 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15082 15089
imp 15090 89
= 583 796
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 793 15096
imp 15097 89
= 112 796
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 793 15103
imp 15104 89
imp 15098 15105
imp 1382 15106
all 15107
all 15108
imp 15109 89
imp 15091 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 3823 15115
imp 15076 15116
imp 15069 15117
= 302 583
imp 15119 89
all 15120
imp 15121 89
= 59 590
imp 15123 89
all 15124
imp 15125 89
imp 350 15126
imp 315 15127
all 15128
= 5 14296
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 14295 15134
imp 15135 89
= 590 13777
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 13775 15141
imp 15142 89
= 112 13777
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 13775 15148
imp 15149 89
imp 15143 15150
imp 582 15151
all 15152
all 15153
imp 15154 89
imp 15136 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 14647 15160
imp 15129 15161
imp 15122 15162
all 15163
= 761 592
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 589 15169
imp 15170 89
imp 15171 606
imp 582 15172
all 15173
all 15174
imp 15175 89
imp 578 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 350 15181
imp 571 15182
imp 564 15183
all 15184
all 15185
spec 622 5 2429
spec 15186 112 15187
spec 15164 17 15188
spec 15118 1 15189
mp 430 15190 2429
= 8 590
imp 15192 89
all 15193
imp 15194 89
imp 15195 15073
imp 315 15196
spec 15197 1 2429
mp 315 15198 2429
imp 2361 108
imp 4253 15200
spec 125 1 2429
spec 124 112 15202
spec 15201 435 15203
mp 434 15204 2429
mp 4590 15205 2429
mp 14647 15199 15206
intro 15207
intro 15208
gen 15209
mp 442 15191 15210
= 2239 127
imp 15212 89
all 15213
imp 15214 89
imp 2539 108
imp 13924 15216
spec 124 583 15202
spec 15217 112 15218
* 632 590
s 15220
= 7 15221
imp 15222 89
all 15223
imp 15224 89
* 1 15221
+ 15226 5
= 761 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 15225 15232
imp 15233 89
= 8 761
imp 15235 89
all 15236
imp 15237 89
imp 15234 15238
= 8 794
imp 15240 89
all 15241
imp 15242 89
imp 803 15243
all 15244
= 8 904
imp 15246 89
all 15247
imp 15248 89
imp 14284 15249
all 15250
all 15251
spec 627 583 2429
spec 15252 435 15253
spec 15245 17 15254
spec 15239 1 15255
mp 13723 15256 2429
mp 15195 15219 15257
mp 15215 15258 2429
mp 434 15211 15259
imp 13807 15105
imp 7703 15261
all 15262
all 15263
imp 15264 89
all 15265
imp 15266 89
spec 15265 1 2429
= 5 435
imp 15269 89
= 736 590
imp 15271 89
all 15272
imp 15273 89
= 583 14397
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 14396 15279
imp 15280 89
= 127 14397
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 14396 15286
imp 15287 89
imp 15281 15288
imp 15274 15289
= 435 13777
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 13775 15295
imp 15296 89
imp 15143 15297
imp 979 15298
all 15299
spec 15300 5 2429
spec 15290 1 15301
mp 754 15302 2429
* 369 904
s 15304
= 7 15305
imp 15306 89
all 15307
imp 15308 89
* 1 15305
+ 15310 5
= 1045 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15309 15316
imp 15317 89
imp 15318 15281
imp 15274 15319
imp 13831 15143
imp 979 15321
all 15322
spec 15323 5 2429
spec 15320 1 15324
mp 754 15325 2429
mp 13784 15326 2429
mp 14823 15303 15327
intro 15328
spec 13927 435 13928
spec 13934 435 13935
mp 848 15331 2429
mp 4358 15330 15332
mp 15270 15333 2429
mp 754 15329 15334
mp 14709 2429 15335
intro 15336
* 6 761
s 15338
= 169 15339
imp 15340 89
all 15341
imp 15342 89
* 1 15339
+ 15344 17
= 127 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15343 15350
imp 15351 89
subst 3094 5 435 2429 3180
* 844 794
s 15354
= 7 15355
imp 15356 89
all 15357
imp 15358 89
* 1 15355
+ 15360 5
= 904 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15359 15366
imp 15367 89
* 948 761
s 15369
= 7 15370
imp 15371 89
all 15372
imp 15373 89
* 1 15370
+ 15375 5
= 127 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
= 633 15355
imp 15384 89
all 15385
imp 15386 89
+ 15360 127
= 904 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
* 948 904
s 15396
= 912 15397
imp 15398 89
all 15399
imp 15400 89
* 1 15397
+ 15402 435
= 1045 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15401 15408
imp 15409 89
= 7 15397
imp 15411 89
all 15412
imp 15413 89
+ 15402 5
= 1045 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 2513
imp 15410 15423
* 913 1045
s 15425
= 169 15426
imp 15427 89
all 15428
imp 15429 89
* 1 15426
+ 15431 17
= 1166 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15430 15437
imp 15438 89
= 7 15426
imp 15440 89
all 15441
imp 15442 89
+ 15431 5
= 1166 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15443 15449
imp 15450 89
imp 15451 104
imp 15439 15452
all 15453
* 369 1166
s 15455
= 169 15456
imp 15457 89
all 15458
imp 15459 89
* 1 15456
+ 15461 17
= 1129 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15460 15467
imp 15468 89
= 7 15456
imp 15470 89
all 15471
imp 15472 89
+ 15461 5
= 1129 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 104
imp 15469 15482
all 15483
all 15484
= 1158 533
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 531 15490
imp 15491 89
= 1158 688
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 687 15497
imp 15498 89
imp 15499 104
imp 15492 15500
all 15501
all 15502
all 15503
spec 701 794 2429
spec 15504 761 15505
spec 15485 435 15506
spec 15454 112 15507
spec 15424 1 15508
mp 15395 15509 2429
mp 15368 15510 2429
subst 15383 112 1 15511 2429
intro 15512
* 6 904
s 15514
= 169 15515
imp 15516 89
all 15517
imp 15518 89
* 1 15515
+ 15520 17
= 1045 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15519 15526
imp 15527 89
subst 11673 435 5 15353 11734
subst 15528 5 435 15529 2429
mp 15368 15513 15530
subst 15352 435 5 15353 15531
mp 14709 2429 15532
intro 15533
mp 15270 15337 15534
intro 15535
dne 15536
intro 15537
intro 15538
gen 15539
gen 15540
mp 15038 15268 15541
intro 15542
intro 15543
mp 15060 2429 2429
intro 15545
intro 15546
mp 15062 2429 15547
intro 15548
dne 15549
mp 15060 15544 15550
intro 15551
mp 15056 2429 2429
intro 15553
intro 15554
mp 15062 2429 15555
intro 15556
dne 15557
mp 15056 15552 15558
intro 15559
mp 15063 15560 2429
mp 15267 2429 15561
intro 15562
gen 15563
mp 15065 15260 15564
intro 15565
dne 15566
mp 15041 2429 15567
intro 15568
gen 15569
mp 15017 15034 15570
intro 15571
dne 15572
mp 15015 2429 15573
intro 15574
gen 15575
mp 14945 15004 15576
intro 15577
dne 15578
intro 15579
= 25 168
imp 15581 89
all 15582
imp 15583 89
imp 186 108
imp 15584 15585
spec 124 193 15202
spec 15586 17 15587
spec 102 1 2429
mp 102 15588 15589
mp 494 15590 2429
mp 350 15580 15591
intro 15592
intro 15593
gen 15594
mp 14965 15003 15595
mp 14948 14952 15596
intro 15597
intro 15598
intro 15599
gen 15600
gen 15601
gen 15602
gen 15603
mp 735 14939 15604
intro 15605
+ 541 5
= 15607 435
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 687 15612
imp 15613 89
+ 541 17
= 15615 435
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 531 15620
imp 15621 89
= 736 15043
imp 15623 89
all 15624
imp 15625 89
* 15043 1
+ 15627 112
= 15628 583
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15626 15633
imp 15634 89
= 7 15043
imp 15636 89
all 15637
imp 15638 89
+ 15627 5
= 15640 583
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15639 15645
imp 15646 89
imp 15647 3144
imp 15635 15648
* 15078 1
+ 15650 17
= 15651 590
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 15082 15656
imp 15657 89
= 7 15078
imp 15659 89
all 15660
imp 15661 89
+ 15650 5
= 15663 590
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15662 15668
imp 15669 89
imp 15670 104
imp 15658 15671
all 15672
= 658 761
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 657 15678
imp 15679 89
= 375 761
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 373 15685
imp 15686 89
imp 15687 104
imp 15680 15688
all 15689
all 15690
spec 677 127 2429
spec 15691 252 15692
spec 15673 5 15693
spec 15649 1 15694
+ 15048 5
= 583 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15639 15701
imp 15702 89
imp 15703 15647
* 585 1
+ 15705 5
= 15706 590
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 589 15711
imp 15712 89
imp 599 15713
all 15714
= 761 259
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 257 15720
imp 15721 89
= 389 761
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 257 15727
imp 15728 89
imp 15722 15729
all 15730
all 15731
spec 682 127 2429
spec 15732 112 15733
spec 15715 17 15734
spec 15704 5 15735
mp 540 15736 2429
mp 15622 15695 15737
spec 15704 1 15735
mp 695 15739 2429
mp 15614 15738 15740
intro 15741
intro 15742
gen 15743
gen 15744
gen 15745
gen 15746
gen 15747
mp 702 15606 15748
intro 15749
mp 257 2429 2429
intro 15751
intro 15752
mp 265 2429 15753
intro 15754
dne 15755
mp 257 2429 15756
mp 263 2429 2429
intro 15758
intro 15759
mp 265 2429 15760
intro 15761
dne 15762
spec 15617 1 2429
* 499 5
+ 15765 17
= 15766 1
subst 11738 127 259 2429 11875
= 15766 42
= 541 532
spec 66 253 2429
spec 15770 1 15771
refl 389
law 15773
subst 15769 388 258 15772 15774
subst 15767 259 127 15768 15775
mp 390 15764 15776
intro 15777
mp 15619 2429 15778
intro 15779
gen 15780
mp 262 15763 15781
intro 15782
dne 15783
mp 393 15757 15784
intro 15785
intro 15786
gen 15787
gen 15788
gen 15789
gen 15790
mp 683 15750 15791
intro 15792
imp 644 89
all 15794
+ 639 17
= 640 15796
= 11852 3803
imp 15798 6550
spec 11860 17 11861
spec 15799 639 15800
+ 9043 127
= 15802 1
+ 7888 112
+ 9043 112
= 15804 15805
imp 350 3144
imp 121 15807
spec 214 5 2429
spec 15808 1 15809
= 736 634
imp 15811 89
all 15812
imp 15813 89
+ 1386 112
= 15815 583
+ 7888 127
= 15817 583
imp 15818 204
imp 15816 15819
imp 4652 15820
+ 983 127
= 15822 590
+ 9446 435
= 15824 590
imp 15825 204
imp 15823 15826
imp 4787 15827
all 15828
= 3095 913
imp 15830 89
all 15831
imp 15832 89
+ 949 435
= 15834 761
+ 9286 17
= 15836 761
imp 15837 204
imp 15835 15838
imp 15833 15839
all 15840
all 15841
+ 914 112
= 15843 794
* 913 1
+ 15845 17
= 15846 794
imp 15847 204
imp 15844 15848
imp 5709 15849
all 15850
all 15851
all 15852
= 640 904
= 643 904
imp 15855 204
imp 15854 15856
imp 638 15857
all 15858
all 15859
all 15860
all 15861
spec 652 435 2429
spec 15862 127 15863
spec 15853 17 15864
spec 15842 112 15865
spec 15829 1 15866
spec 15821 5 15867
mp 15814 15868 2429
mp 644 15869 2429
mp 641 15870 2429
mp 108 15810 15871
= 15802 583
= 15804 583
imp 15874 350
imp 15873 15875
imp 5324 15876
+ 983 435
= 15878 590
+ 9446 127
= 15880 590
imp 15881 204
imp 15879 15882
imp 5451 15883
all 15884
+ 949 583
= 15886 761
imp 15887 15838
imp 5581 15888
all 15889
all 15890
spec 15853 112 15864
spec 15891 17 15892
spec 15885 5 15893
spec 15877 1 15894
mp 638 15895 2429
mp 641 15896 2429
mp 644 15897 2429
mp 204 15872 15898
subst 3094 5 1 15899 3180
subst 3184 1 5 15900 3327
refl 15796
law 15902
subst 15806 5 1 15901 15903
= 1 15815
refl 643
law 15906
subst 15905 643 435 2429 15907
subst 11722 643 15796 15904 15908
subst 15803 435 15796 15909 2429
mp 15797 15801 15910
mp 2512 2429 15911
intro 15912
gen 15913
mp 15795 2429 15914
intro 15915
dne 15916
mp 37 2429 15917
intro 15918
gen 15919
mp 661 2429 15920
intro 15921
dne 15922
intro 15923
mp 669 2429 2429
intro 15925
intro 15926
mp 671 2429 15927
intro 15928
dne 15929
mp 669 15924 15930
intro 15931
mp 373 2429 2429
intro 15933
intro 15934
mp 671 2429 15935
intro 15936
dne 15937
mp 373 15932 15938
intro 15939
mp 672 15940 2429
intro 15941
mp 662 2429 2429
intro 15943
intro 15944
mp 664 2429 15945
intro 15946
dne 15947
mp 662 15942 15948
intro 15949
mp 657 2429 2429
intro 15951
intro 15952
mp 664 2429 15953
intro 15954
dne 15955
mp 657 15950 15956
intro 15957
mp 665 15958 2429
intro 15959
intro 15960
gen 15961
gen 15962
gen 15963
gen 15964
mp 678 15793 15965
intro 15966
s 15802
+ 15968 1
= 15969 15802
imp 15970 89
all 15971
imp 15972 89
spec 181 640 2429
+ 15815 1
= 15975 15802
imp 15976 89
all 15977
imp 15978 89
= 15969 15815
imp 15980 89
all 15981
imp 15982 89
+ 9046 435
s 15984
+ 15985 1
+ 9042 127
= 15986 15987
imp 15988 89
all 15989
imp 15990 89
+ 15987 1
= 15992 5
imp 15993 89
all 15994
imp 15995 89
= 15986 5
imp 15997 89
all 15998
imp 15999 89
imp 15996 16000
imp 15991 16001
* 948 127
+ 16003 583
s 16004
+ 16005 1
= 16006 17
imp 16007 89
all 16008
imp 16009 89
= 16006 5
imp 16011 89
all 16012
imp 16013 89
imp 108 16014
imp 16010 16015
all 16016
s 640
spec 125 16018 2429
spec 16017 643 16019
spec 16002 640 16020
+ 9043 634
+ 16022 1
= 16023 15815
imp 16024 89
all 16025
imp 16026 89
= 15969 16022
imp 16028 89
all 16029
imp 16030 89
+ 9046 844
= 15986 16032
imp 16033 89
all 16034
imp 16035 89
+ 16032 1
= 16037 5
imp 16038 89
all 16039
imp 16040 89
imp 16041 16000
imp 16036 16042
+ 639 632
spec 16017 16044 16019
spec 16043 643 16045
+ 9043 632
+ 16047 1
= 16048 16022
imp 16049 89
all 16050
imp 16051 89
= 15969 16047
imp 16053 89
all 16054
imp 16055 89
+ 9046 634
= 15986 16057
imp 16058 89
all 16059
imp 16060 89
+ 16057 1
= 16062 5
imp 16063 89
all 16064
imp 16065 89
imp 16066 16000
imp 16061 16067
+ 639 369
spec 16017 16069 16019
spec 16068 16044 16070
= 16018 16069
= 15968 1
imp 16073 16000
spec 110 16018 2429
spec 16074 16069 16075
= 1 16047
addS 639 112
law 16078
refl 16069
law 16080
subst 16077 16069 16018 16079 16081
mp 16072 16076 16082
mp 16056 16071 16083
+ 9043 1
= 16085 9043
imp 16086 89
all 16087
imp 16088 89
+ 9046 1
= 16090 9046
imp 16091 89
all 16092
imp 16093 89
+ 9046 5
= 16062 16095
imp 16096 89
all 16097
imp 16098 89
imp 5168 16099
imp 16094 16100
+ 16003 1
= 16102 16003
imp 16103 89
all 16104
imp 16105 89
+ 16003 17
+ 16107 1
+ 16003 5
= 16108 16109
imp 16110 89
all 16111
imp 16112 89
imp 108 16113
imp 16106 16114
all 16115
+ 14099 1
= 16117 112
imp 16118 89
all 16119
imp 16120 89
+ 14099 17
+ 16122 1
= 16123 135
imp 16124 89
all 16125
imp 16126 89
imp 108 16127
imp 16121 16128
all 16129
all 16130
spec 144 639 2429
spec 16131 639 16132
spec 16116 369 16133
spec 16101 632 16134
spec 92 639 2429
mp 16089 16135 16136
mp 638 16137 2429
mp 16052 16084 16138
mp 16031 16046 16139
+ 1386 1
= 16141 15815
imp 16142 89
all 16143
imp 16144 89
= 16023 1386
imp 16146 89
all 16147
imp 16148 89
= 16037 9042
imp 16150 89
all 16151
imp 16152 89
+ 9042 1
= 16154 5
imp 16155 89
all 16156
imp 16157 89
imp 16158 16041
imp 16153 16159
+ 16003 948
+ 16161 1
= 16162 17
imp 16163 89
all 16164
imp 16165 89
= 16162 5
imp 16167 89
all 16168
imp 16169 89
imp 108 16170
imp 16166 16171
all 16172
spec 125 16044 2429
spec 16173 642 16174
spec 16160 643 16175
* 634 168
+ 16177 1
= 16178 1386
imp 16179 89
all 16180
imp 16181 89
= 16023 16177
imp 16183 89
all 16184
imp 16185 89
* 844 369
= 16037 16187
imp 16188 89
all 16189
imp 16190 89
+ 16187 1
= 16192 5
imp 16193 89
all 16194
imp 16195 89
imp 16196 16041
imp 16191 16197
* 632 6
spec 16173 16199 16174
spec 16198 642 16200
= 16044 16199
= 16022 1
imp 16203 16041
spec 110 16044 2429
spec 16204 16199 16205
= 1 16177
mulS 632 5
law 16208
refl 16199
law 16210
subst 16207 16199 16044 16209 16211
mp 16202 16206 16212
mp 16186 16201 16213
= 16192 983
imp 16215 89
all 16216
imp 16217 89
imp 12409 16218
imp 12572 16219
= 1107 948
imp 16221 89
all 16222
imp 16223 89
+ 7891 1
= 16225 949
imp 16226 89
all 16227
imp 16228 89
imp 108 16229
imp 16224 16230
all 16231
* 913 17
+ 16233 1
= 16234 148
imp 16235 89
all 16236
imp 16237 89
imp 108 16238
imp 4855 16239
all 16240
all 16241
spec 157 632 2429
spec 16242 632 16243
spec 16232 6 16244
spec 16220 1 16245
mp 12568 16246 12606
mp 186 16247 2429
mp 16182 16214 16248
mp 16149 16176 16249
= 643 643
spec 16143 17 2429
mp 16251 16252 15907
intro 16253
mp 16145 16250 16254
mp 16027 16140 16255
mp 15983 16021 16256
= 643 640
= 15815 1
imp 16259 15996
spec 110 643 2429
spec 16260 640 16261
= 1 15802
refl 640
law 16264
subst 16263 640 435 2429 16265
subst 16259 435 640 16266 2429
mp 16258 16262 16267
mp 15979 16257 16268
mp 15973 15974 16269
intro 16270
mp 186 16271 12804
intro 16272
dne 16273
intro 16274
intro 16275
intro 16276
gen 16277
gen 16278
gen 16279
gen 16280
gen 16281
gen 16282
mp 653 15967 16283
intro 16284
imp 3184 89
spec 210 1 2429
spec 209 5 16287
mp 204 16288 13267
imp 3144 121
spec 110 5 2429
spec 16290 1 16291
subst 3184 1 5 2429 3327
mp 104 16292 16293
mp 108 2429 16294
intro 16295
mp 16286 16289 16296
intro 16297
gen 16298
gen 16299
mp 631 16285 16300
intro 16301
+ 5 258
= 16303 127
spec 4251 258 2429
* 5 499
+ 17 16306
= 16307 1
= 25 42
spec 15 5 2429
spec 16309 258 16310
subst 16308 259 127 15768 16311
mp 16304 16305 16312
intro 16313
mp 4253 2429 16314
intro 16315
gen 16316
mp 262 15763 16317
intro 16318
dne 16319
intro 16320
gen 16321
gen 16322
gen 16323
gen 16324
mp 628 16302 16325
intro 16326
* 6 435
s 16328
* 16329 1
* 15043 17
s 16331
= 16330 16332
imp 16333 89
all 16334
imp 16335 89
imp 2137 16336
all 16337
imp 16338 89
all 16339
imp 204 439
imp 315 16341
all 16342
* 6 583
s 16344
* 16345 1
* 13710 17
s 16347
= 16346 16348
imp 16349 89
all 16350
imp 16351 89
imp 494 16352
all 16353
imp 16354 89
all 16355
imp 16356 89
imp 16343 16357
imp 430 16358
spec 513 17 2429
spec 16359 5 16360
mp 564 16361 2429
mp 571 16362 2429
+ 15048 112
= 5 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 15626 16369
imp 16370 89
imp 770 14709
imp 754 16372
all 16373
all 16374
imp 16375 89
imp 16371 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
s 15765
* 498 435
+ 16383 17
* 16382 16384
+ 435 16385
= 16386 533
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 531 16391
imp 16392 89
* 15078 112
s 16394
* 15077 590
+ 16396 127
* 16395 16397
+ 590 16398
= 16399 592
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 589 16404
imp 16405 89
imp 599 16406
imp 582 16407
all 16408
all 16409
imp 16410 89
imp 16393 16411
imp 16412 89
s 388
* 252 127
+ 16415 5
* 16414 16416
+ 127 16417
spec 16379 16418 2429
= 25 498
imp 16420 89
all 16421
imp 16422 89
imp 121 13933
spec 175 5 2429
spec 16424 252 16425
= 128 498
imp 16427 89
all 16428
imp 16429 89
imp 2361 121
imp 4559 16431
imp 108 706
imp 3681 16433
all 16434
spec 125 5 2429
spec 16435 112 16436
spec 16432 252 16437
mp 4220 16438 2429
+ 13611 1
= 16440 498
imp 16441 89
all 16442
imp 16443 89
= 128 13611
imp 16445 89
all 16446
imp 16447 89
* 51 435
= 2357 16449
imp 16450 89
all 16451
imp 16452 89
+ 16449 1
= 16454 5
imp 16455 89
all 16456
imp 16457 89
imp 16458 2361
imp 16453 16459
= 1114 17
imp 16461 89
all 16462
imp 16463 89
imp 108 2452
imp 16464 16465
all 16466
spec 125 112 2429
spec 16467 9071 16468
spec 16460 252 16469
= 112 9071
imp 2513 2361
spec 110 112 2429
spec 16472 9071 16473
= 1 13611
spec 56 112 2429
refl 9071
law 16477
subst 16475 9071 112 16476 16478
mp 16471 16474 16479
mp 16448 16470 16480
= 16454 639
imp 16482 89
all 16483
imp 16484 89
imp 2361 16485
imp 7753 16486
= 302 634
imp 16488 89
all 16489
imp 16490 89
+ 9068 1
= 16492 1386
imp 16493 89
all 16494
imp 16495 89
imp 108 16496
imp 16491 16497
all 16498
= 16492 148
imp 16500 89
all 16501
imp 16502 89
imp 108 16503
imp 564 16504
all 16505
all 16506
spec 157 51 2429
spec 16507 168 16508
spec 16499 112 16509
spec 16487 112 16510
mp 7749 16511 7762
spec 92 112 2429
mp 5877 16512 16513
mp 16444 16481 16514
mp 16430 16439 16515
mp 16423 16426 16516
mp 531 2429 16517
* 1 16416
+ 16519 127
* 16520 253
+ 16521 5
= 16418 16522
spec 16388 16520 2429
s 541
* 16525 16384
+ 435 16526
* 1 16384
+ 16528 435
* 16529 499
+ 16530 17
= 16527 16531
s 15627
* 15042 583
+ 16534 5
* 16533 16535
+ 583 16536
* 1 16535
+ 16538 583
* 16539 15043
+ 16540 5
= 16537 16541
all 16542
s 15650
* 15077 17
+ 16545 5
* 16544 16546
+ 17 16547
* 1 16546
+ 16549 17
* 16550 15078
+ 16551 5
= 16548 16552
all 16553
all 16554
spec 526 252 2429
spec 16555 127 16556
spec 16543 5 16557
spec 16532 1 16558
mp 16523 16524 16559
intro 16560
mp 16390 16518 16561
intro 16562
mp 16393 2429 16563
= 15705 16398
imp 16565 89
all 16566
imp 16567 89
* 14259 1
= 16569 5
imp 16570 89
all 16571
imp 16572 89
+ 761 5
= 16574 14296
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 14295 16579
imp 16580 89
imp 16573 16581
imp 14303 16582
+ 16534 112
* 16332 16584
= 169 14305
imp 16586 89
all 16587
imp 16588 89
+ 14310 17
= 794 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
imp 16589 16595
imp 16596 89
* 14305 1
= 16598 5
imp 16599 89
all 16600
imp 16601 89
+ 794 5
= 16603 16590
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16589 16608
imp 16609 89
imp 16602 16610
imp 16597 16611
all 16612
= 169 14831
imp 16614 89
all 16615
imp 16616 89
+ 14836 17
= 904 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16617 16623
imp 16624 89
* 14831 1
= 16626 5
imp 16627 89
all 16628
imp 16629 89
+ 904 5
= 16631 16618
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16617 16636
imp 16637 89
imp 16630 16638
imp 16625 16639
all 16640
all 16641
= 1045 533
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 531 16647
imp 16648 89
+ 1045 5
= 16650 533
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 531 16655
imp 16656 89
imp 545 16657
imp 16649 16658
all 16659
all 16660
all 16661
spec 559 583 2429
spec 16662 435 16663
spec 16642 5 16664
spec 16613 1 16665
spec 16583 16585 16666
mp 599 16667 2429
= 15705 16395
imp 16669 89
all 16670
imp 16671 89
* 844 590
s 16673
* 16674 127
s 16675
= 16569 16676
imp 16677 89
all 16678
imp 16679 89
* 16676 5
= 16569 16681
imp 16682 89
all 16683
imp 16684 89
imp 16680 16685
= 16598 17
imp 16687 89
all 16688
imp 16689 89
= 16598 69
imp 16691 89
all 16692
imp 16693 89
imp 16690 16694
all 16695
spec 335 16329 2429
spec 16696 16332 16697
spec 16686 16584 16698
* 6 590
s 16700
* 16701 1
= 16702 16676
imp 16703 89
all 16704
imp 16705 89
imp 2447 16706
spec 16707 5 2429
mp 582 16708 2429
mp 16672 16699 16709
mp 16568 16668 16710
intro 16711
intro 16712
gen 16713
gen 16714
mp 16410 16564 16715
intro 16716
mp 16413 16419 16717
intro 16718
mp 16381 2429 16719
intro 16720
gen 16721
mp 16340 16363 16722
intro 16723
dne 16724
intro 16725
intro 16726
intro 16727
gen 16728
gen 16729
gen 16730
gen 16731
mp 623 16327 16732
intro 16733
mp 531 2429 2429
intro 16735
intro 16736
mp 539 2429 16737
intro 16738
dne 16739
mp 531 2429 16740
mp 537 2429 2429
intro 16742
intro 16743
mp 539 2429 16744
intro 16745
dne 16746
+ 583 17
= 16748 16364
imp 16749 89
all 16750
imp 16751 89
= 15627 17
imp 16753 89
all 16754
+ 15083 127
= 1477 16756
imp 16757 89
all 16758
imp 16759 89
* 8 15043
+ 16761 112
= 16748 16762
spec 16758 8 2429
* 18 15078
+ 16765 127
= 3803 16766
* 5 15043
+ 16768 112
subst 11560 583 16769 2429 11669
* 17 15078
+ 16771 127
+ 16772 1
= 16773 16766
* 15078 5
= 1 16775
refl 15627
law 16777
subst 16776 15627 17 2429 16778
subst 2514 17 15627 16779 3018
+ 16772 16775
= 16781 1
* 1 9715
+ 6662 112
+ 9716 16784
+ 5 16785
+ 10243 16786
+ 16783 16787
+ 1 16788
= 1 16766
= 16766 1
+ 9716 6662
+ 5 16792
+ 10243 16793
+ 16783 16794
+ 1 16795
+ 16796 112
+ 9736 6664
+ 17 16798
+ 7578 16799
+ 10951 16800
+ 5 16801
+ 16802 127
= 16803 1
+ 16795 112
+ 1 16805
+ 16801 127
+ 5 16807
= 16808 8
= 16807 1
+ 16794 112
+ 16783 16811
+ 16800 127
+ 10951 16813
+ 10951 1
= 16814 16815
= 16813 1
+ 16793 112
+ 10243 16818
+ 16799 127
+ 7578 16820
+ 7578 1
= 16821 16822
= 16820 1
+ 16792 112
+ 5 16825
+ 16798 127
+ 17 16827
= 16828 25
+ 16798 1
+ 6664 1
+ 9736 16831
= 16830 16832
+ 9873 5
+ 16834 1
+ 9873 8
= 16835 16836
all 16837
spec 23 9716 2429
spec 16838 6662 16839
spec 16833 112 16840
refl 16826
law 16842
subst 16829 16825 16785 16841 16843
+ 16799 1
+ 17 16830
= 16845 16846
+ 112 8
= 159 16848
all 16849
spec 23 5 2429
spec 16850 16792 16851
spec 16847 112 16852
subst 16824 16826 16786 16844 16853
refl 16819
law 16855
subst 16823 16818 16786 16854 16856
+ 16800 1
+ 7578 16845
= 16858 16859
+ 7580 5
+ 16861 1
+ 7580 8
= 16862 16863
all 16864
spec 23 10243 2429
spec 16865 16793 16866
spec 16860 112 16867
subst 16817 16819 16787 16857 16868
refl 16812
law 16870
subst 16816 16811 16787 16869 16871
+ 16801 1
+ 10951 16858
= 16873 16874
+ 10958 5
+ 16876 1
+ 10958 8
= 16877 16878
all 16879
spec 23 16783 2429
spec 16880 16794 16881
spec 16875 112 16882
subst 16810 16812 16788 16872 16883
refl 16806
law 16885
subst 16809 16805 16788 16884 16886
+ 16802 1
+ 5 16873
= 16888 16889
spec 23 1 2429
spec 22 16795 16891
spec 16890 112 16892
subst 16804 16806 16789 16887 16893
= 16766 11852
= 16765 1
+ 9715 435
+ 51 16897
* 13 16898
+ 5 17
+ 9707 583
+ 51 16901
* 16900 16902
= 16903 1
+ 16783 10243
+ 1 16905
+ 16906 16793
+ 10951 7578
+ 5 16908
+ 16909 16799
= 16910 1
+ 16905 16793
+ 1 16912
+ 16908 16799
+ 5 16914
= 16915 8
+ 16908 1
+ 10951 16822
= 16917 16918
spec 16880 10243 16881
spec 16919 16793 16920
refl 16913
law 16922
subst 16916 16912 16795 16921 16923
+ 16909 1
+ 5 16917
= 16925 16926
spec 22 16905 16891
spec 16927 16793 16928
subst 16911 16913 16796 16924 16929
* 1 16898
* 5 16898
+ 16931 16932
* 5 16902
* 17 16902
+ 16934 16935
= 16936 1
+ 16906 16932
+ 16909 16935
= 16939 16925
= 16935 1
* 5 16897
+ 6504 16942
* 17 51
* 17 16901
+ 16944 16945
= 16946 1
+ 5 16942
+ 17 16945
= 16949 25
+ 9707 1
* 17 16951
+ 9736 70
= 16952 16953
spec 10899 9715 10900
spec 16954 435 16955
refl 16948
law 16957
subst 16950 16942 16792 16956 16958
+ 1 16945
= 16946 16960
spec 53 5 2429
refl 16943
law 16963
subst 16961 6504 5 16962 16964
subst 16947 16948 16793 16959 16965
* 17 302
+ 16944 70
= 16967 16968
spec 10899 51 10900
spec 16969 16897 16970
subst 16941 16943 16793 16966 16971
refl 16938
law 16973
subst 16940 16932 16793 16972 16974
+ 1 16935
= 16936 16976
= 16934 1
* 1 16897
+ 52 16979
* 5 16901
+ 6504 16981
= 16982 1
+ 1 16979
+ 5 16981
= 16985 8
* 5 16951
+ 10951 59
= 16987 16988
spec 74 1 2429
spec 73 9715 16990
spec 16989 435 16991
refl 16984
law 16993
subst 16986 16979 16905 16992 16994
+ 1 16981
= 16982 16996
refl 16980
law 16998
subst 16997 52 1 6507 16999
subst 16983 16984 16906 16995 17000
* 5 302
+ 6504 59
= 17002 17003
spec 73 51 16990
spec 17004 16897 17005
subst 16978 16980 16906 17001 17006
refl 16933
law 17008
subst 16977 16931 16906 17007 17009
subst 16937 16938 16907 16975 17010
* 16900 1
+ 59 70
= 17012 17013
spec 80 1 2429
spec 79 5 17015
spec 17014 16898 17016
subst 16904 16933 16907 17011 17017
subst 16904 16907 16796 16930 17018
* 13 15043
* 16900 15078
= 17021 17012
= 15078 1
+ 16897 51
+ 16901 51
= 17025 1
+ 9715 8841
+ 9707 302
+ 51 16951
= 17028 17029
+ 9738 8
+ 9738 1
+ 5 17032
= 17031 17033
all 17034
spec 34 9715 2429
spec 17035 51 17036
spec 17030 435 17037
+ 9715 8870
+ 9707 8737
= 17040 16951
refl 17039
law 17042
subst 17041 8870 8841 8873 17043
+ 16901 1
+ 9707 1114
= 17045 17046
+ 9738 5
+ 17048 1
= 17049 17031
all 17050
spec 23 9715 2429
spec 17051 435 17052
spec 17047 51 17053
subst 17026 17039 17027 17044 17054
subst 17026 17027 16898 17038 17055
s 16897
= 1 17025
+ 16897 0
s 17059
+ 16901 0
s 17061
= 17062 193
add0 16897
law 17064
refl 17060
law 17066
subst 17063 17059 16897 17065 17067
addS 16897 0
law 17069
subst 17026 17060 17057 17068 17070
refl 17024
law 17072
subst 17058 17024 17057 17071 17073
= 15078 193
= 15077 1
+ 51 127
* 17077 435
* 8841 583
= 17079 1
+ 435 9715
spec 8871 9715 8872
+ 16449 9715
* 51 583
+ 17084 9707
+ 1 9707
= 17085 17086
spec 56 435 2429
refl 17083
law 17089
subst 17087 16449 435 17088 17090
= 10906 10908
spec 9132 127 9133
spec 17092 435 17093
subst 17080 17083 17081 17091 17094
subst 17080 17081 16897 17082 17095
= 15077 6655
= 634 1
+ 127 51
spec 11360 51 11361
= 1 8870
= 8870 1
s 6331
= 8877 193
add0 127
law 17105
refl 17103
law 17107
subst 17104 6331 127 17106 17108
addS 127 0
law 17110
subst 17102 17103 632 17109 17111
refl 17099
law 17113
subst 17101 17099 632 17112 17114
subst 17098 17099 17077 17100 17115
refl 15042
law 17117
subst 17097 632 17077 17116 17118
subst 17076 17078 16897 17096 17119
refl 15043
law 17121
subst 17075 15042 16897 17120 17122
subst 17023 17057 17024 17074 17123
subst 17023 17024 16898 17056 17124
refl 17020
law 17126
subst 17022 15043 16898 17125 17127
= 16765 15083
spec 16309 1 16310
refl 16761
law 17131
subst 17129 8 13 17130 17132
subst 16896 17020 16899 17128 17133
subst 16896 16899 16796 17019 17134
refl 16762
law 17136
subst 16895 16761 16796 17135 17137
subst 16791 16797 16789 16894 17138
subst 16790 16762 16789 17139 17137
+ 16786 16906
+ 6664 127
+ 9736 17142
+ 17 17143
+ 17144 16909
= 17145 1
+ 10243 16785
+ 16783 17147
+ 1 17148
+ 5 17149
+ 7578 17143
+ 10951 17151
+ 5 17152
+ 17 17153
= 17154 1
+ 5 17148
+ 1 17156
+ 17 17152
+ 5 17158
= 17159 8
= 17158 1
+ 5 17147
+ 16783 17162
+ 17 17151
+ 10951 17164
= 17165 16815
+ 17 16822
+ 7578 25
= 17167 17168
+ 5 113
= 16848 17170
all 17171
spec 34 5 2429
spec 17172 10243 17173
spec 17169 16785 17174
refl 17163
law 17176
subst 17166 17162 16787 17175 17177
+ 17 16815
+ 10951 25
= 17179 17180
spec 17172 16783 17173
spec 17181 17147 17182
subst 17161 17163 16788 17178 17183
refl 17157
law 17185
subst 17160 17156 16788 17184 17186
spec 17172 1 17173
spec 32 17148 17188
subst 17155 17157 16789 17187 17189
+ 16785 16906
+ 5 17191
+ 17143 16909
+ 17 17193
= 17194 25
= 17193 1
+ 10243 16784
+ 16783 17197
+ 1 17198
+ 9716 17199
+ 7578 17142
+ 10951 17201
+ 5 17202
+ 9736 17203
= 17204 1
+ 9716 17198
+ 1 17206
+ 9736 17202
+ 5 17208
= 17209 8
= 17208 1
+ 9716 17197
+ 16783 17212
+ 9736 17201
+ 10951 17214
= 17215 16815
+ 9736 16822
+ 9736 1
+ 7578 17218
= 17217 17219
+ 9873 1
+ 5 17221
= 16836 17222
all 17223
spec 34 9716 2429
spec 17224 10243 17225
spec 17220 16784 17226
refl 17213
law 17228
subst 17216 17212 17147 17227 17229
+ 9736 16815
+ 10951 17218
= 17231 17232
spec 17224 16783 17225
spec 17233 17197 17234
subst 17211 17213 17148 17230 17235
refl 17207
law 17237
subst 17210 17206 17148 17236 17238
+ 9736 8
+ 5 17218
= 17240 17241
spec 17224 1 17225
spec 17242 17198 17243
subst 17205 17207 17149 17239 17244
+ 16784 16906
+ 9716 17246
+ 17142 16909
+ 9736 17248
= 17249 17218
= 17248 1
+ 10243 112
+ 16783 17252
+ 1 17253
+ 6662 17254
+ 7578 127
+ 10951 17256
+ 5 17257
+ 6664 17258
= 17259 1
+ 6662 17253
+ 1 17261
+ 6664 17257
+ 5 17263
= 17264 8
= 17263 1
+ 6662 17252
+ 16783 17267
+ 6664 17256
+ 10951 17269
= 17270 16815
+ 6664 16822
+ 7578 16831
= 17272 17273
+ 9161 8
+ 5 9177
= 17275 17276
all 17277
spec 34 6662 2429
spec 17278 10243 17279
spec 17274 112 17280
refl 17268
law 17282
subst 17271 17267 17197 17281 17283
+ 6664 16815
+ 10951 16831
= 17285 17286
spec 17278 16783 17279
spec 17287 17252 17288
subst 17266 17268 17198 17284 17289
refl 17262
law 17291
subst 17265 17261 17198 17290 17292
+ 6664 8
+ 5 16831
= 17294 17295
spec 17278 1 17279
spec 17296 17253 17297
subst 17260 17262 17199 17293 17298
+ 112 16906
+ 6662 17300
+ 127 16909
+ 6664 17302
= 17303 16831
= 17302 1
+ 112 16905
+ 1 17306
+ 127 16908
+ 5 17308
= 17309 8
= 17308 1
+ 112 10243
+ 16783 17312
+ 127 7578
+ 10951 17314
= 17315 16815
= 128 11852
spec 15 112 2429
spec 17317 10243 17318
refl 17313
law 17320
subst 17316 17312 17252 17319 17321
+ 127 16815
+ 10951 128
= 17323 17324
+ 435 8
+ 5 2357
= 17326 17327
all 17328
spec 34 112 2429
spec 17329 16783 17330
spec 17325 10243 17331
subst 17311 17313 17253 17322 17332
refl 17307
law 17334
subst 17310 17306 17253 17333 17335
+ 5 128
= 9205 17337
spec 17329 1 17330
spec 17338 16905 17339
subst 17305 17307 17254 17336 17340
refl 17301
law 17342
subst 17304 17300 17254 17341 17343
+ 17142 1
+ 6664 128
= 17345 17346
+ 9161 5
+ 17348 1
= 17349 17275
all 17350
spec 23 6662 2429
spec 17351 112 17352
spec 17347 16906 17353
subst 17251 17301 17255 17344 17354
subst 17251 17255 17199 17299 17355
refl 17247
law 17357
subst 17250 17246 17199 17356 17358
+ 17143 1
+ 9736 17345
= 17360 17361
spec 16838 16784 16839
spec 17362 16906 17363
subst 17196 17247 17200 17359 17364
subst 17196 17200 17149 17245 17365
refl 17192
law 17367
subst 17195 17191 17149 17366 17368
+ 17144 1
+ 17 17360
= 17370 17371
spec 16850 16785 16851
spec 17372 16906 17373
subst 17146 17192 17150 17369 17374
subst 17146 17150 16789 17190 17375
+ 16786 15627
+ 17144 16775
= 17378 17370
= 16775 1
* 16898 1
* 16902 5
= 17382 1
* 16897 1
+ 55 17384
* 16901 5
+ 233 17386
= 17387 1
+ 1 17384
+ 5 17386
= 17390 8
= 17386 1
* 9715 1
+ 17393 10251
* 9707 5
+ 17395 7586
= 17396 1
+ 16783 10251
+ 10951 7586
= 17399 16815
refl 17398
law 17401
subst 17400 10251 10243 10256 17402
= 17396 10915
= 17395 1
* 127 10243
* 435 7578
= 17407 1
* 10292 435
* 6662 1
* 5 10251
= 17410 17411
spec 85 127 10248
spec 17412 435 17413
* 3182 435
* 6675 583
= 17416 6655
= 10251 10243
spec 66 127 2429
spec 17418 1 17419
refl 17415
law 17421
subst 17417 3182 10292 17420 17422
= 1 17416
spec 10630 1 10631
spec 10199 435 17425
subst 17424 17415 17406 17426 17422
subst 17408 17415 17409 17423 17427
subst 17408 17409 16783 17414 17428
* 127 10251
* 435 7586
= 17431 10251
refl 17430
law 17433
subst 17432 10251 10243 10256 17434
spec 11125 1 11126
subst 17405 17430 17406 17435 17436
subst 17405 17406 16783 17429 17437
refl 17394
law 17439
subst 17404 17393 16783 17438 17440
subst 17397 17398 16905 17403 17441
* 16901 1
+ 11123 6629
= 17443 17444
* 17048 1
+ 11149 59
= 17446 17447
all 17448
spec 80 9715 2429
spec 17449 435 17450
spec 17445 1 17451
subst 17392 17394 16905 17442 17452
refl 17389
law 17454
subst 17391 17384 16905 17453 17455
+ 1 17386
= 17387 17457
refl 17385
law 17459
subst 17458 55 1 10917 17460
subst 17388 17389 16906 17456 17461
* 16902 1
+ 55 17443
= 17463 17464
spec 9132 16897 9133
spec 17465 1 17466
subst 17383 17385 16906 17462 17467
= 16775 64
subst 17469 15043 16898 17125 16778
subst 17380 17381 16906 17468 17470
refl 17377
law 17472
subst 17379 15627 16906 17471 17473
+ 1 16775
= 16781 17475
= 16772 1
= 16772 11852
= 16771 1
= 16771 70
refl 16768
law 17481
subst 17480 15043 16898 17125 17482
subst 17479 16932 16793 16972 17483
refl 16769
law 17485
subst 17478 16768 16793 17484 17486
subst 17477 16818 16786 16854 17487
+ 16769 15627
refl 17489
law 17490
subst 17476 16769 16786 17488 17491
subst 16782 17377 17141 17474 17492
subst 16782 17141 16789 17376 17493
subst 16782 16789 16762 17140 17494
subst 16774 15627 17 16780 17495
subst 16767 16769 583 16770 17496
mp 16763 16764 17497
intro 17498
mp 16760 2429 17499
intro 17500
gen 17501
mp 16755 2429 17502
intro 17503
dne 17504
mp 16752 2429 17505
intro 17506
gen 17507
mp 536 16747 17508
intro 17509
dne 17510
mp 550 16741 17511
intro 17512
intro 17513
intro 17514
gen 17515
gen 17516
gen 17517
gen 17518
gen 17519
mp 560 16734 17520
intro 17521
+ 3092 17
* 737 17523
+ 112 17524
= 17525 1
* 1 6647
* 112 112
* 17 17528
* 1 17529
+ 17 6647
+ 5 17531
+ 17530 17532
+ 17527 17533
+ 9703 17534
+ 64 17535
* 5 17523
+ 17537 112
* 17538 632
+ 17539 17
= 1 17540
= 17540 1
+ 17530 17531
+ 17527 17543
+ 9703 17544
+ 64 17545
+ 17546 5
* 112 127
* 5 17548
* 127 127
* 112 17550
* 5 17551
+ 112 17548
+ 17552 17553
+ 17549 17554
+ 9749 17555
+ 6645 17556
+ 17557 17
= 17558 1
+ 17545 5
+ 64 17560
+ 17556 17
+ 6645 17562
= 17563 10467
= 17562 1
+ 17544 5
+ 9703 17566
+ 17555 17
+ 9749 17568
= 17569 9778
= 17568 1
+ 17543 5
+ 17527 17572
+ 17554 17
+ 17549 17574
+ 17549 1
= 17575 17576
= 17574 1
+ 17531 5
+ 17530 17579
+ 17553 17
+ 17552 17581
+ 17552 1
= 17582 17583
= 17581 1
+ 5 6647
+ 17 17586
+ 112 25
+ 17 113
= 17588 17589
all 17338
spec 34 17 2429
spec 17591 5 17592
spec 17590 6647 17593
+ 17 10445
+ 17548 17
+ 112 17596
= 17597 113
+ 17548 1
+ 1 17548
= 17599 17600
spec 15 6647 2429
spec 17601 5 17602
refl 17595
law 17604
subst 17598 10445 17586 17603 17605
+ 17553 1
+ 112 17599
= 17607 17608
spec 9207 6647 9208
spec 17609 5 17610
subst 17585 17595 17587 17606 17611
subst 17585 17587 17532 17594 17612
refl 17580
law 17614
subst 17584 17579 17532 17613 17615
+ 17554 1
+ 17552 17607
= 17617 17618
* 435 435
* 127 17620
* 17 17621
+ 17622 5
+ 17623 1
+ 17622 8
= 17624 17625
all 17626
spec 23 17530 2429
spec 17627 17531 17628
spec 17619 5 17629
subst 17578 17580 17533 17616 17630
refl 17573
law 17632
subst 17577 17572 17533 17631 17633
+ 17555 1
+ 17549 17617
= 17635 17636
* 17 9715
+ 17638 5
+ 17639 1
+ 17638 8
= 17640 17641
all 17642
spec 23 17527 2429
spec 17643 17543 17644
spec 17637 5 17645
subst 17571 17573 17534 17634 17646
refl 17567
law 17648
subst 17570 17566 17534 17647 17649
+ 17556 1
+ 9749 17635
= 17651 17652
spec 10154 17544 10155
spec 17653 5 17654
subst 17565 17567 17535 17650 17655
refl 17561
law 17657
subst 17564 17560 17535 17656 17658
+ 17557 1
+ 6645 17651
= 17660 17661
spec 11380 17545 11381
spec 17662 5 17663
subst 17559 17561 17536 17659 17664
= 17540 42
= 17539 1
+ 17527 17
+ 64 17668
+ 51 112
* 17669 17670
+ 17549 112
+ 6645 17672
* 17673 17077
= 17674 1
+ 64 9703
+ 17676 17544
+ 6645 9749
+ 17678 1
+ 6645 9778
= 17679 17680
spec 11380 9703 11381
spec 17681 17544 17682
* 64 17670
* 17668 17670
+ 17684 17685
* 6645 17077
* 17672 17077
+ 17687 17688
= 17689 1
+ 17676 17685
+ 17678 17688
= 17692 17679
= 17688 1
+ 17527 17530
+ 17695 17531
+ 17549 17552
+ 17697 1
+ 17549 17583
= 17698 17699
spec 17643 17530 17644
spec 17700 17531 17701
* 17527 17670
* 17 17670
+ 17703 17704
* 17549 17077
* 112 17077
+ 17706 17707
= 17708 1
+ 17695 17704
+ 17697 17707
= 17711 17698
= 17707 1
+ 16944 6647
* 112 51
+ 17715 17548
= 17716 17600
spec 53 17 2429
refl 17714
law 17719
subst 17717 16944 17 17718 17720
* 112 302
+ 17715 324
= 17722 17723
* 127 8
* 127 5
+ 17726 3182
= 17725 17727
all 17728
spec 74 17 2429
spec 17729 51 17730
spec 17724 112 17731
subst 17713 17714 17531 17721 17732
refl 17710
law 17734
subst 17712 17704 17531 17733 17735
+ 1 17707
= 17708 17737
= 17706 1
* 17527 51
* 17527 112
+ 17740 17741
* 17549 51
* 17549 127
+ 17743 17744
= 17745 1
+ 17527 17741
+ 17549 17744
= 17748 17576
= 17744 1
* 6647 112
* 1 17751
* 17548 127
* 5 17753
= 17754 59
* 17548 1
* 112 3182
= 17756 17757
* 17726 1
* 127 59
= 17759 17760
all 17761
spec 86 17 2429
spec 17762 112 17763
spec 17758 112 17764
refl 17752
law 17766
subst 17755 17751 17529 17765 17767
* 17549 1
* 5 17756
= 17769 17770
spec 85 6647 10248
spec 17771 112 17772
subst 17750 17752 17530 17768 17773
refl 17747
law 17775
subst 17749 17741 17530 17774 17776
+ 1 17744
= 17745 17778
spec 53 17527 2429
refl 17742
law 17781
subst 17779 17740 17527 17780 17782
subst 17746 17747 17695 17777 17783
* 17549 302
+ 17743 17769
= 17785 17786
* 17638 8
* 17638 5
* 17638 1
+ 17789 17790
= 17788 17791
all 17792
spec 74 17527 2429
spec 17793 51 17794
spec 17787 112 17795
subst 17739 17742 17695 17784 17796
refl 17705
law 17798
subst 17738 17703 17695 17797 17799
subst 17709 17710 17696 17736 17800
* 17672 1
+ 17769 324
= 17802 17803
* 17639 1
+ 17790 59
= 17805 17806
all 17807
spec 80 17527 2429
spec 17808 17 17809
spec 17804 17670 17810
subst 17694 17705 17696 17801 17811
subst 17694 17696 17544 17702 17812
refl 17691
law 17814
subst 17693 17685 17544 17813 17815
+ 1 17688
= 17689 17817
= 17687 1
* 64 51
+ 17820 10392
* 6645 51
+ 17822 10395
= 17823 1
+ 64 10392
+ 6645 10395
= 17826 10467
refl 17825
law 17828
subst 17827 10392 9703 10437 17829
+ 1 10395
= 17823 17831
spec 53 64 2429
refl 17821
law 17834
subst 17832 17820 64 17833 17835
subst 17824 17825 17676 17830 17836
* 6645 302
+ 17822 10433
= 17838 17839
spec 11340 51 11341
spec 17840 112 17841
subst 17819 17821 17676 17837 17842
refl 17686
law 17844
subst 17818 17684 17676 17843 17845
subst 17690 17691 17677 17816 17846
* 17673 1
+ 10433 17802
= 17848 17849
spec 10449 17668 10450
spec 17850 17670 17851
subst 17675 17686 17677 17847 17852
subst 17675 17677 17546 17683 17853
* 17669 369
* 17673 632
= 17856 17848
= 632 1
+ 112 51
spec 17317 51 17318
= 1 17099
= 17099 1
s 6274
= 17103 193
add0 112
law 17865
refl 17863
law 17867
subst 17864 6274 112 17866 17868
addS 112 0
law 17870
subst 17862 17863 369 17869 17871
refl 17859
law 17873
subst 17861 17859 369 17872 17874
subst 17858 17859 17670 17860 17875
refl 17855
law 17877
subst 17857 369 17670 17876 17878
* 1 632
= 17539 17880
= 17538 1
+ 64 17527
+ 17883 17
+ 6645 17549
+ 17885 1
+ 6645 17576
= 17886 17887
spec 11380 17527 11381
spec 17888 17 17889
= 17538 3803
= 17537 1
* 1 17586
* 5 25
+ 6645 59
= 17894 17895
spec 73 5 16990
spec 17896 6647 17897
= 17537 59
= 17523 1
= 17523 42
= 3182 10292
spec 66 112 2429
spec 17902 17 17903
refl 516
law 17905
subst 17901 419 6647 17904 17906
subst 17900 10445 17586 17603 17907
refl 519
law 17909
subst 17899 516 17586 17908 17910
subst 17892 17893 17883 17898 17911
refl 520
law 17913
subst 17891 519 17883 17912 17914
subst 17882 17884 17669 17890 17915
refl 521
law 17917
subst 17881 520 17669 17916 17918
subst 17667 17855 17671 17879 17919
subst 17667 17671 17546 17854 17920
refl 522
law 17922
subst 17666 521 17546 17921 17923
subst 17542 17547 17536 17665 17924
subst 17541 522 17536 17925 17923
+ 17530 17586
+ 17527 17927
+ 9703 17928
+ 64 17929
+ 17 17930
+ 17 17548
+ 17552 17932
+ 17549 17933
+ 9749 17934
+ 6645 17935
+ 112 17936
= 17937 1
+ 17 17929
+ 64 17939
+ 112 17935
+ 6645 17941
= 17942 10467
= 17941 1
+ 17 17928
+ 9703 17945
+ 112 17934
+ 9749 17947
= 17948 9778
= 17947 1
+ 17 17927
+ 17527 17951
+ 112 17933
+ 17549 17953
= 17954 17576
= 17953 1
+ 17530 17587
+ 112 17932
+ 17552 17958
= 17959 17583
refl 17957
law 17961
subst 17960 17587 17532 17594 17962
+ 112 17583
+ 17552 113
= 17964 17965
spec 17591 17530 17592
spec 17966 17586 17967
subst 17956 17957 17533 17963 17968
refl 17952
law 17970
subst 17955 17951 17533 17969 17971
+ 112 17576
+ 17549 113
= 17973 17974
spec 17591 17527 17592
spec 17975 17927 17976
subst 17950 17952 17534 17972 17977
refl 17946
law 17979
subst 17949 17945 17534 17978 17980
+ 112 9778
+ 9749 113
= 17982 17983
spec 17591 9703 17592
spec 17984 17928 17985
subst 17944 17946 17535 17981 17986
refl 17940
law 17988
subst 17943 17939 17535 17987 17989
+ 112 10467
+ 6645 113
= 17991 17992
spec 17591 64 17592
spec 17993 17929 17994
subst 17938 17940 17536 17990 17995
= 17525 113
= 17524 1
+ 1 6679
+ 51 17999
* 18000 17586
+ 5 9713
+ 51 18002
* 18003 17932
= 18004 1
+ 9703 17695
+ 64 18006
+ 17586 18007
+ 9749 17697
+ 6645 18009
+ 17932 18010
= 18011 1
+ 17530 6647
+ 17527 18013
+ 9703 18014
+ 64 18015
+ 5 18016
+ 17552 17548
+ 17549 18018
+ 9749 18019
+ 6645 18020
+ 17 18021
= 18022 1
+ 5 18015
+ 64 18024
+ 17 18020
+ 6645 18026
= 18027 10467
= 18026 1
+ 5 18014
+ 9703 18030
+ 17 18019
+ 9749 18032
= 18033 9778
= 18032 1
+ 5 18013
+ 17527 18036
+ 17 18018
+ 17549 18038
= 18039 17576
+ 17 17583
+ 17552 25
= 18041 18042
spec 17172 17530 17173
spec 18043 6647 18044
refl 18037
law 18046
subst 18040 18036 17927 18045 18047
+ 17 17576
+ 17549 25
= 18049 18050
spec 17172 17527 17173
spec 18051 18013 18052
subst 18035 18037 17928 18048 18053
refl 18031
law 18055
subst 18034 18030 17928 18054 18056
+ 17 9778
+ 9749 25
= 18058 18059
spec 17172 9703 17173
spec 18060 18014 18061
subst 18029 18031 17929 18057 18062
refl 18025
law 18064
subst 18028 18024 17929 18063 18065
+ 17 10467
+ 6645 25
= 18067 18068
spec 17172 64 17173
spec 18069 18015 18070
subst 18023 18025 17930 18066 18071
+ 6647 18007
+ 5 18073
+ 17548 18010
+ 17 18075
= 18076 25
= 18075 1
+ 6647 18006
+ 64 18079
+ 17548 18009
+ 6645 18081
= 18082 10467
= 18081 1
+ 6647 17695
+ 9703 18085
+ 17548 17697
+ 9749 18087
= 18088 9778
= 18087 1
+ 6647 17530
+ 17527 18091
+ 17548 17552
+ 17549 18093
= 18094 17576
spec 17601 17530 17602
refl 18092
law 18097
subst 18095 18091 18013 18096 18098
+ 17548 17576
+ 17549 17599
= 18100 18101
+ 9715 8
+ 9715 1
+ 5 18104
= 18103 18105
all 18106
spec 34 6647 2429
spec 18107 17527 18108
spec 18102 17530 18109
subst 18090 18092 18014 18099 18110
refl 18086
law 18112
subst 18089 18085 18014 18111 18113
+ 17548 9778
+ 9749 17599
= 18115 18116
spec 18107 9703 18108
spec 18117 17695 18118
subst 18084 18086 18015 18114 18119
refl 18080
law 18121
subst 18083 18079 18015 18120 18122
+ 17548 10467
+ 6645 17599
= 18124 18125
spec 18107 64 18108
spec 18126 18006 18127
subst 18078 18080 18016 18123 18128
refl 18074
law 18130
subst 18077 18073 18016 18129 18131
+ 17932 1
+ 17 17599
= 18133 18134
spec 16850 6647 16851
spec 18135 18007 18136
subst 18012 18074 18017 18132 18137
subst 18012 18017 17930 18072 18138
* 51 17586
* 17999 17586
+ 18140 18141
* 51 17932
* 18002 17932
+ 18143 18144
= 18145 1
+ 17586 18141
+ 17932 18144
= 18148 18133
= 18144 1
+ 9703 17530
+ 17883 18151
+ 9749 17552
+ 17885 18153
= 18154 1
+ 17527 18151
+ 64 18156
+ 17549 18153
+ 6645 18158
= 18159 10467
+ 17549 9778
+ 9749 17576
= 18161 18162
+ 17638 1
+ 5 18164
= 17641 18165
all 18166
spec 34 17527 2429
spec 18167 9703 18168
spec 18163 17530 18169
refl 18157
law 18171
subst 18160 18156 18006 18170 18172
spec 17888 18151 17889
subst 18155 18157 18007 18173 18174
* 6679 17586
+ 17893 18176
* 5 17932
* 9713 17932
+ 18178 18179
= 18180 1
+ 17883 18176
+ 17885 18179
= 18183 17886
= 18179 1
* 6679 5
* 6679 6647
+ 18186 18187
* 9713 17
* 9713 17548
+ 18189 18190
= 18191 1
+ 9703 18187
+ 9749 18190
= 18194 9778
= 18190 1
* 112 6647
* 1 18197
* 127 17548
* 5 18199
= 18200 59
= 18199 1
* 419 112
* 3092 127
= 18204 10292
refl 18203
law 18206
subst 18205 419 6647 17904 18207
= 1 18204
* 3092 1
* 127 324
= 18210 18211
spec 10200 17 10201
spec 18212 112 18213
subst 18209 18203 18197 18214 18207
subst 18202 18203 17751 18208 18215
subst 18202 17751 17529 17765 18216
refl 18198
law 18218
subst 18201 18197 17529 18217 18219
* 9713 1
* 5 3182
= 18221 18222
spec 85 112 10248
spec 18223 6647 18224
subst 18196 18198 17530 18220 18225
refl 18193
law 18227
subst 18195 18187 17530 18226 18228
+ 1 18190
= 18191 18230
= 18189 1
* 1 148
* 5 146
= 18234 59
spec 17902 5 17903
refl 18233
law 18237
subst 18235 148 9702 18236 18238
spec 18223 5 18224
subst 18232 18233 9703 18239 18240
refl 18188
law 18242
subst 18231 18186 9703 18241 18243
subst 18192 18193 18151 18229 18244
* 9713 25
+ 18189 18221
= 18246 18247
* 6640 8
* 6640 5
* 6640 1
+ 18250 18251
= 18249 18252
all 18253
spec 74 6679 2429
spec 18254 5 18255
spec 18248 6647 18256
subst 18185 18188 18151 18245 18257
refl 18182
law 18259
subst 18184 18176 18151 18258 18260
+ 1 18179
= 18180 18262
refl 18177
law 18264
subst 18263 17893 17883 17898 18265
subst 18181 18182 18152 18261 18266
* 18002 1
+ 59 18221
= 18268 18269
spec 79 6679 17015
spec 18270 17586 18271
subst 18150 18177 18152 18267 18272
subst 18150 18152 18007 18175 18273
refl 18147
law 18275
subst 18149 18141 18007 18274 18276
+ 1 18144
= 18145 18278
= 18143 1
* 51 6647
+ 233 18281
* 51 17548
+ 9068 18283
= 18284 1
+ 5 18281
+ 17 18283
= 18287 25
spec 56 6647 2429
refl 18286
law 18290
subst 18288 18281 6647 18289 18291
+ 1 18283
= 18284 18293
refl 18282
law 18295
subst 18294 233 5 10536 18296
subst 18285 18286 17586 18292 18297
* 51 25
+ 9068 55
= 18299 18300
spec 10369 5 10370
spec 18301 6647 18302
subst 18280 18282 17586 18298 18303
refl 18142
law 18305
subst 18279 18140 17586 18304 18306
subst 18146 18147 18008 18277 18307
* 18003 1
+ 55 18268
= 18309 18310
spec 9132 17999 9133
spec 18311 17586 18312
subst 18005 18142 18008 18308 18313
subst 18005 18008 17930 18139 18314
* 18000 516
* 18003 17523
= 18317 18309
refl 18316
law 18319
subst 18318 516 17586 17908 18320
* 1 17523
= 17524 18322
= 737 1
+ 17999 51
+ 18002 51
= 18326 1
+ 51 6679
+ 1 18328
+ 5 302
= 18330 8768
spec 34 1 2429
spec 33 51 18332
spec 18331 6679 18333
+ 6679 51
+ 1 18335
+ 9713 51
+ 5 18337
= 18338 8
+ 9713 1
+ 1 9713
= 18340 18341
spec 15 6679 2429
spec 18342 51 18343
refl 18336
law 18345
subst 18339 18335 18328 18344 18346
+ 18002 1
+ 5 18340
= 18348 18349
spec 22 6679 16891
spec 18350 51 18351
subst 18327 18336 18329 18347 18352
subst 18327 18329 18000 18334 18353
s 17999
= 1 18326
+ 17999 0
s 18357
+ 18002 0
s 18359
= 18360 193
add0 17999
law 18362
refl 18358
law 18364
subst 18361 18357 17999 18363 18365
addS 17999 0
law 18367
subst 18327 18358 18355 18366 18368
refl 18325
law 18370
subst 18356 18325 18355 18369 18371
= 737 193
= 639 1
* 17670 1
* 17077 5
= 18376 1
+ 55 324
+ 233 17726
= 18379 1
+ 1 324
+ 5 17726
= 18382 8
spec 17902 1 17903
refl 18381
law 18385
subst 18383 324 6679 18384 18386
+ 1 17726
= 18379 18388
refl 18378
law 18390
subst 18389 55 1 10917 18391
subst 18380 18381 17999 18387 18392
* 17077 1
+ 55 3182
= 18394 18395
spec 9132 112 9133
spec 18396 1 18397
subst 18377 18378 17999 18393 18398
= 639 64
refl 374
law 18401
subst 18400 369 17670 17876 18402
subst 18374 18375 17999 18399 18403
refl 515
law 18405
subst 18373 374 17999 18404 18406
subst 18324 18355 18325 18372 18407
subst 18324 18325 18000 18354 18408
refl 517
law 18410
subst 18323 515 18000 18409 18411
subst 17998 18316 18001 18321 18412
subst 17998 18001 17930 18315 18413
refl 518
law 18415
subst 17997 517 17930 18414 18416
subst 17526 17931 17536 17996 18417
subst 17526 17536 522 17926 18418
gen 18419
gen 18420
gen 18421
gen 18422
mp 527 17522 18423
intro 18424
imp 494 16336
all 18426
imp 18427 89
all 18428
imp 18429 89
imp 204 18430
all 18431
spec 18431 1 2429
spec 92 1 2429
mp 92 18433 18434
intro 18435
imp 373 16336
all 18437
imp 18438 89
all 18439
imp 18440 89
imp 450 18441
imp 18431 18442
all 18443
imp 1240 505
all 18445
imp 18446 89
all 18447
imp 18448 89
imp 97 18449
ind 18431
* 6 112
s 18452
* 18453 1
* 253 0
s 18455
= 18454 18456
imp 18457 89
all 18458
imp 18459 89
imp 1240 18460
all 18461
spec 18447 0 2429
spec 181 1 2429
imp 97 186
imp 251 18465
all 13248
spec 125 193 2429
spec 18467 0 18468
spec 18466 1 18469
mp 1240 18470 2429
mp 97 18471 4128
mp 180 18464 18472
intro 18473
dne 18474
intro 18475
gen 18476
mp 18462 18463 18477
intro 18478
intro 18479
mp 18450 18451 18480
spec 15586 5 15587
mp 102 18482 15589
mp 450 18483 2429
mp 204 2429 18484
* 15078 17
s 18486
= 16346 18487
imp 18488 89
all 18489
imp 18490 89
imp 6058 18491
all 18492
imp 18493 89
all 18494
imp 18495 89
* 455 5
= 18497 16533
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
all 18502
* 585 5
= 18504 16544
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 2137 18511
imp 5877 18512
imp 15076 18513
imp 15069 18514
imp 14647 15126
imp 315 18516
all 18517
* 756 5
s 16569
= 18519 18520
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 450 18527
imp 4253 18528
imp 18518 18529
imp 15122 18530
all 18531
= 302 590
imp 18533 89
all 18534
imp 18535 89
= 59 761
imp 18537 89
all 18538
imp 18539 89
imp 434 18540
imp 315 18541
all 18542
* 789 5
* 14379 1
s 18545
= 18544 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 450 18553
imp 446 18554
imp 18543 18555
imp 18536 18556
all 18557
all 18558
spec 471 112 2429
spec 18559 17 18560
spec 18532 17 18561
spec 18515 5 18562
mp 430 18563 2429
mp 442 18564 2429
spec 92 17 2429
mp 5821 18565 18566
mp 811 18567 2429
= 7 634
imp 18569 89
all 18570
imp 18571 89
* 16674 17
s 18573
= 16702 18574
imp 18575 89
all 18576
imp 18577 89
imp 18572 18578
all 18579
imp 18580 89
all 18581
imp 18582 89
= 7 844
imp 18584 89
all 18585
imp 18586 89
* 15339 1
* 15370 17
s 18589
= 18588 18590
imp 18591 89
all 18592
imp 18593 89
imp 18587 18594
all 18595
imp 18596 89
all 18597
imp 18598 89
* 127 18574
+ 18600 17
* 16674 18601
s 18602
= 16702 18603
imp 18604 89
all 18605
imp 18606 89
imp 18572 18607
all 18608
* 17 16533
+ 18610 1
spec 18597 18611 2429
* 789 1
= 18613 5
imp 18614 89
all 18615
imp 18616 89
s 16775
* 16395 18618
* 112 18618
+ 18620 5
* 15078 18621
s 18622
= 1 18603
* 16674 1
s 18625
* 127 18626
+ 18627 1
* 16674 18628
s 18629
* 16676 18626
= 18630 18631
* 15370 1
s 18633
* 5 18634
+ 18635 1
* 15370 18636
s 18637
* 15370 5
s 18639
* 18640 18634
= 18638 18641
all 18642
spec 482 15078 2429
spec 18643 112 18644
spec 18632 5 18645
refl 18623
law 18647
subst 18624 18623 18619 18646 18648
imp 4547 89
* 16676 18574
= 16702 18651
imp 18652 89
all 18653
imp 18654 89
* 15370 435
s 18656
= 18613 18657
imp 18658 89
all 18659
imp 18660 89
* 18657 5
= 18613 18662
imp 18663 89
all 18664
imp 18665 89
imp 18661 18666
= 16626 17
imp 18668 89
all 18669
imp 18670 89
= 16626 69
imp 18672 89
all 18673
imp 18674 89
imp 18671 18675
all 18676
* 193 583
s 18678
spec 335 18679 2429
spec 18677 16395 18680
spec 18667 18618 18681
= 18588 18657
imp 18683 89
all 18684
imp 18685 89
imp 2447 18686
spec 18687 1 2429
spec 209 127 16287
spec 338 1 2429
spec 337 127 18690
mp 18572 18691 2429
mp 3823 18689 18692
mp 18650 18693 2429
mp 2355 18688 18694
mp 16706 18682 18695
mp 18655 2429 18696
intro 18697
* 15370 112
s 18699
* 18657 18700
= 18588 18701
imp 18702 89
all 18703
imp 18704 89
subst 3184 1 127 2429 3327
* 844 761
s 18707
* 18708 1
= 18709 5
imp 18710 89
all 18711
imp 18712 89
* 18618 16395
= 1 18651
* 16676 1
* 1 16676
= 18716 18717
spec 66 16395 2429
spec 18718 18618 18719
refl 18619
law 18721
subst 18715 18619 18714 18720 18722
* 14349 1
= 18724 18574
imp 18725 89
all 18726
imp 18727 89
= 18709 18700
imp 18729 89
all 18730
imp 18731 89
* 18700 5
= 18709 18733
imp 18734 89
all 18735
imp 18736 89
imp 18732 18737
* 948 794
s 18739
* 18740 1
= 18741 17
imp 18742 89
all 18743
imp 18744 89
= 18741 69
imp 18746 89
all 18747
imp 18748 89
imp 18745 18749
all 18750
spec 335 14320 2429
spec 18751 18618 18752
spec 18738 16395 18753
* 14320 17
= 18755 18618
spec 18726 17 2429
mp 18756 18757 2429
intro 18758
mp 18728 18754 18759
subst 18713 18714 18619 18723 18760
subst 18705 127 1 18706 18761
mp 18655 2429 18762
intro 18763
mp 18650 18698 18764
intro 18765
dne 18766
subst 18617 18619 18623 18649 18767
intro 18768
gen 18769
mp 18609 18612 18770
intro 18771
mp 18599 2429 18772
intro 18773
gen 18774
mp 18500 2429 18775
intro 18776
dne 18777
mp 18583 2429 18778
intro 18779
gen 18780
mp 18503 18568 18781
intro 18782
dne 18783
mp 18496 2429 18784
intro 18785
gen 18786
mp 18429 18485 18787
intro 18788
dne 18789
intro 18790
intro 18791
gen 18792
mp 18444 18481 18793
mp 18432 18436 18794
intro 18795
intro 18796
gen 18797
gen 18798
mp 514 18425 18799
intro 18800
s 148
* 17 18802
+ 18803 5
* 112 18804
s 18805
= 18806 1
* 17 17
* 5 18808
* 1 18809
+ 10478 6645
+ 18810 18811
+ 51 18812
s 419
* 18814 18802
= 1 18815
= 18815 1
+ 51 6645
+ 51 10478
* 18818 18819
+ 51 6647
+ 51 9702
* 18821 18822
= 18823 1
+ 18810 6645
+ 18819 18825
* 5 17529
+ 18827 6647
+ 18822 18828
= 18829 1
+ 10478 18825
+ 51 18831
+ 9702 18828
+ 51 18833
= 18834 302
+ 18827 1
+ 9702 18836
+ 9702 1
+ 18827 18838
= 18837 18839
+ 9748 8
+ 9748 1
+ 5 18842
= 18841 18843
all 18844
spec 34 10478 2429
spec 18845 18810 18846
spec 18840 6645 18847
refl 18832
law 18849
subst 18835 18831 18812 18848 18850
+ 18822 1
+ 51 18838
= 18852 18853
spec 8770 10478 8771
spec 18854 18825 18855
subst 18830 18832 18813 18851 18856
* 51 18819
* 6645 18819
+ 18858 18859
* 51 18822
* 6647 18822
+ 18861 18862
= 18863 1
+ 18819 18859
+ 18822 18862
= 18866 18852
= 18862 1
+ 6645 18810
+ 6647 1
+ 1 6647
= 18870 18871
spec 15 6645 2429
spec 18872 18810 18873
* 6645 10478
+ 17822 18875
* 6647 51
* 6647 9702
+ 18877 18878
= 18879 1
+ 6645 18875
+ 6647 18878
= 18882 18870
= 18878 1
* 1 18808
* 5 18885
* 5 17528
* 17 18887
= 18888 1
* 64 18808
spec 10435 18808 10436
* 59 18808
* 69 17528
* 1 17528
= 18893 18894
refl 18892
law 18896
subst 18895 59 64 10481 18897
= 1 18893
spec 84 18808 10486
subst 18899 18892 18886 18900 18897
subst 18889 18892 18890 18898 18901
subst 18889 18890 18810 18891 18902
* 17 10478
* 5 18904
* 112 9702
* 17 18906
= 18907 70
= 18906 1
* 10478 17
* 9702 1
* 5 324
= 18911 18912
spec 85 17 10248
spec 18913 17 18914
* 70 17
* 148 112
= 18917 6679
spec 6702 1 6703
refl 18916
law 18920
subst 18918 70 10478 18919 18921
= 1 18917
spec 17762 1 17763
spec 6670 17 18924
subst 18923 18916 18904 18925 18921
subst 18909 18916 18910 18922 18926
subst 18909 18910 18885 18915 18927
refl 18905
law 18929
subst 18908 18904 18885 18928 18930
spec 6713 10478 6714
subst 18884 18905 18886 18931 18932
subst 18884 18886 18810 18903 18933
refl 18881
law 18935
subst 18883 18875 18810 18934 18936
+ 1 18878
= 18879 18938
spec 53 6645 2429
refl 18876
law 18941
subst 18939 17822 6645 18940 18942
subst 18880 18881 18869 18937 18943
* 6647 302
+ 18877 6711
= 18945 18946
* 17548 8
* 17548 5
+ 18949 17756
= 18948 18950
all 18951
spec 74 6645 2429
spec 18952 51 18953
spec 18947 10478 18954
subst 18868 18876 18869 18944 18955
subst 18868 18869 18825 18874 18956
refl 18865
law 18958
subst 18867 18859 18825 18957 18959
+ 1 18862
= 18863 18961
= 18861 1
* 51 51
* 51 10478
+ 18964 18965
* 51 9702
+ 18964 18967
= 18968 1
+ 51 18965
+ 51 18967
= 18971 302
spec 56 10478 2429
refl 18970
law 18974
subst 18972 18965 10478 18973 18975
+ 1 18967
= 18968 18977
spec 56 51 2429
refl 18966
law 18980
subst 18978 18964 51 18979 18981
subst 18969 18970 18819 18976 18982
* 51 302
+ 18964 55
= 18984 18985
spec 10369 51 10370
spec 18986 10478 18987
subst 18963 18966 18819 18983 18988
refl 18860
law 18990
subst 18962 18858 18819 18989 18991
subst 18864 18865 18826 18960 18992
* 18821 1
+ 55 6711
= 18994 18995
spec 9132 6645 9133
spec 18996 18819 18997
subst 18824 18860 18826 18993 18998
subst 18824 18826 18813 18857 18999
* 18818 473
* 18821 18802
= 19002 18994
= 18802 1
+ 10478 51
+ 1 9702
= 18838 19006
spec 15 10478 2429
spec 19007 51 19008
s 10478
+ 9702 51
= 1 19011
= 19011 1
+ 10478 0
s 19014
+ 9702 0
s 19016
= 19017 193
add0 10478
law 19019
refl 19015
law 19021
subst 19018 19014 10478 19020 19022
addS 10478 0
law 19024
subst 19013 19015 19010 19023 19025
refl 19005
law 19027
subst 19012 19005 19010 19026 19028
= 18802 193
refl 473
law 19031
subst 19030 70 10478 18919 19032
subst 19004 19010 19005 19029 19033
subst 19004 19005 18819 19009 19034
refl 19001
law 19036
subst 19003 473 18819 19035 19037
* 1 18802
= 18815 19039
= 18814 1
+ 6645 51
spec 18872 51 18873
s 6645
+ 6647 51
= 1 19045
= 19045 1
+ 6645 0
s 19048
+ 6647 0
s 19050
= 19051 193
add0 6645
law 19053
refl 19049
law 19055
subst 19052 19048 6645 19054 19056
addS 6645 0
law 19058
subst 19047 19049 19044 19057 19059
refl 19042
law 19061
subst 19046 19042 19044 19060 19062
= 18814 193
refl 478
law 19065
subst 19064 69 6645 6704 19066
subst 19041 19044 19042 19063 19067
subst 19041 19042 18818 19043 19068
refl 479
law 19070
subst 19040 478 18818 19069 19071
subst 18817 19001 18820 19038 19072
subst 18817 18820 18813 19000 19073
subst 18816 479 18813 19074 19071
+ 18812 51
+ 9702 6647
+ 18827 19077
+ 19078 51
= 19079 1
+ 51 18811
+ 18810 19081
+ 18827 302
+ 51 18836
= 19083 19084
* 17 17551
+ 19086 8
+ 19086 1
+ 5 19088
= 19087 19089
all 19090
spec 34 18810 2429
spec 19091 51 19092
spec 19085 18811 19093
+ 18811 51
+ 18810 19095
+ 19077 51
+ 18827 19097
= 19098 18836
= 19097 1
+ 10478 18818
+ 9702 302
= 19102 18853
spec 18845 51 18846
spec 19103 6645 19104
+ 10478 19042
+ 9702 19045
= 19107 18838
refl 19106
law 19109
subst 19108 19042 18818 19043 19110
+ 19077 1
+ 9702 18870
= 19112 19113
+ 9748 5
+ 19115 1
= 19116 18841
all 19117
spec 23 10478 2429
spec 19118 6645 19119
spec 19114 51 19120
subst 19100 19106 19101 19111 19121
subst 19100 19101 19081 19105 19122
refl 19096
law 19124
subst 19099 19095 19081 19123 19125
+ 19078 1
+ 18827 19112
= 19127 19128
+ 19086 5
+ 19130 1
= 19131 19087
all 19132
spec 23 18810 2429
spec 19133 18811 19134
spec 19129 51 19135
subst 19080 19096 19082 19126 19136
subst 19080 19082 18813 19094 19137
s 18812
= 1 19079
+ 18812 0
s 19141
+ 19078 0
s 19143
= 19144 193
add0 18812
law 19146
refl 19142
law 19148
subst 19145 19141 18812 19147 19149
addS 18812 0
law 19151
subst 19080 19142 19139 19150 19152
refl 19076
law 19154
subst 19140 19076 19139 19153 19155
= 18806 193
= 18805 1
* 1 6645
+ 19159 5
+ 1 19160
* 17 19161
* 5 6647
+ 19163 17
+ 5 19164
* 112 19165
= 19166 1
* 17 19160
+ 70 19168
* 112 19164
+ 148 19170
= 19171 1
+ 10478 19168
+ 9702 19170
= 19174 18838
= 19170 1
* 17 19159
+ 19177 69
* 112 19163
+ 19179 419
= 19180 1
+ 18810 69
+ 18827 419
= 19183 18836
refl 19182
law 19185
subst 19184 69 6645 6704 19186
+ 1 419
= 19180 19188
= 19179 1
* 17 6645
* 1 19191
* 5 18197
= 19193 59
= 18197 1
* 6645 17
spec 6713 17 6714
* 69 17
= 18203 6679
refl 19198
law 19200
subst 19199 69 6645 6704 19201
= 1 18203
* 419 1
* 112 70
= 19204 19205
spec 17762 5 17763
spec 19206 17 19207
subst 19203 19198 19191 19208 19201
subst 19195 19198 19196 19202 19209
subst 19195 19196 18809 19197 19210
refl 19192
law 19212
subst 19194 19191 18809 19211 19213
* 10478 6645
spec 18913 6645 18914
* 70 6645
* 148 6647
= 19218 17527
refl 19217
law 19220
subst 19219 70 10478 18919 19221
= 1 19218
spec 6670 6645 18924
subst 19223 19217 19177 19224 19221
subst 19190 19217 19215 19222 19225
subst 19190 19215 19192 19216 19226
subst 19190 19192 18810 19214 19227
refl 19178
law 19229
subst 19189 19177 18810 19228 19230
subst 19181 19182 18825 19187 19231
+ 19163 1
* 112 19233
+ 19179 324
= 19234 19235
spec 17729 19159 17730
spec 19236 5 19237
subst 19176 19178 18825 19232 19238
refl 19173
law 19240
subst 19175 19168 18825 19239 19241
+ 1 19170
= 19171 19243
refl 19169
law 19245
subst 19244 70 10478 18919 19246
subst 19172 19173 18831 19242 19247
spec 17729 1 17730
spec 10898 19160 19249
subst 19167 19169 18831 19248 19250
subst 19167 18831 18812 18848 19251
= 18805 324
= 18804 1
+ 19160 1
+ 19164 5
= 19256 1
+ 19159 13
+ 19163 8
+ 5 19233
= 19259 19260
* 17 17548
+ 19262 8
+ 19262 1
+ 5 19264
= 19263 19265
all 19266
spec 34 19159 2429
spec 19267 1 19268
spec 19261 5 19269
+ 19159 8
+ 19163 18
= 19272 19233
refl 19271
law 19274
subst 19273 8 13 17130 19275
+ 19164 1
+ 19163 25
= 19277 19278
+ 19262 5
+ 19280 1
= 19281 19263
all 19282
spec 23 19159 2429
spec 19283 5 19284
spec 19279 1 19285
subst 19257 19271 19258 19276 19286
subst 19257 19258 19161 19270 19287
= 18804 13
= 18803 1
* 5 18819
* 17 18822
= 19292 1
+ 5 19159
spec 16309 19159 16310
* 5 10478
+ 6504 19296
* 17 9702
+ 16944 19298
= 19299 1
+ 5 19296
+ 17 19298
= 19302 25
= 19298 1
* 64 17
spec 10435 17 10436
* 59 17
* 69 112
= 19308 6679
refl 19307
law 19310
subst 19309 59 64 10481 19311
= 1 19308
spec 84 17 10486
subst 19313 19307 19296 19314 19311
subst 19304 19307 19305 19312 19315
subst 19304 19305 19159 19306 19316
refl 19301
law 19318
subst 19303 19296 19159 19317 19319
+ 1 19298
= 19299 19321
refl 19297
law 19323
subst 19322 6504 5 16962 19324
subst 19300 19301 19294 19320 19325
spec 16969 10478 16970
subst 19293 19297 19294 19326 19327
subst 19293 19294 19160 19295 19328
= 18803 70
refl 474
law 19331
subst 19330 473 18819 19035 19332
subst 19290 19291 19160 19329 19333
refl 475
law 19335
subst 19289 474 19160 19334 19336
subst 19254 19255 19161 19288 19337
refl 476
law 19339
subst 19253 475 19161 19338 19340
subst 19158 19162 18812 19252 19341
refl 477
law 19343
subst 19157 476 18812 19342 19344
subst 18807 19139 19076 19156 19345
subst 18807 19076 18813 19138 19346
subst 18807 18813 479 19075 19347
gen 19348
gen 19349
gen 19350
mp 483 18801 19351
intro 19352
* 13710 5
* 14320 1
s 19355
= 19354 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
= 58 435
imp 19364 89
all 19365
spec 15075 193 2429
spec 306 1 2429
mp 306 19367 19368
imp 706 186
imp 3676 19370
spec 18467 17 18468
spec 19371 112 19372
+ 193 5
= 19374 17
spec 492 5 2429
+ 6 17
= 19377 1
+ 51 13
+ 168 5
= 1 19380
= 19380 1
+ 51 17
+ 19383 5
= 19384 1
+ 51 18
= 19386 302
refl 8768
law 19388
subst 19387 8 13 17130 19389
+ 19383 1
+ 51 25
= 19391 19392
spec 8770 5 8771
spec 19393 1 19394
subst 19385 8768 19379 19390 19395
= 19380 13
= 168 1
+ 5 51
spec 16309 51 16310
+ 17 51
= 1 19401
= 19401 1
s 6264
s 6266
= 19405 193
refl 19404
law 19407
subst 19406 6264 5 6499 19408
addS 5 0
law 19410
subst 19403 19404 6 19409 19411
refl 19399
law 19413
subst 19402 19399 6 19412 19414
subst 19398 19399 3726 19400 19415
refl 7
law 19417
subst 19397 6 3726 19416 19418
subst 19382 8767 19379 19396 19419
subst 19381 7 19379 19420 19418
+ 302 5
spec 8770 1 8771
spec 8769 5 19423
= 19377 42
= 6 1
+ 1 51
spec 15 1 2429
spec 14 51 19428
= 1 19399
= 19399 1
s 13290
= 19404 193
refl 19432
law 19434
subst 19433 13290 1 13304 19435
addS 1 0
law 19437
subst 19431 19432 193 19436 19438
refl 19427
law 19440
subst 19430 19427 193 19439 19441
subst 19426 19427 302 19429 19442
refl 19374
law 19444
subst 19425 193 302 19443 19445
subst 19378 19422 19379 19424 19446
subst 19378 19379 7 19421 19447
subst 19378 7 17 2429 19448
mp 19375 19376 19449
intro 19450
mp 494 19373 19451
mp 1780 19452 2429
mp 2137 19369 19453
* 15221 5
s 18724
= 19455 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
* 13710 1
* 13709 13709
* 13709 19465
s 19466
= 19464 19467
imp 19468 89
all 19469
= 302 13709
imp 19471 89
all 19472
imp 19473 89
spec 417 451 2429
spec 7759 435 7760
mp 7749 19476 7762
mp 15122 19477 2429
mp 19474 19475 19478
* 634 761
s 19480
* 19481 5
s 18709
= 19482 19483
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
* 632 17
* 632 15220
* 19491 19492
+ 19493 5
* 15221 19494
= 19495 19456
imp 19496 89
all 19497
imp 19498 89
* 369 13709
* 11823 19500
+ 19501 1
spec 19488 19502 2429
* 13710 19502
* 14320 19501
s 19505
= 19504 19506
spec 19497 19501 2429
= 19495 1
* 13710 19501
+ 19510 19464
* 15221 19493
+ 19512 19455
= 19513 1
+ 19510 19467
* 15220 15220
* 15220 19516
s 19517
+ 19512 19518
= 19519 1
* 584 19501
s 19521
+ 19510 19522
* 14258 19493
s 19524
+ 19512 19525
= 19526 1
+ 13710 584
* 19528 19501
s 19529
+ 15221 14258
* 19531 19493
s 19532
* 1 19493
s 19534
= 19533 19535
= 1 14349
= 14349 1
+ 369 168
* 19539 583
s 19540
+ 632 369
* 19542 590
s 19543
= 19544 1
+ 13709 584
s 19546
= 1 19531
+ 15221 1
+ 15220 1
s 19550
= 19549 19551
spec 11 13709 2429
spec 19552 584 19553
refl 19528
law 19555
subst 19548 19528 19547 19554 19556
= 19544 193
* 19542 1
+ 642 374
= 19559 19560
+ 634 5
* 19562 1
+ 7888 59
= 19563 19564
all 19565
spec 80 369 2429
spec 19566 168 19567
spec 19561 583 19568
refl 19541
law 19570
subst 19558 19540 19546 19569 19571
subst 19545 19547 19528 19557 19572
s 7558
= 14349 19574
s 1465
= 1 19542
addS 369 17
law 19578
refl 19539
law 19580
subst 19577 19539 19576 19579 19581
= 634 193
+ 632 112
= 1 19584
refl 1465
law 19586
subst 19585 1465 127 2429 19587
refl 632
law 19589
subst 19583 127 1465 19588 19590
subst 17098 19576 19539 19582 19591
refl 14320
law 19593
subst 19575 632 19539 19592 19594
subst 19538 19541 19528 19573 19595
subst 19537 14320 19528 19596 19594
refl 19530
law 19598
subst 19536 19528 14320 19597 19599
+ 19510 19521
s 19601
+ 19512 19524
s 19603
= 19604 193
= 1 19532
* 19531 1
* 15221 1
* 14258 1
+ 19608 19609
= 19607 19610
+ 19481 5
* 19612 1
* 19481 1
+ 19614 59
= 19613 19615
all 19616
spec 80 13710 2429
spec 19617 584 19618
spec 19611 19501 19619
refl 19529
law 19621
subst 19606 19529 19601 19620 19622
refl 19602
law 19624
subst 19605 19601 19529 19623 19625
addS 19510 19521
law 19627
subst 19527 19602 19530 19626 19628
subst 19527 19530 19506 19600 19629
+ 19512 193
= 19519 19631
= 1 19524
= 19524 1
* 168 11823
* 583 19500
* 19635 19636
* 590 19492
* 1 19638
= 19639 19517
* 369 19491
= 1 19641
= 19641 1
* 369 267
* 632 13474
= 19645 642
refl 19644
law 19647
subst 19646 267 583 2429 19648
+ 19163 9702
+ 6645 19650
+ 5 19651
= 1 19645
= 19645 1
+ 5 6645
* 17670 19655
* 17077 17531
= 19657 1
+ 19655 19650
+ 17531 1
+ 17 18870
= 19660 19661
spec 16850 6645 16851
spec 19662 19650 19663
* 51 19655
* 112 19655
+ 19665 19666
* 51 17531
* 127 17531
+ 19668 19669
= 19670 1
+ 19655 19666
+ 17531 19669
= 19673 19660
= 19669 1
+ 9702 19163
+ 1 9748
= 18842 19677
spec 15 9702 2429
spec 19678 19163 19679
* 112 6645
+ 148 19681
* 127 6647
+ 146 19683
= 19684 1
+ 9702 19681
+ 9748 19683
= 19687 18842
= 19683 1
* 5 419
* 17 3092
= 19691 70
refl 19690
law 19693
subst 19692 419 6647 17904 19694
* 9702 17
* 9748 1
* 17 3182
= 19697 19698
spec 6671 112 6672
spec 19699 17 19700
* 148 17
* 146 112
= 19703 6679
refl 19702
law 19705
subst 19704 148 9702 18236 19706
= 1 19703
* 146 1
* 127 70
= 19709 19710
spec 10200 5 10201
spec 19711 17 19712
subst 19708 19702 19681 19713 19706
subst 19689 19702 19696 19707 19714
subst 19689 19696 19690 19701 19715
subst 19689 19690 19163 19695 19716
refl 19686
law 19718
subst 19688 19681 19163 19717 19719
+ 1 19683
= 19684 19721
refl 19682
law 19723
subst 19722 148 9702 18236 19724
subst 19685 19686 19676 19720 19725
* 127 25
+ 146 3182
= 19727 19728
* 435 8
+ 6675 10251
= 19730 19731
all 19732
spec 74 112 2429
spec 19733 5 19734
spec 19729 6645 19735
subst 19675 19682 19676 19726 19736
subst 19675 19676 19650 19680 19737
refl 19672
law 19739
subst 19674 19666 19650 19738 19740
+ 1 19669
= 19670 19742
= 19668 1
* 51 6645
+ 233 19745
+ 9068 18281
= 19747 1
+ 5 19745
+ 17 18281
= 19750 25
spec 56 6645 2429
refl 19749
law 19753
subst 19751 19745 6645 19752 19754
+ 1 18281
= 19747 19756
refl 19746
law 19758
subst 19757 233 5 10536 19759
subst 19748 19749 19655 19755 19760
spec 18301 6645 18302
subst 19744 19746 19655 19761 19762
refl 19667
law 19764
subst 19743 19665 19655 19763 19765
subst 19671 19672 19659 19741 19766
spec 18396 19655 18397
subst 19658 19667 19659 19767 19768
subst 19658 19659 19652 19664 19769
* 17670 267
* 17077 13474
= 19772 18394
= 13474 1
* 19383 5
* 17670 17
= 19776 1
+ 233 69
+ 9068 419
= 19779 1
+ 5 69
+ 17 419
= 19782 25
refl 19781
law 19784
subst 19783 69 6645 6704 19785
= 19779 19188
refl 19778
law 19788
subst 19787 233 5 10536 19789
subst 19780 19781 19655 19786 19790
= 18375 18378
spec 9132 17 9133
spec 19792 5 19793
subst 19777 19778 19655 19791 19794
= 13474 10478
= 369 1
spec 14758 51 14759
= 1 17859
= 17859 1
= 17863 193
add0 17
law 19802
refl 19405
law 19804
subst 19801 6266 17 19803 19805
addS 17 0
law 19807
subst 19800 19405 168 19806 19808
refl 19401
law 19810
subst 19799 19401 168 19809 19811
subst 19797 19401 19383 19798 19812
refl 267
law 19814
subst 19796 168 19383 19813 19815
subst 19774 19775 19655 19795 19816
refl 19771
law 19818
subst 19773 267 19655 19817 19819
* 1 13474
= 19645 19821
subst 19822 369 17670 17876 19648
subst 19654 19771 19656 19820 19823
subst 19654 19656 19652 19770 19824
subst 19653 19644 19652 19825 19648
+ 5 9702
* 19383 19827
+ 17 9748
* 17670 19829
= 19830 1
+ 6645 19163
+ 19827 19832
+ 6647 19262
+ 19829 19834
= 19835 1
+ 9702 19832
+ 5 19837
+ 9748 19834
+ 17 19839
= 19840 25
= 19839 1
+ 6645 19676
+ 9748 19262
+ 6647 19844
= 19845 18870
refl 19843
law 19847
subst 19846 19676 19650 19680 19848
+ 9748 18870
+ 6647 18842
= 19850 19851
+ 9704 8
+ 9704 1
+ 5 19854
= 19853 19855
all 19856
spec 34 9702 2429
spec 19857 6645 19858
spec 19852 19163 19859
subst 19842 19843 19651 19849 19860
refl 19838
law 19862
subst 19841 19837 19651 19861 19863
+ 19829 1
+ 17 18842
= 19865 19866
spec 16850 9702 16851
spec 19867 19832 19868
subst 19836 19838 19652 19864 19869
* 51 19827
* 17 19827
+ 19871 19872
* 51 19829
* 112 19829
+ 19874 19875
= 19876 1
+ 19827 19872
+ 19829 19875
= 19879 19865
= 19875 1
+ 69 19298
* 112 9748
+ 419 19883
= 19884 1
+ 6645 19298
+ 6647 19883
= 19887 18870
= 19883 1
* 6645 112
spec 6713 112 6714
* 419 127
= 19892 10292
refl 19308
law 19894
subst 19893 69 6645 6704 19895
= 1 19892
spec 19206 112 19207
subst 19897 19308 19298 19898 19895
subst 19889 19308 19890 19896 19899
subst 19889 19890 19163 19891 19900
refl 19886
law 19902
subst 19888 19298 19163 19901 19903
+ 1 19883
= 19884 19905
refl 19882
law 19907
subst 19906 69 6645 6704 19908
subst 19885 19886 19832 19904 19909
* 112 25
+ 419 324
= 19911 19912
spec 17729 5 17730
spec 19913 9702 19914
subst 19881 19882 19832 19910 19915
refl 19878
law 19917
subst 19880 19872 19832 19916 19918
+ 1 19875
= 19876 19920
= 19874 1
+ 233 18967
* 51 9748
+ 9068 19924
= 19925 1
+ 5 18967
+ 17 19924
= 19928 25
spec 56 9702 2429
refl 19927
law 19931
subst 19929 18967 9702 19930 19932
+ 1 19924
= 19925 19934
refl 19923
law 19936
subst 19935 233 5 10536 19937
subst 19926 19927 19827 19933 19938
spec 18301 9702 18302
subst 19922 19923 19827 19939 19940
refl 19873
law 19942
subst 19921 19871 19827 19941 19943
subst 19877 19878 19833 19919 19944
spec 19792 19827 19793
subst 19831 19873 19833 19945 19946
subst 19831 19833 19652 19870 19947
* 19383 11823
* 17670 19491
= 19950 18375
= 19491 1
* 17670 5
* 17077 17
= 19954 1
+ 233 148
+ 9068 146
= 19957 1
+ 5 148
+ 17 146
= 19960 25
refl 19959
law 19962
subst 19961 148 9702 18236 19963
+ 1 146
= 19957 19965
refl 19956
law 19967
subst 19966 233 5 10536 19968
subst 19958 19959 19827 19964 19969
spec 18396 5 18397
subst 19955 19956 19827 19970 19971
= 19491 10478
refl 11823
law 19974
subst 19973 369 17670 17876 19975
subst 19952 19953 19827 19972 19976
refl 19949
law 19978
subst 19951 11823 19827 19977 19979
* 1 19491
= 19641 19981
refl 19635
law 19983
subst 19982 168 19383 19813 19984
subst 19643 19949 19828 19980 19985
subst 19643 19828 19652 19948 19986
subst 19643 19652 19644 19826 19987
subst 19643 19644 13709 19649 19988
subst 19642 19635 13709 19989 19984
* 15220 1
= 19991 19517
= 1 19638
= 19638 1
* 583 369
* 19995 13709
* 590 632
* 19997 15220
* 1 15220
= 19998 19999
spec 7572 369 7573
refl 19996
law 20002
subst 20000 19995 13709 20001 20003
= 1 19998
* 19997 1
* 590 642
= 20006 20007
spec 7603 369 7604
spec 20008 13709 20009
subst 20005 19996 19636 20010 20003
subst 19994 19996 19465 20004 20011
refl 19636
law 20013
subst 19993 19636 19465 20012 20014
refl 19466
law 20016
subst 19992 19465 19636 20015 20017
subst 19640 13709 19635 19990 20018
* 19491 1
* 14258 20020
* 19641 6628
= 20021 20022
* 14304 59
* 639 10751
= 20024 20025
all 20026
* 9043 59
* 1386 70
= 20028 20029
all 20030
all 20031
spec 425 168 2429
spec 20032 583 20033
spec 20027 11823 20034
spec 20023 19500 20035
subst 19634 19637 19466 20019 20036
refl 19521
law 20038
subst 19633 19521 19466 20037 20039
refl 19515
law 20041
subst 19632 19466 19521 20040 20042
subst 19520 19523 19506 19630 20043
+ 19512 1
= 19513 20045
refl 19511
law 20047
subst 20046 19464 19467 2429 20048
subst 19514 19515 19506 20044 20049
+ 19493 1
* 15221 20051
+ 19512 19608
= 20052 20053
* 19481 8
+ 19482 19614
= 20055 20056
all 20057
spec 74 13710 2429
spec 20058 19501 20059
spec 20054 1 20060
subst 19509 19511 19506 20050 20061
mp 19507 19508 20062
intro 20063
mp 19499 19503 20064
intro 20065
mp 19490 2429 20066
intro 20067
gen 20068
mp 19470 19479 20069
intro 20070
dne 20071
mp 19463 2429 20072
intro 20073
gen 20074
mp 19366 19454 20075
intro 20076
dne 20077
mp 19363 2429 20078
intro 20079
gen 20080
mp 449 2429 20081
intro 20082
dne 20083
intro 20084
intro 20085
intro 20086
intro 20087
gen 20088
gen 20089
gen 20090
gen 20091
mp 472 19353 20092
intro 20093
* 3092 69
= 20095 1
* 112 83
* 112 69
* 127 20098
= 20099 1
* 112 10434
* 146 148
= 1 20102
spec 19711 70 19712
refl 421
law 20105
subst 20103 421 20101 20104 20106
= 20099 3182
= 20098 1
* 17 148
= 1 20110
= 20110 1
= 20110 70
refl 10434
law 20114
subst 20113 70 10478 18919 20115
subst 20112 19296 19159 19317 20116
subst 20111 10434 19159 20117 20115
* 17 64
= 19681 1
* 1 69
= 19690 59
refl 20121
law 20123
subst 20122 69 6645 6704 20124
* 10478 5
spec 18913 5 18914
* 70 5
= 19702 10478
refl 20128
law 20130
subst 20129 70 10478 18919 20131
= 1 19702
spec 6670 5 18924
subst 20133 20128 20119 20134 20131
subst 20120 20128 20126 20132 20135
subst 20120 20126 20121 20127 20136
subst 20120 20121 19159 20125 20137
= 20098 324
refl 83
law 20140
subst 20139 59 64 10481 20141
subst 20109 20119 19159 20138 20142
subst 20109 19159 10434 20118 20143
refl 20097
law 20145
subst 20108 83 10434 20144 20146
subst 20100 20101 421 20107 20147
spec 18212 59 18213
subst 20096 20097 421 20148 20149
gen 20150
gen 20151
gen 20152
gen 20153
mp 426 20094 20154
intro 20155
spec 408 1 2429
mp 315 20157 2429
* 17 18808
s 20159
= 1413 20160
imp 20161 89
all 20162
imp 20163 89
s 59
* 6 20165
= 20166 412
spec 20162 20165 2429
s 64
* 193 20169
* 1 1
* 1 20171
s 20172
= 20170 20173
subst 3094 5 193 2429 3180
* 6 5
s 20176
* 13946 20177
= 20178 1
+ 20171 20172
+ 20171 20180
+ 20171 20181
+ 1 20182
+ 1 20183
+ 1 20184
+ 51 20185
+ 51 20186
* 193 193
* 193 20188
s 20189
* 6 6
* 6 20191
s 20192
= 1 20193
= 20193 1
+ 20186 51
+ 410 411
+ 410 20197
+ 410 20198
+ 5 20199
+ 5 20200
+ 5 20201
+ 51 20202
+ 20203 51
= 20204 1
+ 20185 51
+ 51 20206
+ 20202 51
+ 51 20208
= 20209 302
= 20208 1
+ 51 20184
+ 1 20212
spec 18331 20184 18333
+ 20184 51
+ 1 20215
+ 20201 51
+ 5 20217
= 20218 8
= 20217 1
+ 51 20183
+ 1 20221
spec 18331 20183 18333
+ 20183 51
+ 1 20224
+ 20200 51
+ 5 20226
= 20227 8
= 20226 1
+ 51 20182
+ 1 20230
spec 18331 20182 18333
+ 20182 51
+ 1 20233
+ 20199 51
+ 5 20235
= 20236 8
= 20235 1
+ 51 20181
+ 20171 20239
+ 410 302
+ 410 1
+ 51 20242
= 20241 20243
+ 18808 8
+ 18808 1
+ 5 20246
= 20245 20247
all 20248
spec 34 20171 2429
spec 20249 51 20250
spec 20244 20181 20251
+ 20181 51
+ 20171 20253
+ 20198 51
+ 410 20255
= 20256 20242
= 20255 1
+ 51 20180
+ 20171 20259
spec 20244 20180 20251
+ 20180 51
+ 20171 20262
+ 20197 51
+ 410 20264
= 20265 20242
= 20264 1
+ 51 20172
+ 20171 20268
spec 20244 20172 20251
+ 20172 51
+ 20171 20271
+ 411 51
+ 410 20273
= 20274 20242
+ 411 1
+ 1 411
= 20276 20277
spec 15 20172 2429
spec 20278 51 20279
refl 20272
law 20281
subst 20275 20271 20268 20280 20282
+ 20197 1
+ 410 20276
= 20284 20285
+ 18808 5
+ 20287 1
= 20288 20245
all 20289
spec 23 20171 2429
spec 20290 20172 20291
spec 20286 51 20292
subst 20267 20272 20269 20283 20293
subst 20267 20269 20259 20270 20294
refl 20263
law 20296
subst 20266 20262 20259 20295 20297
+ 20198 1
+ 410 20284
= 20299 20300
spec 20290 20180 20291
spec 20301 51 20302
subst 20258 20263 20260 20298 20303
subst 20258 20260 20239 20261 20304
refl 20254
law 20306
subst 20257 20253 20239 20305 20307
+ 20199 1
+ 410 20299
= 20309 20310
spec 20290 20181 20291
spec 20311 51 20312
subst 20238 20254 20240 20308 20313
subst 20238 20240 20230 20252 20314
refl 20234
law 20316
subst 20237 20233 20230 20315 20317
+ 20200 1
+ 5 20309
= 20319 20320
spec 22 20182 16891
spec 20321 51 20322
subst 20229 20234 20231 20318 20323
subst 20229 20231 20221 20232 20324
refl 20225
law 20326
subst 20228 20224 20221 20325 20327
+ 20201 1
+ 5 20319
= 20329 20330
spec 22 20183 16891
spec 20331 51 20332
subst 20220 20225 20222 20328 20333
subst 20220 20222 20212 20223 20334
refl 20216
law 20336
subst 20219 20215 20212 20335 20337
+ 20202 1
+ 5 20329
= 20339 20340
spec 22 20184 16891
spec 20341 51 20342
subst 20211 20216 20213 20338 20343
subst 20211 20213 20186 20214 20344
refl 20207
law 20346
subst 20210 20206 20186 20345 20347
+ 20203 1
+ 51 20339
= 20349 20350
spec 8770 20185 8771
spec 20351 51 20352
subst 20205 20207 20187 20348 20353
s 20186
= 1 20204
+ 20186 0
s 20357
+ 20203 0
s 20359
= 20360 193
add0 20186
law 20362
refl 20358
law 20364
subst 20361 20357 20186 20363 20365
addS 20186 0
law 20367
subst 20205 20358 20355 20366 20368
refl 20196
law 20370
subst 20356 20196 20355 20369 20371
= 20193 193
= 20192 1
+ 1 20171
+ 1 20375
+ 51 20376
* 302 20377
+ 5 410
+ 5 20379
+ 51 20380
* 3726 20381
= 20382 1
+ 1 20181
+ 20377 20384
+ 5 20198
+ 20381 20386
= 20387 1
+ 20376 20384
+ 51 20389
+ 20380 20386
+ 51 20391
= 20392 302
= 20391 1
+ 20375 20384
+ 1 20395
+ 20379 20386
+ 5 20397
= 20398 8
= 20397 1
+ 20171 20384
+ 1 20401
+ 410 20386
+ 5 20403
= 20404 8
+ 410 8
+ 5 20242
= 20406 20407
spec 20249 1 20250
spec 20408 20181 20409
refl 20402
law 20411
subst 20405 20401 20183 20410 20412
+ 20379 1
= 20414 20407
spec 22 20171 16891
spec 20415 20384 20416
subst 20400 20402 20184 20413 20417
refl 20396
law 20419
subst 20399 20395 20184 20418 20420
+ 20380 1
+ 5 20414
= 20422 20423
spec 22 20375 16891
spec 20424 20384 20425
subst 20394 20396 20185 20421 20426
refl 20390
law 20428
subst 20393 20389 20185 20427 20429
+ 20381 1
+ 51 20422
= 20431 20432
spec 8770 20376 8771
spec 20433 20384 20434
subst 20388 20390 20186 20430 20435
* 51 20377
* 1 20377
+ 20437 20438
* 51 20381
* 5 20381
+ 20440 20441
= 20442 1
+ 20377 20438
+ 20381 20441
= 20445 20431
= 20441 1
* 1 20376
+ 52 20448
* 5 20380
+ 6504 20450
= 20451 1
+ 1 20448
+ 5 20450
= 20454 8
= 20450 1
* 1 20375
+ 20171 20457
* 5 20379
+ 410 20459
= 20460 20242
* 5 8
+ 410 59
= 20462 20463
spec 73 1 16990
spec 20464 20171 20465
refl 20458
law 20467
subst 20461 20457 20180 20466 20468
spec 20464 20375 20465
subst 20456 20458 20181 20469 20470
refl 20453
law 20472
subst 20455 20448 20181 20471 20473
+ 1 20450
= 20451 20475
refl 20449
law 20477
subst 20476 52 1 6507 20478
subst 20452 20453 20384 20474 20479
spec 17004 20376 17005
subst 20447 20449 20384 20480 20481
refl 20444
law 20483
subst 20446 20438 20384 20482 20484
+ 1 20441
= 20442 20486
= 20440 1
* 51 20376
+ 18964 20489
* 51 20380
+ 18964 20491
= 20492 1
+ 51 20489
+ 51 20491
= 20495 302
= 20491 1
* 51 20375
+ 55 20498
* 51 20379
+ 233 20500
= 20501 1
+ 1 20498
+ 5 20500
= 20504 8
= 20500 1
* 51 20171
+ 55 20507
* 51 410
+ 233 20509
= 20510 1
+ 1 20507
+ 5 20509
= 20513 8
spec 56 20171 2429
refl 20512
law 20516
subst 20514 20507 20171 20515 20517
+ 1 20509
= 20510 20519
refl 20508
law 20521
subst 20520 55 1 10917 20522
subst 20511 20512 20375 20518 20523
spec 10369 1 10370
spec 10368 20171 20525
subst 20506 20508 20375 20524 20526
refl 20503
law 20528
subst 20505 20498 20375 20527 20529
+ 1 20500
= 20501 20531
refl 20499
law 20533
subst 20532 55 1 10917 20534
subst 20502 20503 20376 20530 20535
spec 10368 20375 20525
subst 20497 20499 20376 20536 20537
refl 20494
law 20539
subst 20496 20489 20376 20538 20540
+ 1 20491
= 20492 20542
refl 20490
law 20544
subst 20543 18964 51 18979 20545
subst 20493 20494 20377 20541 20546
spec 18986 20376 18987
subst 20488 20490 20377 20547 20548
refl 20439
law 20550
subst 20487 20437 20377 20549 20551
subst 20443 20444 20385 20485 20552
spec 9132 1 9133
spec 9131 20377 20554
subst 20383 20439 20385 20553 20555
subst 20383 20385 20186 20436 20556
* 302 20188
* 3726 20191
= 20559 9129
= 20191 1
* 302 302
* 3726 3726
= 20563 1
+ 302 20375
spec 8769 20375 19423
* 1 302
+ 18984 20567
* 51 3726
* 5 3726
+ 20569 20570
= 20571 1
+ 302 20567
+ 3726 20570
= 20574 8767
= 20570 1
+ 52 20171
+ 6504 410
+ 1 410
= 20578 20579
refl 20577
law 20581
subst 20580 52 1 6507 20582
spec 17004 1 17005
subst 20576 20577 20375 20583 20584
refl 20573
law 20586
subst 20575 20567 20375 20585 20587
+ 1 20570
= 20571 20589
= 20569 1
+ 18964 233
= 20592 1
+ 51 55
+ 51 233
= 20595 302
refl 20594
law 20597
subst 20596 55 1 10917 20598
+ 1 233
= 20592 20600
refl 18985
law 20602
subst 20601 18964 51 18979 20603
subst 20593 20594 302 20599 20604
spec 18986 1 18987
subst 20591 18985 302 20605 20606
refl 20568
law 20608
subst 20590 18984 302 20607 20609
subst 20572 20573 20565 20588 20610
spec 9131 302 20554
subst 20564 20568 20565 20611 20612
subst 20564 20565 20377 20566 20613
* 302 193
* 3726 6
= 20616 9129
refl 20615
law 20618
subst 20617 193 302 19443 20619
* 1 6
= 20191 20621
refl 20188
law 20623
subst 20622 193 302 19443 20624
subst 20561 20615 20562 20620 20625
subst 20561 20562 20377 20614 20626
refl 20558
law 20628
subst 20560 20188 20377 20627 20629
* 1 20191
= 20192 20631
refl 20189
law 20633
subst 20632 193 302 19443 20634
subst 20374 20558 20378 20630 20635
subst 20374 20378 20186 20557 20636
refl 20190
law 20638
subst 20373 20189 20186 20637 20639
subst 20195 20355 20196 20372 20640
subst 20195 20196 20187 20354 20641
subst 20194 20190 20187 20642 20639
+ 51 302
+ 51 20375
* 20644 20645
+ 51 3726
+ 51 20379
* 20647 20648
= 20649 1
+ 1 20384
+ 51 20651
+ 20645 20652
+ 5 20386
+ 51 20654
+ 20648 20655
= 20656 1
+ 20375 20652
+ 51 20658
+ 20379 20655
+ 51 20660
= 20661 302
= 20660 1
+ 20171 20652
+ 1 20664
+ 410 20655
+ 5 20666
= 20667 8
= 20666 1
+ 20171 20651
+ 51 20670
+ 410 20654
+ 51 20672
= 20673 302
= 20672 1
spec 20408 20384 20409
subst 20675 20402 20184 20413 20676
refl 20671
law 20678
subst 20674 20670 20184 20677 20679
spec 20244 20651 20251
subst 20669 20671 20212 20680 20681
refl 20665
law 20683
subst 20668 20664 20212 20682 20684
spec 20415 20652 20416
subst 20663 20665 20213 20685 20686
subst 20663 20213 20186 20214 20687
refl 20659
law 20689
subst 20662 20658 20186 20688 20690
+ 20648 1
+ 51 20414
= 20692 20693
spec 8770 20375 8771
spec 20694 20652 20695
subst 20657 20659 20187 20691 20696
* 51 20645
* 302 20645
+ 20698 20699
* 51 20648
* 3726 20648
+ 20701 20702
= 20703 1
+ 20645 20699
+ 20648 20702
= 20706 20692
= 20702 1
+ 1 20180
+ 20645 20709
+ 5 20197
+ 20648 20711
= 20712 1
+ 20375 20709
+ 51 20714
+ 20379 20711
+ 51 20716
= 20717 302
= 20716 1
+ 20171 20709
+ 1 20720
+ 410 20711
+ 5 20722
= 20723 8
spec 20408 20180 20409
refl 20721
law 20726
subst 20724 20720 20384 20725 20727
spec 20415 20709 20416
subst 20719 20721 20651 20728 20729
refl 20715
law 20731
subst 20718 20714 20651 20730 20732
spec 20694 20709 20695
subst 20713 20715 20652 20733 20734
* 1 20645
+ 20698 20736
* 5 20648
+ 20701 20738
= 20739 1
+ 20645 20736
+ 20648 20738
= 20742 20692
= 20738 1
+ 52 20457
+ 6504 20459
= 20746 1
+ 1 20457
+ 5 20459
= 20749 8
refl 20748
law 20751
subst 20750 20457 20180 20466 20752
+ 1 20459
= 20746 20754
refl 20745
law 20756
subst 20755 52 1 6507 20757
subst 20747 20748 20709 20753 20758
spec 17004 20375 17005
subst 20744 20745 20709 20759 20760
refl 20741
law 20762
subst 20743 20736 20709 20761 20763
+ 1 20738
= 20739 20765
= 20701 1
+ 18964 20498
+ 18964 20500
= 20769 1
+ 51 20498
+ 51 20500
= 20772 302
refl 20771
law 20774
subst 20773 20498 20375 20527 20775
= 20769 20531
refl 20768
law 20778
subst 20777 18964 51 18979 20779
subst 20770 20771 20645 20776 20780
spec 18986 20375 18987
subst 20767 20768 20645 20781 20782
refl 20737
law 20784
subst 20766 20698 20645 20783 20785
subst 20740 20741 20710 20764 20786
spec 9131 20645 20554
subst 20708 20737 20710 20787 20788
subst 20708 20710 20652 20735 20789
refl 20705
law 20791
subst 20707 20699 20652 20790 20792
+ 1 20702
= 20703 20794
refl 20700
law 20796
subst 20795 20698 20645 20783 20797
subst 20704 20705 20653 20793 20798
* 20647 1
+ 55 9129
= 20800 20801
spec 9132 302 9133
spec 20802 20645 20803
subst 20650 20700 20653 20799 20804
subst 20650 20653 20187 20697 20805
* 193 1
s 20807
* 20644 20808
* 20647 20177
= 20810 20800
= 20177 1
+ 20375 51
+ 20379 51
= 20814 1
+ 51 20171
+ 1 20816
spec 18331 20171 18333
+ 20171 51
+ 1 20819
+ 410 51
+ 5 20821
= 20822 8
= 20242 20579
spec 15 20171 2429
spec 20824 51 20825
refl 20820
law 20827
subst 20823 20819 20816 20826 20828
spec 20415 51 20416
subst 20815 20820 20817 20829 20830
subst 20815 20817 20645 20818 20831
s 20375
= 1 20814
+ 20375 0
s 20835
+ 20379 0
s 20837
= 20838 193
add0 20375
law 20840
refl 20836
law 20842
subst 20839 20835 20375 20841 20843
addS 20375 0
law 20845
subst 20815 20836 20833 20844 20846
refl 20813
law 20848
subst 20834 20813 20833 20847 20849
= 20177 193
= 20176 1
* 302 1
* 3726 5
= 20854 1
+ 55 20171
+ 233 410
= 20857 20579
refl 20856
law 20859
subst 20858 55 1 10917 20860
spec 9131 1 20554
subst 20855 20856 20375 20861 20862
= 20176 64
refl 20807
law 20865
subst 20864 193 302 19443 20866
subst 20852 20853 20375 20863 20867
refl 20808
law 20869
subst 20851 20807 20375 20868 20870
subst 20812 20833 20813 20850 20871
subst 20812 20813 20645 20832 20872
refl 20809
law 20874
subst 20811 20808 20645 20873 20875
* 1 20177
= 20178 20877
s 193
= 13946 1
+ 302 51
+ 3726 51
= 20882 1
+ 51 19427
+ 51 19399
= 20885 302
refl 20884
law 20887
subst 20886 19427 302 19429 20888
spec 8769 51 19423
subst 20883 20884 20644 20889 20890
s 302
= 1 20882
+ 302 0
s 20894
+ 3726 0
s 20896
= 20897 193
add0 302
law 20899
refl 20895
law 20901
subst 20898 20894 302 20900 20902
addS 302 0
law 20904
subst 20883 20895 20892 20903 20905
refl 20881
law 20907
subst 20893 20881 20892 20906 20908
= 13946 193
refl 20879
law 20911
subst 20910 193 302 19443 20912
subst 20880 20892 20881 20909 20913
subst 20880 20881 20644 20891 20914
* 20879 20808
refl 20916
law 20917
subst 20878 20879 20644 20915 20918
subst 20179 20809 20646 20876 20919
subst 20179 20646 20187 20806 20920
subst 20179 20187 20190 20643 20921
subst 20174 193 5 20175 20922
mp 20167 20168 20923
intro 20924
mp 20164 2429 20925
intro 20926
gen 20927
mp 196 20158 20928
intro 20929
dne 20930
intro 20931
gen 20932
mp 418 20156 20933
intro 20934
spec 6559 1 6560
mp 315 20936 2429
mp 4122 20937 4164
intro 20938
mp 192 4176 20939
intro 20940
gen 20941
mp 409 20935 20942
intro 20943
imp 396 89
all 20945
= 15607 17
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 687 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
* 193 5
spec 386 20957 2429
spec 20956 17 20958
imp 695 89
all 20960
imp 20961 89
spec 20960 1 2429
imp 15614 695
* 452 1
+ 20965 5
= 20966 583
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 13439 20971
imp 20972 89
imp 20973 13448
all 20974
= 389 590
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 257 20980
imp 20981 89
= 590 259
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
imp 257 20987
imp 20988 89
imp 20982 20989
all 20990
all 20991
spec 400 112 2429
spec 20992 17 20993
spec 20975 5 20994
spec 20964 1 20995
mp 396 20996 2429
mp 266 20963 20997
intro 20998
mp 20962 2429 20999
intro 21000
gen 21001
mp 20946 20959 21002
intro 21003
dne 21004
gen 21005
gen 21006
gen 21007
mp 407 20944 21008
intro 21009
mp 395 2429 15753
intro 21011
dne 21012
mp 257 2429 21013
mp 393 2429 2429
intro 21015
intro 21016
mp 395 2429 21017
intro 21018
dne 21019
spec 535 1 2429
= 1 15766
subst 21022 389 127 2429 15774
subst 3091 389 259 15775 21023
mp 260 21021 21024
intro 21025
mp 537 2429 21026
intro 21027
gen 21028
mp 392 21020 21029
intro 21030
dne 21031
mp 263 21014 21032
intro 21033
intro 21034
gen 21035
gen 21036
gen 21037
gen 21038
mp 401 21010 21039
intro 21040
= 375 168
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
imp 373 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 385 21051
all 21052
= 7 168
imp 21054 89
all 21055
imp 21056 89
+ 1413 5
= 21058 0
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 21057 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
ind 385
+ 58 0
= 21070 0
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 306 21075
imp 21076 89
spec 21066 0 2429
mp 306 2429 19368
* 193 0
+ 21080 0
= 21081 0
spec 21072 0 2429
* 6 0
+ 21084 0
= 21085 1
mul0 193
law 21087
add0 21080
law 21089
subst 21086 21080 0 21088 21090
mp 21082 21083 21091
intro 21092
mp 21074 21079 21093
intro 21094
mp 21077 21078 21095
intro 21096
mp 21068 21069 21097
+ 642 5
= 21099 369
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 6058 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
mp 379 2429 2429
intro 21110
intro 21111
mp 381 2429 21112
intro 21113
dne 21114
+ 7888 5
= 21116 632
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
imp 18572 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
= 6 369
imp 21127 89
= 5039 632
imp 21129 89
all 21130
imp 21131 89
+ 642 168
= 21133 369
imp 21134 89
all 21135
imp 21136 89
imp 21137 89
imp 21132 21138
imp 21139 89
spec 21124 6 2429
imp 19398 89
imp 21142 5109
imp 12409 21143
spec 210 6 2429
spec 21144 369 21145
mp 14956 21146 2429
mp 21128 21147 2429
mp 21132 2429 21148
+ 374 6
= 21150 168
spec 21135 1 2429
+ 639 168
= 21153 1
s 375
s 15796
= 21156 193
refl 21155
law 21158
subst 21157 375 17 2429 21159
addS 374 5
law 21161
subst 21154 21155 168 21160 21162
mp 21151 21152 21163
intro 21164
mp 21137 21149 21165
intro 21166
mp 21140 21141 21167
intro 21168
mp 21126 2429 21169
intro 21170
+ 642 0
= 21172 369
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
imp 7753 21177
imp 21178 89
spec 21124 0 2429
spec 306 112 2429
mp 7753 2429 21181
* 369 193
+ 21183 0
= 21184 168
spec 21174 193 2429
+ 16199 0
= 21187 1
+ 374 369
= 16044 1
+ 64 1
+ 64 168
= 21191 21192
= 1 632
= 1 168
refl 6
law 21196
subst 21195 6 369 2429 21197
refl 369
law 21199
subst 21194 369 6 21198 21200
+ 58 6
refl 21202
law 21203
subst 21193 6 369 21201 21204
subst 21190 21150 168 21163 21205
mulS 369 1
law 21207
add0 21183
law 21209
subst 21188 21183 21189 21208 21210
subst 21188 21189 168 21206 21211
mp 21185 21186 21212
intro 21213
mp 21176 21182 21214
intro 21215
mp 21179 21180 21216
intro 21217
mp 21126 2429 21218
intro 21219
mp 21128 21171 21220
intro 21221
dne 21222
mp 21126 2429 21223
intro 21224
gen 21225
mp 378 21115 21226
intro 21227
dne 21228
intro 21229
mp 381 2429 15935
intro 21231
dne 21232
mp 373 21230 21233
mp 21109 2429 21234
intro 21235
gen 21236
mp 384 2429 21237
intro 21238
dne 21239
intro 21240
gen 21241
mp 21053 21098 21242
gen 21243
mp 387 21041 21244
intro 21245
imp 5114 354
imp 315 21247
all 21248
imp 21249 358
imp 21250 89
imp 21251 89
imp 315 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 366 21257
all 21258
imp 4095 354
imp 315 21260
all 21261
imp 21262 200
imp 21263 89
imp 21264 89
imp 315 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
ind 366
= 59 168
imp 21272 89
all 21273
imp 21274 89
imp 4095 21275
imp 315 21276
all 21277
imp 102 89
imp 21278 21279
imp 21280 89
imp 21281 89
imp 306 21282
imp 21283 89
spec 21268 193 2429
= 302 0
imp 21286 89
all 21287
imp 21288 89
spec 181 0 2429
imp 108 315
imp 311 21291
all 21292
spec 125 51 2429
spec 21293 1 21294
spec 21292 0 21295
mp 315 21296 2429
mp 4095 21297 2429
mp 21289 21290 21298
intro 21299
dne 21300
intro 21301
intro 21302
gen 21303
mp 21278 2429 21304
mp 102 21305 15589
intro 21306
mp 21281 21079 21307
intro 21308
mp 21284 21285 21309
intro 21310
mp 21270 21271 21311
= 8 632
imp 21313 89
all 21314
imp 21315 89
imp 21316 354
imp 315 21317
all 21318
imp 706 89
imp 21319 21320
imp 21321 89
imp 21322 89
imp 315 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
* 5 168
= 302 21329
imp 21330 89
all 21331
imp 21332 89
* 17 369
= 59 21334
imp 21335 89
all 21336
imp 21337 89
imp 5114 21338
imp 315 21339
all 21340
= 113 21329
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
imp 21341 21346
imp 21347 89
imp 21348 89
imp 21333 21349
imp 21350 89
spec 21326 20621 2429
= 302 168
imp 21353 89
all 21354
imp 21355 89
spec 322 1 2429
spec 321 6 21357
mp 315 21358 2429
spec 306 5 2429
mp 21356 21359 21360
mp 21333 2429 21361
imp 21195 89
= 70 112
imp 21364 89
all 21365
imp 21366 89
= 70 148
imp 21368 89
all 21369
imp 21370 89
imp 21367 21371
spec 335 1 2429
spec 334 5 21373
spec 21372 168 21374
imp 434 487
imp 315 21376
spec 21377 1 2429
mp 315 21378 2429
spec 337 17 18690
spec 209 168 16287
mp 5114 21381 2429
mp 21363 21382 2429
mp 373 21380 21383
mp 350 21379 21384
mp 354 21375 21385
mp 21338 2429 21386
intro 21387
= 64 21329
spec 21336 5 2429
= 10478 21334
subst 3184 1 168 2429 3327
* 1 369
= 374 21393
spec 66 168 2429
spec 21394 5 21395
subst 21391 168 1 21392 21396
mp 21389 21390 21397
intro 21398
mp 21338 2429 21399
intro 21400
mp 21363 21388 21401
intro 21402
dne 21403
intro 21404
intro 21405
gen 21406
mp 21341 2429 21407
= 8 21329
imp 21409 89
all 21410
imp 21411 89
spec 14751 1 14752
spec 16434 20621 21413
mp 121 21414 2429
spec 345 1 2429
spec 344 6 21416
mp 21356 21417 21360
mp 21412 21415 21418
mp 21345 21408 21419
intro 21420
mp 21348 21362 21421
intro 21422
mp 21351 21352 21423
intro 21424
intro 21425
mp 121 2429 2429
intro 21427
intro 21428
mp 359 2429 21429
intro 21430
dne 21431
mp 121 21426 21432
intro 21433
mp 357 2429 2429
intro 21435
intro 21436
mp 359 2429 21437
intro 21438
dne 21439
mp 357 21434 21440
intro 21441
mp 360 2429 2429
intro 21443
intro 21444
mp 362 2429 21445
intro 21446
dne 21447
mp 360 21442 21448
intro 21449
mp 362 2429 14921
intro 21451
dne 21452
mp 315 21450 21453
intro 21454
mp 363 21455 2429
mp 21328 2429 21456
intro 21457
gen 21458
mp 365 2429 21459
intro 21460
dne 21461
intro 21462
gen 21463
mp 21259 21312 21464
gen 21465
mp 368 21246 21466
intro 21467
+ 16944 1
= 21469 69
imp 21470 89
all 21471
imp 21472 89
= 25 16944
imp 21474 89
all 21475
imp 21476 89
= 113 17715
imp 21478 89
all 21479
imp 21480 89
+ 17715 1
= 21482 5
imp 21483 89
all 21484
imp 21485 89
imp 21486 121
imp 21481 21487
spec 16435 6504 16436
spec 21488 59 21489
= 5 6504
spec 16290 6504 16291
= 1 16944
refl 6504
law 21494
subst 21493 6504 5 16962 21495
mp 21491 21492 21496
mp 21477 21490 21497
= 21482 148
imp 21499 89
all 21500
imp 21501 89
imp 315 21502
imp 5821 21503
= 147 17726
imp 21505 89
all 21506
imp 21507 89
imp 108 21508
imp 5877 21509
all 21510
= 2357 112
imp 21512 89
all 21513
imp 21514 89
+ 6650 1
= 21516 148
imp 21517 89
all 21518
imp 21519 89
imp 108 21520
imp 21515 21521
all 21522
all 21523
spec 157 5 2429
spec 21524 5 21525
spec 21511 51 21526
spec 21504 1 21527
mp 6236 21528 14950
mp 315 21529 2429
mp 21473 21498 21530
intro 21531
gen 21532
gen 21533
mp 346 21468 21534
intro 21535
+ 19401 1
= 21537 19399
imp 21538 89
all 21539
imp 21540 89
= 9204 18
imp 21542 89
all 21543
imp 21544 89
imp 21545 3681
all 21546
spec 166 5 2429
spec 21547 1 21548
spec 164 51 21549
= 169 19399
imp 21551 89
all 21552
imp 21553 89
= 21537 168
imp 21555 89
all 21556
imp 21557 89
+ 17859 1
= 21559 369
imp 21560 89
all 21561
imp 21562 89
= 21559 5
imp 21564 89
all 21565
imp 21566 89
imp 12409 21567
imp 21563 21568
+ 17099 1
= 21570 17
imp 21571 89
all 21572
imp 21573 89
= 21570 5
imp 21575 89
all 21576
imp 21577 89
imp 108 21578
imp 21574 21579
all 21580
spec 125 19399 2429
spec 21581 6 21582
spec 21569 19427 21583
= 19399 6
imp 19403 21567
spec 110 19399 2429
spec 21586 6 21587
subst 21195 6 3726 19416 21197
subst 19403 3726 6 21589 19400
mp 21585 21588 21590
mp 21558 21584 21591
= 7 19399
imp 21593 89
all 21594
imp 21595 89
= 736 168
imp 21597 89
all 21598
imp 21599 89
imp 186 12409
imp 21600 21601
spec 12414 193 12415
spec 21602 19427 21603
mp 173 21604 2429
= 193 19427
imp 19426 186
spec 110 193 2429
spec 21607 19427 21608
subst 19430 19427 302 19429 19441
subst 19426 302 19427 21610 19443
mp 21606 21609 21611
mp 21596 21605 21612
mp 21554 21592 21613
mp 21541 21550 21614
intro 21615
gen 21616
gen 21617
mp 339 21536 21618
intro 21619
= 3182 419
imp 21621 89
all 21622
imp 21623 89
* 112 64
= 21625 69
spec 21622 64 2429
* 127 6645
= 21628 1
* 324 5
* 17726 17
= 21631 10478
refl 21630
law 21633
subst 21632 324 17 2429 21634
= 1 21631
spec 10200 1 10201
spec 17761 5 21637
subst 21636 21630 21625 21638 21634
subst 21629 21630 69 21635 21639
mp 21626 21627 21640
intro 21641
mp 21624 2429 21642
intro 21643
gen 21644
mp 327 2429 21645
intro 21646
dne 21647
intro 21648
gen 21649
gen 21650
gen 21651
mp 336 21620 21652
intro 21653
+ 18964 1
= 21655 69
imp 21656 89
all 21657
imp 21658 89
= 302 18964
imp 21660 89
all 21661
imp 21662 89
= 21655 5
imp 21664 89
all 21665
imp 21666 89
imp 21667 315
imp 21663 21668
spec 21293 18964 21294
spec 21669 59 21670
= 51 18964
= 51 1
imp 21673 315
spec 110 51 2429
spec 21674 18964 21675
= 1 18964
refl 18964
law 21678
subst 21677 18964 51 18979 21679
mp 21672 21676 21680
mp 21663 21671 21681
= 21655 148
imp 21683 89
all 21684
imp 21685 89
imp 315 21686
imp 564 21687
= 16492 17726
imp 21689 89
all 21690
imp 21691 89
imp 108 21692
imp 430 21693
all 21694
spec 16507 5 16508
spec 21695 51 21696
spec 21688 1 21697
mp 311 21698 2429
mp 315 21699 2429
mp 21659 21682 21700
intro 21701
intro 21702
gen 21703
gen 21704
mp 323 21654 21705
intro 21706
imp 97 306
spec 175 0 2429
spec 21708 1 21709
mp 97 21710 4128
gen 21711
mp 307 21707 21712
intro 21713
= 51 240
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 238 21719
imp 21720 89
= 51 259
imp 21722 89
all 21723
imp 21724 89
imp 21725 89
imp 257 21726
imp 21727 89
= 51 278
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
imp 276 21733
imp 21734 89
imp 21728 21735
imp 251 21736
all 21737
all 21738
imp 21721 89
imp 21739 21740
imp 21741 89
imp 21742 89
imp 21721 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
spec 299 51 2429
s 18964
= 232 21750
imp 21751 89
all 21752
imp 21753 89
* 1 21750
+ 21755 51
= 51 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21754 21761
imp 21762 89
* 168 51
s 21764
= 7 21765
imp 21766 89
all 21767
imp 21768 89
* 1 21765
+ 21770 5
= 51 21771
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21769 21776
imp 21777 89
* 270 51
s 21779
= 269 21780
imp 21781 89
all 21782
imp 21783 89
* 1 21780
+ 21785 267
= 51 21786
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
imp 21784 21791
imp 21792 89
imp 21778 21793
imp 251 21794
all 21795
all 21796
imp 21763 89
imp 21797 21798
imp 21799 89
imp 21800 89
imp 21763 21801
imp 21802 89
spec 21746 51 2429
+ 231 0
= 21805 21750
spec 21752 0 2429
= 21805 1
+ 51 51
= 1 21750
= 21750 1
= 1 21809
= 21809 1
+ 51 0
s 21814
= 21815 193
refl 21815
law 21817
subst 21816 21814 51 6066 21818
addS 51 0
law 21820
subst 21813 21815 231 21819 21821
refl 21809
law 21823
subst 21812 21809 231 21822 21824
= 21750 193
refl 21750
law 21827
subst 21826 18964 51 18979 21828
subst 21811 231 21809 21825 21829
subst 21810 21750 21809 21830 21828
+ 21809 0
add0 21809
law 21833
= 21805 13290
refl 21805
law 21836
subst 21835 231 21809 21825 21837
subst 21808 21832 21809 21834 21838
subst 21808 21809 21750 21831 21839
mp 21806 21807 21840
intro 21841
mp 21754 2429 21842
* 0 21750
+ 21844 51
= 51 21845
spec 21758 0 2429
= 1 21845
= 21845 1
+ 0 51
spec 3 51 2429
= 21845 19427
= 21844 1
* 0 21809
spec 49 21809 2429
= 21844 48
refl 21844
law 21857
subst 21856 21750 21809 21830 21858
subst 21853 21854 0 21855 21859
refl 21845
law 21861
subst 21852 21844 0 21860 21862
subst 21849 21850 51 21851 21863
subst 21848 21845 51 21864 21862
mp 21846 21847 21865
intro 21866
mp 21760 21843 21867
intro 21868
mp 21763 2429 21869
mp 21797 2429 14999
mp 21763 21871 21869
intro 21872
mp 21800 21870 21873
intro 21874
mp 21803 21804 21875
intro 21876
mp 21748 21749 21877
intro 21878
mp 301 21714 21879
intro 21880
imp 117 89
= 221 220
* 112 193
= 220 21884
imp 21885 5154
imp 1780 21886
= 21884 221
imp 21888 3805
imp 3681 21889
all 21890
spec 226 5 2429
spec 21891 17 21892
spec 21887 1 21893
imp 21320 434
spec 206 17 2429
spec 21895 5 21896
mp 21882 21897 2429
mp 446 21894 21898
* 112 6
= 1 21900
refl 220
law 21902
subst 21901 220 221 2429 21903
mp 21883 21899 21904
subst 3094 5 17 21905 3180
mp 37 2429 21906
intro 21907
= 21884 220
imp 21909 2512
imp 132 21910
* 127 193
= 21912 221
= 127 5
imp 21913 21914
imp 3394 21915
all 21916
spec 226 17 2429
spec 21917 5 21918
spec 21911 1 21919
mp 117 21920 2429
mp 222 21921 2429
mp 37 2429 21922
intro 21923
mp 21882 21908 21924
intro 21925
dne 21926
intro 21927
gen 21928
gen 21929
gen 21930
mp 230 21881 21931
intro 21932
= 20621 0
= 127 128
= 1 6331
refl 6274
law 21937
subst 21936 6274 112 17866 21938
subst 21935 0 1 4164 21939
subst 2513 113 17 2429 21940
intro 21941
= 21191 0
= 10467 0
imp 21944 191
spec 218 64 2429
spec 21945 1 21946
+ 6645 5
= 21948 1
= 1 21329
mulS 1 5
law 21951
refl 20621
law 21953
subst 21950 20621 21191 21952 21954
subst 21949 20621 0 2429 21955
mp 21943 21947 21956
mp 191 21942 21957
intro 21958
+ 21900 20621
+ 21900 0
= 21960 21961
+ 1 21329
= 21963 13290
= 21329 0
imp 21964 21965
+ 1 21334
= 21967 13
= 21334 5
imp 21968 21969
all 21970
spec 46 20621 2429
spec 21971 0 21972
spec 21966 21900 21973
* 127 168
+ 21975 21329
= 21976 1
* 113 6
* 9203 168
= 21979 1
* 17 6
* 112 168
= 21982 1
+ 21975 0
= 1 21984
add0 21900
law 21986
refl 21961
law 21988
subst 21985 21961 21900 21987 21989
= 1 21975
refl 21900
law 21992
subst 21991 21900 21981 2429 21993
subst 21983 21900 21961 21990 21994
* 1 168
= 21979 21996
refl 21978
law 21998
subst 21997 113 17 2429 21999
subst 21980 21981 21961 21995 22000
+ 9702 112
+ 64 22002
+ 1 22003
= 1 21979
* 3803 3726
+ 5 127
* 22007 19383
= 22008 1
+ 1 64
+ 22010 22002
+ 19655 1
+ 5 10467
= 22012 22013
spec 22 64 16891
spec 22014 22002 22015
* 1 3726
* 112 3726
+ 22017 22018
* 5 19383
* 127 19383
+ 22020 22021
= 22022 1
+ 22010 22018
+ 19655 22021
= 22025 22012
= 22021 1
+ 112 9702
spec 17317 9702 17318
+ 17715 148
* 127 51
+ 22031 146
= 22032 1
+ 112 148
+ 127 146
= 22035 128
refl 22034
law 22037
subst 22036 148 9702 18236 22038
= 22032 19965
spec 53 112 2429
refl 22030
law 22042
subst 22040 17715 112 22041 22043
subst 22033 22034 22028 22039 22044
* 127 302
+ 22031 3182
= 22046 22047
spec 19733 51 19734
spec 22048 5 22049
subst 22027 22030 22028 22045 22050
subst 22027 22028 22002 22029 22051
refl 22024
law 22053
subst 22026 22018 22002 22052 22054
+ 1 22021
= 22022 22056
= 22020 1
+ 52 64
+ 6504 6645
+ 1 6645
= 22060 22061
refl 22059
law 22063
subst 22062 52 1 6507 22064
spec 17004 5 17005
subst 22058 22059 22010 22065 22066
refl 22019
law 22068
subst 22057 22017 22010 22067 22069
subst 22023 22024 22011 22055 22070
* 22007 1
+ 59 3182
= 22072 22073
spec 79 112 17015
spec 22074 3726 22075
subst 22009 22019 22011 22071 22076
subst 22009 22011 22004 22016 22077
* 3803 6
* 22007 168
= 22080 22072
refl 22079
law 22082
subst 22081 6 3726 19416 22083
spec 17317 1 17318
subst 21997 113 3803 22085 21999
subst 21980 22079 22006 22084 22086
subst 21980 22006 22004 22078 22087
subst 22005 21978 22004 22088 21999
+ 22002 22010
+ 9748 127
+ 22091 19655
= 22092 1
+ 64 112
+ 1 22094
+ 9702 22095
+ 6645 127
+ 5 22097
+ 9748 22098
= 22099 1
+ 9702 22094
+ 1 22101
+ 9748 22097
+ 5 22103
= 22104 8
+ 9748 10467
+ 6645 18842
= 22106 22107
spec 19857 64 19858
spec 22108 112 22109
refl 22102
law 22111
subst 22105 22101 22003 22110 22112
spec 19857 1 19858
spec 18844 22094 22114
subst 22100 22102 22004 22113 22115
+ 112 22010
+ 9702 22117
+ 127 19655
+ 9748 22119
= 22120 18842
= 22119 1
+ 112 64
+ 1 22123
+ 127 6645
+ 5 22125
= 22126 8
spec 17317 64 17318
refl 22124
law 22129
subst 22127 22123 22094 22128 22130
spec 17338 64 17339
subst 22122 22124 22095 22131 22132
refl 22118
law 22134
subst 22121 22117 22095 22133 22135
+ 22091 1
+ 9748 128
= 22137 22138
+ 9704 5
+ 22140 1
= 22141 19853
all 22142
spec 23 9702 2429
spec 22143 112 22144
spec 22139 22010 22145
subst 22093 22118 22096 22136 22146
subst 22093 22096 22004 22116 22147
+ 22002 20621
+ 22091 21329
= 22150 22137
= 21329 1
= 21329 59
subst 22153 6 3726 19416 21954
subst 22152 22017 22010 22067 22154
refl 22149
law 22156
subst 22151 20621 22010 22155 22157
= 21976 21963
= 21975 1
= 21975 3182
subst 22161 6 3726 19416 21993
subst 22160 22018 22002 22052 22162
refl 21960
law 22164
subst 22159 21900 22002 22163 22165
subst 21977 22149 22090 22158 22166
subst 21977 22090 22004 22148 22167
subst 21977 22004 21978 22089 22168
subst 21977 21978 21961 22001 22169
mp 21962 21974 22170
mp 21934 21959 22171
mp 2512 2429 22172
intro 22173
gen 22174
mp 116 2429 22175
intro 22176
dne 22177
intro 22178
intro 22179
gen 22180
gen 22181
gen 22182
mp 227 21933 22183
intro 22184
+ 5 193
= 22186 0
= 193 0
imp 22187 22188
imp 217 22189
all 22190
= 13290 0
imp 22192 900
ind 217
mp 22193 22194 13244
= 9 0
nz 8
law 22197
s 18
= 22199 1
+ 17 6
= 1 22201
addS 5 1
law 22203
refl 22186
law 22205
subst 22202 22186 9 22204 22206
subst 22200 22186 0 2429 22207
mp 22196 22198 22208
intro 22209
dne 22210
intro 22211
intro 22212
gen 22213
mp 22191 22195 22214
gen 22215
mp 219 22185 22216
intro 22217
spec 13927 1 13928
mp 108 22219 2429
mp 187 22220 2429
mp 186 13250 22221
mp 204 22222 2429
mp 6231 13246 22223
intro 22224
dne 22225
intro 22226
intro 22227
gen 22228
gen 22229
mp 215 22218 22230
intro 22231
spec 1773 1 2429
= 5251 1
= 1 133
refl 135
law 22236
subst 22235 135 17 2429 22237
subst 2514 17 135 22238 3018
= 5251 128
+ 51 3803
+ 112 193
+ 127 6
= 1 22243
= 22243 1
+ 112 302
+ 127 3726
= 22247 1
+ 51 113
+ 51 9203
= 22250 302
refl 22249
law 22252
subst 22251 113 3803 22085 22253
+ 127 302
+ 51 128
= 22255 22256
spec 17329 51 17330
spec 22257 1 22258
subst 22248 22249 22241 22254 22259
= 22243 128
refl 22242
law 22262
subst 22261 193 302 19443 22263
subst 22245 22246 22241 22260 22264
subst 22244 22242 22241 22265 22263
+ 17670 1
+ 17077 5
= 22268 1
+ 17077 1
= 22270 22256
spec 8770 112 8771
spec 22271 1 22272
subst 22269 22249 22241 22254 22273
= 5251 13
refl 736
law 22276
subst 22275 369 17670 17876 22277
subst 22234 22267 22241 22274 22278
subst 22234 22241 22242 22266 22279
subst 22240 193 5 20175 22280
subst 22234 135 17 22239 22281
mp 1738 22233 22282
intro 22283
mp 1775 2429 22284
intro 22285
gen 22286
mp 196 4177 22287
intro 22288
dne 22289
mp 1741 2429 22290
intro 22291
= 112 113
= 1 6274
refl 6266
law 22295
subst 22294 6266 17 19803 22296
subst 22293 0 1 4164 22297
subst 3445 25 5 2429 22298
mp 37 2429 22299
intro 22300
dne 22301
mp 1741 2429 22302
intro 22303
mp 192 22292 22304
intro 22305
dne 22306
mp 1741 2429 22307
intro 22308
gen 22309
mp 107 2429 22310
intro 22311
dne 22312
intro 22313
intro 22314
gen 22315
gen 22316
mp 211 22232 22317
intro 22318
imp 1324 5048
all 22320
imp 206 22321
all 22322
imp 97 89
imp 22324 4095
all 22325
ind 206
mp 97 2429 4128
intro 22328
dne 22329
intro 22330
gen 22331
mp 22326 22327 22332
spec 175 1 2429
spec 174 17 22334
spec 21895 1 2429
= 633 6
imp 22337 89
all 22338
imp 22339 89
imp 706 22340
spec 175 17 2429
spec 22341 1 22342
mp 121 22343 2429
subst 5160 193 5 20175 22344
mp 1741 2429 22345
intro 22346
mp 358 22336 22347
mp 350 22335 22348
subst 21316 193 5 20175 22349
mp 3983 2429 22350
intro 22351
gen 22352
mp 196 4177 22353
intro 22354
dne 22355
mp 5048 2429 22356
intro 22357
spec 97 6 2429
subst 5114 0 1 4164 22359
mp 5048 2429 22360
intro 22361
mp 192 22358 22362
intro 22363
dne 22364
intro 22365
gen 22366
intro 22367
gen 22368
mp 22323 22333 22369
mp 207 22319 22370
intro 22371
imp 22188 89
= 6 193
imp 22374 89
all 22375
imp 22376 89
imp 22373 22377
imp 198 22378
all 22379
imp 900 89
= 0 193
imp 22382 89
all 22383
imp 22384 89
imp 22381 22385
ind 198
mp 900 2429 4131
intro 22388
dne 22389
intro 22390
mp 22386 22387 22391
= 193 193
spec 22375 1 2429
refl 193
law 22395
mp 22393 22394 22396
intro 22397
intro 22398
intro 22399
gen 22400
mp 22380 22392 22401
mp 199 22372 22402
intro 22403
spec 110 1 2429
spec 109 5 22405
subst 3094 5 1 2429 3180
mp 3184 22406 22407
mp 204 13251 22408
mp 6231 13246 22409
intro 22410
intro 22411
gen 22412
gen 22413
mp 190 22404 22414
intro 22415
nz 1
law 22417
= 22186 6264
+ 1 6
= 22420 13290
= 6 0
imp 22421 22422
+ 1 168
= 22424 13
= 168 5
imp 22425 22426
all 22427
spec 46 193 2429
spec 22428 0 22429
spec 22423 5 22430
= 22201 1
= 1 6266
refl 6264
law 22434
subst 22433 6264 5 6499 22435
subst 19382 5 6264 22436 2429
+ 17 3726
= 22438 1
+ 17 302
= 22440 19392
spec 17172 51 17173
spec 22441 1 22442
subst 22439 8768 19379 19390 22443
= 22201 25
subst 22445 193 302 19443 22206
subst 22432 18330 19379 22444 22446
subst 22432 19379 7 19421 22447
subst 22432 7 6264 22437 22448
mp 22419 22431 22449
mp 22188 22418 22450
mp 89 2429 22451
intro 22452
gen 22453
mp 179 2429 22454
intro 22455
dne 22456
intro 22457
gen 22458
mp 182 22416 22459
intro 22460
spec 21598 1 2429
+ 369 5
= 22463 193
subst 3812 25 5 2429 3830
subst 3094 5 25 22465 3180
= 22463 1
+ 51 42
s 25
s 135
= 1 22470
= 22470 1
+ 42 51
+ 5 112
+ 22474 51
= 22475 1
+ 1 19383
spec 18331 17 18333
+ 1 19401
+ 5 17859
= 22480 8
refl 22479
law 22482
subst 22481 19401 19383 19798 22483
+ 22474 1
= 22485 17170
spec 22 17 16891
spec 22486 51 22487
subst 22476 22479 22477 22484 22488
subst 22476 22477 22468 22478 22489
s 42
= 1 22475
+ 42 0
s 22493
+ 22474 0
s 22495
= 22496 193
add0 42
law 22498
refl 22494
law 22500
subst 22497 22493 42 22499 22501
addS 42 0
law 22503
subst 22476 22494 22491 22502 22504
refl 22473
law 22506
subst 22492 22473 22491 22505 22507
= 22470 193
spec 14758 1 14759
refl 22469
law 22511
subst 22509 25 42 22510 22512
subst 22472 22491 22473 22508 22513
subst 22472 22473 22468 22490 22514
subst 22471 22469 22468 22515 22512
+ 17670 5
= 22517 1
+ 51 135
= 22519 302
refl 19392
law 22521
subst 22520 25 42 22510 22522
= 22267 22249
spec 8770 17 8771
spec 22524 1 22525
subst 22518 19392 22468 22523 22526
= 22463 13
refl 169
law 22529
subst 22528 168 19383 19813 22530
subst 22467 19391 22468 22527 22531
subst 22467 22468 22469 22516 22532
subst 22464 25 5 22466 22533
mp 170 22462 22534
intro 22535
mp 21600 2429 22536
intro 22537
gen 22538
mp 107 2429 22539
intro 22540
dne 22541
intro 22542
gen 22543
gen 22544
mp 176 22461 22545
intro 22546
spec 130 1 2429
+ 113 5
= 22549 18
= 9204 113
= 9203 112
imp 22551 22552
= 14466 8
= 14465 5
imp 22554 22555
all 22556
spec 40 113 2429
spec 22557 17 22558
spec 22553 5 22559
+ 9203 17
= 22561 1
+ 1 22474
+ 133 5
= 1 22564
= 22564 1
+ 17 127
+ 22567 5
= 22568 1
+ 5 3803
spec 32 112 17188
+ 17 9203
= 22572 25
refl 17170
law 22574
subst 22573 113 3803 22085 22575
+ 22567 1
+ 17 128
= 22577 22578
spec 16850 112 16851
spec 22579 1 22580
subst 22569 17170 22570 22576 22581
subst 22569 22570 22563 22571 22582
= 22564 13
spec 17317 5 17318
refl 159
law 22586
subst 22584 135 22474 22585 22587
subst 22566 22485 22563 22583 22588
subst 22565 159 22563 22589 22587
+ 3803 5
+ 22007 17
= 22592 1
+ 1 135
+ 5 133
= 22595 8
refl 22594
law 22597
subst 22596 135 22474 22585 22598
+ 22007 1
= 22600 17337
spec 22 112 16891
spec 22601 5 22602
subst 22593 22594 22563 22599 22603
= 22561 42
refl 22549
law 22606
subst 22605 113 3803 22085 22607
subst 22562 22591 22563 22604 22608
subst 22562 22563 159 22590 22609
subst 22562 159 18 2429 22610
mp 22550 22560 22611
mp 114 22548 22612
intro 22613
mp 132 2429 22614
intro 22615
gen 22616
mp 162 2429 22617
intro 22618
dne 22619
intro 22620
gen 22621
gen 22622
gen 22623
mp 167 22547 22624
intro 22625
+ 10204 1
= 22627 146
imp 22628 89
all 22629
imp 22630 89
+ 10206 1
= 22632 10204
imp 22633 89
all 22634
imp 22635 89
+ 9702 3182
+ 10204 22637
= 22638 146
spec 22634 22637 2429
+ 9748 64
+ 10206 22641
= 22642 6679
= 1 16748
refl 546
law 22645
subst 22644 546 127 2429 22646
subst 11738 127 546 22647 11875
* 16748 5
+ 9748 22649
+ 10206 22650
* 16748 1
= 22651 22652
= 1 9203
refl 113
law 22655
subst 22654 113 17 2429 22656
subst 2514 17 113 22657 3018
= 22651 1
+ 9702 9704
+ 10243 22660
+ 64 22661
* 546 113
* 16748 9203
= 1 22664
= 22664 1
+ 5 435
* 22667 3803
+ 17 583
* 22669 22007
= 22670 1
+ 64 9702
+ 10243 9704
+ 22672 22673
+ 6645 9748
+ 7578 9721
+ 22675 22676
= 22677 1
+ 9702 22673
+ 64 22679
+ 9748 22676
+ 6645 22681
= 22682 10467
+ 9748 16822
+ 7578 18842
= 22684 22685
spec 19857 10243 19858
spec 22686 9704 22687
refl 22680
law 22689
subst 22683 22679 22661 22688 22690
+ 22675 1
= 22692 22107
spec 11380 9702 11381
spec 22693 22673 22694
subst 22678 22680 22662 22691 22695
* 5 3803
* 435 3803
+ 22697 22698
* 17 22007
* 583 22007
+ 22700 22701
= 22702 1
+ 22672 22698
+ 22675 22701
= 22705 22692
= 22701 1
+ 10251 10204
+ 7586 10206
= 22709 1
+ 10243 10204
+ 7578 10206
= 22712 16822
refl 22711
law 22714
subst 22713 10204 9704 10209 22715
+ 1 10206
= 22709 22717
refl 22708
law 22719
subst 22718 10251 10243 10256 22720
subst 22710 22711 22673 22716 22721
* 583 8
+ 7586 6629
= 22723 22724
spec 10331 1 10332
spec 22725 112 22726
subst 22707 22708 22673 22722 22727
refl 22704
law 22729
subst 22706 22698 22673 22728 22730
+ 1 22701
= 22702 22732
= 22700 1
+ 59 9702
+ 69 9748
= 22736 19677
refl 22735
law 22738
subst 22737 59 64 10481 22739
spec 72 112 10901
subst 22734 22735 22672 22740 22741
refl 22699
law 22743
subst 22733 22697 22672 22742 22744
subst 22703 22704 22674 22731 22745
* 22669 1
+ 70 6629
= 22747 22748
spec 10515 435 10516
spec 22749 3803 22750
subst 22671 22699 22674 22746 22751
subst 22671 22674 22662 22696 22752
* 22667 113
* 22669 9203
= 22755 22747
refl 22754
law 22757
subst 22756 113 3803 22085 22758
* 1 9203
= 22664 22760
spec 8871 5 8872
refl 22663
law 22763
subst 22761 546 22667 22762 22764
subst 22666 22754 22668 22759 22765
subst 22666 22668 22662 22753 22766
subst 22665 22663 22662 22767 22764
+ 10243 9702
+ 64 22769
+ 9704 22770
+ 7578 9748
+ 6645 22772
+ 9721 22773
= 22774 1
+ 9704 22769
+ 64 22776
+ 9721 22772
+ 6645 22778
= 22779 10467
= 22778 1
+ 9704 9702
+ 10243 22782
+ 9721 9748
+ 7578 22784
= 22785 16822
+ 9721 1
+ 1 9721
= 22787 22788
spec 15 9704 2429
spec 22789 9702 22790
refl 22783
law 22792
subst 22786 22782 22660 22791 22793
+ 9721 16822
+ 7578 22787
= 22795 22796
+ 9742 8
+ 9742 1
+ 5 22799
= 22798 22800
all 22801
spec 34 9704 2429
spec 22802 10243 22803
spec 22797 9702 22804
subst 22781 22783 22661 22794 22805
refl 22777
law 22807
subst 22780 22776 22661 22806 22808
+ 9721 10467
+ 6645 22787
= 22810 22811
spec 22802 64 22803
spec 22812 22769 22813
subst 22775 22777 22662 22809 22814
* 546 1
+ 9702 22816
+ 9704 22817
+ 9721 22650
= 22819 22787
= 22650 1
+ 64 10243
+ 9702 22822
+ 6645 7578
+ 9748 22824
= 22825 1
+ 9702 10243
+ 64 22827
+ 9748 7578
+ 6645 22829
= 22830 10467
spec 19678 10243 19679
refl 22828
law 22833
subst 22831 22827 22769 22832 22834
spec 22108 10243 22109
subst 22826 22828 22770 22835 22836
= 22650 18842
= 22649 1
* 22667 1
* 22669 5
= 22841 1
+ 59 10251
+ 69 7586
= 22844 1
+ 64 10251
+ 6645 7586
= 22847 10467
refl 22846
law 22849
subst 22848 10251 10243 10256 22850
= 22844 10915
refl 22843
law 22853
subst 22852 59 64 10481 22854
subst 22845 22846 22822 22851 22855
spec 22749 1 22750
subst 22842 22843 22822 22856 22857
= 22649 64
refl 22816
law 22860
subst 22859 546 22667 22762 22861
subst 22839 22840 22822 22858 22862
refl 22817
law 22864
subst 22838 22816 22822 22863 22865
subst 22821 22823 22770 22837 22866
refl 22818
law 22868
subst 22820 22817 22770 22867 22869
+ 1 22650
= 22651 22871
+ 10204 22817
refl 22873
law 22874
subst 22872 10204 9704 10209 22875
subst 22659 22818 22771 22870 22876
subst 22659 22771 22662 22815 22877
subst 22659 22662 22663 22768 22878
subst 22653 113 17 22658 22879
subst 22643 546 127 22648 22880
mp 22639 22640 22881
intro 22882
mp 22636 2429 22883
intro 22884
gen 22885
mp 116 2429 22886
intro 22887
dne 22888
mp 22631 2429 22889
intro 22890
gen 22891
mp 131 2429 22892
intro 22893
dne 22894
intro 22895
intro 22896
gen 22897
gen 22898
gen 22899
gen 22900
mp 158 22626 22901
intro 22902
+ 1043 1
= 22904 133
imp 22905 89
all 22906
imp 22907 89
+ 4654 1
= 22909 1043
imp 22910 89
all 22911
imp 22912 89
+ 1043 8
= 22914 133
spec 22911 8 2429
+ 4654 18
= 22917 3803
+ 16748 1
= 22917 22919
= 22917 1
+ 112 435
+ 5 22922
+ 1 22923
+ 546 113
+ 16748 9203
= 1 22926
= 22926 1
+ 22667 3803
+ 22669 22007
= 22930 1
+ 1 22922
+ 5 22932
spec 32 22922 17188
+ 435 3803
+ 5 22935
+ 583 22007
+ 17 22937
= 22938 25
= 22937 1
+ 1 1043
+ 5 4654
= 22942 8
spec 8871 112 8872
refl 22941
law 22945
subst 22943 1043 22922 22944 22946
+ 583 8
+ 5 1114
= 22948 22949
spec 8733 1 8734
spec 22950 112 22951
subst 22940 22941 22932 22947 22952
refl 22936
law 22954
subst 22939 22935 22932 22953 22955
+ 22669 1
+ 17 1114
= 22957 22958
spec 16850 435 16851
spec 22959 3803 22960
subst 22931 22936 22933 22956 22961
subst 22931 22933 22924 22934 22962
+ 22667 113
+ 22669 9203
= 22965 22957
refl 22964
law 22967
subst 22966 113 3803 22085 22968
+ 1 9203
= 22926 22970
refl 22925
law 22972
subst 22971 546 22667 22762 22973
subst 22928 22964 22929 22969 22974
subst 22928 22929 22924 22963 22975
subst 22927 22925 22924 22976 22973
+ 22922 13
+ 127 583
+ 22979 16900
= 22980 1
+ 1 22667
+ 112 22982
+ 5 22669
+ 127 22984
= 22985 1
+ 112 22667
+ 1 22987
+ 127 22669
+ 5 22989
= 22990 8
+ 127 25
= 22992 22578
spec 17329 5 17330
spec 22993 435 22994
refl 22988
law 22996
subst 22991 22987 22923 22995 22997
spec 17338 22667 17339
subst 22986 22988 22924 22998 22999
+ 435 13
+ 112 23001
+ 583 16900
+ 127 23003
= 23004 128
= 23003 1
+ 1 546
+ 5 16748
= 23008 8
refl 23007
law 23010
subst 23009 546 22667 22762 23011
spec 22950 5 22951
subst 23006 23007 22982 23012 23013
refl 23002
law 23015
subst 23005 23001 22982 23014 23016
+ 22979 1
+ 127 1114
= 23018 23019
+ 546 1
= 23021 17326
all 23022
spec 23 112 2429
spec 23023 435 23024
spec 23020 13 23025
subst 22981 23002 22983 23017 23026
subst 22981 22983 22924 23000 23027
+ 22922 8
+ 22979 18
= 23030 23018
refl 23029
law 23032
subst 23031 8 13 17130 23033
+ 1 18
= 22917 23035
refl 22914
law 23037
subst 23036 1043 22922 22944 23038
subst 22921 23029 22978 23034 23039
subst 22921 22978 22924 23028 23040
subst 22921 22924 22925 22977 23041
subst 22920 113 17 22658 23042
subst 22918 546 127 22648 23043
mp 22915 22916 23044
intro 23045
mp 22913 2429 23046
intro 23047
gen 23048
mp 116 2429 23049
intro 23050
dne 23051
mp 22908 2429 23052
intro 23053
gen 23054
mp 131 2429 23055
intro 23056
dne 23057
intro 23058
intro 23059
gen 23060
gen 23061
gen 23062
gen 23063
mp 145 22903 23064
intro 23065
= 9205 17
spec 21513 8 2429
+ 435 18
= 23069 1
= 23069 13
= 1 14465
subst 23072 9203 112 2429 14586
subst 4547 112 9203 23073 4549
+ 1 22007
+ 14465 5
= 1 23076
= 23076 1
+ 14755 5
= 23079 1
+ 5 11852
spec 32 127 17188
+ 17 546
= 23083 25
spec 11360 1 11361
refl 17337
law 23086
subst 23084 128 11852 23085 23087
+ 14755 1
+ 17 2357
= 23089 23090
spec 16850 127 16851
spec 23091 1 23092
subst 23080 17337 23081 23088 23093
subst 23080 23081 23075 23082 23094
= 23076 13
spec 11360 5 11361
refl 9204
law 23098
subst 23096 9203 22007 23097 23099
subst 23078 22600 23075 23095 23100
subst 23077 9204 23075 23101 23099
+ 127 13
+ 435 16900
= 23104 1
+ 5 14465
= 23106 8
refl 22970
law 23108
subst 23107 9203 22007 23097 23109
all 22950
spec 34 127 2429
spec 23111 1 23112
spec 17328 5 23113
subst 23105 22970 23075 23110 23114
= 23069 2357
refl 9205
law 23117
subst 23116 8 13 17130 23118
subst 23070 23103 23075 23115 23119
subst 23070 23075 9204 23102 23120
subst 23071 9203 112 23074 23121
subst 23070 113 17 22658 23122
mp 23067 23068 23123
intro 23124
mp 21515 2429 23125
intro 23126
gen 23127
mp 116 2429 23128
intro 23129
dne 23130
mp 3681 2429 23131
intro 23132
gen 23133
mp 116 2429 23134
intro 23135
dne 23136
intro 23137
intro 23138
gen 23139
gen 23140
gen 23141
mp 126 23066 23142
intro 23143
spec 106 0 2429
= 6266 1
subst 23146 5 1 2429 6499
mp 13298 23145 23147
intro 23148
intro 23149
gen 23150
gen 23151
mp 111 23144 23152
intro 23153
= 19427 193
spec 100 51 2429
= 1 6
subst 23157 193 302 19443 22396
subst 19431 302 193 23158 19429
mp 23155 23156 23159
intro 23160
gen 23161
mp 103 23154 23162
intro 23163
spec 95 1 2429
spec 3 1 2429
mp 3 23165 23166
intro 23167
gen 23168
mp 98 23164 23169
intro 23170
= 13290 1
spec 90 0 2429
mp 23172 23173 13304
intro 23174
gen 23175
mp 93 23171 23176
intro 23177
* 69 193
* 17 221
= 23179 23180
imp 84 23181
all 23182
* 1 0
* 5 23184
= 1010 23185
ind 84
* 69 0
= 23188 1
* 5 0
* 17 0
= 23191 70
= 1 23190
mul0 1
law 23194
refl 23184
law 23196
subst 23193 23184 0 23195 23197
refl 23190
law 23199
subst 23192 0 23184 23198 23200
= 1 23191
mul0 5
law 23203
subst 23202 23190 0 23204 23200
subst 4122 23190 23185 23201 23205
mul0 59
law 23207
subst 23189 0 23185 23206 23208
mp 23186 23187 23209
* 419 6
= 23211 1
+ 82 69
* 419 5
+ 23214 419
= 23215 1
+ 83 69
+ 20098 419
= 23218 1
+ 59 5
* 17 23220
+ 69 17
* 112 23222
= 23223 324
= 1 21981
mulS 5 1
law 23226
refl 221
law 23228
subst 23225 221 23220 23227 23229
refl 23221
law 23231
subst 23224 23220 221 23230 23232
= 1 23223
+ 69 1
* 112 23235
+ 20098 324
= 23236 23237
spec 17729 59 17730
spec 23238 5 23239
subst 23234 23221 23217 23240 23232
subst 23219 23221 23180 23233 23241
= 23215 19188
refl 23213
law 23244
subst 23243 82 83 2429 23245
subst 23216 23217 23180 23242 23246
mulS 69 1
law 23248
subst 23212 23213 23180 23247 23249
intro 23250
gen 23251
mp 23183 23210 23252
gen 23253
gen 23254
mp 87 23178 23255
intro 23256
* 2057 5
= 23258 1
* 1 18
* 5 2057
= 23261 1
+ 10478 64
+ 9702 6645
= 23264 1
+ 70 64
+ 148 6645
+ 148 1
= 23267 23268
spec 66 1 2429
spec 65 5 23270
refl 23266
law 23272
subst 23269 64 59 23271 23273
= 23264 22061
spec 65 17 23270
refl 23263
law 23277
subst 23275 10478 70 23276 23278
subst 23265 23266 77 23274 23279
* 5 113
+ 9702 59
= 23281 23282
spec 73 17 16990
spec 23283 5 23284
subst 23262 23263 77 23280 23285
* 2057 1
* 1 2057
= 23287 23288
spec 66 18 2429
spec 23289 1 23290
subst 23259 23260 77 23286 23291
gen 23292
gen 23293
gen 23294
mp 81 23257 23295
intro 23296
* 17 22186
+ 69 220
= 23298 23299
imp 72 23300
all 23301
* 5 13290
+ 59 23190
= 23303 23304
ind 72
* 17 6264
= 23307 1
= 69 1
+ 59 0
+ 69 0
= 23311 23235
refl 23310
law 23313
subst 23312 0 23190 23205 23314
= 1 23311
add0 59
law 23317
subst 23316 23310 59 23318 23314
subst 23309 23310 23304 23315 23319
= 23307 70
refl 23303
law 23322
subst 23321 13290 1 13304 23323
subst 23308 59 23304 23320 23324
mp 23305 23306 23325
* 112 22201
= 23327 1
* 17 9
* 112 22199
= 23330 1
+ 68 17
* 112 18
+ 23333 112
= 23334 1
+ 71 17
+ 419 148
+ 23337 112
= 23338 1
+ 70 17
+ 69 23340
+ 148 112
+ 419 23342
+ 419 1
= 23343 23344
mulS 17 1
law 23346
subst 21901 220 23340 23347 21903
refl 23341
law 23349
subst 23345 23340 220 23348 23350
+ 23337 1
+ 419 23268
= 23352 23353
+ 3092 5
+ 23355 1
+ 3092 8
= 23356 23357
all 23358
spec 23 69 2429
spec 23359 70 23360
spec 23354 17 23361
subst 23339 23341 23299 23351 23362
= 23334 3803
refl 23332
law 23365
subst 23364 68 71 2429 23366
subst 23335 23336 23299 23363 23367
mulS 17 8
law 23369
subst 23331 23332 23299 23368 23370
= 23327 324
refl 23298
law 23373
subst 23372 22186 9 22204 23374
subst 23328 23329 23299 23371 23375
intro 23376
gen 23377
mp 23302 23326 23378
gen 23379
gen 23380
mp 75 23297 23381
intro 23382
= 221 20957
imp 65 23384
all 23385
= 23184 48
ind 65
= 23190 1
* 0 5
= 1 23390
spec 49 1 2429
refl 48
law 23393
subst 23391 48 0 23392 23394
subst 23389 0 48 23395 23195
mp 23387 23388 23396
= 21981 1
= 23222 1
+ 64 5
= 1 13943
spec 62 1 2429
spec 61 5 23402
refl 20957
law 23404
subst 23401 20957 23400 23403 23405
= 23222 42
refl 23220
law 23408
subst 23407 59 64 2429 23409
subst 23399 23400 20957 23406 23410
subst 23398 23220 20957 23411 23227
intro 23412
gen 23413
mp 23386 23397 23414
gen 23415
mp 67 23383 23416
intro 23417
* 6 193
+ 221 193
= 23419 23420
imp 61 23421
all 23422
+ 23184 0
= 21080 23424
ind 61
= 21084 1
+ 23190 0
= 1 23428
add0 23184
law 23430
refl 23424
law 23432
subst 23429 23424 23184 23431 23433
subst 4122 23184 23424 23434 23198
subst 23427 0 23424 23435 21088
mp 23425 23426 23436
* 168 6
= 23438 1
+ 267 168
= 23440 1
+ 60 6
+ 69 5
+ 23443 168
= 23444 1
+ 60 5
s 23446
+ 23443 17
s 23448
= 23449 1
+ 23220 1
s 23451
+ 23222 5
s 23453
= 23454 1
+ 23220 193
+ 23222 6
= 23457 22420
refl 23456
law 23459
subst 23458 23220 221 23230 23460
= 1 23457
addS 23220 1
law 23463
subst 23462 23456 23452 23464 23460
subst 23455 23456 23420 23461 23465
= 23449 193
+ 23443 1
+ 23235 5
= 23468 23469
+ 516 1
+ 23344 5
= 23471 23472
all 23473
spec 29 59 2429
spec 23474 1 23475
spec 23470 5 23476
refl 23447
law 23478
subst 23467 23446 23451 23477 23479
subst 23450 23452 23420 23466 23480
addS 60 5
law 23482
subst 23445 23447 23420 23481 23483
= 23440 22424
subst 23485 58 60 2429 21204
subst 23441 23442 23420 23484 23486
mulS 6 1
law 23488
subst 23439 21202 23420 23487 23489
intro 23490
gen 23491
mp 23423 23437 23492
gen 23493
mp 63 23418 23494
intro 23495
* 51 193
= 23497 193
imp 56 23498
all 23499
* 51 0
= 23501 0
ind 56
mul0 51
law 23504
mp 23502 23503 23505
* 51 6
= 23507 1
+ 55 51
+ 233 51
= 23510 1
+ 55 0
s 23512
+ 233 0
s 23514
= 23515 1
s 55
= 234 193
refl 23517
law 23519
subst 23518 55 1 2429 23520
= 23515 193
add0 55
law 23523
refl 23513
law 23525
subst 23522 23512 55 23524 23526
subst 23516 23517 193 23521 23527
addS 55 0
law 23529
subst 23511 23513 193 23528 23530
mulS 51 1
law 23532
subst 23508 23509 193 23531 23533
intro 23534
gen 23535
mp 23500 23506 23536
mp 57 23496 23537
intro 23538
= 6504 1
+ 23184 1
+ 23190 5
= 23542 1
= 23542 13
refl 23541
law 23545
subst 23544 23184 0 23195 23546
subst 23543 2 1 23166 23547
mulS 1 0
law 23549
subst 23540 23541 1 23548 23550
gen 23551
mp 54 23539 23552
intro 23553
* 0 193
= 23555 0
imp 49 23556
all 23557
* 0 0
= 23559 0
ind 49
mul0 0
law 23562
mp 23560 23561 23563
* 0 6
= 23565 1
+ 48 0
+ 23390 0
= 23568 1
add0 48
law 23570
subst 23569 48 0 2429 23571
mulS 0 1
law 23573
subst 23566 23567 0 23572 23574
intro 23575
gen 23576
mp 23558 23564 23577
mp 50 23554 23578
intro 23579
= 113 25
imp 23581 2512
= 128 8
imp 23583 21914
all 23584
spec 40 17 2429
spec 23585 5 23586
spec 23582 1 23587
= 135 1
= 22474 1
spec 14 5 19428
subst 23590 13 8 23591 2429
subst 23589 42 8 23592 22510
mp 36 23588 23593
intro 23594
gen 23595
gen 23596
gen 23597
mp 47 23580 23598
intro 23599
+ 17 193
= 23601 22186
imp 23602 37
imp 38 23603
all 23604
= 6264 13290
imp 23606 104
ind 38
subst 23146 13290 1 13304 2429
subst 3144 6264 1 23609 22436
intro 23610
mp 23607 23608 23611
= 22469 9
inj 25 8
law 23614
+ 112 6
= 23616 1
subst 23617 22186 9 22204 2429
= 1 23616
addS 17 1
law 23620
refl 23601
law 23622
subst 23619 23601 22469 23621 23623
subst 22472 23601 9 23618 23624
mp 23613 23615 23625
mp 36 2429 23626
intro 23627
intro 23628
gen 23629
mp 23605 23612 23630
gen 23631
gen 23632
mp 41 23600 23633
intro 23634
+ 112 18
= 23636 1
+ 2057 5
= 23638 1
+ 16900 1
+ 17 112
+ 23641 1
= 23642 17589
spec 16850 17 16851
spec 23643 1 23644
= 23638 13
spec 14758 5 14759
refl 19
law 23648
subst 23646 18 16900 23647 23649
subst 23639 23640 31 23645 23650
= 1 23638
= 3877 17588
spec 9207 5 9208
spec 23653 1 23654
subst 23652 19 20 23655 23649
subst 23637 19 31 23651 23656
gen 23657
gen 23658
gen 23659
mp 35 23635 23660
intro 23661
+ 17 13
+ 135 17
= 1 23664
spec 9207 1 9208
spec 16849 5 23666
refl 26
law 23668
subst 23665 26 23663 23667 23669
= 23636 113
refl 20
law 23672
subst 23671 8 13 17130 23673
subst 23637 23663 26 23670 23674
subst 23639 20 26 23675 23655
gen 23676
gen 23677
gen 23678
mp 30 23662 23679
intro 23680
+ 18 193
+ 17 22186
= 23682 23683
imp 21 23684
all 23685
+ 8 0
+ 5 13290
= 23687 23688
ind 21
+ 18 0
= 23691 1
= 1 6264
refl 13290
law 23694
subst 23693 13290 1 13304 23695
subst 3802 1 13290 23696 6070
add0 8
law 23698
subst 23692 8 23688 23697 23699
mp 23689 23690 23700
+ 2057 6
= 23702 1
s 19
s 23638
= 23705 1
s 20
s 23636
= 23708 1
+ 17 9
+ 112 22199
= 23711 113
refl 23710
law 23713
subst 23712 9 22186 22207 23714
= 1 23711
addS 17 8
law 23717
subst 23716 23710 23707 23718 23714
subst 23709 23710 23683 23715 23719
= 23705 193
refl 23704
law 23722
subst 23721 19 20 2429 23723
subst 23706 23707 23683 23720 23724
addS 18 1
law 23726
subst 23703 23704 23683 23725 23727
intro 23728
gen 23729
mp 23686 23701 23730
gen 23731
gen 23732
mp 24 23681 23733
intro 23734
= 22186 19374
imp 14 23736
all 23737
= 13290 2
ind 14
= 1 12842
refl 2
law 23742
subst 23741 2 1 23166 23743
subst 13298 1 2 23744 13304
mp 23739 23740 23745
s 13
= 1 19377
spec 11 1 2429
spec 10 5 23749
subst 23748 19374 23747 23750 19445
= 22199 193
refl 9
law 23753
subst 23752 8 13 2429 23754
subst 22200 23747 19374 23751 23755
subst 22432 9 19374 23756 22204
intro 23757
gen 23758
mp 23738 23746 23759
gen 23760
mp 16 23735 23761
intro 23762
+ 6 193
s 22186
= 23764 23765
imp 10 23766
all 23767
+ 193 0
= 23769 19432
ind 10
+ 6 0
= 23772 1
subst 22374 1 13290 23696 22396
add0 193
law 23775
subst 23773 193 19432 23774 23776
mp 23770 23771 23777
+ 168 6
= 23779 1
s 7
s 19380
= 23782 1
s 9
s 22199
= 23785 193
refl 23784
law 23787
subst 23786 9 22186 22207 23788
= 23782 193
refl 23781
law 23791
subst 23790 7 9 2429 23792
subst 23783 23784 23765 23789 23793
addS 6 1
law 23795
subst 23780 23781 23765 23794 23796
intro 23797
gen 23798
mp 23768 23778 23799
gen 23800
mp 12 23763 23801
intro 23802
+ 0 193
= 23804 193
imp 3 23805
all 23806
+ 0 0
= 23808 0
ind 3
mp 23809 23810 6166
+ 0 6
= 23812 1
s 2
s 12842
= 23815 193
refl 23814
law 23817
subst 23816 2 1 2429 23818
addS 0 1
law 23820
subst 23813 23814 193 23819 23821
intro 23822
gen 23823
mp 23807 23811 23824
mp 4 23803 23825"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = n3))))))) :=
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
