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
s 4
v n3
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
* 8 2
+ 14 0
v n4
= 15 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 6
* 24 16
s 25
= 3 26
imp 27 10
all 28
imp 29 10
* 26 2
+ 31 0
v n5
= 32 33
imp 34 10
all 35
imp 36 10
imp 37 10
imp 30 38
imp 39 10
= 0 2
imp 40 41
all 42
imp 43 10
imp 23 44
imp 45 10
imp 46 10
all 47
imp 48 10
all 49
all 50
all 51"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
+ 51 1
= 199 6
imp 200 89
all 201
imp 202 89
all 203
s 107
= 7 205
imp 206 89
all 207
imp 208 89
* 205 1
+ 210 5
= 211 17
imp 212 89
all 213
imp 214 89
imp 215 89
imp 209 216
imp 217 89
imp 218 89
all 219
imp 220 89
all 221
all 222
= 7 17
imp 224 89
all 225
imp 226 89
imp 178 227
all 228
all 229
s 122
+ 231 1
v n5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 231 5
+ 239 107
= 240 233
* 231 1
+ 242 17
= 243 233
imp 244 182
imp 241 245
imp 238 246
all 247
all 248
all 249
all 250
all 251
all 252
= 155 205
imp 254 89
all 255
imp 256 89
+ 210 17
= 258 122
imp 259 89
all 260
imp 261 89
imp 262 89
imp 257 263
imp 264 89
= 211 122
imp 266 89
all 267
imp 268 89
imp 269 89
imp 209 270
imp 271 89
imp 272 99
imp 265 273
all 274
all 275
all 276
all 277
* 154 107
s 279
= 7 280
imp 281 89
all 282
imp 283 89
* 280 1
+ 285 5
= 286 122
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 293 89
all 294
* 205 122
s 296
= 7 297
imp 298 89
all 299
imp 300 89
* 297 1
+ 302 5
= 303 17
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
all 311
imp 312 89
* 171 5
hyp
spec 222 314 315
spec 313 17 316
= 303 233
imp 318 89
all 319
imp 320 89
imp 321 89
imp 301 322
imp 323 89
* 231 233
s 325
= 7 326
imp 327 89
all 328
imp 329 89
* 326 1
+ 331 5
v n6
= 332 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 330 338
imp 339 89
imp 340 99
all 341
imp 342 89
imp 324 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 324 99
all 349
imp 350 89
imp 293 351
imp 352 89
spec 346 1 315
mp 293 315 315
= 155 297
imp 356 89
all 357
imp 358 89
+ 302 17
= 360 233
imp 361 89
all 362
imp 363 89
imp 364 89
imp 359 365
imp 366 89
+ 205 1
= 368 326
imp 369 89
all 370
imp 371 89
+ 331 107
= 373 333
imp 374 89
all 375
imp 376 89
imp 377 89
imp 372 378
imp 379 89
= 17 1
imp 340 381
imp 380 382
* 234 333
s 384
= 155 385
imp 386 89
all 387
imp 388 89
* 385 1
+ 390 17
v n7
= 391 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 389 397
imp 398 89
= 7 385
imp 400 89
all 401
imp 402 89
+ 390 5
= 404 392
imp 405 89
all 406
imp 407 89
imp 408 89
imp 403 409
imp 410 89
imp 411 99
imp 399 412
all 413
v n8
= 258 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 257 420
imp 421 89
= 211 415
imp 423 89
all 424
imp 425 89
imp 426 89
imp 209 427
imp 428 89
imp 429 99
imp 422 430
all 431
all 432
spec 277 122 315
spec 433 279 434
spec 414 5 435
spec 383 1 436
mp 367 437 315
mp 324 438 315
intro 439
gen 440
mp 350 355 441
intro 442
mp 353 354 443
intro 444
mp 348 315 445
intro 446
gen 447
mp 295 317 448
intro 449
dne 450
gen 451
gen 452
gen 453
intro 454
imp 244 89
all 456
= 107 17
+ 239 17
= 240 459
+ 1 122
+ 1 107
= 461 462
= 122 107
imp 463 464
+ 1 233
= 466 13
= 233 5
imp 467 468
all 469
spec 46 107 315
spec 470 17 471
spec 465 239 472
* 234 17
+ 474 122
= 475 1
= 333 1
* 234 1
+ 478 107
+ 474 107
= 479 480
= 1 5
= 1 17
= 8 107
imp 484 89
all 485
imp 486 89
imp 487 381
imp 116 488
spec 197 5 315
spec 489 1 490
= 368 234
imp 492 89
all 493
imp 494 89
s 333
= 232 496
imp 497 89
all 498
imp 499 89
* 234 5
+ 501 107
= 502 333
+ 478 122
= 504 333
imp 505 182
imp 503 506
imp 500 507
+ 234 1
s 392
= 509 510
imp 511 89
all 512
imp 513 89
* 496 5
+ 515 122
= 516 392
* 496 1
+ 518 233
= 519 392
imp 520 182
imp 517 521
imp 514 522
all 523
+ 496 1
s 415
= 525 526
imp 527 89
all 528
imp 529 89
* 510 5
+ 531 233
= 532 415
* 510 1
+ 534 17
= 535 415
imp 536 182
imp 533 537
imp 530 538
all 539
all 540
v n9
s 542
= 232 543
imp 544 89
all 545
imp 546 89
* 526 5
+ 548 107
= 549 542
* 526 1
+ 551 17
= 552 542
imp 553 182
imp 550 554
imp 547 555
all 556
all 557
all 558
v n10
= 240 560
= 243 560
imp 562 182
imp 561 563
imp 238 564
all 565
all 566
all 567
all 568
spec 252 233 315
spec 569 122 570
spec 559 17 571
spec 541 107 572
spec 524 1 573
spec 508 5 574
mp 495 575 315
mp 244 576 315
mp 241 577 315
mp 103 491 578
= 509 496
imp 580 89
all 581
imp 582 89
= 475 333
= 479 333
imp 585 487
imp 584 586
imp 583 587
= 525 510
imp 589 89
all 590
imp 591 89
+ 515 233
= 593 392
+ 518 122
= 595 392
imp 596 182
imp 594 597
imp 592 598
all 599
+ 510 1
= 601 526
imp 602 89
all 603
imp 604 89
+ 531 333
= 606 415
imp 607 537
imp 605 608
all 609
all 610
spec 559 107 571
spec 611 17 612
spec 600 5 613
spec 588 1 614
mp 238 615 315
mp 241 616 315
mp 244 617 315
mp 182 579 618
refl 5
law 620
subst 483 5 1 619 621
refl 1
law 623
subst 482 1 5 622 624
refl 459
law 626
subst 481 5 1 625 627
= 1 502
refl 243
law 630
subst 629 243 233 315 631
subst 477 243 459 628 632
subst 476 233 459 633 315
mp 460 473 634
mp 458 315 635
intro 636
gen 637
mp 457 315 638
intro 639
dne 640
mp 37 315 641
intro 642
gen 643
mp 261 315 644
intro 645
dne 646
intro 647
mp 269 315 315
intro 649
intro 650
mp 271 315 651
intro 652
dne 653
mp 269 648 654
intro 655
mp 209 315 315
intro 657
intro 658
mp 271 315 659
intro 660
dne 661
mp 209 656 662
intro 663
mp 272 664 315
intro 665
mp 262 315 315
intro 667
intro 668
mp 264 315 669
intro 670
dne 671
mp 262 666 672
intro 673
mp 257 315 315
intro 675
intro 676
mp 264 315 677
intro 678
dne 679
mp 257 674 680
intro 681
mp 265 682 315
intro 683
intro 684
gen 685
gen 686
gen 687
gen 688
mp 278 455 689
intro 690
s 475
+ 692 1
= 693 475
imp 694 89
all 695
imp 696 89
spec 167 240 315
+ 502 1
= 699 475
imp 700 89
all 701
imp 702 89
= 693 502
imp 704 89
all 705
imp 706 89
* 496 107
+ 708 233
s 709
+ 710 1
* 496 17
+ 712 122
= 711 713
imp 714 89
all 715
imp 716 89
+ 713 1
= 718 5
imp 719 89
all 720
imp 721 89
= 711 5
imp 723 89
all 724
imp 725 89
imp 722 726
imp 717 727
* 510 122
+ 729 333
s 730
+ 731 1
= 732 17
imp 733 89
all 734
imp 735 89
= 732 5
imp 737 89
all 738
imp 739 89
imp 103 740
imp 736 741
all 742
s 240
spec 120 744 315
spec 743 243 745
spec 728 240 746
+ 474 234
+ 748 1
= 749 502
imp 750 89
all 751
imp 752 89
= 693 748
imp 754 89
all 755
imp 756 89
+ 708 496
= 711 758
imp 759 89
all 760
imp 761 89
+ 758 1
= 763 5
imp 764 89
all 765
imp 766 89
imp 767 726
imp 762 768
+ 239 231
spec 743 770 745
spec 769 243 771
+ 474 231
+ 773 1
= 774 748
imp 775 89
all 776
imp 777 89
= 693 773
imp 779 89
all 780
imp 781 89
+ 708 234
= 711 783
imp 784 89
all 785
imp 786 89
+ 783 1
= 788 5
imp 789 89
all 790
imp 791 89
imp 792 726
imp 787 793
+ 239 205
spec 743 795 745
spec 794 770 796
= 744 795
= 692 1
imp 799 726
spec 105 744 315
spec 800 795 801
= 1 773
addS 239 107
law 804
refl 795
law 806
subst 803 795 744 805 807
mp 798 802 808
mp 782 797 809
+ 474 1
= 811 474
imp 812 89
all 813
imp 814 89
+ 708 1
= 816 708
imp 817 89
all 818
imp 819 89
= 509 5
imp 821 89
all 822
imp 823 89
+ 708 5
= 788 825
imp 826 89
all 827
imp 828 89
imp 824 829
imp 820 830
+ 729 1
= 832 729
imp 833 89
all 834
imp 835 89
+ 729 17
+ 837 1
+ 729 5
= 838 839
imp 840 89
all 841
imp 842 89
imp 103 843
imp 836 844
all 845
* 526 233
+ 847 1
= 848 107
imp 849 89
all 850
imp 851 89
+ 847 17
+ 853 1
= 854 130
imp 855 89
all 856
imp 857 89
imp 103 858
imp 852 859
all 860
all 861
spec 139 239 315
spec 862 239 863
spec 846 205 864
spec 831 231 865
spec 92 239 315
mp 815 866 867
mp 238 868 315
mp 778 810 869
mp 757 772 870
+ 501 1
= 872 502
imp 873 89
all 874
imp 875 89
= 749 501
imp 877 89
all 878
imp 879 89
= 763 712
imp 881 89
all 882
imp 883 89
+ 712 1
= 885 5
imp 886 89
all 887
imp 888 89
imp 889 767
imp 884 890
+ 729 510
+ 892 1
= 893 17
imp 894 89
all 895
imp 896 89
= 893 5
imp 898 89
all 899
imp 900 89
imp 103 901
imp 897 902
all 903
spec 120 770 315
spec 904 242 905
spec 891 243 906
* 234 154
+ 908 1
= 909 501
imp 910 89
all 911
imp 912 89
= 749 908
imp 914 89
all 915
imp 916 89
* 496 205
= 763 918
imp 919 89
all 920
imp 921 89
+ 918 1
= 923 5
imp 924 89
all 925
imp 926 89
imp 927 767
imp 922 928
* 231 6
spec 904 930 905
spec 929 242 931
= 770 930
= 748 1
imp 934 767
spec 105 770 315
spec 935 930 936
= 1 908
mulS 231 5
law 939
refl 930
law 941
subst 938 930 770 940 942
mp 933 937 943
mp 917 932 944
= 509 234
imp 946 89
all 947
imp 948 89
= 525 496
imp 950 89
all 951
imp 952 89
= 368 5
imp 954 89
all 955
imp 956 89
= 923 515
imp 958 89
all 959
imp 960 89
imp 957 961
imp 953 962
= 601 510
imp 964 89
all 965
imp 966 89
* 510 17
+ 968 1
= 969 531
imp 970 89
all 971
imp 972 89
imp 103 973
imp 967 974
all 975
+ 526 1
= 977 107
imp 978 89
all 979
imp 980 89
* 526 17
+ 982 1
= 983 143
imp 984 89
all 985
imp 986 89
imp 103 987
imp 981 988
all 989
all 990
spec 152 231 315
spec 991 231 992
spec 976 6 993
spec 963 1 994
spec 92 231 315
mp 949 995 996
mp 190 997 315
mp 913 945 998
mp 880 907 999
= 243 243
spec 874 17 315
mp 1001 1002 631
intro 1003
mp 876 1000 1004
mp 753 871 1005
mp 707 747 1006
= 243 240
= 502 1
imp 1009 722
spec 105 243 315
spec 1010 240 1011
= 1 475
refl 240
law 1014
subst 1013 240 233 315 1015
subst 1009 233 240 1016 315
mp 1008 1012 1017
mp 703 1007 1018
mp 697 698 1019
intro 1020
imp 182 89
spec 229 1 315
spec 228 5 1023
mp 1022 1024 315
mp 190 1021 1025
intro 1026
dne 1027
intro 1028
intro 1029
intro 1030
gen 1031
gen 1032
gen 1033
gen 1034
gen 1035
gen 1036
mp 253 691 1037
intro 1038
imp 482 89
spec 193 1 315
spec 192 5 1041
imp 116 89
imp 1043 487
spec 184 5 315
spec 1044 1 1045
mp 178 1046 315
mp 182 1042 1047
imp 381 116
spec 105 5 315
spec 1049 1 1050
subst 482 1 5 315 624
mp 99 1051 1052
mp 103 315 1053
intro 1054
mp 1040 1048 1055
intro 1056
gen 1057
gen 1058
mp 230 1039 1059
intro 1060
= 211 154
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 209 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 221 1071
all 1072
= 7 154
imp 1074 89
all 1075
imp 1076 89
* 154 1
+ 1078 5
= 1079 0
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
ind 221
+ 58 0
= 1091 0
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 203 1096
imp 1097 89
spec 1087 0 315
spec 203 1 315
mp 203 315 1100
* 171 0
+ 1102 0
= 1103 0
spec 1093 0 315
* 6 0
+ 1106 0
= 1107 1
mul0 171
law 1109
add0 1102
law 1111
subst 1108 1102 0 1110 1112
mp 1104 1105 1113
intro 1114
mp 1095 1101 1115
intro 1116
mp 1098 1099 1117
intro 1118
mp 1089 1090 1119
= 7 231
imp 1121 89
all 1122
imp 1123 89
+ 242 5
= 1125 205
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
mp 215 315 315
intro 1136
intro 1137
mp 217 315 1138
intro 1139
dne 1140
= 7 234
imp 1142 89
all 1143
imp 1144 89
+ 478 5
= 1146 231
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
= 6 205
imp 1157 89
s 154
+ 1159 1
= 1160 231
imp 1161 89
all 1162
imp 1163 89
+ 242 154
= 1165 205
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1164 1170
imp 1171 89
spec 1154 6 315
= 155 231
imp 1174 89
all 1175
imp 1176 89
= 154 1
imp 1178 89
s 205
+ 1180 1
= 1181 5
imp 1182 89
all 1183
imp 1184 89
imp 1179 1185
imp 957 1186
spec 193 6 315
spec 1187 205 1188
mp 1177 1189 315
mp 1158 1190 315
mp 1164 315 1191
+ 210 6
= 1193 154
spec 1167 1 315
+ 239 154
= 1196 1
s 211
s 459
= 1199 171
refl 1198
law 1201
subst 1200 211 17 315 1202
addS 210 5
law 1204
subst 1197 1198 154 1203 1205
mp 1194 1195 1206
intro 1207
mp 1169 1192 1208
intro 1209
mp 1172 1173 1210
intro 1211
mp 1156 315 1212
intro 1213
= 199 231
imp 1215 89
all 1216
imp 1217 89
+ 242 0
= 1219 205
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
spec 1154 0 315
spec 203 107 315
mp 1218 315 1228
* 205 171
+ 1230 0
= 1231 154
spec 1221 171 315
+ 930 0
= 1234 1
+ 210 205
= 770 1
+ 64 1
+ 64 154
= 1238 1239
= 1 231
= 1 154
refl 6
law 1243
subst 1242 6 205 315 1244
refl 205
law 1246
subst 1241 205 6 1245 1247
+ 58 6
refl 1249
law 1250
subst 1240 6 205 1248 1251
subst 1237 1193 154 1206 1252
mulS 205 1
law 1254
add0 1230
law 1256
subst 1235 1230 1236 1255 1257
subst 1235 1236 154 1253 1258
mp 1232 1233 1259
intro 1260
mp 1223 1229 1261
intro 1262
mp 1226 1227 1263
intro 1264
mp 1156 315 1265
intro 1266
mp 1158 1214 1267
intro 1268
dne 1269
mp 1156 315 1270
intro 1271
gen 1272
mp 214 1141 1273
intro 1274
dne 1275
intro 1276
mp 217 315 659
intro 1278
dne 1279
mp 209 1277 1280
mp 1135 315 1281
intro 1282
gen 1283
mp 220 315 1284
intro 1285
dne 1286
intro 1287
gen 1288
mp 1073 1120 1289
gen 1290
mp 223 1061 1291
intro 1292
imp 97 203
spec 161 0 315
spec 1294 1 1295
spec 97 1 315
mp 97 1296 1297
gen 1298
mp 204 1293 1299
intro 1300
= 155 17
imp 1302 89
all 1303
imp 1304 89
spec 167 5 315
= 368 17
imp 1307 89
all 1308
imp 1309 89
imp 103 957
imp 1310 1311
= 232 17
imp 1313 89
all 1314
imp 1315 89
= 232 5
imp 1317 89
all 1318
imp 1319 89
imp 103 1320
imp 1316 1321
all 1322
spec 120 6 315
spec 1323 1 1324
spec 1312 5 1325
imp 381 89
imp 1327 957
imp 116 1328
spec 193 5 315
spec 1329 1 1330
mp 103 1331 315
mp 186 1332 315
mp 190 1326 1333
mp 182 1334 315
mp 1305 1306 1335
intro 1336
dne 1337
intro 1338
intro 1339
gen 1340
gen 1341
mp 198 1301 1342
intro 1343
spec 176 1 315
mp 170 1345 315
= 232 107
imp 1347 89
all 1348
imp 1349 89
spec 1348 1 315
+ 231 5
= 1352 1
= 1 107
= 1 128
refl 130
law 1356
subst 1355 130 17 315 1357
refl 17
law 1359
subst 1354 17 130 1358 1360
= 1352 123
subst 483 5 171 315 621
+ 51 462
+ 107 171
+ 122 6
= 1 1366
= 1366 1
+ 107 199
+ 51 5
+ 122 1370
= 1371 1
+ 51 108
+ 122 5
+ 51 1374
= 1375 199
= 123 461
spec 15 107 315
spec 1377 1 1378
refl 1373
law 1380
subst 1376 108 462 1379 1381
+ 122 199
+ 51 123
= 1383 1384
+ 233 8
+ 233 1
+ 5 1387
= 1386 1388
all 1389
spec 34 107 315
spec 1390 51 1391
spec 1385 1 1392
subst 1372 1373 1364 1382 1393
= 1366 123
= 6 1
+ 1 51
spec 15 1 315
spec 14 51 1398
+ 5 51
= 1 1400
= 1400 1
+ 1 0
s 1403
+ 5 0
s 1405
= 1406 171
add0 1
law 1408
refl 1404
law 1410
subst 1407 1403 1 1409 1411
addS 1 0
law 1413
subst 1402 1404 171 1412 1414
refl 1397
law 1416
subst 1401 1397 171 1415 1417
subst 1396 1397 199 1399 1418
refl 1365
law 1420
subst 1395 171 199 1419 1421
subst 1368 1369 1364 1394 1422
subst 1367 1365 1364 1423 1421
+ 51 107
+ 1425 1
+ 51 122
+ 1427 5
= 1428 1
+ 1427 1
= 1430 1384
+ 1370 1
+ 51 8
= 1432 1433
all 1434
spec 23 51 315
spec 1435 107 1436
spec 1431 1 1437
subst 1429 1373 1364 1382 1438
= 1352 13
= 231 1
+ 107 51
spec 1377 51 1378
+ 122 51
= 1 1444
= 1444 1
+ 107 0
s 1447
+ 122 0
s 1449
= 1450 171
add0 107
law 1452
refl 1448
law 1454
subst 1451 1447 107 1453 1455
addS 107 0
law 1457
subst 1446 1448 205 1456 1458
refl 1442
law 1460
subst 1445 1442 205 1459 1461
subst 1441 1442 1425 1443 1462
refl 368
law 1464
subst 1440 205 1425 1463 1465
subst 1353 1426 1364 1439 1466
subst 1353 1364 1365 1424 1467
subst 1362 171 5 1363 1468
subst 1353 130 17 1361 1469
mp 1307 1351 1470
intro 1471
mp 1350 315 1472
intro 1473
gen 1474
mp 174 1346 1475
intro 1476
dne 1477
mp 1310 315 1478
intro 1479
= 107 1
= 107 108
subst 482 1 0 315 624
= 1 1447
+ 17 0
add0 17
law 1486
refl 1485
law 1488
subst 1484 1485 17 1487 1489
subst 1482 0 1 1483 1490
subst 1481 25 5 315 1491
mp 37 315 1492
intro 1493
dne 1494
mp 1310 315 1495
intro 1496
mp 170 1480 1497
intro 1498
dne 1499
mp 1310 315 1500
intro 1501
gen 1502
mp 102 315 1503
intro 1504
dne 1505
intro 1506
intro 1507
gen 1508
gen 1509
mp 194 1344 1510
intro 1511
imp 190 89
= 8 154
imp 1514 89
all 1515
imp 1516 89
imp 1513 1517
all 1518
imp 184 1519
all 1520
imp 97 89
= 8 0
imp 1523 89
all 1524
imp 1525 89
imp 1522 1526
all 1527
ind 184
mp 97 315 1297
intro 1530
dne 1531
intro 1532
gen 1533
mp 1528 1529 1534
= 25 205
imp 1536 89
all 1537
imp 1538 89
= 8 231
imp 1540 89
all 1541
imp 1542 89
spec 161 1 315
spec 160 17 1544
= 123 5
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
= 8 122
imp 1551 89
all 1552
imp 1553 89
imp 1550 1554
spec 1555 1 315
= 232 6
imp 1557 89
all 1558
imp 1559 89
imp 1549 1560
spec 161 17 315
spec 1561 1 1562
mp 116 1563 315
subst 1320 171 5 1363 1564
mp 1310 315 1565
intro 1566
mp 1043 1556 1567
mp 487 1545 1568
subst 1543 171 5 1363 1569
mp 1539 315 1570
intro 1571
gen 1572
mp 174 1346 1573
intro 1574
dne 1575
mp 1517 315 1576
intro 1577
= 8 205
imp 1579 89
all 1580
imp 1581 89
spec 97 6 315
subst 1582 0 1 1483 1583
mp 1517 315 1584
intro 1585
mp 170 1578 1586
intro 1587
dne 1588
intro 1589
gen 1590
intro 1591
gen 1592
mp 1521 1535 1593
mp 185 1512 1594
intro 1595
= 171 0
imp 1597 89
= 6 171
imp 1599 89
all 1600
imp 1601 89
imp 1598 1602
imp 176 1603
all 1604
= 0 0
imp 1606 89
= 0 171
imp 1608 89
all 1609
imp 1610 89
imp 1607 1611
ind 176
refl 0
law 1614
mp 1606 315 1615
intro 1616
dne 1617
intro 1618
mp 1612 1613 1619
= 171 171
spec 1600 1 315
refl 171
law 1623
mp 1621 1622 1624
intro 1625
intro 1626
intro 1627
gen 1628
mp 1605 1620 1629
mp 177 1596 1630
intro 1631
nz 1
law 1633
+ 5 171
= 1635 1405
+ 1 6
= 1637 1403
= 6 0
imp 1638 1639
+ 1 154
= 1641 13
= 154 5
imp 1642 1643
all 1644
spec 46 171 315
spec 1645 0 1646
spec 1640 5 1647
+ 17 6
= 1649 1
+ 154 5
= 1651 1
= 1 1485
add0 5
law 1654
refl 1405
law 1656
subst 1653 1405 5 1655 1657
subst 1652 5 1405 1658 315
+ 51 13
= 1 1651
+ 51 17
+ 1662 5
= 1663 1
+ 51 18
= 1665 199
= 25 42
spec 15 5 315
spec 1667 1 1668
refl 1433
law 1670
subst 1666 8 13 1669 1671
+ 1662 1
+ 51 25
= 1673 1674
spec 1435 5 1436
spec 1675 1 1676
subst 1664 1433 1660 1672 1677
= 1651 13
spec 1667 51 1668
+ 17 51
= 1 1681
= 1681 1
s 1485
= 1684 171
refl 1406
law 1686
subst 1685 1405 5 1655 1687
addS 5 0
law 1689
subst 1683 1406 6 1688 1690
refl 1400
law 1692
subst 1682 1400 6 1691 1693
subst 1178 1400 1370 1680 1694
refl 7
law 1696
subst 1679 6 1370 1695 1697
subst 1652 1432 1660 1678 1698
subst 1661 7 1660 1699 1697
+ 5 199
+ 17 1370
= 1702 1
+ 17 199
= 1704 1674
+ 107 8
+ 5 108
= 1706 1707
all 1708
spec 34 5 315
spec 1709 51 1710
spec 1705 1 1711
subst 1703 1433 1660 1672 1712
= 1649 25
refl 1635
law 1715
subst 1714 171 199 1419 1716
subst 1650 1701 1660 1713 1717
subst 1650 1660 7 1700 1718
subst 1650 7 1405 1659 1719
mp 1636 1648 1720
mp 1597 1634 1721
mp 89 315 1722
intro 1723
gen 1724
mp 165 315 1725
intro 1726
dne 1727
intro 1728
gen 1729
mp 168 1632 1730
intro 1731
= 368 154
imp 1733 89
all 1734
imp 1735 89
spec 1734 1 315
+ 205 5
= 1738 171
= 1 130
refl 25
law 1741
subst 1740 25 5 315 1742
subst 483 5 25 1743 621
= 1738 1
+ 51 42
s 25
s 130
= 1 1748
= 1748 1
+ 42 51
+ 5 107
+ 1752 51
= 1753 1
+ 1 1662
= 1701 1433
spec 34 1 315
spec 33 51 1757
spec 1756 17 1758
+ 1 1681
+ 5 1442
= 1761 8
= 108 462
spec 15 17 315
spec 1763 51 1764
refl 1760
law 1766
subst 1762 1681 1662 1765 1767
+ 1752 1
= 1769 1707
spec 23 1 315
spec 22 17 1771
spec 1770 51 1772
subst 1754 1760 1755 1768 1773
subst 1754 1755 1746 1759 1774
s 42
= 1 1753
+ 42 0
s 1778
+ 1752 0
s 1780
= 1781 171
add0 42
law 1783
refl 1779
law 1785
subst 1782 1778 42 1784 1786
addS 42 0
law 1788
subst 1754 1779 1776 1787 1789
refl 1751
law 1791
subst 1777 1751 1776 1790 1792
= 1748 171
spec 1763 1 1764
refl 1747
law 1796
subst 1794 25 42 1795 1797
subst 1750 1776 1751 1793 1798
subst 1750 1751 1746 1775 1799
subst 1749 1747 1746 1800 1797
+ 1425 5
= 1802 1
+ 51 130
= 1804 199
refl 1674
law 1806
subst 1805 25 42 1795 1807
= 1426 1373
spec 1435 17 1436
spec 1809 1 1810
subst 1803 1674 1746 1808 1811
= 1738 13
= 205 1
= 1 1442
= 1442 1
= 1448 171
refl 1684
law 1818
subst 1817 1485 17 1487 1819
addS 17 0
law 1821
subst 1816 1684 154 1820 1822
refl 1681
law 1824
subst 1815 1681 154 1823 1825
subst 1814 1681 1662 1765 1826
refl 155
law 1828
subst 1813 154 1662 1827 1829
subst 1745 1673 1746 1812 1830
subst 1745 1746 1747 1801 1831
subst 1739 25 5 1744 1832
mp 156 1737 1833
intro 1834
mp 1736 315 1835
intro 1836
gen 1837
mp 102 315 1838
intro 1839
dne 1840
intro 1841
gen 1842
gen 1843
mp 162 1732 1844
intro 1845
* 233 107
+ 1847 1
= 1848 141
imp 1849 89
all 1850
imp 1851 89
* 333 122
+ 1853 1
= 1854 1847
imp 1855 89
all 1856
imp 1857 89
* 5 107
* 122 1
+ 1859 1860
+ 1847 1861
= 1862 141
spec 1856 1861 315
* 17 122
+ 1865 64
+ 1853 1866
* 1 107
= 1867 1868
+ 233 5
= 1 233
+ 333 17
= 1 1872
refl 1870
law 1874
subst 1873 1870 122 315 1875
refl 122
law 1877
subst 1871 122 1870 1876 1878
* 1872 5
+ 1865 1880
+ 1853 1881
* 1872 1
= 1882 1883
= 1 1374
refl 108
law 1886
subst 1885 108 17 315 1887
subst 1354 17 108 1888 1360
= 1882 1
* 1 233
* 107 233
+ 1859 1892
+ 1891 1893
+ 64 1894
* 1870 108
* 1872 1374
= 1 1897
= 1897 1
+ 5 233
* 1900 462
+ 17 333
+ 5 122
* 1902 1903
= 1904 1
+ 64 1859
+ 1891 1892
+ 1906 1907
* 5 17
+ 1909 1865
* 5 333
* 122 333
+ 1911 1912
+ 1910 1913
= 1914 1
+ 1859 1907
+ 64 1916
+ 1865 1913
+ 1909 1918
+ 1909 1
= 1919 1920
+ 1911 1
+ 1865 1922
+ 1865 1
+ 1911 1924
= 1923 1925
+ 1892 8
+ 1892 1
+ 5 1928
= 1927 1929
all 1930
spec 34 1859 315
spec 1931 1891 1932
spec 1926 1892 1933
refl 1917
law 1935
subst 1921 1916 1894 1934 1936
+ 1910 1
+ 1909 1924
= 1938 1939
* 17 107
+ 1941 5
+ 1942 1
+ 1941 8
= 1943 1944
all 1945
spec 23 64 315
spec 1946 1859 1947
spec 1940 1907 1948
subst 1915 1917 1895 1937 1949
* 5 462
* 233 462
+ 1951 1952
* 17 1903
* 333 1903
+ 1954 1955
= 1956 1
+ 1906 1952
+ 1910 1955
= 1959 1938
= 1955 1
* 233 1
+ 1962 1847
* 333 5
+ 1964 1853
= 1965 1
+ 1891 1847
+ 1911 1853
= 1968 1922
* 333 1
* 1 333
= 1970 1971
spec 66 233 315
spec 1972 107 1973
refl 1967
law 1975
subst 1969 1847 1892 1974 1976
+ 1 1853
= 1965 1978
spec 1972 1 1973
refl 1963
law 1981
subst 1979 1962 1891 1980 1982
subst 1966 1967 1907 1977 1983
* 333 8
+ 1964 1970
= 1985 1986
* 392 8
* 392 5
* 392 1
+ 1989 1990
= 1988 1991
all 1992
spec 74 233 315
spec 1993 1 1994
spec 1987 107 1995
subst 1961 1963 1907 1984 1996
refl 1958
law 1998
subst 1960 1952 1907 1997 1999
+ 1 1955
= 1956 2001
= 1954 1
+ 59 1859
+ 69 1865
+ 1 1865
= 2005 2006
* 1 17
= 70 2008
spec 66 5 315
spec 2009 1 2010
refl 2004
law 2012
subst 2007 59 64 2011 2013
* 107 8
* 107 1
+ 143 2016
= 2015 2017
all 2018
spec 74 5 315
spec 2019 1 2020
spec 72 107 2021
subst 2003 2004 1906 2014 2022
refl 1953
law 2024
subst 2002 1951 1906 2023 2025
subst 1957 1958 1908 2000 2026
* 1902 1
+ 70 1970
= 2028 2029
* 130 1
+ 2016 59
= 2031 2032
all 2033
spec 80 5 315
spec 2034 233 2035
spec 2030 462 2036
subst 1905 1953 1908 2027 2037
subst 1905 1908 1895 1950 2038
* 1900 108
* 1902 1374
= 2041 2028
refl 2040
law 2043
subst 2042 108 462 1379 2044
* 1 1374
= 1897 2046
+ 333 1
+ 1 333
= 2048 2049
spec 15 233 315
spec 2050 5 2051
refl 1896
law 2053
subst 2047 1870 1900 2052 2054
subst 1899 2040 1901 2045 2055
subst 1899 1901 1895 2039 2056
subst 1898 1896 1895 2057 2054
+ 1891 1859
+ 64 2059
+ 1892 2060
+ 1911 1865
+ 1909 2062
+ 1912 2063
= 2064 1
+ 1892 2059
+ 64 2066
+ 1912 2062
+ 1909 2068
= 2069 1920
= 2068 1
+ 1892 1859
+ 1891 2072
+ 1912 1865
+ 1911 2074
= 2075 1922
+ 1912 1
+ 1 1912
= 2077 2078
spec 15 1892 315
spec 2079 1859 2080
refl 2073
law 2082
subst 2076 2072 1893 2081 2083
+ 1912 1922
+ 1911 2077
= 2085 2086
* 233 392
+ 2088 8
+ 2088 1
+ 5 2090
= 2089 2091
all 2092
spec 34 1892 315
spec 2093 1891 2094
spec 2087 1859 2095
subst 2071 2073 1894 2084 2096
refl 2067
law 2098
subst 2070 2066 1894 2097 2099
+ 1912 1920
+ 1909 2077
= 2101 2102
spec 2093 64 2094
spec 2103 2059 2104
subst 2065 2067 1895 2100 2105
* 1870 1
+ 1859 2107
+ 1892 2108
+ 1912 1881
= 2110 2077
= 1881 1
+ 64 1891
+ 1859 2113
+ 1909 1911
+ 1865 2115
= 2116 1
+ 1859 1891
+ 64 2118
+ 1865 1911
+ 1909 2120
= 2121 1920
= 1924 2006
spec 15 1859 315
spec 2123 1891 2124
refl 2119
law 2126
subst 2122 2118 2059 2125 2127
+ 1865 1920
= 2129 1939
spec 1931 64 1932
spec 2130 1891 2131
subst 2117 2119 2060 2128 2132
= 1881 1924
= 1880 1
* 1900 1
* 1902 5
= 2137 1
+ 59 1962
+ 69 1964
= 2140 1
+ 64 1962
+ 1909 1964
= 2143 1920
refl 2142
law 2145
subst 2144 1962 1891 1980 2146
+ 1 1964
= 2140 2148
refl 2139
law 2150
subst 2149 59 64 2011 2151
subst 2141 2142 2113 2147 2152
spec 2030 1 2036
subst 2138 2139 2113 2153 2154
= 1880 64
refl 2107
law 2157
subst 2156 1870 1900 2052 2158
subst 2135 2136 2113 2155 2159
refl 2108
law 2161
subst 2134 2107 2113 2160 2162
subst 2112 2114 2060 2133 2163
refl 2109
law 2165
subst 2111 2108 2060 2164 2166
+ 1 1881
= 1882 2168
+ 1847 2108
refl 2170
law 2171
subst 2169 1847 1892 1974 2172
subst 1890 2109 2061 2167 2173
subst 1890 2061 1895 2106 2174
subst 1890 1895 1896 2058 2175
subst 1884 108 17 1889 2176
subst 1869 1870 122 1879 2177
mp 1863 1864 2178
intro 2179
mp 1858 315 2180
intro 2181
gen 2182
mp 111 315 2183
intro 2184
dne 2185
mp 1852 315 2186
intro 2187
gen 2188
mp 126 315 2189
intro 2190
dne 2191
intro 2192
intro 2193
gen 2194
gen 2195
gen 2196
gen 2197
mp 153 1846 2198
intro 2199
+ 233 107
+ 2201 1
= 2202 128
imp 2203 89
all 2204
imp 2205 89
+ 333 122
+ 2207 1
= 2208 2201
imp 2209 89
all 2210
imp 2211 89
+ 2201 8
= 2213 128
spec 2210 8 315
+ 2207 18
= 2216 462
+ 1872 1
= 2216 2218
= 2216 1
+ 107 233
+ 5 2221
+ 1 2222
+ 1870 108
+ 1872 1374
= 1 2225
= 2225 1
+ 1900 462
+ 1902 1903
= 2229 1
+ 1 2221
+ 5 2231
spec 1709 1 1710
spec 32 2221 2233
+ 233 462
+ 5 2235
+ 333 1903
+ 17 2237
= 2238 25
= 2237 1
+ 1 2201
+ 5 2207
= 2242 8
spec 2050 107 2051
refl 2241
law 2245
subst 2243 2201 2221 2244 2246
+ 333 8
+ 5 2048
= 2248 2249
+ 392 8
+ 392 1
+ 5 2252
= 2251 2253
all 2254
spec 34 233 315
spec 2255 1 2256
spec 2250 107 2257
subst 2240 2241 2231 2247 2258
refl 2236
law 2260
subst 2239 2235 2231 2259 2261
+ 1902 1
+ 17 2048
= 2263 2264
+ 130 1
= 2266 1706
all 2267
spec 23 5 315
spec 2268 233 2269
spec 2265 462 2270
subst 2230 2236 2232 2262 2271
subst 2230 2232 2223 2234 2272
+ 1900 108
+ 1902 1374
= 2275 2263
refl 2274
law 2277
subst 2276 108 462 1379 2278
+ 1 1374
= 2225 2280
refl 2224
law 2282
subst 2281 1870 1900 2052 2283
subst 2227 2274 2228 2279 2284
subst 2227 2228 2223 2273 2285
subst 2226 2224 2223 2286 2283
+ 2221 13
+ 122 333
+ 5 17
+ 2289 2290
= 2291 1
+ 1 1900
+ 107 2293
+ 5 1902
+ 122 2295
= 2296 1
+ 107 1900
+ 1 2298
+ 122 1902
+ 5 2300
= 2301 8
+ 122 25
+ 17 123
= 2303 2304
spec 1390 5 1391
spec 2305 233 2306
refl 2299
law 2308
subst 2302 2298 2222 2307 2309
+ 122 8
+ 5 123
= 2311 2312
spec 1390 1 1391
spec 2313 1900 2314
subst 2297 2299 2223 2310 2315
+ 233 13
+ 107 2317
+ 333 2290
+ 122 2319
= 2320 123
= 2319 1
+ 1 1870
+ 5 1872
= 2324 8
refl 2323
law 2326
subst 2325 1870 1900 2052 2327
spec 2250 5 2257
subst 2322 2323 2293 2328 2329
refl 2318
law 2331
subst 2321 2317 2293 2330 2332
+ 2289 1
+ 122 2048
= 2334 2335
+ 1870 1
= 2337 1386
all 2338
spec 23 107 315
spec 2339 233 2340
spec 2336 13 2341
subst 2292 2318 2294 2333 2342
subst 2292 2294 2223 2316 2343
+ 2221 8
+ 2289 18
= 2346 2334
refl 2345
law 2348
subst 2347 8 13 1669 2349
+ 1 18
= 2216 2351
refl 2213
law 2353
subst 2352 2201 2221 2244 2354
subst 2220 2345 2288 2350 2355
subst 2220 2288 2223 2344 2356
subst 2220 2223 2224 2287 2357
subst 2219 108 17 1889 2358
subst 2217 1870 122 1879 2359
mp 2214 2215 2360
intro 2361
mp 2212 315 2362
intro 2363
gen 2364
mp 111 315 2365
intro 2366
dne 2367
mp 2206 315 2368
intro 2369
gen 2370
mp 126 315 2371
intro 2372
dne 2373
intro 2374
intro 2375
gen 2376
gen 2377
gen 2378
gen 2379
mp 140 2200 2380
intro 2381
= 123 17
imp 2383 89
all 2384
imp 2385 89
= 1387 107
imp 2387 89
all 2388
imp 2389 89
= 2311 17
spec 2388 8 315
+ 233 18
= 2393 1
= 2393 13
= 1 122
+ 233 17
= 1 2397
refl 1374
law 2399
subst 2398 1374 107 315 2400
refl 107
law 2402
subst 2396 107 1374 2401 2403
+ 1 1903
+ 1374 1
+ 2397 5
= 1 2407
= 2407 1
+ 1903 1
+ 17 233
+ 2411 5
= 2412 1
+ 5 461
spec 32 122 2233
+ 17 1870
= 2416 25
= 1387 466
spec 15 122 315
spec 2418 1 2419
refl 2312
law 2421
subst 2417 123 461 2420 2422
+ 2411 1
+ 17 1387
= 2424 2425
spec 2268 122 2269
spec 2426 1 2427
subst 2413 2312 2414 2423 2428
subst 2413 2414 2405 2415 2429
= 2407 13
spec 2418 5 2419
refl 2406
law 2433
subst 2431 1374 1903 2432 2434
subst 2409 2410 2405 2430 2435
subst 2408 2406 2405 2436 2434
+ 122 13
+ 233 2290
= 2439 1
+ 5 2397
= 2441 8
refl 2280
law 2443
subst 2442 1374 1903 2432 2444
all 2250
spec 34 122 315
spec 2446 1 2447
spec 1389 5 2448
subst 2440 2280 2405 2445 2449
= 2393 1387
refl 2311
law 2452
subst 2451 8 13 1669 2453
subst 2394 2438 2405 2450 2454
subst 2394 2405 2406 2437 2455
subst 2395 1374 107 2404 2456
subst 2394 108 17 1889 2457
mp 2391 2392 2458
intro 2459
mp 2390 315 2460
intro 2461
gen 2462
mp 111 315 2463
intro 2464
dne 2465
mp 2386 315 2466
intro 2467
gen 2468
mp 111 315 2469
intro 2470
dne 2471
intro 2472
intro 2473
gen 2474
gen 2475
gen 2476
mp 121 2382 2477
intro 2478
= 1405 1
spec 101 0 315
= 1485 1
subst 2482 5 1 315 1655
mp 2480 2481 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 106 2479 2488
intro 2489
spec 95 1 315
spec 3 1 315
mp 3 2491 2492
intro 2493
gen 2494
mp 98 2490 2495
intro 2496
= 1403 1
spec 90 0 315
mp 2498 2499 1409
intro 2500
gen 2501
mp 93 2497 2502
intro 2503
* 69 171
* 5 171
* 17 2506
= 2505 2507
imp 84 2508
all 2509
* 59 0
* 1 0
* 5 2512
= 2511 2513
ind 84
* 69 0
= 2516 1
= 0 1
* 5 0
* 17 0
= 2520 70
= 1 2519
mul0 1
law 2523
refl 2512
law 2525
subst 2522 2512 0 2524 2526
refl 2519
law 2528
subst 2521 0 2512 2527 2529
= 1 2520
mul0 5
law 2532
subst 2531 2519 0 2533 2529
subst 2518 2519 2513 2530 2534
mul0 59
law 2536
subst 2517 0 2513 2535 2537
mp 2514 2515 2538
* 107 17
* 2540 6
= 2541 1
+ 82 69
* 2540 5
+ 2544 2540
= 2545 1
+ 83 69
* 107 69
+ 2548 2540
= 2549 1
+ 59 5
* 17 2551
+ 69 17
* 107 2553
= 2554 2016
* 17 6
= 1 2556
mulS 5 1
law 2558
refl 2506
law 2560
subst 2557 2506 2551 2559 2561
refl 2552
law 2563
subst 2555 2551 2506 2562 2564
= 1 2554
+ 69 1
* 107 2567
+ 2548 2016
= 2568 2569
* 122 8
* 122 5
+ 2572 1860
= 2571 2573
all 2574
spec 74 17 315
spec 2575 59 2576
spec 2570 5 2577
subst 2566 2552 2547 2578 2564
subst 2550 2552 2507 2565 2579
+ 1 2540
= 2545 2581
refl 2543
law 2583
subst 2582 82 83 315 2584
subst 2546 2547 2507 2580 2585
mulS 69 1
law 2587
subst 2542 2543 2507 2586 2588
intro 2589
gen 2590
mp 2510 2539 2591
gen 2592
gen 2593
mp 87 2504 2594
intro 2595
+ 107 17
* 2597 5
= 2598 1
* 1 18
* 5 2597
= 2601 1
+ 2008 64
+ 1859 1909
= 2604 1
+ 70 64
+ 143 1909
+ 143 1
= 2607 2608
spec 66 1 315
spec 65 5 2610
refl 2606
law 2612
subst 2609 64 59 2611 2613
+ 1 1909
= 2604 2615
spec 65 17 2610
refl 2603
law 2618
subst 2616 2008 70 2617 2619
subst 2605 2606 77 2614 2620
* 5 108
+ 1859 59
= 2622 2623
spec 74 1 315
spec 73 17 2625
spec 2624 5 2626
subst 2602 2603 77 2621 2627
* 2597 1
* 1 2597
= 2629 2630
spec 66 18 315
spec 2631 1 2632
subst 2599 2600 77 2628 2633
gen 2634
gen 2635
gen 2636
mp 81 2596 2637
intro 2638
* 17 1635
* 17 171
+ 69 2641
= 2640 2642
imp 72 2643
all 2644
* 5 1403
+ 59 2519
= 2646 2647
ind 72
* 17 1405
= 2650 1
= 69 1
+ 59 0
+ 69 0
= 2654 2567
refl 2653
law 2656
subst 2655 0 2519 2534 2657
= 1 2654
add0 59
law 2660
subst 2659 2653 59 2661 2657
subst 2652 2653 2647 2658 2662
= 2650 70
refl 2646
law 2665
subst 2664 1403 1 1409 2666
subst 2651 59 2647 2663 2667
mp 2648 2649 2668
* 107 1649
= 2670 1
* 17 9
s 18
* 107 2673
= 2674 1
+ 68 17
* 107 18
+ 2677 107
= 2678 1
+ 71 17
+ 2540 143
+ 2681 107
= 2682 1
+ 70 17
+ 69 2684
+ 143 107
+ 2540 2686
+ 2540 1
= 2687 2688
* 107 6
= 1 2690
mulS 17 1
law 2692
refl 2641
law 2694
subst 2691 2641 2684 2693 2695
refl 2685
law 2697
subst 2689 2684 2641 2696 2698
+ 2681 1
+ 2540 2608
= 2700 2701
* 122 107
+ 2703 5
+ 2704 1
+ 2703 8
= 2705 2706
all 2707
spec 23 69 315
spec 2708 70 2709
spec 2702 17 2710
subst 2683 2685 2642 2699 2711
= 2678 462
refl 2676
law 2714
subst 2713 68 71 315 2715
subst 2679 2680 2642 2712 2716
mulS 17 8
law 2718
subst 2675 2676 2642 2717 2719
= 2670 2016
addS 5 1
law 2722
refl 2640
law 2724
subst 2721 1635 9 2723 2725
subst 2671 2672 2642 2720 2726
intro 2727
gen 2728
mp 2645 2669 2729
gen 2730
gen 2731
mp 75 2639 2732
intro 2733
= 2506 314
imp 65 2735
all 2736
= 2512 48
ind 65
= 2519 1
* 0 5
= 1 2741
spec 49 1 315
refl 48
law 2744
subst 2742 48 0 2743 2745
subst 2740 0 48 2746 2524
mp 2738 2739 2747
= 2556 1
= 2553 1
+ 64 5
* 6 17
= 1 2752
spec 62 1 315
spec 61 5 2754
refl 314
law 2756
subst 2753 314 2751 2755 2757
= 2553 42
refl 2551
law 2760
subst 2759 59 64 315 2761
subst 2750 2751 314 2758 2762
subst 2749 2551 314 2763 2559
intro 2764
gen 2765
mp 2737 2748 2766
gen 2767
mp 67 2734 2768
intro 2769
* 6 171
+ 2506 171
= 2771 2772
imp 61 2773
all 2774
+ 2512 0
= 1102 2776
ind 61
= 1106 1
+ 2519 0
= 1 2780
add0 2512
law 2782
refl 2776
law 2784
subst 2781 2776 2512 2783 2785
subst 2518 2512 2776 2786 2527
subst 2779 0 2776 2787 1110
mp 2777 2778 2788
* 154 6
= 2790 1
* 154 5
+ 2792 154
= 2793 1
+ 60 6
+ 69 5
+ 2796 154
= 2797 1
+ 60 5
s 2799
+ 2796 17
s 2801
= 2802 1
+ 2551 1
s 2804
+ 2553 5
s 2806
= 2807 1
+ 2551 171
+ 2553 6
= 2810 1637
refl 2809
law 2812
subst 2811 2551 2506 2562 2813
= 1 2810
addS 2551 1
law 2816
subst 2815 2809 2805 2817 2813
subst 2808 2809 2772 2814 2818
= 2802 171
+ 2796 1
+ 2567 5
= 2821 2822
+ 2540 5
+ 2824 1
+ 2688 5
= 2825 2826
all 2827
spec 29 59 315
spec 2828 1 2829
spec 2823 5 2830
refl 2800
law 2832
subst 2820 2799 2804 2831 2833
subst 2803 2805 2772 2819 2834
addS 60 5
law 2836
subst 2798 2800 2772 2835 2837
= 2793 1641
subst 2839 58 60 315 1251
subst 2794 2795 2772 2838 2840
mulS 6 1
law 2842
subst 2791 1249 2772 2841 2843
intro 2844
gen 2845
mp 2775 2789 2846
gen 2847
mp 63 2770 2848
intro 2849
* 51 171
= 2851 171
imp 56 2852
all 2853
* 51 0
= 2855 0
ind 56
mul0 51
law 2858
mp 2856 2857 2859
* 51 6
= 2861 1
+ 55 51
* 51 5
+ 2864 51
= 2865 1
+ 55 0
s 2867
+ 2864 0
s 2869
= 2870 1
s 55
s 2864
= 2873 171
refl 2872
law 2875
subst 2874 55 1 315 2876
= 2870 171
add0 55
law 2879
refl 2868
law 2881
subst 2878 2867 55 2880 2882
subst 2871 2872 171 2877 2883
addS 55 0
law 2885
subst 2866 2868 171 2884 2886
mulS 51 1
law 2888
subst 2862 2863 171 2887 2889
intro 2890
gen 2891
mp 2854 2860 2892
mp 57 2850 2893
intro 2894
* 5 51
= 2896 1
+ 2512 1
+ 2519 5
= 2899 1
= 2899 13
refl 2898
law 2902
subst 2901 2512 0 2524 2903
subst 2900 2 1 2492 2904
mulS 1 0
law 2906
subst 2897 2898 1 2905 2907
gen 2908
mp 54 2895 2909
intro 2910
* 0 171
= 2912 0
imp 49 2913
all 2914
* 0 0
= 2916 0
ind 49
mul0 0
law 2919
mp 2917 2918 2920
* 0 6
= 2922 1
+ 48 0
+ 2741 0
= 2925 1
add0 48
law 2927
subst 2926 48 0 315 2928
mulS 0 1
law 2930
subst 2923 2924 0 2929 2931
intro 2932
gen 2933
mp 2915 2921 2934
mp 50 2911 2935
intro 2936
= 108 25
imp 2938 458
= 123 8
= 122 5
imp 2940 2941
all 2942
spec 40 17 315
spec 2943 5 2944
spec 2939 1 2945
= 130 1
= 1752 1
spec 14 5 1398
subst 2948 13 8 2949 315
subst 2947 42 8 2950 1795
mp 36 2946 2951
intro 2952
gen 2953
gen 2954
gen 2955
mp 47 2937 2956
intro 2957
+ 17 171
= 2959 1635
imp 2960 37
imp 38 2961
all 2962
= 1405 1403
imp 2964 99
ind 38
subst 2482 1403 1 1409 315
subst 381 1405 1 2967 1658
intro 2968
mp 2965 2966 2969
= 1747 9
inj 25 8
law 2972
+ 107 6
= 2974 1
subst 2975 1635 9 2723 315
= 1 2974
addS 17 1
law 2978
refl 2959
law 2980
subst 2977 2959 1747 2979 2981
subst 1750 2959 9 2976 2982
mp 2971 2973 2983
mp 36 315 2984
intro 2985
intro 2986
gen 2987
mp 2963 2970 2988
gen 2989
gen 2990
mp 41 2958 2991
intro 2992
+ 107 18
= 2994 1
+ 2597 5
= 2996 1
+ 2290 1
+ 17 107
+ 2999 1
+ 17 108
= 3000 3001
spec 2268 17 2269
spec 3002 1 3003
= 2996 13
spec 1763 5 1764
refl 19
law 3007
subst 3005 18 2290 3006 3008
subst 2997 2998 31 3004 3009
= 1 2996
+ 2597 1
+ 107 25
= 3012 3013
= 2406 2311
all 3015
spec 23 17 315
spec 3016 5 3017
spec 3014 1 3018
subst 3011 19 20 3019 3008
subst 2995 19 31 3010 3020
gen 3021
gen 3022
gen 3023
mp 35 2993 3024
intro 3025
+ 17 13
+ 130 17
= 1 3028
spec 3016 1 3017
spec 2267 5 3030
refl 26
law 3032
subst 3029 26 3027 3031 3033
= 2994 108
refl 20
law 3036
subst 3035 8 13 1669 3037
subst 2995 3027 26 3034 3038
subst 2997 20 26 3039 3019
gen 3040
gen 3041
gen 3042
mp 30 3026 3043
intro 3044
+ 18 171
+ 17 1635
= 3046 3047
imp 21 3048
all 3049
+ 8 0
+ 5 1403
= 3051 3052
ind 21
+ 18 0
= 3055 1
= 18 25
= 1 1405
refl 1403
law 3059
subst 3058 1403 1 1409 3060
refl 8
law 3062
subst 3057 1 1403 3061 3063
add0 8
law 3065
subst 3056 8 3052 3064 3066
mp 3053 3054 3067
+ 2597 6
= 3069 1
s 19
s 2996
= 3072 1
s 20
s 2994
= 3075 1
+ 17 9
+ 107 2673
= 3078 108
= 1 1649
subst 3080 1635 9 2723 1716
refl 3077
law 3082
subst 3079 9 1635 3081 3083
= 1 3078
addS 17 8
law 3086
subst 3085 3077 3074 3087 3083
subst 3076 3077 3047 3084 3088
= 3072 171
refl 3071
law 3091
subst 3090 19 20 315 3092
subst 3073 3074 3047 3089 3093
addS 18 1
law 3095
subst 3070 3071 3047 3094 3096
intro 3097
gen 3098
mp 3050 3068 3099
gen 3100
gen 3101
mp 24 3045 3102
intro 3103
+ 171 5
= 1635 3105
imp 14 3106
all 3107
= 1403 2
ind 14
+ 0 5
= 1 3111
refl 2
law 3113
subst 3112 2 1 2492 3114
subst 2480 1 2 3115 1409
mp 3109 3110 3116
= 2673 1
s 13
+ 6 17
= 1 3120
spec 11 1 315
spec 10 5 3122
refl 3105
law 3124
subst 3121 3105 3119 3123 3125
= 2673 171
refl 9
law 3128
subst 3127 8 13 315 3129
subst 3118 3119 3105 3126 3130
subst 1650 9 3105 3131 2723
intro 3132
gen 3133
mp 3108 3117 3134
gen 3135
mp 16 3104 3136
intro 3137
+ 6 171
s 1635
= 3139 3140
imp 10 3141
all 3142
+ 171 0
= 3144 1404
ind 10
+ 6 0
= 3147 1
subst 1599 1 1403 3061 1624
add0 171
law 3150
subst 3148 171 1404 3149 3151
mp 3145 3146 3152
+ 154 6
= 3154 1
s 7
s 1651
= 3157 1
s 9
s 2673
= 3160 171
refl 3159
law 3162
subst 3161 9 1635 3081 3163
= 3157 171
refl 3156
law 3166
subst 3165 7 9 315 3167
subst 3158 3159 3140 3164 3168
addS 6 1
law 3170
subst 3155 3156 3140 3169 3171
intro 3172
gen 3173
mp 3143 3153 3174
gen 3175
mp 12 3138 3176
intro 3177
+ 0 171
= 3179 171
imp 3 3180
all 3181
+ 0 0
= 3183 0
ind 3
add0 0
law 3186
mp 3184 3185 3187
+ 0 6
= 3189 1
s 2
s 3111
= 3192 171
refl 3191
law 3194
subst 3193 2 1 315 3195
addS 0 1
law 3197
subst 3190 3191 171 3196 3198
intro 3199
gen 3200
mp 3182 3188 3201
mp 4 3178 3202"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ ((Nat.succ n2) * n1)) * n4) + n3) = n0) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ ((Nat.succ n2) * n1)) * n5) + n4) = n0) → False)) → False) → False)) → False) → (n3 = n4))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, ((((Nat.succ ((Nat.succ n2) * n1)) * n4) + n3) = n0))) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, ((((Nat.succ ((Nat.succ n2) * n1)) * n5) + n4) = n0))) → (n3 = n4)))))))) :=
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
