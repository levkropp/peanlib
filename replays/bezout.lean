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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
v n6
* 28 3
v n5
* 30 9
+ 29 31
* 28 0
* 30 1
+ 33 34
+ 35 14
= 32 36
imp 37 5
all 38
imp 39 5
imp 40 5
all 41
imp 42 5
imp 43 5
all 44
imp 45 5
imp 46 5
all 47
imp 48 5
imp 27 49
all 50
all 51
all 52"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 51 1
= 218 5
imp 219 86
all 220
imp 221 86
= 25 66
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 67 5
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 48 5
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
= 56 17
imp 244 86
all 245
imp 246 86
imp 247 106
imp 233 248
all 249
all 250
= 67 129
imp 252 86
all 253
imp 254 86
= 67 114
imp 256 86
all 257
imp 258 86
v n5
= 56 260
imp 261 86
all 262
imp 263 86
= 56 129
imp 265 86
all 266
imp 267 86
= 56 114
imp 269 86
all 270
imp 271 86
imp 268 272
imp 264 273
all 274
imp 275 86
imp 259 276
imp 277 86
imp 278 86
imp 255 279
imp 280 86
imp 268 247
imp 264 282
all 283
imp 284 86
imp 272 285
imp 286 86
imp 287 86
imp 268 288
imp 289 86
imp 290 106
imp 281 291
all 292
all 293
all 294
all 295
= 8 0
imp 297 86
all 298
imp 299 86
imp 300 193
all 301
imp 247 247
imp 94 303
all 304
imp 305 86
imp 89 306
imp 307 86
imp 308 86
imp 94 309
imp 310 86
all 311
imp 222 199
all 313
= 218 6
imp 315 86
all 316
imp 317 86
all 318
s 114
= 7 320
imp 321 86
all 322
imp 323 86
* 320 1
+ 325 5
= 326 17
imp 327 86
all 328
imp 329 86
imp 330 86
imp 324 331
imp 332 86
imp 333 86
all 334
imp 335 86
all 336
all 337
= 7 114
imp 339 86
all 340
imp 341 86
+ 66 1
= 343 114
imp 344 86
imp 342 345
imp 346 86
imp 347 86
all 348
imp 349 86
imp 350 86
all 351
imp 352 86
imp 222 353
all 354
all 355
= 17 0
= 1 114
imp 357 358
= 218 114
imp 360 86
all 361
imp 362 86
* 114 1
+ 364 5
= 365 129
imp 366 86
all 367
imp 368 86
imp 369 86
imp 342 370
imp 371 86
imp 363 372
imp 373 86
imp 359 374
imp 375 86
imp 347 376
all 377
all 378
all 379
all 380
= 5 0
= 1 17
imp 382 383
= 218 17
imp 385 86
all 386
imp 387 86
= 7 17
imp 389 86
all 390
imp 391 86
+ 67 5
= 393 114
imp 394 86
all 395
imp 396 86
imp 397 86
imp 392 398
imp 399 86
imp 388 400
imp 401 86
imp 384 402
imp 403 86
imp 404 86
all 405
imp 406 86
all 407
all 408
imp 175 110
all 410
all 411
= 364 17
imp 413 86
all 414
imp 415 86
= 364 18
imp 417 86
all 418
imp 419 86
= 364 5
imp 421 86
all 422
imp 423 86
imp 420 424
imp 416 425
all 426
all 427
all 428
imp 420 416
imp 424 430
all 431
all 432
all 433
+ 17 150
+ 0 364
= 435 436
imp 437 86
all 438
imp 439 86
imp 440 86
all 441
imp 442 86
imp 443 233
all 444
all 445
* 260 5
+ 129 447
* 260 1
+ 114 449
= 448 450
imp 451 86
all 452
imp 453 86
imp 454 86
all 455
imp 456 86
+ 114 447
+ 17 449
= 458 459
imp 460 86
all 461
imp 462 86
imp 463 86
all 464
imp 465 86
= 448 459
imp 467 86
all 468
imp 469 86
imp 470 86
all 471
imp 472 86
imp 466 473
imp 457 474
all 475
all 476
all 477
all 478
* 129 5
+ 114 480
* 129 1
+ 17 482
= 481 483
imp 484 86
all 485
imp 486 86
imp 487 86
all 488
imp 489 86
+ 17 480
+ 114 482
= 491 492
imp 493 86
all 494
imp 495 86
imp 496 86
all 497
imp 498 86
imp 490 499
all 500
all 501
all 502
= 482 114
imp 504 86
all 505
imp 506 86
imp 490 466
imp 507 508
all 509
all 510
all 511
all 512
imp 233 443
all 514
all 515
imp 264 247
imp 268 517
all 518
imp 519 86
imp 268 520
imp 521 86
imp 522 86
imp 272 523
imp 524 86
imp 272 517
all 526
imp 527 86
imp 268 528
imp 529 86
imp 530 86
imp 247 531
imp 532 86
imp 525 533
imp 457 534
all 535
all 536
all 537
all 538
imp 357 382
= 7 129
imp 541 86
all 542
imp 543 86
* 114 17
+ 545 1
= 546 129
imp 547 86
imp 544 548
imp 549 86
imp 550 86
all 551
imp 552 86
imp 363 553
imp 554 86
imp 540 555
imp 556 86
imp 347 557
all 558
all 559
all 560
all 561
imp 382 193
imp 388 350
imp 564 86
imp 563 565
imp 566 86
imp 567 86
all 568
imp 569 86
all 570
all 571
imp 202 392
all 573
all 574
s 129
+ 576 1
s 260
= 577 578
imp 579 86
all 580
imp 581 86
* 576 5
+ 583 114
= 584 260
* 576 1
+ 586 17
= 587 260
imp 588 206
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
+ 320 1
= 598 260
imp 599 86
all 600
imp 601 86
* 129 114
+ 603 17
= 604 260
imp 605 86
imp 602 606
imp 607 86
= 7 260
imp 609 86
all 610
imp 611 86
+ 480 1
= 613 260
imp 614 86
imp 612 615
imp 616 86
= 114 5
= 17 1
imp 619 86
imp 618 620
imp 621 86
imp 617 622
imp 608 623
all 624
all 625
all 626
all 627
all 628
all 629
imp 376 347
imp 557 631
imp 363 632
all 633
all 634
all 635
all 636
imp 376 344
imp 557 638
all 639
all 640
all 641
all 642
+ 129 364
= 435 644
imp 645 86
all 646
imp 647 86
imp 648 86
all 649
imp 650 86
imp 404 651
all 652
all 653
all 654
imp 272 247
imp 268 656
all 657
imp 658 86
imp 247 659
imp 660 86
imp 661 86
imp 272 662
imp 663 86
imp 272 282
all 665
imp 666 86
imp 272 667
imp 668 86
imp 669 86
imp 247 670
imp 671 86
imp 664 672
all 673
all 674
all 675
v n8
* 677 260
+ 678 129
v n7
= 679 680
* 677 17
+ 603 682
* 677 1
+ 480 684
v n6
+ 685 686
= 683 687
+ 17 447
* 677 689
* 680 114
+ 690 691
* 260 114
+ 1 693
* 677 694
* 680 5
+ 695 696
+ 697 686
= 692 698
imp 688 699
imp 681 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
all 708
all 709
= 115 129
imp 711 86
all 712
imp 713 86
* 686 114
* 260 17
+ 715 716
* 686 5
+ 718 449
+ 719 129
= 717 720
imp 721 86
all 722
imp 723 86
imp 724 86
all 725
imp 726 86
imp 727 86
all 728
imp 729 86
imp 730 86
all 731
imp 732 86
imp 664 733
imp 714 734
all 735
all 736
all 737
all 738
= 115 114
imp 740 86
all 741
imp 742 86
= 130 129
imp 744 86
all 745
imp 746 86
* 686 17
+ 691 748
* 686 1
+ 696 750
+ 751 129
= 749 752
imp 753 86
all 754
imp 755 86
imp 756 86
all 757
imp 758 86
imp 759 86
all 760
imp 761 86
imp 762 86
all 763
imp 764 86
imp 290 765
imp 747 766
+ 260 1
= 768 260
imp 769 86
all 770
imp 771 86
= 56 686
imp 773 86
all 774
imp 775 86
imp 776 656
all 777
imp 778 86
imp 247 779
imp 780 86
imp 781 86
imp 264 782
imp 783 86
* 677 114
+ 785 716
* 677 5
+ 787 449
+ 788 129
= 786 789
imp 790 86
all 791
imp 792 86
imp 793 86
all 794
imp 795 86
imp 796 86
all 797
imp 798 86
imp 799 86
all 800
imp 801 86
imp 784 802
imp 772 803
all 804
= 115 686
imp 806 86
all 807
imp 808 86
imp 809 734
all 810
all 811
hyp
spec 738 17 813
spec 812 17 814
spec 805 5 815
spec 767 1 816
spec 99 17 813
mp 743 817 818
mp 664 819 813
intro 820
gen 821
gen 822
gen 823
intro 824
= 115 576
imp 826 86
all 827
imp 828 86
imp 829 734
all 830
all 831
all 832
imp 738 833
all 834
= 115 0
imp 836 86
all 837
imp 838 86
imp 839 734
all 840
all 841
all 842
ind 738
* 260 0
+ 845 148
+ 447 482
+ 847 114
= 846 848
imp 849 86
all 850
imp 851 86
imp 852 86
all 853
imp 854 86
imp 855 86
all 856
imp 857 86
spec 731 0 813
* 129 0
* 114 51
+ 860 861
+ 480 364
+ 863 17
= 862 864
imp 865 86
all 866
imp 867 86
imp 868 86
all 869
imp 870 86
spec 856 51 813
* 114 0
* 17 51
+ 873 874
+ 873 67
+ 876 5
= 875 877
imp 878 86
all 879
imp 880 86
spec 869 0 813
* 17 0
* 5 51
+ 883 884
* 5 0
+ 883 886
+ 887 1
= 885 888
spec 879 0 813
+ 873 883
+ 891 1
= 875 892
= 1 5
= 67 17
imp 895 86
all 896
imp 897 86
imp 272 272
imp 268 899
all 900
imp 901 86
imp 898 902
imp 903 86
imp 904 86
imp 259 905
imp 906 86
= 67 260
imp 908 86
all 909
imp 910 86
imp 264 272
imp 776 912
all 913
imp 914 86
imp 255 915
imp 916 86
imp 917 86
imp 911 918
imp 919 86
imp 776 517
all 921
imp 922 86
imp 268 923
imp 924 86
imp 925 86
imp 264 926
imp 927 86
imp 928 106
imp 920 929
all 930
= 67 686
imp 932 86
all 933
imp 934 86
= 56 680
imp 936 86
all 937
imp 938 86
imp 939 273
all 940
imp 941 86
imp 259 942
imp 943 86
imp 944 86
imp 935 945
imp 946 86
imp 939 282
all 948
imp 949 86
imp 272 950
imp 951 86
imp 952 86
imp 776 953
imp 954 86
imp 955 106
imp 947 956
all 957
all 958
spec 295 17 813
spec 959 5 960
spec 931 1 961
spec 292 5 962
mp 664 963 813
= 364 114
imp 965 86
all 966
imp 967 86
imp 268 268
imp 247 969
all 970
imp 971 86
imp 968 972
imp 973 86
imp 974 86
imp 424 975
imp 976 86
spec 301 17 813
mp 839 978 813
refl 17
law 980
subst 358 17 0 979 981
spec 311 5 813
subst 977 0 17 982 983
mp 907 964 984
refl 1
law 986
subst 894 1 5 985 987
= 875 1
+ 887 5
+ 891 17
= 1 991
= 991 1
+ 0 5
spec 3 5 813
= 991 42
= 891 1
+ 0 0
add0 0
law 999
+ 0 886
+ 0 883
= 1002 2
mul0 5
law 1004
refl 1001
law 1006
subst 1003 886 0 1005 1007
+ 1 883
= 891 1009
mul0 17
law 1011
refl 887
law 1013
subst 1010 883 0 1012 1014
subst 997 1001 998 1008 1015
subst 997 998 0 1000 1016
refl 990
law 1018
subst 996 887 0 1017 1019
subst 993 994 5 995 1020
subst 992 990 5 1021 1019
+ 0 884
+ 0 874
= 1024 2
spec 53 5 813
refl 1023
law 1027
subst 1025 884 5 1026 1028
+ 1 874
= 875 1030
refl 885
law 1032
subst 1031 883 0 1012 1033
subst 989 1023 994 1029 1034
subst 989 994 5 995 1035
subst 989 5 990 1022 1036
subst 893 5 1 988 1037
mp 889 890 1038
intro 1039
mp 881 882 1040
intro 1041
mp 871 872 1042
intro 1043
mp 858 859 1044
intro 1045
intro 1046
intro 1047
gen 1048
gen 1049
gen 1050
mp 843 844 1051
imp 357 86
= 114 0
imp 1054 383
= 218 129
imp 1056 86
all 1057
imp 1058 86
+ 482 5
= 1060 114
imp 1061 86
all 1062
imp 1063 86
imp 1064 86
imp 544 1065
imp 1066 86
imp 1059 1067
imp 1068 86
imp 1055 1069
imp 1070 86
imp 1071 86
all 1072
imp 382 358
= 393 129
imp 1075 86
all 1076
imp 1077 86
imp 1078 86
imp 392 1079
imp 1080 86
imp 388 1081
imp 1082 86
imp 1074 1083
imp 1084 86
imp 1085 86
all 1086
imp 1087 86
spec 408 5 813
spec 1088 17 1089
+ 751 260
= 749 1091
imp 1092 86
all 1093
imp 1094 86
imp 1095 86
all 1096
imp 1097 86
imp 1098 86
all 1099
imp 1100 86
imp 1101 86
all 1102
imp 1103 86
* 680 17
+ 785 1105
* 680 1
+ 787 1107
+ 1108 686
= 1106 1109
imp 1110 86
all 1111
imp 1112 86
imp 1113 86
all 1114
imp 1115 86
imp 1116 86
all 1117
imp 1118 86
imp 1119 86
all 1120
imp 1121 86
= 171 260
imp 1123 86
all 1124
imp 1125 86
imp 1126 1062
imp 1127 86
+ 693 682
+ 447 684
+ 1130 686
= 1129 1131
imp 1132 86
all 1133
imp 1134 86
imp 1135 86
all 1136
imp 1137 86
imp 1138 86
all 1139
imp 1140 86
imp 1141 86
all 1142
= 364 260
imp 1144 86
all 1145
imp 1146 86
imp 776 268
imp 272 1148
all 1149
imp 1150 86
imp 1147 1151
imp 1152 86
imp 1153 86
imp 416 1154
imp 1155 86
= 25 686
imp 1157 86
all 1158
imp 1159 86
= 115 680
imp 1161 86
all 1162
imp 1163 86
imp 939 247
imp 268 1165
all 1166
imp 1167 86
imp 776 1168
imp 1169 86
imp 1170 86
imp 272 1171
imp 1172 86
v n9
* 1174 17
+ 715 1175
* 1174 1
+ 718 1177
+ 1178 129
= 1176 1179
imp 1180 86
all 1181
imp 1182 86
imp 1183 86
all 1184
imp 1185 86
imp 1186 86
all 1187
imp 1188 86
imp 1189 86
all 1190
imp 1191 86
imp 1173 1192
imp 1164 1193
= 130 677
imp 1195 86
all 1196
imp 1197 86
imp 264 656
all 1199
imp 1200 86
imp 247 1201
imp 1202 86
imp 1203 86
imp 268 1204
imp 1205 86
+ 691 716
+ 696 449
+ 1208 129
= 1207 1209
imp 1210 86
all 1211
imp 1212 86
imp 1213 86
all 1214
imp 1215 86
imp 1216 86
all 1217
imp 1218 86
imp 1219 86
all 1220
imp 1221 86
imp 1206 1222
imp 1198 1223
all 1224
= 115 1174
imp 1226 86
all 1227
imp 1228 86
imp 1229 734
all 1230
all 1231
spec 1232 5 813
spec 1225 129 1233
spec 1194 17 1234
s 686
= 171 1236
imp 1237 86
all 1238
imp 1239 86
= 598 6
imp 1241 86
all 1242
imp 1243 86
imp 1244 123
spec 411 5 813
spec 1245 260 1246
= 768 1236
imp 1248 86
all 1249
imp 1250 86
= 598 686
imp 1252 86
all 1253
imp 1254 86
+ 686 1
= 1256 5
imp 1257 86
all 1258
imp 1259 86
= 598 5
imp 1261 86
all 1262
imp 1263 86
imp 1260 1264
imp 1255 1265
= 577 17
imp 1267 86
all 1268
imp 1269 86
= 577 5
imp 1271 86
all 1272
imp 1273 86
imp 110 1274
imp 1270 1275
all 1276
spec 127 6 813
spec 1277 129 1278
spec 1266 578 1279
mp 1126 1280 813
mp 1251 1281 813
mp 1240 1247 1282
mp 1160 1235 1283
= 364 129
imp 1285 86
all 1286
imp 1287 86
imp 264 1148
all 1289
imp 1290 86
imp 1147 1291
imp 1292 86
imp 1293 86
imp 1288 1294
imp 1295 86
+ 260 718
+ 114 750
= 1297 1298
imp 1299 86
all 1300
imp 1301 86
imp 1302 86
all 1303
imp 1304 86
+ 686 696
+ 129 1107
= 1306 1307
imp 1308 86
all 1309
imp 1310 86
imp 1311 86
all 1312
imp 1313 86
imp 776 1165
all 1315
imp 1316 86
imp 776 1317
imp 1318 86
imp 1319 86
imp 264 1320
imp 1321 86
imp 1322 1173
imp 1314 1323
+ 680 787
+ 114 684
= 1325 1326
imp 1327 86
all 1328
imp 1329 86
imp 1330 86
all 1331
imp 1332 86
= 56 677
imp 1334 86
all 1335
imp 1336 86
imp 1337 247
imp 939 1338
all 1339
imp 1340 86
imp 939 1341
imp 1342 86
imp 1343 86
imp 776 1344
imp 1345 86
imp 272 1338
all 1347
imp 1348 86
imp 939 1349
imp 1350 86
imp 1351 86
imp 247 1352
imp 1353 86
imp 1346 1354
imp 1333 1355
all 1356
* 1174 5
+ 129 1358
+ 114 1177
= 1359 1360
imp 1361 86
all 1362
imp 1363 86
imp 1364 86
all 1365
imp 1366 86
= 56 1174
imp 1368 86
all 1369
imp 1370 86
imp 1371 247
imp 268 1372
all 1373
imp 1374 86
imp 1337 1375
imp 1376 86
imp 1377 86
imp 272 1378
imp 1379 86
imp 272 1372
all 1381
imp 1382 86
imp 1337 1383
imp 1384 86
imp 1385 86
imp 247 1386
imp 1387 86
imp 1380 1388
imp 1367 1389
all 1390
all 1391
spec 538 129 813
spec 1392 114 1393
spec 1357 5 1394
spec 1324 17 1395
+ 114 718
+ 260 750
= 1397 1398
imp 1399 86
all 1400
imp 1401 86
imp 1402 86
all 1403
imp 1404 86
+ 129 696
+ 17 1107
= 1406 1407
imp 1408 86
all 1409
imp 1410 86
imp 1411 86
all 1412
imp 1413 86
+ 17 696
= 1415 1307
imp 1416 86
all 1417
imp 1418 86
imp 1419 86
all 1420
imp 1421 86
imp 1414 1422
+ 114 787
+ 17 684
= 1424 1425
imp 1426 86
all 1427
imp 1428 86
imp 1429 86
all 1430
imp 1431 86
+ 17 787
= 1433 1326
imp 1434 86
all 1435
imp 1436 86
imp 1437 86
all 1438
imp 1439 86
imp 1432 1440
all 1441
spec 502 129 813
spec 1442 5 1443
spec 1423 114 1444
= 129 0
= 5 114
imp 1446 1447
= 218 260
imp 1449 86
all 1450
imp 1451 86
+ 449 17
= 1453 129
imp 1454 86
all 1455
imp 1456 86
imp 1457 86
imp 1126 1458
imp 1459 86
imp 1452 1460
imp 1461 86
imp 1448 1462
imp 1463 86
= 260 0
= 1 129
imp 1465 1466
= 218 686
imp 1468 86
all 1469
imp 1470 86
= 7 686
imp 1472 86
all 1473
imp 1474 86
+ 750 5
= 1476 260
imp 1477 86
all 1478
imp 1479 86
imp 1480 86
imp 1475 1481
imp 1482 86
imp 1471 1483
imp 1484 86
imp 1467 1485
imp 1486 86
+ 686 1107
= 1415 1488
imp 1489 86
all 1490
imp 1491 86
imp 1492 86
all 1493
imp 1494 86
imp 1487 1495
= 1 260
imp 382 1497
= 393 686
imp 1499 86
all 1500
imp 1501 86
imp 1502 86
imp 392 1503
imp 1504 86
imp 388 1505
imp 1506 86
imp 1498 1507
imp 1508 86
+ 680 364
= 435 1510
imp 1511 86
all 1512
imp 1513 86
imp 1514 86
all 1515
imp 1516 86
imp 1509 1517
all 1518
spec 654 114 813
spec 1519 129 1520
spec 1496 5 1521
mp 1464 1522 813
mp 1405 1445 1523
mp 1305 1396 1524
imp 264 268
imp 776 1526
all 1527
imp 1528 86
imp 1288 1529
imp 1530 86
imp 1531 86
imp 1147 1532
imp 1533 86
imp 776 247
imp 939 1535
all 1536
imp 1537 86
imp 264 1538
imp 1539 86
imp 1540 86
imp 776 1541
imp 1542 86
imp 1543 1322
imp 1337 656
all 1545
imp 1546 86
imp 247 1547
imp 1548 86
imp 1549 86
imp 939 1550
imp 1551 86
imp 1552 1354
all 1553
spec 675 129 813
spec 1554 114 1555
spec 1544 17 1556
mp 1534 1557 813
mp 1296 1525 1558
mp 1156 1284 1559
* 1174 114
+ 1561 682
+ 1358 684
+ 1563 680
= 1562 1564
imp 1565 86
all 1566
imp 1567 86
imp 1568 86
all 1569
imp 1570 86
imp 1571 86
all 1572
imp 1573 86
imp 1574 86
all 1575
imp 1576 86
v n10
* 1578 114
+ 1579 1175
* 1578 5
+ 1581 1177
+ 1582 677
= 1580 1583
imp 1584 86
all 1585
imp 1586 86
imp 1587 86
all 1588
imp 1589 86
imp 1590 86
all 1591
imp 1592 86
imp 1593 86
all 1594
imp 1595 86
v n11
* 1597 114
* 1578 17
+ 1598 1599
* 1597 5
* 1578 1
+ 1601 1602
+ 1603 1174
= 1600 1604
imp 1605 86
all 1606
imp 1607 86
imp 1608 86
all 1609
imp 1610 86
imp 1611 86
all 1612
imp 1613 86
imp 1614 86
all 1615
imp 1616 86
v n12
* 1618 114
* 1597 17
+ 1619 1620
* 1618 5
* 1597 1
+ 1622 1623
+ 1624 1578
= 1621 1625
imp 1626 86
all 1627
imp 1628 86
imp 1629 86
all 1630
imp 1631 86
imp 1632 86
all 1633
imp 1634 86
imp 1635 86
all 1636
imp 1637 86
* 680 129
+ 260 1639
* 1597 1640
+ 1641 1599
= 1642 1604
imp 1643 86
all 1644
imp 1645 86
imp 1646 86
all 1647
imp 1648 86
imp 1649 86
all 1650
imp 1651 86
spec 1636 491 813
+ 129 715
* 1578 1654
* 1174 260
+ 1655 1656
= 1657 1583
imp 1658 86
all 1659
imp 1660 86
imp 1661 86
all 1662
imp 1663 86
spec 1650 114 813
+ 114 716
* 1174 1666
* 677 129
+ 1667 1668
* 260 129
+ 5 1670
* 1174 1671
+ 1672 684
+ 1673 680
= 1669 1674
imp 1675 86
all 1676
imp 1677 86
+ 1 603
spec 1662 1679 813
* 677 491
+ 1681 691
* 677 1679
+ 1683 696
+ 1684 686
= 1682 1685
spec 1676 5 813
+ 1668 260
= 1688 680
+ 1656 686
= 1690 677
* 686 129
+ 1692 1561
+ 748 1177
+ 1694 680
= 1693 1695
+ 1 1670
* 1174 1697
+ 1698 682
+ 1699 680
= 1669 1700
imp 1696 1701
imp 1691 1702
* 1578 686
+ 1704 680
= 1705 1174
* 680 260
* 1578 129
+ 1707 1708
+ 696 1602
+ 1710 677
= 1709 1711
+ 129 718
* 1578 1713
+ 1714 1656
* 686 260
+ 1 1716
* 1578 1717
+ 1718 1358
+ 1719 677
= 1715 1720
imp 1712 1721
imp 1706 1722
all 1723
* 1597 680
+ 1725 677
= 1726 1578
* 677 686
+ 1728 1620
+ 787 1623
+ 1730 1174
= 1729 1731
* 1597 1415
+ 1733 1704
* 680 686
+ 1 1735
* 1597 1736
+ 1737 1581
+ 1738 1174
= 1734 1739
imp 1732 1740
imp 1727 1741
all 1742
all 1743
* 1618 677
+ 1745 1174
= 1746 1597
* 1618 17
+ 1561 1748
* 1618 1
+ 1358 1750
+ 1751 1578
= 1749 1752
* 1618 1433
+ 1754 1598
+ 1 785
* 1618 1756
+ 1757 1601
+ 1758 1578
= 1755 1759
imp 1753 1760
imp 1747 1761
all 1762
all 1763
all 1764
v n13
* 1766 1174
+ 1767 129
= 1768 1618
* 1766 17
+ 603 1770
* 1766 1
+ 480 1772
+ 1773 1597
= 1771 1774
+ 17 1358
* 1766 1776
+ 1777 1619
+ 1 1561
* 1766 1779
+ 1780 1622
+ 1781 1597
= 1778 1782
imp 1775 1783
imp 1769 1784
all 1785
all 1786
all 1787
all 1788
v n14
* 1790 260
+ 1791 129
= 1792 1766
* 1790 17
+ 603 1794
* 1790 1
+ 480 1796
+ 1797 1618
= 1795 1798
* 1790 689
* 1766 114
+ 1800 1801
* 1790 694
* 1766 5
+ 1803 1804
+ 1805 1618
= 1802 1806
imp 1799 1807
imp 1793 1808
all 1809
all 1810
all 1811
all 1812
all 1813
v n15
* 1815 260
+ 1816 129
= 1817 1790
* 1815 17
+ 603 1819
* 1815 1
+ 480 1821
+ 1822 686
= 1820 1823
* 1815 689
* 1790 114
+ 1825 1826
* 1815 694
* 1790 5
+ 1828 1829
+ 1830 686
= 1827 1831
imp 1824 1832
imp 1818 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
v n16
* 1841 260
+ 1842 129
= 1843 680
* 1841 17
+ 603 1845
* 1841 1
+ 480 1847
+ 1848 686
= 1846 1849
* 1841 689
+ 1851 691
* 1841 694
+ 1853 696
+ 1854 686
= 1852 1855
imp 1850 1856
imp 1844 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
spec 709 677 813
spec 1865 680 1866
spec 1840 686 1867
spec 1814 129 1868
spec 1789 260 1869
spec 1765 114 1870
spec 1744 17 1871
spec 1724 5 1872
spec 1703 1 1873
mp 1689 1874 813
mp 1132 1875 813
mp 1686 1687 1876
intro 1877
mp 1678 1680 1878
intro 1879
mp 1664 1665 1880
intro 1881
mp 1652 1653 1882
intro 1883
mp 1638 813 1884
intro 1885
gen 1886
mp 1134 813 1887
intro 1888
dne 1889
mp 1617 813 1890
intro 1891
gen 1892
mp 1137 813 1893
intro 1894
dne 1895
mp 1596 813 1896
intro 1897
gen 1898
mp 1140 813 1899
intro 1900
dne 1901
mp 1577 813 1902
intro 1903
gen 1904
mp 1143 1560 1905
intro 1906
dne 1907
intro 1908
mp 1126 813 813
mp 1061 1910 813
intro 1911
mp 1128 1909 1912
mp 1122 813 1913
intro 1914
gen 1915
mp 1063 813 1916
intro 1917
dne 1918
intro 1919
mp 1064 813 813
intro 1921
intro 1922
mp 1066 813 1923
intro 1924
dne 1925
mp 1064 1920 1926
intro 1927
mp 544 813 813
intro 1929
intro 1930
mp 1066 813 1931
intro 1932
dne 1933
mp 544 1928 1934
intro 1935
mp 1068 813 813
intro 1937
intro 1938
mp 1070 813 1939
intro 1940
dne 1941
= 0 114
imp 1943 86
= 2 129
imp 1945 86
all 1946
imp 1947 86
= 0 1
imp 1949 86
imp 1950 222
imp 104 1951
spec 212 0 813
spec 1952 114 1953
spec 104 114 813
mp 1948 1954 1955
refl 0
law 1957
subst 193 0 114 813 1958
mp 1054 813 1959
intro 1960
mp 1944 1956 1961
mp 1059 1942 1962
mp 1067 1936 1963
mp 1104 813 1964
intro 1965
gen 1966
mp 1073 1090 1967
intro 1968
dne 1969
mp 733 813 1970
intro 1971
subst 358 17 0 813 981
subst 977 0 17 1973 983
mp 907 964 1974
subst 894 1 5 1975 987
subst 893 5 1 1976 1037
mp 889 890 1977
intro 1978
mp 881 882 1979
intro 1980
mp 871 872 1981
intro 1982
mp 858 859 1983
intro 1984
mp 733 813 1985
intro 1986
mp 1053 1972 1987
intro 1988
dne 1989
intro 1990
intro 1991
gen 1992
gen 1993
gen 1994
intro 1995
gen 1996
mp 835 1052 1997
mp 739 825 1998
intro 1999
+ 114 748
* 1174 2001
* 1 129
+ 2002 2003
+ 5 1692
* 1174 2005
* 1 17
+ 2006 2007
+ 2008 680
= 2004 2009
= 1 677
* 1174 686
+ 2012 260
= 1 2013
refl 679
law 2015
subst 2014 679 680 813 2016
refl 680
law 2018
subst 2011 680 679 2017 2019
* 2013 129
+ 2002 2021
= 2022 1
* 678 137
+ 683 2024
* 679 5
+ 695 2026
+ 2027 686
+ 1670 1561
* 2012 135
+ 2029 2030
= 2031 1
+ 687 2024
+ 716 1358
+ 2034 680
+ 2035 2030
= 2036 1
* 1 677
* 5 129
* 260 677
* 5 2040
* 114 2040
+ 2042 686
+ 2041 2043
+ 2039 2044
+ 2038 2045
* 2013 17
+ 2006 2047
+ 2048 680
= 1 2049
= 2049 1
+ 2041 2042
+ 2039 2052
+ 2038 2053
+ 2054 686
* 5 1174
* 17 260
* 686 1174
* 17 2058
* 129 2058
+ 2059 2060
+ 2057 2061
+ 2056 2062
+ 2063 680
= 2064 1
+ 2053 686
+ 2038 2066
+ 2062 680
+ 2056 2068
+ 2056 1
= 2069 2070
= 2068 1
+ 2052 686
+ 2039 2073
+ 2061 680
+ 2057 2075
+ 2057 1
= 2076 2077
+ 2061 1
+ 2060 1
+ 2059 2080
= 2079 2081
* 680 1578
* 114 2083
+ 2084 5
+ 2085 1
+ 2084 8
= 2086 2087
all 2088
spec 23 2041 813
spec 2089 2042 2090
spec 2082 686 2091
refl 2074
law 2093
subst 2078 2073 2044 2092 2094
+ 2062 1
+ 2057 2079
= 2096 2097
* 114 686
+ 2099 5
+ 2100 1
+ 2099 8
= 2101 2102
all 2103
spec 23 2039 813
spec 2104 2052 2105
spec 2098 686 2106
subst 2072 2074 2045 2095 2107
refl 2067
law 2109
subst 2071 2066 2045 2108 2110
+ 2063 1
+ 2056 2096
= 2112 2113
* 17 1578
+ 2115 5
+ 2116 1
+ 2115 8
= 2117 2118
all 2119
spec 23 2038 813
spec 2120 2053 2121
spec 2114 686 2122
subst 2065 2067 2046 2111 2123
+ 1 680
= 2049 2125
= 2048 1
+ 2038 2042
+ 2039 2041
+ 2128 2129
+ 2056 2060
+ 2057 2059
+ 2131 2132
= 2133 1
+ 2042 2129
+ 2038 2135
+ 2060 2132
+ 2056 2137
= 2138 2070
= 2137 1
+ 2042 2041
+ 2039 2141
+ 2060 2059
+ 2057 2143
= 2144 2077
+ 1 2060
= 2080 2146
spec 15 2042 813
spec 2147 2041 2148
refl 2142
law 2150
subst 2145 2141 2052 2149 2151
+ 2060 2077
+ 2057 2080
= 2153 2154
* 260 2083
+ 2156 8
+ 2156 1
+ 5 2158
= 2157 2159
all 2160
spec 34 2042 813
spec 2161 2039 2162
spec 2155 2041 2163
subst 2140 2142 2053 2152 2164
refl 2136
law 2166
subst 2139 2135 2053 2165 2167
+ 2131 1
+ 2056 2080
= 2169 2170
spec 2120 2042 2121
spec 2171 2129 2172
subst 2134 2136 2054 2168 2173
+ 2128 2026
+ 2131 2047
= 2176 2169
= 2047 1
+ 129 2040
* 2179 5
+ 260 2058
* 2181 17
= 2182 1
* 2040 5
+ 480 2184
* 2058 17
+ 716 2186
= 2187 1
+ 2039 2184
+ 2057 2186
= 2190 2077
= 2186 1
* 5 677
* 260 2193
* 17 1174
* 686 2195
= 2196 1
* 5 260
* 2198 677
* 17 686
* 2200 1
* 17 750
= 2201 2202
* 150 1
* 114 56
= 2204 2205
all 2206
spec 83 5 813
spec 2207 260 2208
spec 2203 677 2209
* 447 677
* 748 1174
* 1 1174
= 2212 2213
* 1 686
= 750 2215
spec 63 260 813
spec 2216 5 2217
refl 2211
law 2219
subst 2214 447 2198 2218 2220
= 1 2212
* 748 1
* 686 67
= 2223 2224
* 696 1
* 680 56
= 2226 2227
all 2228
spec 83 260 813
spec 2229 5 2230
spec 2225 677 2231
subst 2222 2211 2194 2232 2220
subst 2197 2211 2199 2221 2233
subst 2197 2199 2041 2210 2234
* 260 787
* 686 1175
= 2237 750
= 1177 2213
spec 63 677 813
spec 2239 5 2240
refl 2236
law 2242
subst 2238 787 2193 2241 2243
* 2058 1
* 686 1177
= 2245 2246
spec 2229 677 2230
spec 2247 5 2248
subst 2192 2236 2194 2244 2249
subst 2192 2194 2041 2235 2250
refl 2189
law 2252
subst 2191 2184 2041 2251 2253
+ 1 2186
= 2187 2255
* 1 260
= 449 2257
spec 63 129 813
spec 2258 5 2259
refl 2185
law 2261
subst 2256 480 2039 2260 2262
subst 2188 2189 2129 2254 2263
* 2181 1
+ 449 2245
= 2265 2266
+ 686 5
* 2268 1
+ 750 56
= 2269 2270
all 2271
spec 77 129 813
spec 2272 2040 2273
spec 2267 5 2274
subst 2183 2185 2129 2264 2275
= 2047 2007
= 2013 1
+ 2040 129
+ 2058 1
+ 1 2058
= 2280 2281
spec 15 2040 813
spec 2282 129 2283
+ 1 260
= 2013 2285
spec 2239 260 2240
subst 2286 678 2040 2287 2016
subst 2278 2279 2179 2284 2288
refl 2026
law 2290
subst 2277 679 2179 2289 2291
subst 2178 2180 2129 2276 2292
refl 2175
law 2294
subst 2177 2026 2129 2293 2295
+ 1 2047
= 2048 2297
= 2006 1
* 114 260
+ 1 2300
* 677 2301
* 129 686
+ 5 2303
* 1174 2304
= 2305 1
* 677 2300
+ 684 2307
* 1174 2303
+ 1358 2309
= 2310 1
+ 2038 2307
+ 2056 2309
= 2313 2070
= 2309 1
* 114 678
* 129 2012
= 2317 482
refl 2316
law 2319
subst 2318 678 2040 2287 2320
* 114 677
* 2322 260
* 129 1174
* 2324 1
* 129 1177
= 2325 2326
* 447 1
* 260 56
= 2328 2329
all 2330
spec 83 114 813
spec 2331 677 2332
spec 2327 260 2333
* 785 260
* 1174 129
* 2336 686
= 2337 2215
spec 2239 114 2240
refl 2335
law 2340
subst 2338 785 2322 2339 2341
= 1 2337
* 2336 1
* 1174 482
= 2344 2345
* 1581 1
* 1578 56
= 2347 2348
all 2349
spec 83 677 813
spec 2350 114 2351
spec 2346 260 2352
subst 2343 2335 2307 2353 2341
subst 2315 2335 2323 2342 2354
subst 2315 2323 2316 2334 2355
subst 2315 2316 2042 2321 2356
refl 2312
law 2358
subst 2314 2307 2042 2357 2359
+ 1 2309
= 2310 2361
spec 2239 1 2240
refl 2308
law 2364
subst 2362 684 2038 2363 2365
subst 2311 2312 2128 2360 2366
* 1174 8
+ 1358 1177
= 2368 2369
* 1578 8
+ 1581 1602
= 2371 2372
all 2373
spec 71 677 813
spec 2374 1 2375
spec 2370 2300 2376
subst 2306 2308 2128 2367 2377
= 2006 1177
= 2005 8
spec 2216 114 2217
refl 694
law 2382
subst 2380 693 2300 2381 2383
refl 695
law 2385
subst 2379 694 2301 2384 2386
subst 2299 2302 2128 2378 2387
refl 2027
law 2389
subst 2298 695 2128 2388 2390
subst 2127 2175 2130 2296 2391
subst 2127 2130 2054 2174 2392
refl 2028
law 2394
subst 2126 2027 2054 2393 2395
subst 2051 2055 2046 2124 2396
subst 2050 2028 2046 2397 2395
+ 2039 686
+ 2038 2399
+ 2400 2052
+ 2057 680
+ 2056 2402
+ 2403 2061
= 2404 1
+ 2399 2052
+ 2038 2406
+ 2402 2061
+ 2056 2408
= 2409 2070
= 2408 1
+ 686 2052
+ 2039 2412
+ 680 2061
+ 2057 2414
= 2415 2077
= 2414 1
+ 686 2042
+ 2041 2418
+ 680 2060
+ 2059 2420
+ 2059 1
= 2421 2422
+ 680 1
= 2424 2125
spec 15 686 813
spec 2425 2042 2426
refl 2419
law 2428
subst 2423 2418 2043 2427 2429
+ 680 2422
+ 2059 2424
= 2431 2432
+ 677 8
+ 677 1
+ 5 2435
= 2434 2436
all 2437
spec 34 686 813
spec 2438 2041 2439
spec 2433 2042 2440
subst 2417 2419 2044 2430 2441
refl 2413
law 2443
subst 2416 2412 2044 2442 2444
+ 2402 1
+ 2057 2424
= 2446 2447
spec 2104 686 2105
spec 2448 2052 2449
subst 2411 2413 2045 2445 2450
refl 2407
law 2452
subst 2410 2406 2045 2451 2453
+ 2403 1
+ 2056 2446
= 2455 2456
spec 2120 2399 2121
spec 2457 2052 2458
subst 2405 2407 2046 2454 2459
+ 2400 2024
+ 2403 2030
= 2462 2455
= 2030 1
+ 5 114
* 2040 2465
+ 17 129
* 2058 2467
= 2468 1
* 2040 114
+ 2184 2470
* 2058 129
+ 2186 2472
= 2473 1
+ 2041 2470
+ 2059 2472
= 2476 2422
= 2472 1
* 260 2322
* 686 2324
= 2480 1
* 2300 677
* 2303 1
* 129 750
= 2483 2484
spec 2331 260 2332
spec 2485 677 2486
* 693 677
* 1692 1174
= 2489 2213
refl 2488
law 2491
subst 2490 693 2300 2381 2492
= 1 2489
* 1692 1
* 686 482
= 2495 2496
spec 2229 114 2230
spec 2497 677 2498
subst 2494 2488 2479 2499 2492
subst 2481 2488 2482 2493 2500
subst 2481 2482 2042 2487 2501
* 260 785
* 686 2336
= 2504 750
refl 2503
law 2506
subst 2505 785 2322 2339 2507
spec 2247 114 2248
subst 2478 2503 2479 2508 2509
subst 2478 2479 2042 2502 2510
refl 2475
law 2512
subst 2477 2470 2042 2511 2513
+ 1 2472
= 2473 2515
refl 2471
law 2517
subst 2516 2184 2041 2251 2518
subst 2474 2475 2052 2514 2519
* 2058 25
+ 2186 2245
= 2521 2522
* 2083 8
* 2083 5
* 2083 1
+ 2525 2526
= 2524 2527
all 2528
spec 71 2040 813
spec 2529 5 2530
spec 2523 114 2531
subst 2469 2471 2052 2520 2532
* 2040 137
* 2058 135
= 2535 2245
+ 1 129
= 130 2537
spec 15 114 813
spec 2538 5 2539
refl 2534
law 2541
subst 2536 137 2465 2540 2542
* 1 135
= 2030 2544
refl 2024
law 2546
subst 2545 678 2040 2287 2547
subst 2464 2534 2466 2543 2548
subst 2464 2466 2052 2533 2549
refl 2461
law 2551
subst 2463 2024 2052 2550 2552
+ 1 2030
= 2036 2554
= 2035 1
+ 2038 2039
+ 2557 686
+ 2056 2057
+ 2559 1
+ 2056 2077
= 2560 2561
spec 2120 2039 2121
spec 2562 686 2563
= 2035 2125
= 2034 1
+ 2039 2038
+ 1 2057
= 2077 2568
spec 15 2039 813
spec 2569 2038 2570
+ 2039 684
+ 2057 1358
= 2573 2077
refl 2572
law 2575
subst 2574 684 2038 2363 2576
+ 1 1358
= 2034 2578
refl 685
law 2580
subst 2579 480 2039 2260 2581
subst 2566 2572 2567 2577 2582
subst 2566 2567 2557 2571 2583
refl 687
law 2585
subst 2565 685 2557 2584 2586
subst 2556 2558 2400 2564 2587
refl 2033
law 2589
subst 2555 687 2400 2588 2590
subst 2037 2461 2401 2553 2591
subst 2037 2401 2046 2460 2592
subst 2037 2046 2028 2398 2593
= 2031 2554
refl 2025
law 2596
subst 2595 683 687 813 2597
subst 2032 2033 2028 2594 2598
* 17 677
* 114 129
+ 2601 2042
+ 2600 2602
+ 2041 2603
= 1 2031
+ 2600 2601
+ 2606 2052
* 114 1174
* 129 260
+ 2608 2609
+ 2610 2061
= 2611 1
+ 2041 2602
+ 2600 2613
+ 2608 2422
+ 2608 1
+ 2059 2616
= 2615 2617
* 129 1578
+ 2619 8
+ 2619 1
+ 5 2621
= 2620 2622
all 2623
spec 34 2600 813
spec 2624 2041 2625
spec 2618 2602 2626
+ 2601 2052
+ 2600 2628
+ 2609 2061
+ 2608 2630
= 2631 2616
+ 2609 2422
+ 2609 1
+ 2059 2634
= 2633 2635
* 260 686
+ 2637 8
+ 2637 1
+ 5 2639
= 2638 2640
all 2641
spec 34 2601 813
spec 2642 2041 2643
spec 2636 2042 2644
refl 2629
law 2646
subst 2632 2628 2613 2645 2647
+ 2610 1
+ 2608 2634
= 2649 2650
+ 2619 5
+ 2652 1
= 2653 2620
all 2654
spec 23 2600 813
spec 2655 2601 2656
spec 2651 2052 2657
subst 2612 2629 2614 2648 2658
subst 2612 2614 2604 2627 2659
+ 2606 2024
+ 2610 2030
= 2662 2649
refl 2661
law 2664
subst 2663 2024 2052 2550 2665
= 2029 1
+ 2601 2600
+ 1 2609
= 2634 2669
spec 15 2601 813
spec 2670 2600 2671
+ 2601 682
+ 2609 1561
= 2674 2634
spec 2239 17 2240
refl 2673
law 2677
subst 2675 682 2600 2676 2678
= 2029 1779
spec 2258 114 2259
refl 683
law 2682
subst 2680 603 2601 2681 2683
subst 2667 2673 2668 2679 2684
subst 2667 2668 2606 2672 2685
subst 2595 683 2606 2686 2597
subst 2032 2661 2607 2666 2687
subst 2032 2607 2604 2660 2688
subst 2605 2025 2604 2689 2597
+ 2041 2600
+ 2691 2602
+ 2059 2608
+ 2693 1
= 2694 2617
spec 2089 2600 2090
spec 2695 2602 2696
* 679 114
+ 2691 2698
+ 2693 2021
= 2700 2694
= 2021 1
* 2179 114
* 2181 129
= 2704 1
+ 603 2470
+ 1670 2472
= 2707 1
+ 2601 2470
+ 2609 2472
= 2710 2634
refl 2709
law 2712
subst 2711 2470 2042 2511 2713
= 2707 2515
refl 2706
law 2716
subst 2715 603 2601 2681 2717
subst 2708 2709 2602 2714 2718
spec 2267 114 2274
subst 2705 2706 2602 2719 2720
= 2021 2003
refl 2698
law 2723
subst 2722 679 2179 2289 2724
subst 2702 2703 2602 2721 2725
refl 2699
law 2727
subst 2701 2698 2602 2726 2728
+ 1 2021
= 2022 2730
= 2002 1
+ 2198 17
* 677 2733
+ 2200 114
* 1174 2735
= 2736 1
* 677 2198
+ 2738 682
* 1174 2200
+ 2740 1561
= 2741 1
+ 2041 682
+ 2059 1561
= 2744 2422
refl 2743
law 2746
subst 2745 682 2600 2676 2747
= 2741 1779
= 2740 1
* 5 678
* 17 2012
= 2752 67
refl 2751
law 2754
subst 2753 678 2040 2287 2755
* 2193 260
* 2195 1
* 17 1177
= 2758 2759
spec 2207 677 2208
spec 2760 260 2761
* 787 260
* 1175 686
= 2764 2215
refl 2763
law 2766
subst 2765 787 2193 2241 2767
= 1 2764
* 1175 1
* 1174 67
= 2770 2771
spec 2350 5 2351
spec 2772 260 2773
subst 2769 2763 2738 2774 2767
subst 2750 2763 2757 2768 2775
subst 2750 2757 2751 2762 2776
subst 2750 2751 2041 2756 2777
refl 2739
law 2779
subst 2749 2738 2041 2778 2780
subst 2742 2743 2691 2748 2781
+ 2200 1
* 1174 2783
+ 2740 1177
= 2784 2785
spec 2374 2198 2375
spec 2786 17 2787
subst 2737 2739 2691 2782 2788
= 2002 1177
= 2001 1
+ 17 2198
+ 1 114
= 115 2793
spec 15 17 813
spec 2794 2198 2795
= 2001 115
refl 689
law 2798
subst 2797 447 2198 2218 2799
subst 2791 2792 2733 2796 2800
refl 690
law 2802
subst 2790 689 2733 2801 2803
subst 2732 2734 2691 2789 2804
+ 690 2698
refl 2806
law 2807
subst 2731 690 2691 2805 2808
subst 2023 2699 2692 2729 2809
subst 2023 2692 2604 2697 2810
subst 2023 2604 2025 2690 2811
subst 2023 2025 2028 2599 2812
subst 2010 679 680 2020 2813
intro 2814
intro 2815
gen 2816
gen 2817
gen 2818
gen 2819
gen 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 710 2000 2825
intro 2826
mp 661 813 813
intro 2828
intro 2829
mp 663 813 2830
intro 2831
dne 2832
mp 247 813 813
intro 2834
intro 2835
mp 660 2833 2836
intro 2837
dne 2838
mp 247 813 2839
mp 272 813 813
intro 2841
intro 2842
mp 663 813 2843
intro 2844
dne 2845
mp 272 813 2846
mp 278 813 813
intro 2848
intro 2849
mp 280 813 2850
intro 2851
dne 2852
mp 275 813 813
intro 2854
intro 2855
mp 277 2853 2856
intro 2857
dne 2858
spec 274 1 2859
mp 268 2860 813
mp 272 2861 813
intro 2862
intro 2863
gen 2864
mp 666 2847 2865
intro 2866
mp 669 2840 2867
intro 2868
intro 2869
gen 2870
gen 2871
gen 2872
mp 676 2827 2873
intro 2874
imp 357 193
+ 150 1
= 2877 129
imp 2878 86
imp 544 2879
imp 2880 86
imp 2881 86
all 2882
imp 2883 86
imp 363 2884
imp 2885 86
imp 2876 2886
imp 2887 86
imp 2888 86
all 2889
= 343 260
imp 2891 86
imp 342 2892
imp 2893 86
imp 2894 86
all 2895
imp 2896 86
imp 388 2897
imp 2898 86
imp 563 2899
imp 2900 86
imp 2901 86
all 2902
imp 2903 86
spec 571 17 813
spec 2904 5 2905
+ 260 482
= 481 2907
imp 2908 86
all 2909
imp 2910 86
imp 2911 86
all 2912
imp 2913 86
spec 2912 1 813
+ 5 67
+ 114 883
= 2916 2917
spec 646 0 813
= 435 1
+ 150 17
= 2921 1
+ 129 873
= 1 2923
= 2923 1
+ 114 0
add0 114
law 2927
= 2923 130
refl 2917
law 2930
subst 2929 883 0 1012 2931
subst 2925 2926 114 2928 2932
subst 2924 2917 114 2933 2931
imp 357 1447
= 171 114
imp 2936 86
all 2937
imp 2938 86
+ 364 17
= 2940 129
imp 2941 86
all 2942
imp 2943 86
imp 2944 86
imp 2939 2945
imp 2946 86
imp 363 2947
imp 2948 86
imp 2935 2949
imp 2950 86
imp 1054 382
= 149 260
imp 2953 86
imp 612 2954
imp 2955 86
imp 2956 86
all 2957
imp 2958 86
imp 1059 2959
imp 2960 86
imp 2952 2961
imp 2962 86
imp 1054 1466
= 1060 260
imp 2965 86
all 2966
imp 2967 86
imp 2968 86
imp 544 2969
imp 2970 86
imp 1059 2971
imp 2972 86
imp 2964 2973
imp 2974 86
imp 2975 2878
imp 2963 2976
imp 1446 382
+ 716 1
= 2979 686
imp 2980 86
imp 1475 2981
imp 2982 86
imp 2983 86
all 2984
imp 2985 86
imp 1452 2986
imp 2987 86
imp 2978 2988
imp 2989 86
imp 1446 1497
+ 449 5
= 2992 686
imp 2993 86
all 2994
imp 2995 86
imp 2996 86
imp 612 2997
imp 2998 86
imp 1452 2999
imp 3000 86
imp 2991 3001
imp 3002 86
imp 3003 614
imp 2990 3004
all 3005
= 546 680
imp 3007 86
imp 544 3008
imp 3009 86
imp 3010 86
all 3011
imp 3012 86
imp 363 3013
imp 3014 86
imp 540 3015
imp 3016 86
= 1 686
imp 357 3018
= 365 680
imp 3020 86
all 3021
imp 3022 86
imp 3023 86
imp 342 3024
imp 3025 86
imp 363 3026
imp 3027 86
imp 3019 3028
imp 3029 86
= 343 686
imp 3030 3031
imp 3017 3032
all 3033
all 3034
spec 642 114 813
spec 3035 17 3036
spec 3006 1 3037
spec 2977 5 3038
mp 2888 3039 813
mp 2951 3040 813
subst 2922 114 2917 2934 3041
+ 2007 5
= 1 2921
= 2921 42
* 1 114
= 364 3046
spec 63 17 813
spec 3047 1 3048
refl 393
law 3050
subst 3045 67 2007 3049 3051
subst 3044 393 3043 3052 3051
+ 5 2007
= 25 42
spec 15 5 813
spec 3055 2007 3056
= 435 25
refl 2916
law 3059
subst 3058 67 2007 3049 3060
subst 2920 3054 3043 3057 3061
subst 2920 3043 393 3053 3062
subst 2920 393 2917 3042 3063
mp 2918 2919 3064
intro 3065
mp 648 2915 3066
intro 3067
mp 2914 813 3068
intro 3069
gen 3070
mp 2890 2906 3071
intro 3072
dne 3073
intro 3074
gen 3075
gen 3076
gen 3077
mp 655 2875 3078
intro 3079
imp 1054 357
+ 603 1
= 3082 260
imp 3083 86
imp 612 3084
imp 3085 86
imp 3086 86
all 3087
imp 3088 86
imp 1059 3089
imp 3090 86
imp 3081 3091
imp 3092 86
imp 2975 550
imp 3093 3094
imp 1059 3095
imp 3003 617
imp 2990 3097
imp 1452 3098
all 3099
imp 3031 86
imp 342 3101
imp 3102 86
imp 3030 3103
imp 3017 3104
imp 363 3105
all 3106
all 3107
spec 636 114 813
spec 3108 17 3109
spec 3100 5 3110
spec 3096 1 3111
= 0 17
imp 3113 86
= 2 114
imp 3115 86
all 3116
imp 3117 86
spec 1952 17 1953
spec 104 17 813
mp 3118 3119 3120
subst 193 0 17 813 1958
mp 357 813 3122
intro 3123
mp 3114 3121 3124
mp 363 3112 3125
mp 557 3126 813
mp 376 3127 813
mp 344 813 813
intro 3129
intro 3130
mp 346 3128 3131
intro 3132
dne 3133
mp 344 813 3134
intro 3135
+ 545 5
= 3137 1
mp 359 813 813
intro 3139
intro 3140
mp 375 813 3141
intro 3142
dne 3143
mp 357 3144 813
spec 3 1 813
= 3137 13
= 545 1
* 0 5
spec 49 5 813
= 545 2007
refl 66
law 3152
subst 3151 17 0 813 3153
subst 3148 3149 0 3150 3154
refl 343
law 3156
subst 3147 66 0 3155 3157
subst 3138 2 1 3146 3158
subst 3138 1 114 3145 3159
mp 344 813 3160
intro 3161
mp 1053 3136 3162
intro 3163
dne 3164
intro 3165
intro 3166
gen 3167
gen 3168
gen 3169
gen 3170
mp 643 3080 3171
intro 3172
mp 554 813 813
intro 3174
intro 3175
mp 556 813 3176
intro 3177
dne 3178
mp 363 3179 813
= 171 129
imp 3181 86
all 3182
imp 3183 86
= 3137 129
imp 3185 86
imp 3184 3186
imp 3187 86
+ 482 17
= 3189 260
imp 3190 86
all 3191
imp 3192 86
imp 3193 86
imp 3184 3194
imp 3195 86
imp 602 3191
imp 3197 86
+ 1670 1
= 3199 686
imp 3200 86
imp 1475 3201
imp 3202 86
= 114 1
= 5 17
imp 3205 86
imp 3204 3206
+ 603 5
= 3208 260
imp 3209 86
imp 1126 3210
imp 3211 86
+ 1670 17
= 3213 686
imp 3214 86
imp 1255 3215
imp 3216 86
+ 447 1
= 3218 686
imp 3219 86
imp 1475 3220
imp 3221 86
= 129 5
imp 3223 620
imp 3224 86
imp 3222 3225
imp 3217 3226
= 577 680
imp 3228 86
all 3229
imp 3230 86
+ 1716 114
= 3232 680
imp 3233 86
imp 3231 3234
imp 3235 86
= 7 680
imp 3237 86
all 3238
imp 3239 86
+ 718 1
= 3241 680
imp 3242 86
imp 3240 3243
imp 3244 86
= 260 5
imp 3204 86
imp 3246 3247
imp 3248 86
imp 3245 3249
imp 3236 3250
all 3251
= 598 677
imp 3253 86
all 3254
imp 3255 86
+ 1735 17
= 3257 677
imp 3258 86
imp 3256 3259
imp 3260 86
= 7 677
imp 3262 86
all 3263
imp 3264 86
+ 696 1
= 3266 677
imp 3267 86
imp 3265 3268
imp 3269 86
= 686 5
imp 3271 620
imp 3272 86
imp 3270 3273
imp 3261 3274
all 3275
all 3276
= 598 1174
imp 3278 86
all 3279
imp 3280 86
+ 785 17
= 3282 1174
imp 3283 86
imp 3281 3284
imp 3285 86
= 7 1174
imp 3287 86
all 3288
imp 3289 86
+ 787 1
= 3291 1174
imp 3292 86
imp 3290 3293
imp 3294 86
imp 3295 622
imp 3286 3296
all 3297
all 3298
all 3299
= 604 1578
imp 3301 86
imp 602 3302
imp 3303 86
= 613 1578
imp 3305 86
imp 612 3306
imp 3307 86
imp 3308 622
imp 3304 3309
all 3310
all 3311
all 3312
all 3313
spec 629 260 813
spec 3314 129 3315
spec 3300 114 3316
spec 3277 5 3317
spec 3252 1 3318
spec 3227 17 3319
mp 3212 3320 813
mp 3198 3321 813
mp 3205 813 813
intro 3323
intro 3324
mp 3207 3322 3325
intro 3326
dne 3327
subst 3203 5 17 3328 813
intro 3329
mp 602 813 813
mp 3190 3331 813
intro 3332
mp 3198 3330 3333
mp 608 813 3334
intro 3335
gen 3336
mp 3192 813 3337
intro 3338
dne 3339
intro 3340
mp 3193 813 813
intro 3342
intro 3343
mp 3195 813 3344
intro 3345
dne 3346
mp 3193 3341 3347
intro 3348
mp 3184 813 813
intro 3350
intro 3351
mp 3195 813 3352
intro 3353
dne 3354
mp 3184 3349 3355
intro 3356
= 5 129
imp 1054 3358
imp 1059 3196
imp 3360 86
imp 3359 3361
mp 3360 813 813
intro 3363
intro 3364
mp 3362 813 3365
intro 3366
dne 3367
mp 1059 3368 813
mp 3196 3357 3369
intro 3370
mp 547 813 813
intro 3372
intro 3373
mp 549 813 3374
intro 3375
dne 3376
mp 547 3371 3377
intro 3378
mp 549 813 1931
intro 3380
dne 3381
mp 544 3379 3382
intro 3383
mp 550 3384 813
mp 3188 813 3385
intro 3386
gen 3387
mp 552 3180 3388
intro 3389
dne 3390
intro 3391
intro 3392
intro 3393
gen 3394
gen 3395
gen 3396
gen 3397
mp 637 3173 3398
intro 3399
= 260 195
imp 3401 86
all 3402
spec 313 129 813
= 218 320
imp 3405 86
all 3406
imp 3407 86
= 218 576
imp 3409 86
all 3410
imp 3411 86
imp 1274 222
imp 3412 3413
imp 110 222
imp 388 3415
all 3416
spec 127 51 813
spec 3417 170 3418
spec 3414 129 3419
imp 104 318
spec 177 0 813
spec 3421 17 3422
mp 3118 3423 3120
mp 3408 3420 3424
intro 3331
intro 3426
mp 607 813 3427
intro 3428
dne 3429
mp 602 3425 3430
mp 1452 3404 3431
= 129 17
imp 618 86
imp 3433 3434
imp 3435 86
= 577 6
imp 3437 86
all 3438
imp 3439 86
* 195 129
+ 3441 114
= 3442 686
imp 3443 86
imp 3440 3444
imp 3445 86
* 195 17
+ 3447 5
= 3448 686
imp 3449 86
imp 175 3450
imp 3451 86
= 115 260
imp 3453 86
all 3454
imp 3455 86
= 768 114
imp 3457 86
all 3458
imp 3459 86
= 8 686
imp 3461 86
all 3462
imp 3463 86
= 260 1
imp 3464 3465
imp 1260 3466
spec 216 129 813
spec 3467 17 3468
= 598 170
imp 3470 86
all 3471
imp 3472 86
* 6 114
+ 3474 17
= 3475 680
+ 55 129
= 3477 680
= 8 129
imp 3479 86
all 3480
imp 3481 86
imp 3478 3482
imp 3476 3483
imp 3473 3484
= 577 320
imp 3486 86
all 3487
imp 3488 86
* 170 5
+ 3490 114
= 3491 677
* 170 1
+ 3493 260
= 3494 677
imp 3495 206
imp 3492 3496
imp 3489 3497
all 3498
+ 578 1
= 3500 576
imp 3501 86
all 3502
imp 3503 86
* 320 5
+ 3505 129
= 3506 1174
+ 325 17
= 3508 1174
imp 3509 206
imp 3507 3510
imp 3504 3511
all 3512
all 3513
= 584 1578
= 587 1578
imp 3516 206
imp 3515 3517
imp 582 3518
all 3519
all 3520
all 3521
= 584 1597
= 587 1597
imp 3524 206
imp 3523 3525
imp 582 3526
all 3527
all 3528
all 3529
all 3530
spec 596 686 813
spec 3531 1 3532
spec 3522 5 3533
spec 3514 114 3534
spec 3499 17 3535
spec 3485 129 3536
mp 175 3537 813
mp 3449 3538 813
mp 3443 3539 813
mp 3460 3469 3540
= 3500 170
imp 3542 86
all 3543
imp 3544 86
* 6 260
+ 3546 129
= 3547 680
+ 55 17
= 3549 680
imp 3550 3464
imp 3548 3551
imp 3545 3552
+ 1236 1
= 3554 320
imp 3555 86
all 3556
imp 3557 86
+ 3490 260
= 3559 677
+ 3493 114
= 3561 677
imp 3562 206
imp 3560 3563
imp 3558 3564
all 3565
s 680
+ 3567 1
= 3568 576
imp 3569 86
all 3570
imp 3571 86
+ 3505 686
= 3573 1174
imp 3574 3510
imp 3572 3575
all 3576
all 3577
spec 3522 114 3533
spec 3578 5 3579
spec 3566 129 3580
spec 3553 17 3581
mp 3440 3582 813
mp 3443 3583 813
mp 3449 3584 813
mp 3456 3541 3585
mp 3433 813 3586
+ 3441 5
= 3442 3588
= 2537 42
imp 3590 3433
= 2285 13
imp 3592 3246
all 3593
spec 46 114 813
spec 3594 5 3595
spec 3591 3441 3596
= 3547 1
= 680 1
= 3475 3549
refl 129
law 3601
subst 1497 129 17 3586 3602
refl 3448
law 3604
subst 3600 17 129 3603 3605
= 1 3475
subst 3607 3448 686 813 3605
subst 3599 3448 3588 3606 3608
subst 3598 686 3588 3609 813
mp 3589 3597 3610
mp 618 3587 3611
intro 3612
intro 3613
mp 3449 813 813
intro 3615
intro 3616
mp 3451 813 3617
intro 3618
dne 3619
mp 3449 3614 3620
intro 3621
mp 175 813 813
intro 3623
intro 3624
mp 3451 813 3625
intro 3626
dne 3627
mp 175 3622 3628
intro 3629
+ 3046 17
= 3631 680
imp 3632 86
imp 1264 3633
imp 3634 86
subst 3635 260 195 813 813
mp 3452 3630 3636
intro 3637
mp 3443 813 813
intro 3639
intro 3640
mp 3445 813 3641
intro 3642
dne 3643
mp 3443 3638 3644
intro 3645
mp 3440 813 813
intro 3647
intro 3648
mp 3445 813 3649
intro 3650
dne 3651
mp 3440 3646 3652
intro 3653
= 3500 5
imp 3655 86
all 3656
imp 3657 86
+ 2257 129
= 3659 680
imp 3660 86
imp 3658 3661
imp 3662 86
subst 3663 260 195 813 813
mp 3446 3654 3664
mp 3436 813 3665
intro 3666
gen 3667
mp 3403 3432 3668
intro 3669
dne 3670
intro 3671
intro 3672
gen 3673
gen 3674
gen 3675
gen 3676
gen 3677
gen 3678
mp 630 3400 3679
intro 3680
* 578 17
+ 3682 129
s 3683
+ 3684 1
= 3685 3683
imp 3686 86
all 3687
imp 3688 86
spec 183 584 813
* 578 5
+ 3691 114
+ 3692 1
= 3693 3683
imp 3694 86
all 3695
imp 3696 86
= 3685 3692
imp 3698 86
all 3699
imp 3700 86
* 1236 114
+ 3702 260
s 3703
+ 3704 1
* 1236 17
+ 3706 129
= 3705 3707
imp 3708 86
all 3709
imp 3710 86
+ 3707 1
= 3712 5
imp 3713 86
all 3714
imp 3715 86
= 3705 5
imp 3717 86
all 3718
imp 3719 86
imp 3716 3720
imp 3711 3721
* 3567 129
+ 3723 686
s 3724
+ 3725 1
= 3726 17
imp 3727 86
all 3728
imp 3729 86
= 3726 5
imp 3731 86
all 3732
imp 3733 86
imp 110 3734
imp 3730 3735
all 3736
s 584
spec 127 3738 813
spec 3737 587 3739
spec 3722 584 3740
+ 3682 578
+ 3742 1
= 3743 3692
imp 3744 86
all 3745
imp 3746 86
= 3685 3742
imp 3748 86
all 3749
imp 3750 86
+ 3702 1236
= 3705 3752
imp 3753 86
all 3754
imp 3755 86
+ 3752 1
= 3757 5
imp 3758 86
all 3759
imp 3760 86
imp 3761 3720
imp 3756 3762
+ 583 576
spec 3737 3764 3739
spec 3763 587 3765
+ 3682 576
+ 3767 1
= 3768 3742
imp 3769 86
all 3770
imp 3771 86
= 3685 3767
imp 3773 86
all 3774
imp 3775 86
+ 3702 578
= 3705 3777
imp 3778 86
all 3779
imp 3780 86
+ 3777 1
= 3782 5
imp 3783 86
all 3784
imp 3785 86
imp 3786 3720
imp 3781 3787
+ 583 320
spec 3737 3789 3739
spec 3788 3764 3790
= 3738 3789
= 3684 1
imp 3793 3720
spec 112 3738 813
spec 3794 3789 3795
= 1 3767
addS 583 114
law 3798
refl 3789
law 3800
subst 3797 3789 3738 3799 3801
mp 3792 3796 3802
mp 3776 3791 3803
+ 3682 1
= 3805 3682
imp 3806 86
all 3807
imp 3808 86
+ 3702 1
= 3810 3702
imp 3811 86
all 3812
imp 3813 86
+ 3702 5
= 3782 3815
imp 3816 86
all 3817
imp 3818 86
imp 3658 3819
imp 3814 3820
+ 3723 1
= 3822 3723
imp 3823 86
all 3824
imp 3825 86
+ 3723 17
+ 3827 1
+ 3723 5
= 3828 3829
imp 3830 86
all 3831
imp 3832 86
imp 110 3833
imp 3826 3834
all 3835
s 677
* 3837 260
+ 3838 1
= 3839 114
imp 3840 86
all 3841
imp 3842 86
+ 3838 17
+ 3844 1
= 3845 137
imp 3846 86
all 3847
imp 3848 86
imp 110 3849
imp 3843 3850
all 3851
all 3852
spec 146 583 813
spec 3853 583 3854
spec 3836 320 3855
spec 3821 576 3856
spec 99 583 813
mp 3809 3857 3858
mp 582 3859 813
mp 3772 3804 3860
mp 3751 3766 3861
+ 3691 1
= 3863 3692
imp 3864 86
all 3865
imp 3866 86
= 3743 3691
imp 3868 86
all 3869
imp 3870 86
= 3757 3706
imp 3872 86
all 3873
imp 3874 86
+ 3706 1
= 3876 5
imp 3877 86
all 3878
imp 3879 86
imp 3880 3761
imp 3875 3881
+ 3723 3567
+ 3883 1
= 3884 17
imp 3885 86
all 3886
imp 3887 86
= 3884 5
imp 3889 86
all 3890
imp 3891 86
imp 110 3892
imp 3888 3893
all 3894
spec 127 3764 813
spec 3895 586 3896
spec 3882 587 3897
* 578 170
+ 3899 1
= 3900 3691
imp 3901 86
all 3902
imp 3903 86
= 3743 3899
imp 3905 86
all 3906
imp 3907 86
* 1236 320
= 3757 3909
imp 3910 86
all 3911
imp 3912 86
+ 3909 1
= 3914 5
imp 3915 86
all 3916
imp 3917 86
imp 3918 3761
imp 3913 3919
* 576 6
spec 3895 3921 3896
spec 3920 586 3922
= 3764 3921
= 3742 1
imp 3925 3761
spec 112 3764 813
spec 3926 3921 3927
= 1 3899
mulS 576 5
law 3930
refl 3921
law 3932
subst 3929 3921 3764 3931 3933
mp 3924 3928 3934
mp 3908 3923 3935
= 3500 578
imp 3937 86
all 3938
imp 3939 86
= 3554 1236
imp 3941 86
all 3942
imp 3943 86
* 1236 5
= 3914 3945
imp 3946 86
all 3947
imp 3948 86
imp 1264 3949
imp 3944 3950
= 3568 3567
imp 3952 86
all 3953
imp 3954 86
* 3567 17
+ 3956 1
* 3567 5
= 3957 3958
imp 3959 86
all 3960
imp 3961 86
imp 110 3962
imp 3955 3963
all 3964
+ 3837 1
= 3966 114
imp 3967 86
all 3968
imp 3969 86
* 3837 17
+ 3971 1
= 3972 150
imp 3973 86
all 3974
imp 3975 86
imp 110 3976
imp 3970 3977
all 3978
all 3979
spec 159 576 813
spec 3980 576 3981
spec 3965 6 3982
spec 3951 1 3983
spec 99 576 813
mp 3940 3984 3985
mp 188 3986 813
mp 3904 3936 3987
mp 3871 3898 3988
= 587 587
spec 3865 17 813
refl 587
law 3992
mp 3990 3991 3993
intro 3994
mp 3867 3989 3995
mp 3747 3862 3996
mp 3701 3741 3997
= 587 584
= 3692 1
imp 4000 3716
spec 112 587 813
spec 4001 584 4002
= 1 3683
refl 584
law 4005
subst 4004 584 260 813 4006
subst 4000 260 584 4007 813
mp 3999 4003 4008
mp 3697 3998 4009
mp 3689 3690 4010
intro 4011
imp 206 86
spec 574 1 813
spec 573 5 4014
mp 4013 4015 813
mp 188 4012 4016
intro 4017
dne 4018
intro 4019
intro 4020
intro 4021
gen 4022
gen 4023
gen 4024
gen 4025
gen 4026
gen 4027
mp 597 3681 4028
intro 4029
imp 894 86
spec 212 1 813
spec 211 5 4032
imp 123 86
= 8 114
imp 4035 86
all 4036
imp 4037 86
imp 4034 4038
spec 208 5 813
spec 4039 1 4040
mp 202 4041 813
mp 206 4033 4042
imp 619 123
spec 112 5 813
spec 4044 1 4045
subst 894 1 5 813 987
mp 106 4046 4047
mp 110 813 4048
intro 4049
mp 4031 4043 4050
intro 4051
gen 4052
gen 4053
mp 575 4030 4054
intro 4055
= 343 129
imp 4057 86
imp 342 4058
imp 4059 86
imp 4060 86
all 4061
imp 4062 86
imp 4063 86
all 4064
imp 4065 86
imp 222 4066
spec 355 5 813
spec 4067 1 4068
spec 1952 1 1953
spec 104 1 813
mp 104 4070 4071
subst 193 0 1 813 1958
mp 193 813 4073
intro 4074
mp 1950 4072 4075
mp 222 4069 4076
imp 2890 86
imp 1054 193
imp 617 86
all 4080
imp 4081 86
imp 1059 4082
imp 4083 86
imp 4079 4084
imp 4085 86
imp 4086 86
all 4087
imp 4088 86
spec 4087 5 813
imp 550 3093
imp 617 2990
all 4092
imp 3103 3017
all 4094
all 4095
spec 561 114 813
spec 4096 17 4097
spec 4093 5 4098
spec 4091 1 4099
mp 347 4100 813
mp 557 4090 4101
intro 4102
mp 4089 813 4103
intro 4104
gen 4105
mp 349 813 4106
intro 4107
dne 4108
mp 4078 813 4109
intro 4110
gen 4111
mp 352 4077 4112
intro 4113
dne 4114
mp 570 813 4115
intro 4116
= 0 0
imp 193 4118
+ 886 1
= 4120 17
imp 4121 86
imp 392 4122
imp 4123 86
imp 4124 86
all 4125
imp 4126 86
imp 222 4127
imp 4128 86
imp 4119 4129
imp 4130 86
spec 568 0 813
intro 1958
mp 4119 813 4133
imp 222 1950
spec 191 0 813
spec 4135 1 4136
mp 222 4137 813
subst 894 1 0 813 987
mp 1949 4138 4139
intro 4140
dne 4141
intro 4142
mp 4128 4134 4143
intro 4144
mp 4131 4132 4145
intro 4146
mp 570 813 4147
intro 4148
mp 194 4117 4149
intro 4150
dne 4151
gen 4152
gen 4153
mp 572 4056 4154
intro 4155
spec 4135 17 4136
= 218 170
imp 4158 86
all 4159
imp 4160 86
imp 188 222
imp 4161 4162
spec 3417 195 3418
spec 4163 17 4164
spec 3421 1 3422
mp 104 4166 4071
mp 318 4165 4167
mp 342 813 813
intro 4169
intro 4170
mp 346 813 4171
intro 4172
dne 4173
mp 342 4168 4174
mp 363 4157 4175
mp 3113 4176 1973
intro 4177
dne 4178
intro 4179
mp 540 813 4180
spec 551 1 813
mp 347 4182 813
intro 4183
intro 4184
mp 554 4181 4185
intro 4186
intro 4187
gen 4188
gen 4189
gen 4190
gen 4191
mp 562 4156 4192
intro 4193
+ 114 66
+ 0 67
= 4195 4196
imp 4197 86
all 4198
imp 4199 86
imp 4200 86
all 4201
imp 4202 86
spec 445 1 813
spec 444 5 4204
+ 129 66
= 4206 4196
imp 4207 86
all 4208
imp 4209 86
imp 4210 86
all 4211
imp 4212 86
+ 129 67
= 4195 4214
imp 4215 86
all 4216
imp 4217 86
imp 4218 86
all 4219
imp 4220 86
+ 129 150
+ 260 364
= 4222 4223
imp 4224 86
all 4225
imp 4226 86
imp 4227 86
all 4228
imp 4229 86
+ 260 150
+ 17 364
= 4231 4232
imp 4233 86
all 4234
imp 4235 86
imp 4236 86
all 4237
imp 4238 86
= 4222 4232
imp 4240 86
all 4241
imp 4242 86
imp 4243 86
all 4244
imp 4245 86
imp 4239 4246
imp 4230 4247
+ 260 480
= 4249 492
imp 4250 86
all 4251
imp 4252 86
imp 4253 86
all 4254
imp 4255 86
= 4249 483
imp 4257 86
all 4258
imp 4259 86
imp 4260 86
all 4261
imp 4262 86
imp 490 4263
imp 4256 4264
all 4265
spec 478 1 813
spec 477 5 4267
spec 4266 17 4268
spec 4248 0 4269
+ 114 67
= 4206 4271
imp 4272 86
all 4273
imp 4274 86
imp 4275 86
all 4276
imp 4277 86
= 435 4223
imp 4279 86
all 4280
imp 4281 86
imp 4282 86
all 4283
imp 4284 86
imp 4239 4285
spec 502 1 813
spec 501 17 4287
spec 4286 5 4288
+ 17 750
= 1297 4290
imp 4291 86
all 4292
imp 4293 86
imp 4294 86
all 4295
imp 4296 86
imp 4297 4239
imp 911 4298
= 364 686
imp 4300 86
all 4301
imp 4302 86
+ 114 696
= 4304 1407
imp 4305 86
all 4306
imp 4307 86
imp 4308 86
all 4309
imp 4310 86
imp 4311 490
imp 4303 4312
all 4313
spec 512 1 813
spec 511 114 4315
spec 4314 17 4316
spec 4299 5 4317
mp 522 813 813
intro 4319
intro 4320
mp 524 813 4321
intro 4322
dne 4323
mp 268 813 813
intro 4325
intro 4326
mp 521 4324 4327
intro 4328
dne 4329
mp 268 4318 4330
mp 457 4331 813
mp 4278 4289 4332
mp 4221 4270 4333
spec 515 1 813
spec 514 17 4335
mp 524 813 2843
intro 4337
dne 4338
mp 272 4336 4339
mp 4213 4334 4340
mp 4203 4205 4341
mp 247 813 4342
mp 268 813 4330
imp 776 272
imp 264 4345
all 4346
imp 4347 86
imp 911 4348
imp 4349 86
imp 4350 86
imp 255 4351
mp 4350 813 813
intro 4353
intro 4354
mp 4352 813 4355
intro 4356
dne 4357
mp 4347 813 813
intro 4359
intro 4360
mp 4349 4358 4361
intro 4362
dne 4363
spec 4346 1 4364
+ 260 66
= 4366 4196
imp 4367 86
all 4368
imp 4369 86
imp 4370 86
all 4371
imp 4372 86
spec 444 114 4204
= 4366 4214
imp 4375 86
all 4376
imp 4377 86
imp 4378 86
all 4379
imp 4380 86
+ 686 150
= 4382 4223
imp 4383 86
all 4384
imp 4385 86
imp 4386 86
all 4387
imp 4388 86
= 4382 4232
imp 4390 86
all 4391
imp 4392 86
imp 4393 86
all 4394
imp 4395 86
imp 4239 4396
imp 4389 4397
+ 680 480
= 4399 492
imp 4400 86
all 4401
imp 4402 86
imp 4403 86
all 4404
imp 4405 86
= 4399 483
imp 4407 86
all 4408
imp 4409 86
imp 4410 86
all 4411
imp 4412 86
imp 490 4413
imp 4406 4414
all 4415
spec 477 114 4267
spec 4416 17 4417
spec 4398 0 4418
+ 260 67
= 4206 4420
imp 4421 86
all 4422
imp 4423 86
imp 4424 86
all 4425
imp 4426 86
spec 4286 114 4288
= 1713 1398
imp 4429 86
all 4430
imp 4431 86
imp 4432 86
all 4433
imp 4434 86
+ 260 696
= 4436 1407
imp 4437 86
all 4438
imp 4439 86
imp 4440 86
all 4441
imp 4442 86
imp 4443 4239
imp 935 4444
= 364 680
imp 4446 86
all 4447
imp 4448 86
imp 1432 490
imp 4449 4450
all 4451
spec 511 129 4315
spec 4452 17 4453
spec 4445 114 4454
mp 264 4455 813
+ 129 750
= 1297 4457
imp 4458 86
all 4459
imp 4460 86
imp 4461 86
all 4462
imp 4463 86
= 1306 1407
imp 4465 86
all 4466
imp 4467 86
imp 4468 86
all 4469
imp 4470 86
imp 4471 1495
spec 1442 114 1443
spec 4472 17 4473
mp 4464 4474 813
mp 4435 4456 4475
mp 4427 4428 4476
mp 4381 4419 4477
mp 272 4336 813
mp 4213 4478 4479
mp 4373 4374 4480
mp 268 4365 4481
mp 264 4482 813
intro 4483
intro 4484
gen 4485
mp 527 4344 4486
intro 4487
mp 530 4343 4488
intro 4489
intro 4490
intro 4491
gen 4492
gen 4493
gen 4494
gen 4495
mp 539 4194 4496
intro 4497
+ 0 482
= 481 4499
imp 4500 86
all 4501
imp 4502 86
imp 4503 86
all 4504
imp 4505 86
+ 17 873
= 4507 436
imp 4508 86
all 4509
imp 4510 86
spec 4504 0 813
+ 5 883
= 4513 4196
spec 4509 1 813
= 4507 1
= 150 1
+ 0 150
= 1 4518
= 4518 1
+ 0 2007
spec 3 2007 813
= 4518 2
refl 4196
law 4524
subst 4523 67 2007 3049 4525
subst 4520 4521 2007 4522 4526
subst 4519 4196 2007 4527 4525
subst 4517 2007 4196 4528 3049
= 1 150
refl 67
law 4531
subst 4530 67 5 813 4532
subst 619 67 4196 4529 4533
+ 5 0
add0 5
law 4536
= 4507 25
refl 4513
law 4539
subst 4538 883 0 1012 4540
subst 4516 4535 5 4537 4541
subst 4516 5 4196 4534 4542
mp 4514 4515 4543
intro 4544
mp 4511 4512 4545
intro 4546
mp 4506 813 4547
intro 4548
gen 4549
mp 232 813 4550
intro 4551
dne 4552
intro 4553
gen 4554
gen 4555
mp 516 4498 4556
intro 4557
= 1713 1298
imp 4559 86
all 4560
imp 4561 86
imp 4562 86
all 4563
imp 4564 86
= 4436 1307
imp 4566 86
all 4567
imp 4568 86
imp 4569 86
all 4570
imp 4571 86
+ 686 787
+ 260 684
= 4573 4574
imp 4575 86
all 4576
imp 4577 86
imp 4578 86
all 4579
imp 4580 86
* 680 545
+ 260 4582
= 4583 1307
imp 4584 86
all 4585
imp 4586 86
spec 4579 66 813
* 686 66
+ 129 4589
+ 114 2224
= 4590 4591
spec 4585 67 813
= 4583 1
* 748 5
+ 129 4595
* 691 17
+ 260 4597
= 4598 1
+ 260 748
= 4600 1
= 1713 1
+ 114 2223
* 691 5
+ 129 4604
= 4605 1
* 1 2200
+ 4607 114
* 680 150
+ 129 4609
= 1 4610
= 4610 1
+ 114 4607
spec 2538 4607 2539
= 4610 130
= 4609 1
* 686 2007
* 5 114
* 680 4618
= 4619 1
* 1 748
* 5 691
= 4622 56
* 1 680
= 1107 4624
spec 63 686 813
spec 4625 17 4626
refl 4621
law 4628
subst 4623 748 2200 4627 4629
* 2215 17
* 5 680
* 4632 1
* 5 1107
= 4633 4634
spec 83 1 813
spec 82 686 4636
spec 4635 17 4637
* 750 17
* 696 114
= 4640 3046
spec 4625 1 4626
refl 4639
law 4643
subst 4641 750 2215 4642 4644
= 1 4640
* 787 1
* 677 56
= 4647 4648
all 4649
spec 83 686 813
spec 4650 1 4651
spec 2228 17 4652
subst 4646 4639 4617 4653 4644
subst 4620 4639 4631 4645 4654
subst 4620 4631 4621 4638 4655
subst 4620 4621 4607 4630 4656
= 4609 1107
refl 2224
law 4659
subst 4658 67 2007 3049 4660
subst 4616 4617 4607 4657 4661
refl 4591
law 4663
subst 4615 2224 4607 4662 4664
subst 4612 4613 4608 4614 4665
subst 4611 4591 4608 4666 4664
= 4605 130
= 4604 1
* 114 680
* 4670 5
= 4671 1
* 17 2215
* 114 4632
= 4674 1
* 2007 686
* 4618 1
* 5 364
= 4677 4678
spec 82 17 4636
spec 4679 686 4680
* 67 686
* 150 680
= 4683 4624
refl 4682
law 4685
subst 4684 67 2007 3049 4686
= 1 4683
* 480 1
* 129 56
= 4689 4690
all 4691
spec 83 17 813
spec 4692 1 4693
spec 2206 686 4694
subst 4688 4682 4673 4695 4686
subst 4675 4682 4676 4687 4696
subst 4675 4676 4607 4681 4697
* 114 696
= 4699 364
refl 2202
law 4701
subst 4700 750 2215 4642 4702
* 4670 1
* 114 1107
= 4704 4705
spec 4692 686 4693
spec 4706 1 4707
subst 4672 2202 4673 4703 4708
subst 4672 4673 4607 4698 4709
= 4604 61
refl 2223
law 4712
subst 4711 748 2200 4627 4713
subst 4669 2201 4607 4710 4714
refl 4603
law 4716
subst 4668 2223 4607 4715 4717
subst 4606 4613 4608 4614 4718
subst 4606 4608 4591 4667 4719
+ 129 61
= 1713 4721
= 1 691
refl 748
law 4724
subst 4723 748 260 813 4725
refl 450
law 4727
subst 4722 260 748 4726 4728
subst 4602 4603 4591 4720 4729
subst 4601 450 4591 4730 813
+ 260 2007
= 4598 4732
refl 4596
law 4734
subst 4733 748 260 813 4735
subst 4599 448 4591 4731 4736
* 5 2200
+ 4738 129
= 1 4598
+ 129 4738
= 768 2285
spec 15 129 813
spec 4742 4738 4743
= 4598 768
= 4597 1
* 2200 5
* 4670 17
= 4748 1
* 5 686
* 17 4750
* 17 680
* 114 4752
= 4753 1
* 5 17
* 4755 686
* 17 114
* 4757 1
* 17 364
= 4758 4759
spec 2207 17 2208
spec 4760 686 4761
* 66 686
* 545 680
= 4764 4624
spec 3047 5 3048
refl 4763
law 4767
subst 4765 66 4755 4766 4768
= 1 4764
* 545 1
* 114 67
= 4771 4772
spec 4692 5 4693
spec 4773 686 4774
subst 4770 4763 4751 4775 4768
subst 4754 4763 4756 4769 4776
subst 4754 4756 4738 4762 4777
* 17 718
* 114 1105
= 4780 364
spec 4625 5 4626
refl 4779
law 4783
subst 4781 718 4750 4782 4784
spec 4706 5 4707
subst 4749 4779 4751 4785 4786
subst 4749 4751 4738 4778 4787
= 4597 2007
refl 4595
law 4790
subst 4789 748 2200 4627 4791
subst 4746 4747 4738 4788 4792
subst 4745 4595 4738 4793 4735
subst 4599 4741 4739 4744 4794
subst 4740 4596 4739 4795 4735
= 4583 768
= 4582 1
* 686 4755
* 680 4757
= 4800 1
* 5 748
* 17 691
= 4803 67
refl 4802
law 4805
subst 4804 748 2200 4627 4806
* 4750 17
* 4752 1
* 17 1107
= 4809 4810
spec 2207 686 2208
spec 4811 17 4812
* 718 17
* 1105 114
= 4815 3046
refl 4814
law 4817
subst 4816 718 4750 4782 4818
= 1 4815
* 1105 1
* 680 67
= 4821 4822
spec 4650 5 4651
spec 4823 17 4824
subst 4820 4814 4799 4825 4818
subst 4801 4814 4808 4819 4826
subst 4801 4808 4802 4813 4827
subst 4801 4802 4738 4807 4828
= 4582 1107
refl 4589
law 4831
subst 4830 66 4755 4766 4832
subst 4798 4799 4738 4829 4833
refl 4590
law 4835
subst 4797 4589 4738 4834 4836
subst 4594 4741 4739 4744 4837
subst 4594 4739 4596 4796 4838
subst 4594 4596 4591 4737 4839
mp 4592 4593 4840
intro 4841
mp 4587 4588 4842
intro 4843
mp 4581 813 4844
intro 4845
gen 4846
mp 453 813 4847
intro 4848
dne 4849
mp 4572 813 4850
intro 4851
gen 4852
mp 456 813 4853
intro 4854
dne 4855
mp 4565 813 4856
intro 4857
gen 4858
mp 506 813 4859
intro 4860
dne 4861
intro 4862
intro 4863
gen 4864
gen 4865
gen 4866
gen 4867
mp 513 4558 4868
intro 4869
+ 129 449
= 458 4871
imp 4872 86
all 4873
imp 4874 86
imp 4875 86
all 4876
imp 4877 86
spec 4433 1 813
= 483 481
spec 4873 5 813
+ 129 716
= 1 4882
refl 481
law 4884
subst 4883 481 483 813 4885
mp 4880 4881 4886
intro 4887
mp 4875 4879 4888
intro 4889
mp 4435 813 4890
intro 4891
gen 4892
mp 486 813 4893
intro 4894
dne 4895
mp 4878 813 4896
intro 4897
gen 4898
mp 489 813 4899
intro 4900
dne 4901
intro 4902
gen 4903
gen 4904
gen 4905
mp 503 4870 4906
intro 4907
= 1325 4574
imp 4909 86
all 4910
imp 4911 86
imp 4912 86
all 4913
imp 4914 86
+ 677 1358
+ 686 1177
= 4916 4917
imp 4918 86
all 4919
imp 4920 86
imp 4921 86
all 4922
imp 4923 86
* 677 135
+ 680 4925
= 4926 4574
imp 4927 86
all 4928
imp 4929 86
spec 4922 137 813
* 680 137
+ 686 4932
* 680 25
+ 129 4934
= 4933 4935
spec 4928 25 813
= 4926 1
+ 686 691
+ 4939 696
+ 680 1668
+ 4941 682
= 4942 1
+ 260 1105
+ 4944 696
+ 686 785
+ 4946 682
= 4947 1
+ 4436 1105
+ 686 682
+ 4950 785
= 4951 1
+ 1307 1105
+ 260 787
+ 4954 785
= 4955 1
+ 4752 129
+ 4624 4957
* 677 137
+ 260 4959
= 1 4960
= 4960 1
+ 4624 4752
+ 129 4963
+ 2193 2322
+ 260 4965
= 4966 1
+ 129 4752
+ 4624 4968
+ 260 2322
+ 2193 4970
+ 2193 1
= 4971 4972
spec 4742 4752 4743
refl 4969
law 4975
subst 4973 4968 4957 4974 4976
+ 260 4972
+ 2193 768
= 4978 4979
+ 686 8
+ 5 1256
= 4981 4982
all 4983
spec 34 129 813
spec 4984 4624 4985
spec 4980 4752 4986
subst 4967 4969 4958 4977 4987
= 4960 768
= 4959 1
* 680 42
* 677 2465
= 4992 1
+ 1107 1105
+ 787 785
= 4995 1
+ 4624 1105
+ 2193 785
= 4998 4972
= 684 2038
spec 63 680 813
spec 5000 17 5001
refl 4997
law 5003
subst 4999 1105 4752 5002 5004
= 4995 1756
spec 5000 1 5001
refl 4994
law 5008
subst 5006 1107 4624 5007 5009
subst 4996 4997 4963 5005 5010
* 677 8
+ 787 684
= 5012 5013
all 2370
spec 71 680 813
spec 5015 1 5016
spec 5014 17 5017
subst 4993 4994 4963 5011 5018
= 4959 684
spec 2794 1 2795
refl 4934
law 5022
subst 5020 25 42 5021 5023
subst 4990 4991 4963 5019 5024
refl 4935
law 5026
subst 4989 4934 4963 5025 5027
subst 4962 4964 4958 4988 5028
subst 4961 4935 4958 5029 5027
+ 4624 129
+ 5031 4752
+ 2193 260
+ 5033 2322
= 5034 1
+ 5033 1
= 5036 4979
+ 2195 5
+ 5038 1
+ 2195 8
= 5039 5040
all 5041
spec 23 4624 813
spec 5042 129 5043
spec 5037 4752 5044
subst 5035 4969 4958 4977 5045
+ 5031 1105
+ 5033 785
= 5048 5036
refl 5047
law 5050
subst 5049 1105 4752 5002 5051
= 4955 1756
= 4954 1
+ 129 4624
spec 4742 4624 4743
= 4954 768
refl 1307
law 5058
subst 5057 1107 4624 5007 5059
subst 5054 5055 5031 5056 5060
refl 4953
law 5062
subst 5053 1307 5031 5061 5063
subst 4956 5047 5032 5052 5064
subst 4956 5032 4958 5046 5065
subst 4956 4958 4935 5030 5066
= 4951 1756
refl 4949
law 5069
subst 5068 4436 1307 813 5070
subst 4952 4953 4935 5067 5071
+ 4752 260
+ 4632 5073
= 1 4951
+ 4632 260
+ 5076 4752
+ 2600 686
+ 5078 2322
= 5079 1
+ 260 4752
+ 4632 5081
+ 686 2322
+ 2600 5083
+ 2600 1
= 5084 5085
+ 1 686
= 1256 5087
spec 15 260 813
spec 5088 4752 5089
refl 5082
law 5091
subst 5086 5081 5073 5090 5092
+ 5078 1
+ 2600 1256
= 5094 5095
+ 2608 5
+ 5097 1
+ 2608 8
= 5098 5099
all 5100
spec 23 4632 813
spec 5101 260 5102
spec 5096 4752 5103
subst 5080 5082 5074 5093 5104
+ 5076 1105
+ 5078 785
= 5107 5094
refl 5106
law 5109
subst 5108 1105 4752 5002 5110
= 4950 1
+ 260 4632
spec 5088 4632 5089
= 4950 1256
spec 5000 5 5001
refl 4436
law 5117
subst 5115 696 4632 5116 5118
subst 5112 5113 5076 5114 5119
subst 5068 4436 5076 5120 5070
subst 4952 5106 5077 5111 5121
subst 4952 5077 5074 5105 5122
subst 5075 4949 5074 5123 5070
+ 5073 4632
+ 2322 686
+ 5126 2600
= 5127 1
+ 4752 5076
+ 2322 5085
+ 2322 1
+ 2600 5131
= 5130 5132
+ 2324 8
+ 2324 1
+ 5 5135
= 5134 5136
all 5137
spec 34 4752 813
spec 5138 4632 5139
spec 5133 260 5140
+ 4752 5113
+ 686 2600
+ 2322 5143
= 5144 5131
refl 5142
law 5146
subst 5145 5113 5076 5114 5147
+ 5126 1
+ 2322 1256
= 5149 5150
+ 2324 5
+ 5152 1
= 5153 5134
all 5154
spec 23 4752 813
spec 5155 260 5156
spec 5151 4632 5157
subst 5128 5142 5129 5148 5158
subst 5128 5129 5074 5141 5159
+ 5073 696
+ 5126 682
= 5162 5149
refl 5161
law 5164
subst 5163 696 4632 5116 5165
+ 1 682
= 4947 5167
= 4946 1
= 4946 1256
refl 4944
law 5171
subst 5170 1105 4752 5002 5172
subst 5169 5081 5073 5090 5173
refl 4945
law 5175
subst 5168 4944 5073 5174 5176
subst 4948 5161 5125 5166 5177
subst 4948 5125 5074 5160 5178
subst 4948 5074 4949 5124 5179
subst 4948 4949 4935 5072 5180
= 4942 5167
refl 4940
law 5183
subst 5182 4939 4944 813 5184
subst 4943 4945 4935 5181 5185
+ 4670 686
+ 4632 5187
= 1 4942
+ 5187 4632
* 129 677
+ 5191 680
+ 5192 2600
= 5193 1
+ 4632 686
+ 4670 5195
+ 5191 5085
+ 5191 1
+ 2600 5198
= 5197 5199
* 260 1174
+ 5201 8
+ 5201 1
+ 5 5203
= 5202 5204
all 5205
spec 34 4670 813
spec 5206 4632 5207
spec 5200 686 5208
+ 686 4632
+ 4670 5210
+ 680 2600
+ 5191 5212
= 5213 5198
spec 2425 4632 2426
refl 5211
law 5216
subst 5214 5210 5195 5215 5217
+ 5192 1
+ 5191 2424
= 5219 5220
+ 5201 5
+ 5222 1
= 5223 5202
all 5224
spec 23 4670 813
spec 5225 686 5226
spec 5221 4632 5227
subst 5194 5211 5196 5218 5228
subst 5194 5196 5188 5209 5229
+ 5187 696
+ 5192 682
= 5232 5219
refl 5231
law 5234
subst 5233 696 4632 5116 5235
= 4941 1
+ 686 4670
spec 2425 4670 2426
= 4941 2424
spec 5000 114 5001
refl 4939
law 5242
subst 5240 691 4670 5241 5243
subst 5237 5238 5187 5239 5244
subst 5182 4939 5187 5245 5184
subst 4943 5231 5190 5236 5246
subst 4943 5190 5188 5230 5247
subst 5189 4940 5188 5248 5184
+ 4632 4670
+ 686 5250
+ 2600 5191
+ 680 5252
= 5253 1
+ 4632 5238
+ 680 5191
+ 2600 5256
= 5257 5085
refl 5255
law 5259
subst 5258 5238 5187 5239 5260
+ 680 5085
+ 2600 2424
= 5262 5263
spec 2438 4632 2439
spec 5264 4670 5265
subst 5254 5255 5188 5261 5266
= 4926 2424
= 4925 1
* 680 2465
* 677 2467
= 5271 1
+ 696 691
+ 682 1668
= 5274 1
+ 4632 691
+ 2600 1668
= 5277 5085
refl 5276
law 5279
subst 5278 691 4670 5241 5280
+ 1 1668
= 5274 5282
refl 5273
law 5284
subst 5283 696 4632 5116 5285
subst 5275 5276 5250 5281 5286
* 677 25
+ 682 684
= 5288 5289
spec 5015 5 5016
spec 5290 114 5291
subst 5272 5273 5250 5287 5292
= 4925 684
refl 4932
law 5295
subst 5294 137 2465 2540 5296
subst 5269 5270 5250 5293 5297
refl 4933
law 5299
subst 5268 4932 5250 5298 5300
subst 4938 5251 5188 5267 5301
subst 4938 5188 4940 5249 5302
subst 4938 4940 4935 5186 5303
mp 4936 4937 5304
intro 5305
mp 4930 4931 5306
intro 5307
mp 4924 813 5308
intro 5309
gen 5310
mp 4568 813 5311
intro 5312
dne 5313
mp 4915 813 5314
intro 5315
gen 5316
mp 4571 813 5317
intro 5318
dne 5319
mp 1314 813 5320
intro 5321
gen 5322
mp 453 813 5323
intro 5324
dne 5325
mp 1305 813 5326
intro 5327
gen 5328
mp 456 813 5329
intro 5330
dne 5331
intro 5332
intro 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 479 4908 5338
intro 5339
+ 114 148
= 482 5341
imp 5342 86
all 5343
imp 5344 86
= 482 148
imp 5346 86
all 5347
imp 5348 86
= 449 5
imp 5350 86
all 5351
imp 5352 86
+ 129 5
= 449 5354
imp 5355 86
all 5356
imp 5357 86
= 449 129
imp 5359 86
all 5360
imp 5361 86
imp 5358 5362
imp 5353 5363
= 750 5
imp 5365 86
all 5366
imp 5367 86
= 750 18
imp 5369 86
all 5370
imp 5371 86
= 750 17
imp 5373 86
all 5374
imp 5375 86
imp 5372 5376
imp 5368 5377
all 5378
spec 433 114 813
spec 5379 17 5380
spec 5364 150 5381
= 150 150
spec 5347 5 813
refl 150
law 5385
mp 5383 5384 5386
intro 5387
mp 5349 5382 5388
= 364 435
spec 5343 1 813
= 480 1
= 1 5341
refl 435
law 5394
subst 5393 435 436 813 5395
+ 0 480
= 1 5397
= 5397 1
+ 0 3046
spec 3 3046 813
= 5397 2
= 482 2003
spec 63 114 813
spec 5403 1 5404
refl 436
law 5406
subst 5402 364 3046 5405 5407
subst 5399 5400 3046 5401 5408
subst 5398 436 3046 5409 5407
subst 5392 3046 436 5410 5405
subst 5392 436 435 5396 5411
mp 5390 5391 5412
intro 5413
mp 5345 5389 5414
mp 507 813 5415
intro 5416
gen 5417
mp 439 813 5418
intro 5419
dne 5420
mp 416 813 5421
intro 5422
gen 5423
mp 442 813 5424
intro 5425
dne 5426
intro 5427
gen 5428
gen 5429
mp 446 5340 5430
intro 5431
+ 5 17
= 364 5433
imp 5434 86
all 5435
imp 5436 86
= 482 17
imp 5438 86
all 5439
imp 5440 86
= 482 18
imp 5442 86
all 5443
imp 5444 86
= 482 5
imp 5446 86
all 5447
imp 5448 86
imp 5445 5449
imp 5441 5450
= 449 17
imp 5452 86
all 5453
imp 5454 86
= 449 18
imp 5456 86
all 5457
imp 5458 86
imp 5459 5353
imp 5455 5460
all 5461
spec 428 17 813
spec 5462 1 5463
spec 5451 5 5464
mp 424 5465 813
spec 3055 1 3056
subst 5449 8 13 5467 813
mp 5437 5466 5468
intro 5469
intro 5470
gen 5471
gen 5472
gen 5473
mp 434 5432 5474
intro 5475
+ 114 17
= 482 5477
imp 5478 86
all 5479
= 449 114
imp 5481 86
all 5482
imp 5483 86
+ 129 114
+ 5485 1
= 5486 129
imp 5487 86
all 5488
imp 5489 86
spec 94 129 813
subst 5368 0 17 1973 5491
intro 5492
+ 114 129
+ 5494 1
+ 0 129
= 5495 5496
imp 5497 86
all 5498
imp 5499 86
+ 5354 1
= 5501 994
imp 5502 86
all 5503
imp 5504 86
= 130 0
imp 5506 86
all 5507
imp 5508 86
imp 5505 5509
+ 260 5
+ 5511 1
= 5512 18
imp 5513 86
all 5514
imp 5515 86
= 768 17
imp 5517 86
all 5518
imp 5519 86
imp 5516 5520
all 5521
spec 168 17 813
spec 5522 0 5523
spec 5510 114 5524
= 5486 5496
imp 5526 86
all 5527
imp 5528 86
= 5495 5485
imp 5530 86
all 5531
imp 5532 86
+ 129 260
+ 5534 1
+ 260 129
= 5535 5536
imp 5537 86
all 5538
imp 5539 86
+ 5536 1
= 5541 5
imp 5542 86
all 5543
imp 5544 86
= 5535 5
imp 5546 86
all 5547
imp 5548 86
imp 5545 5549
imp 5540 5550
+ 0 114
+ 260 686
+ 5553 1
= 5554 17
imp 5555 86
all 5556
imp 5557 86
= 5554 5
imp 5559 86
all 5560
imp 5561 86
imp 110 5562
imp 5558 5563
all 5564
+ 17 114
spec 127 5566 813
spec 5565 5477 5567
spec 5551 5552 5568
= 5566 5477
= 5494 1
imp 5571 5549
spec 112 5566 813
spec 5572 5477 5573
= 1 5485
spec 2538 17 2539
refl 5477
law 5577
subst 5575 5477 5566 5576 5578
mp 5570 5574 5579
mp 5533 5569 5580
= 130 5496
imp 5582 86
all 5583
imp 5584 86
= 5541 260
imp 5586 86
all 5587
imp 5588 86
= 768 5
imp 5590 86
all 5591
imp 5592 86
imp 5593 5545
imp 5589 5594
+ 686 260
+ 5596 1
= 5597 17
imp 5598 86
all 5599
imp 5600 86
= 5597 5
imp 5602 86
all 5603
imp 5604 86
imp 110 5605
imp 5601 5606
all 5607
spec 127 5477 813
spec 5608 114 5609
spec 5595 5552 5610
mp 5490 5611 813
= 114 5552
= 129 1
imp 5614 5593
spec 112 114 813
spec 5615 5552 5616
= 1 5496
spec 3 114 813
refl 5552
law 5620
subst 5618 5552 114 5619 5621
mp 5613 5617 5622
mp 5585 5612 5623
mp 5529 5581 5624
mp 5500 5525 5625
mp 839 978 5626
mp 357 5493 5627
intro 5628
= 3218 129
imp 5630 86
all 5631
imp 5632 86
= 5486 447
imp 5634 86
all 5635
imp 5636 86
= 5541 748
imp 5638 86
all 5639
imp 5640 86
+ 748 1
= 5642 5
imp 5643 86
all 5644
imp 5645 86
imp 5646 5545
imp 5641 5647
spec 5608 482 5609
spec 5648 114 5649
= 5477 482
= 5485 1
imp 5652 5545
spec 112 5477 813
spec 5653 482 5654
= 1 447
refl 482
law 5657
subst 5656 482 5477 813 5658
mp 5651 5655 5659
mp 5637 5650 5660
= 2979 129
imp 5662 86
all 5663
imp 5664 86
= 3218 716
imp 5666 86
all 5667
imp 5668 86
= 5642 715
imp 5670 86
all 5671
imp 5672 86
+ 715 1
= 5674 5
imp 5675 86
all 5676
imp 5677 86
imp 5678 5646
imp 5673 5679
+ 691 1
= 5681 17
imp 5682 86
all 5683
imp 5684 86
= 5681 5
imp 5686 86
all 5687
imp 5688 86
imp 110 5689
imp 5685 5690
all 5691
spec 127 482 813
spec 5692 480 5693
spec 5680 114 5694
= 1256 686
imp 5696 86
all 5697
imp 5698 86
= 5642 718
imp 5700 86
all 5701
imp 5702 86
imp 110 5703
imp 5699 5704
= 2424 680
imp 5706 86
all 5707
imp 5708 86
+ 1105 1
= 5710 696
imp 5711 86
all 5712
imp 5713 86
imp 110 5714
imp 5709 5715
all 5716
= 2435 114
imp 5718 86
all 5719
imp 5720 86
+ 682 1
= 5722 150
imp 5723 86
all 5724
imp 5725 86
imp 110 5726
imp 5721 5727
all 5728
all 5729
spec 159 129 813
spec 5730 129 5731
spec 5717 1 5732
spec 5705 5 5733
spec 99 129 813
mp 772 5734 5735
mp 206 5736 4042
mp 5669 5695 5737
= 480 114
= 716 1
imp 5740 5678
spec 112 480 813
spec 5741 114 5742
mp 5739 5743 813
mp 5665 5738 5744
mp 5633 5661 5745
mp 5490 5629 5746
mp 5484 813 5747
intro 5748
= 750 129
imp 5750 86
all 5751
imp 5752 86
spec 5751 1 813
= 4871 5485
+ 1 718
= 5756 2537
= 718 129
imp 5757 5758
+ 1 1105
= 5760 13
= 1105 5
imp 5761 5762
all 5763
spec 46 449 813
spec 5764 114 5765
spec 5759 129 5766
= 1297 1
+ 716 449
+ 715 718
= 5770 1
* 260 25
* 686 137
= 5773 1
= 5773 750
refl 5772
law 5776
subst 5775 25 5 813 5777
subst 5774 447 5485 813 5778
= 1 5773
* 686 115
+ 715 750
= 5781 5782
* 680 8
+ 696 1107
= 5784 5785
all 5786
spec 71 260 813
spec 5787 17 5788
spec 5783 1 5789
subst 5780 5772 5769 5790 5777
subst 5771 5772 5485 5779 5791
= 1297 5756
= 1 715
refl 716
law 5795
subst 5794 716 129 813 5796
refl 4871
law 5798
subst 5793 129 716 5797 5799
subst 5768 5769 5485 5792 5800
mp 5755 5767 5801
mp 5481 5754 5802
intro 5803
mp 5753 813 5804
intro 5805
gen 5806
mp 109 813 5807
intro 5808
dne 5809
mp 5484 813 5810
intro 5811
mp 202 5749 5812
intro 5813
dne 5814
mp 5484 813 5815
intro 5816
gen 5817
mp 5480 813 5818
intro 5819
dne 5820
mp 5441 813 5821
intro 5822
gen 5823
mp 415 813 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
gen 5830
gen 5831
mp 429 5476 5832
intro 5833
+ 17 51
+ 5835 1
+ 5 51
= 5836 5837
imp 5838 86
all 5839
imp 5840 86
= 5501 18
imp 5842 86
all 5843
imp 5844 86
= 130 17
imp 5846 86
all 5847
imp 5848 86
imp 5845 5849
all 5850
spec 168 5 813
spec 5851 1 5852
spec 166 51 5853
= 171 5837
imp 5855 86
all 5856
imp 5857 86
= 5836 170
imp 5859 86
all 5860
imp 5861 86
+ 114 51
+ 5863 1
= 5864 320
imp 5865 86
all 5866
imp 5867 86
= 5864 5
imp 5869 86
all 5870
imp 5871 86
imp 1264 5872
imp 5868 5873
+ 1 51
+ 129 51
+ 5876 1
= 5877 17
imp 5878 86
all 5879
imp 5880 86
= 5877 5
imp 5882 86
all 5883
imp 5884 86
imp 110 5885
imp 5881 5886
all 5887
spec 127 5837 813
spec 5888 6 5889
spec 5874 5875 5890
= 5837 6
= 5835 1
imp 5893 5872
spec 112 5837 813
spec 5894 6 5895
+ 51 5
= 1 170
= 170 1
spec 3055 51 3056
= 1 5835
s 4535
+ 17 0
s 5903
= 5904 195
refl 5902
law 5906
subst 5905 4535 5 4537 5907
addS 5 0
law 5909
subst 5893 5902 6 5908 5910
refl 5837
law 5912
subst 5901 5837 6 5911 5913
subst 5899 5837 5897 5900 5914
refl 6
law 5916
subst 5898 6 5897 5915 5917
subst 5893 5897 6 5918 5900
mp 5892 5896 5919
mp 5862 5891 5920
= 7 5837
imp 5922 86
all 5923
imp 5924 86
imp 188 1264
imp 3473 5926
spec 1277 195 1278
spec 5927 5875 5928
mp 175 5929 813
= 195 5875
= 6 1
imp 5932 188
spec 112 195 813
spec 5933 5875 5934
= 1 5837
spec 15 1 813
spec 14 51 5937
refl 5875
law 5939
subst 5936 5875 218 5938 5940
= 5837 1
+ 1 0
s 5943
= 5902 195
add0 1
law 5946
refl 5944
law 5948
subst 5945 5943 1 5947 5949
addS 1 0
law 5951
subst 5942 5944 195 5950 5952
subst 5936 5875 195 5953 5940
subst 5932 5875 218 5938 5954
subst 5932 218 5875 5941 5955
mp 5931 5935 5956
mp 5925 5930 5957
mp 5858 5921 5958
mp 5841 5854 5959
intro 5960
gen 5961
gen 5962
mp 412 5834 5963
intro 5964
imp 376 86
all 5966
imp 5967 86
imp 2975 86
all 5969
imp 5970 86
spec 5969 1 813
imp 550 2975
imp 617 3003
all 5974
imp 3103 3030
all 5976
all 5977
spec 380 114 813
spec 5978 17 5979
spec 5975 5 5980
spec 5973 1 5981
mp 347 5982 813
mp 376 5972 5983
intro 5984
mp 5971 813 5985
intro 5986
gen 5987
mp 349 813 5988
intro 5989
dne 5990
mp 5968 813 5991
intro 5992
gen 5993
mp 352 4077 5994
intro 5995
dne 5996
mp 407 813 5997
intro 5998
= 5 5
imp 193 6000
+ 56 17
= 6002 17
imp 6003 86
all 6004
imp 6005 86
imp 6006 86
imp 188 6007
imp 6008 86
imp 222 6009
imp 6010 86
imp 6001 6011
imp 6012 86
spec 405 5 813
refl 5
law 6015
intro 6016
mp 6001 813 6017
mp 6010 6018 4143
intro 6019
mp 6013 6014 6020
intro 6021
mp 407 813 6022
intro 6023
mp 194 5999 6024
intro 6025
dne 6026
gen 6027
gen 6028
mp 409 5965 6029
intro 6030
mp 359 813 4180
mp 342 813 4174
spec 367 5 813
mp 346 813 3131
intro 6035
dne 6036
mp 344 6034 6037
intro 6038
mp 369 6033 6039
intro 6040
intro 6041
mp 373 6032 6042
intro 6043
intro 6044
gen 6045
gen 6046
gen 6047
gen 6048
mp 381 6031 6049
intro 6050
spec 313 1 813
mp 222 6052 813
imp 2884 86
all 6054
imp 6055 86
imp 2897 86
all 6057
imp 6058 86
subst 383 5 195 813 6016
= 7 170
imp 6061 86
all 6062
imp 6063 86
+ 3493 5
= 6065 129
imp 6066 86
all 6067
imp 6068 86
imp 6069 86
imp 6064 6070
imp 6071 86
imp 6072 86
all 6073
spec 337 1 813
spec 336 17 6075
= 7 576
imp 6077 86
all 6078
imp 6079 86
+ 3505 1
= 6081 260
imp 6082 86
imp 6080 6083
imp 6084 86
imp 6085 86
all 6086
imp 6087 86
imp 6088 86
all 6089
imp 6090 86
= 7 578
imp 6092 86
all 6093
imp 6094 86
+ 583 1
= 6096 686
imp 6097 86
imp 6095 6098
imp 6099 86
imp 6100 86
all 6101
imp 6102 86
imp 6103 86
all 6104
imp 6105 86
spec 6104 1 813
= 171 320
imp 6108 86
all 6109
imp 6110 86
imp 6111 6067
imp 6112 86
spec 6086 5 813
mp 6111 813 813
mp 6066 6115 813
intro 6116
mp 6113 6114 6117
intro 6118
mp 6088 6107 6119
intro 6120
mp 6106 813 6121
intro 6122
gen 6123
mp 6068 813 6124
intro 6125
dne 6126
intro 6127
mp 6069 813 813
intro 6129
intro 6130
mp 6071 813 6131
intro 6132
dne 6133
mp 6069 6128 6134
intro 6135
mp 6064 813 813
intro 6137
intro 6138
mp 6071 813 6139
intro 6140
dne 6141
mp 6064 6136 6142
intro 6143
mp 6072 6144 813
mp 6091 813 6145
intro 6146
gen 6147
mp 6074 6076 6148
intro 6149
dne 6150
subst 6059 195 5 6060 6151
mp 6056 813 6152
intro 6153
gen 6154
mp 198 6053 6155
intro 6156
dne 6157
intro 6158
gen 6159
gen 6160
mp 356 6051 6161
intro 6162
= 326 170
imp 6164 86
all 6165
imp 6166 86
imp 6167 86
imp 324 6168
imp 6169 86
imp 6170 86
all 6171
imp 6172 86
imp 336 6173
all 6174
= 6065 0
imp 6176 86
all 6177
imp 6178 86
imp 6179 86
imp 6064 6180
imp 6181 86
imp 6182 86
all 6183
imp 6184 86
ind 336
+ 55 0
= 6187 0
imp 6188 86
all 6189
imp 6190 86
imp 6191 86
imp 318 6192
imp 6193 86
spec 6183 0 813
spec 318 1 813
mp 318 813 6196
* 195 0
+ 6198 0
= 6199 0
spec 6189 0 813
* 6 0
+ 6202 0
= 6203 1
mul0 195
law 6205
add0 6198
law 6207
subst 6204 6198 0 6206 6208
mp 6200 6201 6209
intro 6210
mp 6191 6197 6211
intro 6212
mp 6194 6195 6213
intro 6214
mp 6185 6186 6215
+ 586 5
= 6217 320
imp 6218 86
all 6219
imp 6220 86
imp 6221 86
imp 6080 6222
imp 6223 86
imp 6224 86
all 6225
imp 6226 86
mp 330 813 813
intro 6228
intro 6229
mp 332 813 6230
intro 6231
dne 6232
* 578 1
+ 6234 5
= 6235 576
imp 6236 86
all 6237
imp 6238 86
imp 6239 86
imp 6095 6240
imp 6241 86
imp 6242 86
all 6243
imp 6244 86
= 6 320
imp 6246 86
s 170
+ 6248 1
= 6249 576
imp 6250 86
all 6251
imp 6252 86
+ 586 170
= 6254 320
imp 6255 86
all 6256
imp 6257 86
imp 6258 86
imp 6253 6259
imp 6260 86
spec 6243 6 813
= 171 576
imp 6263 86
all 6264
imp 6265 86
imp 5899 86
s 320
+ 6268 1
= 6269 5
imp 6270 86
all 6271
imp 6272 86
imp 6267 6273
imp 1264 6274
spec 212 6 813
spec 6275 320 6276
mp 6266 6277 813
mp 6247 6278 813
mp 6253 813 6279
+ 325 6
= 6281 170
spec 6256 1 813
+ 583 170
= 6284 1
s 326
+ 583 17
s 6287
= 6288 195
refl 6286
law 6290
subst 6289 326 17 813 6291
addS 325 5
law 6293
subst 6285 6286 170 6292 6294
mp 6282 6283 6295
intro 6296
mp 6258 6280 6297
intro 6298
mp 6261 6262 6299
intro 6300
mp 6245 813 6301
intro 6302
+ 586 0
= 6304 320
imp 6305 86
all 6306
imp 6307 86
imp 6308 86
imp 3412 6309
imp 6310 86
spec 6243 0 813
spec 318 114 813
mp 3412 813 6313
* 320 195
+ 6315 0
= 6316 170
spec 6306 195 813
+ 3921 0
= 6319 1
+ 325 320
= 3764 1
+ 61 1
+ 61 170
= 6323 6324
= 1 576
subst 5898 6 320 813 5917
refl 320
law 6328
subst 6326 320 6 6327 6329
+ 55 6
refl 6331
law 6332
subst 6325 6 320 6330 6333
subst 6322 6281 170 6295 6334
mulS 320 1
law 6336
add0 6315
law 6338
subst 6320 6315 6321 6337 6339
subst 6320 6321 170 6335 6340
mp 6317 6318 6341
intro 6342
mp 6308 6314 6343
intro 6344
mp 6311 6312 6345
intro 6346
mp 6245 813 6347
intro 6348
mp 6247 6303 6349
intro 6350
dne 6351
mp 6245 813 6352
intro 6353
gen 6354
mp 329 6233 6355
intro 6356
dne 6357
intro 6358
mp 324 813 813
intro 6360
intro 6361
mp 332 813 6362
intro 6363
dne 6364
mp 324 6359 6365
mp 6227 813 6366
intro 6367
gen 6368
mp 335 813 6369
intro 6370
dne 6371
intro 6372
gen 6373
mp 6175 6216 6374
gen 6375
mp 338 6163 6376
intro 6377
gen 4167
mp 319 6378 6379
intro 6380
spec 200 1 813
mp 194 6382 4141
intro 6383
gen 6384
mp 314 6381 6385
intro 6386
spec 94 1 813
mp 94 813 6388
spec 89 1 813
mp 89 813 6390
intro 813
intro 6392
gen 6393
mp 305 6391 6394
intro 6395
mp 308 6389 6396
intro 6397
gen 6398
mp 312 6387 6399
intro 6400
spec 216 1 813
spec 215 0 6402
mp 300 6403 813
mp 104 6404 4071
intro 6405
gen 6406
mp 302 6401 6407
intro 6408
imp 272 619
imp 424 6410
spec 250 5 813
spec 6411 1 6412
mp 287 813 813
intro 6414
intro 6415
mp 289 813 6416
intro 6417
dne 6418
mp 284 813 813
intro 6420
intro 6421
mp 286 6419 6422
intro 6423
dne 6424
spec 283 5 6425
mp 255 813 813
intro 6427
intro 6428
mp 280 813 6429
intro 6430
dne 6431
mp 255 6426 6432
mp 259 813 813
intro 6434
intro 6435
mp 277 2853 6436
intro 6437
dne 6438
mp 259 6433 6439
mp 233 6413 6440
mp 289 813 4327
intro 6442
dne 6443
mp 268 2860 6444
mp 286 6419 2843
intro 6446
dne 6447
mp 272 6445 6448
mp 247 6441 6449
intro 6450
intro 6451
gen 6452
gen 6453
gen 6454
gen 6455
mp 296 6409 6456
intro 6457
imp 382 86
imp 4038 619
imp 123 6460
spec 216 5 813
spec 6461 1 6462
imp 194 123
imp 424 6464
spec 236 5 813
spec 6465 1 6466
mp 233 6467 813
mp 194 6468 813
mp 110 6463 6469
spec 236 1 813
spec 235 5 6471
mp 247 6472 813
mp 6459 6473 813
mp 206 6470 6474
mp 106 813 6475
intro 6476
subst 383 5 0 813 6016
subst 106 0 5 6478 813
intro 6479
= 48 17
imp 6481 86
all 6482
imp 6483 86
spec 242 5 813
subst 272 1 0 813 813
mp 6484 6485 6486
mp 382 6480 6487
subst 894 1 5 6488 987
mp 106 813 6489
intro 6490
mp 194 6477 6491
intro 6492
dne 6493
mp 106 813 6494
intro 6495
subst 619 0 1 4139 813
intro 6497
spec 242 1 813
subst 247 5 0 813 813
mp 241 6499 6500
mp 193 6498 6501
mp 106 813 6502
intro 6503
mp 6459 6496 6504
intro 6505
dne 6506
intro 6507
intro 6508
gen 6509
gen 6510
mp 251 6458 6511
intro 6512
spec 49 1 813
= 1 3149
refl 48
law 6516
subst 6515 48 5 813 6517
subst 619 48 0 6514 6518
mp 382 813 6519
intro 6520
gen 6521
mp 240 813 6522
intro 6523
dne 6524
intro 6525
gen 6526
mp 243 6513 6527
intro 6528
= 2877 17
imp 6530 86
all 6531
imp 6532 86
= 115 150
imp 6534 86
all 6535
imp 6536 86
= 130 148
imp 6538 86
all 6539
imp 6540 86
= 149 5
imp 6542 86
all 6543
imp 6544 86
= 130 5
imp 6546 86
all 6547
imp 6548 86
imp 6545 6549
imp 6541 6550
imp 110 5593
imp 5520 6552
all 6553
spec 127 17 813
spec 6554 67 6555
spec 6551 5 6556
= 130 480
imp 6558 86
all 6559
imp 6560 86
imp 222 6561
spec 228 17 813
spec 6562 1 6563
mp 222 6564 4076
mp 6537 6557 6565
imp 4517 6545
spec 112 67 813
spec 6567 5 6568
mp 230 6569 813
mp 6533 6566 6570
intro 6571
= 150 364
subst 6573 1 0 813 4532
subst 4517 883 0 1012 6574
subst 619 67 0 6575 4533
mp 382 813 6576
intro 6577
mp 194 6572 6578
mp 119 813 6579
intro 6580
gen 6581
mp 232 813 6582
intro 6583
dne 6584
intro 6585
intro 6586
gen 6587
gen 6588
mp 237 6529 6589
intro 6590
+ 874 1
= 6592 66
imp 6593 86
all 6594
imp 6595 86
= 25 874
imp 6597 86
all 6598
imp 6599 86
= 115 861
imp 6601 86
all 6602
imp 6603 86
+ 861 1
= 6605 5
imp 6606 86
all 6607
imp 6608 86
imp 6609 123
imp 6604 6610
imp 110 6549
imp 5849 6612
all 6613
spec 127 5 813
spec 6614 884 6615
spec 6611 56 6616
= 5 884
spec 4044 884 4045
= 1 874
refl 884
law 6621
subst 6620 884 5 1026 6622
mp 6618 6619 6623
mp 6600 6617 6624
= 25 17
imp 6626 86
all 6627
imp 6628 86
= 6605 150
imp 6630 86
all 6631
imp 6632 86
imp 222 6633
imp 743 6634
= 149 480
imp 6636 86
all 6637
imp 6638 86
imp 110 6639
imp 747 6640
all 6641
= 2979 150
imp 6643 86
all 6644
imp 6645 86
imp 110 6646
imp 3460 6647
all 6648
all 6649
spec 159 5 813
spec 6650 5 6651
spec 6642 51 6652
spec 6635 1 6653
spec 99 5 813
mp 6629 6654 6655
mp 222 6656 813
mp 6596 6625 6657
intro 6658
gen 6659
gen 6660
mp 229 6591 6661
intro 6662
= 171 17
imp 6664 86
all 6665
imp 6666 86
spec 183 5 813
= 598 17
imp 6669 86
all 6670
imp 6671 86
imp 110 1264
imp 6672 6673
spec 1277 1 1278
spec 6674 5 6675
imp 620 1264
imp 123 6677
spec 212 5 813
spec 6678 1 6679
mp 110 6680 813
mp 189 6681 813
mp 188 6676 6682
mp 206 6683 813
mp 6667 6668 6684
intro 6685
dne 6686
intro 6687
intro 6688
gen 6689
gen 6690
mp 217 6663 6691
intro 6692
mp 194 6382 813
= 577 114
imp 6695 86
all 6696
imp 6697 86
spec 6696 1 813
+ 576 5
= 6700 1
= 1 135
refl 137
law 6703
subst 6702 137 17 813 6704
subst 358 17 137 6705 981
= 6700 130
+ 51 2793
+ 114 195
+ 129 6
= 1 6710
= 6710 1
+ 114 218
+ 129 5897
= 6714 1
+ 51 115
+ 51 5354
= 6717 218
spec 2538 1 2539
refl 6716
law 6720
subst 6718 115 2793 6719 6721
+ 129 218
+ 51 130
= 6723 6724
+ 260 8
+ 5 768
= 6726 6727
all 6728
spec 34 114 813
spec 6729 51 6730
spec 6725 1 6731
subst 6715 6716 6708 6722 6732
= 6710 130
refl 6709
law 6735
subst 6734 195 218 5955 6736
subst 6712 6713 6708 6733 6737
subst 6711 6709 6708 6738 6736
+ 51 114
+ 6740 1
+ 51 129
+ 6742 5
= 6743 1
+ 6742 1
= 6745 6724
+ 5897 1
+ 51 8
= 6747 6748
all 6749
spec 23 51 813
spec 6750 114 6751
spec 6746 1 6752
subst 6744 6716 6708 6722 6753
= 6700 13
= 576 1
spec 2538 51 2539
= 1 5876
= 5876 1
s 2926
+ 129 0
s 6761
= 6762 195
refl 6760
law 6764
subst 6763 2926 114 2928 6765
addS 114 0
law 6767
subst 6759 6760 320 6766 6768
refl 5863
law 6770
subst 6758 5863 320 6769 6771
subst 6756 5863 6740 6757 6772
refl 598
law 6774
subst 6755 320 6740 6773 6775
subst 6701 6741 6708 6754 6776
subst 6701 6708 6709 6739 6777
subst 6707 195 5 6060 6778
subst 6701 137 17 6706 6779
mp 6669 6699 6780
intro 6781
mp 6698 813 6782
intro 6783
gen 6784
mp 198 6694 6785
intro 6786
dne 6787
mp 6672 813 6788
intro 6789
= 114 115
= 1 2926
add0 17
law 6793
refl 5903
law 6795
subst 6792 5903 17 6794 6796
subst 6791 0 1 4139 6797
subst 3204 25 5 813 6798
mp 37 813 6799
intro 6800
dne 6801
mp 6672 813 6802
intro 6803
mp 194 6790 6804
intro 6805
dne 6806
mp 6672 813 6807
intro 6808
gen 6809
mp 109 813 6810
intro 6811
dne 6812
intro 6813
intro 6814
gen 6815
gen 6816
mp 213 6693 6817
intro 6818
imp 188 86
= 8 170
imp 6821 86
all 6822
imp 6823 86
imp 6820 6824
all 6825
imp 208 6826
all 6827
imp 104 86
imp 6829 300
all 6830
ind 208
mp 104 813 4071
intro 6833
dne 6834
intro 6835
gen 6836
mp 6831 6832 6837
= 25 320
imp 6839 86
all 6840
imp 6841 86
= 8 576
imp 6843 86
all 6844
imp 6845 86
spec 177 1 813
spec 176 17 6847
imp 6549 86
imp 6849 3482
spec 6850 1 813
imp 6549 3440
spec 177 17 813
spec 6852 1 6853
mp 123 6854 813
subst 1274 195 5 6060 6855
mp 6672 813 6856
intro 6857
mp 4034 6851 6858
mp 4038 6848 6859
subst 6846 195 5 6060 6860
mp 6842 813 6861
intro 6862
gen 6863
mp 198 6694 6864
intro 6865
dne 6866
mp 6824 813 6867
intro 6868
= 8 320
imp 6870 86
all 6871
imp 6872 86
spec 104 6 813
subst 6873 0 1 4139 6874
mp 6824 813 6875
intro 6876
mp 194 6869 6877
intro 6878
dne 6879
intro 6880
gen 6881
intro 6882
gen 6883
mp 6828 6838 6884
mp 209 6819 6885
intro 6886
= 195 0
imp 6888 86
= 6 195
imp 6890 86
all 6891
imp 6892 86
imp 6889 6893
imp 200 6894
all 6895
imp 4118 86
= 0 195
imp 6898 86
all 6899
imp 6900 86
imp 6897 6901
ind 200
mp 4118 813 1958
intro 6904
dne 6905
intro 6906
mp 6902 6903 6907
= 195 195
spec 6891 1 813
refl 195
law 6911
mp 6909 6910 6912
intro 6913
intro 6914
intro 6915
gen 6916
mp 6896 6908 6917
mp 201 6887 6918
intro 6919
mp 188 6676 813
spec 112 1 813
spec 111 5 6922
subst 383 5 1 813 6016
mp 894 6923 6924
mp 206 6921 6925
mp 6667 6668 6926
intro 6927
intro 6928
gen 6929
gen 6930
mp 192 6920 6931
intro 6932
nz 1
law 6934
+ 5 195
= 6936 4535
+ 1 6
= 6938 5943
= 6 0
imp 6939 6940
+ 1 170
= 6942 13
= 170 5
imp 6943 6944
all 6945
spec 46 195 813
spec 6946 0 6947
spec 6941 5 6948
+ 17 6
= 6950 1
+ 170 5
= 6952 1
= 1 5903
refl 4535
law 6955
subst 6954 4535 5 4537 6956
subst 6953 5 4535 6957 813
+ 51 13
= 1 6952
+ 51 17
+ 6961 5
= 6962 1
+ 51 18
= 6964 218
refl 6748
law 6966
subst 6965 8 13 5467 6967
+ 6961 1
+ 51 25
= 6969 6970
spec 6750 5 6751
spec 6971 1 6972
subst 6963 6748 6959 6968 6973
= 6952 13
refl 7
law 6976
subst 6975 6 5897 5915 6977
subst 6953 6747 6959 6974 6978
subst 6960 7 6959 6979 6977
+ 5 218
+ 17 5897
= 6982 1
+ 17 218
= 6984 6970
+ 114 8
+ 5 115
= 6986 6987
all 6988
spec 34 5 813
spec 6989 51 6990
spec 6985 1 6991
subst 6983 6748 6959 6968 6992
= 6950 25
refl 6936
law 6995
subst 6994 195 218 5955 6996
subst 6951 6981 6959 6993 6997
subst 6951 6959 7 6980 6998
subst 6951 7 4535 6958 6999
mp 6937 6949 7000
mp 6888 6935 7001
mp 86 813 7002
intro 7003
gen 7004
mp 181 813 7005
intro 7006
dne 7007
intro 7008
gen 7009
mp 184 6933 7010
intro 7011
spec 3471 1 813
+ 320 5
= 7014 195
= 1 137
refl 25
law 7017
subst 7016 25 5 813 7018
subst 383 5 25 7019 6016
= 7014 1
+ 51 42
s 25
s 137
= 1 7024
= 7024 1
+ 42 51
+ 2465 51
= 7028 1
+ 1 6961
= 6981 6748
spec 34 1 813
spec 33 51 7032
spec 7031 17 7033
+ 1 5835
+ 5 5863
= 7036 8
spec 2794 51 2795
refl 7035
law 7039
subst 7037 5835 6961 7038 7040
+ 2465 1
= 7042 6987
spec 23 1 813
spec 22 17 7044
spec 7043 51 7045
subst 7029 7035 7030 7041 7046
subst 7029 7030 7022 7034 7047
s 42
= 1 7028
+ 42 0
s 7051
+ 2465 0
s 7053
= 7054 195
add0 42
law 7056
refl 7052
law 7058
subst 7055 7051 42 7057 7059
addS 42 0
law 7061
subst 7029 7052 7049 7060 7062
refl 7027
law 7064
subst 7050 7027 7049 7063 7065
= 7024 195
refl 7023
law 7068
subst 7067 25 42 5021 7069
subst 7026 7049 7027 7066 7070
subst 7026 7027 7022 7048 7071
subst 7025 7023 7022 7072 7069
+ 6740 5
= 7074 1
+ 51 137
= 7076 218
refl 6970
law 7078
subst 7077 25 42 5021 7079
= 6741 6716
spec 6750 17 6751
spec 7081 1 7082
subst 7075 6970 7022 7080 7083
= 7014 13
= 320 1
= 1 5863
= 5863 1
= 6760 195
refl 5904
law 7090
subst 7089 5903 17 6794 7091
addS 17 0
law 7093
subst 7088 5904 170 7092 7094
refl 5835
law 7096
subst 7087 5835 170 7095 7097
subst 7086 5835 6961 7038 7098
refl 171
law 7100
subst 7085 170 6961 7099 7101
subst 7021 6969 7022 7084 7102
subst 7021 7022 7023 7073 7103
subst 7015 25 5 7020 7104
mp 172 7013 7105
intro 7106
mp 3473 813 7107
intro 7108
gen 7109
mp 109 813 7110
intro 7111
dne 7112
intro 7113
gen 7114
gen 7115
mp 178 7012 7116
intro 7117
spec 132 1 813
+ 115 5
= 7120 18
= 5501 115
= 5354 114
imp 7122 7123
+ 260 17
+ 7125 1
= 7126 8
= 7125 5
imp 7127 7128
all 7129
spec 40 115 813
spec 7130 17 7131
spec 7124 5 7132
+ 5354 17
= 7134 1
+ 1 2465
+ 135 5
= 1 7137
= 7137 1
+ 2467 5
= 7140 1
+ 5 2793
spec 6989 1 6990
spec 32 114 7143
+ 17 5354
= 7145 25
refl 6987
law 7147
subst 7146 115 2793 6719 7148
+ 2467 1
+ 17 130
= 7150 7151
= 161 6986
all 7153
spec 23 5 813
spec 7154 114 7155
spec 7152 1 7156
subst 7141 6987 7142 7149 7157
subst 7141 7142 7136 7144 7158
= 7137 13
refl 161
law 7161
subst 7160 137 2465 2540 7162
subst 7139 7042 7136 7159 7163
subst 7138 161 7136 7164 7162
+ 2793 5
+ 5 129
+ 7167 17
= 7168 1
+ 1 137
+ 5 135
= 7171 8
refl 7170
law 7173
subst 7172 137 2465 2540 7174
+ 7167 1
+ 5 130
= 7176 7177
spec 22 114 7044
spec 7178 5 7179
subst 7169 7170 7136 7175 7180
= 7134 42
refl 7120
law 7183
subst 7182 115 2793 6719 7184
subst 7135 7166 7136 7181 7185
subst 7135 7136 161 7165 7186
subst 7135 161 18 813 7187
mp 7121 7133 7188
mp 116 7119 7189
intro 7190
mp 134 813 7191
intro 7192
gen 7193
mp 164 813 7194
intro 7195
dne 7196
intro 7197
gen 7198
gen 7199
gen 7200
mp 169 7118 7201
intro 7202
+ 693 1
= 7204 148
imp 7205 86
all 7206
imp 7207 86
+ 1692 1
= 7209 693
imp 7210 86
all 7211
imp 7212 86
+ 4618 482
+ 693 7214
= 7215 148
spec 7211 7214 813
* 17 129
+ 7218 61
+ 1692 7219
= 7220 3046
+ 686 17
= 1 7222
refl 5511
law 7224
subst 7223 5511 129 813 7225
subst 1497 129 5511 7226 3602
* 7222 5
+ 7218 7228
+ 1692 7229
* 7222 1
= 7230 7231
= 1 5354
refl 115
law 7234
subst 7233 115 17 813 7235
subst 358 17 115 7236 981
= 7230 1
+ 4618 2300
+ 2257 7239
+ 61 7240
* 5511 115
* 7222 5354
= 1 7243
= 7243 1
+ 5 260
* 7246 2793
+ 17 686
* 7248 7167
= 7249 1
+ 61 4618
+ 2257 2300
+ 7251 7252
+ 4755 7218
+ 4750 2303
+ 7254 7255
= 7256 1
+ 4618 7252
+ 61 7258
+ 7218 7255
+ 4755 7260
+ 4755 1
= 7261 7262
+ 4750 1
+ 7218 7264
+ 7218 1
+ 4750 7266
= 7265 7267
+ 2300 8
+ 2300 1
+ 5 7270
= 7269 7271
all 7272
spec 34 4618 813
spec 7273 2257 7274
spec 7268 2300 7275
refl 7259
law 7277
subst 7263 7258 7240 7276 7278
+ 7254 1
+ 4755 7266
= 7280 7281
+ 4757 5
+ 7283 1
+ 4757 8
= 7284 7285
all 7286
spec 23 61 813
spec 7287 4618 7288
spec 7282 7252 7289
subst 7257 7259 7241 7279 7290
* 5 2793
* 260 2793
+ 7292 7293
* 17 7167
* 686 7167
+ 7295 7296
= 7297 1
+ 7251 7293
+ 7254 7296
= 7300 7280
= 7296 1
+ 449 693
+ 718 1692
= 7304 1
+ 2257 693
+ 4750 1692
= 7307 7264
refl 7306
law 7309
subst 7308 693 2300 2381 7310
+ 1 1692
= 7304 7312
spec 2216 1 2217
refl 7303
law 7315
subst 7313 449 2257 7314 7316
subst 7305 7306 7252 7311 7317
* 686 8
+ 718 750
= 7319 7320
spec 5787 1 5788
spec 7321 114 7322
subst 7302 7303 7252 7318 7323
refl 7299
law 7325
subst 7301 7293 7252 7324 7326
+ 1 7296
= 7297 7328
= 7295 1
+ 56 4618
+ 66 7218
+ 1 7218
= 7332 7333
= 67 2007
spec 63 5 813
spec 7335 1 7336
refl 7331
law 7338
subst 7334 56 61 7337 7339
* 114 8
+ 150 364
= 7341 7342
all 7343
spec 71 5 813
spec 7344 1 7345
spec 69 114 7346
subst 7330 7331 7251 7340 7347
refl 7294
law 7349
subst 7329 7292 7251 7348 7350
subst 7298 7299 7253 7327 7351
* 7248 1
+ 67 750
= 7353 7354
* 137 1
+ 364 56
= 7356 7357
all 7358
spec 77 5 813
spec 7359 260 7360
spec 7355 2793 7361
subst 7250 7294 7253 7352 7362
subst 7250 7253 7241 7291 7363
* 7246 115
* 7248 5354
= 7366 7353
refl 7365
law 7368
subst 7367 115 2793 6719 7369
* 1 5354
= 7243 7371
spec 5088 5 5089
refl 7242
law 7374
subst 7372 5511 7246 7373 7375
subst 7245 7365 7247 7370 7376
subst 7245 7247 7241 7364 7377
subst 7244 7242 7241 7378 7375
+ 2257 4618
+ 61 7380
+ 2300 7381
+ 4750 7218
+ 4755 7383
+ 2303 7384
= 7385 1
+ 2300 7380
+ 61 7387
+ 2303 7383
+ 4755 7389
= 7390 7262
= 7389 1
+ 2300 4618
+ 2257 7393
+ 2303 7218
+ 4750 7395
= 7396 7264
+ 2303 1
+ 1 2303
= 7398 7399
spec 15 2300 813
spec 7400 4618 7401
refl 7394
law 7403
subst 7397 7393 7239 7402 7404
+ 2303 7264
+ 4750 7398
= 7406 7407
* 260 680
+ 7409 8
+ 7409 1
+ 5 7411
= 7410 7412
all 7413
spec 34 2300 813
spec 7414 2257 7415
spec 7408 4618 7416
subst 7392 7394 7240 7405 7417
refl 7388
law 7419
subst 7391 7387 7240 7418 7420
+ 2303 7262
+ 4755 7398
= 7422 7423
spec 7414 61 7415
spec 7424 7380 7425
subst 7386 7388 7241 7421 7426
* 5511 1
+ 4618 7428
+ 2300 7429
+ 2303 7229
= 7431 7398
= 7229 1
+ 61 2257
+ 4618 7434
+ 4755 4750
+ 7218 7436
= 7437 1
+ 4618 2257
+ 61 7439
+ 7218 4750
+ 4755 7441
= 7442 7262
= 7266 7333
spec 15 4618 813
spec 7444 2257 7445
refl 7440
law 7447
subst 7443 7439 7380 7446 7448
+ 7218 7262
= 7450 7281
spec 7273 61 7274
spec 7451 2257 7452
subst 7438 7440 7381 7449 7453
= 7229 7266
= 7228 1
* 7246 1
* 7248 5
= 7458 1
+ 56 449
+ 66 718
= 7461 1
+ 61 449
+ 4755 718
= 7464 7262
refl 7463
law 7466
subst 7465 449 2257 7314 7467
= 7461 5756
refl 7460
law 7470
subst 7469 56 61 7337 7471
subst 7462 7463 7434 7468 7472
spec 7355 1 7361
subst 7459 7460 7434 7473 7474
= 7228 61
refl 7428
law 7477
subst 7476 5511 7246 7373 7478
subst 7456 7457 7434 7475 7479
refl 7429
law 7481
subst 7455 7428 7434 7480 7482
subst 7433 7435 7381 7454 7483
refl 7430
law 7485
subst 7432 7429 7381 7484 7486
+ 1 7229
= 7230 7488
+ 693 7429
refl 7490
law 7491
subst 7489 693 2300 2381 7492
subst 7238 7430 7382 7487 7493
subst 7238 7382 7241 7427 7494
subst 7238 7241 7242 7379 7495
subst 7232 115 17 7237 7496
subst 7221 5511 129 7227 7497
mp 7216 7217 7498
intro 7499
mp 7213 813 7500
intro 7501
gen 7502
mp 118 813 7503
intro 7504
dne 7505
mp 7208 813 7506
intro 7507
gen 7508
mp 133 813 7509
intro 7510
dne 7511
intro 7512
intro 7513
gen 7514
gen 7515
gen 7516
gen 7517
mp 160 7203 7518
intro 7519
+ 260 114
+ 7521 1
= 7522 135
imp 7523 86
all 7524
imp 7525 86
+ 686 129
+ 7527 1
= 7528 7521
imp 7529 86
all 7530
imp 7531 86
+ 7521 8
= 7533 135
spec 7530 8 813
+ 7527 18
= 7536 2793
+ 7222 1
= 7536 7538
= 7536 1
+ 114 260
+ 5 7541
+ 1 7542
+ 5511 115
+ 7222 5354
= 1 7545
= 7545 1
+ 7246 2793
+ 7248 7167
= 7549 1
+ 1 7541
+ 5 7551
spec 32 7541 7143
+ 260 2793
+ 5 7554
+ 686 7167
+ 17 7556
= 7557 25
= 7556 1
+ 1 7521
+ 5 7527
= 7561 8
spec 5088 114 5089
refl 7560
law 7564
subst 7562 7521 7541 7563 7565
+ 680 8
+ 5 2424
= 7567 7568
all 7569
spec 34 260 813
spec 7570 1 7571
spec 4983 114 7572
subst 7559 7560 7551 7566 7573
refl 7555
law 7575
subst 7558 7554 7551 7574 7576
+ 7248 1
+ 17 1256
= 7578 7579
spec 7154 260 7155
spec 7580 2793 7581
subst 7550 7555 7552 7577 7582
subst 7550 7552 7543 7553 7583
+ 7246 115
+ 7248 5354
= 7586 7578
refl 7585
law 7588
subst 7587 115 2793 6719 7589
+ 1 5354
= 7545 7591
refl 7544
law 7593
subst 7592 5511 7246 7373 7594
subst 7547 7585 7548 7590 7595
subst 7547 7548 7543 7584 7596
subst 7546 7544 7543 7597 7594
+ 7541 13
+ 129 686
+ 7600 5433
= 7601 1
+ 1 7246
+ 114 7603
+ 5 7248
+ 129 7605
= 7606 1
+ 114 7246
+ 1 7608
+ 129 7248
+ 5 7610
= 7611 8
+ 129 25
= 7613 7151
spec 6729 5 6730
spec 7614 260 7615
refl 7609
law 7617
subst 7612 7608 7542 7616 7618
+ 129 8
= 7620 7177
spec 6729 1 6730
spec 7621 7246 7622
subst 7607 7609 7543 7619 7623
+ 260 13
+ 114 7625
+ 686 5433
+ 129 7627
= 7628 130
= 7627 1
+ 1 5511
+ 5 7222
= 7632 8
refl 7631
law 7634
subst 7633 5511 7246 7373 7635
spec 4983 5 7572
subst 7630 7631 7603 7636 7637
refl 7626
law 7639
subst 7629 7625 7603 7638 7640
+ 7600 1
+ 129 1256
= 7642 7643
= 5512 6726
all 7645
spec 23 114 813
spec 7646 260 7647
spec 7644 13 7648
subst 7602 7626 7604 7641 7649
subst 7602 7604 7543 7624 7650
+ 7541 8
+ 7600 18
= 7653 7642
refl 7652
law 7655
subst 7654 8 13 5467 7656
+ 1 18
= 7536 7658
refl 7533
law 7660
subst 7659 7521 7541 7563 7661
subst 7540 7652 7599 7657 7662
subst 7540 7599 7543 7651 7663
subst 7540 7543 7544 7598 7664
subst 7539 115 17 7237 7665
subst 7537 5511 129 7227 7666
mp 7534 7535 7667
intro 7668
mp 7532 813 7669
intro 7670
gen 7671
mp 118 813 7672
intro 7673
dne 7674
mp 7526 813 7675
intro 7676
gen 7677
mp 133 813 7678
intro 7679
dne 7680
intro 7681
intro 7682
gen 7683
gen 7684
gen 7685
gen 7686
mp 147 7520 7687
intro 7688
= 7620 17
spec 3458 8 813
+ 260 18
= 7692 1
= 7692 13
= 1 7125
refl 5354
law 7696
subst 7695 5354 114 813 7697
refl 114
law 7699
subst 1466 114 5354 7698 7700
+ 1 7167
+ 7125 5
= 1 7703
= 7703 1
+ 17 260
+ 7706 5
= 7707 1
+ 5 2537
spec 32 129 7143
+ 17 5511
= 7711 25
spec 4742 1 4743
refl 7177
law 7714
subst 7712 130 2537 7713 7715
+ 7706 1
+ 17 768
= 7717 7718
spec 7154 129 7155
spec 7719 1 7720
subst 7708 7177 7709 7716 7721
subst 7708 7709 7702 7710 7722
= 7703 13
spec 4742 5 4743
refl 5501
law 7726
subst 7724 5354 7167 7725 7727
subst 7705 7176 7702 7723 7728
subst 7704 5501 7702 7729 7727
+ 129 13
+ 260 5433
= 7732 1
+ 5 7125
= 7734 8
refl 7591
law 7736
subst 7735 5354 7167 7725 7737
spec 4984 1 4985
spec 6728 5 7739
subst 7733 7591 7702 7738 7740
= 7692 768
refl 7620
law 7743
subst 7742 8 13 5467 7744
subst 7693 7731 7702 7741 7745
subst 7693 7702 5501 7730 7746
subst 7694 5354 114 7701 7747
subst 7693 115 17 7237 7748
mp 7690 7691 7749
intro 7750
mp 3460 813 7751
intro 7752
gen 7753
mp 118 813 7754
intro 7755
dne 7756
mp 5849 813 7757
intro 7758
gen 7759
mp 118 813 7760
intro 7761
dne 7762
intro 7763
intro 7764
gen 7765
gen 7766
gen 7767
mp 128 7689 7768
intro 7769
= 4535 1
spec 108 0 813
= 5903 1
subst 7773 5 1 813 4537
mp 7771 7772 7774
intro 7775
intro 7776
gen 7777
gen 7778
mp 113 7770 7779
intro 7780
spec 102 1 813
mp 3 7782 3146
intro 7783
gen 7784
mp 105 7781 7785
intro 7786
= 5943 1
spec 97 0 813
mp 7788 7789 5947
intro 7790
gen 7791
mp 100 7787 7792
intro 7793
* 1 0
= 7795 0
spec 92 0 813
mul0 1
law 7798
mp 7796 7797 7799
intro 7800
gen 7801
mp 95 7794 7802
intro 7803
spec 87 51 813
spec 53 1 813
mp 53 7805 7806
intro 7807
gen 7808
mp 90 7804 7809
intro 7810
* 66 195
* 5 195
* 17 7813
= 7812 7814
imp 81 7815
all 7816
* 56 0
* 5 7795
= 7818 7819
ind 81
* 66 0
= 7822 1
= 883 67
= 1 886
refl 7795
law 7826
subst 7825 7795 0 7799 7827
refl 886
law 7829
subst 7824 0 7795 7828 7830
= 1 883
subst 7832 886 0 1005 7830
subst 1949 886 7819 7831 7833
mul0 56
law 7835
subst 7823 0 7819 7834 7836
mp 7820 7821 7837
* 545 6
= 7839 1
+ 79 66
* 545 5
+ 7842 545
= 7843 1
+ 80 66
* 114 66
+ 7846 545
= 7847 1
+ 56 5
* 17 7849
+ 66 17
* 114 7851
= 7852 364
* 17 6
= 1 7854
mulS 5 1
law 7856
refl 7813
law 7858
subst 7855 7813 7849 7857 7859
refl 7850
law 7861
subst 7853 7849 7813 7860 7862
= 1 7852
* 114 343
+ 7846 364
= 7865 7866
* 129 8
+ 480 482
= 7868 7869
all 7870
spec 71 17 813
spec 7871 56 7872
spec 7867 5 7873
subst 7864 7850 7845 7874 7862
subst 7848 7850 7814 7863 7875
+ 1 545
= 7843 7877
refl 7841
law 7879
subst 7878 79 80 813 7880
subst 7844 7845 7814 7876 7881
mulS 66 1
law 7883
subst 7840 7841 7814 7882 7884
intro 7885
gen 7886
mp 7817 7838 7887
gen 7888
gen 7889
mp 84 7811 7890
intro 7891
* 5477 5
= 7893 1
* 1 18
* 5 5477
= 7896 1
+ 2007 61
+ 4618 4755
= 7899 1
+ 67 61
+ 150 4755
= 7902 2877
spec 63 1 813
spec 62 5 7904
refl 7901
law 7906
subst 7903 61 56 7905 7907
+ 1 4755
= 7899 7909
spec 62 17 7904
refl 7898
law 7912
subst 7910 2007 67 7911 7913
subst 7900 7901 74 7908 7914
* 5 115
+ 4618 56
= 7916 7917
spec 71 1 813
spec 70 17 7919
spec 7918 5 7920
subst 7897 7898 74 7915 7921
* 5477 1
* 1 5477
= 7923 7924
spec 63 18 813
spec 7925 1 7926
subst 7894 7895 74 7922 7927
gen 7928
gen 7929
gen 7930
mp 78 7892 7931
intro 7932
* 17 6936
* 17 195
+ 66 7935
= 7934 7936
imp 69 7937
all 7938
* 5 5943
+ 56 886
= 7940 7941
ind 69
* 17 4535
= 7944 1
= 66 1
+ 56 0
+ 66 0
= 7948 343
refl 7947
law 7950
subst 7949 0 886 7833 7951
= 1 7948
add0 56
law 7954
subst 7953 7947 56 7955 7951
subst 7946 7947 7941 7952 7956
= 7944 67
refl 7940
law 7959
subst 7958 5943 1 5947 7960
subst 7945 56 7941 7957 7961
mp 7942 7943 7962
* 114 6950
= 7964 1
* 17 9
s 18
* 114 7967
= 7968 1
+ 65 17
* 114 18
+ 7971 114
= 7972 1
+ 68 17
+ 545 150
+ 7975 114
= 7976 1
+ 67 17
+ 66 7978
+ 150 114
+ 545 7980
= 7981 546
* 114 6
= 1 7983
mulS 17 1
law 7985
refl 7935
law 7987
subst 7984 7935 7978 7986 7988
refl 7979
law 7990
subst 7982 7978 7935 7989 7991
+ 7975 1
+ 545 2877
= 7993 7994
+ 3208 1
+ 603 8
= 7996 7997
all 7998
spec 23 66 813
spec 7999 67 8000
spec 7995 17 8001
subst 7977 7979 7936 7992 8002
= 7972 2793
refl 7970
law 8005
subst 8004 65 68 813 8006
subst 7973 7974 7936 8003 8007
mulS 17 8
law 8009
subst 7969 7970 7936 8008 8010
= 7964 364
addS 5 1
law 8013
refl 7934
law 8015
subst 8012 6936 9 8014 8016
subst 7965 7966 7936 8011 8017
intro 8018
gen 8019
mp 7939 7963 8020
gen 8021
gen 8022
mp 72 7933 8023
intro 8024
* 195 5
= 7813 8026
imp 62 8027
all 8028
= 7795 48
ind 62
= 886 1
subst 6515 48 0 6514 6517
subst 8032 0 48 8033 7799
mp 8030 8031 8034
= 7854 1
= 7851 1
+ 61 5
* 6 17
= 1 8039
spec 59 1 813
spec 58 5 8041
refl 8026
law 8043
subst 8040 8026 8038 8042 8044
= 7851 42
refl 7849
law 8047
subst 8046 56 61 813 8048
subst 8037 8038 8026 8045 8049
subst 8036 7849 8026 8050 7857
intro 8051
gen 8052
mp 8029 8035 8053
gen 8054
mp 64 8025 8055
intro 8056
* 6 195
+ 7813 195
= 8058 8059
imp 58 8060
all 8061
+ 7795 0
= 6198 8063
ind 58
= 6202 1
+ 886 0
= 1 8067
add0 7795
law 8069
refl 8063
law 8071
subst 8068 8063 7795 8070 8072
subst 1949 7795 8063 8073 7828
subst 8066 0 8063 8074 6206
mp 8064 8065 8075
* 170 6
= 8077 1
+ 3490 170
= 8079 1
+ 57 6
+ 66 5
+ 8082 170
= 8083 1
+ 57 5
s 8085
+ 8082 17
s 8087
= 8088 1
+ 7849 1
s 8090
+ 7851 5
s 8092
= 8093 1
+ 7849 195
+ 7851 6
= 8096 6938
refl 8095
law 8098
subst 8097 7849 7813 7860 8099
= 1 8096
addS 7849 1
law 8102
subst 8101 8095 8091 8103 8099
subst 8094 8095 8059 8100 8104
= 8088 195
+ 8082 1
+ 343 5
= 8107 8108
+ 3137 1
+ 546 5
= 8110 8111
all 8112
spec 29 56 813
spec 8113 1 8114
spec 8109 5 8115
refl 8086
law 8117
subst 8106 8085 8090 8116 8118
subst 8089 8091 8059 8105 8119
addS 57 5
law 8121
subst 8084 8086 8059 8120 8122
= 8079 6942
subst 8124 55 57 813 6333
subst 8080 8081 8059 8123 8125
mulS 6 1
law 8127
subst 8078 6331 8059 8126 8128
intro 8129
gen 8130
mp 8062 8076 8131
gen 8132
mp 60 8057 8133
intro 8134
= 884 1
+ 7795 1
+ 886 5
= 8138 1
= 8138 13
refl 8137
law 8141
subst 8140 7795 0 7799 8142
subst 8139 2 1 3146 8143
mulS 1 0
law 8145
subst 8136 8137 1 8144 8146
gen 8147
mp 54 8135 8148
intro 8149
* 0 195
= 8151 0
imp 49 8152
all 8153
* 0 0
= 8155 0
ind 49
mul0 0
law 8158
mp 8156 8157 8159
* 0 6
= 8161 1
+ 48 0
+ 3149 0
= 8164 1
add0 48
law 8166
subst 8165 48 0 813 8167
mulS 0 1
law 8169
subst 8162 8163 0 8168 8170
intro 8171
gen 8172
mp 8154 8160 8173
mp 50 8150 8174
intro 8175
= 115 25
= 114 17
imp 8177 8178
= 130 8
imp 8180 3223
all 8181
spec 40 17 813
spec 8182 5 8183
spec 8179 1 8184
= 137 1
= 2465 1
spec 14 5 5937
subst 8187 13 8 8188 813
subst 8186 42 8 8189 5021
mp 36 8185 8190
intro 8191
gen 8192
gen 8193
gen 8194
mp 47 8176 8195
intro 8196
+ 17 195
= 8198 6936
imp 8199 37
imp 38 8200
all 8201
= 4535 5943
imp 8203 106
ind 38
subst 7773 5943 1 5947 813
subst 619 4535 1 8206 6957
intro 8207
mp 8204 8205 8208
= 7023 9
inj 25 8
law 8211
+ 114 6
= 8213 1
subst 8214 6936 9 8014 813
= 1 8213
addS 17 1
law 8217
refl 8198
law 8219
subst 8216 8198 7023 8218 8220
subst 7026 8198 9 8215 8221
mp 8210 8212 8222
mp 36 813 8223
intro 8224
intro 8225
gen 8226
mp 8202 8209 8227
gen 8228
gen 8229
mp 41 8197 8230
intro 8231
+ 114 18
= 8233 1
+ 5477 5
= 8235 1
+ 5433 1
+ 5566 1
+ 17 115
= 8238 8239
spec 7154 17 7155
spec 8240 1 8241
= 8235 13
spec 2794 5 2795
refl 19
law 8245
subst 8243 18 5433 8244 8246
subst 8236 8237 31 8242 8247
= 1 8235
+ 5477 1
+ 114 25
= 8250 8251
= 5501 7620
all 8253
spec 23 17 813
spec 8254 5 8255
spec 8252 1 8256
subst 8249 19 20 8257 8246
subst 8234 19 31 8248 8258
gen 8259
gen 8260
gen 8261
mp 35 8232 8262
intro 8263
+ 17 13
+ 137 17
= 1 8266
spec 8254 1 8255
spec 7153 5 8268
refl 26
law 8270
subst 8267 26 8265 8269 8271
= 8233 115
refl 20
law 8274
subst 8273 8 13 5467 8275
subst 8234 8265 26 8272 8276
subst 8236 20 26 8277 8257
gen 8278
gen 8279
gen 8280
mp 30 8264 8281
intro 8282
+ 18 195
+ 17 6936
= 8284 8285
imp 21 8286
all 8287
+ 8 0
+ 5 5943
= 8289 8290
ind 21
+ 18 0
= 8293 1
= 18 25
= 1 4535
refl 5943
law 8297
subst 8296 5943 1 5947 8298
refl 8
law 8300
subst 8295 1 5943 8299 8301
add0 8
law 8303
subst 8294 8 8290 8302 8304
mp 8291 8292 8305
+ 5477 6
= 8307 1
s 19
s 8235
= 8310 1
s 20
s 8233
= 8313 1
+ 17 9
+ 114 7967
= 8316 115
= 1 6950
subst 8318 6936 9 8014 6996
refl 8315
law 8320
subst 8317 9 6936 8319 8321
= 1 8316
addS 17 8
law 8324
subst 8323 8315 8312 8325 8321
subst 8314 8315 8285 8322 8326
= 8310 195
refl 8309
law 8329
subst 8328 19 20 813 8330
subst 8311 8312 8285 8327 8331
addS 18 1
law 8333
subst 8308 8309 8285 8332 8334
intro 8335
gen 8336
mp 8288 8306 8337
gen 8338
gen 8339
mp 24 8283 8340
intro 8341
+ 195 5
= 6936 8343
imp 14 8344
all 8345
= 5943 2
ind 14
= 1 994
refl 2
law 8350
subst 8349 2 1 3146 8351
subst 7771 1 2 8352 5947
mp 8347 8348 8353
= 7967 1
s 13
+ 6 17
= 1 8357
spec 11 1 813
spec 10 5 8359
refl 8343
law 8361
subst 8358 8343 8356 8360 8362
= 7967 195
refl 9
law 8365
subst 8364 8 13 813 8366
subst 8355 8356 8343 8363 8367
subst 6951 9 8343 8368 8014
intro 8369
gen 8370
mp 8346 8354 8371
gen 8372
mp 16 8342 8373
intro 8374
+ 6 195
s 6936
= 8376 8377
imp 10 8378
all 8379
+ 195 0
= 8381 5944
ind 10
+ 6 0
= 8384 1
subst 6890 1 5943 8299 6912
add0 195
law 8387
subst 8385 195 5944 8386 8388
mp 8382 8383 8389
+ 170 6
= 8391 1
s 7
s 6952
= 8394 1
s 9
s 7967
= 8397 195
refl 8396
law 8399
subst 8398 9 6936 8319 8400
= 8394 195
refl 8393
law 8403
subst 8402 7 9 813 8404
subst 8395 8396 8377 8401 8405
addS 6 1
law 8407
subst 8392 8393 8377 8406 8408
intro 8409
gen 8410
mp 8380 8390 8411
gen 8412
mp 12 8375 8413
intro 8414
+ 0 195
= 8416 195
imp 3 8417
all 8418
= 998 0
ind 3
mp 8420 8421 1000
+ 0 6
= 8423 1
s 2
s 994
= 8426 195
refl 8425
law 8428
subst 8427 2 1 813 8429
addS 0 1
law 8431
subst 8424 8425 195 8430 8432
intro 8433
gen 8434
mp 8419 8422 8435
mp 4 8415 8436"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 * n3) + (n1 * n4)) = (((n0 * n5) + (n1 * n6)) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 * n3) + (n1 * n4)) = (((n0 * n5) + (n1 * n6)) + n2)))))))))) :=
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
