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
  peanis_table% "v n3
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
* 9 1
= 10 0
imp 11 5
all 12
imp 13 5
v n2
= 10 15
imp 16 5
all 17
imp 18 5
= 10 3
imp 20 5
all 21
imp 22 5
imp 14 19
imp 23 24
all 25
imp 26 5
imp 19 27
imp 28 5
imp 29 5
imp 14 30
imp 31 5
v n6
* 33 0
v n5
* 35 15
+ 34 36
* 33 9
* 35 1
+ 38 39
+ 40 3
= 37 41
imp 42 5
all 43
imp 44 5
imp 45 5
all 46
imp 47 5
imp 48 5
all 49
imp 50 5
imp 51 5
all 52
imp 53 5
imp 32 54
imp 8 55
all 56
all 57
all 58
all 59"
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
= 115 576
imp 739 86
all 740
imp 741 86
imp 742 734
all 743
all 744
all 745
imp 738 746
all 747
= 115 0
imp 749 86
all 750
imp 751 86
imp 752 734
all 753
all 754
all 755
ind 738
* 260 0
+ 758 148
+ 447 482
+ 760 114
= 759 761
imp 762 86
all 763
imp 764 86
imp 765 86
all 766
imp 767 86
imp 768 86
all 769
imp 770 86
hyp
spec 731 0 772
* 129 0
* 114 51
+ 774 775
+ 480 364
+ 777 17
= 776 778
imp 779 86
all 780
imp 781 86
imp 782 86
all 783
imp 784 86
spec 769 51 772
* 114 0
* 17 51
+ 787 788
+ 787 67
+ 790 5
= 789 791
imp 792 86
all 793
imp 794 86
spec 783 0 772
* 17 0
* 5 51
+ 797 798
* 5 0
+ 797 800
+ 801 1
= 799 802
spec 793 0 772
+ 787 797
+ 805 1
= 789 806
= 1 5
= 67 17
imp 809 86
all 810
imp 811 86
imp 272 272
imp 268 813
all 814
imp 815 86
imp 812 816
imp 817 86
imp 818 86
imp 259 819
imp 820 86
= 67 260
imp 822 86
all 823
imp 824 86
= 56 686
imp 826 86
all 827
imp 828 86
imp 264 272
imp 829 830
all 831
imp 832 86
imp 255 833
imp 834 86
imp 835 86
imp 825 836
imp 837 86
imp 829 517
all 839
imp 840 86
imp 268 841
imp 842 86
imp 843 86
imp 264 844
imp 845 86
imp 846 106
imp 838 847
all 848
= 67 686
imp 850 86
all 851
imp 852 86
= 56 680
imp 854 86
all 855
imp 856 86
imp 857 273
all 858
imp 859 86
imp 259 860
imp 861 86
imp 862 86
imp 853 863
imp 864 86
imp 857 282
all 866
imp 867 86
imp 272 868
imp 869 86
imp 870 86
imp 829 871
imp 872 86
imp 873 106
imp 865 874
all 875
all 876
spec 295 17 772
spec 877 5 878
spec 849 1 879
spec 292 5 880
mp 664 881 772
= 364 114
imp 883 86
all 884
imp 885 86
imp 268 268
imp 247 887
all 888
imp 889 86
imp 886 890
imp 891 86
imp 892 86
imp 424 893
imp 894 86
spec 301 17 772
mp 752 896 772
refl 17
law 898
subst 358 17 0 897 899
spec 311 5 772
subst 895 0 17 900 901
mp 821 882 902
refl 1
law 904
subst 808 1 5 903 905
= 789 1
+ 801 5
+ 805 17
= 1 909
= 909 1
+ 0 5
spec 3 5 772
= 909 42
= 805 1
+ 0 0
add0 0
law 917
+ 0 800
+ 0 797
= 920 2
mul0 5
law 922
refl 919
law 924
subst 921 800 0 923 925
+ 1 797
= 805 927
mul0 17
law 929
refl 801
law 931
subst 928 797 0 930 932
subst 915 919 916 926 933
subst 915 916 0 918 934
refl 908
law 936
subst 914 801 0 935 937
subst 911 912 5 913 938
subst 910 908 5 939 937
+ 0 798
+ 0 788
= 942 2
spec 53 5 772
refl 941
law 945
subst 943 798 5 944 946
+ 1 788
= 789 948
refl 799
law 950
subst 949 797 0 930 951
subst 907 941 912 947 952
subst 907 912 5 913 953
subst 907 5 908 940 954
subst 807 5 1 906 955
mp 803 804 956
intro 957
mp 795 796 958
intro 959
mp 785 786 960
intro 961
mp 771 773 962
intro 963
intro 964
intro 965
gen 966
gen 967
gen 968
mp 756 757 969
imp 357 86
= 114 0
imp 972 383
= 218 129
imp 974 86
all 975
imp 976 86
+ 482 5
= 978 114
imp 979 86
all 980
imp 981 86
imp 982 86
imp 544 983
imp 984 86
imp 977 985
imp 986 86
imp 973 987
imp 988 86
imp 989 86
all 990
imp 382 358
= 393 129
imp 993 86
all 994
imp 995 86
imp 996 86
imp 392 997
imp 998 86
imp 388 999
imp 1000 86
imp 992 1001
imp 1002 86
imp 1003 86
all 1004
imp 1005 86
spec 408 5 772
spec 1006 17 1007
* 686 17
+ 691 1009
* 686 1
+ 696 1011
+ 1012 260
= 1010 1013
imp 1014 86
all 1015
imp 1016 86
imp 1017 86
all 1018
imp 1019 86
imp 1020 86
all 1021
imp 1022 86
imp 1023 86
all 1024
imp 1025 86
* 677 114
* 680 17
+ 1027 1028
* 677 5
* 680 1
+ 1030 1031
+ 1032 686
= 1029 1033
imp 1034 86
all 1035
imp 1036 86
imp 1037 86
all 1038
imp 1039 86
imp 1040 86
all 1041
imp 1042 86
imp 1043 86
all 1044
imp 1045 86
= 171 260
imp 1047 86
all 1048
imp 1049 86
imp 1050 980
imp 1051 86
+ 693 682
+ 447 684
+ 1054 686
= 1053 1055
imp 1056 86
all 1057
imp 1058 86
imp 1059 86
all 1060
imp 1061 86
imp 1062 86
all 1063
imp 1064 86
imp 1065 86
all 1066
= 364 260
imp 1068 86
all 1069
imp 1070 86
imp 829 268
imp 272 1072
all 1073
imp 1074 86
imp 1071 1075
imp 1076 86
imp 1077 86
imp 416 1078
imp 1079 86
= 25 686
imp 1081 86
all 1082
imp 1083 86
= 115 680
imp 1085 86
all 1086
imp 1087 86
imp 857 247
imp 268 1089
all 1090
imp 1091 86
imp 829 1092
imp 1093 86
imp 1094 86
imp 272 1095
imp 1096 86
v n9
* 1098 17
+ 715 1099
* 1098 1
+ 718 1101
+ 1102 129
= 1100 1103
imp 1104 86
all 1105
imp 1106 86
imp 1107 86
all 1108
imp 1109 86
imp 1110 86
all 1111
imp 1112 86
imp 1113 86
all 1114
imp 1115 86
imp 1097 1116
imp 1088 1117
= 130 677
imp 1119 86
all 1120
imp 1121 86
imp 264 656
all 1123
imp 1124 86
imp 247 1125
imp 1126 86
imp 1127 86
imp 268 1128
imp 1129 86
+ 691 716
+ 696 449
+ 1132 129
= 1131 1133
imp 1134 86
all 1135
imp 1136 86
imp 1137 86
all 1138
imp 1139 86
imp 1140 86
all 1141
imp 1142 86
imp 1143 86
all 1144
imp 1145 86
imp 1130 1146
imp 1122 1147
all 1148
= 115 1098
imp 1150 86
all 1151
imp 1152 86
imp 1153 734
all 1154
all 1155
spec 1156 5 772
spec 1149 129 1157
spec 1118 17 1158
s 686
= 171 1160
imp 1161 86
all 1162
imp 1163 86
= 598 6
imp 1165 86
all 1166
imp 1167 86
imp 1168 123
spec 411 5 772
spec 1169 260 1170
+ 260 1
= 1172 1160
imp 1173 86
all 1174
imp 1175 86
= 598 686
imp 1177 86
all 1178
imp 1179 86
+ 686 1
= 1181 5
imp 1182 86
all 1183
imp 1184 86
= 598 5
imp 1186 86
all 1187
imp 1188 86
imp 1185 1189
imp 1180 1190
= 577 17
imp 1192 86
all 1193
imp 1194 86
= 577 5
imp 1196 86
all 1197
imp 1198 86
imp 110 1199
imp 1195 1200
all 1201
spec 127 6 772
spec 1202 129 1203
spec 1191 578 1204
mp 1050 1205 772
mp 1176 1206 772
mp 1164 1171 1207
mp 1084 1159 1208
= 364 129
imp 1210 86
all 1211
imp 1212 86
imp 264 1072
all 1214
imp 1215 86
imp 1071 1216
imp 1217 86
imp 1218 86
imp 1213 1219
imp 1220 86
+ 260 718
+ 114 1011
= 1222 1223
imp 1224 86
all 1225
imp 1226 86
imp 1227 86
all 1228
imp 1229 86
+ 686 696
+ 129 1031
= 1231 1232
imp 1233 86
all 1234
imp 1235 86
imp 1236 86
all 1237
imp 1238 86
imp 829 1089
all 1240
imp 1241 86
imp 829 1242
imp 1243 86
imp 1244 86
imp 264 1245
imp 1246 86
imp 1247 1097
imp 1239 1248
+ 680 1030
+ 114 684
= 1250 1251
imp 1252 86
all 1253
imp 1254 86
imp 1255 86
all 1256
imp 1257 86
= 56 677
imp 1259 86
all 1260
imp 1261 86
imp 1262 247
imp 857 1263
all 1264
imp 1265 86
imp 857 1266
imp 1267 86
imp 1268 86
imp 829 1269
imp 1270 86
imp 272 1263
all 1272
imp 1273 86
imp 857 1274
imp 1275 86
imp 1276 86
imp 247 1277
imp 1278 86
imp 1271 1279
imp 1258 1280
all 1281
* 1098 5
+ 129 1283
+ 114 1101
= 1284 1285
imp 1286 86
all 1287
imp 1288 86
imp 1289 86
all 1290
imp 1291 86
= 56 1098
imp 1293 86
all 1294
imp 1295 86
imp 1296 247
imp 268 1297
all 1298
imp 1299 86
imp 1262 1300
imp 1301 86
imp 1302 86
imp 272 1303
imp 1304 86
imp 272 1297
all 1306
imp 1307 86
imp 1262 1308
imp 1309 86
imp 1310 86
imp 247 1311
imp 1312 86
imp 1305 1313
imp 1292 1314
all 1315
all 1316
spec 538 129 772
spec 1317 114 1318
spec 1282 5 1319
spec 1249 17 1320
+ 114 718
+ 260 1011
= 1322 1323
imp 1324 86
all 1325
imp 1326 86
imp 1327 86
all 1328
imp 1329 86
+ 129 696
+ 17 1031
= 1331 1332
imp 1333 86
all 1334
imp 1335 86
imp 1336 86
all 1337
imp 1338 86
+ 17 696
= 1340 1232
imp 1341 86
all 1342
imp 1343 86
imp 1344 86
all 1345
imp 1346 86
imp 1339 1347
+ 114 1030
+ 17 684
= 1349 1350
imp 1351 86
all 1352
imp 1353 86
imp 1354 86
all 1355
imp 1356 86
+ 17 1030
= 1358 1251
imp 1359 86
all 1360
imp 1361 86
imp 1362 86
all 1363
imp 1364 86
imp 1357 1365
all 1366
spec 502 129 772
spec 1367 5 1368
spec 1348 114 1369
= 129 0
= 5 114
imp 1371 1372
= 218 260
imp 1374 86
all 1375
imp 1376 86
+ 449 17
= 1378 129
imp 1379 86
all 1380
imp 1381 86
imp 1382 86
imp 1050 1383
imp 1384 86
imp 1377 1385
imp 1386 86
imp 1373 1387
imp 1388 86
= 260 0
= 1 129
imp 1390 1391
= 218 686
imp 1393 86
all 1394
imp 1395 86
= 7 686
imp 1397 86
all 1398
imp 1399 86
+ 1011 5
= 1401 260
imp 1402 86
all 1403
imp 1404 86
imp 1405 86
imp 1400 1406
imp 1407 86
imp 1396 1408
imp 1409 86
imp 1392 1410
imp 1411 86
+ 686 1031
= 1340 1413
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
all 1418
imp 1419 86
imp 1412 1420
= 1 260
imp 382 1422
= 393 686
imp 1424 86
all 1425
imp 1426 86
imp 1427 86
imp 392 1428
imp 1429 86
imp 388 1430
imp 1431 86
imp 1423 1432
imp 1433 86
+ 680 364
= 435 1435
imp 1436 86
all 1437
imp 1438 86
imp 1439 86
all 1440
imp 1441 86
imp 1434 1442
all 1443
spec 654 114 772
spec 1444 129 1445
spec 1421 5 1446
mp 1389 1447 772
mp 1330 1370 1448
mp 1230 1321 1449
imp 264 268
imp 829 1451
all 1452
imp 1453 86
imp 1213 1454
imp 1455 86
imp 1456 86
imp 1071 1457
imp 1458 86
imp 829 247
imp 857 1460
all 1461
imp 1462 86
imp 264 1463
imp 1464 86
imp 1465 86
imp 829 1466
imp 1467 86
imp 1468 1247
imp 1262 656
all 1470
imp 1471 86
imp 247 1472
imp 1473 86
imp 1474 86
imp 857 1475
imp 1476 86
imp 1477 1279
all 1478
spec 675 129 772
spec 1479 114 1480
spec 1469 17 1481
mp 1459 1482 772
mp 1221 1450 1483
mp 1080 1209 1484
* 1098 114
+ 1486 682
+ 1283 684
+ 1488 680
= 1487 1489
imp 1490 86
all 1491
imp 1492 86
imp 1493 86
all 1494
imp 1495 86
imp 1496 86
all 1497
imp 1498 86
imp 1499 86
all 1500
imp 1501 86
v n10
* 1503 114
+ 1504 1099
* 1503 5
+ 1506 1101
+ 1507 677
= 1505 1508
imp 1509 86
all 1510
imp 1511 86
imp 1512 86
all 1513
imp 1514 86
imp 1515 86
all 1516
imp 1517 86
imp 1518 86
all 1519
imp 1520 86
v n11
* 1522 114
* 1503 17
+ 1523 1524
* 1522 5
* 1503 1
+ 1526 1527
+ 1528 1098
= 1525 1529
imp 1530 86
all 1531
imp 1532 86
imp 1533 86
all 1534
imp 1535 86
imp 1536 86
all 1537
imp 1538 86
imp 1539 86
all 1540
imp 1541 86
v n12
* 1543 114
* 1522 17
+ 1544 1545
* 1543 5
* 1522 1
+ 1547 1548
+ 1549 1503
= 1546 1550
imp 1551 86
all 1552
imp 1553 86
imp 1554 86
all 1555
imp 1556 86
imp 1557 86
all 1558
imp 1559 86
imp 1560 86
all 1561
imp 1562 86
* 680 129
+ 260 1564
* 1522 1565
+ 1566 1524
= 1567 1529
imp 1568 86
all 1569
imp 1570 86
imp 1571 86
all 1572
imp 1573 86
imp 1574 86
all 1575
imp 1576 86
spec 1561 491 772
+ 129 715
* 1503 1579
* 1098 260
+ 1580 1581
= 1582 1508
imp 1583 86
all 1584
imp 1585 86
imp 1586 86
all 1587
imp 1588 86
spec 1575 114 772
+ 114 716
* 1098 1591
* 677 129
+ 1592 1593
* 260 129
+ 5 1595
* 1098 1596
+ 1597 684
+ 1598 680
= 1594 1599
imp 1600 86
all 1601
imp 1602 86
+ 1 603
spec 1587 1604 772
* 677 491
+ 1606 691
* 677 1604
+ 1608 696
+ 1609 686
= 1607 1610
spec 1601 5 772
+ 1593 260
= 1613 680
+ 1581 686
= 1615 677
* 686 129
+ 1617 1486
+ 1009 1101
+ 1619 680
= 1618 1620
+ 1 1595
* 1098 1622
+ 1623 682
+ 1624 680
= 1594 1625
imp 1621 1626
imp 1616 1627
* 1503 686
+ 1629 680
= 1630 1098
* 680 260
* 1503 129
+ 1632 1633
+ 696 1527
+ 1635 677
= 1634 1636
+ 129 718
* 1503 1638
+ 1639 1581
* 686 260
+ 1 1641
* 1503 1642
+ 1643 1283
+ 1644 677
= 1640 1645
imp 1637 1646
imp 1631 1647
all 1648
* 1522 680
+ 1650 677
= 1651 1503
* 677 686
+ 1653 1545
+ 1030 1548
+ 1655 1098
= 1654 1656
* 1522 1340
+ 1658 1629
* 680 686
+ 1 1660
* 1522 1661
+ 1662 1506
+ 1663 1098
= 1659 1664
imp 1657 1665
imp 1652 1666
all 1667
all 1668
* 1543 677
+ 1670 1098
= 1671 1522
* 1543 17
+ 1486 1673
* 1543 1
+ 1283 1675
+ 1676 1503
= 1674 1677
* 1543 1358
+ 1679 1523
+ 1 1027
* 1543 1681
+ 1682 1526
+ 1683 1503
= 1680 1684
imp 1678 1685
imp 1672 1686
all 1687
all 1688
all 1689
v n13
* 1691 1098
+ 1692 129
= 1693 1543
* 1691 17
+ 603 1695
* 1691 1
+ 480 1697
+ 1698 1522
= 1696 1699
+ 17 1283
* 1691 1701
+ 1702 1544
+ 1 1486
* 1691 1704
+ 1705 1547
+ 1706 1522
= 1703 1707
imp 1700 1708
imp 1694 1709
all 1710
all 1711
all 1712
all 1713
v n14
* 1715 260
+ 1716 129
= 1717 1691
* 1715 17
+ 603 1719
* 1715 1
+ 480 1721
+ 1722 1543
= 1720 1723
* 1715 689
* 1691 114
+ 1725 1726
* 1715 694
* 1691 5
+ 1728 1729
+ 1730 1543
= 1727 1731
imp 1724 1732
imp 1718 1733
all 1734
all 1735
all 1736
all 1737
all 1738
v n15
* 1740 260
+ 1741 129
= 1742 1715
* 1740 17
+ 603 1744
* 1740 1
+ 480 1746
+ 1747 686
= 1745 1748
* 1740 689
* 1715 114
+ 1750 1751
* 1740 694
* 1715 5
+ 1753 1754
+ 1755 686
= 1752 1756
imp 1749 1757
imp 1743 1758
all 1759
all 1760
all 1761
all 1762
all 1763
all 1764
v n16
* 1766 260
+ 1767 129
= 1768 680
* 1766 17
+ 603 1770
* 1766 1
+ 480 1772
+ 1773 686
= 1771 1774
* 1766 689
+ 1776 691
* 1766 694
+ 1778 696
+ 1779 686
= 1777 1780
imp 1775 1781
imp 1769 1782
all 1783
all 1784
all 1785
all 1786
all 1787
all 1788
all 1789
spec 709 677 772
spec 1790 680 1791
spec 1765 686 1792
spec 1739 129 1793
spec 1714 260 1794
spec 1690 114 1795
spec 1669 17 1796
spec 1649 5 1797
spec 1628 1 1798
mp 1614 1799 772
mp 1056 1800 772
mp 1611 1612 1801
intro 1802
mp 1603 1605 1803
intro 1804
mp 1589 1590 1805
intro 1806
mp 1577 1578 1807
intro 1808
mp 1563 772 1809
intro 1810
gen 1811
mp 1058 772 1812
intro 1813
dne 1814
mp 1542 772 1815
intro 1816
gen 1817
mp 1061 772 1818
intro 1819
dne 1820
mp 1521 772 1821
intro 1822
gen 1823
mp 1064 772 1824
intro 1825
dne 1826
mp 1502 772 1827
intro 1828
gen 1829
mp 1067 1485 1830
intro 1831
dne 1832
intro 1833
mp 1050 772 772
mp 979 1835 772
intro 1836
mp 1052 1834 1837
mp 1046 772 1838
intro 1839
gen 1840
mp 981 772 1841
intro 1842
dne 1843
intro 1844
mp 982 772 772
intro 1846
intro 1847
mp 984 772 1848
intro 1849
dne 1850
mp 982 1845 1851
intro 1852
mp 544 772 772
intro 1854
intro 1855
mp 984 772 1856
intro 1857
dne 1858
mp 544 1853 1859
intro 1860
mp 986 772 772
intro 1862
intro 1863
mp 988 772 1864
intro 1865
dne 1866
= 0 114
imp 1868 86
= 2 129
imp 1870 86
all 1871
imp 1872 86
= 0 1
imp 1874 86
imp 1875 222
imp 104 1876
spec 212 0 772
spec 1877 114 1878
spec 104 114 772
mp 1873 1879 1880
refl 0
law 1882
subst 193 0 114 772 1883
mp 972 772 1884
intro 1885
mp 1869 1881 1886
mp 977 1867 1887
mp 985 1861 1888
mp 1026 772 1889
intro 1890
gen 1891
mp 991 1008 1892
intro 1893
dne 1894
mp 733 772 1895
intro 1896
subst 358 17 0 772 899
subst 895 0 17 1898 901
mp 821 882 1899
subst 808 1 5 1900 905
subst 807 5 1 1901 955
mp 803 804 1902
intro 1903
mp 795 796 1904
intro 1905
mp 785 786 1906
intro 1907
mp 771 773 1908
intro 1909
mp 733 772 1910
intro 1911
mp 971 1897 1912
intro 1913
dne 1914
intro 1915
intro 1916
gen 1917
gen 1918
gen 1919
intro 1920
gen 1921
mp 748 970 1922
intro 1923
+ 114 1009
* 1098 1925
* 1 129
+ 1926 1927
+ 5 1617
* 1098 1929
* 1 17
+ 1930 1931
+ 1932 680
= 1928 1933
= 1 677
* 1098 686
+ 1936 260
= 1 1937
refl 679
law 1939
subst 1938 679 680 772 1940
refl 680
law 1942
subst 1935 680 679 1941 1943
* 1937 129
+ 1926 1945
= 1946 1
* 678 137
+ 683 1948
* 679 5
+ 695 1950
+ 1951 686
+ 1595 1486
* 1936 135
+ 1953 1954
= 1955 1
+ 687 1948
+ 716 1283
+ 1958 680
+ 1959 1954
= 1960 1
* 1 677
* 5 129
* 260 677
* 5 1964
* 114 1964
+ 1966 686
+ 1965 1967
+ 1963 1968
+ 1962 1969
* 1937 17
+ 1930 1971
+ 1972 680
= 1 1973
= 1973 1
+ 1965 1966
+ 1963 1976
+ 1962 1977
+ 1978 686
* 5 1098
* 17 260
* 686 1098
* 17 1982
* 129 1982
+ 1983 1984
+ 1981 1985
+ 1980 1986
+ 1987 680
= 1988 1
+ 1977 686
+ 1962 1990
+ 1986 680
+ 1980 1992
+ 1980 1
= 1993 1994
= 1992 1
+ 1976 686
+ 1963 1997
+ 1985 680
+ 1981 1999
+ 1981 1
= 2000 2001
+ 1985 1
+ 1984 1
+ 1983 2004
= 2003 2005
* 680 1503
* 114 2007
+ 2008 5
+ 2009 1
+ 2008 8
= 2010 2011
all 2012
spec 23 1965 772
spec 2013 1966 2014
spec 2006 686 2015
refl 1998
law 2017
subst 2002 1997 1968 2016 2018
+ 1986 1
+ 1981 2003
= 2020 2021
* 114 686
+ 2023 5
+ 2024 1
+ 2023 8
= 2025 2026
all 2027
spec 23 1963 772
spec 2028 1976 2029
spec 2022 686 2030
subst 1996 1998 1969 2019 2031
refl 1991
law 2033
subst 1995 1990 1969 2032 2034
+ 1987 1
+ 1980 2020
= 2036 2037
* 17 1503
+ 2039 5
+ 2040 1
+ 2039 8
= 2041 2042
all 2043
spec 23 1962 772
spec 2044 1977 2045
spec 2038 686 2046
subst 1989 1991 1970 2035 2047
+ 1 680
= 1973 2049
= 1972 1
+ 1962 1966
+ 1963 1965
+ 2052 2053
+ 1980 1984
+ 1981 1983
+ 2055 2056
= 2057 1
+ 1966 2053
+ 1962 2059
+ 1984 2056
+ 1980 2061
= 2062 1994
= 2061 1
+ 1966 1965
+ 1963 2065
+ 1984 1983
+ 1981 2067
= 2068 2001
+ 1 1984
= 2004 2070
spec 15 1966 772
spec 2071 1965 2072
refl 2066
law 2074
subst 2069 2065 1976 2073 2075
+ 1984 2001
+ 1981 2004
= 2077 2078
* 260 2007
+ 2080 8
+ 2080 1
+ 5 2082
= 2081 2083
all 2084
spec 34 1966 772
spec 2085 1963 2086
spec 2079 1965 2087
subst 2064 2066 1977 2076 2088
refl 2060
law 2090
subst 2063 2059 1977 2089 2091
+ 2055 1
+ 1980 2004
= 2093 2094
spec 2044 1966 2045
spec 2095 2053 2096
subst 2058 2060 1978 2092 2097
+ 2052 1950
+ 2055 1971
= 2100 2093
= 1971 1
+ 129 1964
* 2103 5
+ 260 1982
* 2105 17
= 2106 1
* 1964 5
+ 480 2108
* 1982 17
+ 716 2110
= 2111 1
+ 1963 2108
+ 1981 2110
= 2114 2001
= 2110 1
* 5 677
* 260 2117
* 17 1098
* 686 2119
= 2120 1
* 5 260
* 2122 677
* 17 686
* 2124 1
* 17 1011
= 2125 2126
* 150 1
* 114 56
= 2128 2129
all 2130
spec 83 5 772
spec 2131 260 2132
spec 2127 677 2133
* 447 677
* 1009 1098
* 1 1098
= 2136 2137
* 1 686
= 1011 2139
spec 63 260 772
spec 2140 5 2141
refl 2135
law 2143
subst 2138 447 2122 2142 2144
= 1 2136
* 1009 1
* 686 67
= 2147 2148
* 696 1
* 680 56
= 2150 2151
all 2152
spec 83 260 772
spec 2153 5 2154
spec 2149 677 2155
subst 2146 2135 2118 2156 2144
subst 2121 2135 2123 2145 2157
subst 2121 2123 1965 2134 2158
* 260 1030
* 686 1099
= 2161 1011
= 1101 2137
spec 63 677 772
spec 2163 5 2164
refl 2160
law 2166
subst 2162 1030 2117 2165 2167
* 1982 1
* 686 1101
= 2169 2170
spec 2153 677 2154
spec 2171 5 2172
subst 2116 2160 2118 2168 2173
subst 2116 2118 1965 2159 2174
refl 2113
law 2176
subst 2115 2108 1965 2175 2177
+ 1 2110
= 2111 2179
* 1 260
= 449 2181
spec 63 129 772
spec 2182 5 2183
refl 2109
law 2185
subst 2180 480 1963 2184 2186
subst 2112 2113 2053 2178 2187
* 2105 1
+ 449 2169
= 2189 2190
+ 686 5
* 2192 1
+ 1011 56
= 2193 2194
all 2195
spec 77 129 772
spec 2196 1964 2197
spec 2191 5 2198
subst 2107 2109 2053 2188 2199
= 1971 1931
= 1937 1
+ 1964 129
+ 1982 1
+ 1 1982
= 2204 2205
spec 15 1964 772
spec 2206 129 2207
+ 1 260
= 1937 2209
spec 2163 260 2164
subst 2210 678 1964 2211 1940
subst 2202 2203 2103 2208 2212
refl 1950
law 2214
subst 2201 679 2103 2213 2215
subst 2102 2104 2053 2200 2216
refl 2099
law 2218
subst 2101 1950 2053 2217 2219
+ 1 1971
= 1972 2221
= 1930 1
* 114 260
+ 1 2224
* 677 2225
* 129 686
+ 5 2227
* 1098 2228
= 2229 1
* 677 2224
+ 684 2231
* 1098 2227
+ 1283 2233
= 2234 1
+ 1962 2231
+ 1980 2233
= 2237 1994
= 2233 1
* 114 678
* 129 1936
= 2241 482
refl 2240
law 2243
subst 2242 678 1964 2211 2244
* 114 677
* 2246 260
* 129 1098
* 2248 1
* 129 1101
= 2249 2250
* 447 1
* 260 56
= 2252 2253
all 2254
spec 83 114 772
spec 2255 677 2256
spec 2251 260 2257
* 1027 260
* 1098 129
* 2260 686
= 2261 2139
spec 2163 114 2164
refl 2259
law 2264
subst 2262 1027 2246 2263 2265
= 1 2261
* 2260 1
* 1098 482
= 2268 2269
* 1506 1
* 1503 56
= 2271 2272
all 2273
spec 83 677 772
spec 2274 114 2275
spec 2270 260 2276
subst 2267 2259 2231 2277 2265
subst 2239 2259 2247 2266 2278
subst 2239 2247 2240 2258 2279
subst 2239 2240 1966 2245 2280
refl 2236
law 2282
subst 2238 2231 1966 2281 2283
+ 1 2233
= 2234 2285
spec 2163 1 2164
refl 2232
law 2288
subst 2286 684 1962 2287 2289
subst 2235 2236 2052 2284 2290
* 1098 8
+ 1283 1101
= 2292 2293
* 1503 8
+ 1506 1527
= 2295 2296
all 2297
spec 71 677 772
spec 2298 1 2299
spec 2294 2224 2300
subst 2230 2232 2052 2291 2301
= 1930 1101
= 1929 8
spec 2140 114 2141
refl 694
law 2306
subst 2304 693 2224 2305 2307
refl 695
law 2309
subst 2303 694 2225 2308 2310
subst 2223 2226 2052 2302 2311
refl 1951
law 2313
subst 2222 695 2052 2312 2314
subst 2051 2099 2054 2220 2315
subst 2051 2054 1978 2098 2316
refl 1952
law 2318
subst 2050 1951 1978 2317 2319
subst 1975 1979 1970 2048 2320
subst 1974 1952 1970 2321 2319
+ 1963 686
+ 1962 2323
+ 2324 1976
+ 1981 680
+ 1980 2326
+ 2327 1985
= 2328 1
+ 2323 1976
+ 1962 2330
+ 2326 1985
+ 1980 2332
= 2333 1994
= 2332 1
+ 686 1976
+ 1963 2336
+ 680 1985
+ 1981 2338
= 2339 2001
= 2338 1
+ 686 1966
+ 1965 2342
+ 680 1984
+ 1983 2344
+ 1983 1
= 2345 2346
+ 680 1
= 2348 2049
spec 15 686 772
spec 2349 1966 2350
refl 2343
law 2352
subst 2347 2342 1967 2351 2353
+ 680 2346
+ 1983 2348
= 2355 2356
+ 677 8
+ 677 1
+ 5 2359
= 2358 2360
all 2361
spec 34 686 772
spec 2362 1965 2363
spec 2357 1966 2364
subst 2341 2343 1968 2354 2365
refl 2337
law 2367
subst 2340 2336 1968 2366 2368
+ 2326 1
+ 1981 2348
= 2370 2371
spec 2028 686 2029
spec 2372 1976 2373
subst 2335 2337 1969 2369 2374
refl 2331
law 2376
subst 2334 2330 1969 2375 2377
+ 2327 1
+ 1980 2370
= 2379 2380
spec 2044 2323 2045
spec 2381 1976 2382
subst 2329 2331 1970 2378 2383
+ 2324 1948
+ 2327 1954
= 2386 2379
= 1954 1
+ 5 114
* 1964 2389
+ 17 129
* 1982 2391
= 2392 1
* 1964 114
+ 2108 2394
* 1982 129
+ 2110 2396
= 2397 1
+ 1965 2394
+ 1983 2396
= 2400 2346
= 2396 1
* 260 2246
* 686 2248
= 2404 1
* 2224 677
* 2227 1
* 129 1011
= 2407 2408
spec 2255 260 2256
spec 2409 677 2410
* 693 677
* 1617 1098
= 2413 2137
refl 2412
law 2415
subst 2414 693 2224 2305 2416
= 1 2413
* 1617 1
* 686 482
= 2419 2420
spec 2153 114 2154
spec 2421 677 2422
subst 2418 2412 2403 2423 2416
subst 2405 2412 2406 2417 2424
subst 2405 2406 1966 2411 2425
* 260 1027
* 686 2260
= 2428 1011
refl 2427
law 2430
subst 2429 1027 2246 2263 2431
spec 2171 114 2172
subst 2402 2427 2403 2432 2433
subst 2402 2403 1966 2426 2434
refl 2399
law 2436
subst 2401 2394 1966 2435 2437
+ 1 2396
= 2397 2439
refl 2395
law 2441
subst 2440 2108 1965 2175 2442
subst 2398 2399 1976 2438 2443
* 1982 25
+ 2110 2169
= 2445 2446
* 2007 8
* 2007 5
* 2007 1
+ 2449 2450
= 2448 2451
all 2452
spec 71 1964 772
spec 2453 5 2454
spec 2447 114 2455
subst 2393 2395 1976 2444 2456
* 1964 137
* 1982 135
= 2459 2169
+ 1 129
= 130 2461
spec 15 114 772
spec 2462 5 2463
refl 2458
law 2465
subst 2460 137 2389 2464 2466
* 1 135
= 1954 2468
refl 1948
law 2470
subst 2469 678 1964 2211 2471
subst 2388 2458 2390 2467 2472
subst 2388 2390 1976 2457 2473
refl 2385
law 2475
subst 2387 1948 1976 2474 2476
+ 1 1954
= 1960 2478
= 1959 1
+ 1962 1963
+ 2481 686
+ 1980 1981
+ 2483 1
+ 1980 2001
= 2484 2485
spec 2044 1963 2045
spec 2486 686 2487
= 1959 2049
= 1958 1
+ 1963 1962
+ 1 1981
= 2001 2492
spec 15 1963 772
spec 2493 1962 2494
+ 1963 684
+ 1981 1283
= 2497 2001
refl 2496
law 2499
subst 2498 684 1962 2287 2500
+ 1 1283
= 1958 2502
refl 685
law 2504
subst 2503 480 1963 2184 2505
subst 2490 2496 2491 2501 2506
subst 2490 2491 2481 2495 2507
refl 687
law 2509
subst 2489 685 2481 2508 2510
subst 2480 2482 2324 2488 2511
refl 1957
law 2513
subst 2479 687 2324 2512 2514
subst 1961 2385 2325 2477 2515
subst 1961 2325 1970 2384 2516
subst 1961 1970 1952 2322 2517
= 1955 2478
refl 1949
law 2520
subst 2519 683 687 772 2521
subst 1956 1957 1952 2518 2522
* 17 677
* 114 129
+ 2525 1966
+ 2524 2526
+ 1965 2527
= 1 1955
+ 2524 2525
+ 2530 1976
* 114 1098
* 129 260
+ 2532 2533
+ 2534 1985
= 2535 1
+ 1965 2526
+ 2524 2537
+ 2532 2346
+ 2532 1
+ 1983 2540
= 2539 2541
* 129 1503
+ 2543 8
+ 2543 1
+ 5 2545
= 2544 2546
all 2547
spec 34 2524 772
spec 2548 1965 2549
spec 2542 2526 2550
+ 2525 1976
+ 2524 2552
+ 2533 1985
+ 2532 2554
= 2555 2540
+ 2533 2346
+ 2533 1
+ 1983 2558
= 2557 2559
* 260 686
+ 2561 8
+ 2561 1
+ 5 2563
= 2562 2564
all 2565
spec 34 2525 772
spec 2566 1965 2567
spec 2560 1966 2568
refl 2553
law 2570
subst 2556 2552 2537 2569 2571
+ 2534 1
+ 2532 2558
= 2573 2574
+ 2543 5
+ 2576 1
= 2577 2544
all 2578
spec 23 2524 772
spec 2579 2525 2580
spec 2575 1976 2581
subst 2536 2553 2538 2572 2582
subst 2536 2538 2528 2551 2583
+ 2530 1948
+ 2534 1954
= 2586 2573
refl 2585
law 2588
subst 2587 1948 1976 2474 2589
= 1953 1
+ 2525 2524
+ 1 2533
= 2558 2593
spec 15 2525 772
spec 2594 2524 2595
+ 2525 682
+ 2533 1486
= 2598 2558
spec 2163 17 2164
refl 2597
law 2601
subst 2599 682 2524 2600 2602
= 1953 1704
spec 2182 114 2183
refl 683
law 2606
subst 2604 603 2525 2605 2607
subst 2591 2597 2592 2603 2608
subst 2591 2592 2530 2596 2609
subst 2519 683 2530 2610 2521
subst 1956 2585 2531 2590 2611
subst 1956 2531 2528 2584 2612
subst 2529 1949 2528 2613 2521
+ 1965 2524
+ 2615 2526
+ 1983 2532
+ 2617 1
= 2618 2541
spec 2013 2524 2014
spec 2619 2526 2620
* 679 114
+ 2615 2622
+ 2617 1945
= 2624 2618
= 1945 1
* 2103 114
* 2105 129
= 2628 1
+ 603 2394
+ 1595 2396
= 2631 1
+ 2525 2394
+ 2533 2396
= 2634 2558
refl 2633
law 2636
subst 2635 2394 1966 2435 2637
= 2631 2439
refl 2630
law 2640
subst 2639 603 2525 2605 2641
subst 2632 2633 2526 2638 2642
spec 2191 114 2198
subst 2629 2630 2526 2643 2644
= 1945 1927
refl 2622
law 2647
subst 2646 679 2103 2213 2648
subst 2626 2627 2526 2645 2649
refl 2623
law 2651
subst 2625 2622 2526 2650 2652
+ 1 1945
= 1946 2654
= 1926 1
+ 2122 17
* 677 2657
+ 2124 114
* 1098 2659
= 2660 1
* 677 2122
+ 2662 682
* 1098 2124
+ 2664 1486
= 2665 1
+ 1965 682
+ 1983 1486
= 2668 2346
refl 2667
law 2670
subst 2669 682 2524 2600 2671
= 2665 1704
= 2664 1
* 5 678
* 17 1936
= 2676 67
refl 2675
law 2678
subst 2677 678 1964 2211 2679
* 2117 260
* 2119 1
* 17 1101
= 2682 2683
spec 2131 677 2132
spec 2684 260 2685
* 1030 260
* 1099 686
= 2688 2139
refl 2687
law 2690
subst 2689 1030 2117 2165 2691
= 1 2688
* 1099 1
* 1098 67
= 2694 2695
spec 2274 5 2275
spec 2696 260 2697
subst 2693 2687 2662 2698 2691
subst 2674 2687 2681 2692 2699
subst 2674 2681 2675 2686 2700
subst 2674 2675 1965 2680 2701
refl 2663
law 2703
subst 2673 2662 1965 2702 2704
subst 2666 2667 2615 2672 2705
+ 2124 1
* 1098 2707
+ 2664 1101
= 2708 2709
spec 2298 2122 2299
spec 2710 17 2711
subst 2661 2663 2615 2706 2712
= 1926 1101
= 1925 1
+ 17 2122
+ 1 114
= 115 2717
spec 15 17 772
spec 2718 2122 2719
= 1925 115
refl 689
law 2722
subst 2721 447 2122 2142 2723
subst 2715 2716 2657 2720 2724
refl 690
law 2726
subst 2714 689 2657 2725 2727
subst 2656 2658 2615 2713 2728
+ 690 2622
refl 2730
law 2731
subst 2655 690 2615 2729 2732
subst 1947 2623 2616 2653 2733
subst 1947 2616 2528 2621 2734
subst 1947 2528 1949 2614 2735
subst 1947 1949 1952 2523 2736
subst 1934 679 680 1944 2737
intro 2738
intro 2739
gen 2740
gen 2741
gen 2742
gen 2743
gen 2744
gen 2745
gen 2746
gen 2747
gen 2748
mp 710 1924 2749
intro 2750
mp 661 772 772
intro 2752
intro 2753
mp 663 772 2754
intro 2755
dne 2756
mp 247 772 772
intro 2758
intro 2759
mp 660 2757 2760
intro 2761
dne 2762
mp 247 772 2763
mp 272 772 772
intro 2765
intro 2766
mp 663 772 2767
intro 2768
dne 2769
mp 272 772 2770
mp 278 772 772
intro 2772
intro 2773
mp 280 772 2774
intro 2775
dne 2776
mp 275 772 772
intro 2778
intro 2779
mp 277 2777 2780
intro 2781
dne 2782
spec 274 1 2783
mp 268 2784 772
mp 272 2785 772
intro 2786
intro 2787
gen 2788
mp 666 2771 2789
intro 2790
mp 669 2764 2791
intro 2792
intro 2793
gen 2794
gen 2795
gen 2796
mp 676 2751 2797
intro 2798
imp 357 193
+ 150 1
= 2801 129
imp 2802 86
imp 544 2803
imp 2804 86
imp 2805 86
all 2806
imp 2807 86
imp 363 2808
imp 2809 86
imp 2800 2810
imp 2811 86
imp 2812 86
all 2813
= 343 260
imp 2815 86
imp 342 2816
imp 2817 86
imp 2818 86
all 2819
imp 2820 86
imp 388 2821
imp 2822 86
imp 563 2823
imp 2824 86
imp 2825 86
all 2826
imp 2827 86
spec 571 17 772
spec 2828 5 2829
+ 260 482
= 481 2831
imp 2832 86
all 2833
imp 2834 86
imp 2835 86
all 2836
imp 2837 86
spec 2836 1 772
+ 5 67
+ 114 797
= 2840 2841
spec 646 0 772
= 435 1
+ 150 17
= 2845 1
+ 129 787
= 1 2847
= 2847 1
+ 114 0
add0 114
law 2851
= 2847 130
refl 2841
law 2854
subst 2853 797 0 930 2855
subst 2849 2850 114 2852 2856
subst 2848 2841 114 2857 2855
imp 357 1372
= 171 114
imp 2860 86
all 2861
imp 2862 86
+ 364 17
= 2864 129
imp 2865 86
all 2866
imp 2867 86
imp 2868 86
imp 2863 2869
imp 2870 86
imp 363 2871
imp 2872 86
imp 2859 2873
imp 2874 86
imp 972 382
= 149 260
imp 2877 86
imp 612 2878
imp 2879 86
imp 2880 86
all 2881
imp 2882 86
imp 977 2883
imp 2884 86
imp 2876 2885
imp 2886 86
imp 972 1391
= 978 260
imp 2889 86
all 2890
imp 2891 86
imp 2892 86
imp 544 2893
imp 2894 86
imp 977 2895
imp 2896 86
imp 2888 2897
imp 2898 86
imp 2899 2802
imp 2887 2900
imp 1371 382
+ 716 1
= 2903 686
imp 2904 86
imp 1400 2905
imp 2906 86
imp 2907 86
all 2908
imp 2909 86
imp 1377 2910
imp 2911 86
imp 2902 2912
imp 2913 86
imp 1371 1422
+ 449 5
= 2916 686
imp 2917 86
all 2918
imp 2919 86
imp 2920 86
imp 612 2921
imp 2922 86
imp 1377 2923
imp 2924 86
imp 2915 2925
imp 2926 86
imp 2927 614
imp 2914 2928
all 2929
= 546 680
imp 2931 86
imp 544 2932
imp 2933 86
imp 2934 86
all 2935
imp 2936 86
imp 363 2937
imp 2938 86
imp 540 2939
imp 2940 86
= 1 686
imp 357 2942
= 365 680
imp 2944 86
all 2945
imp 2946 86
imp 2947 86
imp 342 2948
imp 2949 86
imp 363 2950
imp 2951 86
imp 2943 2952
imp 2953 86
= 343 686
imp 2954 2955
imp 2941 2956
all 2957
all 2958
spec 642 114 772
spec 2959 17 2960
spec 2930 1 2961
spec 2901 5 2962
mp 2812 2963 772
mp 2875 2964 772
subst 2846 114 2841 2858 2965
+ 1931 5
= 1 2845
= 2845 42
* 1 114
= 364 2970
spec 63 17 772
spec 2971 1 2972
refl 393
law 2974
subst 2969 67 1931 2973 2975
subst 2968 393 2967 2976 2975
+ 5 1931
= 25 42
spec 15 5 772
spec 2979 1931 2980
= 435 25
refl 2840
law 2983
subst 2982 67 1931 2973 2984
subst 2844 2978 2967 2981 2985
subst 2844 2967 393 2977 2986
subst 2844 393 2841 2966 2987
mp 2842 2843 2988
intro 2989
mp 648 2839 2990
intro 2991
mp 2838 772 2992
intro 2993
gen 2994
mp 2814 2830 2995
intro 2996
dne 2997
intro 2998
gen 2999
gen 3000
gen 3001
mp 655 2799 3002
intro 3003
imp 972 357
+ 603 1
= 3006 260
imp 3007 86
imp 612 3008
imp 3009 86
imp 3010 86
all 3011
imp 3012 86
imp 977 3013
imp 3014 86
imp 3005 3015
imp 3016 86
imp 2899 550
imp 3017 3018
imp 977 3019
imp 2927 617
imp 2914 3021
imp 1377 3022
all 3023
imp 2955 86
imp 342 3025
imp 3026 86
imp 2954 3027
imp 2941 3028
imp 363 3029
all 3030
all 3031
spec 636 114 772
spec 3032 17 3033
spec 3024 5 3034
spec 3020 1 3035
= 0 17
imp 3037 86
= 2 114
imp 3039 86
all 3040
imp 3041 86
spec 1877 17 1878
spec 104 17 772
mp 3042 3043 3044
subst 193 0 17 772 1883
mp 357 772 3046
intro 3047
mp 3038 3045 3048
mp 363 3036 3049
mp 557 3050 772
mp 376 3051 772
mp 344 772 772
intro 3053
intro 3054
mp 346 3052 3055
intro 3056
dne 3057
mp 344 772 3058
intro 3059
+ 545 5
= 3061 1
mp 359 772 772
intro 3063
intro 3064
mp 375 772 3065
intro 3066
dne 3067
mp 357 3068 772
spec 3 1 772
= 3061 13
= 545 1
* 0 5
spec 49 5 772
= 545 1931
refl 66
law 3076
subst 3075 17 0 772 3077
subst 3072 3073 0 3074 3078
refl 343
law 3080
subst 3071 66 0 3079 3081
subst 3062 2 1 3070 3082
subst 3062 1 114 3069 3083
mp 344 772 3084
intro 3085
mp 971 3060 3086
intro 3087
dne 3088
intro 3089
intro 3090
gen 3091
gen 3092
gen 3093
gen 3094
mp 643 3004 3095
intro 3096
mp 554 772 772
intro 3098
intro 3099
mp 556 772 3100
intro 3101
dne 3102
mp 363 3103 772
= 171 129
imp 3105 86
all 3106
imp 3107 86
= 3061 129
imp 3109 86
imp 3108 3110
imp 3111 86
+ 482 17
= 3113 260
imp 3114 86
all 3115
imp 3116 86
imp 3117 86
imp 3108 3118
imp 3119 86
imp 602 3115
imp 3121 86
+ 1595 1
= 3123 686
imp 3124 86
imp 1400 3125
imp 3126 86
= 114 1
= 5 17
imp 3129 86
imp 3128 3130
+ 603 5
= 3132 260
imp 3133 86
imp 1050 3134
imp 3135 86
+ 1595 17
= 3137 686
imp 3138 86
imp 1180 3139
imp 3140 86
+ 447 1
= 3142 686
imp 3143 86
imp 1400 3144
imp 3145 86
= 129 5
imp 3147 620
imp 3148 86
imp 3146 3149
imp 3141 3150
= 577 680
imp 3152 86
all 3153
imp 3154 86
+ 1641 114
= 3156 680
imp 3157 86
imp 3155 3158
imp 3159 86
= 7 680
imp 3161 86
all 3162
imp 3163 86
+ 718 1
= 3165 680
imp 3166 86
imp 3164 3167
imp 3168 86
= 260 5
imp 3128 86
imp 3170 3171
imp 3172 86
imp 3169 3173
imp 3160 3174
all 3175
= 598 677
imp 3177 86
all 3178
imp 3179 86
+ 1660 17
= 3181 677
imp 3182 86
imp 3180 3183
imp 3184 86
= 7 677
imp 3186 86
all 3187
imp 3188 86
+ 696 1
= 3190 677
imp 3191 86
imp 3189 3192
imp 3193 86
= 686 5
imp 3195 620
imp 3196 86
imp 3194 3197
imp 3185 3198
all 3199
all 3200
= 598 1098
imp 3202 86
all 3203
imp 3204 86
+ 1027 17
= 3206 1098
imp 3207 86
imp 3205 3208
imp 3209 86
= 7 1098
imp 3211 86
all 3212
imp 3213 86
+ 1030 1
= 3215 1098
imp 3216 86
imp 3214 3217
imp 3218 86
imp 3219 622
imp 3210 3220
all 3221
all 3222
all 3223
= 604 1503
imp 3225 86
imp 602 3226
imp 3227 86
= 613 1503
imp 3229 86
imp 612 3230
imp 3231 86
imp 3232 622
imp 3228 3233
all 3234
all 3235
all 3236
all 3237
spec 629 260 772
spec 3238 129 3239
spec 3224 114 3240
spec 3201 5 3241
spec 3176 1 3242
spec 3151 17 3243
mp 3136 3244 772
mp 3122 3245 772
mp 3129 772 772
intro 3247
intro 3248
mp 3131 3246 3249
intro 3250
dne 3251
subst 3127 5 17 3252 772
intro 3253
mp 602 772 772
mp 3114 3255 772
intro 3256
mp 3122 3254 3257
mp 608 772 3258
intro 3259
gen 3260
mp 3116 772 3261
intro 3262
dne 3263
intro 3264
mp 3117 772 772
intro 3266
intro 3267
mp 3119 772 3268
intro 3269
dne 3270
mp 3117 3265 3271
intro 3272
mp 3108 772 772
intro 3274
intro 3275
mp 3119 772 3276
intro 3277
dne 3278
mp 3108 3273 3279
intro 3280
= 5 129
imp 972 3282
imp 977 3120
imp 3284 86
imp 3283 3285
mp 3284 772 772
intro 3287
intro 3288
mp 3286 772 3289
intro 3290
dne 3291
mp 977 3292 772
mp 3120 3281 3293
intro 3294
mp 547 772 772
intro 3296
intro 3297
mp 549 772 3298
intro 3299
dne 3300
mp 547 3295 3301
intro 3302
mp 549 772 1856
intro 3304
dne 3305
mp 544 3303 3306
intro 3307
mp 550 3308 772
mp 3112 772 3309
intro 3310
gen 3311
mp 552 3104 3312
intro 3313
dne 3314
intro 3315
intro 3316
intro 3317
gen 3318
gen 3319
gen 3320
gen 3321
mp 637 3097 3322
intro 3323
= 260 195
imp 3325 86
all 3326
spec 313 129 772
= 218 320
imp 3329 86
all 3330
imp 3331 86
= 218 576
imp 3333 86
all 3334
imp 3335 86
imp 1199 222
imp 3336 3337
imp 110 222
imp 388 3339
all 3340
spec 127 51 772
spec 3341 170 3342
spec 3338 129 3343
imp 104 318
spec 177 0 772
spec 3345 17 3346
mp 3042 3347 3044
mp 3332 3344 3348
intro 3255
intro 3350
mp 607 772 3351
intro 3352
dne 3353
mp 602 3349 3354
mp 1377 3328 3355
= 129 17
imp 618 86
imp 3357 3358
imp 3359 86
= 577 6
imp 3361 86
all 3362
imp 3363 86
* 195 129
+ 3365 114
= 3366 686
imp 3367 86
imp 3364 3368
imp 3369 86
* 195 17
+ 3371 5
= 3372 686
imp 3373 86
imp 175 3374
imp 3375 86
= 115 260
imp 3377 86
all 3378
imp 3379 86
= 1172 114
imp 3381 86
all 3382
imp 3383 86
= 8 686
imp 3385 86
all 3386
imp 3387 86
= 260 1
imp 3388 3389
imp 1185 3390
spec 216 129 772
spec 3391 17 3392
= 598 170
imp 3394 86
all 3395
imp 3396 86
* 6 114
+ 3398 17
= 3399 680
+ 55 129
= 3401 680
= 8 129
imp 3403 86
all 3404
imp 3405 86
imp 3402 3406
imp 3400 3407
imp 3397 3408
= 577 320
imp 3410 86
all 3411
imp 3412 86
* 170 5
+ 3414 114
= 3415 677
* 170 1
+ 3417 260
= 3418 677
imp 3419 206
imp 3416 3420
imp 3413 3421
all 3422
+ 578 1
= 3424 576
imp 3425 86
all 3426
imp 3427 86
* 320 5
+ 3429 129
= 3430 1098
+ 325 17
= 3432 1098
imp 3433 206
imp 3431 3434
imp 3428 3435
all 3436
all 3437
= 584 1503
= 587 1503
imp 3440 206
imp 3439 3441
imp 582 3442
all 3443
all 3444
all 3445
= 584 1522
= 587 1522
imp 3448 206
imp 3447 3449
imp 582 3450
all 3451
all 3452
all 3453
all 3454
spec 596 686 772
spec 3455 1 3456
spec 3446 5 3457
spec 3438 114 3458
spec 3423 17 3459
spec 3409 129 3460
mp 175 3461 772
mp 3373 3462 772
mp 3367 3463 772
mp 3384 3393 3464
= 3424 170
imp 3466 86
all 3467
imp 3468 86
* 6 260
+ 3470 129
= 3471 680
+ 55 17
= 3473 680
imp 3474 3388
imp 3472 3475
imp 3469 3476
+ 1160 1
= 3478 320
imp 3479 86
all 3480
imp 3481 86
+ 3414 260
= 3483 677
+ 3417 114
= 3485 677
imp 3486 206
imp 3484 3487
imp 3482 3488
all 3489
s 680
+ 3491 1
= 3492 576
imp 3493 86
all 3494
imp 3495 86
+ 3429 686
= 3497 1098
imp 3498 3434
imp 3496 3499
all 3500
all 3501
spec 3446 114 3457
spec 3502 5 3503
spec 3490 129 3504
spec 3477 17 3505
mp 3364 3506 772
mp 3367 3507 772
mp 3373 3508 772
mp 3380 3465 3509
mp 3357 772 3510
+ 3365 5
= 3366 3512
= 2461 42
imp 3514 3357
= 2209 13
imp 3516 3170
all 3517
spec 46 114 772
spec 3518 5 3519
spec 3515 3365 3520
= 3471 1
= 680 1
= 3399 3473
refl 129
law 3525
subst 1422 129 17 3510 3526
refl 3372
law 3528
subst 3524 17 129 3527 3529
= 1 3399
subst 3531 3372 686 772 3529
subst 3523 3372 3512 3530 3532
subst 3522 686 3512 3533 772
mp 3513 3521 3534
mp 618 3511 3535
intro 3536
intro 3537
mp 3373 772 772
intro 3539
intro 3540
mp 3375 772 3541
intro 3542
dne 3543
mp 3373 3538 3544
intro 3545
mp 175 772 772
intro 3547
intro 3548
mp 3375 772 3549
intro 3550
dne 3551
mp 175 3546 3552
intro 3553
+ 2970 17
= 3555 680
imp 3556 86
imp 1189 3557
imp 3558 86
subst 3559 260 195 772 772
mp 3376 3554 3560
intro 3561
mp 3367 772 772
intro 3563
intro 3564
mp 3369 772 3565
intro 3566
dne 3567
mp 3367 3562 3568
intro 3569
mp 3364 772 772
intro 3571
intro 3572
mp 3369 772 3573
intro 3574
dne 3575
mp 3364 3570 3576
intro 3577
= 3424 5
imp 3579 86
all 3580
imp 3581 86
+ 2181 129
= 3583 680
imp 3584 86
imp 3582 3585
imp 3586 86
subst 3587 260 195 772 772
mp 3370 3578 3588
mp 3360 772 3589
intro 3590
gen 3591
mp 3327 3356 3592
intro 3593
dne 3594
intro 3595
intro 3596
gen 3597
gen 3598
gen 3599
gen 3600
gen 3601
gen 3602
mp 630 3324 3603
intro 3604
* 578 17
+ 3606 129
s 3607
+ 3608 1
= 3609 3607
imp 3610 86
all 3611
imp 3612 86
spec 183 584 772
* 578 5
+ 3615 114
+ 3616 1
= 3617 3607
imp 3618 86
all 3619
imp 3620 86
= 3609 3616
imp 3622 86
all 3623
imp 3624 86
* 1160 114
+ 3626 260
s 3627
+ 3628 1
* 1160 17
+ 3630 129
= 3629 3631
imp 3632 86
all 3633
imp 3634 86
+ 3631 1
= 3636 5
imp 3637 86
all 3638
imp 3639 86
= 3629 5
imp 3641 86
all 3642
imp 3643 86
imp 3640 3644
imp 3635 3645
* 3491 129
+ 3647 686
s 3648
+ 3649 1
= 3650 17
imp 3651 86
all 3652
imp 3653 86
= 3650 5
imp 3655 86
all 3656
imp 3657 86
imp 110 3658
imp 3654 3659
all 3660
s 584
spec 127 3662 772
spec 3661 587 3663
spec 3646 584 3664
+ 3606 578
+ 3666 1
= 3667 3616
imp 3668 86
all 3669
imp 3670 86
= 3609 3666
imp 3672 86
all 3673
imp 3674 86
+ 3626 1160
= 3629 3676
imp 3677 86
all 3678
imp 3679 86
+ 3676 1
= 3681 5
imp 3682 86
all 3683
imp 3684 86
imp 3685 3644
imp 3680 3686
+ 583 576
spec 3661 3688 3663
spec 3687 587 3689
+ 3606 576
+ 3691 1
= 3692 3666
imp 3693 86
all 3694
imp 3695 86
= 3609 3691
imp 3697 86
all 3698
imp 3699 86
+ 3626 578
= 3629 3701
imp 3702 86
all 3703
imp 3704 86
+ 3701 1
= 3706 5
imp 3707 86
all 3708
imp 3709 86
imp 3710 3644
imp 3705 3711
+ 583 320
spec 3661 3713 3663
spec 3712 3688 3714
= 3662 3713
= 3608 1
imp 3717 3644
spec 112 3662 772
spec 3718 3713 3719
= 1 3691
addS 583 114
law 3722
refl 3713
law 3724
subst 3721 3713 3662 3723 3725
mp 3716 3720 3726
mp 3700 3715 3727
+ 3606 1
= 3729 3606
imp 3730 86
all 3731
imp 3732 86
+ 3626 1
= 3734 3626
imp 3735 86
all 3736
imp 3737 86
+ 3626 5
= 3706 3739
imp 3740 86
all 3741
imp 3742 86
imp 3582 3743
imp 3738 3744
+ 3647 1
= 3746 3647
imp 3747 86
all 3748
imp 3749 86
+ 3647 17
+ 3751 1
+ 3647 5
= 3752 3753
imp 3754 86
all 3755
imp 3756 86
imp 110 3757
imp 3750 3758
all 3759
s 677
* 3761 260
+ 3762 1
= 3763 114
imp 3764 86
all 3765
imp 3766 86
+ 3762 17
+ 3768 1
= 3769 137
imp 3770 86
all 3771
imp 3772 86
imp 110 3773
imp 3767 3774
all 3775
all 3776
spec 146 583 772
spec 3777 583 3778
spec 3760 320 3779
spec 3745 576 3780
spec 99 583 772
mp 3733 3781 3782
mp 582 3783 772
mp 3696 3728 3784
mp 3675 3690 3785
+ 3615 1
= 3787 3616
imp 3788 86
all 3789
imp 3790 86
= 3667 3615
imp 3792 86
all 3793
imp 3794 86
= 3681 3630
imp 3796 86
all 3797
imp 3798 86
+ 3630 1
= 3800 5
imp 3801 86
all 3802
imp 3803 86
imp 3804 3685
imp 3799 3805
+ 3647 3491
+ 3807 1
= 3808 17
imp 3809 86
all 3810
imp 3811 86
= 3808 5
imp 3813 86
all 3814
imp 3815 86
imp 110 3816
imp 3812 3817
all 3818
spec 127 3688 772
spec 3819 586 3820
spec 3806 587 3821
* 578 170
+ 3823 1
= 3824 3615
imp 3825 86
all 3826
imp 3827 86
= 3667 3823
imp 3829 86
all 3830
imp 3831 86
* 1160 320
= 3681 3833
imp 3834 86
all 3835
imp 3836 86
+ 3833 1
= 3838 5
imp 3839 86
all 3840
imp 3841 86
imp 3842 3685
imp 3837 3843
* 576 6
spec 3819 3845 3820
spec 3844 586 3846
= 3688 3845
= 3666 1
imp 3849 3685
spec 112 3688 772
spec 3850 3845 3851
= 1 3823
mulS 576 5
law 3854
refl 3845
law 3856
subst 3853 3845 3688 3855 3857
mp 3848 3852 3858
mp 3832 3847 3859
= 3424 578
imp 3861 86
all 3862
imp 3863 86
= 3478 1160
imp 3865 86
all 3866
imp 3867 86
* 1160 5
= 3838 3869
imp 3870 86
all 3871
imp 3872 86
imp 1189 3873
imp 3868 3874
= 3492 3491
imp 3876 86
all 3877
imp 3878 86
* 3491 17
+ 3880 1
* 3491 5
= 3881 3882
imp 3883 86
all 3884
imp 3885 86
imp 110 3886
imp 3879 3887
all 3888
+ 3761 1
= 3890 114
imp 3891 86
all 3892
imp 3893 86
* 3761 17
+ 3895 1
= 3896 150
imp 3897 86
all 3898
imp 3899 86
imp 110 3900
imp 3894 3901
all 3902
all 3903
spec 159 576 772
spec 3904 576 3905
spec 3889 6 3906
spec 3875 1 3907
spec 99 576 772
mp 3864 3908 3909
mp 188 3910 772
mp 3828 3860 3911
mp 3795 3822 3912
= 587 587
spec 3789 17 772
refl 587
law 3916
mp 3914 3915 3917
intro 3918
mp 3791 3913 3919
mp 3671 3786 3920
mp 3625 3665 3921
= 587 584
= 3616 1
imp 3924 3640
spec 112 587 772
spec 3925 584 3926
= 1 3607
refl 584
law 3929
subst 3928 584 260 772 3930
subst 3924 260 584 3931 772
mp 3923 3927 3932
mp 3621 3922 3933
mp 3613 3614 3934
intro 3935
imp 206 86
spec 574 1 772
spec 573 5 3938
mp 3937 3939 772
mp 188 3936 3940
intro 3941
dne 3942
intro 3943
intro 3944
intro 3945
gen 3946
gen 3947
gen 3948
gen 3949
gen 3950
gen 3951
mp 597 3605 3952
intro 3953
imp 808 86
spec 212 1 772
spec 211 5 3956
imp 123 86
= 8 114
imp 3959 86
all 3960
imp 3961 86
imp 3958 3962
spec 208 5 772
spec 3963 1 3964
mp 202 3965 772
mp 206 3957 3966
imp 619 123
spec 112 5 772
spec 3968 1 3969
subst 808 1 5 772 905
mp 106 3970 3971
mp 110 772 3972
intro 3973
mp 3955 3967 3974
intro 3975
gen 3976
gen 3977
mp 575 3954 3978
intro 3979
= 343 129
imp 3981 86
imp 342 3982
imp 3983 86
imp 3984 86
all 3985
imp 3986 86
imp 3987 86
all 3988
imp 3989 86
imp 222 3990
spec 355 5 772
spec 3991 1 3992
spec 1877 1 1878
spec 104 1 772
mp 104 3994 3995
subst 193 0 1 772 1883
mp 193 772 3997
intro 3998
mp 1875 3996 3999
mp 222 3993 4000
imp 2814 86
imp 972 193
imp 617 86
all 4004
imp 4005 86
imp 977 4006
imp 4007 86
imp 4003 4008
imp 4009 86
imp 4010 86
all 4011
imp 4012 86
spec 4011 5 772
imp 550 3017
imp 617 2914
all 4016
imp 3027 2941
all 4018
all 4019
spec 561 114 772
spec 4020 17 4021
spec 4017 5 4022
spec 4015 1 4023
mp 347 4024 772
mp 557 4014 4025
intro 4026
mp 4013 772 4027
intro 4028
gen 4029
mp 349 772 4030
intro 4031
dne 4032
mp 4002 772 4033
intro 4034
gen 4035
mp 352 4001 4036
intro 4037
dne 4038
mp 570 772 4039
intro 4040
= 0 0
imp 193 4042
+ 800 1
= 4044 17
imp 4045 86
imp 392 4046
imp 4047 86
imp 4048 86
all 4049
imp 4050 86
imp 222 4051
imp 4052 86
imp 4043 4053
imp 4054 86
spec 568 0 772
intro 1883
mp 4043 772 4057
imp 222 1875
spec 191 0 772
spec 4059 1 4060
mp 222 4061 772
subst 808 1 0 772 905
mp 1874 4062 4063
intro 4064
dne 4065
intro 4066
mp 4052 4058 4067
intro 4068
mp 4055 4056 4069
intro 4070
mp 570 772 4071
intro 4072
mp 194 4041 4073
intro 4074
dne 4075
gen 4076
gen 4077
mp 572 3980 4078
intro 4079
spec 4059 17 4060
= 218 170
imp 4082 86
all 4083
imp 4084 86
imp 188 222
imp 4085 4086
spec 3341 195 3342
spec 4087 17 4088
spec 3345 1 3346
mp 104 4090 3995
mp 318 4089 4091
mp 342 772 772
intro 4093
intro 4094
mp 346 772 4095
intro 4096
dne 4097
mp 342 4092 4098
mp 363 4081 4099
mp 3037 4100 1898
intro 4101
dne 4102
intro 4103
mp 540 772 4104
spec 551 1 772
mp 347 4106 772
intro 4107
intro 4108
mp 554 4105 4109
intro 4110
intro 4111
gen 4112
gen 4113
gen 4114
gen 4115
mp 562 4080 4116
intro 4117
+ 114 66
+ 0 67
= 4119 4120
imp 4121 86
all 4122
imp 4123 86
imp 4124 86
all 4125
imp 4126 86
spec 445 1 772
spec 444 5 4128
+ 129 66
= 4130 4120
imp 4131 86
all 4132
imp 4133 86
imp 4134 86
all 4135
imp 4136 86
+ 129 67
= 4119 4138
imp 4139 86
all 4140
imp 4141 86
imp 4142 86
all 4143
imp 4144 86
+ 129 150
+ 260 364
= 4146 4147
imp 4148 86
all 4149
imp 4150 86
imp 4151 86
all 4152
imp 4153 86
+ 260 150
+ 17 364
= 4155 4156
imp 4157 86
all 4158
imp 4159 86
imp 4160 86
all 4161
imp 4162 86
= 4146 4156
imp 4164 86
all 4165
imp 4166 86
imp 4167 86
all 4168
imp 4169 86
imp 4163 4170
imp 4154 4171
+ 260 480
= 4173 492
imp 4174 86
all 4175
imp 4176 86
imp 4177 86
all 4178
imp 4179 86
= 4173 483
imp 4181 86
all 4182
imp 4183 86
imp 4184 86
all 4185
imp 4186 86
imp 490 4187
imp 4180 4188
all 4189
spec 478 1 772
spec 477 5 4191
spec 4190 17 4192
spec 4172 0 4193
+ 114 67
= 4130 4195
imp 4196 86
all 4197
imp 4198 86
imp 4199 86
all 4200
imp 4201 86
= 435 4147
imp 4203 86
all 4204
imp 4205 86
imp 4206 86
all 4207
imp 4208 86
imp 4163 4209
spec 502 1 772
spec 501 17 4211
spec 4210 5 4212
+ 17 1011
= 1222 4214
imp 4215 86
all 4216
imp 4217 86
imp 4218 86
all 4219
imp 4220 86
imp 4221 4163
imp 825 4222
= 364 686
imp 4224 86
all 4225
imp 4226 86
+ 114 696
= 4228 1332
imp 4229 86
all 4230
imp 4231 86
imp 4232 86
all 4233
imp 4234 86
imp 4235 490
imp 4227 4236
all 4237
spec 512 1 772
spec 511 114 4239
spec 4238 17 4240
spec 4223 5 4241
mp 522 772 772
intro 4243
intro 4244
mp 524 772 4245
intro 4246
dne 4247
mp 268 772 772
intro 4249
intro 4250
mp 521 4248 4251
intro 4252
dne 4253
mp 268 4242 4254
mp 457 4255 772
mp 4202 4213 4256
mp 4145 4194 4257
spec 515 1 772
spec 514 17 4259
mp 524 772 2767
intro 4261
dne 4262
mp 272 4260 4263
mp 4137 4258 4264
mp 4127 4129 4265
mp 247 772 4266
mp 268 772 4254
imp 829 272
imp 264 4269
all 4270
imp 4271 86
imp 825 4272
imp 4273 86
imp 4274 86
imp 255 4275
mp 4274 772 772
intro 4277
intro 4278
mp 4276 772 4279
intro 4280
dne 4281
mp 4271 772 772
intro 4283
intro 4284
mp 4273 4282 4285
intro 4286
dne 4287
spec 4270 1 4288
+ 260 66
= 4290 4120
imp 4291 86
all 4292
imp 4293 86
imp 4294 86
all 4295
imp 4296 86
spec 444 114 4128
= 4290 4138
imp 4299 86
all 4300
imp 4301 86
imp 4302 86
all 4303
imp 4304 86
+ 686 150
= 4306 4147
imp 4307 86
all 4308
imp 4309 86
imp 4310 86
all 4311
imp 4312 86
= 4306 4156
imp 4314 86
all 4315
imp 4316 86
imp 4317 86
all 4318
imp 4319 86
imp 4163 4320
imp 4313 4321
+ 680 480
= 4323 492
imp 4324 86
all 4325
imp 4326 86
imp 4327 86
all 4328
imp 4329 86
= 4323 483
imp 4331 86
all 4332
imp 4333 86
imp 4334 86
all 4335
imp 4336 86
imp 490 4337
imp 4330 4338
all 4339
spec 477 114 4191
spec 4340 17 4341
spec 4322 0 4342
+ 260 67
= 4130 4344
imp 4345 86
all 4346
imp 4347 86
imp 4348 86
all 4349
imp 4350 86
spec 4210 114 4212
= 1638 1323
imp 4353 86
all 4354
imp 4355 86
imp 4356 86
all 4357
imp 4358 86
+ 260 696
= 4360 1332
imp 4361 86
all 4362
imp 4363 86
imp 4364 86
all 4365
imp 4366 86
imp 4367 4163
imp 853 4368
= 364 680
imp 4370 86
all 4371
imp 4372 86
imp 1357 490
imp 4373 4374
all 4375
spec 511 129 4239
spec 4376 17 4377
spec 4369 114 4378
mp 264 4379 772
+ 129 1011
= 1222 4381
imp 4382 86
all 4383
imp 4384 86
imp 4385 86
all 4386
imp 4387 86
= 1231 1332
imp 4389 86
all 4390
imp 4391 86
imp 4392 86
all 4393
imp 4394 86
imp 4395 1420
spec 1367 114 1368
spec 4396 17 4397
mp 4388 4398 772
mp 4359 4380 4399
mp 4351 4352 4400
mp 4305 4343 4401
mp 272 4260 772
mp 4137 4402 4403
mp 4297 4298 4404
mp 268 4289 4405
mp 264 4406 772
intro 4407
intro 4408
gen 4409
mp 527 4268 4410
intro 4411
mp 530 4267 4412
intro 4413
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
gen 4419
mp 539 4118 4420
intro 4421
+ 0 482
= 481 4423
imp 4424 86
all 4425
imp 4426 86
imp 4427 86
all 4428
imp 4429 86
+ 17 787
= 4431 436
imp 4432 86
all 4433
imp 4434 86
spec 4428 0 772
+ 5 797
= 4437 4120
spec 4433 1 772
= 4431 1
= 150 1
+ 0 150
= 1 4442
= 4442 1
+ 0 1931
spec 3 1931 772
= 4442 2
refl 4120
law 4448
subst 4447 67 1931 2973 4449
subst 4444 4445 1931 4446 4450
subst 4443 4120 1931 4451 4449
subst 4441 1931 4120 4452 2973
= 1 150
refl 67
law 4455
subst 4454 67 5 772 4456
subst 619 67 4120 4453 4457
+ 5 0
add0 5
law 4460
= 4431 25
refl 4437
law 4463
subst 4462 797 0 930 4464
subst 4440 4459 5 4461 4465
subst 4440 5 4120 4458 4466
mp 4438 4439 4467
intro 4468
mp 4435 4436 4469
intro 4470
mp 4430 772 4471
intro 4472
gen 4473
mp 232 772 4474
intro 4475
dne 4476
intro 4477
gen 4478
gen 4479
mp 516 4422 4480
intro 4481
= 1638 1223
imp 4483 86
all 4484
imp 4485 86
imp 4486 86
all 4487
imp 4488 86
= 4360 1232
imp 4490 86
all 4491
imp 4492 86
imp 4493 86
all 4494
imp 4495 86
+ 686 1030
+ 260 684
= 4497 4498
imp 4499 86
all 4500
imp 4501 86
imp 4502 86
all 4503
imp 4504 86
* 680 545
+ 260 4506
= 4507 1232
imp 4508 86
all 4509
imp 4510 86
spec 4503 66 772
* 686 66
+ 129 4513
+ 114 2148
= 4514 4515
spec 4509 67 772
= 4507 1
* 1009 5
+ 129 4519
* 691 17
+ 260 4521
= 4522 1
+ 260 1009
= 4524 1
= 1638 1
+ 114 2147
* 691 5
+ 129 4528
= 4529 1
* 1 2124
+ 4531 114
* 680 150
+ 129 4533
= 1 4534
= 4534 1
+ 114 4531
spec 2462 4531 2463
= 4534 130
= 4533 1
* 686 1931
* 5 114
* 680 4542
= 4543 1
* 1 1009
* 5 691
= 4546 56
* 1 680
= 1031 4548
spec 63 686 772
spec 4549 17 4550
refl 4545
law 4552
subst 4547 1009 2124 4551 4553
* 2139 17
* 5 680
* 4556 1
* 5 1031
= 4557 4558
spec 83 1 772
spec 82 686 4560
spec 4559 17 4561
* 1011 17
* 696 114
= 4564 2970
spec 4549 1 4550
refl 4563
law 4567
subst 4565 1011 2139 4566 4568
= 1 4564
* 1030 1
* 677 56
= 4571 4572
all 4573
spec 83 686 772
spec 4574 1 4575
spec 2152 17 4576
subst 4570 4563 4541 4577 4568
subst 4544 4563 4555 4569 4578
subst 4544 4555 4545 4562 4579
subst 4544 4545 4531 4554 4580
= 4533 1031
refl 2148
law 4583
subst 4582 67 1931 2973 4584
subst 4540 4541 4531 4581 4585
refl 4515
law 4587
subst 4539 2148 4531 4586 4588
subst 4536 4537 4532 4538 4589
subst 4535 4515 4532 4590 4588
= 4529 130
= 4528 1
* 114 680
* 4594 5
= 4595 1
* 17 2139
* 114 4556
= 4598 1
* 1931 686
* 4542 1
* 5 364
= 4601 4602
spec 82 17 4560
spec 4603 686 4604
* 67 686
* 150 680
= 4607 4548
refl 4606
law 4609
subst 4608 67 1931 2973 4610
= 1 4607
* 480 1
* 129 56
= 4613 4614
all 4615
spec 83 17 772
spec 4616 1 4617
spec 2130 686 4618
subst 4612 4606 4597 4619 4610
subst 4599 4606 4600 4611 4620
subst 4599 4600 4531 4605 4621
* 114 696
= 4623 364
refl 2126
law 4625
subst 4624 1011 2139 4566 4626
* 4594 1
* 114 1031
= 4628 4629
spec 4616 686 4617
spec 4630 1 4631
subst 4596 2126 4597 4627 4632
subst 4596 4597 4531 4622 4633
= 4528 61
refl 2147
law 4636
subst 4635 1009 2124 4551 4637
subst 4593 2125 4531 4634 4638
refl 4527
law 4640
subst 4592 2147 4531 4639 4641
subst 4530 4537 4532 4538 4642
subst 4530 4532 4515 4591 4643
+ 129 61
= 1638 4645
= 1 691
refl 1009
law 4648
subst 4647 1009 260 772 4649
refl 450
law 4651
subst 4646 260 1009 4650 4652
subst 4526 4527 4515 4644 4653
subst 4525 450 4515 4654 772
+ 260 1931
= 4522 4656
refl 4520
law 4658
subst 4657 1009 260 772 4659
subst 4523 448 4515 4655 4660
* 5 2124
+ 4662 129
= 1 4522
+ 129 4662
= 1172 2209
spec 15 129 772
spec 4666 4662 4667
= 4522 1172
= 4521 1
* 2124 5
* 4594 17
= 4672 1
* 5 686
* 17 4674
* 17 680
* 114 4676
= 4677 1
* 5 17
* 4679 686
* 17 114
* 4681 1
* 17 364
= 4682 4683
spec 2131 17 2132
spec 4684 686 4685
* 66 686
* 545 680
= 4688 4548
spec 2971 5 2972
refl 4687
law 4691
subst 4689 66 4679 4690 4692
= 1 4688
* 545 1
* 114 67
= 4695 4696
spec 4616 5 4617
spec 4697 686 4698
subst 4694 4687 4675 4699 4692
subst 4678 4687 4680 4693 4700
subst 4678 4680 4662 4686 4701
* 17 718
* 114 1028
= 4704 364
spec 4549 5 4550
refl 4703
law 4707
subst 4705 718 4674 4706 4708
spec 4630 5 4631
subst 4673 4703 4675 4709 4710
subst 4673 4675 4662 4702 4711
= 4521 1931
refl 4519
law 4714
subst 4713 1009 2124 4551 4715
subst 4670 4671 4662 4712 4716
subst 4669 4519 4662 4717 4659
subst 4523 4665 4663 4668 4718
subst 4664 4520 4663 4719 4659
= 4507 1172
= 4506 1
* 686 4679
* 680 4681
= 4724 1
* 5 1009
* 17 691
= 4727 67
refl 4726
law 4729
subst 4728 1009 2124 4551 4730
* 4674 17
* 4676 1
* 17 1031
= 4733 4734
spec 2131 686 2132
spec 4735 17 4736
* 718 17
* 1028 114
= 4739 2970
refl 4738
law 4741
subst 4740 718 4674 4706 4742
= 1 4739
* 1028 1
* 680 67
= 4745 4746
spec 4574 5 4575
spec 4747 17 4748
subst 4744 4738 4723 4749 4742
subst 4725 4738 4732 4743 4750
subst 4725 4732 4726 4737 4751
subst 4725 4726 4662 4731 4752
= 4506 1031
refl 4513
law 4755
subst 4754 66 4679 4690 4756
subst 4722 4723 4662 4753 4757
refl 4514
law 4759
subst 4721 4513 4662 4758 4760
subst 4518 4665 4663 4668 4761
subst 4518 4663 4520 4720 4762
subst 4518 4520 4515 4661 4763
mp 4516 4517 4764
intro 4765
mp 4511 4512 4766
intro 4767
mp 4505 772 4768
intro 4769
gen 4770
mp 453 772 4771
intro 4772
dne 4773
mp 4496 772 4774
intro 4775
gen 4776
mp 456 772 4777
intro 4778
dne 4779
mp 4489 772 4780
intro 4781
gen 4782
mp 506 772 4783
intro 4784
dne 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
mp 513 4482 4792
intro 4793
+ 129 449
= 458 4795
imp 4796 86
all 4797
imp 4798 86
imp 4799 86
all 4800
imp 4801 86
spec 4357 1 772
= 483 481
spec 4797 5 772
+ 129 716
= 1 4806
refl 481
law 4808
subst 4807 481 483 772 4809
mp 4804 4805 4810
intro 4811
mp 4799 4803 4812
intro 4813
mp 4359 772 4814
intro 4815
gen 4816
mp 486 772 4817
intro 4818
dne 4819
mp 4802 772 4820
intro 4821
gen 4822
mp 489 772 4823
intro 4824
dne 4825
intro 4826
gen 4827
gen 4828
gen 4829
mp 503 4794 4830
intro 4831
= 1250 4498
imp 4833 86
all 4834
imp 4835 86
imp 4836 86
all 4837
imp 4838 86
+ 677 1283
+ 686 1101
= 4840 4841
imp 4842 86
all 4843
imp 4844 86
imp 4845 86
all 4846
imp 4847 86
* 677 135
+ 680 4849
= 4850 4498
imp 4851 86
all 4852
imp 4853 86
spec 4846 137 772
* 680 137
+ 686 4856
* 680 25
+ 129 4858
= 4857 4859
spec 4852 25 772
= 4850 1
+ 686 691
+ 4863 696
+ 680 1593
+ 4865 682
= 4866 1
+ 260 1028
+ 4868 696
+ 686 1027
+ 4870 682
= 4871 1
+ 4360 1028
+ 686 682
+ 4874 1027
= 4875 1
+ 1232 1028
+ 260 1030
+ 4878 1027
= 4879 1
+ 4676 129
+ 4548 4881
* 677 137
+ 260 4883
= 1 4884
= 4884 1
+ 4548 4676
+ 129 4887
+ 2117 2246
+ 260 4889
= 4890 1
+ 129 4676
+ 4548 4892
+ 260 2246
+ 2117 4894
+ 2117 1
= 4895 4896
spec 4666 4676 4667
refl 4893
law 4899
subst 4897 4892 4881 4898 4900
+ 260 4896
+ 2117 1172
= 4902 4903
+ 686 8
+ 5 1181
= 4905 4906
all 4907
spec 34 129 772
spec 4908 4548 4909
spec 4904 4676 4910
subst 4891 4893 4882 4901 4911
= 4884 1172
= 4883 1
* 680 42
* 677 2389
= 4916 1
+ 1031 1028
+ 1030 1027
= 4919 1
+ 4548 1028
+ 2117 1027
= 4922 4896
= 684 1962
spec 63 680 772
spec 4924 17 4925
refl 4921
law 4927
subst 4923 1028 4676 4926 4928
= 4919 1681
spec 4924 1 4925
refl 4918
law 4932
subst 4930 1031 4548 4931 4933
subst 4920 4921 4887 4929 4934
* 677 8
+ 1030 684
= 4936 4937
all 2294
spec 71 680 772
spec 4939 1 4940
spec 4938 17 4941
subst 4917 4918 4887 4935 4942
= 4883 684
spec 2718 1 2719
refl 4858
law 4946
subst 4944 25 42 4945 4947
subst 4914 4915 4887 4943 4948
refl 4859
law 4950
subst 4913 4858 4887 4949 4951
subst 4886 4888 4882 4912 4952
subst 4885 4859 4882 4953 4951
+ 4548 129
+ 4955 4676
+ 2117 260
+ 4957 2246
= 4958 1
+ 4957 1
= 4960 4903
+ 2119 5
+ 4962 1
+ 2119 8
= 4963 4964
all 4965
spec 23 4548 772
spec 4966 129 4967
spec 4961 4676 4968
subst 4959 4893 4882 4901 4969
+ 4955 1028
+ 4957 1027
= 4972 4960
refl 4971
law 4974
subst 4973 1028 4676 4926 4975
= 4879 1681
= 4878 1
+ 129 4548
spec 4666 4548 4667
= 4878 1172
refl 1232
law 4982
subst 4981 1031 4548 4931 4983
subst 4978 4979 4955 4980 4984
refl 4877
law 4986
subst 4977 1232 4955 4985 4987
subst 4880 4971 4956 4976 4988
subst 4880 4956 4882 4970 4989
subst 4880 4882 4859 4954 4990
= 4875 1681
refl 4873
law 4993
subst 4992 4360 1232 772 4994
subst 4876 4877 4859 4991 4995
+ 4676 260
+ 4556 4997
= 1 4875
+ 4556 260
+ 5000 4676
+ 2524 686
+ 5002 2246
= 5003 1
+ 260 4676
+ 4556 5005
+ 686 2246
+ 2524 5007
+ 2524 1
= 5008 5009
+ 1 686
= 1181 5011
spec 15 260 772
spec 5012 4676 5013
refl 5006
law 5015
subst 5010 5005 4997 5014 5016
+ 5002 1
+ 2524 1181
= 5018 5019
+ 2532 5
+ 5021 1
+ 2532 8
= 5022 5023
all 5024
spec 23 4556 772
spec 5025 260 5026
spec 5020 4676 5027
subst 5004 5006 4998 5017 5028
+ 5000 1028
+ 5002 1027
= 5031 5018
refl 5030
law 5033
subst 5032 1028 4676 4926 5034
= 4874 1
+ 260 4556
spec 5012 4556 5013
= 4874 1181
spec 4924 5 4925
refl 4360
law 5041
subst 5039 696 4556 5040 5042
subst 5036 5037 5000 5038 5043
subst 4992 4360 5000 5044 4994
subst 4876 5030 5001 5035 5045
subst 4876 5001 4998 5029 5046
subst 4999 4873 4998 5047 4994
+ 4997 4556
+ 2246 686
+ 5050 2524
= 5051 1
+ 4676 5000
+ 2246 5009
+ 2246 1
+ 2524 5055
= 5054 5056
+ 2248 8
+ 2248 1
+ 5 5059
= 5058 5060
all 5061
spec 34 4676 772
spec 5062 4556 5063
spec 5057 260 5064
+ 4676 5037
+ 686 2524
+ 2246 5067
= 5068 5055
refl 5066
law 5070
subst 5069 5037 5000 5038 5071
+ 5050 1
+ 2246 1181
= 5073 5074
+ 2248 5
+ 5076 1
= 5077 5058
all 5078
spec 23 4676 772
spec 5079 260 5080
spec 5075 4556 5081
subst 5052 5066 5053 5072 5082
subst 5052 5053 4998 5065 5083
+ 4997 696
+ 5050 682
= 5086 5073
refl 5085
law 5088
subst 5087 696 4556 5040 5089
+ 1 682
= 4871 5091
= 4870 1
= 4870 1181
refl 4868
law 5095
subst 5094 1028 4676 4926 5096
subst 5093 5005 4997 5014 5097
refl 4869
law 5099
subst 5092 4868 4997 5098 5100
subst 4872 5085 5049 5090 5101
subst 4872 5049 4998 5084 5102
subst 4872 4998 4873 5048 5103
subst 4872 4873 4859 4996 5104
= 4866 5091
refl 4864
law 5107
subst 5106 4863 4868 772 5108
subst 4867 4869 4859 5105 5109
+ 4594 686
+ 4556 5111
= 1 4866
+ 5111 4556
* 129 677
+ 5115 680
+ 5116 2524
= 5117 1
+ 4556 686
+ 4594 5119
+ 5115 5009
+ 5115 1
+ 2524 5122
= 5121 5123
* 260 1098
+ 5125 8
+ 5125 1
+ 5 5127
= 5126 5128
all 5129
spec 34 4594 772
spec 5130 4556 5131
spec 5124 686 5132
+ 686 4556
+ 4594 5134
+ 680 2524
+ 5115 5136
= 5137 5122
spec 2349 4556 2350
refl 5135
law 5140
subst 5138 5134 5119 5139 5141
+ 5116 1
+ 5115 2348
= 5143 5144
+ 5125 5
+ 5146 1
= 5147 5126
all 5148
spec 23 4594 772
spec 5149 686 5150
spec 5145 4556 5151
subst 5118 5135 5120 5142 5152
subst 5118 5120 5112 5133 5153
+ 5111 696
+ 5116 682
= 5156 5143
refl 5155
law 5158
subst 5157 696 4556 5040 5159
= 4865 1
+ 686 4594
spec 2349 4594 2350
= 4865 2348
spec 4924 114 4925
refl 4863
law 5166
subst 5164 691 4594 5165 5167
subst 5161 5162 5111 5163 5168
subst 5106 4863 5111 5169 5108
subst 4867 5155 5114 5160 5170
subst 4867 5114 5112 5154 5171
subst 5113 4864 5112 5172 5108
+ 4556 4594
+ 686 5174
+ 2524 5115
+ 680 5176
= 5177 1
+ 4556 5162
+ 680 5115
+ 2524 5180
= 5181 5009
refl 5179
law 5183
subst 5182 5162 5111 5163 5184
+ 680 5009
+ 2524 2348
= 5186 5187
spec 2362 4556 2363
spec 5188 4594 5189
subst 5178 5179 5112 5185 5190
= 4850 2348
= 4849 1
* 680 2389
* 677 2391
= 5195 1
+ 696 691
+ 682 1593
= 5198 1
+ 4556 691
+ 2524 1593
= 5201 5009
refl 5200
law 5203
subst 5202 691 4594 5165 5204
+ 1 1593
= 5198 5206
refl 5197
law 5208
subst 5207 696 4556 5040 5209
subst 5199 5200 5174 5205 5210
* 677 25
+ 682 684
= 5212 5213
spec 4939 5 4940
spec 5214 114 5215
subst 5196 5197 5174 5211 5216
= 4849 684
refl 4856
law 5219
subst 5218 137 2389 2464 5220
subst 5193 5194 5174 5217 5221
refl 4857
law 5223
subst 5192 4856 5174 5222 5224
subst 4862 5175 5112 5191 5225
subst 4862 5112 4864 5173 5226
subst 4862 4864 4859 5110 5227
mp 4860 4861 5228
intro 5229
mp 4854 4855 5230
intro 5231
mp 4848 772 5232
intro 5233
gen 5234
mp 4492 772 5235
intro 5236
dne 5237
mp 4839 772 5238
intro 5239
gen 5240
mp 4495 772 5241
intro 5242
dne 5243
mp 1239 772 5244
intro 5245
gen 5246
mp 453 772 5247
intro 5248
dne 5249
mp 1230 772 5250
intro 5251
gen 5252
mp 456 772 5253
intro 5254
dne 5255
intro 5256
intro 5257
gen 5258
gen 5259
gen 5260
gen 5261
mp 479 4832 5262
intro 5263
+ 114 148
= 482 5265
imp 5266 86
all 5267
imp 5268 86
= 482 148
imp 5270 86
all 5271
imp 5272 86
= 449 5
imp 5274 86
all 5275
imp 5276 86
+ 129 5
= 449 5278
imp 5279 86
all 5280
imp 5281 86
= 449 129
imp 5283 86
all 5284
imp 5285 86
imp 5282 5286
imp 5277 5287
= 1011 5
imp 5289 86
all 5290
imp 5291 86
= 1011 18
imp 5293 86
all 5294
imp 5295 86
= 1011 17
imp 5297 86
all 5298
imp 5299 86
imp 5296 5300
imp 5292 5301
all 5302
spec 433 114 772
spec 5303 17 5304
spec 5288 150 5305
= 150 150
spec 5271 5 772
refl 150
law 5309
mp 5307 5308 5310
intro 5311
mp 5273 5306 5312
= 364 435
spec 5267 1 772
= 480 1
= 1 5265
refl 435
law 5318
subst 5317 435 436 772 5319
+ 0 480
= 1 5321
= 5321 1
+ 0 2970
spec 3 2970 772
= 5321 2
= 482 1927
spec 63 114 772
spec 5327 1 5328
refl 436
law 5330
subst 5326 364 2970 5329 5331
subst 5323 5324 2970 5325 5332
subst 5322 436 2970 5333 5331
subst 5316 2970 436 5334 5329
subst 5316 436 435 5320 5335
mp 5314 5315 5336
intro 5337
mp 5269 5313 5338
mp 507 772 5339
intro 5340
gen 5341
mp 439 772 5342
intro 5343
dne 5344
mp 416 772 5345
intro 5346
gen 5347
mp 442 772 5348
intro 5349
dne 5350
intro 5351
gen 5352
gen 5353
mp 446 5264 5354
intro 5355
+ 5 17
= 364 5357
imp 5358 86
all 5359
imp 5360 86
= 482 17
imp 5362 86
all 5363
imp 5364 86
= 482 18
imp 5366 86
all 5367
imp 5368 86
= 482 5
imp 5370 86
all 5371
imp 5372 86
imp 5369 5373
imp 5365 5374
= 449 17
imp 5376 86
all 5377
imp 5378 86
= 449 18
imp 5380 86
all 5381
imp 5382 86
imp 5383 5277
imp 5379 5384
all 5385
spec 428 17 772
spec 5386 1 5387
spec 5375 5 5388
mp 424 5389 772
spec 2979 1 2980
subst 5373 8 13 5391 772
mp 5361 5390 5392
intro 5393
intro 5394
gen 5395
gen 5396
gen 5397
mp 434 5356 5398
intro 5399
+ 114 17
= 482 5401
imp 5402 86
all 5403
= 449 114
imp 5405 86
all 5406
imp 5407 86
+ 129 114
+ 5409 1
= 5410 129
imp 5411 86
all 5412
imp 5413 86
spec 94 129 772
subst 5292 0 17 1898 5415
intro 5416
+ 114 129
+ 5418 1
+ 0 129
= 5419 5420
imp 5421 86
all 5422
imp 5423 86
+ 5278 1
= 5425 912
imp 5426 86
all 5427
imp 5428 86
= 130 0
imp 5430 86
all 5431
imp 5432 86
imp 5429 5433
+ 260 5
+ 5435 1
= 5436 18
imp 5437 86
all 5438
imp 5439 86
= 1172 17
imp 5441 86
all 5442
imp 5443 86
imp 5440 5444
all 5445
spec 168 17 772
spec 5446 0 5447
spec 5434 114 5448
= 5410 5420
imp 5450 86
all 5451
imp 5452 86
= 5419 5409
imp 5454 86
all 5455
imp 5456 86
+ 129 260
+ 5458 1
+ 260 129
= 5459 5460
imp 5461 86
all 5462
imp 5463 86
+ 5460 1
= 5465 5
imp 5466 86
all 5467
imp 5468 86
= 5459 5
imp 5470 86
all 5471
imp 5472 86
imp 5469 5473
imp 5464 5474
+ 0 114
+ 260 686
+ 5477 1
= 5478 17
imp 5479 86
all 5480
imp 5481 86
= 5478 5
imp 5483 86
all 5484
imp 5485 86
imp 110 5486
imp 5482 5487
all 5488
+ 17 114
spec 127 5490 772
spec 5489 5401 5491
spec 5475 5476 5492
= 5490 5401
= 5418 1
imp 5495 5473
spec 112 5490 772
spec 5496 5401 5497
= 1 5409
spec 2462 17 2463
refl 5401
law 5501
subst 5499 5401 5490 5500 5502
mp 5494 5498 5503
mp 5457 5493 5504
= 130 5420
imp 5506 86
all 5507
imp 5508 86
= 5465 260
imp 5510 86
all 5511
imp 5512 86
= 1172 5
imp 5514 86
all 5515
imp 5516 86
imp 5517 5469
imp 5513 5518
+ 686 260
+ 5520 1
= 5521 17
imp 5522 86
all 5523
imp 5524 86
= 5521 5
imp 5526 86
all 5527
imp 5528 86
imp 110 5529
imp 5525 5530
all 5531
spec 127 5401 772
spec 5532 114 5533
spec 5519 5476 5534
mp 5414 5535 772
= 114 5476
= 129 1
imp 5538 5517
spec 112 114 772
spec 5539 5476 5540
= 1 5420
spec 3 114 772
refl 5476
law 5544
subst 5542 5476 114 5543 5545
mp 5537 5541 5546
mp 5509 5536 5547
mp 5453 5505 5548
mp 5424 5449 5549
mp 752 896 5550
mp 357 5417 5551
intro 5552
= 3142 129
imp 5554 86
all 5555
imp 5556 86
= 5410 447
imp 5558 86
all 5559
imp 5560 86
= 5465 1009
imp 5562 86
all 5563
imp 5564 86
+ 1009 1
= 5566 5
imp 5567 86
all 5568
imp 5569 86
imp 5570 5469
imp 5565 5571
spec 5532 482 5533
spec 5572 114 5573
= 5401 482
= 5409 1
imp 5576 5469
spec 112 5401 772
spec 5577 482 5578
= 1 447
refl 482
law 5581
subst 5580 482 5401 772 5582
mp 5575 5579 5583
mp 5561 5574 5584
= 2903 129
imp 5586 86
all 5587
imp 5588 86
= 3142 716
imp 5590 86
all 5591
imp 5592 86
= 5566 715
imp 5594 86
all 5595
imp 5596 86
+ 715 1
= 5598 5
imp 5599 86
all 5600
imp 5601 86
imp 5602 5570
imp 5597 5603
+ 691 1
= 5605 17
imp 5606 86
all 5607
imp 5608 86
= 5605 5
imp 5610 86
all 5611
imp 5612 86
imp 110 5613
imp 5609 5614
all 5615
spec 127 482 772
spec 5616 480 5617
spec 5604 114 5618
= 1172 260
imp 5620 86
all 5621
imp 5622 86
= 1181 686
imp 5624 86
all 5625
imp 5626 86
= 5566 718
imp 5628 86
all 5629
imp 5630 86
imp 110 5631
imp 5627 5632
= 2348 680
imp 5634 86
all 5635
imp 5636 86
+ 1028 1
= 5638 696
imp 5639 86
all 5640
imp 5641 86
imp 110 5642
imp 5637 5643
all 5644
= 2359 114
imp 5646 86
all 5647
imp 5648 86
+ 682 1
= 5650 150
imp 5651 86
all 5652
imp 5653 86
imp 110 5654
imp 5649 5655
all 5656
all 5657
spec 159 129 772
spec 5658 129 5659
spec 5645 1 5660
spec 5633 5 5661
spec 99 129 772
mp 5623 5662 5663
mp 206 5664 3966
mp 5593 5619 5665
= 480 114
= 716 1
imp 5668 5602
spec 112 480 772
spec 5669 114 5670
mp 5667 5671 772
mp 5589 5666 5672
mp 5557 5585 5673
mp 5414 5553 5674
mp 5408 772 5675
intro 5676
= 1011 129
imp 5678 86
all 5679
imp 5680 86
spec 5679 1 772
= 4795 5409
+ 1 718
= 5684 2461
= 718 129
imp 5685 5686
+ 1 1028
= 5688 13
= 1028 5
imp 5689 5690
all 5691
spec 46 449 772
spec 5692 114 5693
spec 5687 129 5694
= 1222 1
+ 716 449
+ 715 718
= 5698 1
* 260 25
* 686 137
= 5701 1
= 5701 1011
refl 5700
law 5704
subst 5703 25 5 772 5705
subst 5702 447 5409 772 5706
= 1 5701
* 686 115
+ 715 1011
= 5709 5710
* 680 8
+ 696 1031
= 5712 5713
all 5714
spec 71 260 772
spec 5715 17 5716
spec 5711 1 5717
subst 5708 5700 5697 5718 5705
subst 5699 5700 5409 5707 5719
= 1222 5684
= 1 715
refl 716
law 5723
subst 5722 716 129 772 5724
refl 4795
law 5726
subst 5721 129 716 5725 5727
subst 5696 5697 5409 5720 5728
mp 5683 5695 5729
mp 5405 5682 5730
intro 5731
mp 5681 772 5732
intro 5733
gen 5734
mp 109 772 5735
intro 5736
dne 5737
mp 5408 772 5738
intro 5739
mp 202 5677 5740
intro 5741
dne 5742
mp 5408 772 5743
intro 5744
gen 5745
mp 5404 772 5746
intro 5747
dne 5748
mp 5365 772 5749
intro 5750
gen 5751
mp 415 772 5752
intro 5753
dne 5754
intro 5755
intro 5756
gen 5757
gen 5758
gen 5759
mp 429 5400 5760
intro 5761
+ 17 51
+ 5763 1
+ 5 51
= 5764 5765
imp 5766 86
all 5767
imp 5768 86
= 5425 18
imp 5770 86
all 5771
imp 5772 86
= 130 17
imp 5774 86
all 5775
imp 5776 86
imp 5773 5777
all 5778
spec 168 5 772
spec 5779 1 5780
spec 166 51 5781
= 171 5765
imp 5783 86
all 5784
imp 5785 86
= 5764 170
imp 5787 86
all 5788
imp 5789 86
+ 114 51
+ 5791 1
= 5792 320
imp 5793 86
all 5794
imp 5795 86
= 5792 5
imp 5797 86
all 5798
imp 5799 86
imp 1189 5800
imp 5796 5801
+ 1 51
+ 129 51
+ 5804 1
= 5805 17
imp 5806 86
all 5807
imp 5808 86
= 5805 5
imp 5810 86
all 5811
imp 5812 86
imp 110 5813
imp 5809 5814
all 5815
spec 127 5765 772
spec 5816 6 5817
spec 5802 5803 5818
= 5765 6
= 5763 1
imp 5821 5800
spec 112 5765 772
spec 5822 6 5823
+ 51 5
= 1 170
= 170 1
spec 2979 51 2980
= 1 5763
s 4459
+ 17 0
s 5831
= 5832 195
refl 5830
law 5834
subst 5833 4459 5 4461 5835
addS 5 0
law 5837
subst 5821 5830 6 5836 5838
refl 5765
law 5840
subst 5829 5765 6 5839 5841
subst 5827 5765 5825 5828 5842
refl 6
law 5844
subst 5826 6 5825 5843 5845
subst 5821 5825 6 5846 5828
mp 5820 5824 5847
mp 5790 5819 5848
= 7 5765
imp 5850 86
all 5851
imp 5852 86
imp 188 1189
imp 3397 5854
spec 1202 195 1203
spec 5855 5803 5856
mp 175 5857 772
= 195 5803
= 6 1
imp 5860 188
spec 112 195 772
spec 5861 5803 5862
= 1 5765
spec 15 1 772
spec 14 51 5865
refl 5803
law 5867
subst 5864 5803 218 5866 5868
= 5765 1
+ 1 0
s 5871
= 5830 195
add0 1
law 5874
refl 5872
law 5876
subst 5873 5871 1 5875 5877
addS 1 0
law 5879
subst 5870 5872 195 5878 5880
subst 5864 5803 195 5881 5868
subst 5860 5803 218 5866 5882
subst 5860 218 5803 5869 5883
mp 5859 5863 5884
mp 5853 5858 5885
mp 5786 5849 5886
mp 5769 5782 5887
intro 5888
gen 5889
gen 5890
mp 412 5762 5891
intro 5892
imp 376 86
all 5894
imp 5895 86
imp 2899 86
all 5897
imp 5898 86
spec 5897 1 772
imp 550 2899
imp 617 2927
all 5902
imp 3027 2954
all 5904
all 5905
spec 380 114 772
spec 5906 17 5907
spec 5903 5 5908
spec 5901 1 5909
mp 347 5910 772
mp 376 5900 5911
intro 5912
mp 5899 772 5913
intro 5914
gen 5915
mp 349 772 5916
intro 5917
dne 5918
mp 5896 772 5919
intro 5920
gen 5921
mp 352 4001 5922
intro 5923
dne 5924
mp 407 772 5925
intro 5926
= 5 5
imp 193 5928
+ 56 17
= 5930 17
imp 5931 86
all 5932
imp 5933 86
imp 5934 86
imp 188 5935
imp 5936 86
imp 222 5937
imp 5938 86
imp 5929 5939
imp 5940 86
spec 405 5 772
refl 5
law 5943
intro 5944
mp 5929 772 5945
mp 5938 5946 4067
intro 5947
mp 5941 5942 5948
intro 5949
mp 407 772 5950
intro 5951
mp 194 5927 5952
intro 5953
dne 5954
gen 5955
gen 5956
mp 409 5893 5957
intro 5958
mp 359 772 4104
mp 342 772 4098
spec 367 5 772
mp 346 772 3055
intro 5963
dne 5964
mp 344 5962 5965
intro 5966
mp 369 5961 5967
intro 5968
intro 5969
mp 373 5960 5970
intro 5971
intro 5972
gen 5973
gen 5974
gen 5975
gen 5976
mp 381 5959 5977
intro 5978
spec 313 1 772
mp 222 5980 772
imp 2808 86
all 5982
imp 5983 86
imp 2821 86
all 5985
imp 5986 86
subst 383 5 195 772 5944
= 7 170
imp 5989 86
all 5990
imp 5991 86
+ 3417 5
= 5993 129
imp 5994 86
all 5995
imp 5996 86
imp 5997 86
imp 5992 5998
imp 5999 86
imp 6000 86
all 6001
spec 337 1 772
spec 336 17 6003
= 7 576
imp 6005 86
all 6006
imp 6007 86
+ 3429 1
= 6009 260
imp 6010 86
imp 6008 6011
imp 6012 86
imp 6013 86
all 6014
imp 6015 86
imp 6016 86
all 6017
imp 6018 86
= 7 578
imp 6020 86
all 6021
imp 6022 86
+ 583 1
= 6024 686
imp 6025 86
imp 6023 6026
imp 6027 86
imp 6028 86
all 6029
imp 6030 86
imp 6031 86
all 6032
imp 6033 86
spec 6032 1 772
= 171 320
imp 6036 86
all 6037
imp 6038 86
imp 6039 5995
imp 6040 86
spec 6014 5 772
mp 6039 772 772
mp 5994 6043 772
intro 6044
mp 6041 6042 6045
intro 6046
mp 6016 6035 6047
intro 6048
mp 6034 772 6049
intro 6050
gen 6051
mp 5996 772 6052
intro 6053
dne 6054
intro 6055
mp 5997 772 772
intro 6057
intro 6058
mp 5999 772 6059
intro 6060
dne 6061
mp 5997 6056 6062
intro 6063
mp 5992 772 772
intro 6065
intro 6066
mp 5999 772 6067
intro 6068
dne 6069
mp 5992 6064 6070
intro 6071
mp 6000 6072 772
mp 6019 772 6073
intro 6074
gen 6075
mp 6002 6004 6076
intro 6077
dne 6078
subst 5987 195 5 5988 6079
mp 5984 772 6080
intro 6081
gen 6082
mp 198 5981 6083
intro 6084
dne 6085
intro 6086
gen 6087
gen 6088
mp 356 5979 6089
intro 6090
= 326 170
imp 6092 86
all 6093
imp 6094 86
imp 6095 86
imp 324 6096
imp 6097 86
imp 6098 86
all 6099
imp 6100 86
imp 336 6101
all 6102
= 5993 0
imp 6104 86
all 6105
imp 6106 86
imp 6107 86
imp 5992 6108
imp 6109 86
imp 6110 86
all 6111
imp 6112 86
ind 336
+ 55 0
= 6115 0
imp 6116 86
all 6117
imp 6118 86
imp 6119 86
imp 318 6120
imp 6121 86
spec 6111 0 772
spec 318 1 772
mp 318 772 6124
* 195 0
+ 6126 0
= 6127 0
spec 6117 0 772
* 6 0
+ 6130 0
= 6131 1
mul0 195
law 6133
add0 6126
law 6135
subst 6132 6126 0 6134 6136
mp 6128 6129 6137
intro 6138
mp 6119 6125 6139
intro 6140
mp 6122 6123 6141
intro 6142
mp 6113 6114 6143
+ 586 5
= 6145 320
imp 6146 86
all 6147
imp 6148 86
imp 6149 86
imp 6008 6150
imp 6151 86
imp 6152 86
all 6153
imp 6154 86
mp 330 772 772
intro 6156
intro 6157
mp 332 772 6158
intro 6159
dne 6160
* 578 1
+ 6162 5
= 6163 576
imp 6164 86
all 6165
imp 6166 86
imp 6167 86
imp 6023 6168
imp 6169 86
imp 6170 86
all 6171
imp 6172 86
= 6 320
imp 6174 86
s 170
+ 6176 1
= 6177 576
imp 6178 86
all 6179
imp 6180 86
+ 586 170
= 6182 320
imp 6183 86
all 6184
imp 6185 86
imp 6186 86
imp 6181 6187
imp 6188 86
spec 6171 6 772
= 171 576
imp 6191 86
all 6192
imp 6193 86
imp 5827 86
s 320
+ 6196 1
= 6197 5
imp 6198 86
all 6199
imp 6200 86
imp 6195 6201
imp 1189 6202
spec 212 6 772
spec 6203 320 6204
mp 6194 6205 772
mp 6175 6206 772
mp 6181 772 6207
+ 325 6
= 6209 170
spec 6184 1 772
+ 583 170
= 6212 1
s 326
+ 583 17
s 6215
= 6216 195
refl 6214
law 6218
subst 6217 326 17 772 6219
addS 325 5
law 6221
subst 6213 6214 170 6220 6222
mp 6210 6211 6223
intro 6224
mp 6186 6208 6225
intro 6226
mp 6189 6190 6227
intro 6228
mp 6173 772 6229
intro 6230
+ 586 0
= 6232 320
imp 6233 86
all 6234
imp 6235 86
imp 6236 86
imp 3336 6237
imp 6238 86
spec 6171 0 772
spec 318 114 772
mp 3336 772 6241
* 320 195
+ 6243 0
= 6244 170
spec 6234 195 772
+ 3845 0
= 6247 1
+ 325 320
= 3688 1
+ 61 1
+ 61 170
= 6251 6252
= 1 576
subst 5826 6 320 772 5845
refl 320
law 6256
subst 6254 320 6 6255 6257
+ 55 6
refl 6259
law 6260
subst 6253 6 320 6258 6261
subst 6250 6209 170 6223 6262
mulS 320 1
law 6264
add0 6243
law 6266
subst 6248 6243 6249 6265 6267
subst 6248 6249 170 6263 6268
mp 6245 6246 6269
intro 6270
mp 6236 6242 6271
intro 6272
mp 6239 6240 6273
intro 6274
mp 6173 772 6275
intro 6276
mp 6175 6231 6277
intro 6278
dne 6279
mp 6173 772 6280
intro 6281
gen 6282
mp 329 6161 6283
intro 6284
dne 6285
intro 6286
mp 324 772 772
intro 6288
intro 6289
mp 332 772 6290
intro 6291
dne 6292
mp 324 6287 6293
mp 6155 772 6294
intro 6295
gen 6296
mp 335 772 6297
intro 6298
dne 6299
intro 6300
gen 6301
mp 6103 6144 6302
gen 6303
mp 338 6091 6304
intro 6305
gen 4091
mp 319 6306 6307
intro 6308
spec 200 1 772
mp 194 6310 4065
intro 6311
gen 6312
mp 314 6309 6313
intro 6314
spec 94 1 772
mp 94 772 6316
spec 89 1 772
mp 89 772 6318
intro 772
intro 6320
gen 6321
mp 305 6319 6322
intro 6323
mp 308 6317 6324
intro 6325
gen 6326
mp 312 6315 6327
intro 6328
spec 216 1 772
spec 215 0 6330
mp 300 6331 772
mp 104 6332 3995
intro 6333
gen 6334
mp 302 6329 6335
intro 6336
imp 272 619
imp 424 6338
spec 250 5 772
spec 6339 1 6340
mp 287 772 772
intro 6342
intro 6343
mp 289 772 6344
intro 6345
dne 6346
mp 284 772 772
intro 6348
intro 6349
mp 286 6347 6350
intro 6351
dne 6352
spec 283 5 6353
mp 255 772 772
intro 6355
intro 6356
mp 280 772 6357
intro 6358
dne 6359
mp 255 6354 6360
mp 259 772 772
intro 6362
intro 6363
mp 277 2777 6364
intro 6365
dne 6366
mp 259 6361 6367
mp 233 6341 6368
mp 289 772 4251
intro 6370
dne 6371
mp 268 2784 6372
mp 286 6347 2767
intro 6374
dne 6375
mp 272 6373 6376
mp 247 6369 6377
intro 6378
intro 6379
gen 6380
gen 6381
gen 6382
gen 6383
mp 296 6337 6384
intro 6385
imp 382 86
imp 3962 619
imp 123 6388
spec 216 5 772
spec 6389 1 6390
imp 194 123
imp 424 6392
spec 236 5 772
spec 6393 1 6394
mp 233 6395 772
mp 194 6396 772
mp 110 6391 6397
spec 236 1 772
spec 235 5 6399
mp 247 6400 772
mp 6387 6401 772
mp 206 6398 6402
mp 106 772 6403
intro 6404
subst 383 5 0 772 5944
subst 106 0 5 6406 772
intro 6407
= 48 17
imp 6409 86
all 6410
imp 6411 86
spec 242 5 772
subst 272 1 0 772 772
mp 6412 6413 6414
mp 382 6408 6415
subst 808 1 5 6416 905
mp 106 772 6417
intro 6418
mp 194 6405 6419
intro 6420
dne 6421
mp 106 772 6422
intro 6423
subst 619 0 1 4063 772
intro 6425
spec 242 1 772
subst 247 5 0 772 772
mp 241 6427 6428
mp 193 6426 6429
mp 106 772 6430
intro 6431
mp 6387 6424 6432
intro 6433
dne 6434
intro 6435
intro 6436
gen 6437
gen 6438
mp 251 6386 6439
intro 6440
spec 49 1 772
= 1 3073
refl 48
law 6444
subst 6443 48 5 772 6445
subst 619 48 0 6442 6446
mp 382 772 6447
intro 6448
gen 6449
mp 240 772 6450
intro 6451
dne 6452
intro 6453
gen 6454
mp 243 6441 6455
intro 6456
= 2801 17
imp 6458 86
all 6459
imp 6460 86
= 115 150
imp 6462 86
all 6463
imp 6464 86
= 130 148
imp 6466 86
all 6467
imp 6468 86
= 149 5
imp 6470 86
all 6471
imp 6472 86
= 130 5
imp 6474 86
all 6475
imp 6476 86
imp 6473 6477
imp 6469 6478
imp 110 5517
imp 5444 6480
all 6481
spec 127 17 772
spec 6482 67 6483
spec 6479 5 6484
= 130 480
imp 6486 86
all 6487
imp 6488 86
imp 222 6489
spec 228 17 772
spec 6490 1 6491
mp 222 6492 4000
mp 6465 6485 6493
imp 4441 6473
spec 112 67 772
spec 6495 5 6496
mp 230 6497 772
mp 6461 6494 6498
intro 6499
= 150 364
subst 6501 1 0 772 4456
subst 4441 797 0 930 6502
subst 619 67 0 6503 4457
mp 382 772 6504
intro 6505
mp 194 6500 6506
mp 119 772 6507
intro 6508
gen 6509
mp 232 772 6510
intro 6511
dne 6512
intro 6513
intro 6514
gen 6515
gen 6516
mp 237 6457 6517
intro 6518
+ 788 1
= 6520 66
imp 6521 86
all 6522
imp 6523 86
= 25 788
imp 6525 86
all 6526
imp 6527 86
= 115 775
imp 6529 86
all 6530
imp 6531 86
+ 775 1
= 6533 5
imp 6534 86
all 6535
imp 6536 86
imp 6537 123
imp 6532 6538
imp 110 6477
imp 5777 6540
all 6541
spec 127 5 772
spec 6542 798 6543
spec 6539 56 6544
= 5 798
spec 3968 798 3969
= 1 788
refl 798
law 6549
subst 6548 798 5 944 6550
mp 6546 6547 6551
mp 6528 6545 6552
= 25 17
imp 6554 86
all 6555
imp 6556 86
= 115 114
imp 6558 86
all 6559
imp 6560 86
= 6533 150
imp 6562 86
all 6563
imp 6564 86
imp 222 6565
imp 6561 6566
= 130 129
imp 6568 86
all 6569
imp 6570 86
= 149 480
imp 6572 86
all 6573
imp 6574 86
imp 110 6575
imp 6571 6576
all 6577
= 2903 150
imp 6579 86
all 6580
imp 6581 86
imp 110 6582
imp 3384 6583
all 6584
all 6585
spec 159 5 772
spec 6586 5 6587
spec 6578 51 6588
spec 6567 1 6589
spec 99 5 772
mp 6557 6590 6591
mp 222 6592 772
mp 6524 6553 6593
intro 6594
gen 6595
gen 6596
mp 229 6519 6597
intro 6598
= 171 17
imp 6600 86
all 6601
imp 6602 86
spec 183 5 772
= 598 17
imp 6605 86
all 6606
imp 6607 86
imp 110 1189
imp 6608 6609
spec 1202 1 1203
spec 6610 5 6611
imp 620 1189
imp 123 6613
spec 212 5 772
spec 6614 1 6615
mp 110 6616 772
mp 189 6617 772
mp 188 6612 6618
mp 206 6619 772
mp 6603 6604 6620
intro 6621
dne 6622
intro 6623
intro 6624
gen 6625
gen 6626
mp 217 6599 6627
intro 6628
mp 194 6310 772
= 577 114
imp 6631 86
all 6632
imp 6633 86
spec 6632 1 772
+ 576 5
= 6636 1
= 1 135
refl 137
law 6639
subst 6638 137 17 772 6640
subst 358 17 137 6641 899
= 6636 130
+ 51 2717
+ 114 195
+ 129 6
= 1 6646
= 6646 1
+ 114 218
+ 129 5825
= 6650 1
+ 51 115
+ 51 5278
= 6653 218
spec 2462 1 2463
refl 6652
law 6656
subst 6654 115 2717 6655 6657
+ 129 218
+ 51 130
= 6659 6660
+ 260 8
+ 5 1172
= 6662 6663
all 6664
spec 34 114 772
spec 6665 51 6666
spec 6661 1 6667
subst 6651 6652 6644 6658 6668
= 6646 130
refl 6645
law 6671
subst 6670 195 218 5883 6672
subst 6648 6649 6644 6669 6673
subst 6647 6645 6644 6674 6672
+ 51 114
+ 6676 1
+ 51 129
+ 6678 5
= 6679 1
+ 6678 1
= 6681 6660
+ 5825 1
+ 51 8
= 6683 6684
all 6685
spec 23 51 772
spec 6686 114 6687
spec 6682 1 6688
subst 6680 6652 6644 6658 6689
= 6636 13
= 576 1
spec 2462 51 2463
= 1 5804
= 5804 1
s 2850
+ 129 0
s 6697
= 6698 195
refl 6696
law 6700
subst 6699 2850 114 2852 6701
addS 114 0
law 6703
subst 6695 6696 320 6702 6704
refl 5791
law 6706
subst 6694 5791 320 6705 6707
subst 6692 5791 6676 6693 6708
refl 598
law 6710
subst 6691 320 6676 6709 6711
subst 6637 6677 6644 6690 6712
subst 6637 6644 6645 6675 6713
subst 6643 195 5 5988 6714
subst 6637 137 17 6642 6715
mp 6605 6635 6716
intro 6717
mp 6634 772 6718
intro 6719
gen 6720
mp 198 6630 6721
intro 6722
dne 6723
mp 6608 772 6724
intro 6725
= 114 115
= 1 2850
add0 17
law 6729
refl 5831
law 6731
subst 6728 5831 17 6730 6732
subst 6727 0 1 4063 6733
subst 3128 25 5 772 6734
mp 37 772 6735
intro 6736
dne 6737
mp 6608 772 6738
intro 6739
mp 194 6726 6740
intro 6741
dne 6742
mp 6608 772 6743
intro 6744
gen 6745
mp 109 772 6746
intro 6747
dne 6748
intro 6749
intro 6750
gen 6751
gen 6752
mp 213 6629 6753
intro 6754
imp 188 86
= 8 170
imp 6757 86
all 6758
imp 6759 86
imp 6756 6760
all 6761
imp 208 6762
all 6763
imp 104 86
imp 6765 300
all 6766
ind 208
mp 104 772 3995
intro 6769
dne 6770
intro 6771
gen 6772
mp 6767 6768 6773
= 25 320
imp 6775 86
all 6776
imp 6777 86
= 8 576
imp 6779 86
all 6780
imp 6781 86
spec 177 1 772
spec 176 17 6783
imp 6477 86
imp 6785 3406
spec 6786 1 772
imp 6477 3364
spec 177 17 772
spec 6788 1 6789
mp 123 6790 772
subst 1199 195 5 5988 6791
mp 6608 772 6792
intro 6793
mp 3958 6787 6794
mp 3962 6784 6795
subst 6782 195 5 5988 6796
mp 6778 772 6797
intro 6798
gen 6799
mp 198 6630 6800
intro 6801
dne 6802
mp 6760 772 6803
intro 6804
= 8 320
imp 6806 86
all 6807
imp 6808 86
spec 104 6 772
subst 6809 0 1 4063 6810
mp 6760 772 6811
intro 6812
mp 194 6805 6813
intro 6814
dne 6815
intro 6816
gen 6817
intro 6818
gen 6819
mp 6764 6774 6820
mp 209 6755 6821
intro 6822
= 195 0
imp 6824 86
= 6 195
imp 6826 86
all 6827
imp 6828 86
imp 6825 6829
imp 200 6830
all 6831
imp 4042 86
= 0 195
imp 6834 86
all 6835
imp 6836 86
imp 6833 6837
ind 200
mp 4042 772 1883
intro 6840
dne 6841
intro 6842
mp 6838 6839 6843
= 195 195
spec 6827 1 772
refl 195
law 6847
mp 6845 6846 6848
intro 6849
intro 6850
intro 6851
gen 6852
mp 6832 6844 6853
mp 201 6823 6854
intro 6855
mp 188 6612 772
spec 112 1 772
spec 111 5 6858
subst 383 5 1 772 5944
mp 808 6859 6860
mp 206 6857 6861
mp 6603 6604 6862
intro 6863
intro 6864
gen 6865
gen 6866
mp 192 6856 6867
intro 6868
nz 1
law 6870
+ 5 195
= 6872 4459
+ 1 6
= 6874 5871
= 6 0
imp 6875 6876
+ 1 170
= 6878 13
= 170 5
imp 6879 6880
all 6881
spec 46 195 772
spec 6882 0 6883
spec 6877 5 6884
+ 17 6
= 6886 1
+ 170 5
= 6888 1
= 1 5831
refl 4459
law 6891
subst 6890 4459 5 4461 6892
subst 6889 5 4459 6893 772
+ 51 13
= 1 6888
+ 51 17
+ 6897 5
= 6898 1
+ 51 18
= 6900 218
refl 6684
law 6902
subst 6901 8 13 5391 6903
+ 6897 1
+ 51 25
= 6905 6906
spec 6686 5 6687
spec 6907 1 6908
subst 6899 6684 6895 6904 6909
= 6888 13
refl 7
law 6912
subst 6911 6 5825 5843 6913
subst 6889 6683 6895 6910 6914
subst 6896 7 6895 6915 6913
+ 5 218
+ 17 5825
= 6918 1
+ 17 218
= 6920 6906
+ 114 8
+ 5 115
= 6922 6923
all 6924
spec 34 5 772
spec 6925 51 6926
spec 6921 1 6927
subst 6919 6684 6895 6904 6928
= 6886 25
refl 6872
law 6931
subst 6930 195 218 5883 6932
subst 6887 6917 6895 6929 6933
subst 6887 6895 7 6916 6934
subst 6887 7 4459 6894 6935
mp 6873 6885 6936
mp 6824 6871 6937
mp 86 772 6938
intro 6939
gen 6940
mp 181 772 6941
intro 6942
dne 6943
intro 6944
gen 6945
mp 184 6869 6946
intro 6947
spec 3395 1 772
+ 320 5
= 6950 195
= 1 137
refl 25
law 6953
subst 6952 25 5 772 6954
subst 383 5 25 6955 5944
= 6950 1
+ 51 42
s 25
s 137
= 1 6960
= 6960 1
+ 42 51
+ 2389 51
= 6964 1
+ 1 6897
= 6917 6684
spec 34 1 772
spec 33 51 6968
spec 6967 17 6969
+ 1 5763
+ 5 5791
= 6972 8
spec 2718 51 2719
refl 6971
law 6975
subst 6973 5763 6897 6974 6976
+ 2389 1
= 6978 6923
spec 23 1 772
spec 22 17 6980
spec 6979 51 6981
subst 6965 6971 6966 6977 6982
subst 6965 6966 6958 6970 6983
s 42
= 1 6964
+ 42 0
s 6987
+ 2389 0
s 6989
= 6990 195
add0 42
law 6992
refl 6988
law 6994
subst 6991 6987 42 6993 6995
addS 42 0
law 6997
subst 6965 6988 6985 6996 6998
refl 6963
law 7000
subst 6986 6963 6985 6999 7001
= 6960 195
refl 6959
law 7004
subst 7003 25 42 4945 7005
subst 6962 6985 6963 7002 7006
subst 6962 6963 6958 6984 7007
subst 6961 6959 6958 7008 7005
+ 6676 5
= 7010 1
+ 51 137
= 7012 218
refl 6906
law 7014
subst 7013 25 42 4945 7015
= 6677 6652
spec 6686 17 6687
spec 7017 1 7018
subst 7011 6906 6958 7016 7019
= 6950 13
= 320 1
= 1 5791
= 5791 1
= 6696 195
refl 5832
law 7026
subst 7025 5831 17 6730 7027
addS 17 0
law 7029
subst 7024 5832 170 7028 7030
refl 5763
law 7032
subst 7023 5763 170 7031 7033
subst 7022 5763 6897 6974 7034
refl 171
law 7036
subst 7021 170 6897 7035 7037
subst 6957 6905 6958 7020 7038
subst 6957 6958 6959 7009 7039
subst 6951 25 5 6956 7040
mp 172 6949 7041
intro 7042
mp 3397 772 7043
intro 7044
gen 7045
mp 109 772 7046
intro 7047
dne 7048
intro 7049
gen 7050
gen 7051
mp 178 6948 7052
intro 7053
spec 132 1 772
+ 115 5
= 7056 18
= 5425 115
= 5278 114
imp 7058 7059
+ 260 17
+ 7061 1
= 7062 8
= 7061 5
imp 7063 7064
all 7065
spec 40 115 772
spec 7066 17 7067
spec 7060 5 7068
+ 5278 17
= 7070 1
+ 1 2389
+ 135 5
= 1 7073
= 7073 1
+ 2391 5
= 7076 1
+ 5 2717
spec 6925 1 6926
spec 32 114 7079
+ 17 5278
= 7081 25
refl 6923
law 7083
subst 7082 115 2717 6655 7084
+ 2391 1
+ 17 130
= 7086 7087
= 161 6922
all 7089
spec 23 5 772
spec 7090 114 7091
spec 7088 1 7092
subst 7077 6923 7078 7085 7093
subst 7077 7078 7072 7080 7094
= 7073 13
refl 161
law 7097
subst 7096 137 2389 2464 7098
subst 7075 6978 7072 7095 7099
subst 7074 161 7072 7100 7098
+ 2717 5
+ 5 129
+ 7103 17
= 7104 1
+ 1 137
+ 5 135
= 7107 8
refl 7106
law 7109
subst 7108 137 2389 2464 7110
+ 7103 1
+ 5 130
= 7112 7113
spec 22 114 6980
spec 7114 5 7115
subst 7105 7106 7072 7111 7116
= 7070 42
refl 7056
law 7119
subst 7118 115 2717 6655 7120
subst 7071 7102 7072 7117 7121
subst 7071 7072 161 7101 7122
subst 7071 161 18 772 7123
mp 7057 7069 7124
mp 116 7055 7125
intro 7126
mp 134 772 7127
intro 7128
gen 7129
mp 164 772 7130
intro 7131
dne 7132
intro 7133
gen 7134
gen 7135
gen 7136
mp 169 7054 7137
intro 7138
+ 693 1
= 7140 148
imp 7141 86
all 7142
imp 7143 86
+ 1617 1
= 7145 693
imp 7146 86
all 7147
imp 7148 86
+ 4542 482
+ 693 7150
= 7151 148
spec 7147 7150 772
* 17 129
+ 7154 61
+ 1617 7155
= 7156 2970
+ 686 17
= 1 7158
refl 5435
law 7160
subst 7159 5435 129 772 7161
subst 1422 129 5435 7162 3526
* 7158 5
+ 7154 7164
+ 1617 7165
* 7158 1
= 7166 7167
= 1 5278
refl 115
law 7170
subst 7169 115 17 772 7171
subst 358 17 115 7172 899
= 7166 1
+ 4542 2224
+ 2181 7175
+ 61 7176
* 5435 115
* 7158 5278
= 1 7179
= 7179 1
+ 5 260
* 7182 2717
+ 17 686
* 7184 7103
= 7185 1
+ 61 4542
+ 2181 2224
+ 7187 7188
+ 4679 7154
+ 4674 2227
+ 7190 7191
= 7192 1
+ 4542 7188
+ 61 7194
+ 7154 7191
+ 4679 7196
+ 4679 1
= 7197 7198
+ 4674 1
+ 7154 7200
+ 7154 1
+ 4674 7202
= 7201 7203
+ 2224 8
+ 2224 1
+ 5 7206
= 7205 7207
all 7208
spec 34 4542 772
spec 7209 2181 7210
spec 7204 2224 7211
refl 7195
law 7213
subst 7199 7194 7176 7212 7214
+ 7190 1
+ 4679 7202
= 7216 7217
+ 4681 5
+ 7219 1
+ 4681 8
= 7220 7221
all 7222
spec 23 61 772
spec 7223 4542 7224
spec 7218 7188 7225
subst 7193 7195 7177 7215 7226
* 5 2717
* 260 2717
+ 7228 7229
* 17 7103
* 686 7103
+ 7231 7232
= 7233 1
+ 7187 7229
+ 7190 7232
= 7236 7216
= 7232 1
+ 449 693
+ 718 1617
= 7240 1
+ 2181 693
+ 4674 1617
= 7243 7200
refl 7242
law 7245
subst 7244 693 2224 2305 7246
+ 1 1617
= 7240 7248
spec 2140 1 2141
refl 7239
law 7251
subst 7249 449 2181 7250 7252
subst 7241 7242 7188 7247 7253
* 686 8
+ 718 1011
= 7255 7256
spec 5715 1 5716
spec 7257 114 7258
subst 7238 7239 7188 7254 7259
refl 7235
law 7261
subst 7237 7229 7188 7260 7262
+ 1 7232
= 7233 7264
= 7231 1
+ 56 4542
+ 66 7154
+ 1 7154
= 7268 7269
= 67 1931
spec 63 5 772
spec 7271 1 7272
refl 7267
law 7274
subst 7270 56 61 7273 7275
* 114 8
+ 150 364
= 7277 7278
all 7279
spec 71 5 772
spec 7280 1 7281
spec 69 114 7282
subst 7266 7267 7187 7276 7283
refl 7230
law 7285
subst 7265 7228 7187 7284 7286
subst 7234 7235 7189 7263 7287
* 7184 1
+ 67 1011
= 7289 7290
* 137 1
+ 364 56
= 7292 7293
all 7294
spec 77 5 772
spec 7295 260 7296
spec 7291 2717 7297
subst 7186 7230 7189 7288 7298
subst 7186 7189 7177 7227 7299
* 7182 115
* 7184 5278
= 7302 7289
refl 7301
law 7304
subst 7303 115 2717 6655 7305
* 1 5278
= 7179 7307
spec 5012 5 5013
refl 7178
law 7310
subst 7308 5435 7182 7309 7311
subst 7181 7301 7183 7306 7312
subst 7181 7183 7177 7300 7313
subst 7180 7178 7177 7314 7311
+ 2181 4542
+ 61 7316
+ 2224 7317
+ 4674 7154
+ 4679 7319
+ 2227 7320
= 7321 1
+ 2224 7316
+ 61 7323
+ 2227 7319
+ 4679 7325
= 7326 7198
= 7325 1
+ 2224 4542
+ 2181 7329
+ 2227 7154
+ 4674 7331
= 7332 7200
+ 2227 1
+ 1 2227
= 7334 7335
spec 15 2224 772
spec 7336 4542 7337
refl 7330
law 7339
subst 7333 7329 7175 7338 7340
+ 2227 7200
+ 4674 7334
= 7342 7343
* 260 680
+ 7345 8
+ 7345 1
+ 5 7347
= 7346 7348
all 7349
spec 34 2224 772
spec 7350 2181 7351
spec 7344 4542 7352
subst 7328 7330 7176 7341 7353
refl 7324
law 7355
subst 7327 7323 7176 7354 7356
+ 2227 7198
+ 4679 7334
= 7358 7359
spec 7350 61 7351
spec 7360 7316 7361
subst 7322 7324 7177 7357 7362
* 5435 1
+ 4542 7364
+ 2224 7365
+ 2227 7165
= 7367 7334
= 7165 1
+ 61 2181
+ 4542 7370
+ 4679 4674
+ 7154 7372
= 7373 1
+ 4542 2181
+ 61 7375
+ 7154 4674
+ 4679 7377
= 7378 7198
= 7202 7269
spec 15 4542 772
spec 7380 2181 7381
refl 7376
law 7383
subst 7379 7375 7316 7382 7384
+ 7154 7198
= 7386 7217
spec 7209 61 7210
spec 7387 2181 7388
subst 7374 7376 7317 7385 7389
= 7165 7202
= 7164 1
* 7182 1
* 7184 5
= 7394 1
+ 56 449
+ 66 718
= 7397 1
+ 61 449
+ 4679 718
= 7400 7198
refl 7399
law 7402
subst 7401 449 2181 7250 7403
= 7397 5684
refl 7396
law 7406
subst 7405 56 61 7273 7407
subst 7398 7399 7370 7404 7408
spec 7291 1 7297
subst 7395 7396 7370 7409 7410
= 7164 61
refl 7364
law 7413
subst 7412 5435 7182 7309 7414
subst 7392 7393 7370 7411 7415
refl 7365
law 7417
subst 7391 7364 7370 7416 7418
subst 7369 7371 7317 7390 7419
refl 7366
law 7421
subst 7368 7365 7317 7420 7422
+ 1 7165
= 7166 7424
+ 693 7365
refl 7426
law 7427
subst 7425 693 2224 2305 7428
subst 7174 7366 7318 7423 7429
subst 7174 7318 7177 7363 7430
subst 7174 7177 7178 7315 7431
subst 7168 115 17 7173 7432
subst 7157 5435 129 7163 7433
mp 7152 7153 7434
intro 7435
mp 7149 772 7436
intro 7437
gen 7438
mp 118 772 7439
intro 7440
dne 7441
mp 7144 772 7442
intro 7443
gen 7444
mp 133 772 7445
intro 7446
dne 7447
intro 7448
intro 7449
gen 7450
gen 7451
gen 7452
gen 7453
mp 160 7139 7454
intro 7455
+ 260 114
+ 7457 1
= 7458 135
imp 7459 86
all 7460
imp 7461 86
+ 686 129
+ 7463 1
= 7464 7457
imp 7465 86
all 7466
imp 7467 86
+ 7457 8
= 7469 135
spec 7466 8 772
+ 7463 18
= 7472 2717
+ 7158 1
= 7472 7474
= 7472 1
+ 114 260
+ 5 7477
+ 1 7478
+ 5435 115
+ 7158 5278
= 1 7481
= 7481 1
+ 7182 2717
+ 7184 7103
= 7485 1
+ 1 7477
+ 5 7487
spec 32 7477 7079
+ 260 2717
+ 5 7490
+ 686 7103
+ 17 7492
= 7493 25
= 7492 1
+ 1 7457
+ 5 7463
= 7497 8
spec 5012 114 5013
refl 7496
law 7500
subst 7498 7457 7477 7499 7501
+ 680 8
+ 5 2348
= 7503 7504
all 7505
spec 34 260 772
spec 7506 1 7507
spec 4907 114 7508
subst 7495 7496 7487 7502 7509
refl 7491
law 7511
subst 7494 7490 7487 7510 7512
+ 7184 1
+ 17 1181
= 7514 7515
spec 7090 260 7091
spec 7516 2717 7517
subst 7486 7491 7488 7513 7518
subst 7486 7488 7479 7489 7519
+ 7182 115
+ 7184 5278
= 7522 7514
refl 7521
law 7524
subst 7523 115 2717 6655 7525
+ 1 5278
= 7481 7527
refl 7480
law 7529
subst 7528 5435 7182 7309 7530
subst 7483 7521 7484 7526 7531
subst 7483 7484 7479 7520 7532
subst 7482 7480 7479 7533 7530
+ 7477 13
+ 129 686
+ 7536 5357
= 7537 1
+ 1 7182
+ 114 7539
+ 5 7184
+ 129 7541
= 7542 1
+ 114 7182
+ 1 7544
+ 129 7184
+ 5 7546
= 7547 8
+ 129 25
= 7549 7087
spec 6665 5 6666
spec 7550 260 7551
refl 7545
law 7553
subst 7548 7544 7478 7552 7554
+ 129 8
= 7556 7113
spec 6665 1 6666
spec 7557 7182 7558
subst 7543 7545 7479 7555 7559
+ 260 13
+ 114 7561
+ 686 5357
+ 129 7563
= 7564 130
= 7563 1
+ 1 5435
+ 5 7158
= 7568 8
refl 7567
law 7570
subst 7569 5435 7182 7309 7571
spec 4907 5 7508
subst 7566 7567 7539 7572 7573
refl 7562
law 7575
subst 7565 7561 7539 7574 7576
+ 7536 1
+ 129 1181
= 7578 7579
= 5436 6662
all 7581
spec 23 114 772
spec 7582 260 7583
spec 7580 13 7584
subst 7538 7562 7540 7577 7585
subst 7538 7540 7479 7560 7586
+ 7477 8
+ 7536 18
= 7589 7578
refl 7588
law 7591
subst 7590 8 13 5391 7592
+ 1 18
= 7472 7594
refl 7469
law 7596
subst 7595 7457 7477 7499 7597
subst 7476 7588 7535 7593 7598
subst 7476 7535 7479 7587 7599
subst 7476 7479 7480 7534 7600
subst 7475 115 17 7173 7601
subst 7473 5435 129 7163 7602
mp 7470 7471 7603
intro 7604
mp 7468 772 7605
intro 7606
gen 7607
mp 118 772 7608
intro 7609
dne 7610
mp 7462 772 7611
intro 7612
gen 7613
mp 133 772 7614
intro 7615
dne 7616
intro 7617
intro 7618
gen 7619
gen 7620
gen 7621
gen 7622
mp 147 7456 7623
intro 7624
= 7556 17
spec 3382 8 772
+ 260 18
= 7628 1
= 7628 13
= 1 7061
refl 5278
law 7632
subst 7631 5278 114 772 7633
refl 114
law 7635
subst 1391 114 5278 7634 7636
+ 1 7103
+ 7061 5
= 1 7639
= 7639 1
+ 17 260
+ 7642 5
= 7643 1
+ 5 2461
spec 32 129 7079
+ 17 5435
= 7647 25
spec 4666 1 4667
refl 7113
law 7650
subst 7648 130 2461 7649 7651
+ 7642 1
+ 17 1172
= 7653 7654
spec 7090 129 7091
spec 7655 1 7656
subst 7644 7113 7645 7652 7657
subst 7644 7645 7638 7646 7658
= 7639 13
spec 4666 5 4667
refl 5425
law 7662
subst 7660 5278 7103 7661 7663
subst 7641 7112 7638 7659 7664
subst 7640 5425 7638 7665 7663
+ 129 13
+ 260 5357
= 7668 1
+ 5 7061
= 7670 8
refl 7527
law 7672
subst 7671 5278 7103 7661 7673
spec 4908 1 4909
spec 6664 5 7675
subst 7669 7527 7638 7674 7676
= 7628 1172
refl 7556
law 7679
subst 7678 8 13 5391 7680
subst 7629 7667 7638 7677 7681
subst 7629 7638 5425 7666 7682
subst 7630 5278 114 7637 7683
subst 7629 115 17 7173 7684
mp 7626 7627 7685
intro 7686
mp 3384 772 7687
intro 7688
gen 7689
mp 118 772 7690
intro 7691
dne 7692
mp 5777 772 7693
intro 7694
gen 7695
mp 118 772 7696
intro 7697
dne 7698
intro 7699
intro 7700
gen 7701
gen 7702
gen 7703
mp 128 7625 7704
intro 7705
= 4459 1
spec 108 0 772
= 5831 1
subst 7709 5 1 772 4461
mp 7707 7708 7710
intro 7711
intro 7712
gen 7713
gen 7714
mp 113 7706 7715
intro 7716
spec 102 1 772
mp 3 7718 3070
intro 7719
gen 7720
mp 105 7717 7721
intro 7722
= 5871 1
spec 97 0 772
mp 7724 7725 5875
intro 7726
gen 7727
mp 100 7723 7728
intro 7729
* 1 0
= 7731 0
spec 92 0 772
mul0 1
law 7734
mp 7732 7733 7735
intro 7736
gen 7737
mp 95 7730 7738
intro 7739
spec 87 51 772
spec 53 1 772
mp 53 7741 7742
intro 7743
gen 7744
mp 90 7740 7745
intro 7746
* 66 195
* 5 195
* 17 7749
= 7748 7750
imp 81 7751
all 7752
* 56 0
* 5 7731
= 7754 7755
ind 81
* 66 0
= 7758 1
= 797 67
= 1 800
refl 7731
law 7762
subst 7761 7731 0 7735 7763
refl 800
law 7765
subst 7760 0 7731 7764 7766
= 1 797
subst 7768 800 0 923 7766
subst 1874 800 7755 7767 7769
mul0 56
law 7771
subst 7759 0 7755 7770 7772
mp 7756 7757 7773
* 545 6
= 7775 1
+ 79 66
* 545 5
+ 7778 545
= 7779 1
+ 80 66
* 114 66
+ 7782 545
= 7783 1
+ 56 5
* 17 7785
+ 66 17
* 114 7787
= 7788 364
* 17 6
= 1 7790
mulS 5 1
law 7792
refl 7749
law 7794
subst 7791 7749 7785 7793 7795
refl 7786
law 7797
subst 7789 7785 7749 7796 7798
= 1 7788
* 114 343
+ 7782 364
= 7801 7802
* 129 8
+ 480 482
= 7804 7805
all 7806
spec 71 17 772
spec 7807 56 7808
spec 7803 5 7809
subst 7800 7786 7781 7810 7798
subst 7784 7786 7750 7799 7811
+ 1 545
= 7779 7813
refl 7777
law 7815
subst 7814 79 80 772 7816
subst 7780 7781 7750 7812 7817
mulS 66 1
law 7819
subst 7776 7777 7750 7818 7820
intro 7821
gen 7822
mp 7753 7774 7823
gen 7824
gen 7825
mp 84 7747 7826
intro 7827
* 5401 5
= 7829 1
* 1 18
* 5 5401
= 7832 1
+ 1931 61
+ 4542 4679
= 7835 1
+ 67 61
+ 150 4679
= 7838 2801
spec 63 1 772
spec 62 5 7840
refl 7837
law 7842
subst 7839 61 56 7841 7843
+ 1 4679
= 7835 7845
spec 62 17 7840
refl 7834
law 7848
subst 7846 1931 67 7847 7849
subst 7836 7837 74 7844 7850
* 5 115
+ 4542 56
= 7852 7853
spec 71 1 772
spec 70 17 7855
spec 7854 5 7856
subst 7833 7834 74 7851 7857
* 5401 1
* 1 5401
= 7859 7860
spec 63 18 772
spec 7861 1 7862
subst 7830 7831 74 7858 7863
gen 7864
gen 7865
gen 7866
mp 78 7828 7867
intro 7868
* 17 6872
* 17 195
+ 66 7871
= 7870 7872
imp 69 7873
all 7874
* 5 5871
+ 56 800
= 7876 7877
ind 69
* 17 4459
= 7880 1
= 66 1
+ 56 0
+ 66 0
= 7884 343
refl 7883
law 7886
subst 7885 0 800 7769 7887
= 1 7884
add0 56
law 7890
subst 7889 7883 56 7891 7887
subst 7882 7883 7877 7888 7892
= 7880 67
refl 7876
law 7895
subst 7894 5871 1 5875 7896
subst 7881 56 7877 7893 7897
mp 7878 7879 7898
* 114 6886
= 7900 1
* 17 9
s 18
* 114 7903
= 7904 1
+ 65 17
* 114 18
+ 7907 114
= 7908 1
+ 68 17
+ 545 150
+ 7911 114
= 7912 1
+ 67 17
+ 66 7914
+ 150 114
+ 545 7916
= 7917 546
* 114 6
= 1 7919
mulS 17 1
law 7921
refl 7871
law 7923
subst 7920 7871 7914 7922 7924
refl 7915
law 7926
subst 7918 7914 7871 7925 7927
+ 7911 1
+ 545 2801
= 7929 7930
+ 3132 1
+ 603 8
= 7932 7933
all 7934
spec 23 66 772
spec 7935 67 7936
spec 7931 17 7937
subst 7913 7915 7872 7928 7938
= 7908 2717
refl 7906
law 7941
subst 7940 65 68 772 7942
subst 7909 7910 7872 7939 7943
mulS 17 8
law 7945
subst 7905 7906 7872 7944 7946
= 7900 364
addS 5 1
law 7949
refl 7870
law 7951
subst 7948 6872 9 7950 7952
subst 7901 7902 7872 7947 7953
intro 7954
gen 7955
mp 7875 7899 7956
gen 7957
gen 7958
mp 72 7869 7959
intro 7960
* 195 5
= 7749 7962
imp 62 7963
all 7964
= 7731 48
ind 62
= 800 1
subst 6443 48 0 6442 6445
subst 7968 0 48 7969 7735
mp 7966 7967 7970
= 7790 1
= 7787 1
+ 61 5
* 6 17
= 1 7975
spec 59 1 772
spec 58 5 7977
refl 7962
law 7979
subst 7976 7962 7974 7978 7980
= 7787 42
refl 7785
law 7983
subst 7982 56 61 772 7984
subst 7973 7974 7962 7981 7985
subst 7972 7785 7962 7986 7793
intro 7987
gen 7988
mp 7965 7971 7989
gen 7990
mp 64 7961 7991
intro 7992
* 6 195
+ 7749 195
= 7994 7995
imp 58 7996
all 7997
+ 7731 0
= 6126 7999
ind 58
= 6130 1
+ 800 0
= 1 8003
add0 7731
law 8005
refl 7999
law 8007
subst 8004 7999 7731 8006 8008
subst 1874 7731 7999 8009 7764
subst 8002 0 7999 8010 6134
mp 8000 8001 8011
* 170 6
= 8013 1
+ 3414 170
= 8015 1
+ 57 6
+ 66 5
+ 8018 170
= 8019 1
+ 57 5
s 8021
+ 8018 17
s 8023
= 8024 1
+ 7785 1
s 8026
+ 7787 5
s 8028
= 8029 1
+ 7785 195
+ 7787 6
= 8032 6874
refl 8031
law 8034
subst 8033 7785 7749 7796 8035
= 1 8032
addS 7785 1
law 8038
subst 8037 8031 8027 8039 8035
subst 8030 8031 7995 8036 8040
= 8024 195
+ 8018 1
+ 343 5
= 8043 8044
+ 3061 1
+ 546 5
= 8046 8047
all 8048
spec 29 56 772
spec 8049 1 8050
spec 8045 5 8051
refl 8022
law 8053
subst 8042 8021 8026 8052 8054
subst 8025 8027 7995 8041 8055
addS 57 5
law 8057
subst 8020 8022 7995 8056 8058
= 8015 6878
subst 8060 55 57 772 6261
subst 8016 8017 7995 8059 8061
mulS 6 1
law 8063
subst 8014 6259 7995 8062 8064
intro 8065
gen 8066
mp 7998 8012 8067
gen 8068
mp 60 7993 8069
intro 8070
= 798 1
+ 7731 1
+ 800 5
= 8074 1
= 8074 13
refl 8073
law 8077
subst 8076 7731 0 7735 8078
subst 8075 2 1 3070 8079
mulS 1 0
law 8081
subst 8072 8073 1 8080 8082
gen 8083
mp 54 8071 8084
intro 8085
* 0 195
= 8087 0
imp 49 8088
all 8089
* 0 0
= 8091 0
ind 49
mul0 0
law 8094
mp 8092 8093 8095
* 0 6
= 8097 1
+ 48 0
+ 3073 0
= 8100 1
add0 48
law 8102
subst 8101 48 0 772 8103
mulS 0 1
law 8105
subst 8098 8099 0 8104 8106
intro 8107
gen 8108
mp 8090 8096 8109
mp 50 8086 8110
intro 8111
= 115 25
= 114 17
imp 8113 8114
= 130 8
imp 8116 3147
all 8117
spec 40 17 772
spec 8118 5 8119
spec 8115 1 8120
= 137 1
= 2389 1
spec 14 5 5865
subst 8123 13 8 8124 772
subst 8122 42 8 8125 4945
mp 36 8121 8126
intro 8127
gen 8128
gen 8129
gen 8130
mp 47 8112 8131
intro 8132
+ 17 195
= 8134 6872
imp 8135 37
imp 38 8136
all 8137
= 4459 5871
imp 8139 106
ind 38
subst 7709 5871 1 5875 772
subst 619 4459 1 8142 6893
intro 8143
mp 8140 8141 8144
= 6959 9
inj 25 8
law 8147
+ 114 6
= 8149 1
subst 8150 6872 9 7950 772
= 1 8149
addS 17 1
law 8153
refl 8134
law 8155
subst 8152 8134 6959 8154 8156
subst 6962 8134 9 8151 8157
mp 8146 8148 8158
mp 36 772 8159
intro 8160
intro 8161
gen 8162
mp 8138 8145 8163
gen 8164
gen 8165
mp 41 8133 8166
intro 8167
+ 114 18
= 8169 1
+ 5401 5
= 8171 1
+ 5357 1
+ 5490 1
+ 17 115
= 8174 8175
spec 7090 17 7091
spec 8176 1 8177
= 8171 13
spec 2718 5 2719
refl 19
law 8181
subst 8179 18 5357 8180 8182
subst 8172 8173 31 8178 8183
= 1 8171
+ 5401 1
+ 114 25
= 8186 8187
= 5425 7556
all 8189
spec 23 17 772
spec 8190 5 8191
spec 8188 1 8192
subst 8185 19 20 8193 8182
subst 8170 19 31 8184 8194
gen 8195
gen 8196
gen 8197
mp 35 8168 8198
intro 8199
+ 17 13
+ 137 17
= 1 8202
spec 8190 1 8191
spec 7089 5 8204
refl 26
law 8206
subst 8203 26 8201 8205 8207
= 8169 115
refl 20
law 8210
subst 8209 8 13 5391 8211
subst 8170 8201 26 8208 8212
subst 8172 20 26 8213 8193
gen 8214
gen 8215
gen 8216
mp 30 8200 8217
intro 8218
+ 18 195
+ 17 6872
= 8220 8221
imp 21 8222
all 8223
+ 8 0
+ 5 5871
= 8225 8226
ind 21
+ 18 0
= 8229 1
= 18 25
= 1 4459
refl 5871
law 8233
subst 8232 5871 1 5875 8234
refl 8
law 8236
subst 8231 1 5871 8235 8237
add0 8
law 8239
subst 8230 8 8226 8238 8240
mp 8227 8228 8241
+ 5401 6
= 8243 1
s 19
s 8171
= 8246 1
s 20
s 8169
= 8249 1
+ 17 9
+ 114 7903
= 8252 115
= 1 6886
subst 8254 6872 9 7950 6932
refl 8251
law 8256
subst 8253 9 6872 8255 8257
= 1 8252
addS 17 8
law 8260
subst 8259 8251 8248 8261 8257
subst 8250 8251 8221 8258 8262
= 8246 195
refl 8245
law 8265
subst 8264 19 20 772 8266
subst 8247 8248 8221 8263 8267
addS 18 1
law 8269
subst 8244 8245 8221 8268 8270
intro 8271
gen 8272
mp 8224 8242 8273
gen 8274
gen 8275
mp 24 8219 8276
intro 8277
+ 195 5
= 6872 8279
imp 14 8280
all 8281
= 5871 2
ind 14
= 1 912
refl 2
law 8286
subst 8285 2 1 3070 8287
subst 7707 1 2 8288 5875
mp 8283 8284 8289
= 7903 1
s 13
+ 6 17
= 1 8293
spec 11 1 772
spec 10 5 8295
refl 8279
law 8297
subst 8294 8279 8292 8296 8298
= 7903 195
refl 9
law 8301
subst 8300 8 13 772 8302
subst 8291 8292 8279 8299 8303
subst 6887 9 8279 8304 7950
intro 8305
gen 8306
mp 8282 8290 8307
gen 8308
mp 16 8278 8309
intro 8310
+ 6 195
s 6872
= 8312 8313
imp 10 8314
all 8315
+ 195 0
= 8317 5872
ind 10
+ 6 0
= 8320 1
subst 6826 1 5871 8235 6848
add0 195
law 8323
subst 8321 195 5872 8322 8324
mp 8318 8319 8325
+ 170 6
= 8327 1
s 7
s 6888
= 8330 1
s 9
s 7903
= 8333 195
refl 8332
law 8335
subst 8334 9 6872 8255 8336
= 8330 195
refl 8329
law 8339
subst 8338 7 9 772 8340
subst 8331 8332 8313 8337 8341
addS 6 1
law 8343
subst 8328 8329 8313 8342 8344
intro 8345
gen 8346
mp 8316 8326 8347
gen 8348
mp 12 8311 8349
intro 8350
+ 0 195
= 8352 195
imp 3 8353
all 8354
= 916 0
ind 3
mp 8356 8357 918
+ 0 6
= 8359 1
s 2
s 912
= 8362 195
refl 8361
law 8364
subst 8363 2 1 772 8365
addS 0 1
law 8367
subst 8360 8361 195 8366 8368
intro 8369
gen 8370
mp 8355 8358 8371
mp 4 8351 8372"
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
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n1 * n4) + (n2 * n5)) = (((n1 * n6) + (n2 * n7)) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → (((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 * n4) + (n2 * n5)) = (((n1 * n6) + (n2 * n7)) + n3)))))))))))) :=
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
