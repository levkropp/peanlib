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
z
s 28
+ 29 1
= 30 9
imp 31 5
all 32
imp 33 5
v n5
* 35 9
* 14 0
+ 36 37
* 14 1
+ 3 39
= 38 40
imp 41 5
all 42
imp 43 5
imp 44 5
all 45
imp 46 5
imp 47 5
all 48
imp 49 5
imp 34 50
imp 27 51
all 52
all 53
all 54"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 48 5
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
= 59 17
imp 247 89
all 248
imp 249 89
imp 250 109
imp 236 251
all 252
all 253
= 70 132
imp 255 89
all 256
imp 257 89
= 70 117
imp 259 89
all 260
imp 261 89
v n5
= 59 263
imp 264 89
all 265
imp 266 89
= 59 132
imp 268 89
all 269
imp 270 89
= 59 117
imp 272 89
all 273
imp 274 89
imp 271 275
imp 267 276
all 277
imp 278 89
imp 262 279
imp 280 89
imp 281 89
imp 258 282
imp 283 89
imp 271 250
imp 267 285
all 286
imp 287 89
imp 275 288
imp 289 89
imp 290 89
imp 271 291
imp 292 89
imp 293 109
imp 284 294
all 295
all 296
all 297
all 298
= 8 0
imp 300 89
all 301
imp 302 89
imp 303 196
all 304
imp 250 250
imp 97 306
all 307
imp 308 89
imp 92 309
imp 310 89
imp 311 89
imp 97 312
imp 313 89
all 314
imp 225 202
all 316
= 221 6
imp 318 89
all 319
imp 320 89
all 321
s 117
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 17
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
imp 336 89
all 337
imp 338 89
all 339
all 340
= 7 117
imp 342 89
all 343
imp 344 89
+ 69 1
= 346 117
imp 347 89
imp 345 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 225 356
all 357
all 358
= 17 0
= 1 117
imp 360 361
= 221 117
imp 363 89
all 364
imp 365 89
* 117 1
+ 367 5
= 368 132
imp 369 89
all 370
imp 371 89
imp 372 89
imp 345 373
imp 374 89
imp 366 375
imp 376 89
imp 362 377
imp 378 89
imp 350 379
all 380
all 381
all 382
all 383
= 5 0
= 1 17
imp 385 386
= 221 17
imp 388 89
all 389
imp 390 89
= 7 17
imp 392 89
all 393
imp 394 89
+ 70 5
= 396 117
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 391 403
imp 404 89
imp 387 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
imp 178 113
all 413
all 414
= 367 17
imp 416 89
all 417
imp 418 89
= 367 18
imp 420 89
all 421
imp 422 89
= 367 5
imp 424 89
all 425
imp 426 89
imp 423 427
imp 419 428
all 429
all 430
all 431
imp 423 419
imp 427 433
all 434
all 435
all 436
+ 17 153
+ 0 367
= 438 439
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 236
all 447
all 448
* 263 5
+ 132 450
* 263 1
+ 117 452
= 451 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
+ 117 450
+ 17 452
= 461 462
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
= 451 462
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 469 476
imp 460 477
all 478
all 479
all 480
all 481
* 132 5
+ 117 483
* 132 1
+ 17 485
= 484 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
+ 17 483
+ 117 485
= 494 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 493 502
all 503
all 504
all 505
= 485 117
imp 507 89
all 508
imp 509 89
imp 493 469
imp 510 511
all 512
all 513
all 514
all 515
imp 236 446
all 517
all 518
imp 267 250
imp 271 520
all 521
imp 522 89
imp 271 523
imp 524 89
imp 525 89
imp 275 526
imp 527 89
imp 275 520
all 529
imp 530 89
imp 271 531
imp 532 89
imp 533 89
imp 250 534
imp 535 89
imp 528 536
imp 460 537
all 538
all 539
all 540
all 541
imp 360 385
= 7 132
imp 544 89
all 545
imp 546 89
* 117 17
+ 548 1
= 549 132
imp 550 89
imp 547 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 366 556
imp 557 89
imp 543 558
imp 559 89
imp 350 560
all 561
all 562
all 563
all 564
imp 385 196
imp 391 353
imp 567 89
imp 566 568
imp 569 89
imp 570 89
all 571
imp 572 89
all 573
all 574
imp 205 395
all 576
all 577
s 132
+ 579 1
s 263
= 580 581
imp 582 89
all 583
imp 584 89
* 579 5
+ 586 117
= 587 263
* 579 1
+ 589 17
= 590 263
imp 591 209
imp 588 592
imp 585 593
all 594
all 595
all 596
all 597
all 598
all 599
+ 323 1
= 601 263
imp 602 89
all 603
imp 604 89
* 132 117
+ 606 17
= 607 263
imp 608 89
imp 605 609
imp 610 89
= 7 263
imp 612 89
all 613
imp 614 89
+ 483 1
= 616 263
imp 617 89
imp 615 618
imp 619 89
= 117 5
= 17 1
imp 622 89
imp 621 623
imp 624 89
imp 620 625
imp 611 626
all 627
all 628
all 629
all 630
all 631
all 632
imp 379 350
imp 560 634
imp 366 635
all 636
all 637
all 638
all 639
imp 379 347
imp 560 641
all 642
all 643
all 644
all 645
+ 132 367
= 438 647
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 407 654
all 655
all 656
all 657
imp 275 250
imp 271 659
all 660
imp 661 89
imp 250 662
imp 663 89
imp 664 89
imp 275 665
imp 666 89
imp 275 285
all 668
imp 669 89
imp 275 670
imp 671 89
imp 672 89
imp 250 673
imp 674 89
imp 667 675
all 676
all 677
all 678
v n8
* 680 263
+ 681 132
v n7
= 682 683
* 680 17
+ 606 685
* 680 1
+ 483 687
v n6
+ 688 689
= 686 690
+ 17 450
* 680 692
* 683 117
+ 693 694
* 263 117
+ 1 696
* 680 697
* 683 5
+ 698 699
+ 700 689
= 695 701
imp 691 702
imp 684 703
all 704
all 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
= 118 132
imp 714 89
all 715
imp 716 89
* 689 117
* 263 17
+ 718 719
* 689 5
+ 721 452
+ 722 132
= 720 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 667 736
imp 717 737
all 738
all 739
all 740
all 741
all 737
all 743
all 744
* 689 17
+ 694 746
* 689 1
+ 699 748
+ 749 132
= 747 750
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 293 763
= 59 689
imp 765 89
all 766
imp 767 89
imp 768 659
all 769
imp 770 89
imp 250 771
imp 772 89
imp 773 89
imp 267 774
imp 775 89
* 680 117
+ 777 719
* 680 5
+ 779 452
+ 780 132
= 778 781
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 776 794
all 795
hyp
spec 744 17 797
spec 796 5 798
spec 764 1 799
mp 667 800 797
+ 746 450
+ 132 452
= 802 803
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
* 683 17
+ 814 721
+ 263 748
= 815 816
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
+ 685 699
* 683 1
+ 689 828
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
v n9
* 840 17
+ 841 779
+ 683 687
= 842 843
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
= 689 198
imp 854 89
all 855
= 221 689
imp 857 89
all 858
imp 859 89
spec 316 263 797
mp 860 861 797
v n10
* 863 17
* 840 5
+ 864 865
* 840 1
+ 680 867
= 866 868
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
* 17 132
+ 689 879
* 840 880
+ 881 779
= 882 843
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
* 1 17
+ 132 890
spec 876 891 797
* 5 117
+ 263 893
* 680 894
* 683 132
+ 895 896
= 897 829
imp 898 89
all 899
imp 900 89
spec 887 117 797
* 683 891
+ 903 718
+ 814 5
* 689 905
+ 263 906
= 904 907
spec 899 905 797
= 897 1
+ 896 718
* 828 17
+ 911 912
+ 681 896
* 779 117
+ 914 915
= 916 1
+ 815 263
+ 918 912
+ 777 890
+ 920 689
+ 921 915
+ 777 17
* 1 923
+ 689 924
= 922 925
= 1 683
refl 689
law 928
subst 927 689 198 797 929
* 6 17
+ 777 931
+ 932 689
+ 933 915
= 934 1
* 17 683
* 1 936
+ 936 263
+ 5 938
+ 937 939
+ 64 940
* 198 905
+ 263 942
* 6 923
+ 689 944
= 1 945
= 945 1
+ 5 936
+ 937 948
+ 64 949
+ 263 950
* 5 17
* 117 680
* 5 953
+ 17 953
+ 954 955
+ 952 956
+ 689 957
= 958 1
+ 263 949
+ 64 960
+ 689 956
+ 952 962
+ 952 1
= 963 964
= 962 1
+ 263 948
+ 937 967
+ 689 955
+ 954 969
+ 954 1
= 970 971
= 969 1
+ 263 936
+ 5 974
+ 689 953
+ 17 976
= 977 25
+ 689 1
+ 1 689
= 979 980
spec 15 263 797
spec 981 936 982
refl 975
law 984
subst 978 974 938 983 985
+ 689 25
+ 17 979
= 987 988
+ 683 8
+ 683 1
+ 5 991
= 990 992
all 993
spec 34 263 797
spec 994 5 995
spec 989 936 996
subst 973 975 939 986 997
refl 968
law 999
subst 972 967 939 998 1000
+ 689 971
+ 954 979
= 1002 1003
spec 994 937 995
spec 1004 948 1005
subst 966 968 940 1001 1006
refl 961
law 1008
subst 965 960 940 1007 1009
+ 689 964
+ 952 979
= 1011 1012
spec 994 64 995
spec 1013 949 1014
subst 959 961 941 1010 1015
= 945 979
= 944 1
* 221 948
+ 51 5
* 1020 955
= 1021 1
+ 64 937
+ 948 1023
+ 952 954
+ 955 1025
= 1026 1
+ 937 936
+ 64 1028
+ 5 1029
+ 954 953
+ 952 1031
+ 17 1032
= 1033 1
+ 5 1028
+ 64 1035
+ 17 1031
+ 952 1037
= 1038 964
+ 17 971
+ 954 25
= 1040 1041
+ 117 8
+ 5 118
= 1043 1044
all 1045
spec 34 5 797
spec 1046 937 1047
spec 1042 936 1048
refl 1036
law 1050
subst 1039 1035 949 1049 1051
+ 17 964
+ 952 25
= 1053 1054
spec 1046 64 1047
spec 1055 1028 1056
subst 1034 1036 950 1052 1057
+ 936 1023
+ 5 1059
+ 953 1025
+ 17 1061
= 1062 25
= 1061 1
+ 936 937
+ 64 1065
+ 953 954
+ 952 1067
= 1068 964
+ 953 1
+ 1 953
= 1070 1071
spec 15 936 797
spec 1072 937 1073
refl 1066
law 1075
subst 1069 1065 1028 1074 1076
+ 953 964
+ 952 1070
= 1078 1079
* 132 840
+ 1081 8
+ 1081 1
+ 5 1083
= 1082 1084
all 1085
spec 34 936 797
spec 1086 64 1087
spec 1080 937 1088
subst 1064 1066 1029 1077 1089
refl 1060
law 1091
subst 1063 1059 1029 1090 1092
+ 955 1
+ 17 1070
= 1094 1095
= 164 1043
all 1097
spec 23 5 797
spec 1098 936 1099
spec 1096 1023 1100
subst 1027 1060 1030 1093 1101
subst 1027 1030 950 1058 1102
* 51 948
* 1 948
+ 1104 1105
* 51 955
* 5 955
+ 1107 1108
= 1109 1
+ 948 1105
+ 955 1108
= 1112 1094
* 5 25
+ 952 59
= 1114 1115
spec 74 1 797
spec 73 5 1117
spec 1116 936 1118
refl 1111
law 1120
subst 1113 1105 1023 1119 1121
+ 1 1108
= 1109 1123
= 1107 1
* 51 5
* 51 936
+ 1126 1127
* 51 17
* 51 953
+ 1129 1130
= 1131 1
+ 5 1127
+ 17 1130
= 1134 25
spec 56 936 797
refl 1133
law 1137
subst 1135 1127 936 1136 1138
+ 1 1130
= 1131 1140
spec 56 5 797
refl 1128
law 1143
subst 1141 1126 5 1142 1144
subst 1132 1133 948 1139 1145
* 51 25
+ 1129 55
= 1147 1148
* 51 8
+ 1126 55
= 1150 1151
all 1152
spec 74 51 797
spec 1153 5 1154
spec 1149 936 1155
subst 1125 1128 948 1146 1156
refl 1106
law 1158
subst 1124 1104 948 1157 1159
subst 1110 1111 1024 1122 1160
* 1020 1
+ 55 59
= 1162 1163
all 1164
spec 80 51 797
spec 1165 1 1166
spec 1164 948 1167
subst 1022 1106 1024 1161 1168
subst 1022 1024 950 1103 1169
* 221 905
* 1020 923
= 1172 1162
= 923 1
+ 936 5
spec 1072 5 1073
= 923 42
* 1 680
= 687 1178
spec 66 683 797
spec 1179 17 1180
refl 905
law 1182
subst 1177 814 936 1181 1183
subst 1174 1175 948 1176 1184
refl 1171
law 1186
subst 1173 905 948 1185 1187
= 944 924
= 6 1
+ 1 51
spec 15 1 797
spec 14 51 1192
+ 5 51
= 1 1194
= 1194 1
+ 1 0
s 1197
+ 5 0
s 1199
= 1200 198
add0 1
law 1202
refl 1198
law 1204
subst 1201 1197 1 1203 1205
addS 1 0
law 1207
subst 1196 1198 198 1206 1208
refl 1191
law 1210
subst 1195 1191 198 1209 1211
subst 1190 1191 221 1193 1212
refl 942
law 1214
subst 1189 198 221 1213 1215
subst 1018 1171 1019 1188 1216
subst 1018 1019 950 1170 1217
refl 943
law 1219
subst 1017 942 950 1218 1220
subst 947 951 941 1016 1221
subst 946 943 941 1222 1220
+ 64 939
+ 1224 937
+ 953 689
+ 17 1226
+ 952 1227
+ 1228 954
= 1229 1
+ 939 937
+ 64 1231
+ 1227 954
+ 952 1233
= 1234 964
= 1233 1
+ 937 938
+ 5 1237
spec 1042 938 1048
+ 938 937
+ 5 1240
+ 1226 954
+ 17 1242
= 1243 25
= 1242 1
+ 937 263
+ 936 1246
+ 953 971
+ 954 1070
= 1248 1249
spec 1086 937 1087
spec 1250 263 1251
+ 263 937
+ 936 1253
+ 689 954
+ 953 1255
= 1256 1070
spec 981 937 982
refl 1254
law 1259
subst 1257 1253 1246 1258 1260
+ 1226 1
+ 953 979
= 1262 1263
+ 1081 5
+ 1265 1
= 1266 1082
all 1267
spec 23 936 797
spec 1268 263 1269
spec 1264 937 1270
subst 1245 1254 1247 1261 1271
subst 1245 1247 1237 1252 1272
refl 1241
law 1274
subst 1244 1240 1237 1273 1275
+ 1227 1
+ 17 1262
= 1277 1278
spec 1098 938 1099
spec 1279 937 1280
subst 1236 1241 1238 1276 1281
subst 1236 1238 940 1239 1282
refl 1232
law 1284
subst 1235 1231 940 1283 1285
+ 1228 1
+ 952 1277
= 1287 1288
* 17 117
+ 1290 5
+ 1291 1
+ 1290 8
= 1292 1293
all 1294
spec 23 64 797
spec 1295 939 1296
spec 1289 937 1297
subst 1230 1232 941 1286 1298
+ 1224 912
+ 1228 915
= 1301 1287
= 915 1
* 1 683
* 1304 17
* 5 680
* 1306 117
= 1307 1
* 1 814
* 5 777
= 1310 59
refl 1309
law 1312
subst 1311 814 936 1181 1313
* 1306 1
* 5 687
= 1315 1316
spec 86 1 797
spec 85 683 1318
spec 1317 17 1319
subst 1308 1309 937 1314 1320
* 1 117
= 915 1322
spec 1179 1 1180
refl 912
law 1325
subst 1323 828 1304 1324 1326
subst 1303 1305 937 1321 1327
refl 1300
law 1329
subst 1302 912 937 1328 1330
+ 1 915
= 934 1332
* 198 5
+ 814 1334
+ 1335 263
= 933 1
+ 64 948
+ 1338 263
+ 952 955
+ 1340 689
= 1341 1
+ 948 263
+ 64 1343
+ 955 689
+ 952 1345
= 1346 964
spec 1096 263 1100
refl 1344
law 1349
subst 1347 1343 939 1348 1350
+ 1340 1
+ 952 1094
= 1352 1353
spec 1295 948 1296
spec 1354 263 1355
subst 1342 1344 1224 1351 1356
= 933 980
= 932 1
+ 64 5
+ 936 1360
+ 952 17
+ 953 1362
= 1363 1
+ 64 1175
+ 953 17
+ 952 1366
= 1367 964
refl 1365
law 1369
subst 1368 1175 948 1176 1370
spec 1080 5 1088
subst 1364 1365 1338 1371 1372
+ 936 1334
+ 953 931
= 1375 1070
= 931 1
* 221 5
* 1020 17
= 1379 1
+ 5 64
= 25 42
spec 15 5 797
spec 1382 64 1383
+ 1126 64
+ 1129 952
+ 1 952
= 1386 1387
refl 1385
law 1389
subst 1388 1126 5 1142 1390
spec 1164 5 1167
subst 1380 1385 1381 1391 1392
subst 1380 1381 1360 1384 1393
= 931 890
refl 1334
law 1396
subst 1395 198 221 1213 1397
subst 1377 1378 1360 1394 1398
refl 1374
law 1400
subst 1376 1334 1360 1399 1401
+ 1 931
= 932 1403
refl 1335
law 1405
subst 1404 814 936 1181 1406
subst 1359 1374 1361 1402 1407
subst 1359 1361 1338 1373 1408
refl 1336
law 1410
subst 1358 1335 1338 1409 1411
subst 1337 1339 1224 1357 1412
+ 1336 912
refl 1414
law 1415
subst 1333 1336 1224 1413 1416
subst 935 1300 1225 1331 1417
subst 935 1225 941 1299 1418
subst 935 941 943 1223 1419
subst 926 198 689 930 1420
= 916 1332
refl 913
law 1423
subst 1422 911 918 797 1424
subst 917 919 907 1421 1425
* 117 689
* 132 683
+ 1427 1428
+ 937 1429
= 1 916
+ 1429 937
* 263 680
+ 1428 1433
+ 1434 954
= 1435 1
+ 937 1428
+ 1427 1437
+ 1428 971
+ 1428 1
+ 954 1440
= 1439 1441
+ 1433 8
+ 1433 1
+ 5 1444
= 1443 1445
all 1446
spec 34 1427 797
spec 1447 937 1448
spec 1442 1428 1449
+ 1428 937
+ 1427 1451
+ 1433 954
+ 1428 1453
= 1454 1440
+ 1 1433
= 1444 1456
spec 15 1428 797
spec 1457 937 1458
refl 1452
law 1460
subst 1455 1451 1437 1459 1461
+ 1434 1
+ 1428 1444
= 1463 1464
+ 1433 5
+ 1466 1
= 1467 1443
all 1468
spec 23 1427 797
spec 1469 1428 1470
spec 1465 937 1471
subst 1436 1452 1438 1462 1472
subst 1436 1438 1430 1450 1473
+ 1429 912
+ 1434 915
= 1476 1463
refl 1475
law 1478
subst 1477 912 937 1328 1479
= 914 1
+ 1428 1427
spec 1457 1427 1458
+ 1428 718
+ 1433 896
= 1485 1444
= 828 1304
spec 66 689 797
spec 1487 117 1488
refl 1484
law 1490
subst 1486 718 1427 1489 1491
+ 1 896
= 914 1493
spec 1179 132 1180
refl 911
law 1496
subst 1494 896 1428 1495 1497
subst 1481 1484 1482 1492 1498
subst 1481 1482 1429 1483 1499
subst 1422 911 1429 1500 1424
subst 917 1475 1432 1480 1501
subst 917 1432 1430 1474 1502
subst 1431 913 1430 1503 1424
+ 1437 1427
+ 954 1433
+ 1506 1428
= 1507 1
+ 937 1482
+ 1433 1428
+ 954 1510
= 1511 971
refl 1509
law 1513
subst 1512 1482 1429 1483 1514
+ 1506 1
+ 954 1444
= 1516 1517
* 17 1081
+ 1519 5
+ 1520 1
+ 1519 8
= 1521 1522
all 1523
spec 23 937 797
spec 1524 1428 1525
spec 1518 1427 1526
subst 1508 1509 1430 1515 1527
+ 1437 718
+ 1506 896
= 1530 1516
refl 1529
law 1532
subst 1531 718 1427 1489 1533
= 897 1493
= 895 1
+ 890 132
* 683 1537
+ 893 263
* 680 1539
= 1540 1
* 683 890
+ 1542 896
* 680 893
+ 1544 681
= 1545 1
+ 937 896
+ 954 681
= 1548 971
refl 1547
law 1550
subst 1549 896 1428 1495 1551
+ 1 681
= 1545 1553
= 1544 1
= 1 915
* 779 1
* 680 59
= 1557 1558
* 865 1
* 840 59
= 1560 1561
all 1562
spec 86 683 797
spec 1563 1 1564
spec 1559 17 1565
subst 1556 912 1542 1566 1326
subst 1555 912 1305 1327 1567
subst 1555 1305 1309 1320 1568
subst 1555 1309 937 1314 1569
refl 1543
law 1571
subst 1554 1542 937 1570 1572
subst 1546 1547 1437 1552 1573
+ 893 1
* 680 1575
+ 1544 687
= 1576 1577
* 840 8
+ 865 867
= 1579 1580
all 1581
spec 74 683 797
spec 1582 890 1583
spec 1578 132 1584
subst 1541 1543 1437 1574 1585
= 895 687
+ 263 1
+ 1 263
= 1588 1589
spec 15 132 797
spec 1590 890 1591
refl 903
law 1593
subst 1587 891 1537 1592 1594
subst 1536 1538 1437 1586 1595
refl 904
law 1597
subst 1535 903 1437 1596 1598
subst 910 1529 1505 1534 1599
subst 910 1505 1430 1528 1600
subst 910 1430 913 1504 1601
subst 910 913 907 1426 1602
mp 908 909 1603
intro 1604
mp 901 902 1605
intro 1606
mp 889 892 1607
intro 1608
mp 878 797 1609
intro 1610
gen 1611
mp 856 862 1612
intro 1613
dne 1614
mp 853 797 1615
intro 1616
gen 1617
mp 726 797 1618
intro 1619
dne 1620
mp 839 797 1621
intro 1622
gen 1623
mp 729 797 1624
intro 1625
dne 1626
mp 826 797 1627
intro 1628
gen 1629
mp 732 797 1630
intro 1631
dne 1632
mp 813 797 1633
intro 1634
gen 1635
mp 735 801 1636
intro 1637
dne 1638
intro 1639
intro 1640
gen 1641
gen 1642
gen 1643
intro 1644
= 118 117
imp 1646 89
all 1647
imp 1648 89
= 133 132
imp 1650 89
all 1651
imp 1652 89
imp 1653 764
= 1588 263
imp 1655 89
all 1656
imp 1657 89
imp 1658 795
all 1659
= 118 689
imp 1661 89
all 1662
imp 1663 89
imp 1664 737
all 1665
all 1666
spec 741 17 797
spec 1667 17 1668
spec 1660 5 1669
spec 1654 1 1670
spec 102 17 797
mp 1649 1671 1672
mp 667 1673 797
intro 1674
gen 1675
gen 1676
gen 1677
mp 745 1645 1678
intro 1679
= 118 579
imp 1681 89
all 1682
imp 1683 89
imp 1684 737
all 1685
all 1686
all 1687
imp 741 1688
all 1689
= 118 0
imp 1691 89
all 1692
imp 1693 89
imp 1694 737
all 1695
all 1696
all 1697
ind 741
* 263 0
+ 1700 151
+ 450 485
+ 1702 117
= 1701 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
spec 734 0 797
* 132 0
* 117 51
+ 1715 1716
+ 483 367
+ 1718 17
= 1717 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
spec 1711 51 797
* 117 0
* 17 51
+ 1728 1729
+ 1728 70
+ 1731 5
= 1730 1732
imp 1733 89
all 1734
imp 1735 89
spec 1724 0 797
* 17 0
* 5 51
+ 1738 1739
* 5 0
+ 1738 1741
+ 1742 1
= 1740 1743
spec 1734 0 797
+ 1728 1738
+ 1746 1
= 1730 1747
= 1 5
= 70 17
imp 1750 89
all 1751
imp 1752 89
imp 275 275
imp 271 1754
all 1755
imp 1756 89
imp 1753 1757
imp 1758 89
imp 1759 89
imp 262 1760
imp 1761 89
= 70 263
imp 1763 89
all 1764
imp 1765 89
imp 267 275
imp 768 1767
all 1768
imp 1769 89
imp 258 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 768 520
all 1776
imp 1777 89
imp 271 1778
imp 1779 89
imp 1780 89
imp 267 1781
imp 1782 89
imp 1783 109
imp 1775 1784
all 1785
= 70 689
imp 1787 89
all 1788
imp 1789 89
= 59 683
imp 1791 89
all 1792
imp 1793 89
imp 1794 276
all 1795
imp 1796 89
imp 262 1797
imp 1798 89
imp 1799 89
imp 1790 1800
imp 1801 89
imp 1794 285
all 1803
imp 1804 89
imp 275 1805
imp 1806 89
imp 1807 89
imp 768 1808
imp 1809 89
imp 1810 109
imp 1802 1811
all 1812
all 1813
spec 298 17 797
spec 1814 5 1815
spec 1786 1 1816
spec 295 5 1817
mp 667 1818 797
= 367 117
imp 1820 89
all 1821
imp 1822 89
imp 271 271
imp 250 1824
all 1825
imp 1826 89
imp 1823 1827
imp 1828 89
imp 1829 89
imp 427 1830
imp 1831 89
spec 304 17 797
mp 1694 1833 797
refl 17
law 1835
subst 361 17 0 1834 1836
spec 314 5 797
subst 1832 0 17 1837 1838
mp 1762 1819 1839
refl 1
law 1841
subst 1749 1 5 1840 1842
= 1730 1
+ 1742 5
+ 1746 17
= 1 1846
= 1846 1
+ 0 5
spec 3 5 797
= 1846 42
= 1746 1
+ 0 0
add0 0
law 1854
+ 0 1741
+ 0 1738
= 1857 2
mul0 5
law 1859
refl 1856
law 1861
subst 1858 1741 0 1860 1862
+ 1 1738
= 1746 1864
mul0 17
law 1866
refl 1742
law 1868
subst 1865 1738 0 1867 1869
subst 1852 1856 1853 1863 1870
subst 1852 1853 0 1855 1871
refl 1845
law 1873
subst 1851 1742 0 1872 1874
subst 1848 1849 5 1850 1875
subst 1847 1845 5 1876 1874
+ 0 1739
+ 0 1729
= 1879 2
spec 53 5 797
refl 1878
law 1882
subst 1880 1739 5 1881 1883
+ 1 1729
= 1730 1885
refl 1740
law 1887
subst 1886 1738 0 1867 1888
subst 1844 1878 1849 1884 1889
subst 1844 1849 5 1850 1890
subst 1844 5 1845 1877 1891
subst 1748 5 1 1843 1892
mp 1744 1745 1893
intro 1894
mp 1736 1737 1895
intro 1896
mp 1726 1727 1897
intro 1898
mp 1713 1714 1899
intro 1900
intro 1901
intro 1902
gen 1903
gen 1904
gen 1905
mp 1698 1699 1906
imp 360 89
= 117 0
imp 1909 386
= 221 132
imp 1911 89
all 1912
imp 1913 89
+ 485 5
= 1915 117
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 547 1920
imp 1921 89
imp 1914 1922
imp 1923 89
imp 1910 1924
imp 1925 89
imp 1926 89
all 1927
imp 385 361
= 396 132
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 395 1934
imp 1935 89
imp 391 1936
imp 1937 89
imp 1929 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
spec 411 5 797
spec 1943 17 1944
+ 749 263
= 747 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
+ 777 814
+ 779 828
+ 1961 689
= 1960 1962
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
= 174 263
imp 1976 89
all 1977
imp 1978 89
imp 1979 1917
imp 1980 89
+ 696 685
+ 450 687
+ 1983 689
= 1982 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
= 367 263
imp 1997 89
all 1998
imp 1999 89
imp 768 271
imp 275 2001
all 2002
imp 2003 89
imp 2000 2004
imp 2005 89
imp 2006 89
imp 419 2007
imp 2008 89
= 25 689
imp 2010 89
all 2011
imp 2012 89
= 118 683
imp 2014 89
all 2015
imp 2016 89
imp 1794 250
imp 271 2018
all 2019
imp 2020 89
imp 768 2021
imp 2022 89
imp 2023 89
imp 275 2024
imp 2025 89
+ 718 841
+ 721 867
+ 2028 132
= 2027 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2026 2042
imp 2017 2043
= 133 680
imp 2045 89
all 2046
imp 2047 89
imp 267 659
all 2049
imp 2050 89
imp 250 2051
imp 2052 89
imp 2053 89
imp 271 2054
imp 2055 89
+ 694 719
+ 699 452
+ 2058 132
= 2057 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2056 2072
imp 2048 2073
all 2074
= 118 840
imp 2076 89
all 2077
imp 2078 89
imp 2079 737
all 2080
all 2081
spec 2082 5 797
spec 2075 132 2083
spec 2044 17 2084
s 689
= 174 2086
imp 2087 89
all 2088
imp 2089 89
= 601 6
imp 2091 89
all 2092
imp 2093 89
imp 2094 126
spec 414 5 797
spec 2095 263 2096
= 1588 2086
imp 2098 89
all 2099
imp 2100 89
= 601 689
imp 2102 89
all 2103
imp 2104 89
= 979 5
imp 2106 89
all 2107
imp 2108 89
= 601 5
imp 2110 89
all 2111
imp 2112 89
imp 2109 2113
imp 2105 2114
= 580 17
imp 2116 89
all 2117
imp 2118 89
= 580 5
imp 2120 89
all 2121
imp 2122 89
imp 113 2123
imp 2119 2124
all 2125
spec 130 6 797
spec 2126 132 2127
spec 2115 581 2128
mp 1979 2129 797
mp 2101 2130 797
mp 2090 2097 2131
mp 2013 2085 2132
= 367 132
imp 2134 89
all 2135
imp 2136 89
imp 267 2001
all 2138
imp 2139 89
imp 2000 2140
imp 2141 89
imp 2142 89
imp 2137 2143
imp 2144 89
+ 263 721
+ 117 748
= 2146 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
+ 689 699
+ 132 828
= 2155 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 768 2018
all 2164
imp 2165 89
imp 768 2166
imp 2167 89
imp 2168 89
imp 267 2169
imp 2170 89
imp 2171 2026
imp 2163 2172
+ 683 779
+ 117 687
= 2174 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
= 59 680
imp 2183 89
all 2184
imp 2185 89
imp 2186 250
imp 1794 2187
all 2188
imp 2189 89
imp 1794 2190
imp 2191 89
imp 2192 89
imp 768 2193
imp 2194 89
imp 275 2187
all 2196
imp 2197 89
imp 1794 2198
imp 2199 89
imp 2200 89
imp 250 2201
imp 2202 89
imp 2195 2203
imp 2182 2204
all 2205
+ 132 865
+ 117 867
= 2207 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
= 59 840
imp 2216 89
all 2217
imp 2218 89
imp 2219 250
imp 271 2220
all 2221
imp 2222 89
imp 2186 2223
imp 2224 89
imp 2225 89
imp 275 2226
imp 2227 89
imp 275 2220
all 2229
imp 2230 89
imp 2186 2231
imp 2232 89
imp 2233 89
imp 250 2234
imp 2235 89
imp 2228 2236
imp 2215 2237
all 2238
all 2239
spec 541 132 797
spec 2240 117 2241
spec 2206 5 2242
spec 2173 17 2243
+ 117 721
= 2245 816
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
+ 132 699
+ 17 828
= 2253 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
+ 17 699
= 2262 2156
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2261 2269
+ 117 779
+ 17 687
= 2271 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
+ 17 779
= 2280 2175
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2279 2287
all 2288
spec 505 132 797
spec 2289 5 2290
spec 2270 117 2291
= 132 0
= 5 117
imp 2293 2294
= 221 263
imp 2296 89
all 2297
imp 2298 89
+ 452 17
= 2300 132
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 1979 2305
imp 2306 89
imp 2299 2307
imp 2308 89
imp 2295 2309
imp 2310 89
= 263 0
= 1 132
imp 2312 2313
= 7 689
imp 2315 89
all 2316
imp 2317 89
+ 748 5
= 2319 263
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 860 2326
imp 2327 89
imp 2314 2328
imp 2329 89
= 2262 829
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2330 2337
= 1 263
imp 385 2339
= 396 689
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 395 2345
imp 2346 89
imp 391 2347
imp 2348 89
imp 2340 2349
imp 2350 89
+ 683 367
= 438 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2351 2359
all 2360
spec 657 117 797
spec 2361 132 2362
spec 2338 5 2363
mp 2311 2364 797
mp 2252 2292 2365
mp 2154 2244 2366
imp 267 271
imp 768 2368
all 2369
imp 2370 89
imp 2137 2371
imp 2372 89
imp 2373 89
imp 2000 2374
imp 2375 89
imp 768 250
imp 1794 2377
all 2378
imp 2379 89
imp 267 2380
imp 2381 89
imp 2382 89
imp 768 2383
imp 2384 89
imp 2385 2171
imp 2186 659
all 2387
imp 2388 89
imp 250 2389
imp 2390 89
imp 2391 89
imp 1794 2392
imp 2393 89
imp 2394 2203
all 2395
spec 678 132 797
spec 2396 117 2397
spec 2386 17 2398
mp 2376 2399 797
mp 2145 2367 2400
mp 2009 2133 2401
* 840 117
+ 2403 685
+ 865 687
+ 2405 683
= 2404 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
* 863 117
+ 2420 841
* 863 5
+ 2422 867
+ 2423 680
= 2421 2424
imp 2425 89
all 2426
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
v n11
* 2438 117
+ 2439 864
* 2438 5
* 863 1
+ 2441 2442
+ 2443 840
= 2440 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
v n12
* 2458 117
* 2438 17
+ 2459 2460
* 2458 5
* 2438 1
+ 2462 2463
+ 2464 863
= 2461 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
+ 263 896
* 2438 2479
+ 2480 864
= 2481 2444
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
spec 2476 494 797
+ 132 718
* 863 2493
* 840 263
+ 2494 2495
= 2496 2424
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
spec 2489 117 797
+ 117 719
* 840 2505
* 680 132
+ 2506 2507
* 263 132
+ 5 2509
* 840 2510
+ 2511 687
+ 2512 683
= 2508 2513
imp 2514 89
all 2515
imp 2516 89
+ 1 606
spec 2501 2518 797
* 680 494
+ 2520 694
* 680 2518
+ 2522 699
+ 2523 689
= 2521 2524
spec 2515 5 797
+ 2507 263
= 2527 683
+ 2495 689
= 2529 680
* 689 132
+ 2531 2403
+ 746 867
+ 2533 683
= 2532 2534
+ 1 2509
* 840 2536
+ 2537 685
+ 2538 683
= 2508 2539
imp 2535 2540
imp 2530 2541
* 863 689
+ 2543 683
= 2544 840
* 683 263
* 863 132
+ 2546 2547
+ 699 2442
+ 2549 680
= 2548 2550
+ 132 721
* 863 2552
+ 2553 2495
* 689 263
+ 1 2555
* 863 2556
+ 2557 865
+ 2558 680
= 2554 2559
imp 2551 2560
imp 2545 2561
all 2562
* 2438 683
+ 2564 680
= 2565 863
* 680 689
+ 2567 2460
+ 779 2463
+ 2569 840
= 2568 2570
* 2438 2262
+ 2572 2543
* 683 689
+ 1 2574
* 2438 2575
+ 2576 2422
+ 2577 840
= 2573 2578
imp 2571 2579
imp 2566 2580
all 2581
all 2582
* 2458 680
+ 2584 840
= 2585 2438
* 2458 17
+ 2403 2587
* 2458 1
+ 865 2589
+ 2590 863
= 2588 2591
* 2458 2280
+ 2593 2439
+ 1 777
* 2458 2595
+ 2596 2441
+ 2597 863
= 2594 2598
imp 2592 2599
imp 2586 2600
all 2601
all 2602
all 2603
v n13
* 2605 840
+ 2606 132
= 2607 2458
* 2605 17
+ 606 2609
* 2605 1
+ 483 2611
+ 2612 2438
= 2610 2613
+ 17 865
* 2605 2615
+ 2616 2459
+ 1 2403
* 2605 2618
+ 2619 2462
+ 2620 2438
= 2617 2621
imp 2614 2622
imp 2608 2623
all 2624
all 2625
all 2626
all 2627
v n14
* 2629 263
+ 2630 132
= 2631 2605
* 2629 17
+ 606 2633
* 2629 1
+ 483 2635
+ 2636 2458
= 2634 2637
* 2629 692
* 2605 117
+ 2639 2640
* 2629 697
* 2605 5
+ 2642 2643
+ 2644 2458
= 2641 2645
imp 2638 2646
imp 2632 2647
all 2648
all 2649
all 2650
all 2651
all 2652
v n15
* 2654 263
+ 2655 132
= 2656 2629
* 2654 17
+ 606 2658
* 2654 1
+ 483 2660
+ 2661 689
= 2659 2662
* 2654 692
* 2629 117
+ 2664 2665
* 2654 697
* 2629 5
+ 2667 2668
+ 2669 689
= 2666 2670
imp 2663 2671
imp 2657 2672
all 2673
all 2674
all 2675
all 2676
all 2677
all 2678
v n16
* 2680 263
+ 2681 132
= 2682 683
* 2680 17
+ 606 2684
* 2680 1
+ 483 2686
+ 2687 689
= 2685 2688
* 2680 692
+ 2690 694
* 2680 697
+ 2692 699
+ 2693 689
= 2691 2694
imp 2689 2695
imp 2683 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
all 2703
spec 712 680 797
spec 2704 683 2705
spec 2679 689 2706
spec 2653 132 2707
spec 2628 263 2708
spec 2604 117 2709
spec 2583 17 2710
spec 2563 5 2711
spec 2542 1 2712
mp 2528 2713 797
mp 1985 2714 797
mp 2525 2526 2715
intro 2716
mp 2517 2519 2717
intro 2718
mp 2503 2504 2719
intro 2720
mp 2491 2492 2721
intro 2722
mp 2478 797 2723
intro 2724
gen 2725
mp 1987 797 2726
intro 2727
dne 2728
mp 2457 797 2729
intro 2730
gen 2731
mp 1990 797 2732
intro 2733
dne 2734
mp 2437 797 2735
intro 2736
gen 2737
mp 1993 797 2738
intro 2739
dne 2740
mp 2419 797 2741
intro 2742
gen 2743
mp 1996 2402 2744
intro 2745
dne 2746
intro 2747
mp 1979 797 797
mp 1916 2749 797
intro 2750
mp 1981 2748 2751
mp 1975 797 2752
intro 2753
gen 2754
mp 1918 797 2755
intro 2756
dne 2757
intro 2758
mp 1919 797 797
intro 2760
intro 2761
mp 1921 797 2762
intro 2763
dne 2764
mp 1919 2759 2765
intro 2766
mp 547 797 797
intro 2768
intro 2769
mp 1921 797 2770
intro 2771
dne 2772
mp 547 2767 2773
intro 2774
mp 1923 797 797
intro 2776
intro 2777
mp 1925 797 2778
intro 2779
dne 2780
= 0 117
imp 2782 89
= 2 132
imp 2784 89
all 2785
imp 2786 89
= 0 1
imp 2788 89
imp 2789 225
imp 107 2790
spec 215 0 797
spec 2791 117 2792
spec 107 117 797
mp 2787 2793 2794
refl 0
law 2796
subst 196 0 117 797 2797
mp 1909 797 2798
intro 2799
mp 2783 2795 2800
mp 1914 2781 2801
mp 1922 2775 2802
mp 1959 797 2803
intro 2804
gen 2805
mp 1928 1945 2806
intro 2807
dne 2808
mp 736 797 2809
intro 2810
subst 361 17 0 797 1836
subst 1832 0 17 2812 1838
mp 1762 1819 2813
subst 1749 1 5 2814 1842
subst 1748 5 1 2815 1892
mp 1744 1745 2816
intro 2817
mp 1736 1737 2818
intro 2819
mp 1726 1727 2820
intro 2821
mp 1713 1714 2822
intro 2823
mp 736 797 2824
intro 2825
mp 1908 2811 2826
intro 2827
dne 2828
intro 2829
intro 2830
gen 2831
gen 2832
gen 2833
intro 2834
gen 2835
mp 1690 1907 2836
mp 742 1680 2837
intro 2838
+ 117 746
* 840 2840
* 1 132
+ 2841 2842
+ 5 2531
* 840 2844
+ 2845 890
+ 2846 683
= 2843 2847
= 1 680
* 840 689
+ 2850 263
= 1 2851
refl 682
law 2853
subst 2852 682 683 797 2854
refl 683
law 2856
subst 2849 683 682 2855 2857
* 2851 132
+ 2841 2859
= 2860 1
* 681 140
+ 686 2862
* 682 5
+ 698 2864
+ 2865 689
+ 2509 2403
* 2850 138
+ 2867 2868
= 2869 1
+ 690 2862
+ 719 865
+ 2872 683
+ 2873 2868
= 2874 1
* 5 132
* 5 1433
* 117 1433
+ 2878 689
+ 2877 2879
+ 2876 2880
+ 1178 2881
* 2851 17
+ 2845 2883
+ 2884 683
= 1 2885
= 2885 1
+ 2877 2878
+ 2876 2888
+ 1178 2889
+ 2890 689
* 5 840
* 17 263
* 689 840
* 17 2894
* 132 2894
+ 2895 2896
+ 2893 2897
+ 2892 2898
+ 2899 683
= 2900 1
+ 2889 689
+ 1178 2902
+ 2898 683
+ 2892 2904
+ 2892 1
= 2905 2906
= 2904 1
+ 2888 689
+ 2876 2909
+ 2897 683
+ 2893 2911
+ 2893 1
= 2912 2913
+ 2897 1
+ 2896 1
+ 2895 2916
= 2915 2917
* 683 863
* 117 2919
+ 2920 5
+ 2921 1
+ 2920 8
= 2922 2923
all 2924
spec 23 2877 797
spec 2925 2878 2926
spec 2918 689 2927
refl 2910
law 2929
subst 2914 2909 2880 2928 2930
+ 2898 1
+ 2893 2915
= 2932 2933
+ 1427 5
+ 2935 1
+ 1427 8
= 2936 2937
all 2938
spec 23 2876 797
spec 2939 2888 2940
spec 2934 689 2941
subst 2908 2910 2881 2931 2942
refl 2903
law 2944
subst 2907 2902 2881 2943 2945
+ 2899 1
+ 2892 2932
= 2947 2948
* 17 863
+ 2950 5
+ 2951 1
+ 2950 8
= 2952 2953
all 2954
spec 23 1178 797
spec 2955 2889 2956
spec 2949 689 2957
subst 2901 2903 2882 2946 2958
+ 1 683
= 2885 2960
= 2884 1
+ 1178 2878
+ 2876 2877
+ 2963 2964
+ 2892 2896
+ 2893 2895
+ 2966 2967
= 2968 1
+ 2878 2964
+ 1178 2970
+ 2896 2967
+ 2892 2972
= 2973 2906
= 2972 1
+ 2878 2877
+ 2876 2976
+ 2896 2895
+ 2893 2978
= 2979 2913
+ 1 2896
= 2916 2981
spec 15 2878 797
spec 2982 2877 2983
refl 2977
law 2985
subst 2980 2976 2888 2984 2986
+ 2896 2913
+ 2893 2916
= 2988 2989
* 263 2919
+ 2991 8
+ 2991 1
+ 5 2993
= 2992 2994
all 2995
spec 34 2878 797
spec 2996 2876 2997
spec 2990 2877 2998
subst 2975 2977 2889 2987 2999
refl 2971
law 3001
subst 2974 2970 2889 3000 3002
+ 2966 1
+ 2892 2916
= 3004 3005
spec 2955 2878 2956
spec 3006 2964 3007
subst 2969 2971 2890 3003 3008
+ 2963 2864
+ 2966 2883
= 3011 3004
= 2883 1
+ 132 1433
* 3014 5
+ 263 2894
* 3016 17
= 3017 1
* 1433 5
+ 483 3019
* 2894 17
+ 719 3021
= 3022 1
+ 2876 3019
+ 2893 3021
= 3025 2913
= 3021 1
* 263 1306
* 17 840
* 689 3029
= 3030 1
* 5 263
* 3032 680
* 17 689
* 3034 1
* 17 748
= 3035 3036
* 153 1
* 117 59
= 3038 3039
all 3040
spec 86 5 797
spec 3041 263 3042
spec 3037 680 3043
* 450 680
* 746 840
* 1 840
= 3046 3047
* 1 689
= 748 3049
spec 66 263 797
spec 3050 5 3051
refl 3045
law 3053
subst 3048 450 3032 3052 3054
= 1 3046
* 746 1
* 689 70
= 3057 3058
* 699 1
* 683 59
= 3060 3061
all 3062
spec 86 263 797
spec 3063 5 3064
spec 3059 680 3065
subst 3056 3045 3028 3066 3054
subst 3031 3045 3033 3055 3067
subst 3031 3033 2877 3044 3068
* 263 779
* 689 841
= 3071 748
= 867 3047
spec 66 680 797
spec 3073 5 3074
refl 3070
law 3076
subst 3072 779 1306 3075 3077
* 2894 1
* 689 867
= 3079 3080
spec 3063 680 3064
spec 3081 5 3082
subst 3027 3070 3028 3078 3083
subst 3027 3028 2877 3069 3084
refl 3024
law 3086
subst 3026 3019 2877 3085 3087
+ 1 3021
= 3022 3089
* 1 263
= 452 3091
spec 66 132 797
spec 3092 5 3093
refl 3020
law 3095
subst 3090 483 2876 3094 3096
subst 3023 3024 2964 3088 3097
* 3016 1
+ 452 3079
= 3099 3100
+ 689 5
* 3102 1
+ 748 59
= 3103 3104
all 3105
spec 80 132 797
spec 3106 1433 3107
spec 3101 5 3108
subst 3018 3020 2964 3098 3109
= 2883 890
= 2851 1
+ 1433 132
+ 2894 1
+ 1 2894
= 3114 3115
spec 15 1433 797
spec 3116 132 3117
= 2851 1589
spec 3073 263 3074
subst 3119 681 1433 3120 2854
subst 3112 3113 3014 3118 3121
refl 2864
law 3123
subst 3111 682 3014 3122 3124
subst 3013 3015 2964 3110 3125
refl 3010
law 3127
subst 3012 2864 2964 3126 3128
+ 1 2883
= 2884 3130
= 2845 1
* 117 263
+ 1 3133
* 680 3134
* 132 689
+ 5 3136
* 840 3137
= 3138 1
* 680 3133
+ 687 3140
* 840 3136
+ 865 3142
= 3143 1
+ 1178 3140
+ 2892 3142
= 3146 2906
= 3142 1
* 117 681
* 132 2850
= 3150 485
refl 3149
law 3152
subst 3151 681 1433 3120 3153
* 953 263
* 1081 1
* 132 867
= 3156 3157
* 450 1
* 263 59
= 3159 3160
all 3161
spec 86 117 797
spec 3162 680 3163
spec 3158 263 3164
* 777 263
* 840 132
* 3167 689
= 3168 3049
spec 3073 117 3074
refl 3166
law 3171
subst 3169 777 953 3170 3172
= 1 3168
* 3167 1
* 840 485
= 3175 3176
* 2422 1
* 863 59
= 3178 3179
all 3180
spec 86 680 797
spec 3181 117 3182
spec 3177 263 3183
subst 3174 3166 3140 3184 3172
subst 3148 3166 3155 3173 3185
subst 3148 3155 3149 3165 3186
subst 3148 3149 2878 3154 3187
refl 3145
law 3189
subst 3147 3140 2878 3188 3190
+ 1 3142
= 3143 3192
spec 3073 1 3074
refl 3141
law 3195
subst 3193 687 1178 3194 3196
subst 3144 3145 2963 3191 3197
* 863 8
+ 2422 2442
= 3199 3200
all 3201
spec 74 680 797
spec 3202 1 3203
spec 1581 3133 3204
subst 3139 3141 2963 3198 3205
= 2845 867
= 2844 8
spec 3050 117 3051
refl 697
law 3210
subst 3208 696 3133 3209 3211
refl 698
law 3213
subst 3207 697 3134 3212 3214
subst 3132 3135 2963 3206 3215
refl 2865
law 3217
subst 3131 698 2963 3216 3218
subst 2962 3010 2965 3129 3219
subst 2962 2965 2890 3009 3220
refl 2866
law 3222
subst 2961 2865 2890 3221 3223
subst 2887 2891 2882 2959 3224
subst 2886 2866 2882 3225 3223
+ 2876 689
+ 1178 3227
+ 3228 2888
+ 2893 683
+ 2892 3230
+ 3231 2897
= 3232 1
+ 3227 2888
+ 1178 3234
+ 3230 2897
+ 2892 3236
= 3237 2906
= 3236 1
+ 689 2888
+ 2876 3240
+ 683 2897
+ 2893 3242
= 3243 2913
= 3242 1
+ 689 2878
+ 2877 3246
+ 683 2896
+ 2895 3248
+ 2895 1
= 3249 3250
= 991 2960
spec 15 689 797
spec 3252 2878 3253
refl 3247
law 3255
subst 3251 3246 2879 3254 3256
+ 683 3250
+ 2895 991
= 3258 3259
+ 680 8
+ 680 1
+ 5 3262
= 3261 3263
all 3264
spec 34 689 797
spec 3265 2877 3266
spec 3260 2878 3267
subst 3245 3247 2880 3257 3268
refl 3241
law 3270
subst 3244 3240 2880 3269 3271
+ 3230 1
+ 2893 991
= 3273 3274
spec 2939 689 2940
spec 3275 2888 3276
subst 3239 3241 2881 3272 3277
refl 3235
law 3279
subst 3238 3234 2881 3278 3280
+ 3231 1
+ 2892 3273
= 3282 3283
spec 2955 3227 2956
spec 3284 2888 3285
subst 3233 3235 2882 3281 3286
+ 3228 2862
+ 3231 2868
= 3289 3282
= 2868 1
+ 5 117
* 1433 3292
+ 17 132
* 2894 3294
= 3295 1
* 1433 117
+ 3019 3297
* 2894 132
+ 3021 3299
= 3300 1
+ 2877 3297
+ 2895 3299
= 3303 3250
= 3299 1
* 263 953
* 689 1081
= 3307 1
* 3133 680
* 3136 1
* 132 748
= 3310 3311
spec 3162 263 3163
spec 3312 680 3313
* 696 680
* 2531 840
= 3316 3047
refl 3315
law 3318
subst 3317 696 3133 3209 3319
= 1 3316
* 2531 1
* 689 485
= 3322 3323
spec 3063 117 3064
spec 3324 680 3325
subst 3321 3315 3306 3326 3319
subst 3308 3315 3309 3320 3327
subst 3308 3309 2878 3314 3328
* 263 777
* 689 3167
= 3331 748
refl 3330
law 3333
subst 3332 777 953 3170 3334
spec 3081 117 3082
subst 3305 3330 3306 3335 3336
subst 3305 3306 2878 3329 3337
refl 3302
law 3339
subst 3304 3297 2878 3338 3340
+ 1 3299
= 3300 3342
refl 3298
law 3344
subst 3343 3019 2877 3085 3345
subst 3301 3302 2888 3341 3346
* 2894 25
+ 3021 3079
= 3348 3349
* 2919 8
* 2919 5
* 2919 1
+ 3352 3353
= 3351 3354
all 3355
spec 74 1433 797
spec 3356 5 3357
spec 3350 117 3358
subst 3296 3298 2888 3347 3359
* 1433 140
* 2894 138
= 3362 3079
+ 1 132
= 133 3364
spec 15 117 797
spec 3365 5 3366
refl 3361
law 3368
subst 3363 140 3292 3367 3369
* 1 138
= 2868 3371
refl 2862
law 3373
subst 3372 681 1433 3120 3374
subst 3291 3361 3293 3370 3375
subst 3291 3293 2888 3360 3376
refl 3288
law 3378
subst 3290 2862 2888 3377 3379
+ 1 2868
= 2874 3381
= 2873 1
+ 1178 2876
+ 3384 689
+ 2892 2893
+ 3386 1
+ 2892 2913
= 3387 3388
spec 2955 2876 2956
spec 3389 689 3390
= 2873 2960
= 2872 1
+ 2876 1178
+ 1 2893
= 2913 3395
spec 15 2876 797
spec 3396 1178 3397
+ 2876 687
+ 2893 865
= 3400 2913
refl 3399
law 3402
subst 3401 687 1178 3194 3403
+ 1 865
= 2872 3405
refl 688
law 3407
subst 3406 483 2876 3094 3408
subst 3393 3399 3394 3404 3409
subst 3393 3394 3384 3398 3410
refl 690
law 3412
subst 3392 688 3384 3411 3413
subst 3383 3385 3228 3391 3414
refl 2871
law 3416
subst 3382 690 3228 3415 3417
subst 2875 3288 3229 3380 3418
subst 2875 3229 2882 3287 3419
subst 2875 2882 2866 3226 3420
= 2869 3381
refl 2863
law 3423
subst 3422 686 690 797 3424
subst 2870 2871 2866 3421 3425
* 17 680
* 117 132
+ 3428 2878
+ 3427 3429
+ 2877 3430
= 1 2869
+ 3427 3428
+ 3433 2888
* 117 840
* 132 263
+ 3435 3436
+ 3437 2897
= 3438 1
+ 2877 3429
+ 3427 3440
+ 3435 3250
+ 3435 1
+ 2895 3443
= 3442 3444
* 132 863
+ 3446 8
+ 3446 1
+ 5 3448
= 3447 3449
all 3450
spec 34 3427 797
spec 3451 2877 3452
spec 3445 3429 3453
+ 3428 2888
+ 3427 3455
+ 3436 2897
+ 3435 3457
= 3458 3443
+ 3436 3250
+ 3436 1
+ 2895 3461
= 3460 3462
* 263 689
+ 3464 8
+ 3464 1
+ 5 3466
= 3465 3467
all 3468
spec 34 3428 797
spec 3469 2877 3470
spec 3463 2878 3471
refl 3456
law 3473
subst 3459 3455 3440 3472 3474
+ 3437 1
+ 3435 3461
= 3476 3477
+ 3446 5
+ 3479 1
= 3480 3447
all 3481
spec 23 3427 797
spec 3482 3428 3483
spec 3478 2888 3484
subst 3439 3456 3441 3475 3485
subst 3439 3441 3431 3454 3486
+ 3433 2862
+ 3437 2868
= 3489 3476
refl 3488
law 3491
subst 3490 2862 2888 3377 3492
= 2867 1
+ 3428 3427
+ 1 3436
= 3461 3496
spec 15 3428 797
spec 3497 3427 3498
+ 3428 685
+ 3436 2403
= 3501 3461
spec 3073 17 3074
refl 3500
law 3504
subst 3502 685 3427 3503 3505
= 2867 2618
spec 3092 117 3093
refl 686
law 3509
subst 3507 606 3428 3508 3510
subst 3494 3500 3495 3506 3511
subst 3494 3495 3433 3499 3512
subst 3422 686 3433 3513 3424
subst 2870 3488 3434 3493 3514
subst 2870 3434 3431 3487 3515
subst 3432 2863 3431 3516 3424
+ 2877 3427
+ 3518 3429
+ 2895 3435
+ 3520 1
= 3521 3444
spec 2925 3427 2926
spec 3522 3429 3523
* 682 117
+ 3518 3525
+ 3520 2859
= 3527 3521
= 2859 1
* 3014 117
* 3016 132
= 3531 1
+ 606 3297
+ 2509 3299
= 3534 1
+ 3428 3297
+ 3436 3299
= 3537 3461
refl 3536
law 3539
subst 3538 3297 2878 3338 3540
= 3534 3342
refl 3533
law 3543
subst 3542 606 3428 3508 3544
subst 3535 3536 3429 3541 3545
spec 3101 117 3108
subst 3532 3533 3429 3546 3547
= 2859 2842
refl 3525
law 3550
subst 3549 682 3014 3122 3551
subst 3529 3530 3429 3548 3552
refl 3526
law 3554
subst 3528 3525 3429 3553 3555
+ 1 2859
= 2860 3557
= 2841 1
+ 3032 17
* 680 3560
+ 3034 117
* 840 3562
= 3563 1
* 680 3032
+ 3565 685
* 840 3034
+ 3567 2403
= 3568 1
+ 2877 685
+ 2895 2403
= 3571 3250
refl 3570
law 3573
subst 3572 685 3427 3503 3574
= 3568 2618
= 3567 1
* 5 681
* 17 2850
= 3579 70
refl 3578
law 3581
subst 3580 681 1433 3120 3582
* 1306 263
* 3029 1
* 17 867
= 3585 3586
spec 3041 680 3042
spec 3587 263 3588
* 779 263
* 841 689
= 3591 3049
refl 3590
law 3593
subst 3592 779 1306 3075 3594
= 1 3591
* 841 1
* 840 70
= 3597 3598
spec 3181 5 3182
spec 3599 263 3600
subst 3596 3590 3565 3601 3594
subst 3577 3590 3584 3595 3602
subst 3577 3584 3578 3589 3603
subst 3577 3578 2877 3583 3604
refl 3566
law 3606
subst 3576 3565 2877 3605 3607
subst 3569 3570 3518 3575 3608
+ 3034 1
* 840 3610
+ 3567 867
= 3611 3612
spec 3202 3032 3203
spec 3613 17 3614
subst 3564 3566 3518 3609 3615
= 2841 867
= 2840 1
+ 17 3032
+ 1 117
= 118 3620
spec 15 17 797
spec 3621 3032 3622
= 2840 118
refl 692
law 3625
subst 3624 450 3032 3052 3626
subst 3618 3619 3560 3623 3627
refl 693
law 3629
subst 3617 692 3560 3628 3630
subst 3559 3561 3518 3616 3631
+ 693 3525
refl 3633
law 3634
subst 3558 693 3518 3632 3635
subst 2861 3526 3519 3556 3636
subst 2861 3519 3431 3524 3637
subst 2861 3431 2863 3517 3638
subst 2861 2863 2866 3426 3639
subst 2848 682 683 2858 3640
intro 3641
intro 3642
gen 3643
gen 3644
gen 3645
gen 3646
gen 3647
gen 3648
gen 3649
gen 3650
gen 3651
mp 713 2839 3652
intro 3653
mp 664 797 797
intro 3655
intro 3656
mp 666 797 3657
intro 3658
dne 3659
mp 250 797 797
intro 3661
intro 3662
mp 663 3660 3663
intro 3664
dne 3665
mp 250 797 3666
mp 275 797 797
intro 3668
intro 3669
mp 666 797 3670
intro 3671
dne 3672
mp 275 797 3673
mp 281 797 797
intro 3675
intro 3676
mp 283 797 3677
intro 3678
dne 3679
mp 278 797 797
intro 3681
intro 3682
mp 280 3680 3683
intro 3684
dne 3685
spec 277 1 3686
mp 271 3687 797
mp 275 3688 797
intro 3689
intro 3690
gen 3691
mp 669 3674 3692
intro 3693
mp 672 3667 3694
intro 3695
intro 3696
gen 3697
gen 3698
gen 3699
mp 679 3654 3700
intro 3701
imp 360 196
+ 153 1
= 3704 132
imp 3705 89
imp 547 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 366 3711
imp 3712 89
imp 3703 3713
imp 3714 89
imp 3715 89
all 3716
= 346 263
imp 3718 89
imp 345 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 391 3724
imp 3725 89
imp 566 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
spec 574 17 797
spec 3731 5 3732
+ 263 485
= 484 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
spec 3739 1 797
+ 5 70
+ 117 1738
= 3743 3744
spec 649 0 797
= 438 1
+ 153 17
= 3748 1
+ 132 1728
= 1 3750
= 3750 1
+ 117 0
add0 117
law 3754
= 3750 133
refl 3744
law 3757
subst 3756 1738 0 1867 3758
subst 3752 3753 117 3755 3759
subst 3751 3744 117 3760 3758
imp 360 2294
= 174 117
imp 3763 89
all 3764
imp 3765 89
+ 367 17
= 3767 132
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 366 3774
imp 3775 89
imp 3762 3776
imp 3777 89
imp 1909 385
= 152 263
imp 3780 89
imp 615 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 1914 3786
imp 3787 89
imp 3779 3788
imp 3789 89
imp 1909 2313
= 1915 263
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 547 3796
imp 3797 89
imp 1914 3798
imp 3799 89
imp 3791 3800
imp 3801 89
imp 3802 3705
imp 3790 3803
imp 2293 385
+ 719 1
= 3806 689
imp 3807 89
imp 2318 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 2299 3813
imp 3814 89
imp 3805 3815
imp 3816 89
imp 2293 2339
+ 452 5
= 3819 689
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 615 3824
imp 3825 89
imp 2299 3826
imp 3827 89
imp 3818 3828
imp 3829 89
imp 3830 617
imp 3817 3831
all 3832
= 549 683
imp 3834 89
imp 547 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 366 3840
imp 3841 89
imp 543 3842
imp 3843 89
= 1 689
imp 360 3845
= 368 683
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 345 3851
imp 3852 89
imp 366 3853
imp 3854 89
imp 3846 3855
imp 3856 89
= 346 689
imp 3857 3858
imp 3844 3859
all 3860
all 3861
spec 645 117 797
spec 3862 17 3863
spec 3833 1 3864
spec 3804 5 3865
mp 3715 3866 797
mp 3778 3867 797
subst 3749 117 3744 3761 3868
+ 890 5
= 1 3748
= 3748 42
= 367 1322
spec 66 17 797
spec 3873 1 3874
refl 396
law 3876
subst 3872 70 890 3875 3877
subst 3871 396 3870 3878 3877
+ 5 890
spec 1382 890 1383
= 438 25
refl 3743
law 3883
subst 3882 70 890 3875 3884
subst 3747 3880 3870 3881 3885
subst 3747 3870 396 3879 3886
subst 3747 396 3744 3869 3887
mp 3745 3746 3888
intro 3889
mp 651 3742 3890
intro 3891
mp 3741 797 3892
intro 3893
gen 3894
mp 3717 3733 3895
intro 3896
dne 3897
intro 3898
gen 3899
gen 3900
gen 3901
mp 658 3702 3902
intro 3903
imp 1909 360
+ 606 1
= 3906 263
imp 3907 89
imp 615 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 1914 3913
imp 3914 89
imp 3905 3915
imp 3916 89
imp 3802 553
imp 3917 3918
imp 1914 3919
imp 3830 620
imp 3817 3921
imp 2299 3922
all 3923
imp 3858 89
imp 345 3925
imp 3926 89
imp 3857 3927
imp 3844 3928
imp 366 3929
all 3930
all 3931
spec 639 117 797
spec 3932 17 3933
spec 3924 5 3934
spec 3920 1 3935
= 0 17
imp 3937 89
= 2 117
imp 3939 89
all 3940
imp 3941 89
spec 2791 17 2792
spec 107 17 797
mp 3942 3943 3944
subst 196 0 17 797 2797
mp 360 797 3946
intro 3947
mp 3938 3945 3948
mp 366 3936 3949
mp 560 3950 797
mp 379 3951 797
mp 347 797 797
intro 3953
intro 3954
mp 349 3952 3955
intro 3956
dne 3957
mp 347 797 3958
intro 3959
+ 548 5
= 3961 1
mp 362 797 797
intro 3963
intro 3964
mp 378 797 3965
intro 3966
dne 3967
mp 360 3968 797
spec 3 1 797
= 3961 13
= 548 1
* 0 5
spec 49 5 797
= 548 890
refl 69
law 3976
subst 3975 17 0 797 3977
subst 3972 3973 0 3974 3978
refl 346
law 3980
subst 3971 69 0 3979 3981
subst 3962 2 1 3970 3982
subst 3962 1 117 3969 3983
mp 347 797 3984
intro 3985
mp 1908 3960 3986
intro 3987
dne 3988
intro 3989
intro 3990
gen 3991
gen 3992
gen 3993
gen 3994
mp 646 3904 3995
intro 3996
mp 557 797 797
intro 3998
intro 3999
mp 559 797 4000
intro 4001
dne 4002
mp 366 4003 797
= 174 132
imp 4005 89
all 4006
imp 4007 89
= 3961 132
imp 4009 89
imp 4008 4010
imp 4011 89
+ 485 17
= 4013 263
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4008 4018
imp 4019 89
imp 605 4015
imp 4021 89
+ 2509 1
= 4023 689
imp 4024 89
imp 2318 4025
imp 4026 89
= 117 1
= 5 17
imp 4029 89
imp 4028 4030
+ 606 5
= 4032 263
imp 4033 89
imp 1979 4034
imp 4035 89
+ 2509 17
= 4037 689
imp 4038 89
imp 2105 4039
imp 4040 89
+ 450 1
= 4042 689
imp 4043 89
imp 2318 4044
imp 4045 89
= 132 5
imp 4047 623
imp 4048 89
imp 4046 4049
imp 4041 4050
= 580 683
imp 4052 89
all 4053
imp 4054 89
+ 2555 117
= 4056 683
imp 4057 89
imp 4055 4058
imp 4059 89
= 7 683
imp 4061 89
all 4062
imp 4063 89
+ 721 1
= 4065 683
imp 4066 89
imp 4064 4067
imp 4068 89
= 263 5
imp 4028 89
imp 4070 4071
imp 4072 89
imp 4069 4073
imp 4060 4074
all 4075
= 601 680
imp 4077 89
all 4078
imp 4079 89
+ 2574 17
= 4081 680
imp 4082 89
imp 4080 4083
imp 4084 89
= 7 680
imp 4086 89
all 4087
imp 4088 89
+ 699 1
= 4090 680
imp 4091 89
imp 4089 4092
imp 4093 89
= 689 5
imp 4095 623
imp 4096 89
imp 4094 4097
imp 4085 4098
all 4099
all 4100
= 601 840
imp 4102 89
all 4103
imp 4104 89
= 923 840
imp 4106 89
imp 4105 4107
imp 4108 89
= 7 840
imp 4110 89
all 4111
imp 4112 89
+ 779 1
= 4114 840
imp 4115 89
imp 4113 4116
imp 4117 89
imp 4118 625
imp 4109 4119
all 4120
all 4121
all 4122
= 607 863
imp 4124 89
imp 605 4125
imp 4126 89
= 616 863
imp 4128 89
imp 615 4129
imp 4130 89
imp 4131 625
imp 4127 4132
all 4133
all 4134
all 4135
all 4136
spec 632 263 797
spec 4137 132 4138
spec 4123 117 4139
spec 4101 5 4140
spec 4076 1 4141
spec 4051 17 4142
mp 4036 4143 797
mp 4022 4144 797
mp 4029 797 797
intro 4146
intro 4147
mp 4031 4145 4148
intro 4149
dne 4150
subst 4027 5 17 4151 797
intro 4152
mp 605 797 797
mp 4014 4154 797
intro 4155
mp 4022 4153 4156
mp 611 797 4157
intro 4158
gen 4159
mp 4016 797 4160
intro 4161
dne 4162
intro 4163
mp 4017 797 797
intro 4165
intro 4166
mp 4019 797 4167
intro 4168
dne 4169
mp 4017 4164 4170
intro 4171
mp 4008 797 797
intro 4173
intro 4174
mp 4019 797 4175
intro 4176
dne 4177
mp 4008 4172 4178
intro 4179
= 5 132
imp 1909 4181
imp 1914 4020
imp 4183 89
imp 4182 4184
mp 4183 797 797
intro 4186
intro 4187
mp 4185 797 4188
intro 4189
dne 4190
mp 1914 4191 797
mp 4020 4180 4192
intro 4193
mp 550 797 797
intro 4195
intro 4196
mp 552 797 4197
intro 4198
dne 4199
mp 550 4194 4200
intro 4201
mp 552 797 2770
intro 4203
dne 4204
mp 547 4202 4205
intro 4206
mp 553 4207 797
mp 4012 797 4208
intro 4209
gen 4210
mp 555 4004 4211
intro 4212
dne 4213
intro 4214
intro 4215
intro 4216
gen 4217
gen 4218
gen 4219
gen 4220
mp 640 3997 4221
intro 4222
= 263 198
imp 4224 89
all 4225
spec 316 132 797
= 221 323
imp 4228 89
all 4229
imp 4230 89
= 221 579
imp 4232 89
all 4233
imp 4234 89
imp 2123 225
imp 4235 4236
imp 113 225
imp 391 4238
all 4239
spec 130 51 797
spec 4240 173 4241
spec 4237 132 4242
imp 107 321
spec 180 0 797
spec 4244 17 4245
mp 3942 4246 3944
mp 4231 4243 4247
intro 4154
intro 4249
mp 610 797 4250
intro 4251
dne 4252
mp 605 4248 4253
mp 2299 4227 4254
= 132 17
imp 621 89
imp 4256 4257
imp 4258 89
= 580 6
imp 4260 89
all 4261
imp 4262 89
* 198 132
+ 4264 117
= 4265 689
imp 4266 89
imp 4263 4267
imp 4268 89
* 198 17
+ 4270 5
= 4271 689
imp 4272 89
imp 178 4273
imp 4274 89
= 118 263
imp 4276 89
all 4277
imp 4278 89
= 1588 117
imp 4280 89
all 4281
imp 4282 89
= 8 689
imp 4284 89
all 4285
imp 4286 89
= 263 1
imp 4287 4288
imp 2109 4289
spec 219 132 797
spec 4290 17 4291
= 601 173
imp 4293 89
all 4294
imp 4295 89
* 6 117
+ 4297 17
= 4298 683
+ 58 132
= 4300 683
= 8 132
imp 4302 89
all 4303
imp 4304 89
imp 4301 4305
imp 4299 4306
imp 4296 4307
= 580 323
imp 4309 89
all 4310
imp 4311 89
* 173 5
+ 4313 117
= 4314 680
* 173 1
+ 4316 263
= 4317 680
imp 4318 209
imp 4315 4319
imp 4312 4320
all 4321
+ 581 1
= 4323 579
imp 4324 89
all 4325
imp 4326 89
* 323 5
+ 4328 132
= 4329 840
+ 328 17
= 4331 840
imp 4332 209
imp 4330 4333
imp 4327 4334
all 4335
all 4336
= 587 863
= 590 863
imp 4339 209
imp 4338 4340
imp 585 4341
all 4342
all 4343
all 4344
= 587 2438
= 590 2438
imp 4347 209
imp 4346 4348
imp 585 4349
all 4350
all 4351
all 4352
all 4353
spec 599 689 797
spec 4354 1 4355
spec 4345 5 4356
spec 4337 117 4357
spec 4322 17 4358
spec 4308 132 4359
mp 178 4360 797
mp 4272 4361 797
mp 4266 4362 797
mp 4283 4292 4363
= 4323 173
imp 4365 89
all 4366
imp 4367 89
* 6 263
+ 4369 132
= 4370 683
+ 58 17
= 4372 683
imp 4373 4287
imp 4371 4374
imp 4368 4375
+ 2086 1
= 4377 323
imp 4378 89
all 4379
imp 4380 89
+ 4313 263
= 4382 680
+ 4316 117
= 4384 680
imp 4385 209
imp 4383 4386
imp 4381 4387
all 4388
s 683
+ 4390 1
= 4391 579
imp 4392 89
all 4393
imp 4394 89
+ 4328 689
= 4396 840
imp 4397 4333
imp 4395 4398
all 4399
all 4400
spec 4345 117 4356
spec 4401 5 4402
spec 4389 132 4403
spec 4376 17 4404
mp 4263 4405 797
mp 4266 4406 797
mp 4272 4407 797
mp 4279 4364 4408
mp 4256 797 4409
+ 4264 5
= 4265 4411
= 3364 42
imp 4413 4256
= 1589 13
imp 4415 4070
all 4416
spec 46 117 797
spec 4417 5 4418
spec 4414 4264 4419
= 4370 1
= 683 1
= 4298 4372
refl 132
law 4424
subst 2339 132 17 4409 4425
refl 4271
law 4427
subst 4423 17 132 4426 4428
= 1 4298
subst 4430 4271 689 797 4428
subst 4422 4271 4411 4429 4431
subst 4421 689 4411 4432 797
mp 4412 4420 4433
mp 621 4410 4434
intro 4435
intro 4436
mp 4272 797 797
intro 4438
intro 4439
mp 4274 797 4440
intro 4441
dne 4442
mp 4272 4437 4443
intro 4444
mp 178 797 797
intro 4446
intro 4447
mp 4274 797 4448
intro 4449
dne 4450
mp 178 4445 4451
intro 4452
+ 1322 17
= 4454 683
imp 4455 89
imp 2113 4456
imp 4457 89
subst 4458 263 198 797 797
mp 4275 4453 4459
intro 4460
mp 4266 797 797
intro 4462
intro 4463
mp 4268 797 4464
intro 4465
dne 4466
mp 4266 4461 4467
intro 4468
mp 4263 797 797
intro 4470
intro 4471
mp 4268 797 4472
intro 4473
dne 4474
mp 4263 4469 4475
intro 4476
= 4323 5
imp 4478 89
all 4479
imp 4480 89
+ 3091 132
= 4482 683
imp 4483 89
imp 4481 4484
imp 4485 89
subst 4486 263 198 797 797
mp 4269 4477 4487
mp 4259 797 4488
intro 4489
gen 4490
mp 4226 4255 4491
intro 4492
dne 4493
intro 4494
intro 4495
gen 4496
gen 4497
gen 4498
gen 4499
gen 4500
gen 4501
mp 633 4223 4502
intro 4503
* 581 17
+ 4505 132
s 4506
+ 4507 1
= 4508 4506
imp 4509 89
all 4510
imp 4511 89
spec 186 587 797
* 581 5
+ 4514 117
+ 4515 1
= 4516 4506
imp 4517 89
all 4518
imp 4519 89
= 4508 4515
imp 4521 89
all 4522
imp 4523 89
* 2086 117
+ 4525 263
s 4526
+ 4527 1
* 2086 17
+ 4529 132
= 4528 4530
imp 4531 89
all 4532
imp 4533 89
+ 4530 1
= 4535 5
imp 4536 89
all 4537
imp 4538 89
= 4528 5
imp 4540 89
all 4541
imp 4542 89
imp 4539 4543
imp 4534 4544
* 4390 132
+ 4546 689
s 4547
+ 4548 1
= 4549 17
imp 4550 89
all 4551
imp 4552 89
= 4549 5
imp 4554 89
all 4555
imp 4556 89
imp 113 4557
imp 4553 4558
all 4559
s 587
spec 130 4561 797
spec 4560 590 4562
spec 4545 587 4563
+ 4505 581
+ 4565 1
= 4566 4515
imp 4567 89
all 4568
imp 4569 89
= 4508 4565
imp 4571 89
all 4572
imp 4573 89
+ 4525 2086
= 4528 4575
imp 4576 89
all 4577
imp 4578 89
+ 4575 1
= 4580 5
imp 4581 89
all 4582
imp 4583 89
imp 4584 4543
imp 4579 4585
+ 586 579
spec 4560 4587 4562
spec 4586 590 4588
+ 4505 579
+ 4590 1
= 4591 4565
imp 4592 89
all 4593
imp 4594 89
= 4508 4590
imp 4596 89
all 4597
imp 4598 89
+ 4525 581
= 4528 4600
imp 4601 89
all 4602
imp 4603 89
+ 4600 1
= 4605 5
imp 4606 89
all 4607
imp 4608 89
imp 4609 4543
imp 4604 4610
+ 586 323
spec 4560 4612 4562
spec 4611 4587 4613
= 4561 4612
= 4507 1
imp 4616 4543
spec 115 4561 797
spec 4617 4612 4618
= 1 4590
addS 586 117
law 4621
refl 4612
law 4623
subst 4620 4612 4561 4622 4624
mp 4615 4619 4625
mp 4599 4614 4626
+ 4505 1
= 4628 4505
imp 4629 89
all 4630
imp 4631 89
+ 4525 1
= 4633 4525
imp 4634 89
all 4635
imp 4636 89
+ 4525 5
= 4605 4638
imp 4639 89
all 4640
imp 4641 89
imp 4481 4642
imp 4637 4643
+ 4546 1
= 4645 4546
imp 4646 89
all 4647
imp 4648 89
+ 4546 17
+ 4650 1
+ 4546 5
= 4651 4652
imp 4653 89
all 4654
imp 4655 89
imp 113 4656
imp 4649 4657
all 4658
s 680
* 4660 263
+ 4661 1
= 4662 117
imp 4663 89
all 4664
imp 4665 89
+ 4661 17
+ 4667 1
= 4668 140
imp 4669 89
all 4670
imp 4671 89
imp 113 4672
imp 4666 4673
all 4674
all 4675
spec 149 586 797
spec 4676 586 4677
spec 4659 323 4678
spec 4644 579 4679
spec 102 586 797
mp 4632 4680 4681
mp 585 4682 797
mp 4595 4627 4683
mp 4574 4589 4684
+ 4514 1
= 4686 4515
imp 4687 89
all 4688
imp 4689 89
= 4566 4514
imp 4691 89
all 4692
imp 4693 89
= 4580 4529
imp 4695 89
all 4696
imp 4697 89
+ 4529 1
= 4699 5
imp 4700 89
all 4701
imp 4702 89
imp 4703 4584
imp 4698 4704
+ 4546 4390
+ 4706 1
= 4707 17
imp 4708 89
all 4709
imp 4710 89
= 4707 5
imp 4712 89
all 4713
imp 4714 89
imp 113 4715
imp 4711 4716
all 4717
spec 130 4587 797
spec 4718 589 4719
spec 4705 590 4720
* 581 173
+ 4722 1
= 4723 4514
imp 4724 89
all 4725
imp 4726 89
= 4566 4722
imp 4728 89
all 4729
imp 4730 89
* 2086 323
= 4580 4732
imp 4733 89
all 4734
imp 4735 89
+ 4732 1
= 4737 5
imp 4738 89
all 4739
imp 4740 89
imp 4741 4584
imp 4736 4742
* 579 6
spec 4718 4744 4719
spec 4743 589 4745
= 4587 4744
= 4565 1
imp 4748 4584
spec 115 4587 797
spec 4749 4744 4750
= 1 4722
mulS 579 5
law 4753
refl 4744
law 4755
subst 4752 4744 4587 4754 4756
mp 4747 4751 4757
mp 4731 4746 4758
= 4323 581
imp 4760 89
all 4761
imp 4762 89
= 4377 2086
imp 4764 89
all 4765
imp 4766 89
* 2086 5
= 4737 4768
imp 4769 89
all 4770
imp 4771 89
imp 2113 4772
imp 4767 4773
= 4391 4390
imp 4775 89
all 4776
imp 4777 89
* 4390 17
+ 4779 1
* 4390 5
= 4780 4781
imp 4782 89
all 4783
imp 4784 89
imp 113 4785
imp 4778 4786
all 4787
+ 4660 1
= 4789 117
imp 4790 89
all 4791
imp 4792 89
* 4660 17
+ 4794 1
= 4795 153
imp 4796 89
all 4797
imp 4798 89
imp 113 4799
imp 4793 4800
all 4801
all 4802
spec 162 579 797
spec 4803 579 4804
spec 4788 6 4805
spec 4774 1 4806
spec 102 579 797
mp 4763 4807 4808
mp 191 4809 797
mp 4727 4759 4810
mp 4694 4721 4811
= 590 590
spec 4688 17 797
refl 590
law 4815
mp 4813 4814 4816
intro 4817
mp 4690 4812 4818
mp 4570 4685 4819
mp 4524 4564 4820
= 590 587
= 4515 1
imp 4823 4539
spec 115 590 797
spec 4824 587 4825
= 1 4506
refl 587
law 4828
subst 4827 587 263 797 4829
subst 4823 263 587 4830 797
mp 4822 4826 4831
mp 4520 4821 4832
mp 4512 4513 4833
intro 4834
imp 209 89
spec 577 1 797
spec 576 5 4837
mp 4836 4838 797
mp 191 4835 4839
intro 4840
dne 4841
intro 4842
intro 4843
intro 4844
gen 4845
gen 4846
gen 4847
gen 4848
gen 4849
gen 4850
mp 600 4504 4851
intro 4852
imp 1749 89
spec 215 1 797
spec 214 5 4855
imp 126 89
= 8 117
imp 4858 89
all 4859
imp 4860 89
imp 4857 4861
spec 211 5 797
spec 4862 1 4863
mp 205 4864 797
mp 209 4856 4865
imp 622 126
spec 115 5 797
spec 4867 1 4868
subst 1749 1 5 797 1842
mp 109 4869 4870
mp 113 797 4871
intro 4872
mp 4854 4866 4873
intro 4874
gen 4875
gen 4876
mp 578 4853 4877
intro 4878
= 346 132
imp 4880 89
imp 345 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 225 4889
spec 358 5 797
spec 4890 1 4891
spec 2791 1 2792
spec 107 1 797
mp 107 4893 4894
subst 196 0 1 797 2797
mp 196 797 4896
intro 4897
mp 2789 4895 4898
mp 225 4892 4899
imp 3717 89
imp 1909 196
imp 620 89
all 4903
imp 4904 89
imp 1914 4905
imp 4906 89
imp 4902 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
spec 4910 5 797
imp 553 3917
imp 620 3817
all 4915
imp 3927 3844
all 4917
all 4918
spec 564 117 797
spec 4919 17 4920
spec 4916 5 4921
spec 4914 1 4922
mp 350 4923 797
mp 560 4913 4924
intro 4925
mp 4912 797 4926
intro 4927
gen 4928
mp 352 797 4929
intro 4930
dne 4931
mp 4901 797 4932
intro 4933
gen 4934
mp 355 4900 4935
intro 4936
dne 4937
mp 573 797 4938
intro 4939
= 0 0
imp 196 4941
+ 1741 1
= 4943 17
imp 4944 89
imp 395 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 225 4950
imp 4951 89
imp 4942 4952
imp 4953 89
spec 571 0 797
intro 2797
mp 4942 797 4956
imp 225 2789
spec 194 0 797
spec 4958 1 4959
mp 225 4960 797
subst 1749 1 0 797 1842
mp 2788 4961 4962
intro 4963
dne 4964
intro 4965
mp 4951 4957 4966
intro 4967
mp 4954 4955 4968
intro 4969
mp 573 797 4970
intro 4971
mp 197 4940 4972
intro 4973
dne 4974
gen 4975
gen 4976
mp 575 4879 4977
intro 4978
spec 4958 17 4959
= 221 173
imp 4981 89
all 4982
imp 4983 89
imp 191 225
imp 4984 4985
spec 4240 198 4241
spec 4986 17 4987
spec 4244 1 4245
mp 107 4989 4894
mp 321 4988 4990
mp 345 797 797
intro 4992
intro 4993
mp 349 797 4994
intro 4995
dne 4996
mp 345 4991 4997
mp 366 4980 4998
mp 3937 4999 2812
intro 5000
dne 5001
intro 5002
mp 543 797 5003
spec 554 1 797
mp 350 5005 797
intro 5006
intro 5007
mp 557 5004 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
gen 5014
mp 565 4979 5015
intro 5016
+ 117 69
+ 0 70
= 5018 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
spec 448 1 797
spec 447 5 5027
+ 132 69
= 5029 5019
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
+ 132 70
= 5018 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
+ 132 153
+ 263 367
= 5045 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
+ 263 153
+ 17 367
= 5054 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
= 5045 5055
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5062 5069
imp 5053 5070
+ 263 483
= 5072 495
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 5072 486
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 493 5086
imp 5079 5087
all 5088
spec 481 1 797
spec 480 5 5090
spec 5089 17 5091
spec 5071 0 5092
+ 117 70
= 5029 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 438 5046
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5062 5108
spec 505 1 797
spec 504 17 5110
spec 5109 5 5111
+ 17 748
= 2146 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 5062
imp 1766 5121
= 367 689
imp 5123 89
all 5124
imp 5125 89
+ 117 699
= 5127 2254
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 493
imp 5126 5135
all 5136
spec 515 1 797
spec 514 117 5138
spec 5137 17 5139
spec 5122 5 5140
mp 525 797 797
intro 5142
intro 5143
mp 527 797 5144
intro 5145
dne 5146
mp 271 797 797
intro 5148
intro 5149
mp 524 5147 5150
intro 5151
dne 5152
mp 271 5141 5153
mp 460 5154 797
mp 5101 5112 5155
mp 5044 5093 5156
spec 518 1 797
spec 517 17 5158
mp 527 797 3670
intro 5160
dne 5161
mp 275 5159 5162
mp 5036 5157 5163
mp 5026 5028 5164
mp 250 797 5165
mp 271 797 5153
imp 768 275
imp 267 5168
all 5169
imp 5170 89
imp 1766 5171
imp 5172 89
imp 5173 89
imp 258 5174
mp 5173 797 797
intro 5176
intro 5177
mp 5175 797 5178
intro 5179
dne 5180
mp 5170 797 797
intro 5182
intro 5183
mp 5172 5181 5184
intro 5185
dne 5186
spec 5169 1 5187
+ 263 69
= 5189 5019
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
spec 447 117 5027
= 5189 5037
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
+ 689 153
= 5205 5046
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
= 5205 5055
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5062 5219
imp 5212 5220
+ 683 483
= 5222 495
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 5222 486
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 493 5236
imp 5229 5237
all 5238
spec 480 117 5090
spec 5239 17 5240
spec 5221 0 5241
+ 263 70
= 5029 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
spec 5109 117 5111
= 2552 816
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
+ 263 699
= 5259 2254
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 5062
imp 1790 5267
= 367 683
imp 5269 89
all 5270
imp 5271 89
imp 2279 493
imp 5272 5273
all 5274
spec 514 132 5138
spec 5275 17 5276
spec 5268 117 5277
mp 267 5278 797
+ 132 748
= 2146 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
= 2155 2254
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 2337
spec 2289 117 2290
spec 5295 17 5296
mp 5287 5297 797
mp 5258 5279 5298
mp 5250 5251 5299
mp 5204 5242 5300
mp 275 5159 797
mp 5036 5301 5302
mp 5196 5197 5303
mp 271 5188 5304
mp 267 5305 797
intro 5306
intro 5307
gen 5308
mp 530 5167 5309
intro 5310
mp 533 5166 5311
intro 5312
intro 5313
intro 5314
gen 5315
gen 5316
gen 5317
gen 5318
mp 542 5017 5319
intro 5320
+ 0 485
= 484 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
+ 17 1728
= 5330 439
imp 5331 89
all 5332
imp 5333 89
spec 5327 0 797
+ 5 1738
= 5336 5019
spec 5332 1 797
= 5330 1
= 153 1
+ 0 153
= 1 5341
= 5341 1
+ 0 890
spec 3 890 797
= 5341 2
refl 5019
law 5347
subst 5346 70 890 3875 5348
subst 5343 5344 890 5345 5349
subst 5342 5019 890 5350 5348
subst 5340 890 5019 5351 3875
= 1 153
refl 70
law 5354
subst 5353 70 5 797 5355
subst 622 70 5019 5352 5356
add0 5
law 5358
= 5330 25
refl 5336
law 5361
subst 5360 1738 0 1867 5362
subst 5339 1199 5 5359 5363
subst 5339 5 5019 5357 5364
mp 5337 5338 5365
intro 5366
mp 5334 5335 5367
intro 5368
mp 5329 797 5369
intro 5370
gen 5371
mp 235 797 5372
intro 5373
dne 5374
intro 5375
gen 5376
gen 5377
mp 519 5321 5378
intro 5379
= 2552 2147
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
= 5259 2156
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
+ 689 779
+ 263 687
= 5395 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
* 683 548
+ 263 5404
= 5405 2156
imp 5406 89
all 5407
imp 5408 89
spec 5401 69 797
* 689 69
+ 132 5411
+ 117 3058
= 5412 5413
spec 5407 70 797
= 5405 1
* 746 5
+ 132 5417
* 694 17
+ 263 5419
= 5420 1
+ 263 746
= 5422 1
= 2552 1
+ 117 3057
* 694 5
+ 132 5426
= 5427 1
* 1 3034
+ 5429 117
* 683 153
+ 132 5431
= 1 5432
= 5432 1
+ 117 5429
spec 3365 5429 3366
= 5432 133
= 5431 1
* 689 890
* 683 893
= 5440 1
* 1 746
* 5 694
= 5443 59
spec 1487 17 1488
refl 5442
law 5446
subst 5444 746 3034 5445 5447
* 3049 17
* 5 683
* 5450 1
* 5 828
= 5451 5452
spec 85 689 1318
spec 5453 17 5454
* 748 17
* 699 117
= 5457 1322
spec 1487 1 1488
refl 5456
law 5460
subst 5458 748 3049 5459 5461
= 1 5457
all 1559
spec 86 689 797
spec 5464 1 5465
spec 3062 17 5466
subst 5463 5456 5439 5467 5461
subst 5441 5456 5449 5462 5468
subst 5441 5449 5442 5455 5469
subst 5441 5442 5429 5448 5470
= 5431 828
refl 3058
law 5473
subst 5472 70 890 3875 5474
subst 5438 5439 5429 5471 5475
refl 5413
law 5477
subst 5437 3058 5429 5476 5478
subst 5434 5435 5430 5436 5479
subst 5433 5413 5430 5480 5478
= 5427 133
= 5426 1
* 117 683
* 5484 5
= 5485 1
* 17 3049
* 117 5450
= 5488 1
* 890 689
* 893 1
* 5 367
= 5491 5492
spec 85 17 1318
spec 5493 689 5494
* 70 689
* 153 683
= 5497 1304
refl 5496
law 5499
subst 5498 70 890 3875 5500
= 1 5497
* 483 1
* 132 59
= 5503 5504
all 5505
spec 86 17 797
spec 5506 1 5507
spec 3040 689 5508
subst 5502 5496 5487 5509 5500
subst 5489 5496 5490 5501 5510
subst 5489 5490 5429 5495 5511
* 117 699
= 5513 367
refl 3036
law 5515
subst 5514 748 3049 5459 5516
* 5484 1
* 117 828
= 5518 5519
spec 5506 689 5507
spec 5520 1 5521
subst 5486 3036 5487 5517 5522
subst 5486 5487 5429 5512 5523
= 5426 64
refl 3057
law 5526
subst 5525 746 3034 5445 5527
subst 5483 3035 5429 5524 5528
refl 5425
law 5530
subst 5482 3057 5429 5529 5531
subst 5428 5435 5430 5436 5532
subst 5428 5430 5413 5481 5533
+ 132 64
= 2552 5535
= 1 694
refl 746
law 5538
subst 5537 746 263 797 5539
refl 453
law 5541
subst 5536 263 746 5540 5542
subst 5424 5425 5413 5534 5543
subst 5423 453 5413 5544 797
+ 263 890
= 5420 5546
refl 5418
law 5548
subst 5547 746 263 797 5549
subst 5421 451 5413 5545 5550
* 5 3034
+ 5552 132
= 1 5420
+ 132 5552
spec 1590 5552 1591
= 5420 1588
= 5419 1
* 3034 5
* 5484 17
= 5560 1
* 5 689
* 17 5562
* 117 936
= 5564 1
* 952 689
* 1290 1
* 17 367
= 5567 5568
spec 3041 17 3042
spec 5569 689 5570
* 69 689
* 548 683
= 5573 1304
spec 3873 5 3874
refl 5572
law 5576
subst 5574 69 952 5575 5577
= 1 5573
* 548 1
* 117 70
= 5580 5581
spec 5506 5 5507
spec 5582 689 5583
subst 5579 5572 5563 5584 5577
subst 5565 5572 5566 5578 5585
subst 5565 5566 5552 5571 5586
* 17 721
* 117 814
= 5589 367
spec 1487 5 1488
refl 5588
law 5592
subst 5590 721 5562 5591 5593
spec 5520 5 5521
subst 5561 5588 5563 5594 5595
subst 5561 5563 5552 5587 5596
= 5419 890
refl 5417
law 5599
subst 5598 746 3034 5445 5600
subst 5558 5559 5552 5597 5601
subst 5557 5417 5552 5602 5549
subst 5421 5555 5553 5556 5603
subst 5554 5418 5553 5604 5549
= 5405 1588
= 5404 1
* 689 952
* 683 1290
= 5609 1
* 5 746
* 17 694
= 5612 70
refl 5611
law 5614
subst 5613 746 3034 5445 5615
* 5562 17
* 936 1
* 17 828
= 5618 5619
spec 3041 689 3042
spec 5620 17 5621
* 721 17
* 814 117
= 5624 1322
refl 5623
law 5626
subst 5625 721 5562 5591 5627
= 1 5624
* 814 1
* 683 70
= 5630 5631
spec 5464 5 5465
spec 5632 17 5633
subst 5629 5623 5608 5634 5627
subst 5610 5623 5617 5628 5635
subst 5610 5617 5611 5622 5636
subst 5610 5611 5552 5616 5637
= 5404 828
refl 5411
law 5640
subst 5639 69 952 5575 5641
subst 5607 5608 5552 5638 5642
refl 5412
law 5644
subst 5606 5411 5552 5643 5645
subst 5416 5555 5553 5556 5646
subst 5416 5553 5418 5605 5647
subst 5416 5418 5413 5551 5648
mp 5414 5415 5649
intro 5650
mp 5409 5410 5651
intro 5652
mp 5403 797 5653
intro 5654
gen 5655
mp 456 797 5656
intro 5657
dne 5658
mp 5394 797 5659
intro 5660
gen 5661
mp 459 797 5662
intro 5663
dne 5664
mp 5387 797 5665
intro 5666
gen 5667
mp 509 797 5668
intro 5669
dne 5670
intro 5671
intro 5672
gen 5673
gen 5674
gen 5675
gen 5676
mp 516 5380 5677
intro 5678
= 461 803
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
spec 5256 1 797
= 486 484
spec 5681 5 797
+ 132 719
= 1 5690
refl 484
law 5692
subst 5691 484 486 797 5693
mp 5688 5689 5694
intro 5695
mp 5683 5687 5696
intro 5697
mp 5258 797 5698
intro 5699
gen 5700
mp 489 797 5701
intro 5702
dne 5703
mp 5686 797 5704
intro 5705
gen 5706
mp 492 797 5707
intro 5708
dne 5709
intro 5710
gen 5711
gen 5712
gen 5713
mp 506 5679 5714
intro 5715
= 2174 5396
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
+ 680 865
+ 689 867
= 5724 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
* 680 138
+ 683 5733
= 5734 5396
imp 5735 89
all 5736
imp 5737 89
spec 5730 140 797
* 683 140
+ 689 5740
* 683 25
+ 132 5742
= 5741 5743
spec 5736 25 797
= 5734 1
+ 689 694
+ 5747 699
+ 683 2507
+ 5749 685
= 5750 1
+ 263 814
+ 5752 699
+ 689 777
+ 5754 685
= 5755 1
+ 5259 814
+ 689 685
+ 5758 777
= 5759 1
+ 2156 814
+ 263 779
+ 5762 777
= 5763 1
+ 936 132
+ 1304 5765
* 680 140
+ 263 5767
= 1 5768
= 5768 1
+ 1304 936
+ 132 5771
+ 1306 953
+ 263 5773
= 5774 1
+ 132 936
+ 1304 5776
+ 263 953
+ 1306 5778
+ 1306 1
= 5779 5780
spec 1590 936 1591
refl 5777
law 5783
subst 5781 5776 5765 5782 5784
+ 263 5780
+ 1306 1588
= 5786 5787
+ 689 8
+ 5 979
= 5789 5790
all 5791
spec 34 132 797
spec 5792 1304 5793
spec 5788 936 5794
subst 5775 5777 5766 5785 5795
= 5768 1588
= 5767 1
* 683 42
* 680 3292
= 5800 1
+ 828 814
+ 779 777
= 5803 1
+ 1304 814
+ 1306 777
= 5806 5780
refl 5805
law 5808
subst 5807 814 936 1181 5809
= 5803 2595
refl 5802
law 5812
subst 5811 828 1304 1324 5813
subst 5804 5805 5771 5810 5814
* 680 8
+ 779 687
= 5816 5817
spec 1582 1 1583
spec 5818 17 5819
subst 5801 5802 5771 5815 5820
= 5767 687
spec 3621 1 3622
refl 5742
law 5824
subst 5822 25 42 5823 5825
subst 5798 5799 5771 5821 5826
refl 5743
law 5828
subst 5797 5742 5771 5827 5829
subst 5770 5772 5766 5796 5830
subst 5769 5743 5766 5831 5829
+ 1304 132
+ 5833 936
+ 1306 263
+ 5835 953
= 5836 1
+ 5835 1
= 5838 5787
+ 3029 5
+ 5840 1
+ 3029 8
= 5841 5842
all 5843
spec 23 1304 797
spec 5844 132 5845
spec 5839 936 5846
subst 5837 5777 5766 5785 5847
+ 5833 814
+ 5835 777
= 5850 5838
refl 5849
law 5852
subst 5851 814 936 1181 5853
= 5763 2595
= 5762 1
+ 132 1304
spec 1590 1304 1591
= 5762 1588
refl 2156
law 5860
subst 5859 828 1304 1324 5861
subst 5856 5857 5833 5858 5862
refl 5761
law 5864
subst 5855 2156 5833 5863 5865
subst 5764 5849 5834 5854 5866
subst 5764 5834 5766 5848 5867
subst 5764 5766 5743 5832 5868
= 5759 2595
refl 5757
law 5871
subst 5870 5259 2156 797 5872
subst 5760 5761 5743 5869 5873
+ 5450 938
= 1 5759
+ 5450 263
+ 5877 936
+ 3427 689
+ 5879 953
= 5880 1
+ 5450 974
+ 3427 976
+ 3427 1
= 5883 5884
refl 5882
law 5886
subst 5885 974 938 983 5887
+ 5879 1
+ 3427 979
= 5889 5890
+ 3435 5
+ 5892 1
+ 3435 8
= 5893 5894
all 5895
spec 23 5450 797
spec 5896 263 5897
spec 5891 936 5898
subst 5881 5882 5875 5888 5899
+ 5877 814
+ 5879 777
= 5902 5889
refl 5901
law 5904
subst 5903 814 936 1181 5905
= 5758 1
+ 263 5450
spec 981 5450 982
= 5758 979
spec 1179 5 1180
refl 5259
law 5912
subst 5910 699 5450 5911 5913
subst 5907 5908 5877 5909 5914
subst 5870 5259 5877 5915 5872
subst 5760 5901 5878 5906 5916
subst 5760 5878 5875 5900 5917
subst 5876 5757 5875 5918 5872
+ 938 5450
+ 1226 3427
= 5921 1
+ 936 5877
+ 953 5884
+ 3427 1070
= 5924 5925
spec 1086 5450 1087
spec 5926 263 5927
+ 936 5908
+ 689 3427
+ 953 5930
= 5931 1070
refl 5929
law 5933
subst 5932 5908 5877 5909 5934
spec 1264 5450 1270
subst 5922 5929 5923 5935 5936
subst 5922 5923 5875 5928 5937
+ 938 699
+ 1226 685
= 5940 1262
refl 5939
law 5942
subst 5941 699 5450 5911 5943
+ 1 685
= 5755 5945
= 5754 1
= 5754 979
refl 5752
law 5949
subst 5948 814 936 1181 5950
subst 5947 974 938 983 5951
refl 5753
law 5953
subst 5946 5752 938 5952 5954
subst 5756 5939 5920 5944 5955
subst 5756 5920 5875 5938 5956
subst 5756 5875 5757 5919 5957
subst 5756 5757 5743 5874 5958
= 5750 5945
refl 5748
law 5961
subst 5960 5747 5752 797 5962
subst 5751 5753 5743 5959 5963
+ 5484 689
+ 5450 5965
= 1 5750
+ 5965 5450
* 132 680
+ 5969 683
+ 5970 3427
= 5971 1
+ 5450 689
+ 5484 5973
+ 5969 5884
+ 5969 1
+ 3427 5976
= 5975 5977
* 263 840
+ 5979 8
+ 5979 1
+ 5 5981
= 5980 5982
all 5983
spec 34 5484 797
spec 5984 5450 5985
spec 5978 689 5986
+ 689 5450
+ 5484 5988
+ 683 3427
+ 5969 5990
= 5991 5976
spec 3252 5450 3253
refl 5989
law 5994
subst 5992 5988 5973 5993 5995
+ 5970 1
+ 5969 991
= 5997 5998
+ 5979 5
+ 6000 1
= 6001 5980
all 6002
spec 23 5484 797
spec 6003 689 6004
spec 5999 5450 6005
subst 5972 5989 5974 5996 6006
subst 5972 5974 5966 5987 6007
+ 5965 699
+ 5970 685
= 6010 5997
refl 6009
law 6012
subst 6011 699 5450 5911 6013
= 5749 1
+ 689 5484
spec 3252 5484 3253
= 5749 991
spec 1179 117 1180
refl 5747
law 6020
subst 6018 694 5484 6019 6021
subst 6015 6016 5965 6017 6022
subst 5960 5747 5965 6023 5962
subst 5751 6009 5968 6014 6024
subst 5751 5968 5966 6008 6025
subst 5967 5748 5966 6026 5962
+ 5450 5484
+ 689 6028
+ 3427 5969
+ 683 6030
= 6031 1
+ 5450 6016
+ 683 5969
+ 3427 6034
= 6035 5884
refl 6033
law 6037
subst 6036 6016 5965 6017 6038
+ 683 5884
+ 3427 991
= 6040 6041
spec 3265 5450 3266
spec 6042 5484 6043
subst 6032 6033 5966 6039 6044
= 5734 991
= 5733 1
* 683 3292
* 680 3294
= 6049 1
+ 699 694
+ 685 2507
= 6052 1
+ 5450 694
+ 3427 2507
= 6055 5884
refl 6054
law 6057
subst 6056 694 5484 6019 6058
+ 1 2507
= 6052 6060
refl 6051
law 6062
subst 6061 699 5450 5911 6063
subst 6053 6054 6028 6059 6064
* 680 25
+ 685 687
= 6066 6067
spec 1582 5 1583
spec 6068 117 6069
subst 6050 6051 6028 6065 6070
= 5733 687
refl 5740
law 6073
subst 6072 140 3292 3367 6074
subst 6047 6048 6028 6071 6075
refl 5741
law 6077
subst 6046 5740 6028 6076 6078
subst 5746 6029 5966 6045 6079
subst 5746 5966 5748 6027 6080
subst 5746 5748 5743 5964 6081
mp 5744 5745 6082
intro 6083
mp 5738 5739 6084
intro 6085
mp 5732 797 6086
intro 6087
gen 6088
mp 5390 797 6089
intro 6090
dne 6091
mp 5723 797 6092
intro 6093
gen 6094
mp 5393 797 6095
intro 6096
dne 6097
mp 2163 797 6098
intro 6099
gen 6100
mp 456 797 6101
intro 6102
dne 6103
mp 2154 797 6104
intro 6105
gen 6106
mp 459 797 6107
intro 6108
dne 6109
intro 6110
intro 6111
gen 6112
gen 6113
gen 6114
gen 6115
mp 482 5716 6116
intro 6117
+ 117 151
= 485 6119
imp 6120 89
all 6121
imp 6122 89
= 485 151
imp 6124 89
all 6125
imp 6126 89
= 452 5
imp 6128 89
all 6129
imp 6130 89
+ 132 5
= 452 6132
imp 6133 89
all 6134
imp 6135 89
= 452 132
imp 6137 89
all 6138
imp 6139 89
imp 6136 6140
imp 6131 6141
= 748 5
imp 6143 89
all 6144
imp 6145 89
= 748 18
imp 6147 89
all 6148
imp 6149 89
= 748 17
imp 6151 89
all 6152
imp 6153 89
imp 6150 6154
imp 6146 6155
all 6156
spec 436 117 797
spec 6157 17 6158
spec 6142 153 6159
= 153 153
spec 6125 5 797
refl 153
law 6163
mp 6161 6162 6164
intro 6165
mp 6127 6160 6166
= 367 438
spec 6121 1 797
= 483 1
= 1 6119
refl 438
law 6172
subst 6171 438 439 797 6173
+ 0 483
= 1 6175
= 6175 1
+ 0 1322
spec 3 1322 797
= 6175 2
= 485 2842
spec 66 117 797
spec 6181 1 6182
refl 439
law 6184
subst 6180 367 1322 6183 6185
subst 6177 6178 1322 6179 6186
subst 6176 439 1322 6187 6185
subst 6170 1322 439 6188 6183
subst 6170 439 438 6174 6189
mp 6168 6169 6190
intro 6191
mp 6123 6167 6192
mp 510 797 6193
intro 6194
gen 6195
mp 442 797 6196
intro 6197
dne 6198
mp 419 797 6199
intro 6200
gen 6201
mp 445 797 6202
intro 6203
dne 6204
intro 6205
gen 6206
gen 6207
mp 449 6118 6208
intro 6209
+ 5 17
= 367 6211
imp 6212 89
all 6213
imp 6214 89
= 485 17
imp 6216 89
all 6217
imp 6218 89
= 485 18
imp 6220 89
all 6221
imp 6222 89
= 485 5
imp 6224 89
all 6225
imp 6226 89
imp 6223 6227
imp 6219 6228
= 452 17
imp 6230 89
all 6231
imp 6232 89
= 452 18
imp 6234 89
all 6235
imp 6236 89
imp 6237 6131
imp 6233 6238
all 6239
spec 431 17 797
spec 6240 1 6241
spec 6229 5 6242
mp 427 6243 797
spec 1382 1 1383
subst 6227 8 13 6245 797
mp 6215 6244 6246
intro 6247
intro 6248
gen 6249
gen 6250
gen 6251
mp 437 6210 6252
intro 6253
+ 117 17
= 485 6255
imp 6256 89
all 6257
= 452 117
imp 6259 89
all 6260
imp 6261 89
+ 132 117
+ 6263 1
= 6264 132
imp 6265 89
all 6266
imp 6267 89
spec 97 132 797
subst 6146 0 17 2812 6269
intro 6270
+ 117 132
+ 6272 1
+ 0 132
= 6273 6274
imp 6275 89
all 6276
imp 6277 89
+ 6132 1
= 6279 1849
imp 6280 89
all 6281
imp 6282 89
= 133 0
imp 6284 89
all 6285
imp 6286 89
imp 6283 6287
+ 263 5
+ 6289 1
= 6290 18
imp 6291 89
all 6292
imp 6293 89
= 1588 17
imp 6295 89
all 6296
imp 6297 89
imp 6294 6298
all 6299
spec 171 17 797
spec 6300 0 6301
spec 6288 117 6302
= 6264 6274
imp 6304 89
all 6305
imp 6306 89
= 6273 6263
imp 6308 89
all 6309
imp 6310 89
+ 132 263
+ 6312 1
+ 263 132
= 6313 6314
imp 6315 89
all 6316
imp 6317 89
+ 6314 1
= 6319 5
imp 6320 89
all 6321
imp 6322 89
= 6313 5
imp 6324 89
all 6325
imp 6326 89
imp 6323 6327
imp 6318 6328
+ 0 117
+ 263 689
+ 6331 1
= 6332 17
imp 6333 89
all 6334
imp 6335 89
= 6332 5
imp 6337 89
all 6338
imp 6339 89
imp 113 6340
imp 6336 6341
all 6342
+ 17 117
spec 130 6344 797
spec 6343 6255 6345
spec 6329 6330 6346
= 6344 6255
= 6272 1
imp 6349 6327
spec 115 6344 797
spec 6350 6255 6351
= 1 6263
spec 3365 17 3366
refl 6255
law 6355
subst 6353 6255 6344 6354 6356
mp 6348 6352 6357
mp 6311 6347 6358
= 133 6274
imp 6360 89
all 6361
imp 6362 89
= 6319 263
imp 6364 89
all 6365
imp 6366 89
= 1588 5
imp 6368 89
all 6369
imp 6370 89
imp 6371 6323
imp 6367 6372
+ 689 263
+ 6374 1
= 6375 17
imp 6376 89
all 6377
imp 6378 89
= 6375 5
imp 6380 89
all 6381
imp 6382 89
imp 113 6383
imp 6379 6384
all 6385
spec 130 6255 797
spec 6386 117 6387
spec 6373 6330 6388
mp 6268 6389 797
= 117 6330
= 132 1
imp 6392 6371
spec 115 117 797
spec 6393 6330 6394
= 1 6274
spec 3 117 797
refl 6330
law 6398
subst 6396 6330 117 6397 6399
mp 6391 6395 6400
mp 6363 6390 6401
mp 6307 6359 6402
mp 6278 6303 6403
mp 1694 1833 6404
mp 360 6271 6405
intro 6406
= 4042 132
imp 6408 89
all 6409
imp 6410 89
= 6264 450
imp 6412 89
all 6413
imp 6414 89
= 6319 746
imp 6416 89
all 6417
imp 6418 89
+ 746 1
= 6420 5
imp 6421 89
all 6422
imp 6423 89
imp 6424 6323
imp 6419 6425
spec 6386 485 6387
spec 6426 117 6427
= 6255 485
= 6263 1
imp 6430 6323
spec 115 6255 797
spec 6431 485 6432
= 1 450
refl 485
law 6435
subst 6434 485 6255 797 6436
mp 6429 6433 6437
mp 6415 6428 6438
= 3806 132
imp 6440 89
all 6441
imp 6442 89
= 4042 719
imp 6444 89
all 6445
imp 6446 89
= 6420 718
imp 6448 89
all 6449
imp 6450 89
+ 718 1
= 6452 5
imp 6453 89
all 6454
imp 6455 89
imp 6456 6424
imp 6451 6457
+ 694 1
= 6459 17
imp 6460 89
all 6461
imp 6462 89
= 6459 5
imp 6464 89
all 6465
imp 6466 89
imp 113 6467
imp 6463 6468
all 6469
spec 130 485 797
spec 6470 483 6471
spec 6458 117 6472
= 979 689
imp 6474 89
all 6475
imp 6476 89
= 6420 721
imp 6478 89
all 6479
imp 6480 89
imp 113 6481
imp 6477 6482
= 991 683
imp 6484 89
all 6485
imp 6486 89
+ 814 1
= 6488 699
imp 6489 89
all 6490
imp 6491 89
imp 113 6492
imp 6487 6493
all 6494
= 3262 117
imp 6496 89
all 6497
imp 6498 89
+ 685 1
= 6500 153
imp 6501 89
all 6502
imp 6503 89
imp 113 6504
imp 6499 6505
all 6506
all 6507
spec 162 132 797
spec 6508 132 6509
spec 6495 1 6510
spec 6483 5 6511
spec 102 132 797
mp 1658 6512 6513
mp 209 6514 4865
mp 6447 6473 6515
= 483 117
= 719 1
imp 6518 6456
spec 115 483 797
spec 6519 117 6520
mp 6517 6521 797
mp 6443 6516 6522
mp 6411 6439 6523
mp 6268 6407 6524
mp 6262 797 6525
intro 6526
= 748 132
imp 6528 89
all 6529
imp 6530 89
spec 6529 1 797
= 803 6263
+ 1 721
= 6534 3364
= 721 132
imp 6535 6536
+ 1 814
= 6538 13
= 814 5
imp 6539 6540
all 6541
spec 46 452 797
spec 6542 117 6543
spec 6537 132 6544
= 2146 1
+ 719 452
+ 718 721
= 6548 1
* 263 25
* 689 140
= 6551 1
= 6551 748
refl 6550
law 6554
subst 6553 25 5 797 6555
subst 6552 450 6263 797 6556
= 1 6551
* 689 118
+ 718 748
= 6559 6560
* 683 8
+ 699 828
= 6562 6563
all 6564
spec 74 263 797
spec 6565 17 6566
spec 6561 1 6567
subst 6558 6550 6547 6568 6555
subst 6549 6550 6263 6557 6569
= 2146 6534
= 1 718
refl 719
law 6573
subst 6572 719 132 797 6574
refl 803
law 6576
subst 6571 132 719 6575 6577
subst 6546 6547 6263 6570 6578
mp 6533 6545 6579
mp 6259 6532 6580
intro 6581
mp 6531 797 6582
intro 6583
gen 6584
mp 112 797 6585
intro 6586
dne 6587
mp 6262 797 6588
intro 6589
mp 205 6527 6590
intro 6591
dne 6592
mp 6262 797 6593
intro 6594
gen 6595
mp 6258 797 6596
intro 6597
dne 6598
mp 6219 797 6599
intro 6600
gen 6601
mp 418 797 6602
intro 6603
dne 6604
intro 6605
intro 6606
gen 6607
gen 6608
gen 6609
mp 432 6254 6610
intro 6611
+ 17 51
+ 6613 1
= 6614 1194
imp 6615 89
all 6616
imp 6617 89
= 6279 18
imp 6619 89
all 6620
imp 6621 89
= 133 17
imp 6623 89
all 6624
imp 6625 89
imp 6622 6626
all 6627
spec 171 5 797
spec 6628 1 6629
spec 169 51 6630
= 174 1194
imp 6632 89
all 6633
imp 6634 89
= 6614 173
imp 6636 89
all 6637
imp 6638 89
+ 117 51
+ 6640 1
= 6641 323
imp 6642 89
all 6643
imp 6644 89
= 6641 5
imp 6646 89
all 6647
imp 6648 89
imp 2113 6649
imp 6645 6650
+ 132 51
+ 6652 1
= 6653 17
imp 6654 89
all 6655
imp 6656 89
= 6653 5
imp 6658 89
all 6659
imp 6660 89
imp 113 6661
imp 6657 6662
all 6663
spec 130 1194 797
spec 6664 6 6665
spec 6651 1191 6666
= 1194 6
= 6613 1
imp 6669 6649
spec 115 1194 797
spec 6670 6 6671
= 1 173
= 173 1
spec 1382 51 1383
= 1 6613
+ 17 0
s 6677
= 6678 198
refl 1200
law 6680
subst 6679 1199 5 5359 6681
addS 5 0
law 6683
subst 6669 1200 6 6682 6684
refl 1194
law 6686
subst 6676 1194 6 6685 6687
subst 6674 1194 1020 6675 6688
refl 6
law 6690
subst 6673 6 1020 6689 6691
subst 6669 1020 6 6692 6675
mp 6668 6672 6693
mp 6639 6667 6694
= 7 1194
imp 6696 89
all 6697
imp 6698 89
imp 191 2113
imp 4296 6700
spec 2126 198 2127
spec 6701 1191 6702
mp 178 6703 797
= 198 1191
imp 1190 191
spec 115 198 797
spec 6706 1191 6707
subst 1195 1191 221 1193 1211
subst 1190 221 1191 6709 1213
mp 6705 6708 6710
mp 6699 6704 6711
mp 6635 6695 6712
mp 6618 6631 6713
intro 6714
gen 6715
gen 6716
mp 415 6612 6717
intro 6718
imp 379 89
all 6720
imp 6721 89
imp 3802 89
all 6723
imp 6724 89
spec 6723 1 797
imp 553 3802
imp 620 3830
all 6728
imp 3927 3857
all 6730
all 6731
spec 383 117 797
spec 6732 17 6733
spec 6729 5 6734
spec 6727 1 6735
mp 350 6736 797
mp 379 6726 6737
intro 6738
mp 6725 797 6739
intro 6740
gen 6741
mp 352 797 6742
intro 6743
dne 6744
mp 6722 797 6745
intro 6746
gen 6747
mp 355 4900 6748
intro 6749
dne 6750
mp 410 797 6751
intro 6752
= 5 5
imp 196 6754
+ 59 17
= 6756 17
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 191 6761
imp 6762 89
imp 225 6763
imp 6764 89
imp 6755 6765
imp 6766 89
spec 408 5 797
refl 5
law 6769
intro 6770
mp 6755 797 6771
mp 6764 6772 4966
intro 6773
mp 6767 6768 6774
intro 6775
mp 410 797 6776
intro 6777
mp 197 6753 6778
intro 6779
dne 6780
gen 6781
gen 6782
mp 412 6719 6783
intro 6784
mp 362 797 5003
mp 345 797 4997
spec 370 5 797
mp 349 797 3955
intro 6789
dne 6790
mp 347 6788 6791
intro 6792
mp 372 6787 6793
intro 6794
intro 6795
mp 376 6786 6796
intro 6797
intro 6798
gen 6799
gen 6800
gen 6801
gen 6802
mp 384 6785 6803
intro 6804
spec 316 1 797
mp 225 6806 797
imp 3711 89
all 6808
imp 6809 89
imp 3724 89
all 6811
imp 6812 89
subst 386 5 198 797 6770
= 7 173
imp 6815 89
all 6816
imp 6817 89
+ 4316 5
= 6819 132
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6818 6824
imp 6825 89
imp 6826 89
all 6827
spec 340 1 797
spec 339 17 6829
= 7 579
imp 6831 89
all 6832
imp 6833 89
+ 4328 1
= 6835 263
imp 6836 89
imp 6834 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 7 581
imp 6846 89
all 6847
imp 6848 89
+ 586 1
= 6850 689
imp 6851 89
imp 6849 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
spec 6858 1 797
= 174 323
imp 6862 89
all 6863
imp 6864 89
imp 6865 6821
imp 6866 89
spec 6840 5 797
mp 6865 797 797
mp 6820 6869 797
intro 6870
mp 6867 6868 6871
intro 6872
mp 6842 6861 6873
intro 6874
mp 6860 797 6875
intro 6876
gen 6877
mp 6822 797 6878
intro 6879
dne 6880
intro 6881
mp 6823 797 797
intro 6883
intro 6884
mp 6825 797 6885
intro 6886
dne 6887
mp 6823 6882 6888
intro 6889
mp 6818 797 797
intro 6891
intro 6892
mp 6825 797 6893
intro 6894
dne 6895
mp 6818 6890 6896
intro 6897
mp 6826 6898 797
mp 6845 797 6899
intro 6900
gen 6901
mp 6828 6830 6902
intro 6903
dne 6904
subst 6813 198 5 6814 6905
mp 6810 797 6906
intro 6907
gen 6908
mp 201 6807 6909
intro 6910
dne 6911
intro 6912
gen 6913
gen 6914
mp 359 6805 6915
intro 6916
= 329 173
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 327 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 339 6927
all 6928
= 6819 0
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6818 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
ind 339
+ 58 0
= 6941 0
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 321 6946
imp 6947 89
spec 6937 0 797
spec 321 1 797
mp 321 797 6950
* 198 0
+ 6952 0
= 6953 0
spec 6943 0 797
* 6 0
+ 6956 0
= 6957 1
mul0 198
law 6959
add0 6952
law 6961
subst 6958 6952 0 6960 6962
mp 6954 6955 6963
intro 6964
mp 6945 6951 6965
intro 6966
mp 6948 6949 6967
intro 6968
mp 6939 6940 6969
+ 589 5
= 6971 323
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6834 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
mp 333 797 797
intro 6982
intro 6983
mp 335 797 6984
intro 6985
dne 6986
* 581 1
+ 6988 5
= 6989 579
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6849 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
= 6 323
imp 7000 89
s 173
+ 7002 1
= 7003 579
imp 7004 89
all 7005
imp 7006 89
+ 589 173
= 7008 323
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
spec 6997 6 797
= 174 579
imp 7017 89
all 7018
imp 7019 89
imp 6674 89
s 323
+ 7022 1
= 7023 5
imp 7024 89
all 7025
imp 7026 89
imp 7021 7027
imp 2113 7028
spec 215 6 797
spec 7029 323 7030
mp 7020 7031 797
mp 7001 7032 797
mp 7007 797 7033
+ 328 6
= 7035 173
spec 7010 1 797
+ 586 173
= 7038 1
s 329
+ 586 17
s 7041
= 7042 198
refl 7040
law 7044
subst 7043 329 17 797 7045
addS 328 5
law 7047
subst 7039 7040 173 7046 7048
mp 7036 7037 7049
intro 7050
mp 7012 7034 7051
intro 7052
mp 7015 7016 7053
intro 7054
mp 6999 797 7055
intro 7056
+ 589 0
= 7058 323
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 4235 7063
imp 7064 89
spec 6997 0 797
spec 321 117 797
mp 4235 797 7067
* 323 198
+ 7069 0
= 7070 173
spec 7060 198 797
+ 4744 0
= 7073 1
+ 328 323
= 4587 1
+ 64 1
+ 64 173
= 7077 7078
= 1 579
subst 6673 6 323 797 6691
refl 323
law 7082
subst 7080 323 6 7081 7083
+ 58 6
refl 7085
law 7086
subst 7079 6 323 7084 7087
subst 7076 7035 173 7049 7088
mulS 323 1
law 7090
add0 7069
law 7092
subst 7074 7069 7075 7091 7093
subst 7074 7075 173 7089 7094
mp 7071 7072 7095
intro 7096
mp 7062 7068 7097
intro 7098
mp 7065 7066 7099
intro 7100
mp 6999 797 7101
intro 7102
mp 7001 7057 7103
intro 7104
dne 7105
mp 6999 797 7106
intro 7107
gen 7108
mp 332 6987 7109
intro 7110
dne 7111
intro 7112
mp 327 797 797
intro 7114
intro 7115
mp 335 797 7116
intro 7117
dne 7118
mp 327 7113 7119
mp 6981 797 7120
intro 7121
gen 7122
mp 338 797 7123
intro 7124
dne 7125
intro 7126
gen 7127
mp 6929 6970 7128
gen 7129
mp 341 6917 7130
intro 7131
gen 4990
mp 322 7132 7133
intro 7134
spec 203 1 797
mp 197 7136 4964
intro 7137
gen 7138
mp 317 7135 7139
intro 7140
spec 97 1 797
mp 97 797 7142
spec 92 1 797
mp 92 797 7144
intro 797
intro 7146
gen 7147
mp 308 7145 7148
intro 7149
mp 311 7143 7150
intro 7151
gen 7152
mp 315 7141 7153
intro 7154
spec 219 1 797
spec 218 0 7156
mp 303 7157 797
mp 107 7158 4894
intro 7159
gen 7160
mp 305 7155 7161
intro 7162
imp 275 622
imp 427 7164
spec 253 5 797
spec 7165 1 7166
mp 290 797 797
intro 7168
intro 7169
mp 292 797 7170
intro 7171
dne 7172
mp 287 797 797
intro 7174
intro 7175
mp 289 7173 7176
intro 7177
dne 7178
spec 286 5 7179
mp 258 797 797
intro 7181
intro 7182
mp 283 797 7183
intro 7184
dne 7185
mp 258 7180 7186
mp 262 797 797
intro 7188
intro 7189
mp 280 3680 7190
intro 7191
dne 7192
mp 262 7187 7193
mp 236 7167 7194
mp 292 797 5150
intro 7196
dne 7197
mp 271 3687 7198
mp 289 7173 3670
intro 7200
dne 7201
mp 275 7199 7202
mp 250 7195 7203
intro 7204
intro 7205
gen 7206
gen 7207
gen 7208
gen 7209
mp 299 7163 7210
intro 7211
imp 385 89
imp 4861 622
imp 126 7214
spec 219 5 797
spec 7215 1 7216
imp 197 126
imp 427 7218
spec 239 5 797
spec 7219 1 7220
mp 236 7221 797
mp 197 7222 797
mp 113 7217 7223
spec 239 1 797
spec 238 5 7225
mp 250 7226 797
mp 7213 7227 797
mp 209 7224 7228
mp 109 797 7229
intro 7230
subst 386 5 0 797 6770
subst 109 0 5 7232 797
intro 7233
= 48 17
imp 7235 89
all 7236
imp 7237 89
spec 245 5 797
subst 275 1 0 797 797
mp 7238 7239 7240
mp 385 7234 7241
subst 1749 1 5 7242 1842
mp 109 797 7243
intro 7244
mp 197 7231 7245
intro 7246
dne 7247
mp 109 797 7248
intro 7249
subst 622 0 1 4962 797
intro 7251
spec 245 1 797
subst 250 5 0 797 797
mp 244 7253 7254
mp 196 7252 7255
mp 109 797 7256
intro 7257
mp 7213 7250 7258
intro 7259
dne 7260
intro 7261
intro 7262
gen 7263
gen 7264
mp 254 7212 7265
intro 7266
spec 49 1 797
= 1 3973
refl 48
law 7270
subst 7269 48 5 797 7271
subst 622 48 0 7268 7272
mp 385 797 7273
intro 7274
gen 7275
mp 243 797 7276
intro 7277
dne 7278
intro 7279
gen 7280
mp 246 7267 7281
intro 7282
= 3704 17
imp 7284 89
all 7285
imp 7286 89
= 118 153
imp 7288 89
all 7289
imp 7290 89
= 133 151
imp 7292 89
all 7293
imp 7294 89
= 152 5
imp 7296 89
all 7297
imp 7298 89
= 133 5
imp 7300 89
all 7301
imp 7302 89
imp 7299 7303
imp 7295 7304
imp 113 6371
imp 6298 7306
all 7307
spec 130 17 797
spec 7308 70 7309
spec 7305 5 7310
= 133 483
imp 7312 89
all 7313
imp 7314 89
imp 225 7315
spec 231 17 797
spec 7316 1 7317
mp 225 7318 4899
mp 7291 7311 7319
imp 5340 7299
spec 115 70 797
spec 7321 5 7322
mp 233 7323 797
mp 7287 7320 7324
intro 7325
= 153 367
subst 7327 1 0 797 5355
subst 5340 1738 0 1867 7328
subst 622 70 0 7329 5356
mp 385 797 7330
intro 7331
mp 197 7326 7332
mp 122 797 7333
intro 7334
gen 7335
mp 235 797 7336
intro 7337
dne 7338
intro 7339
intro 7340
gen 7341
gen 7342
mp 240 7283 7343
intro 7344
+ 1729 1
= 7346 69
imp 7347 89
all 7348
imp 7349 89
= 25 1729
imp 7351 89
all 7352
imp 7353 89
= 118 1716
imp 7355 89
all 7356
imp 7357 89
+ 1716 1
= 7359 5
imp 7360 89
all 7361
imp 7362 89
imp 7363 126
imp 7358 7364
imp 113 7303
imp 6626 7366
all 7367
spec 130 5 797
spec 7368 1739 7369
spec 7365 59 7370
= 5 1739
spec 4867 1739 4868
= 1 1729
refl 1739
law 7375
subst 7374 1739 5 1881 7376
mp 7372 7373 7377
mp 7354 7371 7378
= 25 17
imp 7380 89
all 7381
imp 7382 89
= 7359 153
imp 7384 89
all 7385
imp 7386 89
imp 225 7387
imp 1649 7388
= 152 483
imp 7390 89
all 7391
imp 7392 89
imp 113 7393
imp 1653 7394
all 7395
= 3806 153
imp 7397 89
all 7398
imp 7399 89
imp 113 7400
imp 4283 7401
all 7402
all 7403
spec 162 5 797
spec 7404 5 7405
spec 7396 51 7406
spec 7389 1 7407
spec 102 5 797
mp 7383 7408 7409
mp 225 7410 797
mp 7350 7379 7411
intro 7412
gen 7413
gen 7414
mp 232 7345 7415
intro 7416
= 174 17
imp 7418 89
all 7419
imp 7420 89
spec 186 5 797
= 601 17
imp 7423 89
all 7424
imp 7425 89
imp 113 2113
imp 7426 7427
spec 2126 1 2127
spec 7428 5 7429
imp 623 2113
imp 126 7431
spec 215 5 797
spec 7432 1 7433
mp 113 7434 797
mp 192 7435 797
mp 191 7430 7436
mp 209 7437 797
mp 7421 7422 7438
intro 7439
dne 7440
intro 7441
intro 7442
gen 7443
gen 7444
mp 220 7417 7445
intro 7446
mp 197 7136 797
= 580 117
imp 7449 89
all 7450
imp 7451 89
spec 7450 1 797
+ 579 5
= 7454 1
= 1 138
refl 140
law 7457
subst 7456 140 17 797 7458
subst 361 17 140 7459 1836
= 7454 133
+ 51 3620
+ 117 198
+ 132 6
= 1 7464
= 7464 1
+ 117 221
+ 132 1020
= 7468 1
+ 51 118
+ 51 6132
= 7471 221
spec 3365 1 3366
refl 7470
law 7474
subst 7472 118 3620 7473 7475
+ 132 221
+ 51 133
= 7477 7478
+ 263 8
+ 5 1588
= 7480 7481
all 7482
spec 34 117 797
spec 7483 51 7484
spec 7479 1 7485
subst 7469 7470 7462 7476 7486
= 7464 133
refl 7463
law 7489
subst 7488 198 221 1213 7490
subst 7466 7467 7462 7487 7491
subst 7465 7463 7462 7492 7490
+ 51 117
+ 7494 1
+ 51 132
+ 7496 5
= 7497 1
+ 7496 1
= 7499 7478
+ 1020 1
+ 51 8
= 7501 7502
all 7503
spec 23 51 797
spec 7504 117 7505
spec 7500 1 7506
subst 7498 7470 7462 7476 7507
= 7454 13
= 579 1
spec 3365 51 3366
= 1 6652
= 6652 1
s 3753
+ 132 0
s 7515
= 7516 198
refl 7514
law 7518
subst 7517 3753 117 3755 7519
addS 117 0
law 7521
subst 7513 7514 323 7520 7522
refl 6640
law 7524
subst 7512 6640 323 7523 7525
subst 7510 6640 7494 7511 7526
refl 601
law 7528
subst 7509 323 7494 7527 7529
subst 7455 7495 7462 7508 7530
subst 7455 7462 7463 7493 7531
subst 7461 198 5 6814 7532
subst 7455 140 17 7460 7533
mp 7423 7453 7534
intro 7535
mp 7452 797 7536
intro 7537
gen 7538
mp 201 7448 7539
intro 7540
dne 7541
mp 7426 797 7542
intro 7543
= 117 118
= 1 3753
add0 17
law 7547
refl 6677
law 7549
subst 7546 6677 17 7548 7550
subst 7545 0 1 4962 7551
subst 4028 25 5 797 7552
mp 37 797 7553
intro 7554
dne 7555
mp 7426 797 7556
intro 7557
mp 197 7544 7558
intro 7559
dne 7560
mp 7426 797 7561
intro 7562
gen 7563
mp 112 797 7564
intro 7565
dne 7566
intro 7567
intro 7568
gen 7569
gen 7570
mp 216 7447 7571
intro 7572
imp 191 89
= 8 173
imp 7575 89
all 7576
imp 7577 89
imp 7574 7578
all 7579
imp 211 7580
all 7581
imp 107 89
imp 7583 303
all 7584
ind 211
mp 107 797 4894
intro 7587
dne 7588
intro 7589
gen 7590
mp 7585 7586 7591
= 25 323
imp 7593 89
all 7594
imp 7595 89
= 8 579
imp 7597 89
all 7598
imp 7599 89
spec 180 1 797
spec 179 17 7601
imp 7303 89
imp 7603 4305
spec 7604 1 797
imp 7303 4263
spec 180 17 797
spec 7606 1 7607
mp 126 7608 797
subst 2123 198 5 6814 7609
mp 7426 797 7610
intro 7611
mp 4857 7605 7612
mp 4861 7602 7613
subst 7600 198 5 6814 7614
mp 7596 797 7615
intro 7616
gen 7617
mp 201 7448 7618
intro 7619
dne 7620
mp 7578 797 7621
intro 7622
= 8 323
imp 7624 89
all 7625
imp 7626 89
spec 107 6 797
subst 7627 0 1 4962 7628
mp 7578 797 7629
intro 7630
mp 197 7623 7631
intro 7632
dne 7633
intro 7634
gen 7635
intro 7636
gen 7637
mp 7582 7592 7638
mp 212 7573 7639
intro 7640
= 198 0
imp 7642 89
= 6 198
imp 7644 89
all 7645
imp 7646 89
imp 7643 7647
imp 203 7648
all 7649
imp 4941 89
= 0 198
imp 7652 89
all 7653
imp 7654 89
imp 7651 7655
ind 203
mp 4941 797 2797
intro 7658
dne 7659
intro 7660
mp 7656 7657 7661
= 198 198
spec 7645 1 797
refl 198
law 7665
mp 7663 7664 7666
intro 7667
intro 7668
intro 7669
gen 7670
mp 7650 7662 7671
mp 204 7641 7672
intro 7673
mp 191 7430 797
spec 115 1 797
spec 114 5 7676
subst 386 5 1 797 6770
mp 1749 7677 7678
mp 209 7675 7679
mp 7421 7422 7680
intro 7681
intro 7682
gen 7683
gen 7684
mp 195 7674 7685
intro 7686
nz 1
law 7688
+ 5 198
= 7690 1199
+ 1 6
= 7692 1197
= 6 0
imp 7693 7694
+ 1 173
= 7696 13
= 173 5
imp 7697 7698
all 7699
spec 46 198 797
spec 7700 0 7701
spec 7695 5 7702
+ 17 6
= 7704 1
+ 173 5
= 7706 1
= 1 6677
refl 1199
law 7709
subst 7708 1199 5 5359 7710
subst 7707 5 1199 7711 797
+ 51 13
= 1 7706
+ 51 17
+ 7715 5
= 7716 1
+ 51 18
= 7718 221
refl 7502
law 7720
subst 7719 8 13 6245 7721
+ 7715 1
+ 51 25
= 7723 7724
spec 7504 5 7505
spec 7725 1 7726
subst 7717 7502 7713 7722 7727
= 7706 13
refl 7
law 7730
subst 7729 6 1020 6689 7731
subst 7707 7501 7713 7728 7732
subst 7714 7 7713 7733 7731
+ 5 221
+ 17 1020
= 7736 1
+ 17 221
= 7738 7724
spec 1046 51 1047
spec 7739 1 7740
subst 7737 7502 7713 7722 7741
= 7704 25
refl 7690
law 7744
subst 7743 198 221 1213 7745
subst 7705 7735 7713 7742 7746
subst 7705 7713 7 7734 7747
subst 7705 7 1199 7712 7748
mp 7691 7703 7749
mp 7642 7689 7750
mp 89 797 7751
intro 7752
gen 7753
mp 184 797 7754
intro 7755
dne 7756
intro 7757
gen 7758
mp 187 7687 7759
intro 7760
spec 4294 1 797
+ 323 5
= 7763 198
= 1 140
refl 25
law 7766
subst 7765 25 5 797 7767
subst 386 5 25 7768 6770
= 7763 1
+ 51 42
s 25
s 140
= 1 7773
= 7773 1
+ 42 51
+ 3292 51
= 7777 1
+ 1 7715
= 7735 7502
spec 34 1 797
spec 33 51 7781
spec 7780 17 7782
+ 1 6613
+ 5 6640
= 7785 8
spec 3621 51 3622
refl 7784
law 7788
subst 7786 6613 7715 7787 7789
+ 3292 1
= 7791 1044
spec 23 1 797
spec 22 17 7793
spec 7792 51 7794
subst 7778 7784 7779 7790 7795
subst 7778 7779 7771 7783 7796
s 42
= 1 7777
+ 42 0
s 7800
+ 3292 0
s 7802
= 7803 198
add0 42
law 7805
refl 7801
law 7807
subst 7804 7800 42 7806 7808
addS 42 0
law 7810
subst 7778 7801 7798 7809 7811
refl 7776
law 7813
subst 7799 7776 7798 7812 7814
= 7773 198
refl 7772
law 7817
subst 7816 25 42 5823 7818
subst 7775 7798 7776 7815 7819
subst 7775 7776 7771 7797 7820
subst 7774 7772 7771 7821 7818
+ 7494 5
= 7823 1
+ 51 140
= 7825 221
refl 7724
law 7827
subst 7826 25 42 5823 7828
= 7495 7470
spec 7504 17 7505
spec 7830 1 7831
subst 7824 7724 7771 7829 7832
= 7763 13
= 323 1
= 1 6640
= 6640 1
= 7514 198
refl 6678
law 7839
subst 7838 6677 17 7548 7840
addS 17 0
law 7842
subst 7837 6678 173 7841 7843
refl 6613
law 7845
subst 7836 6613 173 7844 7846
subst 7835 6613 7715 7787 7847
refl 174
law 7849
subst 7834 173 7715 7848 7850
subst 7770 7723 7771 7833 7851
subst 7770 7771 7772 7822 7852
subst 7764 25 5 7769 7853
mp 175 7762 7854
intro 7855
mp 4296 797 7856
intro 7857
gen 7858
mp 112 797 7859
intro 7860
dne 7861
intro 7862
gen 7863
gen 7864
mp 181 7761 7865
intro 7866
spec 135 1 797
+ 118 5
= 7869 18
= 6279 118
= 6132 117
imp 7871 7872
+ 263 17
+ 7874 1
= 7875 8
= 7874 5
imp 7876 7877
all 7878
spec 40 118 797
spec 7879 17 7880
spec 7873 5 7881
+ 6132 17
= 7883 1
+ 1 3292
+ 138 5
= 1 7886
= 7886 1
+ 3294 5
= 7889 1
+ 5 3620
spec 1046 1 1047
spec 32 117 7892
+ 17 6132
= 7894 25
refl 1044
law 7896
subst 7895 118 3620 7473 7897
+ 3294 1
+ 17 133
= 7899 7900
spec 1098 117 1099
spec 7901 1 7902
subst 7890 1044 7891 7898 7903
subst 7890 7891 7885 7893 7904
= 7886 13
refl 164
law 7907
subst 7906 140 3292 3367 7908
subst 7888 7791 7885 7905 7909
subst 7887 164 7885 7910 7908
+ 3620 5
+ 5 132
+ 7913 17
= 7914 1
+ 1 140
+ 5 138
= 7917 8
refl 7916
law 7919
subst 7918 140 3292 3367 7920
+ 7913 1
+ 5 133
= 7922 7923
spec 22 117 7793
spec 7924 5 7925
subst 7915 7916 7885 7921 7926
= 7883 42
refl 7869
law 7929
subst 7928 118 3620 7473 7930
subst 7884 7912 7885 7927 7931
subst 7884 7885 164 7911 7932
subst 7884 164 18 797 7933
mp 7870 7882 7934
mp 119 7868 7935
intro 7936
mp 137 797 7937
intro 7938
gen 7939
mp 167 797 7940
intro 7941
dne 7942
intro 7943
gen 7944
gen 7945
gen 7946
mp 172 7867 7947
intro 7948
+ 696 1
= 7950 151
imp 7951 89
all 7952
imp 7953 89
+ 2531 1
= 7955 696
imp 7956 89
all 7957
imp 7958 89
+ 893 485
+ 696 7960
= 7961 151
spec 7957 7960 797
+ 879 64
+ 2531 7964
= 7965 1322
+ 689 17
= 1 7967
refl 6289
law 7969
subst 7968 6289 132 797 7970
subst 2339 132 6289 7971 4425
* 7967 5
+ 879 7973
+ 2531 7974
* 7967 1
= 7975 7976
= 1 6132
refl 118
law 7979
subst 7978 118 17 797 7980
subst 361 17 118 7981 1836
= 7975 1
+ 893 3133
+ 3091 7984
+ 64 7985
* 6289 118
* 7967 6132
= 1 7988
= 7988 1
+ 5 263
* 7991 3620
+ 17 689
* 7993 7913
= 7994 1
+ 64 893
+ 3091 3133
+ 7996 7997
+ 952 879
+ 5562 3136
+ 7999 8000
= 8001 1
+ 893 7997
+ 64 8003
+ 879 8000
+ 952 8005
= 8006 964
+ 5562 1
+ 879 8008
+ 879 1
+ 5562 8010
= 8009 8011
+ 3133 8
+ 3133 1
+ 5 8014
= 8013 8015
all 8016
spec 34 893 797
spec 8017 3091 8018
spec 8012 3133 8019
refl 8004
law 8021
subst 8007 8003 7985 8020 8022
+ 7999 1
+ 952 8010
= 8024 8025
spec 1295 893 1296
spec 8026 7997 8027
subst 8002 8004 7986 8023 8028
* 5 3620
* 263 3620
+ 8030 8031
* 17 7913
* 689 7913
+ 8033 8034
= 8035 1
+ 7996 8031
+ 7999 8034
= 8038 8024
= 8034 1
+ 452 696
+ 721 2531
= 8042 1
+ 3091 696
+ 5562 2531
= 8045 8008
refl 8044
law 8047
subst 8046 696 3133 3209 8048
+ 1 2531
= 8042 8050
spec 3050 1 3051
refl 8041
law 8053
subst 8051 452 3091 8052 8054
subst 8043 8044 7997 8049 8055
* 689 8
+ 721 748
= 8057 8058
spec 6565 1 6566
spec 8059 117 8060
subst 8040 8041 7997 8056 8061
refl 8037
law 8063
subst 8039 8031 7997 8062 8064
+ 1 8034
= 8035 8066
= 8033 1
+ 59 893
+ 69 879
+ 1 879
= 8070 8071
= 70 890
spec 66 5 797
spec 8073 1 8074
refl 8069
law 8076
subst 8072 59 64 8075 8077
* 117 8
+ 153 367
= 8079 8080
all 8081
spec 74 5 797
spec 8082 1 8083
spec 72 117 8084
subst 8068 8069 7996 8078 8085
refl 8032
law 8087
subst 8067 8030 7996 8086 8088
subst 8036 8037 7998 8065 8089
* 7993 1
+ 70 748
= 8091 8092
* 140 1
+ 367 59
= 8094 8095
all 8096
spec 80 5 797
spec 8097 263 8098
spec 8093 3620 8099
subst 7995 8032 7998 8090 8100
subst 7995 7998 7986 8029 8101
* 7991 118
* 7993 6132
= 8104 8091
refl 8103
law 8106
subst 8105 118 3620 7473 8107
* 1 6132
= 7988 8109
spec 981 5 982
refl 7987
law 8112
subst 8110 6289 7991 8111 8113
subst 7990 8103 7992 8108 8114
subst 7990 7992 7986 8102 8115
subst 7989 7987 7986 8116 8113
+ 3091 893
+ 64 8118
+ 3133 8119
+ 5562 879
+ 952 8121
+ 3136 8122
= 8123 1
+ 3133 8118
+ 64 8125
+ 3136 8121
+ 952 8127
= 8128 964
= 8127 1
+ 3133 893
+ 3091 8131
+ 3136 879
+ 5562 8133
= 8134 8008
+ 3136 1
+ 1 3136
= 8136 8137
spec 15 3133 797
spec 8138 893 8139
refl 8132
law 8141
subst 8135 8131 7984 8140 8142
+ 3136 8008
+ 5562 8136
= 8144 8145
* 263 683
+ 8147 8
+ 8147 1
+ 5 8149
= 8148 8150
all 8151
spec 34 3133 797
spec 8152 3091 8153
spec 8146 893 8154
subst 8130 8132 7985 8143 8155
refl 8126
law 8157
subst 8129 8125 7985 8156 8158
+ 3136 964
+ 952 8136
= 8160 8161
spec 8152 64 8153
spec 8162 8118 8163
subst 8124 8126 7986 8159 8164
* 6289 1
+ 893 8166
+ 3133 8167
+ 3136 7974
= 8169 8136
= 7974 1
+ 64 3091
+ 893 8172
+ 952 5562
+ 879 8174
= 8175 1
+ 893 3091
+ 64 8177
+ 879 5562
+ 952 8179
= 8180 964
= 8010 8071
spec 15 893 797
spec 8182 3091 8183
refl 8178
law 8185
subst 8181 8177 8118 8184 8186
+ 879 964
= 8188 8025
spec 8017 64 8018
spec 8189 3091 8190
subst 8176 8178 8119 8187 8191
= 7974 8010
= 7973 1
* 7991 1
* 7993 5
= 8196 1
+ 59 452
+ 69 721
= 8199 1
+ 64 452
+ 952 721
= 8202 964
refl 8201
law 8204
subst 8203 452 3091 8052 8205
= 8199 6534
refl 8198
law 8208
subst 8207 59 64 8075 8209
subst 8200 8201 8172 8206 8210
spec 8093 1 8099
subst 8197 8198 8172 8211 8212
= 7973 64
refl 8166
law 8215
subst 8214 6289 7991 8111 8216
subst 8194 8195 8172 8213 8217
refl 8167
law 8219
subst 8193 8166 8172 8218 8220
subst 8171 8173 8119 8192 8221
refl 8168
law 8223
subst 8170 8167 8119 8222 8224
+ 1 7974
= 7975 8226
+ 696 8167
refl 8228
law 8229
subst 8227 696 3133 3209 8230
subst 7983 8168 8120 8225 8231
subst 7983 8120 7986 8165 8232
subst 7983 7986 7987 8117 8233
subst 7977 118 17 7982 8234
subst 7966 6289 132 7972 8235
mp 7962 7963 8236
intro 8237
mp 7959 797 8238
intro 8239
gen 8240
mp 121 797 8241
intro 8242
dne 8243
mp 7954 797 8244
intro 8245
gen 8246
mp 136 797 8247
intro 8248
dne 8249
intro 8250
intro 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 163 7949 8256
intro 8257
+ 263 117
+ 8259 1
= 8260 138
imp 8261 89
all 8262
imp 8263 89
+ 689 132
+ 8265 1
= 8266 8259
imp 8267 89
all 8268
imp 8269 89
+ 8259 8
= 8271 138
spec 8268 8 797
+ 8265 18
= 8274 3620
+ 7967 1
= 8274 8276
= 8274 1
+ 117 263
+ 5 8279
+ 1 8280
+ 6289 118
+ 7967 6132
= 1 8283
= 8283 1
+ 7991 3620
+ 7993 7913
= 8287 1
+ 1 8279
+ 5 8289
spec 32 8279 7892
+ 263 3620
+ 5 8292
+ 689 7913
+ 17 8294
= 8295 25
= 8294 1
+ 1 8259
+ 5 8265
= 8299 8
spec 981 117 982
refl 8298
law 8302
subst 8300 8259 8279 8301 8303
spec 994 1 995
spec 5791 117 8305
subst 8297 8298 8289 8304 8306
refl 8293
law 8308
subst 8296 8292 8289 8307 8309
+ 7993 1
= 8311 988
spec 1098 263 1099
spec 8312 3620 8313
subst 8288 8293 8290 8310 8314
subst 8288 8290 8281 8291 8315
+ 7991 118
+ 7993 6132
= 8318 8311
refl 8317
law 8320
subst 8319 118 3620 7473 8321
+ 1 6132
= 8283 8323
refl 8282
law 8325
subst 8324 6289 7991 8111 8326
subst 8285 8317 8286 8322 8327
subst 8285 8286 8281 8316 8328
subst 8284 8282 8281 8329 8326
+ 8279 13
+ 132 689
+ 8332 6211
= 8333 1
+ 1 7991
+ 117 8335
+ 5 7993
+ 132 8337
= 8338 1
+ 117 7991
+ 1 8340
+ 132 7993
+ 5 8342
= 8343 8
+ 132 25
= 8345 7900
spec 7483 5 7484
spec 8346 263 8347
refl 8341
law 8349
subst 8344 8340 8280 8348 8350
+ 132 8
= 8352 7923
spec 7483 1 7484
spec 8353 7991 8354
subst 8339 8341 8281 8351 8355
+ 263 13
+ 117 8357
+ 689 6211
+ 132 8359
= 8360 133
= 8359 1
+ 1 6289
+ 5 7967
= 8364 8
refl 8363
law 8366
subst 8365 6289 7991 8111 8367
spec 5791 5 8305
subst 8362 8363 8335 8368 8369
refl 8358
law 8371
subst 8361 8357 8335 8370 8372
+ 8332 1
+ 132 979
= 8374 8375
= 6290 7480
all 8377
spec 23 117 797
spec 8378 263 8379
spec 8376 13 8380
subst 8334 8358 8336 8373 8381
subst 8334 8336 8281 8356 8382
+ 8279 8
+ 8332 18
= 8385 8374
refl 8384
law 8387
subst 8386 8 13 6245 8388
+ 1 18
= 8274 8390
refl 8271
law 8392
subst 8391 8259 8279 8301 8393
subst 8278 8384 8331 8389 8394
subst 8278 8331 8281 8383 8395
subst 8278 8281 8282 8330 8396
subst 8277 118 17 7982 8397
subst 8275 6289 132 7972 8398
mp 8272 8273 8399
intro 8400
mp 8270 797 8401
intro 8402
gen 8403
mp 121 797 8404
intro 8405
dne 8406
mp 8264 797 8407
intro 8408
gen 8409
mp 136 797 8410
intro 8411
dne 8412
intro 8413
intro 8414
gen 8415
gen 8416
gen 8417
gen 8418
mp 150 8258 8419
intro 8420
= 8352 17
spec 4281 8 797
+ 263 18
= 8424 1
= 8424 13
= 1 7874
refl 6132
law 8428
subst 8427 6132 117 797 8429
refl 117
law 8431
subst 2313 117 6132 8430 8432
+ 1 7913
+ 7874 5
= 1 8435
= 8435 1
+ 17 263
+ 8438 5
= 8439 1
+ 5 3364
spec 32 132 7892
+ 17 6289
= 8443 25
spec 1590 1 1591
refl 7923
law 8446
subst 8444 133 3364 8445 8447
+ 8438 1
+ 17 1588
= 8449 8450
spec 1098 132 1099
spec 8451 1 8452
subst 8440 7923 8441 8448 8453
subst 8440 8441 8434 8442 8454
= 8435 13
spec 1590 5 1591
refl 6279
law 8458
subst 8456 6132 7913 8457 8459
subst 8437 7922 8434 8455 8460
subst 8436 6279 8434 8461 8459
+ 132 13
+ 263 6211
= 8464 1
+ 5 7874
= 8466 8
refl 8323
law 8468
subst 8467 6132 7913 8457 8469
spec 5792 1 5793
spec 7482 5 8471
subst 8465 8323 8434 8470 8472
= 8424 1588
refl 8352
law 8475
subst 8474 8 13 6245 8476
subst 8425 8463 8434 8473 8477
subst 8425 8434 6279 8462 8478
subst 8426 6132 117 8433 8479
subst 8425 118 17 7982 8480
mp 8422 8423 8481
intro 8482
mp 4283 797 8483
intro 8484
gen 8485
mp 121 797 8486
intro 8487
dne 8488
mp 6626 797 8489
intro 8490
gen 8491
mp 121 797 8492
intro 8493
dne 8494
intro 8495
intro 8496
gen 8497
gen 8498
gen 8499
mp 131 8421 8500
intro 8501
= 1199 1
spec 111 0 797
= 6677 1
subst 8505 5 1 797 5359
mp 8503 8504 8506
intro 8507
intro 8508
gen 8509
gen 8510
mp 116 8502 8511
intro 8512
spec 105 1 797
mp 3 8514 3970
intro 8515
gen 8516
mp 108 8513 8517
intro 8518
= 1197 1
spec 100 0 797
mp 8520 8521 1203
intro 8522
gen 8523
mp 103 8519 8524
intro 8525
* 1 0
= 8527 0
spec 95 0 797
mul0 1
law 8530
mp 8528 8529 8531
intro 8532
gen 8533
mp 98 8526 8534
intro 8535
spec 90 51 797
spec 53 1 797
mp 53 8537 8538
intro 8539
gen 8540
mp 93 8536 8541
intro 8542
* 69 198
* 5 198
* 17 8545
= 8544 8546
imp 84 8547
all 8548
* 59 0
* 5 8527
= 8550 8551
ind 84
* 69 0
= 8554 1
= 1738 70
= 1 1741
refl 8527
law 8558
subst 8557 8527 0 8531 8559
refl 1741
law 8561
subst 8556 0 8527 8560 8562
= 1 1738
subst 8564 1741 0 1860 8562
subst 2788 1741 8551 8563 8565
mul0 59
law 8567
subst 8555 0 8551 8566 8568
mp 8552 8553 8569
* 548 6
= 8571 1
+ 82 69
* 548 5
+ 8574 548
= 8575 1
+ 83 69
* 117 69
+ 8578 548
= 8579 1
+ 59 5
* 17 8581
+ 69 17
* 117 8583
= 8584 367
* 17 6
= 1 8586
mulS 5 1
law 8588
refl 8545
law 8590
subst 8587 8545 8581 8589 8591
refl 8582
law 8593
subst 8585 8581 8545 8592 8594
= 1 8584
* 117 346
+ 8578 367
= 8597 8598
* 132 8
+ 483 485
= 8600 8601
all 8602
spec 74 17 797
spec 8603 59 8604
spec 8599 5 8605
subst 8596 8582 8577 8606 8594
subst 8580 8582 8546 8595 8607
+ 1 548
= 8575 8609
refl 8573
law 8611
subst 8610 82 83 797 8612
subst 8576 8577 8546 8608 8613
mulS 69 1
law 8615
subst 8572 8573 8546 8614 8616
intro 8617
gen 8618
mp 8549 8570 8619
gen 8620
gen 8621
mp 87 8543 8622
intro 8623
* 6255 5
= 8625 1
* 1 18
* 5 6255
= 8628 1
+ 890 64
+ 893 952
= 8631 1
+ 70 64
+ 153 952
= 8634 3704
spec 66 1 797
spec 65 5 8636
refl 8633
law 8638
subst 8635 64 59 8637 8639
= 8631 1387
spec 65 17 8636
refl 8630
law 8643
subst 8641 890 70 8642 8644
subst 8632 8633 77 8640 8645
* 5 118
+ 893 59
= 8647 8648
spec 73 17 1117
spec 8649 5 8650
subst 8629 8630 77 8646 8651
* 6255 1
* 1 6255
= 8653 8654
spec 66 18 797
spec 8655 1 8656
subst 8626 8627 77 8652 8657
gen 8658
gen 8659
gen 8660
mp 81 8624 8661
intro 8662
* 17 7690
* 17 198
+ 69 8665
= 8664 8666
imp 72 8667
all 8668
* 5 1197
+ 59 1741
= 8670 8671
ind 72
* 17 1199
= 8674 1
= 69 1
+ 59 0
+ 69 0
= 8678 346
refl 8677
law 8680
subst 8679 0 1741 8565 8681
= 1 8678
add0 59
law 8684
subst 8683 8677 59 8685 8681
subst 8676 8677 8671 8682 8686
= 8674 70
refl 8670
law 8689
subst 8688 1197 1 1203 8690
subst 8675 59 8671 8687 8691
mp 8672 8673 8692
* 117 7704
= 8694 1
* 17 9
s 18
* 117 8697
= 8698 1
+ 68 17
* 117 18
+ 8701 117
= 8702 1
+ 71 17
+ 548 153
+ 8705 117
= 8706 1
+ 70 17
+ 69 8708
+ 153 117
+ 548 8710
= 8711 549
* 117 6
= 1 8713
mulS 17 1
law 8715
refl 8665
law 8717
subst 8714 8665 8708 8716 8718
refl 8709
law 8720
subst 8712 8708 8665 8719 8721
+ 8705 1
+ 548 3704
= 8723 8724
+ 4032 1
+ 606 8
= 8726 8727
all 8728
spec 23 69 797
spec 8729 70 8730
spec 8725 17 8731
subst 8707 8709 8666 8722 8732
= 8702 3620
refl 8700
law 8735
subst 8734 68 71 797 8736
subst 8703 8704 8666 8733 8737
mulS 17 8
law 8739
subst 8699 8700 8666 8738 8740
= 8694 367
addS 5 1
law 8743
refl 8664
law 8745
subst 8742 7690 9 8744 8746
subst 8695 8696 8666 8741 8747
intro 8748
gen 8749
mp 8669 8693 8750
gen 8751
gen 8752
mp 75 8663 8753
intro 8754
= 8545 1334
imp 65 8756
all 8757
= 8527 48
ind 65
= 1741 1
subst 7269 48 0 7268 7271
subst 8761 0 48 8762 8531
mp 8759 8760 8763
= 8586 1
= 8583 1
= 1 931
spec 62 1 797
spec 61 5 8768
subst 8767 1334 1360 8769 1397
= 8583 42
refl 8581
law 8772
subst 8771 59 64 797 8773
subst 8766 1360 1334 8770 8774
subst 8765 8581 1334 8775 8589
intro 8776
gen 8777
mp 8758 8764 8778
gen 8779
mp 67 8755 8780
intro 8781
* 6 198
+ 8545 198
= 8783 8784
imp 61 8785
all 8786
+ 8527 0
= 6952 8788
ind 61
= 6956 1
+ 1741 0
= 1 8792
add0 8527
law 8794
refl 8788
law 8796
subst 8793 8788 8527 8795 8797
subst 2788 8527 8788 8798 8560
subst 8791 0 8788 8799 6960
mp 8789 8790 8800
* 173 6
= 8802 1
+ 4313 173
= 8804 1
+ 60 6
+ 69 5
+ 8807 173
= 8808 1
+ 60 5
s 8810
+ 8807 17
s 8812
= 8813 1
+ 8581 1
s 8815
+ 8583 5
s 8817
= 8818 1
+ 8581 198
+ 8583 6
= 8821 7692
refl 8820
law 8823
subst 8822 8581 8545 8592 8824
= 1 8821
addS 8581 1
law 8827
subst 8826 8820 8816 8828 8824
subst 8819 8820 8784 8825 8829
= 8813 198
+ 8807 1
+ 346 5
= 8832 8833
+ 3961 1
+ 549 5
= 8835 8836
all 8837
spec 29 59 797
spec 8838 1 8839
spec 8834 5 8840
refl 8811
law 8842
subst 8831 8810 8815 8841 8843
subst 8814 8816 8784 8830 8844
addS 60 5
law 8846
subst 8809 8811 8784 8845 8847
= 8804 7696
subst 8849 58 60 797 7087
subst 8805 8806 8784 8848 8850
mulS 6 1
law 8852
subst 8803 7085 8784 8851 8853
intro 8854
gen 8855
mp 8787 8801 8856
gen 8857
mp 63 8782 8858
intro 8859
* 51 198
= 8861 198
imp 56 8862
all 8863
* 51 0
= 8865 0
ind 56
mul0 51
law 8868
mp 8866 8867 8869
* 51 6
= 8871 1
+ 55 51
+ 1126 51
= 8874 1
+ 55 0
s 8876
+ 1126 0
s 8878
= 8879 1
s 55
s 1126
= 8882 198
refl 8881
law 8884
subst 8883 55 1 797 8885
= 8879 198
add0 55
law 8888
refl 8877
law 8890
subst 8887 8876 55 8889 8891
subst 8880 8881 198 8886 8892
addS 55 0
law 8894
subst 8875 8877 198 8893 8895
mulS 51 1
law 8897
subst 8872 8873 198 8896 8898
intro 8899
gen 8900
mp 8864 8870 8901
mp 57 8860 8902
intro 8903
= 1739 1
+ 8527 1
+ 1741 5
= 8907 1
= 8907 13
refl 8906
law 8910
subst 8909 8527 0 8531 8911
subst 8908 2 1 3970 8912
mulS 1 0
law 8914
subst 8905 8906 1 8913 8915
gen 8916
mp 54 8904 8917
intro 8918
* 0 198
= 8920 0
imp 49 8921
all 8922
* 0 0
= 8924 0
ind 49
mul0 0
law 8927
mp 8925 8926 8928
* 0 6
= 8930 1
+ 48 0
+ 3973 0
= 8933 1
add0 48
law 8935
subst 8934 48 0 797 8936
mulS 0 1
law 8938
subst 8931 8932 0 8937 8939
intro 8940
gen 8941
mp 8923 8929 8942
mp 50 8919 8943
intro 8944
= 118 25
= 117 17
imp 8946 8947
= 133 8
imp 8949 4047
all 8950
spec 40 17 797
spec 8951 5 8952
spec 8948 1 8953
= 140 1
= 3292 1
spec 14 5 1192
subst 8956 13 8 8957 797
subst 8955 42 8 8958 5823
mp 36 8954 8959
intro 8960
gen 8961
gen 8962
gen 8963
mp 47 8945 8964
intro 8965
+ 17 198
= 8967 7690
imp 8968 37
imp 38 8969
all 8970
= 1199 1197
imp 8972 109
ind 38
subst 8505 1197 1 1203 797
subst 622 1199 1 8975 7711
intro 8976
mp 8973 8974 8977
= 7772 9
inj 25 8
law 8980
+ 117 6
= 8982 1
subst 8983 7690 9 8744 797
= 1 8982
addS 17 1
law 8986
refl 8967
law 8988
subst 8985 8967 7772 8987 8989
subst 7775 8967 9 8984 8990
mp 8979 8981 8991
mp 36 797 8992
intro 8993
intro 8994
gen 8995
mp 8971 8978 8996
gen 8997
gen 8998
mp 41 8966 8999
intro 9000
+ 117 18
= 9002 1
+ 6255 5
= 9004 1
+ 6211 1
+ 6344 1
+ 17 118
= 9007 9008
spec 1098 17 1099
spec 9009 1 9010
= 9004 13
spec 3621 5 3622
refl 19
law 9014
subst 9012 18 6211 9013 9015
subst 9005 9006 31 9011 9016
= 1 9004
+ 6255 1
+ 117 25
= 9019 9020
= 6279 8352
all 9022
spec 23 17 797
spec 9023 5 9024
spec 9021 1 9025
subst 9018 19 20 9026 9015
subst 9003 19 31 9017 9027
gen 9028
gen 9029
gen 9030
mp 35 9001 9031
intro 9032
+ 17 13
+ 140 17
= 1 9035
spec 9023 1 9024
spec 1097 5 9037
refl 26
law 9039
subst 9036 26 9034 9038 9040
= 9002 118
refl 20
law 9043
subst 9042 8 13 6245 9044
subst 9003 9034 26 9041 9045
subst 9005 20 26 9046 9026
gen 9047
gen 9048
gen 9049
mp 30 9033 9050
intro 9051
+ 18 198
+ 17 7690
= 9053 9054
imp 21 9055
all 9056
+ 8 0
+ 5 1197
= 9058 9059
ind 21
+ 18 0
= 9062 1
= 18 25
= 1 1199
refl 1197
law 9066
subst 9065 1197 1 1203 9067
refl 8
law 9069
subst 9064 1 1197 9068 9070
add0 8
law 9072
subst 9063 8 9059 9071 9073
mp 9060 9061 9074
+ 6255 6
= 9076 1
s 19
s 9004
= 9079 1
s 20
s 9002
= 9082 1
+ 17 9
+ 117 8697
= 9085 118
= 1 7704
subst 9087 7690 9 8744 7745
refl 9084
law 9089
subst 9086 9 7690 9088 9090
= 1 9085
addS 17 8
law 9093
subst 9092 9084 9081 9094 9090
subst 9083 9084 9054 9091 9095
= 9079 198
refl 9078
law 9098
subst 9097 19 20 797 9099
subst 9080 9081 9054 9096 9100
addS 18 1
law 9102
subst 9077 9078 9054 9101 9103
intro 9104
gen 9105
mp 9057 9075 9106
gen 9107
gen 9108
mp 24 9052 9109
intro 9110
+ 198 5
= 7690 9112
imp 14 9113
all 9114
= 1197 2
ind 14
= 1 1849
refl 2
law 9119
subst 9118 2 1 3970 9120
subst 8503 1 2 9121 1203
mp 9116 9117 9122
= 8697 1
s 13
+ 6 17
= 1 9126
spec 11 1 797
spec 10 5 9128
refl 9112
law 9130
subst 9127 9112 9125 9129 9131
= 8697 198
refl 9
law 9134
subst 9133 8 13 797 9135
subst 9124 9125 9112 9132 9136
subst 7705 9 9112 9137 8744
intro 9138
gen 9139
mp 9115 9123 9140
gen 9141
mp 16 9111 9142
intro 9143
+ 6 198
s 7690
= 9145 9146
imp 10 9147
all 9148
+ 198 0
= 9150 1198
ind 10
+ 6 0
= 9153 1
subst 7644 1 1197 9068 7666
add0 198
law 9156
subst 9154 198 1198 9155 9157
mp 9151 9152 9158
+ 173 6
= 9160 1
s 7
s 7706
= 9163 1
s 9
s 8697
= 9166 198
refl 9165
law 9168
subst 9167 9 7690 9088 9169
= 9163 198
refl 9162
law 9172
subst 9171 7 9 797 9173
subst 9164 9165 9146 9170 9174
addS 6 1
law 9176
subst 9161 9162 9146 9175 9177
intro 9178
gen 9179
mp 9149 9159 9180
gen 9181
mp 12 9144 9182
intro 9183
+ 0 198
= 9185 198
imp 3 9186
all 9187
= 1853 0
ind 3
mp 9189 9190 1855
+ 0 6
= 9192 1
s 2
s 1849
= 9195 198
refl 9194
law 9197
subst 9196 2 1 797 9198
addS 0 1
law 9200
subst 9193 9194 198 9199 9201
intro 9202
gen 9203
mp 9188 9191 9204
mp 4 9184 9205"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 2 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n3) + (n1 * n4)) = (n2 + (n1 * n5))) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n3) + (n1 * n4)) = (n2 + (n1 * n5))))))))))) :=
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
