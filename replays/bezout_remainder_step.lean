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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n8
v n5
* 0 1
v n4
+ 2 3
v n7
= 4 5
v n3
* 3 7
v n2
* 0 9
+ 8 10
v n1
* 3 12
v n0
* 0 14
+ 13 15
v n6
+ 16 17
= 11 18
* 1 12
+ 9 20
* 0 21
* 5 7
+ 22 23
* 1 7
+ 14 25
* 0 26
* 5 12
+ 27 28
+ 29 17
= 24 30
imp 19 31
imp 6 32
all 33
all 34
all 35
all 36
all 37
all 38
all 39
all 40
all 41"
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
* 0 1
= 36 0
all 37
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n9
v n3
v n6
* 71 17
+ 70 72
* 69 73
v n4
* 1 75
+ 74 76
* 71 75
+ 5 78
* 69 79
* 1 17
+ 80 81
v n7
+ 82 83
= 77 84
v n8
v n5
* 86 87
+ 88 75
= 1 86
* 69 71
+ 91 87
= 1 92
hyp
refl 89
law 95
subst 93 89 83 94 96
refl 83
law 98
subst 90 83 89 97 99
* 92 75
+ 74 101
= 102 1
* 75 70
* 86 17
+ 104 105
+ 70 5
* 88 107
+ 106 108
* 87 70
+ 1 110
* 86 111
* 89 5
+ 112 113
+ 114 71
* 87 75
* 69 70
+ 116 117
+ 75 17
* 91 119
+ 118 120
= 121 1
* 75 5
* 86 1
+ 123 124
+ 125 71
+ 126 108
* 87 17
* 69 5
+ 128 129
+ 130 83
+ 131 120
= 132 1
* 1 86
* 5 75
* 87 86
* 5 136
* 70 136
+ 138 71
+ 137 139
+ 135 140
+ 134 141
* 92 17
+ 80 143
+ 144 83
= 1 145
= 145 1
+ 137 138
+ 135 148
+ 134 149
+ 150 71
* 5 69
* 17 87
* 71 69
* 17 154
* 75 154
+ 155 156
+ 153 157
+ 152 158
+ 159 83
= 160 1
+ 149 71
+ 134 162
+ 158 83
+ 152 164
+ 152 1
= 165 166
= 164 1
+ 148 71
+ 135 169
+ 157 83
+ 153 171
+ 153 1
= 172 173
+ 157 1
+ 156 1
+ 155 176
= 175 177
v n10
* 83 179
* 70 180
+ 181 5
+ 182 1
+ 181 8
= 183 184
all 185
spec 23 137 94
spec 186 138 187
spec 178 71 188
refl 170
law 190
subst 174 169 140 189 191
+ 158 1
+ 153 175
= 193 194
* 70 71
+ 196 5
+ 197 1
+ 196 8
= 198 199
all 200
spec 23 135 94
spec 201 148 202
spec 195 71 203
subst 168 170 141 192 204
refl 163
law 206
subst 167 162 141 205 207
+ 159 1
+ 152 193
= 209 210
* 17 179
+ 212 5
+ 213 1
+ 212 8
= 214 215
all 216
spec 23 134 94
spec 217 149 218
spec 211 71 219
subst 161 163 142 208 220
+ 1 83
= 145 222
= 144 1
+ 134 138
+ 135 137
+ 225 226
+ 152 156
+ 153 155
+ 228 229
= 230 1
+ 138 226
+ 134 232
+ 156 229
+ 152 234
= 235 166
= 234 1
+ 138 137
+ 135 238
+ 156 155
+ 153 240
= 241 173
+ 1 156
= 176 243
spec 15 138 94
spec 244 137 245
refl 239
law 247
subst 242 238 148 246 248
+ 156 173
+ 153 176
= 250 251
* 87 180
+ 253 8
+ 253 1
+ 5 255
= 254 256
all 257
spec 34 138 94
spec 258 135 259
spec 252 137 260
subst 237 239 149 249 261
refl 233
law 263
subst 236 232 149 262 264
+ 228 1
+ 152 176
= 266 267
spec 217 138 218
spec 268 226 269
subst 231 233 150 265 270
+ 225 113
+ 228 143
= 273 266
= 143 1
+ 75 136
* 276 5
+ 87 154
* 278 17
= 279 1
* 136 5
+ 123 281
* 154 17
+ 128 283
= 284 1
+ 135 281
+ 153 283
= 287 173
= 283 1
* 5 86
* 87 290
* 17 69
* 71 292
= 293 1
* 5 87
* 295 86
* 17 71
* 297 1
* 71 1
* 17 299
= 298 300
* 70 5
* 302 1
* 70 40
= 303 304
all 305
spec 67 5 94
spec 306 87 307
spec 301 86 308
* 87 5
* 310 86
* 72 69
* 1 69
= 312 313
* 1 71
= 299 315
spec 47 87 94
spec 316 5 317
refl 311
law 319
subst 314 310 295 318 320
= 1 312
* 72 1
* 71 51
= 323 324
* 83 5
* 326 1
* 83 40
= 327 328
all 329
spec 67 87 94
spec 330 5 331
spec 325 86 332
subst 322 311 291 333 320
subst 294 311 296 321 334
subst 294 296 137 309 335
* 86 5
* 87 337
* 69 17
* 71 339
= 340 299
* 69 1
= 342 313
spec 47 86 94
spec 343 5 344
refl 338
law 346
subst 341 337 290 345 347
* 154 1
* 71 342
= 349 350
spec 330 86 331
spec 351 5 352
subst 289 338 291 348 353
subst 289 291 137 336 354
refl 286
law 356
subst 288 281 137 355 357
+ 1 283
= 284 359
* 87 1
* 1 87
= 361 362
spec 47 75 94
spec 363 5 364
refl 282
law 366
subst 360 123 135 365 367
subst 285 286 226 358 368
* 278 1
+ 361 349
= 370 371
+ 71 5
* 373 1
+ 299 40
= 374 375
all 376
spec 61 75 94
spec 377 136 378
spec 372 5 379
subst 280 282 226 369 380
= 143 81
= 92 1
+ 136 75
+ 154 1
+ 1 154
= 385 386
spec 15 136 94
spec 387 75 388
+ 1 87
= 92 390
spec 343 87 344
subst 391 88 136 392 96
subst 383 384 276 389 393
refl 113
law 395
subst 382 89 276 394 396
subst 275 277 226 381 397
refl 272
law 399
subst 274 113 226 398 400
+ 1 143
= 144 402
= 80 1
* 70 87
+ 1 405
* 86 406
* 75 71
+ 5 408
* 69 409
= 410 1
* 86 405
+ 124 412
* 69 408
+ 129 414
= 415 1
+ 134 412
+ 152 414
= 418 166
= 414 1
* 70 88
* 75 91
* 75 1
= 422 423
refl 421
law 425
subst 424 88 136 392 426
* 70 86
* 428 87
* 75 69
* 430 1
* 75 342
= 431 432
* 310 1
* 87 40
= 434 435
all 436
spec 67 70 94
spec 437 86 438
spec 433 87 439
* 86 70
* 441 87
* 69 75
* 443 71
= 444 315
spec 343 70 344
refl 442
law 447
subst 445 441 428 446 448
= 1 444
* 443 1
* 69 423
= 451 452
* 179 5
* 454 1
* 179 40
= 455 456
all 457
spec 67 86 94
spec 458 70 459
spec 453 87 460
subst 450 442 412 461 448
subst 420 442 429 449 462
subst 420 429 421 440 463
subst 420 421 138 427 464
refl 417
law 466
subst 419 412 138 465 467
+ 1 414
= 415 469
spec 343 1 344
refl 413
law 472
subst 470 124 134 471 473
subst 416 417 225 468 474
* 69 8
+ 129 342
= 476 477
* 179 8
* 179 1
+ 454 480
= 479 481
all 482
spec 55 86 94
spec 483 1 484
spec 478 405 485
subst 411 413 225 475 486
= 80 342
= 79 8
spec 316 70 317
refl 111
law 491
subst 489 110 405 490 492
refl 112
law 494
subst 488 111 406 493 495
subst 404 407 225 487 496
refl 114
law 498
subst 403 112 225 497 499
subst 224 272 227 401 500
subst 224 227 150 271 501
refl 115
law 503
subst 223 114 150 502 504
subst 147 151 142 221 505
subst 146 115 142 506 504
+ 135 71
+ 134 508
+ 509 148
+ 153 83
+ 152 511
+ 512 157
= 513 1
+ 508 148
+ 134 515
+ 511 157
+ 152 517
= 518 166
= 517 1
+ 71 148
+ 135 521
+ 83 157
+ 153 523
= 524 173
= 523 1
+ 71 138
+ 137 527
+ 83 156
+ 155 529
+ 155 1
= 530 531
+ 83 1
= 533 222
spec 15 71 94
spec 534 138 535
refl 528
law 537
subst 532 527 139 536 538
+ 83 531
+ 155 533
= 540 541
+ 86 8
+ 86 1
+ 5 544
= 543 545
all 546
spec 34 71 94
spec 547 137 548
spec 542 138 549
subst 526 528 140 539 550
refl 522
law 552
subst 525 521 140 551 553
+ 511 1
+ 153 533
= 555 556
spec 201 71 202
spec 557 148 558
subst 520 522 141 554 559
refl 516
law 561
subst 519 515 141 560 562
+ 512 1
+ 152 555
= 564 565
spec 217 508 218
spec 566 148 567
subst 514 516 142 563 568
+ 509 108
+ 512 120
= 571 564
= 120 1
+ 5 70
* 136 574
+ 17 75
* 154 576
= 577 1
* 136 70
+ 281 579
* 154 75
+ 283 581
= 582 1
+ 137 579
+ 155 581
= 585 531
= 581 1
* 87 428
* 71 430
= 589 1
* 405 86
* 408 1
* 75 299
= 592 593
spec 437 87 438
spec 594 86 595
* 110 86
* 78 69
= 598 313
refl 597
law 600
subst 599 110 405 490 601
= 1 598
* 78 1
* 71 423
= 604 605
spec 330 70 331
spec 606 86 607
subst 603 597 588 608 601
subst 590 597 591 602 609
subst 590 591 138 596 610
* 87 441
* 71 443
= 613 299
refl 612
law 615
subst 614 441 428 446 616
spec 351 70 352
subst 587 612 588 617 618
subst 587 588 138 611 619
refl 584
law 621
subst 586 579 138 620 622
+ 1 581
= 582 624
refl 580
law 626
subst 625 281 137 355 627
subst 583 584 148 623 628
* 154 25
+ 283 349
= 630 631
* 180 8
* 180 5
* 180 1
+ 634 635
= 633 636
all 637
spec 55 136 94
spec 638 5 639
spec 632 70 640
subst 578 580 148 629 641
* 136 107
* 154 119
= 644 349
+ 75 1
+ 1 75
= 646 647
spec 15 70 94
spec 648 5 649
refl 643
law 651
subst 645 107 574 650 652
* 1 119
= 120 654
refl 108
law 656
subst 655 88 136 392 657
subst 573 643 575 653 658
subst 573 575 148 642 659
refl 570
law 661
subst 572 108 148 660 662
+ 1 120
= 132 664
= 131 1
+ 134 135
+ 667 71
+ 152 153
+ 669 1
+ 152 173
= 670 671
spec 217 135 218
spec 672 71 673
= 131 222
= 130 1
+ 135 134
+ 1 153
= 173 678
spec 15 135 94
spec 679 134 680
+ 135 124
+ 153 129
= 683 173
refl 682
law 685
subst 684 124 134 471 686
+ 1 129
= 130 688
refl 125
law 690
subst 689 123 135 365 691
subst 676 682 677 687 692
subst 676 677 667 681 693
refl 126
law 695
subst 675 125 667 694 696
subst 666 668 509 674 697
refl 127
law 699
subst 665 126 509 698 700
subst 133 570 510 663 701
subst 133 510 142 569 702
subst 133 142 115 507 703
= 121 664
refl 109
law 706
subst 705 106 126 94 707
subst 122 127 115 704 708
* 17 86
* 70 75
+ 711 138
+ 710 712
+ 137 713
= 1 121
+ 710 711
+ 716 148
* 70 69
* 75 87
+ 718 719
+ 720 157
= 721 1
+ 137 712
+ 710 723
+ 718 531
+ 718 1
+ 155 726
= 725 727
* 75 179
+ 729 8
+ 729 1
+ 5 731
= 730 732
all 733
spec 34 710 94
spec 734 137 735
spec 728 712 736
+ 711 148
+ 710 738
+ 719 157
+ 718 740
= 741 726
+ 719 531
+ 719 1
+ 155 744
= 743 745
* 87 71
+ 747 8
+ 747 1
+ 5 749
= 748 750
all 751
spec 34 711 94
spec 752 137 753
spec 746 138 754
refl 739
law 756
subst 742 738 723 755 757
+ 720 1
+ 718 744
= 759 760
+ 729 5
+ 762 1
= 763 730
all 764
spec 23 710 94
spec 765 711 766
spec 761 148 767
subst 722 739 724 758 768
subst 722 724 714 737 769
+ 716 108
+ 720 120
= 772 759
refl 771
law 774
subst 773 108 148 660 775
= 118 1
+ 711 710
+ 1 719
= 744 779
spec 15 711 94
spec 780 710 781
+ 711 105
+ 719 117
= 784 744
spec 343 17 344
refl 783
law 787
subst 785 105 710 786 788
+ 1 117
= 118 790
spec 363 70 364
refl 106
law 793
subst 791 104 711 792 794
subst 777 783 778 789 795
subst 777 778 716 782 796
subst 705 106 716 797 707
subst 122 771 717 776 798
subst 122 717 714 770 799
subst 715 109 714 800 707
+ 137 710
+ 802 712
+ 155 718
+ 804 1
= 805 727
spec 186 710 187
spec 806 712 807
* 89 70
+ 802 809
+ 804 101
= 811 805
= 101 1
* 276 70
* 278 75
= 815 1
+ 104 579
+ 116 581
= 818 1
+ 711 579
+ 719 581
= 821 744
refl 820
law 823
subst 822 579 138 620 824
= 818 624
refl 817
law 827
subst 826 104 711 792 828
subst 819 820 712 825 829
spec 372 70 379
subst 816 817 712 830 831
= 101 76
refl 809
law 834
subst 833 89 276 394 835
subst 813 814 712 832 836
refl 810
law 838
subst 812 809 712 837 839
+ 1 101
= 102 841
+ 17 310
* 86 843
= 74 1
+ 295 17
* 86 846
+ 297 70
* 69 848
= 849 1
* 86 295
+ 851 105
* 69 297
+ 853 117
= 854 1
+ 137 105
+ 155 117
= 857 531
refl 856
law 859
subst 858 105 710 786 860
= 854 790
= 853 1
* 5 88
* 17 91
= 865 51
refl 864
law 867
subst 866 88 136 392 868
* 290 87
* 292 1
* 17 342
= 871 872
spec 306 86 307
spec 873 87 874
* 337 87
* 339 71
= 877 315
refl 876
law 879
subst 878 337 290 345 880
= 1 877
* 339 1
* 69 51
= 883 884
spec 458 5 459
spec 885 87 886
subst 882 876 851 887 880
subst 863 876 870 881 888
subst 863 870 864 875 889
subst 863 864 137 869 890
refl 852
law 892
subst 862 851 137 891 893
subst 855 856 802 861 894
+ 297 1
* 69 896
+ 853 342
= 897 898
spec 483 295 484
spec 899 17 900
subst 850 852 802 895 901
= 74 342
= 73 1
+ 17 295
+ 70 1
+ 1 70
= 906 907
spec 15 17 94
spec 908 295 909
= 73 906
refl 843
law 912
subst 911 310 295 318 913
subst 904 905 846 910 914
refl 844
law 916
subst 903 843 846 915 917
subst 845 847 802 902 918
+ 844 809
refl 920
law 921
subst 842 844 802 919 922
subst 103 810 803 840 923
subst 103 803 714 808 924
subst 103 714 109 801 925
subst 103 109 115 709 926
subst 85 89 83 100 927
intro 928
intro 929
gen 930
gen 931
gen 932
gen 933
gen 934
gen 935
gen 936
gen 937
gen 938
intro 939
s 1
* 50 941
* 5 941
* 17 943
= 942 944
imp 65 945
all 946
* 40 0
* 1 0
* 5 949
= 948 950
ind 65
* 50 0
= 953 1
= 0 1
* 5 0
* 17 0
= 957 51
= 1 956
mul0 1
law 960
refl 949
law 962
subst 959 949 0 961 963
refl 956
law 965
subst 958 0 949 964 966
= 1 957
mul0 5
law 969
subst 968 956 0 970 966
subst 955 956 950 967 971
mul0 40
law 973
subst 954 0 950 972 974
mp 951 952 975
* 70 17
* 977 6
= 978 1
+ 63 50
* 977 5
+ 981 977
= 982 1
+ 64 50
* 70 50
+ 985 977
= 986 1
+ 40 5
* 17 988
+ 50 17
* 70 990
* 70 1
= 991 992
* 17 6
= 1 994
mulS 5 1
law 996
refl 943
law 998
subst 995 943 988 997 999
refl 989
law 1001
subst 993 988 943 1000 1002
= 1 991
+ 50 1
* 70 1005
+ 985 992
= 1006 1007
* 75 8
+ 123 423
= 1009 1010
all 1011
spec 55 17 94
spec 1012 40 1013
spec 1008 5 1014
subst 1004 989 984 1015 1002
subst 987 989 944 1003 1016
+ 1 977
= 982 1018
refl 980
law 1020
subst 1019 63 64 94 1021
subst 983 984 944 1017 1022
mulS 50 1
law 1024
subst 979 980 944 1023 1025
intro 1026
gen 1027
mp 947 976 1028
gen 1029
gen 1030
mp 68 940 1031
intro 1032
+ 70 17
* 1034 5
= 1035 1
* 1 18
* 5 1034
= 1038 1
+ 81 45
* 5 70
* 5 17
+ 1041 1042
= 1043 1
+ 51 45
+ 302 1042
+ 302 1
= 1046 1047
spec 47 1 94
spec 46 5 1049
refl 1045
law 1051
subst 1048 45 40 1050 1052
+ 1 1042
= 1043 1054
spec 46 17 1049
refl 1040
law 1057
subst 1055 81 51 1056 1058
subst 1044 1045 58 1053 1059
* 5 906
+ 1041 40
= 1061 1062
spec 55 1 94
spec 54 17 1064
spec 1063 5 1065
subst 1039 1040 58 1060 1066
* 1034 1
* 1 1034
= 1068 1069
spec 47 18 94
spec 1070 1 1071
subst 1036 1037 58 1067 1072
gen 1073
gen 1074
gen 1075
mp 62 1033 1076
intro 1077
+ 5 941
* 17 1079
* 17 941
+ 50 1081
= 1080 1082
imp 53 1083
all 1084
+ 1 0
* 5 1086
+ 40 956
= 1087 1088
ind 53
+ 5 0
* 17 1091
= 1092 1
= 50 1
+ 40 0
+ 50 0
= 1096 1005
refl 1095
law 1098
subst 1097 0 956 971 1099
= 1 1096
add0 40
law 1102
subst 1101 1095 40 1103 1099
subst 1094 1095 1088 1100 1104
= 1092 51
add0 1
law 1107
refl 1087
law 1109
subst 1106 1086 1 1108 1110
subst 1093 40 1088 1105 1111
mp 1089 1090 1112
+ 17 6
* 70 1114
= 1115 1
* 17 9
s 18
* 70 1118
= 1119 1
+ 49 17
* 70 18
+ 1122 70
= 1123 1
+ 52 17
+ 977 302
+ 1126 70
= 1127 1
+ 51 17
+ 50 1129
+ 302 70
+ 977 1131
+ 977 1
= 1132 1133
* 70 6
= 1 1135
mulS 17 1
law 1137
refl 1081
law 1139
subst 1136 1081 1129 1138 1140
refl 1130
law 1142
subst 1134 1129 1081 1141 1143
+ 1126 1
+ 977 1047
= 1145 1146
+ 104 5
+ 1148 1
+ 104 8
= 1149 1150
all 1151
spec 23 50 94
spec 1152 51 1153
spec 1147 17 1154
subst 1128 1130 1082 1144 1155
= 1123 907
refl 1121
law 1158
subst 1157 49 52 94 1159
subst 1124 1125 1082 1156 1160
mulS 17 8
law 1162
subst 1120 1121 1082 1161 1163
= 1115 992
addS 5 1
law 1166
refl 1080
law 1168
subst 1165 1079 9 1167 1169
subst 1116 1117 1082 1164 1170
intro 1171
gen 1172
mp 1085 1113 1173
gen 1174
gen 1175
mp 56 1078 1176
intro 1177
* 941 5
= 943 1179
imp 46 1180
all 1181
= 949 36
ind 46
= 956 1
* 0 5
= 1 1186
spec 37 1 94
refl 36
law 1189
subst 1187 36 0 1188 1190
subst 1185 0 36 1191 961
mp 1183 1184 1192
= 994 1
= 990 1
+ 45 5
* 6 17
= 1 1197
spec 43 1 94
spec 42 5 1199
refl 1179
law 1201
subst 1198 1179 1196 1200 1202
+ 1 17
= 990 1204
refl 988
law 1206
subst 1205 40 45 94 1207
subst 1195 1196 1179 1203 1208
subst 1194 988 1179 1209 997
intro 1210
gen 1211
mp 1182 1193 1212
gen 1213
mp 48 1178 1214
intro 1215
* 6 941
+ 943 941
= 1217 1218
imp 42 1219
all 1220
* 941 0
+ 949 0
= 1222 1223
ind 42
* 6 0
= 1226 1
+ 956 0
= 1 1228
add0 949
law 1230
refl 1223
law 1232
subst 1229 1223 949 1231 1233
subst 955 949 1223 1234 964
mul0 941
law 1236
subst 1227 0 1223 1235 1237
mp 1224 1225 1238
s 17
* 1240 6
= 1241 1
+ 39 6
* 1240 5
+ 1244 1240
= 1245 1
+ 41 6
+ 50 5
+ 1248 1240
= 1249 1
+ 41 5
s 1251
+ 1248 17
s 1253
= 1254 1
+ 988 1
s 1256
+ 990 5
s 1258
= 1259 1
+ 988 941
+ 990 6
+ 1 6
= 1262 1263
refl 1261
law 1265
subst 1264 988 943 1000 1266
= 1 1262
addS 988 1
law 1269
subst 1268 1261 1257 1270 1266
subst 1260 1261 1218 1267 1271
= 1254 941
+ 1248 1
+ 1005 5
= 1274 1275
+ 977 5
+ 1277 1
+ 1133 5
= 1278 1279
all 1280
spec 29 40 94
spec 1281 1 1282
spec 1276 5 1283
refl 1252
law 1285
subst 1273 1251 1256 1284 1286
subst 1255 1257 1218 1272 1287
addS 41 5
law 1289
subst 1250 1252 1218 1288 1290
+ 1 1240
= 1245 1292
refl 1243
law 1294
subst 1293 39 41 94 1295
subst 1246 1247 1218 1291 1296
mulS 6 1
law 1298
subst 1242 1243 1218 1297 1299
intro 1300
gen 1301
mp 1221 1239 1302
gen 1303
mp 44 1216 1304
intro 1305
* 0 941
= 1307 0
imp 37 1308
all 1309
* 0 0
= 1311 0
ind 37
mul0 0
law 1314
mp 1312 1313 1315
* 0 6
= 1317 1
+ 36 0
+ 1186 0
= 1320 1
add0 36
law 1322
subst 1321 36 0 94 1323
mulS 0 1
law 1325
subst 1318 1319 0 1324 1326
intro 1327
gen 1328
mp 1310 1316 1329
mp 38 1306 1330
intro 1331
+ 70 18
= 1333 1
+ 1034 5
= 1335 1
+ 5 17
+ 1337 1
+ 17 70
+ 1339 1
+ 17 906
= 1340 1341
+ 107 1
+ 70 8
= 1343 1344
all 1345
spec 23 5 94
spec 1346 17 1347
spec 1342 1 1348
= 1335 13
spec 908 5 909
refl 19
law 1352
subst 1350 18 1337 1351 1353
subst 1336 1338 31 1349 1354
= 1 1335
+ 1034 1
+ 70 25
= 1357 1358
+ 75 5
+ 1360 1
+ 75 8
= 1361 1362
all 1363
spec 23 17 94
spec 1364 5 1365
spec 1359 1 1366
subst 1356 19 20 1367 1353
subst 1334 19 31 1355 1368
gen 1369
gen 1370
gen 1371
mp 35 1332 1372
intro 1373
+ 17 13
+ 107 17
= 1 1376
spec 1364 1 1365
spec 1345 5 1378
refl 26
law 1380
subst 1377 26 1375 1379 1381
= 1333 906
= 25 1204
spec 15 5 94
spec 1384 1 1385
refl 20
law 1387
subst 1383 8 13 1386 1388
subst 1334 1375 26 1382 1389
subst 1336 20 26 1390 1367
gen 1391
gen 1392
gen 1393
mp 30 1374 1394
intro 1395
+ 18 941
+ 17 1079
= 1397 1398
imp 21 1399
all 1400
+ 8 0
+ 5 1086
= 1402 1403
ind 21
+ 18 0
= 1406 1
= 18 25
= 1 1091
refl 1086
law 1410
subst 1409 1086 1 1108 1411
refl 8
law 1413
subst 1408 1 1086 1412 1414
add0 8
law 1416
subst 1407 8 1403 1415 1417
mp 1404 1405 1418
+ 1034 6
= 1420 1
s 19
s 1335
= 1423 1
s 20
s 1333
= 1426 1
+ 17 9
+ 70 1118
= 1429 906
= 1 1114
refl 1079
law 1432
subst 1431 1079 9 1167 1433
refl 1428
law 1435
subst 1430 9 1079 1434 1436
= 1 1429
addS 17 8
law 1439
subst 1438 1428 1425 1440 1436
subst 1427 1428 1398 1437 1441
= 1423 941
refl 1422
law 1444
subst 1443 19 20 94 1445
subst 1424 1425 1398 1442 1446
addS 18 1
law 1448
subst 1421 1422 1398 1447 1449
intro 1450
gen 1451
mp 1401 1419 1452
gen 1453
gen 1454
mp 24 1396 1455
intro 1456
+ 941 5
= 1079 1458
imp 14 1459
all 1460
= 1086 2
ind 14
= 1091 1
+ 0 5
= 1 1465
spec 3 1 94
refl 2
law 1468
subst 1466 2 1 1467 1469
subst 1464 1 2 1470 1108
mp 1462 1463 1471
= 1114 1
= 1118 1
s 13
+ 6 17
= 1 1476
spec 11 1 94
spec 10 5 1478
refl 1458
law 1480
subst 1477 1458 1475 1479 1481
= 1118 941
refl 9
law 1484
subst 1483 8 13 94 1485
subst 1474 1475 1458 1482 1486
subst 1473 9 1458 1487 1167
intro 1488
gen 1489
mp 1461 1472 1490
gen 1491
mp 16 1457 1492
intro 1493
+ 6 941
s 1079
= 1495 1496
imp 10 1497
all 1498
+ 941 0
s 1086
= 1500 1501
ind 10
+ 6 0
= 1504 1
= 6 941
refl 941
law 1507
subst 1506 1 1086 1412 1508
add0 941
law 1510
subst 1505 941 1501 1509 1511
mp 1502 1503 1512
+ 1240 6
= 1514 1
s 7
+ 1240 5
s 1517
= 1518 1
s 9
s 1118
= 1521 941
refl 1520
law 1523
subst 1522 9 1079 1434 1524
= 1518 941
refl 1516
law 1527
subst 1526 7 9 94 1528
subst 1519 1520 1496 1525 1529
addS 6 1
law 1531
subst 1515 1516 1496 1530 1532
intro 1533
gen 1534
mp 1499 1513 1535
gen 1536
mp 12 1494 1537
intro 1538
+ 0 941
= 1540 941
imp 3 1541
all 1542
+ 0 0
= 1544 0
ind 3
add0 0
law 1547
mp 1545 1546 1548
+ 0 6
= 1550 1
s 2
s 1465
= 1553 941
refl 1552
law 1555
subst 1554 2 1 94 1556
addS 0 1
law 1558
subst 1551 1552 941 1557 1559
intro 1560
gen 1561
mp 1543 1549 1562
mp 4 1539 1563"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 * n3) + n4) = n1) → ((((n4 * n5) + (n0 * n6)) = (((n4 * n7) + (n0 * n8)) + n2)) → (((n0 * (n6 + (n3 * n7))) + (n1 * n5)) = (((n0 * (n8 + (n3 * n5))) + (n1 * n7)) + n2))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 * n3) + n4) = n1) → ((((n4 * n5) + (n0 * n6)) = (((n4 * n7) + (n0 * n8)) + n2)) → (((n0 * (n6 + (n3 * n7))) + (n1 * n5)) = (((n0 * (n8 + (n3 * n5))) + (n1 * n7)) + n2))))))))))))) :=
  exportedNegative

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
