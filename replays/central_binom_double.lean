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
v n3
* 2 3
s 4
s 5
v n0
+ 6 7
s 3
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
= 15 0
imp 14 16
+ 9 7
= 18 5
imp 19 11
all 20
imp 21 11
v n6
s 23
+ 24 3
* 2 23
s 26
= 25 27
+ 2 7
* 1 15
s 30
= 29 31
imp 32 11
all 33
imp 34 11
v n2
* 7 31
+ 37 1
= 36 38
imp 39 11
all 40
imp 41 11
imp 42 11
imp 35 43
imp 44 11
s 36
+ 46 7
v n11
* 2 48
s 49
= 47 50
imp 51 11
all 52
imp 53 11
s 15
+ 55 7
* 46 3
s 57
= 56 58
imp 59 11
all 60
imp 61 11
v n4
* 7 58
+ 64 15
= 63 65
imp 66 11
all 67
imp 68 11
imp 69 11
imp 62 70
imp 71 11
* 46 15
s 73
+ 74 7
s 46
* 76 3
s 77
= 75 78
imp 79 11
all 80
imp 81 11
* 7 78
+ 83 73
= 63 84
imp 85 11
all 86
imp 87 11
imp 88 11
imp 82 89
imp 90 11
imp 72 91
imp 54 92
all 93
all 94
v n5
s 96
+ 97 7
v n9
* 2 99
s 100
s 101
* 102 15
s 103
= 98 104
imp 105 11
all 106
imp 107 11
* 7 104
+ 109 96
= 36 110
imp 111 11
all 112
imp 113 11
imp 114 11
imp 108 115
imp 116 11
imp 117 11
imp 95 118
imp 119 11
imp 120 11
imp 45 121
imp 122 11
imp 123 11
all 124
imp 125 11
imp 126 11
all 127
imp 128 11
s 48
= 47 130
imp 131 11
all 132
imp 133 11
imp 134 92
all 135
all 136
s 63
+ 138 7
s 99
s 140
* 141 15
s 142
= 139 143
imp 144 11
all 145
imp 146 11
* 7 143
+ 148 63
= 36 149
imp 150 11
all 151
imp 152 11
imp 153 11
imp 147 154
imp 155 11
imp 156 11
imp 137 157
imp 158 11
imp 159 11
imp 45 160
imp 161 11
imp 162 11
all 163
imp 164 11
imp 165 11
all 166
imp 167 11
v n8
= 47 169
imp 170 11
all 171
imp 172 11
imp 173 92
all 174
all 175
* 24 15
s 177
= 18 178
imp 179 11
all 180
imp 181 11
* 7 178
+ 183 3
= 36 184
imp 185 11
all 186
imp 187 11
imp 188 11
imp 182 189
imp 190 11
imp 191 11
imp 176 192
imp 193 11
imp 194 11
imp 45 195
imp 196 11
imp 197 11
all 198
imp 199 11
imp 200 11
all 201
imp 202 11
* 15 7
* 204 96
= 205 36
imp 206 11
imp 203 207
imp 208 11
imp 209 11
imp 168 210
imp 211 11
imp 212 11
imp 129 213
imp 214 11
imp 215 11
imp 28 216
imp 217 11
imp 218 11
all 219
imp 220 11
imp 221 11
all 222
imp 223 11
imp 224 11
all 225
imp 226 11
imp 227 11
all 228
imp 229 11
imp 22 230
imp 231 11
imp 17 232
imp 233 11
+ 3 1
* 2 235
s 236
+ 237 7
= 238 235
imp 239 11
all 240
imp 241 11
= 7 0
imp 242 243
+ 235 7
= 245 236
imp 246 11
all 247
imp 248 11
+ 23 1
+ 250 3
* 2 250
= 251 252
+ 48 1
* 2 254
= 47 255
imp 256 11
all 257
imp 258 11
imp 259 92
all 260
all 261
+ 99 1
* 2 263
s 264
* 265 15
s 266
= 98 267
imp 268 11
all 269
imp 270 11
* 7 267
+ 272 96
= 36 273
imp 274 11
all 275
imp 276 11
imp 277 11
imp 271 278
imp 279 11
imp 280 11
imp 262 281
imp 282 11
imp 283 11
imp 45 284
imp 285 11
imp 286 11
all 287
imp 288 11
imp 289 11
all 290
imp 291 11
= 47 254
imp 293 11
all 294
imp 295 11
imp 296 92
all 297
all 298
s 263
* 300 15
s 301
= 139 302
imp 303 11
all 304
imp 305 11
* 7 302
+ 307 63
= 36 308
imp 309 11
all 310
imp 311 11
imp 312 11
imp 306 313
imp 314 11
imp 315 11
imp 299 316
imp 317 11
imp 318 11
imp 45 319
imp 320 11
imp 321 11
all 322
imp 323 11
imp 324 11
all 325
imp 326 11
* 204 63
= 328 36
imp 329 11
imp 203 330
imp 331 11
imp 332 11
imp 327 333
imp 334 11
imp 335 11
imp 292 336
imp 337 11
imp 338 11
imp 253 339
imp 340 11
imp 341 11
all 342
imp 343 11
imp 344 11
all 345
imp 346 11
imp 347 11
all 348
imp 349 11
imp 350 11
all 351
imp 352 11
imp 249 353
imp 354 11
imp 244 355
imp 356 11
* 2 15
= 7 358
imp 357 359
imp 234 360
all 361
all 362
all 363"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
+ 380 17
= 1446 127
= 1046 127
imp 1448 89
all 1449
imp 1450 89
imp 1451 1306
= 128 446
imp 1453 89
all 1454
imp 1455 89
+ 597 112
= 1457 765
= 169 1047
imp 1459 89
all 1460
imp 1461 89
imp 1462 297
all 1463
all 1464
s 1179
* 1466 5
s 1467
= 1046 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 446
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 1484 89
imp 258 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 637 1323
imp 1494 89
all 1495
imp 1496 89
+ 1328 127
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
imp 1320 1506
imp 1507 89
imp 1508 89
imp 258 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 1378
imp 1518 89
imp 1519 89
imp 1493 1520
imp 1521 89
imp 1522 89
imp 1458 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1456 1537
imp 1538 89
imp 1452 1539
imp 1540 89
= 1046 636
imp 1542 89
all 1543
imp 1544 89
imp 1545 191
= 637 446
imp 1547 89
all 1548
imp 1549 89
+ 1022 112
= 1551 765
= 169 1085
imp 1553 89
all 1554
imp 1555 89
imp 1556 297
all 1557
all 1558
s 1321
* 1560 5
s 1561
= 637 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 258 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 1272
imp 1588 89
imp 1589 89
imp 1493 1590
imp 1591 89
imp 1592 89
imp 1552 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1550 1607
imp 1608 89
imp 1546 1609
imp 1610 89
s 638
+ 1612 1
= 1613 636
imp 1614 89
all 1615
imp 1616 89
imp 1617 216
= 1551 1222
= 169 1048
imp 1620 89
all 1621
imp 1622 89
imp 1623 297
all 1624
all 1625
s 1466
* 1627 5
s 1628
= 1046 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 446
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1626 1643
imp 1644 89
imp 1645 89
imp 258 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 446 127
* 59 1655
= 1656 17
imp 1657 89
imp 1146 1658
imp 1659 89
imp 1660 89
imp 1587 1661
imp 1662 89
imp 1663 89
imp 1654 1664
imp 1665 89
imp 1666 89
imp 1619 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 642 1681
imp 1682 89
imp 1618 1683
imp 1684 89
imp 1611 1685
imp 1541 1686
imp 1447 1687
all 1688
all 1689
all 1690
all 1691
all 1692
= 51 0
imp 180 1694
+ 127 112
= 1696 127
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1022 5
s 1705
= 1046 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 637 1706
imp 1732 89
all 1733
imp 1734 89
+ 1711 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1704 1744
imp 1745 89
imp 1746 89
imp 258 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
* 59 51
= 1756 17
imp 1757 89
imp 1146 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1731 1764
imp 1765 89
imp 1766 89
imp 1697 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1695 1783
imp 1784 89
all 1785
= 0 0
imp 186 1787
= 1696 446
= 1046 1224
imp 1790 89
all 1791
imp 1792 89
+ 1229 446
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1221 1802
imp 1803 89
imp 1804 89
imp 258 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 59 0
= 1814 17
imp 1815 89
imp 1146 1816
imp 1817 89
imp 1818 89
imp 1755 1819
imp 1820 89
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1789 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 204 1839
imp 1840 89
imp 1788 1841
imp 1842 89
imp 186 1843
all 1844
all 1845
= 637 380
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 740 127
imp 1852 89
all 1853
imp 1854 89
+ 848 112
= 1856 597
= 169 1466
imp 1858 89
all 1859
imp 1860 89
imp 1861 297
all 1862
all 1863
s 1187
* 1865 5
s 1866
= 637 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 258 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1272
imp 1893 89
imp 1894 89
imp 1348 1895
imp 1896 89
imp 1897 89
imp 1857 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 859 1
= 1917 380
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 740 636
imp 1923 89
all 1924
imp 1925 89
= 1856 1022
= 1046 1562
imp 1928 89
all 1929
imp 1930 89
+ 1567 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1559 1940
imp 1941 89
imp 1942 89
imp 258 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1661
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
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
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1402 1976
all 1977
all 1978
all 1979
all 1980
= 17 0
imp 1617 1982
* 59 590
= 1984 17
imp 1985 89
imp 1146 1986
imp 1987 89
imp 1988 89
imp 1587 1989
imp 1990 89
imp 1991 89
imp 1654 1992
imp 1993 89
imp 1994 89
imp 1619 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 642 2009
imp 2010 89
imp 1983 2011
imp 2012 89
= 17 8
imp 1611 2014
imp 1541 2015
imp 2013 2016
all 2017
all 2018
all 2019
all 2020
all 2021
= 18 112
= 637 17
imp 2024 89
all 2025
imp 2026 89
imp 2027 191
= 25 127
imp 2029 89
all 2030
imp 2031 89
= 1177 597
imp 1348 1275
imp 2034 89
imp 2035 89
imp 2033 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2032 2050
imp 2051 89
imp 2028 2052
imp 2053 89
imp 1427 2054
imp 2023 2055
all 2056
all 2057
all 2058
all 2059
+ 5 5
* 242 5
* 242 17
= 1 2063
= 2063 1
+ 51 51
* 2066 5
* 2066 17
= 2068 1
+ 244 244
* 51 17
+ 2071 2071
= 2072 1
+ 5 244
+ 17 2071
= 2075 25
hyp
spec 56 5 2077
refl 2074
law 2079
subst 2076 244 5 2078 2080
+ 1 2071
= 2072 2082
refl 2070
law 2084
subst 2083 244 5 2078 2085
subst 2073 2074 2061 2081 2086
* 2066 1
+ 55 55
= 2088 2089
+ 51 5
* 2091 1
+ 55 59
= 2092 2093
all 2094
spec 80 51 2077
spec 2095 51 2096
spec 2090 5 2097
subst 2069 2070 2061 2087 2098
* 1 17
= 2063 2100
= 1 2066
= 2066 1
+ 51 0
s 2104
= 2105 193
add0 51
law 2107
refl 2105
law 2109
subst 2106 2104 51 2108 2110
addS 51 0
law 2112
subst 2103 2105 242 2111 2113
refl 2066
law 2115
subst 2102 2066 242 2114 2116
refl 2062
law 2118
subst 2101 242 2066 2117 2119
subst 2065 2067 2061 2099 2120
subst 2064 2062 2061 2121 2119
* 242 112
s 2123
s 2124
+ 2125 1
= 2126 380
imp 2127 89
all 2128
imp 2129 89
imp 2130 1306
= 740 2124
imp 2132 89
all 2133
imp 2134 89
* 242 590
s 2136
= 1856 2137
* 242 1179
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 297
all 2145
all 2146
* 242 798
s 2148
s 2149
* 2150 5
s 2151
= 1046 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 446
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
imp 2165 89
imp 2147 2166
imp 2167 89
imp 2168 89
imp 258 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 1892 1378
imp 2178 89
imp 2179 89
imp 2177 2180
imp 2181 89
imp 2182 89
imp 2138 2183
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
imp 2135 2197
imp 2198 89
imp 2131 2199
imp 2200 89
= 2126 112
imp 2202 89
all 2203
imp 2204 89
imp 2205 1306
= 113 2124
imp 2207 89
all 2208
imp 2209 89
= 1312 2137
imp 2177 1381
imp 2212 89
imp 2213 89
imp 2211 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2210 2228
imp 2229 89
imp 2206 2230
imp 2231 89
s 2125
+ 2233 1
= 2234 380
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
= 740 2125
imp 2240 89
all 2241
imp 2242 89
s 2137
= 1856 2244
s 2140
= 169 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 297
all 2251
all 2252
s 2150
* 2254 5
s 2255
= 1046 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 446
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2253 2270
imp 2271 89
imp 2272 89
imp 258 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 1895
imp 2282 89
imp 2283 89
imp 2245 2284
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
imp 2243 2298
imp 2299 89
imp 2239 2300
imp 2301 89
* 242 127
s 2303
s 2304
s 2305
+ 2306 1
= 2307 636
imp 2308 89
all 2309
imp 2310 89
imp 2311 1306
= 637 2305
imp 2313 89
all 2314
imp 2315 89
* 242 597
s 2317
s 2318
= 1551 2319
* 242 1084
s 2321
s 2322
= 169 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 297
all 2328
all 2329
* 242 1036
s 2331
s 2332
s 2333
* 2334 5
s 2335
= 1046 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 446
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
imp 2349 89
imp 2330 2350
imp 2351 89
imp 2352 89
imp 258 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 1587 1378
imp 2362 89
imp 2363 89
imp 2361 2364
imp 2365 89
imp 2366 89
imp 2320 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2316 2381
imp 2382 89
imp 2312 2383
imp 2384 89
+ 2305 1
= 2386 127
imp 2387 89
all 2388
imp 2389 89
imp 2390 1982
= 128 2304
imp 2392 89
all 2393
imp 2394 89
= 1457 2318
= 169 2322
imp 2397 89
all 2398
imp 2399 89
imp 2400 297
all 2401
all 2402
* 2333 5
s 2404
= 1046 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 446
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
imp 2418 89
imp 2403 2419
imp 2420 89
imp 2421 89
imp 258 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 1517 1989
imp 2431 89
imp 2432 89
imp 2430 2433
imp 2434 89
imp 2435 89
imp 2396 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2395 2450
imp 2451 89
imp 2391 2452
imp 2453 89
= 2386 636
imp 2455 89
all 2456
imp 2457 89
imp 2458 191
= 637 2304
imp 2460 89
all 2461
imp 2462 89
= 1551 2318
imp 2430 1590
imp 2465 89
imp 2466 89
imp 2464 2467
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
imp 2478 89
all 2479
imp 2480 89
imp 2463 2481
imp 2482 89
imp 2459 2483
imp 2484 89
= 5 25
imp 2485 2486
imp 2454 2487
imp 2385 2488
* 242 446
s 2490
s 2491
s 2492
+ 2493 1
= 2494 638
imp 2495 89
all 2496
imp 2497 89
imp 2498 1982
= 1046 2492
imp 2500 89
all 2501
imp 2502 89
+ 1222 112
* 242 765
s 2505
s 2506
= 2504 2507
* 242 1047
s 2509
s 2510
= 169 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 297
all 2516
all 2517
s 2246
* 2519 5
s 2520
= 1046 2521
imp 2522 89
all 2523
imp 2524 89
* 1 2521
+ 2526 446
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2525 2532
imp 2533 89
imp 2534 89
imp 2518 2535
imp 2536 89
imp 2537 89
imp 258 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
= 637 1629
imp 2547 89
all 2548
imp 2549 89
+ 1634 127
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 1626 2559
imp 2560 89
imp 2561 89
imp 258 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 1989
imp 2571 89
imp 2572 89
imp 2546 2573
imp 2574 89
imp 2575 89
imp 2508 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2503 2590
imp 2591 89
imp 2499 2592
imp 2593 89
+ 2492 1
= 2595 446
imp 2596 89
all 2597
imp 2598 89
imp 2599 1306
+ 446 1
= 2601 2491
imp 2602 89
all 2603
imp 2604 89
+ 765 112
= 2606 2506
= 169 2510
imp 2608 89
all 2609
imp 2610 89
imp 2611 297
all 2612
all 2613
* 2246 5
s 2615
= 1046 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 446
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 89
imp 2614 2630
imp 2631 89
imp 2632 89
imp 258 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 637 1468
imp 2642 89
all 2643
imp 2644 89
+ 1473 127
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 1465 2654
imp 2655 89
imp 2656 89
imp 258 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 1378
imp 2666 89
imp 2667 89
imp 2641 2668
imp 2669 89
imp 2670 89
imp 2607 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2605 2685
imp 2686 89
imp 2600 2687
imp 2688 89
= 2595 638
imp 2690 89
all 2691
imp 2692 89
imp 2693 191
= 1046 2491
imp 2695 89
all 2696
imp 2697 89
= 2504 2506
imp 2570 1272
imp 2700 89
imp 2701 89
imp 2641 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2707 89
all 2708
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
imp 2698 2719
imp 2720 89
imp 2694 2721
imp 2722 89
imp 2723 2014
imp 2689 2724
imp 2594 2725
all 2726
s 2244
+ 2728 1
= 2729 848
imp 2730 89
all 2731
imp 2732 89
imp 2733 1982
+ 848 1
= 2735 2244
imp 2736 89
all 2737
imp 2738 89
+ 1187 112
= 2740 2150
* 242 1076
s 2742
s 2743
= 169 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 297
all 2749
all 2750
s 2323
* 2752 5
s 2753
= 1046 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 446
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2751 2768
imp 2769 89
imp 2770 89
imp 258 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
s 1076
= 169 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 297
all 2785
all 2786
s 1085
* 2788 5
s 2789
= 637 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 127
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2787 2804
imp 2805 89
imp 2806 89
imp 258 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 1989
imp 2816 89
imp 2817 89
imp 2779 2818
imp 2819 89
imp 2820 89
imp 2741 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2739 2835
imp 2836 89
imp 2734 2837
imp 2838 89
+ 2244 1
= 2840 590
imp 2841 89
all 2842
imp 2843 89
imp 2844 1306
= 1030 2137
imp 2846 89
all 2847
imp 2848 89
= 1035 2149
= 169 2743
imp 2851 89
all 2852
imp 2853 89
imp 2854 297
all 2855
all 2856
* 2323 5
s 2858
= 1046 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 446
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2857 2873
imp 2874 89
imp 2875 89
imp 258 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 1112 1378
imp 2885 89
imp 2886 89
imp 2884 2887
imp 2888 89
imp 2889 89
imp 2850 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2849 2904
imp 2905 89
imp 2845 2906
imp 2907 89
= 2840 848
imp 2909 89
all 2910
imp 2911 89
imp 2912 191
= 2735 2137
imp 2914 89
all 2915
imp 2916 89
= 2740 2149
imp 2815 1272
imp 2919 89
imp 2920 89
imp 2884 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2917 2938
imp 2939 89
imp 2913 2940
imp 2941 89
imp 2942 2014
imp 2908 2943
imp 2839 2944
all 2945
all 2946
s 2319
+ 2948 1
= 2949 636
imp 2950 89
all 2951
imp 2952 89
imp 2953 1982
= 637 2319
imp 2955 89
all 2956
imp 2957 89
= 1551 2333
* 242 1038
s 2960
s 2961
= 169 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 297
all 2967
all 2968
s 2511
* 2970 5
s 2971
= 1046 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 446
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
imp 2985 89
imp 2969 2986
imp 2987 89
imp 2988 89
imp 258 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 1992
imp 2998 89
imp 2999 89
imp 2959 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2958 3014
imp 3015 89
imp 2954 3016
imp 3017 89
+ 2319 1
= 3019 127
imp 3020 89
all 3021
imp 3022 89
imp 3023 1306
= 128 2318
imp 3025 89
all 3026
imp 3027 89
= 1457 2332
= 169 2961
imp 3030 89
all 3031
imp 3032 89
imp 3033 297
all 3034
all 3035
* 2511 5
s 3037
= 1046 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 446
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3036 3052
imp 3053 89
imp 3054 89
imp 258 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 1520
imp 3064 89
imp 3065 89
imp 3029 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3028 3080
imp 3081 89
imp 3024 3082
imp 3083 89
= 3019 636
imp 3085 89
all 3086
imp 3087 89
imp 3088 191
= 637 2318
imp 3090 89
all 3091
imp 3092 89
= 1551 2332
imp 3063 1590
imp 3095 89
imp 3096 89
imp 3094 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3093 3111
imp 3112 89
imp 3089 3113
imp 3114 89
imp 3115 2014
imp 3084 3116
imp 3018 3117
all 3118
all 3119
all 3120
s 2063
spec 2021 3122 2077
spec 3121 17 3123
spec 2947 1 3124
spec 2727 5 3125
spec 2489 5 3126
= 2307 5
imp 3128 89
all 3129
imp 3130 89
imp 3131 1306
= 8 2305
imp 3133 89
all 3134
imp 3135 89
= 1696 2319
imp 1755 1378
imp 3138 89
imp 3139 89
imp 2361 3140
imp 3141 89
imp 3142 89
imp 3137 3143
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
imp 3136 3157
imp 3158 89
imp 3132 3159
imp 3160 89
+ 17 51
+ 112 51
= 3163 1
+ 51 17
= 1 380
= 380 1
+ 1 112
= 113 3168
spec 15 17 2077
spec 3169 51 3170
= 1 3163
+ 17 0
s 3173
+ 112 0
s 3175
= 3176 193
add0 17
law 3178
refl 3174
law 3180
subst 3177 3173 17 3179 3181
addS 17 0
law 3183
subst 3164 3174 168 3182 3184
refl 3162
law 3186
subst 3172 3162 168 3185 3187
subst 3167 3162 3165 3171 3188
refl 168
law 3190
subst 3166 168 3165 3189 3191
subst 3164 3165 168 3192 3171
+ 127 51
= 7 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 1306
+ 3194 1
= 3200 5
imp 3201 89
all 3202
imp 3203 89
+ 597 51
+ 3205 112
= 3206 127
+ 1084 51
= 169 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 297
all 3213
all 3214
+ 1036 51
s 3216
* 3217 5
s 3218
= 637 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 127
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
imp 3232 89
imp 3215 3233
imp 3234 89
imp 3235 89
imp 258 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 1378
imp 3245 89
imp 3246 89
imp 1731 3247
imp 3248 89
imp 3249 89
imp 3207 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3204 3264
imp 3265 89
imp 3199 3266
imp 3267 89
* 242 3162
s 3122
* 242 3163
= 3271 1
+ 17 17
+ 51 3273
+ 51 3274
= 1 2125
= 2125 1
+ 3274 51
+ 112 112
+ 51 3279
+ 3280 51
= 3281 1
+ 3273 51
+ 51 3283
+ 3279 51
+ 51 3285
= 3286 313
= 3285 1
+ 17 3165
+ 112 313
+ 51 113
= 3290 3291
+ 127 8
+ 5 128
= 3293 3294
all 3295
spec 34 17 2077
spec 3296 51 3297
spec 3292 17 3298
+ 17 3162
+ 112 3163
= 3301 113
refl 3300
law 3303
subst 3302 3162 3165 3171 3304
+ 3279 1
+ 112 113
= 3306 3307
+ 127 5
+ 3309 1
= 3310 3293
all 3311
spec 23 17 2077
spec 3312 17 3313
spec 3308 51 3314
subst 3288 3300 3289 3305 3315
subst 3288 3289 3274 3299 3316
refl 3284
law 3318
subst 3287 3283 3274 3317 3319
+ 3280 1
+ 51 3306
= 3321 3322
+ 2091 1
+ 51 8
= 3324 3325
all 3326
spec 23 51 2077
spec 3327 3273 3328
spec 3323 51 3329
subst 3282 3284 3275 3320 3330
s 3274
= 1 3281
+ 3274 0
s 3334
+ 3280 0
s 3336
= 3337 193
add0 3274
law 3339
refl 3335
law 3341
subst 3338 3334 3274 3340 3342
addS 3274 0
law 3344
subst 3282 3335 3332 3343 3345
refl 3278
law 3347
subst 3333 3278 3332 3346 3348
= 2125 193
= 2124 1
s 3273
= 1 3285
+ 3273 0
s 3354
+ 3279 0
s 3356
= 3357 193
add0 3273
law 3359
refl 3355
law 3361
subst 3358 3354 3273 3360 3362
addS 3273 0
law 3364
subst 3288 3355 3352 3363 3365
refl 3283
law 3367
subst 3353 3283 3352 3366 3368
= 2124 193
= 2123 1
* 2066 112
= 3372 1
* 51 112
+ 3374 3374
= 3375 1
+ 112 3374
= 3377 113
spec 56 17 2077
refl 2075
law 3380
subst 3378 2071 17 3379 3381
+ 1 3374
= 3375 3383
refl 2072
law 3385
subst 3384 2071 17 3379 3386
subst 3376 2075 3273 3382 3387
spec 2090 17 2097
subst 3373 2072 3273 3388 3389
* 1 112
= 2123 3391
refl 2063
law 3393
subst 3392 242 2066 2117 3394
subst 3371 2068 3273 3390 3395
refl 3122
law 3397
subst 3370 2063 3273 3396 3398
subst 3351 3352 3283 3369 3399
subst 3351 3283 3274 3317 3400
refl 3270
law 3402
subst 3350 3122 3274 3401 3403
subst 3277 3332 3278 3349 3404
subst 3277 3278 3275 3331 3405
subst 3276 3270 3275 3406 3403
* 2066 3165
+ 51 112
* 2066 3409
= 3410 1
+ 3165 3165
+ 3409 3409
= 3413 1
+ 51 3289
+ 112 3409
+ 51 3416
= 3417 313
refl 3415
law 3419
subst 3418 3289 3274 3299 3420
+ 3409 1
= 3422 3291
spec 3327 17 3328
spec 3423 3165 3424
subst 3414 3415 3275 3421 3425
* 51 3165
+ 3427 3427
* 51 3409
+ 3429 3429
= 3430 1
+ 3165 3427
+ 3409 3429
= 3433 3422
= 3429 1
* 51 51
+ 3436 2071
+ 3436 3374
= 3438 1
+ 51 2071
+ 51 3374
= 3441 313
refl 3440
law 3443
subst 3442 2071 17 3379 3444
= 3438 3383
spec 56 51 2077
refl 3437
law 3448
subst 3446 3436 51 3447 3449
subst 3439 3440 3165 3445 3450
* 51 313
+ 3436 55
= 3452 3453
* 51 8
+ 244 55
= 3455 3456
all 3457
spec 74 51 2077
spec 3458 51 3459
spec 3454 17 3460
subst 3435 3437 3165 3451 3461
refl 3432
law 3463
subst 3434 3427 3165 3462 3464
+ 1 3429
= 3430 3466
refl 3428
law 3468
subst 3467 3427 3165 3462 3469
subst 3431 3432 3412 3465 3470
spec 2090 3165 2097
subst 3411 3428 3412 3471 3472
subst 3411 3412 3275 3426 3473
* 2066 3162
* 2066 3163
= 3476 2088
refl 3475
law 3478
subst 3477 3162 3165 3171 3479
* 1 3163
= 3271 3481
refl 3269
law 3483
subst 3482 242 2066 2117 3484
subst 3272 3475 3408 3480 3485
subst 3272 3408 3275 3474 3486
subst 3272 3275 3270 3407 3487
subst 3268 3269 3270 3488 2077
subst 3161 3162 168 3193 3489
mp 2302 3127 3490
+ 168 17
= 3492 3122
+ 380 112
= 3494 2124
imp 2390 191
imp 1517 1272
imp 3497 89
imp 3498 89
imp 2430 3499
imp 3500 89
imp 3501 89
imp 2396 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2395 3516
imp 3517 89
imp 3496 3518
imp 3519 89
imp 2485 3520
imp 3495 3521
+ 636 5
= 3523 2304
= 2595 17
imp 3525 89
all 3526
imp 3527 89
imp 3528 191
= 25 2491
imp 3530 89
all 3531
imp 3532 89
= 1177 2506
imp 2641 1275
imp 3535 89
imp 3536 89
imp 3534 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3533 3551
imp 3552 89
imp 3529 3553
imp 3554 89
imp 2723 3555
imp 3524 3556
all 3557
= 18 2491
= 2840 112
imp 3560 89
all 3561
imp 3562 89
imp 3563 191
= 113 2137
imp 3565 89
all 3566
imp 3567 89
= 1312 2149
imp 2884 1406
imp 3570 89
imp 3571 89
imp 3569 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3568 3586
imp 3587 89
imp 3564 3588
imp 3589 89
= 2840 17
imp 3591 89
all 3592
imp 3593 89
imp 3594 191
= 25 2137
imp 3596 89
all 3597
imp 3598 89
= 1177 2149
imp 2884 1275
imp 3601 89
imp 3602 89
imp 3600 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3599 3617
imp 3618 89
imp 3595 3619
imp 3620 89
imp 3590 3621
imp 3559 3622
all 3623
all 3624
spec 2059 3122 2077
spec 3625 168 3626
spec 3558 17 3627
spec 3522 5 3628
= 3494 1
= 1 2124
subst 3631 3122 3274 3401 3398
+ 3165 17
spec 3423 17 3424
= 3494 3168
refl 3492
law 3636
subst 3635 168 3165 3189 3637
subst 3630 3633 3274 3634 3638
subst 3630 3274 3122 3632 3639
mp 3493 3629 3640
mp 2201 3641 2077
mp 2232 3491 3642
mp 2201 3643 2077
subst 104 2061 2062 2122 3644
intro 3645
intro 3646
gen 3647
gen 3648
gen 3649
intro 3650
= 740 1706
imp 3652 89
all 3653
imp 3654 89
+ 1711 112
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 1704 3664
imp 3665 89
imp 3666 89
imp 258 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
spec 892 112 2077
= 1046 112
imp 3679 89
all 3680
imp 3681 89
imp 3682 1306
= 113 446
imp 3684 89
all 3685
imp 3686 89
= 1312 765
imp 1493 1381
imp 3689 89
imp 3690 89
imp 3688 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3687 3705
imp 3706 89
imp 3683 3707
imp 3708 89
= 2735 127
imp 3710 89
all 3711
imp 3712 89
imp 3713 1982
= 128 590
imp 3715 89
all 3716
imp 3717 89
= 1457 798
= 1046 1087
imp 3720 89
all 3721
imp 3722 89
+ 1092 446
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 1083 3732
imp 3733 89
imp 3734 89
imp 258 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 2433
imp 3744 89
imp 3745 89
imp 3719 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3718 3760
imp 3761 89
imp 3714 3762
imp 3763 89
= 1023 446
imp 3765 89
all 3766
imp 3767 89
= 112 0
imp 3768 3769
= 2601 597
imp 3771 89
all 3772
imp 3773 89
= 2606 1036
* 59 597
= 3776 17
imp 3777 89
imp 1146 3778
imp 3779 89
imp 3780 89
imp 2665 3781
imp 3782 89
imp 3783 89
imp 1075 3784
imp 3785 89
imp 3786 89
imp 3775 3787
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
imp 3798 89
all 3799
imp 3800 89
imp 3774 3801
imp 3802 89
imp 3770 3803
imp 3804 89
* 64 112
= 3806 17
+ 127 446
= 3808 590
+ 446 590
= 3810 597
= 2735 1323
imp 3812 89
all 3813
imp 3814 89
+ 1328 590
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 1320 3824
imp 3825 89
imp 3826 89
imp 258 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
= 740 1189
imp 3836 89
all 3837
imp 3838 89
+ 1194 112
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 3847 89
imp 1186 3848
imp 3849 89
imp 3850 89
imp 258 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 1250 112
+ 1222 1
= 3861 590
imp 3862 89
all 3863
imp 3864 89
imp 3865 1028
= 1030 765
imp 3867 89
all 3868
imp 3869 89
= 1035 1179
v n16
= 169 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 297
all 3877
all 3878
* 2780 5
s 3880
= 1046 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 446
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3894 89
imp 3879 3895
imp 3896 89
imp 3897 89
imp 258 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 1155
imp 3907 89
imp 3908 89
imp 3871 3909
imp 3910 89
imp 3911 89
all 3912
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
imp 3870 3923
imp 3924 89
imp 3866 3925
imp 3926 89
imp 3860 3927
imp 3859 3928
imp 1249 3929
imp 3835 3930
imp 3811 3931
+ 590 597
= 3933 765
= 1023 1468
imp 3935 89
all 3936
imp 3937 89
+ 1473 597
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 1465 3947
imp 3948 89
imp 3949 89
imp 258 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 740 1323
imp 3959 89
all 3960
imp 3961 89
+ 1328 112
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 1320 3971
imp 3972 89
imp 3973 89
imp 258 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
= 1373 127
+ 1187 1
= 3984 597
imp 3985 89
all 3986
imp 3987 89
= 446 0
imp 3988 3989
+ 597 1
= 3991 798
imp 3992 89
all 3993
imp 3994 89
+ 1036 112
= 3996 1084
v n17
= 169 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 297
all 4003
all 4004
s 1038
* 4006 5
s 4007
= 1046 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 446
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4005 4022
imp 4023 89
imp 4024 89
imp 258 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 637 1050
imp 4034 89
all 4035
imp 4036 89
+ 1055 127
= 17 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4045 89
imp 1045 4046
imp 4047 89
imp 4048 89
imp 258 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
* 59 798
= 4058 17
imp 4059 89
imp 1146 4060
imp 4061 89
imp 4062 89
imp 4057 4063
imp 4064 89
imp 4065 89
imp 4033 4066
imp 4067 89
imp 4068 89
imp 3997 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 3995 4083
imp 4084 89
imp 3990 4085
imp 4086 89
imp 3983 4087
imp 3982 4088
imp 1372 4089
imp 3958 4090
imp 3934 4091
all 4092
+ 597 765
= 4094 798
= 740 1468
imp 4096 89
all 4097
imp 4098 89
+ 1473 112
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
imp 1465 4108
imp 4109 89
imp 4110 89
imp 258 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
+ 1321 1
= 4120 765
imp 4121 89
all 4122
imp 4123 89
= 590 0
imp 4124 4125
+ 765 1
= 4127 1036
imp 4128 89
all 4129
imp 4130 89
+ 1179 112
= 4132 1047
v n18
= 169 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 297
all 4139
all 4140
s 3872
* 4142 5
s 4143
= 1046 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 446
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
imp 4157 89
imp 4141 4158
imp 4159 89
imp 4160 89
imp 258 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 637 3881
imp 4170 89
all 4171
imp 4172 89
+ 3886 127
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 3879 4182
imp 4183 89
imp 4184 89
imp 258 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
* 59 1036
= 4194 17
imp 4195 89
imp 1146 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 4169 4202
imp 4203 89
imp 4204 89
imp 4133 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4131 4219
imp 4220 89
imp 4126 4221
imp 4222 89
imp 1985 4223
imp 4119 4224
imp 1517 4225
imp 3743 4226
imp 4095 4227
all 4228
all 4229
+ 1466 1
= 4231 798
imp 4232 89
all 4233
imp 4234 89
= 597 0
imp 4235 4236
+ 798 1
= 4238 1179
imp 4239 89
all 4240
imp 4241 89
+ 1084 112
= 4243 1076
v n19
= 169 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 297
all 4250
all 4251
s 3998
* 4253 5
s 4254
= 1046 4255
imp 4256 89
all 4257
imp 4258 89
* 1 4255
+ 4260 446
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4259 4266
imp 4267 89
imp 4268 89
imp 4252 4269
imp 4270 89
imp 4271 89
imp 258 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 637 4008
imp 4281 89
all 4282
imp 4283 89
+ 4013 127
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 4005 4293
imp 4294 89
imp 4295 89
imp 258 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
* 59 1179
= 4305 17
imp 4306 89
imp 1146 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 4312 89
imp 4280 4313
imp 4314 89
imp 4315 89
imp 4244 4316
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
imp 4242 4330
imp 4331 89
imp 4237 4332
imp 4333 89
imp 3777 4334
imp 1146 4335
imp 2665 4336
imp 1075 4337
imp 3775 4338
all 4339
all 4340
all 4341
+ 1085 1
= 4343 1036
imp 4344 89
all 4345
imp 4346 89
imp 4347 1028
+ 1036 1
= 4349 1084
imp 4350 89
all 4351
imp 4352 89
+ 1047 112
= 4354 1038
v n20
= 169 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 297
all 4361
all 4362
s 4134
* 4364 5
s 4365
= 1046 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 446
= 17 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 89
imp 4363 4380
imp 4381 89
imp 4382 89
imp 258 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 637 4144
imp 4392 89
all 4393
imp 4394 89
+ 4149 127
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 89
imp 4141 4404
imp 4405 89
imp 4406 89
imp 258 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 1152
imp 4416 89
imp 4417 89
imp 4391 4418
imp 4419 89
imp 4420 89
imp 4355 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4353 4435
imp 4436 89
imp 4348 4437
imp 4438 89
imp 1251 4439
imp 1146 4440
imp 1112 4441
imp 3906 4442
imp 3871 4443
all 4444
all 4445
all 4446
all 4447
= 1177 1084
+ 1048 1
= 4450 590
imp 4451 89
all 4452
imp 4453 89
imp 4454 1028
= 1030 1047
imp 4456 89
all 4457
imp 4458 89
= 1035 3872
v n21
= 169 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 297
all 4466
all 4467
s 4245
* 4469 5
s 4470
= 1046 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 446
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4468 4485
imp 4486 89
imp 4487 89
imp 258 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 1155
imp 4497 89
imp 4498 89
imp 4460 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4459 4513
imp 4514 89
imp 4455 4515
imp 4516 89
imp 1251 4517
imp 1146 4518
imp 1249 4519
imp 4033 4520
imp 4449 4521
all 4522
all 4523
all 4524
all 4525
all 4526
spec 1444 590 2077
spec 4527 127 4528
spec 4448 112 4529
spec 4342 446 4530
spec 4230 17 4531
spec 4093 1 4532
spec 3932 5 4533
= 3810 1
+ 590 446
= 1 4536
+ 1 590
= 1030 4538
spec 15 446 2077
spec 4539 127 4540
refl 1655
law 4542
subst 4537 1655 3808 4541 4543
subst 4535 1655 590 2077 4544
mp 3809 4534 4545
mp 1214 4546 2077
mp 3675 4547 2077
mp 1249 4548 2077
* 5 17
* 4550 127
= 4551 1
* 59 112
= 1655 590
imp 1027 3769
imp 1112 3781
imp 4556 89
imp 4557 89
imp 1075 4558
imp 4559 89
imp 4560 89
imp 1037 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 1034 4575
imp 4576 89
imp 4555 4577
imp 4578 89
= 3861 597
imp 4580 89
all 4581
imp 4582 89
imp 4583 1028
= 3991 765
imp 4585 89
all 4586
imp 4587 89
= 3996 1179
imp 4057 1152
imp 4590 89
imp 4591 89
imp 3906 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4588 4609
imp 4610 89
imp 4584 4611
imp 4612 89
= 4536 597
= 740 1224
imp 4615 89
all 4616
imp 4617 89
+ 1229 112
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 1221 4627
imp 4628 89
imp 4629 89
imp 258 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
* 70 127
= 4639 112
imp 4638 4640
imp 1214 4641
imp 3835 4642
imp 4614 4643
imp 4613 4644
= 3984 765
imp 4646 89
all 4647
imp 4648 89
imp 4649 3989
= 4127 798
imp 4651 89
all 4652
imp 4653 89
= 4132 1084
imp 4193 4063
imp 4656 89
imp 4657 89
imp 4033 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4654 4675
imp 4676 89
imp 4650 4677
imp 4678 89
+ 597 590
= 4680 765
imp 3859 3983
imp 1517 4682
imp 3958 4683
imp 4681 4684
imp 4679 4685
all 4686
= 4120 798
imp 4688 89
all 4689
imp 4690 89
imp 4691 4125
= 4238 1036
imp 4693 89
all 4694
imp 4695 89
= 4243 1047
imp 4304 4199
imp 4698 89
imp 4699 89
imp 4169 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4696 4717
imp 4718 89
imp 4692 4719
imp 4720 89
+ 765 597
= 4722 798
imp 3982 1985
imp 2665 4724
imp 3743 4725
imp 4723 4726
imp 4721 4727
all 4728
all 4729
= 4231 1036
imp 4731 89
all 4732
imp 4733 89
imp 4734 4236
= 4349 1179
imp 4736 89
all 4737
imp 4738 89
= 4354 1076
imp 4415 4310
imp 4741 89
imp 4742 89
imp 4280 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4739 4760
imp 4761 89
imp 4735 4762
imp 4763 89
imp 1146 3777
imp 1112 4765
imp 1075 4766
imp 1037 4767
imp 4764 4768
all 4769
all 4770
all 4771
= 4343 1179
imp 4773 89
all 4774
imp 4775 89
imp 4776 1028
+ 1179 1
= 4778 1084
imp 4779 89
all 4780
imp 4781 89
+ 1076 112
= 4783 1038
= 637 4255
imp 4785 89
all 4786
imp 4787 89
+ 4260 127
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 4252 4797
imp 4798 89
imp 4799 89
imp 258 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 1152
imp 4809 89
imp 4810 89
imp 4391 4811
imp 4812 89
imp 4813 89
imp 4784 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4782 4828
imp 4829 89
imp 4777 4830
imp 4831 89
imp 4057 1252
imp 3906 4833
imp 4589 4834
imp 4832 4835
all 4836
all 4837
all 4838
all 4839
imp 4033 1253
imp 4449 4841
imp 4517 4842
all 4843
all 4844
all 4845
all 4846
all 4847
spec 1262 590 2077
spec 4848 446 4849
spec 4840 112 4850
spec 4772 127 4851
spec 4730 17 4852
spec 4687 5 4853
spec 4645 1 4854
mp 4579 4855 2077
mp 4554 4856 2077
mp 1214 4857 2077
mp 1249 4858 2077
mp 3675 4859 2077
* 5 112
* 1 4861
* 69 127
= 1 4863
= 4863 1
* 4550 1
* 5 70
= 4866 4867
spec 86 1 2077
spec 85 5 4869
spec 4868 112 4870
* 1 127
= 4863 4872
= 70 2100
spec 66 5 2077
spec 4874 1 4875
refl 4553
law 4877
subst 4873 59 64 4876 4878
subst 4865 3806 4862 4871 4879
subst 4864 4553 4862 4880 4878
subst 4552 4862 4553 4881 4871
subst 4552 4553 17 4860 4882
mp 3807 4549 4883
mp 3805 2077 4884
intro 4885
gen 4886
mp 3677 3678 4887
intro 4888
dne 4889
mp 3764 2077 4890
intro 4891
gen 4892
mp 3677 3678 4893
intro 4894
dne 4895
mp 3709 2077 4896
intro 4897
gen 4898
mp 3677 3678 4899
intro 4900
dne 4901
intro 4902
intro 4903
gen 4904
gen 4905
gen 4906
gen 4907
mp 2060 3651 4908
intro 4909
s 848
+ 4911 1
= 4912 638
imp 4913 89
all 4914
imp 4915 89
imp 4916 3769
= 1046 848
imp 4918 89
all 4919
imp 4920 89
= 2504 1187
= 1046 2790
imp 4923 89
all 4924
imp 4925 89
+ 2795 446
= 17 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
imp 4934 89
imp 2787 4935
imp 4936 89
imp 4937 89
imp 258 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 2570 3781
imp 4947 89
imp 4948 89
imp 4946 4949
imp 4950 89
imp 4951 89
imp 4922 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4921 4966
imp 4967 89
imp 4917 4968
imp 4969 89
imp 4916 191
imp 4946 2702
imp 4972 89
imp 4973 89
imp 4922 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4921 4988
imp 4989 89
imp 4971 4990
imp 4991 89
= 112 1
imp 4992 4993
imp 4970 4994
s 1022
+ 4996 1
= 4997 848
imp 4998 89
all 4999
imp 5000 89
imp 5001 1306
= 2735 1022
imp 5003 89
all 5004
imp 5005 89
= 2740 1321
= 169 4006
imp 5008 89
all 5009
imp 5010 89
imp 5011 297
all 5012
all 5013
s 1048
* 5015 5
s 5016
= 1046 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 446
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
imp 5030 89
imp 5014 5031
imp 5032 89
imp 5033 89
imp 258 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 2815 1378
imp 5043 89
imp 5044 89
imp 5042 5045
imp 5046 89
imp 5047 89
imp 5007 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5006 5062
imp 5063 89
imp 5002 5064
imp 5065 89
imp 5001 191
imp 5042 2921
imp 5068 89
imp 5069 89
imp 5007 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5006 5084
imp 5085 89
imp 5067 5086
imp 5087 89
imp 5088 104
imp 5066 5089
all 5090
s 1222
+ 5092 1
= 5093 112
imp 5094 89
all 5095
imp 5096 89
imp 5097 1306
= 113 1222
imp 5099 89
all 5100
imp 5101 89
= 1312 1466
= 169 4142
imp 5104 89
all 5105
imp 5106 89
imp 5107 297
all 5108
all 5109
s 2780
* 5111 5
s 5112
= 1046 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 446
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 89
imp 5110 5127
imp 5128 89
imp 5129 89
imp 258 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 1381
imp 5139 89
imp 5140 89
imp 5103 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5102 5155
imp 5156 89
imp 5098 5157
imp 5158 89
imp 5097 191
imp 5138 1406
imp 5161 89
imp 5162 89
imp 5103 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5102 5177
imp 5178 89
imp 5160 5179
imp 5180 89
imp 5181 104
imp 5159 5182
all 5183
all 5184
spec 1432 636 2077
spec 5185 380 5186
spec 5091 17 5187
spec 4995 8 5188
mp 2013 5189 2077
= 2735 446
imp 5191 89
all 5192
imp 5193 89
imp 5194 1982
= 2601 590
imp 5196 89
all 5197
imp 5198 89
= 2606 798
imp 2665 1989
imp 5201 89
imp 5202 89
imp 3743 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5199 5220
imp 5221 89
imp 5195 5222
imp 5223 89
= 2735 638
imp 5225 89
all 5226
imp 5227 89
imp 5228 191
= 1046 590
imp 5230 89
all 5231
imp 5232 89
= 2504 798
imp 3743 2702
imp 5235 89
imp 5236 89
imp 5234 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5233 5251
imp 5252 89
imp 5229 5253
imp 5254 89
= 25 0
imp 4916 5256
+ 590 127
* 59 5258
= 5259 17
imp 5260 89
imp 1146 5261
imp 5262 89
imp 5263 89
imp 2570 5264
imp 5265 89
imp 5266 89
imp 4946 5267
imp 5268 89
imp 5269 89
imp 4922 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 4921 5284
imp 5285 89
imp 5257 5286
imp 5287 89
imp 5255 5288
imp 5224 5289
imp 1027 1306
imp 1075 2887
imp 5292 89
imp 5293 89
imp 1037 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 1034 5308
imp 5309 89
imp 5291 5310
imp 5311 89
= 1023 848
imp 5313 89
all 5314
imp 5315 89
imp 5316 191
= 2735 597
imp 5318 89
all 5319
imp 5320 89
= 2740 1036
imp 1075 2921
imp 5323 89
imp 5324 89
imp 5322 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5321 5339
imp 5340 89
imp 5317 5341
imp 5342 89
imp 5001 216
imp 2815 1661
imp 5345 89
imp 5346 89
imp 5042 5347
imp 5348 89
imp 5349 89
imp 5007 5350
imp 5351 89
imp 5352 89
all 5353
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
imp 5006 5364
imp 5365 89
imp 5344 5366
imp 5367 89
imp 5343 5368
imp 5312 5369
all 5370
= 3861 112
imp 5372 89
all 5373
imp 5374 89
imp 5375 1306
= 113 765
imp 5377 89
all 5378
imp 5379 89
= 1312 1179
imp 3906 1381
imp 5382 89
imp 5383 89
imp 5381 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5380 5398
imp 5399 89
imp 5376 5400
imp 5401 89
= 3861 380
imp 5403 89
all 5404
imp 5405 89
imp 5406 191
= 740 765
imp 5408 89
all 5409
imp 5410 89
= 1856 1179
imp 3906 1895
imp 5413 89
imp 5414 89
imp 5412 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5411 5429
imp 5430 89
imp 5407 5431
imp 5432 89
= 5093 380
imp 5434 89
all 5435
imp 5436 89
imp 5437 216
= 740 1222
imp 5439 89
all 5440
imp 5441 89
= 1856 1466
imp 5138 1954
imp 5444 89
imp 5445 89
imp 5443 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5442 5460
imp 5461 89
imp 5438 5462
imp 5463 89
imp 5433 5464
imp 5402 5465
all 5466
all 5467
spec 1980 127 2077
spec 5468 112 5469
spec 5371 5 5470
spec 5290 1 5471
mp 1541 5472 2077
mp 1611 5473 2077
mp 1685 5190 5474
intro 5475
intro 5476
intro 5477
gen 5478
gen 5479
gen 5480
gen 5481
gen 5482
mp 2022 4910 5483
intro 5484
imp 1305 89
= 112 17
imp 5487 89
= 17 112
imp 5489 89
imp 4993 89
= 637 5
imp 5492 89
all 5493
imp 5494 89
imp 5491 5495
imp 710 5496
spec 210 17 2077
spec 5497 112 5498
= 1046 5
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
= 8 446
imp 5505 89
all 5506
imp 5507 89
imp 5504 5508
spec 240 112 2077
spec 5509 17 5510
mp 5486 5511 2077
mp 1311 5499 5512
= 1 112
refl 17
law 5515
subst 5514 17 112 2077 5516
mp 5487 2077 5517
intro 5518
mp 5490 5513 5519
= 18 0
imp 1617 5521
* 59 4536
= 5523 17
imp 5524 89
imp 1146 5525
imp 5526 89
imp 5527 89
imp 1587 5528
imp 5529 89
imp 5530 89
imp 1654 5531
imp 5532 89
imp 5533 89
imp 1619 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 642 5548
imp 5549 89
imp 5522 5550
imp 5551 89
imp 1545 1306
imp 1493 2364
imp 5554 89
imp 5555 89
imp 1552 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 1550 5570
imp 5571 89
imp 5553 5572
imp 5573 89
imp 1451 1982
imp 1493 2433
imp 5576 89
imp 5577 89
imp 1458 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 1456 5592
imp 5593 89
imp 5575 5594
imp 5595 89
= 3523 446
imp 5194 3769
imp 3743 3784
imp 5599 89
imp 5600 89
imp 5200 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5199 5615
imp 5616 89
imp 5598 5617
imp 5618 89
= 113 0
imp 4916 5620
+ 597 127
* 59 5622
= 5623 17
imp 5624 89
imp 1146 5625
imp 5626 89
imp 5627 89
imp 2570 5628
imp 5629 89
imp 5630 89
imp 4946 5631
imp 5632 89
imp 5633 89
imp 4922 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 4921 5648
imp 5649 89
imp 5621 5650
imp 5651 89
imp 5255 5652
imp 5619 5653
imp 5597 5654
+ 638 17
= 5656 590
imp 5657 5370
all 5658
+ 848 17
= 5660 597
imp 4583 1306
imp 4057 1378
imp 5663 89
imp 5664 89
imp 3906 5665
imp 5666 89
imp 5667 89
imp 4589 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 4588 5682
imp 5683 89
imp 5662 5684
imp 5685 89
= 3861 1022
imp 5687 89
all 5688
imp 5689 89
imp 5690 191
= 1023 765
imp 5692 89
all 5693
imp 5694 89
+ 1321 112
= 5696 1179
= 637 5017
imp 5698 89
all 5699
imp 5700 89
+ 5022 127
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 5014 5710
imp 5711 89
imp 5712 89
imp 258 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 1272
imp 5722 89
imp 5723 89
imp 3906 5724
imp 5725 89
imp 5726 89
imp 5697 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5695 5741
imp 5742 89
imp 5691 5743
imp 5744 89
= 5093 1022
imp 5746 89
all 5747
imp 5748 89
imp 5749 216
= 1023 1222
imp 5751 89
all 5752
imp 5753 89
= 5696 1466
imp 5721 1661
imp 5756 89
imp 5757 89
imp 5138 5758
imp 5759 89
imp 5760 89
imp 5755 5761
imp 5762 89
imp 5763 89
all 5764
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
imp 5754 5775
imp 5776 89
imp 5750 5777
imp 5778 89
imp 5745 5779
imp 5686 5780
imp 5661 5781
all 5782
all 5783
= 1446 765
= 3984 127
imp 5786 89
all 5787
imp 5788 89
imp 5789 1306
= 128 798
imp 5791 89
all 5792
imp 5793 89
= 1457 1084
imp 4033 1520
imp 5796 89
imp 5797 89
imp 5795 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5794 5812
imp 5813 89
imp 5790 5814
imp 5815 89
= 3984 636
imp 5817 89
all 5818
imp 5819 89
imp 5820 191
= 637 798
imp 5822 89
all 5823
imp 5824 89
= 1551 1084
imp 4033 1590
imp 5827 89
imp 5828 89
imp 5826 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5825 5843
imp 5844 89
imp 5821 5845
imp 5846 89
+ 1865 1
= 5848 636
imp 5849 89
all 5850
imp 5851 89
imp 5852 216
= 637 1187
imp 5854 89
all 5855
imp 5856 89
= 1551 1085
= 169 4253
imp 5859 89
all 5860
imp 5861 89
imp 5862 297
all 5863
all 5864
s 4006
* 5866 5
s 5867
= 1046 5868
imp 5869 89
all 5870
imp 5871 89
* 1 5868
+ 5873 446
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
imp 5881 89
imp 5865 5882
imp 5883 89
imp 5884 89
imp 258 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 1664
imp 5894 89
imp 5895 89
imp 5858 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5857 5910
imp 5911 89
imp 5853 5912
imp 5913 89
imp 5847 5914
imp 5816 5915
imp 5785 5916
all 5917
all 5918
all 5919
spec 1692 127 2077
spec 5920 112 5921
spec 5784 1 5922
spec 5659 17 5923
spec 5655 5 5924
mp 1852 5925 2077
mp 5596 5926 2077
mp 5574 5927 2077
mp 5552 2077 5928
intro 5929
gen 5930
mp 1854 5520 5931
intro 5932
dne 5933
mp 1975 2077 5934
intro 5935
imp 1617 191
imp 1654 1590
imp 5938 89
imp 5939 89
imp 1619 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 642 5954
imp 5955 89
imp 5937 5956
imp 5957 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 5962 89
all 5963
imp 5964 89
imp 5965 1694
= 113 112
imp 5967 89
all 5968
imp 5969 89
= 1312 590
imp 1372 1761
imp 5972 89
imp 5973 89
imp 1214 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5970 5991
imp 5992 89
imp 5966 5993
imp 5994 89
imp 5965 1306
imp 1214 1381
imp 5997 89
imp 5998 89
imp 5971 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5970 6013
imp 6014 89
imp 5996 6015
imp 6016 89
= 637 127
imp 6018 89
all 6019
imp 6020 89
imp 6021 1982
= 128 127
imp 6023 89
all 6024
imp 6025 89
= 1457 597
imp 1348 2433
imp 6028 89
imp 6029 89
imp 6027 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6026 6044
imp 6045 89
imp 6022 6046
imp 6047 89
imp 6021 191
imp 1348 3499
imp 6050 89
imp 6051 89
imp 6027 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6026 6066
imp 6067 89
imp 6049 6068
imp 6069 89
= 17 1
imp 6070 6071
imp 6048 6072
= 1046 446
imp 6074 89
all 6075
imp 6076 89
imp 6077 1306
= 2601 446
imp 6079 89
all 6080
imp 6081 89
= 2606 765
imp 1493 2668
imp 6084 89
imp 6085 89
imp 6083 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6082 6100
imp 6101 89
imp 6078 6102
imp 6103 89
imp 6077 191
imp 2665 1272
imp 6106 89
imp 6107 89
imp 1493 6108
imp 6109 89
imp 6110 89
imp 6083 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6082 6125
imp 6126 89
imp 6105 6127
imp 6128 89
imp 6129 104
imp 6104 6130
all 6131
= 2735 112
imp 6133 89
all 6134
imp 6135 89
imp 6136 1306
= 113 590
imp 6138 89
all 6139
imp 6140 89
= 1312 798
imp 3743 1381
imp 6143 89
imp 6144 89
imp 6142 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6141 6159
imp 6160 89
imp 6137 6161
imp 6162 89
imp 6136 191
imp 3743 1406
imp 6165 89
imp 6166 89
imp 6142 6167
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
imp 6141 6181
imp 6182 89
imp 6164 6183
imp 6184 89
imp 6185 104
imp 6163 6186
all 6187
all 6188
spec 1432 17 2077
spec 6189 17 6190
spec 6132 5 6191
spec 6073 51 6192
= 7 127
imp 6194 89
all 6195
imp 6196 89
imp 6197 1982
= 1457 127
imp 1731 2433
imp 6200 89
imp 6201 89
imp 6199 6202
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
imp 6213 89
all 6214
imp 6215 89
imp 710 6216
imp 6217 89
imp 6198 6218
imp 6219 89
subst 6220 112 17 2077 2077
mp 6017 6193 6221
spec 1785 17 2077
mp 5995 6222 6223
refl 5
law 6225
subst 5961 5 51 6224 6226
= 313 51
= 1 5
imp 1611 191
imp 1545 6230
= 2735 17
imp 6232 89
all 6233
imp 6234 89
imp 6235 191
= 25 590
imp 6237 89
all 6238
imp 6239 89
= 1177 798
imp 3743 1275
imp 6242 89
imp 6243 89
imp 6241 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6240 6258
imp 6259 89
imp 6236 6260
imp 6261 89
imp 6262 191
imp 6235 6263
all 6264
spec 1300 112 2077
spec 6265 168 6266
spec 6231 1 6267
= 7 636
imp 6269 89
all 6270
imp 6271 89
= 1 127
refl 112
law 6274
subst 6273 112 17 2077 6275
spec 92 168 2077
subst 6272 17 112 6276 6277
mp 1850 6268 6278
mp 1916 6279 2077
refl 1
law 6281
subst 6229 1 0 6280 6282
subst 6228 0 1 6283 2108
subst 5960 51 5 6227 6284
refl 8
law 6286
subst 5959 8 51 6285 6287
imp 6272 1694
= 1551 127
imp 1587 1761
imp 6291 89
imp 6292 89
imp 1731 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 5495 6310
imp 6311 89
imp 6289 6312
imp 6313 89
= 380 193
subst 6315 17 112 6276 3191
spec 1785 168 2077
subst 6314 168 380 6316 6317
subst 5958 51 8 6288 6318
mp 1975 2077 6319
intro 6320
mp 5488 5936 6321
intro 6322
dne 6323
mp 1975 2077 6324
intro 6325
= 13 0
imp 1451 191
imp 1493 3499
imp 6329 89
imp 6330 89
imp 1458 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 1456 6345
imp 6346 89
imp 6328 6347
imp 6348 89
imp 6349 191
imp 1451 6350
spec 6265 17 6266
spec 6351 5 6352
mp 1305 6353 2077
mp 1402 6354 2077
subst 5961 5 0 6355 6226
= 2 0
= 113 380
imp 6358 89
all 6359
imp 6360 89
imp 710 5503
imp 1451 6362
= 2735 5
imp 6364 89
all 6365
imp 6366 89
imp 108 6367
imp 6235 6368
all 6369
spec 125 380 2077
spec 6370 17 6371
spec 6363 168 6372
mp 1305 6373 2077
spec 102 17 2077
mp 6361 6374 6375
mp 1850 6268 6376
mp 1916 6377 2077
subst 6229 1 0 6378 6282
add0 0
law 6380
subst 6357 0 1 6379 6381
subst 6327 0 5 6356 6382
subst 5959 8 0 6383 6287
= 1613 5
imp 6385 89
all 6386
imp 6387 89
imp 6388 1787
= 8 638
imp 6390 89
all 6391
imp 6392 89
= 1696 1222
imp 1654 1822
imp 6395 89
imp 6396 89
imp 6394 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6393 6411
imp 6412 89
imp 6389 6413
imp 6414 89
imp 6388 6415
spec 1845 380 2077
spec 6416 168 6417
= 1613 6
imp 6419 89
all 6420
imp 6421 89
imp 5503 6422
spec 175 380 2077
spec 6423 17 6424
mp 1305 6425 2077
mp 1921 6418 6426
subst 5958 0 8 6384 6427
mp 1975 2077 6428
intro 6429
mp 5486 6326 6430
intro 6431
dne 6432
intro 6433
intro 6434
gen 6435
gen 6436
gen 6437
gen 6438
mp 1981 5485 6439
intro 6440
refl 0
law 6442
intro 6443
mp 1788 2077 6444
= 169 17
imp 6446 89
all 6447
imp 6448 89
spec 181 5 2077
= 740 5
imp 6451 89
all 6452
imp 6453 89
imp 108 6454
imp 1267 6455
imp 108 5495
imp 2027 6457
all 6458
spec 125 6 2077
spec 6459 1 6460
spec 6456 5 6461
mp 186 6462 2077
mp 204 6463 2077
mp 6449 6450 6464
intro 6465
dne 6466
intro 6467
mp 1840 6445 6468
intro 6469
intro 6470
gen 6471
gen 6472
mp 1846 6441 6473
intro 6474
spec 892 1 2077
imp 6449 1694
= 25 17
imp 6478 89
all 6479
imp 6480 89
= 1177 446
imp 1249 1761
imp 6483 89
imp 6484 89
imp 1813 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6481 6502
imp 6503 89
imp 6477 6504
imp 6505 89
* 52 51
= 6507 1
+ 5 0
= 6509 5
= 3173 17
= 1756 5
imp 6512 5995
imp 917 6513
imp 1016 6514
imp 1016 6515
imp 6511 6516
= 3175 112
= 1046 1121
imp 6519 89
all 6520
imp 6521 89
+ 1126 446
= 17 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6522 6528
imp 6529 89
imp 6530 89
imp 1119 6531
imp 6532 89
imp 6533 89
imp 258 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
= 637 1121
imp 6543 89
all 6544
imp 6545 89
+ 1126 127
= 17 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
imp 6554 89
imp 1119 6555
imp 6556 89
imp 6557 89
imp 258 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6021 1694
imp 1517 1761
imp 6568 89
imp 6569 89
imp 1348 6570
imp 6571 89
imp 6572 89
imp 6027 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6026 6587
imp 6588 89
imp 6567 6589
imp 6590 89
imp 1757 6591
imp 917 6592
imp 6566 6593
imp 6542 6594
imp 6518 6595
all 6596
+ 127 0
= 6598 127
imp 6077 1694
imp 2665 1761
imp 6601 89
imp 6602 89
imp 1493 6603
imp 6604 89
imp 6605 89
imp 6083 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6082 6620
imp 6621 89
imp 6600 6622
imp 6623 89
imp 1757 6624
imp 917 6625
imp 1755 6626
imp 1731 6627
imp 6599 6628
all 6629
all 6630
= 2735 590
imp 6632 89
all 6633
imp 6634 89
imp 6635 1694
= 1030 590
imp 6637 89
all 6638
imp 6639 89
= 1035 798
imp 1112 1761
imp 6642 89
imp 6643 89
imp 3743 6644
imp 6645 89
imp 6646 89
imp 6641 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6640 6661
imp 6662 89
imp 6636 6663
imp 6664 89
imp 1757 6665
imp 1146 6666
imp 1249 6667
imp 1813 6668
imp 6482 6669
all 6670
all 6671
all 6672
= 1023 597
imp 6674 89
all 6675
imp 6676 89
imp 6677 1028
= 3991 597
imp 6679 89
all 6680
imp 6681 89
= 3996 1036
imp 1075 4592
imp 6684 89
imp 6685 89
imp 6683 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6682 6700
imp 6701 89
imp 6678 6702
imp 6703 89
imp 1251 6704
imp 1146 6705
imp 1372 6706
imp 1214 6707
imp 5971 6708
all 6709
all 6710
all 6711
all 6712
imp 1251 3927
imp 1146 6714
imp 1249 6715
imp 1348 6716
imp 2033 6717
all 6718
all 6719
all 6720
all 6721
all 6722
spec 1444 5 2077
spec 6723 5 6724
spec 6713 51 6725
spec 6673 0 6726
spec 6631 1 6727
spec 6597 1 6728
spec 6517 51 6729
add0 5
law 6731
mp 6510 6730 6732
mp 847 6733 2077
mp 847 6734 2077
mp 312 6735 2077
* 5 51
* 6737 51
= 6738 1
spec 53 1 2077
= 6738 52
refl 6507
law 6742
subst 6741 52 1 6740 6743
subst 6739 52 1 6740 6744
mp 6508 6736 6745
mp 6506 2077 6746
intro 6747
gen 6748
mp 891 6476 6749
intro 6750
dne 6751
gen 6752
mp 1786 6475 6753
intro 6754
imp 4638 89
all 6756
spec 892 127 2077
imp 4916 5521
imp 2570 5528
imp 6760 89
imp 6761 89
imp 4946 6762
imp 6763 89
imp 6764 89
imp 4922 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 4921 6779
imp 6780 89
imp 6759 6781
imp 6782 89
+ 112 17
= 6784 0
imp 5001 6785
* 59 4680
= 6787 17
imp 6788 89
imp 1146 6789
imp 6790 89
imp 6791 89
imp 2815 6792
imp 6793 89
imp 6794 89
imp 5042 6795
imp 6796 89
imp 6797 89
imp 5007 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 5006 6812
imp 6813 89
imp 6786 6814
imp 6815 89
= 1696 0
imp 5749 6817
* 59 4722
= 6819 17
imp 6820 89
imp 1146 6821
imp 6822 89
imp 6823 89
imp 5721 6824
imp 6825 89
imp 6826 89
imp 5138 6827
imp 6828 89
imp 6829 89
imp 5755 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 5754 6844
imp 6845 89
imp 6818 6846
imp 6847 89
* 638 1
* 1120 6849
* 6850 1696
* 1022 17
= 6851 6852
= 169 1321
imp 6854 89
all 6855
imp 6856 89
imp 6857 297
all 6858
all 6859
* 1222 112
s 6861
+ 6862 1
* 5092 5
s 6864
= 6863 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 6861
= 17 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
imp 6878 89
imp 6860 6879
imp 6880 89
imp 6881 89
imp 258 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
* 1187 127
s 6891
+ 6892 1
= 6893 1867
imp 6894 89
all 6895
imp 6896 89
+ 1872 6891
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 1864 6906
imp 6907 89
imp 6908 89
imp 258 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
* 1321 446
s 6918
+ 6919 1
= 6920 1562
imp 6921 89
all 6922
imp 6923 89
+ 1567 6918
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 89
imp 1559 6933
imp 6934 89
imp 6935 89
imp 258 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
+ 848 638
= 6945 1022
+ 1022 848
= 6947 1222
* 1466 590
s 6949
+ 6950 1
= 6951 1629
imp 6952 89
all 6953
imp 6954 89
+ 1634 6949
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 1626 6964
imp 6965 89
imp 6966 89
imp 258 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
= 740 1867
imp 6976 89
all 6977
imp 6978 89
+ 1872 112
= 17 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6987 89
imp 1864 6988
imp 6989 89
imp 6990 89
imp 258 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
* 6852 1
* 7000 1655
= 7001 6861
= 5848 1222
imp 7003 89
all 7004
imp 7005 89
= 1655 0
imp 7006 7007
= 3861 1187
imp 7009 89
all 7010
imp 7011 89
+ 1466 112
= 7013 1085
= 637 5113
imp 7015 89
all 7016
imp 7017 89
+ 5118 127
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
imp 7026 89
imp 5110 7027
imp 7028 89
imp 7029 89
imp 258 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
+ 798 765
* 59 7039
= 7040 17
imp 7041 89
imp 1146 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7047 89
imp 5893 7048
imp 7049 89
imp 7050 89
imp 7014 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7012 7065
imp 7066 89
imp 7008 7067
imp 7068 89
imp 7002 7069
imp 6999 7070
imp 6944 7071
imp 6975 7072
imp 6948 7073
+ 1222 1022
= 7075 1187
* 1085 597
s 7077
+ 7078 1
= 7079 2790
imp 7080 89
all 7081
imp 7082 89
+ 2795 7077
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
imp 2787 7092
imp 7093 89
imp 7094 89
imp 258 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
= 740 1562
imp 7104 89
all 7105
imp 7106 89
+ 1567 112
= 17 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
imp 7115 89
imp 1559 7116
imp 7117 89
imp 7118 89
imp 258 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
= 5523 6891
+ 1560 1
= 7129 1187
imp 7130 89
all 7131
imp 7132 89
= 4536 0
imp 7133 7134
= 3984 1321
imp 7136 89
all 7137
imp 7138 89
+ 1085 112
= 7140 1048
= 169 4364
imp 7142 89
all 7143
imp 7144 89
imp 7145 297
all 7146
all 7147
s 4142
* 7149 5
s 7150
= 1046 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 446
= 17 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
imp 7164 89
imp 7148 7165
imp 7166 89
imp 7167 89
imp 258 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
= 637 5868
imp 7177 89
all 7178
imp 7179 89
+ 5873 127
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
imp 7188 89
imp 5865 7189
imp 7190 89
imp 7191 89
imp 258 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
+ 1036 798
* 59 7201
= 7202 17
imp 7203 89
imp 1146 7204
imp 7205 89
imp 7206 89
imp 7200 7207
imp 7208 89
imp 7209 89
imp 7176 7210
imp 7211 89
imp 7212 89
imp 7141 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7139 7227
imp 7228 89
imp 7135 7229
imp 7230 89
imp 7128 7231
imp 7127 7232
imp 2570 7233
imp 7103 7234
imp 7076 7235
all 7236
+ 1187 1222
= 7238 1321
= 740 1629
imp 7240 89
all 7241
imp 7242 89
+ 1634 112
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 1626 7252
imp 7253 89
imp 7254 89
imp 258 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
+ 1627 1
= 7264 1321
imp 7265 89
all 7266
imp 7267 89
= 4680 0
imp 7268 7269
= 4120 1466
imp 7271 89
all 7272
imp 7273 89
+ 1048 112
= 7275 2780
= 169 4469
imp 7277 89
all 7278
imp 7279 89
imp 7280 297
all 7281
all 7282
s 4253
* 7284 5
s 7285
= 1046 7286
imp 7287 89
all 7288
imp 7289 89
* 1 7286
+ 7291 446
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7290 7297
imp 7298 89
imp 7299 89
imp 7283 7300
imp 7301 89
imp 7302 89
imp 258 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
= 637 7151
imp 7312 89
all 7313
imp 7314 89
+ 7156 127
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
imp 7148 7324
imp 7325 89
imp 7326 89
imp 258 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
+ 1179 1036
* 59 7336
= 7337 17
imp 7338 89
imp 1146 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
imp 7344 89
imp 7311 7345
imp 7346 89
imp 7347 89
imp 7276 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7274 7362
imp 7363 89
imp 7270 7364
imp 7365 89
imp 6788 7366
imp 7263 7367
imp 2815 7368
imp 5042 7369
imp 7239 7370
all 7371
all 7372
+ 2788 1
= 7374 1466
imp 7375 89
all 7376
imp 7377 89
= 4722 0
imp 7378 7379
= 4231 1085
imp 7381 89
all 7382
imp 7383 89
+ 2780 112
= 7385 4006
s 4356
= 169 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 297
all 7392
all 7393
s 4364
* 7395 5
s 7396
= 1046 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 446
= 17 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
imp 7410 89
imp 7394 7411
imp 7412 89
imp 7413 89
imp 258 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
= 637 7286
imp 7423 89
all 7424
imp 7425 89
+ 7291 127
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 89
imp 7283 7435
imp 7436 89
imp 7437 89
imp 258 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
+ 1084 1179
* 59 7447
= 7448 17
imp 7449 89
imp 1146 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
imp 7455 89
imp 7422 7456
imp 7457 89
imp 7458 89
imp 7386 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7384 7473
imp 7474 89
imp 7380 7475
imp 7476 89
imp 6820 7477
imp 1146 7478
imp 5721 7479
imp 5138 7480
imp 5755 7481
all 7482
all 7483
all 7484
+ 5015 1
= 7486 1085
imp 7487 89
all 7488
imp 7489 89
imp 7490 1028
= 4343 1048
imp 7492 89
all 7493
imp 7494 89
+ 4006 112
= 7496 4142
s 4461
= 169 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 297
all 7503
all 7504
s 4469
* 7506 5
s 7507
= 1046 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 446
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
imp 7521 89
imp 7505 7522
imp 7523 89
imp 7524 89
imp 258 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 637 7397
imp 7534 89
all 7535
imp 7536 89
+ 7402 127
= 17 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 7394 7546
imp 7547 89
imp 7548 89
imp 258 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 1152
imp 7558 89
imp 7559 89
imp 7533 7560
imp 7561 89
imp 7562 89
imp 7497 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7495 7577
imp 7578 89
imp 7491 7579
imp 7580 89
imp 1251 7581
imp 1146 7582
imp 7038 7583
imp 5893 7584
imp 7014 7585
all 7586
all 7587
all 7588
all 7589
= 1177 1048
+ 5111 1
= 7592 590
imp 7593 89
all 7594
imp 7595 89
imp 7596 1028
= 1030 2780
imp 7598 89
all 7599
imp 7600 89
= 1035 4253
v n22
s 7603
= 169 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 297
all 7609
all 7610
s 7387
* 7612 5
s 7613
= 1046 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 446
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
imp 7627 89
imp 7611 7628
imp 7629 89
imp 7630 89
imp 258 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 1155
imp 7640 89
imp 7641 89
imp 7602 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7601 7656
imp 7657 89
imp 7597 7658
imp 7659 89
imp 1251 7660
imp 1146 7661
imp 1249 7662
imp 7176 7663
imp 7591 7664
all 7665
all 7666
all 7667
all 7668
all 7669
spec 1444 1022 2077
spec 7670 848 7671
spec 7590 1696 7672
spec 7485 638 7673
spec 7373 6852 7674
spec 7237 1120 7675
spec 7074 6849 7676
= 6947 1
+ 848 446
s 7679
+ 1022 590
s 7681
= 7682 193
refl 7680
law 7684
subst 7683 7679 597 2077 7685
+ 51 3810
+ 51 7687
= 1 7682
= 7682 1
+ 7687 51
+ 51 3933
+ 7692 51
= 7693 1
+ 3810 51
+ 51 7695
+ 3933 51
+ 51 7697
= 7698 313
= 7697 1
+ 51 590
+ 446 7701
+ 590 313
+ 51 1030
= 7703 7704
+ 597 8
+ 5 3991
= 7706 7707
all 7708
spec 34 446 2077
spec 7709 51 7710
spec 7705 590 7711
+ 590 51
+ 446 7713
+ 590 3205
= 7715 1030
+ 1 597
= 3991 7717
spec 15 590 2077
spec 7718 51 7719
refl 7714
law 7721
subst 7716 7713 7701 7720 7722
+ 3933 1
+ 590 3991
= 7724 7725
+ 597 5
+ 7727 1
= 7728 7706
all 7729
spec 23 446 2077
spec 7730 590 7731
spec 7726 51 7732
subst 7700 7714 7702 7723 7733
subst 7700 7702 7687 7712 7734
refl 7696
law 7736
subst 7699 7695 7687 7735 7737
+ 7692 1
+ 51 7724
= 7739 7740
spec 3327 3810 3328
spec 7741 51 7742
subst 7694 7696 7688 7738 7743
s 7687
= 1 7693
+ 7687 0
s 7747
+ 7692 0
s 7749
= 7750 193
add0 7687
law 7752
refl 7748
law 7754
subst 7751 7747 7687 7753 7755
addS 7687 0
law 7757
subst 7694 7748 7745 7756 7758
refl 7691
law 7760
subst 7746 7691 7745 7759 7761
= 7681 1
+ 7701 446
+ 51 597
+ 7765 590
= 7766 1
+ 51 4536
+ 51 4680
= 7769 313
spec 7718 446 7719
refl 7768
law 7772
subst 7770 4536 3810 7771 7773
+ 7765 1
+ 51 3991
= 7775 7776
spec 3327 590 3328
spec 7777 446 7778
subst 7767 7768 7687 7774 7779
= 7681 4538
= 1022 1
= 1 3205
= 3205 1
+ 590 0
s 7785
+ 597 0
s 7787
= 7788 193
add0 590
law 7790
refl 7786
law 7792
subst 7789 7785 590 7791 7793
addS 590 0
law 7795
subst 7784 7786 848 7794 7796
refl 7713
law 7798
subst 7783 7713 848 7797 7799
subst 7782 7713 7701 7720 7800
refl 7679
law 7802
subst 7781 848 7701 7801 7803
subst 7763 7764 7687 7780 7804
subst 7683 7679 7687 7805 7685
subst 7690 7745 7691 7762 7806
subst 7690 7691 7688 7744 7807
subst 7689 7680 7688 7808 7685
+ 51 446
+ 7701 7810
+ 7765 7701
= 7812 1
+ 590 7810
+ 51 7814
+ 597 7701
+ 51 7816
= 7817 313
= 7816 1
+ 597 313
= 7820 7776
+ 765 8
+ 5 4127
= 7822 7823
all 7824
spec 34 590 2077
spec 7825 51 7826
spec 7821 446 7827
subst 7819 7768 7687 7774 7828
refl 7815
law 7830
subst 7818 7814 7687 7829 7831
spec 7777 7810 7778
subst 7813 7815 7688 7832 7833
+ 7701 638
+ 7765 848
= 7836 7775
= 848 1
+ 446 51
spec 4539 51 4540
= 1 7713
= 7713 1
+ 446 0
s 7843
= 7786 193
add0 446
law 7846
refl 7844
law 7848
subst 7845 7843 446 7847 7849
addS 446 0
law 7851
subst 7842 7844 638 7850 7852
refl 7839
law 7854
subst 7841 7839 638 7853 7855
subst 7838 7839 7810 7840 7856
refl 7835
law 7858
subst 7837 638 7810 7857 7859
+ 1 848
= 6947 7861
refl 6945
law 7863
subst 7862 848 7701 7801 7864
subst 7678 7835 7811 7860 7865
subst 7678 7811 7688 7834 7866
subst 7678 7688 7680 7809 7867
subst 7678 7680 1022 7686 7868
mp 6946 7677 7869
* 1466 112
s 7871
+ 7872 1
= 7873 1629
imp 7874 89
all 7875
imp 7876 89
+ 1634 7871
= 17 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
imp 7885 89
imp 1626 7886
imp 7887 89
imp 7888 89
imp 258 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 4119 7897
spec 888 597 2077
spec 7898 17 7899
mp 1348 7900 2077
mp 6944 7870 7901
* 1321 112
s 7903
+ 7904 1
= 7905 1562
imp 7906 89
all 7907
imp 7908 89
+ 1567 7903
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 7917 89
imp 1559 7918
imp 7919 89
imp 7920 89
imp 258 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 3982 7929
spec 888 590 2077
spec 7930 5 7931
mp 1372 7932 2077
mp 6917 7902 7933
* 1187 112
s 7935
+ 7936 1
= 7937 1867
imp 7938 89
all 7939
imp 7940 89
+ 1872 7935
= 17 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 89
imp 1864 7950
imp 7951 89
imp 7952 89
imp 258 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 3859 7961
spec 888 446 2077
spec 7962 1 7963
mp 4638 7964 2077
mp 6890 7934 7965
* 6852 1120
* 7967 1655
= 7968 1
* 5 6849
* 7970 127
* 848 7971
* 1120 1
* 7973 112
* 638 7974
+ 7972 7975
* 17 1120
* 7977 446
* 1022 7978
* 6852 5
* 7980 127
* 848 7981
+ 7979 7982
= 7983 1
* 848 17
* 638 17
+ 7985 7986
* 1022 112
* 848 112
+ 7988 7989
* 193 112
= 7990 7991
= 1 765
= 1 7681
subst 7994 7679 597 2077 7803
refl 597
law 7996
subst 7993 597 7679 7995 7997
= 7990 1
* 17 446
* 17 590
+ 8000 8001
+ 17 8002
+ 17 8003
* 7680 17
* 7682 112
= 1 8006
= 8006 1
* 7688 17
+ 51 7692
* 8010 112
= 8011 1
* 7687 17
+ 2071 8013
* 7692 112
+ 3374 8015
= 8016 1
+ 17 8013
+ 112 8015
= 8019 113
= 8015 1
* 3810 17
+ 2071 8022
* 3933 112
+ 3374 8024
= 8025 1
+ 17 8022
+ 112 8024
= 8028 113
= 8024 1
* 446 17
* 590 17
+ 8031 8032
* 590 112
* 597 112
+ 8034 8035
= 8036 1
+ 8000 8032
* 112 590
+ 8039 8035
+ 8039 1
= 8040 8041
* 597 1
* 1 597
= 8043 8044
spec 66 590 2077
spec 8045 17 8046
refl 8038
law 8048
subst 8042 8032 8001 8047 8049
+ 1 8035
= 8036 8051
* 590 1
* 1 590
= 8053 8054
spec 66 446 2077
spec 8055 17 8056
refl 8033
law 8058
subst 8052 8031 8000 8057 8059
subst 8037 8038 8002 8050 8060
* 3933 1
+ 8053 8043
= 8062 8063
* 7727 1
+ 8043 59
= 8065 8066
all 8067
spec 80 446 2077
spec 8068 590 8069
spec 8064 17 8070
subst 8030 8033 8002 8061 8071
refl 8027
law 8073
subst 8029 8022 8002 8072 8074
+ 1 8024
= 8025 8076
refl 8023
law 8078
subst 8077 2071 17 3379 8079
subst 8026 8027 8003 8075 8080
* 7692 1
+ 55 8062
= 8082 8083
spec 2095 3810 2096
spec 8084 17 8085
subst 8021 8023 8003 8081 8086
refl 8018
law 8088
subst 8020 8013 8003 8087 8089
+ 1 8015
= 8016 8091
refl 8014
law 8093
subst 8092 2071 17 3379 8094
subst 8017 8018 8004 8090 8095
* 8010 1
+ 55 8082
= 8097 8098
spec 2095 7687 2096
spec 8099 17 8100
subst 8012 8014 8004 8096 8101
= 8006 3391
refl 8005
law 8104
subst 8103 7680 7688 7808 8105
subst 8008 8009 8004 8102 8106
subst 8007 8005 8004 8107 8105
+ 17 8001
+ 17 8000
+ 8109 8110
* 112 597
+ 112 8112
+ 112 8039
+ 8113 8114
= 8115 1
+ 8001 8110
+ 17 8117
+ 8112 8114
+ 112 8119
= 8120 113
= 8119 1
+ 8001 8000
+ 17 8123
+ 8112 8039
+ 112 8125
= 8126 113
+ 8112 1
+ 1 8112
= 8128 8129
spec 15 8001 2077
spec 8130 8000 8131
refl 8124
law 8133
subst 8127 8123 8002 8132 8134
+ 8112 113
+ 112 8128
= 8136 8137
* 127 765
+ 8139 8
+ 8139 1
+ 5 8141
= 8140 8142
all 8143
spec 34 8001 2077
spec 8144 17 8145
spec 8138 8000 8146
subst 8122 8124 8003 8135 8147
refl 8118
law 8149
subst 8121 8117 8003 8148 8150
+ 8113 1
= 8152 8137
spec 3312 8001 3313
spec 8153 8110 8154
subst 8116 8118 8004 8151 8155
+ 8109 7986
+ 8113 7989
= 8158 8152
= 7989 1
* 7810 17
* 7701 112
= 8162 1
+ 2071 8031
+ 3374 8034
= 8165 1
+ 17 8031
+ 112 8034
= 8168 113
refl 8167
law 8170
subst 8169 8031 8000 8057 8171
+ 1 8034
= 8165 8173
refl 8164
law 8175
subst 8174 2071 17 3379 8176
subst 8166 8167 8110 8172 8177
* 7701 1
+ 55 8053
= 8179 8180
spec 2095 446 2096
spec 8181 17 8182
subst 8163 8164 8110 8178 8183
= 7989 3391
refl 7986
law 8186
subst 8185 638 7810 7857 8187
subst 8160 8161 8110 8184 8188
refl 8157
law 8190
subst 8159 7986 8110 8189 8191
+ 1 7989
= 7990 8193
= 7988 1
* 7701 17
* 7765 112
= 8197 1
+ 2071 8032
+ 3374 8035
= 8200 1
+ 17 8032
+ 112 8035
= 8203 113
refl 8202
law 8205
subst 8204 8032 8001 8047 8206
= 8200 8051
refl 8199
law 8209
subst 8208 2071 17 3379 8210
subst 8201 8202 8109 8207 8211
* 7765 1
+ 55 8043
= 8213 8214
spec 2095 590 2096
spec 8215 17 8216
subst 8198 8199 8109 8212 8217
= 7988 3391
refl 7985
law 8220
subst 8219 848 7701 7801 8221
subst 8195 8196 8109 8218 8222
refl 7987
law 8224
subst 8194 7985 8109 8223 8225
subst 7999 8157 8111 8192 8226
subst 7999 8111 8004 8156 8227
subst 7999 8004 8005 8108 8228
subst 7992 7679 597 7998 8229
* 1022 1
+ 8231 7982
= 8232 7990
= 1 7978
+ 590 638
= 8235 597
+ 597 848
= 8237 765
= 2735 1468
imp 8239 89
all 8240
imp 8241 89
+ 1473 590
= 17 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
imp 8250 89
imp 1465 8251
imp 8252 89
imp 8253 89
imp 258 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
* 70 446
= 8263 112
imp 6999 8264
imp 1348 8265
imp 8262 8266
imp 8238 8267
imp 4679 8268
+ 765 1022
= 8270 798
= 1023 1087
imp 8272 89
all 8273
imp 8274 89
+ 1092 597
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 1083 8284
imp 8285 89
imp 8286 89
imp 258 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
= 1984 127
imp 7127 8296
imp 2665 8297
imp 8295 8298
imp 8271 8299
imp 4721 8300
all 8301
+ 798 1222
= 8303 1036
imp 7263 3777
imp 1112 8305
imp 1075 8306
imp 8304 8307
imp 4764 8308
all 8309
all 8310
= 765 0
imp 4776 8312
* 59 1084
= 8314 17
imp 8315 89
imp 1146 8316
imp 8317 89
imp 8318 89
imp 4808 8319
imp 8320 89
imp 8321 89
imp 4391 8322
imp 8323 89
imp 8324 89
imp 4784 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 4782 8339
imp 8340 89
imp 8313 8341
imp 8342 89
imp 1146 1148
imp 4057 8344
imp 3906 8345
imp 4589 8346
imp 8343 8347
all 8348
all 8349
all 8350
= 4450 1084
imp 8352 89
all 8353
imp 8354 89
imp 8355 1028
+ 1084 1
= 8357 1047
imp 8358 89
all 8359
imp 8360 89
+ 1038 112
= 8362 3872
= 637 4366
imp 8364 89
all 8365
imp 8366 89
+ 4371 127
= 17 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 89
imp 4363 8376
imp 8377 89
imp 8378 89
imp 258 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 1152
imp 8388 89
imp 8389 89
imp 4496 8390
imp 8391 89
imp 8392 89
imp 8363 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8361 8407
imp 8408 89
imp 8356 8409
imp 8410 89
imp 4193 1252
imp 4033 8412
imp 4655 8413
imp 8411 8414
all 8415
all 8416
all 8417
all 8418
+ 2780 1
= 8420 590
imp 8421 89
all 8422
imp 8423 89
imp 8424 1028
= 1030 1076
imp 8426 89
all 8427
imp 8428 89
= 1035 3998
= 169 7603
imp 8431 89
all 8432
imp 8433 89
imp 8434 297
all 8435
all 8436
* 7387 5
s 8438
= 1046 8439
imp 8440 89
all 8441
imp 8442 89
* 1 8439
+ 8444 446
= 17 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8443 8450
imp 8451 89
imp 8452 89
imp 8437 8453
imp 8454 89
imp 8455 89
imp 258 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 1155
imp 8465 89
imp 8466 89
imp 8430 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8429 8481
imp 8482 89
imp 8425 8483
imp 8484 89
= 1177 1047
imp 4169 1253
imp 8486 8487
imp 8485 8488
all 8489
all 8490
all 8491
all 8492
all 8493
spec 1262 597 2077
spec 8494 590 8495
spec 8419 127 8496
spec 8351 638 8497
spec 8311 17 8498
spec 8302 5 8499
spec 8269 6849 8500
mp 4613 8501 2077
= 8237 1
subst 7994 7679 7687 7805 7803
= 8237 3991
refl 8235
law 8506
subst 8505 638 7810 7857 8507
subst 8503 7814 7687 7829 8508
subst 8503 7687 7679 8504 8509
subst 8503 7679 597 2077 8510
mp 8236 8502 8511
mp 1348 8512 2077
mp 1372 8513 2077
mp 6890 8514 7965
refl 7971
law 8516
subst 8234 7971 17 8515 8517
* 848 1
+ 7988 8519
= 8520 7990
= 1 7981
= 7679 597
imp 5690 3769
imp 5721 3781
imp 8525 89
imp 8526 89
imp 3906 8527
imp 8528 89
imp 8529 89
imp 5697 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 5695 8544
imp 8545 89
imp 8524 8546
imp 8547 89
= 3984 1222
imp 8549 89
all 8550
imp 8551 89
imp 8552 1028
= 3861 798
imp 8554 89
all 8555
imp 8556 89
= 7013 1084
imp 7038 1152
imp 8559 89
imp 8560 89
imp 4033 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8557 8578
imp 8579 89
imp 8553 8580
imp 8581 89
= 7681 765
* 7000 127
= 8584 112
imp 3859 8585
imp 6944 8586
imp 8262 8587
imp 8583 8588
imp 8582 8589
= 4120 1187
imp 8591 89
all 8592
imp 8593 89
imp 8594 3989
= 3984 1036
imp 8596 89
all 8597
imp 8598 89
= 7140 1047
imp 7200 4063
imp 8601 89
imp 8602 89
imp 4169 8603
imp 8604 89
imp 8605 89
imp 8600 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8599 8620
imp 8621 89
imp 8595 8622
imp 8623 89
+ 1222 597
= 8625 798
imp 3982 3983
imp 2570 8627
imp 8295 8628
imp 8626 8629
imp 8624 8630
all 8631
= 4231 1321
imp 8633 89
all 8634
imp 8635 89
imp 8636 4125
= 4120 1179
imp 8638 89
all 8639
imp 8640 89
= 7275 1076
imp 7335 4199
imp 8643 89
imp 8644 89
imp 4280 8645
imp 8646 89
imp 8647 89
imp 8642 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8641 8662
imp 8663 89
imp 8637 8664
imp 8665 89
+ 1187 765
= 8667 1036
imp 4119 1985
imp 2815 8669
imp 1075 8670
imp 8668 8671
imp 8666 8672
all 8673
all 8674
= 4343 1466
imp 8676 89
all 8677
imp 8678 89
imp 8679 4236
= 4231 1084
imp 8681 89
all 8682
imp 8683 89
= 7385 1038
imp 7446 4310
imp 8686 89
imp 8687 89
imp 4391 8688
imp 8689 89
imp 8690 89
imp 8685 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8684 8705
imp 8706 89
imp 8680 8707
imp 8708 89
imp 5721 4765
imp 3906 8710
imp 5697 8711
imp 8709 8712
all 8713
all 8714
all 8715
= 4450 1085
imp 8717 89
all 8718
imp 8719 89
imp 8720 1028
= 4343 1047
imp 8722 89
all 8723
imp 8724 89
= 7496 3872
imp 4496 7560
imp 8727 89
imp 8728 89
imp 8726 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8725 8743
imp 8744 89
imp 8721 8745
imp 8746 89
imp 7038 1252
imp 4033 8748
imp 8558 8749
imp 8747 8750
all 8751
all 8752
all 8753
all 8754
spec 8494 848 8495
spec 8755 112 8756
spec 8716 446 8757
spec 8675 17 8758
spec 8632 1120 8759
spec 8590 1 8760
mp 8548 8761 2077
mp 8523 8762 2077
mp 1348 8763 2077
mp 6917 8764 7933
mp 4638 8765 2077
refl 7974
law 8767
subst 8522 7974 17 8766 8768
subst 8521 17 7974 8769 8225
subst 8233 17 7971 8518 8770
subst 7984 7987 6852 8230 8771
* 112 446
* 5 8773
* 1 8774
* 446 590
* 112 8776
* 5 8777
* 1 8778
* 5 8039
* 1 8780
* 5 127
* 1 8782
* 127 446
* 5 8784
* 1 8785
* 127 8776
* 5 8787
* 1 8788
* 127 590
* 5 8790
* 1 8791
+ 8789 8792
+ 8786 8793
+ 8783 8794
+ 8781 8795
+ 8779 8796
+ 8775 8797
+ 4862 8798
= 1 7983
+ 8779 8781
+ 8775 8801
+ 4862 8802
+ 8795 8803
* 5 8000
* 17 8776
* 5 8806
* 590 597
* 446 8808
* 17 8809
* 5 8810
* 446 597
* 17 8812
* 5 8813
+ 8811 8814
+ 8807 8815
+ 8805 8816
* 17 127
* 5 8818
* 17 8790
* 5 8820
* 127 8808
* 17 8822
* 5 8823
* 127 597
* 17 8825
* 5 8826
+ 8824 8827
+ 8821 8828
+ 8819 8829
+ 8817 8830
= 8831 1
+ 8781 8794
+ 8779 8833
+ 8775 8834
+ 4862 8835
+ 8783 8836
+ 8827 8816
+ 8824 8838
+ 8821 8839
+ 8819 8840
+ 8805 8841
= 8842 1
+ 8783 8835
+ 4862 8844
+ 8805 8840
+ 8819 8846
+ 8819 1
= 8847 8848
= 8846 1
+ 8783 8834
+ 8775 8851
+ 8805 8839
+ 8821 8853
+ 8821 1
= 8854 8855
= 8853 1
+ 8783 8833
+ 8779 8858
+ 8805 8838
+ 8824 8860
+ 8824 1
= 8861 8862
+ 8827 1
+ 8805 8864
+ 8805 1
+ 8827 8866
= 8865 8867
* 17 8039
+ 8869 8
+ 8869 1
+ 5 8871
= 8870 8872
all 8873
spec 34 8783 2077
spec 8874 8781 8875
spec 8868 8794 8876
refl 8859
law 8878
subst 8863 8858 8796 8877 8879
+ 8805 8862
+ 8824 8866
= 8881 8882
spec 8874 8779 8875
spec 8883 8833 8884
subst 8857 8859 8797 8880 8885
refl 8852
law 8887
subst 8856 8851 8797 8886 8888
+ 8805 8855
+ 8821 8866
= 8890 8891
spec 8874 8775 8875
spec 8892 8834 8893
subst 8850 8852 8798 8889 8894
refl 8845
law 8896
subst 8849 8844 8798 8895 8897
+ 8805 8848
+ 8819 8866
= 8899 8900
spec 8874 4862 8875
spec 8901 8835 8902
subst 8843 8845 8799 8898 8903
+ 8794 8803
+ 8783 8905
+ 8816 8830
+ 8805 8907
= 8908 8866
= 8907 1
+ 8781 8793
+ 8779 8911
+ 8775 8912
+ 4862 8913
+ 8786 8914
+ 8827 8815
+ 8824 8916
+ 8821 8917
+ 8819 8918
+ 8807 8919
= 8920 1
+ 8786 8913
+ 4862 8922
+ 8807 8918
+ 8819 8924
= 8925 8848
= 8924 1
+ 8786 8912
+ 8775 8928
+ 8807 8917
+ 8821 8930
= 8931 8855
= 8930 1
+ 8786 8911
+ 8779 8934
+ 8807 8916
+ 8824 8936
= 8937 8862
+ 8807 8864
+ 8807 1
+ 8827 8940
= 8939 8941
* 112 8808
* 17 8943
+ 8944 8
+ 8944 1
+ 5 8946
= 8945 8947
all 8948
spec 34 8786 2077
spec 8949 8781 8950
spec 8942 8793 8951
refl 8935
law 8953
subst 8938 8934 8833 8952 8954
+ 8807 8862
+ 8824 8940
= 8956 8957
spec 8949 8779 8950
spec 8958 8911 8959
subst 8933 8935 8834 8955 8960
refl 8929
law 8962
subst 8932 8928 8834 8961 8963
+ 8807 8855
+ 8821 8940
= 8965 8966
spec 8949 8775 8950
spec 8967 8912 8968
subst 8927 8929 8835 8964 8969
refl 8923
law 8971
subst 8926 8922 8835 8970 8972
+ 8807 8848
+ 8819 8940
= 8974 8975
spec 8949 4862 8950
spec 8976 8913 8977
subst 8921 8923 8836 8973 8978
+ 8793 8803
+ 8786 8980
+ 8815 8830
+ 8807 8982
= 8983 8940
= 8982 1
+ 8781 8792
+ 8779 8986
+ 8775 8987
+ 4862 8988
+ 8789 8989
+ 8827 8814
+ 8824 8991
+ 8821 8992
+ 8819 8993
+ 8811 8994
= 8995 1
+ 8789 8988
+ 4862 8997
+ 8811 8993
+ 8819 8999
= 9000 8848
= 8999 1
+ 8789 8987
+ 8775 9003
+ 8811 8992
+ 8821 9005
= 9006 8855
= 9005 1
+ 8789 8986
+ 8779 9009
+ 8811 8991
+ 8824 9011
= 9012 8862
+ 8811 8864
+ 8811 1
+ 8827 9015
= 9014 9016
* 597 765
* 590 9018
* 112 9019
* 17 9020
+ 9021 8
+ 9021 1
+ 5 9023
= 9022 9024
all 9025
spec 34 8789 2077
spec 9026 8781 9027
spec 9017 8792 9028
refl 9010
law 9030
subst 9013 9009 8911 9029 9031
+ 8811 8862
+ 8824 9015
= 9033 9034
spec 9026 8779 9027
spec 9035 8986 9036
subst 9008 9010 8912 9032 9037
refl 9004
law 9039
subst 9007 9003 8912 9038 9040
+ 8811 8855
+ 8821 9015
= 9042 9043
spec 9026 8775 9027
spec 9044 8987 9045
subst 9002 9004 8913 9041 9046
refl 8998
law 9048
subst 9001 8997 8913 9047 9049
+ 8811 8848
+ 8819 9015
= 9051 9052
spec 9026 4862 9027
spec 9053 8988 9054
subst 8996 8998 8914 9050 9055
+ 8792 8803
+ 8789 9057
+ 8814 8830
+ 8811 9059
= 9060 9015
= 9059 1
+ 8792 8802
+ 4862 9063
+ 8814 8829
+ 8819 9065
= 9066 8848
= 9065 1
+ 8792 8801
+ 8775 9069
+ 8814 8828
+ 8821 9071
= 9072 8855
= 9071 1
+ 8792 8781
+ 8779 9075
+ 8814 8827
+ 8824 9077
= 9078 8862
+ 8814 1
+ 1 8814
= 9080 9081
spec 15 8792 2077
spec 9082 8781 9083
refl 9076
law 9085
subst 9079 9075 8986 9084 9086
+ 8814 8862
+ 8824 9080
= 9088 9089
* 590 765
* 112 9091
* 17 9092
+ 9093 8
+ 9093 1
+ 5 9095
= 9094 9096
all 9097
spec 34 8792 2077
spec 9098 8779 9099
spec 9090 8781 9100
subst 9074 9076 8987 9087 9101
refl 9070
law 9103
subst 9073 9069 8987 9102 9104
+ 8814 8855
+ 8821 9080
= 9106 9107
spec 9098 8775 9099
spec 9108 8801 9109
subst 9068 9070 8988 9105 9110
refl 9064
law 9112
subst 9067 9063 8988 9111 9113
+ 8814 8848
+ 8819 9080
= 9115 9116
spec 9098 4862 9099
spec 9117 8802 9118
subst 9062 9064 8989 9114 9119
refl 9058
law 9121
subst 9061 9057 8989 9120 9122
+ 8815 1
+ 8811 9080
= 9124 9125
+ 9021 5
+ 9127 1
= 9128 9022
all 9129
spec 23 8789 2077
spec 9130 8792 9131
spec 9126 8803 9132
subst 8985 9058 8990 9123 9133
subst 8985 8990 8914 9056 9134
refl 8981
law 9136
subst 8984 8980 8914 9135 9137
+ 8816 1
+ 8807 9124
= 9139 9140
+ 8944 5
+ 9142 1
= 9143 8945
all 9144
spec 23 8786 2077
spec 9145 8793 9146
spec 9141 8803 9147
subst 8910 8981 8915 9138 9148
subst 8910 8915 8836 8979 9149
refl 8906
law 9151
subst 8909 8905 8836 9150 9152
+ 8817 1
+ 8805 9139
= 9154 9155
+ 8869 5
+ 9157 1
= 9158 8870
all 9159
spec 23 8783 2077
spec 9160 8794 9161
spec 9156 8803 9162
subst 8832 8906 8837 9153 9163
subst 8832 8837 8799 8904 9164
+ 8795 7975
+ 8817 7982
= 9167 9154
= 7982 1
+ 4862 8781
* 7810 9170
+ 8819 8827
* 7701 9172
= 9173 1
+ 8775 8779
+ 9170 9175
+ 8821 8824
+ 9172 9177
= 9178 1
+ 8781 9175
+ 4862 9180
+ 8827 9177
+ 8819 9182
= 9183 8848
= 9182 1
+ 8781 8779
+ 8775 9186
+ 8827 8824
+ 8821 9188
= 9189 8855
+ 1 8827
= 8864 9191
spec 15 8781 2077
spec 9192 8779 9193
refl 9187
law 9195
subst 9190 9186 8801 9194 9196
+ 8827 8855
+ 8821 8864
= 9198 9199
* 446 765
* 112 9201
* 17 9202
+ 9203 8
+ 9203 1
+ 5 9205
= 9204 9206
all 9207
spec 34 8781 2077
spec 9208 8775 9209
spec 9200 8779 9210
subst 9185 9187 8802 9197 9211
refl 9181
law 9213
subst 9184 9180 8802 9212 9214
+ 9172 1
+ 8819 8864
= 9216 9217
* 17 8773
+ 9219 5
+ 9220 1
+ 9219 8
= 9221 9222
all 9223
spec 23 4862 2077
spec 9224 8781 9225
spec 9218 9175 9226
subst 9179 9181 8803 9215 9227
* 51 9170
* 446 9170
+ 9229 9230
* 51 9172
* 590 9172
+ 9232 9233
= 9234 1
+ 9170 9230
+ 9172 9233
= 9237 9216
= 9233 1
* 446 4862
* 446 8781
+ 9240 9241
* 590 8819
* 590 8827
+ 9243 9244
= 9245 1
+ 8775 9241
+ 8821 9244
= 9248 8855
= 9244 1
* 446 8780
* 1 9251
* 590 8826
* 5 9253
= 9254 59
= 9253 1
* 446 8039
* 5 9257
* 590 8825
* 17 9259
= 9260 70
= 9259 1
* 8773 590
* 8790 1
* 127 8053
= 9264 9265
* 446 5
* 9267 1
* 446 59
= 9268 9269
all 9270
spec 86 112 2077
spec 9271 446 9272
spec 9266 590 9273
* 446 112
* 9275 590
* 590 127
* 9277 597
= 9278 8044
spec 8055 112 8056
refl 9276
law 9281
subst 9279 9275 8773 9280 9282
= 1 9278
* 9277 1
* 127 1
* 590 9286
= 9285 9287
* 597 5
* 9289 1
* 597 59
= 9290 9291
all 9292
spec 86 446 2077
spec 9293 112 9294
spec 9288 590 9295
subst 9284 9276 9257 9296 9282
subst 9262 9276 9263 9283 9297
subst 9262 9263 8777 9274 9298
refl 9258
law 9300
subst 9261 9257 8777 9299 9301
* 5 446
* 9303 8039
* 8001 1
* 17 8053
= 9305 9306
* 148 1
* 112 59
= 9308 9309
all 9310
spec 86 5 2077
spec 9311 446 9312
spec 9307 8039 9313
* 9267 8039
* 8032 8825
* 1 8825
= 9316 9317
spec 8055 5 8056
refl 9315
law 9320
subst 9318 9267 9303 9319 9321
= 1 9316
* 8032 1
* 590 70
= 9324 9325
spec 9293 5 9294
spec 9326 8039 9327
subst 9323 9315 9251 9328 9321
subst 9256 9315 9304 9322 9329
subst 9256 9304 9258 9314 9330
subst 9256 9258 8778 9302 9331
refl 9252
law 9333
subst 9255 9251 8778 9332 9334
* 1 446
* 9336 8780
* 5 590
* 9338 1
* 5 8053
= 9339 9340
spec 85 446 4869
spec 9341 8780 9342
* 446 1
* 9344 8780
* 590 5
* 9346 8826
* 1 8826
= 9347 9348
spec 8055 1 8056
refl 9345
law 9351
subst 9349 9344 9336 9350 9352
= 1 9347
* 9346 1
* 590 59
= 9355 9356
spec 9293 1 9294
spec 9357 8780 9358
subst 9354 9345 9241 9359 9352
subst 9250 9345 9337 9353 9360
subst 9250 9337 9252 9343 9361
subst 9250 9252 8779 9335 9362
refl 9247
law 9364
subst 9249 9241 8779 9363 9365
+ 1 9244
= 9245 9367
= 9243 1
* 446 4861
* 1 9370
* 590 8818
* 5 9372
= 9373 59
= 9372 1
* 5 9275
* 17 9277
= 9377 70
refl 9376
law 9379
subst 9378 9275 8773 9280 9380
* 9303 112
spec 9307 112 9313
* 9267 112
* 8032 127
= 9385 4872
refl 9384
law 9387
subst 9386 9267 9303 9319 9388
= 1 9385
spec 9326 112 9327
subst 9390 9384 9370 9391 9388
subst 9375 9384 9382 9389 9392
subst 9375 9382 9376 9383 9393
subst 9375 9376 8774 9381 9394
refl 9371
law 9396
subst 9374 9370 8774 9395 9397
* 9336 4861
spec 9341 4861 9342
* 9344 4861
* 9346 8818
* 1 8818
= 9402 9403
refl 9401
law 9405
subst 9404 9344 9336 9350 9406
= 1 9402
spec 9357 4861 9358
subst 9408 9401 9240 9409 9406
subst 9369 9401 9399 9407 9410
subst 9369 9399 9371 9400 9411
subst 9369 9371 8775 9398 9412
refl 9242
law 9414
subst 9368 9240 8775 9413 9415
subst 9246 9247 9175 9366 9416
* 590 8848
+ 9243 8053
= 9418 9419
* 597 8
+ 9289 8043
= 9421 9422
all 9423
spec 74 446 2077
spec 9424 4862 9425
spec 9420 8781 9426
subst 9239 9242 9175 9417 9427
refl 9236
law 9429
subst 9238 9230 9175 9428 9430
+ 1 9233
= 9234 9432
= 9232 1
* 51 4862
* 51 8781
+ 9435 9436
* 51 8819
* 51 8827
+ 9438 9439
= 9440 1
+ 4862 9436
+ 8819 9439
= 9443 8848
spec 56 8781 2077
refl 9442
law 9446
subst 9444 9436 8781 9445 9447
+ 1 9439
= 9440 9449
spec 56 4862 2077
refl 9437
law 9452
subst 9450 9435 4862 9451 9453
subst 9441 9442 9170 9448 9454
* 51 8848
+ 9438 55
= 9456 9457
spec 3458 4862 3459
spec 9458 8781 9459
subst 9434 9437 9170 9455 9460
refl 9231
law 9462
subst 9433 9229 9170 9461 9463
subst 9235 9236 9176 9431 9464
spec 8181 9170 8182
subst 9174 9231 9176 9465 9466
subst 9174 9176 8803 9228 9467
* 7810 7974
* 7701 7981
= 9470 8179
= 7981 1
* 1 9338
+ 64 9473
* 9474 112
* 17 597
* 5 9476
+ 4550 9477
* 9478 127
= 9479 1
* 9473 112
+ 3806 9481
* 9477 127
+ 4551 9483
= 9484 1
+ 4862 9481
+ 8819 9483
= 9487 8848
= 9483 1
* 9338 112
* 1 9490
* 9476 127
* 5 9492
= 9493 59
= 9492 1
* 5 8034
* 597 127
* 17 9497
= 9498 70
spec 8045 112 8046
refl 9496
law 9501
subst 9499 8034 8039 9500 9502
* 9476 1
* 17 8043
= 9504 9505
spec 9311 590 9312
spec 9506 112 9507
subst 9495 9496 8780 9503 9508
refl 9491
law 9510
subst 9494 9490 8780 9509 9511
* 9477 1
* 5 9504
= 9513 9514
spec 85 9338 4869
spec 9515 112 9516
subst 9489 9491 8781 9512 9517
refl 9486
law 9519
subst 9488 9481 8781 9518 9520
+ 1 9483
= 9484 9522
refl 9482
law 9524
subst 9523 3806 4862 4871 9525
subst 9485 9486 9170 9521 9526
* 9478 1
+ 4866 9513
= 9528 9529
* 17 112
+ 9531 5
* 9532 1
* 9531 1
+ 9534 59
= 9533 9535
all 9536
spec 80 64 2077
spec 9537 9473 9538
spec 9530 112 9539
subst 9480 9482 9170 9527 9540
= 7981 4872
= 7980 1
+ 5 9338
* 9544 1
+ 17 9476
* 9546 5
= 9547 1
+ 59 9339
* 9476 5
+ 69 9550
= 9551 1
+ 64 9339
+ 4550 9550
+ 4550 1
= 9554 9555
= 9550 1
* 5 8054
* 5 597
* 17 9559
= 9560 1
* 64 590
spec 4868 590 4870
* 69 597
= 9564 8044
refl 1984
law 9566
subst 9565 59 64 4876 9567
= 1 9564
spec 9311 1 9312
spec 84 590 9570
subst 9569 1984 9558 9571 9567
subst 9561 1984 9562 9568 9572
subst 9561 9562 9473 9563 9573
* 17 9289
= 9575 70
spec 8045 1 8046
refl 9340
law 9578
subst 9576 8053 8054 9577 9579
spec 9506 1 9507
subst 9557 9340 9558 9580 9581
subst 9557 9558 9473 9574 9582
refl 9553
law 9584
subst 9556 9339 9473 9583 9585
+ 1 9550
= 9551 9587
refl 9549
law 9589
subst 9588 59 64 4876 9590
subst 9552 9553 9474 9586 9591
* 9546 1
+ 70 9504
= 9593 9594
* 135 1
+ 335 59
= 9596 9597
all 9598
spec 80 5 2077
spec 9599 9338 9600
spec 9595 1 9601
subst 9548 9549 9474 9592 9602
= 7980 64
= 6852 1
* 7701 5
* 7765 17
= 9607 1
+ 244 9346
* 597 17
+ 2071 9610
= 9611 1
+ 5 9346
+ 17 9610
= 9614 25
spec 8045 5 8046
refl 9613
law 9617
subst 9615 9346 9338 9616 9618
+ 1 9610
= 9611 9620
refl 9609
law 9622
subst 9621 244 5 2078 9623
subst 9612 9613 9544 9619 9624
spec 8215 5 8216
subst 9608 9609 9544 9625 9626
= 6852 2100
refl 1120
law 9629
subst 9628 848 7701 7801 9630
subst 9605 9606 9544 9627 9631
refl 7973
law 9633
subst 9604 1120 9544 9632 9634
subst 9543 9545 9474 9603 9635
subst 9542 7973 9474 9636 8768
subst 9472 9475 9170 9541 9637
refl 9469
law 9639
subst 9471 7974 9170 9638 9640
* 1 7981
= 7982 9642
refl 7975
law 9644
subst 9643 638 7810 7857 9645
subst 9169 9469 9171 9641 9646
subst 9169 9171 8803 9468 9647
refl 9166
law 9649
subst 9168 7975 8803 9648 9650
+ 1 7982
= 7983 9652
= 7979 1
+ 8783 8786
* 7701 9655
+ 8805 8807
* 7765 9657
= 9658 1
+ 9655 8793
+ 9657 1
+ 8805 8940
= 9661 9662
spec 9160 8786 9161
spec 9663 8793 9664
* 51 9655
* 590 9655
+ 9666 9667
* 51 9657
* 597 9657
+ 9669 9670
= 9671 1
+ 9655 9667
+ 9657 9670
= 9674 9661
= 9670 1
+ 8792 8789
spec 9082 8789 9083
* 590 8783
* 590 8786
+ 9679 9680
* 597 8805
* 597 8807
+ 9682 9683
= 9684 1
+ 8792 9680
+ 8814 9683
= 9687 9080
= 9683 1
* 590 8785
* 1 9690
* 597 8806
* 5 9692
= 9693 59
= 9692 1
* 590 8784
* 5 9696
* 597 8776
* 17 9698
= 9699 70
= 9698 1
* 590 446
* 127 9702
* 597 590
* 446 9704
= 9705 9344
spec 8045 446 8046
refl 9703
law 9708
subst 9706 9702 8776 9707 9709
* 8790 446
* 8812 1
* 446 8043
= 9712 9713
all 9357
spec 86 127 2077
spec 9715 590 9716
spec 9714 446 9717
* 9277 446
* 597 446
* 9720 590
= 9721 8054
spec 8045 127 8046
refl 9719
law 9724
subst 9722 9277 8790 9723 9725
= 1 9721
* 9720 1
* 597 9344
= 9728 9729
* 765 5
* 9731 1
* 765 59
= 9732 9733
all 9734
spec 86 590 2077
spec 9735 127 9736
spec 9730 446 9737
subst 9727 9719 9696 9738 9725
subst 9701 9719 9711 9726 9739
subst 9701 9711 9703 9718 9740
subst 9701 9703 8787 9710 9741
refl 9697
law 9743
subst 9700 9696 8787 9742 9744
* 9338 8784
spec 9506 8784 9507
* 9346 8784
* 9610 8776
* 1 8776
= 9749 9750
refl 9748
law 9752
subst 9751 9346 9338 9616 9753
= 1 9749
* 9610 1
* 597 70
= 9756 9757
spec 9735 5 9736
spec 9758 8784 9759
subst 9755 9748 9690 9760 9753
subst 9695 9748 9746 9754 9761
subst 9695 9746 9697 9747 9762
subst 9695 9697 8788 9745 9763
refl 9691
law 9765
subst 9694 9690 8788 9764 9766
* 8054 8785
* 9559 1
* 5 8043
= 9769 9770
spec 85 590 4869
spec 9771 8785 9772
* 8053 8785
* 9289 8806
* 1 8806
= 9775 9776
refl 9774
law 9778
subst 9777 8053 8054 9577 9779
= 1 9775
spec 9735 1 9736
spec 9292 8785 9782
subst 9781 9774 9680 9783 9779
subst 9689 9774 9768 9780 9784
subst 9689 9768 9691 9773 9785
subst 9689 9691 8789 9767 9786
refl 9686
law 9788
subst 9688 9680 8789 9787 9789
+ 1 9683
= 9684 9791
= 9682 1
* 590 8782
* 1 9794
* 597 8000
* 5 9796
= 9797 59
= 9796 1
* 5 9277
* 17 9720
= 9801 70
refl 9800
law 9803
subst 9802 9277 8790 9723 9804
* 9338 127
spec 9506 127 9507
* 9346 127
* 9610 446
= 9809 9336
refl 9808
law 9811
subst 9810 9346 9338 9616 9812
= 1 9809
spec 9758 127 9759
subst 9814 9808 9794 9815 9812
subst 9799 9808 9806 9813 9816
subst 9799 9806 9800 9807 9817
subst 9799 9800 8791 9805 9818
refl 9795
law 9820
subst 9798 9794 8791 9819 9821
* 8054 8782
spec 9771 8782 9772
* 8053 8782
* 9289 8000
* 1 8000
= 9826 9827
refl 9825
law 9829
subst 9828 8053 8054 9577 9830
= 1 9826
spec 9292 8782 9782
subst 9832 9825 9679 9833 9830
subst 9793 9825 9823 9831 9834
subst 9793 9823 9795 9824 9835
subst 9793 9795 8792 9822 9836
refl 9681
law 9838
subst 9792 9679 8792 9837 9839
subst 9685 9686 9677 9790 9840
* 597 8866
+ 9682 8043
= 9842 9843
* 765 8
* 765 1
+ 9731 9846
= 9845 9847
all 9848
spec 74 590 2077
spec 9849 8783 9850
spec 9844 8786 9851
subst 9676 9681 9677 9841 9852
subst 9676 9677 8793 9678 9853
refl 9673
law 9855
subst 9675 9667 8793 9854 9856
+ 1 9670
= 9671 9858
= 9669 1
* 51 8783
* 51 8786
+ 9861 9862
* 51 8805
* 51 8807
+ 9864 9865
= 9866 1
+ 8783 9862
+ 8805 9865
= 9869 8866
spec 56 8786 2077
refl 9868
law 9872
subst 9870 9862 8786 9871 9873
+ 1 9865
= 9866 9875
spec 56 8783 2077
refl 9863
law 9878
subst 9876 9861 8783 9877 9879
subst 9867 9868 9655 9874 9880
* 51 8866
+ 9864 55
= 9882 9883
spec 3458 8783 3459
spec 9884 8786 9885
subst 9860 9863 9655 9881 9886
refl 9668
law 9888
subst 9859 9666 9655 9887 9889
subst 9672 9673 9660 9857 9890
spec 8215 9655 8216
subst 9659 9668 9660 9891 9892
subst 9659 9660 8795 9665 9893
* 7701 7971
* 7765 7978
= 9896 8213
= 7978 1
* 1 9303
+ 64 9899
* 9900 127
* 5 8001
+ 4550 9902
* 9903 446
= 9904 1
* 64 127
* 9899 127
+ 9906 9907
* 4550 446
* 9902 446
+ 9909 9910
= 9911 1
+ 8783 9907
+ 8805 9910
= 9914 8866
= 9910 1
* 9303 127
* 1 9917
* 8001 446
* 5 9919
= 9920 59
= 9919 1
* 446 127
* 5 9923
* 17 9702
= 9925 70
spec 8055 127 8056
refl 9924
law 9928
subst 9926 9923 8784 9927 9929
spec 9307 127 9313
subst 9922 9924 8785 9930 9931
refl 9918
law 9933
subst 9921 9917 8785 9932 9934
* 9902 1
* 5 9305
= 9936 9937
spec 85 9303 4869
spec 9938 127 9939
subst 9916 9918 8786 9935 9940
refl 9913
law 9942
subst 9915 9907 8786 9941 9943
+ 1 9910
= 9911 9945
spec 4868 127 4870
refl 9908
law 9948
subst 9946 9906 8783 9947 9949
subst 9912 9913 9655 9944 9950
* 9903 1
+ 4866 9936
= 9952 9953
spec 9537 9899 9538
spec 9954 127 9955
subst 9905 9908 9655 9951 9956
= 7978 9336
= 7977 1
+ 1 9336
* 5 9960
* 17 9544
= 9962 1
* 5 9336
+ 59 9964
* 17 9338
+ 69 9966
= 9967 1
+ 64 9964
+ 4550 9966
= 9970 9555
= 9966 1
* 64 446
spec 4868 446 4870
* 69 590
= 9975 8054
refl 1373
law 9977
subst 9976 59 64 4876 9978
= 1 9975
spec 84 446 9570
subst 9980 1373 9964 9981 9978
subst 9972 1373 9973 9979 9982
subst 9972 9973 9899 9974 9983
refl 9969
law 9985
subst 9971 9964 9899 9984 9986
+ 1 9966
= 9967 9988
refl 9965
law 9990
subst 9989 59 64 4876 9991
subst 9968 9969 9900 9987 9992
* 112 8
+ 148 335
= 9994 9995
all 9996
spec 74 5 2077
spec 9997 1 9998
spec 72 9336 9999
subst 9963 9965 9900 9993 10000
= 7977 70
= 1120 1
* 7810 1
= 9606 1
+ 55 9344
= 9609 1
+ 1 9344
= 9613 8
refl 10008
law 10010
subst 10009 9344 9336 9350 10011
+ 1 9346
= 9609 10013
spec 56 1 2077
refl 10006
law 10016
subst 10014 55 1 10015 10017
subst 10007 10008 9960 10012 10018
spec 8181 1 8182
subst 10005 10006 9960 10019 10020
= 1120 64
refl 6849
law 10023
subst 10022 638 7810 7857 10024
subst 10003 10004 9960 10021 10025
refl 7970
law 10027
subst 10002 6849 9960 10026 10028
subst 9959 9961 9900 10001 10029
subst 9958 7970 9900 10030 8517
subst 9898 9901 9655 9957 10031
refl 9895
law 10033
subst 9897 7971 9655 10032 10034
* 1 7978
= 7979 10036
refl 7972
law 10038
subst 10037 848 7701 7801 10039
subst 9654 9895 9656 10035 10040
subst 9654 9656 8795 9894 10041
refl 7976
law 10043
subst 9653 7972 8795 10042 10044
subst 7984 9166 8804 9651 10045
subst 7984 8804 8799 9165 10046
subst 8800 7976 8799 10047 10044
* 5 8776
* 1 10049
+ 10050 9473
+ 9899 10051
+ 64 10052
+ 112 127
* 10053 10054
* 17 8808
* 5 10056
+ 10057 9477
+ 9902 10058
+ 4550 10059
* 10060 3808
= 10061 1
+ 4862 8783
+ 10063 8835
+ 8819 8805
+ 10065 8840
= 10066 1
+ 10065 1
= 10068 8900
spec 9224 8783 9225
spec 10069 8835 10070
subst 10067 8845 8799 8898 10071
* 64 10054
* 10052 10054
+ 10073 10074
* 4550 3808
* 10059 3808
+ 10076 10077
= 10078 1
+ 10063 10074
+ 10065 10077
= 10081 10068
= 10077 1
+ 8775 8786
+ 10084 8912
+ 8821 8807
+ 10086 8917
= 10087 1
+ 10086 1
= 10089 8966
* 112 8812
* 17 10091
+ 10092 5
+ 10093 1
+ 10092 8
= 10094 10095
all 10096
spec 23 8775 2077
spec 10097 8786 10098
spec 10090 8912 10099
subst 10088 8929 8835 8964 10100
* 9899 10054
* 10051 10054
+ 10102 10103
* 9902 3808
* 10058 3808
+ 10105 10106
= 10107 1
+ 10084 10103
+ 10086 10106
= 10110 10089
= 10106 1
+ 8779 8789
+ 10113 8986
+ 8824 8811
+ 10115 8991
= 10116 1
+ 10115 1
= 10118 9034
* 446 9018
* 112 10120
* 17 10121
+ 10122 5
+ 10123 1
+ 10122 8
= 10124 10125
all 10126
spec 23 8779 2077
spec 10127 8789 10128
spec 10119 8986 10129
subst 10117 9010 8912 9032 10130
* 10050 10054
* 9473 10054
+ 10132 10133
* 10057 3808
* 9477 3808
+ 10135 10136
= 10137 1
+ 10113 10133
+ 10115 10136
= 10140 10118
= 10136 1
* 9473 127
+ 9481 10143
* 9477 446
+ 9483 10145
= 10146 1
+ 8781 10143
+ 8827 10145
= 10149 8864
= 10145 1
* 1 9806
* 9476 446
* 5 10153
= 10154 59
= 10153 1
subst 10156 9800 8791 9805 9807
refl 10152
law 10158
subst 10155 9806 8791 10157 10159
spec 9515 127 9516
subst 10151 10152 8792 10160 10161
refl 10148
law 10163
subst 10150 10143 8792 10162 10164
+ 1 10145
= 10146 10166
refl 10144
law 10168
subst 10167 9481 8781 9518 10169
subst 10147 10148 8986 10165 10170
* 9477 128
+ 9483 9513
= 10172 10173
* 112 765
* 17 10175
* 10176 8
* 10176 5
* 10176 1
+ 10178 10179
= 10177 10180
all 10181
spec 74 9473 2077
spec 10182 112 10183
spec 10174 127 10184
subst 10142 10144 8986 10171 10185
refl 10139
law 10187
subst 10141 10133 8986 10186 10188
+ 1 10136
= 10137 10190
= 10135 1
* 10050 112
* 10050 127
+ 10193 10194
* 10057 127
* 10057 446
+ 10196 10197
= 10198 1
+ 8779 10194
+ 8824 10197
= 10201 8862
= 10197 1
* 10049 127
* 1 10204
* 10056 446
* 5 10206
= 10207 59
= 10206 1
* 8776 127
* 5 10210
* 8808 446
* 17 10212
= 10213 70
= 10212 1
* 446 8790
* 590 8812
= 10217 1
* 8784 590
* 8776 1
* 446 8053
= 10220 10221
spec 9715 446 9716
spec 10222 590 10223
* 9923 590
* 9702 597
= 10226 8044
refl 10225
law 10228
subst 10227 9923 8784 9927 10229
= 1 10226
* 9702 1
* 590 9344
= 10232 10233
spec 9293 127 9294
spec 10234 590 10235
subst 10231 10225 10216 10236 10229
subst 10218 10225 10219 10230 10237
subst 10218 10219 8787 10224 10238
* 446 9277
* 590 9720
= 10241 8053
refl 10240
law 10243
subst 10242 9277 8790 9723 10244
* 8808 1
* 590 8043
= 10246 10247
spec 9293 590 9294
spec 10248 127 10249
subst 10215 10240 10216 10245 10250
subst 10215 10216 8787 10239 10251
refl 10211
law 10253
subst 10214 10210 8787 10252 10254
* 10056 1
* 17 10246
= 10256 10257
spec 9311 8776 9312
spec 10258 127 10259
subst 10209 10211 8788 10255 10260
refl 10205
law 10262
subst 10208 10204 8788 10261 10263
* 10057 1
* 5 10256
= 10265 10266
spec 85 10049 4869
spec 10267 127 10268
subst 10203 10205 8789 10264 10269
refl 10200
law 10271
subst 10202 10194 8789 10270 10272
+ 1 10197
= 10198 10274
= 10196 1
* 10049 112
* 1 10277
* 10056 127
* 5 10279
= 10280 59
= 10279 1
* 8776 112
* 5 10283
* 8808 127
* 17 10285
= 10286 70
= 10285 1
* 446 8034
* 590 9497
= 10290 8053
refl 10289
law 10292
subst 10291 8034 8039 9500 10293
spec 10248 112 10249
subst 10288 10289 9257 10294 10295
subst 10288 9257 8777 9299 10296
refl 10284
law 10298
subst 10287 10283 8777 10297 10299
spec 10258 112 10259
subst 10282 10284 8778 10300 10301
refl 10278
law 10303
subst 10281 10277 8778 10302 10304
spec 10267 112 10268
subst 10276 10278 8779 10305 10306
refl 10195
law 10308
subst 10275 10193 8779 10307 10309
subst 10199 10200 10113 10273 10310
* 10057 128
+ 10196 10265
= 10312 10313
* 112 9018
* 17 10315
* 10316 8
* 10316 5
* 10316 1
+ 10318 10319
= 10317 10320
all 10321
spec 74 10050 2077
spec 10322 112 10323
spec 10314 127 10324
subst 10192 10195 10113 10311 10325
refl 10134
law 10327
subst 10191 10132 10113 10326 10328
subst 10138 10139 10114 10189 10329
* 10058 1
+ 10265 9513
= 10331 10332
+ 10316 5
* 10334 1
+ 10319 59
= 10335 10336
all 10337
spec 80 10050 2077
spec 10338 9473 10339
spec 10333 10054 10340
subst 10112 10134 10114 10330 10341
subst 10112 10114 8912 10131 10342
refl 10109
law 10344
subst 10111 10103 8912 10343 10345
+ 1 10106
= 10107 10347
= 10105 1
* 9899 112
+ 10350 9907
* 9902 127
+ 10352 9910
= 10353 1
+ 8775 9907
+ 8821 9910
= 10356 8855
refl 10355
law 10358
subst 10357 9907 8786 9941 10359
= 10353 9945
= 10352 1
* 1 9382
* 8001 127
* 5 10364
= 10365 59
= 10364 1
subst 10367 9376 8774 9381 9383
refl 10363
law 10369
subst 10366 9382 8774 10368 10370
spec 9938 112 9939
subst 10362 10363 8775 10371 10372
refl 10351
law 10374
subst 10361 10350 8775 10373 10375
subst 10354 10355 10084 10360 10376
* 9902 128
+ 10352 9936
= 10378 10379
* 17 8112
* 10381 8
* 10381 5
* 10381 1
+ 10383 10384
= 10382 10385
all 10386
spec 74 9899 2077
spec 10387 112 10388
spec 10380 127 10389
subst 10349 10351 10084 10377 10390
refl 10104
law 10392
subst 10348 10102 10084 10391 10393
subst 10108 10109 10085 10346 10394
* 10059 1
+ 9936 10331
= 10396 10397
+ 10381 5
* 10399 1
+ 10384 59
= 10400 10401
all 10402
spec 80 9899 2077
spec 10403 10051 10404
spec 10398 10054 10405
subst 10083 10104 10085 10395 10406
subst 10083 10085 8835 10101 10407
refl 10080
law 10409
subst 10082 10074 8835 10408 10410
+ 1 10077
= 10078 10412
= 10076 1
+ 3806 9906
+ 4551 9909
= 10416 1
+ 4862 9906
+ 8819 9909
= 10419 8848
refl 10418
law 10421
subst 10420 9906 8783 9947 10422
+ 1 9909
= 10416 10424
refl 10415
law 10426
subst 10425 3806 4862 4871 10427
subst 10417 10418 10063 10423 10428
* 4550 128
+ 4551 4866
= 10430 10431
* 9531 8
* 9531 5
+ 10434 9534
= 10433 10435
all 10436
spec 74 64 2077
spec 10437 112 10438
spec 10432 127 10439
subst 10414 10415 10063 10429 10440
refl 10075
law 10442
subst 10413 10073 10063 10441 10443
subst 10079 10080 10064 10411 10444
* 10060 1
+ 4866 10396
= 10446 10447
spec 9537 10052 9538
spec 10448 10054 10449
subst 10062 10075 10064 10445 10450
subst 10062 10064 8799 10072 10451
* 10053 1696
* 10060 1655
= 10454 10446
+ 1 446
= 2601 10456
spec 15 127 2077
spec 10457 112 10458
refl 10453
law 10460
subst 10455 1696 10054 10459 10461
* 1 1655
= 7968 10463
= 7967 1
* 9544 9960
* 9546 9544
= 10467 1
+ 9900 10051
+ 9903 1
+ 9902 1
+ 4550 10471
= 10470 10472
+ 9532 1
+ 9531 8
= 10474 10475
all 10476
spec 23 64 2077
spec 10477 9899 10478
spec 10473 10051 10479
* 9338 9960
+ 9961 10481
* 9476 9544
+ 9962 10483
= 10484 1
+ 9900 10481
+ 9903 10483
= 10487 10470
= 10483 1
+ 9473 10050
+ 9477 1
+ 1 9477
= 10491 10492
spec 15 9473 2077
spec 10493 10050 10494
* 9338 9336
+ 9339 10496
* 9476 9338
+ 9550 10498
= 10499 1
+ 9473 10496
+ 9477 10498
= 10502 10491
= 10498 1
* 5 9750
* 5 8808
* 17 10506
= 10507 1
* 64 8776
spec 4868 8776 4870
* 59 8776
* 69 8808
* 1 8808
= 10512 10513
refl 10511
law 10515
subst 10514 59 64 4876 10516
= 1 10512
spec 84 8776 9570
subst 10518 10511 10505 10519 10516
subst 10508 10511 10509 10517 10520
subst 10508 10509 10050 10510 10521
* 590 9336
* 5 10523
* 597 9338
* 17 10525
= 10526 70
= 10525 1
* 1 9702
* 5 9704
= 10530 59
refl 10529
law 10532
subst 10531 9702 8776 9707 10533
* 8054 446
spec 9771 446 9772
* 8053 446
* 9289 590
= 10538 8054
refl 10537
law 10540
subst 10539 8053 8054 9577 10541
= 1 10538
spec 9292 446 9782
subst 10543 10537 10523 10544 10541
subst 10528 10537 10535 10542 10545
subst 10528 10535 10529 10536 10546
subst 10528 10529 9750 10534 10547
refl 10524
law 10549
subst 10527 10523 9750 10548 10550
spec 9506 9336 9507
subst 10504 10524 10505 10551 10552
subst 10504 10505 10050 10522 10553
refl 10501
law 10555
subst 10503 10496 10050 10554 10556
+ 1 10498
= 10499 10558
refl 10497
law 10560
subst 10559 9339 9473 9583 10561
subst 10500 10501 10490 10557 10562
* 9476 8
+ 9550 9504
= 10564 10565
* 10175 8
* 10175 5
* 10175 1
+ 10568 10569
= 10567 10570
all 10571
spec 74 9338 2077
spec 10572 1 10573
spec 10566 9336 10574
subst 10489 10497 10490 10563 10575
subst 10489 10490 10051 10495 10576
refl 10486
law 10578
subst 10488 10481 10051 10577 10579
+ 1 10483
= 10484 10581
refl 10482
law 10583
subst 10582 9961 9900 10001 10584
subst 10485 10486 10469 10580 10585
spec 9595 9960 9601
subst 10468 10482 10469 10586 10587
subst 10468 10469 10053 10480 10588
* 9544 6849
* 9546 1120
= 10591 9593
refl 10590
law 10593
subst 10592 6849 9960 10026 10594
* 1 1120
= 7967 10596
refl 6850
law 10598
subst 10597 1120 9544 9632 10599
subst 10465 10590 10466 10595 10600
subst 10465 10466 10053 10589 10601
refl 6851
law 10603
subst 10464 6850 10053 10602 10604
subst 7969 10453 10055 10462 10605
subst 7969 10055 8799 10452 10606
subst 7969 8799 7976 10048 10607
subst 7969 7976 6852 8772 10608
mp 6853 7966 10609
mp 6848 2077 10610
intro 10611
gen 10612
mp 6757 6758 10613
intro 10614
dne 10615
mp 6816 2077 10616
intro 10617
gen 10618
mp 6757 6758 10619
intro 10620
dne 10621
mp 6783 2077 10622
intro 10623
gen 10624
mp 6757 6758 10625
intro 10626
dne 10627
intro 10628
intro 10629
intro 10630
gen 10631
gen 10632
gen 10633
gen 10634
gen 10635
mp 1693 6755 10636
intro 10637
spec 181 590 2077
= 3991 5
imp 10640 89
all 10641
imp 10642 89
= 3861 5
imp 10644 89
all 10645
imp 10646 89
imp 10643 10647
imp 4583 10648
= 3984 17
imp 10650 89
all 10651
imp 10652 89
= 3984 5
imp 10654 89
all 10655
imp 10656 89
imp 108 10657
imp 10653 10658
all 10659
spec 125 848 2077
spec 10660 446 10661
spec 10649 590 10662
mp 1027 10663 2077
spec 1032 112 2077
mp 1178 10665 2077
intro 10666
mp 1034 10664 10667
mp 6677 10639 10668
intro 10669
dne 10670
intro 10671
mp 1029 2077 10672
+ 765 590
= 10674 798
imp 3859 3778
imp 10676 89
imp 10677 89
imp 2665 10678
imp 10679 89
imp 10680 89
imp 3743 10681
imp 10682 89
imp 10683 89
imp 10675 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
spec 1170 112 2077
+ 597 446
= 10697 765
imp 8296 89
imp 4638 10699
imp 10700 89
imp 10701 89
imp 1517 10702
imp 10703 89
imp 10704 89
imp 3958 10705
imp 10706 89
imp 10707 89
imp 10698 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
spec 10693 17 2077
= 5258 597
imp 8264 89
imp 3675 10719
imp 10720 89
imp 10721 89
imp 1214 10722
imp 10723 89
imp 10724 89
imp 3835 10725
imp 10726 89
imp 10727 89
imp 10718 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
spec 10714 5 2077
spec 10731 1 2077
mp 1178 2077 2077
mp 1214 2077 2077
mp 1249 2077 2077
mp 1146 2077 2077
mp 1251 10739 2077
intro 10740
mp 1271 10738 10741
intro 10742
mp 1274 10737 10743
intro 10744
mp 1277 10736 10745
intro 10746
mp 1280 10735 10747
intro 10748
mp 10733 10734 10749
intro 10750
mp 10716 10717 10751
intro 10752
mp 10695 10696 10753
intro 10754
intro 10755
mp 1173 10673 10756
intro 10757
intro 10758
intro 10759
intro 10760
intro 10761
intro 10762
gen 10763
gen 10764
gen 10765
gen 10766
gen 10767
gen 10768
gen 10769
mp 1445 10638 10770
intro 10771
= 127 112
imp 1146 89
all 10774
spec 892 17 2077
= 446 127
= 69 193
imp 10778 89
all 10779
= 59 0
imp 10781 89
spec 198 59 2077
= 0 59
= 0 1
imp 10785 89
imp 326 10786
spec 189 0 2077
spec 10787 59 10788
= 313 148
imp 10790 89
all 10791
imp 10792 89
imp 326 10793
imp 571 10794
spec 333 5 2077
spec 10795 1 10796
imp 3982 326
spec 991 590 2077
spec 10798 5 10799
mp 1372 10800 2077
mp 322 10797 10801
imp 3675 326
spec 991 112 2077
spec 10803 1 10804
mp 1146 10805 2077
mp 326 10802 10806
mp 330 10789 10807
= 1 69
refl 59
law 10810
subst 10809 59 0 2077 10811
mp 10784 10808 10812
intro 10813
mp 10782 10783 10814
= 590 446
* 590 193
* 446 193
= 10817 10818
* 597 193
= 10820 10817
= 597 590
imp 10821 10822
* 765 193
= 10824 221
= 765 5
imp 10825 10826
all 10827
spec 229 590 2077
spec 10828 446 10829
spec 10823 1 10830
= 8043 8053
* 597 430
= 10833 1
* 446 69
* 430 597
= 10836 1
= 127 1
* 69 446
* 430 590
= 10840 1
* 590 430
= 1 10842
= 10842 1
* 446 4550
* 590 9531
= 10846 1
* 5 8031
* 17 8034
= 10849 70
refl 10848
law 10851
subst 10850 8031 8000 8057 10852
* 9303 17
spec 9307 17 9313
* 9267 17
* 8032 112
= 10857 3391
refl 10856
law 10859
subst 10858 9267 9303 9319 10860
= 1 10857
spec 9326 17 9327
subst 10862 10856 10845 10863 10860
subst 10847 10856 10854 10861 10864
subst 10847 10854 10848 10855 10865
subst 10847 10848 8805 10853 10866
= 10842 8053
= 335 3391
spec 66 17 2077
spec 10869 5 10870
refl 10835
law 10872
subst 10868 69 4550 10871 10873
subst 10844 10845 8805 10867 10874
subst 10843 10835 8805 10875 10873
* 17 335
= 9534 10877
spec 9311 17 9312
spec 10878 446 10879
= 10840 8054
refl 10839
law 10882
subst 10881 69 4550 10871 10883
subst 10841 9909 8805 10880 10884
subst 10841 8805 10835 10876 10885
= 1 10840
= 5622 765
+ 765 446
= 10889 798
* 335 590
= 10891 127
imp 4638 10892
imp 8262 10893
imp 8295 10894
imp 10890 10895
imp 4721 10896
+ 798 590
= 10898 1036
= 3861 1050
imp 10900 89
all 10901
imp 10902 89
+ 1055 765
= 17 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10903 10909
imp 10910 89
imp 10911 89
imp 1045 10912
imp 10913 89
imp 10914 89
imp 258 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 3776 446
imp 3859 10924
imp 1112 10925
imp 10923 10926
imp 10899 10927
imp 4764 10928
all 10929
+ 1036 597
= 10931 1179
imp 3982 1148
imp 4057 10933
imp 3906 10934
imp 10932 10935
imp 8343 10936
all 10937
all 10938
= 798 0
imp 8355 10940
* 59 1047
= 10942 17
imp 10943 89
imp 1146 10944
imp 10945 89
imp 10946 89
imp 8387 10947
imp 10948 89
imp 10949 89
imp 4496 10950
imp 10951 89
imp 10952 89
imp 8363 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 8361 10967
imp 10968 89
imp 10941 10969
imp 10970 89
imp 1146 4059
imp 4193 10972
imp 4033 10973
imp 4655 10974
imp 10971 10975
all 10976
all 10977
all 10978
= 8420 1047
imp 10980 89
all 10981
imp 10982 89
imp 10983 1028
+ 1047 1
= 10985 1076
imp 10986 89
all 10987
imp 10988 89
+ 3872 112
= 10990 3998
= 637 4471
imp 10992 89
all 10993
imp 10994 89
+ 4476 127
= 17 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10995 11001
imp 11002 89
imp 11003 89
imp 4468 11004
imp 11005 89
imp 11006 89
imp 258 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 1152
imp 11016 89
imp 11017 89
imp 8464 11018
imp 11019 89
imp 11020 89
imp 10991 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 10989 11035
imp 11036 89
imp 10984 11037
imp 11038 89
imp 4304 1252
imp 4169 11040
imp 4697 11041
imp 11039 11042
all 11043
all 11044
all 11045
all 11046
+ 4006 1
= 11048 590
imp 11049 89
all 11050
imp 11051 89
imp 11052 1028
= 1030 1038
imp 11054 89
all 11055
imp 11056 89
= 1035 4134
v n23
= 169 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 297
all 11064
all 11065
* 7498 5
s 11067
= 1046 11068
imp 11069 89
all 11070
imp 11071 89
* 1 11068
+ 11073 446
= 17 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11072 11079
imp 11080 89
imp 11081 89
imp 11066 11082
imp 11083 89
imp 11084 89
imp 258 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 1155
imp 11094 89
imp 11095 89
imp 11058 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11057 11110
imp 11111 89
imp 11053 11112
imp 11113 89
= 1177 1076
imp 4280 1253
imp 11115 11116
imp 11114 11117
all 11118
all 11119
all 11120
all 11121
all 11122
spec 1262 765 2077
spec 11123 597 11124
spec 11047 446 11125
spec 10979 127 11126
spec 10939 112 11127
spec 10930 17 11128
spec 10897 5 11129
mp 4679 11130 2077
mp 10888 11131 2077
mp 8262 11132 2077
mp 1348 11133 2077
mp 1755 11134 2077
subst 10887 10839 112 11135 10883
subst 10838 10839 10835 10886 11136
imp 4649 4125
imp 4033 4202
imp 11139 89
imp 11140 89
imp 4655 11141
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
imp 11152 89
all 11153
imp 11154 89
imp 4654 11155
imp 11156 89
imp 11138 11157
imp 11158 89
imp 4691 4236
imp 4169 4313
imp 11161 89
imp 11162 89
imp 4697 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 4696 11177
imp 11178 89
imp 11160 11179
imp 11180 89
* 335 597
= 11182 127
imp 4638 11183
imp 8262 11184
imp 8295 11185
imp 10890 11186
imp 11181 11187
imp 4734 8312
imp 4415 8319
imp 11190 89
imp 11191 89
imp 4280 11192
imp 11193 89
imp 11194 89
imp 4740 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 4739 11209
imp 11210 89
imp 11189 11211
imp 11212 89
= 1147 446
imp 3859 11214
imp 1112 11215
imp 10923 11216
imp 10899 11217
imp 11213 11218
all 11219
imp 4776 10940
imp 4808 10947
imp 11222 89
imp 11223 89
imp 4391 11224
imp 11225 89
imp 11226 89
imp 4784 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 4782 11241
imp 11242 89
imp 11221 11243
imp 11244 89
imp 3982 4059
imp 4057 11246
imp 3906 11247
imp 10932 11248
imp 11245 11249
all 11250
all 11251
= 1036 0
imp 8355 11253
* 59 1076
= 11255 17
imp 11256 89
imp 1146 11257
imp 11258 89
imp 11259 89
imp 8387 11260
imp 11261 89
imp 11262 89
imp 4496 11263
imp 11264 89
imp 11265 89
imp 8363 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 8361 11280
imp 11281 89
imp 11254 11282
imp 11283 89
imp 1146 4195
imp 4193 11285
imp 4033 11286
imp 4655 11287
imp 11284 11288
all 11289
all 11290
all 11291
spec 11047 590 11125
spec 11292 127 11293
spec 11252 112 11294
spec 11220 17 11295
spec 11188 5 11296
mp 11159 11297 2077
mp 10888 11298 2077
mp 8262 11299 2077
mp 1348 11300 2077
mp 1755 11301 2077
subst 10837 112 10835 11137 11302
= 1 10836
* 4550 590
spec 10878 590 10879
= 10836 8044
refl 9975
law 11308
subst 11307 69 4550 10871 11309
subst 10837 11305 9902 11306 11310
subst 11304 9975 9902 11311 11309
* 590 4550
* 597 9531
= 11314 1
* 5 8032
* 17 8035
= 11317 70
refl 11316
law 11319
subst 11318 8032 8001 8047 11320
* 9338 17
spec 9506 17 9507
* 9346 17
* 9610 112
= 11325 3391
refl 11324
law 11327
subst 11326 9346 9338 9616 11328
= 1 11325
spec 9758 17 9759
subst 11330 11324 11313 11331 11328
subst 11315 11324 11322 11329 11332
subst 11315 11322 11316 11323 11333
subst 11315 11316 9902 11321 11334
= 10833 8043
* 590 69
refl 11337
law 11338
subst 11336 69 4550 10871 11339
subst 10834 11313 9902 11335 11340
subst 10834 9902 9975 11312 11341
subst 10834 9975 10835 11303 11342
subst 10832 69 193 2077 11343
mp 10819 10831 11344
mp 10816 2077 11345
intro 11346
gen 11347
mp 10780 10815 11348
intro 11349
dne 11350
mp 10777 2077 11351
intro 11352
gen 11353
mp 10775 10776 11354
intro 11355
dne 11356
mp 10773 2077 11357
intro 11358
gen 11359
mp 6757 6758 11360
intro 11361
dne 11362
mp 5487 2077 11363
intro 11364
gen 11365
mp 6757 6758 11366
intro 11367
dne 11368
mp 37 2077 11369
intro 11370
gen 11371
mp 1310 5512 11372
intro 11373
dne 11374
mp 104 2077 11375
intro 11376
spec 6351 1 6352
mp 1305 11378 2077
mp 1427 11379 2077
subst 6229 1 0 11380 6282
subst 6071 0 1 11381 6355
mp 104 2077 11382
intro 11383
mp 5486 11377 11384
intro 11385
dne 11386
intro 11387
intro 11388
gen 11389
gen 11390
gen 11391
gen 11392
mp 1433 10772 11393
intro 11394
mp 1268 2077 2077
intro 11396
intro 11397
mp 1295 2077 11398
intro 11399
dne 11400
mp 1267 11401 2077
intro 11402
intro 11403
gen 11404
gen 11405
gen 11406
mp 1301 11395 11407
intro 11408
mp 1173 2077 2077
intro 11410
intro 11411
mp 1175 2077 11412
intro 11413
dne 11414
mp 1034 11415 10667
= 10839 112
= 10840 127
* 127 112
* 11419 597
= 11420 446
* 9923 765
= 11422 590
* 9702 798
= 11424 1
= 1 597
= 3984 1050
imp 11427 89
all 11428
imp 11429 89
+ 1055 798
= 17 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11430 11436
imp 11437 89
imp 11438 89
imp 1045 11439
imp 11440 89
imp 11441 89
imp 258 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
= 4120 3881
imp 11451 89
all 11452
imp 11453 89
+ 3886 1036
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 3879 11463
imp 11464 89
imp 11465 89
imp 258 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
= 740 3881
imp 11475 89
all 11476
imp 11477 89
+ 3886 112
= 17 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 11486 89
imp 3879 11487
imp 11488 89
imp 11489 89
imp 258 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
= 597 1
imp 11498 11499
imp 11474 11500
= 740 4008
imp 11502 89
all 11503
imp 11504 89
+ 4013 112
= 17 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
imp 11513 89
imp 4005 11514
imp 11515 89
imp 11516 89
imp 258 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 104
imp 4304 11526
all 11527
spec 1020 1036 2077
spec 11528 590 11529
spec 11501 17 11530
mp 11450 11531 2077
mp 1075 11532 2077
refl 590
law 11534
subst 11426 590 17 11533 11535
* 9336 798
= 11537 112
= 1 590
= 3861 1087
imp 11540 89
all 11541
imp 11542 89
+ 1092 765
= 17 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11543 11549
imp 11550 89
imp 11551 89
imp 1083 11552
imp 11553 89
imp 11554 89
imp 258 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
= 740 1050
imp 11564 89
all 11565
imp 11566 89
+ 1055 112
= 17 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11567 11573
imp 11574 89
imp 11575 89
imp 1045 11576
imp 11577 89
imp 11578 89
imp 258 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
= 590 1
imp 11587 11588
imp 11450 11589
imp 11498 104
imp 4193 11591
all 11592
spec 1020 798 2077
spec 11593 446 11594
spec 11590 5 11595
mp 11563 11596 2077
mp 1112 11597 2077
refl 446
law 11599
subst 11539 446 5 11598 11600
* 70 798
= 11602 112
= 1 446
= 1023 1323
imp 11605 89
all 11606
imp 11607 89
+ 1328 597
= 17 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11608 11614
imp 11615 89
imp 11616 89
imp 1320 11617
imp 11618 89
imp 11619 89
imp 258 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
= 3861 1468
imp 11629 89
all 11630
imp 11631 89
+ 1473 765
= 17 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11632 11638
imp 11639 89
imp 11640 89
imp 1465 11641
imp 11642 89
imp 11643 89
imp 258 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
= 446 1
imp 4119 11653
imp 11652 11654
= 740 1087
imp 11656 89
all 11657
imp 11658 89
+ 1092 112
= 17 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11659 11665
imp 11666 89
imp 11667 89
imp 1083 11668
imp 11669 89
imp 11670 89
imp 258 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 104
imp 1112 11680
all 11681
spec 1020 597 2077
spec 11682 127 11683
spec 11655 1 11684
mp 11628 11685 2077
imp 589 297
all 11687
all 11688
* 380 5
s 11690
= 637 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 127
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
imp 11704 89
imp 11689 11705
imp 11706 89
imp 11707 89
imp 258 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
+ 798 597
= 1035 11717
+ 1 127
+ 1 765
= 11719 11720
= 127 765
imp 11721 11722
= 10456 13
= 446 5
imp 11724 11725
all 11726
spec 46 112 2077
spec 11727 597 11728
spec 11723 798 11729
+ 1036 127
= 11731 1
+ 1036 765
= 1 11733
refl 11717
law 11735
subst 11734 11717 1036 2077 11736
subst 11732 1036 11717 11737 2077
mp 11718 11730 11738
subst 11716 112 597 11739 2077
mp 3982 11686 11740
refl 127
law 11742
subst 11604 127 1 11741 11743
subst 11603 1 127 11744 2077
subst 11538 5 446 11601 11745
subst 11425 17 590 11536 11746
intro 11747
mp 1148 2077 2077
intro 11749
intro 11750
mp 1150 2077 11751
intro 11752
dne 11753
mp 1148 11748 11754
intro 11755
intro 10739
intro 11757
mp 1150 2077 11758
intro 11759
dne 11760
mp 1146 11756 11761
intro 11762
mp 1151 2077 2077
intro 11764
intro 11765
mp 1153 2077 11766
intro 11767
dne 11768
mp 1151 11763 11769
intro 11770
mp 1112 2077 2077
intro 11772
intro 11773
mp 1153 2077 11774
intro 11775
dne 11776
mp 1112 11771 11777
intro 11778
mp 1154 2077 2077
intro 11780
intro 11781
mp 1156 2077 11782
intro 11783
dne 11784
mp 1154 11779 11785
intro 11786
mp 1075 2077 2077
intro 11788
intro 11789
mp 1156 2077 11790
intro 11791
dne 11792
mp 1075 11787 11793
intro 11794
mp 1157 2077 2077
intro 11796
intro 11797
mp 1159 2077 11798
intro 11799
dne 11800
mp 1157 11795 11801
intro 11802
mp 1037 2077 2077
intro 11804
intro 11805
mp 1159 2077 11806
intro 11807
dne 11808
mp 1037 11803 11809
intro 11810
mp 1160 11811 2077
mp 11423 2077 11812
intro 11813
gen 11814
mp 1162 2077 11815
intro 11816
dne 11817
mp 11421 2077 11818
intro 11819
gen 11820
mp 1165 2077 11821
intro 11822
dne 11823
mp 11418 2077 11824
intro 11825
gen 11826
mp 1168 2077 11827
intro 11828
dne 11829
mp 11417 2077 11830
intro 11831
gen 11832
mp 1171 11416 11833
intro 11834
dne 11835
intro 11836
intro 11837
intro 11838
intro 11839
intro 11840
gen 11841
gen 11842
gen 11843
gen 11844
gen 11845
gen 11846
gen 11847
mp 1263 11409 11848
intro 11849
= 169 1022
imp 11851 89
all 11852
imp 11853 89
imp 11854 297
all 11855
all 11856
* 1612 5
s 11858
= 637 11859
imp 11860 89
all 11861
imp 11862 89
* 1 11859
+ 11864 127
= 17 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11863 11870
imp 11871 89
imp 11872 89
imp 11857 11873
imp 11874 89
imp 11875 89
imp 258 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
= 740 11859
imp 11885 89
all 11886
imp 11887 89
+ 11864 112
= 17 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 11888 11894
imp 11895 89
imp 11896 89
imp 11857 11897
imp 11898 89
imp 11899 89
imp 258 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 104
imp 11884 11909
all 11910
all 11911
imp 1020 11912
all 11913
= 637 245
imp 11915 89
all 11916
imp 11917 89
+ 250 127
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11918 11924
imp 11925 89
imp 11926 89
imp 300 11927
imp 11928 89
imp 11929 89
imp 258 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 917 104
imp 11938 11939
all 11940
all 11941
ind 1020
spec 919 1 2077
mp 917 11944 2077
subst 6229 1 51 11945 6282
spec 919 5 2077
mp 11938 11947 2077
subst 6071 51 1 11946 11948
intro 11949
intro 11950
gen 11951
gen 11952
mp 11942 11943 11953
= 17 385
imp 11955 89
imp 1146 11956
imp 11957 89
imp 11958 89
all 11959
= 169 1222
imp 11961 89
all 11962
imp 11963 89
imp 11964 297
all 11965
all 11966
* 4911 5
s 11968
= 740 11969
imp 11970 89
all 11971
imp 11972 89
* 1 11969
+ 11974 112
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11973 11980
imp 11981 89
imp 11982 89
imp 11967 11983
imp 11984 89
imp 11985 89
imp 258 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
= 5 646
imp 11995 89
imp 3675 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 11994 12001
spec 988 17 2077
spec 12002 5 12003
mp 11884 12004 2077
= 17 646
imp 12006 89
imp 3675 12007
imp 12008 89
imp 12009 89
all 12010
= 637 11969
imp 12012 89
all 12013
imp 12014 89
+ 11974 127
= 17 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 12023 89
imp 11967 12024
imp 12025 89
imp 12026 89
imp 258 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
= 169 1187
imp 12036 89
all 12037
imp 12038 89
imp 12039 297
all 12040
all 12041
* 4996 5
s 12043
= 740 12044
imp 12045 89
all 12046
imp 12047 89
* 1 12044
+ 12049 112
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
imp 12057 89
imp 12042 12058
imp 12059 89
imp 12060 89
imp 258 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
= 5 6849
imp 12070 89
imp 4638 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12069 12076
spec 988 112 2077
spec 12077 5 12078
mp 12035 12079 2077
= 7986 1
mp 12006 2077 2077
intro 12082
intro 12083
mp 12008 2077 12084
intro 12085
dne 12086
subst 5514 17 646 12087 5516
= 7986 6849
imp 4638 6071
imp 1813 12090
imp 3859 104
imp 1372 12092
all 12093
spec 12094 5 2077
spec 12091 1 12095
= 112 643
imp 12097 89
imp 1755 12098
mp 1755 2077 2077
intro 12100
intro 12101
mp 12099 2077 12102
intro 12103
dne 12104
mp 1755 12096 12105
mp 3675 2077 2077
intro 12107
intro 12108
mp 12008 2077 12109
intro 12110
dne 12111
mp 3675 12106 12112
refl 643
law 12114
subst 12089 5 1 12113 12115
subst 12081 646 17 12088 12116
mp 12097 2077 2077
intro 12118
intro 12119
mp 12099 2077 12120
intro 12121
dne 12122
subst 10838 643 17 12117 12123
mp 5487 2077 12124
intro 12125
gen 12126
mp 12011 12080 12127
intro 12128
dne 12129
mp 37 2077 12130
intro 12131
gen 12132
mp 11960 12005 12133
intro 12134
dne 12135
intro 12136
intro 12137
gen 12138
gen 12139
intro 12140
gen 12141
mp 11914 11954 12142
mp 1021 11850 12143
intro 12144
imp 944 326
all 12146
imp 991 12147
all 12148
imp 917 326
all 12150
ind 991
spec 317 0 2077
subst 326 51 1 11946 12153
intro 12154
gen 12155
mp 12151 12152 12156
= 5 385
imp 12158 89
imp 1146 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 11908 12164
spec 988 5 2077
spec 12165 1 12166
mp 944 12167 2077
subst 5961 5 979 2077 6226
= 313 380
imp 12170 89
all 12171
imp 12172 89
= 313 636
imp 12174 89
all 12175
imp 12176 89
= 313 643
imp 12178 89
all 12179
imp 12180 89
imp 326 12181
imp 12177 12182
spec 333 168 2077
spec 12183 1 12184
spec 317 17 2077
mp 12173 12185 12186
imp 1146 326
spec 12188 1 2077
mp 978 12189 2077
mp 326 12187 12190
subst 326 979 5 12169 12191
intro 12192
mp 980 2077 2077
intro 12194
intro 12195
mp 982 2077 12196
intro 12197
dne 12198
mp 980 12193 12199
intro 12200
mp 978 2077 2077
intro 12202
intro 12203
mp 982 2077 12204
intro 12205
dne 12206
mp 978 12201 12207
intro 12208
mp 983 12209 2077
mp 322 2077 12210
intro 12211
gen 12212
mp 985 12168 12213
intro 12214
dne 12215
intro 12216
gen 12217
intro 12218
gen 12219
mp 12149 12157 12220
mp 992 12145 12221
intro 12222
imp 11960 89
= 112 646
imp 12225 89
imp 3675 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
s 7986
= 7 12232
imp 12233 89
all 12234
imp 12235 89
* 1 12232
+ 12237 5
= 112 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12236 12243
imp 12244 89
imp 12245 89
all 12246
= 446 270
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 268 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
all 12257
spec 417 5 2077
spec 12258 1 12259
spec 415 112 12260
= 127 6849
imp 12262 89
imp 4638 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
spec 12266 1 2077
= 127 251
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 249 12274
imp 12275 89
= 590 270
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 268 12281
imp 12282 89
= 590 289
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 287 12288
imp 12289 89
imp 12283 12290
imp 1116 12291
all 12292
all 12293
= 169 1121
imp 12295 89
all 12296
imp 12297 89
+ 1126 17
= 127 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 89
imp 12294 12307
imp 12308 89
imp 12309 89
imp 12276 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
spec 3673 17 2077
s 2071
= 243 12317
imp 12318 89
all 12319
imp 12320 89
* 1 12317
+ 12322 51
= 112 12323
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 12321 12328
imp 12329 89
* 281 127
s 12331
= 280 12332
imp 12333 89
all 12334
imp 12335 89
* 1 12332
+ 12337 278
= 446 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12336 12343
imp 12344 89
imp 822 12345
imp 948 12346
all 12347
all 12348
imp 12349 12246
imp 12350 89
imp 12351 89
imp 12330 12352
imp 12353 89
spec 12313 5 2077
mp 12330 2077 2077
= 7 462
imp 12357 89
all 12358
imp 12359 89
* 1 462
+ 12361 5
= 590 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
+ 11691 1
s 380
* 12371 446
s 12372
= 12370 12373
imp 12374 89
all 12375
imp 12376 89
* 1 12373
+ 12378 11690
= 590 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12377 12384
imp 12385 89
imp 12369 12386
imp 5442 12387
* 281 590
s 12389
= 280 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 278
= 597 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 606 12403
imp 12039 12404
all 12405
spec 12406 5 2077
spec 12388 1 12407
= 3991 1022
imp 12409 89
all 12410
imp 12411 89
= 4127 5
imp 12413 89
all 12414
imp 12415 89
imp 12416 6454
imp 5411 12417
spec 6459 590 6460
spec 12418 848 12419
mp 948 12420 2077
spec 102 590 2077
mp 12412 12421 12422
mp 11854 12408 12423
mp 822 12424 2077
intro 12425
intro 12426
gen 12427
gen 12428
mp 12349 2077 12429
mp 12245 12430 2077
intro 12431
mp 12351 12356 12432
intro 12433
mp 12354 12355 12434
intro 12435
mp 12315 12316 12436
intro 12437
mp 3675 2077 12438
+ 953 1
* 1612 17
s 12441
= 12440 12442
imp 12443 89
all 12444
imp 12445 89
* 1 12442
+ 12447 952
= 112 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12446 12453
imp 12454 89
= 637 12442
imp 12456 89
all 12457
imp 12458 89
+ 12447 127
= 112 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
* 4911 112
s 12468
= 1046 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 446
= 127 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
= 7 12469
imp 12483 89
all 12484
imp 12485 89
+ 12474 5
= 127 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12486 12492
imp 12493 89
imp 12494 10838
imp 12482 12495
* 4996 127
s 12497
= 169 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 17
= 446 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
= 7 12498
imp 12512 89
all 12513
imp 12514 89
+ 12503 5
= 446 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 104
imp 12511 12524
all 12525
= 169 462
imp 12527 89
all 12528
imp 12529 89
+ 12361 17
= 590 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12530 12536
imp 12537 89
imp 12369 104
imp 12538 12539
all 12540
all 12541
= 597 540
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 538 12547
imp 12548 89
= 597 692
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 691 12554
imp 12555 89
imp 12556 104
imp 12549 12557
all 12558
all 12559
all 12560
spec 705 17 2077
spec 12561 5 12562
spec 12542 636 12563
spec 12526 112 12564
spec 12496 646 12565
mp 12467 12566 2077
= 1046 638
imp 12568 89
all 12569
imp 12570 89
= 2735 848
imp 12572 89
all 12573
imp 12574 89
s 7989
= 7 12576
imp 12577 89
all 12578
imp 12579 89
* 1 12576
+ 12581 5
= 127 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12580 12587
imp 12588 89
+ 1121 1
= 12590 12469
imp 12591 89
all 12592
imp 12593 89
+ 12474 1120
= 127 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 12589 12602
imp 12575 12603
imp 11854 12346
all 12605
spec 12606 127 2077
spec 12604 1 12607
spec 92 636 2077
mp 12571 12608 12609
mp 12245 12610 2077
mp 12455 12567 12611
mp 12225 12439 12612
intro 12613
mp 12228 12269 12614
intro 12615
mp 12268 2077 12616
intro 12617
gen 12618
mp 12247 12261 12619
intro 12620
dne 12621
intro 12622
mp 932 2077 2077
intro 12624
intro 12625
mp 934 2077 12626
intro 12627
dne 12628
mp 932 12623 12629
intro 12630
mp 855 2077 2077
intro 12632
intro 12633
mp 934 2077 12634
intro 12635
dne 12636
mp 855 12631 12637
intro 12638
mp 935 2077 2077
intro 12640
intro 12641
mp 937 2077 12642
intro 12643
dne 12644
mp 935 12639 12645
intro 12646
mp 258 2077 2077
intro 12648
intro 12649
mp 937 2077 12650
intro 12651
dne 12652
mp 258 12647 12653
intro 12654
mp 938 12655 2077
mp 12231 2077 12656
intro 12657
gen 12658
mp 940 2077 12659
intro 12660
dne 12661
mp 12224 2077 12662
intro 12663
gen 12664
mp 943 2077 12665
intro 12666
dne 12667
intro 12668
gen 12669
gen 12670
mp 989 12223 12671
intro 12672
= 5 51
= 17 51
= 637 12317
imp 12676 89
all 12677
imp 12678 89
+ 12322 127
= 112 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12679 12685
imp 12686 89
= 7 12317
imp 12688 89
all 12689
imp 12690 89
+ 12322 5
= 112 12692
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12691 12697
imp 12698 89
imp 12699 4993
imp 12687 12700
s 3374
= 169 12702
imp 12703 89
all 12704
imp 12705 89
* 1 12702
+ 12707 17
= 127 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12706 12713
imp 12714 89
= 7 12702
imp 12716 89
all 12717
imp 12718 89
+ 12707 5
= 127 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12719 12725
imp 12726 89
imp 12727 104
imp 12715 12728
all 12729
= 590 540
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 538 12735
imp 12736 89
= 590 692
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 691 12742
imp 12743 89
imp 12744 104
imp 12737 12745
all 12746
all 12747
all 12748
spec 705 5 2077
spec 12749 1 12750
spec 703 0 12751
spec 12730 17 12752
spec 12701 51 12753
mp 905 12754 2077
mp 258 12755 2077
intro 12756
mp 905 2077 2077
intro 12758
intro 12759
mp 907 2077 12760
intro 12761
dne 12762
mp 905 12757 12763
intro 12764
mp 300 2077 2077
intro 12766
intro 12767
mp 907 2077 12768
intro 12769
dne 12770
mp 300 12765 12771
intro 12772
mp 908 2077 2077
intro 12774
intro 12775
mp 910 2077 12776
intro 12777
dne 12778
mp 908 12773 12779
intro 12780
mp 910 2077 12650
intro 12782
dne 12783
mp 258 12781 12784
intro 12785
mp 911 12786 2077
mp 12675 2077 12787
intro 12788
gen 12789
mp 913 2077 12790
intro 12791
dne 12792
mp 12674 2077 12793
intro 12794
gen 12795
mp 916 2077 12796
intro 12797
dne 12798
intro 12799
gen 12800
mp 920 12673 12801
intro 12802
imp 944 89
all 12804
imp 12805 89
imp 892 12806
all 12807
imp 917 89
all 12809
imp 12810 89
ind 892
spec 12809 51 2077
mp 312 12813 2077
intro 12814
mp 12811 12812 12815
imp 11908 89
all 12817
imp 12818 89
spec 12817 58 2077
* 638 112
s 12821
+ 12822 1
= 12823 11859
imp 12824 89
all 12825
imp 12826 89
+ 11864 12821
= 17 12828
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 12827 12833
imp 12834 89
imp 12835 89
imp 11857 12836
imp 12837 89
imp 12838 89
imp 258 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 978 12847
spec 888 5 2077
spec 12848 1 12849
mp 847 12850 2077
mp 886 12820 12851
intro 12852
mp 12819 2077 12853
intro 12854
gen 12855
mp 891 2077 12856
intro 12857
dne 12858
intro 12859
gen 12860
mp 12808 12816 12861
mp 893 12803 12862
intro 12863
* 638 127
s 12865
+ 12866 1
= 12867 11859
imp 12868 89
all 12869
imp 12870 89
+ 11864 12865
= 17 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 12871 12877
imp 12878 89
imp 12879 89
imp 11857 12880
imp 12881 89
imp 12882 89
imp 258 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
* 848 446
s 12892
+ 12893 1
= 12894 11969
imp 12895 89
all 12896
imp 12897 89
+ 11974 12892
= 17 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12898 12904
imp 12905 89
imp 12906 89
imp 11967 12907
imp 12908 89
imp 12909 89
imp 258 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
= 7 459
imp 12919 89
all 12920
imp 12921 89
* 1 459
+ 12923 5
= 590 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12922 12929
imp 12930 89
imp 12931 277
imp 11964 12932
all 12933
all 12934
imp 12935 89
imp 12906 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 606 277
imp 12039 12944
all 12945
all 12946
imp 12947 89
imp 12057 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
* 380 17
= 798 767
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 764 12962
imp 12963 89
imp 12964 277
imp 758 12965
all 12966
all 12967
imp 12968 89
imp 754 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
all 12977
all 12978
spec 790 5 2077
spec 12979 1 12980
spec 788 380 12981
spec 12956 12957 12982
* 1022 590
s 12984
+ 12985 1
= 12986 12044
imp 12987 89
all 12988
imp 12989 89
+ 12049 12984
= 17 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12990 12996
imp 12997 89
imp 12998 89
imp 12042 12999
imp 13000 89
imp 13001 89
imp 258 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
* 1222 597
s 13011
+ 13012 1
= 13013 6865
imp 13014 89
all 13015
imp 13016 89
+ 6870 13011
= 17 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13017 13023
imp 13024 89
imp 13025 89
imp 6860 13026
imp 13027 89
imp 13028 89
imp 258 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
= 112 251
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 249 13042
imp 13043 89
= 446 289
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 287 13049
imp 13050 89
imp 12254 13051
imp 12039 13052
all 13053
all 13054
= 112 12991
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 12990 13060
imp 13061 89
imp 13062 89
imp 13055 13063
imp 13064 89
imp 13065 89
imp 13044 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
spec 13035 5 2077
spec 13069 1 2077
= 243 12702
imp 13074 89
all 13075
imp 13076 89
+ 12707 51
= 127 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13077 13083
imp 13084 89
= 313 848
imp 13086 89
all 13087
imp 13088 89
= 313 1022
imp 13090 89
all 13091
imp 13092 89
* 51 127
s 13094
= 7 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 5
= 446 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
imp 13108 12699
imp 13093 13109
spec 12934 0 2077
spec 13110 51 13111
spec 317 446 2077
mp 13089 13112 13113
mp 13085 13114 2077
mp 258 2077 13115
= 5 597
imp 13117 89
* 281 446
s 13119
= 280 13120
imp 13121 89
all 13122
imp 13123 89
* 1 13120
+ 13125 278
= 590 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13124 13131
imp 13132 89
+ 281 1
= 13134 1222
imp 13135 89
all 13136
imp 13137 89
+ 12371 1
= 13139 1187
imp 13140 89
all 13141
imp 13142 89
* 12371 590
s 13144
= 7 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 5
= 597 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
* 12371 127
s 13159
= 7 13160
imp 13161 89
all 13162
imp 13163 89
* 1 13160
+ 13165 5
= 446 13166
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 13164 13171
imp 13172 89
imp 13158 13173
imp 13143 13174
imp 774 12931
imp 6857 13176
all 13177
spec 13178 6 2077
spec 13175 58 13179
= 13139 6
imp 13181 89
all 13182
imp 13183 89
imp 6454 13184
spec 175 6 2077
spec 13185 597 13186
mp 1116 13187 2077
mp 13138 13180 13188
= 740 798
imp 13190 89
all 13191
imp 13192 89
* 380 590
s 13194
= 7 13195
imp 13196 89
all 13197
imp 13198 89
* 1 13195
+ 13200 5
= 597 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13199 13206
imp 13207 89
= 12370 13145
imp 13209 89
all 13210
imp 13211 89
+ 13150 11690
= 597 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13212 13218
imp 13219 89
imp 13208 13220
imp 13193 13221
* 281 597
s 13223
= 280 13224
imp 13225 89
all 13226
imp 13227 89
* 1 13224
+ 13229 278
= 765 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13228 13235
imp 13236 89
imp 774 13237
imp 1218 13238
all 13239
spec 13240 5 2077
spec 13222 1 13241
mp 1116 13242 2077
all 13178
imp 1861 808
all 13245
all 13246
= 740 1187
imp 13248 89
all 13249
imp 13250 89
imp 699 13208
imp 13251 13252
imp 13247 13253
* 168 798
s 13255
= 7 13256
imp 13257 89
all 13258
imp 13259 89
* 1 13256
+ 13261 5
= 1036 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13260 13267
imp 13268 89
imp 13269 774
imp 1556 13270
all 13271
all 13272
imp 12931 774
imp 6857 13274
imp 13273 13275
all 13276
* 168 1036
s 13278
= 7 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 5
= 1179 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
imp 13292 807
imp 589 13293
all 13294
all 13295
imp 606 807
imp 815 13297
imp 13296 13298
all 13299
all 13300
* 168 1179
s 13302
= 7 13303
imp 13304 89
all 13305
imp 13306 89
* 1 13303
+ 13308 5
= 1084 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13307 13314
imp 13315 89
= 1036 599
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 596 13321
imp 13322 89
imp 13316 13323
imp 589 13324
all 13325
all 13326
= 765 718
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 716 13332
imp 13333 89
imp 13334 13269
imp 815 13335
imp 13327 13336
all 13337
all 13338
all 13339
* 168 1084
s 13341
= 7 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 5
= 1047 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
imp 13355 606
imp 589 13356
all 13357
all 13358
imp 822 13292
imp 815 13360
imp 13359 13361
all 13362
all 13363
all 13364
all 13365
= 1076 800
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 797 13371
imp 13372 89
imp 13373 606
imp 589 13374
all 13375
all 13376
= 1084 599
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 596 13382
imp 13383 89
imp 822 13384
imp 815 13385
imp 13377 13386
all 13387
all 13388
all 13389
all 13390
all 13391
spec 831 446 2077
spec 13392 127 13393
spec 13366 112 13394
spec 13340 17 13395
spec 13301 1022 13396
spec 13277 5 13397
spec 13254 1 13398
mp 13244 13399 2077
mp 11964 13400 2077
mp 277 13401 2077
mp 12931 13243 13402
mp 13133 13189 13403
intro 13404
= 25 765
imp 13406 89
all 13407
imp 13408 89
imp 6071 89
imp 13410 6454
imp 121 13411
spec 210 5 2077
spec 13412 597 13413
= 740 6
imp 13415 89
all 13416
imp 13417 89
imp 13418 121
spec 349 5 2077
spec 13419 597 13420
mp 11964 13421 2077
mp 13409 13414 13422
mp 13118 13423 2077
mp 1116 13405 13424
mp 296 2077 13425
intro 13426
* 6 17
s 13428
+ 13429 1
s 6
* 13431 127
s 13432
= 13430 13433
imp 13434 89
all 13435
imp 13436 89
* 1 13433
+ 13438 13428
= 446 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13437 13444
imp 13445 89
subst 5961 5 597 2077 6226
+ 1189 1
* 1865 127
s 13449
= 13448 13450
imp 13451 89
all 13452
imp 13453 89
* 1 13450
+ 13455 1188
= 446 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13454 13461
imp 13462 89
= 7 6862
imp 13464 89
all 13465
imp 13466 89
* 1 6862
+ 13468 5
= 127 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13467 13474
imp 13475 89
= 1023 6862
imp 13477 89
all 13478
imp 13479 89
+ 13468 597
= 127 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13480 13486
imp 13487 89
= 3861 6892
imp 13489 89
all 13490
imp 13491 89
* 1 6892
+ 13493 765
= 446 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
= 7 6892
imp 13502 89
all 13503
imp 13504 89
+ 13493 5
= 446 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
imp 13513 11499
imp 13501 13514
= 169 6919
imp 13516 89
all 13517
imp 13518 89
* 1 6919
+ 13520 17
= 590 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13519 13526
imp 13527 89
= 7 6919
imp 13529 89
all 13530
imp 13531 89
+ 13520 5
= 590 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13540 104
imp 13528 13541
all 13542
= 169 13195
imp 13544 89
all 13545
imp 13546 89
+ 13200 17
= 597 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13547 13553
imp 13554 89
imp 13208 104
imp 13555 13556
all 13557
all 13558
= 765 540
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 538 13564
imp 13565 89
= 765 692
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 691 13571
imp 13572 89
imp 13573 104
imp 13566 13574
all 13575
all 13576
all 13577
spec 705 112 2077
spec 13578 17 13579
spec 13559 597 13580
spec 13543 590 13581
spec 13515 1 13582
* 1222 446
s 13584
= 1023 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 597
= 590 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
= 3861 1222
imp 13599 89
all 13600
imp 13601 89
= 3984 1187
imp 13603 89
all 13604
imp 13605 89
* 1187 590
s 13607
= 7 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 5
= 597 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 13621 13513
imp 13606 13622
spec 13178 597 2077
spec 13623 590 13624
spec 92 1022 2077
mp 13602 13625 13626
mp 13598 13627 2077
mp 13488 13583 13628
= 169 503
imp 13630 89
all 13631
imp 13632 89
* 1 503
+ 13634 17
= 446 13635
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 13633 13640
imp 13641 89
subst 13642 5 597 2077 2077
mp 13476 13629 13643
subst 13463 590 1 13644 2077
subst 13446 597 5 13447 13645
mp 296 2077 13646
intro 13647
mp 13118 13427 13648
intro 13649
dne 13650
intro 13651
intro 13652
gen 13653
gen 13654
mp 11967 2077 13655
mp 12906 13656 2077
intro 13657
mp 12909 13116 13658
intro 13659
mp 12912 13073 13660
intro 13661
mp 13071 13072 13662
intro 13663
intro 13664
mp 12935 2077 2077
intro 13666
intro 13667
mp 12937 2077 13668
intro 13669
dne 13670
mp 12935 13665 13671
intro 13672
mp 12906 2077 2077
intro 13674
intro 13675
mp 12937 2077 13676
intro 13677
dne 13678
mp 12906 13673 13679
intro 13680
mp 12938 13681 2077
mp 13037 2077 13682
intro 13683
gen 13684
mp 12940 2077 13685
intro 13686
dne 13687
mp 13010 2077 13688
intro 13689
gen 13690
mp 12943 12983 13691
intro 13692
dne 13693
intro 13694
mp 754 2077 2077
intro 13696
intro 13697
mp 837 2077 13698
intro 13699
dne 13700
mp 754 13695 13701
intro 13702
mp 835 2077 2077
intro 13704
intro 13705
mp 837 2077 13706
intro 13707
dne 13708
mp 835 13703 13709
intro 13710
mp 838 2077 2077
intro 13712
intro 13713
mp 840 2077 13714
intro 13715
dne 13716
mp 838 13711 13717
intro 13718
mp 840 2077 12650
intro 13720
dne 13721
mp 258 13719 13722
intro 13723
mp 841 13724 2077
mp 12918 2077 13725
intro 13726
gen 13727
mp 843 2077 13728
intro 13729
dne 13730
mp 12891 2077 13731
intro 13732
gen 13733
mp 846 2077 13734
intro 13735
dne 13736
intro 13737
gen 13738
gen 13739
mp 889 12864 13740
intro 13741
* 380 597
s 13743
= 7 13744
imp 13745 89
all 13746
imp 13747 89
* 1 13744
+ 13749 5
= 765 13750
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 13748 13755
imp 13756 89
imp 13757 89
all 13758
imp 807 89
all 13760
imp 13761 89
= 1036 270
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 268 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
all 13772
spec 417 590 2077
spec 13773 446 13774
spec 13762 5 13775
= 169 13744
imp 13777 89
all 13778
imp 13779 89
+ 13749 17
= 765 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13780 13786
imp 13787 89
* 636 765
s 13789
= 7 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 5
= 798 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
* 636 590
s 13804
= 169 13805
imp 13806 89
all 13807
imp 13808 89
* 1 13805
+ 13810 17
= 597 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13809 13816
imp 13817 89
= 7 13805
imp 13819 89
all 13820
imp 13821 89
+ 13810 5
= 597 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
imp 13830 104
imp 13818 13831
* 638 597
s 13833
= 169 13834
imp 13835 89
all 13836
imp 13837 89
* 1 13834
+ 13839 17
= 765 13840
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13838 13845
imp 13846 89
= 7 13834
imp 13848 89
all 13849
imp 13850 89
+ 13839 5
= 765 13852
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 13851 13857
imp 13858 89
imp 13859 104
imp 13847 13860
all 13861
* 380 765
s 13863
= 169 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 17
= 798 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
= 7 13864
imp 13878 89
all 13879
imp 13880 89
+ 13869 5
= 798 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13881 13887
imp 13888 89
imp 13889 104
imp 13877 13890
all 13891
all 13892
= 1036 540
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 538 13898
imp 13899 89
= 1036 692
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 691 13905
imp 13906 89
imp 13907 104
imp 13900 13908
all 13909
all 13910
all 13911
spec 705 446 2077
spec 13912 127 13913
spec 13893 17 13914
spec 13862 1 13915
spec 13832 5 13916
imp 13803 13830
imp 1550 13918
imp 758 13270
all 13920
spec 13921 17 2077
spec 13919 1 13922
mp 1855 13923 2077
mp 13757 13924 2077
mp 12369 13917 13925
mp 12538 13926 2077
subst 13803 1 5 13927 2077
mp 13788 2077 13928
intro 13929
gen 13930
mp 13759 13776 13931
intro 13932
dne 13933
intro 13934
intro 13935
intro 13936
gen 13937
gen 13938
gen 13939
gen 13940
gen 13941
gen 13942
gen 13943
mp 832 13742 13944
intro 13945
imp 445 365
imp 326 13947
all 13948
+ 446 17
+ 13950 1
= 13951 5
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13949 13956
imp 13957 89
imp 13958 89
imp 326 13959
imp 13960 89
imp 13961 89
all 13962
+ 1312 1
= 13964 5
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 368 13969
imp 13970 89
imp 13971 89
imp 326 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
spec 378 113 2077
spec 13977 5 13978
imp 807 277
imp 948 13980
all 13981
all 13982
imp 13983 89
imp 1004 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 774 725
imp 758 13993
all 13994
all 13995
imp 13996 89
all 13997
= 2601 5
imp 13999 89
all 14000
imp 14001 89
imp 5508 365
imp 326 14003
all 14004
= 1030 5
imp 14006 89
all 14007
imp 14008 89
imp 807 725
imp 948 14010
all 14011
all 14012
imp 14013 89
all 14014
imp 14015 89
imp 14009 14016
imp 14005 14017
imp 326 14018
imp 13269 725
imp 589 14020
all 14021
all 14022
imp 14023 89
all 14024
imp 14025 89
imp 10643 14026
imp 368 14027
imp 326 14028
all 14029
= 1179 599
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 596 14035
imp 14036 89
imp 14037 725
imp 589 14038
all 14039
all 14040
imp 14041 89
all 14042
imp 14043 89
imp 12416 14044
imp 368 14045
imp 326 14046
all 14047
all 14048
spec 738 127 2077
spec 14049 112 14050
spec 14030 17 14051
spec 14019 1 14052
mp 326 14053 2077
mp 13949 14054 2077
= 2601 13950
imp 14056 89
all 14057
imp 14058 89
= 1030 1312
imp 14060 89
all 14061
imp 14062 89
imp 13968 14009
imp 14063 14064
= 3991 17
imp 14066 89
all 14067
imp 14068 89
imp 108 10643
imp 14069 14070
all 14071
spec 125 127 2077
spec 14072 3309 14073
spec 14065 1 14074
= 3309 3309
spec 14057 5 2077
refl 3309
law 14078
mp 14076 14077 14079
intro 14080
mp 14059 14075 14081
mp 13955 14082 2077
mp 14002 14055 14083
imp 13269 277
imp 1116 14085
all 14086
all 14087
imp 14088 89
imp 6530 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
= 637 12822
imp 14098 89
all 14099
imp 14100 89
* 1 12822
+ 14102 127
= 5 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14101 14108
imp 14109 89
= 127 12924
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 12922 14115
imp 14116 89
= 112 12924
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 12922 14122
imp 14123 89
imp 14117 14124
imp 948 14125
all 14126
all 14127
imp 14128 89
imp 14110 14129
imp 14130 89
imp 14131 89
all 14132
imp 5508 494
imp 326 14134
all 14135
= 8 590
imp 14137 89
all 14138
imp 14139 89
imp 14140 575
imp 326 14141
all 14142
* 848 127
s 14144
= 169 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 17
= 5 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
= 446 599
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 596 14163
imp 14164 89
imp 14165 613
imp 1116 14166
all 14167
all 14168
imp 14169 89
imp 14158 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 361 14175
imp 14143 14176
imp 571 14177
imp 361 450
imp 326 14179
all 14180
= 5 12531
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 12530 14186
imp 14187 89
= 590 767
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 764 14193
imp 14194 89
= 112 767
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 764 14200
imp 14201 89
imp 14195 14202
imp 589 14203
all 14204
all 14205
imp 14206 89
imp 14188 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 445 14212
imp 14181 14213
imp 441 14214
all 14215
spec 629 1 2077
spec 628 5 14217
spec 14216 112 14218
spec 14178 17 14219
mp 322 14220 2077
mp 14136 14221 2077
= 13964 17
imp 14223 89
all 14224
imp 14225 89
= 113 1312
imp 14227 89
all 14228
imp 14229 89
= 128 5622
imp 14231 89
all 14232
imp 14233 89
+ 5622 1
= 14235 5
imp 14236 89
all 14237
imp 14238 89
imp 14239 710
imp 14234 14240
= 2601 17
imp 14242 89
all 14243
imp 14244 89
imp 108 14002
imp 14245 14246
all 14247
spec 125 17 2077
spec 14248 13950 14249
spec 14241 5 14250
+ 17 446
= 14252 13950
spec 14228 446 2077
spec 3169 446 3170
mp 14253 14254 14255
intro 14256
mp 14230 14251 14257
mp 14226 14258 2077
mp 117 14222 14259
= 2735 1706
imp 14261 89
all 14262
imp 14263 89
+ 1711 590
= 17 14265
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 14264 14270
imp 14271 89
imp 13292 277
imp 1701 14273
all 14274
all 14275
imp 14276 89
imp 14272 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
spec 14283 1 2077
imp 807 14124
imp 948 14287
all 14288
all 14289
imp 14290 89
imp 14110 14291
imp 14292 89
spec 14092 17 2077
mp 14110 2077 2077
= 446 13201
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 13199 14300
imp 14301 89
= 127 13201
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 13199 14307
imp 14308 89
imp 14302 14309
imp 5411 14310
= 446 767
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 764 14316
imp 14317 89
imp 14195 14318
imp 1701 14319
all 14320
spec 14321 5 2077
spec 14311 1 14322
mp 948 14323 2077
* 380 798
s 14325
= 7 14326
imp 14327 89
all 14328
imp 14329 89
* 1 14326
+ 14331 5
= 1036 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14330 14337
imp 14338 89
imp 14339 14302
imp 5411 14340
imp 13292 14195
imp 1701 14342
all 14343
spec 14344 5 2077
spec 14341 1 14345
mp 948 14346 2077
mp 807 14347 2077
mp 14117 14324 14348
intro 14349
intro 14350
gen 14351
gen 14352
mp 14290 14295 14353
intro 14354
mp 14293 14294 14355
intro 14356
mp 14094 14286 14357
intro 14358
intro 14359
mp 14128 2077 2077
intro 14361
intro 14362
mp 14130 2077 14363
intro 14364
dne 14365
mp 14128 14360 14366
intro 14367
intro 14295
intro 14369
mp 14130 2077 14370
intro 14371
dne 14372
mp 14110 14368 14373
intro 14374
mp 14131 14375 2077
mp 14285 2077 14376
intro 14377
gen 14378
mp 14133 14260 14379
intro 14380
dne 14381
mp 14097 2077 14382
intro 14383
gen 14384
mp 13998 14084 14385
intro 14386
dne 14387
intro 14388
mp 13955 2077 2077
intro 14390
intro 14391
mp 13957 2077 14392
intro 14393
dne 14394
mp 13955 14389 14395
intro 14396
mp 13949 2077 2077
intro 14398
intro 14399
mp 13957 2077 14400
intro 14401
dne 14402
mp 13949 14397 14403
intro 14404
mp 13958 2077 2077
intro 14406
intro 14407
mp 13960 2077 14408
intro 14409
dne 14410
mp 13958 14405 14411
intro 14412
mp 326 2077 2077
intro 14414
intro 14415
mp 13960 2077 14416
intro 14417
dne 14418
mp 326 14413 14419
intro 14420
mp 13961 14421 2077
mp 13992 2077 14422
intro 14423
gen 14424
mp 13963 13979 14425
intro 14426
dne 14427
gen 14428
gen 14429
gen 14430
gen 14431
mp 791 13946 14432
intro 14433
= 169 127
imp 14435 89
all 14436
imp 14437 89
imp 774 14124
imp 14438 14439
all 14440
all 14441
imp 14442 89
all 14443
imp 14444 89
imp 361 14445
all 14446
spec 14446 5 2077
spec 92 5 2077
mp 6481 14448 14449
intro 14450
= 169 636
imp 14452 89
all 14453
imp 14454 89
imp 14455 14439
all 14456
all 14457
imp 14458 89
all 14459
imp 14460 89
imp 501 14461
imp 14446 14462
all 14463
= 2 17
imp 14465 89
all 14466
imp 14467 89
imp 262 726
all 14469
all 14470
imp 14471 89
all 14472
imp 14473 89
imp 14468 14474
ind 14446
= 0 270
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 268 14481
imp 14482 89
imp 12931 14483
imp 262 14484
all 14485
all 14486
spec 14472 0 2077
= 740 0
imp 14489 89
all 14490
imp 14491 89
imp 97 6454
imp 14492 14493
spec 6459 0 6460
spec 14494 5 14495
mp 262 14496 2077
spec 97 5 2077
mp 14468 14497 14498
mp 6449 6450 14499
intro 14500
dne 14501
intro 14502
intro 14503
gen 14504
gen 14505
mp 14487 14488 14506
intro 14507
intro 14508
mp 14475 14476 14509
mp 361 2077 2077
= 169 638
imp 14512 89
all 14513
imp 14514 89
imp 807 613
imp 14515 14516
all 14517
all 14518
imp 14519 89
all 14520
imp 14521 89
imp 13208 89
all 14523
imp 774 89
all 14525
imp 14526 89
= 798 270
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 268 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
all 14537
spec 417 446 2077
spec 14538 127 14539
spec 14527 5 14540
imp 13269 14202
imp 852 14542
all 14543
all 14544
imp 14545 89
all 14546
imp 14547 89
* 636 446
s 14549
= 169 14550
imp 14551 89
all 14552
imp 14553 89
* 1 14550
+ 14555 17
= 5 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14554 14561
imp 14562 89
imp 14318 14202
imp 758 14564
all 14565
all 14566
imp 14567 89
imp 14563 14568
imp 14569 89
imp 14570 89
all 14571
= 313 446
imp 14573 89
all 14574
imp 14575 89
= 59 590
imp 14577 89
all 14578
imp 14579 89
imp 5508 14580
imp 326 14581
all 14582
* 638 590
s 14584
= 169 14585
imp 14586 89
all 14587
imp 14588 89
* 1 14585
+ 14590 17
= 5 14591
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14589 14596
imp 14597 89
= 590 800
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 797 14603
imp 14604 89
= 112 800
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 797 14610
imp 14611 89
imp 14605 14612
imp 948 14613
all 14614
all 14615
imp 14616 89
imp 14598 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 5508 14622
imp 14583 14623
imp 14576 14624
= 313 590
imp 14626 89
all 14627
imp 14628 89
= 59 597
imp 14630 89
all 14631
imp 14632 89
imp 361 14633
imp 326 14634
all 14635
= 5 13781
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
imp 13780 14641
imp 14642 89
= 597 13262
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 13260 14648
imp 14649 89
= 112 13262
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 13260 14655
imp 14656 89
imp 14650 14657
imp 589 14658
all 14659
all 14660
imp 14661 89
imp 14643 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14140 14667
imp 14636 14668
imp 14629 14669
all 14670
= 765 599
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 596 14676
imp 14677 89
imp 14678 613
imp 589 14679
all 14680
all 14681
imp 14682 89
imp 585 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 361 14688
imp 578 14689
imp 571 14690
all 14691
all 14692
spec 629 5 2077
spec 14693 112 14694
spec 14671 17 14695
spec 14625 1 14696
mp 441 14697 2077
= 8 597
imp 14699 89
all 14700
imp 14701 89
imp 14702 14580
imp 326 14703
spec 14704 1 2077
mp 326 14705 2077
= 25 446
imp 14707 89
all 14708
imp 14709 89
imp 14002 108
imp 14710 14711
spec 125 1 2077
spec 124 112 14713
spec 14712 446 14714
mp 445 14715 2077
mp 3718 14716 2077
mp 14140 14706 14717
intro 14718
intro 14719
gen 14720
mp 453 14698 14721
= 3991 127
imp 14723 89
all 14724
imp 14725 89
imp 12416 108
imp 13409 14727
spec 124 590 14713
spec 14728 112 14729
* 636 597
s 14731
= 7 14732
imp 14733 89
all 14734
imp 14735 89
* 1 14732
+ 14737 5
= 765 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14736 14743
imp 14744 89
= 8 765
imp 14746 89
all 14747
imp 14748 89
imp 14745 14749
= 8 798
imp 14751 89
all 14752
imp 14753 89
imp 807 14754
all 14755
= 8 1036
imp 14757 89
all 14758
imp 14759 89
imp 13769 14760
all 14761
all 14762
spec 634 590 2077
spec 14763 446 14764
spec 14756 17 14765
spec 14750 1 14766
mp 13208 14767 2077
mp 14702 14730 14768
mp 14726 14769 2077
mp 445 14722 14770
imp 13292 14612
imp 11854 14772
all 14773
all 14774
imp 14775 89
all 14776
imp 14777 89
spec 14776 1 2077
= 5 446
imp 14780 89
= 740 597
imp 14782 89
all 14783
imp 14784 89
= 590 13882
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 13881 14790
imp 14791 89
= 127 13882
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 13881 14797
imp 14798 89
imp 14792 14799
imp 14785 14800
= 446 13262
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 13260 14806
imp 14807 89
imp 14650 14808
imp 1116 14809
all 14810
spec 14811 5 2077
spec 14801 1 14812
mp 758 14813 2077
* 380 1036
s 14815
= 7 14816
imp 14817 89
all 14818
imp 14819 89
* 1 14816
+ 14821 5
= 1179 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14820 14827
imp 14828 89
imp 14829 14792
imp 14785 14830
imp 13316 14650
imp 1116 14832
all 14833
spec 14834 5 2077
spec 14831 1 14835
mp 758 14836 2077
mp 13269 14837 2077
mp 14318 14814 14838
intro 14839
spec 13412 446 13413
spec 13419 446 13420
mp 852 14842 2077
mp 6240 14841 14843
mp 14781 14844 2077
mp 758 14840 14845
mp 14202 2077 14846
intro 14847
* 6 765
s 14849
= 169 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 17
= 127 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
subst 5961 5 446 2077 6226
* 848 798
s 14865
= 7 14866
imp 14867 89
all 14868
imp 14869 89
* 1 14866
+ 14871 5
= 1036 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14870 14877
imp 14878 89
* 1022 765
s 14880
= 7 14881
imp 14882 89
all 14883
imp 14884 89
* 1 14881
+ 14886 5
= 127 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14885 14892
imp 14893 89
= 637 14866
imp 14895 89
all 14896
imp 14897 89
+ 14871 127
= 1036 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
* 1022 1036
s 14907
= 1046 14908
imp 14909 89
all 14910
imp 14911 89
* 1 14908
+ 14913 446
= 1179 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14912 14919
imp 14920 89
= 7 14908
imp 14922 89
all 14923
imp 14924 89
+ 14913 5
= 1179 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14925 14931
imp 14932 89
imp 14933 10838
imp 14921 14934
* 1222 1179
s 14936
= 169 14937
imp 14938 89
all 14939
imp 14940 89
* 1 14937
+ 14942 17
= 1084 14943
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 14941 14948
imp 14949 89
= 7 14937
imp 14951 89
all 14952
imp 14953 89
+ 14942 5
= 1084 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 14954 14960
imp 14961 89
imp 14962 104
imp 14950 14963
all 14964
* 380 1084
s 14966
= 169 14967
imp 14968 89
all 14969
imp 14970 89
* 1 14967
+ 14972 17
= 1047 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
= 7 14967
imp 14981 89
all 14982
imp 14983 89
+ 14972 5
= 1047 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14984 14990
imp 14991 89
imp 14992 104
imp 14980 14993
all 14994
all 14995
= 1076 540
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 538 15001
imp 15002 89
= 1076 692
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 691 15008
imp 15009 89
imp 15010 104
imp 15003 15011
all 15012
all 15013
all 15014
spec 705 798 2077
spec 15015 765 15016
spec 14996 446 15017
spec 14965 112 15018
spec 14935 1 15019
mp 14906 15020 2077
mp 14879 15021 2077
subst 14894 112 1 15022 2077
intro 15023
* 6 1036
s 15025
= 169 15026
imp 15027 89
all 15028
imp 15029 89
* 1 15026
+ 15031 17
= 1179 15032
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
imp 15030 15037
imp 15038 89
subst 11539 446 5 14864 11600
subst 15039 5 446 15040 2077
mp 14879 15024 15041
subst 14863 446 5 14864 15042
mp 14202 2077 15043
intro 15044
mp 14781 14848 15045
intro 15046
dne 15047
intro 15048
intro 15049
gen 15050
gen 15051
mp 14545 14779 15052
intro 15053
intro 15054
mp 14567 2077 2077
intro 15056
intro 15057
mp 14569 2077 15058
intro 15059
dne 15060
mp 14567 15055 15061
intro 15062
mp 14563 2077 2077
intro 15064
intro 15065
mp 14569 2077 15066
intro 15067
dne 15068
mp 14563 15063 15069
intro 15070
mp 14570 15071 2077
mp 14778 2077 15072
intro 15073
gen 15074
mp 14572 14771 15075
intro 15076
dne 15077
mp 14548 2077 15078
intro 15079
gen 15080
mp 14524 14541 15081
intro 15082
dne 15083
mp 14522 2077 15084
intro 15085
gen 15086
mp 14444 14511 15087
intro 15088
dne 15089
intro 15090
= 25 168
imp 15092 89
all 15093
imp 15094 89
imp 186 108
imp 15095 15096
spec 124 193 14713
spec 15097 17 15098
spec 102 1 2077
mp 102 15099 15100
mp 501 15101 2077
mp 361 15091 15102
intro 15103
intro 15104
gen 15105
mp 14464 14510 15106
mp 14447 14451 15107
intro 15108
intro 15109
intro 15110
gen 15111
gen 15112
gen 15113
gen 15114
mp 739 14434 15115
intro 15116
+ 548 5
= 15118 446
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 691 15123
imp 15124 89
+ 548 17
= 15126 446
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 538 15131
imp 15132 89
= 740 14550
imp 15134 89
all 15135
imp 15136 89
* 14550 1
+ 15138 112
= 15139 590
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15137 15144
imp 15145 89
= 7 14550
imp 15147 89
all 15148
imp 15149 89
+ 15138 5
= 15151 590
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15150 15156
imp 15157 89
imp 15158 6071
imp 15146 15159
* 14585 1
+ 15161 17
= 15162 597
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 14589 15167
imp 15168 89
= 7 14585
imp 15170 89
all 15171
imp 15172 89
+ 15161 5
= 15174 597
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15173 15179
imp 15180 89
imp 15181 104
imp 15169 15182
all 15183
= 662 765
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 661 15189
imp 15190 89
= 386 765
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 384 15196
imp 15197 89
imp 15198 104
imp 15191 15199
all 15200
all 15201
spec 681 127 2077
spec 15202 263 15203
spec 15184 5 15204
spec 15160 1 15205
+ 14555 5
= 590 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15150 15212
imp 15213 89
imp 15214 15158
* 592 1
+ 15216 5
= 15217 597
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 596 15222
imp 15223 89
imp 606 15224
all 15225
= 765 270
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 268 15231
imp 15232 89
= 400 765
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 268 15238
imp 15239 89
imp 15233 15240
all 15241
all 15242
spec 686 127 2077
spec 15243 112 15244
spec 15226 17 15245
spec 15215 5 15246
mp 547 15247 2077
mp 15133 15206 15248
spec 15215 1 15246
mp 699 15250 2077
mp 15125 15249 15251
intro 15252
intro 15253
gen 15254
gen 15255
gen 15256
gen 15257
gen 15258
mp 706 15117 15259
intro 15260
mp 268 2077 2077
intro 15262
intro 15263
mp 276 2077 15264
intro 15265
dne 15266
mp 268 2077 15267
mp 274 2077 2077
intro 15269
intro 15270
mp 276 2077 15271
intro 15272
dne 15273
spec 15128 1 2077
* 506 5
+ 15276 17
= 15277 1
subst 11604 127 270 2077 11743
= 15277 42
= 548 539
spec 66 264 2077
spec 15281 1 15282
refl 400
law 15284
subst 15280 399 269 15283 15285
subst 15278 270 127 15279 15286
mp 401 15275 15287
intro 15288
mp 15130 2077 15289
intro 15290
gen 15291
mp 273 15274 15292
intro 15293
dne 15294
mp 404 15268 15295
intro 15296
intro 15297
gen 15298
gen 15299
gen 15300
gen 15301
mp 687 15261 15302
intro 15303
imp 648 89
all 15305
+ 643 17
= 644 15307
= 11719 3168
imp 15309 10773
spec 11727 17 11728
spec 15310 643 15311
+ 7986 127
= 15313 1
+ 6849 112
+ 7986 112
= 15315 15316
imp 361 6071
imp 121 15318
spec 214 5 2077
spec 15319 1 15320
= 740 638
imp 15322 89
all 15323
imp 15324 89
= 637 848
imp 15326 89
all 15327
imp 15328 89
+ 952 112
= 15330 590
+ 6849 127
= 15332 590
imp 15333 204
imp 15331 15334
imp 15329 15335
= 1046 1022
imp 15337 89
all 15338
imp 15339 89
+ 1120 127
= 15341 597
+ 8519 446
= 15343 597
imp 15344 204
imp 15342 15345
imp 15340 15346
all 15347
= 2735 1222
imp 15349 89
all 15350
imp 15351 89
+ 1705 446
= 15353 765
+ 8231 17
= 15355 765
imp 15356 204
imp 15354 15357
imp 15352 15358
all 15359
all 15360
+ 1223 112
= 15362 798
* 1222 1
+ 15364 17
= 15365 798
imp 15366 204
imp 15363 15367
imp 5857 15368
all 15369
all 15370
all 15371
= 644 1036
= 647 1036
imp 15374 204
imp 15373 15375
imp 642 15376
all 15377
all 15378
all 15379
all 15380
spec 656 446 2077
spec 15381 127 15382
spec 15372 17 15383
spec 15361 112 15384
spec 15348 1 15385
spec 15336 5 15386
mp 15325 15387 2077
mp 648 15388 2077
mp 645 15389 2077
mp 108 15321 15390
= 15313 590
= 15315 590
imp 15393 361
imp 15392 15394
imp 4921 15395
+ 1120 446
= 15397 597
+ 8519 127
= 15399 597
imp 15400 204
imp 15398 15401
imp 5006 15402
all 15403
+ 1705 590
= 15405 765
imp 15406 15357
imp 5754 15407
all 15408
all 15409
spec 15372 112 15383
spec 15410 17 15411
spec 15404 5 15412
spec 15396 1 15413
mp 642 15414 2077
mp 645 15415 2077
mp 648 15416 2077
mp 204 15391 15417
subst 5961 5 1 15418 6226
subst 6229 1 5 15419 6282
refl 15307
law 15421
subst 15317 5 1 15420 15422
= 1 15330
refl 647
law 15425
subst 15424 647 446 2077 15426
subst 11588 647 15307 15423 15427
subst 15314 446 15307 15428 2077
mp 15308 15312 15429
mp 5487 2077 15430
intro 15431
gen 15432
mp 15306 2077 15433
intro 15434
dne 15435
mp 37 2077 15436
intro 15437
gen 15438
mp 665 2077 15439
intro 15440
dne 15441
intro 15442
mp 673 2077 2077
intro 15444
intro 15445
mp 675 2077 15446
intro 15447
dne 15448
mp 673 15443 15449
intro 15450
mp 384 2077 2077
intro 15452
intro 15453
mp 675 2077 15454
intro 15455
dne 15456
mp 384 15451 15457
intro 15458
mp 676 15459 2077
intro 15460
mp 666 2077 2077
intro 15462
intro 15463
mp 668 2077 15464
intro 15465
dne 15466
mp 666 15461 15467
intro 15468
mp 661 2077 2077
intro 15470
intro 15471
mp 668 2077 15472
intro 15473
dne 15474
mp 661 15469 15475
intro 15476
mp 669 15477 2077
intro 15478
intro 15479
gen 15480
gen 15481
gen 15482
gen 15483
mp 682 15304 15484
intro 15485
s 15313
+ 15487 1
= 15488 15313
imp 15489 89
all 15490
imp 15491 89
spec 181 644 2077
+ 15330 1
= 15494 15313
imp 15495 89
all 15496
imp 15497 89
= 15488 15330
imp 15499 89
all 15500
imp 15501 89
+ 7989 446
s 15503
+ 15504 1
+ 7985 127
= 15505 15506
imp 15507 89
all 15508
imp 15509 89
+ 15506 1
= 15511 5
imp 15512 89
all 15513
imp 15514 89
= 15505 5
imp 15516 89
all 15517
imp 15518 89
imp 15515 15519
imp 15510 15520
* 1022 127
+ 15522 590
s 15523
+ 15524 1
= 15525 17
imp 15526 89
all 15527
imp 15528 89
= 15525 5
imp 15530 89
all 15531
imp 15532 89
imp 108 15533
imp 15529 15534
all 15535
s 644
spec 125 15537 2077
spec 15536 647 15538
spec 15521 644 15539
+ 7986 638
+ 15541 1
= 15542 15330
imp 15543 89
all 15544
imp 15545 89
= 15488 15541
imp 15547 89
all 15548
imp 15549 89
+ 7989 848
= 15505 15551
imp 15552 89
all 15553
imp 15554 89
+ 15551 1
= 15556 5
imp 15557 89
all 15558
imp 15559 89
imp 15560 15519
imp 15555 15561
+ 643 636
spec 15536 15563 15538
spec 15562 647 15564
+ 7986 636
+ 15566 1
= 15567 15541
imp 15568 89
all 15569
imp 15570 89
= 15488 15566
imp 15572 89
all 15573
imp 15574 89
+ 7989 638
= 15505 15576
imp 15577 89
all 15578
imp 15579 89
+ 15576 1
= 15581 5
imp 15582 89
all 15583
imp 15584 89
imp 15585 15519
imp 15580 15586
+ 643 380
spec 15536 15588 15538
spec 15587 15563 15589
= 15537 15588
= 15487 1
imp 15592 15519
spec 110 15537 2077
spec 15593 15588 15594
= 1 15566
addS 643 112
law 15597
refl 15588
law 15599
subst 15596 15588 15537 15598 15600
mp 15591 15595 15601
mp 15575 15590 15602
+ 7986 1
= 15604 7986
imp 15605 89
all 15606
imp 15607 89
+ 7989 1
= 15609 7989
imp 15610 89
all 15611
imp 15612 89
+ 7989 5
= 15581 15614
imp 15615 89
all 15616
imp 15617 89
imp 5503 15618
imp 15613 15619
+ 15522 1
= 15621 15522
imp 15622 89
all 15623
imp 15624 89
+ 15522 17
+ 15626 1
+ 15522 5
= 15627 15628
imp 15629 89
all 15630
imp 15631 89
imp 108 15632
imp 15625 15633
all 15634
+ 13584 1
= 15636 112
imp 15637 89
all 15638
imp 15639 89
+ 13584 17
+ 15641 1
= 15642 135
imp 15643 89
all 15644
imp 15645 89
imp 108 15646
imp 15640 15647
all 15648
all 15649
spec 144 643 2077
spec 15650 643 15651
spec 15635 380 15652
spec 15620 636 15653
spec 92 643 2077
mp 15608 15654 15655
mp 642 15656 2077
mp 15571 15603 15657
mp 15550 15565 15658
+ 952 1
= 15660 15330
imp 15661 89
all 15662
imp 15663 89
= 15542 952
imp 15665 89
all 15666
imp 15667 89
= 15556 7985
imp 15669 89
all 15670
imp 15671 89
+ 7985 1
= 15673 5
imp 15674 89
all 15675
imp 15676 89
imp 15677 15560
imp 15672 15678
+ 15522 1022
+ 15680 1
= 15681 17
imp 15682 89
all 15683
imp 15684 89
= 15681 5
imp 15686 89
all 15687
imp 15688 89
imp 108 15689
imp 15685 15690
all 15691
spec 125 15563 2077
spec 15692 646 15693
spec 15679 647 15694
* 638 168
+ 15696 1
= 15697 952
imp 15698 89
all 15699
imp 15700 89
= 15542 15696
imp 15702 89
all 15703
imp 15704 89
* 848 380
= 15556 15706
imp 15707 89
all 15708
imp 15709 89
+ 15706 1
= 15711 5
imp 15712 89
all 15713
imp 15714 89
imp 15715 15560
imp 15710 15716
* 636 6
spec 15692 15718 15693
spec 15717 646 15719
= 15563 15718
= 15541 1
imp 15722 15560
spec 110 15563 2077
spec 15723 15718 15724
= 1 15696
mulS 636 5
law 15727
refl 15718
law 15729
subst 15726 15718 15563 15728 15730
mp 15721 15725 15731
mp 15705 15720 15732
= 15711 1120
imp 15734 89
all 15735
imp 15736 89
imp 6454 15737
imp 12575 15738
= 1023 1022
imp 15740 89
all 15741
imp 15742 89
+ 6852 1
= 15744 1705
imp 15745 89
all 15746
imp 15747 89
imp 108 15748
imp 15743 15749
all 15750
* 1222 17
+ 15752 1
= 15753 148
imp 15754 89
all 15755
imp 15756 89
imp 108 15757
imp 5375 15758
all 15759
all 15760
spec 157 636 2077
spec 15761 636 15762
spec 15751 6 15763
spec 15739 1 15764
mp 12571 15765 12609
mp 186 15766 2077
mp 15701 15733 15767
mp 15668 15695 15768
= 647 647
spec 15662 17 2077
mp 15770 15771 15426
intro 15772
mp 15664 15769 15773
mp 15546 15659 15774
mp 15502 15540 15775
= 647 644
= 15330 1
imp 15778 15515
spec 110 647 2077
spec 15779 644 15780
= 1 15313
refl 644
law 15783
subst 15782 644 446 2077 15784
subst 15778 446 644 15785 2077
mp 15777 15781 15786
mp 15498 15776 15787
mp 15492 15493 15788
intro 15789
imp 204 89
spec 236 1 2077
spec 235 5 15792
mp 15791 15793 2077
mp 186 15790 15794
intro 15795
dne 15796
intro 15797
intro 15798
intro 15799
gen 15800
gen 15801
gen 15802
gen 15803
gen 15804
gen 15805
mp 657 15486 15806
intro 15807
+ 5 269
= 15809 127
spec 14708 269 2077
* 5 506
+ 17 15812
= 15813 1
= 25 42
spec 15 5 2077
spec 15815 269 15816
subst 15814 270 127 15279 15817
mp 15810 15811 15818
intro 15819
mp 14710 2077 15820
intro 15821
gen 15822
mp 273 15274 15823
intro 15824
dne 15825
intro 15826
gen 15827
gen 15828
gen 15829
gen 15830
mp 635 15808 15831
intro 15832
* 6 446
s 15834
* 15835 1
* 14550 17
s 15837
= 15836 15838
imp 15839 89
all 15840
imp 15841 89
imp 6197 15842
all 15843
imp 15844 89
all 15845
imp 204 450
imp 326 15847
all 15848
* 6 590
s 15850
* 15851 1
* 13195 17
s 15853
= 15852 15854
imp 15855 89
all 15856
imp 15857 89
imp 501 15858
all 15859
imp 15860 89
all 15861
imp 15862 89
imp 15849 15863
imp 441 15864
spec 520 17 2077
spec 15865 5 15866
mp 571 15867 2077
mp 578 15868 2077
+ 14555 112
= 5 15870
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15137 15875
imp 15876 89
imp 774 14202
imp 758 15878
all 15879
all 15880
imp 15881 89
imp 15877 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
s 15276
* 505 446
+ 15889 17
* 15888 15890
+ 446 15891
= 15892 540
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 538 15897
imp 15898 89
* 14585 112
s 15900
* 14584 597
+ 15902 127
* 15901 15903
+ 597 15904
= 15905 599
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 596 15910
imp 15911 89
imp 606 15912
imp 589 15913
all 15914
all 15915
imp 15916 89
imp 15899 15917
imp 15918 89
s 399
* 263 127
+ 15921 5
* 15920 15922
+ 127 15923
spec 15885 15924 2077
= 25 505
imp 15926 89
all 15927
imp 15928 89
imp 121 13418
spec 175 5 2077
spec 15930 263 15931
= 128 505
imp 15933 89
all 15934
imp 15935 89
imp 14002 121
imp 3687 15937
= 128 17
imp 15939 89
all 15940
imp 15941 89
imp 108 710
imp 15942 15943
all 15944
spec 125 5 2077
spec 15945 112 15946
spec 15938 263 15947
mp 2032 15948 2077
+ 13094 1
= 15950 505
imp 15951 89
all 15952
imp 15953 89
= 128 13094
imp 15955 89
all 15956
imp 15957 89
* 51 446
= 2601 15959
imp 15960 89
all 15961
imp 15962 89
+ 15959 1
= 15964 5
imp 15965 89
all 15966
imp 15967 89
imp 15968 14002
imp 15963 15969
= 1030 17
imp 15971 89
all 15972
imp 15973 89
imp 108 14009
imp 15974 15975
all 15976
spec 125 112 2077
spec 15977 3374 15978
spec 15970 263 15979
= 112 3374
imp 10838 14002
spec 110 112 2077
spec 15982 3374 15983
= 1 13094
spec 56 112 2077
refl 3374
law 15987
subst 15985 3374 112 15986 15988
mp 15981 15984 15989
mp 15958 15980 15990
= 15964 643
imp 15992 89
all 15993
imp 15994 89
imp 14002 15995
imp 12177 15996
= 313 638
imp 15998 89
all 15999
imp 16000 89
+ 2071 1
= 16002 952
imp 16003 89
all 16004
imp 16005 89
imp 108 16006
imp 16001 16007
all 16008
= 16002 148
imp 16010 89
all 16011
imp 16012 89
imp 108 16013
imp 571 16014
all 16015
all 16016
spec 157 51 2077
spec 16017 168 16018
spec 16009 112 16019
spec 15997 112 16020
mp 12173 16021 12186
spec 92 112 2077
mp 6026 16022 16023
mp 15954 15991 16024
mp 15936 15949 16025
mp 15929 15932 16026
mp 538 2077 16027
* 1 15922
+ 16029 127
* 16030 264
+ 16031 5
= 15924 16032
spec 15894 16030 2077
s 548
* 16035 15890
+ 446 16036
* 1 15890
+ 16038 446
* 16039 506
+ 16040 17
= 16037 16041
s 15138
* 14549 590
+ 16044 5
* 16043 16045
+ 590 16046
* 1 16045
+ 16048 590
* 16049 14550
+ 16050 5
= 16047 16051
all 16052
s 15161
* 14584 17
+ 16055 5
* 16054 16056
+ 17 16057
* 1 16056
+ 16059 17
* 16060 14585
+ 16061 5
= 16058 16062
all 16063
all 16064
spec 533 263 2077
spec 16065 127 16066
spec 16053 5 16067
spec 16042 1 16068
mp 16033 16034 16069
intro 16070
mp 15896 16028 16071
intro 16072
mp 15899 2077 16073
= 15216 15904
imp 16075 89
all 16076
imp 16077 89
* 13744 1
= 16079 5
imp 16080 89
all 16081
imp 16082 89
+ 765 5
= 16084 13781
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 13780 16089
imp 16090 89
imp 16083 16091
imp 13788 16092
+ 16044 112
* 15838 16094
= 169 13790
imp 16096 89
all 16097
imp 16098 89
+ 13795 17
= 798 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16099 16105
imp 16106 89
* 13790 1
= 16108 5
imp 16109 89
all 16110
imp 16111 89
+ 798 5
= 16113 16100
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16099 16118
imp 16119 89
imp 16112 16120
imp 16107 16121
all 16122
= 169 14326
imp 16124 89
all 16125
imp 16126 89
+ 14331 17
= 1036 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
* 14326 1
= 16136 5
imp 16137 89
all 16138
imp 16139 89
+ 1036 5
= 16141 16128
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16127 16146
imp 16147 89
imp 16140 16148
imp 16135 16149
all 16150
all 16151
= 1179 540
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 538 16157
imp 16158 89
+ 1179 5
= 16160 540
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 538 16165
imp 16166 89
imp 552 16167
imp 16159 16168
all 16169
all 16170
all 16171
spec 566 590 2077
spec 16172 446 16173
spec 16152 5 16174
spec 16123 1 16175
spec 16093 16095 16176
mp 606 16177 2077
= 15216 15901
imp 16179 89
all 16180
imp 16181 89
* 848 597
s 16183
* 16184 127
s 16185
= 16079 16186
imp 16187 89
all 16188
imp 16189 89
* 16186 5
= 16079 16191
imp 16192 89
all 16193
imp 16194 89
imp 16190 16195
= 16108 17
imp 16197 89
all 16198
imp 16199 89
= 16108 69
imp 16201 89
all 16202
imp 16203 89
imp 16200 16204
all 16205
spec 346 15835 2077
spec 16206 15838 16207
spec 16196 16094 16208
= 7 590
imp 16210 89
all 16211
imp 16212 89
* 6 597
s 16214
* 16215 1
= 16216 16186
imp 16217 89
all 16218
imp 16219 89
imp 16213 16220
spec 16221 5 2077
mp 589 16222 2077
mp 16182 16209 16223
mp 16078 16178 16224
intro 16225
intro 16226
gen 16227
gen 16228
mp 15916 16074 16229
intro 16230
mp 15919 15925 16231
intro 16232
mp 15887 2077 16233
intro 16234
gen 16235
mp 15846 15869 16236
intro 16237
dne 16238
intro 16239
intro 16240
intro 16241
gen 16242
gen 16243
gen 16244
gen 16245
mp 630 15833 16246
intro 16247
mp 538 2077 2077
intro 16249
intro 16250
mp 546 2077 16251
intro 16252
dne 16253
mp 538 2077 16254
mp 544 2077 2077
intro 16256
intro 16257
mp 546 2077 16258
intro 16259
dne 16260
+ 590 17
= 16262 15870
imp 16263 89
all 16264
imp 16265 89
= 15138 17
imp 16267 89
all 16268
+ 14590 127
= 1457 16270
imp 16271 89
all 16272
imp 16273 89
* 8 14550
+ 16275 112
= 16262 16276
spec 16272 8 2077
* 18 14585
+ 16279 127
= 3168 16280
* 5 14550
+ 16282 112
subst 11426 590 16283 2077 11535
* 17 14585
+ 16285 127
+ 16286 1
= 16287 16280
* 14585 5
= 1 16289
refl 15138
law 16291
subst 16290 15138 17 2077 16292
subst 5514 17 15138 16293 5516
+ 16286 16289
= 16295 1
* 1 8784
+ 9303 112
+ 8785 16298
+ 5 16299
+ 9336 16300
+ 16297 16301
+ 1 16302
= 1 16280
= 16280 1
+ 8785 9303
+ 5 16306
+ 9336 16307
+ 16297 16308
+ 1 16309
+ 16310 112
+ 8806 8001
+ 17 16312
+ 9338 16313
+ 10049 16314
+ 5 16315
+ 16316 127
= 16317 1
+ 16309 112
+ 1 16319
+ 16315 127
+ 5 16321
= 16322 8
= 16321 1
+ 16308 112
+ 16297 16325
+ 16314 127
+ 10049 16327
+ 10049 1
= 16328 16329
= 16327 1
+ 16307 112
+ 9336 16332
+ 16313 127
+ 9338 16334
+ 9338 1
= 16335 16336
= 16334 1
+ 16306 112
+ 5 16339
+ 16312 127
+ 17 16341
= 16342 25
+ 16312 1
+ 8001 1
+ 8806 16345
= 16344 16346
+ 8943 5
+ 16348 1
+ 8943 8
= 16349 16350
all 16351
spec 23 8785 2077
spec 16352 9303 16353
spec 16347 112 16354
refl 16340
law 16356
subst 16343 16339 16299 16355 16357
+ 16313 1
+ 17 16344
= 16359 16360
+ 112 8
= 159 16362
all 16363
spec 23 5 2077
spec 16364 16306 16365
spec 16361 112 16366
subst 16338 16340 16300 16358 16367
refl 16333
law 16369
subst 16337 16332 16300 16368 16370
+ 16314 1
+ 9338 16359
= 16372 16373
+ 9476 5
+ 16375 1
+ 9476 8
= 16376 16377
all 16378
spec 23 9336 2077
spec 16379 16307 16380
spec 16374 112 16381
subst 16331 16333 16301 16371 16382
refl 16326
law 16384
subst 16330 16325 16301 16383 16385
+ 16315 1
+ 10049 16372
= 16387 16388
+ 10056 5
+ 16390 1
+ 10056 8
= 16391 16392
all 16393
spec 23 16297 2077
spec 16394 16308 16395
spec 16389 112 16396
subst 16324 16326 16302 16386 16397
refl 16320
law 16399
subst 16323 16319 16302 16398 16400
+ 16316 1
+ 5 16387
= 16402 16403
spec 23 1 2077
spec 22 16309 16405
spec 16404 112 16406
subst 16318 16320 16303 16401 16407
= 16280 11719
= 16279 1
+ 8784 446
+ 51 16411
* 13 16412
+ 5 17
+ 8776 590
+ 51 16415
* 16414 16416
= 16417 1
+ 16297 9336
+ 1 16419
+ 16420 16307
+ 10049 9338
+ 5 16422
+ 16423 16313
= 16424 1
+ 16419 16307
+ 1 16426
+ 16422 16313
+ 5 16428
= 16429 8
+ 16422 1
+ 10049 16336
= 16431 16432
spec 16394 9336 16395
spec 16433 16307 16434
refl 16427
law 16436
subst 16430 16426 16309 16435 16437
+ 16423 1
+ 5 16431
= 16439 16440
spec 22 16419 16405
spec 16441 16307 16442
subst 16425 16427 16310 16438 16443
* 1 16412
* 5 16412
+ 16445 16446
* 5 16416
* 17 16416
+ 16448 16449
= 16450 1
+ 16420 16446
+ 16423 16449
= 16453 16439
= 16449 1
* 5 16411
+ 6737 16456
* 17 51
* 17 16415
+ 16458 16459
= 16460 1
+ 5 16456
+ 17 16459
= 16463 25
+ 8776 1
* 17 16465
+ 8806 70
= 16466 16467
spec 9997 8784 9998
spec 16468 446 16469
refl 16462
law 16471
subst 16464 16456 16306 16470 16472
+ 1 16459
= 16460 16474
spec 53 5 2077
refl 16457
law 16477
subst 16475 6737 5 16476 16478
subst 16461 16462 16307 16473 16479
* 17 313
+ 16458 70
= 16481 16482
spec 9997 51 9998
spec 16483 16411 16484
subst 16455 16457 16307 16480 16485
refl 16452
law 16487
subst 16454 16446 16307 16486 16488
+ 1 16449
= 16450 16490
= 16448 1
* 1 16411
+ 52 16493
* 5 16415
+ 6737 16495
= 16496 1
+ 1 16493
+ 5 16495
= 16499 8
* 5 16465
+ 10049 59
= 16501 16502
spec 74 1 2077
spec 73 8784 16504
spec 16503 446 16505
refl 16498
law 16507
subst 16500 16493 16419 16506 16508
+ 1 16495
= 16496 16510
refl 16494
law 16512
subst 16511 52 1 6740 16513
subst 16497 16498 16420 16509 16514
* 5 313
+ 6737 59
= 16516 16517
spec 73 51 16504
spec 16518 16411 16519
subst 16492 16494 16420 16515 16520
refl 16447
law 16522
subst 16491 16445 16420 16521 16523
subst 16451 16452 16421 16489 16524
* 16414 1
+ 59 70
= 16526 16527
spec 80 1 2077
spec 79 5 16529
spec 16528 16412 16530
subst 16418 16447 16421 16525 16531
subst 16418 16421 16310 16444 16532
* 13 14550
* 16414 14585
= 16535 16526
= 14585 1
+ 16411 51
+ 16415 51
= 16539 1
+ 8784 7810
+ 8776 313
+ 51 16465
= 16542 16543
+ 8808 8
+ 8808 1
+ 5 16546
= 16545 16547
all 16548
spec 34 8784 2077
spec 16549 51 16550
spec 16544 446 16551
+ 8784 7839
+ 8776 7713
= 16554 16465
refl 16553
law 16556
subst 16555 7839 7810 7840 16557
+ 16415 1
+ 8776 1030
= 16559 16560
+ 8808 5
+ 16562 1
= 16563 16545
all 16564
spec 23 8784 2077
spec 16565 446 16566
spec 16561 51 16567
subst 16540 16553 16541 16558 16568
subst 16540 16541 16412 16552 16569
s 16411
= 1 16539
+ 16411 0
s 16573
+ 16415 0
s 16575
= 16576 193
add0 16411
law 16578
refl 16574
law 16580
subst 16577 16573 16411 16579 16581
addS 16411 0
law 16583
subst 16540 16574 16571 16582 16584
refl 16538
law 16586
subst 16572 16538 16571 16585 16587
= 14585 193
= 14584 1
+ 51 127
* 16591 446
* 7810 590
= 16593 1
+ 446 8784
spec 4539 8784 4540
+ 15959 8784
* 51 590
+ 16598 8776
+ 1 8776
= 16599 16600
spec 56 446 2077
refl 16597
law 16603
subst 16601 15959 446 16602 16604
= 10004 10006
spec 2095 127 2096
spec 16606 446 16607
subst 16594 16597 16595 16605 16608
subst 16594 16595 16411 16596 16609
= 14584 8054
= 638 1
spec 10457 51 10458
= 1 7839
= 7839 1
s 6598
= 7844 193
add0 127
law 16618
refl 16616
law 16620
subst 16617 6598 127 16619 16621
addS 127 0
law 16623
subst 16615 16616 636 16622 16624
refl 3194
law 16626
subst 16614 3194 636 16625 16627
subst 16612 3194 16591 16613 16628
refl 14549
law 16630
subst 16611 636 16591 16629 16631
subst 16590 16592 16411 16610 16632
refl 14550
law 16634
subst 16589 14549 16411 16633 16635
subst 16537 16571 16538 16588 16636
subst 16537 16538 16412 16570 16637
refl 16534
law 16639
subst 16536 14550 16412 16638 16640
= 16279 14590
spec 15815 1 15816
refl 16275
law 16644
subst 16642 8 13 16643 16645
subst 16410 16534 16413 16641 16646
subst 16410 16413 16310 16533 16647
refl 16276
law 16649
subst 16409 16275 16310 16648 16650
subst 16305 16311 16303 16408 16651
subst 16304 16276 16303 16652 16650
+ 16300 16420
+ 8001 127
+ 8806 16655
+ 17 16656
+ 16657 16423
= 16658 1
+ 9336 16299
+ 16297 16660
+ 1 16661
+ 5 16662
+ 9338 16656
+ 10049 16664
+ 5 16665
+ 17 16666
= 16667 1
+ 5 16661
+ 1 16669
+ 17 16665
+ 5 16671
= 16672 8
= 16671 1
+ 5 16660
+ 16297 16675
+ 17 16664
+ 10049 16677
= 16678 16329
+ 17 16336
+ 9338 25
= 16680 16681
+ 5 113
= 16362 16683
all 16684
spec 34 5 2077
spec 16685 9336 16686
spec 16682 16299 16687
refl 16676
law 16689
subst 16679 16675 16301 16688 16690
+ 17 16329
+ 10049 25
= 16692 16693
spec 16685 16297 16686
spec 16694 16660 16695
subst 16674 16676 16302 16691 16696
refl 16670
law 16698
subst 16673 16669 16302 16697 16699
spec 16685 1 16686
spec 32 16661 16701
subst 16668 16670 16303 16700 16702
+ 16299 16420
+ 5 16704
+ 16656 16423
+ 17 16706
= 16707 25
= 16706 1
+ 9336 16298
+ 16297 16710
+ 1 16711
+ 8785 16712
+ 9338 16655
+ 10049 16714
+ 5 16715
+ 8806 16716
= 16717 1
+ 8785 16711
+ 1 16719
+ 8806 16715
+ 5 16721
= 16722 8
= 16721 1
+ 8785 16710
+ 16297 16725
+ 8806 16714
+ 10049 16727
= 16728 16329
+ 8806 16336
+ 8806 1
+ 9338 16731
= 16730 16732
+ 8943 1
+ 5 16734
= 16350 16735
all 16736
spec 34 8785 2077
spec 16737 9336 16738
spec 16733 16298 16739
refl 16726
law 16741
subst 16729 16725 16660 16740 16742
+ 8806 16329
+ 10049 16731
= 16744 16745
spec 16737 16297 16738
spec 16746 16710 16747
subst 16724 16726 16661 16743 16748
refl 16720
law 16750
subst 16723 16719 16661 16749 16751
+ 8806 8
+ 5 16731
= 16753 16754
spec 16737 1 16738
spec 16755 16711 16756
subst 16718 16720 16662 16752 16757
+ 16298 16420
+ 8785 16759
+ 16655 16423
+ 8806 16761
= 16762 16731
= 16761 1
+ 9336 112
+ 16297 16765
+ 1 16766
+ 9303 16767
+ 9338 127
+ 10049 16769
+ 5 16770
+ 8001 16771
= 16772 1
+ 9303 16766
+ 1 16774
+ 8001 16770
+ 5 16776
= 16777 8
= 16776 1
+ 9303 16765
+ 16297 16780
+ 8001 16769
+ 10049 16782
= 16783 16329
+ 8001 16336
+ 9338 16345
= 16785 16786
+ 8112 8
+ 5 8128
= 16788 16789
all 16790
spec 34 9303 2077
spec 16791 9336 16792
spec 16787 112 16793
refl 16781
law 16795
subst 16784 16780 16710 16794 16796
+ 8001 16329
+ 10049 16345
= 16798 16799
spec 16791 16297 16792
spec 16800 16765 16801
subst 16779 16781 16711 16797 16802
refl 16775
law 16804
subst 16778 16774 16711 16803 16805
+ 8001 8
+ 5 16345
= 16807 16808
spec 16791 1 16792
spec 16809 16766 16810
subst 16773 16775 16712 16806 16811
+ 112 16420
+ 9303 16813
+ 127 16423
+ 8001 16815
= 16816 16345
= 16815 1
+ 112 16419
+ 1 16819
+ 127 16422
+ 5 16821
= 16822 8
= 16821 1
+ 112 9336
+ 16297 16825
+ 127 9338
+ 10049 16827
= 16828 16329
= 128 11719
spec 15 112 2077
spec 16830 9336 16831
refl 16826
law 16833
subst 16829 16825 16765 16832 16834
+ 127 16329
+ 10049 128
= 16836 16837
+ 446 8
+ 5 2601
= 16839 16840
all 16841
spec 34 112 2077
spec 16842 16297 16843
spec 16838 9336 16844
subst 16824 16826 16766 16835 16845
refl 16820
law 16847
subst 16823 16819 16766 16846 16848
spec 16842 1 16843
spec 3295 16419 16850
subst 16818 16820 16767 16849 16851
refl 16814
law 16853
subst 16817 16813 16767 16852 16854
+ 16655 1
+ 8001 128
= 16856 16857
+ 8112 5
+ 16859 1
= 16860 16788
all 16861
spec 23 9303 2077
spec 16862 112 16863
spec 16858 16420 16864
subst 16764 16814 16768 16855 16865
subst 16764 16768 16712 16812 16866
refl 16760
law 16868
subst 16763 16759 16712 16867 16869
+ 16656 1
+ 8806 16856
= 16871 16872
spec 16352 16298 16353
spec 16873 16420 16874
subst 16709 16760 16713 16870 16875
subst 16709 16713 16662 16758 16876
refl 16705
law 16878
subst 16708 16704 16662 16877 16879
+ 16657 1
+ 17 16871
= 16881 16882
spec 16364 16299 16365
spec 16883 16420 16884
subst 16659 16705 16663 16880 16885
subst 16659 16663 16303 16703 16886
+ 16300 15138
+ 16657 16289
= 16889 16881
= 16289 1
* 16412 1
* 16416 5
= 16893 1
* 16411 1
+ 55 16895
* 16415 5
+ 244 16897
= 16898 1
+ 1 16895
+ 5 16897
= 16901 8
= 16897 1
* 8784 1
+ 16904 9344
* 8776 5
+ 16906 9346
= 16907 1
+ 16297 9344
+ 10049 9346
= 16910 16329
refl 16909
law 16912
subst 16911 9344 9336 9350 16913
= 16907 10013
= 16906 1
* 127 9336
* 446 9338
= 16918 1
* 4872 446
* 9303 1
* 5 9344
= 16921 16922
spec 85 127 4869
spec 16923 446 16924
* 9286 446
* 9267 590
= 16927 8054
= 9344 9336
spec 66 127 2077
spec 16929 1 16930
refl 16926
law 16932
subst 16928 9286 4872 16931 16933
= 1 16927
spec 9715 1 9716
spec 9270 446 16936
subst 16935 16926 16917 16937 16933
subst 16919 16926 16920 16934 16938
subst 16919 16920 16297 16925 16939
* 127 9344
* 446 9346
= 16942 9344
refl 16941
law 16944
subst 16943 9344 9336 9350 16945
spec 10222 1 10223
subst 16916 16941 16917 16946 16947
subst 16916 16917 16297 16940 16948
refl 16905
law 16950
subst 16915 16904 16297 16949 16951
subst 16908 16909 16419 16914 16952
* 16415 1
+ 10220 8053
= 16954 16955
* 16562 1
+ 10246 59
= 16957 16958
all 16959
spec 80 8784 2077
spec 16960 446 16961
spec 16956 1 16962
subst 16903 16905 16419 16953 16963
refl 16900
law 16965
subst 16902 16895 16419 16964 16966
+ 1 16897
= 16898 16968
refl 16896
law 16970
subst 16969 55 1 10015 16971
subst 16899 16900 16420 16967 16972
* 16416 1
+ 55 16954
= 16974 16975
spec 2095 16411 2096
spec 16976 1 16977
subst 16894 16896 16420 16973 16978
= 16289 64
subst 16980 14550 16412 16638 16292
subst 16891 16892 16420 16979 16981
refl 16888
law 16983
subst 16890 15138 16420 16982 16984
+ 1 16289
= 16295 16986
= 16286 1
= 16286 11719
= 16285 1
= 16285 70
refl 16282
law 16992
subst 16991 14550 16412 16638 16993
subst 16990 16446 16307 16486 16994
refl 16283
law 16996
subst 16989 16282 16307 16995 16997
subst 16988 16332 16300 16368 16998
+ 16283 15138
refl 17000
law 17001
subst 16987 16283 16300 16999 17002
subst 16296 16888 16654 16985 17003
subst 16296 16654 16303 16887 17004
subst 16296 16303 16276 16653 17005
subst 16288 15138 17 16294 17006
subst 16281 16283 590 16284 17007
mp 16277 16278 17008
intro 17009
mp 16274 2077 17010
intro 17011
gen 17012
mp 16269 2077 17013
intro 17014
dne 17015
mp 16266 2077 17016
intro 17017
gen 17018
mp 543 16261 17019
intro 17020
dne 17021
mp 557 16255 17022
intro 17023
intro 17024
intro 17025
gen 17026
gen 17027
gen 17028
gen 17029
gen 17030
mp 567 16248 17031
intro 17032
+ 11419 17
* 741 17034
+ 112 17035
= 17036 1
* 1 9531
* 112 112
* 17 17039
* 1 17040
+ 17 9531
+ 5 17042
+ 17041 17043
+ 17038 17044
+ 4862 17045
+ 64 17046
* 5 17034
+ 17048 112
* 17049 636
+ 17050 17
= 1 17051
= 17051 1
+ 17041 17042
+ 17038 17054
+ 4862 17055
+ 64 17056
+ 17057 5
* 112 127
* 5 17059
* 127 127
* 112 17061
* 5 17062
+ 112 17059
+ 17063 17064
+ 17060 17065
+ 8819 17066
+ 4550 17067
+ 17068 17
= 17069 1
+ 17056 5
+ 64 17071
+ 17067 17
+ 4550 17073
= 17074 9555
= 17073 1
+ 17055 5
+ 4862 17077
+ 17066 17
+ 8819 17079
= 17080 8848
= 17079 1
+ 17054 5
+ 17038 17083
+ 17065 17
+ 17060 17085
+ 17060 1
= 17086 17087
= 17085 1
+ 17042 5
+ 17041 17090
+ 17064 17
+ 17063 17092
+ 17063 1
= 17093 17094
= 17092 1
+ 5 9531
+ 17 17097
+ 112 25
+ 17 113
= 17099 17100
spec 3296 5 3297
spec 17101 9531 17102
+ 17 9532
+ 17059 17
+ 112 17105
= 17106 113
+ 17059 1
+ 1 17059
= 17108 17109
spec 15 9531 2077
spec 17110 5 17111
refl 17104
law 17113
subst 17107 9532 17097 17112 17114
+ 17064 1
+ 112 17108
= 17116 17117
spec 3312 9531 3313
spec 17118 5 17119
subst 17096 17104 17098 17115 17120
subst 17096 17098 17043 17103 17121
refl 17091
law 17123
subst 17095 17090 17043 17122 17124
+ 17065 1
+ 17063 17116
= 17126 17127
* 446 446
* 127 17129
* 17 17130
+ 17131 5
+ 17132 1
+ 17131 8
= 17133 17134
all 17135
spec 23 17041 2077
spec 17136 17042 17137
spec 17128 5 17138
subst 17089 17091 17044 17125 17139
refl 17084
law 17141
subst 17088 17083 17044 17140 17142
+ 17066 1
+ 17060 17126
= 17144 17145
* 17 8784
+ 17147 5
+ 17148 1
+ 17147 8
= 17149 17150
all 17151
spec 23 17038 2077
spec 17152 17054 17153
spec 17146 5 17154
subst 17082 17084 17045 17143 17155
refl 17078
law 17157
subst 17081 17077 17045 17156 17158
+ 17067 1
+ 8819 17144
= 17160 17161
spec 9224 17055 9225
spec 17162 5 17163
subst 17076 17078 17046 17159 17164
refl 17072
law 17166
subst 17075 17071 17046 17165 17167
+ 17068 1
+ 4550 17160
= 17169 17170
spec 10477 17056 10478
spec 17171 5 17172
subst 17070 17072 17047 17168 17173
= 17051 42
= 17050 1
+ 17038 17
+ 64 17177
* 17178 3409
+ 17060 112
+ 4550 17180
* 17181 16591
= 17182 1
+ 64 4862
+ 17184 17055
+ 4550 8819
+ 17186 1
+ 4550 8848
= 17187 17188
spec 10477 4862 10478
spec 17189 17055 17190
* 64 3409
* 17177 3409
+ 17192 17193
* 4550 16591
* 17180 16591
+ 17195 17196
= 17197 1
+ 17184 17193
+ 17186 17196
= 17200 17187
= 17196 1
+ 17038 17041
+ 17203 17042
+ 17060 17063
+ 17205 1
+ 17060 17094
= 17206 17207
spec 17152 17041 17153
spec 17208 17042 17209
* 17038 3409
* 17 3409
+ 17211 17212
* 17060 16591
* 112 16591
+ 17214 17215
= 17216 1
+ 17203 17212
+ 17205 17215
= 17219 17206
= 17215 1
+ 16458 9531
* 112 51
+ 17223 17059
= 17224 17109
spec 53 17 2077
refl 17222
law 17227
subst 17225 16458 17 17226 17228
* 112 313
+ 17223 335
= 17230 17231
* 127 8
* 127 5
+ 17234 9286
= 17233 17235
all 17236
spec 74 17 2077
spec 17237 51 17238
spec 17232 112 17239
subst 17221 17222 17042 17229 17240
refl 17218
law 17242
subst 17220 17212 17042 17241 17243
+ 1 17215
= 17216 17245
= 17214 1
* 17038 51
* 17038 112
+ 17248 17249
* 17060 51
* 17060 127
+ 17251 17252
= 17253 1
+ 17038 17249
+ 17060 17252
= 17256 17087
= 17252 1
* 9531 112
* 1 17259
* 17059 127
* 5 17261
= 17262 59
* 17059 1
* 112 9286
= 17264 17265
* 17234 1
* 127 59
= 17267 17268
all 17269
spec 86 17 2077
spec 17270 112 17271
spec 17266 112 17272
refl 17260
law 17274
subst 17263 17259 17040 17273 17275
* 17060 1
* 5 17264
= 17277 17278
spec 85 9531 4869
spec 17279 112 17280
subst 17258 17260 17041 17276 17281
refl 17255
law 17283
subst 17257 17249 17041 17282 17284
+ 1 17252
= 17253 17286
spec 53 17038 2077
refl 17250
law 17289
subst 17287 17248 17038 17288 17290
subst 17254 17255 17203 17285 17291
* 17060 313
+ 17251 17277
= 17293 17294
* 17147 8
* 17147 5
* 17147 1
+ 17297 17298
= 17296 17299
all 17300
spec 74 17038 2077
spec 17301 51 17302
spec 17295 112 17303
subst 17247 17250 17203 17292 17304
refl 17213
law 17306
subst 17246 17211 17203 17305 17307
subst 17217 17218 17204 17244 17308
* 17180 1
+ 17277 335
= 17310 17311
* 17148 1
+ 17298 59
= 17313 17314
all 17315
spec 80 17038 2077
spec 17316 17 17317
spec 17312 3409 17318
subst 17202 17213 17204 17309 17319
subst 17202 17204 17055 17210 17320
refl 17199
law 17322
subst 17201 17193 17055 17321 17323
+ 1 17196
= 17197 17325
= 17195 1
* 64 51
+ 17328 3806
* 4550 51
+ 17330 4551
= 17331 1
+ 64 3806
+ 4550 4551
= 17334 9555
refl 17333
law 17336
subst 17335 3806 4862 4871 17337
+ 1 4551
= 17331 17339
spec 53 64 2077
refl 17329
law 17342
subst 17340 17328 64 17341 17343
subst 17332 17333 17184 17338 17344
* 4550 313
+ 17330 4866
= 17346 17347
spec 10437 51 10438
spec 17348 112 17349
subst 17327 17329 17184 17345 17350
refl 17194
law 17352
subst 17326 17192 17184 17351 17353
subst 17198 17199 17185 17324 17354
* 17181 1
+ 4866 17310
= 17356 17357
spec 9537 17177 9538
spec 17358 3409 17359
subst 17183 17194 17185 17355 17360
subst 17183 17185 17057 17191 17361
* 17178 380
* 17181 636
= 17364 17356
= 636 1
spec 16830 51 16831
= 1 3194
= 3194 1
= 16616 193
add0 112
law 17371
refl 3176
law 17373
subst 17370 3175 112 17372 17374
addS 112 0
law 17376
subst 17369 3176 380 17375 17377
refl 3163
law 17379
subst 17368 3163 380 17378 17380
subst 17366 3163 3409 17367 17381
refl 17363
law 17383
subst 17365 380 3409 17382 17384
* 1 636
= 17050 17386
= 17049 1
+ 64 17038
+ 17389 17
+ 4550 17060
+ 17391 1
+ 4550 17087
= 17392 17393
spec 10477 17038 10478
spec 17394 17 17395
= 17049 3168
= 17048 1
* 1 17097
* 5 25
+ 4550 59
= 17400 17401
spec 73 5 16504
spec 17402 9531 17403
= 17048 59
= 17034 1
= 17034 42
= 9286 4872
spec 66 112 2077
spec 17408 17 17409
refl 523
law 17411
subst 17407 430 9531 17410 17412
subst 17406 9532 17097 17112 17413
refl 526
law 17415
subst 17405 523 17097 17414 17416
subst 17398 17399 17389 17404 17417
refl 527
law 17419
subst 17397 526 17389 17418 17420
subst 17388 17390 17178 17396 17421
refl 528
law 17423
subst 17387 527 17178 17422 17424
subst 17176 17363 17179 17385 17425
subst 17176 17179 17057 17362 17426
refl 529
law 17428
subst 17175 528 17057 17427 17429
subst 17053 17058 17047 17174 17430
subst 17052 529 17047 17431 17429
+ 17041 17097
+ 17038 17433
+ 4862 17434
+ 64 17435
+ 17 17436
+ 17 17059
+ 17063 17438
+ 17060 17439
+ 8819 17440
+ 4550 17441
+ 112 17442
= 17443 1
+ 17 17435
+ 64 17445
+ 112 17441
+ 4550 17447
= 17448 9555
= 17447 1
+ 17 17434
+ 4862 17451
+ 112 17440
+ 8819 17453
= 17454 8848
= 17453 1
+ 17 17433
+ 17038 17457
+ 112 17439
+ 17060 17459
= 17460 17087
= 17459 1
+ 17041 17098
+ 112 17438
+ 17063 17464
= 17465 17094
refl 17463
law 17467
subst 17466 17098 17043 17103 17468
+ 112 17094
+ 17063 113
= 17470 17471
spec 3296 17041 3297
spec 17472 17097 17473
subst 17462 17463 17044 17469 17474
refl 17458
law 17476
subst 17461 17457 17044 17475 17477
+ 112 17087
+ 17060 113
= 17479 17480
spec 3296 17038 3297
spec 17481 17433 17482
subst 17456 17458 17045 17478 17483
refl 17452
law 17485
subst 17455 17451 17045 17484 17486
+ 112 8848
+ 8819 113
= 17488 17489
spec 3296 4862 3297
spec 17490 17434 17491
subst 17450 17452 17046 17487 17492
refl 17446
law 17494
subst 17449 17445 17046 17493 17495
+ 112 9555
+ 4550 113
= 17497 17498
spec 3296 64 3297
spec 17499 17435 17500
subst 17444 17446 17047 17496 17501
= 17036 113
= 17035 1
+ 1 3391
+ 51 17505
* 17506 17097
+ 5 8782
+ 51 17508
* 17509 17438
= 17510 1
+ 4862 17203
+ 64 17512
+ 17097 17513
+ 8819 17205
+ 4550 17515
+ 17438 17516
= 17517 1
+ 17041 9531
+ 17038 17519
+ 4862 17520
+ 64 17521
+ 5 17522
+ 17063 17059
+ 17060 17524
+ 8819 17525
+ 4550 17526
+ 17 17527
= 17528 1
+ 5 17521
+ 64 17530
+ 17 17526
+ 4550 17532
= 17533 9555
= 17532 1
+ 5 17520
+ 4862 17536
+ 17 17525
+ 8819 17538
= 17539 8848
= 17538 1
+ 5 17519
+ 17038 17542
+ 17 17524
+ 17060 17544
= 17545 17087
+ 17 17094
+ 17063 25
= 17547 17548
spec 16685 17041 16686
spec 17549 9531 17550
refl 17543
law 17552
subst 17546 17542 17433 17551 17553
+ 17 17087
+ 17060 25
= 17555 17556
spec 16685 17038 16686
spec 17557 17519 17558
subst 17541 17543 17434 17554 17559
refl 17537
law 17561
subst 17540 17536 17434 17560 17562
+ 17 8848
+ 8819 25
= 17564 17565
spec 16685 4862 16686
spec 17566 17520 17567
subst 17535 17537 17435 17563 17568
refl 17531
law 17570
subst 17534 17530 17435 17569 17571
+ 17 9555
+ 4550 25
= 17573 17574
spec 16685 64 16686
spec 17575 17521 17576
subst 17529 17531 17436 17572 17577
+ 9531 17513
+ 5 17579
+ 17059 17516
+ 17 17581
= 17582 25
= 17581 1
+ 9531 17512
+ 64 17585
+ 17059 17515
+ 4550 17587
= 17588 9555
= 17587 1
+ 9531 17203
+ 4862 17591
+ 17059 17205
+ 8819 17593
= 17594 8848
= 17593 1
+ 9531 17041
+ 17038 17597
+ 17059 17063
+ 17060 17599
= 17600 17087
spec 17110 17041 17111
refl 17598
law 17603
subst 17601 17597 17519 17602 17604
+ 17059 17087
+ 17060 17108
= 17606 17607
+ 8784 8
+ 8784 1
+ 5 17610
= 17609 17611
all 17612
spec 34 9531 2077
spec 17613 17038 17614
spec 17608 17041 17615
subst 17596 17598 17520 17605 17616
refl 17592
law 17618
subst 17595 17591 17520 17617 17619
+ 17059 8848
+ 8819 17108
= 17621 17622
spec 17613 4862 17614
spec 17623 17203 17624
subst 17590 17592 17521 17620 17625
refl 17586
law 17627
subst 17589 17585 17521 17626 17628
+ 17059 9555
+ 4550 17108
= 17630 17631
spec 17613 64 17614
spec 17632 17512 17633
subst 17584 17586 17522 17629 17634
refl 17580
law 17636
subst 17583 17579 17522 17635 17637
+ 17438 1
+ 17 17108
= 17639 17640
spec 16364 9531 16365
spec 17641 17513 17642
subst 17518 17580 17523 17638 17643
subst 17518 17523 17436 17578 17644
* 51 17097
* 17505 17097
+ 17646 17647
* 51 17438
* 17508 17438
+ 17649 17650
= 17651 1
+ 17097 17647
+ 17438 17650
= 17654 17639
= 17650 1
+ 4862 17041
+ 17389 17657
+ 8819 17063
+ 17391 17659
= 17660 1
+ 17038 17657
+ 64 17662
+ 17060 17659
+ 4550 17664
= 17665 9555
+ 17060 8848
+ 8819 17087
= 17667 17668
+ 17147 1
+ 5 17670
= 17150 17671
all 17672
spec 34 17038 2077
spec 17673 4862 17674
spec 17669 17041 17675
refl 17663
law 17677
subst 17666 17662 17512 17676 17678
spec 17394 17657 17395
subst 17661 17663 17513 17679 17680
* 3391 17097
+ 17399 17682
* 5 17438
* 8782 17438
+ 17684 17685
= 17686 1
+ 17389 17682
+ 17391 17685
= 17689 17392
= 17685 1
* 3391 5
* 3391 9531
+ 17692 17693
* 8782 17
* 8782 17059
+ 17695 17696
= 17697 1
+ 4862 17693
+ 8819 17696
= 17700 8848
= 17696 1
* 112 9531
* 1 17703
* 127 17059
* 5 17705
= 17706 59
= 17705 1
* 430 112
* 11419 127
= 17710 4872
refl 17709
law 17712
subst 17711 430 9531 17410 17713
= 1 17710
* 11419 1
* 127 335
= 17716 17717
spec 9271 17 9272
spec 17718 112 17719
subst 17715 17709 17703 17720 17713
subst 17708 17709 17259 17714 17721
subst 17708 17259 17040 17273 17722
refl 17704
law 17724
subst 17707 17703 17040 17723 17725
* 8782 1
* 5 9286
= 17727 17728
spec 85 112 4869
spec 17729 9531 17730
subst 17702 17704 17041 17726 17731
refl 17699
law 17733
subst 17701 17693 17041 17732 17734
+ 1 17696
= 17697 17736
= 17695 1
* 1 148
* 5 146
= 17740 59
spec 17408 5 17409
refl 17739
law 17743
subst 17741 148 4861 17742 17744
spec 17729 5 17730
subst 17738 17739 4862 17745 17746
refl 17694
law 17748
subst 17737 17692 4862 17747 17749
subst 17698 17699 17657 17735 17750
* 8782 25
+ 17695 17727
= 17752 17753
* 8000 8
* 8000 5
* 8000 1
+ 17756 17757
= 17755 17758
all 17759
spec 74 3391 2077
spec 17760 5 17761
spec 17754 9531 17762
subst 17691 17694 17657 17751 17763
refl 17688
law 17765
subst 17690 17682 17657 17764 17766
+ 1 17685
= 17686 17768
refl 17683
law 17770
subst 17769 17399 17389 17404 17771
subst 17687 17688 17658 17767 17772
* 17508 1
+ 59 17727
= 17774 17775
spec 79 3391 16529
spec 17776 17097 17777
subst 17656 17683 17658 17773 17778
subst 17656 17658 17513 17681 17779
refl 17653
law 17781
subst 17655 17647 17513 17780 17782
+ 1 17650
= 17651 17784
= 17649 1
* 51 9531
+ 244 17787
* 51 17059
+ 2071 17789
= 17790 1
+ 5 17787
+ 17 17789
= 17793 25
spec 56 9531 2077
refl 17792
law 17796
subst 17794 17787 9531 17795 17797
+ 1 17789
= 17790 17799
refl 17788
law 17801
subst 17800 244 5 2078 17802
subst 17791 17792 17097 17798 17803
* 51 25
+ 2071 55
= 17805 17806
spec 3458 5 3459
spec 17807 9531 17808
subst 17786 17788 17097 17804 17809
refl 17648
law 17811
subst 17785 17646 17097 17810 17812
subst 17652 17653 17514 17783 17813
* 17509 1
+ 55 17774
= 17815 17816
spec 2095 17505 2096
spec 17817 17097 17818
subst 17511 17648 17514 17814 17819
subst 17511 17514 17436 17645 17820
* 17506 523
* 17509 17034
= 17823 17815
refl 17822
law 17825
subst 17824 523 17097 17414 17826
* 1 17034
= 17035 17828
= 741 1
+ 17505 51
+ 17508 51
= 17832 1
+ 51 3391
+ 1 17834
+ 5 313
= 17836 3325
spec 34 1 2077
spec 33 51 17838
spec 17837 3391 17839
+ 3391 51
+ 1 17841
+ 8782 51
+ 5 17843
= 17844 8
+ 8782 1
+ 1 8782
= 17846 17847
spec 15 3391 2077
spec 17848 51 17849
refl 17842
law 17851
subst 17845 17841 17834 17850 17852
+ 17508 1
+ 5 17846
= 17854 17855
spec 22 3391 16405
spec 17856 51 17857
subst 17833 17842 17835 17853 17858
subst 17833 17835 17506 17840 17859
s 17505
= 1 17832
+ 17505 0
s 17863
+ 17508 0
s 17865
= 17866 193
add0 17505
law 17868
refl 17864
law 17870
subst 17867 17863 17505 17869 17871
addS 17505 0
law 17873
subst 17833 17864 17861 17872 17874
refl 17831
law 17876
subst 17862 17831 17861 17875 17877
= 741 193
= 643 1
* 3409 1
* 16591 5
= 17882 1
+ 55 335
+ 244 17234
= 17885 1
+ 1 335
+ 5 17234
= 17888 8
spec 17408 1 17409
refl 17887
law 17891
subst 17889 335 3391 17890 17892
+ 1 17234
= 17885 17894
refl 17884
law 17896
subst 17895 55 1 10015 17897
subst 17886 17887 17505 17893 17898
* 16591 1
+ 55 9286
= 17900 17901
spec 2095 112 2096
spec 17902 1 17903
subst 17883 17884 17505 17899 17904
= 643 64
refl 385
law 17907
subst 17906 380 3409 17382 17908
subst 17880 17881 17505 17905 17909
refl 522
law 17911
subst 17879 385 17505 17910 17912
subst 17830 17861 17831 17878 17913
subst 17830 17831 17506 17860 17914
refl 524
law 17916
subst 17829 522 17506 17915 17917
subst 17504 17822 17507 17827 17918
subst 17504 17507 17436 17821 17919
refl 525
law 17921
subst 17503 524 17436 17920 17922
subst 17037 17437 17047 17502 17923
subst 17037 17047 529 17432 17924
gen 17925
gen 17926
gen 17927
gen 17928
mp 534 17033 17929
intro 17930
imp 501 15842
all 17932
imp 17933 89
all 17934
imp 17935 89
imp 204 17936
all 17937
spec 17937 1 2077
spec 92 1 2077
mp 92 17939 17940
intro 17941
imp 384 15842
all 17943
imp 17944 89
all 17945
imp 17946 89
imp 234 17947
imp 17937 17948
all 17949
= 7 0
imp 17951 89
all 17952
imp 17953 89
imp 17954 512
all 17955
imp 17956 89
all 17957
imp 17958 89
imp 97 17959
ind 17937
* 6 112
s 17962
* 17963 1
* 264 0
s 17965
= 17964 17966
imp 17967 89
all 17968
imp 17969 89
imp 17954 17970
all 17971
spec 17957 0 2077
spec 181 1 2077
imp 97 186
imp 262 17975
all 6456
spec 125 193 2077
spec 17977 0 17978
spec 17976 1 17979
mp 17954 17980 2077
spec 97 1 2077
mp 97 17981 17982
mp 180 17974 17983
intro 17984
dne 17985
intro 17986
gen 17987
mp 17972 17973 17988
intro 17989
intro 17990
mp 17960 17961 17991
spec 15097 5 15098
mp 102 17993 15100
mp 234 17994 2077
mp 204 2077 17995
* 14585 17
s 17997
= 15852 17998
imp 17999 89
all 18000
imp 18001 89
imp 6272 18002
all 18003
imp 18004 89
all 18005
imp 18006 89
* 462 5
= 18008 16043
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
* 592 5
= 18015 16054
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 6197 18022
imp 6026 18023
imp 14583 18024
imp 14576 18025
imp 14140 14633
imp 326 18027
all 18028
* 760 5
s 16079
= 18030 18031
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 234 18038
imp 14710 18039
imp 18029 18040
imp 14629 18041
all 18042
= 313 597
imp 18044 89
all 18045
imp 18046 89
= 59 765
imp 18048 89
all 18049
imp 18050 89
imp 445 18051
imp 326 18052
all 18053
* 793 5
* 13864 1
s 18056
= 18055 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 234 18064
imp 457 18065
imp 18054 18066
imp 18047 18067
all 18068
all 18069
spec 478 112 2077
spec 18070 17 18071
spec 18043 17 18072
spec 18026 5 18073
mp 441 18074 2077
mp 453 18075 2077
spec 92 17 2077
mp 5970 18076 18077
mp 815 18078 2077
= 7 638
imp 18080 89
all 18081
imp 18082 89
* 16184 17
s 18084
= 16216 18085
imp 18086 89
all 18087
imp 18088 89
imp 18083 18089
all 18090
imp 18091 89
all 18092
imp 18093 89
= 7 848
imp 18095 89
all 18096
imp 18097 89
* 14850 1
* 14881 17
s 18100
= 18099 18101
imp 18102 89
all 18103
imp 18104 89
imp 18098 18105
all 18106
imp 18107 89
all 18108
imp 18109 89
* 127 18085
+ 18111 17
* 16184 18112
s 18113
= 16216 18114
imp 18115 89
all 18116
imp 18117 89
imp 18083 18118
all 18119
* 17 16043
+ 18121 1
spec 18108 18122 2077
* 793 1
= 18124 5
imp 18125 89
all 18126
imp 18127 89
s 16289
* 15901 18129
* 112 18129
+ 18131 5
* 14585 18132
s 18133
= 1 18114
* 16184 1
s 18136
* 127 18137
+ 18138 1
* 16184 18139
s 18140
* 16186 18137
= 18141 18142
* 14881 1
s 18144
* 5 18145
+ 18146 1
* 14881 18147
s 18148
* 14881 5
s 18150
* 18151 18145
= 18149 18152
all 18153
spec 489 14585 2077
spec 18154 112 18155
spec 18143 5 18156
refl 18134
law 18158
subst 18135 18134 18130 18157 18159
imp 6273 89
* 16186 18085
= 16216 18162
imp 18163 89
all 18164
imp 18165 89
* 14881 446
s 18167
= 18124 18168
imp 18169 89
all 18170
imp 18171 89
* 18168 5
= 18124 18173
imp 18174 89
all 18175
imp 18176 89
imp 18172 18177
= 16136 17
imp 18179 89
all 18180
imp 18181 89
= 16136 69
imp 18183 89
all 18184
imp 18185 89
imp 18182 18186
all 18187
* 193 590
s 18189
spec 346 18190 2077
spec 18188 15901 18191
spec 18178 18129 18192
= 7 446
imp 18194 89
all 18195
imp 18196 89
= 18099 18168
imp 18198 89
all 18199
imp 18200 89
imp 16213 18201
spec 18202 1 2077
spec 210 1 2077
spec 209 127 18204
spec 349 1 2077
spec 348 127 18206
mp 18083 18207 2077
mp 5508 18205 18208
mp 18161 18209 2077
mp 18197 18203 18210
mp 16220 18193 18211
mp 18166 2077 18212
intro 18213
* 14881 112
s 18215
* 18168 18216
= 18099 18217
imp 18218 89
all 18219
imp 18220 89
subst 6229 1 127 2077 6282
* 848 765
s 18223
* 18224 1
= 18225 5
imp 18226 89
all 18227
imp 18228 89
* 18129 15901
= 1 18162
* 16186 1
* 1 16186
= 18232 18233
spec 66 15901 2077
spec 18234 18129 18235
refl 18130
law 18237
subst 18231 18130 18230 18236 18238
* 13834 1
= 18240 18085
imp 18241 89
all 18242
imp 18243 89
= 18225 18216
imp 18245 89
all 18246
imp 18247 89
* 18216 5
= 18225 18249
imp 18250 89
all 18251
imp 18252 89
imp 18248 18253
* 1022 798
s 18255
* 18256 1
= 18257 17
imp 18258 89
all 18259
imp 18260 89
= 18257 69
imp 18262 89
all 18263
imp 18264 89
imp 18261 18265
all 18266
spec 346 13805 2077
spec 18267 18129 18268
spec 18254 15901 18269
* 13805 17
= 18271 18129
spec 18242 17 2077
mp 18272 18273 2077
intro 18274
mp 18244 18270 18275
subst 18229 18230 18130 18239 18276
subst 18221 127 1 18222 18277
mp 18166 2077 18278
intro 18279
mp 18161 18214 18280
intro 18281
dne 18282
subst 18128 18130 18134 18160 18283
intro 18284
gen 18285
mp 18120 18123 18286
intro 18287
mp 18110 2077 18288
intro 18289
gen 18290
mp 18011 2077 18291
intro 18292
dne 18293
mp 18094 2077 18294
intro 18295
gen 18296
mp 18014 18079 18297
intro 18298
dne 18299
mp 18007 2077 18300
intro 18301
gen 18302
mp 17935 17996 18303
intro 18304
dne 18305
intro 18306
intro 18307
gen 18308
mp 17950 17992 18309
mp 17938 17942 18310
intro 18311
intro 18312
gen 18313
gen 18314
mp 521 17931 18315
intro 18316
s 148
* 17 18318
+ 18319 5
* 112 18320
s 18321
= 18322 1
* 17 17
* 5 18324
* 1 18325
+ 2100 4550
+ 18326 18327
+ 51 18328
s 430
* 18330 18318
= 1 18331
= 18331 1
+ 51 4550
+ 51 2100
* 18334 18335
+ 51 9531
+ 51 4861
* 18337 18338
= 18339 1
+ 18326 4550
+ 18335 18341
* 5 17040
+ 18343 9531
+ 18338 18344
= 18345 1
+ 2100 18341
+ 51 18347
+ 4861 18344
+ 51 18349
= 18350 313
+ 18343 1
+ 4861 18352
+ 4861 1
+ 18343 18354
= 18353 18355
+ 8818 8
+ 8818 1
+ 5 18358
= 18357 18359
all 18360
spec 34 2100 2077
spec 18361 18326 18362
spec 18356 4550 18363
refl 18348
law 18365
subst 18351 18347 18328 18364 18366
+ 18338 1
+ 51 18354
= 18368 18369
spec 3327 2100 3328
spec 18370 18341 18371
subst 18346 18348 18329 18367 18372
* 51 18335
* 4550 18335
+ 18374 18375
* 51 18338
* 9531 18338
+ 18377 18378
= 18379 1
+ 18335 18375
+ 18338 18378
= 18382 18368
= 18378 1
+ 4550 18326
+ 9531 1
+ 1 9531
= 18386 18387
spec 15 4550 2077
spec 18388 18326 18389
* 4550 2100
+ 17330 18391
* 9531 51
* 9531 4861
+ 18393 18394
= 18395 1
+ 4550 18391
+ 9531 18394
= 18398 18386
= 18394 1
* 1 18324
* 5 18401
* 5 17039
* 17 18403
= 18404 1
* 64 18324
spec 4868 18324 4870
* 59 18324
* 69 17039
* 1 17039
= 18409 18410
refl 18408
law 18412
subst 18411 59 64 4876 18413
= 1 18409
spec 84 18324 9570
subst 18415 18408 18402 18416 18413
subst 18405 18408 18406 18414 18417
subst 18405 18406 18326 18407 18418
* 17 2100
* 5 18420
* 112 4861
* 17 18422
= 18423 70
= 18422 1
* 2100 17
* 4861 1
* 5 335
= 18427 18428
spec 85 17 4869
spec 18429 17 18430
* 70 17
* 148 112
= 18433 3391
spec 10869 1 10870
refl 18432
law 18436
subst 18434 70 2100 18435 18437
= 1 18433
spec 17270 1 17271
spec 9310 17 18440
subst 18439 18432 18420 18441 18437
subst 18425 18432 18426 18438 18442
subst 18425 18426 18401 18431 18443
refl 18421
law 18445
subst 18424 18420 18401 18444 18446
spec 10878 2100 10879
subst 18400 18421 18402 18447 18448
subst 18400 18402 18326 18419 18449
refl 18397
law 18451
subst 18399 18391 18326 18450 18452
+ 1 18394
= 18395 18454
spec 53 4550 2077
refl 18392
law 18457
subst 18455 17330 4550 18456 18458
subst 18396 18397 18385 18453 18459
* 9531 313
+ 18393 9534
= 18461 18462
* 17059 8
* 17059 5
+ 18465 17264
= 18464 18466
all 18467
spec 74 4550 2077
spec 18468 51 18469
spec 18463 2100 18470
subst 18384 18392 18385 18460 18471
subst 18384 18385 18341 18390 18472
refl 18381
law 18474
subst 18383 18375 18341 18473 18475
+ 1 18378
= 18379 18477
= 18377 1
* 51 2100
+ 3436 18480
* 51 4861
+ 3436 18482
= 18483 1
+ 51 18480
+ 51 18482
= 18486 313
spec 56 2100 2077
refl 18485
law 18489
subst 18487 18480 2100 18488 18490
+ 1 18482
= 18483 18492
refl 18481
law 18494
subst 18493 3436 51 3447 18495
subst 18484 18485 18335 18491 18496
spec 3454 2100 3460
subst 18479 18481 18335 18497 18498
refl 18376
law 18500
subst 18478 18374 18335 18499 18501
subst 18380 18381 18342 18476 18502
* 18337 1
+ 55 9534
= 18504 18505
spec 2095 4550 2096
spec 18506 18335 18507
subst 18340 18376 18342 18503 18508
subst 18340 18342 18329 18373 18509
* 18334 480
* 18337 18318
= 18512 18504
= 18318 1
+ 2100 51
+ 1 4861
= 18354 18516
spec 15 2100 2077
spec 18517 51 18518
s 2100
+ 4861 51
= 1 18521
= 18521 1
+ 2100 0
s 18524
+ 4861 0
s 18526
= 18527 193
add0 2100
law 18529
refl 18525
law 18531
subst 18528 18524 2100 18530 18532
addS 2100 0
law 18534
subst 18523 18525 18520 18533 18535
refl 18515
law 18537
subst 18522 18515 18520 18536 18538
= 18318 193
refl 480
law 18541
subst 18540 70 2100 18435 18542
subst 18514 18520 18515 18539 18543
subst 18514 18515 18335 18519 18544
refl 18511
law 18546
subst 18513 480 18335 18545 18547
* 1 18318
= 18331 18549
= 18330 1
+ 4550 51
spec 18388 51 18389
s 4550
+ 9531 51
= 1 18555
= 18555 1
+ 4550 0
s 18558
+ 9531 0
s 18560
= 18561 193
add0 4550
law 18563
refl 18559
law 18565
subst 18562 18558 4550 18564 18566
addS 4550 0
law 18568
subst 18557 18559 18554 18567 18569
refl 18552
law 18571
subst 18556 18552 18554 18570 18572
= 18330 193
refl 485
law 18575
subst 18574 69 4550 10871 18576
subst 18551 18554 18552 18573 18577
subst 18551 18552 18334 18553 18578
refl 486
law 18580
subst 18550 485 18334 18579 18581
subst 18333 18511 18336 18548 18582
subst 18333 18336 18329 18510 18583
subst 18332 486 18329 18584 18581
+ 18328 51
+ 4861 9531
+ 18343 18587
+ 18588 51
= 18589 1
+ 51 18327
+ 18326 18591
+ 18343 313
+ 51 18352
= 18593 18594
* 17 17062
+ 18596 8
+ 18596 1
+ 5 18598
= 18597 18599
all 18600
spec 34 18326 2077
spec 18601 51 18602
spec 18595 18327 18603
+ 18327 51
+ 18326 18605
+ 18587 51
+ 18343 18607
= 18608 18352
= 18607 1
+ 2100 18334
+ 4861 313
= 18612 18369
spec 18361 51 18362
spec 18613 4550 18614
+ 2100 18552
+ 4861 18555
= 18617 18354
refl 18616
law 18619
subst 18618 18552 18334 18553 18620
+ 18587 1
+ 4861 18386
= 18622 18623
+ 8818 5
+ 18625 1
= 18626 18357
all 18627
spec 23 2100 2077
spec 18628 4550 18629
spec 18624 51 18630
subst 18610 18616 18611 18621 18631
subst 18610 18611 18591 18615 18632
refl 18606
law 18634
subst 18609 18605 18591 18633 18635
+ 18588 1
+ 18343 18622
= 18637 18638
+ 18596 5
+ 18640 1
= 18641 18597
all 18642
spec 23 18326 2077
spec 18643 18327 18644
spec 18639 51 18645
subst 18590 18606 18592 18636 18646
subst 18590 18592 18329 18604 18647
s 18328
= 1 18589
+ 18328 0
s 18651
+ 18588 0
s 18653
= 18654 193
add0 18328
law 18656
refl 18652
law 18658
subst 18655 18651 18328 18657 18659
addS 18328 0
law 18661
subst 18590 18652 18649 18660 18662
refl 18586
law 18664
subst 18650 18586 18649 18663 18665
= 18322 193
= 18321 1
* 1 4550
+ 18669 5
+ 1 18670
* 17 18671
* 5 9531
+ 18673 17
+ 5 18674
* 112 18675
= 18676 1
* 17 18670
+ 70 18678
* 112 18674
+ 148 18680
= 18681 1
+ 2100 18678
+ 4861 18680
= 18684 18354
= 18680 1
* 17 18669
+ 18687 69
* 112 18673
+ 18689 430
= 18690 1
+ 18326 69
+ 18343 430
= 18693 18352
refl 18692
law 18695
subst 18694 69 4550 10871 18696
+ 1 430
= 18690 18698
= 18689 1
* 17 4550
* 1 18701
* 5 17703
= 18703 59
= 17703 1
* 4550 17
spec 10878 17 10879
* 69 17
= 17709 3391
refl 18708
law 18710
subst 18709 69 4550 10871 18711
= 1 17709
* 430 1
* 112 70
= 18714 18715
spec 17270 5 17271
spec 18716 17 18717
subst 18713 18708 18701 18718 18711
subst 18705 18708 18706 18712 18719
subst 18705 18706 18325 18707 18720
refl 18702
law 18722
subst 18704 18701 18325 18721 18723
* 2100 4550
spec 18429 4550 18430
* 70 4550
* 148 9531
= 18728 17038
refl 18727
law 18730
subst 18729 70 2100 18435 18731
= 1 18728
spec 9310 4550 18440
subst 18733 18727 18687 18734 18731
subst 18700 18727 18725 18732 18735
subst 18700 18725 18702 18726 18736
subst 18700 18702 18326 18724 18737
refl 18688
law 18739
subst 18699 18687 18326 18738 18740
subst 18691 18692 18341 18697 18741
+ 18673 1
* 112 18743
+ 18689 335
= 18744 18745
spec 17237 18669 17238
spec 18746 5 18747
subst 18686 18688 18341 18742 18748
refl 18683
law 18750
subst 18685 18678 18341 18749 18751
+ 1 18680
= 18681 18753
refl 18679
law 18755
subst 18754 70 2100 18435 18756
subst 18682 18683 18347 18752 18757
spec 17237 1 17238
spec 9996 18670 18759
subst 18677 18679 18347 18758 18760
subst 18677 18347 18328 18364 18761
= 18321 335
= 18320 1
+ 18670 1
+ 18674 5
= 18766 1
+ 18669 13
+ 18673 8
+ 5 18743
= 18769 18770
* 17 17059
+ 18772 8
+ 18772 1
+ 5 18774
= 18773 18775
all 18776
spec 34 18669 2077
spec 18777 1 18778
spec 18771 5 18779
+ 18669 8
+ 18673 18
= 18782 18743
refl 18781
law 18784
subst 18783 8 13 16643 18785
+ 18674 1
+ 18673 25
= 18787 18788
+ 18772 5
+ 18790 1
= 18791 18773
all 18792
spec 23 18669 2077
spec 18793 5 18794
spec 18789 1 18795
subst 18767 18781 18768 18786 18796
subst 18767 18768 18671 18780 18797
= 18320 13
= 18319 1
* 5 18335
* 17 18338
= 18802 1
+ 5 18669
spec 15815 18669 15816
* 5 2100
+ 6737 18806
* 17 4861
+ 16458 18808
= 18809 1
+ 5 18806
+ 17 18808
= 18812 25
= 18808 1
* 64 17
spec 4868 17 4870
* 59 17
* 69 112
= 18818 3391
refl 18817
law 18820
subst 18819 59 64 4876 18821
= 1 18818
spec 84 17 9570
subst 18823 18817 18806 18824 18821
subst 18814 18817 18815 18822 18825
subst 18814 18815 18669 18816 18826
refl 18811
law 18828
subst 18813 18806 18669 18827 18829
+ 1 18808
= 18809 18831
refl 18807
law 18833
subst 18832 6737 5 16476 18834
subst 18810 18811 18804 18830 18835
spec 16483 2100 16484
subst 18803 18807 18804 18836 18837
subst 18803 18804 18670 18805 18838
= 18319 70
refl 481
law 18841
subst 18840 480 18335 18545 18842
subst 18800 18801 18670 18839 18843
refl 482
law 18845
subst 18799 481 18670 18844 18846
subst 18764 18765 18671 18798 18847
refl 483
law 18849
subst 18763 482 18671 18848 18850
subst 18668 18672 18328 18762 18851
refl 484
law 18853
subst 18667 483 18328 18852 18854
subst 18323 18649 18586 18666 18855
subst 18323 18586 18329 18648 18856
subst 18323 18329 486 18585 18857
gen 18858
gen 18859
gen 18860
mp 490 18317 18861
intro 18862
* 13195 5
* 13805 1
s 18865
= 18864 18866
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
= 58 446
imp 18874 89
all 18875
spec 14582 193 2077
spec 317 1 2077
mp 317 18877 18878
imp 710 186
imp 14438 18880
spec 17977 17 17978
spec 18881 112 18882
+ 193 5
= 18884 17
spec 499 5 2077
+ 6 17
= 18887 1
+ 51 13
+ 168 5
= 1 18890
= 18890 1
+ 3165 5
= 18893 1
+ 51 18
= 18895 313
refl 3325
law 18897
subst 18896 8 13 16643 18898
+ 3165 1
+ 51 25
= 18900 18901
spec 3327 5 3328
spec 18902 1 18903
subst 18894 3325 18889 18899 18904
= 18890 13
= 168 1
+ 5 51
spec 15815 51 15816
= 1 3162
= 3162 1
s 6509
= 3174 193
refl 18912
law 18914
subst 18913 6509 5 6732 18915
addS 5 0
law 18917
subst 18911 18912 6 18916 18918
refl 18908
law 18920
subst 18910 18908 6 18919 18921
subst 18907 18908 2091 18909 18922
refl 7
law 18924
subst 18906 6 2091 18923 18925
subst 18892 3324 18889 18905 18926
subst 18891 7 18889 18927 18925
+ 313 5
spec 3327 1 3328
spec 3326 5 18930
= 18887 42
= 6 1
+ 1 51
spec 15 1 2077
spec 14 51 18935
= 1 18908
= 18908 1
+ 1 0
s 18939
= 18912 193
add0 1
law 18942
refl 18940
law 18944
subst 18941 18939 1 18943 18945
addS 1 0
law 18947
subst 18938 18940 193 18946 18948
refl 18934
law 18950
subst 18937 18934 193 18949 18951
subst 18933 18934 313 18936 18952
refl 18884
law 18954
subst 18932 193 313 18953 18955
subst 18888 18929 18889 18931 18956
subst 18888 18889 7 18928 18957
subst 18888 7 17 2077 18958
mp 18885 18886 18959
intro 18960
mp 501 18883 18961
mp 1311 18962 2077
mp 6197 18879 18963
* 14732 5
s 18240
= 18965 18966
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
* 13195 1
* 13194 13194
* 13194 18975
s 18976
= 18974 18977
imp 18978 89
all 18979
= 313 13194
imp 18981 89
all 18982
imp 18983 89
spec 428 458 2077
spec 12183 446 12184
mp 12173 18986 12186
mp 14629 18987 2077
mp 18984 18985 18988
* 638 765
s 18990
* 18991 5
s 18225
= 18992 18993
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
* 636 17
* 636 14731
* 19001 19002
+ 19003 5
* 14732 19004
= 19005 18966
imp 19006 89
all 19007
imp 19008 89
* 380 13194
* 11690 19010
+ 19011 1
spec 18998 19012 2077
* 13195 19012
* 13805 19011
s 19015
= 19014 19016
spec 19007 19011 2077
= 19005 1
* 13195 19011
+ 19020 18974
* 14732 19003
+ 19022 18965
= 19023 1
+ 19020 18977
* 14731 14731
* 14731 19026
s 19027
+ 19022 19028
= 19029 1
* 591 19011
s 19031
+ 19020 19032
* 13743 19003
s 19034
+ 19022 19035
= 19036 1
+ 13195 591
* 19038 19011
s 19039
+ 14732 13743
* 19041 19003
s 19042
* 1 19003
s 19044
= 19043 19045
= 1 13834
= 13834 1
+ 380 168
* 19049 590
s 19050
+ 636 380
* 19052 597
s 19053
= 19054 1
+ 13194 591
s 19056
= 1 19041
+ 14732 1
+ 14731 1
s 19060
= 19059 19061
spec 11 13194 2077
spec 19062 591 19063
refl 19038
law 19065
subst 19058 19038 19057 19064 19066
= 19054 193
* 19052 1
+ 646 385
= 19069 19070
+ 638 5
* 19072 1
+ 6849 59
= 19073 19074
all 19075
spec 80 380 2077
spec 19076 168 19077
spec 19071 590 19078
refl 19051
law 19080
subst 19068 19050 19056 19079 19081
subst 19055 19057 19038 19067 19082
s 8044
= 13834 19084
s 1446
= 1 19052
addS 380 17
law 19088
refl 19049
law 19090
subst 19087 19049 19086 19089 19091
= 638 193
+ 636 112
= 1 19094
refl 1446
law 19096
subst 19095 1446 127 2077 19097
refl 636
law 19099
subst 19093 127 1446 19098 19100
subst 16612 19086 19049 19092 19101
refl 13805
law 19103
subst 19085 636 19049 19102 19104
subst 19048 19051 19038 19083 19105
subst 19047 13805 19038 19106 19104
refl 19040
law 19108
subst 19046 19038 13805 19107 19109
+ 19020 19031
s 19111
+ 19022 19034
s 19113
= 19114 193
= 1 19042
* 19041 1
* 14732 1
* 13743 1
+ 19118 19119
= 19117 19120
+ 18991 5
* 19122 1
* 18991 1
+ 19124 59
= 19123 19125
all 19126
spec 80 13195 2077
spec 19127 591 19128
spec 19121 19011 19129
refl 19039
law 19131
subst 19116 19039 19111 19130 19132
refl 19112
law 19134
subst 19115 19111 19039 19133 19135
addS 19020 19031
law 19137
subst 19037 19112 19040 19136 19138
subst 19037 19040 19016 19110 19139
+ 19022 193
= 19029 19141
= 1 19034
= 19034 1
* 168 11690
* 590 19010
* 19145 19146
* 597 19002
* 1 19148
= 19149 19027
* 380 19001
= 1 19151
= 19151 1
* 380 278
* 636 12957
= 19155 646
refl 19154
law 19157
subst 19156 278 590 2077 19158
+ 18673 4861
+ 4550 19160
+ 5 19161
= 1 19155
= 19155 1
+ 5 4550
* 3409 19165
* 16591 17042
= 19167 1
+ 19165 19160
+ 17042 1
+ 17 18386
= 19170 19171
spec 16364 4550 16365
spec 19172 19160 19173
* 51 19165
* 112 19165
+ 19175 19176
* 51 17042
* 127 17042
+ 19178 19179
= 19180 1
+ 19165 19176
+ 17042 19179
= 19183 19170
= 19179 1
+ 4861 18673
+ 1 8818
= 18358 19187
spec 15 4861 2077
spec 19188 18673 19189
* 112 4550
+ 148 19191
* 127 9531
+ 146 19193
= 19194 1
+ 4861 19191
+ 8818 19193
= 19197 18358
= 19193 1
* 5 430
* 17 11419
= 19201 70
refl 19200
law 19203
subst 19202 430 9531 17410 19204
* 4861 17
* 8818 1
* 17 9286
= 19207 19208
spec 9311 112 9312
spec 19209 17 19210
* 148 17
* 146 112
= 19213 3391
refl 19212
law 19215
subst 19214 148 4861 17742 19216
= 1 19213
* 146 1
* 127 70
= 19219 19220
spec 9271 5 9272
spec 19221 17 19222
subst 19218 19212 19191 19223 19216
subst 19199 19212 19206 19217 19224
subst 19199 19206 19200 19211 19225
subst 19199 19200 18673 19205 19226
refl 19196
law 19228
subst 19198 19191 18673 19227 19229
+ 1 19193
= 19194 19231
refl 19192
law 19233
subst 19232 148 4861 17742 19234
subst 19195 19196 19186 19230 19235
* 127 25
+ 146 9286
= 19237 19238
* 446 8
+ 9267 9344
= 19240 19241
all 19242
spec 74 112 2077
spec 19243 5 19244
spec 19239 4550 19245
subst 19185 19192 19186 19236 19246
subst 19185 19186 19160 19190 19247
refl 19182
law 19249
subst 19184 19176 19160 19248 19250
+ 1 19179
= 19180 19252
= 19178 1
* 51 4550
+ 244 19255
+ 2071 17787
= 19257 1
+ 5 19255
+ 17 17787
= 19260 25
spec 56 4550 2077
refl 19259
law 19263
subst 19261 19255 4550 19262 19264
+ 1 17787
= 19257 19266
refl 19256
law 19268
subst 19267 244 5 2078 19269
subst 19258 19259 19165 19265 19270
spec 17807 4550 17808
subst 19254 19256 19165 19271 19272
refl 19177
law 19274
subst 19253 19175 19165 19273 19275
subst 19181 19182 19169 19251 19276
spec 17902 19165 17903
subst 19168 19177 19169 19277 19278
subst 19168 19169 19162 19174 19279
* 3409 278
* 16591 12957
= 19282 17900
= 12957 1
* 3165 5
* 3409 17
= 19286 1
+ 244 69
+ 2071 430
= 19289 1
+ 5 69
+ 17 430
= 19292 25
refl 19291
law 19294
subst 19293 69 4550 10871 19295
= 19289 18698
refl 19288
law 19298
subst 19297 244 5 2078 19299
subst 19290 19291 19165 19296 19300
= 17881 17884
spec 2095 17 2096
spec 19302 5 19303
subst 19287 19288 19165 19301 19304
= 12957 2100
refl 278
law 19307
subst 19306 168 3165 3189 19308
subst 19284 19285 19165 19305 19309
refl 19281
law 19311
subst 19283 278 19165 19310 19312
* 1 12957
= 19155 19314
subst 19315 380 3409 17382 19158
subst 19164 19281 19166 19313 19316
subst 19164 19166 19162 19280 19317
subst 19163 19154 19162 19318 19158
+ 5 4861
* 3165 19320
+ 17 8818
* 3409 19322
= 19323 1
+ 4550 18673
+ 19320 19325
+ 9531 18772
+ 19322 19327
= 19328 1
+ 4861 19325
+ 5 19330
+ 8818 19327
+ 17 19332
= 19333 25
= 19332 1
+ 4550 19186
+ 8818 18772
+ 9531 19337
= 19338 18386
refl 19336
law 19340
subst 19339 19186 19160 19190 19341
+ 8818 18386
+ 9531 18358
= 19343 19344
+ 8773 8
+ 8773 1
+ 5 19347
= 19346 19348
all 19349
spec 34 4861 2077
spec 19350 4550 19351
spec 19345 18673 19352
subst 19335 19336 19161 19342 19353
refl 19331
law 19355
subst 19334 19330 19161 19354 19356
+ 19322 1
+ 17 18358
= 19358 19359
spec 16364 4861 16365
spec 19360 19325 19361
subst 19329 19331 19162 19357 19362
* 51 19320
* 17 19320
+ 19364 19365
* 51 19322
* 112 19322
+ 19367 19368
= 19369 1
+ 19320 19365
+ 19322 19368
= 19372 19358
= 19368 1
+ 69 18808
* 112 8818
+ 430 19376
= 19377 1
+ 4550 18808
+ 9531 19376
= 19380 18386
= 19376 1
* 4550 112
spec 10878 112 10879
* 430 127
= 19385 4872
refl 18818
law 19387
subst 19386 69 4550 10871 19388
= 1 19385
spec 18716 112 18717
subst 19390 18818 18808 19391 19388
subst 19382 18818 19383 19389 19392
subst 19382 19383 18673 19384 19393
refl 19379
law 19395
subst 19381 18808 18673 19394 19396
+ 1 19376
= 19377 19398
refl 19375
law 19400
subst 19399 69 4550 10871 19401
subst 19378 19379 19325 19397 19402
* 112 25
+ 430 335
= 19404 19405
spec 17237 5 17238
spec 19406 4861 19407
subst 19374 19375 19325 19403 19408
refl 19371
law 19410
subst 19373 19365 19325 19409 19411
+ 1 19368
= 19369 19413
= 19367 1
+ 244 18482
* 51 8818
+ 2071 19417
= 19418 1
+ 5 18482
+ 17 19417
= 19421 25
spec 56 4861 2077
refl 19420
law 19424
subst 19422 18482 4861 19423 19425
+ 1 19417
= 19418 19427
refl 19416
law 19429
subst 19428 244 5 2078 19430
subst 19419 19420 19320 19426 19431
spec 17807 4861 17808
subst 19415 19416 19320 19432 19433
refl 19366
law 19435
subst 19414 19364 19320 19434 19436
subst 19370 19371 19326 19412 19437
spec 19302 19320 19303
subst 19324 19366 19326 19438 19439
subst 19324 19326 19162 19363 19440
* 3165 11690
* 3409 19001
= 19443 17881
= 19001 1
* 3409 5
* 16591 17
= 19447 1
+ 244 148
+ 2071 146
= 19450 1
+ 5 148
+ 17 146
= 19453 25
refl 19452
law 19455
subst 19454 148 4861 17742 19456
+ 1 146
= 19450 19458
refl 19449
law 19460
subst 19459 244 5 2078 19461
subst 19451 19452 19320 19457 19462
spec 17902 5 17903
subst 19448 19449 19320 19463 19464
= 19001 2100
refl 11690
law 19467
subst 19466 380 3409 17382 19468
subst 19445 19446 19320 19465 19469
refl 19442
law 19471
subst 19444 11690 19320 19470 19472
* 1 19001
= 19151 19474
refl 19145
law 19476
subst 19475 168 3165 3189 19477
subst 19153 19442 19321 19473 19478
subst 19153 19321 19162 19441 19479
subst 19153 19162 19154 19319 19480
subst 19153 19154 13194 19159 19481
subst 19152 19145 13194 19482 19477
* 14731 1
= 19484 19027
= 1 19148
= 19148 1
* 590 380
* 19488 13194
* 597 636
* 19490 14731
* 1 14731
= 19491 19492
spec 8045 380 8046
refl 19489
law 19495
subst 19493 19488 13194 19494 19496
= 1 19491
* 19490 1
* 597 646
= 19499 19500
spec 9735 380 9736
spec 19501 13194 19502
subst 19498 19489 19146 19503 19496
subst 19487 19489 18975 19497 19504
refl 19146
law 19506
subst 19486 19146 18975 19505 19507
refl 18976
law 19509
subst 19485 18975 19146 19508 19510
subst 19150 13194 19145 19483 19511
* 19001 1
* 13743 19513
* 19151 8043
= 19514 19515
* 13789 59
* 643 9846
= 19517 19518
all 19519
* 7986 59
* 952 70
= 19521 19522
all 19523
all 19524
spec 436 168 2077
spec 19525 590 19526
spec 19520 11690 19527
spec 19516 19010 19528
subst 19144 19147 18976 19512 19529
refl 19031
law 19531
subst 19143 19031 18976 19530 19532
refl 19025
law 19534
subst 19142 18976 19031 19533 19535
subst 19030 19033 19016 19140 19536
+ 19022 1
= 19023 19538
refl 19021
law 19540
subst 19539 18974 18977 2077 19541
subst 19024 19025 19016 19537 19542
+ 19003 1
* 14732 19544
+ 19022 19118
= 19545 19546
* 18991 8
+ 18992 19124
= 19548 19549
all 19550
spec 74 13195 2077
spec 19551 19011 19552
spec 19547 1 19553
subst 19019 19021 19016 19543 19554
mp 19017 19018 19555
intro 19556
mp 19009 19013 19557
intro 19558
mp 19000 2077 19559
intro 19560
gen 19561
mp 18980 18989 19562
intro 19563
dne 19564
mp 18973 2077 19565
intro 19566
gen 19567
mp 18876 18964 19568
intro 19569
dne 19570
mp 18873 2077 19571
intro 19572
gen 19573
mp 233 2077 19574
intro 19575
dne 19576
intro 19577
intro 19578
intro 19579
intro 19580
gen 19581
gen 19582
gen 19583
gen 19584
mp 479 18863 19585
intro 19586
* 11419 69
= 19588 1
* 112 83
* 112 69
* 127 19591
= 19592 1
* 112 4867
* 146 148
= 1 19595
spec 19221 70 19222
refl 432
law 19598
subst 19596 432 19594 19597 19599
= 19592 9286
= 19591 1
* 17 148
= 1 19603
= 19603 1
= 19603 70
refl 4867
law 19607
subst 19606 70 2100 18435 19608
subst 19605 18806 18669 18827 19609
subst 19604 4867 18669 19610 19608
* 17 64
= 19191 1
* 1 69
= 19200 59
refl 19614
law 19616
subst 19615 69 4550 10871 19617
* 2100 5
spec 18429 5 18430
* 70 5
= 19212 2100
refl 19621
law 19623
subst 19622 70 2100 18435 19624
= 1 19212
spec 9310 5 18440
subst 19626 19621 19612 19627 19624
subst 19613 19621 19619 19625 19628
subst 19613 19619 19614 19620 19629
subst 19613 19614 18669 19618 19630
= 19591 335
refl 83
law 19633
subst 19632 59 64 4876 19634
subst 19602 19612 18669 19631 19635
subst 19602 18669 4867 19611 19636
refl 19590
law 19638
subst 19601 83 4867 19637 19639
subst 19593 19594 432 19600 19640
spec 17718 59 17719
subst 19589 19590 432 19641 19642
gen 19643
gen 19644
gen 19645
gen 19646
mp 437 19587 19647
intro 19648
spec 419 1 2077
mp 326 19650 2077
* 17 18324
s 19652
= 979 19653
imp 19654 89
all 19655
imp 19656 89
s 59
* 6 19658
= 19659 423
spec 19655 19658 2077
s 64
* 193 19662
* 1 1
* 1 19664
s 19665
= 19663 19666
subst 5961 5 193 2077 6226
* 6 5
s 19669
* 13431 19670
= 19671 1
+ 19664 19665
+ 19664 19673
+ 19664 19674
+ 1 19675
+ 1 19676
+ 1 19677
+ 51 19678
+ 51 19679
* 193 193
* 193 19681
s 19682
* 6 6
* 6 19684
s 19685
= 1 19686
= 19686 1
+ 19679 51
+ 421 422
+ 421 19690
+ 421 19691
+ 5 19692
+ 5 19693
+ 5 19694
+ 51 19695
+ 19696 51
= 19697 1
+ 19678 51
+ 51 19699
+ 19695 51
+ 51 19701
= 19702 313
= 19701 1
+ 51 19677
+ 1 19705
spec 17837 19677 17839
+ 19677 51
+ 1 19708
+ 19694 51
+ 5 19710
= 19711 8
= 19710 1
+ 51 19676
+ 1 19714
spec 17837 19676 17839
+ 19676 51
+ 1 19717
+ 19693 51
+ 5 19719
= 19720 8
= 19719 1
+ 51 19675
+ 1 19723
spec 17837 19675 17839
+ 19675 51
+ 1 19726
+ 19692 51
+ 5 19728
= 19729 8
= 19728 1
+ 51 19674
+ 19664 19732
+ 421 313
+ 421 1
+ 51 19735
= 19734 19736
+ 18324 8
+ 18324 1
+ 5 19739
= 19738 19740
all 19741
spec 34 19664 2077
spec 19742 51 19743
spec 19737 19674 19744
+ 19674 51
+ 19664 19746
+ 19691 51
+ 421 19748
= 19749 19735
= 19748 1
+ 51 19673
+ 19664 19752
spec 19737 19673 19744
+ 19673 51
+ 19664 19755
+ 19690 51
+ 421 19757
= 19758 19735
= 19757 1
+ 51 19665
+ 19664 19761
spec 19737 19665 19744
+ 19665 51
+ 19664 19764
+ 422 51
+ 421 19766
= 19767 19735
+ 422 1
+ 1 422
= 19769 19770
spec 15 19665 2077
spec 19771 51 19772
refl 19765
law 19774
subst 19768 19764 19761 19773 19775
+ 19690 1
+ 421 19769
= 19777 19778
+ 18324 5
+ 19780 1
= 19781 19738
all 19782
spec 23 19664 2077
spec 19783 19665 19784
spec 19779 51 19785
subst 19760 19765 19762 19776 19786
subst 19760 19762 19752 19763 19787
refl 19756
law 19789
subst 19759 19755 19752 19788 19790
+ 19691 1
+ 421 19777
= 19792 19793
spec 19783 19673 19784
spec 19794 51 19795
subst 19751 19756 19753 19791 19796
subst 19751 19753 19732 19754 19797
refl 19747
law 19799
subst 19750 19746 19732 19798 19800
+ 19692 1
+ 421 19792
= 19802 19803
spec 19783 19674 19784
spec 19804 51 19805
subst 19731 19747 19733 19801 19806
subst 19731 19733 19723 19745 19807
refl 19727
law 19809
subst 19730 19726 19723 19808 19810
+ 19693 1
+ 5 19802
= 19812 19813
spec 22 19675 16405
spec 19814 51 19815
subst 19722 19727 19724 19811 19816
subst 19722 19724 19714 19725 19817
refl 19718
law 19819
subst 19721 19717 19714 19818 19820
+ 19694 1
+ 5 19812
= 19822 19823
spec 22 19676 16405
spec 19824 51 19825
subst 19713 19718 19715 19821 19826
subst 19713 19715 19705 19716 19827
refl 19709
law 19829
subst 19712 19708 19705 19828 19830
+ 19695 1
+ 5 19822
= 19832 19833
spec 22 19677 16405
spec 19834 51 19835
subst 19704 19709 19706 19831 19836
subst 19704 19706 19679 19707 19837
refl 19700
law 19839
subst 19703 19699 19679 19838 19840
+ 19696 1
+ 51 19832
= 19842 19843
spec 3327 19678 3328
spec 19844 51 19845
subst 19698 19700 19680 19841 19846
s 19679
= 1 19697
+ 19679 0
s 19850
+ 19696 0
s 19852
= 19853 193
add0 19679
law 19855
refl 19851
law 19857
subst 19854 19850 19679 19856 19858
addS 19679 0
law 19860
subst 19698 19851 19848 19859 19861
refl 19689
law 19863
subst 19849 19689 19848 19862 19864
= 19686 193
= 19685 1
+ 1 19664
+ 1 19868
+ 51 19869
* 313 19870
+ 5 421
+ 5 19872
+ 51 19873
* 2091 19874
= 19875 1
+ 1 19674
+ 19870 19877
+ 5 19691
+ 19874 19879
= 19880 1
+ 19869 19877
+ 51 19882
+ 19873 19879
+ 51 19884
= 19885 313
= 19884 1
+ 19868 19877
+ 1 19888
+ 19872 19879
+ 5 19890
= 19891 8
= 19890 1
+ 19664 19877
+ 1 19894
+ 421 19879
+ 5 19896
= 19897 8
+ 421 8
+ 5 19735
= 19899 19900
spec 19742 1 19743
spec 19901 19674 19902
refl 19895
law 19904
subst 19898 19894 19676 19903 19905
+ 19872 1
= 19907 19900
spec 22 19664 16405
spec 19908 19877 19909
subst 19893 19895 19677 19906 19910
refl 19889
law 19912
subst 19892 19888 19677 19911 19913
+ 19873 1
+ 5 19907
= 19915 19916
spec 22 19868 16405
spec 19917 19877 19918
subst 19887 19889 19678 19914 19919
refl 19883
law 19921
subst 19886 19882 19678 19920 19922
+ 19874 1
+ 51 19915
= 19924 19925
spec 3327 19869 3328
spec 19926 19877 19927
subst 19881 19883 19679 19923 19928
* 51 19870
* 1 19870
+ 19930 19931
* 51 19874
* 5 19874
+ 19933 19934
= 19935 1
+ 19870 19931
+ 19874 19934
= 19938 19924
= 19934 1
* 1 19869
+ 52 19941
* 5 19873
+ 6737 19943
= 19944 1
+ 1 19941
+ 5 19943
= 19947 8
= 19943 1
* 1 19868
+ 19664 19950
* 5 19872
+ 421 19952
= 19953 19735
* 5 8
+ 421 59
= 19955 19956
spec 73 1 16504
spec 19957 19664 19958
refl 19951
law 19960
subst 19954 19950 19673 19959 19961
spec 19957 19868 19958
subst 19949 19951 19674 19962 19963
refl 19946
law 19965
subst 19948 19941 19674 19964 19966
+ 1 19943
= 19944 19968
refl 19942
law 19970
subst 19969 52 1 6740 19971
subst 19945 19946 19877 19967 19972
spec 16518 19869 16519
subst 19940 19942 19877 19973 19974
refl 19937
law 19976
subst 19939 19931 19877 19975 19977
+ 1 19934
= 19935 19979
= 19933 1
* 51 19869
+ 3436 19982
* 51 19873
+ 3436 19984
= 19985 1
+ 51 19982
+ 51 19984
= 19988 313
= 19984 1
* 51 19868
+ 55 19991
* 51 19872
+ 244 19993
= 19994 1
+ 1 19991
+ 5 19993
= 19997 8
= 19993 1
* 51 19664
+ 55 20000
* 51 421
+ 244 20002
= 20003 1
+ 1 20000
+ 5 20002
= 20006 8
spec 56 19664 2077
refl 20005
law 20009
subst 20007 20000 19664 20008 20010
+ 1 20002
= 20003 20012
refl 20001
law 20014
subst 20013 55 1 10015 20015
subst 20004 20005 19868 20011 20016
spec 3458 1 3459
spec 3457 19664 20018
subst 19999 20001 19868 20017 20019
refl 19996
law 20021
subst 19998 19991 19868 20020 20022
+ 1 19993
= 19994 20024
refl 19992
law 20026
subst 20025 55 1 10015 20027
subst 19995 19996 19869 20023 20028
spec 3457 19868 20018
subst 19990 19992 19869 20029 20030
refl 19987
law 20032
subst 19989 19982 19869 20031 20033
+ 1 19984
= 19985 20035
refl 19983
law 20037
subst 20036 3436 51 3447 20038
subst 19986 19987 19870 20034 20039
spec 3454 19869 3460
subst 19981 19983 19870 20040 20041
refl 19932
law 20043
subst 19980 19930 19870 20042 20044
subst 19936 19937 19878 19978 20045
spec 2095 1 2096
spec 2094 19870 20047
subst 19876 19932 19878 20046 20048
subst 19876 19878 19679 19929 20049
* 313 19681
* 2091 19684
= 20052 2092
= 19684 1
* 313 313
* 2091 2091
= 20056 1
+ 313 19868
spec 3326 19868 18930
* 1 313
+ 3452 20060
* 51 2091
* 5 2091
+ 20062 20063
= 20064 1
+ 313 20060
+ 2091 20063
= 20067 3324
= 20063 1
+ 52 19664
+ 6737 421
+ 1 421
= 20071 20072
refl 20070
law 20074
subst 20073 52 1 6740 20075
spec 16518 1 16519
subst 20069 20070 19868 20076 20077
refl 20066
law 20079
subst 20068 20060 19868 20078 20080
+ 1 20063
= 20064 20082
= 20062 1
+ 3436 244
= 20085 1
+ 51 55
+ 51 244
= 20088 313
refl 20087
law 20090
subst 20089 55 1 10015 20091
+ 1 244
= 20085 20093
refl 3453
law 20095
subst 20094 3436 51 3447 20096
subst 20086 20087 313 20092 20097
spec 3454 1 3460
subst 20084 3453 313 20098 20099
refl 20061
law 20101
subst 20083 3452 313 20100 20102
subst 20065 20066 20058 20081 20103
spec 2094 313 20047
subst 20057 20061 20058 20104 20105
subst 20057 20058 19870 20059 20106
* 313 193
* 2091 6
= 20109 2092
refl 20108
law 20111
subst 20110 193 313 18953 20112
* 1 6
= 19684 20114
refl 19681
law 20116
subst 20115 193 313 18953 20117
subst 20054 20108 20055 20113 20118
subst 20054 20055 19870 20107 20119
refl 20051
law 20121
subst 20053 19681 19870 20120 20122
* 1 19684
= 19685 20124
refl 19682
law 20126
subst 20125 193 313 18953 20127
subst 19867 20051 19871 20123 20128
subst 19867 19871 19679 20050 20129
refl 19683
law 20131
subst 19866 19682 19679 20130 20132
subst 19688 19848 19689 19865 20133
subst 19688 19689 19680 19847 20134
subst 19687 19683 19680 20135 20132
+ 51 313
+ 51 19868
* 20137 20138
+ 51 2091
+ 51 19872
* 20140 20141
= 20142 1
+ 1 19877
+ 51 20144
+ 20138 20145
+ 5 19879
+ 51 20147
+ 20141 20148
= 20149 1
+ 19868 20145
+ 51 20151
+ 19872 20148
+ 51 20153
= 20154 313
= 20153 1
+ 19664 20145
+ 1 20157
+ 421 20148
+ 5 20159
= 20160 8
= 20159 1
+ 19664 20144
+ 51 20163
+ 421 20147
+ 51 20165
= 20166 313
= 20165 1
spec 19901 19877 19902
subst 20168 19895 19677 19906 20169
refl 20164
law 20171
subst 20167 20163 19677 20170 20172
spec 19737 20144 19744
subst 20162 20164 19705 20173 20174
refl 20158
law 20176
subst 20161 20157 19705 20175 20177
spec 19908 20145 19909
subst 20156 20158 19706 20178 20179
subst 20156 19706 19679 19707 20180
refl 20152
law 20182
subst 20155 20151 19679 20181 20183
+ 20141 1
+ 51 19907
= 20185 20186
spec 3327 19868 3328
spec 20187 20145 20188
subst 20150 20152 19680 20184 20189
* 51 20138
* 313 20138
+ 20191 20192
* 51 20141
* 2091 20141
+ 20194 20195
= 20196 1
+ 20138 20192
+ 20141 20195
= 20199 20185
= 20195 1
+ 1 19673
+ 20138 20202
+ 5 19690
+ 20141 20204
= 20205 1
+ 19868 20202
+ 51 20207
+ 19872 20204
+ 51 20209
= 20210 313
= 20209 1
+ 19664 20202
+ 1 20213
+ 421 20204
+ 5 20215
= 20216 8
spec 19901 19673 19902
refl 20214
law 20219
subst 20217 20213 19877 20218 20220
spec 19908 20202 19909
subst 20212 20214 20144 20221 20222
refl 20208
law 20224
subst 20211 20207 20144 20223 20225
spec 20187 20202 20188
subst 20206 20208 20145 20226 20227
* 1 20138
+ 20191 20229
* 5 20141
+ 20194 20231
= 20232 1
+ 20138 20229
+ 20141 20231
= 20235 20185
= 20231 1
+ 52 19950
+ 6737 19952
= 20239 1
+ 1 19950
+ 5 19952
= 20242 8
refl 20241
law 20244
subst 20243 19950 19673 19959 20245
+ 1 19952
= 20239 20247
refl 20238
law 20249
subst 20248 52 1 6740 20250
subst 20240 20241 20202 20246 20251
spec 16518 19868 16519
subst 20237 20238 20202 20252 20253
refl 20234
law 20255
subst 20236 20229 20202 20254 20256
+ 1 20231
= 20232 20258
= 20194 1
+ 3436 19991
+ 3436 19993
= 20262 1
+ 51 19991
+ 51 19993
= 20265 313
refl 20264
law 20267
subst 20266 19991 19868 20020 20268
= 20262 20024
refl 20261
law 20271
subst 20270 3436 51 3447 20272
subst 20263 20264 20138 20269 20273
spec 3454 19868 3460
subst 20260 20261 20138 20274 20275
refl 20230
law 20277
subst 20259 20191 20138 20276 20278
subst 20233 20234 20203 20257 20279
spec 2094 20138 20047
subst 20201 20230 20203 20280 20281
subst 20201 20203 20145 20228 20282
refl 20198
law 20284
subst 20200 20192 20145 20283 20285
+ 1 20195
= 20196 20287
refl 20193
law 20289
subst 20288 20191 20138 20276 20290
subst 20197 20198 20146 20286 20291
* 20140 1
+ 55 2092
= 20293 20294
spec 2095 313 2096
spec 20295 20138 20296
subst 20143 20193 20146 20292 20297
subst 20143 20146 19680 20190 20298
* 193 1
s 20300
* 20137 20301
* 20140 19670
= 20303 20293
= 19670 1
+ 19868 51
+ 19872 51
= 20307 1
+ 51 19664
+ 1 20309
spec 17837 19664 17839
+ 19664 51
+ 1 20312
+ 421 51
+ 5 20314
= 20315 8
= 19735 20072
spec 15 19664 2077
spec 20317 51 20318
refl 20313
law 20320
subst 20316 20312 20309 20319 20321
spec 19908 51 19909
subst 20308 20313 20310 20322 20323
subst 20308 20310 20138 20311 20324
s 19868
= 1 20307
+ 19868 0
s 20328
+ 19872 0
s 20330
= 20331 193
add0 19868
law 20333
refl 20329
law 20335
subst 20332 20328 19868 20334 20336
addS 19868 0
law 20338
subst 20308 20329 20326 20337 20339
refl 20306
law 20341
subst 20327 20306 20326 20340 20342
= 19670 193
= 19669 1
* 313 1
* 2091 5
= 20347 1
+ 55 19664
+ 244 421
= 20350 20072
refl 20349
law 20352
subst 20351 55 1 10015 20353
spec 2094 1 20047
subst 20348 20349 19868 20354 20355
= 19669 64
refl 20300
law 20358
subst 20357 193 313 18953 20359
subst 20345 20346 19868 20356 20360
refl 20301
law 20362
subst 20344 20300 19868 20361 20363
subst 20305 20326 20306 20343 20364
subst 20305 20306 20138 20325 20365
refl 20302
law 20367
subst 20304 20301 20138 20366 20368
* 1 19670
= 19671 20370
s 193
= 13431 1
+ 313 51
+ 2091 51
= 20375 1
+ 51 18934
+ 51 18908
= 20378 313
refl 20377
law 20380
subst 20379 18934 313 18936 20381
spec 3326 51 18930
subst 20376 20377 20137 20382 20383
s 313
= 1 20375
+ 313 0
s 20387
+ 2091 0
s 20389
= 20390 193
add0 313
law 20392
refl 20388
law 20394
subst 20391 20387 313 20393 20395
addS 313 0
law 20397
subst 20376 20388 20385 20396 20398
refl 20374
law 20400
subst 20386 20374 20385 20399 20401
= 13431 193
refl 20372
law 20404
subst 20403 193 313 18953 20405
subst 20373 20385 20374 20402 20406
subst 20373 20374 20137 20384 20407
* 20372 20301
refl 20409
law 20410
subst 20371 20372 20137 20408 20411
subst 19672 20302 20139 20369 20412
subst 19672 20139 19680 20299 20413
subst 19672 19680 19683 20136 20414
subst 19667 193 5 19668 20415
mp 19660 19661 20416
intro 20417
mp 19657 2077 20418
intro 20419
gen 20420
mp 196 19651 20421
intro 20422
dne 20423
intro 20424
gen 20425
mp 429 19649 20426
intro 20427
spec 198 1 2077
spec 10787 1 10788
mp 326 20430 2077
subst 6229 1 0 2077 6282
mp 10785 20431 20432
intro 20433
mp 192 20429 20434
intro 20435
gen 20436
mp 420 20428 20437
intro 20438
imp 407 89
all 20440
= 15118 17
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
imp 691 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
* 193 5
spec 397 20452 2077
spec 20451 17 20453
imp 699 89
all 20455
imp 20456 89
spec 20455 1 2077
imp 15125 699
* 459 1
+ 20460 5
= 20461 590
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 12922 20466
imp 20467 89
imp 20468 12931
all 20469
= 400 597
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 268 20475
imp 20476 89
= 597 270
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 268 20482
imp 20483 89
imp 20477 20484
all 20485
all 20486
spec 411 112 2077
spec 20487 17 20488
spec 20470 5 20489
spec 20459 1 20490
mp 407 20491 2077
mp 277 20458 20492
intro 20493
mp 20457 2077 20494
intro 20495
gen 20496
mp 20441 20454 20497
intro 20498
dne 20499
gen 20500
gen 20501
gen 20502
mp 418 20439 20503
intro 20504
mp 406 2077 15264
intro 20506
dne 20507
mp 268 2077 20508
mp 404 2077 2077
intro 20510
intro 20511
mp 406 2077 20512
intro 20513
dne 20514
spec 542 1 2077
= 1 15277
subst 20517 400 127 2077 15285
subst 11653 400 270 15286 20518
mp 271 20516 20519
intro 20520
mp 544 2077 20521
intro 20522
gen 20523
mp 403 20515 20524
intro 20525
dne 20526
mp 274 20509 20527
intro 20528
intro 20529
gen 20530
gen 20531
gen 20532
gen 20533
mp 412 20505 20534
intro 20535
= 386 168
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 384 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 396 20546
all 20547
= 7 168
imp 20549 89
all 20550
imp 20551 89
+ 979 5
= 20553 0
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 20552 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
ind 396
+ 58 0
= 20565 0
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 317 20570
imp 20571 89
spec 20561 0 2077
mp 317 2077 18878
* 193 0
+ 20575 0
= 20576 0
spec 20567 0 2077
* 6 0
+ 20579 0
= 20580 1
mul0 193
law 20582
add0 20575
law 20584
subst 20581 20575 0 20583 20585
mp 20577 20578 20586
intro 20587
mp 20569 20574 20588
intro 20589
mp 20572 20573 20590
intro 20591
mp 20563 20564 20592
+ 646 5
= 20594 380
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
imp 6272 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
mp 390 2077 2077
intro 20605
intro 20606
mp 392 2077 20607
intro 20608
dne 20609
+ 6849 5
= 20611 636
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 18083 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
= 6 380
imp 20622 89
= 13134 636
imp 20624 89
all 20625
imp 20626 89
+ 646 168
= 20628 380
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
imp 20627 20633
imp 20634 89
spec 20619 6 2077
imp 18907 89
= 13139 5
imp 20638 89
all 20639
imp 20640 89
imp 20637 20641
imp 6454 20642
spec 210 6 2077
spec 20643 380 20644
mp 14455 20645 2077
mp 20623 20646 2077
mp 20627 2077 20647
+ 385 6
= 20649 168
spec 20630 1 2077
+ 643 168
= 20652 1
s 386
s 15307
= 20655 193
refl 20654
law 20657
subst 20656 386 17 2077 20658
addS 385 5
law 20660
subst 20653 20654 168 20659 20661
mp 20650 20651 20662
intro 20663
mp 20632 20648 20664
intro 20665
mp 20635 20636 20666
intro 20667
mp 20621 2077 20668
intro 20669
+ 646 0
= 20671 380
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 12177 20676
imp 20677 89
spec 20619 0 2077
spec 317 112 2077
mp 12177 2077 20680
* 380 193
+ 20682 0
= 20683 168
spec 20673 193 2077
+ 15718 0
= 20686 1
+ 385 380
= 15563 1
+ 64 1
+ 64 168
= 20690 20691
= 1 636
= 1 168
refl 6
law 20695
subst 20694 6 380 2077 20696
refl 380
law 20698
subst 20693 380 6 20697 20699
+ 58 6
refl 20701
law 20702
subst 20692 6 380 20700 20703
subst 20689 20649 168 20662 20704
mulS 380 1
law 20706
add0 20682
law 20708
subst 20687 20682 20688 20707 20709
subst 20687 20688 168 20705 20710
mp 20684 20685 20711
intro 20712
mp 20675 20681 20713
intro 20714
mp 20678 20679 20715
intro 20716
mp 20621 2077 20717
intro 20718
mp 20623 20670 20719
intro 20720
dne 20721
mp 20621 2077 20722
intro 20723
gen 20724
mp 389 20610 20725
intro 20726
dne 20727
intro 20728
mp 392 2077 15454
intro 20730
dne 20731
mp 384 20729 20732
mp 20604 2077 20733
intro 20734
gen 20735
mp 395 2077 20736
intro 20737
dne 20738
intro 20739
gen 20740
mp 20548 20593 20741
gen 20742
mp 398 20536 20743
intro 20744
= 8 380
imp 20746 89
all 20747
imp 20748 89
imp 20749 365
imp 326 20750
all 20751
imp 20752 369
imp 20753 89
imp 20754 89
imp 326 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 377 20760
all 20761
imp 216 89
all 20763
imp 20764 89
imp 20765 365
imp 326 20766
all 20767
imp 20768 200
imp 20769 89
imp 20770 89
imp 326 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
ind 377
= 59 168
imp 20778 89
all 20779
imp 20780 89
imp 20765 20781
imp 326 20782
all 20783
imp 102 89
imp 20784 20785
imp 20786 89
imp 20787 89
imp 317 20788
imp 20789 89
spec 20774 193 2077
= 313 0
imp 20792 89
all 20793
imp 20794 89
spec 181 0 2077
imp 108 326
imp 322 20797
all 20798
spec 125 51 2077
spec 20799 1 20800
spec 20798 0 20801
mp 326 20802 2077
mp 20765 20803 2077
mp 20795 20796 20804
intro 20805
dne 20806
intro 20807
intro 20808
gen 20809
mp 20784 2077 20810
mp 102 20811 15100
intro 20812
mp 20787 20574 20813
intro 20814
mp 20790 20791 20815
intro 20816
mp 20776 20777 20817
= 8 636
imp 20819 89
all 20820
imp 20821 89
imp 20822 365
imp 326 20823
all 20824
imp 710 89
imp 20825 20826
imp 20827 89
imp 20828 89
imp 326 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
* 5 168
= 313 20835
imp 20836 89
all 20837
imp 20838 89
* 17 380
= 59 20840
imp 20841 89
all 20842
imp 20843 89
imp 20749 20844
imp 326 20845
all 20846
= 113 20835
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
imp 20847 20852
imp 20853 89
imp 20854 89
imp 20839 20855
imp 20856 89
spec 20832 20114 2077
= 313 168
imp 20859 89
all 20860
imp 20861 89
spec 333 1 2077
spec 332 6 20863
mp 326 20864 2077
spec 317 5 2077
mp 20862 20865 20866
mp 20839 2077 20867
imp 20694 89
= 70 112
imp 20870 89
all 20871
imp 20872 89
= 70 148
imp 20874 89
all 20875
imp 20876 89
imp 20873 20877
spec 346 1 2077
spec 345 5 20879
spec 20878 168 20880
imp 445 494
imp 326 20882
spec 20883 1 2077
mp 326 20884 2077
spec 348 17 18206
spec 209 168 18204
mp 20749 20887 2077
mp 20869 20888 2077
mp 384 20886 20889
mp 361 20885 20890
mp 365 20881 20891
mp 20844 2077 20892
intro 20893
= 64 20835
spec 20842 5 2077
= 2100 20840
subst 6229 1 168 2077 6282
* 1 380
= 385 20899
spec 66 168 2077
spec 20900 5 20901
subst 20897 168 1 20898 20902
mp 20895 20896 20903
intro 20904
mp 20844 2077 20905
intro 20906
mp 20869 20894 20907
intro 20908
dne 20909
intro 20910
intro 20911
gen 20912
mp 20847 2077 20913
= 8 20835
imp 20915 89
all 20916
imp 20917 89
spec 14248 1 14249
spec 15944 20114 20919
mp 121 20920 2077
spec 356 1 2077
spec 355 6 20922
mp 20862 20923 20866
mp 20918 20921 20924
mp 20851 20914 20925
intro 20926
mp 20854 20868 20927
intro 20928
mp 20857 20858 20929
intro 20930
intro 20931
mp 121 2077 2077
intro 20933
intro 20934
mp 370 2077 20935
intro 20936
dne 20937
mp 121 20932 20938
intro 20939
mp 368 2077 2077
intro 20941
intro 20942
mp 370 2077 20943
intro 20944
dne 20945
mp 368 20940 20946
intro 20947
mp 371 2077 2077
intro 20949
intro 20950
mp 373 2077 20951
intro 20952
dne 20953
mp 371 20948 20954
intro 20955
mp 373 2077 14416
intro 20957
dne 20958
mp 326 20956 20959
intro 20960
mp 374 20961 2077
mp 20834 2077 20962
intro 20963
gen 20964
mp 376 2077 20965
intro 20966
dne 20967
intro 20968
gen 20969
mp 20762 20818 20970
gen 20971
mp 379 20745 20972
intro 20973
+ 16458 1
= 20975 69
imp 20976 89
all 20977
imp 20978 89
= 25 16458
imp 20980 89
all 20981
imp 20982 89
= 113 17223
imp 20984 89
all 20985
imp 20986 89
+ 17223 1
= 20988 5
imp 20989 89
all 20990
imp 20991 89
imp 20992 121
imp 20987 20993
spec 15945 6737 15946
spec 20994 59 20995
= 5 6737
imp 6071 121
spec 110 5 2077
spec 20998 6737 20999
= 1 16458
refl 6737
law 21002
subst 21001 6737 5 16476 21003
mp 20997 21000 21004
mp 20983 20996 21005
= 20988 148
imp 21007 89
all 21008
imp 21009 89
imp 326 21010
imp 5970 21011
= 147 17234
imp 21013 89
all 21014
imp 21015 89
imp 108 21016
imp 6026 21017
all 21018
= 2601 112
imp 21020 89
all 21021
imp 21022 89
+ 8031 1
= 21024 148
imp 21025 89
all 21026
imp 21027 89
imp 108 21028
imp 21023 21029
all 21030
all 21031
spec 157 5 2077
spec 21032 5 21033
spec 21019 51 21034
spec 21012 1 21035
mp 6481 21036 14449
mp 326 21037 2077
mp 20979 21006 21038
intro 21039
gen 21040
gen 21041
mp 357 20974 21042
intro 21043
+ 3162 1
= 21045 18908
imp 21046 89
all 21047
imp 21048 89
= 3310 18
imp 21050 89
all 21051
imp 21052 89
imp 21053 15942
all 21054
spec 166 5 2077
spec 21055 1 21056
spec 164 51 21057
= 169 18908
imp 21059 89
all 21060
imp 21061 89
= 21045 168
imp 21063 89
all 21064
imp 21065 89
+ 3163 1
= 21067 380
imp 21068 89
all 21069
imp 21070 89
= 21067 5
imp 21072 89
all 21073
imp 21074 89
imp 6454 21075
imp 21071 21076
= 3200 17
imp 21078 89
all 21079
imp 21080 89
imp 108 3204
imp 21081 21082
all 21083
spec 125 18908 2077
spec 21084 6 21085
spec 21077 18934 21086
= 18908 6
imp 18911 21075
spec 110 18908 2077
spec 21089 6 21090
subst 20694 6 2091 18923 20696
subst 18911 2091 6 21092 18909
mp 21088 21091 21093
mp 21066 21087 21094
= 7 18908
imp 21096 89
all 21097
imp 21098 89
= 740 168
imp 21100 89
all 21101
imp 21102 89
imp 186 6454
imp 21103 21104
spec 6459 193 6460
spec 21105 18934 21106
mp 173 21107 2077
= 193 18934
imp 18933 186
spec 110 193 2077
spec 21110 18934 21111
subst 18937 18934 313 18936 18951
subst 18933 313 18934 21113 18953
mp 21109 21112 21114
mp 21099 21108 21115
mp 21062 21095 21116
mp 21049 21058 21117
intro 21118
gen 21119
gen 21120
mp 350 21044 21121
intro 21122
= 9286 430
imp 21124 89
all 21125
imp 21126 89
* 112 64
= 21128 69
spec 21125 64 2077
* 127 4550
= 21131 1
* 335 5
* 17234 17
= 21134 2100
refl 21133
law 21136
subst 21135 335 17 2077 21137
= 1 21134
spec 9271 1 9272
spec 17269 5 21140
subst 21139 21133 21128 21141 21137
subst 21132 21133 69 21138 21142
mp 21129 21130 21143
intro 21144
mp 21127 2077 21145
intro 21146
gen 21147
mp 338 2077 21148
intro 21149
dne 21150
intro 21151
gen 21152
gen 21153
gen 21154
mp 347 21123 21155
intro 21156
+ 3436 1
= 21158 69
imp 21159 89
all 21160
imp 21161 89
= 313 3436
imp 21163 89
all 21164
imp 21165 89
= 21158 5
imp 21167 89
all 21168
imp 21169 89
imp 21170 326
imp 21166 21171
spec 20799 3436 20800
spec 21172 59 21173
= 51 3436
= 51 1
imp 21176 326
spec 110 51 2077
spec 21177 3436 21178
= 1 3436
refl 3436
law 21181
subst 21180 3436 51 3447 21182
mp 21175 21179 21183
mp 21166 21174 21184
= 21158 148
imp 21186 89
all 21187
imp 21188 89
imp 326 21189
imp 571 21190
= 16002 17234
imp 21192 89
all 21193
imp 21194 89
imp 108 21195
imp 441 21196
all 21197
spec 16017 5 16018
spec 21198 51 21199
spec 21191 1 21200
mp 322 21201 2077
mp 326 21202 2077
mp 21162 21185 21203
intro 21204
intro 21205
gen 21206
gen 21207
mp 334 21157 21208
intro 21209
imp 97 317
spec 175 0 2077
spec 21211 1 21212
mp 97 21213 17982
gen 21214
mp 318 21210 21215
intro 21216
= 51 251
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 249 21222
imp 21223 89
= 51 270
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 268 21229
imp 21230 89
= 51 289
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 287 21236
imp 21237 89
imp 21231 21238
imp 262 21239
all 21240
all 21241
imp 21224 89
imp 21242 21243
imp 21244 89
imp 21245 89
imp 21224 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
spec 310 51 2077
s 3436
= 243 21253
imp 21254 89
all 21255
imp 21256 89
* 1 21253
+ 21258 51
= 51 21259
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
imp 21257 21264
imp 21265 89
* 168 51
s 21267
= 7 21268
imp 21269 89
all 21270
imp 21271 89
* 1 21268
+ 21273 5
= 51 21274
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21272 21279
imp 21280 89
* 281 51
s 21282
= 280 21283
imp 21284 89
all 21285
imp 21286 89
* 1 21283
+ 21288 278
= 51 21289
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 21287 21294
imp 21295 89
imp 21281 21296
imp 262 21297
all 21298
all 21299
imp 21266 89
imp 21300 21301
imp 21302 89
imp 21303 89
imp 21266 21304
imp 21305 89
spec 21249 51 2077
+ 242 0
= 21308 21253
spec 21255 0 2077
= 21308 1
= 1 21253
= 21253 1
= 21253 193
refl 21253
law 21315
subst 21314 3436 51 3447 21316
subst 21313 242 2066 2117 21317
subst 21312 21253 2066 21318 21316
+ 2066 0
add0 2066
law 21321
= 21308 18939
refl 21308
law 21324
subst 21323 242 2066 2117 21325
subst 21311 21320 2066 21322 21326
subst 21311 2066 21253 21319 21327
mp 21309 21310 21328
intro 21329
mp 21257 2077 21330
* 0 21253
+ 21332 51
= 51 21333
spec 21261 0 2077
= 1 21333
= 21333 1
+ 0 51
spec 3 51 2077
= 21333 18934
= 21332 1
* 0 2066
spec 49 2066 2077
= 21332 48
refl 21332
law 21345
subst 21344 21253 2066 21318 21346
subst 21341 21342 0 21343 21347
refl 21333
law 21349
subst 21340 21332 0 21348 21350
subst 21337 21338 51 21339 21351
subst 21336 21333 51 21352 21350
mp 21334 21335 21353
intro 21354
mp 21263 21331 21355
intro 21356
mp 21266 2077 21357
mp 21300 2077 14506
mp 21266 21359 21357
intro 21360
mp 21303 21358 21361
intro 21362
mp 21306 21307 21363
intro 21364
mp 21251 21252 21365
intro 21366
mp 312 21217 21367
intro 21368
mp 186 2077 15794
intro 21370
dne 21371
intro 21372
gen 21373
gen 21374
mp 241 21369 21375
intro 21376
imp 6229 89
spec 209 5 18204
imp 369 361
spec 206 5 2077
spec 21380 1 21381
mp 200 21382 2077
mp 204 21379 21383
spec 20998 1 20999
subst 6229 1 5 2077 6282
mp 104 21385 21386
mp 108 2077 21387
intro 21388
mp 21378 21384 21389
intro 21390
gen 21391
gen 21392
mp 237 21377 21393
intro 21394
imp 117 89
= 221 220
* 112 193
= 220 21398
imp 21399 5489
imp 1311 21400
= 21398 221
= 112 5
imp 21402 21403
imp 15942 21404
all 21405
spec 226 5 2077
spec 21406 17 21407
spec 21401 1 21408
imp 20826 445
spec 206 17 2077
spec 21410 5 21411
mp 21396 21412 2077
mp 457 21409 21413
* 112 6
= 1 21415
refl 220
law 21417
subst 21416 220 221 2077 21418
mp 21397 21414 21419
subst 5961 5 17 21420 6226
mp 37 2077 21421
intro 21422
= 21398 220
imp 21424 5487
imp 132 21425
* 127 193
= 21427 221
= 127 5
imp 21428 21429
imp 14245 21430
all 21431
spec 226 17 2077
spec 21432 5 21433
spec 21426 1 21434
mp 117 21435 2077
mp 222 21436 2077
mp 37 2077 21437
intro 21438
mp 21396 21423 21439
intro 21440
dne 21441
intro 21442
gen 21443
gen 21444
gen 21445
mp 230 21395 21446
intro 21447
= 20114 0
= 127 128
= 1 6598
refl 3175
law 21452
subst 21451 3175 112 17372 21453
subst 21450 0 1 20432 21454
subst 10838 113 17 2077 21455
intro 21456
= 20690 0
= 9555 0
imp 21459 191
spec 218 64 2077
spec 21460 1 21461
+ 4550 5
= 21463 1
= 1 20835
mulS 1 5
law 21466
refl 20114
law 21468
subst 21465 20114 20690 21467 21469
subst 21464 20114 0 2077 21470
mp 21458 21462 21471
mp 191 21457 21472
intro 21473
+ 21415 20114
+ 21415 0
= 21475 21476
+ 1 20835
= 21478 18939
= 20835 0
imp 21479 21480
+ 1 20840
= 21482 13
= 20840 5
imp 21483 21484
all 21485
spec 46 20114 2077
spec 21486 0 21487
spec 21481 21415 21488
* 127 168
+ 21490 20835
= 21491 1
* 113 6
* 3309 168
= 21494 1
* 17 6
* 112 168
= 21497 1
+ 21490 0
= 1 21499
add0 21415
law 21501
refl 21476
law 21503
subst 21500 21476 21415 21502 21504
= 1 21490
refl 21415
law 21507
subst 21506 21415 21496 2077 21508
subst 21498 21415 21476 21505 21509
* 1 168
= 21494 21511
refl 21493
law 21513
subst 21512 113 17 2077 21514
subst 21495 21496 21476 21510 21515
+ 4861 112
+ 64 21517
+ 1 21518
= 1 21494
* 3168 2091
+ 5 127
* 21522 3165
= 21523 1
+ 1 64
+ 21525 21517
+ 19165 1
+ 5 9555
= 21527 21528
spec 22 64 16405
spec 21529 21517 21530
* 1 2091
* 112 2091
+ 21532 21533
* 5 3165
* 127 3165
+ 21535 21536
= 21537 1
+ 21525 21533
+ 19165 21536
= 21540 21527
= 21536 1
+ 112 4861
spec 16830 4861 16831
+ 17223 148
* 127 51
+ 21546 146
= 21547 1
+ 112 148
+ 127 146
= 21550 128
refl 21549
law 21552
subst 21551 148 4861 17742 21553
= 21547 19458
spec 53 112 2077
refl 21545
law 21557
subst 21555 17223 112 21556 21558
subst 21548 21549 21543 21554 21559
* 127 313
+ 21546 9286
= 21561 21562
spec 19243 51 19244
spec 21563 5 21564
subst 21542 21545 21543 21560 21565
subst 21542 21543 21517 21544 21566
refl 21539
law 21568
subst 21541 21533 21517 21567 21569
+ 1 21536
= 21537 21571
= 21535 1
+ 52 64
+ 6737 4550
+ 1 4550
= 21575 21576
refl 21574
law 21578
subst 21577 52 1 6740 21579
spec 16518 5 16519
subst 21573 21574 21525 21580 21581
refl 21534
law 21583
subst 21572 21532 21525 21582 21584
subst 21538 21539 21526 21570 21585
* 21522 1
+ 59 9286
= 21587 21588
spec 79 112 16529
spec 21589 2091 21590
subst 21524 21534 21526 21586 21591
subst 21524 21526 21519 21531 21592
* 3168 6
* 21522 168
= 21595 21587
refl 21594
law 21597
subst 21596 6 2091 18923 21598
spec 16830 1 16831
subst 21512 113 3168 21600 21514
subst 21495 21594 21521 21599 21601
subst 21495 21521 21519 21593 21602
subst 21520 21493 21519 21603 21514
+ 21517 21525
+ 8818 127
+ 21606 19165
= 21607 1
+ 64 112
+ 1 21609
+ 4861 21610
+ 4550 127
+ 5 21612
+ 8818 21613
= 21614 1
+ 4861 21609
+ 1 21616
+ 8818 21612
+ 5 21618
= 21619 8
+ 8818 9555
+ 4550 18358
= 21621 21622
spec 19350 64 19351
spec 21623 112 21624
refl 21617
law 21626
subst 21620 21616 21518 21625 21627
spec 19350 1 19351
spec 18360 21609 21629
subst 21615 21617 21519 21628 21630
+ 112 21525
+ 4861 21632
+ 127 19165
+ 8818 21634
= 21635 18358
= 21634 1
+ 112 64
+ 1 21638
+ 127 4550
+ 5 21640
= 21641 8
spec 16830 64 16831
refl 21639
law 21644
subst 21642 21638 21609 21643 21645
spec 3295 64 16850
subst 21637 21639 21610 21646 21647
refl 21633
law 21649
subst 21636 21632 21610 21648 21650
+ 21606 1
+ 8818 128
= 21652 21653
+ 8773 5
+ 21655 1
= 21656 19346
all 21657
spec 23 4861 2077
spec 21658 112 21659
spec 21654 21525 21660
subst 21608 21633 21611 21651 21661
subst 21608 21611 21519 21631 21662
+ 21517 20114
+ 21606 20835
= 21665 21652
= 20835 1
= 20835 59
subst 21668 6 2091 18923 21469
subst 21667 21532 21525 21582 21669
refl 21664
law 21671
subst 21666 20114 21525 21670 21672
= 21491 21478
= 21490 1
= 21490 9286
subst 21676 6 2091 18923 21508
subst 21675 21533 21517 21567 21677
refl 21475
law 21679
subst 21674 21415 21517 21678 21680
subst 21492 21664 21605 21673 21681
subst 21492 21605 21519 21663 21682
subst 21492 21519 21493 21604 21683
subst 21492 21493 21476 21516 21684
mp 21477 21489 21685
mp 21449 21474 21686
mp 5487 2077 21687
intro 21688
gen 21689
mp 116 2077 21690
intro 21691
dne 21692
intro 21693
intro 21694
gen 21695
gen 21696
gen 21697
mp 227 21448 21698
intro 21699
+ 5 193
= 21701 0
= 193 0
imp 21702 21703
imp 217 21704
all 21705
= 18939 0
imp 21707 1787
ind 217
mp 21708 21709 6444
= 9 0
nz 8
law 21712
s 18
= 21714 1
+ 17 6
= 1 21716
addS 5 1
law 21718
refl 21701
law 21720
subst 21717 21701 9 21719 21721
subst 21715 21701 0 2077 21722
mp 21711 21713 21723
intro 21724
dne 21725
intro 21726
intro 21727
gen 21728
mp 21706 21710 21729
gen 21730
mp 219 21700 21731
intro 21732
spec 13412 1 13413
mp 108 21734 2077
mp 187 21735 2077
mp 186 6462 21736
mp 204 21737 2077
mp 6449 6450 21738
intro 21739
dne 21740
intro 21741
intro 21742
gen 21743
gen 21744
mp 215 21733 21745
intro 21746
mp 192 20429 2077
spec 1303 1 2077
= 3523 1
= 1 133
refl 135
law 21752
subst 21751 135 17 2077 21753
subst 5514 17 135 21754 5516
= 3523 128
+ 51 3168
+ 112 193
+ 127 6
= 1 21759
= 21759 1
+ 127 2091
= 21762 1
+ 51 3309
= 21764 313
refl 3291
law 21766
subst 21765 113 3168 21600 21767
+ 127 313
+ 51 128
= 21769 21770
spec 16842 51 16843
spec 21771 1 21772
subst 21763 3291 21757 21768 21773
= 21759 128
refl 21758
law 21776
subst 21775 193 313 18953 21777
subst 21761 3290 21757 21774 21778
subst 21760 21758 21757 21779 21777
+ 16591 5
= 21781 1
+ 16591 1
= 21783 21770
spec 3327 112 3328
spec 21784 1 21785
subst 21782 3291 21757 21768 21786
= 3523 13
refl 740
law 21789
subst 21788 380 3409 17382 21790
subst 21750 3422 21757 21787 21791
subst 21750 21757 21758 21780 21792
subst 21756 193 5 19668 21793
subst 21750 135 17 21755 21794
mp 1264 21749 21795
intro 21796
mp 1305 2077 21797
intro 21798
gen 21799
mp 196 21748 21800
intro 21801
dne 21802
mp 1267 2077 21803
intro 21804
= 112 113
= 1 3175
refl 3173
law 21808
subst 21807 3173 17 3179 21809
subst 21806 0 1 20432 21810
subst 4993 25 5 2077 21811
mp 37 2077 21812
intro 21813
dne 21814
mp 1267 2077 21815
intro 21816
mp 192 21805 21817
intro 21818
dne 21819
mp 1267 2077 21820
intro 21821
gen 21822
mp 107 2077 21823
intro 21824
dne 21825
intro 21826
intro 21827
gen 21828
gen 21829
mp 211 21747 21830
intro 21831
= 8 168
imp 21833 89
all 21834
imp 21835 89
imp 238 21836
all 21837
imp 206 21838
all 21839
imp 97 89
imp 21841 20765
all 21842
ind 206
mp 97 2077 17982
intro 21845
dne 21846
intro 21847
gen 21848
mp 21843 21844 21849
= 25 380
imp 21851 89
all 21852
imp 21853 89
spec 175 1 2077
spec 174 17 21855
spec 21410 1 2077
= 637 6
imp 21858 89
all 21859
imp 21860 89
imp 710 21861
spec 175 17 2077
spec 21862 1 21863
mp 121 21864 2077
subst 5495 193 5 19668 21865
mp 1267 2077 21866
intro 21867
mp 369 21857 21868
mp 361 21856 21869
subst 20822 193 5 19668 21870
mp 21854 2077 21871
intro 21872
gen 21873
mp 196 21748 21874
intro 21875
dne 21876
mp 21836 2077 21877
intro 21878
spec 97 6 2077
subst 20749 0 1 20432 21880
mp 21836 2077 21881
intro 21882
mp 192 21879 21883
intro 21884
dne 21885
intro 21886
gen 21887
intro 21888
gen 21889
mp 21840 21850 21890
mp 207 21832 21891
intro 21892
imp 21703 89
= 6 193
imp 21895 89
all 21896
imp 21897 89
imp 21894 21898
imp 198 21899
all 21900
imp 1787 89
= 0 193
imp 21903 89
all 21904
imp 21905 89
imp 21902 21906
ind 198
mp 1787 2077 6443
intro 21909
dne 21910
intro 21911
mp 21907 21908 21912
= 193 193
spec 21896 1 2077
refl 193
law 21916
mp 21914 21915 21917
intro 21918
intro 21919
intro 21920
gen 21921
mp 21901 21913 21922
mp 199 21893 21923
intro 21924
spec 110 1 2077
spec 109 5 21926
subst 5961 5 1 2077 6226
mp 6229 21927 21928
mp 204 6463 21929
mp 6449 6450 21930
intro 21931
intro 21932
gen 21933
gen 21934
mp 190 21925 21935
intro 21936
nz 1
law 21938
= 21701 6509
+ 1 6
= 21941 18939
= 6 0
imp 21942 21943
+ 1 168
= 21945 13
= 168 5
imp 21946 21947
all 21948
spec 46 193 2077
spec 21949 0 21950
spec 21944 5 21951
= 21716 1
= 1 3173
refl 6509
law 21955
subst 21954 6509 5 6732 21956
subst 18892 5 6509 21957 2077
+ 17 2091
= 21959 1
+ 17 313
= 21961 18901
spec 16685 51 16686
spec 21962 1 21963
subst 21960 3325 18889 18899 21964
= 21716 25
subst 21966 193 313 18953 21721
subst 21953 17836 18889 21965 21967
subst 21953 18889 7 18928 21968
subst 21953 7 6509 21958 21969
mp 21940 21952 21970
mp 21703 21939 21971
mp 89 2077 21972
intro 21973
gen 21974
mp 179 2077 21975
intro 21976
dne 21977
intro 21978
gen 21979
mp 182 21937 21980
intro 21981
spec 21101 1 2077
+ 380 5
= 21984 193
= 1 135
refl 25
law 21987
subst 21986 25 5 2077 21988
subst 5961 5 25 21989 6226
= 21984 1
+ 51 42
s 25
s 135
= 1 21994
= 21994 1
+ 42 51
+ 5 112
+ 21998 51
= 21999 1
+ 1 3165
spec 17837 17 17839
+ 1 3162
+ 5 3163
= 22004 8
refl 22003
law 22006
subst 22005 3162 3165 3171 22007
+ 21998 1
= 22009 16683
spec 22 17 16405
spec 22010 51 22011
subst 22000 22003 22001 22008 22012
subst 22000 22001 21992 22002 22013
s 42
= 1 21999
+ 42 0
s 22017
+ 21998 0
s 22019
= 22020 193
add0 42
law 22022
refl 22018
law 22024
subst 22021 22017 42 22023 22025
addS 42 0
law 22027
subst 22000 22018 22015 22026 22028
refl 21997
law 22030
subst 22016 21997 22015 22029 22031
= 21994 193
spec 3169 1 3170
refl 21993
law 22035
subst 22033 25 42 22034 22036
subst 21996 22015 21997 22032 22037
subst 21996 21997 21992 22014 22038
subst 21995 21993 21992 22039 22036
+ 3409 5
= 22041 1
+ 51 135
= 22043 313
refl 18901
law 22045
subst 22044 25 42 22034 22046
spec 3423 1 3424
subst 22042 18901 21992 22047 22048
= 21984 13
refl 169
law 22051
subst 22050 168 3165 3189 22052
subst 21991 18900 21992 22049 22053
subst 21991 21992 21993 22040 22054
subst 21985 25 5 21990 22055
mp 170 21983 22056
intro 22057
mp 21103 2077 22058
intro 22059
gen 22060
mp 107 2077 22061
intro 22062
dne 22063
intro 22064
gen 22065
gen 22066
mp 176 21982 22067
intro 22068
spec 130 1 2077
+ 113 5
= 22071 18
= 3310 113
= 3309 112
imp 22073 22074
= 13951 8
= 13950 5
imp 22076 22077
all 22078
spec 40 113 2077
spec 22079 17 22080
spec 22075 5 22081
+ 3309 17
= 22083 1
+ 1 21998
+ 133 5
= 1 22086
= 22086 1
+ 17 127
+ 22089 5
= 22090 1
+ 5 3168
spec 32 112 16701
+ 17 3309
= 22094 25
refl 16683
law 22096
subst 22095 113 3168 21600 22097
+ 22089 1
+ 17 128
= 22099 22100
spec 16364 112 16365
spec 22101 1 22102
subst 22091 16683 22092 22098 22103
subst 22091 22092 22085 22093 22104
= 22086 13
spec 16830 5 16831
refl 159
law 22108
subst 22106 135 21998 22107 22109
subst 22088 22009 22085 22105 22110
subst 22087 159 22085 22111 22109
+ 3168 5
+ 21522 17
= 22114 1
+ 1 135
+ 5 133
= 22117 8
refl 22116
law 22119
subst 22118 135 21998 22107 22120
+ 21522 1
= 22122 3294
spec 22 112 16405
spec 22123 5 22124
subst 22115 22116 22085 22121 22125
= 22083 42
refl 22071
law 22128
subst 22127 113 3168 21600 22129
subst 22084 22113 22085 22126 22130
subst 22084 22085 159 22112 22131
subst 22084 159 18 2077 22132
mp 22072 22082 22133
mp 114 22070 22134
intro 22135
mp 132 2077 22136
intro 22137
gen 22138
mp 162 2077 22139
intro 22140
dne 22141
intro 22142
gen 22143
gen 22144
gen 22145
mp 167 22069 22146
intro 22147
+ 9275 1
= 22149 146
imp 22150 89
all 22151
imp 22152 89
+ 9277 1
= 22154 9275
imp 22155 89
all 22156
imp 22157 89
+ 4861 9286
+ 9275 22159
= 22160 146
spec 22156 22159 2077
+ 8818 64
+ 9277 22163
= 22164 3391
= 1 16262
refl 553
law 22167
subst 22166 553 127 2077 22168
subst 11604 127 553 22169 11743
* 16262 5
+ 8818 22171
+ 9277 22172
* 16262 1
= 22173 22174
= 1 3309
refl 113
law 22177
subst 22176 113 17 2077 22178
subst 5514 17 113 22179 5516
= 22173 1
+ 4861 8773
+ 9336 22182
+ 64 22183
* 553 113
* 16262 3309
= 1 22186
= 22186 1
+ 5 446
* 22189 3168
+ 17 590
* 22191 21522
= 22192 1
+ 64 4861
+ 9336 8773
+ 22194 22195
+ 4550 8818
+ 9338 8790
+ 22197 22198
= 22199 1
+ 4861 22195
+ 64 22201
+ 8818 22198
+ 4550 22203
= 22204 9555
+ 8818 16336
+ 9338 18358
= 22206 22207
spec 19350 9336 19351
spec 22208 8773 22209
refl 22202
law 22211
subst 22205 22201 22183 22210 22212
+ 22197 1
= 22214 21622
spec 10477 4861 10478
spec 22215 22195 22216
subst 22200 22202 22184 22213 22217
* 5 3168
* 446 3168
+ 22219 22220
* 17 21522
* 590 21522
+ 22222 22223
= 22224 1
+ 22194 22220
+ 22197 22223
= 22227 22214
= 22223 1
+ 9344 9275
+ 9346 9277
= 22231 1
+ 9336 9275
+ 9338 9277
= 22234 16336
refl 22233
law 22236
subst 22235 9275 8773 9280 22237
+ 1 9277
= 22231 22239
refl 22230
law 22241
subst 22240 9344 9336 9350 22242
subst 22232 22233 22195 22238 22243
* 590 8
+ 9346 8053
= 22245 22246
spec 9424 1 9425
spec 22247 112 22248
subst 22229 22230 22195 22244 22249
refl 22226
law 22251
subst 22228 22220 22195 22250 22252
+ 1 22223
= 22224 22254
= 22222 1
+ 59 4861
+ 69 8818
= 22258 19187
refl 22257
law 22260
subst 22259 59 64 4876 22261
spec 72 112 9999
subst 22256 22257 22194 22262 22263
refl 22221
law 22265
subst 22255 22219 22194 22264 22266
subst 22225 22226 22196 22253 22267
* 22191 1
+ 70 8053
= 22269 22270
spec 9599 446 9600
spec 22271 3168 22272
subst 22193 22221 22196 22268 22273
subst 22193 22196 22184 22218 22274
* 22189 113
* 22191 3309
= 22277 22269
refl 22276
law 22279
subst 22278 113 3168 21600 22280
* 1 3309
= 22186 22282
spec 4539 5 4540
refl 22185
law 22285
subst 22283 553 22189 22284 22286
subst 22188 22276 22190 22281 22287
subst 22188 22190 22184 22275 22288
subst 22187 22185 22184 22289 22286
+ 9336 4861
+ 64 22291
+ 8773 22292
+ 9338 8818
+ 4550 22294
+ 8790 22295
= 22296 1
+ 8773 22291
+ 64 22298
+ 8790 22294
+ 4550 22300
= 22301 9555
= 22300 1
+ 8773 4861
+ 9336 22304
+ 8790 8818
+ 9338 22306
= 22307 16336
+ 8790 1
+ 1 8790
= 22309 22310
spec 15 8773 2077
spec 22311 4861 22312
refl 22305
law 22314
subst 22308 22304 22182 22313 22315
+ 8790 16336
+ 9338 22309
= 22317 22318
+ 8812 8
+ 8812 1
+ 5 22321
= 22320 22322
all 22323
spec 34 8773 2077
spec 22324 9336 22325
spec 22319 4861 22326
subst 22303 22305 22183 22316 22327
refl 22299
law 22329
subst 22302 22298 22183 22328 22330
+ 8790 9555
+ 4550 22309
= 22332 22333
spec 22324 64 22325
spec 22334 22291 22335
subst 22297 22299 22184 22331 22336
* 553 1
+ 4861 22338
+ 8773 22339
+ 8790 22172
= 22341 22309
= 22172 1
+ 64 9336
+ 4861 22344
+ 4550 9338
+ 8818 22346
= 22347 1
+ 4861 9336
+ 64 22349
+ 8818 9338
+ 4550 22351
= 22352 9555
spec 19188 9336 19189
refl 22350
law 22355
subst 22353 22349 22291 22354 22356
spec 21623 9336 21624
subst 22348 22350 22292 22357 22358
= 22172 18358
= 22171 1
* 22189 1
* 22191 5
= 22363 1
+ 59 9344
+ 69 9346
= 22366 1
+ 64 9344
+ 4550 9346
= 22369 9555
refl 22368
law 22371
subst 22370 9344 9336 9350 22372
= 22366 10013
refl 22365
law 22375
subst 22374 59 64 4876 22376
subst 22367 22368 22344 22373 22377
spec 22271 1 22272
subst 22364 22365 22344 22378 22379
= 22171 64
refl 22338
law 22382
subst 22381 553 22189 22284 22383
subst 22361 22362 22344 22380 22384
refl 22339
law 22386
subst 22360 22338 22344 22385 22387
subst 22343 22345 22292 22359 22388
refl 22340
law 22390
subst 22342 22339 22292 22389 22391
+ 1 22172
= 22173 22393
+ 9275 22339
refl 22395
law 22396
subst 22394 9275 8773 9280 22397
subst 22181 22340 22293 22392 22398
subst 22181 22293 22184 22337 22399
subst 22181 22184 22185 22290 22400
subst 22175 113 17 22180 22401
subst 22165 553 127 22170 22402
mp 22161 22162 22403
intro 22404
mp 22158 2077 22405
intro 22406
gen 22407
mp 116 2077 22408
intro 22409
dne 22410
mp 22153 2077 22411
intro 22412
gen 22413
mp 131 2077 22414
intro 22415
dne 22416
intro 22417
intro 22418
gen 22419
gen 22420
gen 22421
gen 22422
mp 158 22148 22423
intro 22424
+ 1177 1
= 22426 133
imp 22427 89
all 22428
imp 22429 89
+ 5258 1
= 22431 1177
imp 22432 89
all 22433
imp 22434 89
+ 1177 8
= 22436 133
spec 22433 8 2077
+ 5258 18
= 22439 3168
+ 16262 1
= 22439 22441
= 22439 1
+ 112 446
+ 5 22444
+ 1 22445
+ 553 113
+ 16262 3309
= 1 22448
= 22448 1
+ 22189 3168
+ 22191 21522
= 22452 1
+ 1 22444
+ 5 22454
spec 32 22444 16701
+ 446 3168
+ 5 22457
+ 590 21522
+ 17 22459
= 22460 25
= 22459 1
+ 1 1177
+ 5 5258
= 22464 8
spec 4539 112 4540
refl 22463
law 22467
subst 22465 1177 22444 22466 22468
+ 590 8
+ 5 1030
= 22470 22471
spec 7709 1 7710
spec 22472 112 22473
subst 22462 22463 22454 22469 22474
refl 22458
law 22476
subst 22461 22457 22454 22475 22477
+ 22191 1
+ 17 1030
= 22479 22480
spec 16364 446 16365
spec 22481 3168 22482
subst 22453 22458 22455 22478 22483
subst 22453 22455 22446 22456 22484
+ 22189 113
+ 22191 3309
= 22487 22479
refl 22486
law 22489
subst 22488 113 3168 21600 22490
+ 1 3309
= 22448 22492
refl 22447
law 22494
subst 22493 553 22189 22284 22495
subst 22450 22486 22451 22491 22496
subst 22450 22451 22446 22485 22497
subst 22449 22447 22446 22498 22495
+ 22444 13
+ 127 590
+ 22501 16414
= 22502 1
+ 1 22189
+ 112 22504
+ 5 22191
+ 127 22506
= 22507 1
+ 112 22189
+ 1 22509
+ 127 22191
+ 5 22511
= 22512 8
+ 127 25
= 22514 22100
spec 16842 5 16843
spec 22515 446 22516
refl 22510
law 22518
subst 22513 22509 22445 22517 22519
spec 3295 22189 16850
subst 22508 22510 22446 22520 22521
+ 446 13
+ 112 22523
+ 590 16414
+ 127 22525
= 22526 128
= 22525 1
+ 1 553
+ 5 16262
= 22530 8
refl 22529
law 22532
subst 22531 553 22189 22284 22533
spec 22472 5 22473
subst 22528 22529 22504 22534 22535
refl 22524
law 22537
subst 22527 22523 22504 22536 22538
+ 22501 1
+ 127 1030
= 22540 22541
+ 553 1
= 22543 16839
all 22544
spec 23 112 2077
spec 22545 446 22546
spec 22542 13 22547
subst 22503 22524 22505 22539 22548
subst 22503 22505 22446 22522 22549
+ 22444 8
+ 22501 18
= 22552 22540
refl 22551
law 22554
subst 22553 8 13 16643 22555
+ 1 18
= 22439 22557
refl 22436
law 22559
subst 22558 1177 22444 22466 22560
subst 22443 22551 22500 22556 22561
subst 22443 22500 22446 22550 22562
subst 22443 22446 22447 22499 22563
subst 22442 113 17 22180 22564
subst 22440 553 127 22170 22565
mp 22437 22438 22566
intro 22567
mp 22435 2077 22568
intro 22569
gen 22570
mp 116 2077 22571
intro 22572
dne 22573
mp 22430 2077 22574
intro 22575
gen 22576
mp 131 2077 22577
intro 22578
dne 22579
intro 22580
intro 22581
gen 22582
gen 22583
gen 22584
gen 22585
mp 145 22425 22586
intro 22587
= 3293 17
spec 21021 8 2077
+ 446 18
= 22591 1
= 22591 13
= 1 13950
subst 22594 3309 112 2077 14079
subst 6273 112 3309 22595 6275
+ 1 21522
+ 13950 5
= 1 22598
= 22598 1
+ 14252 5
= 22601 1
+ 5 11719
spec 32 127 16701
+ 17 553
= 22605 25
spec 10457 1 10458
refl 3294
law 22608
subst 22606 128 11719 22607 22609
+ 14252 1
+ 17 2601
= 22611 22612
spec 16364 127 16365
spec 22613 1 22614
subst 22602 3294 22603 22610 22615
subst 22602 22603 22597 22604 22616
= 22598 13
spec 10457 5 10458
refl 3310
law 22620
subst 22618 3309 21522 22619 22621
subst 22600 22122 22597 22617 22622
subst 22599 3310 22597 22623 22621
+ 127 13
+ 446 16414
= 22626 1
+ 5 13950
= 22628 8
refl 22492
law 22630
subst 22629 3309 21522 22619 22631
all 22472
spec 34 127 2077
spec 22633 1 22634
spec 16841 5 22635
subst 22627 22492 22597 22632 22636
= 22591 2601
refl 3293
law 22639
subst 22638 8 13 16643 22640
subst 22592 22625 22597 22637 22641
subst 22592 22597 3310 22624 22642
subst 22593 3309 112 22596 22643
subst 22592 113 17 22180 22644
mp 22589 22590 22645
intro 22646
mp 21023 2077 22647
intro 22648
gen 22649
mp 116 2077 22650
intro 22651
dne 22652
mp 15942 2077 22653
intro 22654
gen 22655
mp 116 2077 22656
intro 22657
dne 22658
intro 22659
intro 22660
gen 22661
gen 22662
gen 22663
mp 126 22588 22664
intro 22665
= 6509 1
spec 106 0 2077
= 3173 1
subst 22669 5 1 2077 6732
mp 22667 22668 22670
intro 22671
intro 22672
gen 22673
gen 22674
mp 111 22666 22675
intro 22676
= 18934 193
spec 100 51 2077
= 1 6
subst 22680 193 313 18953 21917
subst 18938 313 193 22681 18936
mp 22678 22679 22682
intro 22683
gen 22684
mp 103 22677 22685
intro 22686
spec 95 1 2077
spec 3 1 2077
mp 3 22688 22689
intro 22690
gen 22691
mp 98 22687 22692
intro 22693
= 18939 1
spec 90 0 2077
mp 22695 22696 18943
intro 22697
gen 22698
mp 93 22694 22699
intro 22700
* 69 193
* 17 221
= 22702 22703
imp 84 22704
all 22705
* 1 0
* 5 22707
= 1814 22708
ind 84
* 69 0
= 22711 1
* 5 0
* 17 0
= 22714 70
= 1 22713
mul0 1
law 22717
refl 22707
law 22719
subst 22716 22707 0 22718 22720
refl 22713
law 22722
subst 22715 0 22707 22721 22723
= 1 22714
mul0 5
law 22726
subst 22725 22713 0 22727 22723
subst 10785 22713 22708 22724 22728
mul0 59
law 22730
subst 22712 0 22708 22729 22731
mp 22709 22710 22732
* 430 6
= 22734 1
+ 82 69
* 430 5
+ 22737 430
= 22738 1
+ 83 69
+ 19591 430
= 22741 1
+ 59 5
* 17 22743
+ 69 17
* 112 22745
= 22746 335
= 1 21496
mulS 5 1
law 22749
refl 221
law 22751
subst 22748 221 22743 22750 22752
refl 22744
law 22754
subst 22747 22743 221 22753 22755
= 1 22746
+ 69 1
* 112 22758
+ 19591 335
= 22759 22760
spec 17237 59 17238
spec 22761 5 22762
subst 22757 22744 22740 22763 22755
subst 22742 22744 22703 22756 22764
= 22738 18698
refl 22736
law 22767
subst 22766 82 83 2077 22768
subst 22739 22740 22703 22765 22769
mulS 69 1
law 22771
subst 22735 22736 22703 22770 22772
intro 22773
gen 22774
mp 22706 22733 22775
gen 22776
gen 22777
mp 87 22701 22778
intro 22779
* 6784 5
= 22781 1
* 1 18
* 5 6784
= 22784 1
+ 2100 64
+ 4861 4550
= 22787 1
+ 70 64
+ 148 4550
+ 148 1
= 22790 22791
spec 66 1 2077
spec 65 5 22793
refl 22789
law 22795
subst 22792 64 59 22794 22796
= 22787 21576
spec 65 17 22793
refl 22786
law 22800
subst 22798 2100 70 22799 22801
subst 22788 22789 77 22797 22802
* 5 113
+ 4861 59
= 22804 22805
spec 73 17 16504
spec 22806 5 22807
subst 22785 22786 77 22803 22808
* 6784 1
* 1 6784
= 22810 22811
spec 66 18 2077
spec 22812 1 22813
subst 22782 22783 77 22809 22814
gen 22815
gen 22816
gen 22817
mp 81 22780 22818
intro 22819
* 17 21701
+ 69 220
= 22821 22822
imp 72 22823
all 22824
* 5 18939
+ 59 22713
= 22826 22827
ind 72
* 17 6509
= 22830 1
= 69 1
+ 59 0
+ 69 0
= 22834 22758
refl 22833
law 22836
subst 22835 0 22713 22728 22837
= 1 22834
add0 59
law 22840
subst 22839 22833 59 22841 22837
subst 22832 22833 22827 22838 22842
= 22830 70
refl 22826
law 22845
subst 22844 18939 1 18943 22846
subst 22831 59 22827 22843 22847
mp 22828 22829 22848
* 112 21716
= 22850 1
* 17 9
* 112 21714
= 22853 1
+ 68 17
* 112 18
+ 22856 112
= 22857 1
+ 71 17
+ 430 148
+ 22860 112
= 22861 1
+ 70 17
+ 69 22863
+ 148 112
+ 430 22865
+ 430 1
= 22866 22867
mulS 17 1
law 22869
subst 21416 220 22863 22870 21418
refl 22864
law 22872
subst 22868 22863 220 22871 22873
+ 22860 1
+ 430 22791
= 22875 22876
+ 11419 5
+ 22878 1
+ 11419 8
= 22879 22880
all 22881
spec 23 69 2077
spec 22882 70 22883
spec 22877 17 22884
subst 22862 22864 22822 22874 22885
= 22857 3168
refl 22855
law 22888
subst 22887 68 71 2077 22889
subst 22858 22859 22822 22886 22890
mulS 17 8
law 22892
subst 22854 22855 22822 22891 22893
= 22850 335
refl 22821
law 22896
subst 22895 21701 9 21719 22897
subst 22851 22852 22822 22894 22898
intro 22899
gen 22900
mp 22825 22849 22901
gen 22902
gen 22903
mp 75 22820 22904
intro 22905
= 221 20452
imp 65 22907
all 22908
= 22707 48
ind 65
= 22713 1
* 0 5
= 1 22913
spec 49 1 2077
refl 48
law 22916
subst 22914 48 0 22915 22917
subst 22912 0 48 22918 22718
mp 22910 22911 22919
= 21496 1
= 22745 1
+ 64 5
= 1 13428
spec 62 1 2077
spec 61 5 22925
refl 20452
law 22927
subst 22924 20452 22923 22926 22928
= 22745 42
refl 22743
law 22931
subst 22930 59 64 2077 22932
subst 22922 22923 20452 22929 22933
subst 22921 22743 20452 22934 22750
intro 22935
gen 22936
mp 22909 22920 22937
gen 22938
mp 67 22906 22939
intro 22940
* 6 193
+ 221 193
= 22942 22943
imp 61 22944
all 22945
+ 22707 0
= 20575 22947
ind 61
= 20579 1
+ 22713 0
= 1 22951
add0 22707
law 22953
refl 22947
law 22955
subst 22952 22947 22707 22954 22956
subst 10785 22707 22947 22957 22721
subst 22950 0 22947 22958 20583
mp 22948 22949 22959
* 168 6
= 22961 1
+ 278 168
= 22963 1
+ 60 6
+ 69 5
+ 22966 168
= 22967 1
+ 60 5
s 22969
+ 22966 17
s 22971
= 22972 1
+ 22743 1
s 22974
+ 22745 5
s 22976
= 22977 1
+ 22743 193
+ 22745 6
= 22980 21941
refl 22979
law 22982
subst 22981 22743 221 22753 22983
= 1 22980
addS 22743 1
law 22986
subst 22985 22979 22975 22987 22983
subst 22978 22979 22943 22984 22988
= 22972 193
+ 22966 1
+ 22758 5
= 22991 22992
+ 523 1
+ 22867 5
= 22994 22995
all 22996
spec 29 59 2077
spec 22997 1 22998
spec 22993 5 22999
refl 22970
law 23001
subst 22990 22969 22974 23000 23002
subst 22973 22975 22943 22989 23003
addS 60 5
law 23005
subst 22968 22970 22943 23004 23006
= 22963 21945
subst 23008 58 60 2077 20703
subst 22964 22965 22943 23007 23009
mulS 6 1
law 23011
subst 22962 20701 22943 23010 23012
intro 23013
gen 23014
mp 22946 22960 23015
gen 23016
mp 63 22941 23017
intro 23018
* 51 193
= 23020 193
imp 56 23021
all 23022
* 51 0
= 23024 0
ind 56
mul0 51
law 23027
mp 23025 23026 23028
* 51 6
= 23030 1
+ 55 51
+ 244 51
= 23033 1
+ 55 0
s 23035
+ 244 0
s 23037
= 23038 1
s 55
= 245 193
refl 23040
law 23042
subst 23041 55 1 2077 23043
= 23038 193
add0 55
law 23046
refl 23036
law 23048
subst 23045 23035 55 23047 23049
subst 23039 23040 193 23044 23050
addS 55 0
law 23052
subst 23034 23036 193 23051 23053
mulS 51 1
law 23055
subst 23031 23032 193 23054 23056
intro 23057
gen 23058
mp 23023 23029 23059
mp 57 23019 23060
intro 23061
= 6737 1
+ 22707 1
+ 22713 5
= 23065 1
= 23065 13
refl 23064
law 23068
subst 23067 22707 0 22718 23069
subst 23066 2 1 22689 23070
mulS 1 0
law 23072
subst 23063 23064 1 23071 23073
gen 23074
mp 54 23062 23075
intro 23076
* 0 193
= 23078 0
imp 49 23079
all 23080
* 0 0
= 23082 0
ind 49
mul0 0
law 23085
mp 23083 23084 23086
* 0 6
= 23088 1
+ 48 0
+ 22913 0
= 23091 1
add0 48
law 23093
subst 23092 48 0 2077 23094
mulS 0 1
law 23096
subst 23089 23090 0 23095 23097
intro 23098
gen 23099
mp 23081 23087 23100
mp 50 23077 23101
intro 23102
= 113 25
imp 23104 5487
= 128 8
imp 23106 21429
all 23107
spec 40 17 2077
spec 23108 5 23109
spec 23105 1 23110
= 135 1
= 21998 1
spec 14 5 18935
subst 23113 13 8 23114 2077
subst 23112 42 8 23115 22034
mp 36 23111 23116
intro 23117
gen 23118
gen 23119
gen 23120
mp 47 23103 23121
intro 23122
+ 17 193
= 23124 21701
imp 23125 37
imp 38 23126
all 23127
= 6509 18939
imp 23129 104
ind 38
subst 22669 18939 1 18943 2077
subst 6071 6509 1 23132 21957
intro 23133
mp 23130 23131 23134
= 21993 9
inj 25 8
law 23137
+ 112 6
= 23139 1
subst 23140 21701 9 21719 2077
= 1 23139
addS 17 1
law 23143
refl 23124
law 23145
subst 23142 23124 21993 23144 23146
subst 21996 23124 9 23141 23147
mp 23136 23138 23148
mp 36 2077 23149
intro 23150
intro 23151
gen 23152
mp 23128 23135 23153
gen 23154
gen 23155
mp 41 23123 23156
intro 23157
+ 112 18
= 23159 1
+ 6784 5
= 23161 1
+ 16414 1
+ 17 112
+ 23164 1
= 23165 17100
spec 16364 17 16365
spec 23166 1 23167
= 23161 13
spec 3169 5 3170
refl 19
law 23171
subst 23169 18 16414 23170 23172
subst 23162 23163 31 23168 23173
= 1 23161
+ 6784 1
= 23176 17099
spec 3312 5 3313
spec 23177 1 23178
subst 23175 19 20 23179 23172
subst 23160 19 31 23174 23180
gen 23181
gen 23182
gen 23183
mp 35 23158 23184
intro 23185
+ 17 13
+ 135 17
= 1 23188
spec 3312 1 3313
spec 16363 5 23190
refl 26
law 23192
subst 23189 26 23187 23191 23193
= 23159 113
refl 20
law 23196
subst 23195 8 13 16643 23197
subst 23160 23187 26 23194 23198
subst 23162 20 26 23199 23179
gen 23200
gen 23201
gen 23202
mp 30 23186 23203
intro 23204
+ 18 193
+ 17 21701
= 23206 23207
imp 21 23208
all 23209
+ 8 0
+ 5 18939
= 23211 23212
ind 21
+ 18 0
= 23215 1
= 18 25
= 1 6509
refl 18939
law 23219
subst 23218 18939 1 18943 23220
subst 23217 1 18939 23221 6287
add0 8
law 23223
subst 23216 8 23212 23222 23224
mp 23213 23214 23225
+ 6784 6
= 23227 1
s 19
s 23161
= 23230 1
s 20
s 23159
= 23233 1
+ 17 9
+ 112 21714
= 23236 113
refl 23235
law 23238
subst 23237 9 21701 21722 23239
= 1 23236
addS 17 8
law 23242
subst 23241 23235 23232 23243 23239
subst 23234 23235 23207 23240 23244
= 23230 193
refl 23229
law 23247
subst 23246 19 20 2077 23248
subst 23231 23232 23207 23245 23249
addS 18 1
law 23251
subst 23228 23229 23207 23250 23252
intro 23253
gen 23254
mp 23210 23226 23255
gen 23256
gen 23257
mp 24 23205 23258
intro 23259
= 21701 18884
imp 14 23261
all 23262
= 18939 2
ind 14
+ 0 5
= 1 23266
refl 2
law 23268
subst 23267 2 1 22689 23269
subst 22667 1 2 23270 18943
mp 23264 23265 23271
s 13
= 1 18887
spec 11 1 2077
spec 10 5 23275
subst 23274 18884 23273 23276 18955
= 21714 193
refl 9
law 23279
subst 23278 8 13 2077 23280
subst 21715 23273 18884 23277 23281
subst 21953 9 18884 23282 21719
intro 23283
gen 23284
mp 23263 23272 23285
gen 23286
mp 16 23260 23287
intro 23288
+ 6 193
s 21701
= 23290 23291
imp 10 23292
all 23293
+ 193 0
= 23295 18940
ind 10
+ 6 0
= 23298 1
subst 21895 1 18939 23221 21917
add0 193
law 23301
subst 23299 193 18940 23300 23302
mp 23296 23297 23303
+ 168 6
= 23305 1
s 7
s 18890
= 23308 1
s 9
s 21714
= 23311 193
refl 23310
law 23313
subst 23312 9 21701 21722 23314
= 23308 193
refl 23307
law 23317
subst 23316 7 9 2077 23318
subst 23309 23310 23291 23315 23319
addS 6 1
law 23321
subst 23306 23307 23291 23320 23322
intro 23323
gen 23324
mp 23294 23304 23325
gen 23326
mp 12 23289 23327
intro 23328
+ 0 193
= 23330 193
imp 3 23331
all 23332
+ 0 0
= 23334 0
ind 3
mp 23335 23336 6381
+ 0 6
= 23338 1
s 2
s 23266
= 23341 193
refl 23340
law 23343
subst 23342 2 1 2077 23344
addS 0 1
law 23346
subst 23339 23340 193 23345 23347
intro 23348
gen 23349
mp 23333 23337 23350
mp 4 23329 23351"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) + n3) = (Nat.succ n0)) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = ((Nat.succ (Nat.succ 0)) * n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) + n3) = (Nat.succ n0))) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) + n3) = (n0 + (Nat.succ 0)))) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (n0 + (Nat.succ 0)))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = ((Nat.succ (Nat.succ 0)) * n1))))))) :=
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
