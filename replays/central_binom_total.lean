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
v n2
* 2 3
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
= 6 0
imp 12 13
+ 3 6
= 15 4
imp 16 9
all 17
imp 18 9
v n5
v n3
+ 20 21
* 2 20
= 22 23
+ 2 6
v n1
* 1 26
s 27
= 25 28
imp 29 9
all 30
imp 31 9
* 6 28
+ 33 1
= 3 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 32 39
imp 40 9
s 3
+ 42 6
v n10
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 26
+ 50 6
* 42 21
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 26
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 26
s 68
+ 69 6
s 42
* 71 21
s 72
= 70 73
imp 74 9
all 75
imp 76 9
* 6 73
+ 78 68
= 58 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 77 84
imp 85 9
imp 67 86
imp 49 87
all 88
all 89
s 20
+ 91 6
v n8
* 2 93
s 94
* 95 26
s 96
= 92 97
imp 98 9
all 99
imp 100 9
* 6 97
+ 102 20
= 3 103
imp 104 9
all 105
imp 106 9
imp 107 9
imp 101 108
imp 109 9
imp 110 9
imp 90 111
imp 112 9
imp 113 9
imp 41 114
imp 115 9
imp 116 9
all 117
imp 118 9
imp 119 9
all 120
imp 121 9
= 43 44
imp 123 9
all 124
imp 125 9
imp 126 87
all 127
all 128
s 58
+ 130 6
s 93
* 132 26
s 133
= 131 134
imp 135 9
all 136
imp 137 9
* 6 134
+ 139 58
= 3 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 129 148
imp 149 9
imp 150 9
imp 41 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
= 43 93
imp 160 9
all 161
imp 162 9
imp 163 87
all 164
all 165
s 21
+ 167 6
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 9
all 174
imp 175 9
* 6 172
+ 177 21
= 3 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 166 186
imp 187 9
imp 188 9
imp 41 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
* 26 6
* 198 58
= 199 3
imp 200 9
imp 197 201
imp 202 9
imp 203 9
imp 159 204
imp 205 9
imp 206 9
imp 122 207
imp 208 9
imp 209 9
imp 24 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 19 224
imp 225 9
imp 14 226
imp 227 9
imp 228 9
all 229
imp 230 9
all 231"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 252 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 403 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 403 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 252 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 336 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 252 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 403 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 252 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 785 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 987 469
all 1725
all 1726
= 374 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 252 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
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
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 233 127
imp 365 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 252 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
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
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 252 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
* 236 112
s 2043
+ 2044 1
= 2045 17
imp 2046 89
all 2047
imp 2048 89
imp 2049 191
= 25 2043
imp 2051 89
all 2052
imp 2053 89
* 236 375
= 1033 2055
* 236 1035
= 169 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 292
all 2062
all 2063
* 236 327
s 2065
* 2066 5
s 2067
= 297 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 234
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2064 2082
imp 2083 89
imp 2084 89
imp 252 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 1735
imp 2094 89
imp 2095 89
imp 2056 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2054 2110
imp 2111 89
imp 2050 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
* 236 1
hyp
spec 2041 2118 2119
spec 2117 1 2120
gen 2121
intro 2122
s 373
+ 2124 1
= 2125 17
imp 2126 89
all 2127
imp 2128 89
imp 2129 191
= 25 373
imp 2131 89
all 2132
imp 2133 89
= 1033 376
= 297 1923
imp 2136 89
all 2137
imp 2138 89
+ 1928 234
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 2147 89
imp 1920 2148
imp 2149 89
imp 2150 89
imp 252 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 1735
imp 2160 89
imp 2161 89
imp 2135 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2134 2176
imp 2177 89
imp 2130 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
all 2183
imp 2041 2184
all 2185
imp 465 191
= 25 0
imp 2188 89
all 2189
imp 2190 89
= 1033 0
= 297 239
imp 2193 89
all 2194
imp 2195 89
+ 244 234
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2196 2202
imp 2203 89
imp 2204 89
imp 443 2205
imp 2206 89
imp 2207 89
imp 252 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 1735
imp 2217 89
imp 2218 89
imp 2192 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2191 2233
imp 2234 89
imp 2187 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
all 2240
ind 2041
imp 469 231
imp 216 89
all 2244
imp 2245 89
= 233 0
imp 2216 412
imp 2248 89
imp 2249 89
imp 2247 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2246 2264
imp 2265 89
imp 2243 2266
imp 2267 89
spec 2238 0 2119
imp 469 2268
spec 435 0 2119
spec 2270 1 2271
= 0 1
imp 2273 89
imp 2274 469
imp 97 2275
spec 210 0 2119
spec 2276 1 2277
spec 97 1 2119
mp 97 2278 2279
refl 0
law 2281
subst 191 0 1 2119 2282
mp 191 2119 2283
intro 2284
mp 2274 2280 2285
mp 469 2272 2286
mp 2268 2269 2287
intro 2288
mp 2240 2119 2289
intro 2290
imp 469 1231
imp 2216 1880
imp 2293 89
imp 2294 89
imp 2247 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2246 2309
imp 2310 89
imp 2292 2311
imp 2312 89
spec 2238 51 2119
= 1 5
refl 1
law 2316
subst 2315 1 0 2119 2317
spec 1312 0 2119
subst 2313 0 1 2318 2319
mp 2313 2314 2320
intro 2321
mp 2240 2119 2322
intro 2323
mp 192 2291 2324
intro 2325
dne 2326
gen 2327
mp 2241 2242 2328
spec 198 1 2119
mp 192 2330 2119
= 1973 112
imp 2332 89
all 2333
imp 2334 89
imp 2335 191
= 113 335
imp 2337 89
all 2338
imp 2339 89
= 1771 338
imp 2007 1848
imp 2342 89
imp 2343 89
imp 2341 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2340 2358
imp 2359 89
imp 2336 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 336 17
imp 2366 89
all 2367
imp 2368 89
imp 2369 191
= 25 127
imp 2371 89
all 2372
imp 2373 89
= 1033 337
imp 1796 1735
imp 2376 89
imp 2377 89
imp 2375 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2374 2392
imp 2393 89
imp 2370 2394
imp 2395 89
imp 2396 89
all 2397
= 297 17
imp 2399 89
all 2400
imp 2401 89
imp 2402 191
= 25 234
imp 2404 89
all 2405
imp 2406 89
= 1033 298
imp 1503 1735
imp 2409 89
imp 2410 89
imp 2408 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2407 2425
imp 2426 89
imp 2403 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
spec 2432 1 2119
= 1644 127
imp 2434 89
all 2435
imp 2436 89
imp 2437 191
= 128 296
imp 2439 89
all 2440
imp 2441 89
= 1467 299
imp 1538 1618
imp 2444 89
imp 2445 89
imp 1685 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2442 2463
imp 2464 89
imp 2438 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
= 297 373
imp 2471 89
all 2472
imp 2473 89
imp 2474 191
= 374 234
imp 2476 89
all 2477
imp 2478 89
= 1912 298
imp 1503 1951
imp 2481 89
imp 2482 89
imp 2480 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2479 2497
imp 2498 89
imp 2475 2499
imp 2500 89
imp 2501 89
all 2502
+ 376 1
= 2504 17
imp 2505 89
all 2506
imp 2507 89
imp 2508 191
= 25 375
imp 2510 89
all 2511
imp 2512 89
= 1033 327
= 297 1159
imp 2515 89
all 2516
imp 2517 89
+ 1164 234
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 2526 89
imp 1155 2527
imp 2528 89
imp 2529 89
imp 252 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 1735
imp 2539 89
imp 2540 89
imp 2514 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2513 2555
imp 2556 89
imp 2509 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
spec 2562 6 2119
s 376
+ 2564 1
= 2565 234
imp 2566 89
all 2567
imp 2568 89
imp 2569 191
+ 234 1
= 2571 376
imp 2572 89
all 2573
imp 2574 89
+ 298 112
= 2576 1043
s 1148
= 169 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 292
all 2583
all 2584
s 1157
* 2586 5
s 2587
= 297 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 234
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2585 2602
imp 2603 89
imp 2604 89
imp 252 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 336 1478
imp 2614 89
all 2615
imp 2616 89
+ 1483 127
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 1475 2626
imp 2627 89
imp 2628 89
imp 252 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 1618
imp 2638 89
imp 2639 89
imp 2613 2640
imp 2641 89
imp 2642 89
imp 2577 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2575 2657
imp 2658 89
imp 2570 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2437 216
imp 1538 1692
imp 2666 89
imp 2667 89
imp 1685 2668
imp 2669 89
imp 2670 89
imp 2443 2671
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
imp 2442 2685
imp 2686 89
imp 2665 2687
imp 2688 89
spec 2662 8 2119
= 2565 5
imp 2691 89
all 2692
imp 2693 89
= 18 0
imp 2694 2695
= 8 376
imp 2697 89
all 2698
imp 2699 89
= 233 1043
+ 375 234
* 59 2702
= 2703 17
imp 2704 89
imp 403 2705
imp 2706 89
imp 2707 89
imp 365 2708
imp 2709 89
imp 2710 89
imp 2613 2711
imp 2712 89
imp 2713 89
imp 2701 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2700 2728
imp 2729 89
imp 2696 2730
imp 2731 89
= 1 127
refl 112
law 2734
subst 2733 112 168 2119 2735
= 297 112
imp 2737 89
all 2738
imp 2739 89
imp 2740 1461
= 113 234
imp 2742 89
all 2743
imp 2744 89
= 1771 298
imp 1503 1823
imp 2747 89
imp 2748 89
imp 2746 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2745 2763
imp 2764 89
imp 2741 2765
imp 2766 89
= 2504 127
imp 2768 89
all 2769
imp 2770 89
= 17 0
imp 2771 2772
= 128 375
imp 2774 89
all 2775
imp 2776 89
= 1467 327
* 59 375
= 2779 17
imp 2780 89
imp 403 2781
imp 2782 89
imp 2783 89
imp 1538 2784
imp 2785 89
imp 2786 89
imp 2538 2787
imp 2788 89
imp 2789 89
imp 2778 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2777 2804
imp 2805 89
imp 2773 2806
imp 2807 89
= 2504 335
imp 2809 89
all 2810
imp 2811 89
imp 2812 191
= 336 375
imp 2814 89
all 2815
imp 2816 89
= 1578 327
imp 2538 1621
imp 2819 89
imp 2820 89
imp 2818 2821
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
imp 2817 2835
imp 2836 89
imp 2813 2837
imp 2838 89
= 2565 335
imp 2840 89
all 2841
imp 2842 89
imp 2843 2188
= 336 376
imp 2845 89
all 2846
imp 2847 89
= 1578 1043
+ 375 127
* 59 2850
= 2851 17
imp 2852 89
imp 403 2853
imp 2854 89
imp 2855 89
imp 1614 2856
imp 2857 89
imp 2858 89
imp 2613 2859
imp 2860 89
imp 2861 89
imp 2849 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2848 2876
imp 2877 89
imp 2844 2878
imp 2879 89
imp 2839 2880
imp 2808 2881
= 1097 234
imp 2883 89
all 2884
imp 2885 89
imp 2886 1461
= 2571 337
imp 2888 89
all 2889
imp 2890 89
= 2576 253
imp 2637 1544
imp 2893 89
imp 2894 89
imp 1147 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2891 2912
imp 2913 89
imp 2887 2914
imp 2915 89
= 1097 296
imp 2917 89
all 2918
imp 2919 89
imp 2920 191
= 297 337
imp 2922 89
all 2923
imp 2924 89
+ 299 112
= 2926 253
= 336 1660
imp 2928 89
all 2929
imp 2930 89
+ 1665 127
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 1657 2940
imp 2941 89
imp 2942 89
imp 252 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 1618
imp 2952 89
imp 2953 89
imp 1147 2954
imp 2955 89
imp 2956 89
imp 2927 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2925 2971
imp 2972 89
imp 2921 2973
imp 2974 89
s 338
+ 2976 1
= 2977 296
imp 2978 89
all 2979
imp 2980 89
imp 2981 216
= 297 338
imp 2983 89
all 2984
imp 2985 89
= 2926 1511
s 1111
= 169 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 292
all 2993
all 2994
s 1120
* 2996 5
s 2997
= 297 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 234
= 17 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
imp 3011 89
imp 2995 3012
imp 3013 89
imp 3014 89
imp 252 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 2951 1692
imp 3024 89
imp 3025 89
imp 3023 3026
imp 3027 89
imp 3028 89
imp 2987 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 2986 3043
imp 3044 89
imp 2982 3045
imp 3046 89
imp 2975 3047
imp 2916 3048
all 3049
+ 299 1
= 3051 112
imp 3052 89
all 3053
imp 3054 89
imp 3055 1461
= 113 298
imp 3057 89
all 3058
imp 3059 89
= 1771 1035
v n16
= 169 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 292
all 3067
all 3068
* 2578 5
s 3070
= 297 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 234
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 3084 89
imp 3069 3085
imp 3086 89
imp 3087 89
imp 252 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 1823
imp 3097 89
imp 3098 89
imp 3061 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3060 3113
imp 3114 89
imp 3056 3115
imp 3116 89
= 3051 373
imp 3118 89
all 3119
imp 3120 89
imp 3121 191
= 374 298
imp 3123 89
all 3124
imp 3125 89
= 1912 1035
imp 3096 1951
imp 3128 89
imp 3129 89
imp 3127 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3126 3144
imp 3145 89
imp 3122 3146
imp 3147 89
s 299
+ 3149 1
= 3150 373
imp 3151 89
all 3152
imp 3153 89
imp 3154 216
= 374 299
imp 3156 89
all 3157
imp 3158 89
= 1912 1476
s 3062
= 169 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 292
all 3166
all 3167
s 2578
* 3169 5
s 3170
= 297 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 234
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3168 3185
imp 3186 89
imp 3187 89
imp 252 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 2010
imp 3197 89
imp 3198 89
imp 3160 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3159 3213
imp 3214 89
imp 3155 3215
imp 3216 89
imp 3148 3217
imp 3117 3218
all 3219
all 3220
spec 2036 127 2119
spec 3221 17 3222
spec 3050 5 3223
spec 2882 1 3224
mp 2767 3225 2119
mp 2501 3226 2119
subst 2732 168 112 2736 3227
mp 2689 2690 3228
intro 3229
mp 2664 2119 3230
intro 3231
gen 3232
mp 2503 2563 3233
intro 3234
dne 3235
mp 2470 2119 3236
intro 3237
gen 3238
mp 2398 2433 3239
intro 3240
dne 3241
mp 2365 2119 3242
intro 3243
gen 3244
mp 196 2331 3245
intro 3246
dne 3247
mp 2183 2119 3248
intro 3249
+ 276 1
= 3251 5
imp 3252 89
all 3253
imp 3254 89
imp 3255 1231
= 8 168
imp 3257 89
all 3258
imp 3259 89
= 233 296
= 169 1511
imp 3262 89
all 3263
imp 3264 89
imp 3265 292
all 3266
all 3267
* 3149 5
s 3269
= 297 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 234
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 3268 3284
imp 3285 89
imp 3286 89
imp 252 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 1880
imp 3296 89
imp 3297 89
imp 3261 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3260 3312
imp 3313 89
imp 3256 3314
imp 3315 89
spec 2181 51 2119
= 2125 5
imp 3318 89
all 3319
imp 3320 89
imp 3321 1231
= 8 373
imp 3323 89
all 3324
imp 3325 89
= 233 376
imp 2159 1880
imp 3328 89
imp 3329 89
imp 3327 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3326 3344
imp 3345 89
imp 3322 3346
imp 3347 89
spec 1312 6 2119
subst 3348 0 1 2318 3349
mp 3316 3317 3350
intro 3351
mp 2183 2119 3352
intro 3353
mp 192 3250 3354
intro 3355
dne 3356
gen 3357
intro 3358
gen 3359
mp 2186 2329 3360
mp 2042 2123 3361
intro 3362
imp 1765 89
= 112 17
imp 3365 89
= 17 112
imp 3367 89
= 112 1
imp 3369 89
= 336 5
imp 3371 89
all 3372
imp 3373 89
imp 3370 3374
imp 853 3375
spec 210 17 2119
spec 3376 112 3377
= 297 5
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
= 8 234
imp 3384 89
all 3385
imp 3386 89
imp 3383 3387
spec 1316 112 2119
spec 3388 17 3389
mp 3364 3390 2119
mp 1770 3378 3391
= 1 112
refl 17
law 3394
subst 3393 17 112 2119 3395
mp 3365 2119 3396
intro 3397
mp 3368 3392 3398
imp 1648 2695
imp 1614 2708
imp 3401 89
imp 3402 89
imp 1685 3403
imp 3404 89
imp 3405 89
imp 1650 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 785 3420
imp 3421 89
imp 3400 3422
imp 3423 89
imp 1572 1461
imp 1614 1544
imp 3426 89
imp 3427 89
imp 1503 3428
imp 3429 89
imp 3430 89
imp 1579 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 1577 3445
imp 3446 89
imp 3425 3447
imp 3448 89
imp 1460 2772
imp 1503 2787
imp 3451 89
imp 3452 89
imp 1468 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 1466 3467
imp 3468 89
imp 3450 3469
imp 3470 89
+ 335 5
= 3472 234
= 2504 234
imp 3474 89
all 3475
imp 3476 89
= 112 0
imp 3477 3478
= 2571 375
imp 3480 89
all 3481
imp 3482 89
= 2576 327
* 59 337
= 3485 17
imp 3486 89
imp 403 3487
imp 3488 89
imp 3489 89
imp 2637 3490
imp 3491 89
imp 3492 89
imp 2538 3493
imp 3494 89
imp 3495 89
imp 3484 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3483 3510
imp 3511 89
imp 3479 3512
imp 3513 89
= 2504 296
imp 3515 89
all 3516
imp 3517 89
imp 3518 191
= 297 375
imp 3520 89
all 3521
imp 3522 89
= 2926 327
imp 2538 2954
imp 3525 89
imp 3526 89
imp 3524 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3523 3541
imp 3542 89
imp 3519 3543
imp 3544 89
= 2565 296
imp 3546 89
all 3547
imp 3548 89
= 113 0
imp 3549 3550
= 297 376
imp 3552 89
all 3553
imp 3554 89
= 2926 1043
+ 337 127
* 59 3557
= 3558 17
imp 3559 89
imp 403 3560
imp 3561 89
imp 3562 89
imp 2951 3563
imp 3564 89
imp 3565 89
imp 2613 3566
imp 3567 89
imp 3568 89
imp 3556 3569
imp 3570 89
imp 3571 89
all 3572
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
imp 3555 3583
imp 3584 89
imp 3551 3585
imp 3586 89
imp 3545 3587
imp 3514 3588
imp 3473 3589
+ 296 17
= 3591 375
imp 1101 1461
imp 1184 1544
imp 3594 89
imp 3595 89
imp 1147 3596
imp 3597 89
imp 3598 89
imp 1110 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 1108 3613
imp 3614 89
imp 3593 3615
imp 3616 89
= 1097 376
imp 3618 89
all 3619
imp 3620 89
imp 3621 191
= 2504 337
imp 3623 89
all 3624
imp 3625 89
+ 1043 112
= 3627 253
= 336 2588
imp 3629 89
all 3630
imp 3631 89
+ 2593 127
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
imp 3640 89
imp 2585 3641
imp 3642 89
imp 3643 89
imp 252 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 1618
imp 3653 89
imp 3654 89
imp 1147 3655
imp 3656 89
imp 3657 89
imp 3628 3658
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
imp 3626 3672
imp 3673 89
imp 3622 3674
imp 3675 89
= 2977 376
imp 3677 89
all 3678
imp 3679 89
imp 3680 216
= 2504 338
imp 3682 89
all 3683
imp 3684 89
= 3627 1511
imp 3652 1692
imp 3687 89
imp 3688 89
imp 3023 3689
imp 3690 89
imp 3691 89
imp 3686 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3685 3706
imp 3707 89
imp 3681 3708
imp 3709 89
imp 3676 3710
imp 3617 3711
imp 3592 3712
all 3713
+ 376 17
= 3715 337
= 3051 337
imp 3717 89
all 3718
imp 3719 89
imp 3720 1461
+ 337 1
= 3722 298
imp 3723 89
all 3724
imp 3725 89
+ 253 112
= 3727 1035
= 336 1122
imp 3729 89
all 3730
imp 3731 89
+ 1127 127
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3740 89
imp 1118 3741
imp 3742 89
imp 3743 89
imp 252 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 1544
imp 3753 89
imp 3754 89
imp 3096 3755
imp 3756 89
imp 3757 89
imp 3728 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3726 3772
imp 3773 89
imp 3721 3774
imp 3775 89
= 3051 338
imp 3777 89
all 3778
imp 3779 89
imp 3780 191
= 1097 298
imp 3782 89
all 3783
imp 3784 89
+ 1511 112
= 3786 1035
= 336 2998
imp 3788 89
all 3789
imp 3790 89
+ 3003 127
= 17 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 3799 89
imp 2995 3800
imp 3801 89
imp 3802 89
imp 252 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 1618
imp 3812 89
imp 3813 89
imp 3096 3814
imp 3815 89
imp 3816 89
imp 3787 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3785 3831
imp 3832 89
imp 3781 3833
imp 3834 89
= 3150 338
imp 3836 89
all 3837
imp 3838 89
imp 3839 216
= 1097 299
imp 3841 89
all 3842
imp 3843 89
= 3786 1476
imp 3811 1692
imp 3846 89
imp 3847 89
imp 3196 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3844 3865
imp 3866 89
imp 3840 3867
imp 3868 89
imp 3835 3869
imp 3776 3870
imp 3716 3871
all 3872
all 3873
= 1455 298
+ 1043 1
= 3876 127
imp 3877 89
all 3878
imp 3879 89
imp 3880 1461
= 128 327
imp 3882 89
all 3883
imp 3884 89
= 1467 1156
v n17
= 169 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 292
all 3892
all 3893
* 2988 5
s 3895
= 297 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 234
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
imp 3894 3910
imp 3911 89
imp 3912 89
imp 252 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 1547
imp 3922 89
imp 3923 89
imp 3886 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3885 3938
imp 3939 89
imp 3881 3940
imp 3941 89
= 3876 335
imp 3943 89
all 3944
imp 3945 89
imp 3946 191
= 336 327
imp 3948 89
all 3949
imp 3950 89
= 1578 1156
imp 3921 1621
imp 3953 89
imp 3954 89
imp 3952 3955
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
imp 3951 3969
imp 3970 89
imp 3947 3971
imp 3972 89
+ 1921 1
= 3974 335
imp 3975 89
all 3976
imp 3977 89
imp 3978 216
= 336 1043
imp 3980 89
all 3981
imp 3982 89
= 1578 1157
s 3887
= 169 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 292
all 3990
all 3991
s 2988
* 3993 5
s 3994
= 297 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 234
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 89
imp 3992 4009
imp 4010 89
imp 4011 89
imp 252 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 1695
imp 4021 89
imp 4022 89
imp 3984 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 3983 4037
imp 4038 89
imp 3979 4039
imp 4040 89
imp 3973 4041
imp 3942 4042
imp 3875 4043
all 4044
all 4045
all 4046
spec 1723 127 2119
spec 4047 112 4048
spec 3874 1 4049
spec 3714 17 4050
spec 3590 5 4051
mp 1908 4052 2119
mp 3471 4053 2119
mp 3449 4054 2119
mp 3424 2119 4055
intro 4056
gen 4057
mp 1910 3399 4058
intro 4059
dne 4060
mp 2031 2119 4061
intro 4062
imp 1648 191
imp 1685 1621
imp 4065 89
imp 4066 89
imp 1650 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 785 4081
imp 4082 89
imp 4064 4083
imp 4084 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 4089 89
all 4090
imp 4091 89
imp 4092 1231
= 113 112
imp 4094 89
all 4095
imp 4096 89
= 1771 375
imp 1820 1288
imp 4099 89
imp 4100 89
imp 1070 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4097 4118
imp 4119 89
imp 4093 4120
imp 4121 89
imp 4092 1461
imp 1070 1823
imp 4124 89
imp 4125 89
imp 4098 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4097 4140
imp 4141 89
imp 4123 4142
imp 4143 89
= 336 127
imp 4145 89
all 4146
imp 4147 89
imp 4148 2772
= 128 127
imp 4150 89
all 4151
imp 4152 89
= 1467 337
imp 1796 2787
imp 4155 89
imp 4156 89
imp 4154 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4153 4171
imp 4172 89
imp 4149 4173
imp 4174 89
imp 4148 191
imp 1796 2446
imp 4177 89
imp 4178 89
imp 4154 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4153 4193
imp 4194 89
imp 4176 4195
imp 4196 89
= 17 1
imp 4197 4198
imp 4175 4199
= 297 234
imp 4201 89
all 4202
imp 4203 89
imp 4204 1461
= 2571 234
imp 4206 89
all 4207
imp 4208 89
= 2576 298
imp 1503 2895
imp 4211 89
imp 4212 89
imp 4210 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4209 4227
imp 4228 89
imp 4205 4229
imp 4230 89
imp 4204 191
imp 1503 2640
imp 4233 89
imp 4234 89
imp 4210 4235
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
imp 4246 89
all 4247
imp 4248 89
imp 4209 4249
imp 4250 89
imp 4232 4251
imp 4252 89
imp 4253 104
imp 4231 4254
all 4255
= 2504 112
imp 4257 89
all 4258
imp 4259 89
imp 4260 1461
= 113 375
imp 4262 89
all 4263
imp 4264 89
= 1771 327
imp 2538 1823
imp 4267 89
imp 4268 89
imp 4266 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4265 4283
imp 4284 89
imp 4261 4285
imp 4286 89
imp 4260 191
imp 2538 1848
imp 4289 89
imp 4290 89
imp 4266 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4265 4305
imp 4306 89
imp 4288 4307
imp 4308 89
imp 4309 104
imp 4287 4310
all 4311
all 4312
spec 1874 17 2119
spec 4313 17 4314
spec 4256 5 4315
spec 4200 51 4316
= 7 127
imp 4318 89
all 4319
imp 4320 89
imp 4321 2772
= 1467 127
imp 1258 2787
imp 4324 89
imp 4325 89
imp 4323 4326
imp 4327 89
imp 4328 89
all 4329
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
imp 853 4340
imp 4341 89
imp 4322 4342
imp 4343 89
subst 4344 112 17 2119 2119
mp 4144 4317 4345
spec 1901 17 2119
mp 4122 4346 4347
refl 5
law 4349
subst 4088 5 51 4348 4350
= 456 51
imp 1642 191
imp 1572 4353
imp 2559 191
imp 2508 4355
all 4356
spec 1760 112 2119
spec 4357 168 4358
spec 4354 1 4359
= 7 335
imp 4361 89
all 4362
imp 4363 89
subst 2733 112 17 2119 2735
spec 92 168 2119
subst 4364 17 112 4365 4366
mp 1906 4360 4367
mp 1972 4368 2119
subst 2315 1 0 4369 2317
add0 51
law 4371
subst 4352 0 1 4370 4372
subst 4087 51 5 4351 4373
refl 8
law 4375
subst 4086 8 51 4374 4376
imp 4364 1231
= 1578 127
imp 1614 1288
imp 4380 89
imp 4381 89
imp 1258 4382
imp 4383 89
imp 4384 89
imp 4379 4385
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
imp 4396 89
all 4397
imp 4398 89
imp 3374 4399
imp 4400 89
imp 4378 4401
imp 4402 89
= 373 193
refl 168
law 4405
subst 4404 17 112 4365 4406
spec 1901 168 2119
subst 4403 168 373 4407 4408
subst 4085 51 8 4377 4409
mp 2031 2119 4410
intro 4411
mp 3366 4063 4412
intro 4413
dne 4414
mp 2031 2119 4415
intro 4416
= 13 0
imp 1460 191
imp 1503 2446
imp 4420 89
imp 4421 89
imp 1468 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 1466 4436
imp 4437 89
imp 4419 4438
imp 4439 89
imp 4440 191
imp 1460 4441
spec 4357 17 4358
spec 4442 5 4443
mp 1765 4444 2119
mp 1844 4445 2119
subst 4088 5 0 4446 4350
= 2 0
= 113 373
imp 4449 89
all 4450
imp 4451 89
imp 853 3382
imp 1460 4453
= 2504 5
imp 4455 89
all 4456
imp 4457 89
imp 108 4458
imp 2508 4459
all 4460
spec 125 373 2119
spec 4461 17 4462
spec 4454 168 4463
mp 1765 4464 2119
spec 102 17 2119
mp 4452 4465 4466
mp 1906 4360 4467
mp 1972 4468 2119
subst 2315 1 0 4469 2317
add0 0
law 4471
subst 4448 0 1 4470 4472
subst 4418 0 5 4447 4473
subst 4086 8 0 4474 4376
= 1644 5
imp 4476 89
all 4477
imp 4478 89
imp 4479 231
= 8 296
imp 4481 89
all 4482
imp 4483 89
= 233 299
imp 1685 412
imp 4486 89
imp 4487 89
imp 4485 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4484 4502
imp 4503 89
imp 4480 4504
imp 4505 89
imp 4479 4506
spec 435 373 2119
spec 4507 168 4508
= 1644 6
imp 4510 89
all 4511
imp 4512 89
imp 3382 4513
spec 175 373 2119
spec 4514 17 4515
mp 1765 4516 2119
mp 1977 4509 4517
subst 4085 0 8 4475 4518
mp 2031 2119 4519
intro 4520
mp 3364 4417 4521
intro 4522
dne 4523
intro 4524
intro 4525
gen 4526
gen 4527
gen 4528
gen 4529
mp 2037 3363 4530
intro 4531
spec 1031 1 2119
= 169 17
imp 4534 89
all 4535
imp 4536 89
imp 4537 1231
= 25 17
imp 4539 89
all 4540
imp 4541 89
= 1033 234
imp 1094 1288
imp 4544 89
imp 4545 89
imp 326 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4542 4563
imp 4564 89
imp 4538 4565
imp 4566 89
* 52 51
= 4568 1
+ 5 0
= 4570 5
+ 17 0
= 4572 17
= 1283 5
imp 4574 4122
imp 1341 4575
imp 1437 4576
imp 1437 4577
imp 4573 4578
+ 112 0
= 4580 112
= 297 378
imp 4582 89
all 4583
imp 4584 89
+ 383 234
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 4593 89
imp 372 4594
imp 4595 89
imp 4596 89
imp 252 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
= 336 378
imp 4606 89
all 4607
imp 4608 89
+ 383 127
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 372 4618
imp 4619 89
imp 4620 89
imp 252 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4148 1231
imp 1538 1288
imp 4631 89
imp 4632 89
imp 1796 4633
imp 4634 89
imp 4635 89
imp 4154 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4153 4650
imp 4651 89
imp 4630 4652
imp 4653 89
imp 1284 4654
imp 1341 4655
imp 4629 4656
imp 4605 4657
imp 4581 4658
all 4659
+ 127 0
= 4661 127
imp 4204 1231
imp 2637 1288
imp 4664 89
imp 4665 89
imp 1503 4666
imp 4667 89
imp 4668 89
imp 4210 4669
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
imp 4680 89
all 4681
imp 4682 89
imp 4209 4683
imp 4684 89
imp 4663 4685
imp 4686 89
imp 1284 4687
imp 1341 4688
imp 365 4689
imp 1258 4690
imp 4662 4691
all 4692
all 4693
= 2504 375
imp 4695 89
all 4696
imp 4697 89
imp 4698 1231
= 1104 375
imp 4700 89
all 4701
imp 4702 89
= 1109 327
imp 1184 1288
imp 4705 89
imp 4706 89
imp 2538 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4703 4724
imp 4725 89
imp 4699 4726
imp 4727 89
imp 1284 4728
imp 403 4729
imp 1094 4730
imp 326 4731
imp 4543 4732
all 4733
all 4734
all 4735
= 1097 337
imp 4737 89
all 4738
imp 4739 89
imp 4740 1102
= 3722 337
imp 4742 89
all 4743
imp 4744 89
= 3727 253
imp 3752 1190
imp 4747 89
imp 4748 89
imp 1147 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4745 4766
imp 4767 89
imp 4741 4768
imp 4769 89
imp 1096 4770
imp 403 4771
imp 1820 4772
imp 1070 4773
imp 4098 4774
all 4775
all 4776
all 4777
all 4778
= 3051 375
imp 4780 89
all 4781
imp 4782 89
imp 4783 1102
= 1104 298
imp 4785 89
all 4786
imp 4787 89
= 1109 1035
imp 3096 1193
imp 4790 89
imp 4791 89
imp 4789 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4788 4806
imp 4807 89
imp 4784 4808
imp 4809 89
imp 1096 4810
imp 403 4811
imp 1094 4812
imp 1796 4813
imp 2375 4814
all 4815
all 4816
all 4817
all 4818
all 4819
spec 1225 5 2119
spec 4820 5 4821
spec 4779 51 4822
spec 4736 0 4823
spec 4694 1 4824
spec 4660 1 4825
spec 4579 51 4826
add0 5
law 4828
mp 4571 4827 4829
mp 987 4830 2119
mp 987 4831 2119
mp 455 4832 2119
* 5 51
* 4834 51
= 4835 1
spec 53 1 2119
= 4835 52
refl 4568
law 4839
subst 4838 52 1 4837 4840
subst 4836 52 1 4837 4841
mp 4569 4833 4842
mp 4567 2119 4843
intro 4844
gen 4845
mp 1030 4533 4846
intro 4847
dne 4848
gen 4849
mp 1902 4532 4850
intro 4851
= 374 301
imp 4853 89
all 4854
imp 4855 89
+ 306 112
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 4864 89
imp 295 4865
imp 4866 89
imp 4867 89
imp 252 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
spec 1031 127 2119
= 127 112
imp 403 89
all 4881
spec 1031 17 2119
= 234 127
= 69 193
imp 4885 89
all 4886
= 59 0
imp 4888 89
spec 198 59 2119
= 0 59
imp 469 2274
spec 189 0 2119
spec 4892 59 4893
= 456 148
imp 4895 89
all 4896
imp 4897 89
imp 469 4898
imp 716 4899
spec 476 5 2119
spec 4900 1 4901
= 374 1513
imp 4903 89
all 4904
imp 4905 89
+ 1518 112
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
imp 4914 89
imp 1510 4915
imp 4916 89
imp 4917 89
imp 252 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 469
spec 1726 375 2119
spec 4927 5 4928
mp 1820 4929 2119
mp 465 4902 4930
= 374 340
imp 4932 89
all 4933
imp 4934 89
+ 345 112
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 89
imp 334 4944
imp 4945 89
imp 4946 89
imp 252 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 469
spec 1726 112 2119
spec 4956 1 4957
mp 403 4958 2119
mp 469 4931 4959
mp 473 4894 4960
= 1 69
refl 59
law 4963
subst 4962 59 0 2119 4964
mp 4891 4961 4965
intro 4966
mp 4889 4890 4967
= 375 234
* 375 193
* 234 193
= 4970 4971
* 337 193
= 4973 4970
= 337 375
imp 4974 4975
* 298 193
= 4977 221
= 298 5
imp 4978 4979
all 4980
spec 229 375 2119
spec 4981 234 4982
spec 4976 1 4983
* 337 1
* 375 1
= 4985 4986
* 337 572
= 4988 1
* 69 375
* 234 69
* 572 337
= 4992 1
= 127 1
* 69 234
* 572 375
= 4996 1
* 17 234
* 5 4998
* 375 572
= 1 5000
= 5000 1
* 5 17
* 234 5003
* 17 112
* 375 5005
= 5006 1
* 234 17
* 5 5008
* 375 112
* 17 5010
= 5011 70
* 1 375
= 4986 5013
spec 66 234 2119
spec 5014 17 5015
refl 5009
law 5017
subst 5012 5008 4998 5016 5018
* 5 234
* 5020 17
* 17 375
* 5022 1
* 17 4986
= 5023 5024
* 148 1
* 112 59
= 5026 5027
all 5028
spec 86 5 2119
spec 5029 234 5030
spec 5025 17 5031
* 234 5
* 5033 17
* 375 17
* 5035 112
* 1 112
= 5036 5037
spec 5014 5 5015
refl 5034
law 5040
subst 5038 5033 5020 5039 5041
= 1 5036
* 5035 1
* 375 70
= 5044 5045
* 337 5
* 5047 1
* 337 59
= 5048 5049
all 5050
spec 86 234 2119
spec 5051 5 5052
spec 5046 17 5053
subst 5043 5034 5004 5054 5041
subst 5007 5034 5021 5042 5055
subst 5007 5021 5009 5032 5056
subst 5007 5009 4999 5019 5057
= 5000 4986
= 478 5037
spec 66 17 2119
spec 5060 5 5061
refl 4991
law 5063
subst 5059 69 5003 5062 5064
subst 5002 5004 4999 5058 5065
subst 5001 4991 4999 5066 5064
* 5003 234
* 5005 1
* 17 478
= 5069 5070
spec 5029 17 5030
spec 5071 234 5072
= 4996 5013
refl 4995
law 5075
subst 5074 69 5003 5062 5076
subst 4997 5068 4999 5073 5077
subst 4997 4999 4991 5067 5078
= 1 4996
= 2504 1478
imp 5081 89
all 5082
imp 5083 89
+ 1483 375
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 1475 5093
imp 5094 89
imp 5095 89
imp 252 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
= 3557 298
= 3876 298
imp 5106 89
all 5107
imp 5108 89
= 234 0
imp 5109 5110
+ 298 1
= 5112 327
imp 5113 89
all 5114
imp 5115 89
+ 1035 112
= 5117 1156
= 336 3071
imp 5119 89
all 5120
imp 5121 89
+ 3076 127
= 17 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5122 5128
imp 5129 89
imp 5130 89
imp 3069 5131
imp 5132 89
imp 5133 89
imp 252 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
* 59 327
= 5143 17
imp 5144 89
imp 403 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 3921 5151
imp 5152 89
imp 5153 89
imp 5118 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5116 5168
imp 5169 89
imp 5111 5170
imp 5171 89
+ 1511 1
= 5173 327
imp 5174 89
all 5175
imp 5176 89
= 375 0
imp 5177 5178
+ 327 1
= 5180 253
imp 5181 89
all 5182
imp 5183 89
+ 1156 112
= 5185 1119
v n18
= 169 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 292
all 5192
all 5193
* 3161 5
s 5195
= 297 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 234
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
imp 5209 89
imp 5194 5210
imp 5211 89
imp 5212 89
imp 252 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 336 3896
imp 5222 89
all 5223
imp 5224 89
+ 3901 127
= 17 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
imp 5233 89
imp 3894 5234
imp 5235 89
imp 5236 89
imp 252 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
* 59 253
= 5246 17
imp 5247 89
imp 403 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 5221 5254
imp 5255 89
imp 5256 89
imp 5186 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5184 5271
imp 5272 89
imp 5179 5273
imp 5274 89
+ 298 234
= 5276 327
= 1097 1159
imp 5278 89
all 5279
imp 5280 89
+ 1164 337
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 89
imp 1155 5290
imp 5291 89
imp 5292 89
imp 252 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
* 478 375
= 5302 127
imp 4876 5303
imp 5104 5304
imp 5301 5305
imp 5277 5306
imp 5275 5307
+ 1476 1
= 5309 253
imp 5310 89
all 5311
imp 5312 89
= 337 0
imp 5313 5314
+ 253 1
= 5316 1035
imp 5317 89
all 5318
imp 5319 89
+ 1119 112
= 5321 1148
v n19
= 169 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 292
all 5328
all 5329
* 3985 5
s 5331
= 297 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 234
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
imp 5345 89
imp 5330 5346
imp 5347 89
imp 5348 89
imp 252 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
= 336 5196
imp 5358 89
all 5359
imp 5360 89
+ 5201 127
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 89
imp 5194 5370
imp 5371 89
imp 5372 89
imp 252 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
* 59 1035
= 5382 17
imp 5383 89
imp 403 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 89
imp 5357 5390
imp 5391 89
imp 5392 89
imp 5322 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5320 5407
imp 5408 89
imp 5315 5409
imp 5410 89
+ 327 375
= 5412 253
= 3051 1122
imp 5414 89
all 5415
imp 5416 89
+ 1127 298
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 1118 5426
imp 5427 89
imp 5428 89
imp 252 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
= 374 1045
imp 5438 89
all 5439
imp 5440 89
+ 1050 112
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5441 5447
imp 5448 89
imp 5449 89
imp 1042 5450
imp 5451 89
imp 5452 89
imp 252 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
= 3485 234
imp 5461 5462
imp 1184 5463
imp 5437 5464
imp 5413 5465
imp 5411 5466
all 5467
+ 1157 1
= 5469 1035
imp 5470 89
all 5471
imp 5472 89
= 298 0
imp 5473 5474
+ 1035 1
= 5476 1156
imp 5477 89
all 5478
imp 5479 89
+ 1148 112
= 5481 1111
v n20
= 169 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 292
all 5488
all 5489
s 5187
* 5491 5
s 5492
= 297 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 234
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
imp 5506 89
imp 5490 5507
imp 5508 89
imp 5509 89
imp 252 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
= 336 5332
imp 5519 89
all 5520
imp 5521 89
+ 5337 127
= 17 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5522 5528
imp 5529 89
imp 5530 89
imp 5330 5531
imp 5532 89
imp 5533 89
imp 252 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
* 59 1156
= 5543 17
imp 5544 89
imp 403 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 5518 5551
imp 5552 89
imp 5553 89
imp 5482 5554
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
imp 5480 5568
imp 5569 89
imp 5475 5570
imp 5571 89
+ 253 337
= 5573 1035
imp 4926 1186
imp 3752 5575
imp 3096 5576
imp 5574 5577
imp 5572 5578
all 5579
all 5580
+ 1120 1
= 5582 1156
imp 5583 89
all 5584
imp 5585 89
= 327 0
imp 5586 5587
+ 1156 1
= 5589 1119
imp 5590 89
all 5591
imp 5592 89
+ 1111 112
= 5594 3062
v n21
= 169 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 292
all 5601
all 5602
s 5323
* 5604 5
s 5605
= 297 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 234
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 89
imp 5603 5620
imp 5621 89
imp 5622 89
imp 252 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
= 336 5493
imp 5632 89
all 5633
imp 5634 89
+ 5498 127
= 17 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 89
imp 5490 5644
imp 5645 89
imp 5646 89
imp 252 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
* 59 1119
= 5656 17
imp 5657 89
imp 403 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 5631 5664
imp 5665 89
imp 5666 89
imp 5595 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5593 5681
imp 5682 89
imp 5588 5683
imp 5684 89
imp 403 5144
imp 5142 5686
imp 3921 5687
imp 5118 5688
imp 5685 5689
all 5690
all 5691
all 5692
+ 2578 1
= 5694 1119
imp 5695 89
all 5696
imp 5697 89
imp 5698 1102
+ 1119 1
= 5700 1148
imp 5701 89
all 5702
imp 5703 89
+ 3062 112
= 5705 3887
v n22
= 169 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 292
all 5712
all 5713
s 5483
* 5715 5
s 5716
= 297 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 234
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 89
imp 5714 5731
imp 5732 89
imp 5733 89
imp 252 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
= 336 5606
imp 5743 89
all 5744
imp 5745 89
+ 5611 127
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5603 5755
imp 5756 89
imp 5757 89
imp 252 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 1190
imp 5767 89
imp 5768 89
imp 5742 5769
imp 5770 89
imp 5771 89
imp 5706 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5704 5786
imp 5787 89
imp 5699 5788
imp 5789 89
imp 5245 1443
imp 5221 5791
imp 5186 5792
imp 5790 5793
all 5794
all 5795
all 5796
all 5797
+ 2988 1
= 5799 375
imp 5800 89
all 5801
imp 5802 89
imp 5803 1102
= 1104 1111
imp 5805 89
all 5806
imp 5807 89
= 1109 5187
v n23
= 169 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 292
all 5815
all 5816
s 5596
* 5818 5
s 5819
= 297 5820
imp 5821 89
all 5822
imp 5823 89
* 1 5820
+ 5825 234
= 17 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5824 5831
imp 5832 89
imp 5833 89
imp 5817 5834
imp 5835 89
imp 5836 89
imp 252 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 1193
imp 5846 89
imp 5847 89
imp 5809 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5808 5862
imp 5863 89
imp 5804 5864
imp 5865 89
= 1033 1148
imp 5357 1444
imp 5867 5868
imp 5866 5869
all 5870
all 5871
all 5872
all 5873
all 5874
spec 1453 298 2119
spec 5875 337 5876
spec 5798 234 5877
spec 5693 127 5878
spec 5581 112 5879
spec 5468 17 5880
spec 5308 5 5881
mp 5172 5882 2119
mp 5105 5883 2119
mp 5104 5884 2119
mp 1796 5885 2119
mp 365 5886 2119
subst 5080 4995 112 5887 5076
subst 4994 4995 4991 5079 5888
imp 5109 5178
imp 5142 5251
imp 5891 89
imp 5892 89
imp 3921 5893
imp 5894 89
imp 5895 89
imp 5118 5896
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
imp 5116 5910
imp 5911 89
imp 5890 5912
imp 5913 89
imp 5177 5314
imp 5245 5387
imp 5916 89
imp 5917 89
imp 5221 5918
imp 5919 89
imp 5920 89
imp 5186 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5184 5935
imp 5936 89
imp 5915 5937
imp 5938 89
* 478 337
= 5940 127
imp 4876 5941
imp 5104 5942
imp 5301 5943
imp 5277 5944
imp 5939 5945
imp 5313 5474
imp 5381 5548
imp 5948 89
imp 5949 89
imp 5357 5950
imp 5951 89
imp 5952 89
imp 5322 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5320 5967
imp 5968 89
imp 5947 5969
imp 5970 89
= 1185 234
imp 5461 5972
imp 1184 5973
imp 5437 5974
imp 5413 5975
imp 5971 5976
all 5977
imp 5473 5587
imp 5542 5661
imp 5980 89
imp 5981 89
imp 5518 5982
imp 5983 89
imp 5984 89
imp 5482 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5480 5999
imp 6000 89
imp 5979 6001
imp 6002 89
imp 4926 5144
imp 3752 6004
imp 3096 6005
imp 5574 6006
imp 6003 6007
all 6008
all 6009
= 253 0
imp 5586 6011
* 59 1148
= 6013 17
imp 6014 89
imp 403 6015
imp 6016 89
imp 6017 89
imp 5655 6018
imp 6019 89
imp 6020 89
imp 5631 6021
imp 6022 89
imp 6023 89
imp 5595 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 5593 6038
imp 6039 89
imp 6012 6040
imp 6041 89
imp 403 5247
imp 5142 6043
imp 3921 6044
imp 5118 6045
imp 6042 6046
all 6047
all 6048
all 6049
spec 5798 375 5877
spec 6050 127 6051
spec 6010 112 6052
spec 5978 17 6053
spec 5946 5 6054
mp 5914 6055 2119
mp 5105 6056 2119
mp 5104 6057 2119
mp 1796 6058 2119
mp 365 6059 2119
subst 4993 112 4991 5889 6060
* 5 5022
= 1 4992
* 5003 375
spec 5071 375 5072
* 1 337
= 4992 6066
refl 4990
law 6068
subst 6067 69 5003 5062 6069
subst 4993 6064 6062 6065 6070
subst 6063 4990 6062 6071 6069
* 375 5003
* 337 5005
= 6074 1
* 5 5035
* 337 112
* 17 6077
= 6078 70
= 4985 6066
spec 66 375 2119
spec 6080 17 6081
refl 6076
law 6083
subst 6079 5035 5022 6082 6084
* 5 375
* 6086 17
* 17 337
* 6088 1
* 17 4985
= 6089 6090
spec 5029 375 5030
spec 6091 17 6092
* 375 5
* 6094 17
* 337 17
* 6096 112
= 6097 5037
spec 6080 5 6081
refl 6095
law 6100
subst 6098 6094 6086 6099 6101
= 1 6097
* 6096 1
* 337 70
= 6104 6105
* 298 5
* 6107 1
* 298 59
= 6108 6109
all 6110
spec 86 375 2119
spec 6111 5 6112
spec 6106 17 6113
subst 6103 6095 6073 6114 6101
subst 6075 6095 6087 6102 6115
subst 6075 6087 6076 6093 6116
subst 6075 6076 6062 6085 6117
= 4988 4985
* 375 69
refl 6120
law 6121
subst 6119 69 5003 5062 6122
subst 4989 6073 6062 6118 6123
subst 4989 6062 4990 6072 6124
subst 4989 4990 4991 6061 6125
subst 4987 69 193 2119 6126
mp 4972 4984 6127
mp 4969 2119 6128
intro 6129
gen 6130
mp 4887 4968 6131
intro 6132
dne 6133
mp 4884 2119 6134
intro 6135
gen 6136
mp 4882 4883 6137
intro 6138
dne 6139
mp 4880 2119 6140
intro 6141
gen 6142
mp 4878 4879 6143
intro 6144
dne 6145
mp 3365 2119 6146
intro 6147
gen 6148
mp 4878 4879 6149
intro 6150
dne 6151
mp 37 2119 6152
intro 6153
gen 6154
mp 1769 3391 6155
intro 6156
dne 6157
mp 104 2119 6158
intro 6159
spec 4442 1 4443
mp 1765 6161 2119
mp 1869 6162 2119
subst 2315 1 0 6163 2317
subst 4198 0 1 6164 4446
mp 104 2119 6165
intro 6166
mp 3364 6160 6167
intro 6168
dne 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
gen 6175
mp 1875 4852 6176
intro 6177
mp 1732 2119 2119
intro 6179
intro 6180
mp 1755 2119 6181
intro 6182
dne 6183
mp 1731 6184 2119
intro 6185
intro 6186
gen 6187
gen 6188
gen 6189
mp 1761 6178 6190
intro 6191
imp 1368 469
all 6193
imp 1726 6194
all 6195
imp 1341 469
all 6197
ind 1726
spec 1343 1 2119
mp 1341 6200 2119
subst 2315 1 51 6201 2317
spec 460 0 2119
subst 469 51 1 6202 6203
intro 6204
gen 6205
mp 6198 6199 6206
= 169 338
imp 6208 89
all 6209
imp 6210 89
imp 6211 292
all 6212
all 6213
* 1643 5
s 6215
= 374 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 112
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
imp 6229 89
imp 6214 6230
imp 6231 89
imp 6232 89
imp 252 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
= 5 527
imp 6242 89
imp 403 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6241 6248
spec 1412 5 2119
spec 6249 1 6250
mp 1368 6251 2119
subst 4088 5 1403 2119 4350
= 456 373
imp 6254 89
all 6255
imp 6256 89
= 456 335
imp 6258 89
all 6259
imp 6260 89
= 456 786
imp 6262 89
all 6263
imp 6264 89
imp 469 6265
imp 6261 6266
spec 476 168 2119
spec 6267 1 6268
spec 460 17 2119
mp 6257 6269 6270
imp 403 469
spec 6272 1 2119
mp 1402 6273 2119
mp 469 6271 6274
subst 469 1403 5 6253 6275
intro 6276
mp 1404 2119 2119
intro 6278
intro 6279
mp 1406 2119 6280
intro 6281
dne 6282
mp 1404 6277 6283
intro 6284
mp 1402 2119 2119
intro 6286
intro 6287
mp 1406 2119 6288
intro 6289
dne 6290
mp 1402 6285 6291
intro 6292
mp 1407 6293 2119
mp 465 2119 6294
intro 6295
gen 6296
mp 1409 6252 6297
intro 6298
dne 6299
intro 6300
gen 6301
intro 6302
gen 6303
mp 6196 6207 6304
mp 1727 6192 6305
intro 6306
imp 3549 2695
imp 2951 2708
imp 6309 89
imp 6310 89
imp 2613 6311
imp 6312 89
imp 6313 89
imp 3556 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 3555 6328
imp 6329 89
imp 6308 6330
imp 6331 89
+ 112 17
= 6333 0
imp 3680 6334
+ 337 375
* 59 6336
= 6337 17
imp 6338 89
imp 403 6339
imp 6340 89
imp 6341 89
imp 3652 6342
imp 6343 89
imp 6344 89
imp 3023 6345
imp 6346 89
imp 6347 89
imp 3686 6348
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
imp 3685 6362
imp 6363 89
imp 6335 6364
imp 6365 89
imp 3839 2247
+ 298 337
* 59 6368
= 6369 17
imp 6370 89
imp 403 6371
imp 6372 89
imp 6373 89
imp 3811 6374
imp 6375 89
imp 6376 89
imp 3196 6377
imp 6378 89
imp 6379 89
imp 3845 6380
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
imp 3844 6394
imp 6395 89
imp 6367 6396
imp 6397 89
* 296 1
* 377 6399
* 6400 233
* 338 17
= 6401 6402
* 299 112
s 6404
+ 6405 1
= 6406 3270
imp 6407 89
all 6408
imp 6409 89
+ 3275 6404
= 17 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6410 6416
imp 6417 89
imp 6418 89
imp 3268 6419
imp 6420 89
imp 6421 89
imp 252 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
* 1043 127
s 6431
+ 6432 1
= 6433 1923
imp 6434 89
all 6435
imp 6436 89
+ 1928 6431
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 1920 6446
imp 6447 89
imp 6448 89
imp 252 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
* 1511 234
s 6458
+ 6459 1
= 6460 1589
imp 6461 89
all 6462
imp 6463 89
+ 1594 6458
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 1586 6473
imp 6474 89
imp 6475 89
imp 252 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
+ 376 296
= 6485 338
+ 338 376
= 6487 299
* 1476 375
s 6489
+ 6490 1
= 6491 1660
imp 6492 89
all 6493
imp 6494 89
+ 1665 6489
= 17 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
imp 6503 89
imp 1657 6504
imp 6505 89
imp 6506 89
imp 252 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
= 374 1923
imp 6516 89
all 6517
imp 6518 89
+ 1928 112
= 17 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
imp 6527 89
imp 1920 6528
imp 6529 89
imp 6530 89
imp 252 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
* 6402 1
* 6540 1686
= 6541 6404
= 3974 299
imp 6543 89
all 6544
imp 6545 89
= 1686 0
imp 6546 6547
= 3051 1043
imp 6549 89
all 6550
imp 6551 89
+ 1476 112
= 6553 1157
= 336 3171
imp 6555 89
all 6556
imp 6557 89
+ 3176 127
= 17 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 89
imp 3168 6567
imp 6568 89
imp 6569 89
imp 252 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
+ 327 298
* 59 6579
= 6580 17
imp 6581 89
imp 403 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 4020 6588
imp 6589 89
imp 6590 89
imp 6554 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6552 6605
imp 6606 89
imp 6548 6607
imp 6608 89
imp 6542 6609
imp 6539 6610
imp 6484 6611
imp 6515 6612
imp 6488 6613
+ 299 338
= 6615 1043
* 1157 337
s 6617
+ 6618 1
= 6619 2588
imp 6620 89
all 6621
imp 6622 89
+ 2593 6617
= 17 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
imp 6631 89
imp 2585 6632
imp 6633 89
imp 6634 89
imp 252 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
= 374 1589
imp 6644 89
all 6645
imp 6646 89
+ 1594 112
= 17 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6647 6653
imp 6654 89
imp 6655 89
imp 1586 6656
imp 6657 89
imp 6658 89
imp 252 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
= 2703 6431
+ 1587 1
= 6669 1043
imp 6670 89
all 6671
imp 6672 89
= 2702 0
imp 6673 6674
= 3876 1511
imp 6676 89
all 6677
imp 6678 89
+ 1157 112
= 6680 1120
= 169 5491
imp 6682 89
all 6683
imp 6684 89
imp 6685 292
all 6686
all 6687
s 3161
* 6689 5
s 6690
= 297 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 234
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
imp 6704 89
imp 6688 6705
imp 6706 89
imp 6707 89
imp 252 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 336 3995
imp 6717 89
all 6718
imp 6719 89
+ 4000 127
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6720 6726
imp 6727 89
imp 6728 89
imp 3992 6729
imp 6730 89
imp 6731 89
imp 252 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
+ 253 327
* 59 6741
= 6742 17
imp 6743 89
imp 403 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
imp 6716 6750
imp 6751 89
imp 6752 89
imp 6681 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6679 6767
imp 6768 89
imp 6675 6769
imp 6770 89
imp 6668 6771
imp 6667 6772
imp 2951 6773
imp 6643 6774
imp 6616 6775
all 6776
+ 1043 299
= 6778 1511
= 374 1660
imp 6780 89
all 6781
imp 6782 89
+ 1665 112
= 17 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
imp 6791 89
imp 1657 6792
imp 6793 89
imp 6794 89
imp 252 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
+ 1658 1
= 6804 1511
imp 6805 89
all 6806
imp 6807 89
= 6336 0
imp 6808 6809
= 5173 1476
imp 6811 89
all 6812
imp 6813 89
+ 1120 112
= 6815 2578
= 169 5604
imp 6817 89
all 6818
imp 6819 89
imp 6820 292
all 6821
all 6822
s 3985
* 6824 5
s 6825
= 297 6826
imp 6827 89
all 6828
imp 6829 89
* 1 6826
+ 6831 234
= 17 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6830 6837
imp 6838 89
imp 6839 89
imp 6823 6840
imp 6841 89
imp 6842 89
imp 252 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
= 336 6691
imp 6852 89
all 6853
imp 6854 89
+ 6696 127
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 6863 89
imp 6688 6864
imp 6865 89
imp 6866 89
imp 252 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
+ 1035 253
* 59 6876
= 6877 17
imp 6878 89
imp 403 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6884 89
imp 6851 6885
imp 6886 89
imp 6887 89
imp 6816 6888
imp 6889 89
imp 6890 89
all 6891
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
imp 6814 6902
imp 6903 89
imp 6810 6904
imp 6905 89
imp 6338 6906
imp 6803 6907
imp 3652 6908
imp 3023 6909
imp 6779 6910
all 6911
all 6912
+ 2586 1
= 6914 1476
imp 6915 89
all 6916
imp 6917 89
= 6368 0
imp 6918 6919
= 5309 1157
imp 6921 89
all 6922
imp 6923 89
+ 2578 112
= 6925 2988
= 169 5715
imp 6927 89
all 6928
imp 6929 89
imp 6930 292
all 6931
all 6932
s 5491
* 6934 5
s 6935
= 297 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 234
= 17 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 89
imp 6933 6950
imp 6951 89
imp 6952 89
imp 252 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
= 336 6826
imp 6962 89
all 6963
imp 6964 89
+ 6831 127
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 89
imp 6823 6974
imp 6975 89
imp 6976 89
imp 252 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
+ 1156 1035
* 59 6986
= 6987 17
imp 6988 89
imp 403 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
imp 6994 89
imp 6961 6995
imp 6996 89
imp 6997 89
imp 6926 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 6924 7012
imp 7013 89
imp 6920 7014
imp 7015 89
imp 6370 7016
imp 403 7017
imp 3811 7018
imp 3196 7019
imp 3845 7020
all 7021
all 7022
all 7023
+ 2996 1
= 7025 1157
imp 7026 89
all 7027
imp 7028 89
imp 7029 1102
= 5469 1120
imp 7031 89
all 7032
imp 7033 89
+ 2988 112
= 7035 3161
= 169 5818
imp 7037 89
all 7038
imp 7039 89
imp 7040 292
all 7041
all 7042
s 5604
* 7044 5
s 7045
= 297 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 234
= 17 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
imp 7059 89
imp 7043 7060
imp 7061 89
imp 7062 89
imp 252 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
= 336 6936
imp 7072 89
all 7073
imp 7074 89
+ 6941 127
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
imp 6933 7084
imp 7085 89
imp 7086 89
imp 252 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 1190
imp 7096 89
imp 7097 89
imp 7071 7098
imp 7099 89
imp 7100 89
imp 7036 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7034 7115
imp 7116 89
imp 7030 7117
imp 7118 89
imp 1096 7119
imp 403 7120
imp 6578 7121
imp 4020 7122
imp 6554 7123
all 7124
all 7125
all 7126
all 7127
= 1033 1120
+ 3169 1
= 7130 375
imp 7131 89
all 7132
imp 7133 89
imp 7134 1102
= 1104 2578
imp 7136 89
all 7137
imp 7138 89
= 1109 3985
s 5707
= 169 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 292
all 7146
all 7147
s 5715
* 7149 5
s 7150
= 297 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 234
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
imp 252 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 1193
imp 7177 89
imp 7178 89
imp 7140 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7139 7193
imp 7194 89
imp 7135 7195
imp 7196 89
imp 1096 7197
imp 403 7198
imp 1094 7199
imp 6716 7200
imp 7129 7201
all 7202
all 7203
all 7204
all 7205
all 7206
spec 1225 338 2119
spec 7207 376 7208
spec 7128 233 7209
spec 7024 296 7210
spec 6913 6402 7211
spec 6777 377 7212
spec 6614 6399 7213
= 6487 1
+ 376 234
s 7216
+ 338 375
s 7218
= 7219 193
refl 7217
law 7221
subst 7220 7216 337 2119 7222
+ 234 375
+ 51 7224
+ 51 7225
= 1 7219
= 7219 1
+ 7225 51
+ 375 337
+ 51 7230
+ 7231 51
= 7232 1
+ 7224 51
+ 51 7234
+ 7230 51
+ 51 7236
= 7237 456
= 7236 1
+ 51 375
+ 234 7240
+ 375 456
+ 51 1104
= 7242 7243
+ 337 8
+ 5 3722
= 7245 7246
all 7247
spec 34 234 2119
spec 7248 51 7249
spec 7244 375 7250
+ 375 51
+ 234 7252
+ 337 51
+ 375 7254
= 7255 1104
+ 1 337
= 3722 7257
spec 15 375 2119
spec 7258 51 7259
refl 7253
law 7261
subst 7256 7252 7240 7260 7262
+ 7230 1
+ 375 3722
= 7264 7265
+ 337 5
+ 7267 1
= 7268 7245
all 7269
spec 23 234 2119
spec 7270 375 7271
spec 7266 51 7272
subst 7239 7253 7241 7263 7273
subst 7239 7241 7225 7251 7274
refl 7235
law 7276
subst 7238 7234 7225 7275 7277
+ 7231 1
+ 51 7264
= 7279 7280
+ 51 5
+ 7282 1
+ 51 8
= 7283 7284
all 7285
spec 23 51 2119
spec 7286 7224 7287
spec 7281 51 7288
subst 7233 7235 7226 7278 7289
s 7225
= 1 7232
+ 7225 0
s 7293
+ 7231 0
s 7295
= 7296 193
add0 7225
law 7298
refl 7294
law 7300
subst 7297 7293 7225 7299 7301
addS 7225 0
law 7303
subst 7233 7294 7291 7302 7304
refl 7229
law 7306
subst 7292 7229 7291 7305 7307
= 7218 1
+ 7240 234
+ 51 337
+ 7311 375
= 7312 1
+ 51 2702
+ 51 6336
= 7315 456
spec 7258 234 7259
refl 7314
law 7318
subst 7316 2702 7224 7317 7319
+ 7311 1
+ 51 3722
= 7321 7322
spec 7286 375 7287
spec 7323 234 7324
subst 7313 7314 7225 7320 7325
+ 1 375
= 7218 7327
= 338 1
= 1 7254
= 7254 1
+ 375 0
s 7332
+ 337 0
s 7334
= 7335 193
add0 375
law 7337
refl 7333
law 7339
subst 7336 7332 375 7338 7340
addS 375 0
law 7342
subst 7331 7333 376 7341 7343
refl 7252
law 7345
subst 7330 7252 376 7344 7346
subst 7329 7252 7240 7260 7347
refl 7216
law 7349
subst 7328 376 7240 7348 7350
subst 7309 7310 7225 7326 7351
subst 7220 7216 7225 7352 7222
subst 7228 7291 7229 7308 7353
subst 7228 7229 7226 7290 7354
subst 7227 7217 7226 7355 7222
+ 51 234
+ 7240 7357
+ 7311 7240
= 7359 1
+ 375 7357
+ 51 7361
+ 337 7240
+ 51 7363
= 7364 456
= 7363 1
+ 337 456
= 7367 7322
+ 298 8
+ 5 5112
= 7369 7370
all 7371
spec 34 375 2119
spec 7372 51 7373
spec 7368 234 7374
subst 7366 7314 7225 7320 7375
refl 7362
law 7377
subst 7365 7361 7225 7376 7378
spec 7323 7357 7324
subst 7360 7362 7226 7379 7380
+ 7240 296
+ 7311 376
= 7383 7321
= 376 1
+ 234 51
= 1104 7327
spec 15 234 2119
spec 7387 51 7388
= 1 7252
= 7252 1
+ 234 0
s 7392
= 7333 193
add0 234
law 7395
refl 7393
law 7397
subst 7394 7392 234 7396 7398
addS 234 0
law 7400
subst 7391 7393 296 7399 7401
refl 7386
law 7403
subst 7390 7386 296 7402 7404
subst 7385 7386 7357 7389 7405
refl 7382
law 7407
subst 7384 296 7357 7406 7408
+ 1 376
= 6487 7410
refl 6485
law 7412
subst 7411 376 7240 7348 7413
subst 7215 7382 7358 7409 7414
subst 7215 7358 7226 7381 7415
subst 7215 7226 7217 7356 7416
subst 7215 7217 338 7223 7417
mp 6486 7214 7418
= 374 1478
imp 7420 89
all 7421
imp 7422 89
+ 1483 112
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
imp 1475 7432
imp 7433 89
imp 7434 89
imp 252 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
* 1476 112
s 7444
+ 7445 1
= 7446 1660
imp 7447 89
all 7448
imp 7449 89
+ 1665 7444
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 89
imp 1657 7459
imp 7460 89
imp 7461 89
imp 252 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7443 7470
spec 1027 337 2119
spec 7471 17 7472
mp 1796 7473 2119
mp 6484 7419 7474
* 1511 112
s 7476
+ 7477 1
= 7478 1589
imp 7479 89
all 7480
imp 7481 89
+ 1594 7476
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 89
imp 1586 7491
imp 7492 89
imp 7493 89
imp 252 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 4926 7502
spec 1027 375 2119
spec 7503 5 7504
mp 1820 7505 2119
mp 6457 7475 7506
* 1043 112
s 7508
+ 7509 1
= 7510 1923
imp 7511 89
all 7512
imp 7513 89
+ 1928 7508
= 17 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
imp 1920 7523
imp 7524 89
imp 7525 89
imp 252 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 5461 7534
spec 1027 234 2119
spec 7535 1 7536
mp 4876 7537 2119
mp 6430 7507 7538
* 6402 377
* 7540 1686
= 7541 1
* 5 6399
* 7543 127
* 376 7544
* 377 1
* 7546 112
* 296 7547
+ 7545 7548
* 17 377
* 7550 234
* 338 7551
* 6402 5
* 7553 127
* 376 7554
+ 7552 7555
= 7556 1
* 376 17
* 296 17
+ 7558 7559
* 338 112
* 376 112
+ 7561 7562
* 193 112
= 7563 7564
= 1 298
= 1 7218
subst 7567 7216 337 2119 7350
refl 337
law 7569
subst 7566 337 7216 7568 7570
= 7563 1
+ 4998 5022
+ 17 7573
+ 17 7574
* 7217 17
* 7219 112
= 1 7577
= 7577 1
* 7226 17
+ 51 7231
* 7581 112
= 7582 1
* 51 17
* 7225 17
+ 7584 7585
* 51 112
* 7231 112
+ 7587 7588
= 7589 1
+ 17 7585
+ 112 7588
= 7592 113
= 7588 1
* 7224 17
+ 7584 7595
* 7230 112
+ 7587 7597
= 7598 1
+ 17 7595
+ 112 7597
= 7601 113
= 7597 1
+ 5008 5035
+ 5010 6077
= 7605 1
+ 4998 5035
* 112 375
+ 7608 6077
+ 7608 1
= 7609 7610
refl 7607
law 7612
subst 7611 5035 5022 6082 7613
+ 1 6077
= 7605 7615
refl 7604
law 7617
subst 7616 5008 4998 5016 7618
subst 7606 7607 7573 7614 7619
* 7230 1
+ 4986 4985
= 7621 7622
* 7267 1
+ 4985 59
= 7624 7625
all 7626
spec 80 234 2119
spec 7627 375 7628
spec 7623 17 7629
subst 7603 7604 7573 7620 7630
refl 7600
law 7632
subst 7602 7595 7573 7631 7633
+ 1 7597
= 7598 7635
spec 56 17 2119
refl 7596
law 7638
subst 7636 7584 17 7637 7639
subst 7599 7600 7574 7634 7640
* 7231 1
+ 55 7621
= 7642 7643
* 7282 1
+ 55 59
= 7645 7646
all 7647
spec 80 51 2119
spec 7648 7224 7649
spec 7644 17 7650
subst 7594 7596 7574 7641 7651
refl 7591
law 7653
subst 7593 7585 7574 7652 7654
+ 1 7588
= 7589 7656
refl 7586
law 7658
subst 7657 7584 17 7637 7659
subst 7590 7591 7575 7655 7660
* 7581 1
+ 55 7642
= 7662 7663
spec 7648 7225 7649
spec 7664 17 7665
subst 7583 7586 7575 7661 7666
= 7577 5037
refl 7576
law 7669
subst 7668 7217 7226 7355 7670
subst 7579 7580 7575 7667 7671
subst 7578 7576 7575 7672 7670
+ 17 5022
+ 17 4998
+ 7674 7675
* 112 337
+ 112 7677
+ 112 7608
+ 7678 7679
= 7680 1
+ 5022 7675
+ 17 7682
+ 7677 7679
+ 112 7684
= 7685 113
= 7684 1
+ 5022 4998
+ 17 7688
+ 7677 7608
+ 112 7690
= 7691 113
+ 7677 1
+ 1 7677
= 7693 7694
spec 15 5022 2119
spec 7695 4998 7696
refl 7689
law 7698
subst 7692 7688 7573 7697 7699
+ 7677 113
+ 112 7693
= 7701 7702
* 127 298
+ 7704 8
+ 7704 1
+ 5 7706
= 7705 7707
all 7708
spec 34 5022 2119
spec 7709 17 7710
spec 7703 4998 7711
subst 7687 7689 7574 7700 7712
refl 7683
law 7714
subst 7686 7682 7574 7713 7715
+ 7678 1
= 7717 7702
+ 127 5
+ 7719 1
+ 127 8
= 7720 7721
all 7722
spec 23 17 2119
spec 7723 5022 7724
spec 7718 7675 7725
subst 7681 7683 7575 7716 7726
+ 7674 7559
+ 7678 7562
= 7729 7717
= 7562 1
* 7357 17
* 7240 112
= 7733 1
+ 7584 5008
+ 7587 5010
= 7736 1
+ 17 5008
+ 112 5010
= 7739 113
refl 7738
law 7741
subst 7740 5008 4998 5016 7742
+ 1 5010
= 7736 7744
refl 7735
law 7746
subst 7745 7584 17 7637 7747
subst 7737 7738 7675 7743 7748
* 7240 1
+ 55 4986
= 7750 7751
spec 7648 234 7649
spec 7752 17 7753
subst 7734 7735 7675 7749 7754
= 7562 5037
refl 7559
law 7757
subst 7756 296 7357 7406 7758
subst 7731 7732 7675 7755 7759
refl 7728
law 7761
subst 7730 7559 7675 7760 7762
+ 1 7562
= 7563 7764
= 7561 1
* 7240 17
* 7311 112
= 7768 1
+ 7584 5035
+ 7587 6077
= 7771 1
+ 17 5035
+ 112 6077
= 7774 113
refl 7773
law 7776
subst 7775 5035 5022 6082 7777
= 7771 7615
refl 7770
law 7780
subst 7779 7584 17 7637 7781
subst 7772 7773 7674 7778 7782
* 7311 1
+ 55 4985
= 7784 7785
spec 7648 375 7649
spec 7786 17 7787
subst 7769 7770 7674 7783 7788
= 7561 5037
refl 7558
law 7791
subst 7790 376 7240 7348 7792
subst 7766 7767 7674 7789 7793
refl 7560
law 7795
subst 7765 7558 7674 7794 7796
subst 7572 7728 7676 7763 7797
subst 7572 7676 7575 7727 7798
subst 7572 7575 7576 7673 7799
subst 7565 7216 337 7571 7800
* 338 1
+ 7802 7555
= 7803 7563
= 1 7551
+ 375 296
= 7806 337
imp 3720 1102
imp 3096 4749
imp 7809 89
imp 7810 89
imp 3728 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 3726 7825
imp 7826 89
imp 7808 7827
imp 7828 89
+ 337 376
= 7830 298
* 70 234
= 7832 112
imp 6539 7833
imp 1796 7834
imp 5104 7835
imp 7831 7836
imp 5172 7837
+ 298 338
= 7839 327
= 2779 127
imp 6667 7841
imp 2637 7842
imp 5301 7843
imp 7840 7844
imp 5275 7845
all 7846
+ 327 299
= 7848 253
imp 6803 3486
imp 1184 7850
imp 1147 7851
imp 7849 7852
imp 5411 7853
all 7854
all 7855
imp 403 1186
imp 3752 7857
imp 3096 7858
imp 3728 7859
imp 5572 7860
all 7861
all 7862
all 7863
imp 5586 1102
imp 5655 1190
imp 7866 89
imp 7867 89
imp 5631 7868
imp 7869 89
imp 7870 89
imp 5595 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 5593 7885
imp 7886 89
imp 7865 7887
imp 7888 89
imp 5142 1443
imp 3921 7890
imp 5118 7891
imp 7889 7892
all 7893
all 7894
all 7895
all 7896
= 5694 375
imp 7898 89
all 7899
imp 7900 89
imp 7901 1102
= 1104 1148
imp 7903 89
all 7904
imp 7905 89
= 1109 3887
imp 5742 1193
imp 7908 89
imp 7909 89
imp 7907 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7906 7924
imp 7925 89
imp 7902 7926
imp 7927 89
= 1033 1119
imp 5221 1444
imp 7929 7930
imp 7928 7931
all 7932
all 7933
all 7934
all 7935
all 7936
spec 1453 337 2119
spec 7937 375 7938
spec 7897 127 7939
spec 7864 296 7940
spec 7856 17 7941
spec 7847 5 7942
spec 7838 6399 7943
mp 7829 7944 2119
= 7830 1
subst 7567 7216 7225 7352 7350
= 7830 3722
refl 7806
law 7949
subst 7948 296 7357 7406 7950
subst 7946 7361 7225 7376 7951
subst 7946 7225 7216 7947 7952
subst 7946 7216 337 2119 7953
mp 7807 7945 7954
mp 1796 7955 2119
mp 1820 7956 2119
mp 6430 7957 7538
refl 7544
law 7959
subst 7805 7544 17 7958 7960
* 376 1
+ 7561 7962
= 7963 7563
= 1 7554
= 7216 337
imp 3780 3478
imp 3811 3490
imp 7968 89
imp 7969 89
imp 3096 7970
imp 7971 89
imp 7972 89
imp 3787 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 3785 7987
imp 7988 89
imp 7967 7989
imp 7990 89
= 3876 299
imp 7992 89
all 7993
imp 7994 89
imp 7995 1102
= 3051 327
imp 7997 89
all 7998
imp 7999 89
= 6553 1156
imp 6578 1190
imp 8002 89
imp 8003 89
imp 3921 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8000 8021
imp 8022 89
imp 7996 8023
imp 8024 89
= 7218 298
* 6540 127
= 8027 112
imp 5461 8028
imp 6484 8029
imp 5104 8030
imp 8026 8031
imp 8025 8032
= 5173 1043
imp 8034 89
all 8035
imp 8036 89
imp 8037 5110
= 3876 253
imp 8039 89
all 8040
imp 8041 89
= 6680 1119
imp 6740 5148
imp 8044 89
imp 8045 89
imp 5221 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8042 8063
imp 8064 89
imp 8038 8065
imp 8066 89
+ 299 337
= 8068 327
= 1539 127
imp 4926 8070
imp 2951 8071
imp 5301 8072
imp 8069 8073
imp 8067 8074
all 8075
= 5309 1511
imp 8077 89
all 8078
imp 8079 89
imp 8080 5178
= 5173 1035
imp 8082 89
all 8083
imp 8084 89
= 6815 1148
imp 6875 5251
imp 8087 89
imp 8088 89
imp 5357 8089
imp 8090 89
imp 8091 89
imp 8086 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8085 8106
imp 8107 89
imp 8081 8108
imp 8109 89
+ 1043 298
= 8111 253
imp 7443 2780
imp 3652 8113
imp 1147 8114
imp 8112 8115
imp 8110 8116
all 8117
all 8118
= 5469 1476
imp 8120 89
all 8121
imp 8122 89
imp 8123 5314
= 5309 1156
imp 8125 89
all 8126
imp 8127 89
= 6925 1111
imp 6985 5387
imp 8130 89
imp 8131 89
imp 5518 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8128 8149
imp 8150 89
imp 8124 8151
imp 8152 89
imp 403 3486
imp 3811 8154
imp 3096 8155
imp 3787 8156
imp 8153 8157
all 8158
all 8159
all 8160
= 5582 1157
imp 8162 89
all 8163
imp 8164 89
imp 8165 1102
= 5469 1119
imp 8167 89
all 8168
imp 8169 89
= 7035 3062
imp 5631 7098
imp 8172 89
imp 8173 89
imp 8171 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8170 8188
imp 8189 89
imp 8166 8190
imp 8191 89
imp 6578 1443
imp 3921 8193
imp 8001 8194
imp 8192 8195
all 8196
all 8197
all 8198
all 8199
spec 7937 376 7938
spec 8200 112 8201
spec 8161 234 8202
spec 8119 17 8203
spec 8076 377 8204
spec 8033 1 8205
mp 7991 8206 2119
mp 7966 8207 2119
mp 1796 8208 2119
mp 6457 8209 7506
mp 4876 8210 2119
refl 7547
law 8212
subst 7965 7547 17 8211 8213
subst 7964 17 7547 8214 7796
subst 7804 17 7544 7961 8215
subst 7557 7560 6402 7801 8216
* 5 112
* 1 8218
* 112 234
* 5 8220
* 1 8221
* 234 375
* 112 8223
* 5 8224
* 1 8225
* 5 7608
* 1 8227
* 5 127
* 1 8229
* 127 234
* 5 8231
* 1 8232
* 127 8223
* 5 8234
* 1 8235
* 127 375
* 5 8237
* 1 8238
+ 8236 8239
+ 8233 8240
+ 8230 8241
+ 8228 8242
+ 8226 8243
+ 8222 8244
+ 8219 8245
= 1 7556
+ 8226 8228
+ 8222 8248
+ 8219 8249
+ 8242 8250
* 17 8223
* 5 8252
* 375 337
* 234 8254
* 17 8255
* 5 8256
* 234 337
* 17 8258
* 5 8259
+ 8257 8260
+ 8253 8261
+ 4999 8262
* 17 127
* 5 8264
* 17 8237
* 5 8266
* 127 8254
* 17 8268
* 5 8269
* 127 337
* 17 8271
* 5 8272
+ 8270 8273
+ 8267 8274
+ 8265 8275
+ 8263 8276
= 8277 1
+ 8228 8241
+ 8226 8279
+ 8222 8280
+ 8219 8281
+ 8230 8282
+ 8273 8262
+ 8270 8284
+ 8267 8285
+ 8265 8286
+ 4999 8287
= 8288 1
+ 8230 8281
+ 8219 8290
+ 4999 8286
+ 8265 8292
+ 8265 1
= 8293 8294
= 8292 1
+ 8230 8280
+ 8222 8297
+ 4999 8285
+ 8267 8299
+ 8267 1
= 8300 8301
= 8299 1
+ 8230 8279
+ 8226 8304
+ 4999 8284
+ 8270 8306
+ 8270 1
= 8307 8308
+ 8273 1
+ 4999 8310
+ 4999 1
+ 8273 8312
= 8311 8313
* 17 7608
+ 8315 8
+ 8315 1
+ 5 8317
= 8316 8318
all 8319
spec 34 8230 2119
spec 8320 8228 8321
spec 8314 8241 8322
refl 8305
law 8324
subst 8309 8304 8243 8323 8325
+ 4999 8308
+ 8270 8312
= 8327 8328
spec 8320 8226 8321
spec 8329 8279 8330
subst 8303 8305 8244 8326 8331
refl 8298
law 8333
subst 8302 8297 8244 8332 8334
+ 4999 8301
+ 8267 8312
= 8336 8337
spec 8320 8222 8321
spec 8338 8280 8339
subst 8296 8298 8245 8335 8340
refl 8291
law 8342
subst 8295 8290 8245 8341 8343
+ 4999 8294
+ 8265 8312
= 8345 8346
spec 8320 8219 8321
spec 8347 8281 8348
subst 8289 8291 8246 8344 8349
+ 8241 8250
+ 8230 8351
+ 8262 8276
+ 4999 8353
= 8354 8312
= 8353 1
+ 8228 8240
+ 8226 8357
+ 8222 8358
+ 8219 8359
+ 8233 8360
+ 8273 8261
+ 8270 8362
+ 8267 8363
+ 8265 8364
+ 8253 8365
= 8366 1
+ 8233 8359
+ 8219 8368
+ 8253 8364
+ 8265 8370
= 8371 8294
= 8370 1
+ 8233 8358
+ 8222 8374
+ 8253 8363
+ 8267 8376
= 8377 8301
= 8376 1
+ 8233 8357
+ 8226 8380
+ 8253 8362
+ 8270 8382
= 8383 8308
+ 8253 8310
+ 8253 1
+ 8273 8386
= 8385 8387
* 112 8254
* 17 8389
+ 8390 8
+ 8390 1
+ 5 8392
= 8391 8393
all 8394
spec 34 8233 2119
spec 8395 8228 8396
spec 8388 8240 8397
refl 8381
law 8399
subst 8384 8380 8279 8398 8400
+ 8253 8308
+ 8270 8386
= 8402 8403
spec 8395 8226 8396
spec 8404 8357 8405
subst 8379 8381 8280 8401 8406
refl 8375
law 8408
subst 8378 8374 8280 8407 8409
+ 8253 8301
+ 8267 8386
= 8411 8412
spec 8395 8222 8396
spec 8413 8358 8414
subst 8373 8375 8281 8410 8415
refl 8369
law 8417
subst 8372 8368 8281 8416 8418
+ 8253 8294
+ 8265 8386
= 8420 8421
spec 8395 8219 8396
spec 8422 8359 8423
subst 8367 8369 8282 8419 8424
+ 8240 8250
+ 8233 8426
+ 8261 8276
+ 8253 8428
= 8429 8386
= 8428 1
+ 8228 8239
+ 8226 8432
+ 8222 8433
+ 8219 8434
+ 8236 8435
+ 8273 8260
+ 8270 8437
+ 8267 8438
+ 8265 8439
+ 8257 8440
= 8441 1
+ 8236 8434
+ 8219 8443
+ 8257 8439
+ 8265 8445
= 8446 8294
= 8445 1
+ 8236 8433
+ 8222 8449
+ 8257 8438
+ 8267 8451
= 8452 8301
= 8451 1
+ 8236 8432
+ 8226 8455
+ 8257 8437
+ 8270 8457
= 8458 8308
+ 8257 8310
+ 8257 1
+ 8273 8461
= 8460 8462
* 337 298
* 375 8464
* 112 8465
* 17 8466
+ 8467 8
+ 8467 1
+ 5 8469
= 8468 8470
all 8471
spec 34 8236 2119
spec 8472 8228 8473
spec 8463 8239 8474
refl 8456
law 8476
subst 8459 8455 8357 8475 8477
+ 8257 8308
+ 8270 8461
= 8479 8480
spec 8472 8226 8473
spec 8481 8432 8482
subst 8454 8456 8358 8478 8483
refl 8450
law 8485
subst 8453 8449 8358 8484 8486
+ 8257 8301
+ 8267 8461
= 8488 8489
spec 8472 8222 8473
spec 8490 8433 8491
subst 8448 8450 8359 8487 8492
refl 8444
law 8494
subst 8447 8443 8359 8493 8495
+ 8257 8294
+ 8265 8461
= 8497 8498
spec 8472 8219 8473
spec 8499 8434 8500
subst 8442 8444 8360 8496 8501
+ 8239 8250
+ 8236 8503
+ 8260 8276
+ 8257 8505
= 8506 8461
= 8505 1
+ 8239 8249
+ 8219 8509
+ 8260 8275
+ 8265 8511
= 8512 8294
= 8511 1
+ 8239 8248
+ 8222 8515
+ 8260 8274
+ 8267 8517
= 8518 8301
= 8517 1
+ 8239 8228
+ 8226 8521
+ 8260 8273
+ 8270 8523
= 8524 8308
+ 8260 1
+ 1 8260
= 8526 8527
spec 15 8239 2119
spec 8528 8228 8529
refl 8522
law 8531
subst 8525 8521 8432 8530 8532
+ 8260 8308
+ 8270 8526
= 8534 8535
* 375 298
* 112 8537
* 17 8538
+ 8539 8
+ 8539 1
+ 5 8541
= 8540 8542
all 8543
spec 34 8239 2119
spec 8544 8226 8545
spec 8536 8228 8546
subst 8520 8522 8433 8533 8547
refl 8516
law 8549
subst 8519 8515 8433 8548 8550
+ 8260 8301
+ 8267 8526
= 8552 8553
spec 8544 8222 8545
spec 8554 8248 8555
subst 8514 8516 8434 8551 8556
refl 8510
law 8558
subst 8513 8509 8434 8557 8559
+ 8260 8294
+ 8265 8526
= 8561 8562
spec 8544 8219 8545
spec 8563 8249 8564
subst 8508 8510 8435 8560 8565
refl 8504
law 8567
subst 8507 8503 8435 8566 8568
+ 8261 1
+ 8257 8526
= 8570 8571
+ 8467 5
+ 8573 1
= 8574 8468
all 8575
spec 23 8236 2119
spec 8576 8239 8577
spec 8572 8250 8578
subst 8431 8504 8436 8569 8579
subst 8431 8436 8360 8502 8580
refl 8427
law 8582
subst 8430 8426 8360 8581 8583
+ 8262 1
+ 8253 8570
= 8585 8586
+ 8390 5
+ 8588 1
= 8589 8391
all 8590
spec 23 8233 2119
spec 8591 8240 8592
spec 8587 8250 8593
subst 8356 8427 8361 8584 8594
subst 8356 8361 8282 8425 8595
refl 8352
law 8597
subst 8355 8351 8282 8596 8598
+ 8263 1
+ 4999 8585
= 8600 8601
+ 8315 5
+ 8603 1
= 8604 8316
all 8605
spec 23 8230 2119
spec 8606 8241 8607
spec 8602 8250 8608
subst 8278 8352 8283 8599 8609
subst 8278 8283 8246 8350 8610
+ 8242 7548
+ 8263 7555
= 8613 8600
= 7555 1
+ 8219 8228
* 7357 8616
+ 8265 8273
* 7240 8618
= 8619 1
+ 8222 8226
+ 8616 8621
+ 8267 8270
+ 8618 8623
= 8624 1
+ 8228 8621
+ 8219 8626
+ 8273 8623
+ 8265 8628
= 8629 8294
= 8628 1
+ 8228 8226
+ 8222 8632
+ 8273 8270
+ 8267 8634
= 8635 8301
+ 1 8273
= 8310 8637
spec 15 8228 2119
spec 8638 8226 8639
refl 8633
law 8641
subst 8636 8632 8248 8640 8642
+ 8273 8301
+ 8267 8310
= 8644 8645
* 234 298
* 112 8647
* 17 8648
+ 8649 8
+ 8649 1
+ 5 8651
= 8650 8652
all 8653
spec 34 8228 2119
spec 8654 8222 8655
spec 8646 8226 8656
subst 8631 8633 8249 8643 8657
refl 8627
law 8659
subst 8630 8626 8249 8658 8660
+ 8618 1
+ 8265 8310
= 8662 8663
* 17 8220
+ 8665 5
+ 8666 1
+ 8665 8
= 8667 8668
all 8669
spec 23 8219 2119
spec 8670 8228 8671
spec 8664 8621 8672
subst 8625 8627 8250 8661 8673
* 51 8616
* 234 8616
+ 8675 8676
* 51 8618
* 375 8618
+ 8678 8679
= 8680 1
+ 8616 8676
+ 8618 8679
= 8683 8662
= 8679 1
* 234 8219
* 234 8228
+ 8686 8687
* 375 8265
* 375 8273
+ 8689 8690
= 8691 1
+ 8222 8687
+ 8267 8690
= 8694 8301
= 8690 1
* 234 8227
* 1 8697
* 375 8272
* 5 8699
= 8700 59
= 8699 1
* 234 7608
* 5 8703
* 375 8271
* 17 8705
= 8706 70
= 8705 1
* 8220 375
* 8237 1
* 127 4986
= 8710 8711
* 5033 1
* 234 59
= 8713 8714
all 8715
spec 86 112 2119
spec 8716 234 8717
spec 8712 375 8718
* 234 112
* 8720 375
* 375 127
* 8722 337
= 8723 6066
spec 5014 112 5015
refl 8721
law 8726
subst 8724 8720 8220 8725 8727
= 1 8723
* 8722 1
* 127 1
* 375 8731
= 8730 8732
spec 5051 112 5052
spec 8733 375 8734
subst 8729 8721 8703 8735 8727
subst 8708 8721 8709 8728 8736
subst 8708 8709 8224 8719 8737
refl 8704
law 8739
subst 8707 8703 8224 8738 8740
* 5020 7608
spec 5025 7608 5031
* 5033 7608
* 5035 8271
* 1 8271
= 8745 8746
refl 8744
law 8748
subst 8747 5033 5020 5039 8749
= 1 8745
spec 5046 7608 5053
subst 8751 8744 8697 8752 8749
subst 8702 8744 8742 8750 8753
subst 8702 8742 8704 8743 8754
subst 8702 8704 8225 8741 8755
refl 8698
law 8757
subst 8701 8697 8225 8756 8758
* 1 234
* 8760 8227
* 6086 1
* 5 4986
= 8762 8763
spec 86 1 2119
spec 85 234 8765
spec 8764 8227 8766
* 234 1
* 8768 8227
* 6094 8272
* 1 8272
= 8770 8771
spec 5014 1 5015
refl 8769
law 8774
subst 8772 8768 8760 8773 8775
= 1 8770
* 6094 1
* 375 59
= 8778 8779
spec 5051 1 5052
spec 8780 8227 8781
subst 8777 8769 8687 8782 8775
subst 8696 8769 8761 8776 8783
subst 8696 8761 8698 8767 8784
subst 8696 8698 8226 8759 8785
refl 8693
law 8787
subst 8695 8687 8226 8786 8788
+ 1 8690
= 8691 8790
= 8689 1
* 234 8218
* 1 8793
* 375 8264
* 5 8795
= 8796 59
= 8795 1
* 5 8720
* 17 8722
= 8800 70
refl 8799
law 8802
subst 8801 8720 8220 8725 8803
* 5020 112
spec 5025 112 5031
* 5033 112
* 5035 127
* 1 127
= 8808 8809
refl 8807
law 8811
subst 8810 5033 5020 5039 8812
= 1 8808
spec 5046 112 5053
subst 8814 8807 8793 8815 8812
subst 8798 8807 8805 8813 8816
subst 8798 8805 8799 8806 8817
subst 8798 8799 8221 8804 8818
refl 8794
law 8820
subst 8797 8793 8221 8819 8821
* 8760 8218
spec 8764 8218 8766
* 8768 8218
* 6094 8264
* 1 8264
= 8826 8827
refl 8825
law 8829
subst 8828 8768 8760 8773 8830
= 1 8826
spec 8780 8218 8781
subst 8832 8825 8686 8833 8830
subst 8792 8825 8823 8831 8834
subst 8792 8823 8794 8824 8835
subst 8792 8794 8222 8822 8836
refl 8688
law 8838
subst 8791 8686 8222 8837 8839
subst 8692 8693 8621 8789 8840
* 375 8294
+ 8689 4986
= 8842 8843
* 337 8
+ 5047 4985
= 8845 8846
all 8847
spec 74 234 2119
spec 8848 8219 8849
spec 8844 8228 8850
subst 8685 8688 8621 8841 8851
refl 8682
law 8853
subst 8684 8676 8621 8852 8854
+ 1 8679
= 8680 8856
= 8678 1
* 51 8219
* 51 8228
+ 8859 8860
* 51 8265
* 51 8273
+ 8862 8863
= 8864 1
+ 8219 8860
+ 8265 8863
= 8867 8294
spec 56 8228 2119
refl 8866
law 8870
subst 8868 8860 8228 8869 8871
+ 1 8863
= 8864 8873
spec 56 8219 2119
refl 8861
law 8876
subst 8874 8859 8219 8875 8877
subst 8865 8866 8616 8872 8878
* 51 8294
+ 8862 55
= 8880 8881
* 51 8
+ 238 55
= 8883 8884
all 8885
spec 74 51 2119
spec 8886 8219 8887
spec 8882 8228 8888
subst 8858 8861 8616 8879 8889
refl 8677
law 8891
subst 8857 8675 8616 8890 8892
subst 8681 8682 8622 8855 8893
spec 7752 8616 7753
subst 8620 8677 8622 8894 8895
subst 8620 8622 8250 8674 8896
* 7357 7547
* 7240 7554
= 8899 7750
= 7554 1
* 1 6086
+ 64 8902
* 8903 112
* 5 6088
+ 5003 8905
* 8906 127
= 8907 1
* 64 112
* 8902 112
+ 8909 8910
* 5003 127
* 8905 127
+ 8912 8913
= 8914 1
+ 8219 8910
+ 8265 8913
= 8917 8294
= 8913 1
* 6086 112
* 1 8920
* 6088 127
* 5 8922
= 8923 59
= 8922 1
* 5 5010
* 337 127
* 17 8927
= 8928 70
spec 6080 112 6081
refl 8926
law 8931
subst 8929 5010 7608 8930 8932
spec 6091 112 6092
subst 8925 8926 8227 8933 8934
refl 8921
law 8936
subst 8924 8920 8227 8935 8937
* 8905 1
* 5 6089
= 8939 8940
spec 85 6086 8765
spec 8941 112 8942
subst 8919 8921 8228 8938 8943
refl 8916
law 8945
subst 8918 8910 8228 8944 8946
+ 1 8913
= 8914 8948
* 5003 1
* 5 70
= 8950 8951
spec 85 5 8765
spec 8952 112 8953
refl 8911
law 8955
subst 8949 8909 8219 8954 8956
subst 8915 8916 8616 8947 8957
* 8906 1
+ 8950 8939
= 8959 8960
+ 5005 5
* 8962 1
+ 5069 59
= 8963 8964
all 8965
spec 80 64 2119
spec 8966 8902 8967
spec 8961 112 8968
subst 8908 8911 8616 8958 8969
= 7554 8809
= 7553 1
+ 5 6086
* 8973 1
+ 17 6088
* 8975 5
= 8976 1
+ 59 8762
* 6088 5
+ 69 8979
= 8980 1
+ 64 8762
+ 5003 8979
+ 5003 1
= 8983 8984
= 8979 1
* 5 5013
* 5 337
* 17 8988
= 8989 1
* 64 375
spec 8952 375 8953
* 69 337
= 8993 6066
* 1 17
= 70 8995
spec 66 5 2119
spec 8996 1 8997
refl 2779
law 8999
subst 8994 59 64 8998 9000
= 1 8993
spec 5029 1 5030
spec 84 375 9003
subst 9002 2779 8987 9004 9000
subst 8990 2779 8991 9001 9005
subst 8990 8991 8902 8992 9006
* 17 5047
= 9008 70
spec 6080 1 6081
refl 8763
law 9011
subst 9009 4986 5013 9010 9012
spec 6091 1 6092
subst 8986 8763 8987 9013 9014
subst 8986 8987 8902 9007 9015
refl 8982
law 9017
subst 8985 8762 8902 9016 9018
+ 1 8979
= 8980 9020
refl 8978
law 9022
subst 9021 59 64 8998 9023
subst 8981 8982 8903 9019 9024
* 8975 1
+ 70 6089
= 9026 9027
* 135 1
+ 478 59
= 9029 9030
all 9031
spec 80 5 2119
spec 9032 6086 9033
spec 9028 1 9034
subst 8977 8978 8903 9025 9035
= 7553 64
= 6402 1
* 7240 5
* 7311 17
= 9040 1
+ 238 6094
+ 7584 6096
= 9043 1
+ 5 6094
+ 17 6096
= 9046 25
refl 9045
law 9048
subst 9047 6094 6086 6099 9049
+ 1 6096
= 9043 9051
spec 56 5 2119
refl 9042
law 9054
subst 9052 238 5 9053 9055
subst 9044 9045 8973 9050 9056
spec 7786 5 7787
subst 9041 9042 8973 9057 9058
= 6402 8995
refl 377
law 9061
subst 9060 376 7240 7348 9062
subst 9038 9039 8973 9059 9063
refl 7546
law 9065
subst 9037 377 8973 9064 9066
subst 8972 8974 8903 9036 9067
subst 8971 7546 8903 9068 8213
subst 8901 8904 8616 8970 9069
refl 8898
law 9071
subst 8900 7547 8616 9070 9072
* 1 7554
= 7555 9074
refl 7548
law 9076
subst 9075 296 7357 7406 9077
subst 8615 8898 8617 9073 9078
subst 8615 8617 8250 8897 9079
refl 8612
law 9081
subst 8614 7548 8250 9080 9082
+ 1 7555
= 7556 9084
= 7552 1
+ 8230 8233
* 7240 9087
+ 4999 8253
* 7311 9089
= 9090 1
+ 9087 8240
+ 9089 1
+ 4999 8386
= 9093 9094
spec 8606 8233 8607
spec 9095 8240 9096
* 51 9087
* 375 9087
+ 9098 9099
* 51 9089
* 337 9089
+ 9101 9102
= 9103 1
+ 9087 9099
+ 9089 9102
= 9106 9093
= 9102 1
+ 8239 8236
spec 8528 8236 8529
* 375 8230
* 375 8233
+ 9111 9112
* 337 4999
* 337 8253
+ 9114 9115
= 9116 1
+ 8239 9112
+ 8260 9115
= 9119 8526
= 9115 1
* 375 8232
* 1 9122
* 337 8252
* 5 9124
= 9125 59
= 9124 1
* 375 8231
* 5 9128
* 337 8223
* 17 9130
= 9131 70
= 9130 1
* 375 234
* 127 9134
* 337 375
* 234 9136
= 9137 8768
spec 6080 234 6081
refl 9135
law 9140
subst 9138 9134 8223 9139 9141
* 8237 234
* 8258 1
* 234 4985
= 9144 9145
all 8780
spec 86 127 2119
spec 9147 375 9148
spec 9146 234 9149
* 8722 234
* 337 234
* 9152 375
= 9153 5013
spec 6080 127 6081
refl 9151
law 9156
subst 9154 8722 8237 9155 9157
= 1 9153
* 9152 1
* 337 8768
= 9160 9161
spec 6111 127 6112
spec 9162 234 9163
subst 9159 9151 9128 9164 9157
subst 9133 9151 9143 9158 9165
subst 9133 9143 9135 9150 9166
subst 9133 9135 8234 9142 9167
refl 9129
law 9169
subst 9132 9128 8234 9168 9170
* 6086 8231
spec 6091 8231 6092
* 6094 8231
* 6096 8223
* 1 8223
= 9175 9176
refl 9174
law 9178
subst 9177 6094 6086 6099 9179
= 1 9175
spec 6106 8231 6113
subst 9181 9174 9122 9182 9179
subst 9127 9174 9172 9180 9183
subst 9127 9172 9129 9173 9184
subst 9127 9129 8235 9171 9185
refl 9123
law 9187
subst 9126 9122 8235 9186 9188
* 5013 8232
* 8988 1
* 5 4985
= 9191 9192
spec 85 375 8765
spec 9193 8232 9194
* 4986 8232
* 5047 8252
* 1 8252
= 9197 9198
refl 9196
law 9200
subst 9199 4986 5013 9010 9201
= 1 9197
spec 6111 1 6112
spec 5050 8232 9204
subst 9203 9196 9112 9205 9201
subst 9121 9196 9190 9202 9206
subst 9121 9190 9123 9195 9207
subst 9121 9123 8236 9189 9208
refl 9118
law 9210
subst 9120 9112 8236 9209 9211
+ 1 9115
= 9116 9213
= 9114 1
* 375 8229
* 1 9216
* 337 4998
* 5 9218
= 9219 59
= 9218 1
* 5 8722
* 17 9152
= 9223 70
refl 9222
law 9225
subst 9224 8722 8237 9155 9226
* 6086 127
spec 6091 127 6092
* 6094 127
* 6096 234
= 9231 8760
refl 9230
law 9233
subst 9232 6094 6086 6099 9234
= 1 9231
spec 6106 127 6113
subst 9236 9230 9216 9237 9234
subst 9221 9230 9228 9235 9238
subst 9221 9228 9222 9229 9239
subst 9221 9222 8238 9227 9240
refl 9217
law 9242
subst 9220 9216 8238 9241 9243
* 5013 8229
spec 9193 8229 9194
* 4986 8229
* 5047 4998
* 1 4998
= 9248 9249
refl 9247
law 9251
subst 9250 4986 5013 9010 9252
= 1 9248
spec 5050 8229 9204
subst 9254 9247 9111 9255 9252
subst 9215 9247 9245 9253 9256
subst 9215 9245 9217 9246 9257
subst 9215 9217 8239 9244 9258
refl 9113
law 9260
subst 9214 9111 8239 9259 9261
subst 9117 9118 9109 9212 9262
* 337 8312
+ 9114 4985
= 9264 9265
* 298 8
* 298 1
+ 6107 9268
= 9267 9269
all 9270
spec 74 375 2119
spec 9271 8230 9272
spec 9266 8233 9273
subst 9108 9113 9109 9263 9274
subst 9108 9109 8240 9110 9275
refl 9105
law 9277
subst 9107 9099 8240 9276 9278
+ 1 9102
= 9103 9280
= 9101 1
* 51 8230
* 51 8233
+ 9283 9284
* 51 4999
* 51 8253
+ 9286 9287
= 9288 1
+ 8230 9284
+ 4999 9287
= 9291 8312
spec 56 8233 2119
refl 9290
law 9294
subst 9292 9284 8233 9293 9295
+ 1 9287
= 9288 9297
spec 56 8230 2119
refl 9285
law 9300
subst 9298 9283 8230 9299 9301
subst 9289 9290 9087 9296 9302
* 51 8312
+ 9286 55
= 9304 9305
spec 8886 8230 8887
spec 9306 8233 9307
subst 9282 9285 9087 9303 9308
refl 9100
law 9310
subst 9281 9098 9087 9309 9311
subst 9104 9105 9092 9279 9312
spec 7786 9087 7787
subst 9091 9100 9092 9313 9314
subst 9091 9092 8242 9097 9315
* 7240 7544
* 7311 7551
= 9318 7784
= 7551 1
* 1 5020
+ 64 9321
* 9322 127
+ 5003 6062
* 9324 234
= 9325 1
* 64 127
* 9321 127
+ 9327 9328
* 6062 234
+ 5068 9330
= 9331 1
+ 8230 9328
+ 4999 9330
= 9334 8312
= 9330 1
* 5020 127
* 1 9337
* 5022 234
* 5 9339
= 9340 59
= 9339 1
* 234 127
* 5 9343
* 17 9134
= 9345 70
spec 5014 127 5015
refl 9344
law 9348
subst 9346 9343 8231 9347 9349
spec 5025 127 5031
subst 9342 9344 8232 9350 9351
refl 9338
law 9353
subst 9341 9337 8232 9352 9354
* 6062 1
* 5 5023
= 9356 9357
spec 85 5020 8765
spec 9358 127 9359
subst 9336 9338 8233 9355 9360
refl 9333
law 9362
subst 9335 9328 8233 9361 9363
+ 1 9330
= 9331 9365
spec 8952 127 8953
refl 9329
law 9368
subst 9366 9327 8230 9367 9369
subst 9332 9333 9087 9364 9370
* 9324 1
+ 8950 9356
= 9372 9373
spec 8966 9321 8967
spec 9374 127 9375
subst 9326 9329 9087 9371 9376
= 7551 8760
= 7550 1
+ 1 8760
* 5 9380
* 17 8973
= 9382 1
* 5 8760
+ 59 9384
* 17 6086
+ 69 9386
= 9387 1
+ 64 9384
+ 5003 9386
= 9390 8984
= 9386 1
* 64 234
spec 8952 234 8953
= 4990 5013
refl 1539
law 9396
subst 9395 59 64 8998 9397
= 1 4990
spec 84 234 9003
subst 9399 1539 9384 9400 9397
subst 9392 1539 9393 9398 9401
subst 9392 9393 9321 9394 9402
refl 9389
law 9404
subst 9391 9384 9321 9403 9405
+ 1 9386
= 9387 9407
refl 9385
law 9409
subst 9408 59 64 8998 9410
subst 9388 9389 9322 9406 9411
* 112 8
+ 148 478
= 9413 9414
all 9415
spec 74 5 2119
spec 9416 1 9417
spec 72 8760 9418
subst 9383 9385 9322 9412 9419
= 7550 70
= 377 1
* 7357 1
= 9039 1
+ 55 8768
= 9042 1
+ 1 8768
= 9045 8
refl 9427
law 9429
subst 9428 8768 8760 8773 9430
+ 1 6094
= 9042 9432
spec 56 1 2119
refl 9425
law 9435
subst 9433 55 1 9434 9436
subst 9426 9427 9380 9431 9437
spec 7752 1 7753
subst 9424 9425 9380 9438 9439
= 377 64
refl 6399
law 9442
subst 9441 296 7357 7406 9443
subst 9422 9423 9380 9440 9444
refl 7543
law 9446
subst 9421 6399 9380 9445 9447
subst 9379 9381 9322 9420 9448
subst 9378 7543 9322 9449 7960
subst 9320 9323 9087 9377 9450
refl 9317
law 9452
subst 9319 7544 9087 9451 9453
* 1 7551
= 7552 9455
refl 7545
law 9457
subst 9456 376 7240 7348 9458
subst 9086 9317 9088 9454 9459
subst 9086 9088 8242 9316 9460
refl 7549
law 9462
subst 9085 7545 8242 9461 9463
subst 7557 8612 8251 9083 9464
subst 7557 8251 8246 8611 9465
subst 8247 7549 8246 9466 9463
* 5 8223
* 1 9468
+ 9469 8902
+ 9321 9470
+ 64 9471
+ 112 127
* 9472 9473
* 17 8254
* 5 9475
+ 9476 8905
+ 6062 9477
+ 5003 9478
+ 127 234
* 9479 9480
= 9481 1
+ 8219 8230
+ 9483 8281
+ 8265 4999
+ 9485 8286
= 9486 1
+ 9485 1
= 9488 8346
spec 8670 8230 8671
spec 9489 8281 9490
subst 9487 8291 8246 8344 9491
* 64 9473
* 9471 9473
+ 9493 9494
* 5003 9480
* 9478 9480
+ 9496 9497
= 9498 1
+ 9483 9494
+ 9485 9497
= 9501 9488
= 9497 1
+ 8222 8233
+ 9504 8358
+ 8267 8253
+ 9506 8363
= 9507 1
+ 9506 1
= 9509 8412
* 112 8258
* 17 9511
+ 9512 5
+ 9513 1
+ 9512 8
= 9514 9515
all 9516
spec 23 8222 2119
spec 9517 8233 9518
spec 9510 8358 9519
subst 9508 8375 8281 8410 9520
* 9321 9473
* 9470 9473
+ 9522 9523
* 6062 9480
* 9477 9480
+ 9525 9526
= 9527 1
+ 9504 9523
+ 9506 9526
= 9530 9509
= 9526 1
+ 8226 8236
+ 9533 8432
+ 8270 8257
+ 9535 8437
= 9536 1
+ 9535 1
= 9538 8480
* 234 8464
* 112 9540
* 17 9541
+ 9542 5
+ 9543 1
+ 9542 8
= 9544 9545
all 9546
spec 23 8226 2119
spec 9547 8236 9548
spec 9539 8432 9549
subst 9537 8456 8358 8478 9550
* 9469 9473
* 8902 9473
+ 9552 9553
* 9476 9480
* 8905 9480
+ 9555 9556
= 9557 1
+ 9533 9553
+ 9535 9556
= 9560 9538
= 9556 1
* 8902 127
+ 8910 9563
* 8905 234
+ 8913 9565
= 9566 1
+ 8228 9563
+ 8273 9565
= 9569 8310
= 9565 1
* 1 9228
* 6088 234
* 5 9573
= 9574 59
= 9573 1
subst 9576 9222 8238 9227 9229
refl 9572
law 9578
subst 9575 9228 8238 9577 9579
spec 8941 127 8942
subst 9571 9572 8239 9580 9581
refl 9568
law 9583
subst 9570 9563 8239 9582 9584
+ 1 9565
= 9566 9586
refl 9564
law 9588
subst 9587 8910 8228 8944 9589
subst 9567 9568 8432 9585 9590
* 8905 128
+ 8913 8939
= 9592 9593
* 112 298
* 17 9595
* 9596 8
* 9596 5
* 9596 1
+ 9598 9599
= 9597 9600
all 9601
spec 74 8902 2119
spec 9602 112 9603
spec 9594 127 9604
subst 9562 9564 8432 9591 9605
refl 9559
law 9607
subst 9561 9553 8432 9606 9608
+ 1 9556
= 9557 9610
= 9555 1
* 9469 112
* 9469 127
+ 9613 9614
* 9476 127
* 9476 234
+ 9616 9617
= 9618 1
+ 8226 9614
+ 8270 9617
= 9621 8308
= 9617 1
* 9468 127
* 1 9624
* 9475 234
* 5 9626
= 9627 59
= 9626 1
* 8223 127
* 5 9630
* 8254 234
* 17 9632
= 9633 70
= 9632 1
* 234 8237
* 375 8258
= 9637 1
* 8231 375
* 8223 1
* 234 4986
= 9640 9641
spec 9147 234 9148
spec 9642 375 9643
* 9343 375
* 9134 337
= 9646 6066
refl 9645
law 9648
subst 9647 9343 8231 9347 9649
= 1 9646
* 9134 1
* 375 8768
= 9652 9653
spec 5051 127 5052
spec 9654 375 9655
subst 9651 9645 9636 9656 9649
subst 9638 9645 9639 9650 9657
subst 9638 9639 8234 9644 9658
* 234 8722
* 375 9152
= 9661 4986
refl 9660
law 9663
subst 9662 8722 8237 9155 9664
* 8254 1
* 375 4985
= 9666 9667
spec 5051 375 5052
spec 9668 127 9669
subst 9635 9660 9636 9665 9670
subst 9635 9636 8234 9659 9671
refl 9631
law 9673
subst 9634 9630 8234 9672 9674
* 9475 1
* 17 9666
= 9676 9677
spec 5029 8223 5030
spec 9678 127 9679
subst 9629 9631 8235 9675 9680
refl 9625
law 9682
subst 9628 9624 8235 9681 9683
* 9476 1
* 5 9676
= 9685 9686
spec 85 9468 8765
spec 9687 127 9688
subst 9623 9625 8236 9684 9689
refl 9620
law 9691
subst 9622 9614 8236 9690 9692
+ 1 9617
= 9618 9694
= 9616 1
* 9468 112
* 1 9697
* 9475 127
* 5 9699
= 9700 59
= 9699 1
* 8223 112
* 5 9703
* 8254 127
* 17 9705
= 9706 70
= 9705 1
* 234 5010
* 375 8927
= 9710 4986
refl 9709
law 9712
subst 9711 5010 7608 8930 9713
spec 9668 112 9669
subst 9708 9709 8703 9714 9715
subst 9708 8703 8224 8738 9716
refl 9704
law 9718
subst 9707 9703 8224 9717 9719
spec 9678 112 9679
subst 9702 9704 8225 9720 9721
refl 9698
law 9723
subst 9701 9697 8225 9722 9724
spec 9687 112 9688
subst 9696 9698 8226 9725 9726
refl 9615
law 9728
subst 9695 9613 8226 9727 9729
subst 9619 9620 9533 9693 9730
* 9476 128
+ 9616 9685
= 9732 9733
* 112 8464
* 17 9735
* 9736 8
* 9736 5
* 9736 1
+ 9738 9739
= 9737 9740
all 9741
spec 74 9469 2119
spec 9742 112 9743
spec 9734 127 9744
subst 9612 9615 9533 9731 9745
refl 9554
law 9747
subst 9611 9552 9533 9746 9748
subst 9558 9559 9534 9609 9749
* 9477 1
+ 9685 8939
= 9751 9752
+ 9736 5
* 9754 1
+ 9739 59
= 9755 9756
all 9757
spec 80 9469 2119
spec 9758 8902 9759
spec 9753 9473 9760
subst 9532 9554 9534 9750 9761
subst 9532 9534 8358 9551 9762
refl 9529
law 9764
subst 9531 9523 8358 9763 9765
+ 1 9526
= 9527 9767
= 9525 1
* 9321 112
+ 9770 9328
* 6062 127
+ 9772 9330
= 9773 1
+ 8222 9328
+ 8267 9330
= 9776 8301
refl 9775
law 9778
subst 9777 9328 8233 9361 9779
= 9773 9365
= 9772 1
* 1 8805
* 5022 127
* 5 9784
= 9785 59
= 9784 1
subst 9787 8799 8221 8804 8806
refl 9783
law 9789
subst 9786 8805 8221 9788 9790
spec 9358 112 9359
subst 9782 9783 8222 9791 9792
refl 9771
law 9794
subst 9781 9770 8222 9793 9795
subst 9774 9775 9504 9780 9796
* 6062 128
+ 9772 9356
= 9798 9799
* 17 7677
* 9801 8
* 9801 5
* 9801 1
+ 9803 9804
= 9802 9805
all 9806
spec 74 9321 2119
spec 9807 112 9808
spec 9800 127 9809
subst 9769 9771 9504 9797 9810
refl 9524
law 9812
subst 9768 9522 9504 9811 9813
subst 9528 9529 9505 9766 9814
* 9478 1
+ 9356 9751
= 9816 9817
+ 9801 5
* 9819 1
+ 9804 59
= 9820 9821
all 9822
spec 80 9321 2119
spec 9823 9470 9824
spec 9818 9473 9825
subst 9503 9524 9505 9815 9826
subst 9503 9505 8281 9521 9827
refl 9500
law 9829
subst 9502 9494 8281 9828 9830
+ 1 9497
= 9498 9832
= 9496 1
+ 8909 9327
+ 8912 5068
= 9836 1
+ 8219 9327
+ 8265 5068
= 9839 8294
refl 9838
law 9841
subst 9840 9327 8230 9367 9842
+ 1 5068
= 9836 9844
refl 9835
law 9846
subst 9845 8909 8219 8954 9847
subst 9837 9838 9483 9843 9848
* 5003 128
+ 8912 8950
= 9850 9851
* 5005 8
* 5005 5
+ 9854 5069
= 9853 9855
all 9856
spec 74 64 2119
spec 9857 112 9858
spec 9852 127 9859
subst 9834 9835 9483 9849 9860
refl 9495
law 9862
subst 9833 9493 9483 9861 9863
subst 9499 9500 9484 9831 9864
* 9479 1
+ 8950 9816
= 9866 9867
spec 8966 9471 8967
spec 9868 9473 9869
subst 9482 9495 9484 9865 9870
subst 9482 9484 8246 9492 9871
* 9472 233
* 9479 1686
= 9874 9866
+ 1 234
= 2571 9876
spec 15 127 2119
spec 9877 112 9878
refl 9873
law 9880
subst 9875 233 9473 9879 9881
* 1 1686
= 7541 9883
= 7540 1
* 8973 9380
* 8975 8973
= 9887 1
+ 9322 9470
+ 9324 1
+ 6062 1
+ 5003 9891
= 9890 9892
+ 8962 1
+ 5005 8
= 9894 9895
all 9896
spec 23 64 2119
spec 9897 9321 9898
spec 9893 9470 9899
* 6086 9380
+ 9381 9901
* 6088 8973
+ 9382 9903
= 9904 1
+ 9322 9901
+ 9324 9903
= 9907 9890
= 9903 1
+ 8902 9469
+ 8905 1
+ 1 8905
= 9911 9912
spec 15 8902 2119
spec 9913 9469 9914
* 6086 8760
+ 8762 9916
* 6088 6086
+ 8979 9918
= 9919 1
+ 8902 9916
+ 8905 9918
= 9922 9911
= 9918 1
* 5 9176
* 5 8254
* 17 9926
= 9927 1
* 64 8223
spec 8952 8223 8953
* 59 8223
* 69 8254
* 1 8254
= 9932 9933
refl 9931
law 9935
subst 9934 59 64 8998 9936
= 1 9932
spec 84 8223 9003
subst 9938 9931 9925 9939 9936
subst 9928 9931 9929 9937 9940
subst 9928 9929 9469 9930 9941
* 375 8760
* 5 9943
* 337 6086
* 17 9945
= 9946 70
= 9945 1
* 1 9134
* 5 9136
= 9950 59
refl 9949
law 9952
subst 9951 9134 8223 9139 9953
* 5013 234
spec 9193 234 9194
* 4986 234
* 5047 375
= 9958 5013
refl 9957
law 9960
subst 9959 4986 5013 9010 9961
= 1 9958
spec 5050 234 9204
subst 9963 9957 9943 9964 9961
subst 9948 9957 9955 9962 9965
subst 9948 9955 9949 9956 9966
subst 9948 9949 9176 9954 9967
refl 9944
law 9969
subst 9947 9943 9176 9968 9970
spec 6091 8760 6092
subst 9924 9944 9925 9971 9972
subst 9924 9925 9469 9942 9973
refl 9921
law 9975
subst 9923 9916 9469 9974 9976
+ 1 9918
= 9919 9978
refl 9917
law 9980
subst 9979 8762 8902 9016 9981
subst 9920 9921 9910 9977 9982
* 6088 8
+ 8979 6089
= 9984 9985
* 9595 8
* 9595 5
* 9595 1
+ 9988 9989
= 9987 9990
all 9991
spec 74 6086 2119
spec 9992 1 9993
spec 9986 8760 9994
subst 9909 9917 9910 9983 9995
subst 9909 9910 9470 9915 9996
refl 9906
law 9998
subst 9908 9901 9470 9997 9999
+ 1 9903
= 9904 10001
refl 9902
law 10003
subst 10002 9381 9322 9420 10004
subst 9905 9906 9889 10000 10005
spec 9028 9380 9034
subst 9888 9902 9889 10006 10007
subst 9888 9889 9472 9900 10008
* 8973 6399
* 8975 377
= 10011 9026
refl 10010
law 10013
subst 10012 6399 9380 9445 10014
* 1 377
= 7540 10016
refl 6400
law 10018
subst 10017 377 8973 9064 10019
subst 9885 10010 9886 10015 10020
subst 9885 9886 9472 10009 10021
refl 6401
law 10023
subst 9884 6400 9472 10022 10024
subst 7542 9873 9474 9882 10025
subst 7542 9474 8246 9872 10026
subst 7542 8246 7549 9467 10027
subst 7542 7549 6402 8217 10028
mp 6403 7539 10029
mp 6398 2119 10030
intro 10031
gen 10032
mp 4878 4879 10033
intro 10034
dne 10035
mp 6366 2119 10036
intro 10037
gen 10038
mp 4878 4879 10039
intro 10040
dne 10041
mp 6332 2119 10042
intro 10043
gen 10044
mp 4878 4879 10045
intro 10046
dne 10047
intro 10048
intro 10049
intro 10050
gen 10051
gen 10052
gen 10053
gen 10054
gen 10055
mp 1724 6307 10056
intro 10057
mp 1211 2119 2119
intro 10059
intro 10060
mp 1213 2119 10061
intro 10062
dne 10063
spec 1106 112 2119
mp 1034 10065 2119
intro 10066
mp 1108 10064 10067
= 4995 112
= 4996 127
* 127 112
* 10071 337
= 10072 234
* 9343 298
= 10074 375
* 9134 327
= 10076 1
= 1 337
= 3876 1122
imp 10079 89
all 10080
imp 10081 89
+ 1127 327
= 17 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 89
imp 1118 10091
imp 10092 89
imp 10093 89
imp 252 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
= 5173 3071
imp 10103 89
all 10104
imp 10105 89
+ 3076 253
= 17 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10106 10112
imp 10113 89
imp 10114 89
imp 3069 10115
imp 10116 89
imp 10117 89
imp 252 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
= 374 3071
imp 10127 89
all 10128
imp 10129 89
+ 3076 112
= 17 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 10138 89
imp 3069 10139
imp 10140 89
imp 10141 89
imp 252 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
= 337 1
imp 10150 10151
imp 10126 10152
= 374 3896
imp 10154 89
all 10155
imp 10156 89
+ 3901 112
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10157 10163
imp 10164 89
imp 10165 89
imp 3894 10166
imp 10167 89
imp 10168 89
imp 252 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 104
imp 5245 10178
all 10179
spec 1441 253 2119
spec 10180 375 10181
spec 10153 17 10182
mp 10102 10183 2119
mp 1147 10184 2119
refl 375
law 10186
subst 10078 375 17 10185 10187
* 8760 327
= 10189 112
= 1 375
= 3051 1159
imp 10192 89
all 10193
imp 10194 89
+ 1164 298
= 17 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10195 10201
imp 10202 89
imp 10203 89
imp 1155 10204
imp 10205 89
imp 10206 89
imp 252 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
= 374 1122
imp 10216 89
all 10217
imp 10218 89
+ 1127 112
= 17 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10219 10225
imp 10226 89
imp 10227 89
imp 1118 10228
imp 10229 89
imp 10230 89
imp 252 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
= 375 1
imp 10239 10240
imp 10102 10241
imp 10150 104
imp 5142 10243
all 10244
spec 1441 327 2119
spec 10245 234 10246
spec 10242 5 10247
mp 10215 10248 2119
mp 1184 10249 2119
refl 234
law 10251
subst 10191 234 5 10250 10252
* 70 327
= 10254 112
= 1 234
= 1097 1513
imp 10257 89
all 10258
imp 10259 89
+ 1518 337
= 17 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10260 10266
imp 10267 89
imp 10268 89
imp 1510 10269
imp 10270 89
imp 10271 89
imp 252 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
= 3051 1478
imp 10281 89
all 10282
imp 10283 89
+ 1483 298
= 17 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10284 10290
imp 10291 89
imp 10292 89
imp 1475 10293
imp 10294 89
imp 10295 89
imp 252 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
= 234 1
imp 7443 10305
imp 10304 10306
= 374 1159
imp 10308 89
all 10309
imp 10310 89
+ 1164 112
= 17 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10311 10317
imp 10318 89
imp 10319 89
imp 1155 10320
imp 10321 89
imp 10322 89
imp 252 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 104
imp 1184 10332
all 10333
spec 1441 337 2119
spec 10334 127 10335
spec 10307 1 10336
mp 10280 10337 2119
imp 734 292
all 10339
all 10340
* 373 5
s 10342
= 336 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 127
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 89
imp 10341 10357
imp 10358 89
imp 10359 89
imp 252 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
+ 327 337
= 1109 10369
+ 1 127
+ 1 298
= 10371 10372
= 127 298
imp 10373 10374
= 9876 13
= 234 5
imp 10376 10377
all 10378
spec 46 112 2119
spec 10379 337 10380
spec 10375 327 10381
+ 253 127
= 10383 1
+ 253 298
= 1 10385
refl 10369
law 10387
subst 10386 10369 253 2119 10388
subst 10384 253 10369 10389 2119
mp 10370 10382 10390
subst 10368 112 337 10391 2119
mp 4926 10338 10392
refl 127
law 10394
subst 10256 127 1 10393 10395
subst 10255 1 127 10396 2119
subst 10190 5 234 10253 10397
subst 10077 17 375 10188 10398
intro 10399
mp 1186 2119 2119
intro 10401
intro 10402
mp 1188 2119 10403
intro 10404
dne 10405
mp 1186 10400 10406
intro 10407
mp 403 2119 2119
intro 10409
intro 10410
mp 1188 2119 10411
intro 10412
dne 10413
mp 403 10408 10414
intro 10415
mp 1189 2119 2119
intro 10417
intro 10418
mp 1191 2119 10419
intro 10420
dne 10421
mp 1189 10416 10422
intro 10423
mp 1184 2119 2119
intro 10425
intro 10426
mp 1191 2119 10427
intro 10428
dne 10429
mp 1184 10424 10430
intro 10431
mp 1192 2119 2119
intro 10433
intro 10434
mp 1194 2119 10435
intro 10436
dne 10437
mp 1192 10432 10438
intro 10439
mp 1147 2119 2119
intro 10441
intro 10442
mp 1194 2119 10443
intro 10444
dne 10445
mp 1147 10440 10446
intro 10447
mp 1195 2119 2119
intro 10449
intro 10450
mp 1197 2119 10451
intro 10452
dne 10453
mp 1195 10448 10454
intro 10455
mp 1110 2119 2119
intro 10457
intro 10458
mp 1197 2119 10459
intro 10460
dne 10461
mp 1110 10456 10462
intro 10463
mp 1198 10464 2119
mp 10075 2119 10465
intro 10466
gen 10467
mp 1200 2119 10468
intro 10469
dne 10470
mp 10073 2119 10471
intro 10472
gen 10473
mp 1203 2119 10474
intro 10475
dne 10476
mp 10070 2119 10477
intro 10478
gen 10479
mp 1206 2119 10480
intro 10481
dne 10482
mp 10069 2119 10483
intro 10484
gen 10485
mp 1209 10068 10486
intro 10487
dne 10488
intro 10489
intro 10490
intro 10491
intro 10492
intro 10493
gen 10494
gen 10495
gen 10496
gen 10497
gen 10498
gen 10499
gen 10500
mp 1454 10058 10501
intro 10502
= 336 6216
imp 10504 89
all 10505
imp 10506 89
+ 6221 127
= 17 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10507 10513
imp 10514 89
imp 10515 89
imp 6214 10516
imp 10517 89
imp 10518 89
imp 252 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 6241 104
imp 10527 10528
all 10529
all 10530
imp 1441 10531
all 10532
imp 1341 104
imp 1282 10534
all 10535
all 10536
ind 1441
spec 1343 5 2119
mp 1282 10539 2119
subst 4198 51 1 6202 10540
intro 10541
intro 10542
gen 10543
gen 10544
mp 10537 10538 10545
= 17 527
imp 10547 89
imp 403 10548
imp 10549 89
imp 10550 89
all 10551
= 169 299
imp 10553 89
all 10554
imp 10555 89
imp 10556 292
all 10557
all 10558
* 2564 5
s 10560
= 374 10561
imp 10562 89
all 10563
imp 10564 89
* 1 10561
+ 10566 112
= 17 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10565 10572
imp 10573 89
imp 10574 89
imp 10559 10575
imp 10576 89
imp 10577 89
imp 252 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
= 5 789
imp 10587 89
imp 4955 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10586 10593
spec 1412 17 2119
spec 10594 5 10595
mp 10527 10596 2119
= 17 789
imp 10598 89
imp 4955 10599
imp 10600 89
imp 10601 89
all 10602
= 336 10561
imp 10604 89
all 10605
imp 10606 89
+ 10566 127
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 10615 89
imp 10559 10616
imp 10617 89
imp 10618 89
imp 252 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
= 169 1043
imp 10628 89
all 10629
imp 10630 89
imp 10631 292
all 10632
all 10633
* 2976 5
s 10635
= 374 10636
imp 10637 89
all 10638
imp 10639 89
* 1 10636
+ 10641 112
= 17 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10640 10647
imp 10648 89
imp 10649 89
imp 10634 10650
imp 10651 89
imp 10652 89
imp 252 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
= 5 6399
imp 10662 89
imp 4876 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10661 10668
spec 1412 112 2119
spec 10669 5 10670
mp 10627 10671 2119
= 7559 1
mp 10598 2119 2119
intro 10674
intro 10675
mp 10600 2119 10676
intro 10677
dne 10678
subst 3393 17 789 10679 3395
= 7559 6399
imp 4876 4198
imp 326 10682
imp 5461 104
imp 1820 10684
all 10685
spec 10686 5 2119
spec 10683 1 10687
= 112 786
imp 10689 89
imp 365 10690
mp 365 2119 2119
intro 10692
intro 10693
mp 10691 2119 10694
intro 10695
dne 10696
mp 365 10688 10697
mp 4955 2119 2119
intro 10699
intro 10700
mp 10600 2119 10701
intro 10702
dne 10703
mp 4955 10698 10704
refl 786
law 10706
subst 10681 5 1 10705 10707
subst 10673 789 17 10680 10708
mp 10689 2119 2119
intro 10710
intro 10711
mp 10691 2119 10712
intro 10713
dne 10714
subst 4994 786 17 10709 10715
mp 3365 2119 10716
intro 10717
gen 10718
mp 10603 10672 10719
intro 10720
dne 10721
mp 37 2119 10722
intro 10723
gen 10724
mp 10552 10597 10725
intro 10726
dne 10727
intro 10728
intro 10729
gen 10730
gen 10731
intro 10732
gen 10733
mp 10533 10546 10734
mp 1442 10503 10735
intro 10736
imp 10552 89
= 112 789
imp 10739 89
imp 4955 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
s 7559
= 7 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 5
= 112 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
imp 10759 89
all 10760
= 234 265
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 263 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
all 10771
spec 559 5 2119
spec 10772 1 10773
spec 557 112 10774
= 127 6399
imp 10776 89
imp 4876 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
spec 10780 1 2119
= 127 245
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 243 10788
imp 10789 89
= 375 265
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 263 10795
imp 10796 89
= 375 284
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 282 10802
imp 10803 89
imp 10797 10804
imp 369 10805
all 10806
all 10807
= 169 378
imp 10809 89
all 10810
imp 10811 89
+ 383 17
= 127 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10812 10818
imp 10819 89
imp 10820 89
imp 10808 10821
imp 10822 89
imp 10823 89
imp 10790 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
spec 4953 17 2119
s 7584
= 237 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 51
= 112 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
* 276 127
s 10845
= 275 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 273
= 234 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
imp 962 10859
imp 1372 10860
all 10861
all 10862
imp 10863 10760
imp 10864 89
imp 10865 89
imp 10844 10866
imp 10867 89
spec 10827 5 2119
mp 10844 2119 2119
= 7 607
imp 10871 89
all 10872
imp 10873 89
* 1 607
+ 10875 5
= 375 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
+ 10343 1
* 2124 234
s 10885
= 10884 10886
imp 10887 89
all 10888
imp 10889 89
* 1 10886
+ 10891 10342
= 375 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10890 10897
imp 10898 89
imp 10883 10899
imp 3159 10900
* 276 375
s 10902
= 275 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 273
= 337 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 749 10916
imp 10631 10917
all 10918
spec 10919 5 2119
spec 10901 1 10920
= 3722 338
imp 10922 89
all 10923
imp 10924 89
= 5112 5
imp 10926 89
all 10927
imp 10928 89
= 374 5
imp 10930 89
all 10931
imp 10932 89
imp 10929 10933
imp 3126 10934
imp 108 3374
imp 2369 10936
all 10937
spec 125 6 2119
spec 10938 375 10939
spec 10935 376 10940
mp 1372 10941 2119
spec 102 375 2119
mp 10925 10942 10943
mp 6211 10921 10944
mp 962 10945 2119
intro 10946
intro 10947
gen 10948
gen 10949
mp 10863 2119 10950
mp 10759 10951 2119
intro 10952
mp 10865 10870 10953
intro 10954
mp 10868 10869 10955
intro 10956
mp 10829 10830 10957
intro 10958
mp 4955 2119 10959
+ 1377 1
* 1643 17
s 10962
= 10961 10963
imp 10964 89
all 10965
imp 10966 89
* 1 10963
+ 10968 1376
= 112 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10967 10974
imp 10975 89
= 336 10963
imp 10977 89
all 10978
imp 10979 89
+ 10968 127
= 112 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
* 2564 112
s 10989
= 297 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 234
= 127 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
= 7 10990
imp 11004 89
all 11005
imp 11006 89
+ 10995 5
= 127 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 4994
imp 11003 11016
* 2976 127
s 11018
= 169 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 17
= 234 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
= 7 11019
imp 11033 89
all 11034
imp 11035 89
+ 11024 5
= 234 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 104
imp 11032 11045
all 11046
= 169 607
imp 11048 89
all 11049
imp 11050 89
+ 10875 17
= 375 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
imp 10883 104
imp 11059 11060
all 11061
all 11062
= 337 685
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 683 11068
imp 11069 89
= 337 835
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 834 11075
imp 11076 89
imp 11077 104
imp 11070 11078
all 11079
all 11080
all 11081
spec 848 17 2119
spec 11082 5 11083
spec 11063 335 11084
spec 11047 112 11085
spec 11017 789 11086
mp 10988 11087 2119
= 297 296
imp 11089 89
all 11090
imp 11091 89
= 2504 376
imp 11093 89
all 11094
imp 11095 89
s 7562
= 7 11097
imp 11098 89
all 11099
imp 11100 89
* 1 11097
+ 11102 5
= 127 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11101 11108
imp 11109 89
+ 378 1
= 11111 10990
imp 11112 89
all 11113
imp 11114 89
+ 10995 377
= 127 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11110 11123
imp 11096 11124
imp 6211 10860
all 11126
spec 11127 127 2119
spec 11125 1 11128
spec 92 335 2119
mp 11092 11129 11130
mp 10759 11131 2119
mp 10976 11088 11132
mp 10739 10960 11133
intro 11134
mp 10742 10783 11135
intro 11136
mp 10782 2119 11137
intro 11138
gen 11139
mp 10761 10775 11140
intro 11141
dne 11142
intro 11143
mp 1356 2119 2119
intro 11145
intro 11146
mp 1358 2119 11147
intro 11148
dne 11149
mp 1356 11144 11150
intro 11151
mp 994 2119 2119
intro 11153
intro 11154
mp 1358 2119 11155
intro 11156
dne 11157
mp 994 11152 11158
intro 11159
mp 1359 2119 2119
intro 11161
intro 11162
mp 1361 2119 11163
intro 11164
dne 11165
mp 1359 11160 11166
intro 11167
mp 252 2119 2119
intro 11169
intro 11170
mp 1361 2119 11171
intro 11172
dne 11173
mp 252 11168 11174
intro 11175
mp 1362 11176 2119
mp 10745 2119 11177
intro 11178
gen 11179
mp 1364 2119 11180
intro 11181
dne 11182
mp 10738 2119 11183
intro 11184
gen 11185
mp 1367 2119 11186
intro 11187
dne 11188
intro 11189
gen 11190
gen 11191
mp 1413 10737 11192
intro 11193
= 5 51
= 17 51
= 336 10831
imp 11197 89
all 11198
imp 11199 89
+ 10836 127
= 112 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 11200 11206
imp 11207 89
= 7 10831
imp 11209 89
all 11210
imp 11211 89
+ 10836 5
= 112 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
imp 11220 3369
imp 11208 11221
s 7587
= 169 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 17
= 127 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
= 7 11223
imp 11237 89
all 11238
imp 11239 89
+ 11228 5
= 127 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
imp 11248 104
imp 11236 11249
all 11250
= 375 685
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 683 11256
imp 11257 89
= 375 835
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 834 11263
imp 11264 89
imp 11265 104
imp 11258 11266
all 11267
all 11268
all 11269
spec 848 5 2119
spec 11270 1 11271
spec 846 0 11272
spec 11251 17 11273
spec 11222 51 11274
mp 1329 11275 2119
mp 252 11276 2119
intro 11277
mp 1329 2119 2119
intro 11279
intro 11280
mp 1331 2119 11281
intro 11282
dne 11283
mp 1329 11278 11284
intro 11285
mp 443 2119 2119
intro 11287
intro 11288
mp 1331 2119 11289
intro 11290
dne 11291
mp 443 11286 11292
intro 11293
mp 1332 2119 2119
intro 11295
intro 11296
mp 1334 2119 11297
intro 11298
dne 11299
mp 1332 11294 11300
intro 11301
mp 1334 2119 11171
intro 11303
dne 11304
mp 252 11302 11305
intro 11306
mp 1335 11307 2119
mp 11196 2119 11308
intro 11309
gen 11310
mp 1337 2119 11311
intro 11312
dne 11313
mp 11195 2119 11314
intro 11315
gen 11316
mp 1340 2119 11317
intro 11318
dne 11319
intro 11320
gen 11321
mp 1344 11194 11322
intro 11323
imp 204 89
spec 780 1 2119
spec 779 5 11326
mp 11325 11327 2119
mp 186 2119 11328
intro 11329
dne 11330
intro 11331
gen 11332
gen 11333
mp 1317 11324 11334
intro 11335
imp 440 1231
= 2 17
imp 11338 89
all 11339
imp 11340 89
= 1233 234
imp 326 1291
imp 11343 89
imp 11344 89
imp 11342 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11341 11359
imp 11360 89
imp 11337 11361
imp 11362 89
* 55 51
= 11364 1
+ 0 5
= 11366 5
+ 0 17
= 11368 17
= 11364 5
= 374 0
imp 11371 89
all 11372
imp 11373 89
imp 11374 1231
= 2 112
imp 11376 89
all 11377
imp 11378 89
= 1233 375
imp 1070 1291
imp 11381 89
imp 11382 89
imp 11380 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11379 11397
imp 11398 89
imp 11375 11399
imp 11400 89
imp 11370 11401
imp 1402 11402
imp 455 11403
imp 1437 11404
imp 11369 11405
= 1233 112
= 336 0
imp 11408 89
all 11409
imp 11410 89
imp 11411 1231
= 2 127
imp 11413 89
all 11414
imp 11415 89
= 1233 337
imp 1796 1291
imp 11418 89
imp 11419 89
imp 11417 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11416 11434
imp 11435 89
imp 11412 11436
imp 11437 89
imp 1284 11438
imp 403 11439
imp 1282 11440
imp 4605 11441
imp 11407 11442
all 11443
+ 0 127
= 11445 127
= 297 0
imp 11447 89
all 11448
imp 11449 89
imp 11450 1231
= 2 234
imp 11452 89
all 11453
imp 11454 89
= 1233 298
imp 1503 1291
imp 11457 89
imp 11458 89
imp 11456 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11455 11473
imp 11474 89
imp 11451 11475
imp 11476 89
imp 1284 11477
imp 4955 11478
imp 1282 11479
imp 1258 11480
imp 11446 11481
all 11482
all 11483
= 2504 0
imp 11485 89
all 11486
imp 11487 89
imp 11488 1231
= 2 375
imp 11490 89
all 11491
imp 11492 89
= 1233 327
imp 2538 1291
imp 11495 89
imp 11496 89
imp 11494 11497
imp 11498 89
imp 11499 89
all 11500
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
imp 11493 11511
imp 11512 89
imp 11489 11513
imp 11514 89
imp 1284 11515
imp 403 11516
imp 1282 11517
imp 326 11518
imp 11342 11519
all 11520
all 11521
all 11522
= 1097 0
imp 11524 89
all 11525
imp 11526 89
imp 11527 1102
= 2 337
imp 11529 89
all 11530
imp 11531 89
= 1233 253
imp 1282 1190
imp 11534 89
imp 11535 89
imp 1147 11536
imp 11537 89
imp 11538 89
imp 11533 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11532 11553
imp 11554 89
imp 11528 11555
imp 11556 89
imp 1096 11557
imp 403 11558
imp 1282 11559
imp 1070 11560
imp 11380 11561
all 11562
all 11563
all 11564
all 11565
spec 4820 0 4821
spec 11566 51 11567
spec 11523 5 11568
spec 11484 1 11569
spec 11444 51 11570
spec 11406 1 11571
spec 3 5 2119
mp 11367 11572 11573
mp 987 11574 2119
mp 455 11575 2119
mp 987 11576 2119
* 238 51
= 11578 1
= 11578 52
refl 11364
law 11581
subst 11580 55 1 9434 11582
subst 11579 52 1 4837 11583
mp 11365 11577 11584
mp 11363 2119 11585
intro 11586
gen 11587
mp 1030 4533 11588
intro 11589
dne 11590
gen 11591
mp 1313 11336 11592
intro 11593
spec 181 375 2119
= 3722 5
imp 11596 89
all 11597
imp 11598 89
= 3051 5
imp 11600 89
all 11601
imp 11602 89
imp 11599 11603
imp 3720 11604
= 3876 17
imp 11606 89
all 11607
imp 11608 89
= 3876 5
imp 11610 89
all 11611
imp 11612 89
imp 108 11613
imp 11609 11614
all 11615
spec 125 376 2119
spec 11616 234 11617
spec 11605 375 11618
mp 1101 11619 2119
mp 1108 11620 10067
mp 4740 11595 11621
intro 11622
dne 11623
intro 11624
mp 1103 2119 11625
+ 298 375
= 11627 327
imp 5461 3487
imp 11629 89
imp 11630 89
imp 2637 11631
imp 11632 89
imp 11633 89
imp 2538 11634
imp 11635 89
imp 11636 89
imp 11628 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
spec 1208 112 2119
+ 337 234
= 11650 298
= 1097 1478
imp 11652 89
all 11653
imp 11654 89
+ 1483 337
= 17 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11655 11661
imp 11662 89
imp 11663 89
imp 1475 11664
imp 11665 89
imp 11666 89
imp 252 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 7841 89
imp 4876 11676
imp 11677 89
imp 11678 89
imp 1538 11679
imp 11680 89
imp 11681 89
imp 11675 11682
imp 11683 89
imp 11684 89
imp 11651 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
spec 11646 17 2119
= 2850 337
= 2504 1513
imp 11696 89
all 11697
imp 11698 89
+ 1518 375
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 89
imp 1510 11708
imp 11709 89
imp 11710 89
imp 252 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 7833 89
imp 4955 11720
imp 11721 89
imp 11722 89
imp 1070 11723
imp 11724 89
imp 11725 89
imp 11719 11726
imp 11727 89
imp 11728 89
imp 11695 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
spec 11691 5 2119
spec 11732 1 2119
mp 1034 2119 2119
mp 1070 2119 2119
mp 1094 2119 2119
mp 1096 10409 2119
intro 11740
mp 1617 11739 11741
intro 11742
mp 1734 11738 11743
intro 11744
mp 1737 11737 11745
intro 11746
mp 1740 11736 11747
intro 11748
mp 11734 11735 11749
intro 11750
mp 11693 11694 11751
intro 11752
mp 11648 11649 11753
intro 11754
intro 11755
mp 1211 11626 11756
intro 11757
intro 11758
intro 11759
intro 11760
intro 11761
intro 11762
gen 11763
gen 11764
gen 11765
gen 11766
gen 11767
gen 11768
gen 11769
mp 1226 11594 11770
intro 11771
imp 1368 89
all 11773
imp 11774 89
imp 1031 11775
all 11776
imp 1341 89
all 11778
imp 11779 89
ind 1031
spec 11778 51 2119
mp 455 11782 2119
intro 11783
mp 11780 11781 11784
imp 6241 89
all 11786
imp 11787 89
spec 11786 58 2119
* 296 112
s 11790
+ 11791 1
= 11792 6216
imp 11793 89
all 11794
imp 11795 89
+ 6221 11790
= 17 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11796 11802
imp 11803 89
imp 11804 89
imp 6214 11805
imp 11806 89
imp 11807 89
imp 252 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 1402 11816
spec 1027 5 2119
spec 11817 1 11818
mp 987 11819 2119
mp 1025 11789 11820
intro 11821
mp 11788 2119 11822
intro 11823
gen 11824
mp 1030 2119 11825
intro 11826
dne 11827
intro 11828
gen 11829
mp 11777 11785 11830
mp 1032 11772 11831
intro 11832
* 296 127
s 11834
+ 11835 1
= 11836 6216
imp 11837 89
all 11838
imp 11839 89
+ 6221 11834
= 17 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 11848 89
imp 6214 11849
imp 11850 89
imp 11851 89
imp 252 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
* 376 234
s 11861
+ 11862 1
= 11863 10561
imp 11864 89
all 11865
imp 11866 89
+ 10566 11861
= 17 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11867 11873
imp 11874 89
imp 11875 89
imp 10559 11876
imp 11877 89
imp 11878 89
imp 252 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
= 7 604
imp 11888 89
all 11889
imp 11890 89
* 1 604
+ 11892 5
= 375 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11891 11898
imp 11899 89
imp 11900 272
imp 10556 11901
all 11902
all 11903
imp 11904 89
imp 11875 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 749 272
imp 10631 11913
all 11914
all 11915
imp 11916 89
imp 10649 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
* 373 17
= 327 908
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 906 11931
imp 11932 89
imp 11933 272
imp 900 11934
all 11935
all 11936
imp 11937 89
imp 896 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
all 11946
all 11947
spec 931 5 2119
spec 11948 1 11949
spec 929 373 11950
spec 11925 11926 11951
* 338 375
s 11953
+ 11954 1
= 11955 10636
imp 11956 89
all 11957
imp 11958 89
+ 10641 11953
= 17 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 11959 11965
imp 11966 89
imp 11967 89
imp 10634 11968
imp 11969 89
imp 11970 89
imp 252 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
* 299 337
s 11980
+ 11981 1
= 11982 3270
imp 11983 89
all 11984
imp 11985 89
+ 3275 11980
= 17 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
imp 11994 89
imp 3268 11995
imp 11996 89
imp 11997 89
imp 252 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
= 112 245
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 243 12011
imp 12012 89
= 234 284
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 282 12018
imp 12019 89
imp 10768 12020
imp 10631 12021
all 12022
all 12023
= 112 11960
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 11959 12029
imp 12030 89
imp 12031 89
imp 12024 12032
imp 12033 89
imp 12034 89
imp 12013 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
spec 12004 5 2119
spec 12038 1 2119
= 237 11223
imp 12043 89
all 12044
imp 12045 89
+ 11228 51
= 127 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12046 12052
imp 12053 89
= 456 376
imp 12055 89
all 12056
imp 12057 89
= 456 338
imp 12059 89
all 12060
imp 12061 89
* 51 127
s 12063
= 7 12064
imp 12065 89
all 12066
imp 12067 89
* 1 12064
+ 12069 5
= 234 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12068 12075
imp 12076 89
imp 12077 11220
imp 12062 12078
spec 11903 0 2119
spec 12079 51 12080
spec 460 234 2119
mp 12058 12081 12082
mp 12054 12083 2119
mp 252 2119 12084
= 5 337
imp 12086 89
* 276 234
s 12088
= 275 12089
imp 12090 89
all 12091
imp 12092 89
* 1 12089
+ 12094 273
= 375 12095
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 12093 12100
imp 12101 89
= 3251 299
imp 12103 89
all 12104
imp 12105 89
= 2125 1043
imp 12107 89
all 12108
imp 12109 89
* 2124 375
s 12111
= 7 12112
imp 12113 89
all 12114
imp 12115 89
* 1 12112
+ 12117 5
= 337 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12116 12123
imp 12124 89
* 2124 127
s 12126
= 7 12127
imp 12128 89
all 12129
imp 12130 89
* 1 12127
+ 12132 5
= 234 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
imp 12125 12140
imp 12110 12141
imp 915 11900
imp 3265 12143
all 12144
spec 12145 6 2119
spec 12142 58 12146
= 2125 6
imp 12148 89
all 12149
imp 12150 89
imp 10933 12151
spec 175 6 2119
spec 12152 337 12153
mp 369 12154 2119
mp 12106 12147 12155
= 374 327
imp 12157 89
all 12158
imp 12159 89
* 373 375
s 12161
= 7 12162
imp 12163 89
all 12164
imp 12165 89
* 1 12162
+ 12167 5
= 337 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12166 12173
imp 12174 89
= 10884 12112
imp 12176 89
all 12177
imp 12178 89
+ 12117 10342
= 337 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
imp 12175 12187
imp 12160 12188
* 276 337
s 12190
= 275 12191
imp 12192 89
all 12193
imp 12194 89
* 1 12191
+ 12196 273
= 298 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12195 12202
imp 12203 89
imp 915 12204
imp 257 12205
all 12206
spec 12207 5 2119
spec 12189 1 12208
mp 369 12209 2119
all 12145
imp 1917 948
all 12212
all 12213
= 374 1043
imp 12215 89
all 12216
imp 12217 89
imp 842 12175
imp 12218 12219
imp 12214 12220
* 168 327
s 12222
= 7 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 5
= 253 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
imp 12236 915
imp 1583 12237
all 12238
all 12239
imp 11900 915
imp 3265 12241
imp 12240 12242
all 12243
* 168 253
s 12245
= 7 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 5
= 1035 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
imp 12259 947
imp 734 12260
all 12261
all 12262
imp 749 947
imp 955 12264
imp 12263 12265
all 12266
all 12267
* 168 1035
s 12269
= 7 12270
imp 12271 89
all 12272
imp 12273 89
* 1 12270
+ 12275 5
= 1156 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12274 12281
imp 12282 89
= 253 742
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 740 12288
imp 12289 89
imp 12283 12290
imp 734 12291
all 12292
all 12293
= 298 861
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 859 12299
imp 12300 89
imp 12301 12236
imp 955 12302
imp 12294 12303
all 12304
all 12305
all 12306
* 168 1156
s 12308
= 7 12309
imp 12310 89
all 12311
imp 12312 89
* 1 12309
+ 12314 5
= 1119 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12313 12320
imp 12321 89
imp 12322 749
imp 734 12323
all 12324
all 12325
imp 962 12259
imp 955 12327
imp 12326 12328
all 12329
all 12330
all 12331
all 12332
= 1148 940
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 938 12338
imp 12339 89
imp 12340 749
imp 734 12341
all 12342
all 12343
= 1156 742
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 740 12349
imp 12350 89
imp 962 12351
imp 955 12352
imp 12344 12353
all 12354
all 12355
all 12356
all 12357
all 12358
spec 971 234 2119
spec 12359 127 12360
spec 12333 112 12361
spec 12307 17 12362
spec 12268 338 12363
spec 12244 5 12364
spec 12221 1 12365
mp 12211 12366 2119
mp 10556 12367 2119
mp 272 12368 2119
mp 11900 12210 12369
mp 12102 12156 12370
intro 12371
= 25 298
imp 12373 89
all 12374
imp 12375 89
imp 4198 89
imp 12377 10933
imp 121 12378
spec 210 5 2119
spec 12379 337 12380
= 374 6
imp 12382 89
all 12383
imp 12384 89
imp 12385 121
spec 492 5 2119
spec 12386 337 12387
mp 10556 12388 2119
mp 12376 12381 12389
mp 12087 12390 2119
mp 369 12372 12391
mp 291 2119 12392
intro 12393
* 6 17
s 12395
+ 12396 1
s 6
* 12398 127
s 12399
= 12397 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 12395
= 234 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
subst 4088 5 337 2119 4350
+ 1045 1
* 1921 127
s 12416
= 12415 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 1044
= 234 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
= 7 6405
imp 12431 89
all 12432
imp 12433 89
* 1 6405
+ 12435 5
= 127 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12434 12441
imp 12442 89
= 1097 6405
imp 12444 89
all 12445
imp 12446 89
+ 12435 337
= 127 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
= 3051 6432
imp 12456 89
all 12457
imp 12458 89
* 1 6432
+ 12460 298
= 234 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12459 12466
imp 12467 89
= 7 6432
imp 12469 89
all 12470
imp 12471 89
+ 12460 5
= 234 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12472 12478
imp 12479 89
imp 12480 10151
imp 12468 12481
= 169 6459
imp 12483 89
all 12484
imp 12485 89
* 1 6459
+ 12487 17
= 375 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12486 12493
imp 12494 89
= 7 6459
imp 12496 89
all 12497
imp 12498 89
+ 12487 5
= 375 12500
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 12499 12505
imp 12506 89
imp 12507 104
imp 12495 12508
all 12509
= 169 12162
imp 12511 89
all 12512
imp 12513 89
+ 12167 17
= 337 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12175 104
imp 12522 12523
all 12524
all 12525
= 298 685
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 683 12531
imp 12532 89
= 298 835
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 834 12538
imp 12539 89
imp 12540 104
imp 12533 12541
all 12542
all 12543
all 12544
spec 848 112 2119
spec 12545 17 12546
spec 12526 337 12547
spec 12510 375 12548
spec 12482 1 12549
* 299 234
s 12551
= 1097 12552
imp 12553 89
all 12554
imp 12555 89
* 1 12552
+ 12557 337
= 375 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12556 12563
imp 12564 89
= 3051 299
imp 12566 89
all 12567
imp 12568 89
= 3876 1043
imp 12570 89
all 12571
imp 12572 89
* 1043 375
s 12574
= 7 12575
imp 12576 89
all 12577
imp 12578 89
* 1 12575
+ 12580 5
= 337 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12579 12586
imp 12587 89
imp 12588 12480
imp 12573 12589
spec 12145 337 2119
spec 12590 375 12591
spec 92 338 2119
mp 12569 12592 12593
mp 12565 12594 2119
mp 12455 12550 12595
= 169 648
imp 12597 89
all 12598
imp 12599 89
* 1 648
+ 12601 17
= 234 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
subst 12609 5 337 2119 2119
mp 12443 12596 12610
subst 12430 375 1 12611 2119
subst 12413 337 5 12414 12612
mp 291 2119 12613
intro 12614
mp 12087 12394 12615
intro 12616
dne 12617
intro 12618
intro 12619
gen 12620
gen 12621
mp 10559 2119 12622
mp 11875 12623 2119
intro 12624
mp 11878 12085 12625
intro 12626
mp 11881 12042 12627
intro 12628
mp 12040 12041 12629
intro 12630
intro 12631
mp 11904 2119 2119
intro 12633
intro 12634
mp 11906 2119 12635
intro 12636
dne 12637
mp 11904 12632 12638
intro 12639
mp 11875 2119 2119
intro 12641
intro 12642
mp 11906 2119 12643
intro 12644
dne 12645
mp 11875 12640 12646
intro 12647
mp 11907 12648 2119
mp 12006 2119 12649
intro 12650
gen 12651
mp 11909 2119 12652
intro 12653
dne 12654
mp 11979 2119 12655
intro 12656
gen 12657
mp 11912 11952 12658
intro 12659
dne 12660
intro 12661
mp 896 2119 2119
intro 12663
intro 12664
mp 977 2119 12665
intro 12666
dne 12667
mp 896 12662 12668
intro 12669
mp 975 2119 2119
intro 12671
intro 12672
mp 977 2119 12673
intro 12674
dne 12675
mp 975 12670 12676
intro 12677
mp 978 2119 2119
intro 12679
intro 12680
mp 980 2119 12681
intro 12682
dne 12683
mp 978 12678 12684
intro 12685
mp 980 2119 11171
intro 12687
dne 12688
mp 252 12686 12689
intro 12690
mp 981 12691 2119
mp 11887 2119 12692
intro 12693
gen 12694
mp 983 2119 12695
intro 12696
dne 12697
mp 11860 2119 12698
intro 12699
gen 12700
mp 986 2119 12701
intro 12702
dne 12703
intro 12704
gen 12705
gen 12706
mp 1028 11833 12707
intro 12708
* 373 337
s 12710
= 7 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 5
= 298 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
imp 12724 89
all 12725
imp 947 89
all 12727
imp 12728 89
= 253 265
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 263 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
all 12739
spec 559 375 2119
spec 12740 234 12741
spec 12729 5 12742
= 169 12711
imp 12744 89
all 12745
imp 12746 89
+ 12716 17
= 298 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12747 12753
imp 12754 89
* 335 298
s 12756
= 7 12757
imp 12758 89
all 12759
imp 12760 89
* 1 12757
+ 12762 5
= 327 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12761 12768
imp 12769 89
* 335 375
s 12771
= 169 12772
imp 12773 89
all 12774
imp 12775 89
* 1 12772
+ 12777 17
= 337 12778
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
imp 12776 12783
imp 12784 89
= 7 12772
imp 12786 89
all 12787
imp 12788 89
+ 12777 5
= 337 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12789 12795
imp 12796 89
imp 12797 104
imp 12785 12798
* 296 337
s 12800
= 169 12801
imp 12802 89
all 12803
imp 12804 89
* 1 12801
+ 12806 17
= 298 12807
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12805 12812
imp 12813 89
= 7 12801
imp 12815 89
all 12816
imp 12817 89
+ 12806 5
= 298 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
imp 12826 104
imp 12814 12827
all 12828
* 373 298
s 12830
= 169 12831
imp 12832 89
all 12833
imp 12834 89
* 1 12831
+ 12836 17
= 327 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12835 12842
imp 12843 89
= 7 12831
imp 12845 89
all 12846
imp 12847 89
+ 12836 5
= 327 12849
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 12848 12854
imp 12855 89
imp 12856 104
imp 12844 12857
all 12858
all 12859
= 253 685
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 683 12865
imp 12866 89
= 253 835
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 834 12872
imp 12873 89
imp 12874 104
imp 12867 12875
all 12876
all 12877
all 12878
spec 848 234 2119
spec 12879 127 12880
spec 12860 17 12881
spec 12829 1 12882
spec 12799 5 12883
imp 12770 12797
imp 1577 12885
imp 900 12237
all 12887
spec 12888 17 2119
spec 12886 1 12889
mp 1911 12890 2119
mp 12724 12891 2119
mp 10883 12884 12892
mp 11059 12893 2119
subst 12770 1 5 12894 2119
mp 12755 2119 12895
intro 12896
gen 12897
mp 12726 12743 12898
intro 12899
dne 12900
intro 12901
intro 12902
intro 12903
gen 12904
gen 12905
gen 12906
gen 12907
gen 12908
gen 12909
gen 12910
mp 972 12709 12911
intro 12912
imp 587 508
imp 469 12914
all 12915
+ 234 17
+ 12917 1
= 12918 5
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12916 12923
imp 12924 89
imp 12925 89
imp 469 12926
imp 12927 89
imp 12928 89
all 12929
+ 1771 1
= 12931 5
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 511 12936
imp 12937 89
imp 12938 89
imp 469 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
spec 521 113 2119
spec 12944 5 12945
imp 947 272
imp 1372 12947
all 12948
all 12949
imp 12950 89
imp 1425 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 915 868
imp 900 12960
all 12961
all 12962
imp 12963 89
all 12964
= 2571 5
imp 12966 89
all 12967
imp 12968 89
imp 3387 508
imp 469 12970
all 12971
= 1104 5
imp 12973 89
all 12974
imp 12975 89
imp 947 868
imp 1372 12977
all 12978
all 12979
imp 12980 89
all 12981
imp 12982 89
imp 12976 12983
imp 12972 12984
imp 469 12985
imp 12236 868
imp 734 12987
all 12988
all 12989
imp 12990 89
all 12991
imp 12992 89
imp 11599 12993
imp 511 12994
imp 469 12995
all 12996
= 1035 742
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 740 13002
imp 13003 89
imp 13004 868
imp 734 13005
all 13006
all 13007
imp 13008 89
all 13009
imp 13010 89
imp 10929 13011
imp 511 13012
imp 469 13013
all 13014
all 13015
spec 881 127 2119
spec 13016 112 13017
spec 12997 17 13018
spec 12986 1 13019
mp 469 13020 2119
mp 12916 13021 2119
= 2571 12917
imp 13023 89
all 13024
imp 13025 89
= 1104 1771
imp 13027 89
all 13028
imp 13029 89
imp 12935 12976
imp 13030 13031
= 3722 17
imp 13033 89
all 13034
imp 13035 89
imp 108 11599
imp 13036 13037
all 13038
spec 125 127 2119
spec 13039 7719 13040
spec 13032 1 13041
= 7719 7719
spec 13024 5 2119
refl 7719
law 13045
mp 13043 13044 13046
intro 13047
mp 13026 13042 13048
mp 12922 13049 2119
mp 12969 13022 13050
imp 12236 272
imp 369 13052
all 13053
all 13054
imp 13055 89
imp 4593 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
= 336 11791
imp 13065 89
all 13066
imp 13067 89
* 1 11791
+ 13069 127
= 5 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
= 127 11893
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 11891 13082
imp 13083 89
= 112 11893
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 11891 13089
imp 13090 89
imp 13084 13091
imp 1372 13092
all 13093
all 13094
imp 13095 89
imp 13077 13096
imp 13097 89
imp 13098 89
all 13099
imp 3387 639
imp 469 13101
all 13102
= 8 375
imp 13104 89
all 13105
imp 13106 89
imp 13107 720
imp 469 13108
all 13109
* 376 127
s 13111
= 169 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 17
= 5 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
= 234 742
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 740 13130
imp 13131 89
imp 13132 756
imp 369 13133
all 13134
all 13135
imp 13136 89
imp 13125 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 504 13142
imp 13110 13143
imp 716 13144
imp 504 591
imp 469 13146
all 13147
= 5 11052
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 11051 13153
imp 13154 89
= 375 908
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 906 13160
imp 13161 89
= 112 908
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 906 13167
imp 13168 89
imp 13162 13169
imp 734 13170
all 13171
all 13172
imp 13173 89
imp 13155 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 587 13179
imp 13148 13180
imp 583 13181
all 13182
spec 772 1 2119
spec 771 5 13184
spec 13183 112 13185
spec 13145 17 13186
mp 465 13187 2119
mp 13103 13188 2119
= 12931 17
imp 13190 89
all 13191
imp 13192 89
= 113 1771
imp 13194 89
all 13195
imp 13196 89
= 128 3557
imp 13198 89
all 13199
imp 13200 89
+ 3557 1
= 13202 5
imp 13203 89
all 13204
imp 13205 89
imp 13206 853
imp 13201 13207
= 2571 17
imp 13209 89
all 13210
imp 13211 89
imp 108 12969
imp 13212 13213
all 13214
spec 125 17 2119
spec 13215 12917 13216
spec 13208 5 13217
+ 17 234
= 13219 12917
spec 13195 234 2119
+ 1 112
= 113 13222
spec 15 17 2119
spec 13223 234 13224
mp 13220 13221 13225
intro 13226
mp 13197 13218 13227
mp 13193 13228 2119
mp 117 13189 13229
= 2504 340
imp 13231 89
all 13232
imp 13233 89
+ 345 375
= 17 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13234 13240
imp 13241 89
imp 12259 272
imp 331 13243
all 13244
all 13245
imp 13246 89
imp 13242 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
spec 13253 1 2119
imp 947 13091
imp 1372 13257
all 13258
all 13259
imp 13260 89
imp 13077 13261
imp 13262 89
spec 13059 17 2119
mp 13077 2119 2119
= 234 12168
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 12166 13270
imp 13271 89
= 127 12168
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 12166 13277
imp 13278 89
imp 13272 13279
imp 3126 13280
= 234 908
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 906 13286
imp 13287 89
imp 13162 13288
imp 331 13289
all 13290
spec 13291 5 2119
spec 13281 1 13292
mp 1372 13293 2119
* 373 327
s 13295
= 7 13296
imp 13297 89
all 13298
imp 13299 89
* 1 13296
+ 13301 5
= 253 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13300 13307
imp 13308 89
imp 13309 13272
imp 3126 13310
imp 12259 13162
imp 331 13312
all 13313
spec 13314 5 2119
spec 13311 1 13315
mp 1372 13316 2119
mp 947 13317 2119
mp 13084 13294 13318
intro 13319
intro 13320
gen 13321
gen 13322
mp 13260 13265 13323
intro 13324
mp 13263 13264 13325
intro 13326
mp 13061 13256 13327
intro 13328
intro 13329
mp 13095 2119 2119
intro 13331
intro 13332
mp 13097 2119 13333
intro 13334
dne 13335
mp 13095 13330 13336
intro 13337
intro 13265
intro 13339
mp 13097 2119 13340
intro 13341
dne 13342
mp 13077 13338 13343
intro 13344
mp 13098 13345 2119
mp 13255 2119 13346
intro 13347
gen 13348
mp 13100 13230 13349
intro 13350
dne 13351
mp 13064 2119 13352
intro 13353
gen 13354
mp 12965 13051 13355
intro 13356
dne 13357
intro 13358
mp 12922 2119 2119
intro 13360
intro 13361
mp 12924 2119 13362
intro 13363
dne 13364
mp 12922 13359 13365
intro 13366
mp 12916 2119 2119
intro 13368
intro 13369
mp 12924 2119 13370
intro 13371
dne 13372
mp 12916 13367 13373
intro 13374
mp 12925 2119 2119
intro 13376
intro 13377
mp 12927 2119 13378
intro 13379
dne 13380
mp 12925 13375 13381
intro 13382
mp 469 2119 2119
intro 13384
intro 13385
mp 12927 2119 13386
intro 13387
dne 13388
mp 469 13383 13389
intro 13390
mp 12928 13391 2119
mp 12959 2119 13392
intro 13393
gen 13394
mp 12930 12946 13395
intro 13396
dne 13397
gen 13398
gen 13399
gen 13400
gen 13401
mp 932 12913 13402
intro 13403
= 169 127
imp 13405 89
all 13406
imp 13407 89
imp 915 13091
imp 13408 13409
all 13410
all 13411
imp 13412 89
all 13413
imp 13414 89
imp 504 13415
all 13416
spec 13416 5 2119
spec 92 5 2119
mp 4542 13418 13419
intro 13420
= 169 335
imp 13422 89
all 13423
imp 13424 89
imp 13425 13409
all 13426
all 13427
imp 13428 89
all 13429
imp 13430 89
imp 646 13431
imp 13416 13432
all 13433
imp 440 869
all 13435
all 13436
imp 13437 89
all 13438
imp 13439 89
imp 11341 13440
ind 13416
= 0 265
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 263 13447
imp 13448 89
imp 11900 13449
imp 440 13450
all 13451
all 13452
spec 13438 0 2119
spec 181 5 2119
imp 97 10933
imp 11374 13456
spec 10938 0 10939
spec 13457 5 13458
mp 440 13459 2119
spec 97 5 2119
mp 11341 13460 13461
mp 4537 13455 13462
intro 13463
dne 13464
intro 13465
intro 13466
gen 13467
gen 13468
mp 13453 13454 13469
intro 13470
intro 13471
mp 13441 13442 13472
mp 504 2119 2119
= 169 296
imp 13475 89
all 13476
imp 13477 89
imp 947 756
imp 13478 13479
all 13480
all 13481
imp 13482 89
all 13483
imp 13484 89
imp 12175 89
all 13486
imp 915 89
all 13488
imp 13489 89
= 327 265
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 263 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
all 13500
spec 559 234 2119
spec 13501 127 13502
spec 13490 5 13503
imp 12236 13169
imp 991 13505
all 13506
all 13507
imp 13508 89
all 13509
imp 13510 89
* 335 234
s 13512
= 169 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 17
= 5 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
imp 13288 13169
imp 900 13527
all 13528
all 13529
imp 13530 89
imp 13526 13531
imp 13532 89
imp 13533 89
all 13534
= 456 234
imp 13536 89
all 13537
imp 13538 89
= 59 375
imp 13540 89
all 13541
imp 13542 89
imp 3387 13543
imp 469 13544
all 13545
* 296 375
s 13547
= 169 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 17
= 5 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
= 375 940
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 938 13566
imp 13567 89
= 112 940
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 938 13573
imp 13574 89
imp 13568 13575
imp 1372 13576
all 13577
all 13578
imp 13579 89
imp 13561 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 3387 13585
imp 13546 13586
imp 13539 13587
= 456 375
imp 13589 89
all 13590
imp 13591 89
= 59 337
imp 13593 89
all 13594
imp 13595 89
imp 504 13596
imp 469 13597
all 13598
= 5 12748
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 12747 13604
imp 13605 89
= 337 12229
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 12227 13611
imp 13612 89
= 112 12229
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 12227 13618
imp 13619 89
imp 13613 13620
imp 734 13621
all 13622
all 13623
imp 13624 89
imp 13606 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13107 13630
imp 13599 13631
imp 13592 13632
all 13633
= 298 742
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 740 13639
imp 13640 89
imp 13641 756
imp 734 13642
all 13643
all 13644
imp 13645 89
imp 730 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 504 13651
imp 723 13652
imp 716 13653
all 13654
all 13655
spec 772 5 2119
spec 13656 112 13657
spec 13634 17 13658
spec 13588 1 13659
mp 583 13660 2119
= 8 337
imp 13662 89
all 13663
imp 13664 89
imp 13665 13543
imp 469 13666
spec 13667 1 2119
mp 469 13668 2119
imp 12969 108
imp 2407 13670
spec 125 1 2119
spec 124 112 13672
spec 13671 234 13673
mp 587 13674 2119
mp 2777 13675 2119
mp 13107 13669 13676
intro 13677
intro 13678
gen 13679
mp 594 13661 13680
= 3722 127
imp 13682 89
all 13683
imp 13684 89
imp 10929 108
imp 12376 13686
spec 124 375 13672
spec 13687 112 13688
* 335 337
s 13690
= 7 13691
imp 13692 89
all 13693
imp 13694 89
* 1 13691
+ 13696 5
= 298 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 13695 13702
imp 13703 89
= 8 298
imp 13705 89
all 13706
imp 13707 89
imp 13704 13708
= 8 327
imp 13710 89
all 13711
imp 13712 89
imp 947 13713
all 13714
= 8 253
imp 13716 89
all 13717
imp 13718 89
imp 12736 13719
all 13720
all 13721
spec 777 375 2119
spec 13722 234 13723
spec 13715 17 13724
spec 13709 1 13725
mp 12175 13726 2119
mp 13665 13689 13727
mp 13685 13728 2119
mp 587 13681 13729
imp 12259 13575
imp 6211 13731
all 13732
all 13733
imp 13734 89
all 13735
imp 13736 89
spec 13735 1 2119
= 5 234
imp 13739 89
= 374 337
imp 13741 89
all 13742
imp 13743 89
= 375 12849
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 12848 13749
imp 13750 89
= 127 12849
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 12848 13756
imp 13757 89
imp 13751 13758
imp 13744 13759
= 234 12229
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 12227 13765
imp 13766 89
imp 13613 13767
imp 369 13768
all 13769
spec 13770 5 2119
spec 13760 1 13771
mp 900 13772 2119
* 373 253
s 13774
= 7 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 5
= 1035 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
imp 13788 13751
imp 13744 13789
imp 12283 13613
imp 369 13791
all 13792
spec 13793 5 2119
spec 13790 1 13794
mp 900 13795 2119
mp 12236 13796 2119
mp 13288 13773 13797
intro 13798
spec 12379 234 12380
spec 12386 234 12387
mp 991 13801 2119
mp 2513 13800 13802
mp 13740 13803 2119
mp 900 13799 13804
mp 13169 2119 13805
intro 13806
* 6 298
s 13808
= 169 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 17
= 127 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
subst 4088 5 234 2119 4350
* 376 327
s 13824
= 7 13825
imp 13826 89
all 13827
imp 13828 89
* 1 13825
+ 13830 5
= 253 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
* 338 298
s 13839
= 7 13840
imp 13841 89
all 13842
imp 13843 89
* 1 13840
+ 13845 5
= 127 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13844 13851
imp 13852 89
= 336 13825
imp 13854 89
all 13855
imp 13856 89
+ 13830 127
= 253 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13857 13863
imp 13864 89
* 338 253
s 13866
= 297 13867
imp 13868 89
all 13869
imp 13870 89
* 1 13867
+ 13872 234
= 1035 13873
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 13871 13878
imp 13879 89
= 7 13867
imp 13881 89
all 13882
imp 13883 89
+ 13872 5
= 1035 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13884 13890
imp 13891 89
imp 13892 4994
imp 13880 13893
* 299 1035
s 13895
= 169 13896
imp 13897 89
all 13898
imp 13899 89
* 1 13896
+ 13901 17
= 1156 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13900 13907
imp 13908 89
= 7 13896
imp 13910 89
all 13911
imp 13912 89
+ 13901 5
= 1156 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13913 13919
imp 13920 89
imp 13921 104
imp 13909 13922
all 13923
* 373 1156
s 13925
= 169 13926
imp 13927 89
all 13928
imp 13929 89
* 1 13926
+ 13931 17
= 1119 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13930 13937
imp 13938 89
= 7 13926
imp 13940 89
all 13941
imp 13942 89
+ 13931 5
= 1119 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13943 13949
imp 13950 89
imp 13951 104
imp 13939 13952
all 13953
all 13954
= 1148 685
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 683 13960
imp 13961 89
= 1148 835
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 834 13967
imp 13968 89
imp 13969 104
imp 13962 13970
all 13971
all 13972
all 13973
spec 848 327 2119
spec 13974 298 13975
spec 13955 234 13976
spec 13924 112 13977
spec 13894 1 13978
mp 13865 13979 2119
mp 13838 13980 2119
subst 13853 112 1 13981 2119
intro 13982
* 6 253
s 13984
= 169 13985
imp 13986 89
all 13987
imp 13988 89
* 1 13985
+ 13990 17
= 1035 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13989 13996
imp 13997 89
subst 10191 234 5 13823 10252
subst 13998 5 234 13999 2119
mp 13838 13983 14000
subst 13822 234 5 13823 14001
mp 13169 2119 14002
intro 14003
mp 13740 13807 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
gen 14010
mp 13508 13738 14011
intro 14012
intro 14013
mp 13530 2119 2119
intro 14015
intro 14016
mp 13532 2119 14017
intro 14018
dne 14019
mp 13530 14014 14020
intro 14021
mp 13526 2119 2119
intro 14023
intro 14024
mp 13532 2119 14025
intro 14026
dne 14027
mp 13526 14022 14028
intro 14029
mp 13533 14030 2119
mp 13737 2119 14031
intro 14032
gen 14033
mp 13535 13730 14034
intro 14035
dne 14036
mp 13511 2119 14037
intro 14038
gen 14039
mp 13487 13504 14040
intro 14041
dne 14042
mp 13485 2119 14043
intro 14044
gen 14045
mp 13414 13474 14046
intro 14047
dne 14048
intro 14049
= 25 168
imp 14051 89
all 14052
imp 14053 89
imp 186 108
imp 14054 14055
spec 124 193 13672
spec 14056 17 14057
spec 102 1 2119
mp 102 14058 14059
mp 646 14060 2119
mp 504 14050 14061
intro 14062
intro 14063
gen 14064
mp 13434 13473 14065
mp 13417 13421 14066
intro 14067
intro 14068
intro 14069
gen 14070
gen 14071
gen 14072
gen 14073
mp 882 13404 14074
intro 14075
+ 693 5
= 14077 234
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 834 14082
imp 14083 89
+ 693 17
= 14085 234
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 683 14090
imp 14091 89
= 374 13513
imp 14093 89
all 14094
imp 14095 89
* 13513 1
+ 14097 112
= 14098 375
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14096 14103
imp 14104 89
= 7 13513
imp 14106 89
all 14107
imp 14108 89
+ 14097 5
= 14110 375
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14109 14115
imp 14116 89
imp 14117 4198
imp 14105 14118
* 13548 1
+ 14120 17
= 14121 337
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 13552 14126
imp 14127 89
= 7 13548
imp 14129 89
all 14130
imp 14131 89
+ 14120 5
= 14133 337
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 104
imp 14128 14141
all 14142
= 805 298
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 804 14148
imp 14149 89
= 528 298
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 526 14155
imp 14156 89
imp 14157 104
imp 14150 14158
all 14159
all 14160
spec 824 127 2119
spec 14161 258 14162
spec 14143 5 14163
spec 14119 1 14164
+ 13518 5
= 375 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14109 14171
imp 14172 89
imp 14173 14117
* 736 1
+ 14175 5
= 14176 337
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 740 14181
imp 14182 89
imp 749 14183
all 14184
= 298 265
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 263 14190
imp 14191 89
= 542 298
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 263 14197
imp 14198 89
imp 14192 14199
all 14200
all 14201
spec 829 127 2119
spec 14202 112 14203
spec 14185 17 14204
spec 14174 5 14205
mp 692 14206 2119
mp 14092 14165 14207
spec 14174 1 14205
mp 842 14209 2119
mp 14084 14208 14210
intro 14211
intro 14212
gen 14213
gen 14214
gen 14215
gen 14216
gen 14217
mp 849 14076 14218
intro 14219
mp 263 2119 2119
intro 14221
intro 14222
mp 271 2119 14223
intro 14224
dne 14225
mp 263 2119 14226
mp 269 2119 2119
intro 14228
intro 14229
mp 271 2119 14230
intro 14231
dne 14232
spec 14087 1 2119
* 651 5
+ 14235 17
= 14236 1
subst 10256 127 265 2119 10395
= 14236 42
= 693 684
spec 66 259 2119
spec 14240 1 14241
refl 542
law 14243
subst 14239 541 264 14242 14244
subst 14237 265 127 14238 14245
mp 543 14234 14246
intro 14247
mp 14089 2119 14248
intro 14249
gen 14250
mp 268 14233 14251
intro 14252
dne 14253
mp 546 14227 14254
intro 14255
intro 14256
gen 14257
gen 14258
gen 14259
gen 14260
mp 830 14220 14261
intro 14262
imp 791 89
all 14264
+ 786 17
= 787 14266
= 10371 13222
imp 14268 4880
spec 10379 17 10380
spec 14269 786 14270
+ 7559 127
= 14272 1
+ 6399 112
+ 7559 112
= 14274 14275
imp 504 4198
imp 121 14277
spec 214 5 2119
spec 14278 1 14279
= 374 296
imp 14281 89
all 14282
imp 14283 89
+ 1376 112
= 14285 375
+ 6399 127
= 14287 375
imp 14288 204
imp 14286 14289
imp 2848 14290
+ 377 127
= 14292 337
+ 7962 234
= 14294 337
imp 14295 204
imp 14293 14296
imp 2986 14297
all 14298
= 2504 299
imp 14300 89
all 14301
imp 14302 89
+ 339 234
= 14304 298
+ 7802 17
= 14306 298
imp 14307 204
imp 14305 14308
imp 14303 14309
all 14310
all 14311
+ 300 112
= 14313 327
* 299 1
+ 14315 17
= 14316 327
imp 14317 204
imp 14314 14318
imp 3983 14319
all 14320
all 14321
all 14322
= 787 253
= 790 253
imp 14325 204
imp 14324 14326
imp 785 14327
all 14328
all 14329
all 14330
all 14331
spec 799 234 2119
spec 14332 127 14333
spec 14323 17 14334
spec 14312 112 14335
spec 14299 1 14336
spec 14291 5 14337
mp 14284 14338 2119
mp 791 14339 2119
mp 788 14340 2119
mp 108 14280 14341
= 14272 375
= 14274 375
imp 14344 504
imp 14343 14345
imp 3555 14346
+ 377 234
= 14348 337
+ 7962 127
= 14350 337
imp 14351 204
imp 14349 14352
imp 3685 14353
all 14354
+ 339 375
= 14356 298
imp 14357 14308
imp 3844 14358
all 14359
all 14360
spec 14323 112 14334
spec 14361 17 14362
spec 14355 5 14363
spec 14347 1 14364
mp 785 14365 2119
mp 788 14366 2119
mp 791 14367 2119
mp 204 14342 14368
subst 4088 5 1 14369 4350
subst 2315 1 5 14370 2317
refl 14266
law 14372
subst 14276 5 1 14371 14373
= 1 14285
refl 790
law 14376
subst 14375 790 234 2119 14377
subst 10240 790 14266 14374 14378
subst 14273 234 14266 14379 2119
mp 14267 14271 14380
mp 3365 2119 14381
intro 14382
gen 14383
mp 14265 2119 14384
intro 14385
dne 14386
mp 37 2119 14387
intro 14388
gen 14389
mp 808 2119 14390
intro 14391
dne 14392
intro 14393
mp 816 2119 2119
intro 14395
intro 14396
mp 818 2119 14397
intro 14398
dne 14399
mp 816 14394 14400
intro 14401
mp 526 2119 2119
intro 14403
intro 14404
mp 818 2119 14405
intro 14406
dne 14407
mp 526 14402 14408
intro 14409
mp 819 14410 2119
intro 14411
mp 809 2119 2119
intro 14413
intro 14414
mp 811 2119 14415
intro 14416
dne 14417
mp 809 14412 14418
intro 14419
mp 804 2119 2119
intro 14421
intro 14422
mp 811 2119 14423
intro 14424
dne 14425
mp 804 14420 14426
intro 14427
mp 812 14428 2119
intro 14429
intro 14430
gen 14431
gen 14432
gen 14433
gen 14434
mp 825 14263 14435
intro 14436
s 14272
+ 14438 1
= 14439 14272
imp 14440 89
all 14441
imp 14442 89
spec 181 787 2119
+ 14285 1
= 14445 14272
imp 14446 89
all 14447
imp 14448 89
= 14439 14285
imp 14450 89
all 14451
imp 14452 89
+ 7562 234
s 14454
+ 14455 1
+ 7558 127
= 14456 14457
imp 14458 89
all 14459
imp 14460 89
+ 14457 1
= 14462 5
imp 14463 89
all 14464
imp 14465 89
= 14456 5
imp 14467 89
all 14468
imp 14469 89
imp 14466 14470
imp 14461 14471
* 338 127
+ 14473 375
s 14474
+ 14475 1
= 14476 17
imp 14477 89
all 14478
imp 14479 89
= 14476 5
imp 14481 89
all 14482
imp 14483 89
imp 108 14484
imp 14480 14485
all 14486
s 787
spec 125 14488 2119
spec 14487 790 14489
spec 14472 787 14490
+ 7559 296
+ 14492 1
= 14493 14285
imp 14494 89
all 14495
imp 14496 89
= 14439 14492
imp 14498 89
all 14499
imp 14500 89
+ 7562 376
= 14456 14502
imp 14503 89
all 14504
imp 14505 89
+ 14502 1
= 14507 5
imp 14508 89
all 14509
imp 14510 89
imp 14511 14470
imp 14506 14512
+ 786 335
spec 14487 14514 14489
spec 14513 790 14515
+ 7559 335
+ 14517 1
= 14518 14492
imp 14519 89
all 14520
imp 14521 89
= 14439 14517
imp 14523 89
all 14524
imp 14525 89
+ 7562 296
= 14456 14527
imp 14528 89
all 14529
imp 14530 89
+ 14527 1
= 14532 5
imp 14533 89
all 14534
imp 14535 89
imp 14536 14470
imp 14531 14537
+ 786 373
spec 14487 14539 14489
spec 14538 14514 14540
= 14488 14539
= 14438 1
imp 14543 14470
spec 110 14488 2119
spec 14544 14539 14545
= 1 14517
addS 786 112
law 14548
refl 14539
law 14550
subst 14547 14539 14488 14549 14551
mp 14542 14546 14552
mp 14526 14541 14553
+ 7559 1
= 14555 7559
imp 14556 89
all 14557
imp 14558 89
+ 7562 1
= 14560 7562
imp 14561 89
all 14562
imp 14563 89
+ 7562 5
= 14532 14565
imp 14566 89
all 14567
imp 14568 89
imp 3382 14569
imp 14564 14570
+ 14473 1
= 14572 14473
imp 14573 89
all 14574
imp 14575 89
+ 14473 17
+ 14577 1
+ 14473 5
= 14578 14579
imp 14580 89
all 14581
imp 14582 89
imp 108 14583
imp 14576 14584
all 14585
+ 12551 1
= 14587 112
imp 14588 89
all 14589
imp 14590 89
+ 12551 17
+ 14592 1
= 14593 135
imp 14594 89
all 14595
imp 14596 89
imp 108 14597
imp 14591 14598
all 14599
all 14600
spec 144 786 2119
spec 14601 786 14602
spec 14586 373 14603
spec 14571 335 14604
spec 92 786 2119
mp 14559 14605 14606
mp 785 14607 2119
mp 14522 14554 14608
mp 14501 14516 14609
+ 1376 1
= 14611 14285
imp 14612 89
all 14613
imp 14614 89
= 14493 1376
imp 14616 89
all 14617
imp 14618 89
= 14507 7558
imp 14620 89
all 14621
imp 14622 89
+ 7558 1
= 14624 5
imp 14625 89
all 14626
imp 14627 89
imp 14628 14511
imp 14623 14629
+ 14473 338
+ 14631 1
= 14632 17
imp 14633 89
all 14634
imp 14635 89
= 14632 5
imp 14637 89
all 14638
imp 14639 89
imp 108 14640
imp 14636 14641
all 14642
spec 125 14514 2119
spec 14643 789 14644
spec 14630 790 14645
* 296 168
+ 14647 1
= 14648 1376
imp 14649 89
all 14650
imp 14651 89
= 14493 14647
imp 14653 89
all 14654
imp 14655 89
* 376 373
= 14507 14657
imp 14658 89
all 14659
imp 14660 89
+ 14657 1
= 14662 5
imp 14663 89
all 14664
imp 14665 89
imp 14666 14511
imp 14661 14667
* 335 6
spec 14643 14669 14644
spec 14668 789 14670
= 14514 14669
= 14492 1
imp 14673 14511
spec 110 14514 2119
spec 14674 14669 14675
= 1 14647
mulS 335 5
law 14678
refl 14669
law 14680
subst 14677 14669 14514 14679 14681
mp 14672 14676 14682
mp 14656 14671 14683
= 14662 377
imp 14685 89
all 14686
imp 14687 89
imp 10933 14688
imp 11096 14689
= 1097 338
imp 14691 89
all 14692
imp 14693 89
+ 6402 1
= 14695 339
imp 14696 89
all 14697
imp 14698 89
imp 108 14699
imp 14694 14700
all 14701
* 299 17
+ 14703 1
= 14704 148
imp 14705 89
all 14706
imp 14707 89
imp 108 14708
imp 3055 14709
all 14710
all 14711
spec 157 335 2119
spec 14712 335 14713
spec 14702 6 14714
spec 14690 1 14715
mp 11092 14716 11130
mp 186 14717 2119
mp 14652 14684 14718
mp 14619 14646 14719
= 790 790
spec 14613 17 2119
mp 14721 14722 14377
intro 14723
mp 14615 14720 14724
mp 14497 14610 14725
mp 14453 14491 14726
= 790 787
= 14285 1
imp 14729 14466
spec 110 790 2119
spec 14730 787 14731
= 1 14272
refl 787
law 14734
subst 14733 787 234 2119 14735
subst 14729 234 787 14736 2119
mp 14728 14732 14737
mp 14449 14727 14738
mp 14443 14444 14739
intro 14740
mp 186 14741 11328
intro 14742
dne 14743
intro 14744
intro 14745
intro 14746
gen 14747
gen 14748
gen 14749
gen 14750
gen 14751
gen 14752
mp 800 14437 14753
intro 14754
imp 2315 89
spec 210 1 2119
spec 209 5 14757
imp 512 504
spec 206 5 2119
spec 14759 1 14760
mp 200 14761 2119
mp 204 14758 14762
imp 4198 121
spec 110 5 2119
spec 14764 1 14765
subst 2315 1 5 2119 2317
mp 104 14766 14767
mp 108 2119 14768
intro 14769
mp 14756 14763 14770
intro 14771
gen 14772
gen 14773
mp 781 14755 14774
intro 14775
+ 5 264
= 14777 127
spec 2405 264 2119
* 5 651
+ 17 14780
= 14781 1
= 25 42
spec 15 5 2119
spec 14783 264 14784
subst 14782 265 127 14238 14785
mp 14778 14779 14786
intro 14787
mp 2407 2119 14788
intro 14789
gen 14790
mp 268 14233 14791
intro 14792
dne 14793
intro 14794
gen 14795
gen 14796
gen 14797
gen 14798
mp 778 14776 14799
intro 14800
* 6 234
s 14802
* 14803 1
* 13513 17
s 14805
= 14804 14806
imp 14807 89
all 14808
imp 14809 89
imp 4321 14810
all 14811
imp 14812 89
all 14813
imp 204 591
imp 469 14815
all 14816
* 6 375
s 14818
* 14819 1
* 12162 17
s 14821
= 14820 14822
imp 14823 89
all 14824
imp 14825 89
imp 646 14826
all 14827
imp 14828 89
all 14829
imp 14830 89
imp 14817 14831
imp 583 14832
spec 665 17 2119
spec 14833 5 14834
mp 716 14835 2119
mp 723 14836 2119
+ 13518 112
= 5 14838
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 14096 14843
imp 14844 89
imp 915 13169
imp 900 14846
all 14847
all 14848
imp 14849 89
imp 14845 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
s 14235
* 650 234
+ 14857 17
* 14856 14858
+ 234 14859
= 14860 685
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 683 14865
imp 14866 89
* 13548 112
s 14868
* 13547 337
+ 14870 127
* 14869 14871
+ 337 14872
= 14873 742
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 740 14878
imp 14879 89
imp 749 14880
imp 734 14881
all 14882
all 14883
imp 14884 89
imp 14867 14885
imp 14886 89
s 541
* 258 127
+ 14889 5
* 14888 14890
+ 127 14891
spec 14853 14892 2119
= 25 650
imp 14894 89
all 14895
imp 14896 89
imp 121 12385
spec 175 5 2119
spec 14898 258 14899
= 128 650
imp 14901 89
all 14902
imp 14903 89
imp 12969 121
imp 2745 14905
= 128 17
imp 14907 89
all 14908
imp 14909 89
imp 108 853
imp 14910 14911
all 14912
spec 125 5 2119
spec 14913 112 14914
spec 14906 258 14915
mp 2374 14916 2119
+ 12063 1
= 14918 650
imp 14919 89
all 14920
imp 14921 89
= 128 12063
imp 14923 89
all 14924
imp 14925 89
* 51 234
= 2571 14927
imp 14928 89
all 14929
imp 14930 89
+ 14927 1
= 14932 5
imp 14933 89
all 14934
imp 14935 89
imp 14936 12969
imp 14931 14937
= 1104 17
imp 14939 89
all 14940
imp 14941 89
imp 108 12976
imp 14942 14943
all 14944
spec 125 112 2119
spec 14945 7587 14946
spec 14938 258 14947
= 112 7587
imp 4994 12969
spec 110 112 2119
spec 14950 7587 14951
= 1 12063
spec 56 112 2119
refl 7587
law 14955
subst 14953 7587 112 14954 14956
mp 14949 14952 14957
mp 14926 14948 14958
= 14932 786
imp 14960 89
all 14961
imp 14962 89
imp 12969 14963
imp 6261 14964
= 456 296
imp 14966 89
all 14967
imp 14968 89
+ 7584 1
= 14970 1376
imp 14971 89
all 14972
imp 14973 89
imp 108 14974
imp 14969 14975
all 14976
= 14970 148
imp 14978 89
all 14979
imp 14980 89
imp 108 14981
imp 716 14982
all 14983
all 14984
spec 157 51 2119
spec 14985 168 14986
spec 14977 112 14987
spec 14965 112 14988
mp 6257 14989 6270
spec 92 112 2119
mp 4153 14990 14991
mp 14922 14959 14992
mp 14904 14917 14993
mp 14897 14900 14994
mp 683 2119 14995
* 1 14890
+ 14997 127
* 14998 259
+ 14999 5
= 14892 15000
spec 14862 14998 2119
s 693
* 15003 14858
+ 234 15004
* 1 14858
+ 15006 234
* 15007 651
+ 15008 17
= 15005 15009
s 14097
* 13512 375
+ 15012 5
* 15011 15013
+ 375 15014
* 1 15013
+ 15016 375
* 15017 13513
+ 15018 5
= 15015 15019
all 15020
s 14120
* 13547 17
+ 15023 5
* 15022 15024
+ 17 15025
* 1 15024
+ 15027 17
* 15028 13548
+ 15029 5
= 15026 15030
all 15031
all 15032
spec 678 258 2119
spec 15033 127 15034
spec 15021 5 15035
spec 15010 1 15036
mp 15001 15002 15037
intro 15038
mp 14864 14996 15039
intro 15040
mp 14867 2119 15041
= 14175 14872
imp 15043 89
all 15044
imp 15045 89
* 12711 1
= 15047 5
imp 15048 89
all 15049
imp 15050 89
+ 298 5
= 15052 12748
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 12747 15057
imp 15058 89
imp 15051 15059
imp 12755 15060
+ 15012 112
* 14806 15062
= 169 12757
imp 15064 89
all 15065
imp 15066 89
+ 12762 17
= 327 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15067 15073
imp 15074 89
* 12757 1
= 15076 5
imp 15077 89
all 15078
imp 15079 89
+ 327 5
= 15081 15068
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15067 15086
imp 15087 89
imp 15080 15088
imp 15075 15089
all 15090
= 169 13296
imp 15092 89
all 15093
imp 15094 89
+ 13301 17
= 253 15096
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15095 15101
imp 15102 89
* 13296 1
= 15104 5
imp 15105 89
all 15106
imp 15107 89
+ 253 5
= 15109 15096
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 15095 15114
imp 15115 89
imp 15108 15116
imp 15103 15117
all 15118
all 15119
= 1035 685
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 683 15125
imp 15126 89
+ 1035 5
= 15128 685
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 683 15133
imp 15134 89
imp 697 15135
imp 15127 15136
all 15137
all 15138
all 15139
spec 711 375 2119
spec 15140 234 15141
spec 15120 5 15142
spec 15091 1 15143
spec 15061 15063 15144
mp 749 15145 2119
= 14175 14869
imp 15147 89
all 15148
imp 15149 89
* 376 337
s 15151
* 15152 127
s 15153
= 15047 15154
imp 15155 89
all 15156
imp 15157 89
* 15154 5
= 15047 15159
imp 15160 89
all 15161
imp 15162 89
imp 15158 15163
= 15076 17
imp 15165 89
all 15166
imp 15167 89
= 15076 69
imp 15169 89
all 15170
imp 15171 89
imp 15168 15172
all 15173
spec 489 14803 2119
spec 15174 14806 15175
spec 15164 15062 15176
= 7 375
imp 15178 89
all 15179
imp 15180 89
* 6 337
s 15182
* 15183 1
= 15184 15154
imp 15185 89
all 15186
imp 15187 89
imp 15181 15188
spec 15189 5 2119
mp 734 15190 2119
mp 15150 15177 15191
mp 15046 15146 15192
intro 15193
intro 15194
gen 15195
gen 15196
mp 14884 15042 15197
intro 15198
mp 14887 14893 15199
intro 15200
mp 14855 2119 15201
intro 15202
gen 15203
mp 14814 14837 15204
intro 15205
dne 15206
intro 15207
intro 15208
intro 15209
gen 15210
gen 15211
gen 15212
gen 15213
mp 773 14801 15214
intro 15215
mp 683 2119 2119
intro 15217
intro 15218
mp 691 2119 15219
intro 15220
dne 15221
mp 683 2119 15222
mp 689 2119 2119
intro 15224
intro 15225
mp 691 2119 15226
intro 15227
dne 15228
+ 375 17
= 15230 14838
imp 15231 89
all 15232
imp 15233 89
= 14097 17
imp 15235 89
all 15236
+ 13553 127
= 1467 15238
imp 15239 89
all 15240
imp 15241 89
* 8 13513
+ 15243 112
= 15230 15244
spec 15240 8 2119
* 18 13548
+ 15247 127
= 13222 15248
* 5 13513
+ 15250 112
subst 10078 375 15251 2119 10187
* 17 13548
+ 15253 127
+ 15254 1
= 15255 15248
* 13548 5
= 1 15257
refl 14097
law 15259
subst 15258 14097 17 2119 15260
subst 3393 17 14097 15261 3395
+ 15254 15257
= 15263 1
* 1 8231
+ 5020 112
+ 8232 15266
+ 5 15267
+ 8760 15268
+ 15265 15269
+ 1 15270
= 1 15248
= 15248 1
+ 8232 5020
+ 5 15274
+ 8760 15275
+ 15265 15276
+ 1 15277
+ 15278 112
+ 8252 5022
+ 17 15280
+ 6086 15281
+ 9468 15282
+ 5 15283
+ 15284 127
= 15285 1
+ 15277 112
+ 1 15287
+ 15283 127
+ 5 15289
= 15290 8
= 15289 1
+ 15276 112
+ 15265 15293
+ 15282 127
+ 9468 15295
+ 9468 1
= 15296 15297
= 15295 1
+ 15275 112
+ 8760 15300
+ 15281 127
+ 6086 15302
+ 6086 1
= 15303 15304
= 15302 1
+ 15274 112
+ 5 15307
+ 15280 127
+ 17 15309
= 15310 25
+ 15280 1
+ 5022 1
+ 8252 15313
= 15312 15314
+ 8389 5
+ 15316 1
+ 8389 8
= 15317 15318
all 15319
spec 23 8232 2119
spec 15320 5020 15321
spec 15315 112 15322
refl 15308
law 15324
subst 15311 15307 15267 15323 15325
+ 15281 1
+ 17 15312
= 15327 15328
+ 112 8
= 159 15330
all 15331
spec 23 5 2119
spec 15332 15274 15333
spec 15329 112 15334
subst 15306 15308 15268 15326 15335
refl 15301
law 15337
subst 15305 15300 15268 15336 15338
+ 15282 1
+ 6086 15327
= 15340 15341
+ 6088 5
+ 15343 1
+ 6088 8
= 15344 15345
all 15346
spec 23 8760 2119
spec 15347 15275 15348
spec 15342 112 15349
subst 15299 15301 15269 15339 15350
refl 15294
law 15352
subst 15298 15293 15269 15351 15353
+ 15283 1
+ 9468 15340
= 15355 15356
+ 9475 5
+ 15358 1
+ 9475 8
= 15359 15360
all 15361
spec 23 15265 2119
spec 15362 15276 15363
spec 15357 112 15364
subst 15292 15294 15270 15354 15365
refl 15288
law 15367
subst 15291 15287 15270 15366 15368
+ 15284 1
+ 5 15355
= 15370 15371
spec 23 1 2119
spec 22 15277 15373
spec 15372 112 15374
subst 15286 15288 15271 15369 15375
= 15248 10371
= 15247 1
+ 8231 234
+ 51 15379
* 13 15380
+ 5 17
+ 8223 375
+ 51 15383
* 15382 15384
= 15385 1
+ 15265 8760
+ 1 15387
+ 15388 15275
+ 9468 6086
+ 5 15390
+ 15391 15281
= 15392 1
+ 15387 15275
+ 1 15394
+ 15390 15281
+ 5 15396
= 15397 8
+ 15390 1
+ 9468 15304
= 15399 15400
spec 15362 8760 15363
spec 15401 15275 15402
refl 15395
law 15404
subst 15398 15394 15277 15403 15405
+ 15391 1
+ 5 15399
= 15407 15408
spec 22 15387 15373
spec 15409 15275 15410
subst 15393 15395 15278 15406 15411
* 1 15380
* 5 15380
+ 15413 15414
* 5 15384
* 17 15384
+ 15416 15417
= 15418 1
+ 15388 15414
+ 15391 15417
= 15421 15407
= 15417 1
* 5 15379
+ 4834 15424
* 17 51
* 17 15383
+ 15426 15427
= 15428 1
+ 5 15424
+ 17 15427
= 15431 25
+ 8223 1
* 17 15433
+ 8252 70
= 15434 15435
spec 9416 8231 9417
spec 15436 234 15437
refl 15430
law 15439
subst 15432 15424 15274 15438 15440
+ 1 15427
= 15428 15442
spec 53 5 2119
refl 15425
law 15445
subst 15443 4834 5 15444 15446
subst 15429 15430 15275 15441 15447
* 17 456
+ 15426 70
= 15449 15450
spec 9416 51 9417
spec 15451 15379 15452
subst 15423 15425 15275 15448 15453
refl 15420
law 15455
subst 15422 15414 15275 15454 15456
+ 1 15417
= 15418 15458
= 15416 1
* 1 15379
+ 52 15461
* 5 15383
+ 4834 15463
= 15464 1
+ 1 15461
+ 5 15463
= 15467 8
* 5 15433
+ 9468 59
= 15469 15470
spec 74 1 2119
spec 73 8231 15472
spec 15471 234 15473
refl 15466
law 15475
subst 15468 15461 15387 15474 15476
+ 1 15463
= 15464 15478
refl 15462
law 15480
subst 15479 52 1 4837 15481
subst 15465 15466 15388 15477 15482
* 5 456
+ 4834 59
= 15484 15485
spec 73 51 15472
spec 15486 15379 15487
subst 15460 15462 15388 15483 15488
refl 15415
law 15490
subst 15459 15413 15388 15489 15491
subst 15419 15420 15389 15457 15492
* 15382 1
+ 59 70
= 15494 15495
spec 80 1 2119
spec 79 5 15497
spec 15496 15380 15498
subst 15386 15415 15389 15493 15499
subst 15386 15389 15278 15412 15500
* 13 13513
* 15382 13548
= 15503 15494
= 13548 1
+ 15379 51
+ 15383 51
= 15507 1
+ 8231 7357
+ 8223 456
+ 51 15433
= 15510 15511
+ 8254 8
+ 8254 1
+ 5 15514
= 15513 15515
all 15516
spec 34 8231 2119
spec 15517 51 15518
spec 15512 234 15519
+ 8231 7386
+ 8223 7252
= 15522 15433
refl 15521
law 15524
subst 15523 7386 7357 7389 15525
+ 15383 1
+ 8223 1104
= 15527 15528
+ 8254 5
+ 15530 1
= 15531 15513
all 15532
spec 23 8231 2119
spec 15533 234 15534
spec 15529 51 15535
subst 15508 15521 15509 15526 15536
subst 15508 15509 15380 15520 15537
s 15379
= 1 15507
+ 15379 0
s 15541
+ 15383 0
s 15543
= 15544 193
add0 15379
law 15546
refl 15542
law 15548
subst 15545 15541 15379 15547 15549
addS 15379 0
law 15551
subst 15508 15542 15539 15550 15552
refl 15506
law 15554
subst 15540 15506 15539 15553 15555
= 13548 193
= 13547 1
+ 51 127
* 15559 234
* 7357 375
= 15561 1
+ 234 8231
spec 7387 8231 7388
+ 14927 8231
* 51 375
+ 15566 8223
+ 1 8223
= 15567 15568
spec 56 234 2119
refl 15565
law 15571
subst 15569 14927 234 15570 15572
= 9423 9425
spec 7648 127 7649
spec 15574 234 15575
subst 15562 15565 15563 15573 15576
subst 15562 15563 15379 15564 15577
= 13547 5013
= 296 1
+ 127 51
spec 9877 51 9878
= 1 7386
= 7386 1
s 4661
= 7393 193
add0 127
law 15587
refl 15585
law 15589
subst 15586 4661 127 15588 15590
addS 127 0
law 15592
subst 15584 15585 335 15591 15593
refl 15581
law 15595
subst 15583 15581 335 15594 15596
subst 15580 15581 15559 15582 15597
refl 13512
law 15599
subst 15579 335 15559 15598 15600
subst 15558 15560 15379 15578 15601
refl 13513
law 15603
subst 15557 13512 15379 15602 15604
subst 15505 15539 15506 15556 15605
subst 15505 15506 15380 15538 15606
refl 15502
law 15608
subst 15504 13513 15380 15607 15609
= 15247 13553
spec 14783 1 14784
refl 15243
law 15613
subst 15611 8 13 15612 15614
subst 15378 15502 15381 15610 15615
subst 15378 15381 15278 15501 15616
refl 15244
law 15618
subst 15377 15243 15278 15617 15619
subst 15273 15279 15271 15376 15620
subst 15272 15244 15271 15621 15619
+ 15268 15388
+ 5022 127
+ 8252 15624
+ 17 15625
+ 15626 15391
= 15627 1
+ 8760 15267
+ 15265 15629
+ 1 15630
+ 5 15631
+ 6086 15625
+ 9468 15633
+ 5 15634
+ 17 15635
= 15636 1
+ 5 15630
+ 1 15638
+ 17 15634
+ 5 15640
= 15641 8
= 15640 1
+ 5 15629
+ 15265 15644
+ 17 15633
+ 9468 15646
= 15647 15297
+ 17 15304
+ 6086 25
= 15649 15650
+ 5 113
= 15330 15652
all 15653
spec 34 5 2119
spec 15654 8760 15655
spec 15651 15267 15656
refl 15645
law 15658
subst 15648 15644 15269 15657 15659
+ 17 15297
+ 9468 25
= 15661 15662
spec 15654 15265 15655
spec 15663 15629 15664
subst 15643 15645 15270 15660 15665
refl 15639
law 15667
subst 15642 15638 15270 15666 15668
spec 15654 1 15655
spec 32 15630 15670
subst 15637 15639 15271 15669 15671
+ 15267 15388
+ 5 15673
+ 15625 15391
+ 17 15675
= 15676 25
= 15675 1
+ 8760 15266
+ 15265 15679
+ 1 15680
+ 8232 15681
+ 6086 15624
+ 9468 15683
+ 5 15684
+ 8252 15685
= 15686 1
+ 8232 15680
+ 1 15688
+ 8252 15684
+ 5 15690
= 15691 8
= 15690 1
+ 8232 15679
+ 15265 15694
+ 8252 15683
+ 9468 15696
= 15697 15297
+ 8252 15304
+ 8252 1
+ 6086 15700
= 15699 15701
+ 8389 1
+ 5 15703
= 15318 15704
all 15705
spec 34 8232 2119
spec 15706 8760 15707
spec 15702 15266 15708
refl 15695
law 15710
subst 15698 15694 15629 15709 15711
+ 8252 15297
+ 9468 15700
= 15713 15714
spec 15706 15265 15707
spec 15715 15679 15716
subst 15693 15695 15630 15712 15717
refl 15689
law 15719
subst 15692 15688 15630 15718 15720
+ 8252 8
+ 5 15700
= 15722 15723
spec 15706 1 15707
spec 15724 15680 15725
subst 15687 15689 15631 15721 15726
+ 15266 15388
+ 8232 15728
+ 15624 15391
+ 8252 15730
= 15731 15700
= 15730 1
+ 8760 112
+ 15265 15734
+ 1 15735
+ 5020 15736
+ 6086 127
+ 9468 15738
+ 5 15739
+ 5022 15740
= 15741 1
+ 5020 15735
+ 1 15743
+ 5022 15739
+ 5 15745
= 15746 8
= 15745 1
+ 5020 15734
+ 15265 15749
+ 5022 15738
+ 9468 15751
= 15752 15297
+ 5022 15304
+ 6086 15313
= 15754 15755
+ 7677 8
+ 5 7693
= 15757 15758
all 15759
spec 34 5020 2119
spec 15760 8760 15761
spec 15756 112 15762
refl 15750
law 15764
subst 15753 15749 15679 15763 15765
+ 5022 15297
+ 9468 15313
= 15767 15768
spec 15760 15265 15761
spec 15769 15734 15770
subst 15748 15750 15680 15766 15771
refl 15744
law 15773
subst 15747 15743 15680 15772 15774
+ 5022 8
+ 5 15313
= 15776 15777
spec 15760 1 15761
spec 15778 15735 15779
subst 15742 15744 15681 15775 15780
+ 112 15388
+ 5020 15782
+ 127 15391
+ 5022 15784
= 15785 15313
= 15784 1
+ 112 15387
+ 1 15788
+ 127 15390
+ 5 15790
= 15791 8
= 15790 1
+ 112 8760
+ 15265 15794
+ 127 6086
+ 9468 15796
= 15797 15297
= 128 10371
spec 15 112 2119
spec 15799 8760 15800
refl 15795
law 15802
subst 15798 15794 15734 15801 15803
+ 127 15297
+ 9468 128
= 15805 15806
+ 234 8
+ 5 2571
= 15808 15809
all 15810
spec 34 112 2119
spec 15811 15265 15812
spec 15807 8760 15813
subst 15793 15795 15735 15804 15814
refl 15789
law 15816
subst 15792 15788 15735 15815 15817
+ 5 128
= 7721 15819
spec 15811 1 15812
spec 15820 15387 15821
subst 15787 15789 15736 15818 15822
refl 15783
law 15824
subst 15786 15782 15736 15823 15825
+ 15624 1
+ 5022 128
= 15827 15828
+ 7677 5
+ 15830 1
= 15831 15757
all 15832
spec 23 5020 2119
spec 15833 112 15834
spec 15829 15388 15835
subst 15733 15783 15737 15826 15836
subst 15733 15737 15681 15781 15837
refl 15729
law 15839
subst 15732 15728 15681 15838 15840
+ 15625 1
+ 8252 15827
= 15842 15843
spec 15320 15266 15321
spec 15844 15388 15845
subst 15678 15729 15682 15841 15846
subst 15678 15682 15631 15727 15847
refl 15674
law 15849
subst 15677 15673 15631 15848 15850
+ 15626 1
+ 17 15842
= 15852 15853
spec 15332 15267 15333
spec 15854 15388 15855
subst 15628 15674 15632 15851 15856
subst 15628 15632 15271 15672 15857
+ 15268 14097
+ 15626 15257
= 15860 15852
= 15257 1
* 15380 1
* 15384 5
= 15864 1
* 15379 1
+ 55 15866
* 15383 5
+ 238 15868
= 15869 1
+ 1 15866
+ 5 15868
= 15872 8
= 15868 1
* 8231 1
+ 15875 8768
* 8223 5
+ 15877 6094
= 15878 1
+ 15265 8768
+ 9468 6094
= 15881 15297
refl 15880
law 15883
subst 15882 8768 8760 8773 15884
= 15878 9432
= 15877 1
* 127 8760
* 234 6086
= 15889 1
* 8809 234
* 5020 1
* 5 8768
= 15892 15893
spec 85 127 8765
spec 15894 234 15895
* 8731 234
* 5033 375
= 15898 5013
= 8768 8760
spec 66 127 2119
spec 15900 1 15901
refl 15897
law 15903
subst 15899 8731 8809 15902 15904
= 1 15898
spec 9147 1 9148
spec 8715 234 15907
subst 15906 15897 15888 15908 15904
subst 15890 15897 15891 15905 15909
subst 15890 15891 15265 15896 15910
* 127 8768
* 234 6094
= 15913 8768
refl 15912
law 15915
subst 15914 8768 8760 8773 15916
spec 9642 1 9643
subst 15887 15912 15888 15917 15918
subst 15887 15888 15265 15911 15919
refl 15876
law 15921
subst 15886 15875 15265 15920 15922
subst 15879 15880 15387 15885 15923
* 15383 1
+ 9640 4986
= 15925 15926
* 15530 1
+ 9666 59
= 15928 15929
all 15930
spec 80 8231 2119
spec 15931 234 15932
spec 15927 1 15933
subst 15874 15876 15387 15924 15934
refl 15871
law 15936
subst 15873 15866 15387 15935 15937
+ 1 15868
= 15869 15939
refl 15867
law 15941
subst 15940 55 1 9434 15942
subst 15870 15871 15388 15938 15943
* 15384 1
+ 55 15925
= 15945 15946
spec 7648 15379 7649
spec 15947 1 15948
subst 15865 15867 15388 15944 15949
= 15257 64
subst 15951 13513 15380 15607 15260
subst 15862 15863 15388 15950 15952
refl 15859
law 15954
subst 15861 14097 15388 15953 15955
+ 1 15257
= 15263 15957
= 15254 1
= 15254 10371
= 15253 1
= 15253 70
refl 15250
law 15963
subst 15962 13513 15380 15607 15964
subst 15961 15414 15275 15454 15965
refl 15251
law 15967
subst 15960 15250 15275 15966 15968
subst 15959 15300 15268 15336 15969
+ 15251 14097
refl 15971
law 15972
subst 15958 15251 15268 15970 15973
subst 15264 15859 15623 15956 15974
subst 15264 15623 15271 15858 15975
subst 15264 15271 15244 15622 15976
subst 15256 14097 17 15262 15977
subst 15249 15251 375 15252 15978
mp 15245 15246 15979
intro 15980
mp 15242 2119 15981
intro 15982
gen 15983
mp 15237 2119 15984
intro 15985
dne 15986
mp 15234 2119 15987
intro 15988
gen 15989
mp 688 15229 15990
intro 15991
dne 15992
mp 702 15223 15993
intro 15994
intro 15995
intro 15996
gen 15997
gen 15998
gen 15999
gen 16000
gen 16001
mp 712 15216 16002
intro 16003
+ 10071 17
* 883 16005
+ 112 16006
= 16007 1
* 1 5005
* 112 112
* 17 16010
* 1 16011
+ 17 5005
+ 5 16013
+ 16012 16014
+ 16009 16015
+ 8219 16016
+ 64 16017
* 5 16005
+ 16019 112
* 16020 335
+ 16021 17
= 1 16022
= 16022 1
+ 16012 16013
+ 16009 16025
+ 8219 16026
+ 64 16027
+ 16028 5
* 112 127
* 5 16030
* 127 127
* 112 16032
* 5 16033
+ 112 16030
+ 16034 16035
+ 16031 16036
+ 8265 16037
+ 5003 16038
+ 16039 17
= 16040 1
+ 16027 5
+ 64 16042
+ 16038 17
+ 5003 16044
= 16045 8984
= 16044 1
+ 16026 5
+ 8219 16048
+ 16037 17
+ 8265 16050
= 16051 8294
= 16050 1
+ 16025 5
+ 16009 16054
+ 16036 17
+ 16031 16056
+ 16031 1
= 16057 16058
= 16056 1
+ 16013 5
+ 16012 16061
+ 16035 17
+ 16034 16063
+ 16034 1
= 16064 16065
= 16063 1
+ 5 5005
+ 17 16068
+ 112 25
+ 17 113
= 16070 16071
all 15820
spec 34 17 2119
spec 16073 5 16074
spec 16072 5005 16075
+ 17 8962
+ 16030 17
+ 112 16078
= 16079 113
+ 16030 1
+ 1 16030
= 16081 16082
spec 15 5005 2119
spec 16083 5 16084
refl 16077
law 16086
subst 16080 8962 16068 16085 16087
+ 16035 1
+ 112 16081
= 16089 16090
spec 7723 5005 7724
spec 16091 5 16092
subst 16067 16077 16069 16088 16093
subst 16067 16069 16014 16076 16094
refl 16062
law 16096
subst 16066 16061 16014 16095 16097
+ 16036 1
+ 16034 16089
= 16099 16100
* 234 234
* 127 16102
* 17 16103
+ 16104 5
+ 16105 1
+ 16104 8
= 16106 16107
all 16108
spec 23 16012 2119
spec 16109 16013 16110
spec 16101 5 16111
subst 16060 16062 16015 16098 16112
refl 16055
law 16114
subst 16059 16054 16015 16113 16115
+ 16037 1
+ 16031 16099
= 16117 16118
* 17 8231
+ 16120 5
+ 16121 1
+ 16120 8
= 16122 16123
all 16124
spec 23 16009 2119
spec 16125 16025 16126
spec 16119 5 16127
subst 16053 16055 16016 16116 16128
refl 16049
law 16130
subst 16052 16048 16016 16129 16131
+ 16038 1
+ 8265 16117
= 16133 16134
spec 8670 16026 8671
spec 16135 5 16136
subst 16047 16049 16017 16132 16137
refl 16043
law 16139
subst 16046 16042 16017 16138 16140
+ 16039 1
+ 5003 16133
= 16142 16143
spec 9897 16027 9898
spec 16144 5 16145
subst 16041 16043 16018 16141 16146
= 16022 42
= 16021 1
+ 16009 17
+ 64 16150
+ 51 112
* 16151 16152
+ 16031 112
+ 5003 16154
* 16155 15559
= 16156 1
+ 64 8219
+ 16158 16026
+ 5003 8265
+ 16160 1
+ 5003 8294
= 16161 16162
spec 9897 8219 9898
spec 16163 16026 16164
* 64 16152
* 16150 16152
+ 16166 16167
* 5003 15559
* 16154 15559
+ 16169 16170
= 16171 1
+ 16158 16167
+ 16160 16170
= 16174 16161
= 16170 1
+ 16009 16012
+ 16177 16013
+ 16031 16034
+ 16179 1
+ 16031 16065
= 16180 16181
spec 16125 16012 16126
spec 16182 16013 16183
* 16009 16152
* 17 16152
+ 16185 16186
* 16031 15559
* 112 15559
+ 16188 16189
= 16190 1
+ 16177 16186
+ 16179 16189
= 16193 16180
= 16189 1
+ 15426 5005
* 112 51
+ 16197 16030
= 16198 16082
spec 53 17 2119
refl 16196
law 16201
subst 16199 15426 17 16200 16202
* 112 456
+ 16197 478
= 16204 16205
* 127 8
* 127 5
+ 16208 8731
= 16207 16209
all 16210
spec 74 17 2119
spec 16211 51 16212
spec 16206 112 16213
subst 16195 16196 16013 16203 16214
refl 16192
law 16216
subst 16194 16186 16013 16215 16217
+ 1 16189
= 16190 16219
= 16188 1
* 16009 51
* 16009 112
+ 16222 16223
* 16031 51
* 16031 127
+ 16225 16226
= 16227 1
+ 16009 16223
+ 16031 16226
= 16230 16058
= 16226 1
* 5005 112
* 1 16233
* 16030 127
* 5 16235
= 16236 59
* 16030 1
* 112 8731
= 16238 16239
* 16208 1
* 127 59
= 16241 16242
all 16243
spec 86 17 2119
spec 16244 112 16245
spec 16240 112 16246
refl 16234
law 16248
subst 16237 16233 16011 16247 16249
* 16031 1
* 5 16238
= 16251 16252
spec 85 5005 8765
spec 16253 112 16254
subst 16232 16234 16012 16250 16255
refl 16229
law 16257
subst 16231 16223 16012 16256 16258
+ 1 16226
= 16227 16260
spec 53 16009 2119
refl 16224
law 16263
subst 16261 16222 16009 16262 16264
subst 16228 16229 16177 16259 16265
* 16031 456
+ 16225 16251
= 16267 16268
* 16120 8
* 16120 5
* 16120 1
+ 16271 16272
= 16270 16273
all 16274
spec 74 16009 2119
spec 16275 51 16276
spec 16269 112 16277
subst 16221 16224 16177 16266 16278
refl 16187
law 16280
subst 16220 16185 16177 16279 16281
subst 16191 16192 16178 16218 16282
* 16154 1
+ 16251 478
= 16284 16285
* 16121 1
+ 16272 59
= 16287 16288
all 16289
spec 80 16009 2119
spec 16290 17 16291
spec 16286 16152 16292
subst 16176 16187 16178 16283 16293
subst 16176 16178 16026 16184 16294
refl 16173
law 16296
subst 16175 16167 16026 16295 16297
+ 1 16170
= 16171 16299
= 16169 1
* 64 51
+ 16302 8909
* 5003 51
+ 16304 8912
= 16305 1
+ 64 8909
+ 5003 8912
= 16308 8984
refl 16307
law 16310
subst 16309 8909 8219 8954 16311
+ 1 8912
= 16305 16313
spec 53 64 2119
refl 16303
law 16316
subst 16314 16302 64 16315 16317
subst 16306 16307 16158 16312 16318
* 5003 456
+ 16304 8950
= 16320 16321
spec 9857 51 9858
spec 16322 112 16323
subst 16301 16303 16158 16319 16324
refl 16168
law 16326
subst 16300 16166 16158 16325 16327
subst 16172 16173 16159 16298 16328
* 16155 1
+ 8950 16284
= 16330 16331
spec 8966 16150 8967
spec 16332 16152 16333
subst 16157 16168 16159 16329 16334
subst 16157 16159 16028 16165 16335
* 16151 373
* 16155 335
= 16338 16330
= 335 1
+ 112 51
spec 15799 51 15800
= 1 15581
= 15581 1
s 4580
= 15585 193
add0 112
law 16347
refl 16345
law 16349
subst 16346 4580 112 16348 16350
addS 112 0
law 16352
subst 16344 16345 373 16351 16353
refl 16341
law 16355
subst 16343 16341 373 16354 16356
subst 16340 16341 16152 16342 16357
refl 16337
law 16359
subst 16339 373 16152 16358 16360
* 1 335
= 16021 16362
= 16020 1
+ 64 16009
+ 16365 17
+ 5003 16031
+ 16367 1
+ 5003 16058
= 16368 16369
spec 9897 16009 9898
spec 16370 17 16371
= 16020 13222
= 16019 1
* 1 16068
* 5 25
+ 5003 59
= 16376 16377
spec 73 5 15472
spec 16378 5005 16379
= 16019 59
= 16005 1
= 16005 42
= 8731 8809
spec 66 112 2119
spec 16384 17 16385
refl 668
law 16387
subst 16383 572 5005 16386 16388
subst 16382 8962 16068 16085 16389
refl 671
law 16391
subst 16381 668 16068 16390 16392
subst 16374 16375 16365 16380 16393
refl 672
law 16395
subst 16373 671 16365 16394 16396
subst 16364 16366 16151 16372 16397
refl 673
law 16399
subst 16363 672 16151 16398 16400
subst 16149 16337 16153 16361 16401
subst 16149 16153 16028 16336 16402
refl 674
law 16404
subst 16148 673 16028 16403 16405
subst 16024 16029 16018 16147 16406
subst 16023 674 16018 16407 16405
+ 16012 16068
+ 16009 16409
+ 8219 16410
+ 64 16411
+ 17 16412
+ 17 16030
+ 16034 16414
+ 16031 16415
+ 8265 16416
+ 5003 16417
+ 112 16418
= 16419 1
+ 17 16411
+ 64 16421
+ 112 16417
+ 5003 16423
= 16424 8984
= 16423 1
+ 17 16410
+ 8219 16427
+ 112 16416
+ 8265 16429
= 16430 8294
= 16429 1
+ 17 16409
+ 16009 16433
+ 112 16415
+ 16031 16435
= 16436 16058
= 16435 1
+ 16012 16069
+ 112 16414
+ 16034 16440
= 16441 16065
refl 16439
law 16443
subst 16442 16069 16014 16076 16444
+ 112 16065
+ 16034 113
= 16446 16447
spec 16073 16012 16074
spec 16448 16068 16449
subst 16438 16439 16015 16445 16450
refl 16434
law 16452
subst 16437 16433 16015 16451 16453
+ 112 16058
+ 16031 113
= 16455 16456
spec 16073 16009 16074
spec 16457 16409 16458
subst 16432 16434 16016 16454 16459
refl 16428
law 16461
subst 16431 16427 16016 16460 16462
+ 112 8294
+ 8265 113
= 16464 16465
spec 16073 8219 16074
spec 16466 16410 16467
subst 16426 16428 16017 16463 16468
refl 16422
law 16470
subst 16425 16421 16017 16469 16471
+ 112 8984
+ 5003 113
= 16473 16474
spec 16073 64 16074
spec 16475 16411 16476
subst 16420 16422 16018 16472 16477
= 16007 113
= 16006 1
+ 1 5037
+ 51 16481
* 16482 16068
+ 5 8229
+ 51 16484
* 16485 16414
= 16486 1
+ 8219 16177
+ 64 16488
+ 16068 16489
+ 8265 16179
+ 5003 16491
+ 16414 16492
= 16493 1
+ 16012 5005
+ 16009 16495
+ 8219 16496
+ 64 16497
+ 5 16498
+ 16034 16030
+ 16031 16500
+ 8265 16501
+ 5003 16502
+ 17 16503
= 16504 1
+ 5 16497
+ 64 16506
+ 17 16502
+ 5003 16508
= 16509 8984
= 16508 1
+ 5 16496
+ 8219 16512
+ 17 16501
+ 8265 16514
= 16515 8294
= 16514 1
+ 5 16495
+ 16009 16518
+ 17 16500
+ 16031 16520
= 16521 16058
+ 17 16065
+ 16034 25
= 16523 16524
spec 15654 16012 15655
spec 16525 5005 16526
refl 16519
law 16528
subst 16522 16518 16409 16527 16529
+ 17 16058
+ 16031 25
= 16531 16532
spec 15654 16009 15655
spec 16533 16495 16534
subst 16517 16519 16410 16530 16535
refl 16513
law 16537
subst 16516 16512 16410 16536 16538
+ 17 8294
+ 8265 25
= 16540 16541
spec 15654 8219 15655
spec 16542 16496 16543
subst 16511 16513 16411 16539 16544
refl 16507
law 16546
subst 16510 16506 16411 16545 16547
+ 17 8984
+ 5003 25
= 16549 16550
spec 15654 64 15655
spec 16551 16497 16552
subst 16505 16507 16412 16548 16553
+ 5005 16489
+ 5 16555
+ 16030 16492
+ 17 16557
= 16558 25
= 16557 1
+ 5005 16488
+ 64 16561
+ 16030 16491
+ 5003 16563
= 16564 8984
= 16563 1
+ 5005 16177
+ 8219 16567
+ 16030 16179
+ 8265 16569
= 16570 8294
= 16569 1
+ 5005 16012
+ 16009 16573
+ 16030 16034
+ 16031 16575
= 16576 16058
spec 16083 16012 16084
refl 16574
law 16579
subst 16577 16573 16495 16578 16580
+ 16030 16058
+ 16031 16081
= 16582 16583
+ 8231 8
+ 8231 1
+ 5 16586
= 16585 16587
all 16588
spec 34 5005 2119
spec 16589 16009 16590
spec 16584 16012 16591
subst 16572 16574 16496 16581 16592
refl 16568
law 16594
subst 16571 16567 16496 16593 16595
+ 16030 8294
+ 8265 16081
= 16597 16598
spec 16589 8219 16590
spec 16599 16177 16600
subst 16566 16568 16497 16596 16601
refl 16562
law 16603
subst 16565 16561 16497 16602 16604
+ 16030 8984
+ 5003 16081
= 16606 16607
spec 16589 64 16590
spec 16608 16488 16609
subst 16560 16562 16498 16605 16610
refl 16556
law 16612
subst 16559 16555 16498 16611 16613
+ 16414 1
+ 17 16081
= 16615 16616
spec 15332 5005 15333
spec 16617 16489 16618
subst 16494 16556 16499 16614 16619
subst 16494 16499 16412 16554 16620
* 51 16068
* 16481 16068
+ 16622 16623
* 51 16414
* 16484 16414
+ 16625 16626
= 16627 1
+ 16068 16623
+ 16414 16626
= 16630 16615
= 16626 1
+ 8219 16012
+ 16365 16633
+ 8265 16034
+ 16367 16635
= 16636 1
+ 16009 16633
+ 64 16638
+ 16031 16635
+ 5003 16640
= 16641 8984
+ 16031 8294
+ 8265 16058
= 16643 16644
+ 16120 1
+ 5 16646
= 16123 16647
all 16648
spec 34 16009 2119
spec 16649 8219 16650
spec 16645 16012 16651
refl 16639
law 16653
subst 16642 16638 16488 16652 16654
spec 16370 16633 16371
subst 16637 16639 16489 16655 16656
* 5037 16068
+ 16375 16658
* 5 16414
* 8229 16414
+ 16660 16661
= 16662 1
+ 16365 16658
+ 16367 16661
= 16665 16368
= 16661 1
* 5037 5
* 5037 5005
+ 16668 16669
* 8229 17
* 8229 16030
+ 16671 16672
= 16673 1
+ 8219 16669
+ 8265 16672
= 16676 8294
= 16672 1
* 112 5005
* 1 16679
* 127 16030
* 5 16681
= 16682 59
= 16681 1
* 572 112
* 10071 127
= 16686 8809
refl 16685
law 16688
subst 16687 572 5005 16386 16689
= 1 16686
* 10071 1
* 127 478
= 16692 16693
spec 8716 17 8717
spec 16694 112 16695
subst 16691 16685 16679 16696 16689
subst 16684 16685 16233 16690 16697
subst 16684 16233 16011 16247 16698
refl 16680
law 16700
subst 16683 16679 16011 16699 16701
* 8229 1
* 5 8731
= 16703 16704
spec 85 112 8765
spec 16705 5005 16706
subst 16678 16680 16012 16702 16707
refl 16675
law 16709
subst 16677 16669 16012 16708 16710
+ 1 16672
= 16673 16712
= 16671 1
* 1 148
* 5 146
= 16716 59
spec 16384 5 16385
refl 16715
law 16719
subst 16717 148 8218 16718 16720
spec 16705 5 16706
subst 16714 16715 8219 16721 16722
refl 16670
law 16724
subst 16713 16668 8219 16723 16725
subst 16674 16675 16633 16711 16726
* 8229 25
+ 16671 16703
= 16728 16729
* 4998 8
* 4998 5
* 4998 1
+ 16732 16733
= 16731 16734
all 16735
spec 74 5037 2119
spec 16736 5 16737
spec 16730 5005 16738
subst 16667 16670 16633 16727 16739
refl 16664
law 16741
subst 16666 16658 16633 16740 16742
+ 1 16661
= 16662 16744
refl 16659
law 16746
subst 16745 16375 16365 16380 16747
subst 16663 16664 16634 16743 16748
* 16484 1
+ 59 16703
= 16750 16751
spec 79 5037 15497
spec 16752 16068 16753
subst 16632 16659 16634 16749 16754
subst 16632 16634 16489 16657 16755
refl 16629
law 16757
subst 16631 16623 16489 16756 16758
+ 1 16626
= 16627 16760
= 16625 1
* 51 5005
+ 238 16763
* 51 16030
+ 7584 16765
= 16766 1
+ 5 16763
+ 17 16765
= 16769 25
spec 56 5005 2119
refl 16768
law 16772
subst 16770 16763 5005 16771 16773
+ 1 16765
= 16766 16775
refl 16764
law 16777
subst 16776 238 5 9053 16778
subst 16767 16768 16068 16774 16779
* 51 25
+ 7584 55
= 16781 16782
spec 8886 5 8887
spec 16783 5005 16784
subst 16762 16764 16068 16780 16785
refl 16624
law 16787
subst 16761 16622 16068 16786 16788
subst 16628 16629 16490 16759 16789
* 16485 1
+ 55 16750
= 16791 16792
spec 7648 16481 7649
spec 16793 16068 16794
subst 16487 16624 16490 16790 16795
subst 16487 16490 16412 16621 16796
* 16482 668
* 16485 16005
= 16799 16791
refl 16798
law 16801
subst 16800 668 16068 16390 16802
* 1 16005
= 16006 16804
= 883 1
+ 16481 51
+ 16484 51
= 16808 1
+ 51 5037
+ 1 16810
+ 5 456
= 16812 7284
spec 34 1 2119
spec 33 51 16814
spec 16813 5037 16815
+ 5037 51
+ 1 16817
+ 8229 51
+ 5 16819
= 16820 8
+ 8229 1
+ 1 8229
= 16822 16823
spec 15 5037 2119
spec 16824 51 16825
refl 16818
law 16827
subst 16821 16817 16810 16826 16828
+ 16484 1
+ 5 16822
= 16830 16831
spec 22 5037 15373
spec 16832 51 16833
subst 16809 16818 16811 16829 16834
subst 16809 16811 16482 16816 16835
s 16481
= 1 16808
+ 16481 0
s 16839
+ 16484 0
s 16841
= 16842 193
add0 16481
law 16844
refl 16840
law 16846
subst 16843 16839 16481 16845 16847
addS 16481 0
law 16849
subst 16809 16840 16837 16848 16850
refl 16807
law 16852
subst 16838 16807 16837 16851 16853
= 883 193
= 786 1
* 16152 1
* 15559 5
= 16858 1
+ 55 478
+ 238 16208
= 16861 1
+ 1 478
+ 5 16208
= 16864 8
spec 16384 1 16385
refl 16863
law 16867
subst 16865 478 5037 16866 16868
+ 1 16208
= 16861 16870
refl 16860
law 16872
subst 16871 55 1 9434 16873
subst 16862 16863 16481 16869 16874
* 15559 1
+ 55 8731
= 16876 16877
spec 7648 112 7649
spec 16878 1 16879
subst 16859 16860 16481 16875 16880
= 786 64
refl 527
law 16883
subst 16882 373 16152 16358 16884
subst 16856 16857 16481 16881 16885
refl 667
law 16887
subst 16855 527 16481 16886 16888
subst 16806 16837 16807 16854 16889
subst 16806 16807 16482 16836 16890
refl 669
law 16892
subst 16805 667 16482 16891 16893
subst 16480 16798 16483 16803 16894
subst 16480 16483 16412 16797 16895
refl 670
law 16897
subst 16479 669 16412 16896 16898
subst 16008 16413 16018 16478 16899
subst 16008 16018 674 16408 16900
gen 16901
gen 16902
gen 16903
gen 16904
mp 679 16004 16905
intro 16906
imp 646 14810
all 16908
imp 16909 89
all 16910
imp 16911 89
imp 204 16912
all 16913
spec 16913 1 2119
spec 92 1 2119
mp 92 16915 16916
intro 16917
imp 526 14810
all 16919
imp 16920 89
all 16921
imp 16922 89
imp 602 16923
imp 16913 16924
all 16925
imp 1230 657
all 16927
imp 16928 89
all 16929
imp 16930 89
imp 97 16931
ind 16913
* 6 112
s 16934
* 16935 1
* 259 0
s 16937
= 16936 16938
imp 16939 89
all 16940
imp 16941 89
imp 1230 16942
all 16943
spec 16929 0 2119
spec 181 1 2119
imp 97 186
imp 440 16947
imp 108 10933
imp 1731 16949
all 16950
spec 125 193 2119
spec 16951 0 16952
spec 16948 1 16953
mp 1230 16954 2119
mp 97 16955 2279
mp 180 16946 16956
intro 16957
dne 16958
intro 16959
gen 16960
mp 16944 16945 16961
intro 16962
intro 16963
mp 16932 16933 16964
spec 14056 5 14057
mp 102 16966 14059
mp 602 16967 2119
mp 204 2119 16968
* 13548 17
s 16970
= 14820 16971
imp 16972 89
all 16973
imp 16974 89
imp 4364 16975
all 16976
imp 16977 89
all 16978
imp 16979 89
* 607 5
= 16981 15011
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
* 736 5
= 16988 15022
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 4321 16995
imp 4153 16996
imp 13546 16997
imp 13539 16998
imp 13107 13596
imp 469 17000
all 17001
* 902 5
s 15047
= 17003 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 602 17011
imp 2407 17012
imp 17002 17013
imp 13592 17014
all 17015
= 456 337
imp 17017 89
all 17018
imp 17019 89
= 59 298
imp 17021 89
all 17022
imp 17023 89
imp 587 17024
imp 469 17025
all 17026
* 934 5
* 12831 1
s 17029
= 17028 17030
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 602 17037
imp 598 17038
imp 17027 17039
imp 17020 17040
all 17041
all 17042
spec 623 112 2119
spec 17043 17 17044
spec 17016 17 17045
spec 16999 5 17046
mp 583 17047 2119
mp 594 17048 2119
spec 92 17 2119
mp 4097 17049 17050
mp 955 17051 2119
= 7 296
imp 17053 89
all 17054
imp 17055 89
* 15152 17
s 17057
= 15184 17058
imp 17059 89
all 17060
imp 17061 89
imp 17056 17062
all 17063
imp 17064 89
all 17065
imp 17066 89
= 7 376
imp 17068 89
all 17069
imp 17070 89
* 13809 1
* 13840 17
s 17073
= 17072 17074
imp 17075 89
all 17076
imp 17077 89
imp 17071 17078
all 17079
imp 17080 89
all 17081
imp 17082 89
* 127 17058
+ 17084 17
* 15152 17085
s 17086
= 15184 17087
imp 17088 89
all 17089
imp 17090 89
imp 17056 17091
all 17092
* 17 15011
+ 17094 1
spec 17081 17095 2119
* 934 1
= 17097 5
imp 17098 89
all 17099
imp 17100 89
s 15257
* 14869 17102
* 112 17102
+ 17104 5
* 13548 17105
s 17106
= 1 17087
* 15152 1
s 17109
* 127 17110
+ 17111 1
* 15152 17112
s 17113
* 15154 17110
= 17114 17115
* 13840 1
s 17117
* 5 17118
+ 17119 1
* 13840 17120
s 17121
* 13840 5
s 17123
* 17124 17118
= 17122 17125
all 17126
spec 634 13548 2119
spec 17127 112 17128
spec 17116 5 17129
refl 17107
law 17131
subst 17108 17107 17103 17130 17132
imp 2733 89
* 15154 17058
= 15184 17135
imp 17136 89
all 17137
imp 17138 89
* 13840 234
s 17140
= 17097 17141
imp 17142 89
all 17143
imp 17144 89
* 17141 5
= 17097 17146
imp 17147 89
all 17148
imp 17149 89
imp 17145 17150
= 15104 17
imp 17152 89
all 17153
imp 17154 89
= 15104 69
imp 17156 89
all 17157
imp 17158 89
imp 17155 17159
all 17160
* 193 375
s 17162
spec 489 17163 2119
spec 17161 14869 17164
spec 17151 17102 17165
= 7 234
imp 17167 89
all 17168
imp 17169 89
= 17072 17141
imp 17171 89
all 17172
imp 17173 89
imp 15181 17174
spec 17175 1 2119
spec 209 127 14757
spec 492 1 2119
spec 491 127 17178
mp 17056 17179 2119
mp 3387 17177 17180
mp 17134 17181 2119
mp 17170 17176 17182
mp 15188 17166 17183
mp 17139 2119 17184
intro 17185
* 13840 112
s 17187
* 17141 17188
= 17072 17189
imp 17190 89
all 17191
imp 17192 89
subst 2315 1 127 2119 2317
* 376 298
s 17195
* 17196 1
= 17197 5
imp 17198 89
all 17199
imp 17200 89
* 17102 14869
= 1 17135
* 15154 1
* 1 15154
= 17204 17205
spec 66 14869 2119
spec 17206 17102 17207
refl 17103
law 17209
subst 17203 17103 17202 17208 17210
* 12801 1
= 17212 17058
imp 17213 89
all 17214
imp 17215 89
= 17197 17188
imp 17217 89
all 17218
imp 17219 89
* 17188 5
= 17197 17221
imp 17222 89
all 17223
imp 17224 89
imp 17220 17225
* 338 327
s 17227
* 17228 1
= 17229 17
imp 17230 89
all 17231
imp 17232 89
= 17229 69
imp 17234 89
all 17235
imp 17236 89
imp 17233 17237
all 17238
spec 489 12772 2119
spec 17239 17102 17240
spec 17226 14869 17241
* 12772 17
= 17243 17102
spec 17214 17 2119
mp 17244 17245 2119
intro 17246
mp 17216 17242 17247
subst 17201 17202 17103 17211 17248
subst 17193 127 1 17194 17249
mp 17139 2119 17250
intro 17251
mp 17134 17186 17252
intro 17253
dne 17254
subst 17101 17103 17107 17133 17255
intro 17256
gen 17257
mp 17093 17096 17258
intro 17259
mp 17083 2119 17260
intro 17261
gen 17262
mp 16984 2119 17263
intro 17264
dne 17265
mp 17067 2119 17266
intro 17267
gen 17268
mp 16987 17052 17269
intro 17270
dne 17271
mp 16980 2119 17272
intro 17273
gen 17274
mp 16911 16969 17275
intro 17276
dne 17277
intro 17278
intro 17279
gen 17280
mp 16926 16965 17281
mp 16914 16918 17282
intro 17283
intro 17284
gen 17285
gen 17286
mp 666 16907 17287
intro 17288
s 148
* 17 17290
+ 17291 5
* 112 17292
s 17293
= 17294 1
* 17 17
* 5 17296
* 1 17297
+ 8995 5003
+ 17298 17299
+ 51 17300
s 572
* 17302 17290
= 1 17303
= 17303 1
+ 51 5003
+ 51 8995
* 17306 17307
+ 51 5005
+ 51 8218
* 17309 17310
= 17311 1
+ 17298 5003
+ 17307 17313
* 5 16011
+ 17315 5005
+ 17310 17316
= 17317 1
+ 8995 17313
+ 51 17319
+ 8218 17316
+ 51 17321
= 17322 456
+ 17315 1
+ 8218 17324
+ 8218 1
+ 17315 17326
= 17325 17327
+ 8264 8
+ 8264 1
+ 5 17330
= 17329 17331
all 17332
spec 34 8995 2119
spec 17333 17298 17334
spec 17328 5003 17335
refl 17320
law 17337
subst 17323 17319 17300 17336 17338
+ 17310 1
+ 51 17326
= 17340 17341
spec 7286 8995 7287
spec 17342 17313 17343
subst 17318 17320 17301 17339 17344
* 51 17307
* 5003 17307
+ 17346 17347
* 51 17310
* 5005 17310
+ 17349 17350
= 17351 1
+ 17307 17347
+ 17310 17350
= 17354 17340
= 17350 1
+ 5003 17298
+ 5005 1
+ 1 5005
= 17358 17359
spec 15 5003 2119
spec 17360 17298 17361
* 5003 8995
+ 16304 17363
* 5005 51
* 5005 8218
+ 17365 17366
= 17367 1
+ 5003 17363
+ 5005 17366
= 17370 17358
= 17366 1
* 1 17296
* 5 17373
* 5 16010
* 17 17375
= 17376 1
* 64 17296
spec 8952 17296 8953
* 59 17296
* 69 16010
* 1 16010
= 17381 17382
refl 17380
law 17384
subst 17383 59 64 8998 17385
= 1 17381
spec 84 17296 9003
subst 17387 17380 17374 17388 17385
subst 17377 17380 17378 17386 17389
subst 17377 17378 17298 17379 17390
* 17 8995
* 5 17392
* 112 8218
* 17 17394
= 17395 70
= 17394 1
* 8995 17
* 8218 1
* 5 478
= 17399 17400
spec 85 17 8765
spec 17401 17 17402
* 70 17
* 148 112
= 17405 5037
spec 5060 1 5061
refl 17404
law 17408
subst 17406 70 8995 17407 17409
= 1 17405
spec 16244 1 16245
spec 5028 17 17412
subst 17411 17404 17392 17413 17409
subst 17397 17404 17398 17410 17414
subst 17397 17398 17373 17403 17415
refl 17393
law 17417
subst 17396 17392 17373 17416 17418
spec 5071 8995 5072
subst 17372 17393 17374 17419 17420
subst 17372 17374 17298 17391 17421
refl 17369
law 17423
subst 17371 17363 17298 17422 17424
+ 1 17366
= 17367 17426
spec 53 5003 2119
refl 17364
law 17429
subst 17427 16304 5003 17428 17430
subst 17368 17369 17357 17425 17431
* 5005 456
+ 17365 5069
= 17433 17434
* 16030 8
* 16030 5
+ 17437 16238
= 17436 17438
all 17439
spec 74 5003 2119
spec 17440 51 17441
spec 17435 8995 17442
subst 17356 17364 17357 17432 17443
subst 17356 17357 17313 17362 17444
refl 17353
law 17446
subst 17355 17347 17313 17445 17447
+ 1 17350
= 17351 17449
= 17349 1
* 51 51
* 51 8995
+ 17452 17453
* 51 8218
+ 17452 17455
= 17456 1
+ 51 17453
+ 51 17455
= 17459 456
spec 56 8995 2119
refl 17458
law 17462
subst 17460 17453 8995 17461 17463
+ 1 17455
= 17456 17465
spec 56 51 2119
refl 17454
law 17468
subst 17466 17452 51 17467 17469
subst 17457 17458 17307 17464 17470
* 51 456
+ 17452 55
= 17472 17473
spec 8886 51 8887
spec 17474 8995 17475
subst 17451 17454 17307 17471 17476
refl 17348
law 17478
subst 17450 17346 17307 17477 17479
subst 17352 17353 17314 17448 17480
* 17309 1
+ 55 5069
= 17482 17483
spec 7648 5003 7649
spec 17484 17307 17485
subst 17312 17348 17314 17481 17486
subst 17312 17314 17301 17345 17487
* 17306 625
* 17309 17290
= 17490 17482
= 17290 1
+ 8995 51
+ 1 8218
= 17326 17494
spec 15 8995 2119
spec 17495 51 17496
s 8995
+ 8218 51
= 1 17499
= 17499 1
+ 8995 0
s 17502
+ 8218 0
s 17504
= 17505 193
add0 8995
law 17507
refl 17503
law 17509
subst 17506 17502 8995 17508 17510
addS 8995 0
law 17512
subst 17501 17503 17498 17511 17513
refl 17493
law 17515
subst 17500 17493 17498 17514 17516
= 17290 193
refl 625
law 17519
subst 17518 70 8995 17407 17520
subst 17492 17498 17493 17517 17521
subst 17492 17493 17307 17497 17522
refl 17489
law 17524
subst 17491 625 17307 17523 17525
* 1 17290
= 17303 17527
= 17302 1
+ 5003 51
spec 17360 51 17361
s 5003
+ 5005 51
= 1 17533
= 17533 1
+ 5003 0
s 17536
+ 5005 0
s 17538
= 17539 193
add0 5003
law 17541
refl 17537
law 17543
subst 17540 17536 5003 17542 17544
addS 5003 0
law 17546
subst 17535 17537 17532 17545 17547
refl 17530
law 17549
subst 17534 17530 17532 17548 17550
= 17302 193
refl 630
law 17553
subst 17552 69 5003 5062 17554
subst 17529 17532 17530 17551 17555
subst 17529 17530 17306 17531 17556
refl 631
law 17558
subst 17528 630 17306 17557 17559
subst 17305 17489 17308 17526 17560
subst 17305 17308 17301 17488 17561
subst 17304 631 17301 17562 17559
+ 17300 51
+ 8218 5005
+ 17315 17565
+ 17566 51
= 17567 1
+ 51 17299
+ 17298 17569
+ 17315 456
+ 51 17324
= 17571 17572
* 17 16033
+ 17574 8
+ 17574 1
+ 5 17576
= 17575 17577
all 17578
spec 34 17298 2119
spec 17579 51 17580
spec 17573 17299 17581
+ 17299 51
+ 17298 17583
+ 17565 51
+ 17315 17585
= 17586 17324
= 17585 1
+ 8995 17306
+ 8218 456
= 17590 17341
spec 17333 51 17334
spec 17591 5003 17592
+ 8995 17530
+ 8218 17533
= 17595 17326
refl 17594
law 17597
subst 17596 17530 17306 17531 17598
+ 17565 1
+ 8218 17358
= 17600 17601
+ 8264 5
+ 17603 1
= 17604 17329
all 17605
spec 23 8995 2119
spec 17606 5003 17607
spec 17602 51 17608
subst 17588 17594 17589 17599 17609
subst 17588 17589 17569 17593 17610
refl 17584
law 17612
subst 17587 17583 17569 17611 17613
+ 17566 1
+ 17315 17600
= 17615 17616
+ 17574 5
+ 17618 1
= 17619 17575
all 17620
spec 23 17298 2119
spec 17621 17299 17622
spec 17617 51 17623
subst 17568 17584 17570 17614 17624
subst 17568 17570 17301 17582 17625
s 17300
= 1 17567
+ 17300 0
s 17629
+ 17566 0
s 17631
= 17632 193
add0 17300
law 17634
refl 17630
law 17636
subst 17633 17629 17300 17635 17637
addS 17300 0
law 17639
subst 17568 17630 17627 17638 17640
refl 17564
law 17642
subst 17628 17564 17627 17641 17643
= 17294 193
= 17293 1
* 1 5003
+ 17647 5
+ 1 17648
* 17 17649
* 5 5005
+ 17651 17
+ 5 17652
* 112 17653
= 17654 1
* 17 17648
+ 70 17656
* 112 17652
+ 148 17658
= 17659 1
+ 8995 17656
+ 8218 17658
= 17662 17326
= 17658 1
* 17 17647
+ 17665 69
* 112 17651
+ 17667 572
= 17668 1
+ 17298 69
+ 17315 572
= 17671 17324
refl 17670
law 17673
subst 17672 69 5003 5062 17674
+ 1 572
= 17668 17676
= 17667 1
* 17 5003
* 1 17679
* 5 16679
= 17681 59
= 16679 1
* 5003 17
spec 5071 17 5072
* 69 17
= 16685 5037
refl 17686
law 17688
subst 17687 69 5003 5062 17689
= 1 16685
* 572 1
* 112 70
= 17692 17693
spec 16244 5 16245
spec 17694 17 17695
subst 17691 17686 17679 17696 17689
subst 17683 17686 17684 17690 17697
subst 17683 17684 17297 17685 17698
refl 17680
law 17700
subst 17682 17679 17297 17699 17701
* 8995 5003
spec 17401 5003 17402
* 70 5003
* 148 5005
= 17706 16009
refl 17705
law 17708
subst 17707 70 8995 17407 17709
= 1 17706
spec 5028 5003 17412
subst 17711 17705 17665 17712 17709
subst 17678 17705 17703 17710 17713
subst 17678 17703 17680 17704 17714
subst 17678 17680 17298 17702 17715
refl 17666
law 17717
subst 17677 17665 17298 17716 17718
subst 17669 17670 17313 17675 17719
+ 17651 1
* 112 17721
+ 17667 478
= 17722 17723
spec 16211 17647 16212
spec 17724 5 17725
subst 17664 17666 17313 17720 17726
refl 17661
law 17728
subst 17663 17656 17313 17727 17729
+ 1 17658
= 17659 17731
refl 17657
law 17733
subst 17732 70 8995 17407 17734
subst 17660 17661 17319 17730 17735
spec 16211 1 16212
spec 9415 17648 17737
subst 17655 17657 17319 17736 17738
subst 17655 17319 17300 17336 17739
= 17293 478
= 17292 1
+ 17648 1
+ 17652 5
= 17744 1
+ 17647 13
+ 17651 8
+ 5 17721
= 17747 17748
* 17 16030
+ 17750 8
+ 17750 1
+ 5 17752
= 17751 17753
all 17754
spec 34 17647 2119
spec 17755 1 17756
spec 17749 5 17757
+ 17647 8
+ 17651 18
= 17760 17721
refl 17759
law 17762
subst 17761 8 13 15612 17763
+ 17652 1
+ 17651 25
= 17765 17766
+ 17750 5
+ 17768 1
= 17769 17751
all 17770
spec 23 17647 2119
spec 17771 5 17772
spec 17767 1 17773
subst 17745 17759 17746 17764 17774
subst 17745 17746 17649 17758 17775
= 17292 13
= 17291 1
* 5 17307
* 17 17310
= 17780 1
+ 5 17647
spec 14783 17647 14784
* 5 8995
+ 4834 17784
* 17 8218
+ 15426 17786
= 17787 1
+ 5 17784
+ 17 17786
= 17790 25
= 17786 1
* 64 17
spec 8952 17 8953
* 59 17
* 69 112
= 17796 5037
refl 17795
law 17798
subst 17797 59 64 8998 17799
= 1 17796
spec 84 17 9003
subst 17801 17795 17784 17802 17799
subst 17792 17795 17793 17800 17803
subst 17792 17793 17647 17794 17804
refl 17789
law 17806
subst 17791 17784 17647 17805 17807
+ 1 17786
= 17787 17809
refl 17785
law 17811
subst 17810 4834 5 15444 17812
subst 17788 17789 17782 17808 17813
spec 15451 8995 15452
subst 17781 17785 17782 17814 17815
subst 17781 17782 17648 17783 17816
= 17291 70
refl 626
law 17819
subst 17818 625 17307 17523 17820
subst 17778 17779 17648 17817 17821
refl 627
law 17823
subst 17777 626 17648 17822 17824
subst 17742 17743 17649 17776 17825
refl 628
law 17827
subst 17741 627 17649 17826 17828
subst 17646 17650 17300 17740 17829
refl 629
law 17831
subst 17645 628 17300 17830 17832
subst 17295 17627 17564 17644 17833
subst 17295 17564 17301 17626 17834
subst 17295 17301 631 17563 17835
gen 17836
gen 17837
gen 17838
mp 635 17289 17839
intro 17840
* 12162 5
* 12772 1
s 17843
= 17842 17844
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
= 58 234
imp 17852 89
all 17853
spec 13545 193 2119
spec 460 1 2119
mp 460 17855 17856
imp 853 186
imp 13408 17858
spec 16951 17 16952
spec 17859 112 17860
+ 193 5
= 17862 17
spec 644 5 2119
+ 6 17
= 17865 1
+ 51 13
+ 168 5
= 1 17868
= 17868 1
+ 51 17
+ 17871 5
= 17872 1
+ 51 18
= 17874 456
refl 7284
law 17876
subst 17875 8 13 15612 17877
+ 17871 1
+ 51 25
= 17879 17880
spec 7286 5 7287
spec 17881 1 17882
subst 17873 7284 17867 17878 17883
= 17868 13
= 168 1
+ 5 51
spec 14783 51 14784
+ 17 51
= 1 17889
= 17889 1
s 4570
s 4572
= 17893 193
refl 17892
law 17895
subst 17894 4570 5 4829 17896
addS 5 0
law 17898
subst 17891 17892 6 17897 17899
refl 17887
law 17901
subst 17890 17887 6 17900 17902
subst 17886 17887 7282 17888 17903
refl 7
law 17905
subst 17885 6 7282 17904 17906
subst 17870 7283 17867 17884 17907
subst 17869 7 17867 17908 17906
+ 456 5
spec 7286 1 7287
spec 7285 5 17911
= 17865 42
= 6 1
+ 1 51
spec 15 1 2119
spec 14 51 17916
= 1 17887
= 17887 1
+ 1 0
s 17920
= 17892 193
add0 1
law 17923
refl 17921
law 17925
subst 17922 17920 1 17924 17926
addS 1 0
law 17928
subst 17919 17921 193 17927 17929
refl 17915
law 17931
subst 17918 17915 193 17930 17932
subst 17914 17915 456 17917 17933
refl 17862
law 17935
subst 17913 193 456 17934 17936
subst 17866 17910 17867 17912 17937
subst 17866 17867 7 17909 17938
subst 17866 7 17 2119 17939
mp 17863 17864 17940
intro 17941
mp 646 17861 17942
mp 1770 17943 2119
mp 4321 17857 17944
* 13691 5
s 17212
= 17946 17947
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
* 12162 1
* 12161 12161
* 12161 17956
s 17957
= 17955 17958
imp 17959 89
all 17960
= 456 12161
imp 17962 89
all 17963
imp 17964 89
spec 570 603 2119
spec 6267 234 6268
mp 6257 17967 6270
mp 13592 17968 2119
mp 17965 17966 17969
* 296 298
s 17971
* 17972 5
s 17197
= 17973 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
* 335 17
* 335 13690
* 17982 17983
+ 17984 5
* 13691 17985
= 17986 17947
imp 17987 89
all 17988
imp 17989 89
* 373 12161
* 10342 17991
+ 17992 1
spec 17979 17993 2119
* 12162 17993
* 12772 17992
s 17996
= 17995 17997
spec 17988 17992 2119
= 17986 1
* 12162 17992
+ 18001 17955
* 13691 17984
+ 18003 17946
= 18004 1
+ 18001 17958
* 13690 13690
* 13690 18007
s 18008
+ 18003 18009
= 18010 1
* 735 17992
s 18012
+ 18001 18013
* 12710 17984
s 18015
+ 18003 18016
= 18017 1
+ 12162 735
* 18019 17992
s 18020
+ 13691 12710
* 18022 17984
s 18023
* 1 17984
s 18025
= 18024 18026
= 1 12801
= 12801 1
+ 373 168
* 18030 375
s 18031
+ 335 373
* 18033 337
s 18034
= 18035 1
+ 12161 735
s 18037
= 1 18022
+ 13691 1
+ 13690 1
s 18041
= 18040 18042
spec 11 12161 2119
spec 18043 735 18044
refl 18019
law 18046
subst 18039 18019 18038 18045 18047
= 18035 193
* 18033 1
+ 789 527
= 18050 18051
+ 296 5
* 18053 1
+ 6399 59
= 18054 18055
all 18056
spec 80 373 2119
spec 18057 168 18058
spec 18052 375 18059
refl 18032
law 18061
subst 18049 18031 18037 18060 18062
subst 18036 18038 18019 18048 18063
s 6066
= 12801 18065
s 1455
= 1 18033
addS 373 17
law 18069
refl 18030
law 18071
subst 18068 18030 18067 18070 18072
= 296 193
+ 335 112
= 1 18075
refl 1455
law 18077
subst 18076 1455 127 2119 18078
refl 335
law 18080
subst 18074 127 1455 18079 18081
subst 15580 18067 18030 18073 18082
refl 12772
law 18084
subst 18066 335 18030 18083 18085
subst 18029 18032 18019 18064 18086
subst 18028 12772 18019 18087 18085
refl 18021
law 18089
subst 18027 18019 12772 18088 18090
+ 18001 18012
s 18092
+ 18003 18015
s 18094
= 18095 193
= 1 18023
* 18022 1
* 13691 1
* 12710 1
+ 18099 18100
= 18098 18101
+ 17972 5
* 18103 1
* 17972 1
+ 18105 59
= 18104 18106
all 18107
spec 80 12162 2119
spec 18108 735 18109
spec 18102 17992 18110
refl 18020
law 18112
subst 18097 18020 18092 18111 18113
refl 18093
law 18115
subst 18096 18092 18020 18114 18116
addS 18001 18012
law 18118
subst 18018 18093 18021 18117 18119
subst 18018 18021 17997 18091 18120
+ 18003 193
= 18010 18122
= 1 18015
= 18015 1
* 168 10342
* 375 17991
* 18126 18127
* 337 17983
* 1 18129
= 18130 18008
* 373 17982
= 1 18132
= 18132 1
* 373 273
* 335 11926
= 18136 789
refl 18135
law 18138
subst 18137 273 375 2119 18139
+ 17651 8218
+ 5003 18141
+ 5 18142
= 1 18136
= 18136 1
+ 5 5003
* 16152 18146
* 15559 16013
= 18148 1
+ 18146 18141
+ 16013 1
+ 17 17358
= 18151 18152
spec 15332 5003 15333
spec 18153 18141 18154
* 51 18146
* 112 18146
+ 18156 18157
* 51 16013
* 127 16013
+ 18159 18160
= 18161 1
+ 18146 18157
+ 16013 18160
= 18164 18151
= 18160 1
+ 8218 17651
+ 1 8264
= 17330 18168
spec 15 8218 2119
spec 18169 17651 18170
* 112 5003
+ 148 18172
* 127 5005
+ 146 18174
= 18175 1
+ 8218 18172
+ 8264 18174
= 18178 17330
= 18174 1
* 5 572
* 17 10071
= 18182 70
refl 18181
law 18184
subst 18183 572 5005 16386 18185
* 8218 17
* 8264 1
* 17 8731
= 18188 18189
spec 5029 112 5030
spec 18190 17 18191
* 148 17
* 146 112
= 18194 5037
refl 18193
law 18196
subst 18195 148 8218 16718 18197
= 1 18194
* 146 1
* 127 70
= 18200 18201
spec 8716 5 8717
spec 18202 17 18203
subst 18199 18193 18172 18204 18197
subst 18180 18193 18187 18198 18205
subst 18180 18187 18181 18192 18206
subst 18180 18181 17651 18186 18207
refl 18177
law 18209
subst 18179 18172 17651 18208 18210
+ 1 18174
= 18175 18212
refl 18173
law 18214
subst 18213 148 8218 16718 18215
subst 18176 18177 18167 18211 18216
* 127 25
+ 146 8731
= 18218 18219
* 234 8
+ 5033 8768
= 18221 18222
all 18223
spec 74 112 2119
spec 18224 5 18225
spec 18220 5003 18226
subst 18166 18173 18167 18217 18227
subst 18166 18167 18141 18171 18228
refl 18163
law 18230
subst 18165 18157 18141 18229 18231
+ 1 18160
= 18161 18233
= 18159 1
* 51 5003
+ 238 18236
+ 7584 16763
= 18238 1
+ 5 18236
+ 17 16763
= 18241 25
spec 56 5003 2119
refl 18240
law 18244
subst 18242 18236 5003 18243 18245
+ 1 16763
= 18238 18247
refl 18237
law 18249
subst 18248 238 5 9053 18250
subst 18239 18240 18146 18246 18251
spec 16783 5003 16784
subst 18235 18237 18146 18252 18253
refl 18158
law 18255
subst 18234 18156 18146 18254 18256
subst 18162 18163 18150 18232 18257
spec 16878 18146 16879
subst 18149 18158 18150 18258 18259
subst 18149 18150 18143 18155 18260
* 16152 273
* 15559 11926
= 18263 16876
= 11926 1
* 17871 5
* 16152 17
= 18267 1
+ 238 69
+ 7584 572
= 18270 1
+ 5 69
+ 17 572
= 18273 25
refl 18272
law 18275
subst 18274 69 5003 5062 18276
= 18270 17676
refl 18269
law 18279
subst 18278 238 5 9053 18280
subst 18271 18272 18146 18277 18281
= 16857 16860
spec 7648 17 7649
spec 18283 5 18284
subst 18268 18269 18146 18282 18285
= 11926 8995
= 373 1
spec 13223 51 13224
= 1 16341
= 16341 1
= 16345 193
add0 17
law 18293
refl 17893
law 18295
subst 18292 4572 17 18294 18296
addS 17 0
law 18298
subst 18291 17893 168 18297 18299
refl 17889
law 18301
subst 18290 17889 168 18300 18302
subst 18288 17889 17871 18289 18303
refl 273
law 18305
subst 18287 168 17871 18304 18306
subst 18265 18266 18146 18286 18307
refl 18262
law 18309
subst 18264 273 18146 18308 18310
* 1 11926
= 18136 18312
subst 18313 373 16152 16358 18139
subst 18145 18262 18147 18311 18314
subst 18145 18147 18143 18261 18315
subst 18144 18135 18143 18316 18139
+ 5 8218
* 17871 18318
+ 17 8264
* 16152 18320
= 18321 1
+ 5003 17651
+ 18318 18323
+ 5005 17750
+ 18320 18325
= 18326 1
+ 8218 18323
+ 5 18328
+ 8264 18325
+ 17 18330
= 18331 25
= 18330 1
+ 5003 18167
+ 8264 17750
+ 5005 18335
= 18336 17358
refl 18334
law 18338
subst 18337 18167 18141 18171 18339
+ 8264 17358
+ 5005 17330
= 18341 18342
+ 8220 8
+ 8220 1
+ 5 18345
= 18344 18346
all 18347
spec 34 8218 2119
spec 18348 5003 18349
spec 18343 17651 18350
subst 18333 18334 18142 18340 18351
refl 18329
law 18353
subst 18332 18328 18142 18352 18354
+ 18320 1
+ 17 17330
= 18356 18357
spec 15332 8218 15333
spec 18358 18323 18359
subst 18327 18329 18143 18355 18360
* 51 18318
* 17 18318
+ 18362 18363
* 51 18320
* 112 18320
+ 18365 18366
= 18367 1
+ 18318 18363
+ 18320 18366
= 18370 18356
= 18366 1
+ 69 17786
* 112 8264
+ 572 18374
= 18375 1
+ 5003 17786
+ 5005 18374
= 18378 17358
= 18374 1
* 5003 112
spec 5071 112 5072
* 572 127
= 18383 8809
refl 17796
law 18385
subst 18384 69 5003 5062 18386
= 1 18383
spec 17694 112 17695
subst 18388 17796 17786 18389 18386
subst 18380 17796 18381 18387 18390
subst 18380 18381 17651 18382 18391
refl 18377
law 18393
subst 18379 17786 17651 18392 18394
+ 1 18374
= 18375 18396
refl 18373
law 18398
subst 18397 69 5003 5062 18399
subst 18376 18377 18323 18395 18400
* 112 25
+ 572 478
= 18402 18403
spec 16211 5 16212
spec 18404 8218 18405
subst 18372 18373 18323 18401 18406
refl 18369
law 18408
subst 18371 18363 18323 18407 18409
+ 1 18366
= 18367 18411
= 18365 1
+ 238 17455
* 51 8264
+ 7584 18415
= 18416 1
+ 5 17455
+ 17 18415
= 18419 25
spec 56 8218 2119
refl 18418
law 18422
subst 18420 17455 8218 18421 18423
+ 1 18415
= 18416 18425
refl 18414
law 18427
subst 18426 238 5 9053 18428
subst 18417 18418 18318 18424 18429
spec 16783 8218 16784
subst 18413 18414 18318 18430 18431
refl 18364
law 18433
subst 18412 18362 18318 18432 18434
subst 18368 18369 18324 18410 18435
spec 18283 18318 18284
subst 18322 18364 18324 18436 18437
subst 18322 18324 18143 18361 18438
* 17871 10342
* 16152 17982
= 18441 16857
= 17982 1
* 16152 5
* 15559 17
= 18445 1
+ 238 148
+ 7584 146
= 18448 1
+ 5 148
+ 17 146
= 18451 25
refl 18450
law 18453
subst 18452 148 8218 16718 18454
+ 1 146
= 18448 18456
refl 18447
law 18458
subst 18457 238 5 9053 18459
subst 18449 18450 18318 18455 18460
spec 16878 5 16879
subst 18446 18447 18318 18461 18462
= 17982 8995
refl 10342
law 18465
subst 18464 373 16152 16358 18466
subst 18443 18444 18318 18463 18467
refl 18440
law 18469
subst 18442 10342 18318 18468 18470
* 1 17982
= 18132 18472
refl 18126
law 18474
subst 18473 168 17871 18304 18475
subst 18134 18440 18319 18471 18476
subst 18134 18319 18143 18439 18477
subst 18134 18143 18135 18317 18478
subst 18134 18135 12161 18140 18479
subst 18133 18126 12161 18480 18475
* 13690 1
= 18482 18008
= 1 18129
= 18129 1
* 375 373
* 18486 12161
* 337 335
* 18488 13690
* 1 13690
= 18489 18490
spec 6080 373 6081
refl 18487
law 18493
subst 18491 18486 12161 18492 18494
= 1 18489
* 18488 1
* 337 789
= 18497 18498
spec 6111 373 6112
spec 18499 12161 18500
subst 18496 18487 18127 18501 18494
subst 18485 18487 17956 18495 18502
refl 18127
law 18504
subst 18484 18127 17956 18503 18505
refl 17957
law 18507
subst 18483 17956 18127 18506 18508
subst 18131 12161 18126 18481 18509
* 17982 1
* 12710 18511
* 18132 4985
= 18512 18513
* 12756 59
* 786 9268
= 18515 18516
all 18517
* 7559 59
* 1376 70
= 18519 18520
all 18521
all 18522
spec 578 168 2119
spec 18523 375 18524
spec 18518 10342 18525
spec 18514 17991 18526
subst 18125 18128 17957 18510 18527
refl 18012
law 18529
subst 18124 18012 17957 18528 18530
refl 18006
law 18532
subst 18123 17957 18012 18531 18533
subst 18011 18014 17997 18121 18534
+ 18003 1
= 18004 18536
refl 18002
law 18538
subst 18537 17955 17958 2119 18539
subst 18005 18006 17997 18535 18540
+ 17984 1
* 13691 18542
+ 18003 18099
= 18543 18544
* 17972 8
+ 17973 18105
= 18546 18547
all 18548
spec 74 12162 2119
spec 18549 17992 18550
spec 18545 1 18551
subst 18000 18002 17997 18541 18552
mp 17998 17999 18553
intro 18554
mp 17990 17994 18555
intro 18556
mp 17981 2119 18557
intro 18558
gen 18559
mp 17961 17970 18560
intro 18561
dne 18562
mp 17954 2119 18563
intro 18564
gen 18565
mp 17854 17945 18566
intro 18567
dne 18568
mp 17851 2119 18569
intro 18570
gen 18571
mp 601 2119 18572
intro 18573
dne 18574
intro 18575
intro 18576
intro 18577
intro 18578
gen 18579
gen 18580
gen 18581
gen 18582
mp 624 17841 18583
intro 18584
* 10071 69
= 18586 1
* 112 83
* 112 69
* 127 18589
= 18590 1
* 112 8951
* 146 148
= 1 18593
spec 18202 70 18203
refl 574
law 18596
subst 18594 574 18592 18595 18597
= 18590 8731
= 18589 1
* 17 148
= 1 18601
= 18601 1
= 18601 70
refl 8951
law 18605
subst 18604 70 8995 17407 18606
subst 18603 17784 17647 17805 18607
subst 18602 8951 17647 18608 18606
* 17 64
= 18172 1
* 1 69
= 18181 59
refl 18612
law 18614
subst 18613 69 5003 5062 18615
* 8995 5
spec 17401 5 17402
* 70 5
= 18193 8995
refl 18619
law 18621
subst 18620 70 8995 17407 18622
= 1 18193
spec 5028 5 17412
subst 18624 18619 18610 18625 18622
subst 18611 18619 18617 18623 18626
subst 18611 18617 18612 18618 18627
subst 18611 18612 17647 18616 18628
= 18589 478
refl 83
law 18631
subst 18630 59 64 8998 18632
subst 18600 18610 17647 18629 18633
subst 18600 17647 8951 18609 18634
refl 18588
law 18636
subst 18599 83 8951 18635 18637
subst 18591 18592 574 18598 18638
spec 16694 59 16695
subst 18587 18588 574 18639 18640
gen 18641
gen 18642
gen 18643
gen 18644
mp 579 18585 18645
intro 18646
spec 561 1 2119
mp 469 18648 2119
* 17 17296
s 18650
= 1403 18651
imp 18652 89
all 18653
imp 18654 89
s 59
* 6 18656
= 18657 565
spec 18653 18656 2119
s 64
* 193 18660
* 1 1
* 1 18662
s 18663
= 18661 18664
subst 4088 5 193 2119 4350
* 6 5
s 18667
* 12398 18668
= 18669 1
+ 18662 18663
+ 18662 18671
+ 18662 18672
+ 1 18673
+ 1 18674
+ 1 18675
+ 51 18676
+ 51 18677
* 193 193
* 193 18679
s 18680
* 6 6
* 6 18682
s 18683
= 1 18684
= 18684 1
+ 18677 51
+ 563 564
+ 563 18688
+ 563 18689
+ 5 18690
+ 5 18691
+ 5 18692
+ 51 18693
+ 18694 51
= 18695 1
+ 18676 51
+ 51 18697
+ 18693 51
+ 51 18699
= 18700 456
= 18699 1
+ 51 18675
+ 1 18703
spec 16813 18675 16815
+ 18675 51
+ 1 18706
+ 18692 51
+ 5 18708
= 18709 8
= 18708 1
+ 51 18674
+ 1 18712
spec 16813 18674 16815
+ 18674 51
+ 1 18715
+ 18691 51
+ 5 18717
= 18718 8
= 18717 1
+ 51 18673
+ 1 18721
spec 16813 18673 16815
+ 18673 51
+ 1 18724
+ 18690 51
+ 5 18726
= 18727 8
= 18726 1
+ 51 18672
+ 18662 18730
+ 563 456
+ 563 1
+ 51 18733
= 18732 18734
+ 17296 8
+ 17296 1
+ 5 18737
= 18736 18738
all 18739
spec 34 18662 2119
spec 18740 51 18741
spec 18735 18672 18742
+ 18672 51
+ 18662 18744
+ 18689 51
+ 563 18746
= 18747 18733
= 18746 1
+ 51 18671
+ 18662 18750
spec 18735 18671 18742
+ 18671 51
+ 18662 18753
+ 18688 51
+ 563 18755
= 18756 18733
= 18755 1
+ 51 18663
+ 18662 18759
spec 18735 18663 18742
+ 18663 51
+ 18662 18762
+ 564 51
+ 563 18764
= 18765 18733
+ 564 1
+ 1 564
= 18767 18768
spec 15 18663 2119
spec 18769 51 18770
refl 18763
law 18772
subst 18766 18762 18759 18771 18773
+ 18688 1
+ 563 18767
= 18775 18776
+ 17296 5
+ 18778 1
= 18779 18736
all 18780
spec 23 18662 2119
spec 18781 18663 18782
spec 18777 51 18783
subst 18758 18763 18760 18774 18784
subst 18758 18760 18750 18761 18785
refl 18754
law 18787
subst 18757 18753 18750 18786 18788
+ 18689 1
+ 563 18775
= 18790 18791
spec 18781 18671 18782
spec 18792 51 18793
subst 18749 18754 18751 18789 18794
subst 18749 18751 18730 18752 18795
refl 18745
law 18797
subst 18748 18744 18730 18796 18798
+ 18690 1
+ 563 18790
= 18800 18801
spec 18781 18672 18782
spec 18802 51 18803
subst 18729 18745 18731 18799 18804
subst 18729 18731 18721 18743 18805
refl 18725
law 18807
subst 18728 18724 18721 18806 18808
+ 18691 1
+ 5 18800
= 18810 18811
spec 22 18673 15373
spec 18812 51 18813
subst 18720 18725 18722 18809 18814
subst 18720 18722 18712 18723 18815
refl 18716
law 18817
subst 18719 18715 18712 18816 18818
+ 18692 1
+ 5 18810
= 18820 18821
spec 22 18674 15373
spec 18822 51 18823
subst 18711 18716 18713 18819 18824
subst 18711 18713 18703 18714 18825
refl 18707
law 18827
subst 18710 18706 18703 18826 18828
+ 18693 1
+ 5 18820
= 18830 18831
spec 22 18675 15373
spec 18832 51 18833
subst 18702 18707 18704 18829 18834
subst 18702 18704 18677 18705 18835
refl 18698
law 18837
subst 18701 18697 18677 18836 18838
+ 18694 1
+ 51 18830
= 18840 18841
spec 7286 18676 7287
spec 18842 51 18843
subst 18696 18698 18678 18839 18844
s 18677
= 1 18695
+ 18677 0
s 18848
+ 18694 0
s 18850
= 18851 193
add0 18677
law 18853
refl 18849
law 18855
subst 18852 18848 18677 18854 18856
addS 18677 0
law 18858
subst 18696 18849 18846 18857 18859
refl 18687
law 18861
subst 18847 18687 18846 18860 18862
= 18684 193
= 18683 1
+ 1 18662
+ 1 18866
+ 51 18867
* 456 18868
+ 5 563
+ 5 18870
+ 51 18871
* 7282 18872
= 18873 1
+ 1 18672
+ 18868 18875
+ 5 18689
+ 18872 18877
= 18878 1
+ 18867 18875
+ 51 18880
+ 18871 18877
+ 51 18882
= 18883 456
= 18882 1
+ 18866 18875
+ 1 18886
+ 18870 18877
+ 5 18888
= 18889 8
= 18888 1
+ 18662 18875
+ 1 18892
+ 563 18877
+ 5 18894
= 18895 8
+ 563 8
+ 5 18733
= 18897 18898
spec 18740 1 18741
spec 18899 18672 18900
refl 18893
law 18902
subst 18896 18892 18674 18901 18903
+ 18870 1
= 18905 18898
spec 22 18662 15373
spec 18906 18875 18907
subst 18891 18893 18675 18904 18908
refl 18887
law 18910
subst 18890 18886 18675 18909 18911
+ 18871 1
+ 5 18905
= 18913 18914
spec 22 18866 15373
spec 18915 18875 18916
subst 18885 18887 18676 18912 18917
refl 18881
law 18919
subst 18884 18880 18676 18918 18920
+ 18872 1
+ 51 18913
= 18922 18923
spec 7286 18867 7287
spec 18924 18875 18925
subst 18879 18881 18677 18921 18926
* 51 18868
* 1 18868
+ 18928 18929
* 51 18872
* 5 18872
+ 18931 18932
= 18933 1
+ 18868 18929
+ 18872 18932
= 18936 18922
= 18932 1
* 1 18867
+ 52 18939
* 5 18871
+ 4834 18941
= 18942 1
+ 1 18939
+ 5 18941
= 18945 8
= 18941 1
* 1 18866
+ 18662 18948
* 5 18870
+ 563 18950
= 18951 18733
* 5 8
+ 563 59
= 18953 18954
spec 73 1 15472
spec 18955 18662 18956
refl 18949
law 18958
subst 18952 18948 18671 18957 18959
spec 18955 18866 18956
subst 18947 18949 18672 18960 18961
refl 18944
law 18963
subst 18946 18939 18672 18962 18964
+ 1 18941
= 18942 18966
refl 18940
law 18968
subst 18967 52 1 4837 18969
subst 18943 18944 18875 18965 18970
spec 15486 18867 15487
subst 18938 18940 18875 18971 18972
refl 18935
law 18974
subst 18937 18929 18875 18973 18975
+ 1 18932
= 18933 18977
= 18931 1
* 51 18867
+ 17452 18980
* 51 18871
+ 17452 18982
= 18983 1
+ 51 18980
+ 51 18982
= 18986 456
= 18982 1
* 51 18866
+ 55 18989
* 51 18870
+ 238 18991
= 18992 1
+ 1 18989
+ 5 18991
= 18995 8
= 18991 1
* 51 18662
+ 55 18998
* 51 563
+ 238 19000
= 19001 1
+ 1 18998
+ 5 19000
= 19004 8
spec 56 18662 2119
refl 19003
law 19007
subst 19005 18998 18662 19006 19008
+ 1 19000
= 19001 19010
refl 18999
law 19012
subst 19011 55 1 9434 19013
subst 19002 19003 18866 19009 19014
spec 8886 1 8887
spec 8885 18662 19016
subst 18997 18999 18866 19015 19017
refl 18994
law 19019
subst 18996 18989 18866 19018 19020
+ 1 18991
= 18992 19022
refl 18990
law 19024
subst 19023 55 1 9434 19025
subst 18993 18994 18867 19021 19026
spec 8885 18866 19016
subst 18988 18990 18867 19027 19028
refl 18985
law 19030
subst 18987 18980 18867 19029 19031
+ 1 18982
= 18983 19033
refl 18981
law 19035
subst 19034 17452 51 17467 19036
subst 18984 18985 18868 19032 19037
spec 17474 18867 17475
subst 18979 18981 18868 19038 19039
refl 18930
law 19041
subst 18978 18928 18868 19040 19042
subst 18934 18935 18876 18976 19043
spec 7648 1 7649
spec 7647 18868 19045
subst 18874 18930 18876 19044 19046
subst 18874 18876 18677 18927 19047
* 456 18679
* 7282 18682
= 19050 7645
= 18682 1
* 456 456
* 7282 7282
= 19054 1
+ 456 18866
spec 7285 18866 17911
* 1 456
+ 17472 19058
* 51 7282
* 5 7282
+ 19060 19061
= 19062 1
+ 456 19058
+ 7282 19061
= 19065 7283
= 19061 1
+ 52 18662
+ 4834 563
+ 1 563
= 19069 19070
refl 19068
law 19072
subst 19071 52 1 4837 19073
spec 15486 1 15487
subst 19067 19068 18866 19074 19075
refl 19064
law 19077
subst 19066 19058 18866 19076 19078
+ 1 19061
= 19062 19080
= 19060 1
+ 17452 238
= 19083 1
+ 51 55
+ 51 238
= 19086 456
refl 19085
law 19088
subst 19087 55 1 9434 19089
+ 1 238
= 19083 19091
refl 17473
law 19093
subst 19092 17452 51 17467 19094
subst 19084 19085 456 19090 19095
spec 17474 1 17475
subst 19082 17473 456 19096 19097
refl 19059
law 19099
subst 19081 17472 456 19098 19100
subst 19063 19064 19056 19079 19101
spec 7647 456 19045
subst 19055 19059 19056 19102 19103
subst 19055 19056 18868 19057 19104
* 456 193
* 7282 6
= 19107 7645
refl 19106
law 19109
subst 19108 193 456 17934 19110
* 1 6
= 18682 19112
refl 18679
law 19114
subst 19113 193 456 17934 19115
subst 19052 19106 19053 19111 19116
subst 19052 19053 18868 19105 19117
refl 19049
law 19119
subst 19051 18679 18868 19118 19120
* 1 18682
= 18683 19122
refl 18680
law 19124
subst 19123 193 456 17934 19125
subst 18865 19049 18869 19121 19126
subst 18865 18869 18677 19048 19127
refl 18681
law 19129
subst 18864 18680 18677 19128 19130
subst 18686 18846 18687 18863 19131
subst 18686 18687 18678 18845 19132
subst 18685 18681 18678 19133 19130
+ 51 456
+ 51 18866
* 19135 19136
+ 51 7282
+ 51 18870
* 19138 19139
= 19140 1
+ 1 18875
+ 51 19142
+ 19136 19143
+ 5 18877
+ 51 19145
+ 19139 19146
= 19147 1
+ 18866 19143
+ 51 19149
+ 18870 19146
+ 51 19151
= 19152 456
= 19151 1
+ 18662 19143
+ 1 19155
+ 563 19146
+ 5 19157
= 19158 8
= 19157 1
+ 18662 19142
+ 51 19161
+ 563 19145
+ 51 19163
= 19164 456
= 19163 1
spec 18899 18875 18900
subst 19166 18893 18675 18904 19167
refl 19162
law 19169
subst 19165 19161 18675 19168 19170
spec 18735 19142 18742
subst 19160 19162 18703 19171 19172
refl 19156
law 19174
subst 19159 19155 18703 19173 19175
spec 18906 19143 18907
subst 19154 19156 18704 19176 19177
subst 19154 18704 18677 18705 19178
refl 19150
law 19180
subst 19153 19149 18677 19179 19181
+ 19139 1
+ 51 18905
= 19183 19184
spec 7286 18866 7287
spec 19185 19143 19186
subst 19148 19150 18678 19182 19187
* 51 19136
* 456 19136
+ 19189 19190
* 51 19139
* 7282 19139
+ 19192 19193
= 19194 1
+ 19136 19190
+ 19139 19193
= 19197 19183
= 19193 1
+ 1 18671
+ 19136 19200
+ 5 18688
+ 19139 19202
= 19203 1
+ 18866 19200
+ 51 19205
+ 18870 19202
+ 51 19207
= 19208 456
= 19207 1
+ 18662 19200
+ 1 19211
+ 563 19202
+ 5 19213
= 19214 8
spec 18899 18671 18900
refl 19212
law 19217
subst 19215 19211 18875 19216 19218
spec 18906 19200 18907
subst 19210 19212 19142 19219 19220
refl 19206
law 19222
subst 19209 19205 19142 19221 19223
spec 19185 19200 19186
subst 19204 19206 19143 19224 19225
* 1 19136
+ 19189 19227
* 5 19139
+ 19192 19229
= 19230 1
+ 19136 19227
+ 19139 19229
= 19233 19183
= 19229 1
+ 52 18948
+ 4834 18950
= 19237 1
+ 1 18948
+ 5 18950
= 19240 8
refl 19239
law 19242
subst 19241 18948 18671 18957 19243
+ 1 18950
= 19237 19245
refl 19236
law 19247
subst 19246 52 1 4837 19248
subst 19238 19239 19200 19244 19249
spec 15486 18866 15487
subst 19235 19236 19200 19250 19251
refl 19232
law 19253
subst 19234 19227 19200 19252 19254
+ 1 19229
= 19230 19256
= 19192 1
+ 17452 18989
+ 17452 18991
= 19260 1
+ 51 18989
+ 51 18991
= 19263 456
refl 19262
law 19265
subst 19264 18989 18866 19018 19266
= 19260 19022
refl 19259
law 19269
subst 19268 17452 51 17467 19270
subst 19261 19262 19136 19267 19271
spec 17474 18866 17475
subst 19258 19259 19136 19272 19273
refl 19228
law 19275
subst 19257 19189 19136 19274 19276
subst 19231 19232 19201 19255 19277
spec 7647 19136 19045
subst 19199 19228 19201 19278 19279
subst 19199 19201 19143 19226 19280
refl 19196
law 19282
subst 19198 19190 19143 19281 19283
+ 1 19193
= 19194 19285
refl 19191
law 19287
subst 19286 19189 19136 19274 19288
subst 19195 19196 19144 19284 19289
* 19138 1
+ 55 7645
= 19291 19292
spec 7648 456 7649
spec 19293 19136 19294
subst 19141 19191 19144 19290 19295
subst 19141 19144 18678 19188 19296
* 193 1
s 19298
* 19135 19299
* 19138 18668
= 19301 19291
= 18668 1
+ 18866 51
+ 18870 51
= 19305 1
+ 51 18662
+ 1 19307
spec 16813 18662 16815
+ 18662 51
+ 1 19310
+ 563 51
+ 5 19312
= 19313 8
= 18733 19070
spec 15 18662 2119
spec 19315 51 19316
refl 19311
law 19318
subst 19314 19310 19307 19317 19319
spec 18906 51 18907
subst 19306 19311 19308 19320 19321
subst 19306 19308 19136 19309 19322
s 18866
= 1 19305
+ 18866 0
s 19326
+ 18870 0
s 19328
= 19329 193
add0 18866
law 19331
refl 19327
law 19333
subst 19330 19326 18866 19332 19334
addS 18866 0
law 19336
subst 19306 19327 19324 19335 19337
refl 19304
law 19339
subst 19325 19304 19324 19338 19340
= 18668 193
= 18667 1
* 456 1
* 7282 5
= 19345 1
+ 55 18662
+ 238 563
= 19348 19070
refl 19347
law 19350
subst 19349 55 1 9434 19351
spec 7647 1 19045
subst 19346 19347 18866 19352 19353
= 18667 64
refl 19298
law 19356
subst 19355 193 456 17934 19357
subst 19343 19344 18866 19354 19358
refl 19299
law 19360
subst 19342 19298 18866 19359 19361
subst 19303 19324 19304 19341 19362
subst 19303 19304 19136 19323 19363
refl 19300
law 19365
subst 19302 19299 19136 19364 19366
* 1 18668
= 18669 19368
s 193
= 12398 1
+ 456 51
+ 7282 51
= 19373 1
+ 51 17915
+ 51 17887
= 19376 456
refl 19375
law 19378
subst 19377 17915 456 17917 19379
spec 7285 51 17911
subst 19374 19375 19135 19380 19381
s 456
= 1 19373
+ 456 0
s 19385
+ 7282 0
s 19387
= 19388 193
add0 456
law 19390
refl 19386
law 19392
subst 19389 19385 456 19391 19393
addS 456 0
law 19395
subst 19374 19386 19383 19394 19396
refl 19372
law 19398
subst 19384 19372 19383 19397 19399
= 12398 193
refl 19370
law 19402
subst 19401 193 456 17934 19403
subst 19371 19383 19372 19400 19404
subst 19371 19372 19135 19382 19405
* 19370 19299
refl 19407
law 19408
subst 19369 19370 19135 19406 19409
subst 18670 19300 19137 19367 19410
subst 18670 19137 18678 19297 19411
subst 18670 18678 18681 19134 19412
subst 18665 193 5 18666 19413
mp 18658 18659 19414
intro 19415
mp 18655 2119 19416
intro 19417
gen 19418
mp 196 18649 19419
intro 19420
dne 19421
intro 19422
gen 19423
mp 571 18647 19424
intro 19425
spec 4892 1 4893
mp 469 19427 2119
mp 2273 19428 2318
intro 19429
mp 192 2330 19430
intro 19431
gen 19432
mp 562 19426 19433
intro 19434
imp 549 89
all 19436
= 14077 17
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 834 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
* 193 5
spec 539 19448 2119
spec 19447 17 19449
imp 842 89
all 19451
imp 19452 89
spec 19451 1 2119
imp 14084 842
* 604 1
+ 19456 5
= 19457 375
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 11891 19462
imp 19463 89
imp 19464 11900
all 19465
= 542 337
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
imp 263 19471
imp 19472 89
= 337 265
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 263 19478
imp 19479 89
imp 19473 19480
all 19481
all 19482
spec 553 112 2119
spec 19483 17 19484
spec 19466 5 19485
spec 19455 1 19486
mp 549 19487 2119
mp 272 19454 19488
intro 19489
mp 19453 2119 19490
intro 19491
gen 19492
mp 19437 19450 19493
intro 19494
dne 19495
gen 19496
gen 19497
gen 19498
mp 560 19435 19499
intro 19500
mp 548 2119 14223
intro 19502
dne 19503
mp 263 2119 19504
mp 546 2119 2119
intro 19506
intro 19507
mp 548 2119 19508
intro 19509
dne 19510
spec 687 1 2119
= 1 14236
subst 19513 542 127 2119 14244
subst 10305 542 265 14245 19514
mp 266 19512 19515
intro 19516
mp 689 2119 19517
intro 19518
gen 19519
mp 545 19511 19520
intro 19521
dne 19522
mp 269 19505 19523
intro 19524
intro 19525
gen 19526
gen 19527
gen 19528
gen 19529
mp 554 19501 19530
intro 19531
= 528 168
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 526 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 538 19542
all 19543
= 7 168
imp 19545 89
all 19546
imp 19547 89
+ 1403 5
= 19549 0
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 19548 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
ind 538
+ 58 0
= 19561 0
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 460 19566
imp 19567 89
spec 19557 0 2119
mp 460 2119 17856
* 193 0
+ 19571 0
= 19572 0
spec 19563 0 2119
* 6 0
+ 19575 0
= 19576 1
mul0 193
law 19578
add0 19571
law 19580
subst 19577 19571 0 19579 19581
mp 19573 19574 19582
intro 19583
mp 19565 19570 19584
intro 19585
mp 19568 19569 19586
intro 19587
mp 19559 19560 19588
+ 789 5
= 19590 373
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 4364 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
mp 532 2119 2119
intro 19601
intro 19602
mp 534 2119 19603
intro 19604
dne 19605
+ 6399 5
= 19607 335
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 17056 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
= 6 373
imp 19618 89
= 3251 335
imp 19620 89
all 19621
imp 19622 89
+ 789 168
= 19624 373
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
imp 19623 19629
imp 19630 89
spec 19615 6 2119
imp 17886 89
imp 19633 3321
imp 10933 19634
spec 210 6 2119
spec 19635 373 19636
mp 13425 19637 2119
mp 19619 19638 2119
mp 19623 2119 19639
+ 527 6
= 19641 168
spec 19626 1 2119
+ 786 168
= 19644 1
s 528
s 14266
= 19647 193
refl 19646
law 19649
subst 19648 528 17 2119 19650
addS 527 5
law 19652
subst 19645 19646 168 19651 19653
mp 19642 19643 19654
intro 19655
mp 19628 19640 19656
intro 19657
mp 19631 19632 19658
intro 19659
mp 19617 2119 19660
intro 19661
+ 789 0
= 19663 373
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 6261 19668
imp 19669 89
spec 19615 0 2119
spec 460 112 2119
mp 6261 2119 19672
* 373 193
+ 19674 0
= 19675 168
spec 19665 193 2119
+ 14669 0
= 19678 1
+ 527 373
= 14514 1
+ 64 1
+ 64 168
= 19682 19683
= 1 335
= 1 168
refl 6
law 19687
subst 19686 6 373 2119 19688
refl 373
law 19690
subst 19685 373 6 19689 19691
+ 58 6
refl 19693
law 19694
subst 19684 6 373 19692 19695
subst 19681 19641 168 19654 19696
mulS 373 1
law 19698
add0 19674
law 19700
subst 19679 19674 19680 19699 19701
subst 19679 19680 168 19697 19702
mp 19676 19677 19703
intro 19704
mp 19667 19673 19705
intro 19706
mp 19670 19671 19707
intro 19708
mp 19617 2119 19709
intro 19710
mp 19619 19662 19711
intro 19712
dne 19713
mp 19617 2119 19714
intro 19715
gen 19716
mp 531 19606 19717
intro 19718
dne 19719
intro 19720
mp 534 2119 14405
intro 19722
dne 19723
mp 526 19721 19724
mp 19600 2119 19725
intro 19726
gen 19727
mp 537 2119 19728
intro 19729
dne 19730
intro 19731
gen 19732
mp 19544 19589 19733
gen 19734
mp 540 19532 19735
intro 19736
imp 3326 508
imp 469 19738
all 19739
imp 19740 512
imp 19741 89
imp 19742 89
imp 469 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 520 19748
all 19749
imp 2246 508
imp 469 19751
all 19752
imp 19753 200
imp 19754 89
imp 19755 89
imp 469 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
ind 520
= 59 168
imp 19763 89
all 19764
imp 19765 89
imp 2246 19766
imp 469 19767
all 19768
imp 102 89
imp 19769 19770
imp 19771 89
imp 19772 89
imp 460 19773
imp 19774 89
spec 19759 193 2119
= 456 0
imp 19777 89
all 19778
imp 19779 89
spec 181 0 2119
imp 108 469
imp 465 19782
all 19783
spec 125 51 2119
spec 19784 1 19785
spec 19783 0 19786
mp 469 19787 2119
mp 2246 19788 2119
mp 19780 19781 19789
intro 19790
dne 19791
intro 19792
intro 19793
gen 19794
mp 19769 2119 19795
mp 102 19796 14059
intro 19797
mp 19772 19570 19798
intro 19799
mp 19775 19776 19800
intro 19801
mp 19761 19762 19802
= 8 335
imp 19804 89
all 19805
imp 19806 89
imp 19807 508
imp 469 19808
all 19809
imp 853 89
imp 19810 19811
imp 19812 89
imp 19813 89
imp 469 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
* 5 168
= 456 19820
imp 19821 89
all 19822
imp 19823 89
* 17 373
= 59 19825
imp 19826 89
all 19827
imp 19828 89
imp 3326 19829
imp 469 19830
all 19831
= 113 19820
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
imp 19832 19837
imp 19838 89
imp 19839 89
imp 19824 19840
imp 19841 89
spec 19817 19112 2119
= 456 168
imp 19844 89
all 19845
imp 19846 89
spec 476 1 2119
spec 475 6 19848
mp 469 19849 2119
spec 460 5 2119
mp 19847 19850 19851
mp 19824 2119 19852
imp 19686 89
= 70 112
imp 19855 89
all 19856
imp 19857 89
= 70 148
imp 19859 89
all 19860
imp 19861 89
imp 19858 19862
spec 489 1 2119
spec 488 5 19864
spec 19863 168 19865
imp 587 639
imp 469 19867
spec 19868 1 2119
mp 469 19869 2119
spec 491 17 17178
spec 209 168 14757
mp 3326 19872 2119
mp 19854 19873 2119
mp 526 19871 19874
mp 504 19870 19875
mp 508 19866 19876
mp 19829 2119 19877
intro 19878
= 64 19820
spec 19827 5 2119
= 8995 19825
subst 2315 1 168 2119 2317
* 1 373
= 527 19884
spec 66 168 2119
spec 19885 5 19886
subst 19882 168 1 19883 19887
mp 19880 19881 19888
intro 19889
mp 19829 2119 19890
intro 19891
mp 19854 19879 19892
intro 19893
dne 19894
intro 19895
intro 19896
gen 19897
mp 19832 2119 19898
= 8 19820
imp 19900 89
all 19901
imp 19902 89
spec 13215 1 13216
spec 14912 19112 19904
mp 121 19905 2119
spec 499 1 2119
spec 498 6 19907
mp 19847 19908 19851
mp 19903 19906 19909
mp 19836 19899 19910
intro 19911
mp 19839 19853 19912
intro 19913
mp 19842 19843 19914
intro 19915
intro 19916
mp 121 2119 2119
intro 19918
intro 19919
mp 513 2119 19920
intro 19921
dne 19922
mp 121 19917 19923
intro 19924
mp 511 2119 2119
intro 19926
intro 19927
mp 513 2119 19928
intro 19929
dne 19930
mp 511 19925 19931
intro 19932
mp 514 2119 2119
intro 19934
intro 19935
mp 516 2119 19936
intro 19937
dne 19938
mp 514 19933 19939
intro 19940
mp 516 2119 13386
intro 19942
dne 19943
mp 469 19941 19944
intro 19945
mp 517 19946 2119
mp 19819 2119 19947
intro 19948
gen 19949
mp 519 2119 19950
intro 19951
dne 19952
intro 19953
gen 19954
mp 19750 19803 19955
gen 19956
mp 522 19737 19957
intro 19958
+ 15426 1
= 19960 69
imp 19961 89
all 19962
imp 19963 89
= 25 15426
imp 19965 89
all 19966
imp 19967 89
= 113 16197
imp 19969 89
all 19970
imp 19971 89
+ 16197 1
= 19973 5
imp 19974 89
all 19975
imp 19976 89
imp 19977 121
imp 19972 19978
spec 14913 4834 14914
spec 19979 59 19980
= 5 4834
spec 14764 4834 14765
= 1 15426
refl 4834
law 19985
subst 19984 4834 5 15444 19986
mp 19982 19983 19987
mp 19968 19981 19988
= 19973 148
imp 19990 89
all 19991
imp 19992 89
imp 469 19993
imp 4097 19994
= 147 16208
imp 19996 89
all 19997
imp 19998 89
imp 108 19999
imp 4153 20000
all 20001
= 2571 112
imp 20003 89
all 20004
imp 20005 89
+ 5008 1
= 20007 148
imp 20008 89
all 20009
imp 20010 89
imp 108 20011
imp 20006 20012
all 20013
all 20014
spec 157 5 2119
spec 20015 5 20016
spec 20002 51 20017
spec 19995 1 20018
mp 4542 20019 13419
mp 469 20020 2119
mp 19964 19989 20021
intro 20022
gen 20023
gen 20024
mp 500 19959 20025
intro 20026
+ 17889 1
= 20028 17887
imp 20029 89
all 20030
imp 20031 89
= 7720 18
imp 20033 89
all 20034
imp 20035 89
imp 20036 14910
all 20037
spec 166 5 2119
spec 20038 1 20039
spec 164 51 20040
= 169 17887
imp 20042 89
all 20043
imp 20044 89
= 20028 168
imp 20046 89
all 20047
imp 20048 89
+ 16341 1
= 20050 373
imp 20051 89
all 20052
imp 20053 89
= 20050 5
imp 20055 89
all 20056
imp 20057 89
imp 10933 20058
imp 20054 20059
+ 15581 1
= 20061 17
imp 20062 89
all 20063
imp 20064 89
= 20061 5
imp 20066 89
all 20067
imp 20068 89
imp 108 20069
imp 20065 20070
all 20071
spec 125 17887 2119
spec 20072 6 20073
spec 20060 17915 20074
= 17887 6
imp 17891 20058
spec 110 17887 2119
spec 20077 6 20078
subst 19686 6 7282 17904 19688
subst 17891 7282 6 20080 17888
mp 20076 20079 20081
mp 20049 20075 20082
= 7 17887
imp 20084 89
all 20085
imp 20086 89
= 374 168
imp 20088 89
all 20089
imp 20090 89
imp 186 10933
imp 20091 20092
spec 10938 193 10939
spec 20093 17915 20094
mp 173 20095 2119
= 193 17915
imp 17914 186
spec 110 193 2119
spec 20098 17915 20099
subst 17918 17915 456 17917 17932
subst 17914 456 17915 20101 17934
mp 20097 20100 20102
mp 20087 20096 20103
mp 20045 20083 20104
mp 20032 20041 20105
intro 20106
gen 20107
gen 20108
mp 493 20027 20109
intro 20110
= 8731 572
imp 20112 89
all 20113
imp 20114 89
* 112 64
= 20116 69
spec 20113 64 2119
* 127 5003
= 20119 1
* 478 5
* 16208 17
= 20122 8995
refl 20121
law 20124
subst 20123 478 17 2119 20125
= 1 20122
spec 8716 1 8717
spec 16243 5 20128
subst 20127 20121 20116 20129 20125
subst 20120 20121 69 20126 20130
mp 20117 20118 20131
intro 20132
mp 20115 2119 20133
intro 20134
gen 20135
mp 481 2119 20136
intro 20137
dne 20138
intro 20139
gen 20140
gen 20141
gen 20142
mp 490 20111 20143
intro 20144
+ 17452 1
= 20146 69
imp 20147 89
all 20148
imp 20149 89
= 456 17452
imp 20151 89
all 20152
imp 20153 89
= 20146 5
imp 20155 89
all 20156
imp 20157 89
imp 20158 469
imp 20154 20159
spec 19784 17452 19785
spec 20160 59 20161
= 51 17452
= 51 1
imp 20164 469
spec 110 51 2119
spec 20165 17452 20166
= 1 17452
refl 17452
law 20169
subst 20168 17452 51 17467 20170
mp 20163 20167 20171
mp 20154 20162 20172
= 20146 148
imp 20174 89
all 20175
imp 20176 89
imp 469 20177
imp 716 20178
= 14970 16208
imp 20180 89
all 20181
imp 20182 89
imp 108 20183
imp 583 20184
all 20185
spec 14985 5 14986
spec 20186 51 20187
spec 20179 1 20188
mp 465 20189 2119
mp 469 20190 2119
mp 20150 20173 20191
intro 20192
intro 20193
gen 20194
gen 20195
mp 477 20145 20196
intro 20197
imp 97 460
spec 175 0 2119
spec 20199 1 20200
mp 97 20201 2279
gen 20202
mp 461 20198 20203
intro 20204
= 51 245
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 243 20210
imp 20211 89
= 51 265
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 263 20217
imp 20218 89
= 51 284
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 282 20224
imp 20225 89
imp 20219 20226
imp 440 20227
all 20228
all 20229
imp 20212 89
imp 20230 20231
imp 20232 89
imp 20233 89
imp 20212 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
spec 453 51 2119
s 17452
= 237 20241
imp 20242 89
all 20243
imp 20244 89
* 1 20241
+ 20246 51
= 51 20247
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
imp 20245 20252
imp 20253 89
* 168 51
s 20255
= 7 20256
imp 20257 89
all 20258
imp 20259 89
* 1 20256
+ 20261 5
= 51 20262
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 20260 20267
imp 20268 89
* 276 51
s 20270
= 275 20271
imp 20272 89
all 20273
imp 20274 89
* 1 20271
+ 20276 273
= 51 20277
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 20275 20282
imp 20283 89
imp 20269 20284
imp 440 20285
all 20286
all 20287
imp 20254 89
imp 20288 20289
imp 20290 89
imp 20291 89
imp 20254 20292
imp 20293 89
spec 20237 51 2119
+ 236 0
= 20296 20241
spec 20243 0 2119
= 20296 1
+ 51 51
= 1 20241
= 20241 1
= 1 20300
= 20300 1
+ 51 0
s 20305
= 20306 193
refl 20306
law 20308
subst 20307 20305 51 4372 20309
addS 51 0
law 20311
subst 20304 20306 236 20310 20312
refl 20300
law 20314
subst 20303 20300 236 20313 20315
= 20241 193
refl 20241
law 20318
subst 20317 17452 51 17467 20319
subst 20302 236 20300 20316 20320
subst 20301 20241 20300 20321 20319
+ 20300 0
add0 20300
law 20324
= 20296 17920
refl 20296
law 20327
subst 20326 236 20300 20316 20328
subst 20299 20323 20300 20325 20329
subst 20299 20300 20241 20322 20330
mp 20297 20298 20331
intro 20332
mp 20245 2119 20333
* 0 20241
+ 20335 51
= 51 20336
spec 20249 0 2119
= 1 20336
= 20336 1
+ 0 51
spec 3 51 2119
= 20336 17915
= 20335 1
* 0 20300
spec 49 20300 2119
= 20335 48
refl 20335
law 20348
subst 20347 20241 20300 20321 20349
subst 20344 20345 0 20346 20350
refl 20336
law 20352
subst 20343 20335 0 20351 20353
subst 20340 20341 51 20342 20354
subst 20339 20336 51 20355 20353
mp 20337 20338 20356
intro 20357
mp 20251 20334 20358
intro 20359
mp 20254 2119 20360
mp 20288 2119 13469
mp 20254 20362 20360
intro 20363
mp 20291 20361 20364
intro 20365
mp 20294 20295 20366
intro 20367
mp 20239 20240 20368
intro 20369
mp 455 20205 20370
intro 20371
intro 2282
mp 232 2119 20373
spec 10938 1 10939
spec 16950 5 20375
mp 186 20376 2119
mp 204 20377 2119
mp 4537 13455 20378
intro 20379
dne 20380
intro 20381
mp 430 20374 20382
intro 20383
intro 20384
gen 20385
gen 20386
mp 436 20372 20387
intro 20388
imp 117 89
= 221 220
* 112 193
= 220 20392
imp 20393 3367
imp 1770 20394
= 20392 221
= 112 5
imp 20396 20397
imp 14910 20398
all 20399
spec 226 5 2119
spec 20400 17 20401
spec 20395 1 20402
imp 19811 587
spec 206 17 2119
spec 20404 5 20405
mp 20390 20406 2119
mp 598 20403 20407
* 112 6
= 1 20409
refl 220
law 20411
subst 20410 220 221 2119 20412
mp 20391 20408 20413
subst 4088 5 17 20414 4350
mp 37 2119 20415
intro 20416
= 20392 220
imp 20418 3365
imp 132 20419
* 127 193
= 20421 221
= 127 5
imp 20422 20423
imp 13212 20424
all 20425
spec 226 17 2119
spec 20426 5 20427
spec 20420 1 20428
mp 117 20429 2119
mp 222 20430 2119
mp 37 2119 20431
intro 20432
mp 20390 20417 20433
intro 20434
dne 20435
intro 20436
gen 20437
gen 20438
gen 20439
mp 230 20389 20440
intro 20441
= 19112 0
= 127 128
= 1 4661
refl 4580
law 20446
subst 20445 4580 112 16348 20447
subst 20444 0 1 2318 20448
subst 4994 113 17 2119 20449
intro 20450
= 19682 0
= 8984 0
imp 20453 191
spec 218 64 2119
spec 20454 1 20455
+ 5003 5
= 20457 1
= 1 19820
mulS 1 5
law 20460
refl 19112
law 20462
subst 20459 19112 19682 20461 20463
subst 20458 19112 0 2119 20464
mp 20452 20456 20465
mp 191 20451 20466
intro 20467
+ 20409 19112
+ 20409 0
= 20469 20470
+ 1 19820
= 20472 17920
= 19820 0
imp 20473 20474
+ 1 19825
= 20476 13
= 19825 5
imp 20477 20478
all 20479
spec 46 19112 2119
spec 20480 0 20481
spec 20475 20409 20482
* 127 168
+ 20484 19820
= 20485 1
* 113 6
* 7719 168
= 20488 1
* 17 6
* 112 168
= 20491 1
+ 20484 0
= 1 20493
add0 20409
law 20495
refl 20470
law 20497
subst 20494 20470 20409 20496 20498
= 1 20484
refl 20409
law 20501
subst 20500 20409 20490 2119 20502
subst 20492 20409 20470 20499 20503
* 1 168
= 20488 20505
refl 20487
law 20507
subst 20506 113 17 2119 20508
subst 20489 20490 20470 20504 20509
+ 8218 112
+ 64 20511
+ 1 20512
= 1 20488
* 13222 7282
+ 5 127
* 20516 17871
= 20517 1
+ 1 64
+ 20519 20511
+ 18146 1
+ 5 8984
= 20521 20522
spec 22 64 15373
spec 20523 20511 20524
* 1 7282
* 112 7282
+ 20526 20527
* 5 17871
* 127 17871
+ 20529 20530
= 20531 1
+ 20519 20527
+ 18146 20530
= 20534 20521
= 20530 1
+ 112 8218
spec 15799 8218 15800
+ 16197 148
* 127 51
+ 20540 146
= 20541 1
+ 112 148
+ 127 146
= 20544 128
refl 20543
law 20546
subst 20545 148 8218 16718 20547
= 20541 18456
spec 53 112 2119
refl 20539
law 20551
subst 20549 16197 112 20550 20552
subst 20542 20543 20537 20548 20553
* 127 456
+ 20540 8731
= 20555 20556
spec 18224 51 18225
spec 20557 5 20558
subst 20536 20539 20537 20554 20559
subst 20536 20537 20511 20538 20560
refl 20533
law 20562
subst 20535 20527 20511 20561 20563
+ 1 20530
= 20531 20565
= 20529 1
+ 52 64
+ 4834 5003
+ 1 5003
= 20569 20570
refl 20568
law 20572
subst 20571 52 1 4837 20573
spec 15486 5 15487
subst 20567 20568 20519 20574 20575
refl 20528
law 20577
subst 20566 20526 20519 20576 20578
subst 20532 20533 20520 20564 20579
* 20516 1
+ 59 8731
= 20581 20582
spec 79 112 15497
spec 20583 7282 20584
subst 20518 20528 20520 20580 20585
subst 20518 20520 20513 20525 20586
* 13222 6
* 20516 168
= 20589 20581
refl 20588
law 20591
subst 20590 6 7282 17904 20592
spec 15799 1 15800
subst 20506 113 13222 20594 20508
subst 20489 20588 20515 20593 20595
subst 20489 20515 20513 20587 20596
subst 20514 20487 20513 20597 20508
+ 20511 20519
+ 8264 127
+ 20600 18146
= 20601 1
+ 64 112
+ 1 20603
+ 8218 20604
+ 5003 127
+ 5 20606
+ 8264 20607
= 20608 1
+ 8218 20603
+ 1 20610
+ 8264 20606
+ 5 20612
= 20613 8
+ 8264 8984
+ 5003 17330
= 20615 20616
spec 18348 64 18349
spec 20617 112 20618
refl 20611
law 20620
subst 20614 20610 20512 20619 20621
spec 18348 1 18349
spec 17332 20603 20623
subst 20609 20611 20513 20622 20624
+ 112 20519
+ 8218 20626
+ 127 18146
+ 8264 20628
= 20629 17330
= 20628 1
+ 112 64
+ 1 20632
+ 127 5003
+ 5 20634
= 20635 8
spec 15799 64 15800
refl 20633
law 20638
subst 20636 20632 20603 20637 20639
spec 15820 64 15821
subst 20631 20633 20604 20640 20641
refl 20627
law 20643
subst 20630 20626 20604 20642 20644
+ 20600 1
+ 8264 128
= 20646 20647
+ 8220 5
+ 20649 1
= 20650 18344
all 20651
spec 23 8218 2119
spec 20652 112 20653
spec 20648 20519 20654
subst 20602 20627 20605 20645 20655
subst 20602 20605 20513 20625 20656
+ 20511 19112
+ 20600 19820
= 20659 20646
= 19820 1
= 19820 59
subst 20662 6 7282 17904 20463
subst 20661 20526 20519 20576 20663
refl 20658
law 20665
subst 20660 19112 20519 20664 20666
= 20485 20472
= 20484 1
= 20484 8731
subst 20670 6 7282 17904 20502
subst 20669 20527 20511 20561 20671
refl 20469
law 20673
subst 20668 20409 20511 20672 20674
subst 20486 20658 20599 20667 20675
subst 20486 20599 20513 20657 20676
subst 20486 20513 20487 20598 20677
subst 20486 20487 20470 20510 20678
mp 20471 20483 20679
mp 20443 20468 20680
mp 3365 2119 20681
intro 20682
gen 20683
mp 116 2119 20684
intro 20685
dne 20686
intro 20687
intro 20688
gen 20689
gen 20690
gen 20691
mp 227 20442 20692
intro 20693
+ 5 193
= 20695 0
= 193 0
imp 20696 20697
imp 217 20698
all 20699
= 17920 0
imp 20701 231
ind 217
mp 20702 20703 20373
= 9 0
nz 8
law 20706
s 18
= 20708 1
+ 17 6
= 1 20710
addS 5 1
law 20712
refl 20695
law 20714
subst 20711 20695 9 20713 20715
subst 20709 20695 0 2119 20716
mp 20705 20707 20717
intro 20718
dne 20719
intro 20720
intro 20721
gen 20722
mp 20700 20704 20723
gen 20724
mp 219 20694 20725
intro 20726
spec 12379 1 12380
mp 108 20728 2119
mp 187 20729 2119
mp 186 20376 20730
mp 204 20731 2119
mp 4537 13455 20732
intro 20733
dne 20734
intro 20735
intro 20736
gen 20737
gen 20738
mp 215 20727 20739
intro 20740
spec 1763 1 2119
= 3472 1
= 1 133
refl 135
law 20745
subst 20744 135 17 2119 20746
subst 3393 17 135 20747 3395
= 3472 128
+ 51 13222
+ 112 193
+ 127 6
= 1 20752
= 20752 1
+ 112 456
+ 127 7282
= 20756 1
+ 51 113
+ 51 7719
= 20759 456
refl 20758
law 20761
subst 20760 113 13222 20594 20762
+ 127 456
+ 51 128
= 20764 20765
spec 15811 51 15812
spec 20766 1 20767
subst 20757 20758 20750 20763 20768
= 20752 128
refl 20751
law 20771
subst 20770 193 456 17934 20772
subst 20754 20755 20750 20769 20773
subst 20753 20751 20750 20774 20772
+ 16152 1
+ 15559 5
= 20777 1
+ 15559 1
= 20779 20765
spec 7286 112 7287
spec 20780 1 20781
subst 20778 20758 20750 20763 20782
= 3472 13
refl 374
law 20785
subst 20784 373 16152 16358 20786
subst 20743 20776 20750 20783 20787
subst 20743 20750 20751 20775 20788
subst 20749 193 5 18666 20789
subst 20743 135 17 20748 20790
mp 1728 20742 20791
intro 20792
mp 1765 2119 20793
intro 20794
gen 20795
mp 196 2331 20796
intro 20797
dne 20798
mp 1731 2119 20799
intro 20800
= 112 113
= 1 4580
refl 4572
law 20804
subst 20803 4572 17 18294 20805
subst 20802 0 1 2318 20806
subst 3369 25 5 2119 20807
mp 37 2119 20808
intro 20809
dne 20810
mp 1731 2119 20811
intro 20812
mp 192 20801 20813
intro 20814
dne 20815
mp 1731 2119 20816
intro 20817
gen 20818
mp 107 2119 20819
intro 20820
dne 20821
intro 20822
intro 20823
gen 20824
gen 20825
mp 211 20741 20826
intro 20827
imp 1314 3260
all 20829
imp 206 20830
all 20831
imp 97 89
imp 20833 2246
all 20834
ind 206
mp 97 2119 2279
intro 20837
dne 20838
intro 20839
gen 20840
mp 20835 20836 20841
spec 175 1 2119
spec 174 17 20843
spec 20404 1 2119
= 336 6
imp 20846 89
all 20847
imp 20848 89
imp 853 20849
spec 175 17 2119
spec 20850 1 20851
mp 121 20852 2119
subst 3374 193 5 18666 20853
mp 1731 2119 20854
intro 20855
mp 512 20845 20856
mp 504 20844 20857
subst 19807 193 5 18666 20858
mp 2134 2119 20859
intro 20860
gen 20861
mp 196 2331 20862
intro 20863
dne 20864
mp 3260 2119 20865
intro 20866
spec 97 6 2119
subst 3326 0 1 2318 20868
mp 3260 2119 20869
intro 20870
mp 192 20867 20871
intro 20872
dne 20873
intro 20874
gen 20875
intro 20876
gen 20877
mp 20832 20842 20878
mp 207 20828 20879
intro 20880
imp 20697 89
= 6 193
imp 20883 89
all 20884
imp 20885 89
imp 20882 20886
imp 198 20887
all 20888
imp 231 89
= 0 193
imp 20891 89
all 20892
imp 20893 89
imp 20890 20894
ind 198
mp 231 2119 2282
intro 20897
dne 20898
intro 20899
mp 20895 20896 20900
= 193 193
spec 20884 1 2119
refl 193
law 20904
mp 20902 20903 20905
intro 20906
intro 20907
intro 20908
gen 20909
mp 20889 20901 20910
mp 199 20881 20911
intro 20912
spec 110 1 2119
spec 109 5 20914
subst 4088 5 1 2119 4350
mp 2315 20915 20916
mp 204 20377 20917
mp 4537 13455 20918
intro 20919
intro 20920
gen 20921
gen 20922
mp 190 20913 20923
intro 20924
nz 1
law 20926
= 20695 4570
+ 1 6
= 20929 17920
= 6 0
imp 20930 20931
+ 1 168
= 20933 13
= 168 5
imp 20934 20935
all 20936
spec 46 193 2119
spec 20937 0 20938
spec 20932 5 20939
= 20710 1
= 1 4572
refl 4570
law 20943
subst 20942 4570 5 4829 20944
subst 17870 5 4570 20945 2119
+ 17 7282
= 20947 1
+ 17 456
= 20949 17880
spec 15654 51 15655
spec 20950 1 20951
subst 20948 7284 17867 17878 20952
= 20710 25
subst 20954 193 456 17934 20715
subst 20941 16812 17867 20953 20955
subst 20941 17867 7 17909 20956
subst 20941 7 4570 20946 20957
mp 20928 20940 20958
mp 20697 20927 20959
mp 89 2119 20960
intro 20961
gen 20962
mp 179 2119 20963
intro 20964
dne 20965
intro 20966
gen 20967
mp 182 20925 20968
intro 20969
spec 20089 1 2119
+ 373 5
= 20972 193
= 1 135
refl 25
law 20975
subst 20974 25 5 2119 20976
subst 4088 5 25 20977 4350
= 20972 1
+ 51 42
s 25
s 135
= 1 20982
= 20982 1
+ 42 51
+ 5 112
+ 20986 51
= 20987 1
+ 1 17871
spec 16813 17 16815
+ 1 17889
+ 5 16341
= 20992 8
refl 20991
law 20994
subst 20993 17889 17871 18289 20995
+ 20986 1
= 20997 15652
spec 22 17 15373
spec 20998 51 20999
subst 20988 20991 20989 20996 21000
subst 20988 20989 20980 20990 21001
s 42
= 1 20987
+ 42 0
s 21005
+ 20986 0
s 21007
= 21008 193
add0 42
law 21010
refl 21006
law 21012
subst 21009 21005 42 21011 21013
addS 42 0
law 21015
subst 20988 21006 21003 21014 21016
refl 20985
law 21018
subst 21004 20985 21003 21017 21019
= 20982 193
spec 13223 1 13224
refl 20981
law 21023
subst 21021 25 42 21022 21024
subst 20984 21003 20985 21020 21025
subst 20984 20985 20980 21002 21026
subst 20983 20981 20980 21027 21024
+ 16152 5
= 21029 1
+ 51 135
= 21031 456
refl 17880
law 21033
subst 21032 25 42 21022 21034
= 20776 20758
spec 7286 17 7287
spec 21036 1 21037
subst 21030 17880 20980 21035 21038
= 20972 13
refl 169
law 21041
subst 21040 168 17871 18304 21042
subst 20979 17879 20980 21039 21043
subst 20979 20980 20981 21028 21044
subst 20973 25 5 20978 21045
mp 170 20971 21046
intro 21047
mp 20091 2119 21048
intro 21049
gen 21050
mp 107 2119 21051
intro 21052
dne 21053
intro 21054
gen 21055
gen 21056
mp 176 20970 21057
intro 21058
spec 130 1 2119
+ 113 5
= 21061 18
= 7720 113
= 7719 112
imp 21063 21064
= 12918 8
= 12917 5
imp 21066 21067
all 21068
spec 40 113 2119
spec 21069 17 21070
spec 21065 5 21071
+ 7719 17
= 21073 1
+ 1 20986
+ 133 5
= 1 21076
= 21076 1
+ 17 127
+ 21079 5
= 21080 1
+ 5 13222
spec 32 112 15670
+ 17 7719
= 21084 25
refl 15652
law 21086
subst 21085 113 13222 20594 21087
+ 21079 1
+ 17 128
= 21089 21090
spec 15332 112 15333
spec 21091 1 21092
subst 21081 15652 21082 21088 21093
subst 21081 21082 21075 21083 21094
= 21076 13
spec 15799 5 15800
refl 159
law 21098
subst 21096 135 20986 21097 21099
subst 21078 20997 21075 21095 21100
subst 21077 159 21075 21101 21099
+ 13222 5
+ 20516 17
= 21104 1
+ 1 135
+ 5 133
= 21107 8
refl 21106
law 21109
subst 21108 135 20986 21097 21110
+ 20516 1
= 21112 15819
spec 22 112 15373
spec 21113 5 21114
subst 21105 21106 21075 21111 21115
= 21073 42
refl 21061
law 21118
subst 21117 113 13222 20594 21119
subst 21074 21103 21075 21116 21120
subst 21074 21075 159 21102 21121
subst 21074 159 18 2119 21122
mp 21062 21072 21123
mp 114 21060 21124
intro 21125
mp 132 2119 21126
intro 21127
gen 21128
mp 162 2119 21129
intro 21130
dne 21131
intro 21132
gen 21133
gen 21134
gen 21135
mp 167 21059 21136
intro 21137
+ 8720 1
= 21139 146
imp 21140 89
all 21141
imp 21142 89
+ 8722 1
= 21144 8720
imp 21145 89
all 21146
imp 21147 89
+ 8218 8731
+ 8720 21149
= 21150 146
spec 21146 21149 2119
+ 8264 64
+ 8722 21153
= 21154 5037
= 1 15230
refl 698
law 21157
subst 21156 698 127 2119 21158
subst 10256 127 698 21159 10395
* 15230 5
+ 8264 21161
+ 8722 21162
* 15230 1
= 21163 21164
= 1 7719
refl 113
law 21167
subst 21166 113 17 2119 21168
subst 3393 17 113 21169 3395
= 21163 1
+ 8218 8220
+ 8760 21172
+ 64 21173
* 698 113
* 15230 7719
= 1 21176
= 21176 1
+ 5 234
* 21179 13222
+ 17 375
* 21181 20516
= 21182 1
+ 64 8218
+ 8760 8220
+ 21184 21185
+ 5003 8264
+ 6086 8237
+ 21187 21188
= 21189 1
+ 8218 21185
+ 64 21191
+ 8264 21188
+ 5003 21193
= 21194 8984
+ 8264 15304
+ 6086 17330
= 21196 21197
spec 18348 8760 18349
spec 21198 8220 21199
refl 21192
law 21201
subst 21195 21191 21173 21200 21202
+ 21187 1
= 21204 20616
spec 9897 8218 9898
spec 21205 21185 21206
subst 21190 21192 21174 21203 21207
* 5 13222
* 234 13222
+ 21209 21210
* 17 20516
* 375 20516
+ 21212 21213
= 21214 1
+ 21184 21210
+ 21187 21213
= 21217 21204
= 21213 1
+ 8768 8720
+ 6094 8722
= 21221 1
+ 8760 8720
+ 6086 8722
= 21224 15304
refl 21223
law 21226
subst 21225 8720 8220 8725 21227
+ 1 8722
= 21221 21229
refl 21220
law 21231
subst 21230 8768 8760 8773 21232
subst 21222 21223 21185 21228 21233
* 375 8
+ 6094 4986
= 21235 21236
spec 8848 1 8849
spec 21237 112 21238
subst 21219 21220 21185 21234 21239
refl 21216
law 21241
subst 21218 21210 21185 21240 21242
+ 1 21213
= 21214 21244
= 21212 1
+ 59 8218
+ 69 8264
= 21248 18168
refl 21247
law 21250
subst 21249 59 64 8998 21251
spec 72 112 9418
subst 21246 21247 21184 21252 21253
refl 21211
law 21255
subst 21245 21209 21184 21254 21256
subst 21215 21216 21186 21243 21257
* 21181 1
+ 70 4986
= 21259 21260
spec 9032 234 9033
spec 21261 13222 21262
subst 21183 21211 21186 21258 21263
subst 21183 21186 21174 21208 21264
* 21179 113
* 21181 7719
= 21267 21259
refl 21266
law 21269
subst 21268 113 13222 20594 21270
* 1 7719
= 21176 21272
spec 7387 5 7388
refl 21175
law 21275
subst 21273 698 21179 21274 21276
subst 21178 21266 21180 21271 21277
subst 21178 21180 21174 21265 21278
subst 21177 21175 21174 21279 21276
+ 8760 8218
+ 64 21281
+ 8220 21282
+ 6086 8264
+ 5003 21284
+ 8237 21285
= 21286 1
+ 8220 21281
+ 64 21288
+ 8237 21284
+ 5003 21290
= 21291 8984
= 21290 1
+ 8220 8218
+ 8760 21294
+ 8237 8264
+ 6086 21296
= 21297 15304
+ 8237 1
+ 1 8237
= 21299 21300
spec 15 8220 2119
spec 21301 8218 21302
refl 21295
law 21304
subst 21298 21294 21172 21303 21305
+ 8237 15304
+ 6086 21299
= 21307 21308
+ 8258 8
+ 8258 1
+ 5 21311
= 21310 21312
all 21313
spec 34 8220 2119
spec 21314 8760 21315
spec 21309 8218 21316
subst 21293 21295 21173 21306 21317
refl 21289
law 21319
subst 21292 21288 21173 21318 21320
+ 8237 8984
+ 5003 21299
= 21322 21323
spec 21314 64 21315
spec 21324 21281 21325
subst 21287 21289 21174 21321 21326
* 698 1
+ 8218 21328
+ 8220 21329
+ 8237 21162
= 21331 21299
= 21162 1
+ 64 8760
+ 8218 21334
+ 5003 6086
+ 8264 21336
= 21337 1
+ 8218 8760
+ 64 21339
+ 8264 6086
+ 5003 21341
= 21342 8984
spec 18169 8760 18170
refl 21340
law 21345
subst 21343 21339 21281 21344 21346
spec 20617 8760 20618
subst 21338 21340 21282 21347 21348
= 21162 17330
= 21161 1
* 21179 1
* 21181 5
= 21353 1
+ 59 8768
+ 69 6094
= 21356 1
+ 64 8768
+ 5003 6094
= 21359 8984
refl 21358
law 21361
subst 21360 8768 8760 8773 21362
= 21356 9432
refl 21355
law 21365
subst 21364 59 64 8998 21366
subst 21357 21358 21334 21363 21367
spec 21261 1 21262
subst 21354 21355 21334 21368 21369
= 21161 64
refl 21328
law 21372
subst 21371 698 21179 21274 21373
subst 21351 21352 21334 21370 21374
refl 21329
law 21376
subst 21350 21328 21334 21375 21377
subst 21333 21335 21282 21349 21378
refl 21330
law 21380
subst 21332 21329 21282 21379 21381
+ 1 21162
= 21163 21383
+ 8720 21329
refl 21385
law 21386
subst 21384 8720 8220 8725 21387
subst 21171 21330 21283 21382 21388
subst 21171 21283 21174 21327 21389
subst 21171 21174 21175 21280 21390
subst 21165 113 17 21170 21391
subst 21155 698 127 21160 21392
mp 21151 21152 21393
intro 21394
mp 21148 2119 21395
intro 21396
gen 21397
mp 116 2119 21398
intro 21399
dne 21400
mp 21143 2119 21401
intro 21402
gen 21403
mp 131 2119 21404
intro 21405
dne 21406
intro 21407
intro 21408
gen 21409
gen 21410
gen 21411
gen 21412
mp 158 21138 21413
intro 21414
+ 1033 1
= 21416 133
imp 21417 89
all 21418
imp 21419 89
+ 2850 1
= 21421 1033
imp 21422 89
all 21423
imp 21424 89
+ 1033 8
= 21426 133
spec 21423 8 2119
+ 2850 18
= 21429 13222
+ 15230 1
= 21429 21431
= 21429 1
+ 112 234
+ 5 21434
+ 1 21435
+ 698 113
+ 15230 7719
= 1 21438
= 21438 1
+ 21179 13222
+ 21181 20516
= 21442 1
+ 1 21434
+ 5 21444
spec 32 21434 15670
+ 234 13222
+ 5 21447
+ 375 20516
+ 17 21449
= 21450 25
= 21449 1
+ 1 1033
+ 5 2850
= 21454 8
spec 7387 112 7388
refl 21453
law 21457
subst 21455 1033 21434 21456 21458
+ 375 8
+ 5 1104
= 21460 21461
spec 7248 1 7249
spec 21462 112 21463
subst 21452 21453 21444 21459 21464
refl 21448
law 21466
subst 21451 21447 21444 21465 21467
+ 21181 1
+ 17 1104
= 21469 21470
spec 15332 234 15333
spec 21471 13222 21472
subst 21443 21448 21445 21468 21473
subst 21443 21445 21436 21446 21474
+ 21179 113
+ 21181 7719
= 21477 21469
refl 21476
law 21479
subst 21478 113 13222 20594 21480
+ 1 7719
= 21438 21482
refl 21437
law 21484
subst 21483 698 21179 21274 21485
subst 21440 21476 21441 21481 21486
subst 21440 21441 21436 21475 21487
subst 21439 21437 21436 21488 21485
+ 21434 13
+ 127 375
+ 21491 15382
= 21492 1
+ 1 21179
+ 112 21494
+ 5 21181
+ 127 21496
= 21497 1
+ 112 21179
+ 1 21499
+ 127 21181
+ 5 21501
= 21502 8
+ 127 25
= 21504 21090
spec 15811 5 15812
spec 21505 234 21506
refl 21500
law 21508
subst 21503 21499 21435 21507 21509
spec 15820 21179 15821
subst 21498 21500 21436 21510 21511
+ 234 13
+ 112 21513
+ 375 15382
+ 127 21515
= 21516 128
= 21515 1
+ 1 698
+ 5 15230
= 21520 8
refl 21519
law 21522
subst 21521 698 21179 21274 21523
spec 21462 5 21463
subst 21518 21519 21494 21524 21525
refl 21514
law 21527
subst 21517 21513 21494 21526 21528
+ 21491 1
+ 127 1104
= 21530 21531
+ 698 1
= 21533 15808
all 21534
spec 23 112 2119
spec 21535 234 21536
spec 21532 13 21537
subst 21493 21514 21495 21529 21538
subst 21493 21495 21436 21512 21539
+ 21434 8
+ 21491 18
= 21542 21530
refl 21541
law 21544
subst 21543 8 13 15612 21545
+ 1 18
= 21429 21547
refl 21426
law 21549
subst 21548 1033 21434 21456 21550
subst 21433 21541 21490 21546 21551
subst 21433 21490 21436 21540 21552
subst 21433 21436 21437 21489 21553
subst 21432 113 17 21170 21554
subst 21430 698 127 21160 21555
mp 21427 21428 21556
intro 21557
mp 21425 2119 21558
intro 21559
gen 21560
mp 116 2119 21561
intro 21562
dne 21563
mp 21420 2119 21564
intro 21565
gen 21566
mp 131 2119 21567
intro 21568
dne 21569
intro 21570
intro 21571
gen 21572
gen 21573
gen 21574
gen 21575
mp 145 21415 21576
intro 21577
= 7721 17
spec 20004 8 2119
+ 234 18
= 21581 1
= 21581 13
= 1 12917
subst 21584 7719 112 2119 13046
subst 2733 112 7719 21585 2735
+ 1 20516
+ 12917 5
= 1 21588
= 21588 1
+ 13219 5
= 21591 1
+ 5 10371
spec 32 127 15670
+ 17 698
= 21595 25
spec 9877 1 9878
refl 15819
law 21598
subst 21596 128 10371 21597 21599
+ 13219 1
+ 17 2571
= 21601 21602
spec 15332 127 15333
spec 21603 1 21604
subst 21592 15819 21593 21600 21605
subst 21592 21593 21587 21594 21606
= 21588 13
spec 9877 5 9878
refl 7720
law 21610
subst 21608 7719 20516 21609 21611
subst 21590 21112 21587 21607 21612
subst 21589 7720 21587 21613 21611
+ 127 13
+ 234 15382
= 21616 1
+ 5 12917
= 21618 8
refl 21482
law 21620
subst 21619 7719 20516 21609 21621
all 21462
spec 34 127 2119
spec 21623 1 21624
spec 15810 5 21625
subst 21617 21482 21587 21622 21626
= 21581 2571
refl 7721
law 21629
subst 21628 8 13 15612 21630
subst 21582 21615 21587 21627 21631
subst 21582 21587 7720 21614 21632
subst 21583 7719 112 21586 21633
subst 21582 113 17 21170 21634
mp 21579 21580 21635
intro 21636
mp 20006 2119 21637
intro 21638
gen 21639
mp 116 2119 21640
intro 21641
dne 21642
mp 14910 2119 21643
intro 21644
gen 21645
mp 116 2119 21646
intro 21647
dne 21648
intro 21649
intro 21650
gen 21651
gen 21652
gen 21653
mp 126 21578 21654
intro 21655
= 4570 1
spec 106 0 2119
= 4572 1
subst 21659 5 1 2119 4829
mp 21657 21658 21660
intro 21661
intro 21662
gen 21663
gen 21664
mp 111 21656 21665
intro 21666
= 17915 193
spec 100 51 2119
= 1 6
subst 21670 193 456 17934 20905
subst 17919 456 193 21671 17917
mp 21668 21669 21672
intro 21673
gen 21674
mp 103 21667 21675
intro 21676
spec 95 1 2119
spec 3 1 2119
mp 3 21678 21679
intro 21680
gen 21681
mp 98 21677 21682
intro 21683
= 17920 1
spec 90 0 2119
mp 21685 21686 17924
intro 21687
gen 21688
mp 93 21684 21689
intro 21690
* 69 193
* 17 221
= 21692 21693
imp 84 21694
all 21695
* 1 0
* 5 21697
= 404 21698
ind 84
* 69 0
= 21701 1
* 5 0
* 17 0
= 21704 70
= 1 21703
mul0 1
law 21707
refl 21697
law 21709
subst 21706 21697 0 21708 21710
refl 21703
law 21712
subst 21705 0 21697 21711 21713
= 1 21704
mul0 5
law 21716
subst 21715 21703 0 21717 21713
subst 2273 21703 21698 21714 21718
mul0 59
law 21720
subst 21702 0 21698 21719 21721
mp 21699 21700 21722
* 572 6
= 21724 1
+ 82 69
* 572 5
+ 21727 572
= 21728 1
+ 83 69
+ 18589 572
= 21731 1
+ 59 5
* 17 21733
+ 69 17
* 112 21735
= 21736 478
= 1 20490
mulS 5 1
law 21739
refl 221
law 21741
subst 21738 221 21733 21740 21742
refl 21734
law 21744
subst 21737 21733 221 21743 21745
= 1 21736
+ 69 1
* 112 21748
+ 18589 478
= 21749 21750
spec 16211 59 16212
spec 21751 5 21752
subst 21747 21734 21730 21753 21745
subst 21732 21734 21693 21746 21754
= 21728 17676
refl 21726
law 21757
subst 21756 82 83 2119 21758
subst 21729 21730 21693 21755 21759
mulS 69 1
law 21761
subst 21725 21726 21693 21760 21762
intro 21763
gen 21764
mp 21696 21723 21765
gen 21766
gen 21767
mp 87 21691 21768
intro 21769
* 6333 5
= 21771 1
* 1 18
* 5 6333
= 21774 1
+ 8995 64
+ 8218 5003
= 21777 1
+ 70 64
+ 148 5003
+ 148 1
= 21780 21781
spec 66 1 2119
spec 65 5 21783
refl 21779
law 21785
subst 21782 64 59 21784 21786
= 21777 20570
spec 65 17 21783
refl 21776
law 21790
subst 21788 8995 70 21789 21791
subst 21778 21779 77 21787 21792
* 5 113
+ 8218 59
= 21794 21795
spec 73 17 15472
spec 21796 5 21797
subst 21775 21776 77 21793 21798
* 6333 1
* 1 6333
= 21800 21801
spec 66 18 2119
spec 21802 1 21803
subst 21772 21773 77 21799 21804
gen 21805
gen 21806
gen 21807
mp 81 21770 21808
intro 21809
* 17 20695
+ 69 220
= 21811 21812
imp 72 21813
all 21814
* 5 17920
+ 59 21703
= 21816 21817
ind 72
* 17 4570
= 21820 1
= 69 1
+ 59 0
+ 69 0
= 21824 21748
refl 21823
law 21826
subst 21825 0 21703 21718 21827
= 1 21824
add0 59
law 21830
subst 21829 21823 59 21831 21827
subst 21822 21823 21817 21828 21832
= 21820 70
refl 21816
law 21835
subst 21834 17920 1 17924 21836
subst 21821 59 21817 21833 21837
mp 21818 21819 21838
* 112 20710
= 21840 1
* 17 9
* 112 20708
= 21843 1
+ 68 17
* 112 18
+ 21846 112
= 21847 1
+ 71 17
+ 572 148
+ 21850 112
= 21851 1
+ 70 17
+ 69 21853
+ 148 112
+ 572 21855
+ 572 1
= 21856 21857
mulS 17 1
law 21859
subst 20410 220 21853 21860 20412
refl 21854
law 21862
subst 21858 21853 220 21861 21863
+ 21850 1
+ 572 21781
= 21865 21866
+ 10071 5
+ 21868 1
+ 10071 8
= 21869 21870
all 21871
spec 23 69 2119
spec 21872 70 21873
spec 21867 17 21874
subst 21852 21854 21812 21864 21875
= 21847 13222
refl 21845
law 21878
subst 21877 68 71 2119 21879
subst 21848 21849 21812 21876 21880
mulS 17 8
law 21882
subst 21844 21845 21812 21881 21883
= 21840 478
refl 21811
law 21886
subst 21885 20695 9 20713 21887
subst 21841 21842 21812 21884 21888
intro 21889
gen 21890
mp 21815 21839 21891
gen 21892
gen 21893
mp 75 21810 21894
intro 21895
= 221 19448
imp 65 21897
all 21898
= 21697 48
ind 65
= 21703 1
* 0 5
= 1 21903
spec 49 1 2119
refl 48
law 21906
subst 21904 48 0 21905 21907
subst 21902 0 48 21908 21708
mp 21900 21901 21909
= 20490 1
= 21735 1
+ 64 5
= 1 12395
spec 62 1 2119
spec 61 5 21915
refl 19448
law 21917
subst 21914 19448 21913 21916 21918
= 21735 42
refl 21733
law 21921
subst 21920 59 64 2119 21922
subst 21912 21913 19448 21919 21923
subst 21911 21733 19448 21924 21740
intro 21925
gen 21926
mp 21899 21910 21927
gen 21928
mp 67 21896 21929
intro 21930
* 6 193
+ 221 193
= 21932 21933
imp 61 21934
all 21935
+ 21697 0
= 19571 21937
ind 61
= 19575 1
+ 21703 0
= 1 21941
add0 21697
law 21943
refl 21937
law 21945
subst 21942 21937 21697 21944 21946
subst 2273 21697 21937 21947 21711
subst 21940 0 21937 21948 19579
mp 21938 21939 21949
* 168 6
= 21951 1
+ 273 168
= 21953 1
+ 60 6
+ 69 5
+ 21956 168
= 21957 1
+ 60 5
s 21959
+ 21956 17
s 21961
= 21962 1
+ 21733 1
s 21964
+ 21735 5
s 21966
= 21967 1
+ 21733 193
+ 21735 6
= 21970 20929
refl 21969
law 21972
subst 21971 21733 221 21743 21973
= 1 21970
addS 21733 1
law 21976
subst 21975 21969 21965 21977 21973
subst 21968 21969 21933 21974 21978
= 21962 193
+ 21956 1
+ 21748 5
= 21981 21982
+ 668 1
+ 21857 5
= 21984 21985
all 21986
spec 29 59 2119
spec 21987 1 21988
spec 21983 5 21989
refl 21960
law 21991
subst 21980 21959 21964 21990 21992
subst 21963 21965 21933 21979 21993
addS 60 5
law 21995
subst 21958 21960 21933 21994 21996
= 21953 20933
subst 21998 58 60 2119 19695
subst 21954 21955 21933 21997 21999
mulS 6 1
law 22001
subst 21952 19693 21933 22000 22002
intro 22003
gen 22004
mp 21936 21950 22005
gen 22006
mp 63 21931 22007
intro 22008
* 51 193
= 22010 193
imp 56 22011
all 22012
* 51 0
= 22014 0
ind 56
mul0 51
law 22017
mp 22015 22016 22018
* 51 6
= 22020 1
+ 55 51
+ 238 51
= 22023 1
+ 55 0
s 22025
+ 238 0
s 22027
= 22028 1
s 55
= 239 193
refl 22030
law 22032
subst 22031 55 1 2119 22033
= 22028 193
add0 55
law 22036
refl 22026
law 22038
subst 22035 22025 55 22037 22039
subst 22029 22030 193 22034 22040
addS 55 0
law 22042
subst 22024 22026 193 22041 22043
mulS 51 1
law 22045
subst 22021 22022 193 22044 22046
intro 22047
gen 22048
mp 22013 22019 22049
mp 57 22009 22050
intro 22051
= 4834 1
+ 21697 1
+ 21703 5
= 22055 1
= 22055 13
refl 22054
law 22058
subst 22057 21697 0 21708 22059
subst 22056 2 1 21679 22060
mulS 1 0
law 22062
subst 22053 22054 1 22061 22063
gen 22064
mp 54 22052 22065
intro 22066
* 0 193
= 22068 0
imp 49 22069
all 22070
* 0 0
= 22072 0
ind 49
mul0 0
law 22075
mp 22073 22074 22076
* 0 6
= 22078 1
+ 48 0
+ 21903 0
= 22081 1
add0 48
law 22083
subst 22082 48 0 2119 22084
mulS 0 1
law 22086
subst 22079 22080 0 22085 22087
intro 22088
gen 22089
mp 22071 22077 22090
mp 50 22067 22091
intro 22092
= 113 25
imp 22094 3365
= 128 8
imp 22096 20423
all 22097
spec 40 17 2119
spec 22098 5 22099
spec 22095 1 22100
= 135 1
= 20986 1
spec 14 5 17916
subst 22103 13 8 22104 2119
subst 22102 42 8 22105 21022
mp 36 22101 22106
intro 22107
gen 22108
gen 22109
gen 22110
mp 47 22093 22111
intro 22112
+ 17 193
= 22114 20695
imp 22115 37
imp 38 22116
all 22117
= 4570 17920
imp 22119 104
ind 38
subst 21659 17920 1 17924 2119
subst 4198 4570 1 22122 20945
intro 22123
mp 22120 22121 22124
= 20981 9
inj 25 8
law 22127
+ 112 6
= 22129 1
subst 22130 20695 9 20713 2119
= 1 22129
addS 17 1
law 22133
refl 22114
law 22135
subst 22132 22114 20981 22134 22136
subst 20984 22114 9 22131 22137
mp 22126 22128 22138
mp 36 2119 22139
intro 22140
intro 22141
gen 22142
mp 22118 22125 22143
gen 22144
gen 22145
mp 41 22113 22146
intro 22147
+ 112 18
= 22149 1
+ 6333 5
= 22151 1
+ 15382 1
+ 17 112
+ 22154 1
= 22155 16071
spec 15332 17 15333
spec 22156 1 22157
= 22151 13
spec 13223 5 13224
refl 19
law 22161
subst 22159 18 15382 22160 22162
subst 22152 22153 31 22158 22163
= 1 22151
+ 6333 1
= 22166 16070
spec 7723 5 7724
spec 22167 1 22168
subst 22165 19 20 22169 22162
subst 22150 19 31 22164 22170
gen 22171
gen 22172
gen 22173
mp 35 22148 22174
intro 22175
+ 17 13
+ 135 17
= 1 22178
spec 7723 1 7724
spec 15331 5 22180
refl 26
law 22182
subst 22179 26 22177 22181 22183
= 22149 113
refl 20
law 22186
subst 22185 8 13 15612 22187
subst 22150 22177 26 22184 22188
subst 22152 20 26 22189 22169
gen 22190
gen 22191
gen 22192
mp 30 22176 22193
intro 22194
+ 18 193
+ 17 20695
= 22196 22197
imp 21 22198
all 22199
+ 8 0
+ 5 17920
= 22201 22202
ind 21
+ 18 0
= 22205 1
= 18 25
= 1 4570
refl 17920
law 22209
subst 22208 17920 1 17924 22210
subst 22207 1 17920 22211 4376
add0 8
law 22213
subst 22206 8 22202 22212 22214
mp 22203 22204 22215
+ 6333 6
= 22217 1
s 19
s 22151
= 22220 1
s 20
s 22149
= 22223 1
+ 17 9
+ 112 20708
= 22226 113
refl 22225
law 22228
subst 22227 9 20695 20716 22229
= 1 22226
addS 17 8
law 22232
subst 22231 22225 22222 22233 22229
subst 22224 22225 22197 22230 22234
= 22220 193
refl 22219
law 22237
subst 22236 19 20 2119 22238
subst 22221 22222 22197 22235 22239
addS 18 1
law 22241
subst 22218 22219 22197 22240 22242
intro 22243
gen 22244
mp 22200 22216 22245
gen 22246
gen 22247
mp 24 22195 22248
intro 22249
= 20695 17862
imp 14 22251
all 22252
= 17920 2
ind 14
= 1 11366
refl 2
law 22257
subst 22256 2 1 21679 22258
subst 21657 1 2 22259 17924
mp 22254 22255 22260
s 13
= 1 17865
spec 11 1 2119
spec 10 5 22264
subst 22263 17862 22262 22265 17936
= 20708 193
refl 9
law 22268
subst 22267 8 13 2119 22269
subst 20709 22262 17862 22266 22270
subst 20941 9 17862 22271 20713
intro 22272
gen 22273
mp 22253 22261 22274
gen 22275
mp 16 22250 22276
intro 22277
+ 6 193
s 20695
= 22279 22280
imp 10 22281
all 22282
+ 193 0
= 22284 17921
ind 10
+ 6 0
= 22287 1
subst 20883 1 17920 22211 20905
add0 193
law 22290
subst 22288 193 17921 22289 22291
mp 22285 22286 22292
+ 168 6
= 22294 1
s 7
s 17868
= 22297 1
s 9
s 20708
= 22300 193
refl 22299
law 22302
subst 22301 9 20695 20716 22303
= 22297 193
refl 22296
law 22306
subst 22305 7 9 2119 22307
subst 22298 22299 22280 22304 22308
addS 6 1
law 22310
subst 22295 22296 22280 22309 22311
intro 22312
gen 22313
mp 22283 22293 22314
gen 22315
mp 12 22278 22316
intro 22317
+ 0 193
= 22319 193
imp 3 22320
all 22321
+ 0 0
= 22323 0
ind 3
mp 22324 22325 4472
+ 0 6
= 22327 1
s 2
s 11366
= 22330 193
refl 22329
law 22332
subst 22331 2 1 2119 22333
addS 0 1
law 22335
subst 22328 22329 193 22334 22336
intro 22337
gen 22338
mp 22322 22326 22339
mp 4 22318 22340"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))))) :=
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
