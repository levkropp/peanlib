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
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
v n1
= 13 0
imp 12 14
+ 3 6
= 16 4
imp 17 9
all 18
imp 19 9
v n6
+ 21 3
* 2 21
= 22 23
+ 2 6
* 1 13
s 26
= 25 27
imp 28 9
all 29
imp 30 9
v n2
* 6 27
+ 33 1
= 32 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 31 39
imp 40 9
s 32
+ 42 6
v n11
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 6
* 42 3
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 13
s 68
+ 69 6
s 42
* 71 3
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
v n5
s 91
+ 92 6
v n9
* 2 94
s 95
* 96 13
s 97
= 93 98
imp 99 9
all 100
imp 101 9
* 6 98
+ 103 91
= 32 104
imp 105 9
all 106
imp 107 9
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 90 112
imp 113 9
imp 114 9
imp 41 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
= 43 44
imp 124 9
all 125
imp 126 9
imp 127 87
all 128
all 129
s 58
+ 131 6
s 94
* 133 13
s 134
= 132 135
imp 136 9
all 137
imp 138 9
* 6 135
+ 140 58
= 32 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 130 149
imp 150 9
imp 151 9
imp 41 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n8
= 43 161
imp 162 9
all 163
imp 164 9
imp 165 87
all 166
all 167
s 3
+ 169 6
s 21
* 171 13
s 172
= 170 173
imp 174 9
all 175
imp 176 9
* 6 173
+ 178 3
= 32 179
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 186 9
imp 168 187
imp 188 9
imp 189 9
imp 41 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 195 9
all 196
imp 197 9
* 13 6
* 199 91
= 200 32
imp 201 9
imp 198 202
imp 203 9
imp 204 9
imp 160 205
imp 206 9
imp 207 9
imp 123 208
imp 209 9
imp 210 9
imp 24 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 20 225
imp 226 9
imp 15 227
imp 228 9
= 6 0
imp 12 230
* 199 58
= 232 32
imp 233 9
imp 198 234
imp 235 9
imp 236 9
imp 160 237
imp 238 9
imp 239 9
imp 123 240
imp 241 9
imp 242 9
imp 24 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
all 255
imp 256 9
imp 20 257
imp 258 9
imp 231 259
imp 260 9
= 13 6
imp 261 262
imp 229 263
all 264
all 265
all 266"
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
* 242 112
s 1434
+ 1435 1
= 1436 112
imp 1437 89
all 1438
imp 1439 89
imp 1440 191
= 113 1434
imp 1442 89
all 1443
imp 1444 89
* 242 590
= 1312 1446
* 242 1179
= 169 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 297
all 1453
all 1454
* 242 798
s 1456
* 1457 5
s 1458
= 1046 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 446
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1475 89
imp 258 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 1406
imp 1485 89
imp 1486 89
imp 1447 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1445 1501
imp 1502 89
imp 1441 1503
imp 1504 89
imp 1440 1306
imp 1484 1381
imp 1507 89
imp 1508 89
imp 1447 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1445 1523
imp 1524 89
imp 1506 1525
imp 1526 89
* 242 127
s 1528
+ 1529 1
= 1530 127
imp 1531 89
all 1532
imp 1533 89
= 17 0
imp 1534 1535
= 128 1528
imp 1537 89
all 1538
imp 1539 89
+ 597 112
* 242 597
= 1541 1542
* 242 1084
= 169 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 297
all 1549
all 1550
* 242 1036
s 1552
* 1553 5
s 1554
= 1046 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 446
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
imp 1568 89
imp 1551 1569
imp 1570 89
imp 1571 89
imp 258 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 637 1323
imp 1581 89
all 1582
imp 1583 89
+ 1328 127
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1592 89
imp 1320 1593
imp 1594 89
imp 1595 89
imp 258 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
* 59 590
= 1605 17
imp 1606 89
imp 1146 1607
imp 1608 89
imp 1609 89
imp 1604 1610
imp 1611 89
imp 1612 89
imp 1580 1613
imp 1614 89
imp 1615 89
imp 1543 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1540 1630
imp 1631 89
imp 1536 1632
imp 1633 89
imp 1534 191
imp 1604 1272
imp 1636 89
imp 1637 89
imp 1580 1638
imp 1639 89
imp 1640 89
imp 1543 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1540 1655
imp 1656 89
imp 1635 1657
imp 1658 89
= 17 1
imp 1659 1660
imp 1634 1661
* 242 446
s 1663
+ 1664 1
= 1665 446
imp 1666 89
all 1667
imp 1668 89
imp 1669 1306
+ 446 1
= 1671 1663
imp 1672 89
all 1673
imp 1674 89
+ 765 112
* 242 765
= 1676 1677
* 242 1047
= 169 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 297
all 1684
all 1685
s 1448
* 1687 5
s 1688
= 1046 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 446
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 258 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 169 1047
imp 1715 89
all 1716
imp 1717 89
imp 1718 297
all 1719
all 1720
s 1179
* 1722 5
s 1723
= 637 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 127
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 258 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 1378
imp 1750 89
imp 1751 89
imp 1714 1752
imp 1753 89
imp 1754 89
imp 1678 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1675 1769
imp 1770 89
imp 1670 1771
imp 1772 89
imp 1669 191
imp 1749 1272
imp 1775 89
imp 1776 89
imp 1714 1777
imp 1778 89
imp 1779 89
imp 1678 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1675 1794
imp 1795 89
imp 1774 1796
imp 1797 89
imp 1798 104
imp 1773 1799
all 1800
s 1446
+ 1802 1
= 1803 112
imp 1804 89
all 1805
imp 1806 89
imp 1807 1306
= 113 1446
imp 1809 89
all 1810
imp 1811 89
= 1312 1456
* 242 1076
= 169 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 297
all 1819
all 1820
s 1544
* 1822 5
s 1823
= 1046 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 446
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1821 1838
imp 1839 89
imp 1840 89
imp 258 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 1381
imp 1850 89
imp 1851 89
imp 1813 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1812 1866
imp 1867 89
imp 1808 1868
imp 1869 89
imp 1807 191
imp 1849 1406
imp 1872 89
imp 1873 89
imp 1813 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1812 1888
imp 1889 89
imp 1871 1890
imp 1891 89
imp 1892 104
imp 1870 1893
all 1894
all 1895
* 242 17
hyp
spec 1432 1897 1898
spec 1896 17 1899
spec 1801 5 1900
spec 1662 1 1901
mp 1527 1902 1898
mp 1505 1903 1898
intro 1904
intro 1905
gen 1906
gen 1907
gen 1908
intro 1909
imp 1305 89
= 1046 5
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
= 8 446
imp 1917 89
all 1918
imp 1919 89
imp 1916 1920
spec 240 112 1898
spec 1921 17 1922
mp 1911 1923 1898
= 740 1224
imp 1925 89
all 1926
imp 1927 89
+ 1229 112
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 89
imp 1221 1937
imp 1938 89
imp 1939 89
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
spec 892 127 1898
= 112 17
= 127 112
imp 1146 89
all 1954
spec 892 17 1898
= 446 127
= 69 193
imp 1958 89
all 1959
= 59 0
imp 1961 89
spec 198 59 1898
= 0 59
= 0 1
imp 1965 89
imp 326 1966
spec 189 0 1898
spec 1967 59 1968
= 313 148
imp 1970 89
all 1971
imp 1972 89
imp 326 1973
imp 571 1974
spec 333 5 1898
spec 1975 1 1976
= 740 1323
imp 1978 89
all 1979
imp 1980 89
+ 1328 112
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 1989 89
imp 1320 1990
imp 1991 89
imp 1992 89
imp 258 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 326
spec 991 590 1898
spec 2002 5 2003
mp 1372 2004 1898
mp 322 1977 2005
= 169 798
imp 2007 89
all 2008
imp 2009 89
imp 2010 297
all 2011
all 2012
* 1022 5
s 2014
= 740 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 112
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2013 2029
imp 2030 89
imp 2031 89
imp 258 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 326
spec 991 112 1898
spec 2041 1 2042
mp 1146 2043 1898
mp 326 2006 2044
mp 330 1969 2045
= 1 69
refl 59
law 2048
subst 2047 59 0 1898 2049
mp 1964 2046 2050
intro 2051
mp 1962 1963 2052
= 590 446
* 590 193
* 446 193
= 2055 2056
* 597 193
= 2058 2055
= 597 590
imp 2059 2060
* 765 193
= 2062 221
= 765 5
imp 2063 2064
all 2065
spec 229 590 1898
spec 2066 446 2067
spec 2061 1 2068
* 597 1
* 590 1
= 2070 2071
* 597 430
= 2073 1
* 69 590
* 446 69
* 430 597
= 2077 1
= 127 1
* 69 446
* 430 590
= 2081 1
* 17 446
* 5 2083
* 590 430
= 1 2085
= 2085 1
* 5 17
* 446 2088
* 17 112
* 590 2090
= 2091 1
* 446 17
* 5 2093
* 590 112
* 17 2095
= 2096 70
* 1 590
= 2071 2098
spec 66 446 1898
spec 2099 17 2100
refl 2094
law 2102
subst 2097 2093 2083 2101 2103
* 5 446
* 2105 17
* 17 590
* 2107 1
* 17 2071
= 2108 2109
* 148 1
* 112 59
= 2111 2112
all 2113
spec 86 5 1898
spec 2114 446 2115
spec 2110 17 2116
* 446 5
* 2118 17
* 590 17
* 2120 112
* 1 112
= 2121 2122
spec 2099 5 2100
refl 2119
law 2125
subst 2123 2118 2105 2124 2126
= 1 2121
* 2120 1
* 590 70
= 2129 2130
* 597 5
* 2132 1
* 597 59
= 2133 2134
all 2135
spec 86 446 1898
spec 2136 5 2137
spec 2131 17 2138
subst 2128 2119 2089 2139 2126
subst 2092 2119 2106 2127 2140
subst 2092 2106 2094 2117 2141
subst 2092 2094 2084 2104 2142
= 2085 2071
= 335 2122
spec 66 17 1898
spec 2145 5 2146
refl 2076
law 2148
subst 2144 69 2088 2147 2149
subst 2087 2089 2084 2143 2150
subst 2086 2076 2084 2151 2149
* 2088 446
* 2090 1
* 17 335
= 2154 2155
spec 2114 17 2115
spec 2156 446 2157
= 2081 2098
refl 2080
law 2160
subst 2159 69 2088 2147 2161
subst 2082 2153 2084 2158 2162
subst 2082 2084 2076 2152 2163
= 1 2081
= 637 2015
imp 2166 89
all 2167
imp 2168 89
+ 2020 127
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 89
imp 2013 2178
imp 2179 89
imp 2180 89
imp 258 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
+ 848 1
= 2190 1724
imp 2191 89
all 2192
imp 2193 89
+ 1729 590
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 1721 2203
imp 2204 89
imp 2205 89
imp 258 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
+ 597 127
= 2215 765
+ 1187 1
= 2217 765
imp 2218 89
all 2219
imp 2220 89
= 446 0
imp 2221 2222
+ 765 1
= 2224 798
imp 2225 89
all 2226
imp 2227 89
+ 1179 112
= 2229 1084
v n17
= 169 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 297
all 2236
all 2237
s 1038
* 2239 5
s 2240
= 1046 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 446
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
imp 2254 89
imp 2238 2255
imp 2256 89
imp 2257 89
imp 258 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
v n16
= 169 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 297
all 2272
all 2273
s 1076
* 2275 5
s 2276
= 637 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 127
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2290 89
imp 2274 2291
imp 2292 89
imp 2293 89
imp 258 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
* 59 798
= 2303 17
imp 2304 89
imp 1146 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 2266 2311
imp 2312 89
imp 2313 89
imp 2230 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2228 2328
imp 2329 89
imp 2223 2330
imp 2331 89
+ 1321 1
= 2333 798
imp 2334 89
all 2335
imp 2336 89
= 590 0
imp 2337 2338
+ 798 1
= 2340 1036
imp 2341 89
all 2342
imp 2343 89
+ 1084 112
= 2345 1047
v n18
= 169 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 297
all 2352
all 2353
s 2267
* 2355 5
s 2356
= 1046 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 446
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2354 2371
imp 2372 89
imp 2373 89
imp 258 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
= 637 2241
imp 2383 89
all 2384
imp 2385 89
+ 2246 127
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 2394 89
imp 2238 2395
imp 2396 89
imp 2397 89
imp 258 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
* 59 1036
= 2407 17
imp 2408 89
imp 1146 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 89
imp 2382 2415
imp 2416 89
imp 2417 89
imp 2346 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2344 2432
imp 2433 89
imp 2339 2434
imp 2435 89
+ 765 446
= 2437 798
= 1023 1087
imp 2439 89
all 2440
imp 2441 89
+ 1092 597
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2442 2448
imp 2449 89
imp 2450 89
imp 1083 2451
imp 2452 89
imp 2453 89
imp 258 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
* 335 590
= 2463 127
imp 1948 2464
imp 2214 2465
imp 2462 2466
imp 2438 2467
imp 2436 2468
+ 1722 1
= 2470 1036
imp 2471 89
all 2472
imp 2473 89
= 597 0
imp 2474 2475
+ 1036 1
= 2477 1179
imp 2478 89
all 2479
imp 2480 89
+ 1047 112
= 2482 1076
v n19
= 169 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 297
all 2489
all 2490
s 2231
* 2492 5
s 2493
= 1046 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 446
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
imp 2507 89
imp 2491 2508
imp 2509 89
imp 2510 89
imp 258 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
= 637 2357
imp 2520 89
all 2521
imp 2522 89
+ 2362 127
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2354 2532
imp 2533 89
imp 2534 89
imp 258 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
* 59 1179
= 2544 17
imp 2545 89
imp 1146 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 2519 2552
imp 2553 89
imp 2554 89
imp 2483 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2481 2569
imp 2570 89
imp 2476 2571
imp 2572 89
+ 798 590
= 2574 1036
+ 1222 1
= 2576 1050
imp 2577 89
all 2578
imp 2579 89
+ 1055 765
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 1045 2589
imp 2590 89
imp 2591 89
imp 258 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
= 740 1189
imp 2601 89
all 2602
imp 2603 89
+ 1194 112
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
imp 1186 2613
imp 2614 89
imp 2615 89
imp 258 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
* 59 597
= 2625 446
imp 2624 2626
imp 1112 2627
imp 2600 2628
imp 2575 2629
imp 2573 2630
all 2631
+ 1085 1
= 2633 1179
imp 2634 89
all 2635
imp 2636 89
= 765 0
imp 2637 2638
+ 1179 1
= 2640 1084
imp 2641 89
all 2642
imp 2643 89
+ 1076 112
= 2645 1038
v n20
= 169 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 297
all 2652
all 2653
s 2347
* 2655 5
s 2656
= 1046 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 446
= 17 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 89
imp 2654 2671
imp 2672 89
imp 2673 89
imp 258 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
= 637 2494
imp 2683 89
all 2684
imp 2685 89
+ 2499 127
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2686 2692
imp 2693 89
imp 2694 89
imp 2491 2695
imp 2696 89
imp 2697 89
imp 258 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
* 59 1084
= 2707 17
imp 2708 89
imp 1146 2709
imp 2710 89
imp 2711 89
imp 2706 2712
imp 2713 89
imp 2714 89
imp 2682 2715
imp 2716 89
imp 2717 89
imp 2646 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2644 2732
imp 2733 89
imp 2639 2734
imp 2735 89
+ 1036 597
= 2737 1179
= 1046 2277
imp 2739 89
all 2740
imp 2741 89
+ 2282 446
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 89
imp 2274 2751
imp 2752 89
imp 2753 89
imp 258 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 637 1050
imp 2763 89
all 2764
imp 2765 89
+ 1055 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1045 2775
imp 2776 89
imp 2777 89
imp 258 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2001 1148
imp 2786 2787
imp 2762 2788
imp 2738 2789
imp 2736 2790
all 2791
all 2792
+ 1048 1
= 2794 1084
imp 2795 89
all 2796
imp 2797 89
= 798 0
imp 2798 2799
+ 1084 1
= 2801 1047
imp 2802 89
all 2803
imp 2804 89
+ 1038 112
= 2806 2267
v n21
= 169 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 297
all 2813
all 2814
s 2484
* 2816 5
s 2817
= 1046 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 446
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 2815 2832
imp 2833 89
imp 2834 89
imp 258 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
= 637 2657
imp 2844 89
all 2845
imp 2846 89
+ 2662 127
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2847 2853
imp 2854 89
imp 2855 89
imp 2654 2856
imp 2857 89
imp 2858 89
imp 258 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
* 59 1047
= 2868 17
imp 2869 89
imp 1146 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2843 2876
imp 2877 89
imp 2878 89
imp 2807 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2805 2893
imp 2894 89
imp 2800 2895
imp 2896 89
imp 1146 2304
imp 2302 2898
imp 2266 2899
imp 2230 2900
imp 2897 2901
all 2902
all 2903
all 2904
+ 2275 1
= 2906 1047
imp 2907 89
all 2908
imp 2909 89
imp 2910 1028
+ 1047 1
= 2912 1076
imp 2913 89
all 2914
imp 2915 89
+ 2267 112
= 2917 2231
v n22
= 169 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 297
all 2924
all 2925
s 2647
* 2927 5
s 2928
= 1046 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 446
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2926 2943
imp 2944 89
imp 2945 89
imp 258 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
= 637 2818
imp 2955 89
all 2956
imp 2957 89
+ 2823 127
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 2815 2967
imp 2968 89
imp 2969 89
imp 258 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 1152
imp 2979 89
imp 2980 89
imp 2954 2981
imp 2982 89
imp 2983 89
imp 2918 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2916 2998
imp 2999 89
imp 2911 3000
imp 3001 89
imp 2406 1252
imp 2382 3003
imp 2346 3004
imp 3002 3005
all 3006
all 3007
all 3008
all 3009
+ 2239 1
= 3011 590
imp 3012 89
all 3013
imp 3014 89
imp 3015 1028
= 1030 1038
imp 3017 89
all 3018
imp 3019 89
= 1035 2347
v n23
= 169 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 297
all 3027
all 3028
s 2808
* 3030 5
s 3031
= 1046 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 446
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3029 3046
imp 3047 89
imp 3048 89
imp 258 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 1155
imp 3058 89
imp 3059 89
imp 3021 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3020 3074
imp 3075 89
imp 3016 3076
imp 3077 89
= 1177 1076
imp 2519 1253
imp 3079 3080
imp 3078 3081
all 3082
all 3083
all 3084
all 3085
all 3086
spec 1262 765 1898
spec 3087 597 3088
spec 3010 446 3089
spec 2905 127 3090
spec 2793 112 3091
spec 2632 17 3092
spec 2469 5 3093
mp 2332 3094 1898
mp 2216 3095 1898
mp 2214 3096 1898
mp 1348 3097 1898
mp 2189 3098 1898
subst 2165 2080 112 3099 2161
subst 2079 2080 2076 2164 3100
imp 2221 2338
imp 2302 2412
imp 3103 89
imp 3104 89
imp 2266 3105
imp 3106 89
imp 3107 89
imp 2230 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 2228 3122
imp 3123 89
imp 3102 3124
imp 3125 89
imp 2337 2475
imp 2406 2549
imp 3128 89
imp 3129 89
imp 2382 3130
imp 3131 89
imp 3132 89
imp 2346 3133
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
imp 3144 89
all 3145
imp 3146 89
imp 2344 3147
imp 3148 89
imp 3127 3149
imp 3150 89
* 335 597
= 3152 127
imp 1948 3153
imp 2214 3154
imp 2462 3155
imp 2438 3156
imp 3151 3157
imp 2474 2638
imp 2543 2712
imp 3160 89
imp 3161 89
imp 2519 3162
imp 3163 89
imp 3164 89
imp 2483 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 2481 3179
imp 3180 89
imp 3159 3181
imp 3182 89
= 1147 446
imp 2624 3184
imp 1112 3185
imp 2600 3186
imp 2575 3187
imp 3183 3188
all 3189
imp 2637 2799
imp 2706 2873
imp 3192 89
imp 3193 89
imp 2682 3194
imp 3195 89
imp 3196 89
imp 2646 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 2644 3211
imp 3212 89
imp 3191 3213
imp 3214 89
imp 2001 2304
imp 2786 3216
imp 2762 3217
imp 2738 3218
imp 3215 3219
all 3220
all 3221
= 1036 0
imp 2798 3223
* 59 1076
= 3225 17
imp 3226 89
imp 1146 3227
imp 3228 89
imp 3229 89
imp 2867 3230
imp 3231 89
imp 3232 89
imp 2843 3233
imp 3234 89
imp 3235 89
imp 2807 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 2805 3250
imp 3251 89
imp 3224 3252
imp 3253 89
imp 1146 2408
imp 2302 3255
imp 2266 3256
imp 2230 3257
imp 3254 3258
all 3259
all 3260
all 3261
spec 3010 590 3089
spec 3262 127 3263
spec 3222 112 3264
spec 3190 17 3265
spec 3158 5 3266
mp 3126 3267 1898
mp 2216 3268 1898
mp 2214 3269 1898
mp 1348 3270 1898
mp 2189 3271 1898
subst 2078 112 2076 3101 3272
* 5 2107
= 1 2077
* 2088 590
spec 2156 590 2157
* 1 597
= 2077 3278
refl 2075
law 3280
subst 3279 69 2088 2147 3281
subst 2078 3276 3274 3277 3282
subst 3275 2075 3274 3283 3281
* 590 2088
* 597 2090
= 3286 1
* 5 2120
* 597 112
* 17 3289
= 3290 70
= 2070 3278
spec 66 590 1898
spec 3292 17 3293
refl 3288
law 3295
subst 3291 2120 2107 3294 3296
* 5 590
* 3298 17
* 17 597
* 3300 1
* 17 2070
= 3301 3302
spec 2114 590 2115
spec 3303 17 3304
* 590 5
* 3306 17
* 597 17
* 3308 112
= 3309 2122
spec 3292 5 3293
refl 3307
law 3312
subst 3310 3306 3298 3311 3313
= 1 3309
* 3308 1
* 597 70
= 3316 3317
* 765 5
* 3319 1
* 765 59
= 3320 3321
all 3322
spec 86 590 1898
spec 3323 5 3324
spec 3318 17 3325
subst 3315 3307 3285 3326 3313
subst 3287 3307 3299 3314 3327
subst 3287 3299 3288 3305 3328
subst 3287 3288 3274 3297 3329
= 2073 2070
* 590 69
refl 3332
law 3333
subst 3331 69 2088 2147 3334
subst 2074 3285 3274 3330 3335
subst 2074 3274 2075 3284 3336
subst 2074 2075 2076 3273 3337
subst 2072 69 193 1898 3338
mp 2057 2069 3339
mp 2054 1898 3340
intro 3341
gen 3342
mp 1960 2053 3343
intro 3344
dne 3345
mp 1957 1898 3346
intro 3347
gen 3348
mp 1955 1956 3349
intro 3350
dne 3351
mp 1953 1898 3352
intro 3353
gen 3354
mp 1950 1951 3355
intro 3356
dne 3357
mp 1952 1898 3358
intro 3359
gen 3360
mp 1950 1951 3361
intro 3362
dne 3363
mp 37 1898 3364
intro 3365
gen 3366
mp 1310 1924 3367
intro 3368
dne 3369
mp 104 1898 3370
intro 3371
= 1 5
= 1046 127
imp 3374 89
all 3375
imp 3376 89
imp 3377 191
= 128 446
imp 3379 89
all 3380
imp 3381 89
= 1541 765
= 1046 1724
imp 3384 89
all 3385
imp 3386 89
+ 1729 446
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 1721 3396
imp 3397 89
imp 3398 89
imp 258 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 1638
imp 3408 89
imp 3409 89
imp 3383 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3382 3424
imp 3425 89
imp 3378 3426
imp 3427 89
imp 3428 191
imp 3377 3429
= 2190 17
imp 3431 89
all 3432
imp 3433 89
imp 3434 191
= 25 590
imp 3436 89
all 3437
imp 3438 89
= 1177 798
= 1046 1087
imp 3441 89
all 3442
imp 3443 89
+ 1092 446
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 1083 3453
imp 3454 89
imp 3455 89
imp 258 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 1275
imp 3465 89
imp 3466 89
imp 3440 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3439 3481
imp 3482 89
imp 3435 3483
imp 3484 89
imp 3485 191
imp 3434 3486
all 3487
spec 1300 112 1898
spec 3488 17 3489
spec 3430 1 3490
mp 1305 3491 1898
mp 1427 3492 1898
refl 1
law 3494
subst 3373 1 0 3493 3495
spec 3430 5 3490
mp 1305 3497 1898
mp 1402 3498 1898
subst 1660 0 1 3496 3499
mp 104 1898 3500
intro 3501
mp 1911 3372 3502
intro 3503
dne 3504
intro 3505
intro 3506
gen 3507
gen 3508
gen 3509
gen 3510
mp 1433 1910 3511
intro 3512
mp 1268 1898 1898
intro 3514
intro 3515
mp 1295 1898 3516
intro 3517
dne 3518
mp 1267 3519 1898
intro 3520
intro 3521
gen 3522
gen 3523
gen 3524
mp 1301 3513 3525
intro 3526
mp 1173 1898 1898
intro 3528
intro 3529
mp 1175 1898 3530
intro 3531
dne 3532
spec 1032 112 1898
mp 1178 3534 1898
intro 3535
mp 1034 3533 3536
= 2080 112
= 2081 127
* 127 112
* 3540 597
= 3541 446
* 446 127
* 3543 765
= 3544 590
* 590 446
* 3546 798
= 3547 1
= 1 597
= 2217 1050
imp 3550 89
all 3551
imp 3552 89
+ 1055 798
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 89
imp 1045 3562
imp 3563 89
imp 3564 89
imp 258 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
= 2333 2277
imp 3574 89
all 3575
imp 3576 89
+ 2282 1036
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3577 3583
imp 3584 89
imp 3585 89
imp 2274 3586
imp 3587 89
imp 3588 89
imp 258 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 740 2277
imp 3598 89
all 3599
imp 3600 89
+ 2282 112
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3601 3607
imp 3608 89
imp 3609 89
imp 2274 3610
imp 3611 89
imp 3612 89
imp 258 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 597 1
imp 3621 3622
imp 3597 3623
= 740 2241
imp 3625 89
all 3626
imp 3627 89
+ 2246 112
= 17 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3628 3634
imp 3635 89
imp 3636 89
imp 2238 3637
imp 3638 89
imp 3639 89
imp 258 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 104
imp 2406 3649
all 3650
spec 1020 1036 1898
spec 3651 590 3652
spec 3624 17 3653
mp 3573 3654 1898
mp 1075 3655 1898
refl 590
law 3657
subst 3549 590 17 3656 3658
* 1 446
* 3660 798
= 3661 112
= 1 590
= 2576 1087
imp 3664 89
all 3665
imp 3666 89
+ 1092 765
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 1083 3676
imp 3677 89
imp 3678 89
imp 258 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
= 740 1050
imp 3688 89
all 3689
imp 3690 89
+ 1055 112
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 1045 3700
imp 3701 89
imp 3702 89
imp 258 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
= 590 1
imp 3711 3712
imp 3573 3713
imp 3621 104
imp 2302 3715
all 3716
spec 1020 798 1898
spec 3717 446 3718
spec 3714 5 3719
mp 3687 3720 1898
mp 1112 3721 1898
refl 446
law 3723
subst 3663 446 5 3722 3724
* 70 798
= 3726 112
= 1 446
= 1023 1323
imp 3729 89
all 3730
imp 3731 89
+ 1328 597
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3740 89
imp 1320 3741
imp 3742 89
imp 3743 89
imp 258 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
= 2576 1724
imp 3753 89
all 3754
imp 3755 89
+ 1729 765
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3764 89
imp 1721 3765
imp 3766 89
imp 3767 89
imp 258 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
= 740 1724
imp 3777 89
all 3778
imp 3779 89
+ 1729 112
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
imp 1721 3789
imp 3790 89
imp 3791 89
imp 258 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 446 1
imp 3800 3801
imp 3776 3802
= 740 1087
imp 3804 89
all 3805
imp 3806 89
+ 1092 112
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 1083 3816
imp 3817 89
imp 3818 89
imp 258 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 104
imp 1112 3828
all 3829
spec 1020 597 1898
spec 3830 127 3831
spec 3803 1 3832
mp 3752 3833 1898
imp 589 297
all 3835
all 3836
* 380 5
s 3838
= 637 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 127
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3837 3853
imp 3854 89
imp 3855 89
imp 258 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
+ 798 597
= 1035 3865
+ 1 127
+ 1 765
= 3867 3868
= 127 765
imp 3869 3870
+ 1 446
= 3872 13
= 446 5
imp 3873 3874
all 3875
spec 46 112 1898
spec 3876 597 3877
spec 3871 798 3878
+ 1036 127
= 3880 1
+ 1036 765
= 1 3882
refl 3865
law 3884
subst 3883 3865 1036 1898 3885
subst 3881 1036 3865 3886 1898
mp 3866 3879 3887
subst 3864 112 597 3888 1898
mp 2001 3834 3889
refl 127
law 3891
subst 3728 127 1 3890 3892
subst 3727 1 127 3893 1898
subst 3662 5 446 3725 3894
subst 3548 17 590 3659 3895
intro 3896
mp 1148 1898 1898
intro 3898
intro 3899
mp 1150 1898 3900
intro 3901
dne 3902
mp 1148 3897 3903
intro 3904
mp 1146 1898 1898
intro 3906
intro 3907
mp 1150 1898 3908
intro 3909
dne 3910
mp 1146 3905 3911
intro 3912
mp 1151 1898 1898
intro 3914
intro 3915
mp 1153 1898 3916
intro 3917
dne 3918
mp 1151 3913 3919
intro 3920
mp 1112 1898 1898
intro 3922
intro 3923
mp 1153 1898 3924
intro 3925
dne 3926
mp 1112 3921 3927
intro 3928
mp 1154 1898 1898
intro 3930
intro 3931
mp 1156 1898 3932
intro 3933
dne 3934
mp 1154 3929 3935
intro 3936
mp 1075 1898 1898
intro 3938
intro 3939
mp 1156 1898 3940
intro 3941
dne 3942
mp 1075 3937 3943
intro 3944
mp 1157 1898 1898
intro 3946
intro 3947
mp 1159 1898 3948
intro 3949
dne 3950
mp 1157 3945 3951
intro 3952
mp 1037 1898 1898
intro 3954
intro 3955
mp 1159 1898 3956
intro 3957
dne 3958
mp 1037 3953 3959
intro 3960
mp 1160 3961 1898
mp 3545 1898 3962
intro 3963
gen 3964
mp 1162 1898 3965
intro 3966
dne 3967
mp 3542 1898 3968
intro 3969
gen 3970
mp 1165 1898 3971
intro 3972
dne 3973
mp 3539 1898 3974
intro 3975
gen 3976
mp 1168 1898 3977
intro 3978
dne 3979
mp 3538 1898 3980
intro 3981
gen 3982
mp 1171 3537 3983
intro 3984
dne 3985
intro 3986
intro 3987
intro 3988
intro 3989
intro 3990
gen 3991
gen 3992
gen 3993
gen 3994
gen 3995
gen 3996
gen 3997
mp 1263 3527 3998
intro 3999
= 169 1022
imp 4001 89
all 4002
imp 4003 89
imp 4004 297
all 4005
all 4006
s 638
* 4008 5
s 4009
= 637 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 127
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4007 4024
imp 4025 89
imp 4026 89
imp 258 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 740 4010
imp 4036 89
all 4037
imp 4038 89
+ 4015 112
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 4007 4048
imp 4049 89
imp 4050 89
imp 258 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 104
imp 4035 4060
all 4061
all 4062
imp 1020 4063
all 4064
= 637 245
imp 4066 89
all 4067
imp 4068 89
+ 250 127
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
imp 4077 89
imp 300 4078
imp 4079 89
imp 4080 89
imp 258 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 917 104
imp 4089 4090
all 4091
all 4092
ind 1020
spec 919 1 1898
mp 917 4095 1898
subst 3373 1 51 4096 3495
spec 919 5 1898
mp 4089 4098 1898
subst 1660 51 1 4097 4099
intro 4100
intro 4101
gen 4102
gen 4103
mp 4093 4094 4104
= 17 385
imp 4106 89
imp 1146 4107
imp 4108 89
imp 4109 89
all 4110
= 169 1222
imp 4112 89
all 4113
imp 4114 89
imp 4115 297
all 4116
all 4117
s 848
* 4119 5
s 4120
= 740 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 112
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 89
imp 4118 4135
imp 4136 89
imp 4137 89
imp 258 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 5 646
imp 4147 89
imp 2040 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4146 4153
spec 988 17 1898
spec 4154 5 4155
mp 4035 4156 1898
= 17 646
imp 4158 89
imp 2040 4159
imp 4160 89
imp 4161 89
all 4162
= 637 4121
imp 4164 89
all 4165
imp 4166 89
+ 4126 127
= 17 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 4175 89
imp 4118 4176
imp 4177 89
imp 4178 89
imp 258 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
= 169 1187
imp 4188 89
all 4189
imp 4190 89
imp 4191 297
all 4192
all 4193
s 1022
* 4195 5
s 4196
= 740 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 112
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
imp 4210 89
imp 4194 4211
imp 4212 89
imp 4213 89
imp 258 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
* 638 1
= 5 4223
imp 4224 89
imp 1948 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4222 4230
spec 988 112 1898
spec 4231 5 4232
mp 4187 4233 1898
* 638 17
= 4235 1
= 1 112
mp 4158 1898 1898
intro 4238
intro 4239
mp 4160 1898 4240
intro 4241
dne 4242
refl 17
law 4244
subst 4237 17 646 4243 4245
= 4235 4223
= 1046 1224
imp 4248 89
all 4249
imp 4250 89
+ 1229 446
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4251 4257
imp 4258 89
imp 4259 89
imp 1221 4260
imp 4261 89
imp 4262 89
imp 258 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 1948 1660
imp 4271 4272
imp 2624 104
imp 1372 4274
all 4275
spec 4276 5 1898
spec 4273 1 4277
= 112 643
imp 4279 89
imp 2189 4280
mp 2189 1898 1898
intro 4282
intro 4283
mp 4281 1898 4284
intro 4285
dne 4286
mp 2189 4278 4287
mp 2040 1898 1898
intro 4289
intro 4290
mp 4160 1898 4291
intro 4292
dne 4293
mp 2040 4288 4294
refl 643
law 4296
subst 4247 5 1 4295 4297
subst 4236 646 17 4246 4298
mp 4279 1898 1898
intro 4300
intro 4301
mp 4281 1898 4302
intro 4303
dne 4304
subst 2079 643 17 4299 4305
mp 1952 1898 4306
intro 4307
gen 4308
mp 4163 4234 4309
intro 4310
dne 4311
mp 37 1898 4312
intro 4313
gen 4314
mp 4111 4157 4315
intro 4316
dne 4317
intro 4318
intro 4319
gen 4320
gen 4321
intro 4322
gen 4323
mp 4065 4105 4324
mp 1021 4000 4325
intro 4326
imp 944 326
all 4328
imp 991 4329
all 4330
imp 917 326
all 4332
ind 991
spec 317 0 1898
subst 326 51 1 4097 4335
intro 4336
gen 4337
mp 4333 4334 4338
= 5 385
imp 4340 89
imp 1146 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4059 4346
spec 988 5 1898
spec 4347 1 4348
mp 944 4349 1898
= 1 17
refl 5
law 4352
subst 4351 5 979 1898 4353
= 313 380
imp 4355 89
all 4356
imp 4357 89
= 313 636
imp 4359 89
all 4360
imp 4361 89
= 313 643
imp 4363 89
all 4364
imp 4365 89
imp 326 4366
imp 4362 4367
spec 333 168 1898
spec 4368 1 4369
spec 317 17 1898
mp 4358 4370 4371
imp 1146 326
spec 4373 1 1898
mp 978 4374 1898
mp 326 4372 4375
subst 326 979 5 4354 4376
intro 4377
mp 980 1898 1898
intro 4379
intro 4380
mp 982 1898 4381
intro 4382
dne 4383
mp 980 4378 4384
intro 4385
mp 978 1898 1898
intro 4387
intro 4388
mp 982 1898 4389
intro 4390
dne 4391
mp 978 4386 4392
intro 4393
mp 983 4394 1898
mp 322 1898 4395
intro 4396
gen 4397
mp 985 4350 4398
intro 4399
dne 4400
intro 4401
gen 4402
intro 4403
gen 4404
mp 4331 4339 4405
mp 992 4327 4406
intro 4407
imp 4111 89
= 112 646
imp 4410 89
imp 2040 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
s 4235
= 7 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 5
= 112 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4430 89
all 4431
= 446 270
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 268 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
all 4442
spec 417 5 1898
spec 4443 1 4444
spec 415 112 4445
= 127 4223
imp 4447 89
imp 1948 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
spec 4451 1 1898
= 127 251
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 249 4459
imp 4460 89
= 590 270
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 268 4466
imp 4467 89
= 590 289
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 287 4473
imp 4474 89
imp 4468 4475
imp 1116 4476
all 4477
all 4478
= 169 1121
imp 4480 89
all 4481
imp 4482 89
+ 1126 17
= 127 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 89
imp 4479 4492
imp 4493 89
imp 4494 89
imp 4461 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
spec 2038 17 1898
* 51 17
s 4502
= 243 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 51
= 112 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
* 281 127
s 4517
= 280 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 278
= 446 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 822 4531
imp 948 4532
all 4533
all 4534
imp 4535 4431
imp 4536 89
imp 4537 89
imp 4516 4538
imp 4539 89
spec 4498 5 1898
mp 4516 1898 1898
= 740 1222
imp 4543 89
all 4544
imp 4545 89
= 7 462
imp 4547 89
all 4548
imp 4549 89
* 1 462
+ 4551 5
= 590 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
+ 3839 1
s 380
* 4561 446
s 4562
= 4560 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 3838
= 590 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
imp 4559 4576
imp 4546 4577
* 281 590
s 4579
= 280 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 278
= 597 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 606 4593
imp 4191 4594
all 4595
spec 4596 5 1898
spec 4578 1 4597
+ 597 1
= 4599 1022
imp 4600 89
all 4601
imp 4602 89
= 740 765
imp 4604 89
all 4605
imp 4606 89
= 2224 5
imp 4608 89
all 4609
imp 4610 89
= 740 5
imp 4612 89
all 4613
imp 4614 89
imp 4611 4615
imp 4607 4616
= 637 17
imp 4618 89
all 4619
imp 4620 89
= 637 5
imp 4622 89
all 4623
imp 4624 89
imp 108 4625
imp 4621 4626
all 4627
spec 125 6 1898
spec 4628 590 4629
spec 4617 848 4630
mp 948 4631 1898
spec 102 590 1898
mp 4603 4632 4633
mp 4004 4598 4634
mp 822 4635 1898
intro 4636
intro 4637
gen 4638
gen 4639
mp 4535 1898 4640
mp 4430 4641 1898
intro 4642
mp 4537 4542 4643
intro 4644
mp 4540 4541 4645
intro 4646
mp 4500 4501 4647
intro 4648
mp 2040 1898 4649
+ 953 1
* 4008 17
s 4652
= 4651 4653
imp 4654 89
all 4655
imp 4656 89
* 1 4653
+ 4658 952
= 112 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4657 4664
imp 4665 89
= 637 4653
imp 4667 89
all 4668
imp 4669 89
+ 4658 127
= 112 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4670 4676
imp 4677 89
* 4119 112
s 4679
= 1046 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 446
= 127 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
= 7 4680
imp 4694 89
all 4695
imp 4696 89
+ 4685 5
= 127 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 2079
imp 4693 4706
* 4195 127
s 4708
= 169 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 17
= 446 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
= 7 4709
imp 4723 89
all 4724
imp 4725 89
+ 4714 5
= 446 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4726 4732
imp 4733 89
imp 4734 104
imp 4722 4735
all 4736
= 169 462
imp 4738 89
all 4739
imp 4740 89
+ 4551 17
= 590 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4559 104
imp 4749 4750
all 4751
all 4752
= 597 540
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 538 4758
imp 4759 89
= 597 692
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 691 4765
imp 4766 89
imp 4767 104
imp 4760 4768
all 4769
all 4770
all 4771
spec 705 17 1898
spec 4772 5 4773
spec 4753 636 4774
spec 4737 112 4775
spec 4707 646 4776
mp 4678 4777 1898
= 1046 638
imp 4779 89
all 4780
imp 4781 89
= 2190 848
imp 4783 89
all 4784
imp 4785 89
* 848 112
s 4787
= 7 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 5
= 127 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
+ 1121 1
= 4802 4680
imp 4803 89
all 4804
imp 4805 89
+ 4685 1120
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4801 4814
imp 4786 4815
imp 4004 4532
all 4817
spec 4818 127 1898
spec 4816 1 4819
spec 92 636 1898
mp 4782 4820 4821
mp 4430 4822 1898
mp 4666 4778 4823
mp 4410 4650 4824
intro 4825
mp 4413 4454 4826
intro 4827
mp 4453 1898 4828
intro 4829
gen 4830
mp 4432 4446 4831
intro 4832
dne 4833
intro 4834
mp 932 1898 1898
intro 4836
intro 4837
mp 934 1898 4838
intro 4839
dne 4840
mp 932 4835 4841
intro 4842
mp 855 1898 1898
intro 4844
intro 4845
mp 934 1898 4846
intro 4847
dne 4848
mp 855 4843 4849
intro 4850
mp 935 1898 1898
intro 4852
intro 4853
mp 937 1898 4854
intro 4855
dne 4856
mp 935 4851 4857
intro 4858
mp 258 1898 1898
intro 4860
intro 4861
mp 937 1898 4862
intro 4863
dne 4864
mp 258 4859 4865
intro 4866
mp 938 4867 1898
mp 4416 1898 4868
intro 4869
gen 4870
mp 940 1898 4871
intro 4872
dne 4873
mp 4409 1898 4874
intro 4875
gen 4876
mp 943 1898 4877
intro 4878
dne 4879
intro 4880
gen 4881
gen 4882
mp 989 4408 4883
intro 4884
= 5 51
= 17 51
= 637 4503
imp 4888 89
all 4889
imp 4890 89
+ 4508 127
= 112 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
= 7 4503
imp 4900 89
all 4901
imp 4902 89
+ 4508 5
= 112 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
= 112 1
imp 4911 4912
imp 4899 4913
* 51 112
s 4915
= 169 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 17
= 127 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
= 7 4916
imp 4930 89
all 4931
imp 4932 89
+ 4921 5
= 127 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 104
imp 4929 4942
all 4943
= 590 540
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 538 4949
imp 4950 89
= 590 692
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 691 4956
imp 4957 89
imp 4958 104
imp 4951 4959
all 4960
all 4961
all 4962
spec 705 5 1898
spec 4963 1 4964
spec 703 0 4965
spec 4944 17 4966
spec 4914 51 4967
mp 905 4968 1898
mp 258 4969 1898
intro 4970
mp 905 1898 1898
intro 4972
intro 4973
mp 907 1898 4974
intro 4975
dne 4976
mp 905 4971 4977
intro 4978
mp 300 1898 1898
intro 4980
intro 4981
mp 907 1898 4982
intro 4983
dne 4984
mp 300 4979 4985
intro 4986
mp 908 1898 1898
intro 4988
intro 4989
mp 910 1898 4990
intro 4991
dne 4992
mp 908 4987 4993
intro 4994
mp 910 1898 4862
intro 4996
dne 4997
mp 258 4995 4998
intro 4999
mp 911 5000 1898
mp 4887 1898 5001
intro 5002
gen 5003
mp 913 1898 5004
intro 5005
dne 5006
mp 4886 1898 5007
intro 5008
gen 5009
mp 916 1898 5010
intro 5011
dne 5012
intro 5013
gen 5014
mp 920 4885 5015
intro 5016
imp 944 89
all 5018
imp 5019 89
imp 892 5020
all 5021
imp 917 89
all 5023
imp 5024 89
ind 892
spec 5023 51 1898
mp 312 5027 1898
intro 5028
mp 5025 5026 5029
imp 4059 89
all 5031
imp 5032 89
spec 5031 58 1898
* 638 112
s 5035
+ 5036 1
= 5037 4010
imp 5038 89
all 5039
imp 5040 89
+ 4015 5035
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4007 5050
imp 5051 89
imp 5052 89
imp 258 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 978 5061
spec 888 5 1898
spec 5062 1 5063
mp 847 5064 1898
mp 886 5034 5065
intro 5066
mp 5033 1898 5067
intro 5068
gen 5069
mp 891 1898 5070
intro 5071
dne 5072
intro 5073
gen 5074
mp 5022 5030 5075
mp 893 5017 5076
intro 5077
* 638 127
s 5079
+ 5080 1
= 5081 4010
imp 5082 89
all 5083
imp 5084 89
+ 4015 5079
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 4007 5094
imp 5095 89
imp 5096 89
imp 258 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
* 848 446
s 5106
+ 5107 1
= 5108 4121
imp 5109 89
all 5110
imp 5111 89
+ 4126 5106
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 89
imp 4118 5121
imp 5122 89
imp 5123 89
imp 258 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
= 7 459
imp 5133 89
all 5134
imp 5135 89
* 1 459
+ 5137 5
= 590 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 277
imp 4115 5146
all 5147
all 5148
imp 5149 89
imp 5120 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 606 277
imp 4191 5158
all 5159
all 5160
imp 5161 89
imp 4210 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
* 380 17
= 798 767
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 764 5176
imp 5177 89
imp 5178 277
imp 758 5179
all 5180
all 5181
imp 5182 89
imp 754 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
all 5191
all 5192
spec 790 5 1898
spec 5193 1 5194
spec 788 380 5195
spec 5170 5171 5196
* 1022 590
s 5198
+ 5199 1
= 5200 4197
imp 5201 89
all 5202
imp 5203 89
+ 4202 5198
= 17 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5204 5210
imp 5211 89
imp 5212 89
imp 4194 5213
imp 5214 89
imp 5215 89
imp 258 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
= 169 1321
imp 5225 89
all 5226
imp 5227 89
imp 5228 297
all 5229
all 5230
* 1222 597
s 5232
+ 5233 1
s 1222
* 5235 5
s 5236
= 5234 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 5232
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 5250 89
imp 5231 5251
imp 5252 89
imp 5253 89
imp 258 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
= 112 251
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 249 5267
imp 5268 89
= 446 289
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 287 5274
imp 5275 89
imp 4439 5276
imp 4191 5277
all 5278
all 5279
= 112 5205
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5204 5285
imp 5286 89
imp 5287 89
imp 5280 5288
imp 5289 89
imp 5290 89
imp 5269 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
spec 5260 5 1898
spec 5294 1 1898
= 243 4916
imp 5299 89
all 5300
imp 5301 89
+ 4921 51
= 127 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
= 313 848
imp 5311 89
all 5312
imp 5313 89
= 313 1022
imp 5315 89
all 5316
imp 5317 89
* 51 127
s 5319
= 7 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 5
= 446 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 5333 4911
imp 5318 5334
spec 5148 0 1898
spec 5335 51 5336
spec 317 446 1898
mp 5314 5337 5338
mp 5310 5339 1898
mp 258 1898 5340
= 5 597
imp 5342 89
* 281 446
s 5344
= 280 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 278
= 590 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
+ 281 1
= 5359 1222
imp 5360 89
all 5361
imp 5362 89
+ 4561 1
= 5364 1187
imp 5365 89
all 5366
imp 5367 89
* 4561 590
s 5369
= 7 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 5
= 597 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
* 4561 127
s 5384
= 7 5385
imp 5386 89
all 5387
imp 5388 89
* 1 5385
+ 5390 5
= 446 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5389 5396
imp 5397 89
imp 5383 5398
imp 5368 5399
imp 774 5145
imp 5228 5401
all 5402
spec 5403 6 1898
spec 5400 58 5404
= 5364 6
imp 5406 89
all 5407
imp 5408 89
imp 4615 5409
spec 175 6 1898
spec 5410 597 5411
mp 1116 5412 1898
mp 5363 5405 5413
= 740 798
imp 5415 89
all 5416
imp 5417 89
* 380 590
s 5419
= 7 5420
imp 5421 89
all 5422
imp 5423 89
* 1 5420
+ 5425 5
= 597 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
= 4560 5370
imp 5434 89
all 5435
imp 5436 89
+ 5375 3838
= 597 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5433 5445
imp 5418 5446
* 281 597
s 5448
= 280 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 278
= 765 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
imp 774 5462
imp 1218 5463
all 5464
spec 5465 5 1898
spec 5447 1 5466
mp 1116 5467 1898
all 5403
= 169 1722
imp 5470 89
all 5471
imp 5472 89
imp 5473 808
all 5474
all 5475
= 740 1187
imp 5477 89
all 5478
imp 5479 89
imp 699 5433
imp 5480 5481
imp 5476 5482
= 169 1085
imp 5484 89
all 5485
imp 5486 89
* 168 798
s 5488
= 7 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 5
= 1036 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
imp 5502 774
imp 5487 5503
all 5504
all 5505
imp 5145 774
imp 5228 5507
imp 5506 5508
all 5509
* 168 1036
s 5511
= 7 5512
imp 5513 89
all 5514
imp 5515 89
* 1 5512
+ 5517 5
= 1179 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5525 807
imp 589 5526
all 5527
all 5528
imp 606 807
imp 815 5530
imp 5529 5531
all 5532
all 5533
* 168 1179
s 5535
= 7 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 5
= 1084 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
= 1036 599
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 596 5554
imp 5555 89
imp 5549 5556
imp 589 5557
all 5558
all 5559
= 765 718
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 716 5565
imp 5566 89
imp 5567 5502
imp 815 5568
imp 5560 5569
all 5570
all 5571
all 5572
* 168 1084
s 5574
= 7 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 5
= 1047 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5588 606
imp 589 5589
all 5590
all 5591
imp 822 5525
imp 815 5593
imp 5592 5594
all 5595
all 5596
all 5597
all 5598
= 1076 800
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 797 5604
imp 5605 89
imp 5606 606
imp 589 5607
all 5608
all 5609
= 1084 599
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 596 5615
imp 5616 89
imp 822 5617
imp 815 5618
imp 5610 5619
all 5620
all 5621
all 5622
all 5623
all 5624
spec 831 446 1898
spec 5625 127 5626
spec 5599 112 5627
spec 5573 17 5628
spec 5534 1022 5629
spec 5510 5 5630
spec 5483 1 5631
mp 5469 5632 1898
mp 4115 5633 1898
mp 277 5634 1898
mp 5145 5468 5635
mp 5358 5414 5636
intro 5637
= 25 765
imp 5639 89
all 5640
imp 5641 89
imp 1660 89
imp 5643 4615
imp 121 5644
spec 210 5 1898
spec 5645 597 5646
= 740 6
imp 5648 89
all 5649
imp 5650 89
imp 5651 121
spec 349 5 1898
spec 5652 597 5653
mp 4115 5654 1898
mp 5642 5647 5655
mp 5343 5656 1898
mp 1116 5638 5657
mp 296 1898 5658
intro 5659
* 6 17
s 5661
+ 5662 1
s 6
* 5664 127
s 5665
= 5663 5666
imp 5667 89
all 5668
imp 5669 89
* 1 5666
+ 5671 5661
= 446 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5670 5677
imp 5678 89
subst 4351 5 597 1898 4353
+ 1189 1
s 1187
* 5682 127
s 5683
= 5681 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 1188
= 446 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
* 1222 112
s 5698
= 7 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 5
= 127 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
= 1023 5699
imp 5713 89
all 5714
imp 5715 89
+ 5704 597
= 127 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
* 1187 127
s 5725
= 2576 5726
imp 5727 89
all 5728
imp 5729 89
* 1 5726
+ 5731 765
= 446 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5730 5737
imp 5738 89
= 7 5726
imp 5740 89
all 5741
imp 5742 89
+ 5731 5
= 446 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 3622
imp 5739 5752
* 1321 446
s 5754
= 169 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 17
= 590 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
= 7 5755
imp 5769 89
all 5770
imp 5771 89
+ 5760 5
= 590 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 104
imp 5768 5781
all 5782
= 169 5420
imp 5784 89
all 5785
imp 5786 89
+ 5425 17
= 597 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
imp 5433 104
imp 5795 5796
all 5797
all 5798
= 765 540
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 538 5804
imp 5805 89
= 765 692
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 691 5811
imp 5812 89
imp 5813 104
imp 5806 5814
all 5815
all 5816
all 5817
spec 705 112 1898
spec 5818 17 5819
spec 5799 597 5820
spec 5783 590 5821
spec 5753 1 5822
* 1222 446
s 5824
= 1023 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 597
= 590 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
= 2576 1222
imp 5839 89
all 5840
imp 5841 89
= 2217 1187
imp 5843 89
all 5844
imp 5845 89
* 1187 590
s 5847
= 7 5848
imp 5849 89
all 5850
imp 5851 89
* 1 5848
+ 5853 5
= 597 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5852 5859
imp 5860 89
imp 5861 5751
imp 5846 5862
spec 5403 597 1898
spec 5863 590 5864
spec 92 1022 1898
mp 5842 5865 5866
mp 5838 5867 1898
mp 5724 5823 5868
= 169 503
imp 5870 89
all 5871
imp 5872 89
* 1 503
+ 5874 17
= 446 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5873 5880
imp 5881 89
subst 5882 5 597 1898 1898
mp 5712 5869 5883
subst 5697 590 1 5884 1898
subst 5679 597 5 5680 5885
mp 296 1898 5886
intro 5887
mp 5343 5660 5888
intro 5889
dne 5890
intro 5891
intro 5892
gen 5893
gen 5894
mp 4118 1898 5895
mp 5120 5896 1898
intro 5897
mp 5123 5341 5898
intro 5899
mp 5126 5298 5900
intro 5901
mp 5296 5297 5902
intro 5903
intro 5904
mp 5149 1898 1898
intro 5906
intro 5907
mp 5151 1898 5908
intro 5909
dne 5910
mp 5149 5905 5911
intro 5912
mp 5120 1898 1898
intro 5914
intro 5915
mp 5151 1898 5916
intro 5917
dne 5918
mp 5120 5913 5919
intro 5920
mp 5152 5921 1898
mp 5262 1898 5922
intro 5923
gen 5924
mp 5154 1898 5925
intro 5926
dne 5927
mp 5224 1898 5928
intro 5929
gen 5930
mp 5157 5197 5931
intro 5932
dne 5933
intro 5934
mp 754 1898 1898
intro 5936
intro 5937
mp 837 1898 5938
intro 5939
dne 5940
mp 754 5935 5941
intro 5942
mp 835 1898 1898
intro 5944
intro 5945
mp 837 1898 5946
intro 5947
dne 5948
mp 835 5943 5949
intro 5950
mp 838 1898 1898
intro 5952
intro 5953
mp 840 1898 5954
intro 5955
dne 5956
mp 838 5951 5957
intro 5958
mp 840 1898 4862
intro 5960
dne 5961
mp 258 5959 5962
intro 5963
mp 841 5964 1898
mp 5132 1898 5965
intro 5966
gen 5967
mp 843 1898 5968
intro 5969
dne 5970
mp 5105 1898 5971
intro 5972
gen 5973
mp 846 1898 5974
intro 5975
dne 5976
intro 5977
gen 5978
gen 5979
mp 889 5078 5980
intro 5981
* 380 597
s 5983
= 7 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 5
= 765 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
all 5998
imp 807 89
all 6000
imp 6001 89
= 1036 270
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 268 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
all 6012
spec 417 590 1898
spec 6013 446 6014
spec 6002 5 6015
= 169 5984
imp 6017 89
all 6018
imp 6019 89
+ 5989 17
= 765 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6020 6026
imp 6027 89
* 636 765
s 6029
= 7 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 5
= 798 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
* 636 590
s 6044
= 169 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 17
= 597 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
= 7 6045
imp 6059 89
all 6060
imp 6061 89
+ 6050 5
= 597 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 104
imp 6058 6071
* 638 597
s 6073
= 169 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 17
= 765 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
= 7 6074
imp 6088 89
all 6089
imp 6090 89
+ 6079 5
= 765 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 104
imp 6087 6100
all 6101
* 380 765
s 6103
= 169 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 17
= 798 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
= 7 6104
imp 6118 89
all 6119
imp 6120 89
+ 6109 5
= 798 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 104
imp 6117 6130
all 6131
all 6132
= 1036 540
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 538 6138
imp 6139 89
= 1036 692
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 691 6145
imp 6146 89
imp 6147 104
imp 6140 6148
all 6149
all 6150
all 6151
spec 705 446 1898
spec 6152 127 6153
spec 6133 17 6154
spec 6102 1 6155
spec 6072 5 6156
= 740 127
imp 6158 89
all 6159
imp 6160 89
= 637 446
imp 6162 89
all 6163
imp 6164 89
imp 6043 6070
imp 6165 6166
imp 758 5503
all 6168
spec 6169 17 1898
spec 6167 1 6170
mp 6161 6171 1898
mp 5997 6172 1898
mp 4559 6157 6173
mp 4749 6174 1898
subst 6043 1 5 6175 1898
mp 6028 1898 6176
intro 6177
gen 6178
mp 5999 6016 6179
intro 6180
dne 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
gen 6189
gen 6190
gen 6191
mp 832 5982 6192
intro 6193
imp 445 365
imp 326 6195
all 6196
+ 446 17
+ 6198 1
= 6199 5
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
imp 6206 89
imp 326 6207
imp 6208 89
imp 6209 89
all 6210
+ 1312 1
= 6212 5
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 368 6217
imp 6218 89
imp 6219 89
imp 326 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
spec 378 113 1898
spec 6225 5 6226
imp 807 277
imp 948 6228
all 6229
all 6230
imp 6231 89
imp 1004 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 774 725
imp 758 6241
all 6242
all 6243
imp 6244 89
all 6245
= 1671 5
imp 6247 89
all 6248
imp 6249 89
imp 1920 365
imp 326 6251
all 6252
= 1030 5
imp 6254 89
all 6255
imp 6256 89
imp 807 725
imp 948 6258
all 6259
all 6260
imp 6261 89
all 6262
imp 6263 89
imp 6257 6264
imp 6253 6265
imp 326 6266
= 4599 5
imp 6268 89
all 6269
imp 6270 89
imp 5502 725
imp 589 6272
all 6273
all 6274
imp 6275 89
all 6276
imp 6277 89
imp 6271 6278
imp 368 6279
imp 326 6280
all 6281
= 1179 599
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 596 6287
imp 6288 89
imp 6289 725
imp 589 6290
all 6291
all 6292
imp 6293 89
all 6294
imp 6295 89
imp 4611 6296
imp 368 6297
imp 326 6298
all 6299
all 6300
spec 738 127 1898
spec 6301 112 6302
spec 6282 17 6303
spec 6267 1 6304
mp 326 6305 1898
mp 6197 6306 1898
= 1671 6198
imp 6308 89
all 6309
imp 6310 89
= 1030 1312
imp 6312 89
all 6313
imp 6314 89
imp 6216 6257
imp 6315 6316
= 4599 17
imp 6318 89
all 6319
imp 6320 89
imp 108 6271
imp 6321 6322
all 6323
+ 127 5
spec 125 127 1898
spec 6324 6325 6326
spec 6317 1 6327
= 6325 6325
spec 6309 5 1898
refl 6325
law 6331
mp 6329 6330 6332
intro 6333
mp 6311 6328 6334
mp 6203 6335 1898
mp 6250 6307 6336
= 1046 1121
imp 6338 89
all 6339
imp 6340 89
+ 1126 446
= 17 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6341 6347
imp 6348 89
imp 5502 277
imp 1116 6350
all 6351
all 6352
imp 6353 89
imp 6349 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
= 637 5036
imp 6363 89
all 6364
imp 6365 89
* 1 5036
+ 6367 127
= 5 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6366 6373
imp 6374 89
= 127 5138
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 5136 6380
imp 6381 89
= 112 5138
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 5136 6387
imp 6388 89
imp 6382 6389
imp 948 6390
all 6391
all 6392
imp 6393 89
imp 6375 6394
imp 6395 89
imp 6396 89
all 6397
imp 1920 494
imp 326 6399
all 6400
= 8 590
imp 6402 89
all 6403
imp 6404 89
imp 6405 575
imp 326 6406
all 6407
* 848 127
s 6409
= 169 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 17
= 5 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
= 446 599
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 596 6428
imp 6429 89
imp 6430 613
imp 1116 6431
all 6432
all 6433
imp 6434 89
imp 6423 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 361 6440
imp 6408 6441
imp 571 6442
imp 361 450
imp 326 6444
all 6445
= 5 4742
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 4741 6451
imp 6452 89
= 590 767
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 764 6458
imp 6459 89
= 112 767
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 764 6465
imp 6466 89
imp 6460 6467
imp 589 6468
all 6469
all 6470
imp 6471 89
imp 6453 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 445 6477
imp 6446 6478
imp 441 6479
all 6480
spec 629 1 1898
spec 628 5 6482
spec 6481 112 6483
spec 6443 17 6484
mp 322 6485 1898
mp 6401 6486 1898
= 6212 17
imp 6488 89
all 6489
imp 6490 89
= 113 1312
imp 6492 89
all 6493
imp 6494 89
= 128 2215
imp 6496 89
all 6497
imp 6498 89
+ 2215 1
= 6500 5
imp 6501 89
all 6502
imp 6503 89
imp 6504 710
imp 6499 6505
= 1671 17
imp 6507 89
all 6508
imp 6509 89
imp 108 6250
imp 6510 6511
all 6512
spec 125 17 1898
spec 6513 6198 6514
spec 6506 5 6515
+ 17 446
= 6517 6198
spec 6493 446 1898
+ 1 112
= 113 6520
spec 15 17 1898
spec 6521 446 6522
mp 6518 6519 6523
intro 6524
mp 6495 6516 6525
mp 6491 6526 1898
mp 117 6487 6527
= 2190 2015
imp 6529 89
all 6530
imp 6531 89
+ 2020 590
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 5525 277
imp 2010 6541
all 6542
all 6543
imp 6544 89
imp 6540 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
spec 6551 1 1898
imp 807 6389
imp 948 6555
all 6556
all 6557
imp 6558 89
imp 6375 6559
imp 6560 89
spec 6357 17 1898
mp 6375 1898 1898
= 446 5426
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 5424 6568
imp 6569 89
= 127 5426
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 5424 6575
imp 6576 89
imp 6570 6577
imp 4607 6578
= 446 767
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 764 6584
imp 6585 89
imp 6460 6586
imp 2010 6587
all 6588
spec 6589 5 1898
spec 6579 1 6590
mp 948 6591 1898
* 380 798
s 6593
= 7 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 5
= 1036 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
imp 6607 6570
imp 4607 6608
imp 5525 6460
imp 2010 6610
all 6611
spec 6612 5 1898
spec 6609 1 6613
mp 948 6614 1898
mp 807 6615 1898
mp 6382 6592 6616
intro 6617
intro 6618
gen 6619
gen 6620
mp 6558 6563 6621
intro 6622
mp 6561 6562 6623
intro 6624
mp 6359 6554 6625
intro 6626
intro 6627
mp 6393 1898 1898
intro 6629
intro 6630
mp 6395 1898 6631
intro 6632
dne 6633
mp 6393 6628 6634
intro 6635
intro 6563
intro 6637
mp 6395 1898 6638
intro 6639
dne 6640
mp 6375 6636 6641
intro 6642
mp 6396 6643 1898
mp 6553 1898 6644
intro 6645
gen 6646
mp 6398 6528 6647
intro 6648
dne 6649
mp 6362 1898 6650
intro 6651
gen 6652
mp 6246 6337 6653
intro 6654
dne 6655
intro 6656
mp 6203 1898 1898
intro 6658
intro 6659
mp 6205 1898 6660
intro 6661
dne 6662
mp 6203 6657 6663
intro 6664
mp 6197 1898 1898
intro 6666
intro 6667
mp 6205 1898 6668
intro 6669
dne 6670
mp 6197 6665 6671
intro 6672
mp 6206 1898 1898
intro 6674
intro 6675
mp 6208 1898 6676
intro 6677
dne 6678
mp 6206 6673 6679
intro 6680
mp 326 1898 1898
intro 6682
intro 6683
mp 6208 1898 6684
intro 6685
dne 6686
mp 326 6681 6687
intro 6688
mp 6209 6689 1898
mp 6240 1898 6690
intro 6691
gen 6692
mp 6211 6227 6693
intro 6694
dne 6695
gen 6696
gen 6697
gen 6698
gen 6699
mp 791 6194 6700
intro 6701
= 169 127
imp 6703 89
all 6704
imp 6705 89
imp 774 6389
imp 6706 6707
all 6708
all 6709
imp 6710 89
all 6711
imp 6712 89
imp 361 6713
all 6714
= 25 17
imp 6716 89
all 6717
imp 6718 89
spec 6714 5 1898
spec 92 5 1898
mp 6719 6720 6721
intro 6722
= 169 636
imp 6724 89
all 6725
imp 6726 89
imp 6727 6707
all 6728
all 6729
imp 6730 89
all 6731
imp 6732 89
imp 501 6733
imp 6714 6734
all 6735
= 2 17
imp 6737 89
all 6738
imp 6739 89
imp 262 726
all 6741
all 6742
imp 6743 89
all 6744
imp 6745 89
imp 6740 6746
ind 6714
= 0 270
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 268 6753
imp 6754 89
imp 5145 6755
imp 262 6756
all 6757
all 6758
spec 6744 0 1898
= 169 17
imp 6761 89
all 6762
imp 6763 89
spec 181 5 1898
= 740 0
imp 6766 89
all 6767
imp 6768 89
imp 97 4615
imp 6769 6770
spec 4628 0 4629
spec 6771 5 6772
mp 262 6773 1898
spec 97 5 1898
mp 6740 6774 6775
mp 6764 6765 6776
intro 6777
dne 6778
intro 6779
intro 6780
gen 6781
gen 6782
mp 6759 6760 6783
intro 6784
intro 6785
mp 6747 6748 6786
mp 361 1898 1898
= 169 638
imp 6789 89
all 6790
imp 6791 89
imp 807 613
imp 6792 6793
all 6794
all 6795
imp 6796 89
all 6797
imp 6798 89
imp 5433 89
all 6800
imp 774 89
all 6802
imp 6803 89
= 798 270
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 268 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
all 6814
spec 417 446 1898
spec 6815 127 6816
spec 6804 5 6817
imp 5502 6467
imp 852 6819
all 6820
all 6821
imp 6822 89
all 6823
imp 6824 89
* 636 446
s 6826
= 169 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 17
= 5 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6586 6467
imp 758 6841
all 6842
all 6843
imp 6844 89
imp 6840 6845
imp 6846 89
imp 6847 89
all 6848
= 313 446
imp 6850 89
all 6851
imp 6852 89
= 59 590
imp 6854 89
all 6855
imp 6856 89
imp 1920 6857
imp 326 6858
all 6859
* 638 590
s 6861
= 169 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 17
= 5 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
= 590 800
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 797 6880
imp 6881 89
= 112 800
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 797 6887
imp 6888 89
imp 6882 6889
imp 948 6890
all 6891
all 6892
imp 6893 89
imp 6875 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 1920 6899
imp 6860 6900
imp 6853 6901
= 313 590
imp 6903 89
all 6904
imp 6905 89
= 59 597
imp 6907 89
all 6908
imp 6909 89
imp 361 6910
imp 326 6911
all 6912
= 5 6021
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6020 6918
imp 6919 89
= 597 5495
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 5493 6925
imp 6926 89
= 112 5495
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 5493 6932
imp 6933 89
imp 6927 6934
imp 589 6935
all 6936
all 6937
imp 6938 89
imp 6920 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6405 6944
imp 6913 6945
imp 6906 6946
all 6947
= 765 599
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 596 6953
imp 6954 89
imp 6955 613
imp 589 6956
all 6957
all 6958
imp 6959 89
imp 585 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 361 6965
imp 578 6966
imp 571 6967
all 6968
all 6969
spec 629 5 1898
spec 6970 112 6971
spec 6948 17 6972
spec 6902 1 6973
mp 441 6974 1898
= 8 597
imp 6976 89
all 6977
imp 6978 89
imp 6979 6857
imp 326 6980
spec 6981 1 1898
mp 326 6982 1898
= 128 590
imp 6984 89
all 6985
imp 6986 89
= 25 446
imp 6988 89
all 6989
imp 6990 89
imp 6250 108
imp 6991 6992
spec 125 1 1898
spec 124 112 6994
spec 6993 446 6995
mp 445 6996 1898
mp 6987 6997 1898
mp 6405 6983 6998
intro 6999
intro 7000
gen 7001
mp 453 6975 7002
= 4599 127
imp 7004 89
all 7005
imp 7006 89
imp 4611 108
imp 5642 7008
spec 124 590 6994
spec 7009 112 7010
* 636 597
s 7012
= 7 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 5
= 765 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
= 8 765
imp 7027 89
all 7028
imp 7029 89
imp 7026 7030
= 8 798
imp 7032 89
all 7033
imp 7034 89
imp 807 7035
all 7036
= 8 1036
imp 7038 89
all 7039
imp 7040 89
imp 6009 7041
all 7042
all 7043
spec 634 590 1898
spec 7044 446 7045
spec 7037 17 7046
spec 7031 1 7047
mp 5433 7048 1898
mp 6979 7011 7049
mp 7007 7050 1898
mp 445 7003 7051
imp 5525 6889
imp 4004 7053
all 7054
all 7055
imp 7056 89
all 7057
imp 7058 89
spec 7057 1 1898
= 5 446
imp 7061 89
= 740 597
imp 7063 89
all 7064
imp 7065 89
= 590 6122
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 6121 7071
imp 7072 89
= 127 6122
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 6121 7078
imp 7079 89
imp 7073 7080
imp 7066 7081
= 446 5495
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 5493 7087
imp 7088 89
imp 6927 7089
imp 1116 7090
all 7091
spec 7092 5 1898
spec 7082 1 7093
mp 758 7094 1898
* 380 1036
s 7096
= 7 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 5
= 1179 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
imp 7110 7073
imp 7066 7111
imp 5549 6927
imp 1116 7113
all 7114
spec 7115 5 1898
spec 7112 1 7116
mp 758 7117 1898
mp 5502 7118 1898
mp 6586 7095 7119
intro 7120
spec 5645 446 5646
spec 5652 446 5653
mp 852 7123 1898
mp 3439 7122 7124
mp 7062 7125 1898
mp 758 7121 7126
mp 6467 1898 7127
intro 7128
* 6 765
s 7130
= 169 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 17
= 127 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
subst 4351 5 446 1898 4353
* 848 798
s 7146
= 7 7147
imp 7148 89
all 7149
imp 7150 89
* 1 7147
+ 7152 5
= 1036 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
* 1022 765
s 7161
= 7 7162
imp 7163 89
all 7164
imp 7165 89
* 1 7162
+ 7167 5
= 127 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7166 7173
imp 7174 89
= 637 7147
imp 7176 89
all 7177
imp 7178 89
+ 7152 127
= 1036 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
* 1022 1036
s 7188
= 1046 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 446
= 1179 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
= 7 7189
imp 7203 89
all 7204
imp 7205 89
+ 7194 5
= 1179 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 2079
imp 7202 7215
* 1222 1179
s 7217
= 169 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 17
= 1084 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
= 7 7218
imp 7232 89
all 7233
imp 7234 89
+ 7223 5
= 1084 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 104
imp 7231 7244
all 7245
* 380 1084
s 7247
= 169 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 17
= 1047 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
= 7 7248
imp 7262 89
all 7263
imp 7264 89
+ 7253 5
= 1047 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7265 7271
imp 7272 89
imp 7273 104
imp 7261 7274
all 7275
all 7276
= 1076 540
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 538 7282
imp 7283 89
= 1076 692
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 691 7289
imp 7290 89
imp 7291 104
imp 7284 7292
all 7293
all 7294
all 7295
spec 705 798 1898
spec 7296 765 7297
spec 7277 446 7298
spec 7246 112 7299
spec 7216 1 7300
mp 7187 7301 1898
mp 7160 7302 1898
subst 7175 112 1 7303 1898
intro 7304
* 6 1036
s 7306
= 169 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 17
= 1179 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
subst 3663 446 5 7145 3724
subst 7320 5 446 7321 1898
mp 7160 7305 7322
subst 7144 446 5 7145 7323
mp 6467 1898 7324
intro 7325
mp 7062 7129 7326
intro 7327
dne 7328
intro 7329
intro 7330
gen 7331
gen 7332
mp 6822 7060 7333
intro 7334
intro 7335
mp 6844 1898 1898
intro 7337
intro 7338
mp 6846 1898 7339
intro 7340
dne 7341
mp 6844 7336 7342
intro 7343
mp 6840 1898 1898
intro 7345
intro 7346
mp 6846 1898 7347
intro 7348
dne 7349
mp 6840 7344 7350
intro 7351
mp 6847 7352 1898
mp 7059 1898 7353
intro 7354
gen 7355
mp 6849 7052 7356
intro 7357
dne 7358
mp 6825 1898 7359
intro 7360
gen 7361
mp 6801 6818 7362
intro 7363
dne 7364
mp 6799 1898 7365
intro 7366
gen 7367
mp 6712 6788 7368
intro 7369
dne 7370
intro 7371
= 25 168
imp 7373 89
all 7374
imp 7375 89
imp 186 108
imp 7376 7377
spec 124 193 6994
spec 7378 17 7379
spec 102 1 1898
mp 102 7380 7381
mp 501 7382 1898
mp 361 7372 7383
intro 7384
intro 7385
gen 7386
mp 6736 6787 7387
mp 6715 6723 7388
intro 7389
intro 7390
intro 7391
gen 7392
gen 7393
gen 7394
gen 7395
mp 739 6702 7396
intro 7397
+ 548 5
= 7399 446
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 691 7404
imp 7405 89
+ 548 17
= 7407 446
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 538 7412
imp 7413 89
= 740 6827
imp 7415 89
all 7416
imp 7417 89
* 6827 1
+ 7419 112
= 7420 590
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
= 7 6827
imp 7428 89
all 7429
imp 7430 89
+ 7419 5
= 7432 590
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
imp 7439 1660
imp 7427 7440
* 6862 1
+ 7442 17
= 7443 597
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 6866 7448
imp 7449 89
= 7 6862
imp 7451 89
all 7452
imp 7453 89
+ 7442 5
= 7455 597
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7454 7460
imp 7461 89
imp 7462 104
imp 7450 7463
all 7464
= 662 765
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 661 7470
imp 7471 89
= 386 765
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 384 7477
imp 7478 89
imp 7479 104
imp 7472 7480
all 7481
all 7482
spec 681 127 1898
spec 7483 263 7484
spec 7465 5 7485
spec 7441 1 7486
+ 6832 5
= 590 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7431 7493
imp 7494 89
imp 7495 7439
* 592 1
+ 7497 5
= 7498 597
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 596 7503
imp 7504 89
imp 606 7505
all 7506
= 765 270
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 268 7512
imp 7513 89
= 400 765
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 268 7519
imp 7520 89
imp 7514 7521
all 7522
all 7523
spec 686 127 1898
spec 7524 112 7525
spec 7507 17 7526
spec 7496 5 7527
mp 547 7528 1898
mp 7414 7487 7529
spec 7496 1 7527
mp 699 7531 1898
mp 7406 7530 7532
intro 7533
intro 7534
gen 7535
gen 7536
gen 7537
gen 7538
gen 7539
mp 706 7398 7540
intro 7541
mp 268 1898 1898
intro 7543
intro 7544
mp 276 1898 7545
intro 7546
dne 7547
mp 268 1898 7548
mp 274 1898 1898
intro 7550
intro 7551
mp 276 1898 7552
intro 7553
dne 7554
spec 7409 1 1898
* 506 5
+ 7557 17
= 7558 1
subst 3728 127 270 1898 3892
= 7558 42
= 548 539
spec 66 264 1898
spec 7562 1 7563
refl 400
law 7565
subst 7561 399 269 7564 7566
subst 7559 270 127 7560 7567
mp 401 7556 7568
intro 7569
mp 7411 1898 7570
intro 7571
gen 7572
mp 273 7555 7573
intro 7574
dne 7575
mp 404 7549 7576
intro 7577
intro 7578
gen 7579
gen 7580
gen 7581
gen 7582
mp 687 7542 7583
intro 7584
imp 648 89
all 7586
+ 643 17
= 644 7588
= 3867 6520
imp 7590 1953
spec 3876 17 3877
spec 7591 643 7592
+ 4235 127
= 7594 1
+ 4223 112
+ 4235 112
= 7596 7597
imp 361 1660
imp 121 7599
spec 214 5 1898
spec 7600 1 7601
= 740 638
imp 7603 89
all 7604
imp 7605 89
= 637 848
imp 7607 89
all 7608
imp 7609 89
+ 952 112
= 7611 590
+ 4223 127
= 7613 590
imp 7614 204
imp 7612 7615
imp 7610 7616
= 1046 1022
imp 7618 89
all 7619
imp 7620 89
+ 1120 127
= 7622 597
* 848 1
+ 7624 446
= 7625 597
imp 7626 204
imp 7623 7627
imp 7621 7628
all 7629
= 2190 1222
imp 7631 89
all 7632
imp 7633 89
+ 2014 446
= 7635 765
* 1022 1
+ 7637 17
= 7638 765
imp 7639 204
imp 7636 7640
imp 7634 7641
all 7642
all 7643
= 637 1187
imp 7645 89
all 7646
imp 7647 89
+ 1223 112
= 7649 798
* 1222 1
+ 7651 17
= 7652 798
imp 7653 204
imp 7650 7654
imp 7648 7655
all 7656
all 7657
all 7658
= 644 1036
= 647 1036
imp 7661 204
imp 7660 7662
imp 642 7663
all 7664
all 7665
all 7666
all 7667
spec 656 446 1898
spec 7668 127 7669
spec 7659 17 7670
spec 7644 112 7671
spec 7630 1 7672
spec 7617 5 7673
mp 7606 7674 1898
mp 648 7675 1898
mp 645 7676 1898
mp 108 7602 7677
= 1046 848
imp 7679 89
all 7680
imp 7681 89
= 7594 590
= 7596 590
imp 7684 361
imp 7683 7685
imp 7682 7686
= 2190 1022
imp 7688 89
all 7689
imp 7690 89
+ 1120 446
= 7692 597
+ 7624 127
= 7694 597
imp 7695 204
imp 7693 7696
imp 7691 7697
all 7698
= 1023 1222
imp 7700 89
all 7701
imp 7702 89
+ 2014 590
= 7704 765
imp 7705 7640
imp 7703 7706
all 7707
all 7708
spec 7659 112 7670
spec 7709 17 7710
spec 7699 5 7711
spec 7687 1 7712
mp 642 7713 1898
mp 645 7714 1898
mp 648 7715 1898
mp 204 7678 7716
subst 4351 5 1 7717 4353
subst 3373 1 5 7718 3495
refl 7588
law 7720
subst 7598 5 1 7719 7721
= 1 7611
refl 647
law 7724
subst 7723 647 446 1898 7725
subst 3712 647 7588 7722 7726
subst 7595 446 7588 7727 1898
mp 7589 7593 7728
mp 1952 1898 7729
intro 7730
gen 7731
mp 7587 1898 7732
intro 7733
dne 7734
mp 37 1898 7735
intro 7736
gen 7737
mp 665 1898 7738
intro 7739
dne 7740
intro 7741
mp 673 1898 1898
intro 7743
intro 7744
mp 675 1898 7745
intro 7746
dne 7747
mp 673 7742 7748
intro 7749
mp 384 1898 1898
intro 7751
intro 7752
mp 675 1898 7753
intro 7754
dne 7755
mp 384 7750 7756
intro 7757
mp 676 7758 1898
intro 7759
mp 666 1898 1898
intro 7761
intro 7762
mp 668 1898 7763
intro 7764
dne 7765
mp 666 7760 7766
intro 7767
mp 661 1898 1898
intro 7769
intro 7770
mp 668 1898 7771
intro 7772
dne 7773
mp 661 7768 7774
intro 7775
mp 669 7776 1898
intro 7777
intro 7778
gen 7779
gen 7780
gen 7781
gen 7782
mp 682 7585 7783
intro 7784
s 7594
+ 7786 1
= 7787 7594
imp 7788 89
all 7789
imp 7790 89
spec 181 644 1898
+ 7611 1
= 7793 7594
imp 7794 89
all 7795
imp 7796 89
= 7787 7611
imp 7798 89
all 7799
imp 7800 89
+ 4787 446
s 7802
+ 7803 1
* 848 17
+ 7805 127
= 7804 7806
imp 7807 89
all 7808
imp 7809 89
+ 7806 1
= 7811 5
imp 7812 89
all 7813
imp 7814 89
= 7804 5
imp 7816 89
all 7817
imp 7818 89
imp 7815 7819
imp 7810 7820
* 1022 127
+ 7822 590
s 7823
+ 7824 1
= 7825 17
imp 7826 89
all 7827
imp 7828 89
= 7825 5
imp 7830 89
all 7831
imp 7832 89
imp 108 7833
imp 7829 7834
all 7835
s 644
spec 125 7837 1898
spec 7836 647 7838
spec 7821 644 7839
+ 4235 638
+ 7841 1
= 7842 7611
imp 7843 89
all 7844
imp 7845 89
= 7787 7841
imp 7847 89
all 7848
imp 7849 89
+ 4787 848
= 7804 7851
imp 7852 89
all 7853
imp 7854 89
+ 7851 1
= 7856 5
imp 7857 89
all 7858
imp 7859 89
imp 7860 7819
imp 7855 7861
+ 643 636
spec 7836 7863 7838
spec 7862 647 7864
+ 4235 636
+ 7866 1
= 7867 7841
imp 7868 89
all 7869
imp 7870 89
= 7787 7866
imp 7872 89
all 7873
imp 7874 89
+ 4787 638
= 7804 7876
imp 7877 89
all 7878
imp 7879 89
+ 7876 1
= 7881 5
imp 7882 89
all 7883
imp 7884 89
imp 7885 7819
imp 7880 7886
+ 643 380
spec 7836 7888 7838
spec 7887 7863 7889
= 7837 7888
= 7786 1
imp 7892 7819
spec 110 7837 1898
spec 7893 7888 7894
= 1 7866
addS 643 112
law 7897
refl 7888
law 7899
subst 7896 7888 7837 7898 7900
mp 7891 7895 7901
mp 7875 7890 7902
+ 4235 1
= 7904 4235
imp 7905 89
all 7906
imp 7907 89
+ 4787 1
= 7909 4787
imp 7910 89
all 7911
imp 7912 89
+ 4787 5
= 7881 7914
imp 7915 89
all 7916
imp 7917 89
imp 1915 7918
imp 7913 7919
+ 7822 1
= 7921 7822
imp 7922 89
all 7923
imp 7924 89
+ 7822 17
+ 7926 1
+ 7822 5
= 7927 7928
imp 7929 89
all 7930
imp 7931 89
imp 108 7932
imp 7925 7933
all 7934
+ 5824 1
= 7936 112
imp 7937 89
all 7938
imp 7939 89
+ 5824 17
+ 7941 1
= 7942 135
imp 7943 89
all 7944
imp 7945 89
imp 108 7946
imp 7940 7947
all 7948
all 7949
spec 144 643 1898
spec 7950 643 7951
spec 7935 380 7952
spec 7920 636 7953
spec 92 643 1898
mp 7908 7954 7955
mp 642 7956 1898
mp 7871 7903 7957
mp 7850 7865 7958
+ 952 1
= 7960 7611
imp 7961 89
all 7962
imp 7963 89
= 7842 952
imp 7965 89
all 7966
imp 7967 89
= 7856 7805
imp 7969 89
all 7970
imp 7971 89
+ 7805 1
= 7973 5
imp 7974 89
all 7975
imp 7976 89
imp 7977 7860
imp 7972 7978
+ 7822 1022
+ 7980 1
= 7981 17
imp 7982 89
all 7983
imp 7984 89
= 7981 5
imp 7986 89
all 7987
imp 7988 89
imp 108 7989
imp 7985 7990
all 7991
spec 125 7863 1898
spec 7992 646 7993
spec 7979 647 7994
* 638 168
+ 7996 1
= 7997 952
imp 7998 89
all 7999
imp 8000 89
= 7842 7996
imp 8002 89
all 8003
imp 8004 89
* 848 380
= 7856 8006
imp 8007 89
all 8008
imp 8009 89
+ 8006 1
= 8011 5
imp 8012 89
all 8013
imp 8014 89
imp 8015 7860
imp 8010 8016
* 636 6
spec 7992 8018 7993
spec 8017 646 8019
= 7863 8018
= 7841 1
imp 8022 7860
spec 110 7863 1898
spec 8023 8018 8024
= 1 7996
mulS 636 5
law 8027
refl 8018
law 8029
subst 8026 8018 7863 8028 8030
mp 8021 8025 8031
mp 8005 8020 8032
= 8011 1120
imp 8034 89
all 8035
imp 8036 89
imp 4615 8037
imp 4786 8038
= 1023 1022
imp 8040 89
all 8041
imp 8042 89
* 1022 17
+ 8044 1
= 8045 2014
imp 8046 89
all 8047
imp 8048 89
imp 108 8049
imp 8043 8050
all 8051
= 2576 112
imp 8053 89
all 8054
imp 8055 89
* 1222 17
+ 8057 1
= 8058 148
imp 8059 89
all 8060
imp 8061 89
imp 108 8062
imp 8056 8063
all 8064
all 8065
spec 157 636 1898
spec 8066 636 8067
spec 8052 6 8068
spec 8039 1 8069
mp 4782 8070 4821
mp 186 8071 1898
mp 8001 8033 8072
mp 7968 7995 8073
= 647 647
spec 7962 17 1898
mp 8075 8076 7725
intro 8077
mp 7964 8074 8078
mp 7846 7959 8079
mp 7801 7840 8080
= 647 644
= 7611 1
imp 8083 7815
spec 110 647 1898
spec 8084 644 8085
= 1 7594
refl 644
law 8088
subst 8087 644 446 1898 8089
subst 8083 446 644 8090 1898
mp 8082 8086 8091
mp 7797 8081 8092
mp 7791 7792 8093
intro 8094
imp 204 89
spec 236 1 1898
spec 235 5 8097
mp 8096 8098 1898
mp 186 8095 8099
intro 8100
dne 8101
intro 8102
intro 8103
intro 8104
gen 8105
gen 8106
gen 8107
gen 8108
gen 8109
gen 8110
mp 657 7785 8111
intro 8112
+ 5 269
= 8114 127
spec 6989 269 1898
* 5 506
+ 17 8117
= 8118 1
= 25 42
spec 15 5 1898
spec 8120 269 8121
subst 8119 270 127 7560 8122
mp 8115 8116 8123
intro 8124
mp 6991 1898 8125
intro 8126
gen 8127
mp 273 7555 8128
intro 8129
dne 8130
intro 8131
gen 8132
gen 8133
gen 8134
gen 8135
mp 635 8113 8136
intro 8137
= 7 127
imp 8139 89
all 8140
imp 8141 89
* 6 446
s 8143
* 8144 1
* 6827 17
s 8146
= 8145 8147
imp 8148 89
all 8149
imp 8150 89
imp 8142 8151
all 8152
imp 8153 89
all 8154
imp 204 450
imp 326 8156
all 8157
* 6 590
s 8159
* 8160 1
* 5420 17
s 8162
= 8161 8163
imp 8164 89
all 8165
imp 8166 89
imp 501 8167
all 8168
imp 8169 89
all 8170
imp 8171 89
imp 8158 8172
imp 441 8173
spec 520 17 1898
spec 8174 5 8175
mp 571 8176 1898
mp 578 8177 1898
+ 6832 112
= 5 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 7418 8184
imp 8185 89
imp 774 6467
imp 758 8187
all 8188
all 8189
imp 8190 89
imp 8186 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
s 7557
* 505 446
+ 8198 17
* 8197 8199
+ 446 8200
= 8201 540
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 538 8206
imp 8207 89
* 6862 112
s 8209
* 6861 597
+ 8211 127
* 8210 8212
+ 597 8213
= 8214 599
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 596 8219
imp 8220 89
imp 606 8221
imp 589 8222
all 8223
all 8224
imp 8225 89
imp 8208 8226
imp 8227 89
s 399
* 263 127
+ 8230 5
* 8229 8231
+ 127 8232
spec 8194 8233 1898
= 25 505
imp 8235 89
all 8236
imp 8237 89
imp 121 5651
spec 175 5 1898
spec 8239 263 8240
= 128 505
imp 8242 89
all 8243
imp 8244 89
= 25 127
imp 8246 89
all 8247
imp 8248 89
= 113 446
imp 8250 89
all 8251
imp 8252 89
imp 6250 121
imp 8253 8254
= 128 17
imp 8256 89
all 8257
imp 8258 89
imp 108 710
imp 8259 8260
all 8261
spec 125 5 1898
spec 8262 112 8263
spec 8255 263 8264
mp 8249 8265 1898
+ 5319 1
= 8267 505
imp 8268 89
all 8269
imp 8270 89
= 128 5319
imp 8272 89
all 8273
imp 8274 89
* 51 446
= 1671 8276
imp 8277 89
all 8278
imp 8279 89
+ 8276 1
= 8281 5
imp 8282 89
all 8283
imp 8284 89
imp 8285 6250
imp 8280 8286
= 1030 17
imp 8288 89
all 8289
imp 8290 89
imp 108 6257
imp 8291 8292
all 8293
spec 125 112 1898
spec 8294 4915 8295
spec 8287 263 8296
= 112 4915
imp 2079 6250
spec 110 112 1898
spec 8299 4915 8300
= 1 5319
spec 56 112 1898
refl 4915
law 8304
subst 8302 4915 112 8303 8305
mp 8298 8301 8306
mp 8275 8297 8307
= 128 127
imp 8309 89
all 8310
imp 8311 89
= 8281 643
imp 8313 89
all 8314
imp 8315 89
imp 6250 8316
imp 4362 8317
= 313 638
imp 8319 89
all 8320
imp 8321 89
+ 4502 1
= 8323 952
imp 8324 89
all 8325
imp 8326 89
imp 108 8327
imp 8322 8328
all 8329
= 8323 148
imp 8331 89
all 8332
imp 8333 89
imp 108 8334
imp 571 8335
all 8336
all 8337
spec 157 51 1898
spec 8338 168 8339
spec 8330 112 8340
spec 8318 112 8341
mp 4358 8342 4371
spec 92 112 1898
mp 8312 8343 8344
mp 8271 8308 8345
mp 8245 8266 8346
mp 8238 8241 8347
mp 538 1898 8348
* 1 8231
+ 8350 127
* 8351 264
+ 8352 5
= 8233 8353
spec 8203 8351 1898
s 548
* 8356 8199
+ 446 8357
* 1 8199
+ 8359 446
* 8360 506
+ 8361 17
= 8358 8362
s 7419
* 6826 590
+ 8365 5
* 8364 8366
+ 590 8367
* 1 8366
+ 8369 590
* 8370 6827
+ 8371 5
= 8368 8372
all 8373
s 7442
* 6861 17
+ 8376 5
* 8375 8377
+ 17 8378
* 1 8377
+ 8380 17
* 8381 6862
+ 8382 5
= 8379 8383
all 8384
all 8385
spec 533 263 1898
spec 8386 127 8387
spec 8374 5 8388
spec 8363 1 8389
mp 8354 8355 8390
intro 8391
mp 8205 8349 8392
intro 8393
mp 8208 1898 8394
= 7497 8213
imp 8396 89
all 8397
imp 8398 89
* 5984 1
= 8400 5
imp 8401 89
all 8402
imp 8403 89
+ 765 5
= 8405 6021
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 6020 8410
imp 8411 89
imp 8404 8412
imp 6028 8413
+ 8365 112
* 8147 8415
= 169 6030
imp 8417 89
all 8418
imp 8419 89
+ 6035 17
= 798 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
* 6030 1
= 8429 5
imp 8430 89
all 8431
imp 8432 89
+ 798 5
= 8434 8421
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8420 8439
imp 8440 89
imp 8433 8441
imp 8428 8442
all 8443
= 169 6594
imp 8445 89
all 8446
imp 8447 89
+ 6599 17
= 1036 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
* 6594 1
= 8457 5
imp 8458 89
all 8459
imp 8460 89
+ 1036 5
= 8462 8449
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8448 8467
imp 8468 89
imp 8461 8469
imp 8456 8470
all 8471
all 8472
= 1179 540
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 538 8478
imp 8479 89
+ 1179 5
= 8481 540
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 538 8486
imp 8487 89
imp 552 8488
imp 8480 8489
all 8490
all 8491
all 8492
spec 566 590 1898
spec 8493 446 8494
spec 8473 5 8495
spec 8444 1 8496
spec 8414 8416 8497
mp 606 8498 1898
= 7497 8210
imp 8500 89
all 8501
imp 8502 89
* 848 597
s 8504
* 8505 127
s 8506
= 8400 8507
imp 8508 89
all 8509
imp 8510 89
* 8507 5
= 8400 8512
imp 8513 89
all 8514
imp 8515 89
imp 8511 8516
= 8429 17
imp 8518 89
all 8519
imp 8520 89
= 8429 69
imp 8522 89
all 8523
imp 8524 89
imp 8521 8525
all 8526
spec 346 8144 1898
spec 8527 8147 8528
spec 8517 8415 8529
= 7 590
imp 8531 89
all 8532
imp 8533 89
* 6 597
s 8535
* 8536 1
= 8537 8507
imp 8538 89
all 8539
imp 8540 89
imp 8534 8541
spec 8542 5 1898
mp 589 8543 1898
mp 8503 8530 8544
mp 8399 8499 8545
intro 8546
intro 8547
gen 8548
gen 8549
mp 8225 8395 8550
intro 8551
mp 8228 8234 8552
intro 8553
mp 8196 1898 8554
intro 8555
gen 8556
mp 8155 8178 8557
intro 8558
dne 8559
intro 8560
intro 8561
intro 8562
gen 8563
gen 8564
gen 8565
gen 8566
mp 630 8138 8567
intro 8568
mp 538 1898 1898
intro 8570
intro 8571
mp 546 1898 8572
intro 8573
dne 8574
mp 538 1898 8575
mp 544 1898 1898
intro 8577
intro 8578
mp 546 1898 8579
intro 8580
dne 8581
+ 590 17
= 8583 8179
imp 8584 89
all 8585
imp 8586 89
= 7419 17
imp 8588 89
all 8589
+ 6867 127
= 1541 8591
imp 8592 89
all 8593
imp 8594 89
* 8 6827
+ 8596 112
= 8583 8597
spec 8593 8 1898
* 18 6862
+ 8600 127
= 6520 8601
* 5 6827
+ 8603 112
subst 3549 590 8604 1898 3658
* 17 6862
+ 8606 127
+ 8607 1
= 8608 8601
* 6862 5
= 1 8610
refl 7419
law 8612
subst 8611 7419 17 1898 8613
subst 4237 17 7419 8614 4245
+ 8607 8610
= 8616 1
* 127 446
* 1 8618
* 5 8618
+ 2105 112
+ 8620 8621
+ 5 8622
+ 3660 8623
+ 8619 8624
+ 1 8625
= 1 8601
= 8601 1
+ 8620 2105
+ 5 8629
+ 3660 8630
+ 8619 8631
+ 1 8632
+ 8633 112
* 446 590
* 5 8635
* 17 8635
+ 8637 2107
+ 17 8638
+ 3298 8639
+ 8636 8640
+ 5 8641
+ 8642 127
= 8643 1
+ 8632 112
+ 1 8645
+ 8641 127
+ 5 8647
= 8648 8
= 8647 1
+ 8631 112
+ 8619 8651
+ 8640 127
+ 8636 8653
+ 8636 1
= 8654 8655
= 8653 1
+ 8630 112
+ 3660 8658
+ 8639 127
+ 3298 8660
+ 3298 1
= 8661 8662
= 8660 1
+ 8629 112
+ 5 8665
+ 8638 127
+ 17 8667
= 8668 25
+ 8638 1
+ 2107 1
+ 8637 8671
= 8670 8672
* 590 597
* 112 8674
+ 8675 5
+ 8676 1
+ 8675 8
= 8677 8678
all 8679
spec 23 8620 1898
spec 8680 2105 8681
spec 8673 112 8682
refl 8666
law 8684
subst 8669 8665 8622 8683 8685
+ 8639 1
+ 17 8670
= 8687 8688
+ 112 8
= 159 8690
all 8691
spec 23 5 1898
spec 8692 8629 8693
spec 8689 112 8694
subst 8664 8666 8623 8686 8695
refl 8659
law 8697
subst 8663 8658 8623 8696 8698
+ 8640 1
+ 3298 8687
= 8700 8701
+ 3300 5
+ 8703 1
+ 3300 8
= 8704 8705
all 8706
spec 23 3660 1898
spec 8707 8630 8708
spec 8702 112 8709
subst 8657 8659 8624 8699 8710
refl 8652
law 8712
subst 8656 8651 8624 8711 8713
+ 8641 1
+ 8636 8700
= 8715 8716
* 17 8674
+ 8718 5
+ 8719 1
+ 8718 8
= 8720 8721
all 8722
spec 23 8619 1898
spec 8723 8631 8724
spec 8717 112 8725
subst 8650 8652 8625 8714 8726
refl 8646
law 8728
subst 8649 8645 8625 8727 8729
+ 8642 1
+ 5 8715
= 8731 8732
spec 23 1 1898
spec 22 8632 8734
spec 8733 112 8735
subst 8644 8646 8626 8730 8736
= 8601 3867
= 8600 1
+ 8618 446
+ 51 8740
* 13 8741
+ 5 17
+ 8635 590
+ 51 8744
* 8743 8745
= 8746 1
+ 8619 3660
+ 1 8748
+ 8749 8630
+ 8636 3298
+ 5 8751
+ 8752 8639
= 8753 1
+ 8748 8630
+ 1 8755
+ 8751 8639
+ 5 8757
= 8758 8
+ 8751 1
+ 8636 8662
= 8760 8761
spec 8723 3660 8724
spec 8762 8630 8763
refl 8756
law 8765
subst 8759 8755 8632 8764 8766
+ 8752 1
+ 5 8760
= 8768 8769
spec 22 8748 8734
spec 8770 8630 8771
subst 8754 8756 8633 8767 8772
* 1 8741
* 5 8741
+ 8774 8775
* 5 8745
* 17 8745
+ 8777 8778
= 8779 1
+ 8749 8775
+ 8752 8778
= 8782 8768
= 8778 1
* 5 51
* 5 8740
+ 8785 8786
* 17 51
* 17 8744
+ 8788 8789
= 8790 1
+ 5 8786
+ 17 8789
= 8793 25
+ 8635 1
* 17 8795
+ 8637 70
= 8796 8797
* 112 8
+ 148 335
= 8799 8800
all 8801
spec 74 5 1898
spec 8802 8618 8803
spec 8798 446 8804
refl 8792
law 8806
subst 8794 8786 8629 8805 8807
+ 1 8789
= 8790 8809
spec 53 5 1898
refl 8787
law 8812
subst 8810 8785 5 8811 8813
subst 8791 8792 8630 8808 8814
* 17 313
+ 8788 70
= 8816 8817
spec 8802 51 8803
spec 8818 8740 8819
subst 8784 8787 8630 8815 8820
refl 8781
law 8822
subst 8783 8775 8630 8821 8823
+ 1 8778
= 8779 8825
= 8777 1
* 1 8740
+ 52 8828
* 5 8744
+ 8785 8830
= 8831 1
+ 1 8828
+ 5 8830
= 8834 8
* 5 8795
+ 8636 59
= 8836 8837
spec 74 1 1898
spec 73 8618 8839
spec 8838 446 8840
refl 8833
law 8842
subst 8835 8828 8748 8841 8843
+ 1 8830
= 8831 8845
spec 53 1 1898
refl 8829
law 8848
subst 8846 52 1 8847 8849
subst 8832 8833 8749 8844 8850
* 5 313
+ 8785 59
= 8852 8853
spec 73 51 8839
spec 8854 8740 8855
subst 8827 8829 8749 8851 8856
refl 8776
law 8858
subst 8826 8774 8749 8857 8859
subst 8780 8781 8750 8824 8860
* 8743 1
+ 59 70
= 8862 8863
spec 80 1 1898
spec 79 5 8865
spec 8864 8741 8866
subst 8747 8776 8750 8861 8867
subst 8747 8750 8633 8773 8868
* 13 6827
* 8743 6862
= 8871 8862
= 6862 1
+ 8740 51
+ 8744 51
= 8875 1
+ 51 446
+ 8618 8877
+ 8635 313
+ 51 8795
= 8879 8880
+ 8674 8
+ 8674 1
+ 5 8883
= 8882 8884
all 8885
spec 34 8618 1898
spec 8886 51 8887
spec 8881 446 8888
+ 446 51
+ 8618 8890
+ 590 51
+ 8635 8892
= 8893 8795
+ 1 590
= 1030 8895
spec 15 446 1898
spec 8896 51 8897
refl 8891
law 8899
subst 8894 8890 8877 8898 8900
+ 8744 1
+ 8635 1030
= 8902 8903
+ 8674 5
+ 8905 1
= 8906 8882
all 8907
spec 23 8618 1898
spec 8908 446 8909
spec 8904 51 8910
subst 8876 8891 8878 8901 8911
subst 8876 8878 8741 8889 8912
s 8740
= 1 8875
+ 8740 0
s 8916
+ 8744 0
s 8918
= 8919 193
add0 8740
law 8921
refl 8917
law 8923
subst 8920 8916 8740 8922 8924
addS 8740 0
law 8926
subst 8876 8917 8914 8925 8927
refl 8874
law 8929
subst 8915 8874 8914 8928 8930
= 6862 193
= 6861 1
+ 51 127
* 8934 446
* 8877 590
= 8936 1
+ 446 8618
spec 8896 8618 8897
+ 8276 8618
* 51 590
+ 8941 8635
+ 1 8635
= 8942 8943
spec 56 446 1898
refl 8940
law 8946
subst 8944 8276 446 8945 8947
* 8877 1
* 446 1
+ 55 8950
= 8949 8951
+ 51 5
* 8953 1
+ 55 59
= 8954 8955
all 8956
spec 80 51 1898
spec 8957 127 8958
spec 8952 446 8959
subst 8937 8940 8938 8948 8960
subst 8937 8938 8740 8939 8961
= 6861 2098
= 638 1
+ 127 51
= 1671 3872
spec 15 127 1898
spec 8966 51 8967
= 1 8890
= 8890 1
+ 127 0
s 8971
+ 446 0
s 8973
= 8974 193
add0 127
law 8976
refl 8972
law 8978
subst 8975 8971 127 8977 8979
addS 127 0
law 8981
subst 8970 8972 636 8980 8982
refl 8965
law 8984
subst 8969 8965 636 8983 8985
subst 8964 8965 8934 8968 8986
refl 6826
law 8988
subst 8963 636 8934 8987 8989
subst 8933 8935 8740 8962 8990
refl 6827
law 8992
subst 8932 6826 8740 8991 8993
subst 8873 8914 8874 8931 8994
subst 8873 8874 8741 8913 8995
refl 8870
law 8997
subst 8872 6827 8741 8996 8998
= 8600 6867
spec 8120 1 8121
refl 8596
law 9002
subst 9000 8 13 9001 9003
subst 8739 8870 8742 8999 9004
subst 8739 8742 8633 8869 9005
refl 8597
law 9007
subst 8738 8596 8633 9006 9008
subst 8628 8634 8626 8737 9009
subst 8627 8597 8626 9010 9008
+ 8623 8749
+ 2107 127
+ 8637 9013
+ 17 9014
+ 9015 8752
= 9016 1
+ 3660 8622
+ 8619 9018
+ 1 9019
+ 5 9020
+ 3298 9014
+ 8636 9022
+ 5 9023
+ 17 9024
= 9025 1
+ 5 9019
+ 1 9027
+ 17 9023
+ 5 9029
= 9030 8
= 9029 1
+ 5 9018
+ 8619 9033
+ 17 9022
+ 8636 9035
= 9036 8655
+ 17 8662
+ 3298 25
= 9038 9039
+ 5 113
= 8690 9041
all 9042
spec 34 5 1898
spec 9043 3660 9044
spec 9040 8622 9045
refl 9034
law 9047
subst 9037 9033 8624 9046 9048
+ 17 8655
+ 8636 25
= 9050 9051
spec 9043 8619 9044
spec 9052 9018 9053
subst 9032 9034 8625 9049 9054
refl 9028
law 9056
subst 9031 9027 8625 9055 9057
spec 9043 1 9044
spec 32 9019 9059
subst 9026 9028 8626 9058 9060
+ 8622 8749
+ 5 9062
+ 9014 8752
+ 17 9064
= 9065 25
= 9064 1
+ 3660 8621
+ 8619 9068
+ 1 9069
+ 8620 9070
+ 3298 9013
+ 8636 9072
+ 5 9073
+ 8637 9074
= 9075 1
+ 8620 9069
+ 1 9077
+ 8637 9073
+ 5 9079
= 9080 8
= 9079 1
+ 8620 9068
+ 8619 9083
+ 8637 9072
+ 8636 9085
= 9086 8655
+ 8637 8662
+ 8637 1
+ 3298 9089
= 9088 9090
+ 8675 1
+ 5 9092
= 8678 9093
all 9094
spec 34 8620 1898
spec 9095 3660 9096
spec 9091 8621 9097
refl 9084
law 9099
subst 9087 9083 9018 9098 9100
+ 8637 8655
+ 8636 9089
= 9102 9103
spec 9095 8619 9096
spec 9104 9068 9105
subst 9082 9084 9019 9101 9106
refl 9078
law 9108
subst 9081 9077 9019 9107 9109
+ 8637 8
+ 5 9089
= 9111 9112
spec 9095 1 9096
spec 9113 9069 9114
subst 9076 9078 9020 9110 9115
+ 8621 8749
+ 8620 9117
+ 9013 8752
+ 8637 9119
= 9120 9089
= 9119 1
+ 3660 112
+ 8619 9123
+ 1 9124
+ 2105 9125
+ 3298 127
+ 8636 9127
+ 5 9128
+ 2107 9129
= 9130 1
+ 2105 9124
+ 1 9132
+ 2107 9128
+ 5 9134
= 9135 8
= 9134 1
+ 2105 9123
+ 8619 9138
+ 2107 9127
+ 8636 9140
= 9141 8655
+ 2107 8662
+ 3298 8671
= 9143 9144
* 112 597
+ 9146 8
+ 9146 1
+ 5 9148
= 9147 9149
all 9150
spec 34 2105 1898
spec 9151 3660 9152
spec 9145 112 9153
refl 9139
law 9155
subst 9142 9138 9068 9154 9156
+ 2107 8655
+ 8636 8671
= 9158 9159
spec 9151 8619 9152
spec 9160 9123 9161
subst 9137 9139 9069 9157 9162
refl 9133
law 9164
subst 9136 9132 9069 9163 9165
+ 2107 8
+ 5 8671
= 9167 9168
spec 9151 1 9152
spec 9169 9124 9170
subst 9131 9133 9070 9166 9171
+ 112 8749
+ 2105 9173
+ 127 8752
+ 2107 9175
= 9176 8671
= 9175 1
+ 112 8748
+ 1 9179
+ 127 8751
+ 5 9181
= 9182 8
= 9181 1
+ 112 3660
+ 8619 9185
+ 127 3298
+ 8636 9187
= 9188 8655
= 128 3867
spec 15 112 1898
spec 9190 3660 9191
refl 9186
law 9193
subst 9189 9185 9123 9192 9194
+ 127 8655
+ 8636 128
= 9196 9197
+ 446 8
+ 5 1671
= 9199 9200
all 9201
spec 34 112 1898
spec 9202 8619 9203
spec 9198 3660 9204
subst 9184 9186 9124 9195 9205
refl 9180
law 9207
subst 9183 9179 9124 9206 9208
+ 127 8
+ 5 128
= 9210 9211
spec 9202 1 9203
spec 9212 8748 9213
subst 9178 9180 9125 9209 9214
refl 9174
law 9216
subst 9177 9173 9125 9215 9217
+ 9013 1
+ 2107 128
= 9219 9220
+ 9146 5
+ 9222 1
= 9223 9147
all 9224
spec 23 2105 1898
spec 9225 112 9226
spec 9221 8749 9227
subst 9122 9174 9126 9218 9228
subst 9122 9126 9070 9172 9229
refl 9118
law 9231
subst 9121 9117 9070 9230 9232
+ 9014 1
+ 8637 9219
= 9234 9235
spec 8680 8621 8681
spec 9236 8749 9237
subst 9067 9118 9071 9233 9238
subst 9067 9071 9020 9116 9239
refl 9063
law 9241
subst 9066 9062 9020 9240 9242
+ 9015 1
+ 17 9234
= 9244 9245
spec 8692 8622 8693
spec 9246 8749 9247
subst 9017 9063 9021 9243 9248
subst 9017 9021 8626 9061 9249
+ 8623 7419
+ 9015 8610
= 9252 9244
= 8610 1
* 8741 1
* 8745 5
= 9256 1
* 8740 1
+ 55 9258
* 8744 5
+ 244 9260
= 9261 1
+ 1 9258
+ 5 9260
= 9264 8
= 9260 1
* 8618 1
+ 9267 8950
* 8635 5
+ 9269 3306
= 9270 1
+ 8619 8950
+ 8636 3306
= 9273 8655
spec 2099 1 2100
refl 9272
law 9276
subst 9274 8950 3660 9275 9277
+ 1 3306
= 9270 9279
= 9269 1
* 127 3660
* 446 3298
= 9283 1
* 1 127
* 9285 446
* 2105 1
* 5 8950
= 9287 9288
spec 86 1 1898
spec 85 127 9290
spec 9289 446 9291
* 127 1
* 9293 446
* 2118 590
= 9295 2098
= 8950 3660
spec 66 127 1898
spec 9297 1 9298
refl 9294
law 9300
subst 9296 9293 9285 9299 9301
= 1 9295
* 2118 1
* 446 59
= 9304 9305
* 3306 1
* 590 59
= 9307 9308
all 9309
spec 86 127 1898
spec 9310 1 9311
spec 9306 446 9312
subst 9303 9294 9282 9313 9301
subst 9284 9294 9286 9302 9314
subst 9284 9286 8619 9292 9315
* 127 8950
* 446 3306
= 9318 8950
refl 9317
law 9320
subst 9319 8950 3660 9275 9321
* 8635 1
* 446 2071
= 9323 9324
spec 9310 446 9311
spec 9325 1 9326
subst 9281 9317 9282 9322 9327
subst 9281 9282 8619 9316 9328
refl 9268
law 9330
subst 9280 9267 8619 9329 9331
subst 9271 9272 8748 9278 9332
* 8744 1
+ 9323 2071
= 9334 9335
* 8905 1
* 8674 1
+ 9338 59
= 9337 9339
all 9340
spec 80 8618 1898
spec 9341 446 9342
spec 9336 1 9343
subst 9266 9268 8748 9333 9344
refl 9263
law 9346
subst 9265 9258 8748 9345 9347
+ 1 9260
= 9261 9349
spec 56 1 1898
refl 9259
law 9352
subst 9350 55 1 9351 9353
subst 9262 9263 8749 9348 9354
* 8745 1
+ 55 9334
= 9356 9357
spec 8957 8740 8958
spec 9358 1 9359
subst 9257 9259 8749 9355 9360
= 8610 64
subst 9362 6827 8741 8996 8613
subst 9254 9255 8749 9361 9363
refl 9251
law 9365
subst 9253 7419 8749 9364 9366
+ 1 8610
= 8616 9368
= 8607 1
= 8607 3867
= 8606 1
= 8606 70
refl 8603
law 9374
subst 9373 6827 8741 8996 9375
subst 9372 8775 8630 8821 9376
refl 8604
law 9378
subst 9371 8603 8630 9377 9379
subst 9370 8658 8623 8696 9380
+ 8604 7419
refl 9382
law 9383
subst 9369 8604 8623 9381 9384
subst 8617 9251 9012 9367 9385
subst 8617 9012 8626 9250 9386
subst 8617 8626 8597 9011 9387
subst 8609 7419 17 8615 9388
subst 8602 8604 590 8605 9389
mp 8598 8599 9390
intro 9391
mp 8595 1898 9392
intro 9393
gen 9394
mp 8590 1898 9395
intro 9396
dne 9397
mp 8587 1898 9398
intro 9399
gen 9400
mp 543 8582 9401
intro 9402
dne 9403
mp 557 8576 9404
intro 9405
intro 9406
intro 9407
gen 9408
gen 9409
gen 9410
gen 9411
gen 9412
mp 567 8569 9413
intro 9414
+ 3540 17
* 741 9416
+ 112 9417
= 9418 1
* 5 112
* 1 9420
* 1 2090
* 112 112
* 17 9423
* 1 9424
+ 17 2090
+ 5 9426
+ 9425 9427
+ 9422 9428
+ 9421 9429
+ 64 9430
* 5 9416
+ 9432 112
* 9433 636
+ 9434 17
= 1 9435
= 9435 1
+ 9425 9426
+ 9422 9438
+ 9421 9439
+ 64 9440
+ 9441 5
* 17 127
* 5 9443
* 112 127
* 5 9445
* 127 127
* 112 9447
* 5 9448
+ 112 9445
+ 9449 9450
+ 9446 9451
+ 9444 9452
+ 2088 9453
+ 9454 17
= 9455 1
+ 9440 5
+ 64 9457
+ 9453 17
+ 2088 9459
+ 2088 1
= 9460 9461
= 9459 1
+ 9439 5
+ 9421 9464
+ 9452 17
+ 9444 9466
+ 9444 1
= 9467 9468
= 9466 1
+ 9438 5
+ 9422 9471
+ 9451 17
+ 9446 9473
+ 9446 1
= 9474 9475
= 9473 1
+ 9426 5
+ 9425 9478
+ 9450 17
+ 9449 9480
+ 9449 1
= 9481 9482
= 9480 1
+ 5 2090
+ 17 9485
+ 112 25
+ 17 113
= 9487 9488
all 9212
spec 34 17 1898
spec 9490 5 9491
spec 9489 2090 9492
+ 2090 5
+ 17 9494
+ 9445 17
+ 112 9496
= 9497 113
+ 9445 1
+ 1 9445
= 9499 9500
spec 15 2090 1898
spec 9501 5 9502
refl 9495
law 9504
subst 9498 9494 9485 9503 9505
+ 9450 1
+ 112 9499
= 9507 9508
+ 6325 1
= 9510 9210
all 9511
spec 23 17 1898
spec 9512 2090 9513
spec 9509 5 9514
subst 9484 9495 9486 9506 9515
subst 9484 9486 9427 9493 9516
refl 9479
law 9518
subst 9483 9478 9427 9517 9519
+ 9451 1
+ 9449 9507
= 9521 9522
* 446 446
* 127 9524
* 17 9525
+ 9526 5
+ 9527 1
+ 9526 8
= 9528 9529
all 9530
spec 23 9425 1898
spec 9531 9426 9532
spec 9523 5 9533
subst 9477 9479 9428 9520 9534
refl 9472
law 9536
subst 9476 9471 9428 9535 9537
+ 9452 1
+ 9446 9521
= 9539 9540
* 17 8618
+ 9542 5
+ 9543 1
+ 9542 8
= 9544 9545
all 9546
spec 23 9422 1898
spec 9547 9438 9548
spec 9541 5 9549
subst 9470 9472 9429 9538 9550
refl 9465
law 9552
subst 9469 9464 9429 9551 9553
+ 9453 1
+ 9444 9539
= 9555 9556
* 112 446
* 17 9558
+ 9559 5
+ 9560 1
+ 9559 8
= 9561 9562
all 9563
spec 23 9421 1898
spec 9564 9439 9565
spec 9557 5 9566
subst 9463 9465 9430 9554 9567
refl 9458
law 9569
subst 9462 9457 9430 9568 9570
+ 9454 1
+ 2088 9555
= 9572 9573
+ 9494 1
+ 2090 8
= 9575 9576
all 9577
spec 23 64 1898
spec 9578 9440 9579
spec 9574 5 9580
subst 9456 9458 9431 9571 9581
= 9435 42
= 9434 1
+ 9422 17
+ 64 9585
+ 51 112
* 9586 9587
+ 9446 112
+ 2088 9589
* 9590 8934
= 9591 1
+ 64 9421
+ 9593 9439
+ 2088 9444
+ 9595 1
+ 2088 9468
= 9596 9597
spec 9578 9421 9579
spec 9598 9439 9599
* 64 9587
* 9585 9587
+ 9601 9602
* 2088 8934
* 9589 8934
+ 9604 9605
= 9606 1
+ 9593 9602
+ 9595 9605
= 9609 9596
= 9605 1
+ 9422 9425
+ 9612 9426
+ 9446 9449
+ 9614 1
+ 9446 9482
= 9615 9616
spec 9547 9425 9548
spec 9617 9426 9618
* 9422 9587
* 17 9587
+ 9620 9621
* 9446 8934
* 112 8934
+ 9623 9624
= 9625 1
+ 9612 9621
+ 9614 9624
= 9628 9615
= 9624 1
+ 8788 2090
* 112 51
+ 9632 9445
= 9633 9500
spec 53 17 1898
refl 9631
law 9636
subst 9634 8788 17 9635 9637
* 112 313
+ 9632 335
= 9639 9640
* 127 8
* 127 5
+ 9643 9293
= 9642 9644
all 9645
spec 74 17 1898
spec 9646 51 9647
spec 9641 112 9648
subst 9630 9631 9426 9638 9649
refl 9627
law 9651
subst 9629 9621 9426 9650 9652
+ 1 9624
= 9625 9654
= 9623 1
* 9422 51
* 9422 112
+ 9657 9658
* 9446 51
* 9446 127
+ 9660 9661
= 9662 1
+ 9422 9658
+ 9446 9661
= 9665 9475
= 9661 1
* 2090 112
* 1 9668
* 9445 127
* 5 9670
= 9671 59
* 9445 1
* 112 9293
= 9673 9674
* 9643 1
* 127 59
= 9676 9677
all 9678
spec 86 17 1898
spec 9679 112 9680
spec 9675 112 9681
refl 9669
law 9683
subst 9672 9668 9424 9682 9684
* 9446 1
* 5 9673
= 9686 9687
spec 85 2090 9290
spec 9688 112 9689
subst 9667 9669 9425 9685 9690
refl 9664
law 9692
subst 9666 9658 9425 9691 9693
+ 1 9661
= 9662 9695
spec 53 9422 1898
refl 9659
law 9698
subst 9696 9657 9422 9697 9699
subst 9663 9664 9612 9694 9700
* 9446 313
+ 9660 9686
= 9702 9703
* 9542 8
* 9542 5
* 9542 1
+ 9706 9707
= 9705 9708
all 9709
spec 74 9422 1898
spec 9710 51 9711
spec 9704 112 9712
subst 9656 9659 9612 9701 9713
refl 9622
law 9715
subst 9655 9620 9612 9714 9716
subst 9626 9627 9613 9653 9717
* 9589 1
+ 9686 335
= 9719 9720
* 9543 1
+ 9707 59
= 9722 9723
all 9724
spec 80 9422 1898
spec 9725 17 9726
spec 9721 9587 9727
subst 9611 9622 9613 9718 9728
subst 9611 9613 9439 9619 9729
refl 9608
law 9731
subst 9610 9602 9439 9730 9732
+ 1 9605
= 9606 9734
= 9604 1
* 64 51
* 64 112
+ 9737 9738
* 2088 51
* 2088 127
+ 9740 9741
= 9742 1
+ 64 9738
+ 2088 9741
= 9745 9461
* 2088 1
* 5 70
= 9747 9748
spec 85 5 9290
spec 9749 112 9750
refl 9744
law 9752
subst 9746 9738 9421 9751 9753
+ 1 9741
= 9742 9755
spec 53 64 1898
refl 9739
law 9758
subst 9756 9737 64 9757 9759
subst 9743 9744 9593 9754 9760
* 2088 313
+ 9740 9747
= 9762 9763
* 2090 8
* 2090 5
+ 9766 2154
= 9765 9767
all 9768
spec 74 64 1898
spec 9769 51 9770
spec 9764 112 9771
subst 9736 9739 9593 9761 9772
refl 9603
law 9774
subst 9735 9601 9593 9773 9775
subst 9607 9608 9594 9733 9776
* 9590 1
+ 9747 9719
= 9778 9779
* 9494 1
+ 2154 59
= 9781 9782
all 9783
spec 80 64 1898
spec 9784 9585 9785
spec 9780 9587 9786
subst 9592 9603 9594 9777 9787
subst 9592 9594 9441 9600 9788
* 9586 380
* 9590 636
= 9791 9778
= 636 1
+ 112 51
spec 9190 51 9191
= 1 8965
= 8965 1
+ 112 0
s 9798
= 8972 193
add0 112
law 9801
refl 9799
law 9803
subst 9800 9798 112 9802 9804
addS 112 0
law 9806
subst 9797 9799 380 9805 9807
refl 9794
law 9809
subst 9796 9794 380 9808 9810
subst 9793 9794 9587 9795 9811
refl 9790
law 9813
subst 9792 380 9587 9812 9814
* 1 636
= 9434 9816
= 9433 1
+ 64 9422
+ 9819 17
+ 2088 9446
+ 9821 1
+ 2088 9475
= 9822 9823
spec 9578 9422 9579
spec 9824 17 9825
= 9433 6520
= 9432 1
* 1 9485
* 5 25
+ 2088 59
= 9830 9831
spec 73 5 8839
spec 9832 2090 9833
= 9432 59
= 9416 1
= 9416 42
= 9293 9285
spec 66 112 1898
spec 9838 17 9839
refl 523
law 9841
subst 9837 430 2090 9840 9842
subst 9836 9494 9485 9503 9843
refl 526
law 9845
subst 9835 523 9485 9844 9846
subst 9828 9829 9819 9834 9847
refl 527
law 9849
subst 9827 526 9819 9848 9850
subst 9818 9820 9586 9826 9851
refl 528
law 9853
subst 9817 527 9586 9852 9854
subst 9584 9790 9588 9815 9855
subst 9584 9588 9441 9789 9856
refl 529
law 9858
subst 9583 528 9441 9857 9859
subst 9437 9442 9431 9582 9860
subst 9436 529 9431 9861 9859
+ 9425 9485
+ 9422 9863
+ 9421 9864
+ 64 9865
+ 17 9866
+ 17 9445
+ 9449 9868
+ 9446 9869
+ 9444 9870
+ 2088 9871
+ 112 9872
= 9873 1
+ 17 9865
+ 64 9875
+ 112 9871
+ 2088 9877
= 9878 9461
= 9877 1
+ 17 9864
+ 9421 9881
+ 112 9870
+ 9444 9883
= 9884 9468
= 9883 1
+ 17 9863
+ 9422 9887
+ 112 9869
+ 9446 9889
= 9890 9475
= 9889 1
+ 9425 9486
+ 112 9868
+ 9449 9894
= 9895 9482
refl 9893
law 9897
subst 9896 9486 9427 9493 9898
+ 112 9482
+ 9449 113
= 9900 9901
spec 9490 9425 9491
spec 9902 9485 9903
subst 9892 9893 9428 9899 9904
refl 9888
law 9906
subst 9891 9887 9428 9905 9907
+ 112 9475
+ 9446 113
= 9909 9910
spec 9490 9422 9491
spec 9911 9863 9912
subst 9886 9888 9429 9908 9913
refl 9882
law 9915
subst 9885 9881 9429 9914 9916
+ 112 9468
+ 9444 113
= 9918 9919
spec 9490 9421 9491
spec 9920 9864 9921
subst 9880 9882 9430 9917 9922
refl 9876
law 9924
subst 9879 9875 9430 9923 9925
+ 112 9461
+ 2088 113
= 9927 9928
spec 9490 64 9491
spec 9929 9865 9930
subst 9874 9876 9431 9926 9931
= 9418 113
= 9417 1
+ 1 2122
+ 51 9935
* 9936 9485
* 5 127
+ 5 9938
+ 51 9939
* 9940 9868
= 9941 1
+ 9421 9612
+ 64 9943
+ 9485 9944
+ 9444 9614
+ 2088 9946
+ 9868 9947
= 9948 1
+ 9425 2090
+ 9422 9950
+ 9421 9951
+ 64 9952
+ 5 9953
+ 9449 9445
+ 9446 9955
+ 9444 9956
+ 2088 9957
+ 17 9958
= 9959 1
+ 5 9952
+ 64 9961
+ 17 9957
+ 2088 9963
= 9964 9461
= 9963 1
+ 5 9951
+ 9421 9967
+ 17 9956
+ 9444 9969
= 9970 9468
= 9969 1
+ 5 9950
+ 9422 9973
+ 17 9955
+ 9446 9975
= 9976 9475
+ 17 9482
+ 9449 25
= 9978 9979
spec 9043 9425 9044
spec 9980 2090 9981
refl 9974
law 9983
subst 9977 9973 9863 9982 9984
+ 17 9475
+ 9446 25
= 9986 9987
spec 9043 9422 9044
spec 9988 9950 9989
subst 9972 9974 9864 9985 9990
refl 9968
law 9992
subst 9971 9967 9864 9991 9993
+ 17 9468
+ 9444 25
= 9995 9996
spec 9043 9421 9044
spec 9997 9951 9998
subst 9966 9968 9865 9994 9999
refl 9962
law 10001
subst 9965 9961 9865 10000 10002
+ 17 9461
+ 2088 25
= 10004 10005
spec 9043 64 9044
spec 10006 9952 10007
subst 9960 9962 9866 10003 10008
+ 2090 9944
+ 5 10010
+ 9445 9947
+ 17 10012
= 10013 25
= 10012 1
+ 2090 9943
+ 64 10016
+ 9445 9946
+ 2088 10018
= 10019 9461
= 10018 1
+ 2090 9612
+ 9421 10022
+ 9445 9614
+ 9444 10024
= 10025 9468
= 10024 1
+ 2090 9425
+ 9422 10028
+ 9445 9449
+ 9446 10030
= 10031 9475
spec 9501 9425 9502
refl 10029
law 10034
subst 10032 10028 9950 10033 10035
+ 9445 9475
+ 9446 9499
= 10037 10038
+ 8618 8
+ 8618 1
+ 5 10041
= 10040 10042
all 10043
spec 34 2090 1898
spec 10044 9422 10045
spec 10039 9425 10046
subst 10027 10029 9951 10036 10047
refl 10023
law 10049
subst 10026 10022 9951 10048 10050
+ 9445 9468
+ 9444 9499
= 10052 10053
spec 10044 9421 10045
spec 10054 9612 10055
subst 10021 10023 9952 10051 10056
refl 10017
law 10058
subst 10020 10016 9952 10057 10059
+ 9445 9461
+ 2088 9499
= 10061 10062
spec 10044 64 10045
spec 10063 9943 10064
subst 10015 10017 9953 10060 10065
refl 10011
law 10067
subst 10014 10010 9953 10066 10068
+ 9868 1
+ 17 9499
= 10070 10071
spec 8692 2090 8693
spec 10072 9944 10073
subst 9949 10011 9954 10069 10074
subst 9949 9954 9866 10009 10075
* 51 9485
* 9935 9485
+ 10077 10078
* 51 9868
* 9939 9868
+ 10080 10081
= 10082 1
+ 9485 10078
+ 9868 10081
= 10085 10070
= 10081 1
+ 9421 9425
+ 9819 10088
+ 9444 9449
+ 9821 10090
= 10091 1
+ 9422 10088
+ 64 10093
+ 9446 10090
+ 2088 10095
= 10096 9461
+ 9446 9468
+ 9444 9475
= 10098 10099
+ 9542 1
+ 5 10101
= 9545 10102
all 10103
spec 34 9422 1898
spec 10104 9421 10105
spec 10100 9425 10106
refl 10094
law 10108
subst 10097 10093 9943 10107 10109
spec 9824 10088 9825
subst 10092 10094 9944 10110 10111
* 2122 9485
+ 9829 10113
* 5 9868
* 9938 9868
+ 10115 10116
= 10117 1
+ 9819 10113
+ 9821 10116
= 10120 9822
= 10116 1
* 2122 5
* 2122 2090
+ 10123 10124
* 9938 17
* 9938 9445
+ 10126 10127
= 10128 1
+ 9421 10124
+ 9444 10127
= 10131 9468
= 10127 1
* 112 2090
* 1 10134
* 127 9445
* 5 10136
= 10137 59
= 10136 1
* 430 112
* 3540 127
= 10141 9285
refl 10140
law 10143
subst 10142 430 2090 9840 10144
= 1 10141
* 3540 1
* 127 335
= 10147 10148
all 9306
spec 86 112 1898
spec 10150 17 10151
spec 10149 112 10152
subst 10146 10140 10134 10153 10144
subst 10139 10140 9668 10145 10154
subst 10139 9668 9424 9682 10155
refl 10135
law 10157
subst 10138 10134 9424 10156 10158
* 9938 1
* 5 9293
= 10160 10161
spec 85 112 9290
spec 10162 2090 10163
subst 10133 10135 9425 10159 10164
refl 10130
law 10166
subst 10132 10124 9425 10165 10167
+ 1 10127
= 10128 10169
= 10126 1
* 1 148
* 5 146
= 10173 59
spec 9838 5 9839
refl 10172
law 10176
subst 10174 148 9420 10175 10177
spec 10162 5 10163
subst 10171 10172 9421 10178 10179
refl 10125
law 10181
subst 10170 10123 9421 10180 10182
subst 10129 10130 10088 10168 10183
* 9938 25
+ 10126 10160
= 10185 10186
* 2083 8
* 2083 5
* 2083 1
+ 10189 10190
= 10188 10191
all 10192
spec 74 2122 1898
spec 10193 5 10194
spec 10187 2090 10195
subst 10122 10125 10088 10184 10196
refl 10119
law 10198
subst 10121 10113 10088 10197 10199
+ 1 10116
= 10117 10201
refl 10114
law 10203
subst 10202 9829 9819 9834 10204
subst 10118 10119 10089 10200 10205
* 9939 1
+ 59 10160
= 10207 10208
spec 79 2122 8865
spec 10209 9485 10210
subst 10087 10114 10089 10206 10211
subst 10087 10089 9944 10112 10212
refl 10084
law 10214
subst 10086 10078 9944 10213 10215
+ 1 10081
= 10082 10217
= 10080 1
* 51 2090
+ 244 10220
* 51 9445
+ 4502 10222
= 10223 1
+ 5 10220
+ 17 10222
= 10226 25
spec 56 2090 1898
refl 10225
law 10229
subst 10227 10220 2090 10228 10230
+ 1 10222
= 10223 10232
spec 56 5 1898
refl 10221
law 10235
subst 10233 244 5 10234 10236
subst 10224 10225 9485 10231 10237
* 51 25
+ 4502 55
= 10239 10240
* 51 8
+ 244 55
= 10242 10243
all 10244
spec 74 51 1898
spec 10245 5 10246
spec 10241 2090 10247
subst 10219 10221 9485 10238 10248
refl 10079
law 10250
subst 10218 10077 9485 10249 10251
subst 10083 10084 9945 10216 10252
* 9940 1
+ 55 10207
= 10254 10255
spec 8957 9935 8958
spec 10256 9485 10257
subst 9942 10079 9945 10253 10258
subst 9942 9945 9866 10076 10259
* 9936 523
* 9940 9416
= 10262 10254
refl 10261
law 10264
subst 10263 523 9485 9844 10265
* 1 9416
= 9417 10267
= 741 1
+ 9935 51
+ 9939 51
= 10271 1
+ 51 2122
+ 1 10273
+ 5 313
+ 51 8
= 10275 10276
spec 34 1 1898
spec 33 51 10278
spec 10277 2122 10279
+ 2122 51
+ 1 10281
+ 9938 51
+ 5 10283
= 10284 8
+ 9938 1
+ 1 9938
= 10286 10287
spec 15 2122 1898
spec 10288 51 10289
refl 10282
law 10291
subst 10285 10281 10273 10290 10292
+ 9939 1
+ 5 10286
= 10294 10295
spec 22 2122 8734
spec 10296 51 10297
subst 10272 10282 10274 10293 10298
subst 10272 10274 9936 10280 10299
s 9935
= 1 10271
+ 9935 0
s 10303
+ 9939 0
s 10305
= 10306 193
add0 9935
law 10308
refl 10304
law 10310
subst 10307 10303 9935 10309 10311
addS 9935 0
law 10313
subst 10272 10304 10301 10312 10314
refl 10270
law 10316
subst 10302 10270 10301 10315 10317
= 741 193
= 643 1
* 9587 1
* 8934 5
= 10322 1
+ 55 335
+ 244 9643
= 10325 1
+ 1 335
+ 5 9643
= 10328 8
spec 9838 1 9839
refl 10327
law 10331
subst 10329 335 2122 10330 10332
+ 1 9643
= 10325 10334
refl 10324
law 10336
subst 10335 55 1 9351 10337
subst 10326 10327 9935 10333 10338
* 8934 1
+ 55 9293
= 10340 10341
spec 8957 112 8958
spec 10342 1 10343
subst 10323 10324 9935 10339 10344
= 643 64
refl 385
law 10347
subst 10346 380 9587 9812 10348
subst 10320 10321 9935 10345 10349
refl 522
law 10351
subst 10319 385 9935 10350 10352
subst 10269 10301 10270 10318 10353
subst 10269 10270 9936 10300 10354
refl 524
law 10356
subst 10268 522 9936 10355 10357
subst 9934 10261 9937 10266 10358
subst 9934 9937 9866 10260 10359
refl 525
law 10361
subst 9933 524 9866 10360 10362
subst 9419 9867 9431 9932 10363
subst 9419 9431 529 9862 10364
gen 10365
gen 10366
gen 10367
gen 10368
mp 534 9415 10369
intro 10370
imp 501 8151
all 10372
imp 10373 89
all 10374
imp 10375 89
imp 204 10376
all 10377
spec 10377 1 1898
spec 92 1 1898
mp 92 10379 10380
intro 10381
imp 384 8151
all 10383
imp 10384 89
all 10385
imp 10386 89
imp 234 10387
imp 10377 10388
all 10389
= 7 0
imp 10391 89
all 10392
imp 10393 89
imp 10394 512
all 10395
imp 10396 89
all 10397
imp 10398 89
imp 97 10399
ind 10377
* 6 112
s 10402
* 10403 1
* 264 0
s 10405
= 10404 10406
imp 10407 89
all 10408
imp 10409 89
imp 10394 10410
all 10411
spec 10397 0 1898
spec 181 1 1898
imp 97 186
imp 262 10415
imp 108 4615
imp 1267 10417
all 10418
spec 125 193 1898
spec 10419 0 10420
spec 10416 1 10421
mp 10394 10422 1898
spec 97 1 1898
mp 97 10423 10424
mp 180 10414 10425
intro 10426
dne 10427
intro 10428
gen 10429
mp 10412 10413 10430
intro 10431
intro 10432
mp 10400 10401 10433
spec 7378 5 7379
mp 102 10435 7381
mp 234 10436 1898
mp 204 1898 10437
= 7 636
imp 10439 89
all 10440
imp 10441 89
* 6862 17
s 10443
= 8161 10444
imp 10445 89
all 10446
imp 10447 89
imp 10442 10448
all 10449
imp 10450 89
all 10451
imp 10452 89
* 462 5
= 10454 8364
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
= 113 112
imp 10461 89
all 10462
imp 10463 89
* 592 5
= 10465 8375
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 8142 10472
imp 8312 10473
imp 6860 10474
imp 6853 10475
imp 6405 6910
imp 326 10477
all 10478
* 760 5
s 8400
= 10480 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 234 10488
imp 6991 10489
imp 10479 10490
imp 6906 10491
all 10492
= 313 597
imp 10494 89
all 10495
imp 10496 89
= 59 765
imp 10498 89
all 10499
imp 10500 89
imp 445 10501
imp 326 10502
all 10503
* 793 5
* 6104 1
s 10506
= 10505 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 234 10514
imp 457 10515
imp 10504 10516
imp 10497 10517
all 10518
all 10519
spec 478 112 1898
spec 10520 17 10521
spec 10493 17 10522
spec 10476 5 10523
mp 441 10524 1898
mp 453 10525 1898
spec 92 17 1898
mp 10464 10526 10527
mp 815 10528 1898
= 7 638
imp 10530 89
all 10531
imp 10532 89
* 8505 17
s 10534
= 8537 10535
imp 10536 89
all 10537
imp 10538 89
imp 10533 10539
all 10540
imp 10541 89
all 10542
imp 10543 89
= 7 848
imp 10545 89
all 10546
imp 10547 89
* 7131 1
* 7162 17
s 10550
= 10549 10551
imp 10552 89
all 10553
imp 10554 89
imp 10548 10555
all 10556
imp 10557 89
all 10558
imp 10559 89
* 127 10535
+ 10561 17
* 8505 10562
s 10563
= 8537 10564
imp 10565 89
all 10566
imp 10567 89
imp 10533 10568
all 10569
* 17 8364
+ 10571 1
spec 10558 10572 1898
* 793 1
= 10574 5
imp 10575 89
all 10576
imp 10577 89
s 8610
* 8210 10579
* 112 10579
+ 10581 5
* 6862 10582
s 10583
= 1 10564
* 8505 1
s 10586
* 127 10587
+ 10588 1
* 8505 10589
s 10590
* 8507 10587
= 10591 10592
* 7162 1
s 10594
* 5 10595
+ 10596 1
* 7162 10597
s 10598
* 7162 5
s 10600
* 10601 10595
= 10599 10602
all 10603
spec 489 6862 1898
spec 10604 112 10605
spec 10593 5 10606
refl 10584
law 10608
subst 10585 10584 10580 10607 10609
= 1 127
imp 10611 89
* 8507 10535
= 8537 10613
imp 10614 89
all 10615
imp 10616 89
* 7162 446
s 10618
= 10574 10619
imp 10620 89
all 10621
imp 10622 89
* 10619 5
= 10574 10624
imp 10625 89
all 10626
imp 10627 89
imp 10623 10628
= 8457 17
imp 10630 89
all 10631
imp 10632 89
= 8457 69
imp 10634 89
all 10635
imp 10636 89
imp 10633 10637
all 10638
* 193 590
s 10640
spec 346 10641 1898
spec 10639 8210 10642
spec 10629 10579 10643
= 7 446
imp 10645 89
all 10646
imp 10647 89
= 10549 10619
imp 10649 89
all 10650
imp 10651 89
imp 8534 10652
spec 10653 1 1898
spec 210 1 1898
spec 209 127 10655
spec 349 1 1898
spec 348 127 10657
mp 10533 10658 1898
mp 1920 10656 10659
mp 10612 10660 1898
mp 10648 10654 10661
mp 8541 10644 10662
mp 10617 1898 10663
intro 10664
* 7162 112
s 10666
* 10619 10667
= 10549 10668
imp 10669 89
all 10670
imp 10671 89
subst 3373 1 127 1898 3495
* 848 765
s 10674
* 10675 1
= 10676 5
imp 10677 89
all 10678
imp 10679 89
* 10579 8210
= 1 10613
* 8507 1
* 1 8507
= 10683 10684
spec 66 8210 1898
spec 10685 10579 10686
refl 10580
law 10688
subst 10682 10580 10681 10687 10689
* 6074 1
= 10691 10535
imp 10692 89
all 10693
imp 10694 89
= 10676 10667
imp 10696 89
all 10697
imp 10698 89
* 10667 5
= 10676 10700
imp 10701 89
all 10702
imp 10703 89
imp 10699 10704
* 1022 798
s 10706
* 10707 1
= 10708 17
imp 10709 89
all 10710
imp 10711 89
= 10708 69
imp 10713 89
all 10714
imp 10715 89
imp 10712 10716
all 10717
spec 346 6045 1898
spec 10718 10579 10719
spec 10705 8210 10720
* 6045 17
= 10722 10579
spec 10693 17 1898
mp 10723 10724 1898
intro 10725
mp 10695 10721 10726
subst 10680 10681 10580 10690 10727
subst 10672 127 1 10673 10728
mp 10617 1898 10729
intro 10730
mp 10612 10665 10731
intro 10732
dne 10733
subst 10578 10580 10584 10610 10734
intro 10735
gen 10736
mp 10570 10573 10737
intro 10738
mp 10560 1898 10739
intro 10740
gen 10741
mp 10457 1898 10742
intro 10743
dne 10744
mp 10544 1898 10745
intro 10746
gen 10747
mp 10460 10529 10748
intro 10749
dne 10750
mp 10453 1898 10751
intro 10752
gen 10753
mp 10375 10438 10754
intro 10755
dne 10756
intro 10757
intro 10758
gen 10759
mp 10390 10434 10760
mp 10378 10382 10761
intro 10762
intro 10763
gen 10764
gen 10765
mp 521 10371 10766
intro 10767
s 148
* 17 10769
+ 10770 5
* 112 10771
s 10772
= 10773 1
* 17 17
* 5 10775
* 1 10776
* 1 17
+ 10778 2088
+ 10777 10779
+ 51 10780
s 430
* 10782 10769
= 1 10783
= 10783 1
+ 51 2088
+ 51 10778
* 10786 10787
+ 51 2090
+ 51 9420
* 10789 10790
= 10791 1
+ 10777 2088
+ 10787 10793
* 5 9424
+ 10795 2090
+ 10790 10796
= 10797 1
+ 10778 10793
+ 51 10799
+ 9420 10796
+ 51 10801
= 10802 313
+ 10795 1
+ 9420 10804
+ 9420 1
+ 10795 10806
= 10805 10807
+ 9443 8
+ 9443 1
+ 5 10810
= 10809 10811
all 10812
spec 34 10778 1898
spec 10813 10777 10814
spec 10808 2088 10815
refl 10800
law 10817
subst 10803 10799 10780 10816 10818
+ 10790 1
+ 51 10806
= 10820 10821
+ 8953 1
= 10823 10276
all 10824
spec 23 51 1898
spec 10825 10778 10826
spec 10822 10793 10827
subst 10798 10800 10781 10819 10828
* 51 10787
* 2088 10787
+ 10830 10831
* 51 10790
* 2090 10790
+ 10833 10834
= 10835 1
+ 10787 10831
+ 10790 10834
= 10838 10820
= 10834 1
+ 2088 10777
+ 2090 1
+ 1 2090
= 10842 10843
spec 15 2088 1898
spec 10844 10777 10845
* 2088 10778
+ 9740 10847
* 2090 51
* 2090 9420
+ 10849 10850
= 10851 1
+ 2088 10847
+ 2090 10850
= 10854 10842
= 10850 1
* 1 10775
* 5 10857
* 5 9423
* 17 10859
= 10860 1
* 64 10775
spec 9749 10775 9750
* 59 10775
* 69 9423
* 1 9423
= 10865 10866
= 70 10778
spec 66 5 1898
spec 10868 1 10869
refl 10864
law 10871
subst 10867 59 64 10870 10872
= 1 10865
spec 2114 1 2115
spec 84 10775 10875
subst 10874 10864 10858 10876 10872
subst 10861 10864 10862 10873 10877
subst 10861 10862 10777 10863 10878
* 17 10778
* 5 10880
* 112 9420
* 17 10882
= 10883 70
= 10882 1
* 10778 17
* 9420 1
* 5 335
= 10887 10888
spec 85 17 9290
spec 10889 17 10890
* 70 17
* 148 112
= 10893 2122
spec 2145 1 2146
refl 10892
law 10896
subst 10894 70 10778 10895 10897
= 1 10893
spec 9679 1 9680
spec 2113 17 10900
subst 10899 10892 10880 10901 10897
subst 10885 10892 10886 10898 10902
subst 10885 10886 10857 10891 10903
refl 10881
law 10905
subst 10884 10880 10857 10904 10906
spec 2156 10778 2157
subst 10856 10881 10858 10907 10908
subst 10856 10858 10777 10879 10909
refl 10853
law 10911
subst 10855 10847 10777 10910 10912
+ 1 10850
= 10851 10914
spec 53 2088 1898
refl 10848
law 10917
subst 10915 9740 2088 10916 10918
subst 10852 10853 10841 10913 10919
* 2090 313
+ 10849 2154
= 10921 10922
* 9445 8
* 9445 5
+ 10925 9673
= 10924 10926
all 10927
spec 74 2088 1898
spec 10928 51 10929
spec 10923 10778 10930
subst 10840 10848 10841 10920 10931
subst 10840 10841 10793 10846 10932
refl 10837
law 10934
subst 10839 10831 10793 10933 10935
+ 1 10834
= 10835 10937
= 10833 1
* 51 51
* 51 10778
+ 10940 10941
* 51 9420
+ 10940 10943
= 10944 1
+ 51 10941
+ 51 10943
= 10947 313
spec 56 10778 1898
refl 10946
law 10950
subst 10948 10941 10778 10949 10951
+ 1 10943
= 10944 10953
spec 56 51 1898
refl 10942
law 10956
subst 10954 10940 51 10955 10957
subst 10945 10946 10787 10952 10958
* 51 313
+ 10940 55
= 10960 10961
spec 10245 51 10246
spec 10962 10778 10963
subst 10939 10942 10787 10959 10964
refl 10832
law 10966
subst 10938 10830 10787 10965 10967
subst 10836 10837 10794 10936 10968
* 10789 1
+ 55 2154
= 10970 10971
spec 8957 2088 8958
spec 10972 10787 10973
subst 10792 10832 10794 10969 10974
subst 10792 10794 10781 10829 10975
* 10786 480
* 10789 10769
= 10978 10970
= 10769 1
+ 10778 51
+ 1 9420
= 10806 10982
spec 15 10778 1898
spec 10983 51 10984
s 10778
+ 9420 51
= 1 10987
= 10987 1
+ 10778 0
s 10990
+ 9420 0
s 10992
= 10993 193
add0 10778
law 10995
refl 10991
law 10997
subst 10994 10990 10778 10996 10998
addS 10778 0
law 11000
subst 10989 10991 10986 10999 11001
refl 10981
law 11003
subst 10988 10981 10986 11002 11004
= 10769 193
refl 480
law 11007
subst 11006 70 10778 10895 11008
subst 10980 10986 10981 11005 11009
subst 10980 10981 10787 10985 11010
refl 10977
law 11012
subst 10979 480 10787 11011 11013
* 1 10769
= 10783 11015
= 10782 1
+ 2088 51
spec 10844 51 10845
s 2088
+ 2090 51
= 1 11021
= 11021 1
+ 2088 0
s 11024
+ 2090 0
s 11026
= 11027 193
add0 2088
law 11029
refl 11025
law 11031
subst 11028 11024 2088 11030 11032
addS 2088 0
law 11034
subst 11023 11025 11020 11033 11035
refl 11018
law 11037
subst 11022 11018 11020 11036 11038
= 10782 193
refl 485
law 11041
subst 11040 69 2088 2147 11042
subst 11017 11020 11018 11039 11043
subst 11017 11018 10786 11019 11044
refl 486
law 11046
subst 11016 485 10786 11045 11047
subst 10785 10977 10788 11014 11048
subst 10785 10788 10781 10976 11049
subst 10784 486 10781 11050 11047
+ 10780 51
+ 9420 2090
+ 10795 11053
+ 11054 51
= 11055 1
+ 51 10779
+ 10777 11057
+ 10795 313
+ 51 10804
= 11059 11060
* 17 9448
+ 11062 8
+ 11062 1
+ 5 11064
= 11063 11065
all 11066
spec 34 10777 1898
spec 11067 51 11068
spec 11061 10779 11069
+ 10779 51
+ 10777 11071
+ 11053 51
+ 10795 11073
= 11074 10804
= 11073 1
+ 10778 10786
+ 9420 313
= 11078 10821
spec 10813 51 10814
spec 11079 2088 11080
+ 10778 11018
+ 9420 11021
= 11083 10806
refl 11082
law 11085
subst 11084 11018 10786 11019 11086
+ 11053 1
+ 9420 10842
= 11088 11089
+ 9443 5
+ 11091 1
= 11092 10809
all 11093
spec 23 10778 1898
spec 11094 2088 11095
spec 11090 51 11096
subst 11076 11082 11077 11087 11097
subst 11076 11077 11057 11081 11098
refl 11072
law 11100
subst 11075 11071 11057 11099 11101
+ 11054 1
+ 10795 11088
= 11103 11104
+ 11062 5
+ 11106 1
= 11107 11063
all 11108
spec 23 10777 1898
spec 11109 10779 11110
spec 11105 51 11111
subst 11056 11072 11058 11102 11112
subst 11056 11058 10781 11070 11113
s 10780
= 1 11055
+ 10780 0
s 11117
+ 11054 0
s 11119
= 11120 193
add0 10780
law 11122
refl 11118
law 11124
subst 11121 11117 10780 11123 11125
addS 10780 0
law 11127
subst 11056 11118 11115 11126 11128
refl 11052
law 11130
subst 11116 11052 11115 11129 11131
= 10773 193
= 10772 1
* 1 2088
+ 11135 5
+ 1 11136
* 17 11137
* 5 2090
+ 11139 17
+ 5 11140
* 112 11141
= 11142 1
* 17 11136
+ 70 11144
* 112 11140
+ 148 11146
= 11147 1
+ 10778 11144
+ 9420 11146
= 11150 10806
= 11146 1
* 17 11135
+ 11153 69
* 112 11139
+ 11155 430
= 11156 1
+ 10777 69
+ 10795 430
= 11159 10804
refl 11158
law 11161
subst 11160 69 2088 2147 11162
+ 1 430
= 11156 11164
= 11155 1
* 17 2088
* 1 11167
* 5 10134
= 11169 59
= 10134 1
* 2088 17
spec 2156 17 2157
* 69 17
= 10140 2122
refl 11174
law 11176
subst 11175 69 2088 2147 11177
= 1 10140
* 430 1
* 112 70
= 11180 11181
spec 9679 5 9680
spec 11182 17 11183
subst 11179 11174 11167 11184 11177
subst 11171 11174 11172 11178 11185
subst 11171 11172 10776 11173 11186
refl 11168
law 11188
subst 11170 11167 10776 11187 11189
* 10778 2088
spec 10889 2088 10890
* 70 2088
* 148 2090
= 11194 9422
refl 11193
law 11196
subst 11195 70 10778 10895 11197
= 1 11194
spec 2113 2088 10900
subst 11199 11193 11153 11200 11197
subst 11166 11193 11191 11198 11201
subst 11166 11191 11168 11192 11202
subst 11166 11168 10777 11190 11203
refl 11154
law 11205
subst 11165 11153 10777 11204 11206
subst 11157 11158 10793 11163 11207
+ 11139 1
* 112 11209
+ 11155 335
= 11210 11211
spec 9646 11135 9647
spec 11212 5 11213
subst 11152 11154 10793 11208 11214
refl 11149
law 11216
subst 11151 11144 10793 11215 11217
+ 1 11146
= 11147 11219
refl 11145
law 11221
subst 11220 70 10778 10895 11222
subst 11148 11149 10799 11218 11223
spec 9646 1 9647
spec 8801 11136 11225
subst 11143 11145 10799 11224 11226
subst 11143 10799 10780 10816 11227
= 10772 335
= 10771 1
+ 11136 1
+ 11140 5
= 11232 1
+ 11135 13
+ 11139 8
+ 5 11209
= 11235 11236
* 17 9445
+ 11238 8
+ 11238 1
+ 5 11240
= 11239 11241
all 11242
spec 34 11135 1898
spec 11243 1 11244
spec 11237 5 11245
+ 11135 8
+ 11139 18
= 11248 11209
refl 11247
law 11250
subst 11249 8 13 9001 11251
+ 11140 1
+ 11139 25
= 11253 11254
+ 11238 5
+ 11256 1
= 11257 11239
all 11258
spec 23 11135 1898
spec 11259 5 11260
spec 11255 1 11261
subst 11233 11247 11234 11252 11262
subst 11233 11234 11137 11246 11263
= 10771 13
= 10770 1
* 5 10787
* 17 10790
= 11268 1
+ 5 11135
spec 8120 11135 8121
* 5 10778
+ 8785 11272
* 17 9420
+ 8788 11274
= 11275 1
+ 5 11272
+ 17 11274
= 11278 25
= 11274 1
* 64 17
spec 9749 17 9750
* 59 17
* 69 112
= 11284 2122
refl 11283
law 11286
subst 11285 59 64 10870 11287
= 1 11284
spec 84 17 10875
subst 11289 11283 11272 11290 11287
subst 11280 11283 11281 11288 11291
subst 11280 11281 11135 11282 11292
refl 11277
law 11294
subst 11279 11272 11135 11293 11295
+ 1 11274
= 11275 11297
refl 11273
law 11299
subst 11298 8785 5 8811 11300
subst 11276 11277 11270 11296 11301
spec 8818 10778 8819
subst 11269 11273 11270 11302 11303
subst 11269 11270 11136 11271 11304
= 10770 70
refl 481
law 11307
subst 11306 480 10787 11011 11308
subst 11266 11267 11136 11305 11309
refl 482
law 11311
subst 11265 481 11136 11310 11312
subst 11230 11231 11137 11264 11313
refl 483
law 11315
subst 11229 482 11137 11314 11316
subst 11134 11138 10780 11228 11317
refl 484
law 11319
subst 11133 483 10780 11318 11320
subst 10774 11115 11052 11132 11321
subst 10774 11052 10781 11114 11322
subst 10774 10781 486 11051 11323
gen 11324
gen 11325
gen 11326
mp 490 10768 11327
intro 11328
* 5420 5
* 6045 1
s 11331
= 11330 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 58 446
imp 11340 89
all 11341
spec 6859 193 1898
spec 317 1 1898
mp 317 11343 11344
imp 710 186
imp 6706 11346
spec 10419 17 10420
spec 11347 112 11348
+ 193 5
= 11350 17
spec 499 5 1898
+ 6 17
= 11353 1
+ 51 13
+ 168 5
= 1 11356
= 11356 1
+ 51 17
+ 11359 5
= 11360 1
+ 51 18
= 11362 313
refl 10276
law 11364
subst 11363 8 13 9001 11365
+ 11359 1
+ 51 25
= 11367 11368
spec 10825 5 10826
spec 11369 1 11370
subst 11361 10276 11355 11366 11371
= 11356 13
= 168 1
+ 5 51
spec 8120 51 8121
+ 17 51
= 1 11377
= 11377 1
+ 5 0
s 11380
+ 17 0
s 11382
= 11383 193
add0 5
law 11385
refl 11381
law 11387
subst 11384 11380 5 11386 11388
addS 5 0
law 11390
subst 11379 11381 6 11389 11391
refl 11375
law 11393
subst 11378 11375 6 11392 11394
subst 11374 11375 8953 11376 11395
refl 7
law 11397
subst 11373 6 8953 11396 11398
subst 11358 10823 11355 11372 11399
subst 11357 7 11355 11400 11398
+ 313 5
spec 10825 1 10826
spec 10824 5 11403
= 11353 42
= 6 1
+ 1 51
spec 15 1 1898
spec 14 51 11408
= 1 11375
= 11375 1
+ 1 0
s 11412
= 11381 193
add0 1
law 11415
refl 11413
law 11417
subst 11414 11412 1 11416 11418
addS 1 0
law 11420
subst 11411 11413 193 11419 11421
refl 11407
law 11423
subst 11410 11407 193 11422 11424
subst 11406 11407 313 11409 11425
refl 11350
law 11427
subst 11405 193 313 11426 11428
subst 11354 11402 11355 11404 11429
subst 11354 11355 7 11401 11430
subst 11354 7 17 1898 11431
mp 11351 11352 11432
intro 11433
mp 501 11349 11434
mp 1311 11435 1898
mp 8142 11345 11436
* 7013 5
s 10691
= 11438 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
* 5420 1
* 5419 5419
* 5419 11448
s 11449
= 11447 11450
imp 11451 89
all 11452
= 313 5419
imp 11454 89
all 11455
imp 11456 89
spec 428 458 1898
spec 4368 446 4369
mp 4358 11459 4371
mp 6906 11460 1898
mp 11457 11458 11461
* 638 765
s 11463
* 11464 5
s 10676
= 11465 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
* 636 17
* 636 7012
* 11474 11475
+ 11476 5
* 7013 11477
= 11478 11439
imp 11479 89
all 11480
imp 11481 89
* 380 5419
* 3838 11483
+ 11484 1
spec 11471 11485 1898
* 5420 11485
* 6045 11484
s 11488
= 11487 11489
spec 11480 11484 1898
= 11478 1
* 5420 11484
+ 11493 11447
* 7013 11476
+ 11495 11438
= 11496 1
+ 11493 11450
* 7012 7012
* 7012 11499
s 11500
+ 11495 11501
= 11502 1
* 591 11484
s 11504
+ 11493 11505
* 5983 11476
s 11507
+ 11495 11508
= 11509 1
+ 5420 591
* 11511 11484
s 11512
+ 7013 5983
* 11514 11476
s 11515
* 1 11476
s 11517
= 11516 11518
= 1 6074
= 6074 1
+ 380 168
* 11522 590
s 11523
+ 636 380
* 11525 597
s 11526
= 11527 1
+ 5419 591
s 11529
= 1 11514
+ 7013 1
+ 7012 1
s 11533
= 11532 11534
spec 11 5419 1898
spec 11535 591 11536
refl 11511
law 11538
subst 11531 11511 11530 11537 11539
= 11527 193
* 11525 1
+ 646 385
= 11542 11543
+ 638 5
* 11545 1
+ 4223 59
= 11546 11547
all 11548
spec 80 380 1898
spec 11549 168 11550
spec 11544 590 11551
refl 11524
law 11553
subst 11541 11523 11529 11552 11554
subst 11528 11530 11511 11540 11555
s 3278
= 6074 11557
+ 380 17
s 11559
= 1 11525
addS 380 17
law 11562
refl 11522
law 11564
subst 11561 11522 11560 11563 11565
= 638 193
+ 636 112
= 1 11568
refl 11559
law 11570
subst 11569 11559 127 1898 11571
refl 636
law 11573
subst 11567 127 11559 11572 11574
subst 8964 11560 11522 11566 11575
refl 6045
law 11577
subst 11558 636 11522 11576 11578
subst 11521 11524 11511 11556 11579
subst 11520 6045 11511 11580 11578
refl 11513
law 11582
subst 11519 11511 6045 11581 11583
+ 11493 11504
s 11585
+ 11495 11507
s 11587
= 11588 193
= 1 11515
* 11514 1
* 7013 1
* 5983 1
+ 11592 11593
= 11591 11594
+ 11464 5
* 11596 1
* 11464 1
+ 11598 59
= 11597 11599
all 11600
spec 80 5420 1898
spec 11601 591 11602
spec 11595 11484 11603
refl 11512
law 11605
subst 11590 11512 11585 11604 11606
refl 11586
law 11608
subst 11589 11585 11512 11607 11609
addS 11493 11504
law 11611
subst 11510 11586 11513 11610 11612
subst 11510 11513 11489 11584 11613
+ 11495 193
= 11502 11615
= 1 11507
= 11507 1
* 168 3838
* 590 11483
* 11619 11620
* 597 11475
* 1 11622
= 11623 11500
* 380 11474
= 1 11625
= 11625 1
* 380 278
* 636 5171
= 11629 646
refl 11628
law 11631
subst 11630 278 590 1898 11632
+ 11139 9420
+ 2088 11634
+ 5 11635
= 1 11629
= 11629 1
+ 5 2088
* 9587 11639
* 8934 9426
= 11641 1
+ 11639 11634
+ 9426 1
+ 17 10842
= 11644 11645
spec 8692 2088 8693
spec 11646 11634 11647
* 51 11639
* 112 11639
+ 11649 11650
* 51 9426
* 127 9426
+ 11652 11653
= 11654 1
+ 11639 11650
+ 9426 11653
= 11657 11644
= 11653 1
+ 9420 11139
+ 1 9443
= 10810 11661
spec 15 9420 1898
spec 11662 11139 11663
* 112 2088
+ 148 11665
* 127 2090
+ 146 11667
= 11668 1
+ 9420 11665
+ 9443 11667
= 11671 10810
= 11667 1
* 5 430
* 17 3540
= 11675 70
refl 11674
law 11677
subst 11676 430 2090 9840 11678
* 9420 17
* 9443 1
* 17 9293
= 11681 11682
spec 2114 112 2115
spec 11683 17 11684
* 148 17
* 146 112
= 11687 2122
refl 11686
law 11689
subst 11688 148 9420 10175 11690
= 1 11687
* 146 1
* 127 70
= 11693 11694
spec 10150 5 10151
spec 11695 17 11696
subst 11692 11686 11665 11697 11690
subst 11673 11686 11680 11691 11698
subst 11673 11680 11674 11685 11699
subst 11673 11674 11139 11679 11700
refl 11670
law 11702
subst 11672 11665 11139 11701 11703
+ 1 11667
= 11668 11705
refl 11666
law 11707
subst 11706 148 9420 10175 11708
subst 11669 11670 11660 11704 11709
* 127 25
+ 146 9293
= 11711 11712
* 446 8
+ 2118 8950
= 11714 11715
all 11716
spec 74 112 1898
spec 11717 5 11718
spec 11713 2088 11719
subst 11659 11666 11660 11710 11720
subst 11659 11660 11634 11664 11721
refl 11656
law 11723
subst 11658 11650 11634 11722 11724
+ 1 11653
= 11654 11726
= 11652 1
* 51 2088
+ 244 11729
+ 4502 10220
= 11731 1
+ 5 11729
+ 17 10220
= 11734 25
spec 56 2088 1898
refl 11733
law 11737
subst 11735 11729 2088 11736 11738
+ 1 10220
= 11731 11740
refl 11730
law 11742
subst 11741 244 5 10234 11743
subst 11732 11733 11639 11739 11744
spec 10241 2088 10247
subst 11728 11730 11639 11745 11746
refl 11651
law 11748
subst 11727 11649 11639 11747 11749
subst 11655 11656 11643 11725 11750
spec 10342 11639 10343
subst 11642 11651 11643 11751 11752
subst 11642 11643 11636 11648 11753
* 9587 278
* 8934 5171
= 11756 10340
= 5171 1
* 11359 5
* 9587 17
= 11760 1
+ 244 69
+ 4502 430
= 11763 1
+ 5 69
+ 17 430
= 11766 25
refl 11765
law 11768
subst 11767 69 2088 2147 11769
= 11763 11164
refl 11762
law 11772
subst 11771 244 5 10234 11773
subst 11764 11765 11639 11770 11774
= 10321 10324
spec 8957 17 8958
spec 11776 5 11777
subst 11761 11762 11639 11775 11778
= 5171 10778
= 380 1
spec 6521 51 6522
= 1 9794
= 9794 1
= 9799 193
add0 17
law 11786
refl 11383
law 11788
subst 11785 11382 17 11787 11789
addS 17 0
law 11791
subst 11784 11383 168 11790 11792
refl 11377
law 11794
subst 11783 11377 168 11793 11795
subst 11781 11377 11359 11782 11796
refl 278
law 11798
subst 11780 168 11359 11797 11799
subst 11758 11759 11639 11779 11800
refl 11755
law 11802
subst 11757 278 11639 11801 11803
* 1 5171
= 11629 11805
subst 11806 380 9587 9812 11632
subst 11638 11755 11640 11804 11807
subst 11638 11640 11636 11754 11808
subst 11637 11628 11636 11809 11632
+ 5 9420
* 11359 11811
+ 17 9443
* 9587 11813
= 11814 1
+ 2088 11139
+ 11811 11816
+ 2090 11238
+ 11813 11818
= 11819 1
+ 9420 11816
+ 5 11821
+ 9443 11818
+ 17 11823
= 11824 25
= 11823 1
+ 2088 11660
+ 9443 11238
+ 2090 11828
= 11829 10842
refl 11827
law 11831
subst 11830 11660 11634 11664 11832
+ 9443 10842
+ 2090 10810
= 11834 11835
+ 9558 8
+ 9558 1
+ 5 11838
= 11837 11839
all 11840
spec 34 9420 1898
spec 11841 2088 11842
spec 11836 11139 11843
subst 11826 11827 11635 11833 11844
refl 11822
law 11846
subst 11825 11821 11635 11845 11847
+ 11813 1
+ 17 10810
= 11849 11850
spec 8692 9420 8693
spec 11851 11816 11852
subst 11820 11822 11636 11848 11853
* 51 11811
* 17 11811
+ 11855 11856
* 51 11813
* 112 11813
+ 11858 11859
= 11860 1
+ 11811 11856
+ 11813 11859
= 11863 11849
= 11859 1
+ 69 11274
* 112 9443
+ 430 11867
= 11868 1
+ 2088 11274
+ 2090 11867
= 11871 10842
= 11867 1
* 2088 112
spec 2156 112 2157
* 430 127
= 11876 9285
refl 11284
law 11878
subst 11877 69 2088 2147 11879
= 1 11876
spec 11182 112 11183
subst 11881 11284 11274 11882 11879
subst 11873 11284 11874 11880 11883
subst 11873 11874 11139 11875 11884
refl 11870
law 11886
subst 11872 11274 11139 11885 11887
+ 1 11867
= 11868 11889
refl 11866
law 11891
subst 11890 69 2088 2147 11892
subst 11869 11870 11816 11888 11893
* 112 25
+ 430 335
= 11895 11896
spec 9646 5 9647
spec 11897 9420 11898
subst 11865 11866 11816 11894 11899
refl 11862
law 11901
subst 11864 11856 11816 11900 11902
+ 1 11859
= 11860 11904
= 11858 1
+ 244 10943
* 51 9443
+ 4502 11908
= 11909 1
+ 5 10943
+ 17 11908
= 11912 25
spec 56 9420 1898
refl 11911
law 11915
subst 11913 10943 9420 11914 11916
+ 1 11908
= 11909 11918
refl 11907
law 11920
subst 11919 244 5 10234 11921
subst 11910 11911 11811 11917 11922
spec 10241 9420 10247
subst 11906 11907 11811 11923 11924
refl 11857
law 11926
subst 11905 11855 11811 11925 11927
subst 11861 11862 11817 11903 11928
spec 11776 11811 11777
subst 11815 11857 11817 11929 11930
subst 11815 11817 11636 11854 11931
* 11359 3838
* 9587 11474
= 11934 10321
= 11474 1
* 9587 5
* 8934 17
= 11938 1
+ 244 148
+ 4502 146
= 11941 1
+ 5 148
+ 17 146
= 11944 25
refl 11943
law 11946
subst 11945 148 9420 10175 11947
+ 1 146
= 11941 11949
refl 11940
law 11951
subst 11950 244 5 10234 11952
subst 11942 11943 11811 11948 11953
spec 10342 5 10343
subst 11939 11940 11811 11954 11955
= 11474 10778
refl 3838
law 11958
subst 11957 380 9587 9812 11959
subst 11936 11937 11811 11956 11960
refl 11933
law 11962
subst 11935 3838 11811 11961 11963
* 1 11474
= 11625 11965
refl 11619
law 11967
subst 11966 168 11359 11797 11968
subst 11627 11933 11812 11964 11969
subst 11627 11812 11636 11932 11970
subst 11627 11636 11628 11810 11971
subst 11627 11628 5419 11633 11972
subst 11626 11619 5419 11973 11968
* 7012 1
= 11975 11500
= 1 11622
= 11622 1
* 590 380
* 11979 5419
* 597 636
* 11981 7012
* 1 7012
= 11982 11983
spec 3292 380 3293
refl 11980
law 11986
subst 11984 11979 5419 11985 11987
= 1 11982
* 11981 1
* 597 646
= 11990 11991
spec 3323 380 3324
spec 11992 5419 11993
subst 11989 11980 11620 11994 11987
subst 11978 11980 11448 11988 11995
refl 11620
law 11997
subst 11977 11620 11448 11996 11998
refl 11449
law 12000
subst 11976 11448 11620 11999 12001
subst 11624 5419 11619 11974 12002
* 11474 1
* 5983 12004
* 11625 2070
= 12005 12006
* 6029 59
* 765 1
* 643 12009
= 12008 12010
all 12011
* 4235 59
* 952 70
= 12013 12014
all 12015
all 12016
spec 436 168 1898
spec 12017 590 12018
spec 12012 3838 12019
spec 12007 11483 12020
subst 11618 11621 11449 12003 12021
refl 11504
law 12023
subst 11617 11504 11449 12022 12024
refl 11498
law 12026
subst 11616 11449 11504 12025 12027
subst 11503 11506 11489 11614 12028
+ 11495 1
= 11496 12030
refl 11494
law 12032
subst 12031 11447 11450 1898 12033
subst 11497 11498 11489 12029 12034
+ 11476 1
* 7013 12036
+ 11495 11592
= 12037 12038
* 11464 8
+ 11465 11598
= 12040 12041
all 12042
spec 74 5420 1898
spec 12043 11484 12044
spec 12039 1 12045
subst 11492 11494 11489 12035 12046
mp 11490 11491 12047
intro 12048
mp 11482 11486 12049
intro 12050
mp 11473 1898 12051
intro 12052
gen 12053
mp 11453 11462 12054
intro 12055
dne 12056
mp 11446 1898 12057
intro 12058
gen 12059
mp 11342 11437 12060
intro 12061
dne 12062
mp 11339 1898 12063
intro 12064
gen 12065
mp 233 1898 12066
intro 12067
dne 12068
intro 12069
intro 12070
intro 12071
intro 12072
gen 12073
gen 12074
gen 12075
gen 12076
mp 479 11329 12077
intro 12078
* 3540 69
= 12080 1
* 112 83
* 112 69
* 127 12083
= 12084 1
* 112 9748
* 146 148
= 1 12087
spec 11695 70 11696
refl 432
law 12090
subst 12088 432 12086 12089 12091
= 12084 9293
= 12083 1
* 17 148
= 1 12095
= 12095 1
= 12095 70
refl 9748
law 12099
subst 12098 70 10778 10895 12100
subst 12097 11272 11135 11293 12101
subst 12096 9748 11135 12102 12100
* 17 64
= 11665 1
* 1 69
= 11674 59
refl 12106
law 12108
subst 12107 69 2088 2147 12109
* 10778 5
spec 10889 5 10890
* 70 5
= 11686 10778
refl 12113
law 12115
subst 12114 70 10778 10895 12116
= 1 11686
spec 2113 5 10900
subst 12118 12113 12104 12119 12116
subst 12105 12113 12111 12117 12120
subst 12105 12111 12106 12112 12121
subst 12105 12106 11135 12110 12122
= 12083 335
refl 83
law 12125
subst 12124 59 64 10870 12126
subst 12094 12104 11135 12123 12127
subst 12094 11135 9748 12103 12128
refl 12082
law 12130
subst 12093 83 9748 12129 12131
subst 12085 12086 432 12092 12132
spec 10149 59 10152
subst 12081 12082 432 12133 12134
gen 12135
gen 12136
gen 12137
gen 12138
mp 437 12079 12139
intro 12140
spec 419 1 1898
mp 326 12142 1898
* 17 10775
s 12144
= 979 12145
imp 12146 89
all 12147
imp 12148 89
s 59
* 6 12150
= 12151 423
spec 12147 12150 1898
s 64
* 193 12154
* 1 1
* 1 12156
s 12157
= 12155 12158
subst 4351 5 193 1898 4353
* 6 5
s 12161
* 5664 12162
= 12163 1
+ 12156 12157
+ 12156 12165
+ 12156 12166
+ 1 12167
+ 1 12168
+ 1 12169
+ 51 12170
+ 51 12171
* 193 193
* 193 12173
s 12174
* 6 6
* 6 12176
s 12177
= 1 12178
= 12178 1
+ 12171 51
+ 421 422
+ 421 12182
+ 421 12183
+ 5 12184
+ 5 12185
+ 5 12186
+ 51 12187
+ 12188 51
= 12189 1
+ 12170 51
+ 51 12191
+ 12187 51
+ 51 12193
= 12194 313
= 12193 1
+ 51 12169
+ 1 12197
spec 10277 12169 10279
+ 12169 51
+ 1 12200
+ 12186 51
+ 5 12202
= 12203 8
= 12202 1
+ 51 12168
+ 1 12206
spec 10277 12168 10279
+ 12168 51
+ 1 12209
+ 12185 51
+ 5 12211
= 12212 8
= 12211 1
+ 51 12167
+ 1 12215
spec 10277 12167 10279
+ 12167 51
+ 1 12218
+ 12184 51
+ 5 12220
= 12221 8
= 12220 1
+ 51 12166
+ 12156 12224
+ 421 313
+ 421 1
+ 51 12227
= 12226 12228
+ 10775 8
+ 10775 1
+ 5 12231
= 12230 12232
all 12233
spec 34 12156 1898
spec 12234 51 12235
spec 12229 12166 12236
+ 12166 51
+ 12156 12238
+ 12183 51
+ 421 12240
= 12241 12227
= 12240 1
+ 51 12165
+ 12156 12244
spec 12229 12165 12236
+ 12165 51
+ 12156 12247
+ 12182 51
+ 421 12249
= 12250 12227
= 12249 1
+ 51 12157
+ 12156 12253
spec 12229 12157 12236
+ 12157 51
+ 12156 12256
+ 422 51
+ 421 12258
= 12259 12227
+ 422 1
+ 1 422
= 12261 12262
spec 15 12157 1898
spec 12263 51 12264
refl 12257
law 12266
subst 12260 12256 12253 12265 12267
+ 12182 1
+ 421 12261
= 12269 12270
+ 10775 5
+ 12272 1
= 12273 12230
all 12274
spec 23 12156 1898
spec 12275 12157 12276
spec 12271 51 12277
subst 12252 12257 12254 12268 12278
subst 12252 12254 12244 12255 12279
refl 12248
law 12281
subst 12251 12247 12244 12280 12282
+ 12183 1
+ 421 12269
= 12284 12285
spec 12275 12165 12276
spec 12286 51 12287
subst 12243 12248 12245 12283 12288
subst 12243 12245 12224 12246 12289
refl 12239
law 12291
subst 12242 12238 12224 12290 12292
+ 12184 1
+ 421 12284
= 12294 12295
spec 12275 12166 12276
spec 12296 51 12297
subst 12223 12239 12225 12293 12298
subst 12223 12225 12215 12237 12299
refl 12219
law 12301
subst 12222 12218 12215 12300 12302
+ 12185 1
+ 5 12294
= 12304 12305
spec 22 12167 8734
spec 12306 51 12307
subst 12214 12219 12216 12303 12308
subst 12214 12216 12206 12217 12309
refl 12210
law 12311
subst 12213 12209 12206 12310 12312
+ 12186 1
+ 5 12304
= 12314 12315
spec 22 12168 8734
spec 12316 51 12317
subst 12205 12210 12207 12313 12318
subst 12205 12207 12197 12208 12319
refl 12201
law 12321
subst 12204 12200 12197 12320 12322
+ 12187 1
+ 5 12314
= 12324 12325
spec 22 12169 8734
spec 12326 51 12327
subst 12196 12201 12198 12323 12328
subst 12196 12198 12171 12199 12329
refl 12192
law 12331
subst 12195 12191 12171 12330 12332
+ 12188 1
+ 51 12324
= 12334 12335
spec 10825 12170 10826
spec 12336 51 12337
subst 12190 12192 12172 12333 12338
s 12171
= 1 12189
+ 12171 0
s 12342
+ 12188 0
s 12344
= 12345 193
add0 12171
law 12347
refl 12343
law 12349
subst 12346 12342 12171 12348 12350
addS 12171 0
law 12352
subst 12190 12343 12340 12351 12353
refl 12181
law 12355
subst 12341 12181 12340 12354 12356
= 12178 193
= 12177 1
+ 1 12156
+ 1 12360
+ 51 12361
* 313 12362
+ 5 421
+ 5 12364
+ 51 12365
* 8953 12366
= 12367 1
+ 1 12166
+ 12362 12369
+ 5 12183
+ 12366 12371
= 12372 1
+ 12361 12369
+ 51 12374
+ 12365 12371
+ 51 12376
= 12377 313
= 12376 1
+ 12360 12369
+ 1 12380
+ 12364 12371
+ 5 12382
= 12383 8
= 12382 1
+ 12156 12369
+ 1 12386
+ 421 12371
+ 5 12388
= 12389 8
+ 421 8
+ 5 12227
= 12391 12392
spec 12234 1 12235
spec 12393 12166 12394
refl 12387
law 12396
subst 12390 12386 12168 12395 12397
+ 12364 1
= 12399 12392
spec 22 12156 8734
spec 12400 12369 12401
subst 12385 12387 12169 12398 12402
refl 12381
law 12404
subst 12384 12380 12169 12403 12405
+ 12365 1
+ 5 12399
= 12407 12408
spec 22 12360 8734
spec 12409 12369 12410
subst 12379 12381 12170 12406 12411
refl 12375
law 12413
subst 12378 12374 12170 12412 12414
+ 12366 1
+ 51 12407
= 12416 12417
spec 10825 12361 10826
spec 12418 12369 12419
subst 12373 12375 12171 12415 12420
* 51 12362
* 1 12362
+ 12422 12423
* 51 12366
* 5 12366
+ 12425 12426
= 12427 1
+ 12362 12423
+ 12366 12426
= 12430 12416
= 12426 1
* 1 12361
+ 52 12433
* 5 12365
+ 8785 12435
= 12436 1
+ 1 12433
+ 5 12435
= 12439 8
= 12435 1
* 1 12360
+ 12156 12442
* 5 12364
+ 421 12444
= 12445 12227
* 5 8
+ 421 59
= 12447 12448
spec 73 1 8839
spec 12449 12156 12450
refl 12443
law 12452
subst 12446 12442 12165 12451 12453
spec 12449 12360 12450
subst 12441 12443 12166 12454 12455
refl 12438
law 12457
subst 12440 12433 12166 12456 12458
+ 1 12435
= 12436 12460
refl 12434
law 12462
subst 12461 52 1 8847 12463
subst 12437 12438 12369 12459 12464
spec 8854 12361 8855
subst 12432 12434 12369 12465 12466
refl 12429
law 12468
subst 12431 12423 12369 12467 12469
+ 1 12426
= 12427 12471
= 12425 1
* 51 12361
+ 10940 12474
* 51 12365
+ 10940 12476
= 12477 1
+ 51 12474
+ 51 12476
= 12480 313
= 12476 1
* 51 12360
+ 55 12483
* 51 12364
+ 244 12485
= 12486 1
+ 1 12483
+ 5 12485
= 12489 8
= 12485 1
* 51 12156
+ 55 12492
* 51 421
+ 244 12494
= 12495 1
+ 1 12492
+ 5 12494
= 12498 8
spec 56 12156 1898
refl 12497
law 12501
subst 12499 12492 12156 12500 12502
+ 1 12494
= 12495 12504
refl 12493
law 12506
subst 12505 55 1 9351 12507
subst 12496 12497 12360 12503 12508
spec 10245 1 10246
spec 10244 12156 12510
subst 12491 12493 12360 12509 12511
refl 12488
law 12513
subst 12490 12483 12360 12512 12514
+ 1 12485
= 12486 12516
refl 12484
law 12518
subst 12517 55 1 9351 12519
subst 12487 12488 12361 12515 12520
spec 10244 12360 12510
subst 12482 12484 12361 12521 12522
refl 12479
law 12524
subst 12481 12474 12361 12523 12525
+ 1 12476
= 12477 12527
refl 12475
law 12529
subst 12528 10940 51 10955 12530
subst 12478 12479 12362 12526 12531
spec 10962 12361 10963
subst 12473 12475 12362 12532 12533
refl 12424
law 12535
subst 12472 12422 12362 12534 12536
subst 12428 12429 12370 12470 12537
spec 8957 1 8958
spec 8956 12362 12539
subst 12368 12424 12370 12538 12540
subst 12368 12370 12171 12421 12541
* 313 12173
* 8953 12176
= 12544 8954
= 12176 1
* 313 313
* 8953 8953
= 12548 1
+ 313 12360
spec 10824 12360 11403
* 1 313
+ 10960 12552
* 51 8953
* 5 8953
+ 12554 12555
= 12556 1
+ 313 12552
+ 8953 12555
= 12559 10823
= 12555 1
+ 52 12156
+ 8785 421
+ 1 421
= 12563 12564
refl 12562
law 12566
subst 12565 52 1 8847 12567
spec 8854 1 8855
subst 12561 12562 12360 12568 12569
refl 12558
law 12571
subst 12560 12552 12360 12570 12572
+ 1 12555
= 12556 12574
= 12554 1
+ 10940 244
= 12577 1
+ 51 55
+ 51 244
= 12580 313
refl 12579
law 12582
subst 12581 55 1 9351 12583
+ 1 244
= 12577 12585
refl 10961
law 12587
subst 12586 10940 51 10955 12588
subst 12578 12579 313 12584 12589
spec 10962 1 10963
subst 12576 10961 313 12590 12591
refl 12553
law 12593
subst 12575 10960 313 12592 12594
subst 12557 12558 12550 12573 12595
spec 8956 313 12539
subst 12549 12553 12550 12596 12597
subst 12549 12550 12362 12551 12598
* 313 193
* 8953 6
= 12601 8954
refl 12600
law 12603
subst 12602 193 313 11426 12604
* 1 6
= 12176 12606
refl 12173
law 12608
subst 12607 193 313 11426 12609
subst 12546 12600 12547 12605 12610
subst 12546 12547 12362 12599 12611
refl 12543
law 12613
subst 12545 12173 12362 12612 12614
* 1 12176
= 12177 12616
refl 12174
law 12618
subst 12617 193 313 11426 12619
subst 12359 12543 12363 12615 12620
subst 12359 12363 12171 12542 12621
refl 12175
law 12623
subst 12358 12174 12171 12622 12624
subst 12180 12340 12181 12357 12625
subst 12180 12181 12172 12339 12626
subst 12179 12175 12172 12627 12624
+ 51 313
+ 51 12360
* 12629 12630
+ 51 8953
+ 51 12364
* 12632 12633
= 12634 1
+ 1 12369
+ 51 12636
+ 12630 12637
+ 5 12371
+ 51 12639
+ 12633 12640
= 12641 1
+ 12360 12637
+ 51 12643
+ 12364 12640
+ 51 12645
= 12646 313
= 12645 1
+ 12156 12637
+ 1 12649
+ 421 12640
+ 5 12651
= 12652 8
= 12651 1
+ 12156 12636
+ 51 12655
+ 421 12639
+ 51 12657
= 12658 313
= 12657 1
spec 12393 12369 12394
subst 12660 12387 12169 12398 12661
refl 12656
law 12663
subst 12659 12655 12169 12662 12664
spec 12229 12636 12236
subst 12654 12656 12197 12665 12666
refl 12650
law 12668
subst 12653 12649 12197 12667 12669
spec 12400 12637 12401
subst 12648 12650 12198 12670 12671
subst 12648 12198 12171 12199 12672
refl 12644
law 12674
subst 12647 12643 12171 12673 12675
+ 12633 1
+ 51 12399
= 12677 12678
spec 10825 12360 10826
spec 12679 12637 12680
subst 12642 12644 12172 12676 12681
* 51 12630
* 313 12630
+ 12683 12684
* 51 12633
* 8953 12633
+ 12686 12687
= 12688 1
+ 12630 12684
+ 12633 12687
= 12691 12677
= 12687 1
+ 1 12165
+ 12630 12694
+ 5 12182
+ 12633 12696
= 12697 1
+ 12360 12694
+ 51 12699
+ 12364 12696
+ 51 12701
= 12702 313
= 12701 1
+ 12156 12694
+ 1 12705
+ 421 12696
+ 5 12707
= 12708 8
spec 12393 12165 12394
refl 12706
law 12711
subst 12709 12705 12369 12710 12712
spec 12400 12694 12401
subst 12704 12706 12636 12713 12714
refl 12700
law 12716
subst 12703 12699 12636 12715 12717
spec 12679 12694 12680
subst 12698 12700 12637 12718 12719
* 1 12630
+ 12683 12721
* 5 12633
+ 12686 12723
= 12724 1
+ 12630 12721
+ 12633 12723
= 12727 12677
= 12723 1
+ 52 12442
+ 8785 12444
= 12731 1
+ 1 12442
+ 5 12444
= 12734 8
refl 12733
law 12736
subst 12735 12442 12165 12451 12737
+ 1 12444
= 12731 12739
refl 12730
law 12741
subst 12740 52 1 8847 12742
subst 12732 12733 12694 12738 12743
spec 8854 12360 8855
subst 12729 12730 12694 12744 12745
refl 12726
law 12747
subst 12728 12721 12694 12746 12748
+ 1 12723
= 12724 12750
= 12686 1
+ 10940 12483
+ 10940 12485
= 12754 1
+ 51 12483
+ 51 12485
= 12757 313
refl 12756
law 12759
subst 12758 12483 12360 12512 12760
= 12754 12516
refl 12753
law 12763
subst 12762 10940 51 10955 12764
subst 12755 12756 12630 12761 12765
spec 10962 12360 10963
subst 12752 12753 12630 12766 12767
refl 12722
law 12769
subst 12751 12683 12630 12768 12770
subst 12725 12726 12695 12749 12771
spec 8956 12630 12539
subst 12693 12722 12695 12772 12773
subst 12693 12695 12637 12720 12774
refl 12690
law 12776
subst 12692 12684 12637 12775 12777
+ 1 12687
= 12688 12779
refl 12685
law 12781
subst 12780 12683 12630 12768 12782
subst 12689 12690 12638 12778 12783
* 12632 1
+ 55 8954
= 12785 12786
spec 8957 313 8958
spec 12787 12630 12788
subst 12635 12685 12638 12784 12789
subst 12635 12638 12172 12682 12790
* 193 1
s 12792
* 12629 12793
* 12632 12162
= 12795 12785
= 12162 1
+ 12360 51
+ 12364 51
= 12799 1
+ 51 12156
+ 1 12801
spec 10277 12156 10279
+ 12156 51
+ 1 12804
+ 421 51
+ 5 12806
= 12807 8
= 12227 12564
spec 15 12156 1898
spec 12809 51 12810
refl 12805
law 12812
subst 12808 12804 12801 12811 12813
spec 12400 51 12401
subst 12800 12805 12802 12814 12815
subst 12800 12802 12630 12803 12816
s 12360
= 1 12799
+ 12360 0
s 12820
+ 12364 0
s 12822
= 12823 193
add0 12360
law 12825
refl 12821
law 12827
subst 12824 12820 12360 12826 12828
addS 12360 0
law 12830
subst 12800 12821 12818 12829 12831
refl 12798
law 12833
subst 12819 12798 12818 12832 12834
= 12162 193
= 12161 1
* 313 1
* 8953 5
= 12839 1
+ 55 12156
+ 244 421
= 12842 12564
refl 12841
law 12844
subst 12843 55 1 9351 12845
spec 8956 1 12539
subst 12840 12841 12360 12846 12847
= 12161 64
refl 12792
law 12850
subst 12849 193 313 11426 12851
subst 12837 12838 12360 12848 12852
refl 12793
law 12854
subst 12836 12792 12360 12853 12855
subst 12797 12818 12798 12835 12856
subst 12797 12798 12630 12817 12857
refl 12794
law 12859
subst 12796 12793 12630 12858 12860
* 1 12162
= 12163 12862
s 193
= 5664 1
+ 313 51
+ 8953 51
= 12867 1
+ 51 11407
+ 51 11375
= 12870 313
refl 12869
law 12872
subst 12871 11407 313 11409 12873
spec 10824 51 11403
subst 12868 12869 12629 12874 12875
s 313
= 1 12867
+ 313 0
s 12879
+ 8953 0
s 12881
= 12882 193
add0 313
law 12884
refl 12880
law 12886
subst 12883 12879 313 12885 12887
addS 313 0
law 12889
subst 12868 12880 12877 12888 12890
refl 12866
law 12892
subst 12878 12866 12877 12891 12893
= 5664 193
refl 12864
law 12896
subst 12895 193 313 11426 12897
subst 12865 12877 12866 12894 12898
subst 12865 12866 12629 12876 12899
* 12864 12793
refl 12901
law 12902
subst 12863 12864 12629 12900 12903
subst 12164 12794 12631 12861 12904
subst 12164 12631 12172 12791 12905
subst 12164 12172 12175 12628 12906
subst 12159 193 5 12160 12907
mp 12152 12153 12908
intro 12909
mp 12149 1898 12910
intro 12911
gen 12912
mp 196 12143 12913
intro 12914
dne 12915
intro 12916
gen 12917
mp 429 12141 12918
intro 12919
spec 198 1 1898
spec 1967 1 1968
mp 326 12922 1898
subst 3373 1 0 1898 3495
mp 1965 12923 12924
intro 12925
mp 192 12921 12926
intro 12927
gen 12928
mp 420 12920 12929
intro 12930
imp 407 89
all 12932
= 7399 17
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 691 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
* 193 5
spec 397 12944 1898
spec 12943 17 12945
imp 699 89
all 12947
imp 12948 89
spec 12947 1 1898
imp 7406 699
* 459 1
+ 12952 5
= 12953 590
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 5136 12958
imp 12959 89
imp 12960 5145
all 12961
= 400 597
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 268 12967
imp 12968 89
= 597 270
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 268 12974
imp 12975 89
imp 12969 12976
all 12977
all 12978
spec 411 112 1898
spec 12979 17 12980
spec 12962 5 12981
spec 12951 1 12982
mp 407 12983 1898
mp 277 12950 12984
intro 12985
mp 12949 1898 12986
intro 12987
gen 12988
mp 12933 12946 12989
intro 12990
dne 12991
gen 12992
gen 12993
gen 12994
mp 418 12931 12995
intro 12996
mp 406 1898 7545
intro 12998
dne 12999
mp 268 1898 13000
mp 404 1898 1898
intro 13002
intro 13003
mp 406 1898 13004
intro 13005
dne 13006
spec 542 1 1898
= 1 7558
subst 13009 400 127 1898 7566
subst 3801 400 270 7567 13010
mp 271 13008 13011
intro 13012
mp 544 1898 13013
intro 13014
gen 13015
mp 403 13007 13016
intro 13017
dne 13018
mp 274 13001 13019
intro 13020
intro 13021
gen 13022
gen 13023
gen 13024
gen 13025
mp 412 12997 13026
intro 13027
= 386 168
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 384 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 396 13038
all 13039
= 7 168
imp 13041 89
all 13042
imp 13043 89
+ 979 5
= 13045 0
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13044 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
ind 396
+ 58 0
= 13057 0
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 317 13062
imp 13063 89
spec 13053 0 1898
mp 317 1898 11344
* 193 0
+ 13067 0
= 13068 0
spec 13059 0 1898
* 6 0
+ 13071 0
= 13072 1
mul0 193
law 13074
add0 13067
law 13076
subst 13073 13067 0 13075 13077
mp 13069 13070 13078
intro 13079
mp 13061 13066 13080
intro 13081
mp 13064 13065 13082
intro 13083
mp 13055 13056 13084
+ 646 5
= 13086 380
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 10442 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
mp 390 1898 1898
intro 13097
intro 13098
mp 392 1898 13099
intro 13100
dne 13101
+ 4223 5
= 13103 636
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 10533 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
= 6 380
imp 13114 89
= 5359 636
imp 13116 89
all 13117
imp 13118 89
+ 646 168
= 13120 380
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 13119 13125
imp 13126 89
spec 13111 6 1898
imp 11374 89
= 5364 5
imp 13130 89
all 13131
imp 13132 89
imp 13129 13133
imp 4615 13134
spec 210 6 1898
spec 13135 380 13136
mp 6727 13137 1898
mp 13115 13138 1898
mp 13119 1898 13139
+ 385 6
= 13141 168
spec 13122 1 1898
+ 643 168
= 13144 1
s 386
s 7588
= 13147 193
refl 13146
law 13149
subst 13148 386 17 1898 13150
addS 385 5
law 13152
subst 13145 13146 168 13151 13153
mp 13142 13143 13154
intro 13155
mp 13124 13140 13156
intro 13157
mp 13127 13128 13158
intro 13159
mp 13113 1898 13160
intro 13161
+ 646 0
= 13163 380
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 4362 13168
imp 13169 89
spec 13111 0 1898
spec 317 112 1898
mp 4362 1898 13172
* 380 193
+ 13174 0
= 13175 168
spec 13165 193 1898
+ 8018 0
= 13178 1
+ 385 380
= 7863 1
+ 64 1
+ 64 168
= 13182 13183
= 1 636
= 1 168
refl 6
law 13187
subst 13186 6 380 1898 13188
refl 380
law 13190
subst 13185 380 6 13189 13191
+ 58 6
refl 13193
law 13194
subst 13184 6 380 13192 13195
subst 13181 13141 168 13154 13196
mulS 380 1
law 13198
add0 13174
law 13200
subst 13179 13174 13180 13199 13201
subst 13179 13180 168 13197 13202
mp 13176 13177 13203
intro 13204
mp 13167 13173 13205
intro 13206
mp 13170 13171 13207
intro 13208
mp 13113 1898 13209
intro 13210
mp 13115 13162 13211
intro 13212
dne 13213
mp 13113 1898 13214
intro 13215
gen 13216
mp 389 13102 13217
intro 13218
dne 13219
intro 13220
mp 392 1898 7753
intro 13222
dne 13223
mp 384 13221 13224
mp 13096 1898 13225
intro 13226
gen 13227
mp 395 1898 13228
intro 13229
dne 13230
intro 13231
gen 13232
mp 13040 13085 13233
gen 13234
mp 398 13028 13235
intro 13236
= 8 380
imp 13238 89
all 13239
imp 13240 89
imp 13241 365
imp 326 13242
all 13243
imp 13244 369
imp 13245 89
imp 13246 89
imp 326 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 377 13252
all 13253
imp 216 89
all 13255
imp 13256 89
imp 13257 365
imp 326 13258
all 13259
imp 13260 200
imp 13261 89
imp 13262 89
imp 326 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
ind 377
= 59 168
imp 13270 89
all 13271
imp 13272 89
imp 13257 13273
imp 326 13274
all 13275
imp 102 89
imp 13276 13277
imp 13278 89
imp 13279 89
imp 317 13280
imp 13281 89
spec 13266 193 1898
= 313 0
imp 13284 89
all 13285
imp 13286 89
spec 181 0 1898
imp 108 326
imp 322 13289
all 13290
spec 125 51 1898
spec 13291 1 13292
spec 13290 0 13293
mp 326 13294 1898
mp 13257 13295 1898
mp 13287 13288 13296
intro 13297
dne 13298
intro 13299
intro 13300
gen 13301
mp 13276 1898 13302
mp 102 13303 7381
intro 13304
mp 13279 13066 13305
intro 13306
mp 13282 13283 13307
intro 13308
mp 13268 13269 13309
= 8 636
imp 13311 89
all 13312
imp 13313 89
imp 13314 365
imp 326 13315
all 13316
imp 710 89
imp 13317 13318
imp 13319 89
imp 13320 89
imp 326 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
* 5 168
= 313 13327
imp 13328 89
all 13329
imp 13330 89
* 17 380
= 59 13332
imp 13333 89
all 13334
imp 13335 89
imp 13241 13336
imp 326 13337
all 13338
= 113 13327
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13339 13344
imp 13345 89
imp 13346 89
imp 13331 13347
imp 13348 89
spec 13324 12606 1898
= 313 168
imp 13351 89
all 13352
imp 13353 89
spec 333 1 1898
spec 332 6 13355
mp 326 13356 1898
spec 317 5 1898
mp 13354 13357 13358
mp 13331 1898 13359
imp 13186 89
= 70 112
imp 13362 89
all 13363
imp 13364 89
= 70 148
imp 13366 89
all 13367
imp 13368 89
imp 13365 13369
spec 346 1 1898
spec 345 5 13371
spec 13370 168 13372
imp 445 494
imp 326 13374
spec 13375 1 1898
mp 326 13376 1898
spec 348 17 10657
spec 209 168 10655
mp 13241 13379 1898
mp 13361 13380 1898
mp 384 13378 13381
mp 361 13377 13382
mp 365 13373 13383
mp 13336 1898 13384
intro 13385
= 64 13327
spec 13334 5 1898
= 10778 13332
subst 3373 1 168 1898 3495
* 1 380
= 385 13391
spec 66 168 1898
spec 13392 5 13393
subst 13389 168 1 13390 13394
mp 13387 13388 13395
intro 13396
mp 13336 1898 13397
intro 13398
mp 13361 13386 13399
intro 13400
dne 13401
intro 13402
intro 13403
gen 13404
mp 13339 1898 13405
= 8 13327
imp 13407 89
all 13408
imp 13409 89
spec 6513 1 6514
spec 8261 12606 13411
mp 121 13412 1898
spec 356 1 1898
spec 355 6 13414
mp 13354 13415 13358
mp 13410 13413 13416
mp 13343 13406 13417
intro 13418
mp 13346 13360 13419
intro 13420
mp 13349 13350 13421
intro 13422
intro 13423
mp 121 1898 1898
intro 13425
intro 13426
mp 370 1898 13427
intro 13428
dne 13429
mp 121 13424 13430
intro 13431
mp 368 1898 1898
intro 13433
intro 13434
mp 370 1898 13435
intro 13436
dne 13437
mp 368 13432 13438
intro 13439
mp 371 1898 1898
intro 13441
intro 13442
mp 373 1898 13443
intro 13444
dne 13445
mp 371 13440 13446
intro 13447
mp 373 1898 6684
intro 13449
dne 13450
mp 326 13448 13451
intro 13452
mp 374 13453 1898
mp 13326 1898 13454
intro 13455
gen 13456
mp 376 1898 13457
intro 13458
dne 13459
intro 13460
gen 13461
mp 13254 13310 13462
gen 13463
mp 379 13237 13464
intro 13465
+ 8788 1
= 13467 69
imp 13468 89
all 13469
imp 13470 89
= 25 8788
imp 13472 89
all 13473
imp 13474 89
= 113 9632
imp 13476 89
all 13477
imp 13478 89
+ 9632 1
= 13480 5
imp 13481 89
all 13482
imp 13483 89
imp 13484 121
imp 13479 13485
spec 8262 8785 8263
spec 13486 59 13487
= 5 8785
imp 1660 121
spec 110 5 1898
spec 13490 8785 13491
= 1 8788
refl 8785
law 13494
subst 13493 8785 5 8811 13495
mp 13489 13492 13496
mp 13475 13488 13497
= 13480 148
imp 13499 89
all 13500
imp 13501 89
imp 326 13502
imp 10464 13503
= 147 9643
imp 13505 89
all 13506
imp 13507 89
imp 108 13508
imp 8312 13509
all 13510
= 1671 112
imp 13512 89
all 13513
imp 13514 89
+ 2093 1
= 13516 148
imp 13517 89
all 13518
imp 13519 89
imp 108 13520
imp 13515 13521
all 13522
all 13523
spec 157 5 1898
spec 13524 5 13525
spec 13511 51 13526
spec 13504 1 13527
mp 6719 13528 6721
mp 326 13529 1898
mp 13471 13498 13530
intro 13531
gen 13532
gen 13533
mp 357 13466 13534
intro 13535
+ 11377 1
= 13537 11375
imp 13538 89
all 13539
imp 13540 89
= 9510 18
imp 13542 89
all 13543
imp 13544 89
imp 13545 8259
all 13546
spec 166 5 1898
spec 13547 1 13548
spec 164 51 13549
= 169 11375
imp 13551 89
all 13552
imp 13553 89
= 13537 168
imp 13555 89
all 13556
imp 13557 89
+ 9794 1
= 13559 380
imp 13560 89
all 13561
imp 13562 89
= 13559 5
imp 13564 89
all 13565
imp 13566 89
imp 4615 13567
imp 13563 13568
+ 8965 1
= 13570 17
imp 13571 89
all 13572
imp 13573 89
= 13570 5
imp 13575 89
all 13576
imp 13577 89
imp 108 13578
imp 13574 13579
all 13580
spec 125 11375 1898
spec 13581 6 13582
spec 13569 11407 13583
= 11375 6
imp 11379 13567
spec 110 11375 1898
spec 13586 6 13587
subst 13186 6 8953 11396 13188
subst 11379 8953 6 13589 11376
mp 13585 13588 13590
mp 13558 13584 13591
= 7 11375
imp 13593 89
all 13594
imp 13595 89
= 740 168
imp 13597 89
all 13598
imp 13599 89
imp 186 4615
imp 13600 13601
spec 4628 193 4629
spec 13602 11407 13603
mp 173 13604 1898
= 193 11407
imp 11406 186
spec 110 193 1898
spec 13607 11407 13608
subst 11410 11407 313 11409 11424
subst 11406 313 11407 13610 11426
mp 13606 13609 13611
mp 13596 13605 13612
mp 13554 13592 13613
mp 13541 13550 13614
intro 13615
gen 13616
gen 13617
mp 350 13536 13618
intro 13619
= 9293 430
imp 13621 89
all 13622
imp 13623 89
* 112 64
= 13625 69
spec 13622 64 1898
* 127 2088
= 13628 1
* 335 5
* 9643 17
= 13631 10778
refl 13630
law 13633
subst 13632 335 17 1898 13634
= 1 13631
spec 10150 1 10151
spec 9678 5 13637
subst 13636 13630 13625 13638 13634
subst 13629 13630 69 13635 13639
mp 13626 13627 13640
intro 13641
mp 13624 1898 13642
intro 13643
gen 13644
mp 338 1898 13645
intro 13646
dne 13647
intro 13648
gen 13649
gen 13650
gen 13651
mp 347 13620 13652
intro 13653
+ 10940 1
= 13655 69
imp 13656 89
all 13657
imp 13658 89
= 313 10940
imp 13660 89
all 13661
imp 13662 89
= 13655 5
imp 13664 89
all 13665
imp 13666 89
imp 13667 326
imp 13663 13668
spec 13291 10940 13292
spec 13669 59 13670
= 51 10940
= 51 1
imp 13673 326
spec 110 51 1898
spec 13674 10940 13675
= 1 10940
refl 10940
law 13678
subst 13677 10940 51 10955 13679
mp 13672 13676 13680
mp 13663 13671 13681
= 13655 148
imp 13683 89
all 13684
imp 13685 89
imp 326 13686
imp 571 13687
= 8323 9643
imp 13689 89
all 13690
imp 13691 89
imp 108 13692
imp 441 13693
all 13694
spec 8338 5 8339
spec 13695 51 13696
spec 13688 1 13697
mp 322 13698 1898
mp 326 13699 1898
mp 13659 13682 13700
intro 13701
intro 13702
gen 13703
gen 13704
mp 334 13654 13705
intro 13706
imp 97 317
spec 175 0 1898
spec 13708 1 13709
mp 97 13710 10424
gen 13711
mp 318 13707 13712
intro 13713
= 51 251
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 249 13719
imp 13720 89
= 51 270
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 268 13726
imp 13727 89
= 51 289
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 287 13733
imp 13734 89
imp 13728 13735
imp 262 13736
all 13737
all 13738
imp 13721 89
imp 13739 13740
imp 13741 89
imp 13742 89
imp 13721 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
spec 310 51 1898
s 10940
= 243 13750
imp 13751 89
all 13752
imp 13753 89
* 1 13750
+ 13755 51
= 51 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13754 13761
imp 13762 89
* 168 51
s 13764
= 7 13765
imp 13766 89
all 13767
imp 13768 89
* 1 13765
+ 13770 5
= 51 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13769 13776
imp 13777 89
* 281 51
s 13779
= 280 13780
imp 13781 89
all 13782
imp 13783 89
* 1 13780
+ 13785 278
= 51 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13784 13791
imp 13792 89
imp 13778 13793
imp 262 13794
all 13795
all 13796
imp 13763 89
imp 13797 13798
imp 13799 89
imp 13800 89
imp 13763 13801
imp 13802 89
spec 13746 51 1898
+ 242 0
= 13805 13750
spec 13752 0 1898
= 13805 1
+ 51 51
= 1 13750
= 13750 1
= 1 13809
= 13809 1
+ 51 0
s 13814
= 13815 193
add0 51
law 13817
refl 13815
law 13819
subst 13816 13814 51 13818 13820
addS 51 0
law 13822
subst 13813 13815 242 13821 13823
refl 13809
law 13825
subst 13812 13809 242 13824 13826
= 13750 193
refl 13750
law 13829
subst 13828 10940 51 10955 13830
subst 13811 242 13809 13827 13831
subst 13810 13750 13809 13832 13830
+ 13809 0
add0 13809
law 13835
= 13805 11412
refl 13805
law 13838
subst 13837 242 13809 13827 13839
subst 13808 13834 13809 13836 13840
subst 13808 13809 13750 13833 13841
mp 13806 13807 13842
intro 13843
mp 13754 1898 13844
* 0 13750
+ 13846 51
= 51 13847
spec 13758 0 1898
= 1 13847
= 13847 1
+ 0 51
spec 3 51 1898
= 13847 11407
= 13846 1
* 0 13809
spec 49 13809 1898
= 13846 48
refl 13846
law 13859
subst 13858 13750 13809 13832 13860
subst 13855 13856 0 13857 13861
refl 13847
law 13863
subst 13854 13846 0 13862 13864
subst 13851 13852 51 13853 13865
subst 13850 13847 51 13866 13864
mp 13848 13849 13867
intro 13868
mp 13760 13845 13869
intro 13870
mp 13763 1898 13871
mp 13797 1898 6783
mp 13763 13873 13871
intro 13874
mp 13800 13872 13875
intro 13876
mp 13803 13804 13877
intro 13878
mp 13748 13749 13879
intro 13880
mp 312 13714 13881
intro 13882
mp 186 1898 8099
intro 13884
dne 13885
intro 13886
gen 13887
gen 13888
mp 241 13883 13889
intro 13890
imp 3373 89
spec 209 5 10655
imp 369 361
spec 206 5 1898
spec 13894 1 13895
mp 200 13896 1898
mp 204 13893 13897
spec 13490 1 13491
subst 3373 1 5 1898 3495
mp 104 13899 13900
mp 108 1898 13901
intro 13902
mp 13892 13898 13903
intro 13904
gen 13905
gen 13906
mp 237 13891 13907
intro 13908
imp 117 89
= 221 220
* 112 193
= 220 13912
= 17 112
imp 13913 13914
imp 1311 13915
= 13912 221
= 112 5
imp 13917 13918
imp 8259 13919
all 13920
spec 226 5 1898
spec 13921 17 13922
spec 13916 1 13923
imp 13318 445
spec 206 17 1898
spec 13925 5 13926
mp 13910 13927 1898
mp 457 13924 13928
* 112 6
= 1 13930
refl 220
law 13932
subst 13931 220 221 1898 13933
mp 13911 13929 13934
subst 4351 5 17 13935 4353
mp 37 1898 13936
intro 13937
= 13912 220
imp 13939 1952
imp 132 13940
* 127 193
= 13942 221
= 127 5
imp 13943 13944
imp 6510 13945
all 13946
spec 226 17 1898
spec 13947 5 13948
spec 13941 1 13949
mp 117 13950 1898
mp 222 13951 1898
mp 37 1898 13952
intro 13953
mp 13910 13938 13954
intro 13955
dne 13956
intro 13957
gen 13958
gen 13959
gen 13960
mp 230 13909 13961
intro 13962
= 12606 0
= 127 128
= 1 8971
refl 9798
law 13967
subst 13966 9798 112 9802 13968
subst 13965 0 1 12924 13969
subst 2079 113 17 1898 13970
intro 13971
= 13182 0
= 9461 0
imp 13974 191
spec 218 64 1898
spec 13975 1 13976
+ 2088 5
= 13978 1
= 1 13327
mulS 1 5
law 13981
refl 12606
law 13983
subst 13980 12606 13182 13982 13984
subst 13979 12606 0 1898 13985
mp 13973 13977 13986
mp 191 13972 13987
intro 13988
+ 13930 12606
+ 13930 0
= 13990 13991
+ 1 13327
= 13993 11412
= 13327 0
imp 13994 13995
+ 1 13332
= 13997 13
= 13332 5
imp 13998 13999
all 14000
spec 46 12606 1898
spec 14001 0 14002
spec 13996 13930 14003
* 127 168
+ 14005 13327
= 14006 1
* 113 6
* 6325 168
= 14009 1
* 17 6
* 112 168
= 14012 1
+ 14005 0
= 1 14014
add0 13930
law 14016
refl 13991
law 14018
subst 14015 13991 13930 14017 14019
= 1 14005
refl 13930
law 14022
subst 14021 13930 14011 1898 14023
subst 14013 13930 13991 14020 14024
* 1 168
= 14009 14026
refl 14008
law 14028
subst 14027 113 17 1898 14029
subst 14010 14011 13991 14025 14030
+ 9420 112
+ 64 14032
+ 1 14033
= 1 14009
* 6520 8953
+ 5 127
* 14037 11359
= 14038 1
+ 1 64
+ 14040 14032
+ 11639 1
+ 5 9461
= 14042 14043
spec 22 64 8734
spec 14044 14032 14045
* 1 8953
* 112 8953
+ 14047 14048
* 5 11359
* 127 11359
+ 14050 14051
= 14052 1
+ 14040 14048
+ 11639 14051
= 14055 14042
= 14051 1
+ 112 9420
spec 9190 9420 9191
+ 9632 148
* 127 51
+ 14061 146
= 14062 1
+ 112 148
+ 127 146
= 14065 128
refl 14064
law 14067
subst 14066 148 9420 10175 14068
= 14062 11949
spec 53 112 1898
refl 14060
law 14072
subst 14070 9632 112 14071 14073
subst 14063 14064 14058 14069 14074
* 127 313
+ 14061 9293
= 14076 14077
spec 11717 51 11718
spec 14078 5 14079
subst 14057 14060 14058 14075 14080
subst 14057 14058 14032 14059 14081
refl 14054
law 14083
subst 14056 14048 14032 14082 14084
+ 1 14051
= 14052 14086
= 14050 1
+ 52 64
+ 8785 2088
+ 1 2088
= 14090 14091
refl 14089
law 14093
subst 14092 52 1 8847 14094
spec 8854 5 8855
subst 14088 14089 14040 14095 14096
refl 14049
law 14098
subst 14087 14047 14040 14097 14099
subst 14053 14054 14041 14085 14100
* 14037 1
+ 59 9293
= 14102 14103
spec 79 112 8865
spec 14104 8953 14105
subst 14039 14049 14041 14101 14106
subst 14039 14041 14034 14046 14107
* 6520 6
* 14037 168
= 14110 14102
refl 14109
law 14112
subst 14111 6 8953 11396 14113
spec 9190 1 9191
subst 14027 113 6520 14115 14029
subst 14010 14109 14036 14114 14116
subst 14010 14036 14034 14108 14117
subst 14035 14008 14034 14118 14029
+ 14032 14040
+ 9443 127
+ 14121 11639
= 14122 1
+ 64 112
+ 1 14124
+ 9420 14125
+ 2088 127
+ 5 14127
+ 9443 14128
= 14129 1
+ 9420 14124
+ 1 14131
+ 9443 14127
+ 5 14133
= 14134 8
+ 9443 9461
+ 2088 10810
= 14136 14137
spec 11841 64 11842
spec 14138 112 14139
refl 14132
law 14141
subst 14135 14131 14033 14140 14142
spec 11841 1 11842
spec 10812 14124 14144
subst 14130 14132 14034 14143 14145
+ 112 14040
+ 9420 14147
+ 127 11639
+ 9443 14149
= 14150 10810
= 14149 1
+ 112 64
+ 1 14153
+ 127 2088
+ 5 14155
= 14156 8
spec 9190 64 9191
refl 14154
law 14159
subst 14157 14153 14124 14158 14160
spec 9212 64 9213
subst 14152 14154 14125 14161 14162
refl 14148
law 14164
subst 14151 14147 14125 14163 14165
+ 14121 1
+ 9443 128
= 14167 14168
+ 9558 5
+ 14170 1
= 14171 11837
all 14172
spec 23 9420 1898
spec 14173 112 14174
spec 14169 14040 14175
subst 14123 14148 14126 14166 14176
subst 14123 14126 14034 14146 14177
+ 14032 12606
+ 14121 13327
= 14180 14167
= 13327 1
= 13327 59
subst 14183 6 8953 11396 13984
subst 14182 14047 14040 14097 14184
refl 14179
law 14186
subst 14181 12606 14040 14185 14187
= 14006 13993
= 14005 1
= 14005 9293
subst 14191 6 8953 11396 14023
subst 14190 14048 14032 14082 14192
refl 13990
law 14194
subst 14189 13930 14032 14193 14195
subst 14007 14179 14120 14188 14196
subst 14007 14120 14034 14178 14197
subst 14007 14034 14008 14119 14198
subst 14007 14008 13991 14031 14199
mp 13992 14004 14200
mp 13964 13989 14201
mp 1952 1898 14202
intro 14203
gen 14204
mp 116 1898 14205
intro 14206
dne 14207
intro 14208
intro 14209
gen 14210
gen 14211
gen 14212
mp 227 13963 14213
intro 14214
+ 5 193
= 14216 0
= 193 0
imp 14217 14218
imp 217 14219
all 14220
= 11412 0
= 0 0
imp 14222 14223
ind 217
refl 0
law 14226
intro 14227
mp 14224 14225 14228
= 9 0
nz 8
law 14231
s 18
= 14233 1
+ 17 6
= 1 14235
addS 5 1
law 14237
refl 14216
law 14239
subst 14236 14216 9 14238 14240
subst 14234 14216 0 1898 14241
mp 14230 14232 14242
intro 14243
dne 14244
intro 14245
intro 14246
gen 14247
mp 14221 14229 14248
gen 14249
mp 219 14215 14250
intro 14251
spec 4628 1 4629
spec 10418 5 14253
spec 5645 1 5646
mp 108 14255 1898
mp 187 14256 1898
mp 186 14254 14257
mp 204 14258 1898
mp 6764 6765 14259
intro 14260
dne 14261
intro 14262
intro 14263
gen 14264
gen 14265
mp 215 14252 14266
intro 14267
mp 192 12921 1898
spec 1303 1 1898
+ 636 5
= 14271 1
= 1 133
refl 135
law 14274
subst 14273 135 17 1898 14275
subst 4237 17 135 14276 4245
= 14271 128
+ 51 6520
+ 112 193
+ 127 6
= 1 14281
= 14281 1
+ 112 313
+ 127 8953
= 14285 1
+ 51 113
+ 51 6325
= 14288 313
refl 14287
law 14290
subst 14289 113 6520 14115 14291
+ 127 313
+ 51 128
= 14293 14294
spec 9202 51 9203
spec 14295 1 14296
subst 14286 14287 14279 14292 14297
= 14281 128
refl 14280
law 14300
subst 14299 193 313 11426 14301
subst 14283 14284 14279 14298 14302
subst 14282 14280 14279 14303 14301
+ 9587 1
+ 8934 5
= 14306 1
+ 8934 1
= 14308 14294
spec 10825 112 10826
spec 14309 1 14310
subst 14307 14287 14279 14292 14311
= 14271 13
refl 740
law 14314
subst 14313 380 9587 9812 14315
subst 14272 14305 14279 14312 14316
subst 14272 14279 14280 14304 14317
subst 14278 193 5 12160 14318
subst 14272 135 17 14277 14319
mp 1264 14270 14320
intro 14321
mp 1305 1898 14322
intro 14323
gen 14324
mp 196 14269 14325
intro 14326
dne 14327
mp 1267 1898 14328
intro 14329
= 112 113
= 1 9798
refl 11382
law 14333
subst 14332 11382 17 11787 14334
subst 14331 0 1 12924 14335
subst 4912 25 5 1898 14336
mp 37 1898 14337
intro 14338
dne 14339
mp 1267 1898 14340
intro 14341
mp 192 14330 14342
intro 14343
dne 14344
mp 1267 1898 14345
intro 14346
gen 14347
mp 107 1898 14348
intro 14349
dne 14350
intro 14351
intro 14352
gen 14353
gen 14354
mp 211 14268 14355
intro 14356
= 8 168
imp 14358 89
all 14359
imp 14360 89
imp 238 14361
all 14362
imp 206 14363
all 14364
imp 97 89
imp 14366 13257
all 14367
ind 206
mp 97 1898 10424
intro 14370
dne 14371
intro 14372
gen 14373
mp 14368 14369 14374
= 25 380
imp 14376 89
all 14377
imp 14378 89
spec 175 1 1898
spec 174 17 14380
spec 13925 1 1898
= 637 6
imp 14383 89
all 14384
imp 14385 89
imp 710 14386
spec 175 17 1898
spec 14387 1 14388
mp 121 14389 1898
subst 4625 193 5 12160 14390
mp 1267 1898 14391
intro 14392
mp 369 14382 14393
mp 361 14381 14394
subst 13314 193 5 12160 14395
mp 14379 1898 14396
intro 14397
gen 14398
mp 196 14269 14399
intro 14400
dne 14401
mp 14361 1898 14402
intro 14403
spec 97 6 1898
subst 13241 0 1 12924 14405
mp 14361 1898 14406
intro 14407
mp 192 14404 14408
intro 14409
dne 14410
intro 14411
gen 14412
intro 14413
gen 14414
mp 14365 14375 14415
mp 207 14357 14416
intro 14417
imp 14218 89
= 6 193
imp 14420 89
all 14421
imp 14422 89
imp 14419 14423
imp 198 14424
all 14425
imp 14223 89
= 0 193
imp 14428 89
all 14429
imp 14430 89
imp 14427 14431
ind 198
mp 14223 1898 14227
intro 14434
dne 14435
intro 14436
mp 14432 14433 14437
= 193 193
spec 14421 1 1898
refl 193
law 14441
mp 14439 14440 14442
intro 14443
intro 14444
intro 14445
gen 14446
mp 14426 14438 14447
mp 199 14418 14448
intro 14449
mp 186 14254 1898
spec 110 1 1898
spec 109 5 14452
subst 4351 5 1 1898 4353
mp 3373 14453 14454
mp 204 14451 14455
mp 6764 6765 14456
intro 14457
intro 14458
gen 14459
gen 14460
mp 190 14450 14461
intro 14462
nz 1
law 14464
= 14216 11380
+ 1 6
= 14467 11412
= 6 0
imp 14468 14469
+ 1 168
= 14471 13
= 168 5
imp 14472 14473
all 14474
spec 46 193 1898
spec 14475 0 14476
spec 14470 5 14477
= 14235 1
= 1 11382
refl 11380
law 14481
subst 14480 11380 5 11386 14482
subst 11358 5 11380 14483 1898
+ 17 8953
= 14485 1
+ 17 313
= 14487 11368
spec 9043 51 9044
spec 14488 1 14489
subst 14486 10276 11355 11366 14490
= 14235 25
subst 14492 193 313 11426 14240
subst 14479 10275 11355 14491 14493
subst 14479 11355 7 11401 14494
subst 14479 7 11380 14484 14495
mp 14466 14478 14496
mp 14218 14465 14497
mp 89 1898 14498
intro 14499
gen 14500
mp 179 1898 14501
intro 14502
dne 14503
intro 14504
gen 14505
mp 182 14463 14506
intro 14507
spec 13598 1 1898
+ 380 5
= 14510 193
= 1 135
refl 25
law 14513
subst 14512 25 5 1898 14514
subst 4351 5 25 14515 4353
= 14510 1
+ 51 42
s 25
s 135
= 1 14520
= 14520 1
+ 42 51
+ 5 112
+ 14524 51
= 14525 1
+ 1 11359
spec 10277 17 10279
+ 1 11377
+ 5 9794
= 14530 8
refl 14529
law 14532
subst 14531 11377 11359 11782 14533
+ 14524 1
= 14535 9041
spec 22 17 8734
spec 14536 51 14537
subst 14526 14529 14527 14534 14538
subst 14526 14527 14518 14528 14539
s 42
= 1 14525
+ 42 0
s 14543
+ 14524 0
s 14545
= 14546 193
add0 42
law 14548
refl 14544
law 14550
subst 14547 14543 42 14549 14551
addS 42 0
law 14553
subst 14526 14544 14541 14552 14554
refl 14523
law 14556
subst 14542 14523 14541 14555 14557
= 14520 193
spec 6521 1 6522
refl 14519
law 14561
subst 14559 25 42 14560 14562
subst 14522 14541 14523 14558 14563
subst 14522 14523 14518 14540 14564
subst 14521 14519 14518 14565 14562
+ 9587 5
= 14567 1
+ 51 135
= 14569 313
refl 11368
law 14571
subst 14570 25 42 14560 14572
= 14305 14287
spec 10825 17 10826
spec 14574 1 14575
subst 14568 11368 14518 14573 14576
= 14510 13
refl 169
law 14579
subst 14578 168 11359 11797 14580
subst 14517 11367 14518 14577 14581
subst 14517 14518 14519 14566 14582
subst 14511 25 5 14516 14583
mp 170 14509 14584
intro 14585
mp 13600 1898 14586
intro 14587
gen 14588
mp 107 1898 14589
intro 14590
dne 14591
intro 14592
gen 14593
gen 14594
mp 176 14508 14595
intro 14596
spec 130 1 1898
+ 113 5
= 14599 18
= 9510 113
= 6325 112
imp 14601 14602
= 6199 8
= 6198 5
imp 14604 14605
all 14606
spec 40 113 1898
spec 14607 17 14608
spec 14603 5 14609
+ 6325 17
= 14611 1
+ 1 14524
+ 133 5
= 1 14614
= 14614 1
+ 17 127
+ 14617 5
= 14618 1
+ 5 6520
spec 32 112 9059
+ 17 6325
= 14622 25
refl 9041
law 14624
subst 14623 113 6520 14115 14625
+ 14617 1
+ 17 128
= 14627 14628
spec 8692 112 8693
spec 14629 1 14630
subst 14619 9041 14620 14626 14631
subst 14619 14620 14613 14621 14632
= 14614 13
spec 9190 5 9191
refl 159
law 14636
subst 14634 135 14524 14635 14637
subst 14616 14535 14613 14633 14638
subst 14615 159 14613 14639 14637
+ 6520 5
+ 14037 17
= 14642 1
+ 1 135
+ 5 133
= 14645 8
refl 14644
law 14647
subst 14646 135 14524 14635 14648
+ 14037 1
= 14650 9211
spec 22 112 8734
spec 14651 5 14652
subst 14643 14644 14613 14649 14653
= 14611 42
refl 14599
law 14656
subst 14655 113 6520 14115 14657
subst 14612 14641 14613 14654 14658
subst 14612 14613 159 14640 14659
subst 14612 159 18 1898 14660
mp 14600 14610 14661
mp 114 14598 14662
intro 14663
mp 132 1898 14664
intro 14665
gen 14666
mp 162 1898 14667
intro 14668
dne 14669
intro 14670
gen 14671
gen 14672
gen 14673
mp 167 14597 14674
intro 14675
* 446 112
+ 14677 1
= 14678 146
imp 14679 89
all 14680
imp 14681 89
* 590 127
+ 14683 1
= 14684 14677
imp 14685 89
all 14686
imp 14687 89
+ 9420 9293
+ 14677 14689
= 14690 146
spec 14686 14689 1898
+ 9443 64
+ 14683 14693
= 14694 2122
= 1 8583
refl 553
law 14697
subst 14696 553 127 1898 14698
subst 3728 127 553 14699 3892
* 8583 5
+ 9443 14701
+ 14683 14702
* 8583 1
= 14703 14704
= 1 6325
refl 113
law 14707
subst 14706 113 17 1898 14708
subst 4237 17 113 14709 4245
= 14703 1
+ 9420 9558
+ 3660 14712
+ 64 14713
* 553 113
* 8583 6325
= 1 14716
= 14716 1
+ 5 446
* 14719 6520
+ 17 590
* 14721 14037
= 14722 1
+ 64 9420
+ 3660 9558
+ 14724 14725
+ 2088 9443
* 127 590
+ 3298 14728
+ 14727 14729
= 14730 1
+ 9420 14725
+ 64 14732
+ 9443 14729
+ 2088 14734
= 14735 9461
+ 9443 8662
+ 3298 10810
= 14737 14738
spec 11841 3660 11842
spec 14739 9558 14740
refl 14733
law 14742
subst 14736 14732 14713 14741 14743
+ 14727 1
= 14745 14137
spec 9578 9420 9579
spec 14746 14725 14747
subst 14731 14733 14714 14744 14748
* 5 6520
* 446 6520
+ 14750 14751
* 17 14037
* 590 14037
+ 14753 14754
= 14755 1
+ 14724 14751
+ 14727 14754
= 14758 14745
= 14754 1
+ 8950 14677
+ 3306 14683
= 14762 1
+ 3660 14677
+ 3298 14683
= 14765 8662
spec 2099 112 2100
refl 14764
law 14768
subst 14766 14677 9558 14767 14769
+ 1 14683
= 14762 14771
refl 14761
law 14773
subst 14772 8950 3660 9275 14774
subst 14763 14764 14725 14770 14775
* 590 8
+ 3306 2071
= 14777 14778
* 597 8
+ 2132 2070
= 14780 14781
all 14782
spec 74 446 1898
spec 14783 1 14784
spec 14779 112 14785
subst 14760 14761 14725 14776 14786
refl 14757
law 14788
subst 14759 14751 14725 14787 14789
+ 1 14754
= 14755 14791
= 14753 1
+ 59 9420
+ 69 9443
= 14795 11661
refl 14794
law 14797
subst 14796 59 64 10870 14798
spec 8802 1 8803
spec 72 112 14800
subst 14793 14794 14724 14799 14801
refl 14752
law 14803
subst 14792 14750 14724 14802 14804
subst 14756 14757 14726 14790 14805
* 14721 1
+ 70 2071
= 14807 14808
* 135 1
+ 335 59
= 14810 14811
all 14812
spec 80 5 1898
spec 14813 446 14814
spec 14809 6520 14815
subst 14723 14752 14726 14806 14816
subst 14723 14726 14714 14749 14817
* 14719 113
* 14721 6325
= 14820 14807
refl 14819
law 14822
subst 14821 113 6520 14115 14823
* 1 6325
= 14716 14825
spec 8896 5 8897
refl 14715
law 14828
subst 14826 553 14719 14827 14829
subst 14718 14819 14720 14824 14830
subst 14718 14720 14714 14818 14831
subst 14717 14715 14714 14832 14829
+ 3660 9420
+ 64 14834
+ 9558 14835
+ 3298 9443
+ 2088 14837
+ 14728 14838
= 14839 1
+ 9558 14834
+ 64 14841
+ 14728 14837
+ 2088 14843
= 14844 9461
= 14843 1
+ 9558 9420
+ 3660 14847
+ 14728 9443
+ 3298 14849
= 14850 8662
+ 14728 1
+ 1 14728
= 14852 14853
spec 15 9558 1898
spec 14854 9420 14855
refl 14848
law 14857
subst 14851 14847 14712 14856 14858
+ 14728 8662
+ 3298 14852
= 14860 14861
* 446 597
+ 14863 8
+ 14863 1
+ 5 14865
= 14864 14866
all 14867
spec 34 9558 1898
spec 14868 3660 14869
spec 14862 9420 14870
subst 14846 14848 14713 14859 14871
refl 14842
law 14873
subst 14845 14841 14713 14872 14874
+ 14728 9461
+ 2088 14852
= 14876 14877
spec 14868 64 14869
spec 14878 14834 14879
subst 14840 14842 14714 14875 14880
* 553 1
+ 9420 14882
+ 9558 14883
+ 14728 14702
= 14885 14852
= 14702 1
+ 64 3660
+ 9420 14888
+ 2088 3298
+ 9443 14890
= 14891 1
+ 9420 3660
+ 64 14893
+ 9443 3298
+ 2088 14895
= 14896 9461
spec 11662 3660 11663
refl 14894
law 14899
subst 14897 14893 14834 14898 14900
spec 14138 3660 14139
subst 14892 14894 14835 14901 14902
= 14702 10810
= 14701 1
* 14719 1
* 14721 5
= 14907 1
+ 59 8950
+ 69 3306
= 14910 1
+ 64 8950
+ 2088 3306
= 14913 9461
refl 14912
law 14915
subst 14914 8950 3660 9275 14916
= 14910 9279
refl 14909
law 14919
subst 14918 59 64 10870 14920
subst 14911 14912 14888 14917 14921
spec 14809 1 14815
subst 14908 14909 14888 14922 14923
= 14701 64
refl 14882
law 14926
subst 14925 553 14719 14827 14927
subst 14905 14906 14888 14924 14928
refl 14883
law 14930
subst 14904 14882 14888 14929 14931
subst 14887 14889 14835 14903 14932
refl 14884
law 14934
subst 14886 14883 14835 14933 14935
+ 1 14702
= 14703 14937
+ 14677 14883
refl 14939
law 14940
subst 14938 14677 9558 14767 14941
subst 14711 14884 14836 14936 14942
subst 14711 14836 14714 14881 14943
subst 14711 14714 14715 14833 14944
subst 14705 113 17 14710 14945
subst 14695 553 127 14700 14946
mp 14691 14692 14947
intro 14948
mp 14688 1898 14949
intro 14950
gen 14951
mp 116 1898 14952
intro 14953
dne 14954
mp 14682 1898 14955
intro 14956
gen 14957
mp 131 1898 14958
intro 14959
dne 14960
intro 14961
intro 14962
gen 14963
gen 14964
gen 14965
gen 14966
mp 158 14676 14967
intro 14968
+ 1177 1
= 14970 133
imp 14971 89
all 14972
imp 14973 89
+ 590 127
+ 14975 1
= 14976 1177
imp 14977 89
all 14978
imp 14979 89
+ 1177 8
= 14981 133
spec 14978 8 1898
+ 14975 18
= 14984 6520
+ 8583 1
= 14984 14986
= 14984 1
+ 112 446
+ 5 14989
+ 1 14990
+ 553 113
+ 8583 6325
= 1 14993
= 14993 1
+ 14719 6520
+ 14721 14037
= 14997 1
+ 1 14989
+ 5 14999
spec 32 14989 9059
+ 446 6520
+ 5 15002
+ 590 14037
+ 17 15004
= 15005 25
= 15004 1
+ 1 1177
+ 5 14975
= 15009 8
spec 8896 112 8897
refl 15008
law 15012
subst 15010 1177 14989 15011 15013
+ 590 8
+ 5 1030
= 15015 15016
+ 597 8
+ 5 4599
= 15018 15019
all 15020
spec 34 446 1898
spec 15021 1 15022
spec 15017 112 15023
subst 15007 15008 14999 15014 15024
refl 15003
law 15026
subst 15006 15002 14999 15025 15027
+ 14721 1
+ 17 1030
= 15029 15030
spec 8692 446 8693
spec 15031 6520 15032
subst 14998 15003 15000 15028 15033
subst 14998 15000 14991 15001 15034
+ 14719 113
+ 14721 6325
= 15037 15029
refl 15036
law 15039
subst 15038 113 6520 14115 15040
+ 1 6325
= 14993 15042
refl 14992
law 15044
subst 15043 553 14719 14827 15045
subst 14995 15036 14996 15041 15046
subst 14995 14996 14991 15035 15047
subst 14994 14992 14991 15048 15045
+ 14989 13
+ 127 590
+ 15051 8743
= 15052 1
+ 1 14719
+ 112 15054
+ 5 14721
+ 127 15056
= 15057 1
+ 112 14719
+ 1 15059
+ 127 14721
+ 5 15061
= 15062 8
+ 127 25
= 15064 14628
spec 9202 5 9203
spec 15065 446 15066
refl 15060
law 15068
subst 15063 15059 14990 15067 15069
spec 9212 14719 9213
subst 15058 15060 14991 15070 15071
+ 446 13
+ 112 15073
+ 590 8743
+ 127 15075
= 15076 128
= 15075 1
+ 1 553
+ 5 8583
= 15080 8
refl 15079
law 15082
subst 15081 553 14719 14827 15083
spec 15017 5 15023
subst 15078 15079 15054 15084 15085
refl 15074
law 15087
subst 15077 15073 15054 15086 15088
+ 15051 1
+ 127 1030
= 15090 15091
+ 553 1
= 15093 9199
all 15094
spec 23 112 1898
spec 15095 446 15096
spec 15092 13 15097
subst 15053 15074 15055 15089 15098
subst 15053 15055 14991 15072 15099
+ 14989 8
+ 15051 18
= 15102 15090
refl 15101
law 15104
subst 15103 8 13 9001 15105
+ 1 18
= 14984 15107
refl 14981
law 15109
subst 15108 1177 14989 15011 15110
subst 14988 15101 15050 15106 15111
subst 14988 15050 14991 15100 15112
subst 14988 14991 14992 15049 15113
subst 14987 113 17 14710 15114
subst 14985 553 127 14700 15115
mp 14982 14983 15116
intro 15117
mp 14980 1898 15118
intro 15119
gen 15120
mp 116 1898 15121
intro 15122
dne 15123
mp 14974 1898 15124
intro 15125
gen 15126
mp 131 1898 15127
intro 15128
dne 15129
intro 15130
intro 15131
gen 15132
gen 15133
gen 15134
gen 15135
mp 145 14969 15136
intro 15137
= 9210 17
spec 13513 8 1898
+ 446 18
= 15141 1
= 15141 13
= 1 6198
subst 15144 6325 112 1898 6332
refl 112
law 15146
subst 10611 112 6325 15145 15147
+ 1 14037
+ 6198 5
= 1 15150
= 15150 1
+ 6517 5
= 15153 1
+ 5 3867
spec 32 127 9059
+ 17 553
= 15157 25
spec 8966 1 8967
refl 9211
law 15160
subst 15158 128 3867 15159 15161
+ 6517 1
+ 17 1671
= 15163 15164
spec 8692 127 8693
spec 15165 1 15166
subst 15154 9211 15155 15162 15167
subst 15154 15155 15149 15156 15168
= 15150 13
spec 8966 5 8967
refl 9510
law 15172
subst 15170 6325 14037 15171 15173
subst 15152 14650 15149 15169 15174
subst 15151 9510 15149 15175 15173
+ 127 13
+ 446 8743
= 15178 1
+ 5 6198
= 15180 8
refl 15042
law 15182
subst 15181 6325 14037 15171 15183
all 15017
spec 34 127 1898
spec 15185 1 15186
spec 9201 5 15187
subst 15179 15042 15149 15184 15188
= 15141 1671
refl 9210
law 15191
subst 15190 8 13 9001 15192
subst 15142 15177 15149 15189 15193
subst 15142 15149 9510 15176 15194
subst 15143 6325 112 15148 15195
subst 15142 113 17 14710 15196
mp 15139 15140 15197
intro 15198
mp 13515 1898 15199
intro 15200
gen 15201
mp 116 1898 15202
intro 15203
dne 15204
mp 8259 1898 15205
intro 15206
gen 15207
mp 116 1898 15208
intro 15209
dne 15210
intro 15211
intro 15212
gen 15213
gen 15214
gen 15215
mp 126 15138 15216
intro 15217
= 11380 1
spec 106 0 1898
= 11382 1
subst 15221 5 1 1898 11386
mp 15219 15220 15222
intro 15223
intro 15224
gen 15225
gen 15226
mp 111 15218 15227
intro 15228
= 11407 193
spec 100 51 1898
= 1 6
subst 15232 193 313 11426 14442
subst 11411 313 193 15233 11409
mp 15230 15231 15234
intro 15235
gen 15236
mp 103 15229 15237
intro 15238
spec 95 1 1898
spec 3 1 1898
mp 3 15240 15241
intro 15242
gen 15243
mp 98 15239 15244
intro 15245
= 11412 1
spec 90 0 1898
mp 15247 15248 11416
intro 15249
gen 15250
mp 93 15246 15251
intro 15252
* 69 193
* 17 221
= 15254 15255
imp 84 15256
all 15257
* 59 0
* 1 0
* 5 15260
= 15259 15261
ind 84
* 69 0
= 15264 1
* 5 0
* 17 0
= 15267 70
= 1 15266
mul0 1
law 15270
refl 15260
law 15272
subst 15269 15260 0 15271 15273
refl 15266
law 15275
subst 15268 0 15260 15274 15276
= 1 15267
mul0 5
law 15279
subst 15278 15266 0 15280 15276
subst 1965 15266 15261 15277 15281
mul0 59
law 15283
subst 15265 0 15261 15282 15284
mp 15262 15263 15285
* 430 6
= 15287 1
+ 82 69
* 430 5
+ 15290 430
= 15291 1
+ 83 69
+ 12083 430
= 15294 1
+ 59 5
* 17 15296
+ 69 17
* 112 15298
= 15299 335
= 1 14011
mulS 5 1
law 15302
refl 221
law 15304
subst 15301 221 15296 15303 15305
refl 15297
law 15307
subst 15300 15296 221 15306 15308
= 1 15299
+ 69 1
* 112 15311
+ 12083 335
= 15312 15313
spec 9646 59 9647
spec 15314 5 15315
subst 15310 15297 15293 15316 15308
subst 15295 15297 15255 15309 15317
= 15291 11164
refl 15289
law 15320
subst 15319 82 83 1898 15321
subst 15292 15293 15255 15318 15322
mulS 69 1
law 15324
subst 15288 15289 15255 15323 15325
intro 15326
gen 15327
mp 15258 15286 15328
gen 15329
gen 15330
mp 87 15253 15331
intro 15332
+ 112 17
* 15334 5
= 15335 1
* 1 18
* 5 15334
= 15338 1
+ 10778 64
+ 9420 2088
= 15341 1
+ 70 64
+ 148 2088
+ 148 1
= 15344 15345
spec 66 1 1898
spec 65 5 15347
refl 15343
law 15349
subst 15346 64 59 15348 15350
= 15341 14091
spec 65 17 15347
refl 15340
law 15354
subst 15352 10778 70 15353 15355
subst 15342 15343 77 15351 15356
* 5 113
+ 9420 59
= 15358 15359
spec 73 17 8839
spec 15360 5 15361
subst 15339 15340 77 15357 15362
* 15334 1
* 1 15334
= 15364 15365
spec 66 18 1898
spec 15366 1 15367
subst 15336 15337 77 15363 15368
gen 15369
gen 15370
gen 15371
mp 81 15333 15372
intro 15373
* 17 14216
+ 69 220
= 15375 15376
imp 72 15377
all 15378
* 5 11412
+ 59 15266
= 15380 15381
ind 72
* 17 11380
= 15384 1
= 69 1
+ 59 0
+ 69 0
= 15388 15311
refl 15387
law 15390
subst 15389 0 15266 15281 15391
= 1 15388
add0 59
law 15394
subst 15393 15387 59 15395 15391
subst 15386 15387 15381 15392 15396
= 15384 70
refl 15380
law 15399
subst 15398 11412 1 11416 15400
subst 15385 59 15381 15397 15401
mp 15382 15383 15402
* 112 14235
= 15404 1
* 17 9
* 112 14233
= 15407 1
+ 68 17
* 112 18
+ 15410 112
= 15411 1
+ 71 17
+ 430 148
+ 15414 112
= 15415 1
+ 70 17
+ 69 15417
+ 148 112
+ 430 15419
+ 430 1
= 15420 15421
mulS 17 1
law 15423
subst 13931 220 15417 15424 13933
refl 15418
law 15426
subst 15422 15417 220 15425 15427
+ 15414 1
+ 430 15345
= 15429 15430
+ 3540 5
+ 15432 1
+ 3540 8
= 15433 15434
all 15435
spec 23 69 1898
spec 15436 70 15437
spec 15431 17 15438
subst 15416 15418 15376 15428 15439
= 15411 6520
refl 15409
law 15442
subst 15441 68 71 1898 15443
subst 15412 15413 15376 15440 15444
mulS 17 8
law 15446
subst 15408 15409 15376 15445 15447
= 15404 335
refl 15375
law 15450
subst 15449 14216 9 14238 15451
subst 15405 15406 15376 15448 15452
intro 15453
gen 15454
mp 15379 15403 15455
gen 15456
gen 15457
mp 75 15374 15458
intro 15459
= 221 12944
imp 65 15461
all 15462
= 15260 48
ind 65
= 15266 1
* 0 5
= 1 15467
spec 49 1 1898
refl 48
law 15470
subst 15468 48 0 15469 15471
subst 15466 0 48 15472 15271
mp 15464 15465 15473
= 14011 1
= 15298 1
+ 64 5
= 1 5661
spec 62 1 1898
spec 61 5 15479
refl 12944
law 15481
subst 15478 12944 15477 15480 15482
= 15298 42
refl 15296
law 15485
subst 15484 59 64 1898 15486
subst 15476 15477 12944 15483 15487
subst 15475 15296 12944 15488 15303
intro 15489
gen 15490
mp 15463 15474 15491
gen 15492
mp 67 15460 15493
intro 15494
* 6 193
+ 221 193
= 15496 15497
imp 61 15498
all 15499
+ 15260 0
= 13067 15501
ind 61
= 13071 1
+ 15266 0
= 1 15505
add0 15260
law 15507
refl 15501
law 15509
subst 15506 15501 15260 15508 15510
subst 1965 15260 15501 15511 15274
subst 15504 0 15501 15512 13075
mp 15502 15503 15513
* 168 6
= 15515 1
+ 278 168
= 15517 1
+ 60 6
+ 69 5
+ 15520 168
= 15521 1
+ 60 5
s 15523
+ 15520 17
s 15525
= 15526 1
+ 15296 1
s 15528
+ 15298 5
s 15530
= 15531 1
+ 15296 193
+ 15298 6
= 15534 14467
refl 15533
law 15536
subst 15535 15296 221 15306 15537
= 1 15534
addS 15296 1
law 15540
subst 15539 15533 15529 15541 15537
subst 15532 15533 15497 15538 15542
= 15526 193
+ 15520 1
+ 15311 5
= 15545 15546
+ 523 1
+ 15421 5
= 15548 15549
all 15550
spec 29 59 1898
spec 15551 1 15552
spec 15547 5 15553
refl 15524
law 15555
subst 15544 15523 15528 15554 15556
subst 15527 15529 15497 15543 15557
addS 60 5
law 15559
subst 15522 15524 15497 15558 15560
= 15517 14471
subst 15562 58 60 1898 13195
subst 15518 15519 15497 15561 15563
mulS 6 1
law 15565
subst 15516 13193 15497 15564 15566
intro 15567
gen 15568
mp 15500 15514 15569
gen 15570
mp 63 15495 15571
intro 15572
* 51 193
= 15574 193
imp 56 15575
all 15576
* 51 0
= 15578 0
ind 56
mul0 51
law 15581
mp 15579 15580 15582
* 51 6
= 15584 1
+ 55 51
+ 244 51
= 15587 1
+ 55 0
s 15589
+ 244 0
s 15591
= 15592 1
s 55
= 245 193
refl 15594
law 15596
subst 15595 55 1 1898 15597
= 15592 193
add0 55
law 15600
refl 15590
law 15602
subst 15599 15589 55 15601 15603
subst 15593 15594 193 15598 15604
addS 55 0
law 15606
subst 15588 15590 193 15605 15607
mulS 51 1
law 15609
subst 15585 15586 193 15608 15610
intro 15611
gen 15612
mp 15577 15583 15613
mp 57 15573 15614
intro 15615
= 8785 1
+ 15260 1
+ 15266 5
= 15619 1
= 15619 13
refl 15618
law 15622
subst 15621 15260 0 15271 15623
subst 15620 2 1 15241 15624
mulS 1 0
law 15626
subst 15617 15618 1 15625 15627
gen 15628
mp 54 15616 15629
intro 15630
* 0 193
= 15632 0
imp 49 15633
all 15634
* 0 0
= 15636 0
ind 49
mul0 0
law 15639
mp 15637 15638 15640
* 0 6
= 15642 1
+ 48 0
+ 15467 0
= 15645 1
add0 48
law 15647
subst 15646 48 0 1898 15648
mulS 0 1
law 15650
subst 15643 15644 0 15649 15651
intro 15652
gen 15653
mp 15635 15641 15654
mp 50 15631 15655
intro 15656
= 113 25
imp 15658 1952
= 128 8
imp 15660 13944
all 15661
spec 40 17 1898
spec 15662 5 15663
spec 15659 1 15664
= 135 1
= 14524 1
spec 14 5 11408
subst 15667 13 8 15668 1898
subst 15666 42 8 15669 14560
mp 36 15665 15670
intro 15671
gen 15672
gen 15673
gen 15674
mp 47 15657 15675
intro 15676
+ 17 193
= 15678 14216
imp 15679 37
imp 38 15680
all 15681
= 11380 11412
imp 15683 104
ind 38
subst 15221 11412 1 11416 1898
subst 1660 11380 1 15686 14483
intro 15687
mp 15684 15685 15688
= 14519 9
inj 25 8
law 15691
+ 112 6
= 15693 1
subst 15694 14216 9 14238 1898
= 1 15693
addS 17 1
law 15697
refl 15678
law 15699
subst 15696 15678 14519 15698 15700
subst 14522 15678 9 15695 15701
mp 15690 15692 15702
mp 36 1898 15703
intro 15704
intro 15705
gen 15706
mp 15682 15689 15707
gen 15708
gen 15709
mp 41 15677 15710
intro 15711
+ 112 18
= 15713 1
+ 15334 5
= 15715 1
+ 8743 1
+ 17 112
+ 15718 1
= 15719 9488
spec 8692 17 8693
spec 15720 1 15721
= 15715 13
spec 6521 5 6522
refl 19
law 15725
subst 15723 18 8743 15724 15726
subst 15716 15717 31 15722 15727
= 1 15715
+ 15334 1
= 15730 9487
spec 9512 5 9513
spec 15731 1 15732
subst 15729 19 20 15733 15726
subst 15714 19 31 15728 15734
gen 15735
gen 15736
gen 15737
mp 35 15712 15738
intro 15739
+ 17 13
+ 135 17
= 1 15742
spec 9512 1 9513
spec 8691 5 15744
refl 26
law 15746
subst 15743 26 15741 15745 15747
= 15713 113
refl 20
law 15750
subst 15749 8 13 9001 15751
subst 15714 15741 26 15748 15752
subst 15716 20 26 15753 15733
gen 15754
gen 15755
gen 15756
mp 30 15740 15757
intro 15758
+ 18 193
+ 17 14216
= 15760 15761
imp 21 15762
all 15763
+ 8 0
+ 5 11412
= 15765 15766
ind 21
+ 18 0
= 15769 1
= 18 25
= 1 11380
refl 11412
law 15773
subst 15772 11412 1 11416 15774
refl 8
law 15776
subst 15771 1 11412 15775 15777
add0 8
law 15779
subst 15770 8 15766 15778 15780
mp 15767 15768 15781
+ 15334 6
= 15783 1
s 19
s 15715
= 15786 1
s 20
s 15713
= 15789 1
+ 17 9
+ 112 14233
= 15792 113
refl 15791
law 15794
subst 15793 9 14216 14241 15795
= 1 15792
addS 17 8
law 15798
subst 15797 15791 15788 15799 15795
subst 15790 15791 15761 15796 15800
= 15786 193
refl 15785
law 15803
subst 15802 19 20 1898 15804
subst 15787 15788 15761 15801 15805
addS 18 1
law 15807
subst 15784 15785 15761 15806 15808
intro 15809
gen 15810
mp 15764 15782 15811
gen 15812
gen 15813
mp 24 15759 15814
intro 15815
= 14216 11350
imp 14 15817
all 15818
= 11412 2
ind 14
+ 0 5
= 1 15822
refl 2
law 15824
subst 15823 2 1 15241 15825
subst 15219 1 2 15826 11416
mp 15820 15821 15827
s 13
= 1 11353
spec 11 1 1898
spec 10 5 15831
subst 15830 11350 15829 15832 11428
= 14233 193
refl 9
law 15835
subst 15834 8 13 1898 15836
subst 14234 15829 11350 15833 15837
subst 14479 9 11350 15838 14238
intro 15839
gen 15840
mp 15819 15828 15841
gen 15842
mp 16 15816 15843
intro 15844
+ 6 193
s 14216
= 15846 15847
imp 10 15848
all 15849
+ 193 0
= 15851 11413
ind 10
+ 6 0
= 15854 1
subst 14420 1 11412 15775 14442
add0 193
law 15857
subst 15855 193 11413 15856 15858
mp 15852 15853 15859
+ 168 6
= 15861 1
s 7
s 11356
= 15864 1
s 9
s 14233
= 15867 193
refl 15866
law 15869
subst 15868 9 14216 14241 15870
= 15864 193
refl 15863
law 15873
subst 15872 7 9 1898 15874
subst 15865 15866 15847 15871 15875
addS 6 1
law 15877
subst 15862 15863 15847 15876 15878
intro 15879
gen 15880
mp 15850 15860 15881
gen 15882
mp 12 15845 15883
intro 15884
+ 0 193
= 15886 193
imp 3 15887
all 15888
+ 0 0
= 15890 0
ind 3
add0 0
law 15893
mp 15891 15892 15894
+ 0 6
= 15896 1
s 2
s 15822
= 15899 193
refl 15898
law 15901
subst 15900 2 1 1898 15902
addS 0 1
law 15904
subst 15897 15898 193 15903 15905
intro 15906
gen 15907
mp 15889 15895 15908
mp 4 15885 15909"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n1 = n2)))))) :=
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
