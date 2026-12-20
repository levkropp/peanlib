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
= 2 0
v n2
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
v n1
s 14
+ 15 7
= 16 2
imp 17 10
all 18
imp 19 10
v n3
* 2 21
+ 22 7
v n5
= 23 24
imp 25 10
imp 20 26
imp 27 10
imp 28 10
all 29
imp 30 10
imp 13 31
imp 32 10
imp 6 33
imp 34 10
v n4
+ 36 7
= 37 21
imp 38 10
all 39
imp 40 10
s 24
+ 42 7
= 43 36
imp 44 10
all 45
imp 46 10
= 14 0
imp 47 48
= 37 24
imp 50 10
all 51
imp 52 10
v n7
+ 54 21
v n8
= 55 56
+ 2 7
* 1 14
s 59
= 58 60
imp 61 10
all 62
imp 63 10
* 7 60
+ 65 1
= 4 66
imp 67 10
all 68
imp 69 10
imp 70 10
imp 64 71
imp 72 10
s 4
+ 74 7
v n13
= 75 76
imp 77 10
all 78
imp 79 10
* 74 21
s 81
= 16 82
imp 83 10
all 84
imp 85 10
* 7 82
+ 87 14
= 36 88
imp 89 10
all 90
imp 91 10
imp 92 10
imp 86 93
imp 94 10
* 74 14
s 96
+ 97 7
s 74
* 99 21
s 100
= 98 101
imp 102 10
all 103
imp 104 10
* 7 101
+ 106 96
= 36 107
imp 108 10
all 109
imp 110 10
imp 111 10
imp 105 112
imp 113 10
imp 95 114
imp 80 115
all 116
all 117
v n11
s 119
* 120 14
s 121
= 43 122
imp 123 10
all 124
imp 125 10
* 7 122
+ 127 24
= 4 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
imp 135 10
imp 118 136
imp 137 10
imp 138 10
imp 73 139
imp 140 10
imp 141 10
all 142
imp 143 10
imp 144 10
all 145
imp 146 10
v n12
= 75 148
imp 149 10
all 150
imp 151 10
imp 152 115
all 153
all 154
s 36
+ 156 7
v n10
s 158
* 159 14
s 160
= 157 161
imp 162 10
all 163
imp 164 10
* 7 161
+ 166 36
= 4 167
imp 168 10
all 169
imp 170 10
imp 171 10
imp 165 172
imp 173 10
imp 174 10
imp 155 175
imp 176 10
imp 177 10
imp 73 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 183 10
all 184
imp 185 10
= 75 56
imp 187 10
all 188
imp 189 10
imp 190 115
all 191
all 192
s 21
+ 194 7
v n6
s 196
* 197 14
s 198
= 195 199
imp 200 10
all 201
imp 202 10
* 7 199
+ 204 21
= 4 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 212 10
imp 193 213
imp 214 10
imp 215 10
imp 73 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
* 14 7
* 225 24
= 226 4
imp 227 10
imp 224 228
imp 229 10
imp 230 10
imp 186 231
imp 232 10
imp 233 10
imp 147 234
imp 235 10
imp 236 10
imp 57 237
imp 238 10
imp 239 10
all 240
imp 241 10
imp 242 10
all 243
imp 244 10
imp 245 10
all 246
imp 247 10
imp 248 10
all 249
imp 250 10
imp 53 251
imp 252 10
imp 49 253
imp 254 10
= 43 21
imp 256 10
all 257
imp 258 10
= 7 0
imp 259 260
+ 21 7
= 262 24
imp 263 10
all 264
imp 265 10
+ 196 21
= 267 56
= 75 119
imp 269 10
all 270
imp 271 10
imp 272 115
all 273
all 274
v n9
s 276
* 277 14
s 278
= 157 279
imp 280 10
all 281
imp 282 10
* 7 279
+ 284 36
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 283 290
imp 291 10
imp 292 10
imp 275 293
imp 294 10
imp 295 10
imp 73 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
* 225 36
= 305 4
imp 306 10
imp 224 307
imp 308 10
imp 309 10
imp 304 310
imp 311 10
imp 312 10
imp 147 313
imp 314 10
imp 315 10
imp 268 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
all 322
imp 323 10
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
imp 266 330
imp 331 10
imp 261 332
imp 333 10
+ 4 7
= 335 14
imp 336 10
all 337
imp 338 10
imp 334 339
imp 255 340
imp 41 341
imp 35 342
all 343
all 344
all 345
all 346
all 347"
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
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 7 0
imp 1541 89
all 1542
imp 1543 89
= 51 0
imp 1544 1545
+ 0 112
= 1547 127
= 1046 1470
imp 1549 89
all 1550
imp 1551 89
+ 1475 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1468 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
= 637 245
imp 1573 89
all 1574
imp 1575 89
+ 250 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 300 1585
imp 1586 89
imp 1587 89
imp 258 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
* 59 51
= 1597 17
imp 1598 89
imp 1146 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1572 1605
imp 1606 89
imp 1607 89
imp 1548 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 97 1622
imp 1623 89
imp 1546 1624
imp 1625 89
all 1626
+ 380 17
= 1628 127
= 1046 127
imp 1630 89
all 1631
imp 1632 89
imp 1633 1306
= 128 446
imp 1635 89
all 1636
imp 1637 89
+ 597 112
= 1639 765
= 169 1047
imp 1641 89
all 1642
imp 1643 89
imp 1644 297
all 1645
all 1646
s 1179
* 1648 5
s 1649
= 1046 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 446
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 258 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 637 1323
imp 1676 89
all 1677
imp 1678 89
+ 1328 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1320 1688
imp 1689 89
imp 1690 89
imp 258 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 1378
imp 1700 89
imp 1701 89
imp 1675 1702
imp 1703 89
imp 1704 89
imp 1640 1705
imp 1706 89
imp 1707 89
all 1708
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
imp 1638 1719
imp 1720 89
imp 1634 1721
imp 1722 89
= 1046 636
imp 1724 89
all 1725
imp 1726 89
imp 1727 191
= 637 446
imp 1729 89
all 1730
imp 1731 89
+ 1022 112
= 1733 765
= 169 1085
imp 1735 89
all 1736
imp 1737 89
imp 1738 297
all 1739
all 1740
s 1321
* 1742 5
s 1743
= 637 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 127
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1741 1758
imp 1759 89
imp 1760 89
imp 258 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 1272
imp 1770 89
imp 1771 89
imp 1675 1772
imp 1773 89
imp 1774 89
imp 1734 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1732 1789
imp 1790 89
imp 1728 1791
imp 1792 89
s 638
+ 1794 1
= 1795 636
imp 1796 89
all 1797
imp 1798 89
imp 1799 216
= 1733 1222
= 169 1048
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
s 1648
* 1809 5
s 1810
= 1046 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 446
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1808 1825
imp 1826 89
imp 1827 89
imp 258 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
+ 446 127
* 59 1837
= 1838 17
imp 1839 89
imp 1146 1840
imp 1841 89
imp 1842 89
imp 1769 1843
imp 1844 89
imp 1845 89
imp 1836 1846
imp 1847 89
imp 1848 89
imp 1801 1849
imp 1850 89
imp 1851 89
all 1852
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
imp 642 1863
imp 1864 89
imp 1800 1865
imp 1866 89
imp 1793 1867
imp 1723 1868
imp 1629 1869
all 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1545
= 1436 127
imp 1495 1602
imp 1878 89
imp 1879 89
imp 1572 1880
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
= 637 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 740 127
imp 1908 89
all 1909
imp 1910 89
+ 848 112
= 1912 597
= 169 1648
imp 1914 89
all 1915
imp 1916 89
imp 1917 297
all 1918
all 1919
s 1187
* 1921 5
s 1922
= 637 1923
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
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1272
imp 1949 89
imp 1950 89
imp 1348 1951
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
+ 859 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 740 636
imp 1979 89
all 1980
imp 1981 89
= 1912 1022
= 1046 1744
imp 1984 89
all 1985
imp 1986 89
+ 1749 446
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1741 1996
imp 1997 89
imp 1998 89
imp 258 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1843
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
imp 1402 2032
all 2033
all 2034
all 2035
all 2036
imp 1296 89
all 2038
imp 2039 89
all 2040
all 2041
imp 457 201
imp 117 191
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
all 2050
all 2051
s 146
+ 2053 1
= 2054 148
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 322 2059
imp 1305 2060
all 2061
all 2062
all 2063
all 2064
imp 1977 191
imp 2007 1951
imp 2067 89
imp 2068 89
imp 1983 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1982 2083
imp 2084 89
imp 2066 2085
imp 2086 89
* 380 5
* 1 168
= 2088 2089
imp 2087 2090
imp 1402 2091
all 2092
all 2093
all 2094
all 2095
= 17 0
imp 1633 2097
* 59 590
= 2099 17
imp 2100 89
imp 1146 2101
imp 2102 89
imp 2103 89
imp 1699 2104
imp 2105 89
imp 2106 89
imp 1675 2107
imp 2108 89
imp 2109 89
imp 1640 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 1638 2124
imp 2125 89
imp 2098 2126
imp 2127 89
imp 1727 1306
imp 1769 1378
imp 2130 89
imp 2131 89
imp 1675 2132
imp 2133 89
imp 2134 89
imp 1734 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 1732 2149
imp 2150 89
imp 2129 2151
imp 2152 89
imp 1638 1308
+ 446 1
= 2155 127
imp 2156 89
all 2157
imp 2158 89
imp 2159 191
imp 2160 89
imp 2154 2161
imp 2162 89
* 5 380
= 2164 70
imp 2163 2165
imp 2153 2166
imp 2128 2167
all 2168
all 2169
all 2170
all 2171
all 2172
+ 69 1
= 2174 112
imp 2175 89
imp 501 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 326 2184
all 2185
all 2186
= 1 112
imp 2097 2188
+ 335 5
= 2190 127
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 501 2195
imp 2196 89
imp 571 2197
imp 2198 89
imp 2189 2199
imp 2200 89
imp 2178 2201
all 2202
all 2203
all 2204
all 2205
= 1 17
imp 1306 2207
+ 70 5
= 2209 112
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 234 2214
imp 2215 89
imp 322 2216
imp 2217 89
imp 2208 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
all 2223
all 2224
= 740 446
imp 2226 89
all 2227
imp 2228 89
* 127 112
+ 2230 17
= 2231 446
imp 2232 89
imp 2229 2233
imp 2234 89
= 7 446
imp 2236 89
all 2237
imp 2238 89
* 127 5
+ 2240 1
= 2241 446
imp 2242 89
imp 2239 2243
imp 2244 89
= 112 5
= 17 1
imp 2247 89
imp 2246 2248
imp 2249 89
imp 2245 2250
imp 2235 2251
all 2252
all 2253
all 2254
all 2255
all 2256
all 2257
imp 2097 1306
= 7 127
imp 2260 89
all 2261
imp 2262 89
+ 430 1
= 2264 127
imp 2265 89
imp 2263 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 571 2271
imp 2272 89
imp 2259 2273
imp 2274 89
imp 2201 2178
imp 2275 2276
imp 571 2277
all 2278
all 2279
all 2280
all 2281
imp 2201 2175
imp 2275 2283
all 2284
all 2285
all 2286
all 2287
imp 1306 191
imp 322 2181
imp 2290 89
imp 2289 2291
imp 2292 89
all 2176
imp 2294 89
imp 2293 2295
all 2296
all 2297
all 2298
= 242 0
imp 2300 2097
= 313 242
imp 2302 89
all 2303
imp 2304 89
= 7 242
imp 2306 89
all 2307
imp 2308 89
* 242 112
+ 2310 1
= 2311 446
imp 2312 89
imp 2309 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2305 2318
imp 2319 89
imp 2301 2320
imp 2321 89
imp 1793 108
imp 1723 2323
imp 1305 2324
imp 2322 2325
all 2326
all 2327
all 2328
all 2329
all 2330
imp 2300 1306
* 242 17
+ 2333 1
= 2334 127
imp 2335 89
imp 2309 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2305 2341
imp 2342 89
imp 2332 2343
imp 2344 89
+ 446 17
+ 2346 1
= 2347 127
imp 2348 89
all 2349
imp 2350 89
+ 848 1
= 2352 2346
imp 2353 89
all 2354
imp 2355 89
imp 2356 191
= 2347 590
imp 2358 89
all 2359
imp 2360 89
+ 765 446
+ 2362 112
= 2363 798
= 1046 1087
imp 2365 89
all 2366
imp 2367 89
+ 1092 446
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 1083 2377
imp 2378 89
imp 2379 89
imp 258 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
+ 1047 1036
= 169 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 297
all 2394
all 2395
+ 1179 765
s 2397
* 2398 5
s 2399
= 637 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 127
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2396 2414
imp 2415 89
imp 2416 89
imp 258 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 1272
imp 2426 89
imp 2427 89
imp 2388 2428
imp 2429 89
imp 2430 89
imp 2364 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2361 2445
imp 2446 89
imp 2357 2447
imp 2448 89
imp 2449 121
imp 2351 2450
all 2451
all 2452
imp 1427 2453
imp 2345 2454
all 2455
all 2456
all 2457
all 2458
hyp
= 2352 553
imp 2461 89
all 2462
imp 2463 89
imp 2464 1306
+ 553 1
= 2466 590
imp 2467 89
all 2468
imp 2469 89
+ 765 127
+ 2471 112
= 2472 798
+ 1047 798
= 169 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 297
all 2479
all 2480
+ 1179 597
s 2482
* 2483 5
s 2484
= 637 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 127
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 89
imp 2481 2499
imp 2500 89
imp 2501 89
imp 258 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 1378
imp 2511 89
imp 2512 89
imp 2388 2513
imp 2514 89
imp 2515 89
imp 2473 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2470 2530
imp 2531 89
imp 2465 2532
imp 2533 89
= 2466 127
imp 2535 89
all 2536
imp 2537 89
+ 590 17
+ 2539 1
= 2540 446
imp 2541 89
all 2542
imp 2543 89
= 1023 2539
imp 2545 89
all 2546
imp 2547 89
imp 2548 191
= 2540 597
imp 2550 89
all 2551
imp 2552 89
+ 798 446
+ 2554 112
= 2555 1036
+ 1076 1036
= 169 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 297
all 2562
all 2563
+ 1084 765
s 2565
* 2566 5
s 2567
= 637 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 127
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2564 2582
imp 2583 89
imp 2584 89
imp 258 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 1272
imp 2594 89
imp 2595 89
imp 1075 2596
imp 2597 89
imp 2598 89
imp 2556 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2553 2613
imp 2614 89
imp 2549 2615
imp 2616 89
imp 2617 710
imp 2544 2618
+ 597 17
+ 2620 1
= 2621 590
imp 2622 89
all 2623
imp 2624 89
+ 1222 1
= 2626 2620
imp 2627 89
all 2628
imp 2629 89
imp 2630 191
= 2621 765
imp 2632 89
all 2633
imp 2634 89
+ 1036 446
+ 2636 112
= 2637 1179
v n16
= 169 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 297
all 2644
all 2645
s 1076
* 2647 5
s 2648
= 1046 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 446
= 17 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
imp 2662 89
imp 2646 2663
imp 2664 89
imp 2665 89
imp 258 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
+ 1038 1036
= 169 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 297
all 2680
all 2681
+ 1047 765
s 2683
* 2684 5
s 2685
= 637 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 127
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 89
imp 2682 2700
imp 2701 89
imp 2702 89
imp 258 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 1272
imp 2712 89
imp 2713 89
imp 2674 2714
imp 2715 89
imp 2716 89
imp 2638 2717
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
imp 2728 89
all 2729
imp 2730 89
imp 2635 2731
imp 2732 89
imp 2631 2733
imp 2734 89
= 2155 5
imp 2736 89
all 2737
imp 2738 89
imp 2735 2739
imp 2625 2740
all 2741
= 2352 446
imp 2743 89
all 2744
imp 2745 89
imp 2746 2097
= 2155 590
imp 2748 89
all 2749
imp 2750 89
+ 765 112
= 2752 798
= 637 1650
imp 2754 89
all 2755
imp 2756 89
+ 1655 127
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2764 89
imp 2765 89
imp 1647 2766
imp 2767 89
imp 2768 89
imp 258 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 2104
imp 2778 89
imp 2779 89
imp 2388 2780
imp 2781 89
imp 2782 89
imp 2753 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2751 2797
imp 2798 89
imp 2747 2799
imp 2800 89
= 112 0
imp 2300 2802
* 242 127
+ 2804 1
= 2805 590
imp 2806 89
imp 2309 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2305 2812
imp 2813 89
imp 2803 2814
imp 2815 89
imp 2300 1028
* 242 446
+ 2818 1
= 2819 597
imp 2820 89
imp 2309 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2305 2826
imp 2827 89
imp 2817 2828
imp 2829 89
imp 1027 191
imp 1112 1272
imp 2832 89
imp 2833 89
imp 1075 2834
imp 2835 89
imp 2836 89
imp 1037 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 1034 2851
imp 2852 89
imp 2831 2853
imp 2854 89
+ 765 17
+ 2856 1
= 2857 597
imp 2858 89
all 2859
imp 2860 89
+ 1187 1
= 2862 2856
imp 2863 89
all 2864
imp 2865 89
imp 2866 191
= 2857 798
imp 2868 89
all 2869
imp 2870 89
+ 1179 446
+ 2872 112
= 2873 1084
v n17
= 169 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 297
all 2880
all 2881
s 1038
* 2883 5
s 2884
= 1046 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 446
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
imp 2901 89
imp 258 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
+ 2639 1036
= 169 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 297
all 2916
all 2917
+ 1076 765
s 2919
* 2920 5
s 2921
= 637 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 127
= 17 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 89
imp 2918 2936
imp 2937 89
imp 2938 89
imp 258 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 1272
imp 2948 89
imp 2949 89
imp 2910 2950
imp 2951 89
imp 2952 89
imp 2874 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2871 2967
imp 2968 89
imp 2867 2969
imp 2970 89
imp 2971 121
imp 2861 2972
all 2973
all 2974
imp 2855 2975
imp 2830 2976
= 2334 765
imp 2978 89
imp 2309 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2305 2984
imp 2985 89
imp 2332 2986
imp 2987 89
= 2626 597
imp 2989 89
all 2990
imp 2991 89
imp 2992 191
+ 597 1
= 2994 765
imp 2995 89
all 2996
imp 2997 89
+ 1036 112
= 2999 1179
= 637 1050
imp 3001 89
all 3002
imp 3003 89
+ 1055 127
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 1045 3013
imp 3014 89
imp 3015 89
imp 258 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 1272
imp 3025 89
imp 3026 89
imp 2674 3027
imp 3028 89
imp 3029 89
imp 3000 3030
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
imp 2998 3044
imp 3045 89
imp 2993 3046
imp 3047 89
+ 798 17
+ 3049 1
= 3050 127
imp 3051 89
all 3052
imp 3053 89
+ 1321 1
= 3055 3049
imp 3056 89
all 3057
imp 3058 89
imp 3059 191
= 3050 1036
imp 3061 89
all 3062
imp 3063 89
+ 1084 446
+ 3065 112
= 3066 1047
v n18
= 169 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 297
all 3073
all 3074
s 2639
* 3076 5
s 3077
= 1046 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 446
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
imp 3091 89
imp 3075 3092
imp 3093 89
imp 3094 89
imp 258 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
+ 2875 1036
= 169 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 297
all 3109
all 3110
+ 1038 765
s 3112
* 3113 5
s 3114
= 637 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 127
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3111 3129
imp 3130 89
imp 3131 89
imp 258 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 1272
imp 3141 89
imp 3142 89
imp 3103 3143
imp 3144 89
imp 3145 89
imp 3067 3146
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
imp 3157 89
all 3158
imp 3159 89
imp 3064 3160
imp 3161 89
imp 3060 3162
imp 3163 89
imp 3164 121
imp 3054 3165
all 3166
all 3167
imp 3048 3168
imp 2988 3169
all 3170
= 2334 798
imp 3172 89
imp 2309 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 2305 3178
imp 3179 89
imp 2332 3180
imp 3181 89
= 2862 112
imp 3183 89
all 3184
imp 3185 89
imp 3186 191
= 113 798
imp 3188 89
all 3189
imp 3190 89
= 1312 1084
imp 2910 1406
imp 3193 89
imp 3194 89
imp 3192 3195
imp 3196 89
imp 3197 89
all 3198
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
imp 3191 3209
imp 3210 89
imp 3187 3211
imp 3212 89
+ 1648 1
= 3214 2346
imp 3215 89
all 3216
imp 3217 89
imp 3218 191
= 2347 1179
imp 3220 89
all 3221
imp 3222 89
= 2363 1076
v n19
= 169 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 297
all 3230
all 3231
s 2875
* 3233 5
s 3234
= 1046 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 446
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
imp 3232 3249
imp 3250 89
imp 3251 89
imp 258 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 2428
imp 3261 89
imp 3262 89
imp 3224 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3223 3277
imp 3278 89
imp 3219 3279
imp 3280 89
imp 3281 121
imp 2351 3282
all 3283
all 3284
imp 3213 3285
imp 3182 3286
all 3287
all 3288
spec 2458 446 2460
spec 3289 127 3290
spec 3171 112 3291
spec 2977 17 3292
mp 2816 3293 2460
mp 2801 3294 2460
spec 2742 1 3295
spec 2619 5 3296
= 553 1
= 2540 5
imp 3299 89
all 3300
imp 3301 89
imp 3298 3302
spec 110 128 2460
spec 3303 112 3304
mp 129 3305 2460
mp 2538 3297 3306
= 1023 5
imp 3308 89
all 3309
imp 3310 89
imp 3311 2097
= 8 597
imp 3313 89
all 3314
imp 3315 89
= 1436 1036
imp 1495 2104
imp 3318 89
imp 3319 89
imp 1075 3320
imp 3321 89
imp 3322 89
imp 3317 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3316 3337
imp 3338 89
imp 3312 3339
imp 3340 89
= 1 553
refl 128
law 3343
subst 3342 128 112 2460 3344
subst 3341 112 128 3345 2460
mp 2534 3307 3346
mp 117 2460 3347
intro 3348
gen 3349
mp 131 2460 3350
intro 3351
dne 3352
intro 3353
intro 3354
intro 3355
intro 3356
gen 3357
gen 3358
gen 3359
gen 3360
gen 3361
intro 3362
+ 446 168
+ 3364 1
= 3365 127
imp 3366 89
all 3367
imp 3368 89
= 2352 3364
imp 3370 89
all 3371
imp 3372 89
imp 3373 191
= 3365 590
imp 3375 89
all 3376
imp 3377 89
+ 765 638
+ 3379 112
= 3380 798
+ 1047 1321
= 169 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 297
all 3387
all 3388
+ 1179 1222
s 3390
* 3391 5
s 3392
= 637 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 127
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 3406 89
imp 3389 3407
imp 3408 89
imp 3409 89
imp 258 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 1272
imp 3419 89
imp 3420 89
imp 2388 3421
imp 3422 89
imp 3423 89
imp 3381 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3378 3438
imp 3439 89
imp 3374 3440
imp 3441 89
imp 3442 121
imp 3369 3443
all 3444
imp 2452 3445
all 3446
+ 127 0
+ 3448 1
= 3449 112
imp 3450 89
all 3451
imp 3452 89
= 1046 3448
imp 3454 89
all 3455
imp 3456 89
imp 3457 191
= 3449 446
imp 3459 89
all 3460
imp 3461 89
+ 597 0
+ 3463 112
= 3464 765
+ 1084 0
= 169 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 297
all 3471
all 3472
+ 1036 0
s 3474
* 3475 5
s 3476
= 637 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 127
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3490 89
imp 3473 3491
imp 3492 89
imp 3493 89
imp 258 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 1272
imp 3503 89
imp 3504 89
imp 1675 3505
imp 3506 89
imp 3507 89
imp 3465 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3462 3522
imp 3523 89
imp 3458 3524
imp 3525 89
imp 3526 108
imp 3453 3527
all 3528
ind 2452
imp 2247 121
spec 110 5 2460
spec 3531 1 3532
imp 1633 191
imp 1699 1272
imp 3535 89
imp 3536 89
imp 1675 3537
imp 3538 89
imp 3539 89
imp 1640 3540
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
imp 3551 89
all 3552
imp 3553 89
imp 1638 3554
imp 3555 89
imp 3534 3556
imp 3557 89
imp 2746 191
imp 2777 1272
imp 3560 89
imp 3561 89
imp 2388 3562
imp 3563 89
imp 3564 89
imp 2753 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 2751 3579
imp 3580 89
imp 3559 3581
imp 3582 89
imp 3583 2247
imp 2801 3584
imp 1027 1306
imp 1112 1378
imp 3587 89
imp 3588 89
imp 1075 3589
imp 3590 89
imp 3591 89
imp 1037 3592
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
imp 3603 89
all 3604
imp 3605 89
imp 1034 3606
imp 3607 89
imp 3586 3608
imp 3609 89
imp 2855 104
imp 3610 3611
all 3612
= 2626 112
imp 3614 89
all 3615
imp 3616 89
imp 3617 1306
= 113 765
imp 3619 89
all 3620
imp 3621 89
= 1312 1179
imp 2674 1381
imp 3624 89
imp 3625 89
imp 3623 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3622 3640
imp 3641 89
imp 3618 3642
imp 3643 89
imp 3617 191
imp 2674 1406
imp 3646 89
imp 3647 89
imp 3623 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3622 3662
imp 3663 89
imp 3645 3664
imp 3665 89
imp 3666 104
imp 3644 3667
all 3668
all 3669
spec 1432 127 2460
spec 3670 112 3671
spec 3613 5 3672
spec 3585 1 3673
mp 1723 3674 2460
= 2352 5
imp 3676 89
all 3677
imp 3678 89
imp 3679 1306
= 8 590
imp 3681 89
all 3682
imp 3683 89
= 1436 798
imp 1495 1378
imp 3686 89
imp 3687 89
imp 2388 3688
imp 3689 89
imp 3690 89
imp 3685 3691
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
imp 3684 3705
imp 3706 89
imp 3680 3707
imp 3708 89
+ 112 0
add0 112
law 3711
subst 3709 3710 112 3712 2460
mp 3558 3675 3713
mp 104 3533 3714
intro 3715
intro 3716
gen 3717
mp 3529 3530 3718
= 1023 1312
imp 3720 89
all 3721
imp 3722 89
imp 3723 191
+ 1312 1
= 3725 597
imp 3726 89
all 3727
imp 3728 89
+ 798 590
+ 3730 112
= 3731 1036
+ 1076 1179
= 169 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 297
all 3738
all 3739
+ 1084 798
s 3741
* 3742 5
s 3743
= 637 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 127
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3740 3758
imp 3759 89
imp 3760 89
imp 258 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 1272
imp 3770 89
imp 3771 89
imp 1075 3772
imp 3773 89
imp 3774 89
imp 3732 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3729 3789
imp 3790 89
imp 3724 3791
imp 3792 89
imp 3793 89
all 3794
= 2626 17
imp 3796 89
all 3797
imp 3798 89
imp 3799 191
= 25 765
imp 3801 89
all 3802
imp 3803 89
= 1177 1179
imp 2674 1275
imp 3806 89
imp 3807 89
imp 3805 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3804 3822
imp 3823 89
imp 3800 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
+ 127 5
spec 2041 446 2460
spec 3829 3830 3831
= 128 17
imp 3833 89
all 3834
imp 3835 89
= 2155 17
imp 3837 89
all 3838
imp 3839 89
imp 108 2739
imp 3840 3841
= 1030 17
imp 3843 89
all 3844
imp 3845 89
= 1030 5
imp 3847 89
all 3848
imp 3849 89
imp 108 3850
imp 3846 3851
all 3852
spec 125 112 2460
spec 3853 1 3854
spec 3842 5 3855
= 3725 446
imp 3857 89
all 3858
imp 3859 89
+ 597 127
+ 3861 1
= 3862 590
imp 3863 89
all 3864
imp 3865 89
= 2626 3861
imp 3867 89
all 3868
imp 3869 89
imp 3870 191
= 3862 765
imp 3872 89
all 3873
imp 3874 89
+ 1036 597
+ 3876 112
= 3877 1179
+ 1038 1084
= 169 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 297
all 3884
all 3885
s 2389
* 3887 5
s 3888
= 637 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 127
= 17 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
imp 3902 89
imp 3886 3903
imp 3904 89
imp 3905 89
imp 258 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 1272
imp 3915 89
imp 3916 89
imp 2674 3917
imp 3918 89
imp 3919 89
imp 3878 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3875 3934
imp 3935 89
imp 3871 3936
imp 3937 89
imp 3938 2739
imp 3866 3939
spec 3940 1 2460
s 1312
+ 3942 1
= 3943 446
imp 3944 89
all 3945
imp 3946 89
= 3725 3942
imp 3948 89
all 3949
imp 3950 89
s 3861
= 3862 3952
imp 3953 89
all 3954
imp 3955 89
+ 3952 1
= 3957 5
imp 3958 89
all 3959
imp 3960 89
= 3862 5
imp 3962 89
all 3963
imp 3964 89
imp 3961 3965
imp 3956 3966
+ 2362 1
= 3968 17
imp 3969 89
all 3970
imp 3971 89
= 3968 5
imp 3973 89
all 3974
imp 3975 89
imp 108 3976
imp 3972 3977
all 3978
s 2346
spec 125 2346 2460
spec 3979 3980 3981
spec 3967 127 3982
spec 102 2346 2460
mp 3951 3983 3984
+ 590 380
= 3986 1
+ 17 446
+ 51 3988
= 1 3942
= 3942 1
+ 3988 51
+ 112 590
+ 3993 51
= 3994 1
+ 51 446
+ 17 3996
+ 112 313
+ 51 113
= 3998 3999
+ 127 8
+ 5 128
= 4001 4002
all 4003
spec 34 17 2460
spec 4004 51 4005
spec 4000 446 4006
+ 446 51
+ 17 4008
+ 590 51
+ 112 4010
= 4011 113
+ 1 590
= 1030 4013
spec 15 446 2460
spec 4014 51 4015
refl 4009
law 4017
subst 4012 4008 3996 4016 4018
+ 3993 1
+ 112 1030
= 4020 4021
+ 3830 1
= 4023 4001
all 4024
spec 23 17 2460
spec 4025 446 4026
spec 4022 51 4027
subst 3995 4009 3997 4019 4028
subst 3995 3997 3989 4007 4029
s 3988
= 1 3994
+ 3988 0
s 4033
+ 3993 0
s 4035
= 4036 193
add0 3988
law 4038
refl 4034
law 4040
subst 4037 4033 3988 4039 4041
addS 3988 0
law 4043
subst 3995 4034 4031 4042 4044
refl 3992
law 4046
subst 4032 3992 4031 4045 4047
= 3942 193
spec 4014 17 4015
refl 3980
law 4051
subst 4049 2346 3988 4050 4052
subst 3991 4031 3992 4048 4053
subst 3991 3992 3989 4030 4054
subst 3990 3980 3989 4055 4052
+ 51 17
+ 446 4057
+ 51 112
+ 590 4059
= 4060 1
+ 51 2346
+ 51 1312
= 4063 313
refl 4062
law 4065
subst 4064 2346 3988 4050 4066
+ 590 313
+ 51 1030
= 4068 4069
+ 597 8
+ 5 2994
= 4071 4072
all 4073
spec 34 446 2460
spec 4074 51 4075
spec 4070 17 4076
subst 4061 4062 3989 4067 4077
= 3986 1030
= 380 1
+ 17 51
+ 1 112
= 113 4082
spec 15 17 2460
spec 4083 51 4084
+ 112 51
= 1 4086
= 4086 1
+ 17 0
s 4089
s 3710
= 4091 193
add0 17
law 4093
refl 4090
law 4095
subst 4092 4089 17 4094 4096
addS 17 0
law 4098
subst 4088 4090 168 4097 4099
refl 4081
law 4101
subst 4087 4081 168 4100 4102
subst 4080 4081 4057 4085 4103
refl 3364
law 4105
subst 4079 168 4057 4104 4106
subst 3987 4058 3989 4078 4107
subst 3987 3989 3980 4056 4108
subst 3684 3364 3980 4109 2460
mp 3947 3985 4110
mp 3860 3941 4111
mp 3793 4112 2460
mp 710 3856 4113
= 1023 3942
imp 4115 89
all 4116
imp 4117 89
imp 4118 1306
= 3943 597
imp 4120 89
all 4121
imp 4122 89
s 3730
+ 4124 112
= 4125 1036
s 3733
= 169 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 297
all 4132
all 4133
s 3742
* 4135 5
s 4136
= 637 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 127
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4134 4151
imp 4152 89
imp 4153 89
imp 258 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 1378
imp 4163 89
imp 4164 89
imp 1075 4165
imp 4166 89
imp 4167 89
imp 4126 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4123 4182
imp 4183 89
imp 4119 4184
imp 4185 89
= 446 0
imp 2300 4187
* 242 590
+ 4189 1
= 4190 765
imp 4191 89
imp 2309 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 2305 4197
imp 4198 89
imp 4188 4199
imp 4200 89
= 3957 590
imp 4202 89
all 4203
imp 4204 89
imp 3870 1306
imp 3914 1378
imp 4207 89
imp 4208 89
imp 2674 4209
imp 4210 89
imp 4211 89
imp 3878 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 3875 4226
imp 4227 89
imp 4206 4228
imp 4229 89
= 2626 3952
imp 4231 89
all 4232
imp 4233 89
imp 4234 191
= 3957 765
imp 4236 89
all 4237
imp 4238 89
s 3876
+ 4240 112
= 4241 1179
s 3879
= 169 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 297
all 4248
all 4249
s 3887
* 4251 5
s 4252
= 637 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 127
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 89
imp 4250 4267
imp 4268 89
imp 4269 89
imp 258 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 1272
imp 4279 89
imp 4280 89
imp 2674 4281
imp 4282 89
imp 4283 89
imp 4242 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4239 4298
imp 4299 89
imp 4235 4300
imp 4301 89
imp 4302 108
imp 4230 4303
imp 4205 4304
imp 4201 4305
= 590 0
imp 2300 4307
* 242 597
+ 4309 1
= 4310 798
imp 4311 89
imp 2309 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 2305 4317
imp 4318 89
imp 4308 4319
imp 4320 89
s 2362
+ 4322 1
= 4323 597
imp 4324 89
all 4325
imp 4326 89
= 2862 2362
imp 4328 89
all 4329
imp 4330 89
imp 4331 1306
= 3968 798
imp 4333 89
all 4334
imp 4335 89
+ 2397 112
= 4337 1084
+ 2639 1047
= 169 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 297
all 4344
all 4345
* 4127 5
s 4347
= 637 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 127
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
imp 4361 89
imp 4346 4362
imp 4363 89
imp 4364 89
imp 258 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 1378
imp 4374 89
imp 4375 89
imp 2910 4376
imp 4377 89
imp 4378 89
imp 4338 4379
imp 4380 89
imp 4381 89
all 4382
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
imp 4336 4393
imp 4394 89
imp 4332 4395
imp 4396 89
= 2862 4322
imp 4398 89
all 4399
imp 4400 89
imp 4401 191
= 4323 798
imp 4403 89
all 4404
imp 4405 89
+ 2398 112
= 4407 1084
s 4339
= 169 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 297
all 4414
all 4415
s 4127
* 4417 5
s 4418
= 637 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 127
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4432 89
imp 4416 4433
imp 4434 89
imp 4435 89
imp 258 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 1272
imp 4445 89
imp 4446 89
imp 2910 4447
imp 4448 89
imp 4449 89
imp 4408 4450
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
imp 4406 4464
imp 4465 89
imp 4402 4466
imp 4467 89
imp 4468 108
imp 4397 4469
imp 4327 4470
imp 4321 4471
all 4472
= 2311 1036
imp 4474 89
imp 2309 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 2305 4480
imp 4481 89
imp 2301 4482
imp 4483 89
+ 4124 1
= 4485 112
imp 4486 89
all 4487
imp 4488 89
= 3055 3730
imp 4490 89
all 4491
imp 4492 89
imp 4493 1306
+ 3730 1
= 4495 1036
imp 4496 89
all 4497
imp 4498 89
+ 3741 112
= 4500 1047
+ 2875 1076
= 169 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 297
all 4507
all 4508
* 4243 5
s 4510
= 637 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 127
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 89
imp 4509 4525
imp 4526 89
imp 4527 89
imp 258 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 1378
imp 4537 89
imp 4538 89
imp 3103 4539
imp 4540 89
imp 4541 89
imp 4501 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4499 4556
imp 4557 89
imp 4494 4558
imp 4559 89
= 3055 4124
imp 4561 89
all 4562
imp 4563 89
imp 4564 191
= 4485 1036
imp 4566 89
all 4567
imp 4568 89
+ 3742 112
= 4570 1047
s 4502
= 169 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 297
all 4577
all 4578
s 4243
* 4580 5
s 4581
= 637 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 127
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 89
imp 4579 4596
imp 4597 89
imp 4598 89
imp 258 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 1272
imp 4608 89
imp 4609 89
imp 3103 4610
imp 4611 89
imp 4612 89
imp 4571 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4569 4627
imp 4628 89
imp 4565 4629
imp 4630 89
imp 4631 108
imp 4560 4632
imp 4489 4633
imp 4484 4634
all 4635
all 4636
= 2311 1179
imp 4638 89
imp 2309 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 2305 4644
imp 4645 89
imp 2301 4646
imp 4647 89
= 3214 127
imp 4649 89
all 4650
imp 4651 89
imp 4652 1306
= 128 1179
imp 4654 89
all 4655
imp 4656 89
= 1639 1076
imp 3260 1702
imp 4659 89
imp 4660 89
imp 4658 4661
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
imp 4657 4675
imp 4676 89
imp 4653 4677
imp 4678 89
= 3214 636
imp 4680 89
all 4681
imp 4682 89
imp 4683 191
= 637 1179
imp 4685 89
all 4686
imp 4687 89
= 1733 1076
imp 3260 1772
imp 4690 89
imp 4691 89
imp 4689 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4688 4706
imp 4707 89
imp 4684 4708
imp 4709 89
imp 4710 108
imp 4679 4711
imp 1305 4712
imp 4648 4713
all 4714
all 4715
all 4716
spec 2330 590 2460
spec 4717 2346 4718
spec 4637 127 4719
spec 4473 1 4720
spec 4306 5 4721
mp 2830 4722 2460
mp 3947 4723 4110
mp 3793 4724 2460
= 2626 5
imp 4726 89
all 4727
imp 4728 89
imp 4729 2097
= 8 765
imp 4731 89
all 4732
imp 4733 89
= 1436 1179
imp 2674 3320
imp 4736 89
imp 4737 89
imp 4735 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4734 4752
imp 4753 89
imp 4730 4754
imp 4755 89
subst 4756 3364 3980 4109 2460
mp 4186 4725 4757
mp 204 4114 4758
mp 3836 2460 4759
intro 4760
gen 4761
mp 3795 3832 4762
intro 4763
dne 4764
intro 4765
intro 4766
gen 4767
intro 4768
gen 4769
mp 3447 3719 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
gen 4776
mp 2459 3363 4777
intro 4778
imp 2751 1635
= 1030 446
imp 4781 89
all 4782
imp 4783 89
imp 4784 191
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
all 4789
= 25 597
imp 4791 89
all 4792
imp 4793 89
imp 4794 3681
= 2994 17
imp 4796 89
all 4797
imp 4798 89
imp 4799 191
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
spec 2051 127 2460
spec 4806 112 4807
imp 815 89
= 740 5
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4814 361
spec 240 5 2460
spec 4815 17 4816
* 17 638
s 4818
+ 4819 1
= 4820 4818
imp 4821 89
all 4822
imp 4823 89
* 5 636
spec 181 4825 2460
* 112 638
+ 4827 1
= 4828 4818
imp 4829 89
all 4830
imp 4831 89
= 4820 4827
imp 4833 89
all 4834
imp 4835 89
* 112 848
s 4837
+ 4838 1
* 127 848
= 4839 4840
imp 4841 89
all 4842
imp 4843 89
+ 4840 1
= 4845 5
imp 4846 89
all 4847
imp 4848 89
= 4839 5
imp 4850 89
all 4851
imp 4852 89
imp 4849 4853
imp 4844 4854
* 127 1022
s 4856
+ 4857 1
= 4858 17
imp 4859 89
all 4860
imp 4861 89
= 4858 5
imp 4863 89
all 4864
imp 4865 89
imp 108 4866
imp 4862 4867
all 4868
* 17 636
s 4825
spec 125 4871 2460
spec 4869 4870 4872
spec 4855 4825 4873
= 1046 638
imp 4875 89
all 4876
imp 4877 89
= 313 638
imp 4879 89
all 4880
imp 4881 89
= 313 848
imp 4883 89
all 4884
imp 4885 89
= 4839 2240
imp 4887 89
all 4888
imp 4889 89
imp 3679 4890
imp 4886 4891
imp 1911 4892
* 446 5
= 2054 4894
imp 4895 89
all 4896
imp 4897 89
imp 108 4898
imp 322 4899
imp 1732 4900
all 4901
= 1046 112
imp 4903 89
all 4904
imp 4905 89
* 446 17
s 4907
+ 4908 1
= 4909 148
imp 4910 89
all 4911
imp 4912 89
imp 108 4913
imp 322 4914
imp 4906 4915
all 4916
all 4917
spec 2064 5 2460
spec 4918 17 4919
spec 4902 636 4920
spec 4893 636 4921
mp 815 4922 2460
spec 317 127 2460
mp 4882 4923 4924
spec 92 636 2460
mp 4878 4925 4926
mp 4836 4874 4927
= 1 4818
= 2352 638
imp 4930 89
all 4931
imp 4932 89
imp 4933 1306
= 1046 590
imp 4935 89
all 4936
imp 4937 89
+ 1222 112
= 4939 798
= 637 1811
imp 4941 89
all 4942
imp 4943 89
+ 1816 127
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 1808 4953
imp 4954 89
imp 4955 89
imp 258 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 1378
imp 4965 89
imp 4966 89
imp 2388 4967
imp 4968 89
imp 4969 89
imp 4940 4970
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
imp 4938 4984
imp 4985 89
imp 4934 4986
imp 4987 89
imp 1027 2802
* 59 597
= 4990 17
imp 4991 89
imp 1146 4992
imp 4993 89
imp 4994 89
imp 1112 4995
imp 4996 89
imp 4997 89
imp 1075 4998
imp 4999 89
imp 5000 89
imp 1037 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 1034 5015
imp 5016 89
imp 4989 5017
imp 5018 89
= 1023 848
imp 5020 89
all 5021
imp 5022 89
imp 5023 2097
= 2352 597
imp 5025 89
all 5026
imp 5027 89
+ 1187 112
= 5029 1036
= 169 2647
imp 5031 89
all 5032
imp 5033 89
imp 5034 297
all 5035
all 5036
s 1085
* 5038 5
s 5039
= 637 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 127
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
imp 5053 89
imp 5037 5054
imp 5055 89
imp 5056 89
imp 258 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 2104
imp 5066 89
imp 5067 89
imp 1075 5068
imp 5069 89
imp 5070 89
imp 5030 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5028 5085
imp 5086 89
imp 5024 5087
imp 5088 89
imp 1034 2748
= 2994 590
imp 5091 89
all 5092
imp 5093 89
imp 5094 191
imp 5095 89
imp 5090 5096
imp 5097 89
= 4818 335
imp 5098 5099
imp 5089 5100
imp 5019 5101
imp 2992 1028
imp 3024 1152
imp 5104 89
imp 5105 89
imp 2674 5106
imp 5107 89
imp 5108 89
imp 3000 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 2998 5123
imp 5124 89
imp 5103 5125
imp 5126 89
= 2626 1022
imp 5128 89
all 5129
imp 5130 89
imp 5131 1306
= 1023 765
imp 5133 89
all 5134
imp 5135 89
+ 1321 112
= 5137 1179
= 169 2883
imp 5139 89
all 5140
imp 5141 89
imp 5142 297
all 5143
all 5144
s 1048
* 5146 5
s 5147
= 637 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 127
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
imp 5161 89
imp 5145 5162
imp 5163 89
imp 5164 89
imp 258 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 1378
imp 5174 89
imp 5175 89
imp 2674 5176
imp 5177 89
imp 5178 89
imp 5138 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5136 5193
imp 5194 89
imp 5132 5195
imp 5196 89
imp 2998 1031
+ 765 1
= 5199 597
imp 5200 89
all 5201
imp 5202 89
imp 5203 191
imp 5204 89
imp 5198 5205
imp 5206 89
* 5 848
* 127 1
= 5208 5209
imp 5207 5210
imp 5197 5211
imp 5127 5212
all 5213
= 2862 765
imp 5215 89
all 5216
imp 5217 89
imp 5218 2097
= 5199 798
imp 5220 89
all 5221
imp 5222 89
+ 1179 112
= 5224 1084
= 637 2649
imp 5226 89
all 5227
imp 5228 89
+ 2654 127
= 17 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 89
imp 2646 5238
imp 5239 89
imp 5240 89
imp 258 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 2104
imp 5250 89
imp 5251 89
imp 2910 5252
imp 5253 89
imp 5254 89
imp 5225 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5223 5269
imp 5270 89
imp 5219 5271
imp 5272 89
= 2862 1222
imp 5274 89
all 5275
imp 5276 89
imp 5277 1306
= 2626 798
imp 5279 89
all 5280
imp 5281 89
+ 1648 112
= 5283 1084
= 169 3076
imp 5285 89
all 5286
imp 5287 89
imp 5288 297
all 5289
all 5290
s 2647
* 5292 5
s 5293
= 637 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 127
= 17 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
imp 5307 89
imp 5291 5308
imp 5309 89
imp 5310 89
imp 258 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 1378
imp 5320 89
imp 5321 89
imp 2910 5322
imp 5323 89
imp 5324 89
imp 5284 5325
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
imp 5282 5339
imp 5340 89
imp 5278 5341
imp 5342 89
imp 5223 2995
+ 798 1
= 5345 765
imp 5346 89
all 5347
imp 5348 89
imp 5349 191
imp 5350 89
imp 5344 5351
imp 5352 89
* 5 1022
= 5354 70
imp 5353 5355
imp 5343 5356
imp 5273 5357
all 5358
all 5359
= 3055 127
imp 5361 89
all 5362
imp 5363 89
imp 5364 2097
= 128 1036
imp 5366 89
all 5367
imp 5368 89
= 1639 1047
imp 3103 2107
imp 5371 89
imp 5372 89
imp 5370 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5369 5387
imp 5388 89
imp 5365 5389
imp 5390 89
= 3055 636
imp 5392 89
all 5393
imp 5394 89
imp 5395 1306
= 637 1036
imp 5397 89
all 5398
imp 5399 89
= 1733 1047
imp 3103 2132
imp 5402 89
imp 5403 89
imp 5401 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5400 5418
imp 5419 89
imp 5396 5420
imp 5421 89
imp 5369 3188
+ 1036 1
= 5424 127
imp 5425 89
all 5426
imp 5427 89
imp 5428 191
imp 5429 89
imp 5423 5430
imp 5431 89
imp 5432 2165
imp 5422 5433
imp 5391 5434
all 5435
all 5436
all 5437
spec 2172 446 2460
spec 5438 127 5439
spec 5360 17 5440
spec 5214 5 5441
spec 5102 1 5442
mp 2801 5443 2460
mp 4988 5444 2460
mp 4788 5445 2460
refl 4825
law 5447
subst 4929 4825 70 5446 5448
= 1046 5
imp 5450 89
all 5451
imp 5452 89
= 113 112
imp 5454 89
all 5455
imp 5456 89
= 128 127
imp 5458 89
all 5459
imp 5460 89
= 4845 2240
imp 5462 89
all 5463
imp 5464 89
imp 3679 5465
imp 5461 5466
= 2155 446
imp 5468 89
all 5469
imp 5470 89
+ 4907 1
= 5472 4894
imp 5473 89
all 5474
imp 5475 89
imp 108 5476
imp 5471 5477
all 5478
= 1030 112
imp 5480 89
all 5481
imp 5482 89
* 590 17
+ 5484 1
= 5485 148
imp 5486 89
all 5487
imp 5488 89
imp 108 5489
imp 5483 5490
all 5491
all 5492
spec 157 17 2460
spec 5493 17 5494
spec 5479 636 5495
spec 5467 1 5496
spec 92 17 2460
mp 5457 5497 5498
+ 638 446
+ 5500 1
+ 5 446
= 5501 5502
imp 5503 89
all 5504
imp 5505 89
+ 848 5
+ 5507 1
= 5508 18
imp 5509 89
all 5510
imp 5511 89
= 2352 17
imp 5513 89
all 5514
imp 5515 89
imp 5512 5516
+ 1022 5
+ 5518 1
= 5519 18
imp 5520 89
all 5521
imp 5522 89
= 1023 17
imp 5524 89
all 5525
imp 5526 89
imp 5523 5527
all 5528
spec 166 636 2460
spec 5529 1 5530
spec 5517 127 5531
+ 848 590
+ 5533 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
+ 1 127
= 590 1
+ 1 446
= 2155 5541
spec 15 127 2460
spec 5542 1 5543
mp 4780 2460 2460
intro 5545
intro 5546
mp 4787 2460 5547
intro 5548
dne 5549
= 5501 590
imp 5551 89
all 5552
imp 5553 89
= 2155 5500
imp 5555 89
all 5556
imp 5557 89
= 1030 5533
imp 5559 89
all 5560
imp 5561 89
imp 5538 3850
imp 5562 5563
= 2994 5
imp 5565 89
all 5566
imp 5567 89
imp 108 5568
imp 4799 5569
all 5570
+ 636 127
spec 125 127 2460
spec 5571 5572 5573
spec 5564 446 5574
+ 127 636
= 5576 5572
spec 5556 636 2460
+ 446 638
= 5579 1
+ 127 127
+ 51 5581
= 1 5500
= 5500 1
+ 51 127
+ 5585 127
+ 3996 1
+ 51 2155
= 5587 5588
+ 51 5
+ 5590 1
+ 51 8
= 5591 5592
all 5593
spec 23 51 2460
spec 5594 127 5595
spec 5589 127 5596
= 5500 5541
= 638 1
+ 127 51
spec 5542 51 5543
= 1 4008
= 4008 1
s 3448
+ 446 0
s 5605
= 5606 193
add0 127
law 5608
refl 5604
law 5610
subst 5607 3448 127 5609 5611
addS 127 0
law 5613
subst 5603 5604 636 5612 5614
refl 5600
law 5616
subst 5602 5600 636 5615 5617
subst 5599 5600 5585 5601 5618
refl 5572
law 5620
subst 5598 636 5585 5619 5621
subst 5584 5586 5582 5597 5622
subst 5583 5572 5582 5623 5621
+ 127 5585
+ 446 313
= 5626 5588
+ 590 8
+ 5 1030
= 5628 5629
all 5630
spec 34 127 2460
spec 5631 51 5632
spec 5627 127 5633
= 5579 2155
refl 5576
law 5636
subst 5635 636 5585 5619 5637
subst 5580 5625 5582 5634 5638
subst 5580 5582 5572 5624 5639
mp 5577 5578 5640
intro 5641
mp 5558 5575 5642
all 2807
imp 5644 89
= 5501 2804
imp 5646 89
all 5647
imp 5648 89
= 5534 2818
imp 5650 89
all 5651
imp 5652 89
= 2819 5
imp 5654 89
all 5655
imp 5656 89
imp 5657 5538
imp 5653 5658
+ 1022 597
+ 5660 1
= 5661 17
imp 5662 89
all 5663
imp 5664 89
= 5661 5
imp 5666 89
all 5667
imp 5668 89
imp 108 5669
imp 5665 5670
all 5671
spec 125 5572 2460
spec 5672 2310 5673
spec 5659 446 5674
= 5501 5500
imp 5676 89
all 5677
imp 5678 89
= 5534 5533
imp 5680 89
all 5681
imp 5682 89
imp 5538 5538
imp 5683 5684
spec 5672 5572 5673
spec 5685 2310 5686
= 5572 5572
imp 5584 5538
spec 110 5572 2460
spec 5689 5572 5690
mp 5688 5691 5621
mp 5679 5687 5692
+ 5581 1
= 5694 2804
imp 5695 89
all 5696
imp 5697 89
= 5501 5581
imp 5699 89
all 5700
imp 5701 89
+ 446 446
= 5534 5703
imp 5704 89
all 5705
imp 5706 89
+ 5703 1
= 5708 5
imp 5709 89
all 5710
imp 5711 89
imp 5712 5538
imp 5707 5713
+ 112 112
spec 5672 5715 5673
spec 5714 2310 5716
= 5534 553
imp 5718 89
all 5719
imp 5720 89
imp 3850 5721
imp 2746 5722
+ 1022 17
+ 5724 1
+ 590 5
= 5725 5726
imp 5727 89
all 5728
imp 5729 89
imp 108 5730
imp 1027 5731
all 5732
+ 1222 17
+ 5734 1
= 5735 135
imp 5736 89
all 5737
imp 5738 89
imp 108 5739
imp 3617 5740
all 5741
all 5742
spec 144 636 2460
spec 5743 112 5744
spec 5733 127 5745
spec 5723 112 5746
mp 1633 5747 2460
= 2155 638
imp 5749 89
all 5750
imp 5751 89
= 1030 848
imp 5753 89
all 5754
imp 5755 89
imp 3679 3850
imp 5756 5757
spec 5571 636 5573
spec 5758 112 5759
spec 102 127 2460
mp 5752 5760 5761
mp 1633 5762 2460
mp 2159 5748 5763
mp 5702 5717 5764
= 5715 2310
= 5581 1
imp 5767 5712
spec 110 5715 2460
spec 5768 2310 5769
= 1 2804
= 2804 1
+ 51 51
* 5773 112
* 5773 127
= 5775 1
* 51 112
+ 5777 5777
* 51 127
+ 5779 5779
= 5780 1
+ 112 5777
+ 127 5779
= 5783 128
spec 56 112 2460
refl 5782
law 5786
subst 5784 5777 112 5785 5787
+ 1 5779
= 5780 5789
refl 5778
law 5791
subst 5790 5777 112 5785 5792
subst 5781 5782 5715 5788 5793
* 5773 1
+ 55 55
= 5795 5796
* 5590 1
+ 55 59
= 5798 5799
all 5800
spec 80 51 2460
spec 5801 51 5802
spec 5797 112 5803
subst 5776 5778 5715 5794 5804
* 1 127
= 2804 5806
= 1 5773
= 5773 1
+ 51 0
s 5810
= 5811 193
add0 51
law 5813
refl 5811
law 5815
subst 5812 5810 51 5814 5816
addS 51 0
law 5818
subst 5809 5811 242 5817 5819
refl 5773
law 5821
subst 5808 5773 242 5820 5822
refl 2310
law 5824
subst 5807 242 5773 5823 5825
subst 5772 5774 5715 5805 5826
subst 5771 2310 5715 5827 5825
mp 5766 5770 5828
mp 5698 5765 5829
mp 5649 5693 5830
mp 5649 5675 5831
imp 2300 191
* 242 5
+ 5834 1
= 5835 597
imp 5836 89
imp 2309 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 2305 5842
imp 5843 89
imp 5833 5844
imp 5845 89
all 5837
imp 5847 89
imp 5846 5848
= 2174 765
imp 5850 89
imp 501 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 322 5856
imp 5857 89
imp 2289 5858
imp 5859 89
all 5851
imp 5861 89
imp 5860 5862
all 5863
spec 2298 446 2460
spec 5864 242 5865
spec 5849 112 5866
mp 2816 5867 2460
mp 5645 5832 5868
mp 5554 5643 5869
mp 2751 5550 5870
subst 3342 128 446 5871 3344
subst 5540 128 5539 5544 5872
subst 5538 446 5539 5873 5869
mp 5506 5532 5874
mp 5453 5499 5875
subst 4849 70 4825 5449 5876
mp 4832 4928 5877
mp 4824 4826 5878
intro 5879
mp 4809 4817 5880
mp 117 2460 5881
intro 5882
gen 5883
mp 4790 4808 5884
intro 5885
dne 5886
intro 5887
intro 5888
intro 5889
intro 5890
gen 5891
gen 5892
gen 5893
gen 5894
gen 5895
mp 2331 4779 5896
intro 5897
imp 2201 89
all 5899
= 1 127
imp 1306 5901
= 2209 446
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 234 5907
imp 5908 89
imp 322 5909
imp 5910 89
imp 5902 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
spec 2224 17 2460
spec 5916 5 5917
all 2266
imp 5919 89
spec 2266 1 2460
imp 2802 2097
+ 2230 1
= 5923 446
imp 5924 89
imp 2239 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 441 5930
imp 5931 89
imp 5922 5932
imp 5933 89
imp 2802 5901
+ 5209 5
= 5936 446
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 2263 5941
imp 5942 89
imp 441 5943
imp 5944 89
imp 5935 5945
imp 5946 89
imp 5947 2265
imp 5934 5948
imp 1028 1306
= 313 446
imp 5951 89
all 5952
imp 5953 89
= 7 590
imp 5955 89
all 5956
imp 5957 89
= 5472 590
imp 5959 89
imp 5958 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5954 5965
imp 5966 89
imp 5950 5967
imp 5968 89
= 1 446
imp 1028 5970
* 446 1
+ 5972 5
= 5973 590
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 2239 5978
imp 5979 89
imp 5954 5980
imp 5981 89
imp 5971 5982
imp 5983 89
imp 5984 2242
imp 5969 5985
all 5986
= 2264 597
imp 5988 89
imp 2263 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 571 5994
imp 5995 89
imp 2259 5996
imp 5997 89
= 1 590
imp 2097 5999
= 2190 597
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 501 6005
imp 6006 89
imp 571 6007
imp 6008 89
imp 6000 6009
imp 6010 89
= 2174 590
imp 6011 6012
imp 5998 6013
all 6014
all 6015
spec 2287 112 2460
spec 6016 17 6017
spec 5987 5 6018
spec 5949 1 6019
mp 2275 6020 2460
mp 2201 6021 2460
mp 2175 5921 6022
intro 6023
mp 5920 2460 6024
intro 6025
gen 6026
mp 5900 5918 6027
intro 6028
dne 6029
intro 6030
gen 6031
gen 6032
gen 6033
mp 2299 5898 6034
intro 6035
imp 2097 89
imp 5947 2268
imp 5934 6038
imp 441 6039
imp 5984 2245
imp 5969 6041
imp 5954 6042
all 6043
imp 6012 89
imp 501 6045
imp 6046 89
imp 6011 6047
imp 5998 6048
imp 571 6049
all 6050
all 6051
spec 2281 112 2460
spec 6052 17 6053
spec 6044 5 6054
spec 6040 1 6055
= 0 17
imp 6057 89
= 2 112
imp 6059 89
all 6060
imp 6061 89
= 0 1
imp 6063 89
imp 6064 326
imp 97 6065
spec 210 0 2460
spec 6066 17 6067
spec 97 17 2460
mp 6062 6068 6069
refl 0
law 6071
subst 191 0 17 2460 6072
mp 2097 2460 6073
intro 6074
mp 6058 6070 6075
mp 571 6056 6076
mp 2275 6077 2460
mp 2201 6078 2460
mp 2175 2460 2460
intro 6080
intro 6081
mp 2177 6079 6082
intro 6083
dne 6084
mp 2175 2460 6085
intro 6086
= 523 1
mp 2189 2460 2460
intro 6089
intro 6090
mp 2200 2460 6091
intro 6092
dne 6093
mp 2097 6094 2460
spec 3 1 2460
= 523 13
= 430 1
* 0 5
spec 49 5 2460
* 1 17
= 430 6101
refl 69
law 6103
subst 6102 17 0 2460 6104
subst 6098 6099 0 6100 6105
refl 2174
law 6107
subst 6097 69 0 6106 6108
subst 6088 2 1 6096 6109
subst 6088 1 112 6095 6110
mp 2175 2460 6111
intro 6112
mp 6037 6087 6113
intro 6114
dne 6115
intro 6116
intro 6117
gen 6118
gen 6119
gen 6120
gen 6121
mp 2288 6036 6122
intro 6123
mp 2272 2460 2460
intro 6125
intro 6126
mp 2274 2460 6127
intro 6128
dne 6129
mp 571 6130 2460
= 169 127
imp 6132 89
all 6133
imp 6134 89
= 523 127
imp 6136 89
imp 6135 6137
imp 6138 89
+ 5209 17
= 6140 446
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6135 6145
imp 6146 89
imp 2229 6142
imp 6148 89
* 446 127
+ 6150 1
= 6151 590
imp 6152 89
imp 5958 6153
imp 6154 89
= 112 1
= 5 17
imp 6157 89
imp 6156 6158
+ 2230 5
= 6160 446
imp 6161 89
imp 589 6162
imp 6163 89
= 740 590
imp 6165 89
all 6166
imp 6167 89
+ 6150 17
= 6169 590
imp 6170 89
imp 6168 6171
imp 6172 89
+ 4894 1
= 6174 590
imp 6175 89
imp 5958 6176
imp 6177 89
= 127 5
imp 6179 2248
imp 6180 89
imp 6178 6181
imp 6173 6182
= 637 597
imp 6184 89
all 6185
imp 6186 89
* 590 446
+ 6188 112
= 6189 597
imp 6190 89
imp 6187 6191
imp 6192 89
= 7 597
imp 6194 89
all 6195
imp 6196 89
* 590 5
+ 6198 1
= 6199 597
imp 6200 89
imp 6197 6201
imp 6202 89
= 446 5
imp 6156 89
imp 6204 6205
imp 6206 89
imp 6203 6207
imp 6193 6208
all 6209
= 740 765
imp 6211 89
all 6212
imp 6213 89
* 597 590
+ 6215 17
= 6216 765
imp 6217 89
imp 6214 6218
imp 6219 89
= 7 765
imp 6221 89
all 6222
imp 6223 89
* 597 5
+ 6225 1
= 6226 765
imp 6227 89
imp 6224 6228
imp 6229 89
= 590 5
imp 6231 2248
imp 6232 89
imp 6230 6233
imp 6220 6234
all 6235
all 6236
= 740 798
imp 6238 89
all 6239
imp 6240 89
* 765 112
+ 6242 17
= 6243 798
imp 6244 89
imp 6241 6245
imp 6246 89
= 7 798
imp 6248 89
all 6249
imp 6250 89
* 765 5
+ 6252 1
= 6253 798
imp 6254 89
imp 6251 6255
imp 6256 89
imp 6257 2250
imp 6247 6258
all 6259
all 6260
all 6261
= 2231 1036
imp 6263 89
imp 2229 6264
imp 6265 89
= 2241 1036
imp 6267 89
imp 2239 6268
imp 6269 89
imp 6270 2250
imp 6266 6271
all 6272
all 6273
all 6274
all 6275
spec 2257 446 2460
spec 6276 127 6277
spec 6262 112 6278
spec 6237 5 6279
spec 6210 1 6280
spec 6183 17 6281
mp 6164 6282 2460
mp 6149 6283 2460
mp 6157 2460 2460
intro 6285
intro 6286
mp 6159 6284 6287
intro 6288
dne 6289
subst 6155 5 17 6290 2460
intro 6291
mp 2229 2460 2460
mp 6141 6293 2460
intro 6294
mp 6149 6292 6295
mp 2235 2460 6296
intro 6297
gen 6298
mp 6143 2460 6299
intro 6300
dne 6301
intro 6302
mp 6144 2460 2460
intro 6304
intro 6305
mp 6146 2460 6306
intro 6307
dne 6308
mp 6144 6303 6309
intro 6310
mp 6135 2460 2460
intro 6312
intro 6313
mp 6146 2460 6314
intro 6315
dne 6316
mp 6135 6311 6317
intro 6318
= 5 127
imp 2802 6320
imp 441 6147
imp 6322 89
imp 6321 6323
mp 6322 2460 2460
intro 6325
intro 6326
mp 6324 2460 6327
intro 6328
dne 6329
mp 441 6330 2460
mp 6147 6319 6331
intro 6332
mp 2265 2460 2460
intro 6334
intro 6335
mp 2267 2460 6336
intro 6337
dne 6338
mp 2265 6333 6339
intro 6340
mp 2263 2460 2460
intro 6342
intro 6343
mp 2267 2460 6344
intro 6345
dne 6346
mp 2263 6341 6347
intro 6348
mp 2268 6349 2460
mp 6139 2460 6350
intro 6351
gen 6352
mp 2270 6131 6353
intro 6354
dne 6355
intro 6356
intro 6357
intro 6358
gen 6359
gen 6360
gen 6361
gen 6362
mp 2282 6124 6363
intro 6364
= 446 193
imp 6366 89
all 6367
spec 419 127 2460
= 313 380
imp 6370 89
all 6371
imp 6372 89
= 313 636
imp 6374 89
all 6375
imp 6376 89
= 637 5
imp 6378 89
all 6379
imp 6380 89
imp 6381 326
imp 6377 6382
imp 108 326
imp 322 6384
all 6385
spec 125 51 2460
spec 6386 168 6387
spec 6383 127 6388
imp 97 317
spec 175 0 2460
spec 6390 17 6391
mp 6062 6392 6069
mp 6373 6389 6393
intro 6293
intro 6395
mp 2234 2460 6396
intro 6397
dne 6398
mp 2229 6394 6399
mp 5954 6369 6400
= 127 17
imp 2246 89
imp 6402 6403
imp 6404 89
= 637 6
imp 6406 89
all 6407
imp 6408 89
* 193 127
+ 6410 112
= 6411 590
imp 6412 89
imp 6409 6413
imp 6414 89
* 193 17
+ 6416 5
= 6417 590
imp 6418 89
imp 173 6419
imp 6420 89
= 113 446
imp 6422 89
all 6423
imp 6424 89
= 2155 112
imp 6426 89
all 6427
imp 6428 89
= 446 1
imp 3684 6430
imp 3850 6431
spec 214 127 2460
spec 6432 17 6433
= 740 168
imp 6435 89
all 6436
imp 6437 89
* 6 112
+ 6439 17
= 6440 597
+ 58 127
= 6442 597
imp 6443 445
imp 6441 6444
imp 6438 6445
+ 278 112
= 6447 765
+ 979 446
= 6449 765
imp 6450 204
imp 6448 6451
imp 1906 6452
all 6453
+ 2088 127
= 6455 798
= 662 798
imp 6457 204
imp 6456 6458
imp 1727 6459
all 6460
all 6461
= 644 1036
= 647 1036
imp 6464 204
imp 6463 6465
imp 642 6466
all 6467
all 6468
all 6469
= 644 1179
= 647 1179
imp 6472 204
imp 6471 6473
imp 642 6474
all 6475
all 6476
all 6477
all 6478
spec 656 590 2460
spec 6479 1 6480
spec 6470 5 6481
spec 6462 112 6482
spec 6454 17 6483
spec 6446 127 6484
mp 173 6485 2460
mp 6418 6486 2460
mp 6412 6487 2460
mp 6429 6434 6488
= 1046 168
imp 6490 89
all 6491
imp 6492 89
* 6 446
+ 6494 127
= 6495 597
+ 58 17
= 6497 597
imp 6498 3684
imp 6496 6499
imp 6493 6500
= 2352 380
imp 6502 89
all 6503
imp 6504 89
+ 278 446
= 6506 765
+ 979 112
= 6508 765
imp 6509 204
imp 6507 6510
imp 6505 6511
all 6512
= 1023 636
imp 6514 89
all 6515
imp 6516 89
+ 2088 590
= 6518 798
imp 6519 6458
imp 6517 6520
all 6521
all 6522
spec 6470 112 6481
spec 6523 5 6524
spec 6513 127 6525
spec 6501 17 6526
mp 6409 6527 2460
mp 6412 6528 2460
mp 6418 6529 2460
mp 6425 6489 6530
mp 6402 2460 6531
+ 6410 5
= 6411 6533
= 5539 42
imp 6535 6402
= 5541 13
imp 6537 6204
all 6538
spec 46 112 2460
spec 6539 5 6540
spec 6536 6410 6541
= 6495 1
= 597 1
= 6440 6497
refl 127
law 6546
subst 5970 127 17 6531 6547
refl 6417
law 6549
subst 6545 17 127 6548 6550
= 1 6440
subst 6552 6417 590 2460 6550
subst 6544 6417 6533 6551 6553
subst 6543 590 6533 6554 2460
mp 6534 6542 6555
mp 2246 6532 6556
intro 6557
intro 6558
mp 6418 2460 2460
intro 6560
intro 6561
mp 6420 2460 6562
intro 6563
dne 6564
mp 6418 6559 6565
intro 6566
mp 173 2460 2460
intro 6568
intro 6569
mp 6420 2460 6570
intro 6571
dne 6572
mp 173 6567 6573
intro 6574
* 1 112
+ 6576 17
= 6577 597
imp 6578 89
imp 4813 6579
imp 6580 89
subst 6581 446 193 2460 2460
mp 6421 6575 6582
intro 6583
mp 6412 2460 2460
intro 6585
intro 6586
mp 6414 2460 6587
intro 6588
dne 6589
mp 6412 6584 6590
intro 6591
mp 6409 2460 2460
intro 6593
intro 6594
mp 6414 2460 6595
intro 6596
dne 6597
mp 6409 6592 6598
intro 6599
* 1 446
+ 6601 127
= 6602 597
imp 6603 89
imp 5453 6604
imp 6605 89
subst 6606 446 193 2460 2460
mp 6415 6600 6607
mp 6405 2460 6608
intro 6609
gen 6610
mp 6368 6401 6611
intro 6612
dne 6613
intro 6614
intro 6615
gen 6616
gen 6617
gen 6618
gen 6619
gen 6620
gen 6621
mp 2258 6365 6622
intro 6623
= 2174 127
imp 6625 89
imp 501 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 326 6634
spec 2186 5 2460
spec 6635 1 6636
spec 6066 1 6067
spec 97 1 2460
mp 97 6638 6639
subst 191 0 1 2460 6072
mp 191 2460 6641
intro 6642
mp 6064 6640 6643
mp 326 6637 6644
imp 5900 89
imp 5947 89
all 6647
imp 6648 89
spec 6647 1 2460
imp 2268 5947
imp 2245 5984
all 6652
imp 6047 6011
all 6654
all 6655
spec 2205 112 2460
spec 6656 17 6657
spec 6653 5 6658
spec 6651 1 6659
mp 2178 6660 2460
mp 2201 6650 6661
intro 6662
mp 6649 2460 6663
intro 6664
gen 6665
mp 2180 2460 6666
intro 6667
dne 6668
mp 6646 2460 6669
intro 6670
gen 6671
mp 2183 6645 6672
intro 6673
dne 6674
mp 2223 2460 6675
intro 6676
= 5 5
imp 191 6678
+ 59 17
= 6680 17
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 186 6685
imp 6686 89
imp 326 6687
imp 6688 89
imp 6679 6689
imp 6690 89
spec 2221 5 2460
refl 5
law 6693
intro 6694
mp 6679 2460 6695
imp 326 6064
spec 189 0 2460
spec 6697 1 6698
mp 326 6699 2460
= 1 5
refl 1
law 6702
subst 6701 1 0 2460 6703
mp 6063 6700 6704
intro 6705
dne 6706
intro 6707
mp 6688 6696 6708
intro 6709
mp 6691 6692 6710
intro 6711
mp 2223 2460 6712
intro 6713
mp 192 6677 6714
intro 6715
dne 6716
gen 6717
gen 6718
mp 2225 6624 6719
intro 6720
spec 6697 17 6698
= 313 168
imp 6723 89
all 6724
imp 6725 89
imp 186 326
imp 6726 6727
spec 6386 193 6387
spec 6728 17 6729
spec 6390 1 6391
mp 97 6731 6639
mp 317 6730 6732
mp 501 2460 2460
intro 6734
intro 6735
mp 2177 2460 6736
intro 6737
dne 6738
mp 501 6733 6739
mp 571 6722 6740
refl 17
law 6742
subst 2188 17 0 2460 6743
mp 6057 6741 6744
intro 6745
dne 6746
intro 6747
mp 2189 2460 6748
mp 501 2460 6739
spec 2192 5 2460
mp 2177 2460 6082
intro 6752
dne 6753
mp 2175 6751 6754
intro 6755
mp 2194 6750 6756
intro 6757
intro 6758
mp 2198 6749 6759
intro 6760
intro 6761
gen 6762
gen 6763
gen 6764
gen 6765
mp 2206 6721 6766
intro 6767
spec 419 1 2460
mp 326 6769 2460
+ 148 1
= 6771 127
imp 6772 89
imp 2263 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
= 2174 446
imp 6782 89
imp 501 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
subst 2207 5 193 2460 6694
= 7 168
imp 6793 89
all 6794
imp 6795 89
+ 979 5
= 6797 127
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6796 6802
imp 6803 89
imp 6804 89
all 6805
spec 397 1 2460
spec 396 17 6807
= 7 636
imp 6809 89
all 6810
imp 6811 89
+ 2088 1
= 6813 446
imp 6814 89
imp 6812 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
= 7 638
imp 6824 89
all 6825
imp 6826 89
+ 643 1
= 6828 590
imp 6829 89
imp 6827 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
spec 6836 1 2460
imp 661 6799
imp 6840 89
spec 6818 5 2460
mp 661 2460 2460
mp 6798 6843 2460
intro 6844
mp 6841 6842 6845
intro 6846
mp 6820 6839 6847
intro 6848
mp 6838 2460 6849
intro 6850
gen 6851
mp 6800 2460 6852
intro 6853
dne 6854
intro 6855
mp 6801 2460 2460
intro 6857
intro 6858
mp 6803 2460 6859
intro 6860
dne 6861
mp 6801 6856 6862
intro 6863
mp 6796 2460 2460
intro 6865
intro 6866
mp 6803 2460 6867
intro 6868
dne 6869
mp 6796 6864 6870
intro 6871
mp 6804 6872 2460
mp 6823 2460 6873
intro 6874
gen 6875
mp 6806 6808 6876
intro 6877
dne 6878
subst 6791 193 5 6792 6879
mp 6781 2460 6880
intro 6881
gen 6882
mp 196 6770 6883
intro 6884
dne 6885
intro 6886
gen 6887
gen 6888
mp 2187 6768 6889
intro 6890
imp 1633 89
* 17 380
+ 2164 6893
+ 70 6893
= 6894 6895
+ 4870 1
= 6897 6771
= 4870 148
imp 6898 6899
= 4828 8
= 4827 5
imp 6901 6902
all 6903
spec 40 2164 2460
spec 6904 70 6905
spec 6900 6893 6906
* 112 636
+ 4870 6908
= 6909 1
* 18 380
+ 112 17
* 6912 636
= 6913 1
* 636 17
* 193 112
+ 148 6908
= 6916 6917
= 1 3830
mp 2154 2460 2460
intro 6920
intro 6921
mp 2162 2460 6922
intro 6923
dne 6924
imp 3679 89
imp 6926 3684
spec 240 127 2460
spec 6927 112 6928
mp 6892 6929 2460
mp 1638 6925 6930
refl 113
law 6932
subst 6919 113 127 6931 6933
subst 5970 127 113 6934 6547
s 3830
* 6936 112
= 6937 1
* 17 112
+ 17 6939
+ 6101 6940
= 1 6917
= 6917 1
+ 6101 6893
* 5 112
+ 6945 6908
+ 6945 1
= 6946 6947
= 6908 1
* 17 4059
* 112 5585
= 6951 1
* 17 51
+ 6953 6939
* 112 51
* 112 127
+ 6955 6956
+ 1 6956
= 6957 6958
spec 53 17 2460
refl 6954
law 6961
subst 6959 6953 17 6960 6962
* 112 313
+ 6955 335
= 6964 6965
* 127 8
+ 2240 5209
= 6967 6968
all 6969
spec 74 17 2460
spec 6970 51 6971
spec 6966 112 6972
subst 6952 6954 6940 6963 6973
= 6908 335
= 636 1
= 128 5539
spec 15 112 2460
spec 6977 51 6978
= 1 5600
= 5600 1
= 5604 193
refl 4091
law 6983
subst 6982 3710 112 3712 6984
addS 112 0
law 6986
subst 6981 4091 380 6985 6987
refl 4086
law 6989
subst 6980 4086 380 6988 6990
subst 6976 4086 4059 6979 6991
refl 6893
law 6993
subst 6975 380 4059 6992 6994
subst 6949 6950 6940 6974 6995
refl 6944
law 6997
subst 6948 6893 6940 6996 6998
+ 1 6908
= 6917 7000
= 335 6576
spec 66 17 2460
spec 7002 1 7003
refl 6895
law 7005
subst 7001 70 6101 7004 7006
subst 6943 6944 6941 6999 7007
subst 6942 6895 6941 7008 7006
+ 51 4082
* 7010 17
+ 5 127
+ 51 7012
* 7013 112
= 7014 1
+ 6101 6939
+ 17 7016
+ 112 6947
+ 6945 113
= 7018 7019
spec 4004 6101 4005
spec 7020 6939 7021
* 51 17
* 4082 17
+ 7023 7024
* 7012 112
+ 5777 7026
= 7027 1
+ 17 7024
+ 112 7026
= 7030 113
= 7026 1
+ 6101 430
+ 6945 2230
= 7034 6947
= 5209 5806
spec 66 112 2460
spec 7036 17 7037
refl 7033
law 7039
subst 7035 430 6939 7038 7040
* 7012 1
+ 59 5209
= 7042 7043
spec 80 1 2460
spec 79 112 7045
spec 7044 17 7046
subst 7032 7033 7016 7041 7047
refl 7029
law 7049
subst 7031 7024 7016 7048 7050
+ 1 7026
= 7027 7052
spec 56 17 2460
refl 7025
law 7055
subst 7053 7023 17 7054 7056
subst 7028 7029 7017 7051 7057
* 7013 1
+ 55 7042
= 7059 7060
spec 5801 4082 5802
spec 7061 17 7062
subst 7015 7025 7017 7058 7063
subst 7015 7017 6941 7022 7064
= 6937 6576
s 113
= 6936 1
+ 4082 51
+ 7012 51
= 7070 1
+ 1 4059
+ 5 313
= 7073 5592
spec 34 1 2460
spec 33 51 7075
spec 7074 112 7076
+ 1 4086
+ 5 5600
= 7079 8
refl 7078
law 7081
subst 7080 4086 4059 6979 7082
+ 7012 1
= 7084 4002
spec 23 1 2460
spec 22 112 7086
spec 7085 51 7087
subst 7071 7078 7072 7083 7088
subst 7071 7072 7010 7077 7089
s 4082
= 1 7070
+ 4082 0
s 7093
+ 7012 0
s 7095
= 7096 193
add0 4082
law 7098
refl 7094
law 7100
subst 7097 7093 4082 7099 7101
addS 4082 0
law 7103
subst 7071 7094 7091 7102 7104
refl 7069
law 7106
subst 7092 7069 7091 7105 7107
= 6936 193
spec 6977 1 6978
refl 7067
law 7111
subst 7109 113 4082 7110 7112
subst 7068 7091 7069 7108 7113
subst 7068 7069 7010 7090 7114
* 7067 17
refl 7116
law 7117
subst 7066 7067 7010 7115 7118
subst 6938 7011 6941 7065 7119
subst 6938 6941 6895 7009 7120
subst 6918 113 127 6935 7121
* 638 112
= 1 7123
= 18 0
imp 1799 7125
+ 590 446
* 59 7127
= 7128 17
imp 7129 89
imp 1146 7130
imp 7131 89
imp 7132 89
imp 1769 7133
imp 7134 89
imp 7135 89
imp 1836 7136
imp 7137 89
imp 7138 89
imp 1801 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 642 7153
imp 7154 89
imp 7126 7155
imp 7156 89
imp 2746 2802
imp 2777 4995
imp 7159 89
imp 7160 89
imp 2388 7161
imp 7162 89
imp 7163 89
imp 2753 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 2751 7178
imp 7179 89
imp 7158 7180
imp 7181 89
s 848
+ 7183 1
= 7184 638
imp 7185 89
all 7186
imp 7187 89
imp 7188 191
= 1046 848
imp 7190 89
all 7191
imp 7192 89
= 4939 1187
= 1046 5040
imp 7195 89
all 7196
imp 7197 89
+ 5045 446
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 89
imp 5037 7207
imp 7208 89
imp 7209 89
imp 258 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 4964 1272
imp 7219 89
imp 7220 89
imp 7218 7221
imp 7222 89
imp 7223 89
imp 7194 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7193 7238
imp 7239 89
imp 7189 7240
imp 7241 89
* 1 636
= 7123 7243
imp 7242 7244
imp 7182 7245
s 1022
+ 7247 1
= 7248 848
imp 7249 89
all 7250
imp 7251 89
imp 7252 191
= 2352 1022
imp 7254 89
all 7255
imp 7256 89
= 5029 1321
= 1046 5148
imp 7259 89
all 7260
imp 7261 89
+ 5153 446
= 17 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 7270 89
imp 5145 7271
imp 7272 89
imp 7273 89
imp 258 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 5065 1272
imp 7283 89
imp 7284 89
imp 7282 7285
imp 7286 89
imp 7287 89
imp 7258 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7257 7302
imp 7303 89
imp 7253 7304
imp 7305 89
* 1 638
= 1120 7307
imp 7306 7308
imp 3610 7309
all 7310
s 1222
+ 7312 1
= 7313 380
imp 7314 89
all 7315
imp 7316 89
imp 7317 191
= 740 1222
imp 7319 89
all 7320
imp 7321 89
= 1912 1648
= 1046 5294
imp 7324 89
all 7325
imp 7326 89
+ 5299 446
= 17 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 89
imp 5291 7336
imp 7337 89
imp 7338 89
imp 258 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 1951
imp 7348 89
imp 7349 89
imp 7323 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7322 7364
imp 7365 89
imp 7318 7366
imp 7367 89
= 1469 2089
imp 7368 7369
imp 3644 7370
all 7371
all 7372
spec 2095 127 2460
spec 7373 112 7374
spec 7311 17 7375
spec 7246 18 7376
mp 2128 7377 2460
imp 4933 191
imp 2388 7221
imp 7380 89
imp 7381 89
imp 4940 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 4938 7396
imp 7397 89
imp 7379 7398
imp 7399 89
= 113 0
imp 7188 7401
* 59 3861
= 7403 17
imp 7404 89
imp 1146 7405
imp 7406 89
imp 7407 89
imp 4964 7408
imp 7409 89
imp 7410 89
imp 7218 7411
imp 7412 89
imp 7413 89
imp 7194 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7193 7428
imp 7429 89
imp 7402 7430
imp 7431 89
imp 7400 7432
imp 7182 7433
imp 5023 191
imp 1075 7285
imp 7436 89
imp 7437 89
imp 5030 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 5028 7452
imp 7453 89
imp 7435 7454
imp 7455 89
imp 7252 216
imp 5065 1843
imp 7458 89
imp 7459 89
imp 7282 7460
imp 7461 89
imp 7462 89
imp 7258 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7257 7477
imp 7478 89
imp 7457 7479
imp 7480 89
imp 7456 7481
imp 3610 7482
all 7483
= 2626 380
imp 7485 89
all 7486
imp 7487 89
imp 7488 191
= 1912 1179
imp 2674 1951
imp 7491 89
imp 7492 89
imp 7490 7493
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
imp 6214 7507
imp 7508 89
imp 7489 7509
imp 7510 89
imp 7317 216
imp 7347 2010
imp 7513 89
imp 7514 89
imp 7323 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7322 7529
imp 7530 89
imp 7512 7531
imp 7532 89
imp 7511 7533
imp 3644 7534
all 7535
all 7536
spec 2036 127 2460
spec 7537 112 7538
spec 7484 17 7539
spec 7434 5 7540
mp 2128 7541 2460
mp 2153 7542 2460
mp 7157 7378 7543
refl 6915
law 7545
subst 7124 6915 6911 7544 7546
subst 6914 6915 6895 7122 7547
+ 6945 6940
+ 5 7549
= 1 6913
+ 5 17
* 7552 4059
+ 17 112
* 7554 5585
= 7555 1
+ 5 6945
+ 7557 6940
* 17 127
+ 17 7559
+ 7560 1
+ 7559 1
+ 17 7562
= 7561 7563
+ 112 8
= 159 7565
all 7566
spec 23 5 2460
spec 7567 6945 7568
spec 7564 6940 7569
* 5 4059
+ 7571 6950
* 17 5585
+ 7573 6951
= 7574 1
+ 7557 6950
+ 7560 6951
= 7577 7561
refl 7576
law 7579
subst 7578 6950 6940 6974 7580
+ 1 6951
= 7574 7582
= 7573 1
* 5 51
+ 7585 6945
+ 6953 7559
+ 1 7559
= 7587 7588
spec 53 5 2460
refl 7586
law 7591
subst 7589 7585 5 7590 7592
* 17 313
+ 6953 70
= 7594 7595
* 112 8
+ 148 335
= 7597 7598
all 7599
spec 74 5 2460
spec 7600 51 7601
spec 7596 112 7602
subst 7584 7586 7557 7593 7603
refl 7572
law 7605
subst 7583 7571 7557 7604 7606
subst 7575 7576 7558 7581 7607
* 7554 1
+ 70 335
= 7609 7610
* 135 1
+ 335 59
= 7612 7613
all 7614
spec 80 5 2460
spec 7615 17 7616
spec 7611 4059 7617
subst 7556 7572 7558 7608 7618
subst 7556 7558 7550 7570 7619
* 7552 380
* 7554 636
= 7622 7609
refl 7621
law 7624
subst 7623 380 4059 6992 7625
= 6913 7243
spec 4083 5 4084
refl 6911
law 7629
subst 7627 18 7552 7628 7630
subst 6914 7621 7553 7626 7631
subst 6914 7553 7550 7620 7632
subst 7551 6911 7550 7633 7630
+ 7557 6893
+ 7560 6908
= 7636 7561
refl 7635
law 7638
subst 7637 6893 6940 6996 7639
= 6909 7000
= 4870 1
= 4870 70
refl 2164
law 7644
subst 7643 380 4059 6992 7645
subst 7642 7571 7557 7604 7646
refl 6894
law 7648
subst 7641 2164 7557 7647 7649
subst 6910 7635 7558 7640 7650
subst 6910 7558 7550 7570 7651
subst 6910 7550 6911 7634 7652
subst 6910 6911 6895 7548 7653
mp 6896 6907 7654
mp 2165 2460 7655
intro 7656
= 4870 64
imp 3583 191
imp 2746 7659
imp 5527 191
= 1177 1036
imp 1075 1275
imp 7663 89
imp 7664 89
imp 7662 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 4794 7679
imp 7680 89
imp 7661 7681
imp 7682 89
imp 7683 191
imp 5527 7684
all 7685
spec 1300 127 2460
spec 7686 112 7687
spec 7660 17 7688
mp 1633 7689 2460
mp 2128 7690 2460
subst 2188 17 0 7691 6743
= 7243 6099
imp 7400 191
imp 4933 7694
spec 7686 380 7687
spec 7695 5 7696
= 128 636
imp 7698 89
all 7699
imp 7700 89
imp 2739 3679
imp 2746 7702
imp 108 3311
imp 5527 7704
all 7705
spec 125 636 2460
spec 7706 112 7707
spec 7703 380 7708
mp 1633 7709 2460
spec 102 112 2460
mp 7701 7710 7711
mp 1727 7697 7712
mp 2153 7713 2460
subst 2207 5 0 7714 6694
* 0 636
= 7716 1
= 1 6099
spec 49 1 2460
refl 48
law 7720
subst 7718 48 0 7719 7721
* 0 4059
spec 49 4059 2460
= 7716 48
* 0 380
refl 7726
law 7727
subst 7725 380 4059 6992 7728
subst 7717 7723 0 7724 7729
subst 7717 0 48 7722 7730
subst 7693 0 5 7715 7731
subst 7658 0 17 7692 7732
mp 2165 2460 7733
intro 7734
mp 6892 7657 7735
intro 7736
dne 7737
intro 7738
intro 7739
intro 7740
gen 7741
gen 7742
gen 7743
gen 7744
gen 7745
mp 2173 6891 7746
intro 7747
imp 1305 89
imp 5453 89
= 8 446
imp 7751 89
all 7752
imp 7753 89
imp 7750 7754
spec 240 112 2460
spec 7755 17 7756
mp 7749 7757 2460
= 6915 2164
= 740 1224
imp 7760 89
all 7761
imp 7762 89
+ 1229 112
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 89
imp 1221 7772
imp 7773 89
imp 7774 89
imp 258 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
spec 892 127 2460
= 7123 4870
* 848 127
= 7788 4827
imp 1146 89
all 7790
spec 892 17 2460
* 1022 446
= 7793 4840
= 69 193
imp 7795 89
all 7796
= 59 0
imp 7798 89
spec 198 59 2460
= 0 59
spec 6697 59 6698
= 313 148
imp 7803 89
all 7804
imp 7805 89
imp 326 7806
imp 571 7807
spec 333 5 2460
spec 7808 1 7809
= 740 1323
imp 7811 89
all 7812
imp 7813 89
+ 1328 112
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 89
imp 1320 7823
imp 7824 89
imp 7825 89
imp 258 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 326
spec 991 590 2460
spec 7835 5 7836
mp 1372 7837 2460
mp 322 7810 7838
= 740 1470
imp 7840 89
all 7841
imp 7842 89
+ 1475 112
= 17 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7843 7849
imp 7850 89
imp 7851 89
imp 1468 7852
imp 7853 89
imp 7854 89
imp 258 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 326
spec 991 112 2460
spec 7864 1 7865
mp 1146 7866 2460
mp 326 7839 7867
mp 330 7802 7868
= 1 69
refl 59
law 7871
subst 7870 59 0 2460 7872
mp 7801 7869 7873
intro 7874
mp 7799 7800 7875
* 1222 590
* 446 1022
= 7877 7878
* 7877 193
* 7878 193
= 7880 7881
* 1187 597
* 7883 193
* 590 1222
* 7885 193
= 7884 7886
= 7883 7885
imp 7887 7888
* 1321 765
* 7890 193
= 7891 221
= 7890 5
imp 7892 7893
all 7894
spec 229 7877 2460
spec 7895 7878 7896
spec 7889 1 7897
* 7883 1
* 7885 1
= 7899 7900
* 7883 430
= 7902 1
* 69 590
* 1222 7904
* 7878 69
* 430 597
* 1187 7907
= 7908 1
* 1222 112
* 1187 127
= 7911 1
* 1022 17
* 7913 5
* 7914 446
* 7910 17
* 7916 590
= 7917 1
* 17 446
* 5 7919
* 446 597
* 17 7921
* 5 7922
+ 7920 7923
* 7885 430
= 1 7925
= 7925 1
+ 446 7921
* 5 17
* 7928 7929
* 590 765
+ 590 7931
* 7932 6939
= 7933 1
* 446 7929
* 7921 7929
+ 7935 7936
* 590 6939
* 7931 6939
+ 7938 7939
= 7940 1
+ 7920 7936
* 112 590
* 17 7943
+ 7944 7939
+ 7944 1
= 7945 7946
= 7939 1
* 17 597
* 5 7949
* 446 7950
* 112 765
* 17 7952
* 590 7953
= 7954 1
* 446 7949
* 5 7956
* 590 7952
* 17 7958
= 7959 70
= 7958 1
* 7919 597
* 7943 1
* 590 1
* 112 7964
= 7963 7965
* 2240 1
* 127 59
= 7967 7968
all 7969
spec 86 17 2460
spec 7970 446 7971
spec 7966 597 7972
* 4907 597
* 590 112
* 7975 765
* 1 765
= 7976 7977
* 1 590
= 7964 7979
spec 66 446 2460
spec 7980 17 7981
refl 7974
law 7983
subst 7978 4907 7919 7982 7984
= 1 7976
* 7975 1
* 590 335
= 7987 7988
* 6225 1
* 597 59
= 7990 7991
all 7992
spec 86 446 2460
spec 7993 17 7994
spec 7989 597 7995
subst 7986 7974 7956 7996 7984
subst 7961 7974 7962 7985 7997
subst 7961 7962 7922 7973 7998
refl 7957
law 8000
subst 7960 7956 7922 7999 8001
* 5 446
* 8003 7949
* 17 590
* 8005 1
* 17 7964
= 8006 8007
* 148 1
* 112 59
= 8009 8010
all 8011
spec 86 5 2460
spec 8012 446 8013
spec 8008 7949 8014
* 4894 7949
* 5484 7952
* 1 7952
= 8017 8018
spec 7980 5 7981
refl 8016
law 8021
subst 8019 4894 8003 8020 8022
= 1 8017
* 5484 1
* 590 70
= 8025 8026
spec 7993 5 7994
spec 8027 7949 8028
subst 8024 8016 7951 8029 8022
subst 7955 8016 8004 8023 8030
subst 7955 8004 7957 8015 8031
subst 7955 7957 7923 8002 8032
* 597 7929
* 446 8034
* 765 6939
* 590 8036
= 8037 7964
= 8036 1
* 597 17
* 5 8040
* 17 6242
= 8042 70
* 765 1
= 8044 7977
spec 66 597 2460
spec 8045 17 8046
refl 8041
law 8048
subst 8043 8040 7949 8047 8049
* 5 597
* 8051 17
* 17 765
* 8053 1
* 17 8044
= 8054 8055
spec 8012 597 8013
spec 8056 17 8057
* 6225 17
* 765 17
* 8060 112
= 8061 6576
spec 8045 5 8046
refl 8059
law 8064
subst 8062 6225 8051 8063 8065
= 1 8061
* 8060 1
* 765 70
= 8068 8069
* 798 5
* 8071 1
* 798 59
= 8072 8073
all 8074
spec 86 597 2460
spec 8075 5 8076
spec 8070 17 8077
subst 8067 8059 8034 8078 8065
subst 8039 8059 8052 8066 8079
subst 8039 8052 8041 8058 8080
subst 8039 8041 7950 8050 8081
refl 8035
law 8083
subst 8038 8034 7950 8082 8084
* 7931 1
* 590 8044
= 8086 8087
spec 7993 597 7994
spec 8088 7929 8089
subst 7948 8035 7951 8085 8090
subst 7948 7951 7923 8033 8091
refl 7942
law 8093
subst 7947 7936 7923 8092 8094
+ 1 7939
= 7940 8096
= 7938 1
* 5 4907
* 17 7975
= 8100 70
refl 8099
law 8102
subst 8101 4907 7919 7982 8103
* 8003 17
spec 8008 17 8014
* 4894 17
* 5484 112
= 8108 6576
refl 8107
law 8110
subst 8109 4894 8003 8020 8111
= 1 8108
spec 8027 17 8028
subst 8113 8107 7935 8114 8111
subst 8098 8107 8105 8112 8115
subst 8098 8105 8099 8106 8116
subst 8098 8099 7920 8104 8117
refl 7937
law 8119
subst 8097 7935 7920 8118 8120
subst 7941 7942 7924 8095 8121
* 7932 1
+ 7964 8086
= 8123 8124
+ 597 5
* 8126 1
* 597 1
+ 8128 59
= 8127 8129
all 8130
spec 80 446 2460
spec 8131 7921 8132
spec 8125 7929 8133
subst 7934 7937 7924 8122 8134
* 7928 69
* 7932 430
= 8137 8123
spec 7002 5 7003
refl 8136
law 8140
subst 8138 69 7929 8139 8141
* 1 430
= 7925 8143
= 7885 1
+ 51 597
* 446 8146
+ 51 765
* 590 8148
= 8149 1
* 446 51
+ 8151 7921
* 590 51
+ 8153 7931
+ 1 7931
= 8154 8155
spec 53 446 2460
refl 8152
law 8158
subst 8156 8151 446 8157 8159
* 590 313
+ 8153 7964
= 8161 8162
* 597 8
+ 6225 8128
= 8164 8165
all 8166
spec 74 446 2460
spec 8167 51 8168
spec 8163 597 8169
subst 8150 8152 7928 8160 8170
= 7885 7964
= 1222 1
+ 597 51
+ 1 765
= 5199 8175
spec 15 597 2460
spec 8176 51 8177
+ 765 51
= 1 8179
= 8179 1
s 3463
+ 765 0
s 8183
= 8184 193
add0 597
law 8186
refl 8182
law 8188
subst 8185 3463 597 8187 8189
addS 597 0
law 8191
subst 8181 8182 1022 8190 8192
refl 8174
law 8194
subst 8180 8174 1022 8193 8195
subst 8173 8174 8146 8178 8196
refl 7878
law 8198
subst 8172 1022 8146 8197 8199
subst 8145 8147 7928 8171 8200
refl 7906
law 8202
subst 8144 7878 7928 8201 8203
subst 7927 8136 7930 8142 8204
subst 7927 7930 7924 8135 8205
subst 7926 7906 7924 8206 8203
+ 7929 7950
* 8208 446
+ 6939 7953
* 8210 590
= 8211 1
* 7929 446
* 7950 446
+ 8213 8214
* 6939 590
* 7953 590
+ 8216 8217
= 8218 1
+ 7920 8214
+ 7944 8217
= 8221 7946
= 8217 1
* 7949 446
* 5 8224
* 7952 590
* 17 8226
= 8227 70
= 8226 1
* 597 446
* 17 8230
* 765 590
* 112 8232
= 8233 335
spec 8045 446 8046
refl 8231
law 8236
subst 8234 8230 7921 8235 8237
* 7952 1
* 112 8044
= 8239 8240
spec 7970 597 7971
spec 8241 446 8242
subst 8229 8231 7922 8238 8243
refl 8225
law 8245
subst 8228 8224 7922 8244 8246
* 7953 1
* 17 8239
= 8248 8249
spec 8012 7949 8013
spec 8250 446 8251
subst 8223 8225 7923 8247 8252
refl 8220
law 8254
subst 8222 8214 7923 8253 8255
+ 1 8217
= 8218 8257
* 6939 1
* 17 335
= 8259 8260
spec 8012 17 8013
spec 8261 446 8262
refl 8215
law 8264
subst 8258 8213 7920 8263 8265
subst 8219 8220 7924 8256 8266
* 8210 1
+ 8259 8248
= 8268 8269
+ 6956 5
* 8271 1
* 6956 1
+ 8273 59
= 8272 8274
all 8275
spec 80 7929 2460
spec 8276 7950 8277
spec 8270 446 8278
subst 8212 8215 7924 8267 8279
= 7917 7979
= 7916 1
+ 17 7949
* 8283 5
+ 112 7952
* 8285 17
= 8286 1
* 7949 5
+ 69 8288
* 7952 17
+ 430 8290
= 8291 1
+ 7929 8288
+ 6939 8290
+ 6939 1
= 8294 8295
= 8290 1
* 17 8051
* 112 8053
= 8299 1
* 7929 597
spec 8261 597 8262
* 69 597
* 430 765
= 8304 7977
refl 8303
law 8306
subst 8305 69 7929 8139 8307
= 1 8304
* 430 1
* 112 70
= 8310 8311
spec 7970 5 7971
spec 8312 597 8313
subst 8309 8303 8298 8314 8307
subst 8300 8303 8301 8308 8315
subst 8300 8301 7950 8302 8316
* 17 6225
* 112 8060
= 8319 335
refl 8318
law 8321
subst 8320 6225 8051 8063 8322
spec 8241 5 8242
subst 8297 8318 8298 8323 8324
subst 8297 8298 7950 8317 8325
refl 8293
law 8327
subst 8296 8288 7950 8326 8328
+ 1 8290
= 8291 8330
refl 8289
law 8332
subst 8331 69 7929 8139 8333
subst 8292 8293 8208 8329 8334
* 8285 1
+ 335 8239
= 8336 8337
* 3830 1
+ 5209 59
= 8339 8340
all 8341
spec 80 17 2460
spec 8342 7949 8343
spec 8338 5 8344
subst 8287 8289 8208 8335 8345
= 7916 6101
= 7910 1
* 8146 17
* 8148 112
= 8350 1
+ 7023 8040
+ 5777 6242
= 8353 1
+ 17 8040
+ 112 6242
= 8356 113
refl 8355
law 8358
subst 8357 8040 7949 8047 8359
+ 1 6242
= 8353 8361
refl 8352
law 8363
subst 8362 7023 17 7054 8364
subst 8354 8355 8283 8360 8365
* 8148 1
+ 55 8044
= 8367 8368
spec 5801 597 5802
spec 8369 17 8370
subst 8351 8352 8283 8366 8371
= 7910 6576
refl 7913
law 8374
subst 8373 1022 8146 8197 8375
subst 8348 8349 8283 8372 8376
refl 7914
law 8378
subst 8347 7913 8283 8377 8379
subst 8282 8284 8208 8346 8380
refl 7915
law 8382
subst 8281 7914 8208 8381 8383
subst 7918 8209 7924 8280 8384
subst 7918 7924 7906 8207 8385
= 1 7917
* 1321 446
s 8388
+ 8389 1
= 8390 1744
imp 8391 89
all 8392
imp 8393 89
+ 1749 8388
= 17 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 89
imp 1741 8403
imp 8404 89
imp 8405 89
imp 258 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
* 1648 590
s 8415
+ 8416 1
= 8417 1811
imp 8418 89
all 8419
imp 8420 89
+ 1816 8415
= 17 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8421 8427
imp 8428 89
imp 8429 89
imp 1808 8430
imp 8431 89
imp 8432 89
imp 258 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
+ 1022 127
= 8442 1222
+ 1921 1
= 8444 1222
imp 8445 89
all 8446
imp 8447 89
imp 8448 4187
= 2626 1187
imp 8450 89
all 8451
imp 8452 89
= 5283 1085
= 169 3233
imp 8455 89
all 8456
imp 8457 89
imp 8458 297
all 8459
all 8460
s 2883
* 8462 5
s 8463
= 1046 8464
imp 8465 89
all 8466
imp 8467 89
* 1 8464
+ 8469 446
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8468 8475
imp 8476 89
imp 8477 89
imp 8461 8478
imp 8479 89
imp 8480 89
imp 258 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
* 59 798
= 8490 17
imp 8491 89
imp 1146 8492
imp 8493 89
imp 8494 89
imp 5319 8495
imp 8496 89
imp 8497 89
imp 8489 8498
imp 8499 89
imp 8500 89
imp 8454 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8453 8515
imp 8516 89
imp 8449 8517
imp 8518 89
+ 1742 1
= 8520 1187
imp 8521 89
all 8522
imp 8523 89
imp 8524 4307
= 2862 1321
imp 8526 89
all 8527
imp 8528 89
+ 1085 112
= 8530 1048
s 3068
= 169 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 297
all 8537
all 8538
s 3076
* 8540 5
s 8541
= 1046 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 446
= 17 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
imp 8555 89
imp 8539 8556
imp 8557 89
imp 8558 89
imp 258 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
= 637 8464
imp 8568 89
all 8569
imp 8570 89
+ 8469 127
= 17 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 8579 89
imp 8461 8580
imp 8581 89
imp 8582 89
imp 258 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
* 59 1036
= 8592 17
imp 8593 89
imp 1146 8594
imp 8595 89
imp 8596 89
imp 8591 8597
imp 8598 89
imp 8599 89
imp 8567 8600
imp 8601 89
imp 8602 89
imp 8531 8603
imp 8604 89
imp 8605 89
all 8606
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
imp 8529 8617
imp 8618 89
imp 8525 8619
imp 8620 89
+ 1222 446
= 8622 1187
* 1085 597
s 8624
+ 8625 1
= 8626 5040
imp 8627 89
all 8628
imp 8629 89
+ 5045 8624
= 17 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
imp 8638 89
imp 5037 8639
imp 8640 89
imp 8641 89
imp 258 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
* 7910 1
* 8651 590
= 8652 7911
imp 7783 8653
imp 8441 8654
imp 8650 8655
imp 8623 8656
imp 8621 8657
+ 1809 1
= 8659 1321
imp 8660 89
all 8661
imp 8662 89
= 597 0
imp 8663 8664
= 3055 1648
imp 8666 89
all 8667
imp 8668 89
+ 1048 112
= 8670 2647
s 3225
= 169 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 297
all 8677
all 8678
s 3233
* 8680 5
s 8681
= 1046 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 446
= 17 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 89
imp 8679 8696
imp 8697 89
imp 8698 89
imp 258 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
= 637 8542
imp 8708 89
all 8709
imp 8710 89
+ 8547 127
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 8539 8720
imp 8721 89
imp 8722 89
imp 258 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
* 59 1179
= 8732 17
imp 8733 89
imp 1146 8734
imp 8735 89
imp 8736 89
imp 8731 8737
imp 8738 89
imp 8739 89
imp 8707 8740
imp 8741 89
imp 8742 89
imp 8671 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8669 8757
imp 8758 89
imp 8665 8759
imp 8760 89
+ 1187 590
= 8762 1321
* 1048 765
s 8764
+ 8765 1
= 8766 5148
imp 8767 89
all 8768
imp 8769 89
+ 5153 8764
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
imp 8778 89
imp 5145 8779
imp 8780 89
imp 8781 89
imp 258 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 740 1189
imp 8791 89
all 8792
imp 8793 89
+ 1194 112
= 17 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 8802 89
imp 1186 8803
imp 8804 89
imp 8805 89
imp 258 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
= 4990 8388
imp 8814 8815
imp 5065 8816
imp 8790 8817
imp 8763 8818
imp 8761 8819
all 8820
+ 5038 1
= 8822 1648
imp 8823 89
all 8824
imp 8825 89
= 765 0
imp 8826 8827
= 3214 1085
imp 8829 89
all 8830
imp 8831 89
+ 2647 112
= 8833 2883
v n20
s 8835
= 169 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 297
all 8841
all 8842
s 8532
* 8844 5
s 8845
= 1046 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 446
= 17 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
imp 8859 89
imp 8843 8860
imp 8861 89
imp 8862 89
imp 258 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
= 637 8682
imp 8872 89
all 8873
imp 8874 89
+ 8687 127
= 17 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8875 8881
imp 8882 89
imp 8883 89
imp 8679 8884
imp 8885 89
imp 8886 89
imp 258 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
* 59 1084
= 8896 17
imp 8897 89
imp 1146 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
imp 8903 89
imp 8871 8904
imp 8905 89
imp 8906 89
imp 8834 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8832 8921
imp 8922 89
imp 8828 8923
imp 8924 89
+ 1321 597
= 8926 1648
imp 7834 1148
imp 5173 8928
imp 7347 8929
imp 8927 8930
imp 8925 8931
all 8932
all 8933
+ 5146 1
= 8935 1085
imp 8936 89
all 8937
imp 8938 89
= 798 0
imp 8939 8940
+ 1085 1
= 8942 1048
imp 8943 89
all 8944
imp 8945 89
+ 2883 112
= 8947 3076
v n21
s 8949
= 169 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 297
all 8955
all 8956
s 8672
* 8958 5
s 8959
= 1046 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 446
= 17 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
imp 8973 89
imp 8957 8974
imp 8975 89
imp 8976 89
imp 258 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
= 637 8846
imp 8986 89
all 8987
imp 8988 89
+ 8851 127
= 17 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
imp 8997 89
imp 8843 8998
imp 8999 89
imp 9000 89
imp 258 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
* 59 1047
= 9010 17
imp 9011 89
imp 1146 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 89
imp 8985 9018
imp 9019 89
imp 9020 89
imp 8948 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 8946 9035
imp 9036 89
imp 8941 9037
imp 9038 89
imp 1146 8491
imp 5319 9040
imp 8489 9041
imp 8454 9042
imp 9039 9043
all 9044
all 9045
all 9046
+ 5292 1
= 9048 1048
imp 9049 89
all 9050
imp 9051 89
imp 9052 1028
+ 1048 1
= 9054 2647
imp 9055 89
all 9056
imp 9057 89
+ 3076 112
= 9059 3233
v n22
s 9061
= 169 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 297
all 9067
all 9068
s 8836
* 9070 5
s 9071
= 1046 9072
imp 9073 89
all 9074
imp 9075 89
* 1 9072
+ 9077 446
= 17 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9076 9083
imp 9084 89
imp 9085 89
imp 9069 9086
imp 9087 89
imp 9088 89
imp 258 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
= 637 8960
imp 9098 89
all 9099
imp 9100 89
+ 8965 127
= 17 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9101 9107
imp 9108 89
imp 9109 89
imp 8957 9110
imp 9111 89
imp 9112 89
imp 258 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 1152
imp 9122 89
imp 9123 89
imp 9097 9124
imp 9125 89
imp 9126 89
imp 9060 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9058 9141
imp 9142 89
imp 9053 9143
imp 9144 89
imp 8591 1252
imp 8567 9146
imp 8531 9147
imp 9145 9148
all 9149
all 9150
all 9151
all 9152
+ 8462 1
= 9154 590
imp 9155 89
all 9156
imp 9157 89
imp 9158 1028
= 1030 2883
imp 9160 89
all 9161
imp 9162 89
= 1035 8532
v n23
s 9165
= 169 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 297
all 9171
all 9172
s 8950
* 9174 5
s 9175
= 1046 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 446
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 9173 9190
imp 9191 89
imp 9192 89
imp 258 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 1155
imp 9202 89
imp 9203 89
imp 9164 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9163 9218
imp 9219 89
imp 9159 9220
imp 9221 89
= 1177 2647
imp 8707 1253
imp 9223 9224
imp 9222 9225
all 9226
all 9227
all 9228
all 9229
all 9230
spec 1262 1222 2460
spec 9231 1022 9232
spec 9153 446 9233
spec 9047 127 9234
spec 8934 7910 9235
spec 8821 7913 9236
spec 8658 5 9237
mp 8519 9238 2460
= 8622 1
= 4322 193
refl 3952
law 9242
subst 9241 3861 765 2460 9243
+ 127 597
+ 51 9245
= 1 4322
= 4322 1
+ 9245 51
+ 446 765
+ 9250 51
= 9251 1
+ 127 8146
spec 5627 597 5633
+ 127 8174
+ 446 8179
= 9256 2155
refl 9255
law 9258
subst 9257 8174 8146 8178 9259
+ 9250 1
+ 446 5199
= 9261 9262
+ 5726 1
= 9264 5628
all 9265
spec 23 127 2460
spec 9266 597 9267
spec 9263 51 9268
subst 9252 9255 9253 9260 9269
subst 9252 9253 9246 9254 9270
s 9245
= 1 9251
+ 9245 0
s 9274
+ 9250 0
s 9276
= 9277 193
add0 9245
law 9279
refl 9275
law 9281
subst 9278 9274 9245 9280 9282
addS 9245 0
law 9284
subst 9252 9275 9272 9283 9285
refl 9249
law 9287
subst 9273 9249 9272 9286 9288
spec 8176 127 8177
subst 9241 3861 9245 9290 9243
subst 9248 9272 9249 9289 9291
subst 9248 9249 9246 9271 9292
subst 9247 3952 9246 9293 9243
+ 8146 127
+ 8148 446
= 9296 1
+ 51 3861
+ 51 2362
= 9299 313
refl 9298
law 9301
subst 9300 3861 9245 9290 9302
+ 8148 1
+ 51 5199
= 9304 9305
spec 5594 597 5595
spec 9306 127 9307
subst 9297 9298 9246 9303 9308
= 8622 5541
refl 8442
law 9311
subst 9310 1022 8146 8197 9312
subst 9240 9295 9246 9309 9313
subst 9240 9246 3952 9294 9314
subst 9240 3952 1222 9244 9315
mp 8443 9239 9316
= 2352 1650
imp 9318 89
all 9319
imp 9320 89
+ 1655 590
= 17 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
imp 9329 89
imp 1647 9330
imp 9331 89
imp 9332 89
imp 258 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 740 1087
imp 9342 89
all 9343
imp 9344 89
+ 1092 112
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 89
imp 1083 9354
imp 9355 89
imp 9356 89
imp 258 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
* 1085 112
s 9366
+ 9367 1
= 9368 5040
imp 9369 89
all 9370
imp 9371 89
+ 5045 9366
= 17 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9372 9378
imp 9379 89
imp 9380 89
imp 5037 9381
imp 9382 89
imp 9383 89
imp 258 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9365 9392
spec 888 765 2460
spec 9393 112 9394
mp 9341 9395 2460
mp 8441 9317 9396
= 740 1650
imp 9398 89
all 9399
imp 9400 89
+ 1655 112
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 89
imp 1647 9410
imp 9411 89
imp 9412 89
imp 258 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
* 1648 112
s 9422
+ 9423 1
= 9424 1811
imp 9425 89
all 9426
imp 9427 89
+ 1816 9422
= 17 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
imp 9436 89
imp 1808 9437
imp 9438 89
imp 9439 89
imp 258 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9421 9448
spec 888 597 2460
spec 9449 17 9450
mp 1348 9451 2460
mp 8414 9397 9452
mp 1495 9453 2460
subst 8387 7915 7910 9454 8383
subst 7912 7915 7906 8386 9455
* 1187 1
= 7908 9457
= 3861 765
imp 5218 4307
imp 5249 8597
imp 9461 89
imp 9462 89
imp 2910 9463
imp 9464 89
imp 9465 89
imp 5225 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 5223 9480
imp 9481 89
imp 9460 9482
imp 9483 89
= 3055 798
imp 9485 89
all 9486
imp 9487 89
imp 9488 8664
= 5345 1036
imp 9490 89
all 9491
imp 9492 89
+ 1084 112
= 9494 1047
= 637 2885
imp 9496 89
all 9497
imp 9498 89
+ 2890 127
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 89
imp 2882 9508
imp 9509 89
imp 9510 89
imp 258 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 8737
imp 9520 89
imp 9521 89
imp 3103 9522
imp 9523 89
imp 9524 89
imp 9495 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9493 9539
imp 9540 89
imp 9489 9541
imp 9542 89
= 2362 798
= 1023 1087
imp 9545 89
all 9546
imp 9547 89
+ 1092 597
= 17 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9548 9554
imp 9555 89
imp 9556 89
imp 1083 9557
imp 9558 89
imp 9559 89
imp 258 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
* 335 597
= 9569 127
imp 7783 9570
imp 9341 9571
imp 9568 9572
imp 9544 9573
imp 9543 9574
= 3214 1036
imp 9576 89
all 9577
imp 9578 89
imp 9579 8827
= 5424 1179
imp 9581 89
all 9582
imp 9583 89
+ 1047 112
= 9585 1076
= 637 3078
imp 9587 89
all 9588
imp 9589 89
+ 3083 127
= 17 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9590 9596
imp 9597 89
imp 9598 89
imp 3075 9599
imp 9600 89
imp 9601 89
imp 258 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 8901
imp 9611 89
imp 9612 89
imp 3260 9613
imp 9614 89
imp 9615 89
imp 9586 9616
imp 9617 89
imp 9618 89
all 9619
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
imp 9584 9630
imp 9631 89
imp 9580 9632
imp 9633 89
= 3730 1036
= 2626 1050
imp 9636 89
all 9637
imp 9638 89
+ 1055 765
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 89
imp 1045 9648
imp 9649 89
imp 9650 89
imp 258 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
= 1147 446
imp 8814 9660
imp 1112 9661
imp 9659 9662
imp 9635 9663
imp 9634 9664
all 9665
= 8942 1179
imp 9667 89
all 9668
imp 9669 89
imp 9670 8940
+ 1179 1
= 9672 1084
imp 9673 89
all 9674
imp 9675 89
+ 1076 112
= 9677 1038
= 169 8835
imp 9679 89
all 9680
imp 9681 89
imp 9682 297
all 9683
all 9684
* 8532 5
s 9686
= 1046 9687
imp 9688 89
all 9689
imp 9690 89
* 1 9687
+ 9692 446
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9691 9698
imp 9699 89
imp 9700 89
imp 9685 9701
imp 9702 89
imp 9703 89
imp 258 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
= 637 3235
imp 9713 89
all 9714
imp 9715 89
+ 3240 127
= 17 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
imp 9724 89
imp 3232 9725
imp 9726 89
imp 9727 89
imp 258 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 9015
imp 9737 89
imp 9738 89
imp 9712 9739
imp 9740 89
imp 9741 89
imp 9678 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9676 9756
imp 9757 89
imp 9671 9758
imp 9759 89
= 3876 1179
imp 7834 8491
imp 3024 9762
imp 2674 9763
imp 9761 9764
imp 9760 9765
all 9766
all 9767
= 9054 1084
imp 9769 89
all 9770
imp 9771 89
= 1036 0
imp 9772 9773
+ 1084 1
= 9775 1047
imp 9776 89
all 9777
imp 9778 89
+ 1038 112
= 9780 2639
= 169 8949
imp 9782 89
all 9783
imp 9784 89
imp 9785 297
all 9786
all 9787
* 8672 5
s 9789
= 1046 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 446
= 17 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
imp 9803 89
imp 9788 9804
imp 9805 89
imp 9806 89
imp 258 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
= 637 9687
imp 9816 89
all 9817
imp 9818 89
+ 9692 127
= 17 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9819 9825
imp 9826 89
imp 9827 89
imp 9685 9828
imp 9829 89
imp 9830 89
imp 258 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
* 59 1076
= 9840 17
imp 9841 89
imp 1146 9842
imp 9843 89
imp 9844 89
imp 9839 9845
imp 9846 89
imp 9847 89
imp 9815 9848
imp 9849 89
imp 9850 89
imp 9781 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9779 9865
imp 9866 89
imp 9774 9867
imp 9868 89
imp 1146 8593
imp 5249 9870
imp 2910 9871
imp 5225 9872
imp 9869 9873
all 9874
all 9875
all 9876
+ 2647 1
= 9878 1047
imp 9879 89
all 9880
imp 9881 89
imp 9882 1028
+ 1047 1
= 9884 1076
imp 9885 89
all 9886
imp 9887 89
+ 2639 112
= 9889 2875
= 169 9061
imp 9891 89
all 9892
imp 9893 89
imp 9894 297
all 9895
all 9896
* 8836 5
s 9898
= 1046 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 446
= 17 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 89
imp 9897 9913
imp 9914 89
imp 9915 89
imp 258 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
= 637 9790
imp 9925 89
all 9926
imp 9927 89
+ 9795 127
= 17 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
imp 9936 89
imp 9788 9937
imp 9938 89
imp 9939 89
imp 258 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 1152
imp 9949 89
imp 9950 89
imp 9924 9951
imp 9952 89
imp 9953 89
imp 9890 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9888 9968
imp 9969 89
imp 9883 9970
imp 9971 89
imp 9519 1252
imp 3103 9973
imp 9495 9974
imp 9972 9975
all 9976
all 9977
all 9978
all 9979
+ 2883 1
= 9981 590
imp 9982 89
all 9983
imp 9984 89
imp 9985 1028
= 1030 1038
imp 9987 89
all 9988
imp 9989 89
= 1035 3068
= 169 9165
imp 9992 89
all 9993
imp 9994 89
imp 9995 297
all 9996
all 9997
* 8950 5
s 9999
= 1046 10000
imp 10001 89
all 10002
imp 10003 89
* 1 10000
+ 10005 446
= 17 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 10004 10011
imp 10012 89
imp 10013 89
imp 9998 10014
imp 10015 89
imp 10016 89
imp 258 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 1155
imp 10026 89
imp 10027 89
imp 9991 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 9990 10042
imp 10043 89
imp 9986 10044
imp 10045 89
= 1177 1076
imp 3260 1253
imp 10047 10048
imp 10046 10049
all 10050
all 10051
all 10052
all 10053
all 10054
spec 1262 765 2460
spec 10055 597 10056
spec 9980 590 10057
spec 9877 127 10058
spec 9768 112 10059
spec 9666 17 10060
spec 9575 5 10061
mp 9484 10062 2460
mp 9459 10063 2460
mp 9341 10064 2460
mp 1348 10065 2460
mp 1495 10066 2460
refl 7905
law 10068
subst 9458 7904 112 10067 10069
subst 7909 7910 7906 9456 10070
* 5 8005
* 17 7931
* 5 10073
+ 10072 10074
= 1 7908
* 8148 10072
+ 51 798
* 112 597
* 17 10079
* 10078 10080
= 10081 1
* 51 10072
* 765 10072
+ 10083 10084
* 51 10080
* 798 10080
+ 10086 10087
= 10088 1
+ 10072 10084
+ 10080 10087
+ 10080 1
= 10091 10092
= 10087 1
* 765 8005
* 5 10095
* 798 10079
* 17 10097
= 10098 70
= 10097 1
* 17 8232
* 798 597
* 112 10102
= 10103 335
* 798 1
* 1 798
= 10105 10106
spec 66 765 2460
spec 10107 590 10108
refl 10101
law 10110
subst 10104 8232 7931 10109 10111
* 8053 590
* 112 798
* 10114 1
* 112 10105
= 10115 10116
spec 7970 765 7971
spec 10117 590 10118
* 8060 590
* 798 112
* 10121 597
* 1 597
= 10122 10123
spec 10107 17 10108
refl 10120
law 10126
subst 10124 8060 8053 10125 10127
= 1 10122
* 10121 1
* 798 335
= 10130 10131
* 1036 5
* 10133 1
* 1036 59
= 10134 10135
all 10136
spec 86 765 2460
spec 10137 17 10138
spec 10132 590 10139
subst 10129 10120 10095 10140 10127
subst 10100 10120 10113 10128 10141
subst 10100 10113 10101 10119 10142
subst 10100 10101 10073 10112 10143
refl 10096
law 10145
subst 10099 10095 10073 10144 10146
* 5 765
* 10148 8005
* 17 798
* 10150 1
* 17 10105
= 10151 10152
spec 8012 765 8013
spec 10153 8005 10154
* 6252 8005
* 798 17
* 10157 10079
* 1 10079
= 10158 10159
spec 10107 5 10108
refl 10156
law 10162
subst 10160 6252 10148 10161 10163
= 1 10158
* 10157 1
* 798 70
= 10166 10167
spec 10137 5 10138
spec 10168 8005 10169
subst 10165 10156 10084 10170 10163
subst 10094 10156 10149 10164 10171
subst 10094 10149 10096 10155 10172
subst 10094 10096 10074 10147 10173
refl 10090
law 10175
subst 10093 10084 10074 10174 10176
+ 1 10087
= 10088 10178
spec 56 10072 2460
refl 10085
law 10181
subst 10179 10083 10072 10180 10182
subst 10089 10090 10075 10177 10183
* 10078 1
+ 55 10105
= 10185 10186
spec 5801 765 5802
spec 10187 10072 10188
subst 10082 10085 10075 10184 10189
* 8148 7904
* 10078 7907
= 10192 10185
= 7907 1
* 7929 590
spec 8261 590 8262
= 7907 10123
refl 7904
law 10198
subst 10197 69 7929 8139 10199
subst 10194 10195 10072 10196 10200
refl 10191
law 10202
subst 10193 7904 10072 10201 10203
* 1 7907
= 7908 10205
= 1187 1
+ 1 798
= 5345 10208
spec 15 765 2460
spec 10209 51 10210
+ 798 51
= 1 10212
= 10212 1
+ 798 0
s 10215
= 10216 193
add0 765
law 10218
refl 8184
law 10220
subst 10217 8183 765 10219 10221
addS 765 0
law 10223
subst 10214 8184 1222 10222 10224
refl 8179
law 10226
subst 10213 8179 1222 10225 10227
subst 10207 8179 8148 10211 10228
subst 10206 1222 8148 10229 10069
subst 7909 10191 10077 10204 10230
subst 7909 10077 10075 10190 10231
subst 10076 7905 10075 10232 10069
* 7932 7929
* 597 798
+ 597 10235
* 10236 6939
= 10237 1
* 590 7929
* 7931 7929
+ 10239 10240
* 597 6939
* 10235 6939
+ 10242 10243
= 10244 1
+ 10072 10240
+ 10080 10243
= 10247 10092
= 10243 1
* 5 8053
* 590 10250
* 17 10114
* 597 10252
= 10253 1
* 590 8053
* 5 10255
* 597 10114
* 17 10257
= 10258 70
= 10257 1
* 8005 765
* 10079 1
* 112 8128
= 10262 10263
spec 7970 590 7971
spec 10264 765 10265
* 5484 765
* 597 112
* 10268 798
= 10269 10106
= 8128 10123
spec 66 590 2460
spec 10271 17 10272
refl 10267
law 10274
subst 10270 5484 8005 10273 10275
= 1 10269
* 10268 1
* 597 335
= 10278 10279
* 6252 1
* 765 59
= 10281 10282
all 10283
spec 86 590 2460
spec 10284 17 10285
spec 10280 765 10286
subst 10277 10267 10255 10287 10275
subst 10260 10267 10261 10276 10288
subst 10260 10261 10073 10266 10289
refl 10256
law 10291
subst 10259 10255 10073 10290 10292
* 5 590
* 10294 8053
* 7949 1
* 17 8128
= 10296 10297
spec 8012 590 8013
spec 10298 8053 10299
* 6198 8053
* 8040 10114
* 1 10114
= 10302 10303
spec 10271 5 10272
refl 10301
law 10306
subst 10304 6198 10294 10305 10307
= 1 10302
* 8040 1
* 597 70
= 10310 10311
spec 10284 5 10285
spec 10312 8053 10313
subst 10309 10301 10251 10314 10307
subst 10254 10301 10295 10308 10315
subst 10254 10295 10256 10300 10316
subst 10254 10256 10074 10293 10317
* 765 7929
* 590 10319
* 798 6939
* 597 10321
= 10322 8128
= 10321 1
* 5 8060
* 17 10121
= 10326 70
refl 10325
law 10328
subst 10327 8060 8053 10125 10329
* 10148 17
spec 10153 17 10154
* 6252 17
* 10157 112
= 10334 6576
refl 10333
law 10336
subst 10335 6252 10148 10161 10337
= 1 10334
spec 10168 17 10169
subst 10339 10333 10319 10340 10337
subst 10324 10333 10331 10338 10341
subst 10324 10331 10325 10332 10342
subst 10324 10325 10250 10330 10343
refl 10320
law 10345
subst 10323 10319 10250 10344 10346
* 10235 1
* 597 10105
= 10348 10349
spec 10284 765 10285
spec 10350 7929 10351
subst 10249 10320 10251 10347 10352
subst 10249 10251 10074 10318 10353
refl 10246
law 10355
subst 10248 10240 10074 10354 10356
+ 1 10243
= 10244 10358
= 10242 1
* 5 5484
* 17 10268
= 10362 70
refl 10361
law 10364
subst 10363 5484 8005 10273 10365
* 10294 17
spec 10298 17 10299
* 6198 17
* 8040 112
= 10370 6576
refl 10369
law 10372
subst 10371 6198 10294 10305 10373
= 1 10370
spec 10312 17 10313
subst 10375 10369 10239 10376 10373
subst 10360 10369 10367 10374 10377
subst 10360 10367 10361 10368 10378
subst 10360 10361 10072 10366 10379
refl 10241
law 10381
subst 10359 10239 10072 10380 10382
subst 10245 10246 10075 10357 10383
* 10236 1
+ 8128 10348
= 10385 10386
+ 765 5
* 10388 1
+ 8044 59
= 10389 10390
all 10391
spec 80 590 2460
spec 10392 7931 10393
spec 10387 7929 10394
subst 10238 10241 10075 10384 10395
* 7932 69
* 10236 430
= 10398 10385
refl 10397
law 10400
subst 10399 69 7929 8139 10401
= 7902 8143
= 7883 1
* 8148 590
* 10078 597
= 10406 1
* 51 590
+ 10408 8232
* 51 597
+ 10410 10102
= 10411 1
+ 590 8232
+ 597 10102
= 10414 2994
refl 10413
law 10416
subst 10415 8232 7931 10109 10417
+ 1 10102
= 10411 10419
spec 56 590 2460
refl 10409
law 10422
subst 10420 10408 590 10421 10423
subst 10412 10413 7932 10418 10424
spec 10187 590 10188
subst 10407 10409 7932 10425 10426
= 7883 10123
refl 7877
law 10429
subst 10428 1222 8148 10229 10430
subst 10404 10405 7932 10427 10431
* 7877 69
refl 10433
law 10434
subst 10403 7877 7932 10432 10435
subst 7903 10397 10234 10402 10436
subst 7903 10234 10075 10396 10437
subst 7903 10075 7905 10233 10438
subst 7903 7905 7906 10071 10439
subst 7901 69 193 2460 10440
mp 7882 7898 10441
mp 7879 2460 10442
intro 10443
gen 10444
mp 7797 7876 10445
intro 10446
dne 10447
mp 7794 2460 10448
intro 10449
gen 10450
mp 7791 7792 10451
intro 10452
dne 10453
mp 7789 2460 10454
intro 10455
gen 10456
mp 7785 7786 10457
intro 10458
dne 10459
mp 7787 2460 10460
intro 10461
gen 10462
mp 7785 7786 10463
intro 10464
dne 10465
mp 7759 2460 10466
intro 10467
gen 10468
mp 1310 7758 10469
intro 10470
dne 10471
mp 2090 2460 10472
intro 10473
= 646 2164
imp 3558 191
imp 1633 10476
imp 5516 191
= 25 590
imp 10479 89
all 10480
imp 10481 89
= 1177 798
imp 2388 1275
imp 10484 89
imp 10485 89
imp 10483 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10482 10500
imp 10501 89
imp 10478 10502
imp 10503 89
imp 10504 191
imp 5516 10505
all 10506
spec 1300 112 2460
spec 10507 17 10508
spec 10477 5 10509
mp 1305 10510 2460
mp 1402 10511 2460
subst 2207 5 0 10512 6694
* 636 0
* 1 380
= 10514 10515
imp 1799 191
imp 1836 1772
imp 10518 89
imp 10519 89
imp 1801 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 642 10534
imp 10535 89
imp 10517 10536
imp 10537 89
imp 10538 191
imp 1799 10539
= 7184 17
imp 10541 89
all 10542
imp 10543 89
imp 10544 191
= 25 848
imp 10546 89
all 10547
imp 10548 89
= 1177 1187
imp 7218 1275
imp 10551 89
imp 10552 89
imp 10550 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10549 10567
imp 10568 89
imp 10545 10569
imp 10570 89
imp 10571 191
imp 10544 10572
all 10573
spec 1300 380 2460
spec 10574 168 10575
spec 10540 1 10576
= 1795 6
imp 10578 89
all 10579
imp 10580 89
imp 5453 10581
spec 175 380 2460
spec 10582 17 10583
mp 1305 10584 2460
mp 1977 10577 10585
mp 2087 10586 2460
subst 6701 1 0 10587 6703
= 10514 1
* 0 168
= 1 7726
= 7726 1
* 0 4057
spec 49 4057 2460
= 7726 48
refl 10590
law 10596
subst 10595 168 4057 4104 10597
subst 10592 10593 0 10594 10598
subst 10591 10590 0 10599 10597
* 4059 0
mul0 4059
law 10602
* 1 0
= 10514 10604
* 380 0
refl 10606
law 10607
subst 10605 380 4059 6992 10608
subst 10589 10601 0 10603 10609
subst 10589 0 10590 10600 10610
subst 10516 0 1 10588 10611
subst 10475 0 5 10513 10612
mp 2090 2460 10613
intro 10614
mp 7749 10474 10615
intro 10616
dne 10617
intro 10618
intro 10619
gen 10620
gen 10621
gen 10622
gen 10623
mp 2096 7748 10624
intro 10625
+ 6915 1
= 10627 148
imp 10628 89
all 10629
imp 10630 89
= 2054 6915
imp 10632 89
all 10633
imp 10634 89
* 446 112
s 10636
+ 10637 1
= 10638 7123
imp 10639 89
all 10640
imp 10641 89
+ 7123 1
= 10643 5
imp 10644 89
all 10645
imp 10646 89
= 10638 5
imp 10648 89
all 10649
imp 10650 89
imp 10647 10651
imp 10642 10652
* 590 127
s 10654
+ 10655 1
= 10656 17
imp 10657 89
all 10658
imp 10659 89
= 10656 5
imp 10661 89
all 10662
imp 10663 89
imp 108 10664
imp 10660 10665
all 10666
s 148
spec 125 10668 2460
spec 10667 2088 10669
spec 10653 70 10670
+ 146 51
+ 10672 1
= 10673 6915
imp 10674 89
all 10675
imp 10676 89
= 2054 10672
imp 10678 89
all 10679
imp 10680 89
+ 10636 51
= 10638 10682
imp 10683 89
all 10684
imp 10685 89
+ 10682 1
= 10687 5
imp 10688 89
all 10689
imp 10690 89
imp 10691 10651
imp 10686 10692
+ 148 51
spec 10667 10694 10669
spec 10693 2088 10695
= 10668 10694
= 2053 1
imp 10698 10651
spec 110 10668 2460
spec 10699 10694 10700
+ 51 6945
= 1 10672
= 10672 1
+ 6945 51
= 7562 7588
spec 15 6945 2460
spec 10706 51 10707
+ 1 51
= 10672 10709
spec 7036 5 7037
refl 10694
law 10712
subst 10710 148 6945 10711 10713
subst 10704 10705 10702 10708 10714
subst 10703 10694 10702 10715 10713
s 6945
+ 7559 51
= 1 10718
= 10718 1
+ 6945 0
s 10721
+ 7559 0
s 10723
= 10724 193
add0 6945
law 10726
refl 10722
law 10728
subst 10725 10721 6945 10727 10729
addS 6945 0
law 10731
subst 10720 10722 10717 10730 10732
refl 10705
law 10734
subst 10719 10705 10717 10733 10735
= 2053 193
refl 10668
law 10738
subst 10737 148 6945 10711 10739
subst 10698 10717 10705 10736 10740
subst 10698 10705 10702 10708 10741
subst 10698 10702 10694 10716 10742
mp 10697 10701 10743
mp 10681 10696 10744
+ 146 17
+ 10746 1
= 10747 6915
imp 10748 89
all 10749
imp 10750 89
= 10673 10746
imp 10752 89
all 10753
imp 10754 89
+ 10636 112
= 10687 10756
imp 10757 89
all 10758
imp 10759 89
+ 10756 1
= 10761 5
imp 10762 89
all 10763
imp 10764 89
imp 10765 10691
imp 10760 10766
+ 10654 51
+ 10768 1
= 10769 17
imp 10770 89
all 10771
imp 10772 89
= 10769 5
imp 10774 89
all 10775
imp 10776 89
imp 108 10777
imp 10773 10778
all 10779
+ 148 5
spec 125 10694 2460
spec 10780 10781 10782
spec 10767 2088 10783
= 147 146
imp 10785 89
all 10786
imp 10787 89
+ 10636 1
= 10789 10636
imp 10790 89
all 10791
imp 10792 89
+ 10636 5
= 10687 10794
imp 10795 89
all 10796
imp 10797 89
imp 326 10798
imp 10793 10799
+ 10654 1
= 10801 10654
imp 10802 89
all 10803
imp 10804 89
+ 10654 17
+ 10806 1
+ 10654 5
= 10807 10808
imp 10809 89
all 10810
imp 10811 89
imp 108 10812
imp 10805 10813
all 10814
+ 8230 1
= 10816 112
imp 10817 89
all 10818
imp 10819 89
+ 8230 17
+ 10821 1
= 10822 135
imp 10823 89
all 10824
imp 10825 89
imp 108 10826
imp 10820 10827
all 10828
all 10829
spec 144 148 2460
spec 10830 148 10831
spec 10815 51 10832
spec 10800 5 10833
spec 92 148 2460
mp 10788 10834 10835
mp 322 10836 2460
mp 10755 10784 10837
= 10781 2088
= 10746 1
imp 10840 10765
spec 110 10781 2460
spec 10841 2088 10842
= 1 6915
= 6915 1
* 4059 5
* 5585 17
= 10847 1
+ 244 148
+ 7023 146
= 10850 1
+ 5 148
+ 17 146
= 10853 25
refl 10852
law 10855
subst 10854 148 6945 10711 10856
+ 1 146
= 10850 10858
spec 56 5 2460
refl 10849
law 10861
subst 10859 244 5 10860 10862
subst 10851 10852 7557 10857 10863
* 5585 1
+ 55 5209
= 10865 10866
spec 5801 112 5802
spec 10867 5 10868
subst 10848 10849 7557 10864 10869
= 6915 6101
refl 2088
law 10872
subst 10871 380 4059 6992 10873
subst 10845 10846 7557 10870 10874
subst 10844 2088 7557 10875 10873
+ 6945 5
spec 10706 5 10707
= 10746 42
refl 10781
law 10880
subst 10879 148 6945 10711 10881
subst 10840 10877 7557 10878 10882
subst 10840 7557 2088 10876 10883
mp 10839 10843 10884
mp 10751 10838 10885
mp 10677 10745 10886
mp 10635 10671 10887
= 10643 2240
imp 10889 89
all 10890
imp 10891 89
imp 121 10892
imp 1633 10893
* 848 17
+ 10895 1
= 10896 4894
imp 10897 89
all 10898
imp 10899 89
imp 108 10900
imp 2746 10901
all 10902
= 1023 112
imp 10904 89
all 10905
imp 10906 89
+ 7913 1
= 10908 148
imp 10909 89
all 10910
imp 10911 89
imp 108 10912
imp 10907 10913
all 10914
all 10915
spec 157 380 2460
spec 10916 17 10917
spec 10903 5 10918
spec 10894 1 10919
mp 1305 10920 2460
mp 108 10921 2460
mp 10631 10888 10922
intro 10923
intro 10924
intro 10925
gen 10926
gen 10927
gen 10928
gen 10929
mp 2065 10626 10930
intro 10931
imp 369 361
spec 206 5 2460
spec 10933 1 10934
mp 200 10935 2460
imp 1311 454
imp 132 191
imp 10938 89
imp 10937 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
spec 10942 1 2460
intro 2460
mp 2043 2460 10946
mp 117 2460 2460
intro 10948
dne 10949
intro 10950
mp 2044 10947 10951
intro 10952
mp 2047 10945 10953
intro 10954
mp 10944 2460 10955
intro 10956
gen 10957
mp 203 10936 10958
intro 10959
dne 10960
mp 2050 2460 10961
intro 10962
+ 1 0
= 10964 5
imp 204 10965
imp 108 1434
imp 10967 89
imp 10966 10968
imp 10969 89
spec 2048 0 2460
+ 5 0
= 10972 1
spec 214 1 2460
spec 213 5 10974
mp 204 10975 2460
mp 108 10976 2460
add0 1
law 10978
subst 10973 1 5 10977 10979
intro 10980
mp 10966 2460 10981
intro 6072
mp 10967 10982 10983
intro 10984
mp 10970 10971 10985
intro 10986
mp 2050 2460 10987
intro 10988
mp 200 10963 10989
intro 10990
dne 10991
gen 10992
gen 10993
mp 2052 10932 10994
intro 10995
s 380
+ 10997 1
= 10998 17
imp 10999 89
all 11000
imp 11001 89
imp 11002 191
= 25 380
imp 11004 89
all 11005
imp 11006 89
= 1177 848
= 1046 1923
imp 11009 89
all 11010
imp 11011 89
+ 1928 446
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 89
imp 1920 11021
imp 11022 89
imp 11023 89
imp 258 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 1275
imp 11033 89
imp 11034 89
imp 11008 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11007 11049
imp 11050 89
imp 11003 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
all 11056
imp 2041 11057
all 11058
imp 322 191
= 25 0
imp 11061 89
all 11062
imp 11063 89
= 1177 0
= 1046 245
imp 11066 89
all 11067
imp 11068 89
+ 250 446
= 17 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11077 89
imp 300 11078
imp 11079 89
imp 11080 89
imp 258 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 1275
imp 11090 89
imp 11091 89
imp 11065 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11064 11106
imp 11107 89
imp 11060 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
all 11113
ind 2041
imp 326 1434
imp 216 89
all 11117
imp 11118 89
= 1436 0
imp 11089 1504
imp 11121 89
imp 11122 89
imp 11120 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11119 11137
imp 11138 89
imp 11116 11139
imp 11140 89
spec 11111 0 2460
imp 326 11141
spec 1527 0 2460
spec 11143 1 11144
mp 326 11145 6644
mp 11141 11142 11146
intro 11147
mp 11113 2460 11148
intro 11149
imp 326 1545
imp 11089 1880
imp 11152 89
imp 11153 89
imp 11120 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11119 11168
imp 11169 89
imp 11151 11170
imp 11171 89
spec 11111 51 2460
spec 1626 0 2460
subst 11172 0 1 6704 11174
mp 11172 11173 11175
intro 11176
mp 11113 2460 11177
intro 11178
mp 192 11150 11179
intro 11180
dne 11181
gen 11182
mp 11114 11115 11183
spec 198 1 2460
mp 192 11185 2460
= 1973 112
imp 11187 89
all 11188
imp 11189 89
imp 11190 191
= 113 636
imp 11192 89
all 11193
imp 11194 89
= 1312 1022
imp 2007 1406
imp 11197 89
imp 11198 89
imp 11196 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11195 11213
imp 11214 89
imp 11191 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
= 637 17
imp 11221 89
all 11222
imp 11223 89
imp 11224 191
= 25 127
imp 11226 89
all 11227
imp 11228 89
= 1177 597
imp 1348 1275
imp 11231 89
imp 11232 89
imp 11230 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11229 11247
imp 11248 89
imp 11225 11249
imp 11250 89
imp 11251 89
all 11252
= 1046 17
imp 11254 89
all 11255
imp 11256 89
imp 11257 191
= 25 446
imp 11259 89
all 11260
imp 11261 89
= 1177 765
imp 1675 1275
imp 11264 89
imp 11265 89
imp 11263 11266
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
imp 11262 11280
imp 11281 89
imp 11258 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
spec 11287 1 2460
= 1795 127
imp 11289 89
all 11290
imp 11291 89
imp 11292 191
= 128 638
imp 11294 89
all 11295
imp 11296 89
= 1639 1222
imp 1836 3537
imp 11299 89
imp 11300 89
imp 11298 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11297 11315
imp 11316 89
imp 11293 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
= 1046 380
imp 11323 89
all 11324
imp 11325 89
imp 11326 191
= 1912 765
imp 1675 1951
imp 11329 89
imp 11330 89
imp 11328 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 2229 11345
imp 11346 89
imp 11327 11347
imp 11348 89
imp 11349 89
all 11350
imp 10504 89
all 11352
imp 11353 89
spec 11354 6 2460
= 7184 446
imp 11356 89
all 11357
imp 11358 89
imp 11359 191
= 2155 848
imp 11361 89
all 11362
imp 11363 89
= 2752 1187
imp 7218 3562
imp 11366 89
imp 11367 89
imp 11365 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11364 11382
imp 11383 89
imp 11360 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11292 216
imp 1699 1843
imp 11391 89
imp 11392 89
imp 1836 11393
imp 11394 89
imp 11395 89
imp 11298 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11297 11410
imp 11411 89
imp 11390 11412
imp 11413 89
spec 11387 8 2460
= 7184 5
imp 11416 89
all 11417
imp 11418 89
imp 11419 7125
= 8 848
imp 11421 89
all 11422
imp 11423 89
= 1436 1187
imp 1495 7133
imp 11426 89
imp 11427 89
imp 7218 11428
imp 11429 89
imp 11430 89
imp 11425 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11424 11445
imp 11446 89
imp 11420 11447
imp 11448 89
refl 112
law 11450
subst 5901 112 168 2460 11451
imp 4906 1306
= 1312 765
imp 1675 1381
imp 11455 89
imp 11456 89
imp 11454 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 6425 11471
imp 11472 89
imp 11453 11473
imp 11474 89
= 2352 127
imp 11476 89
all 11477
imp 11478 89
imp 11479 2097
= 128 590
imp 11481 89
all 11482
imp 11483 89
= 1639 798
imp 2388 2107
imp 11486 89
imp 11487 89
imp 11485 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11484 11502
imp 11503 89
imp 11480 11504
imp 11505 89
= 2352 636
imp 11507 89
all 11508
imp 11509 89
imp 11510 191
= 637 590
imp 11512 89
all 11513
imp 11514 89
= 1733 798
imp 2388 1772
imp 11517 89
imp 11518 89
imp 11516 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11515 11533
imp 11534 89
imp 11511 11535
imp 11536 89
= 7184 636
imp 11538 89
all 11539
imp 11540 89
imp 11541 11061
= 637 848
imp 11543 89
all 11544
imp 11545 89
= 1733 1187
+ 590 127
* 59 11548
= 11549 17
imp 11550 89
imp 1146 11551
imp 11552 89
imp 11553 89
imp 1769 11554
imp 11555 89
imp 11556 89
imp 7218 11557
imp 11558 89
imp 11559 89
imp 11547 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11546 11574
imp 11575 89
imp 11542 11576
imp 11577 89
imp 11537 11578
imp 11506 11579
= 1023 446
imp 11581 89
all 11582
imp 11583 89
imp 11584 1306
= 2155 597
imp 11586 89
all 11587
imp 11588 89
= 2752 1036
imp 2777 1378
imp 11591 89
imp 11592 89
imp 1075 11593
imp 11594 89
imp 11595 89
imp 11590 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11589 11610
imp 11611 89
imp 11585 11612
imp 11613 89
= 1023 638
imp 11615 89
all 11616
imp 11617 89
imp 11618 191
= 1046 597
imp 11620 89
all 11621
imp 11622 89
= 4939 1036
imp 1075 7221
imp 11625 89
imp 11626 89
imp 11624 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11623 11641
imp 11642 89
imp 11619 11643
imp 11644 89
= 7248 638
imp 11646 89
all 11647
imp 11648 89
imp 11649 216
= 1046 1022
imp 11651 89
all 11652
imp 11653 89
= 4939 1321
imp 4964 1843
imp 11656 89
imp 11657 89
imp 7282 11658
imp 11659 89
imp 11660 89
imp 11655 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11654 11675
imp 11676 89
imp 11650 11677
imp 11678 89
imp 11645 11679
imp 11614 11680
all 11681
spec 7537 17 7538
spec 11682 5 11683
spec 11580 1 11684
mp 11475 11685 2460
mp 11349 11686 2460
subst 11449 168 112 11452 11687
mp 11414 11415 11688
intro 11689
mp 11389 2460 11690
intro 11691
gen 11692
mp 11351 11355 11693
intro 11694
dne 11695
mp 11322 2460 11696
intro 11697
gen 11698
mp 11253 11288 11699
intro 11700
dne 11701
mp 11220 2460 11702
intro 11703
gen 11704
mp 196 11186 11705
intro 11706
dne 11707
mp 11056 2460 11708
intro 11709
+ 281 1
= 11711 5
imp 11712 89
all 11713
imp 11714 89
imp 11715 1545
= 8 168
imp 11717 89
all 11718
imp 11719 89
= 1436 638
= 169 1321
imp 11722 89
all 11723
imp 11724 89
imp 11725 297
all 11726
all 11727
* 7312 5
s 11729
= 1046 11730
imp 11731 89
all 11732
imp 11733 89
* 1 11730
+ 11735 446
= 17 11736
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
imp 11734 11741
imp 11742 89
imp 11743 89
imp 11728 11744
imp 11745 89
imp 11746 89
imp 258 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11755 1880
imp 11756 89
imp 11757 89
imp 11721 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11720 11772
imp 11773 89
imp 11716 11774
imp 11775 89
spec 11054 51 2460
= 10998 5
imp 11778 89
all 11779
imp 11780 89
imp 11781 1545
= 8 380
imp 11783 89
all 11784
imp 11785 89
= 1436 848
imp 11032 1880
imp 11788 89
imp 11789 89
imp 11787 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11786 11804
imp 11805 89
imp 11782 11806
imp 11807 89
spec 1626 6 2460
subst 11808 0 1 6704 11809
mp 11776 11777 11810
intro 11811
mp 11056 2460 11812
intro 11813
mp 192 11710 11814
intro 11815
dne 11816
gen 11817
intro 11818
gen 11819
mp 11059 11184 11820
mp 2042 10996 11821
intro 11822
= 112 17
imp 11824 89
= 17 112
imp 11826 89
imp 6205 6381
imp 710 11828
spec 210 17 2460
spec 11829 112 11830
mp 1311 11831 7758
subst 2188 17 112 2460 6743
mp 11824 2460 11833
intro 11834
mp 11827 11832 11835
+ 636 5
= 11837 446
imp 11838 7434
+ 638 17
= 11840 590
imp 11841 7483
all 11842
+ 848 17
= 11844 597
imp 2992 1306
imp 3024 1378
imp 11847 89
imp 11848 89
imp 2674 11849
imp 11850 89
imp 11851 89
imp 3000 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 2998 11866
imp 11867 89
imp 11846 11868
imp 11869 89
imp 5131 191
imp 5173 1272
imp 11872 89
imp 11873 89
imp 2674 11874
imp 11875 89
imp 11876 89
imp 5138 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 5136 11891
imp 11892 89
imp 11871 11893
imp 11894 89
= 7313 1022
imp 11896 89
all 11897
imp 11898 89
imp 11899 216
= 1023 1222
imp 11901 89
all 11902
imp 11903 89
= 5137 1648
imp 5173 1843
imp 11906 89
imp 11907 89
imp 7347 11908
imp 11909 89
imp 11910 89
imp 11905 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11904 11925
imp 11926 89
imp 11900 11927
imp 11928 89
imp 11895 11929
imp 11870 11930
imp 11845 11931
all 11932
all 11933
= 1628 765
= 2862 127
imp 11936 89
all 11937
imp 11938 89
imp 11939 1306
= 128 798
imp 11941 89
all 11942
imp 11943 89
= 1639 1084
imp 2910 1702
imp 11946 89
imp 11947 89
imp 11945 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11944 11962
imp 11963 89
imp 11940 11964
imp 11965 89
= 2862 636
imp 11967 89
all 11968
imp 11969 89
imp 11970 191
= 637 798
imp 11972 89
all 11973
imp 11974 89
= 1733 1084
imp 2910 1772
imp 11977 89
imp 11978 89
imp 11976 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11975 11993
imp 11994 89
imp 11971 11995
imp 11996 89
= 8444 636
imp 11998 89
all 11999
imp 12000 89
imp 12001 216
= 637 1187
imp 12003 89
all 12004
imp 12005 89
= 1733 1085
imp 8489 1846
imp 12008 89
imp 12009 89
imp 12007 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12006 12024
imp 12025 89
imp 12002 12026
imp 12027 89
imp 11997 12028
imp 11966 12029
imp 11935 12030
all 12031
all 12032
all 12033
spec 1874 127 2460
spec 12034 112 12035
spec 11934 1 12036
spec 11843 17 12037
spec 11839 5 12038
mp 1908 12039 2460
mp 2128 12040 2460
mp 2153 12041 2460
mp 7157 2460 12042
intro 12043
gen 12044
mp 1910 11836 12045
intro 12046
dne 12047
mp 2031 2460 12048
intro 12049
= 1 18
= 13 51
= 740 112
imp 12053 89
all 12054
imp 12055 89
imp 12056 1545
= 1312 590
imp 1372 1602
imp 12059 89
imp 12060 89
imp 1214 12061
imp 12062 89
imp 12063 89
imp 12058 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 5457 12078
imp 12079 89
imp 12057 12080
imp 12081 89
imp 12056 1306
imp 1214 1381
imp 12084 89
imp 12085 89
imp 12058 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 5457 12100
imp 12101 89
imp 12083 12102
imp 12103 89
= 637 127
imp 12105 89
all 12106
imp 12107 89
imp 12108 2097
= 1639 597
imp 1348 2107
imp 12111 89
imp 12112 89
imp 12110 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 5461 12127
imp 12128 89
imp 12109 12129
imp 12130 89
imp 12108 191
imp 1348 3537
imp 12133 89
imp 12134 89
imp 12110 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 5461 12149
imp 12150 89
imp 12132 12151
imp 12152 89
imp 12153 2247
imp 12131 12154
= 1046 446
imp 12156 89
all 12157
imp 12158 89
imp 12159 1306
= 2752 765
imp 1675 11593
imp 12162 89
imp 12163 89
imp 12161 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 5471 12178
imp 12179 89
imp 12160 12180
imp 12181 89
imp 12159 191
imp 1675 3562
imp 12184 89
imp 12185 89
imp 12161 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 5471 12200
imp 12201 89
imp 12183 12202
imp 12203 89
imp 12204 104
imp 12182 12205
all 12206
= 2352 112
imp 12208 89
all 12209
imp 12210 89
imp 12211 1306
= 113 590
imp 12213 89
all 12214
imp 12215 89
= 1312 798
imp 2388 1381
imp 12218 89
imp 12219 89
imp 12217 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12216 12234
imp 12235 89
imp 12212 12236
imp 12237 89
imp 12211 191
imp 2388 1406
imp 12240 89
imp 12241 89
imp 12217 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12216 12256
imp 12257 89
imp 12239 12258
imp 12259 89
imp 12260 104
imp 12238 12261
all 12262
all 12263
spec 1432 17 2460
spec 12264 17 12265
spec 12207 5 12266
spec 12155 51 12267
imp 2263 2097
= 1639 127
imp 1572 2107
imp 12271 89
imp 12272 89
imp 12270 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 710 12287
imp 12288 89
imp 12269 12289
imp 12290 89
subst 12291 112 17 2460 2460
mp 12104 12268 12292
spec 1901 17 2460
mp 12082 12293 12294
subst 2207 5 51 12295 6694
= 313 51
imp 1793 191
imp 1727 12298
spec 10507 168 10508
spec 12299 1 12300
subst 5901 112 17 2460 11451
spec 92 168 2460
subst 6812 17 112 12302 12303
mp 1906 12301 12304
mp 1972 12305 2460
subst 6701 1 0 12306 6703
subst 12297 0 1 12307 5814
subst 12052 51 5 12296 12308
refl 8
law 12310
subst 12051 8 51 12309 12311
imp 6812 1545
= 1733 127
imp 1769 1602
imp 12315 89
imp 12316 89
imp 1572 12317
imp 12318 89
imp 12319 89
imp 12314 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 6381 12334
imp 12335 89
imp 12313 12336
imp 12337 89
= 380 193
refl 168
law 12340
subst 12339 17 112 12302 12341
spec 1901 168 2460
subst 12338 168 380 12342 12343
subst 10538 51 8 12312 12344
mp 2031 2460 12345
intro 12346
mp 11825 12050 12347
intro 12348
dne 12349
mp 2031 2460 12350
intro 12351
= 13 0
= 2 0
= 113 380
imp 12355 89
all 12356
imp 12357 89
imp 710 5453
imp 1633 12359
imp 108 3679
imp 5516 12361
all 12362
spec 125 380 2460
spec 12363 17 12364
spec 12360 168 12365
mp 1305 12366 2460
spec 102 17 2460
mp 12358 12367 12368
mp 1906 12301 12369
mp 1972 12370 2460
subst 6701 1 0 12371 6703
add0 0
law 12373
subst 12354 0 1 12372 12374
subst 12353 0 5 10513 12375
subst 12051 8 0 12376 12311
= 1795 5
imp 12378 89
all 12379
imp 12380 89
imp 12381 1434
= 8 638
imp 12383 89
all 12384
imp 12385 89
= 1436 1222
imp 1836 1504
imp 12388 89
imp 12389 89
imp 12387 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12386 12404
imp 12405 89
imp 12382 12406
imp 12407 89
imp 12381 12408
spec 1527 380 2460
spec 12409 168 12410
mp 1977 12411 10585
subst 10538 0 8 12377 12412
mp 2031 2460 12413
intro 12414
mp 7749 12352 12415
intro 12416
dne 12417
intro 12418
intro 12419
gen 12420
gen 12421
gen 12422
gen 12423
mp 2037 11823 12424
intro 12425
spec 892 1 2460
= 169 17
imp 12428 89
all 12429
imp 12430 89
imp 12431 1545
= 25 17
imp 12433 89
all 12434
imp 12435 89
= 1177 446
imp 1249 1602
imp 12438 89
imp 12439 89
imp 1461 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12436 12457
imp 12458 89
imp 12432 12459
imp 12460 89
* 52 51
= 12462 1
= 10972 5
= 4089 17
= 1597 5
imp 12466 12082
imp 917 12467
imp 1016 12468
imp 1016 12469
imp 12465 12470
= 3710 112
= 1046 1121
imp 12473 89
all 12474
imp 12475 89
+ 1126 446
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 1119 12485
imp 12486 89
imp 12487 89
imp 258 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
= 637 1121
imp 12497 89
all 12498
imp 12499 89
+ 1126 127
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
imp 1119 12509
imp 12510 89
imp 12511 89
imp 258 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12108 1545
imp 1699 1602
imp 12522 89
imp 12523 89
imp 1348 12524
imp 12525 89
imp 12526 89
imp 12110 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 5461 12541
imp 12542 89
imp 12521 12543
imp 12544 89
imp 1598 12545
imp 917 12546
imp 12520 12547
imp 12496 12548
imp 12472 12549
all 12550
= 3448 127
imp 12159 1545
imp 2777 1602
imp 12554 89
imp 12555 89
imp 1675 12556
imp 12557 89
imp 12558 89
imp 12161 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 5471 12573
imp 12574 89
imp 12553 12575
imp 12576 89
imp 1598 12577
imp 917 12578
imp 1495 12579
imp 1572 12580
imp 12552 12581
all 12582
all 12583
= 2352 590
imp 12585 89
all 12586
imp 12587 89
imp 12588 1545
= 1030 590
imp 12590 89
all 12591
imp 12592 89
= 1035 798
imp 1112 1602
imp 12595 89
imp 12596 89
imp 2388 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12593 12614
imp 12615 89
imp 12589 12616
imp 12617 89
imp 1598 12618
imp 1146 12619
imp 1249 12620
imp 1461 12621
imp 12437 12622
all 12623
all 12624
all 12625
= 1023 597
imp 12627 89
all 12628
imp 12629 89
imp 12630 1028
= 2994 597
imp 12632 89
all 12633
imp 12634 89
= 2999 1036
imp 1075 5106
imp 12637 89
imp 12638 89
imp 12636 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12635 12653
imp 12654 89
imp 12631 12655
imp 12656 89
imp 1251 12657
imp 1146 12658
imp 1372 12659
imp 1214 12660
imp 12058 12661
all 12662
all 12663
all 12664
all 12665
= 2626 590
imp 12667 89
all 12668
imp 12669 89
imp 12670 1028
= 1030 765
imp 12672 89
all 12673
imp 12674 89
= 1035 1179
imp 2674 1155
imp 12677 89
imp 12678 89
imp 12676 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12675 12693
imp 12694 89
imp 12671 12695
imp 12696 89
imp 1251 12697
imp 1146 12698
imp 1249 12699
imp 1348 12700
imp 11230 12701
all 12702
all 12703
all 12704
all 12705
all 12706
spec 1539 5 2460
spec 12707 5 12708
spec 12666 51 12709
spec 12626 0 12710
spec 12584 1 12711
spec 12551 1 12712
spec 12471 51 12713
add0 5
law 12715
mp 12464 12714 12716
mp 847 12717 2460
mp 847 12718 2460
mp 312 12719 2460
* 7585 51
= 12721 1
spec 53 1 2460
= 12721 52
refl 12462
law 12725
subst 12724 52 1 12723 12726
subst 12722 52 1 12723 12727
mp 12463 12720 12728
mp 12461 2460 12729
intro 12730
gen 12731
mp 891 12427 12732
intro 12733
dne 12734
gen 12735
mp 1902 12426 12736
intro 12737
imp 7188 7125
imp 4964 7133
imp 12740 89
imp 12741 89
imp 7218 12742
imp 12743 89
imp 12744 89
imp 7194 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 7193 12759
imp 12760 89
imp 12739 12761
imp 12762 89
= 6912 0
imp 7252 12764
+ 597 590
* 59 12766
= 12767 17
imp 12768 89
imp 1146 12769
imp 12770 89
imp 12771 89
imp 5065 12772
imp 12773 89
imp 12774 89
imp 7282 12775
imp 12776 89
imp 12777 89
imp 7258 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 7257 12792
imp 12793 89
imp 12765 12794
imp 12795 89
imp 11899 11120
+ 765 597
* 59 12798
= 12799 17
imp 12800 89
imp 1146 12801
imp 12802 89
imp 12803 89
imp 5173 12804
imp 12805 89
imp 12806 89
imp 7347 12807
imp 12808 89
imp 12809 89
imp 11905 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 11904 12824
imp 12825 89
imp 12797 12826
imp 12827 89
* 638 1
* 1120 12829
* 12830 1436
= 12831 7913
s 7910
+ 12833 1
= 12834 11730
imp 12835 89
all 12836
imp 12837 89
+ 11735 7910
= 17 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12838 12844
imp 12845 89
imp 12846 89
imp 11728 12847
imp 12848 89
imp 12849 89
imp 258 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
s 7911
+ 12859 1
= 12860 1923
imp 12861 89
all 12862
imp 12863 89
+ 1928 7911
= 17 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12864 12870
imp 12871 89
imp 12872 89
imp 1920 12873
imp 12874 89
imp 12875 89
imp 258 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
+ 848 638
= 12885 1022
+ 1022 848
= 12887 1222
= 740 1923
imp 12889 89
all 12890
imp 12891 89
+ 1928 112
= 17 12893
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 12892 12898
imp 12899 89
imp 12900 89
imp 1920 12901
imp 12902 89
imp 12903 89
imp 258 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
* 7913 1
* 12913 1837
= 12914 7910
= 1837 0
imp 8448 12916
+ 798 765
* 59 12918
= 12919 17
imp 12920 89
imp 1146 12921
imp 12922 89
imp 12923 89
imp 5319 12924
imp 12925 89
imp 12926 89
imp 8489 12927
imp 12928 89
imp 12929 89
imp 8454 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 8453 12944
imp 12945 89
imp 12917 12946
imp 12947 89
imp 12915 12948
imp 12912 12949
imp 8414 12950
imp 8441 12951
imp 12888 12952
+ 1222 1022
= 12954 1187
= 740 1744
imp 12956 89
all 12957
imp 12958 89
+ 1749 112
= 17 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12959 12965
imp 12966 89
imp 12967 89
imp 1741 12968
imp 12969 89
imp 12970 89
imp 258 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
= 7128 7911
= 7127 0
imp 8524 12981
+ 1036 798
* 59 12983
= 12984 17
imp 12985 89
imp 1146 12986
imp 12987 89
imp 12988 89
imp 8591 12989
imp 12990 89
imp 12991 89
imp 8567 12992
imp 12993 89
imp 12994 89
imp 8531 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 8529 13009
imp 13010 89
imp 12982 13011
imp 13012 89
imp 12980 13013
imp 12979 13014
imp 4964 13015
imp 8650 13016
imp 12955 13017
all 13018
+ 1187 1222
= 13020 1321
= 740 1811
imp 13022 89
all 13023
imp 13024 89
+ 1816 112
= 17 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
imp 13033 89
imp 1808 13034
imp 13035 89
imp 13036 89
imp 258 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
= 12766 0
imp 8663 13046
+ 1179 1036
* 59 13048
= 13049 17
imp 13050 89
imp 1146 13051
imp 13052 89
imp 13053 89
imp 8731 13054
imp 13055 89
imp 13056 89
imp 8707 13057
imp 13058 89
imp 13059 89
imp 8671 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 8669 13074
imp 13075 89
imp 13047 13076
imp 13077 89
imp 12768 13078
imp 13045 13079
imp 5065 13080
imp 7282 13081
imp 13021 13082
all 13083
all 13084
= 12798 0
imp 8826 13086
+ 1084 1179
* 59 13088
= 13089 17
imp 13090 89
imp 1146 13091
imp 13092 89
imp 13093 89
imp 8895 13094
imp 13095 89
imp 13096 89
imp 8871 13097
imp 13098 89
imp 13099 89
imp 8834 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 8832 13114
imp 13115 89
imp 13087 13116
imp 13117 89
imp 12800 13118
imp 1146 13119
imp 5173 13120
imp 7347 13121
imp 11905 13122
all 13123
all 13124
all 13125
imp 8939 1028
imp 9009 1152
imp 13128 89
imp 13129 89
imp 8985 13130
imp 13131 89
imp 13132 89
imp 8948 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 8946 13147
imp 13148 89
imp 13127 13149
imp 13150 89
imp 1251 13151
imp 1146 13152
imp 5319 13153
imp 8489 13154
imp 8454 13155
all 13156
all 13157
all 13158
all 13159
= 1177 1048
= 9048 590
imp 13162 89
all 13163
imp 13164 89
imp 13165 1028
= 1030 2647
imp 13167 89
all 13168
imp 13169 89
= 1035 3233
imp 9097 1155
imp 13172 89
imp 13173 89
imp 13171 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13170 13188
imp 13189 89
imp 13166 13190
imp 13191 89
imp 1251 13192
imp 1146 13193
imp 1249 13194
imp 8567 13195
imp 13161 13196
all 13197
all 13198
all 13199
all 13200
all 13201
spec 1539 1022 2460
spec 13202 848 13203
spec 13160 1436 13204
spec 13126 638 13205
spec 13085 7913 13206
spec 13019 1120 13207
spec 12953 12829 13208
= 12887 1
+ 848 446
s 13211
+ 1022 590
s 13213
= 13214 193
refl 13212
law 13216
subst 13215 13211 597 2460 13217
+ 446 590
+ 51 13219
+ 51 13220
= 1 13214
= 13214 1
+ 13220 51
+ 590 597
+ 51 13225
+ 13226 51
= 13227 1
+ 13219 51
+ 51 13229
+ 13225 51
+ 51 13231
= 13232 313
= 13231 1
+ 51 590
+ 446 13235
spec 4070 590 4076
+ 446 4010
+ 590 8174
= 13239 1030
+ 1 597
= 2994 13241
spec 15 590 2460
spec 13242 51 13243
refl 13238
law 13245
subst 13240 4010 13235 13244 13246
+ 13225 1
+ 590 2994
= 13248 13249
+ 8126 1
= 13251 4071
all 13252
spec 23 446 2460
spec 13253 590 13254
spec 13250 51 13255
subst 13234 13238 13236 13247 13256
subst 13234 13236 13220 13237 13257
refl 13230
law 13259
subst 13233 13229 13220 13258 13260
+ 13226 1
+ 51 13248
= 13262 13263
spec 5594 13219 5595
spec 13264 51 13265
subst 13228 13230 13221 13261 13266
s 13220
= 1 13227
+ 13220 0
s 13270
+ 13226 0
s 13272
= 13273 193
add0 13220
law 13275
refl 13271
law 13277
subst 13274 13270 13220 13276 13278
addS 13220 0
law 13280
subst 13228 13271 13268 13279 13281
refl 13224
law 13283
subst 13269 13224 13268 13282 13284
= 13213 1
+ 13235 446
+ 8146 590
= 13288 1
+ 51 7127
+ 51 12766
= 13291 313
spec 13242 446 13243
refl 13290
law 13294
subst 13292 7127 13219 13293 13295
+ 8146 1
+ 51 2994
= 13297 13298
spec 5594 590 5595
spec 13299 446 13300
subst 13289 13290 13220 13296 13301
= 13213 4013
= 1022 1
= 1 8174
= 8174 1
+ 590 0
s 13307
= 8182 193
add0 590
law 13310
refl 13308
law 13312
subst 13309 13307 590 13311 13313
addS 590 0
law 13315
subst 13306 13308 848 13314 13316
refl 4010
law 13318
subst 13305 4010 848 13317 13319
subst 13304 4010 13235 13244 13320
refl 13211
law 13322
subst 13303 848 13235 13321 13323
subst 13286 13287 13220 13302 13324
subst 13215 13211 13220 13325 13217
subst 13223 13268 13224 13285 13326
subst 13223 13224 13221 13267 13327
subst 13222 13212 13221 13328 13217
+ 13235 3996
+ 8146 13235
= 13331 1
+ 590 3996
+ 51 13333
+ 597 13235
+ 51 13335
= 13336 313
= 13335 1
+ 597 313
= 13339 13298
+ 765 8
+ 5 5199
= 13341 13342
all 13343
spec 34 590 2460
spec 13344 51 13345
spec 13340 446 13346
subst 13338 13290 13220 13296 13347
refl 13334
law 13349
subst 13337 13333 13220 13348 13350
spec 13299 3996 13300
subst 13332 13334 13221 13351 13352
+ 13235 638
+ 8146 848
= 13355 13297
= 848 1
= 1 4010
= 4010 1
= 13308 193
add0 446
law 13361
refl 5606
law 13363
subst 13360 5605 446 13362 13364
addS 446 0
law 13366
subst 13359 5606 638 13365 13367
refl 4008
law 13369
subst 13358 4008 638 13368 13370
subst 13357 4008 3996 4016 13371
refl 13354
law 13373
subst 13356 638 3996 13372 13374
+ 1 848
= 12887 13376
refl 12885
law 13378
subst 13377 848 13235 13321 13379
subst 13210 13354 13330 13375 13380
subst 13210 13330 13221 13353 13381
subst 13210 13221 13212 13329 13382
subst 13210 13212 1022 13218 13383
mp 12886 13209 13384
mp 8414 13385 9452
* 1321 112
s 13387
+ 13388 1
= 13389 1744
imp 13390 89
all 13391
imp 13392 89
+ 1749 13387
= 17 13394
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 13393 13399
imp 13400 89
imp 13401 89
imp 1741 13402
imp 13403 89
imp 13404 89
imp 258 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 7834 13413
spec 888 590 2460
spec 13414 5 13415
mp 1372 13416 2460
mp 12884 13386 13417
* 1187 112
s 13419
+ 13420 1
= 13421 1923
imp 13422 89
all 13423
imp 13424 89
+ 1928 13419
= 17 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13425 13431
imp 13432 89
imp 13433 89
imp 1920 13434
imp 13435 89
imp 13436 89
imp 258 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 8814 13445
spec 888 446 2460
spec 13446 1 13447
mp 7783 13448 2460
mp 12858 13418 13449
* 7913 1120
* 13451 1837
= 13452 1
* 5 12829
* 13454 127
* 848 13455
* 1120 1
* 13457 112
* 638 13458
+ 13456 13459
* 17 1120
* 13461 446
* 1022 13462
* 7914 127
* 848 13464
+ 13463 13465
= 13466 1
* 638 17
+ 10895 13468
* 1022 112
* 848 112
+ 13470 13471
= 13472 6916
= 1 765
= 1 13213
subst 13475 13211 597 2460 13323
refl 597
law 13477
subst 13474 597 13211 13476 13478
= 13472 1
+ 7919 8005
+ 17 13481
+ 17 13482
* 13212 17
* 13214 112
= 1 13485
= 13485 1
* 13221 17
+ 51 13226
* 13489 112
= 13490 1
* 13220 17
+ 7023 13492
* 13226 112
+ 5777 13494
= 13495 1
+ 17 13492
+ 112 13494
= 13498 113
= 13494 1
* 13219 17
+ 7023 13501
* 13225 112
+ 5777 13503
= 13504 1
+ 17 13501
+ 112 13503
= 13507 113
= 13503 1
+ 4907 5484
+ 7975 10268
= 13511 1
+ 7919 5484
+ 7943 10268
+ 7943 1
= 13514 13515
refl 13513
law 13517
subst 13516 5484 8005 10273 13518
+ 1 10268
= 13511 13520
refl 13510
law 13522
subst 13521 4907 7919 7982 13523
subst 13512 13513 13481 13519 13524
* 13225 1
+ 7964 8128
= 13526 13527
spec 8131 590 8132
spec 13528 17 13529
subst 13509 13510 13481 13525 13530
refl 13506
law 13532
subst 13508 13501 13481 13531 13533
+ 1 13503
= 13504 13535
refl 13502
law 13537
subst 13536 7023 17 7054 13538
subst 13505 13506 13482 13534 13539
* 13226 1
+ 55 13526
= 13541 13542
spec 5801 13219 5802
spec 13543 17 13544
subst 13500 13502 13482 13540 13545
refl 13497
law 13547
subst 13499 13492 13482 13546 13548
+ 1 13494
= 13495 13550
refl 13493
law 13552
subst 13551 7023 17 7054 13553
subst 13496 13497 13483 13549 13554
* 13489 1
+ 55 13541
= 13556 13557
spec 5801 13220 5802
spec 13558 17 13559
subst 13491 13493 13483 13555 13560
= 13485 6576
refl 13484
law 13563
subst 13562 13212 13221 13328 13564
subst 13487 13488 13483 13561 13565
subst 13486 13484 13483 13566 13564
+ 17 8005
+ 17 7919
+ 13568 13569
+ 112 10079
+ 112 7943
+ 13571 13572
= 13573 1
+ 8005 13569
+ 17 13575
+ 10079 13572
+ 112 13577
= 13578 113
= 13577 1
+ 8005 7919
+ 17 13581
+ 10079 7943
+ 112 13583
= 13584 113
+ 10079 1
+ 1 10079
= 13586 13587
spec 15 8005 2460
spec 13588 7919 13589
refl 13582
law 13591
subst 13585 13581 13481 13590 13592
+ 10079 113
+ 112 13586
= 13594 13595
* 127 765
+ 13597 8
+ 13597 1
+ 5 13599
= 13598 13600
all 13601
spec 34 8005 2460
spec 13602 17 13603
spec 13596 7919 13604
subst 13580 13582 13482 13593 13605
refl 13576
law 13607
subst 13579 13575 13482 13606 13608
+ 13571 1
= 13610 13595
spec 4025 8005 4026
spec 13611 13569 13612
subst 13574 13576 13483 13609 13613
+ 13568 13468
+ 13571 13471
= 13616 13610
= 13471 1
* 3996 17
* 13235 112
= 13620 1
+ 7023 4907
+ 5777 7975
= 13623 1
+ 17 4907
+ 112 7975
= 13626 113
refl 13625
law 13628
subst 13627 4907 7919 7982 13629
+ 1 7975
= 13623 13631
refl 13622
law 13633
subst 13632 7023 17 7054 13634
subst 13624 13625 13569 13630 13635
* 13235 1
+ 55 7964
= 13637 13638
spec 5801 446 5802
spec 13639 17 13640
subst 13621 13622 13569 13636 13641
= 13471 6576
refl 13468
law 13644
subst 13643 638 3996 13372 13645
subst 13618 13619 13569 13642 13646
refl 13615
law 13648
subst 13617 13468 13569 13647 13649
+ 1 13471
= 13472 13651
= 13470 1
* 13235 17
* 8146 112
= 13655 1
+ 7023 5484
+ 5777 10268
= 13658 1
+ 17 5484
+ 112 10268
= 13661 113
refl 13660
law 13663
subst 13662 5484 8005 10273 13664
= 13658 13520
refl 13657
law 13667
subst 13666 7023 17 7054 13668
subst 13659 13660 13568 13665 13669
* 8146 1
+ 55 8128
= 13671 13672
spec 5801 590 5802
spec 13673 17 13674
subst 13656 13657 13568 13670 13675
= 13470 6576
refl 10895
law 13678
subst 13677 848 13235 13321 13679
subst 13653 13654 13568 13676 13680
refl 13469
law 13682
subst 13652 10895 13568 13681 13683
subst 13480 13615 13570 13650 13684
subst 13480 13570 13483 13614 13685
subst 13480 13483 13484 13567 13686
subst 13473 13211 597 13479 13687
* 1022 1
+ 13689 13465
= 13690 13472
= 1 13462
+ 590 638
= 13693 597
imp 5218 4187
imp 5249 8495
imp 13696 89
imp 13697 89
imp 2910 13698
imp 13699 89
imp 13700 89
imp 5225 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 5223 13715
imp 13716 89
imp 13695 13717
imp 13718 89
+ 597 848
= 13720 765
* 70 446
= 13722 112
imp 12912 13723
imp 1348 13724
imp 9341 13725
imp 13721 13726
imp 13719 13727
imp 9488 4307
imp 9519 8597
imp 13730 89
imp 13731 89
imp 3103 13732
imp 13733 89
imp 13734 89
imp 9495 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 9493 13749
imp 13750 89
imp 13729 13751
imp 13752 89
+ 765 1022
= 13754 798
= 2099 127
imp 12979 13756
imp 2777 13757
imp 9568 13758
imp 13755 13759
imp 13753 13760
all 13761
imp 9579 8664
imp 9610 8737
imp 13764 89
imp 13765 89
imp 3260 13766
imp 13767 89
imp 13768 89
imp 9586 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 9584 13783
imp 13784 89
imp 13763 13785
imp 13786 89
+ 798 1222
= 13788 1036
imp 13045 4991
imp 1112 13790
imp 1075 13791
imp 13789 13792
imp 13787 13793
all 13794
all 13795
imp 9670 8827
imp 9736 8901
imp 13798 89
imp 13799 89
imp 9712 13800
imp 13801 89
imp 13802 89
imp 9678 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 9676 13817
imp 13818 89
imp 13797 13819
imp 13820 89
imp 1146 1148
imp 3024 13822
imp 2674 13823
imp 3000 13824
imp 13821 13825
all 13826
all 13827
all 13828
imp 9772 1028
imp 9839 1152
imp 13831 89
imp 13832 89
imp 9815 13833
imp 13834 89
imp 13835 89
imp 9781 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 9779 13850
imp 13851 89
imp 13830 13852
imp 13853 89
imp 5249 1252
imp 2910 13855
imp 5225 13856
imp 13854 13857
all 13858
all 13859
all 13860
all 13861
= 9878 590
imp 13863 89
all 13864
imp 13865 89
imp 13866 1028
= 1030 1076
imp 13868 89
all 13869
imp 13870 89
= 1035 2875
imp 9924 1155
imp 13873 89
imp 13874 89
imp 13872 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13871 13889
imp 13890 89
imp 13867 13891
imp 13892 89
= 1177 1047
imp 3103 1253
imp 13894 13895
imp 13893 13896
all 13897
all 13898
all 13899
all 13900
all 13901
spec 1262 597 2460
spec 13902 590 13903
spec 13862 127 13904
spec 13829 638 13905
spec 13796 17 13906
spec 13762 5 13907
spec 13728 12829 13908
mp 5127 13909 2460
= 13720 1
subst 13475 13211 13220 13325 13323
= 13720 2994
refl 13693
law 13914
subst 13913 638 3996 13372 13915
subst 13911 13333 13220 13348 13916
subst 13911 13220 13211 13912 13917
subst 13911 13211 597 2460 13918
mp 13694 13910 13919
mp 1348 13920 2460
mp 1372 13921 2460
mp 12858 13922 13449
refl 13455
law 13924
subst 13692 13455 17 13923 13925
* 848 1
+ 13470 13927
= 13928 13472
= 1 13464
= 13211 597
imp 5131 2802
imp 5173 4995
imp 13933 89
imp 13934 89
imp 2674 13935
imp 13936 89
imp 13937 89
imp 5138 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 5136 13952
imp 13953 89
imp 13932 13954
imp 13955 89
imp 5277 1028
imp 5319 1152
imp 13958 89
imp 13959 89
imp 2910 13960
imp 13961 89
imp 13962 89
imp 5284 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 5282 13977
imp 13978 89
imp 13957 13979
imp 13980 89
= 13213 765
* 12913 127
= 13983 112
imp 8814 13984
imp 8414 13985
imp 9341 13986
imp 13982 13987
imp 13981 13988
= 3055 1187
imp 13990 89
all 13991
imp 13992 89
imp 13993 4187
= 2862 1036
imp 13995 89
all 13996
imp 13997 89
= 8530 1047
imp 8591 8495
imp 14000 89
imp 14001 89
imp 3103 14002
imp 14003 89
imp 14004 89
imp 13999 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 13998 14019
imp 14020 89
imp 13994 14021
imp 14022 89
+ 1222 597
= 14024 798
= 1373 127
imp 7834 14026
imp 4964 14027
imp 9568 14028
imp 14025 14029
imp 14023 14030
all 14031
= 3214 1321
imp 14033 89
all 14034
imp 14035 89
imp 14036 4307
= 3055 1179
imp 14038 89
all 14039
imp 14040 89
= 8670 1076
imp 8731 8597
imp 14043 89
imp 14044 89
imp 3260 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14041 14062
imp 14063 89
imp 14037 14064
imp 14065 89
+ 1187 765
= 14067 1036
imp 9421 2100
imp 5065 14069
imp 1075 14070
imp 14068 14071
imp 14066 14072
all 14073
all 14074
= 8942 1648
imp 14076 89
all 14077
imp 14078 89
imp 14079 8664
= 3214 1084
imp 14081 89
all 14082
imp 14083 89
= 8833 1038
imp 8895 8737
imp 14086 89
imp 14087 89
imp 9712 14088
imp 14089 89
imp 14090 89
imp 14085 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14084 14105
imp 14106 89
imp 14080 14107
imp 14108 89
imp 1146 4991
imp 5173 14110
imp 2674 14111
imp 5138 14112
imp 14109 14113
all 14114
all 14115
all 14116
= 9054 1085
imp 14118 89
all 14119
imp 14120 89
imp 14121 1028
= 8942 1047
imp 14123 89
all 14124
imp 14125 89
= 8947 2639
imp 9815 13130
imp 14128 89
imp 14129 89
imp 14127 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14126 14144
imp 14145 89
imp 14122 14146
imp 14147 89
imp 5319 1252
imp 2910 14149
imp 5284 14150
imp 14148 14151
all 14152
all 14153
all 14154
all 14155
spec 13902 848 13903
spec 14156 112 14157
spec 14117 446 14158
spec 14075 17 14159
spec 14032 1120 14160
spec 13989 1 14161
mp 13956 14162 2460
mp 13931 14163 2460
mp 1348 14164 2460
mp 12884 14165 13417
mp 7783 14166 2460
refl 13458
law 14168
subst 13930 13458 17 14167 14169
subst 13929 17 13458 14170 13683
subst 13691 17 13455 13926 14171
subst 13467 13469 7913 13688 14172
* 1 6945
* 112 446
* 5 14175
* 1 14176
* 446 590
* 112 14178
* 5 14179
* 1 14180
* 5 7943
* 1 14182
* 5 127
* 1 14184
* 127 446
* 5 14186
* 1 14187
* 127 14178
* 5 14189
* 1 14190
* 127 590
* 5 14192
* 1 14193
+ 14191 14194
+ 14188 14195
+ 14185 14196
+ 14183 14197
+ 14181 14198
+ 14177 14199
+ 14174 14200
= 1 13466
+ 14181 14183
+ 14177 14203
+ 14174 14204
+ 14197 14205
* 17 14178
* 5 14207
* 590 597
* 446 14209
* 17 14210
* 5 14211
+ 14212 7923
+ 14208 14213
+ 7920 14214
* 5 7559
* 17 14192
* 5 14217
* 127 14209
* 17 14219
* 5 14220
* 127 597
* 17 14222
* 5 14223
+ 14221 14224
+ 14218 14225
+ 14216 14226
+ 14215 14227
= 14228 1
+ 14183 14196
+ 14181 14230
+ 14177 14231
+ 14174 14232
+ 14185 14233
+ 14224 14214
+ 14221 14235
+ 14218 14236
+ 14216 14237
+ 7920 14238
= 14239 1
+ 14185 14232
+ 14174 14241
+ 7920 14237
+ 14216 14243
+ 14216 1
= 14244 14245
= 14243 1
+ 14185 14231
+ 14177 14248
+ 7920 14236
+ 14218 14250
+ 14218 1
= 14251 14252
= 14250 1
+ 14185 14230
+ 14181 14255
+ 7920 14235
+ 14221 14257
+ 14221 1
= 14258 14259
+ 14224 1
+ 7920 14261
+ 7920 1
+ 14224 14263
= 14262 14264
+ 7944 8
+ 5 7946
= 14266 14267
all 14268
spec 34 14185 2460
spec 14269 14183 14270
spec 14265 14196 14271
refl 14256
law 14273
subst 14260 14255 14198 14272 14274
+ 7920 14259
+ 14221 14263
= 14276 14277
spec 14269 14181 14270
spec 14278 14230 14279
subst 14254 14256 14199 14275 14280
refl 14249
law 14282
subst 14253 14248 14199 14281 14283
+ 7920 14252
+ 14218 14263
= 14285 14286
spec 14269 14177 14270
spec 14287 14231 14288
subst 14247 14249 14200 14284 14289
refl 14242
law 14291
subst 14246 14241 14200 14290 14292
+ 7920 14245
+ 14216 14263
= 14294 14295
spec 14269 14174 14270
spec 14296 14232 14297
subst 14240 14242 14201 14293 14298
+ 14196 14205
+ 14185 14300
+ 14214 14227
+ 7920 14302
= 14303 14263
= 14302 1
+ 14183 14195
+ 14181 14306
+ 14177 14307
+ 14174 14308
+ 14188 14309
+ 14224 14213
+ 14221 14311
+ 14218 14312
+ 14216 14313
+ 14208 14314
= 14315 1
+ 14188 14308
+ 14174 14317
+ 14208 14313
+ 14216 14319
= 14320 14245
= 14319 1
+ 14188 14307
+ 14177 14323
+ 14208 14312
+ 14218 14325
= 14326 14252
= 14325 1
+ 14188 14306
+ 14181 14329
+ 14208 14311
+ 14221 14331
= 14332 14259
+ 14208 14261
+ 14208 1
+ 14224 14335
= 14334 14336
* 112 14209
* 17 14338
+ 14339 8
+ 14339 1
+ 5 14341
= 14340 14342
all 14343
spec 34 14188 2460
spec 14344 14183 14345
spec 14337 14195 14346
refl 14330
law 14348
subst 14333 14329 14230 14347 14349
+ 14208 14259
+ 14221 14335
= 14351 14352
spec 14344 14181 14345
spec 14353 14306 14354
subst 14328 14330 14231 14350 14355
refl 14324
law 14357
subst 14327 14323 14231 14356 14358
+ 14208 14252
+ 14218 14335
= 14360 14361
spec 14344 14177 14345
spec 14362 14307 14363
subst 14322 14324 14232 14359 14364
refl 14318
law 14366
subst 14321 14317 14232 14365 14367
+ 14208 14245
+ 14216 14335
= 14369 14370
spec 14344 14174 14345
spec 14371 14308 14372
subst 14316 14318 14233 14368 14373
+ 14195 14205
+ 14188 14375
+ 14213 14227
+ 14208 14377
= 14378 14335
= 14377 1
+ 14183 14194
+ 14181 14381
+ 14177 14382
+ 14174 14383
+ 14191 14384
+ 14224 7923
+ 14221 14386
+ 14218 14387
+ 14216 14388
+ 14212 14389
= 14390 1
+ 14191 14383
+ 14174 14392
+ 14212 14388
+ 14216 14394
= 14395 14245
= 14394 1
+ 14191 14382
+ 14177 14398
+ 14212 14387
+ 14218 14400
= 14401 14252
= 14400 1
+ 14191 14381
+ 14181 14404
+ 14212 14386
+ 14221 14406
= 14407 14259
+ 14212 14261
+ 14212 1
+ 14224 14410
= 14409 14411
* 597 765
* 590 14413
* 112 14414
* 17 14415
+ 14416 8
+ 14416 1
+ 5 14418
= 14417 14419
all 14420
spec 34 14191 2460
spec 14421 14183 14422
spec 14412 14194 14423
refl 14405
law 14425
subst 14408 14404 14306 14424 14426
+ 14212 14259
+ 14221 14410
= 14428 14429
spec 14421 14181 14422
spec 14430 14381 14431
subst 14403 14405 14307 14427 14432
refl 14399
law 14434
subst 14402 14398 14307 14433 14435
+ 14212 14252
+ 14218 14410
= 14437 14438
spec 14421 14177 14422
spec 14439 14382 14440
subst 14397 14399 14308 14436 14441
refl 14393
law 14443
subst 14396 14392 14308 14442 14444
+ 14212 14245
+ 14216 14410
= 14446 14447
spec 14421 14174 14422
spec 14448 14383 14449
subst 14391 14393 14309 14445 14450
+ 14194 14205
+ 14191 14452
+ 7923 14227
+ 14212 14454
= 14455 14410
= 14454 1
+ 14194 14204
+ 14174 14458
+ 7923 14226
+ 14216 14460
= 14461 14245
= 14460 1
+ 14194 14203
+ 14177 14464
+ 7923 14225
+ 14218 14466
= 14467 14252
= 14466 1
+ 14194 14183
+ 14181 14470
+ 7923 14224
+ 14221 14472
= 14473 14259
+ 7923 1
+ 1 7923
= 14475 14476
spec 15 14194 2460
spec 14477 14183 14478
refl 14471
law 14480
subst 14474 14470 14381 14479 14481
+ 7923 14259
+ 14221 14475
= 14483 14484
* 112 7931
* 17 14486
+ 14487 8
+ 14487 1
+ 5 14489
= 14488 14490
all 14491
spec 34 14194 2460
spec 14492 14181 14493
spec 14485 14183 14494
subst 14469 14471 14382 14482 14495
refl 14465
law 14497
subst 14468 14464 14382 14496 14498
+ 7923 14252
+ 14218 14475
= 14500 14501
spec 14492 14177 14493
spec 14502 14203 14503
subst 14463 14465 14383 14499 14504
refl 14459
law 14506
subst 14462 14458 14383 14505 14507
+ 7923 14245
+ 14216 14475
= 14509 14510
spec 14492 14174 14493
spec 14511 14204 14512
subst 14457 14459 14384 14508 14513
refl 14453
law 14515
subst 14456 14452 14384 14514 14516
+ 14213 1
+ 14212 14475
= 14518 14519
+ 14416 5
+ 14521 1
= 14522 14417
all 14523
spec 23 14191 2460
spec 14524 14194 14525
spec 14520 14205 14526
subst 14380 14453 14385 14517 14527
subst 14380 14385 14309 14451 14528
refl 14376
law 14530
subst 14379 14375 14309 14529 14531
+ 14214 1
+ 14208 14518
= 14533 14534
+ 14339 5
+ 14536 1
= 14537 14340
all 14538
spec 23 14188 2460
spec 14539 14195 14540
spec 14535 14205 14541
subst 14305 14376 14310 14532 14542
subst 14305 14310 14233 14374 14543
refl 14301
law 14545
subst 14304 14300 14233 14544 14546
+ 14215 1
+ 7920 14533
= 14548 14549
+ 7944 5
+ 14551 1
= 14552 14266
all 14553
spec 23 14185 2460
spec 14554 14196 14555
spec 14550 14205 14556
subst 14229 14301 14234 14547 14557
subst 14229 14234 14201 14299 14558
+ 14197 13459
+ 14215 13465
= 14561 14548
= 13465 1
+ 14174 14183
* 3996 14564
+ 14216 14224
* 13235 14566
= 14567 1
+ 14177 14181
+ 14564 14569
+ 14218 14221
+ 14566 14571
= 14572 1
+ 14183 14569
+ 14174 14574
+ 14224 14571
+ 14216 14576
= 14577 14245
= 14576 1
+ 14183 14181
+ 14177 14580
+ 14224 14221
+ 14218 14582
= 14583 14252
+ 1 14224
= 14261 14585
spec 15 14183 2460
spec 14586 14181 14587
refl 14581
law 14589
subst 14584 14580 14203 14588 14590
+ 14224 14252
+ 14218 14261
= 14592 14593
* 446 765
* 112 14595
* 17 14596
+ 14597 8
+ 14597 1
+ 5 14599
= 14598 14600
all 14601
spec 34 14183 2460
spec 14602 14177 14603
spec 14594 14181 14604
subst 14579 14581 14204 14591 14605
refl 14575
law 14607
subst 14578 14574 14204 14606 14608
+ 14566 1
+ 14216 14261
= 14610 14611
* 17 14175
+ 14613 5
+ 14614 1
+ 14613 8
= 14615 14616
all 14617
spec 23 14174 2460
spec 14618 14183 14619
spec 14612 14569 14620
subst 14573 14575 14205 14609 14621
* 51 14564
* 446 14564
+ 14623 14624
* 51 14566
* 590 14566
+ 14626 14627
= 14628 1
+ 14564 14624
+ 14566 14627
= 14631 14610
= 14627 1
* 446 14174
* 446 14183
+ 14634 14635
* 590 14216
* 590 14224
+ 14637 14638
= 14639 1
+ 14177 14635
+ 14218 14638
= 14642 14252
= 14638 1
* 446 14182
* 1 14645
* 590 14223
* 5 14647
= 14648 59
= 14647 1
* 446 7943
* 5 14651
* 590 14222
* 17 14653
= 14654 70
= 14653 1
* 14175 590
* 14192 1
* 127 7964
= 14658 14659
* 4894 1
* 446 59
= 14661 14662
all 14663
spec 86 112 2460
spec 14664 446 14665
spec 14660 590 14666
* 10636 590
* 10654 597
= 14669 10123
spec 7980 112 7981
refl 14668
law 14672
subst 14670 10636 14175 14671 14673
= 1 14669
* 10654 1
* 590 5209
= 14676 14677
spec 7993 112 7994
spec 14678 590 14679
subst 14675 14668 14651 14680 14673
subst 14656 14668 14657 14674 14681
subst 14656 14657 14179 14667 14682
refl 14652
law 14684
subst 14655 14651 14179 14683 14685
* 8003 7943
spec 8008 7943 8014
* 4894 7943
* 5484 14222
* 1 14222
= 14690 14691
refl 14689
law 14693
subst 14692 4894 8003 8020 14694
= 1 14690
spec 8027 7943 8028
subst 14696 14689 14645 14697 14694
subst 14650 14689 14687 14695 14698
subst 14650 14687 14652 14688 14699
subst 14650 14652 14180 14686 14700
refl 14646
law 14702
subst 14649 14645 14180 14701 14703
* 6601 14182
* 10294 1
* 5 7964
= 14706 14707
spec 86 1 2460
spec 85 446 14709
spec 14708 14182 14710
* 5972 14182
* 6198 14223
* 1 14223
= 14713 14714
spec 7980 1 7981
refl 14712
law 14717
subst 14715 5972 6601 14716 14718
= 1 14713
* 6198 1
* 590 59
= 14721 14722
spec 7993 1 7994
spec 14723 14182 14724
subst 14720 14712 14635 14725 14718
subst 14644 14712 14705 14719 14726
subst 14644 14705 14646 14711 14727
subst 14644 14646 14181 14704 14728
refl 14641
law 14730
subst 14643 14635 14181 14729 14731
+ 1 14638
= 14639 14733
= 14637 1
* 446 6945
* 1 14736
* 590 7559
* 5 14738
= 14739 59
= 14738 1
* 5 10636
* 17 10654
= 14743 70
refl 14742
law 14745
subst 14744 10636 14175 14671 14746
* 8003 112
spec 8008 112 8014
* 4894 112
* 5484 127
= 14751 5806
refl 14750
law 14753
subst 14752 4894 8003 8020 14754
= 1 14751
spec 8027 112 8028
subst 14756 14750 14736 14757 14754
subst 14741 14750 14748 14755 14758
subst 14741 14748 14742 14749 14759
subst 14741 14742 14176 14747 14760
refl 14737
law 14762
subst 14740 14736 14176 14761 14763
* 6601 6945
spec 14708 6945 14710
* 5972 6945
* 6198 7559
* 1 7559
= 14768 14769
refl 14767
law 14771
subst 14770 5972 6601 14716 14772
= 1 14768
spec 14723 6945 14724
subst 14774 14767 14634 14775 14772
subst 14735 14767 14765 14773 14776
subst 14735 14765 14737 14766 14777
subst 14735 14737 14177 14764 14778
refl 14636
law 14780
subst 14734 14634 14177 14779 14781
subst 14640 14641 14569 14732 14782
* 590 14245
+ 14637 7964
= 14784 14785
spec 8167 14174 8168
spec 14786 14183 14787
subst 14633 14636 14569 14783 14788
refl 14630
law 14790
subst 14632 14624 14569 14789 14791
+ 1 14627
= 14628 14793
= 14626 1
* 51 14174
* 51 14183
+ 14796 14797
* 51 14216
* 51 14224
+ 14799 14800
= 14801 1
+ 14174 14797
+ 14216 14800
= 14804 14245
spec 56 14183 2460
refl 14803
law 14807
subst 14805 14797 14183 14806 14808
+ 1 14800
= 14801 14810
spec 56 14174 2460
refl 14798
law 14813
subst 14811 14796 14174 14812 14814
subst 14802 14803 14564 14809 14815
* 51 14245
+ 14799 55
= 14817 14818
* 51 8
+ 244 55
= 14820 14821
all 14822
spec 74 51 2460
spec 14823 14174 14824
spec 14819 14183 14825
subst 14795 14798 14564 14816 14826
refl 14625
law 14828
subst 14794 14623 14564 14827 14829
subst 14629 14630 14570 14792 14830
spec 13639 14564 13640
subst 14568 14625 14570 14831 14832
subst 14568 14570 14205 14622 14833
* 3996 13458
* 13235 13464
= 14836 13637
= 13464 1
* 1 10294
+ 64 14839
* 14840 112
* 8208 127
= 14842 1
* 64 112
* 14839 112
+ 14844 14845
* 7929 127
* 7950 127
+ 14847 14848
= 14849 1
+ 14174 14845
+ 14216 14848
= 14852 14245
= 14848 1
* 10294 112
* 1 14855
* 7949 127
* 5 14857
= 14858 59
= 14857 1
* 5 7975
* 597 127
* 17 14862
= 14863 70
spec 10271 112 10272
refl 14861
law 14866
subst 14864 7975 7943 14865 14867
spec 10298 112 10299
subst 14860 14861 14182 14868 14869
refl 14856
law 14871
subst 14859 14855 14182 14870 14872
* 7950 1
* 5 10296
= 14874 14875
spec 85 10294 14709
spec 14876 112 14877
subst 14854 14856 14183 14873 14878
refl 14851
law 14880
subst 14853 14845 14183 14879 14881
+ 1 14848
= 14849 14883
* 7929 1
* 5 70
= 14885 14886
spec 85 5 14709
spec 14887 112 14888
refl 14846
law 14890
subst 14884 14844 14174 14889 14891
subst 14850 14851 14564 14882 14892
* 8208 1
+ 14885 14874
= 14894 14895
+ 6939 5
* 14897 1
+ 8259 59
= 14898 14899
all 14900
spec 80 64 2460
spec 14901 14839 14902
spec 14896 112 14903
subst 14843 14846 14564 14893 14904
= 13464 5806
= 7914 1
+ 5 10294
* 14908 1
= 8284 1
+ 59 14706
= 8289 1
+ 64 14706
+ 7929 1
= 8293 14914
= 8288 1
* 5 7979
= 8298 1
* 64 590
spec 14887 590 14888
= 8303 10123
= 70 6101
spec 66 5 2460
spec 14922 1 14923
refl 2099
law 14925
subst 14921 59 64 14924 14926
= 1 8303
spec 8012 1 8013
spec 84 590 14929
subst 14928 2099 14917 14930 14926
subst 14918 2099 14919 14927 14931
subst 14918 14919 14839 14920 14932
= 8318 70
spec 10271 1 10272
refl 14707
law 14936
subst 14934 7964 7979 14935 14937
spec 10298 1 10299
subst 14916 14707 14917 14938 14939
subst 14916 14917 14839 14933 14940
refl 14913
law 14942
subst 14915 14706 14839 14941 14943
+ 1 8288
= 8289 14945
refl 14911
law 14947
subst 14946 59 64 14924 14948
subst 14912 14913 14840 14944 14949
* 8283 1
+ 70 10296
= 14951 14952
spec 7615 10294 7616
spec 14953 1 14954
subst 14910 14911 14840 14950 14955
= 7914 64
= 7913 1
* 13235 5
= 8349 1
+ 244 6198
= 8352 1
+ 5 6198
= 8355 25
refl 14963
law 14965
subst 14964 6198 10294 10305 14966
+ 1 8040
= 8352 14968
refl 14961
law 14970
subst 14969 244 5 10860 14971
subst 14962 14963 14908 14967 14972
spec 13673 5 13674
subst 14960 14961 14908 14973 14974
= 7913 6101
refl 1120
law 14977
subst 14976 848 13235 13321 14978
subst 14958 14959 14908 14975 14979
refl 13457
law 14981
subst 14957 1120 14908 14980 14982
subst 14907 14909 14840 14956 14983
subst 14906 13457 14840 14984 14169
subst 14838 14841 14564 14905 14985
refl 14835
law 14987
subst 14837 13458 14564 14986 14988
* 1 13464
= 13465 14990
refl 13459
law 14992
subst 14991 638 3996 13372 14993
subst 14563 14835 14565 14989 14994
subst 14563 14565 14205 14834 14995
refl 14560
law 14997
subst 14562 13459 14205 14996 14998
+ 1 13465
= 13466 15000
= 13463 1
+ 14185 14188
* 13235 15003
+ 7920 14208
* 8146 15005
= 15006 1
+ 15003 14195
+ 15005 1
+ 7920 14335
= 15009 15010
spec 14554 14188 14555
spec 15011 14195 15012
* 51 15003
* 590 15003
+ 15014 15015
* 51 15005
* 597 15005
+ 15017 15018
= 15019 1
+ 15003 15015
+ 15005 15018
= 15022 15009
= 15018 1
+ 14194 14191
spec 14477 14191 14478
* 590 14185
* 590 14188
+ 15027 15028
* 597 7920
* 597 14208
+ 15030 15031
= 15032 1
+ 14194 15028
+ 7923 15031
= 15035 14475
= 15031 1
* 590 14187
* 1 15038
* 597 14207
* 5 15040
= 15041 59
= 15040 1
* 590 14186
* 5 15044
* 597 14178
* 17 15046
= 15047 70
= 15046 1
* 127 6188
* 446 6215
= 15051 5972
spec 10271 446 10272
refl 15050
law 15054
subst 15052 6188 14178 15053 15055
* 14192 446
* 7921 1
* 446 8128
= 15058 15059
all 14723
spec 86 127 2460
spec 15061 590 15062
spec 15060 446 15063
* 10654 446
* 8230 590
= 15066 7979
spec 10271 127 10272
refl 15065
law 15069
subst 15067 10654 14192 15068 15070
= 1 15066
* 8230 1
* 597 5972
= 15073 15074
spec 10284 127 10285
spec 15075 446 15076
subst 15072 15065 15044 15077 15070
subst 15049 15065 15057 15071 15078
subst 15049 15057 15050 15064 15079
subst 15049 15050 14189 15056 15080
refl 15045
law 15082
subst 15048 15044 14189 15081 15083
* 10294 14186
spec 10298 14186 10299
* 6198 14186
* 8040 14178
* 1 14178
= 15088 15089
refl 15087
law 15091
subst 15090 6198 10294 10305 15092
= 1 15088
spec 10312 14186 10313
subst 15094 15087 15038 15095 15092
subst 15043 15087 15085 15093 15096
subst 15043 15085 15045 15086 15097
subst 15043 15045 14190 15084 15098
refl 15039
law 15100
subst 15042 15038 14190 15099 15101
* 7979 14187
* 8051 1
* 5 8128
= 15104 15105
spec 85 590 14709
spec 15106 14187 15107
* 7964 14187
* 6225 14207
* 1 14207
= 15110 15111
refl 15109
law 15113
subst 15112 7964 7979 14935 15114
= 1 15110
spec 10284 1 10285
spec 7992 14187 15117
subst 15116 15109 15028 15118 15114
subst 15037 15109 15103 15115 15119
subst 15037 15103 15039 15108 15120
subst 15037 15039 14191 15102 15121
refl 15034
law 15123
subst 15036 15028 14191 15122 15124
+ 1 15031
= 15032 15126
= 15030 1
* 590 14184
* 1 15129
* 597 7919
* 5 15131
= 15132 59
= 15131 1
* 5 10654
= 8231 70
refl 15135
law 15137
subst 15136 10654 14192 15068 15138
* 10294 127
spec 10298 127 10299
* 6198 127
* 8040 446
= 15143 6601
refl 15142
law 15145
subst 15144 6198 10294 10305 15146
= 1 15143
spec 10312 127 10313
subst 15148 15142 15129 15149 15146
subst 15134 15142 15140 15147 15150
subst 15134 15140 15135 15141 15151
subst 15134 15135 14193 15139 15152
refl 15130
law 15154
subst 15133 15129 14193 15153 15155
* 7979 14184
spec 15106 14184 15107
* 7964 14184
* 6225 7919
* 1 7919
= 15160 15161
refl 15159
law 15163
subst 15162 7964 7979 14935 15164
= 1 15160
spec 7992 14184 15117
subst 15166 15159 15027 15167 15164
subst 15128 15159 15157 15165 15168
subst 15128 15157 15130 15158 15169
subst 15128 15130 14194 15156 15170
refl 15029
law 15172
subst 15127 15027 14194 15171 15173
subst 15033 15034 15025 15125 15174
* 597 14263
+ 15030 8128
= 15176 15177
* 765 8
+ 6252 8044
= 15179 15180
all 15181
spec 74 590 2460
spec 15182 14185 15183
spec 15178 14188 15184
subst 15024 15029 15025 15175 15185
subst 15024 15025 14195 15026 15186
refl 15021
law 15188
subst 15023 15015 14195 15187 15189
+ 1 15018
= 15019 15191
= 15017 1
* 51 14185
* 51 14188
+ 15194 15195
* 51 7920
* 51 14208
+ 15197 15198
= 15199 1
+ 14185 15195
+ 7920 15198
= 15202 14263
spec 56 14188 2460
refl 15201
law 15205
subst 15203 15195 14188 15204 15206
+ 1 15198
= 15199 15208
spec 56 14185 2460
refl 15196
law 15211
subst 15209 15194 14185 15210 15212
subst 15200 15201 15003 15207 15213
* 51 14263
+ 15197 55
= 15215 15216
spec 14823 14185 14824
spec 15217 14188 15218
subst 15193 15196 15003 15214 15219
refl 15016
law 15221
subst 15192 15014 15003 15220 15222
subst 15020 15021 15008 15190 15223
spec 13673 15003 13674
subst 15007 15016 15008 15224 15225
subst 15007 15008 14197 15013 15226
* 13235 13455
* 8146 13462
= 15229 13671
= 13462 1
* 1 8003
+ 64 15232
* 15233 127
+ 7929 10072
* 15235 446
= 15236 1
* 64 127
* 15232 127
+ 15238 15239
* 10072 446
+ 8213 15241
= 15242 1
+ 14185 15239
+ 7920 15241
= 15245 14263
= 15241 1
* 8003 127
* 1 15248
* 8005 446
* 5 15250
= 15251 59
= 15250 1
* 5 6150
* 17 6188
= 15255 70
spec 7980 127 7981
refl 15254
law 15258
subst 15256 6150 14186 15257 15259
spec 8008 127 8014
subst 15253 15254 14187 15260 15261
refl 15249
law 15263
subst 15252 15248 14187 15262 15264
* 10072 1
* 5 8006
= 15266 15267
spec 85 8003 14709
spec 15268 127 15269
subst 15247 15249 14188 15265 15270
refl 15244
law 15272
subst 15246 15239 14188 15271 15273
+ 1 15241
= 15242 15275
spec 14887 127 14888
refl 15240
law 15278
subst 15276 15238 14185 15277 15279
subst 15243 15244 15003 15274 15280
* 15235 1
+ 14885 15266
= 15282 15283
spec 14901 15232 14902
spec 15284 127 15285
subst 15237 15240 15003 15281 15286
= 13462 6601
= 13461 1
+ 1 6601
* 5 15290
* 17 14908
= 15292 1
* 5 6601
+ 59 15294
* 17 10294
+ 69 15296
= 15297 1
+ 64 15294
+ 7929 15296
= 15300 14914
= 15296 1
* 64 446
spec 14887 446 14888
= 7904 7979
refl 1373
law 15306
subst 15305 59 64 14924 15307
= 1 7904
spec 84 446 14929
subst 15309 1373 15294 15310 15307
subst 15302 1373 15303 15308 15311
subst 15302 15303 15232 15304 15312
refl 15299
law 15314
subst 15301 15294 15232 15313 15315
+ 1 15296
= 15297 15317
refl 15295
law 15319
subst 15318 59 64 14924 15320
subst 15298 15299 15233 15316 15321
spec 7600 1 7601
spec 72 6601 15323
subst 15293 15295 15233 15322 15324
= 13461 70
= 1120 1
* 3996 1
= 14959 1
+ 55 5972
= 14961 1
+ 1 5972
= 14963 8
refl 15332
law 15334
subst 15333 5972 6601 14716 15335
+ 1 6198
= 14961 15337
spec 56 1 2460
refl 15330
law 15340
subst 15338 55 1 15339 15341
subst 15331 15332 15290 15336 15342
spec 13639 1 13640
subst 15329 15330 15290 15343 15344
= 1120 64
refl 12829
law 15347
subst 15346 638 3996 13372 15348
subst 15327 15328 15290 15345 15349
refl 13454
law 15351
subst 15326 12829 15290 15350 15352
subst 15289 15291 15233 15325 15353
subst 15288 13454 15233 15354 13925
subst 15231 15234 15003 15287 15355
refl 15228
law 15357
subst 15230 13455 15003 15356 15358
* 1 13462
= 13463 15360
refl 13456
law 15362
subst 15361 848 13235 13321 15363
subst 15002 15228 15004 15359 15364
subst 15002 15004 14197 15227 15365
refl 13460
law 15367
subst 15001 13456 14197 15366 15368
subst 13467 14560 14206 14999 15369
subst 13467 14206 14201 14559 15370
subst 14202 13460 14201 15371 15368
* 5 14178
* 1 15373
+ 15374 14839
+ 15232 15375
+ 64 15376
+ 112 127
* 15377 15378
* 17 14209
* 5 15380
+ 15381 7950
+ 10072 15382
+ 7929 15383
+ 127 446
* 15384 15385
= 15386 1
+ 14174 14185
+ 15388 14232
+ 14216 7920
+ 15390 14237
= 15391 1
+ 15390 1
= 15393 14295
spec 14618 14185 14619
spec 15394 14232 15395
subst 15392 14242 14201 14293 15396
* 64 15378
* 15376 15378
+ 15398 15399
* 7929 15385
* 15383 15385
+ 15401 15402
= 15403 1
+ 15388 15399
+ 15390 15402
= 15406 15393
= 15402 1
+ 14177 14188
+ 15409 14307
+ 14218 14208
+ 15411 14312
= 15412 1
+ 15411 1
= 15414 14361
* 112 7921
* 17 15416
+ 15417 5
+ 15418 1
+ 15417 8
= 15419 15420
all 15421
spec 23 14177 2460
spec 15422 14188 15423
spec 15415 14307 15424
subst 15413 14324 14232 14359 15425
* 15232 15378
* 15375 15378
+ 15427 15428
* 10072 15385
* 15382 15385
+ 15430 15431
= 15432 1
+ 15409 15428
+ 15411 15431
= 15435 15414
= 15431 1
+ 14181 14191
+ 15438 14381
+ 14221 14212
+ 15440 14386
= 15441 1
+ 15440 1
= 15443 14429
* 446 14413
* 112 15445
* 17 15446
+ 15447 5
+ 15448 1
+ 15447 8
= 15449 15450
all 15451
spec 23 14181 2460
spec 15452 14191 15453
spec 15444 14381 15454
subst 15442 14405 14307 14427 15455
* 15374 15378
* 14839 15378
+ 15457 15458
* 15381 15385
* 7950 15385
+ 15460 15461
= 15462 1
+ 15438 15458
+ 15440 15461
= 15465 15443
= 15461 1
* 14839 127
+ 14845 15468
+ 14848 8214
= 15470 1
+ 14183 15468
+ 14224 8214
= 15473 14261
= 8214 1
* 1 15140
= 8225 59
= 8224 1
subst 15478 15135 14193 15139 15141
refl 15476
law 15480
subst 15477 15140 14193 15479 15481
spec 14876 127 14877
subst 15475 15476 14194 15482 15483
refl 15472
law 15485
subst 15474 15468 14194 15484 15486
+ 1 8214
= 15470 15488
refl 15469
law 15490
subst 15489 14845 14183 14879 15491
subst 15471 15472 14381 15487 15492
* 7950 128
+ 14848 14874
= 15494 15495
* 7953 8
* 7953 5
+ 15498 8248
= 15497 15499
all 15500
spec 74 14839 2460
spec 15501 112 15502
spec 15496 127 15503
subst 15467 15469 14381 15493 15504
refl 15464
law 15506
subst 15466 15458 14381 15505 15507
+ 1 15461
= 15462 15509
= 15460 1
* 15374 112
* 15374 127
+ 15512 15513
* 15381 127
* 15381 446
+ 15515 15516
= 15517 1
+ 14181 15513
+ 14221 15516
= 15520 14259
= 15516 1
* 15373 127
* 1 15523
* 15380 446
* 5 15525
= 15526 59
= 15525 1
* 14178 127
* 5 15529
* 14209 446
* 17 15531
= 15532 70
= 15531 1
* 446 14192
* 590 7921
= 15536 1
* 14186 590
* 14178 1
* 446 7964
= 15539 15540
spec 15061 446 15062
spec 15541 590 15542
* 6150 590
* 6188 597
= 15545 10123
refl 15544
law 15547
subst 15546 6150 14186 15257 15548
= 1 15545
* 6188 1
* 590 5972
= 15551 15552
spec 7993 127 7994
spec 15553 590 15554
subst 15550 15544 15535 15555 15548
subst 15537 15544 15538 15549 15556
subst 15537 15538 14189 15543 15557
* 446 10654
* 590 8230
= 15560 7964
refl 15559
law 15562
subst 15561 10654 14192 15068 15563
* 14209 1
* 590 8128
= 15565 15566
spec 7993 590 7994
spec 15567 127 15568
subst 15534 15559 15535 15564 15569
subst 15534 15535 14189 15558 15570
refl 15530
law 15572
subst 15533 15529 14189 15571 15573
* 15380 1
* 17 15565
= 15575 15576
spec 8012 14178 8013
spec 15577 127 15578
subst 15528 15530 14190 15574 15579
refl 15524
law 15581
subst 15527 15523 14190 15580 15582
* 15381 1
* 5 15575
= 15584 15585
spec 85 15373 14709
spec 15586 127 15587
subst 15522 15524 14191 15583 15588
refl 15519
law 15590
subst 15521 15513 14191 15589 15591
+ 1 15516
= 15517 15593
= 15515 1
* 15373 112
* 1 15596
* 15380 127
* 5 15598
= 15599 59
= 15598 1
* 14178 112
* 5 15602
* 14209 127
* 17 15604
= 15605 70
= 15604 1
* 446 7975
* 590 14862
= 15609 7964
refl 15608
law 15611
subst 15610 7975 7943 14865 15612
spec 15567 112 15568
subst 15607 15608 14651 15613 15614
subst 15607 14651 14179 14683 15615
refl 15603
law 15617
subst 15606 15602 14179 15616 15618
spec 15577 112 15578
subst 15601 15603 14180 15619 15620
refl 15597
law 15622
subst 15600 15596 14180 15621 15623
spec 15586 112 15587
subst 15595 15597 14181 15624 15625
refl 15514
law 15627
subst 15594 15512 14181 15626 15628
subst 15518 15519 15438 15592 15629
* 15381 128
+ 15515 15584
= 15631 15632
* 112 14413
* 17 15634
* 15635 8
* 15635 5
* 15635 1
+ 15637 15638
= 15636 15639
all 15640
spec 74 15374 2460
spec 15641 112 15642
spec 15633 127 15643
subst 15511 15514 15438 15630 15644
refl 15459
law 15646
subst 15510 15457 15438 15645 15647
subst 15463 15464 15439 15508 15648
* 15382 1
+ 15584 14874
= 15650 15651
+ 15635 5
* 15653 1
+ 15638 59
= 15654 15655
all 15656
spec 80 15374 2460
spec 15657 14839 15658
spec 15652 15378 15659
subst 15437 15459 15439 15649 15660
subst 15437 15439 14307 15456 15661
refl 15434
law 15663
subst 15436 15428 14307 15662 15664
+ 1 15431
= 15432 15666
= 15430 1
* 15232 112
+ 15669 15239
* 10072 127
+ 15671 15241
= 15672 1
+ 14177 15239
+ 14218 15241
= 15675 14252
refl 15674
law 15677
subst 15676 15239 14188 15271 15678
= 15672 15275
= 15671 1
* 1 14748
* 8005 127
* 5 15683
= 15684 59
= 15683 1
subst 15686 14742 14176 14747 14749
refl 15682
law 15688
subst 15685 14748 14176 15687 15689
spec 15268 112 15269
subst 15681 15682 14177 15690 15691
refl 15670
law 15693
subst 15680 15669 14177 15692 15694
subst 15673 15674 15409 15679 15695
* 10072 128
+ 15671 15266
= 15697 15698
* 10080 8
* 10080 5
* 10080 1
+ 15701 15702
= 15700 15703
all 15704
spec 74 15232 2460
spec 15705 112 15706
spec 15699 127 15707
subst 15668 15670 15409 15696 15708
refl 15429
law 15710
subst 15667 15427 15409 15709 15711
subst 15433 15434 15410 15665 15712
* 15383 1
+ 15266 15650
= 15714 15715
+ 10080 5
* 15717 1
+ 15702 59
= 15718 15719
all 15720
spec 80 15232 2460
spec 15721 15375 15722
spec 15716 15378 15723
subst 15408 15429 15410 15713 15724
subst 15408 15410 14232 15426 15725
refl 15405
law 15727
subst 15407 15399 14232 15726 15728
+ 1 15402
= 15403 15730
= 15401 1
+ 14844 15238
+ 14847 8213
= 15734 1
+ 14174 15238
+ 14216 8213
= 15737 14245
refl 15736
law 15739
subst 15738 15238 14185 15277 15740
+ 1 8213
= 15734 15742
refl 15733
law 15744
subst 15743 14844 14174 14889 15745
subst 15735 15736 15388 15741 15746
* 7929 128
+ 14847 14885
= 15748 15749
* 6939 8
* 6939 5
+ 15752 8259
= 15751 15753
all 15754
spec 74 64 2460
spec 15755 112 15756
spec 15750 127 15757
subst 15732 15733 15388 15747 15758
refl 15400
law 15760
subst 15731 15398 15388 15759 15761
subst 15404 15405 15389 15729 15762
* 15384 1
+ 14885 15714
= 15764 15765
spec 14901 15376 14902
spec 15766 15378 15767
subst 15387 15400 15389 15763 15768
subst 15387 15389 14201 15397 15769
* 15377 1436
* 15384 1837
= 15772 15764
spec 5542 112 5543
refl 15771
law 15775
subst 15773 1436 15378 15774 15776
* 1 1837
= 13452 15778
= 13451 1
* 14908 15290
* 8283 14908
= 15782 1
+ 15233 15375
+ 15235 1
+ 10072 1
+ 7929 15786
= 15785 15787
+ 14897 1
+ 6939 8
= 15789 15790
all 15791
spec 23 64 2460
spec 15792 15232 15793
spec 15788 15375 15794
* 10294 15290
+ 15291 15796
* 7949 14908
+ 15292 15798
= 15799 1
+ 15233 15796
+ 15235 15798
= 15802 15785
= 15798 1
+ 14839 15374
+ 7950 1
+ 1 7950
= 15806 15807
spec 15 14839 2460
spec 15808 15374 15809
* 10294 6601
+ 14706 15811
* 7949 10294
+ 8288 15813
= 15814 1
+ 14839 15811
+ 7950 15813
= 15817 15806
= 15813 1
* 5 15089
* 5 14209
* 17 15821
= 15822 1
* 64 14178
spec 14887 14178 14888
* 59 14178
* 69 14209
* 1 14209
= 15827 15828
refl 15826
law 15830
subst 15829 59 64 14924 15831
= 1 15827
spec 84 14178 14929
subst 15833 15826 15820 15834 15831
subst 15823 15826 15824 15832 15835
subst 15823 15824 15374 15825 15836
* 590 6601
* 5 15838
* 597 10294
* 17 15840
= 15841 70
= 15840 1
* 1 6188
* 5 6215
= 15845 59
refl 15844
law 15847
subst 15846 6188 14178 15053 15848
* 7979 446
spec 15106 446 15107
* 7964 446
* 6225 590
= 15853 7979
refl 15852
law 15855
subst 15854 7964 7979 14935 15856
= 1 15853
spec 7992 446 15117
subst 15858 15852 15838 15859 15856
subst 15843 15852 15850 15857 15860
subst 15843 15850 15844 15851 15861
subst 15843 15844 15089 15849 15862
refl 15839
law 15864
subst 15842 15838 15089 15863 15865
spec 10298 6601 10299
subst 15819 15839 15820 15866 15867
subst 15819 15820 15374 15837 15868
refl 15816
law 15870
subst 15818 15811 15374 15869 15871
+ 1 15813
= 15814 15873
refl 15812
law 15875
subst 15874 14706 14839 14941 15876
subst 15815 15816 15805 15872 15877
* 7949 8
+ 8288 10296
= 15879 15880
* 7952 8
* 7952 5
+ 15883 8239
= 15882 15884
all 15885
spec 74 10294 2460
spec 15886 1 15887
spec 15881 6601 15888
subst 15804 15812 15805 15878 15889
subst 15804 15805 15375 15810 15890
refl 15801
law 15892
subst 15803 15796 15375 15891 15893
+ 1 15798
= 15799 15895
refl 15797
law 15897
subst 15896 15291 15233 15325 15898
subst 15800 15801 15784 15894 15899
spec 14953 15290 14954
subst 15783 15797 15784 15900 15901
subst 15783 15784 15377 15795 15902
* 14908 12829
* 8283 1120
= 15905 14951
refl 15904
law 15907
subst 15906 12829 15290 15350 15908
* 1 1120
= 13451 15910
refl 12830
law 15912
subst 15911 1120 14908 14980 15913
subst 15780 15904 15781 15909 15914
subst 15780 15781 15377 15903 15915
refl 12831
law 15917
subst 15779 12830 15377 15916 15918
subst 13453 15771 15379 15777 15919
subst 13453 15379 14201 15770 15920
subst 13453 14201 13460 15372 15921
subst 13453 13460 7913 14173 15922
mp 12832 13450 15923
mp 12828 2460 15924
intro 15925
gen 15926
mp 7785 7786 15927
intro 15928
dne 15929
mp 12796 2460 15930
intro 15931
gen 15932
mp 7785 7786 15933
intro 15934
dne 15935
mp 12763 2460 15936
intro 15937
gen 15938
mp 7785 7786 15939
intro 15940
dne 15941
intro 15942
intro 15943
intro 15944
gen 15945
gen 15946
gen 15947
gen 15948
gen 15949
mp 1875 12738 15950
intro 15951
imp 262 1545
= 2 17
imp 15954 89
all 15955
imp 15956 89
= 1547 446
imp 1461 1605
imp 15959 89
imp 15960 89
imp 15958 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15957 15975
imp 15976 89
imp 15953 15977
imp 15978 89
* 55 51
= 15980 1
+ 0 5
= 15982 5
+ 0 17
= 15984 17
= 15980 5
= 740 0
imp 15987 89
all 15988
imp 15989 89
imp 15990 1545
= 1547 590
imp 1214 1605
imp 15993 89
imp 15994 89
imp 15992 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 6062 16009
imp 16010 89
imp 15991 16011
imp 16012 89
imp 15986 16013
imp 978 16014
imp 312 16015
imp 1016 16016
imp 15985 16017
= 1547 112
= 637 0
imp 16020 89
all 16021
imp 16022 89
imp 16023 1545
= 2 127
imp 16025 89
all 16026
imp 16027 89
= 1547 597
imp 1348 1605
imp 16030 89
imp 16031 89
imp 16029 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16028 16046
imp 16047 89
imp 16024 16048
imp 16049 89
imp 1598 16050
imp 1146 16051
imp 1596 16052
imp 12496 16053
imp 16019 16054
all 16055
+ 0 127
= 16057 127
= 1046 0
imp 16059 89
all 16060
imp 16061 89
imp 16062 1545
= 2 446
imp 16064 89
all 16065
imp 16066 89
= 1547 765
imp 1675 1605
imp 16069 89
imp 16070 89
imp 16068 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16067 16085
imp 16086 89
imp 16063 16087
imp 16088 89
imp 1598 16089
imp 7863 16090
imp 1596 16091
imp 1572 16092
imp 16058 16093
all 16094
all 16095
= 2352 0
imp 16097 89
all 16098
imp 16099 89
imp 16100 1545
= 2 590
imp 16102 89
all 16103
imp 16104 89
= 1547 798
imp 2388 1605
imp 16107 89
imp 16108 89
imp 16106 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16105 16123
imp 16124 89
imp 16101 16125
imp 16126 89
imp 1598 16127
imp 1146 16128
imp 1596 16129
imp 1461 16130
imp 15958 16131
all 16132
all 16133
all 16134
= 1023 0
imp 16136 89
all 16137
imp 16138 89
imp 16139 1028
= 2 597
imp 16141 89
all 16142
imp 16143 89
= 1547 1036
imp 1596 1152
imp 16146 89
imp 16147 89
imp 1075 16148
imp 16149 89
imp 16150 89
imp 16145 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16144 16165
imp 16166 89
imp 16140 16167
imp 16168 89
imp 1251 16169
imp 1146 16170
imp 1596 16171
imp 1214 16172
imp 15992 16173
all 16174
all 16175
all 16176
all 16177
spec 12707 0 12708
spec 16178 51 16179
spec 16135 5 16180
spec 16096 1 16181
spec 16056 51 16182
spec 16018 1 16183
spec 3 5 2460
mp 15983 16184 16185
mp 847 16186 2460
mp 312 16187 2460
mp 847 16188 2460
* 244 51
= 16190 1
= 16190 52
refl 15980
law 16193
subst 16192 55 1 15339 16194
subst 16191 52 1 12723 16195
mp 15981 16189 16196
mp 15979 2460 16197
intro 16198
gen 16199
mp 891 12427 16200
intro 16201
dne 16202
gen 16203
mp 1627 15952 16204
intro 16205
spec 181 590 2460
imp 5568 4729
imp 2992 16208
= 2862 17
imp 16210 89
all 16211
imp 16212 89
= 2862 5
imp 16214 89
all 16215
imp 16216 89
imp 108 16217
imp 16213 16218
all 16219
spec 125 848 2460
spec 16220 446 16221
spec 16209 590 16222
mp 1027 16223 2460
spec 1032 112 2460
mp 1178 16225 2460
intro 16226
mp 1034 16224 16227
mp 12630 16207 16228
intro 16229
dne 16230
intro 16231
mp 1029 2460 16232
+ 765 590
= 16234 798
imp 8814 4992
imp 16236 89
imp 16237 89
imp 2777 16238
imp 16239 89
imp 16240 89
imp 2388 16241
imp 16242 89
imp 16243 89
imp 16235 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
spec 1170 112 2460
+ 597 446
= 16257 765
= 1023 1650
imp 16259 89
all 16260
imp 16261 89
+ 1655 597
= 17 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 16262 16268
imp 16269 89
imp 16270 89
imp 1647 16271
imp 16272 89
imp 16273 89
imp 258 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 13756 89
imp 7783 16283
imp 16284 89
imp 16285 89
imp 1699 16286
imp 16287 89
imp 16288 89
imp 16282 16289
imp 16290 89
imp 16291 89
imp 16258 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
spec 16253 17 2460
= 11548 597
= 2352 1323
imp 16303 89
all 16304
imp 16305 89
+ 1328 590
= 17 16307
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
imp 16306 16312
imp 16313 89
imp 16314 89
imp 1320 16315
imp 16316 89
imp 16317 89
imp 258 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 13723 89
imp 7863 16327
imp 16328 89
imp 16329 89
imp 1214 16330
imp 16331 89
imp 16332 89
imp 16326 16333
imp 16334 89
imp 16335 89
imp 16302 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
spec 16298 5 2460
spec 16339 1 2460
mp 1178 2460 2460
mp 1214 2460 2460
mp 1249 2460 2460
mp 1146 2460 2460
mp 1251 16347 2460
intro 16348
mp 1271 16346 16349
intro 16350
mp 1274 16345 16351
intro 16352
mp 1277 16344 16353
intro 16354
mp 1280 16343 16355
intro 16356
mp 16341 16342 16357
intro 16358
mp 16300 16301 16359
intro 16360
mp 16255 16256 16361
intro 16362
intro 16363
mp 1173 16233 16364
intro 16365
intro 16366
intro 16367
intro 16368
intro 16369
intro 16370
gen 16371
gen 16372
gen 16373
gen 16374
gen 16375
gen 16376
gen 16377
mp 1540 16206 16378
intro 16379
mp 1435 2460 10983
spec 181 5 2460
imp 108 4813
imp 1267 16383
imp 108 6381
imp 11224 16385
all 16386
spec 125 6 2460
spec 16387 1 16388
spec 16384 5 16389
mp 186 16390 2460
mp 204 16391 2460
mp 12431 16382 16392
intro 16393
dne 16394
intro 16395
mp 1522 16381 16396
intro 16397
intro 16398
gen 16399
gen 16400
mp 1528 16380 16401
intro 16402
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 16407 16408
* 597 193
= 16410 16407
= 597 590
imp 16411 16412
* 765 193
= 16414 221
= 765 5
imp 16415 16416
all 16417
spec 229 590 2460
spec 16418 446 16419
spec 16413 1 16420
= 8128 7964
* 597 430
= 16423 1
* 446 69
= 127 1
* 69 446
* 430 590
= 16428 1
* 590 430
= 1 16430
= 16430 1
= 16430 7964
refl 16425
law 16434
subst 16433 69 7929 8139 16435
subst 16432 7935 7920 8118 16436
subst 16431 16425 7920 16437 16435
= 16428 7979
refl 16427
law 16440
subst 16439 69 7929 8139 16441
subst 16429 8213 7920 8263 16442
subst 16429 7920 16425 16438 16443
= 1 16428
* 335 590
= 16446 127
imp 7783 16447
imp 9341 16448
imp 9568 16449
imp 9544 16450
imp 13753 16451
= 4990 446
imp 8814 16453
imp 1112 16454
imp 9659 16455
imp 9635 16456
imp 13787 16457
all 16458
imp 3024 8928
imp 2674 16460
imp 9761 16461
imp 13821 16462
all 16463
all 16464
imp 9772 8940
imp 9839 9015
imp 16467 89
imp 16468 89
imp 9815 16469
imp 16470 89
imp 16471 89
imp 9781 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 9779 16486
imp 16487 89
imp 16466 16488
imp 16489 89
imp 5249 9040
imp 2910 16491
imp 5225 16492
imp 16490 16493
all 16494
all 16495
all 16496
spec 9980 446 10057
spec 16497 127 16498
spec 16465 112 16499
spec 16459 17 16500
spec 16452 5 16501
mp 13719 16502 2460
mp 9459 16503 2460
mp 9341 16504 2460
mp 1348 16505 2460
mp 1495 16506 2460
subst 16445 16427 112 16507 16441
subst 16426 16427 16425 16444 16508
subst 10194 112 16425 16509 10067
= 1 7907
subst 16511 7904 10072 10201 10199
= 16423 8128
* 590 69
refl 16514
law 16515
subst 16513 69 7929 8139 16516
subst 16424 10239 10072 10380 16517
subst 16424 10072 7904 16512 16518
subst 16424 7904 16425 16510 16519
subst 16422 69 193 2460 16520
mp 16409 16421 16521
mp 16406 2460 16522
intro 16523
gen 16524
mp 7797 7876 16525
intro 16526
dne 16527
mp 16405 2460 16528
intro 16529
gen 16530
mp 7791 7792 16531
intro 16532
dne 16533
mp 16404 2460 16534
intro 16535
gen 16536
mp 7785 7786 16537
intro 16538
dne 16539
mp 11824 2460 16540
intro 16541
gen 16542
mp 7785 7786 16543
intro 16544
dne 16545
mp 37 2460 16546
intro 16547
gen 16548
mp 1310 7758 16549
intro 16550
dne 16551
mp 104 2460 16552
intro 16553
spec 10477 1 10509
mp 1305 16555 2460
mp 1427 16556 2460
subst 6701 1 0 16557 6703
subst 2247 0 1 16558 10512
mp 104 2460 16559
intro 16560
mp 7749 16554 16561
intro 16562
dne 16563
intro 16564
intro 16565
gen 16566
gen 16567
gen 16568
gen 16569
mp 1433 16403 16570
intro 16571
mp 1268 2460 2460
intro 16573
intro 16574
mp 1295 2460 16575
intro 16576
dne 16577
mp 1267 16578 2460
intro 16579
intro 16580
gen 16581
gen 16582
gen 16583
mp 1301 16572 16584
intro 16585
mp 1173 2460 2460
intro 16587
intro 16588
mp 1175 2460 16589
intro 16590
dne 16591
mp 1034 16592 16227
= 16427 112
= 16428 127
* 2230 597
= 16596 446
* 6150 765
= 16598 590
* 6188 798
= 16600 1
= 1 597
= 2862 1050
imp 16603 89
all 16604
imp 16605 89
+ 1055 798
= 17 16607
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 16606 16612
imp 16613 89
imp 16614 89
imp 1045 16615
imp 16616 89
imp 16617 89
imp 258 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
= 3055 2649
imp 16627 89
all 16628
imp 16629 89
+ 2654 1036
= 17 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16630 16636
imp 16637 89
imp 16638 89
imp 2646 16639
imp 16640 89
imp 16641 89
imp 258 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
= 740 2649
imp 16651 89
all 16652
imp 16653 89
+ 2654 112
= 17 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16654 16660
imp 16661 89
imp 16662 89
imp 2646 16663
imp 16664 89
imp 16665 89
imp 258 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 6544
imp 16650 16675
= 740 2885
imp 16677 89
all 16678
imp 16679 89
+ 2890 112
= 17 16681
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 16680 16686
imp 16687 89
imp 16688 89
imp 2882 16689
imp 16690 89
imp 16691 89
imp 258 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 16700 104
imp 9519 16701
all 16702
spec 1020 1036 2460
spec 16703 590 16704
spec 16676 17 16705
mp 16626 16706 2460
mp 1075 16707 2460
refl 590
law 16709
subst 16602 590 17 16708 16710
* 6601 798
= 16712 112
= 2626 1087
imp 16714 89
all 16715
imp 16716 89
+ 1092 765
= 17 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 16717 16723
imp 16724 89
imp 16725 89
imp 1083 16726
imp 16727 89
imp 16728 89
imp 258 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
= 740 1050
imp 16738 89
all 16739
imp 16740 89
+ 1055 112
= 17 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16741 16747
imp 16748 89
imp 16749 89
imp 1045 16750
imp 16751 89
imp 16752 89
imp 258 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 5540
imp 16626 16762
imp 16674 104
imp 5249 16764
all 16765
spec 1020 798 2460
spec 16766 446 16767
spec 16763 5 16768
mp 16737 16769 2460
mp 1112 16770 2460
refl 446
law 16772
subst 5999 446 5 16771 16773
* 70 798
= 16775 112
= 1023 1323
imp 16777 89
all 16778
imp 16779 89
+ 1328 597
= 17 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 16780 16786
imp 16787 89
imp 16788 89
imp 1320 16789
imp 16790 89
imp 16791 89
imp 258 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
= 2626 1650
imp 16801 89
all 16802
imp 16803 89
+ 1655 765
= 17 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16804 16810
imp 16811 89
imp 16812 89
imp 1647 16813
imp 16814 89
imp 16815 89
imp 258 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 9421 6430
imp 16824 16825
imp 9365 104
imp 1112 16827
all 16828
spec 1020 597 2460
spec 16829 127 16830
spec 16826 1 16831
mp 16800 16832 2460
imp 589 297
all 16834
all 16835
s 2088
= 637 16837
imp 16838 89
all 16839
imp 16840 89
* 1 16837
+ 16842 127
= 17 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 16841 16848
imp 16849 89
imp 16850 89
imp 16836 16851
imp 16852 89
imp 16853 89
imp 258 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
+ 798 597
= 1035 16863
= 5539 8175
= 127 765
imp 16865 16866
spec 6539 597 6540
spec 16867 798 16868
+ 1036 127
= 16870 1
+ 1036 765
= 1 16872
refl 16863
law 16874
subst 16873 16863 1036 2460 16875
subst 16871 1036 16863 16876 2460
mp 16864 16869 16877
subst 16862 112 597 16878 2460
mp 7834 16833 16879
subst 5970 127 1 16880 6547
subst 16776 1 127 16881 2460
subst 16713 5 446 16774 16882
subst 16601 17 590 16711 16883
intro 16884
mp 1148 2460 2460
intro 16886
intro 16887
mp 1150 2460 16888
intro 16889
dne 16890
mp 1148 16885 16891
intro 16892
intro 16347
intro 16894
mp 1150 2460 16895
intro 16896
dne 16897
mp 1146 16893 16898
intro 16899
mp 1151 2460 2460
intro 16901
intro 16902
mp 1153 2460 16903
intro 16904
dne 16905
mp 1151 16900 16906
intro 16907
mp 1112 2460 2460
intro 16909
intro 16910
mp 1153 2460 16911
intro 16912
dne 16913
mp 1112 16908 16914
intro 16915
mp 1154 2460 2460
intro 16917
intro 16918
mp 1156 2460 16919
intro 16920
dne 16921
mp 1154 16916 16922
intro 16923
mp 1075 2460 2460
intro 16925
intro 16926
mp 1156 2460 16927
intro 16928
dne 16929
mp 1075 16924 16930
intro 16931
mp 1157 2460 2460
intro 16933
intro 16934
mp 1159 2460 16935
intro 16936
dne 16937
mp 1157 16932 16938
intro 16939
mp 1037 2460 2460
intro 16941
intro 16942
mp 1159 2460 16943
intro 16944
dne 16945
mp 1037 16940 16946
intro 16947
mp 1160 16948 2460
mp 16599 2460 16949
intro 16950
gen 16951
mp 1162 2460 16952
intro 16953
dne 16954
mp 16597 2460 16955
intro 16956
gen 16957
mp 1165 2460 16958
intro 16959
dne 16960
mp 16595 2460 16961
intro 16962
gen 16963
mp 1168 2460 16964
intro 16965
dne 16966
mp 16594 2460 16967
intro 16968
gen 16969
mp 1171 16593 16970
intro 16971
dne 16972
intro 16973
intro 16974
intro 16975
intro 16976
intro 16977
gen 16978
gen 16979
gen 16980
gen 16981
gen 16982
gen 16983
gen 16984
mp 1263 16586 16985
intro 16986
= 169 1022
imp 16988 89
all 16989
imp 16990 89
imp 16991 297
all 16992
all 16993
* 1794 5
s 16995
= 637 16996
imp 16997 89
all 16998
imp 16999 89
* 1 16996
+ 17001 127
= 17 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17000 17007
imp 17008 89
imp 17009 89
imp 16994 17010
imp 17011 89
imp 17012 89
imp 258 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
= 740 16996
imp 17022 89
all 17023
imp 17024 89
+ 17001 112
= 17 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 17025 17031
imp 17032 89
imp 17033 89
imp 16994 17034
imp 17035 89
imp 17036 89
imp 258 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 104
imp 17021 17046
all 17047
all 17048
imp 1020 17049
all 17050
imp 917 104
imp 1596 17052
all 17053
all 17054
ind 1020
spec 919 1 2460
mp 917 17057 2460
subst 6701 1 51 17058 6703
spec 919 5 2460
mp 1596 17060 2460
subst 2247 51 1 17059 17061
intro 17062
intro 17063
gen 17064
gen 17065
mp 17055 17056 17066
= 17 385
imp 17068 89
imp 1146 17069
imp 17070 89
imp 17071 89
all 17072
= 169 1222
imp 17074 89
all 17075
imp 17076 89
imp 17077 297
all 17078
all 17079
* 7183 5
s 17081
= 740 17082
imp 17083 89
all 17084
imp 17085 89
* 1 17082
+ 17087 112
= 17 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17086 17093
imp 17094 89
imp 17095 89
imp 17080 17096
imp 17097 89
imp 17098 89
imp 258 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
= 5 646
imp 17108 89
imp 7863 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
imp 17107 17114
spec 988 17 2460
spec 17115 5 17116
mp 17021 17117 2460
= 17 646
imp 17119 89
imp 7863 17120
imp 17121 89
imp 17122 89
all 17123
= 637 17082
imp 17125 89
all 17126
imp 17127 89
+ 17087 127
= 17 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17128 17134
imp 17135 89
imp 17136 89
imp 17080 17137
imp 17138 89
imp 17139 89
imp 258 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
= 169 1187
imp 17149 89
all 17150
imp 17151 89
imp 17152 297
all 17153
all 17154
* 7247 5
s 17156
= 740 17157
imp 17158 89
all 17159
imp 17160 89
* 1 17157
+ 17162 112
= 17 17163
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 17161 17168
imp 17169 89
imp 17170 89
imp 17155 17171
imp 17172 89
imp 17173 89
imp 258 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
= 5 12829
imp 17183 89
imp 7783 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17182 17189
spec 988 112 2460
spec 17190 5 17191
mp 17148 17192 2460
= 13468 1
mp 17119 2460 2460
intro 17195
intro 17196
mp 17121 2460 17197
intro 17198
dne 17199
subst 2188 17 646 17200 6743
= 13468 12829
imp 7783 2247
imp 1461 17203
imp 8814 104
imp 1372 17205
all 17206
spec 17207 5 2460
spec 17204 1 17208
= 112 643
imp 17210 89
imp 1495 17211
mp 1495 2460 2460
intro 17213
intro 17214
mp 17212 2460 17215
intro 17216
dne 17217
mp 1495 17209 17218
mp 7863 2460 2460
intro 17220
intro 17221
mp 17121 2460 17222
intro 17223
dne 17224
mp 7863 17219 17225
refl 643
law 17227
subst 17202 5 1 17226 17228
subst 17194 646 17 17201 17229
mp 17210 2460 2460
intro 17231
intro 17232
mp 17212 2460 17233
intro 17234
dne 17235
subst 16426 643 17 17230 17236
mp 11824 2460 17237
intro 17238
gen 17239
mp 17124 17193 17240
intro 17241
dne 17242
mp 37 2460 17243
intro 17244
gen 17245
mp 17073 17118 17246
intro 17247
dne 17248
intro 17249
intro 17250
gen 17251
gen 17252
intro 17253
gen 17254
mp 17051 17067 17255
mp 1021 16987 17256
intro 17257
imp 944 326
all 17259
imp 991 17260
all 17261
imp 917 326
all 17263
ind 991
spec 317 0 2460
subst 326 51 1 17059 17266
intro 17267
gen 17268
mp 17264 17265 17269
= 5 385
imp 17271 89
imp 1146 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
imp 17045 17277
spec 988 5 2460
spec 17278 1 17279
mp 944 17280 2460
subst 2207 5 979 2460 6694
= 313 643
imp 17283 89
all 17284
imp 17285 89
imp 326 17286
imp 6377 17287
spec 333 168 2460
spec 17288 1 17289
spec 317 17 2460
mp 6373 17290 17291
imp 1146 326
spec 17293 1 2460
mp 978 17294 2460
mp 326 17292 17295
subst 326 979 5 17282 17296
intro 17297
mp 980 2460 2460
intro 17299
intro 17300
mp 982 2460 17301
intro 17302
dne 17303
mp 980 17298 17304
intro 17305
mp 978 2460 2460
intro 17307
intro 17308
mp 982 2460 17309
intro 17310
dne 17311
mp 978 17306 17312
intro 17313
mp 983 17314 2460
mp 322 2460 17315
intro 17316
gen 17317
mp 985 17281 17318
intro 17319
dne 17320
intro 17321
gen 17322
intro 17323
gen 17324
mp 17262 17270 17325
mp 992 17258 17326
intro 17327
imp 17073 89
= 112 646
imp 17330 89
imp 7863 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
s 13468
= 7 17337
imp 17338 89
all 17339
imp 17340 89
* 1 17337
+ 17342 5
= 112 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17341 17348
imp 17349 89
imp 17350 89
all 17351
= 446 270
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 268 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
all 17362
spec 417 5 2460
spec 17363 1 17364
spec 415 112 17365
= 127 12829
imp 17367 89
imp 7783 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
spec 17371 1 2460
= 127 251
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 249 17379
imp 17380 89
= 590 270
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 268 17386
imp 17387 89
= 590 289
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 287 17393
imp 17394 89
imp 17388 17395
imp 1116 17396
all 17397
all 17398
= 169 1121
imp 17400 89
all 17401
imp 17402 89
+ 1126 17
= 127 17404
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
imp 17403 17409
imp 17410 89
imp 17411 89
imp 17399 17412
imp 17413 89
imp 17414 89
imp 17381 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
spec 7861 17 2460
s 7023
= 243 17422
imp 17423 89
all 17424
imp 17425 89
* 1 17422
+ 17427 51
= 112 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17426 17433
imp 17434 89
* 281 127
s 17436
= 280 17437
imp 17438 89
all 17439
imp 17440 89
* 1 17437
+ 17442 278
= 446 17443
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 17441 17448
imp 17449 89
imp 822 17450
imp 948 17451
all 17452
all 17453
imp 17454 17351
imp 17455 89
imp 17456 89
imp 17435 17457
imp 17458 89
spec 17418 5 2460
mp 17435 2460 2460
= 7 462
imp 17462 89
all 17463
imp 17464 89
* 1 462
+ 17466 5
= 590 17467
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 17465 17472
imp 17473 89
+ 16837 1
* 10997 446
s 17476
= 17475 17477
imp 17478 89
all 17479
imp 17480 89
* 1 17477
+ 17482 2088
= 590 17483
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 17481 17488
imp 17489 89
imp 17474 17490
imp 7322 17491
* 281 590
s 17493
= 280 17494
imp 17495 89
all 17496
imp 17497 89
* 1 17494
+ 17499 278
= 597 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17498 17505
imp 17506 89
imp 606 17507
imp 17152 17508
all 17509
spec 17510 5 2460
spec 17492 1 17511
= 2994 1022
imp 17513 89
all 17514
imp 17515 89
= 5199 5
imp 17517 89
all 17518
imp 17519 89
imp 17520 4813
imp 6214 17521
spec 16387 590 16388
spec 17522 848 17523
mp 948 17524 2460
spec 102 590 2460
mp 17516 17525 17526
mp 16991 17512 17527
mp 822 17528 2460
intro 17529
intro 17530
gen 17531
gen 17532
mp 17454 2460 17533
mp 17350 17534 2460
intro 17535
mp 17456 17461 17536
intro 17537
mp 17459 17460 17538
intro 17539
mp 17420 17421 17540
intro 17541
mp 7863 2460 17542
+ 953 1
* 1794 17
s 17545
= 17544 17546
imp 17547 89
all 17548
imp 17549 89
* 1 17546
+ 17551 952
= 112 17552
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
imp 17550 17557
imp 17558 89
= 637 17546
imp 17560 89
all 17561
imp 17562 89
+ 17551 127
= 112 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17563 17569
imp 17570 89
* 7183 112
s 17572
= 1046 17573
imp 17574 89
all 17575
imp 17576 89
* 1 17573
+ 17578 446
= 127 17579
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 17577 17584
imp 17585 89
= 7 17573
imp 17587 89
all 17588
imp 17589 89
+ 17578 5
= 127 17591
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 17590 17596
imp 17597 89
imp 17598 16426
imp 17586 17599
* 7247 127
s 17601
= 169 17602
imp 17603 89
all 17604
imp 17605 89
* 1 17602
+ 17607 17
= 446 17608
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 17606 17613
imp 17614 89
= 7 17602
imp 17616 89
all 17617
imp 17618 89
+ 17607 5
= 446 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17619 17625
imp 17626 89
imp 17627 104
imp 17615 17628
all 17629
= 169 462
imp 17631 89
all 17632
imp 17633 89
+ 17466 17
= 590 17635
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
imp 17634 17640
imp 17641 89
imp 17474 104
imp 17642 17643
all 17644
all 17645
= 597 540
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 538 17651
imp 17652 89
= 597 692
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 691 17658
imp 17659 89
imp 17660 104
imp 17653 17661
all 17662
all 17663
all 17664
spec 705 17 2460
spec 17665 5 17666
spec 17646 636 17667
spec 17630 112 17668
spec 17600 646 17669
mp 17571 17670 2460
= 2352 848
imp 17672 89
all 17673
imp 17674 89
s 13471
= 7 17676
imp 17677 89
all 17678
imp 17679 89
* 1 17676
+ 17681 5
= 127 17682
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 17680 17687
imp 17688 89
+ 1121 1
= 17690 17573
imp 17691 89
all 17692
imp 17693 89
+ 17578 1120
= 127 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 17694 17700
imp 17701 89
imp 17689 17702
imp 17675 17703
imp 16991 17451
all 17705
spec 17706 127 2460
spec 17704 1 17707
mp 4878 17708 4926
mp 17350 17709 2460
mp 17559 17671 17710
mp 17330 17543 17711
intro 17712
mp 17333 17374 17713
intro 17714
mp 17373 2460 17715
intro 17716
gen 17717
mp 17352 17366 17718
intro 17719
dne 17720
intro 17721
mp 932 2460 2460
intro 17723
intro 17724
mp 934 2460 17725
intro 17726
dne 17727
mp 932 17722 17728
intro 17729
mp 855 2460 2460
intro 17731
intro 17732
mp 934 2460 17733
intro 17734
dne 17735
mp 855 17730 17736
intro 17737
mp 935 2460 2460
intro 17739
intro 17740
mp 937 2460 17741
intro 17742
dne 17743
mp 935 17738 17744
intro 17745
mp 258 2460 2460
intro 17747
intro 17748
mp 937 2460 17749
intro 17750
dne 17751
mp 258 17746 17752
intro 17753
mp 938 17754 2460
mp 17336 2460 17755
intro 17756
gen 17757
mp 940 2460 17758
intro 17759
dne 17760
mp 17329 2460 17761
intro 17762
gen 17763
mp 943 2460 17764
intro 17765
dne 17766
intro 17767
gen 17768
gen 17769
mp 989 17328 17770
intro 17771
= 5 51
= 17 51
= 637 17422
imp 17775 89
all 17776
imp 17777 89
+ 17427 127
= 112 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 17778 17784
imp 17785 89
= 7 17422
imp 17787 89
all 17788
imp 17789 89
+ 17427 5
= 112 17791
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
imp 17790 17796
imp 17797 89
imp 17798 6156
imp 17786 17799
s 5777
= 169 17801
imp 17802 89
all 17803
imp 17804 89
* 1 17801
+ 17806 17
= 127 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17805 17812
imp 17813 89
= 7 17801
imp 17815 89
all 17816
imp 17817 89
+ 17806 5
= 127 17819
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 17818 17824
imp 17825 89
imp 17826 104
imp 17814 17827
all 17828
= 590 540
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 538 17834
imp 17835 89
= 590 692
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 691 17841
imp 17842 89
imp 17843 104
imp 17836 17844
all 17845
all 17846
all 17847
spec 705 5 2460
spec 17848 1 17849
spec 703 0 17850
spec 17829 17 17851
spec 17800 51 17852
mp 905 17853 2460
mp 258 17854 2460
intro 17855
mp 905 2460 2460
intro 17857
intro 17858
mp 907 2460 17859
intro 17860
dne 17861
mp 905 17856 17862
intro 17863
mp 300 2460 2460
intro 17865
intro 17866
mp 907 2460 17867
intro 17868
dne 17869
mp 300 17864 17870
intro 17871
mp 908 2460 2460
intro 17873
intro 17874
mp 910 2460 17875
intro 17876
dne 17877
mp 908 17872 17878
intro 17879
mp 910 2460 17749
intro 17881
dne 17882
mp 258 17880 17883
intro 17884
mp 911 17885 2460
mp 17774 2460 17886
intro 17887
gen 17888
mp 913 2460 17889
intro 17890
dne 17891
mp 17773 2460 17892
intro 17893
gen 17894
mp 916 2460 17895
intro 17896
dne 17897
intro 17898
gen 17899
mp 920 17772 17900
intro 17901
imp 944 89
all 17903
imp 17904 89
imp 892 17905
all 17906
imp 917 89
all 17908
imp 17909 89
ind 892
spec 17908 51 2460
mp 312 17912 2460
intro 17913
mp 17910 17911 17914
imp 17045 89
all 17916
imp 17917 89
spec 17916 58 2460
s 7123
+ 17920 1
= 17921 16996
imp 17922 89
all 17923
imp 17924 89
+ 17001 7123
= 17 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17925 17931
imp 17932 89
imp 17933 89
imp 16994 17934
imp 17935 89
imp 17936 89
imp 258 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 978 17945
spec 888 5 2460
spec 17946 1 17947
mp 847 17948 2460
mp 886 17919 17949
intro 17950
mp 17918 2460 17951
intro 17952
gen 17953
mp 891 2460 17954
intro 17955
dne 17956
intro 17957
gen 17958
mp 17907 17915 17959
mp 893 17902 17960
intro 17961
* 638 127
s 17963
+ 17964 1
= 17965 16996
imp 17966 89
all 17967
imp 17968 89
+ 17001 17963
= 17 17970
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 17969 17975
imp 17976 89
imp 17977 89
imp 16994 17978
imp 17979 89
imp 17980 89
imp 258 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
* 848 446
s 17990
+ 17991 1
= 17992 17082
imp 17993 89
all 17994
imp 17995 89
+ 17087 17990
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17080 18005
imp 18006 89
imp 18007 89
imp 258 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
= 7 459
imp 18017 89
all 18018
imp 18019 89
* 1 459
+ 18021 5
= 590 18022
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 18020 18027
imp 18028 89
imp 18029 277
imp 17077 18030
all 18031
all 18032
imp 18033 89
imp 18004 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 606 277
imp 17152 18042
all 18043
all 18044
imp 18045 89
imp 17170 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
* 380 17
= 798 767
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
imp 764 18060
imp 18061 89
imp 18062 277
imp 758 18063
all 18064
all 18065
imp 18066 89
imp 754 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
all 18075
all 18076
spec 790 5 2460
spec 18077 1 18078
spec 788 380 18079
spec 18054 18055 18080
* 1022 590
s 18082
+ 18083 1
= 18084 17157
imp 18085 89
all 18086
imp 18087 89
+ 17162 18082
= 17 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18088 18094
imp 18095 89
imp 18096 89
imp 17155 18097
imp 18098 89
imp 18099 89
imp 258 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
* 1222 597
s 18109
+ 18110 1
= 18111 11730
imp 18112 89
all 18113
imp 18114 89
+ 11735 18109
= 17 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18115 18121
imp 18122 89
imp 18123 89
imp 11728 18124
imp 18125 89
imp 18126 89
imp 258 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
= 112 251
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 249 18140
imp 18141 89
= 446 289
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 287 18147
imp 18148 89
imp 17359 18149
imp 17152 18150
all 18151
all 18152
= 112 18089
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 18088 18158
imp 18159 89
imp 18160 89
imp 18153 18161
imp 18162 89
imp 18163 89
imp 18142 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
spec 18133 5 2460
spec 18167 1 2460
= 243 17801
imp 18172 89
all 18173
imp 18174 89
+ 17806 51
= 127 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 18175 18181
imp 18182 89
= 313 1022
imp 18184 89
all 18185
imp 18186 89
s 5779
= 7 18188
imp 18189 89
all 18190
imp 18191 89
* 1 18188
+ 18193 5
= 446 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
imp 18192 18199
imp 18200 89
imp 18201 17798
imp 18187 18202
spec 18032 0 2460
spec 18203 51 18204
spec 317 446 2460
mp 4886 18205 18206
mp 18183 18207 2460
mp 258 2460 18208
= 5 597
imp 18210 89
* 281 446
s 18212
= 280 18213
imp 18214 89
all 18215
imp 18216 89
* 1 18213
+ 18218 278
= 590 18219
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 18217 18224
imp 18225 89
= 11711 1222
imp 18227 89
all 18228
imp 18229 89
= 10998 1187
imp 18231 89
all 18232
imp 18233 89
* 10997 590
s 18235
= 7 18236
imp 18237 89
all 18238
imp 18239 89
* 1 18236
+ 18241 5
= 597 18242
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
imp 18240 18247
imp 18248 89
* 10997 127
s 18250
= 7 18251
imp 18252 89
all 18253
imp 18254 89
* 1 18251
+ 18256 5
= 446 18257
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 18255 18262
imp 18263 89
imp 18249 18264
imp 18234 18265
imp 774 18029
imp 11725 18267
all 18268
spec 18269 6 2460
spec 18266 58 18270
= 10998 6
imp 18272 89
all 18273
imp 18274 89
imp 4813 18275
spec 175 6 2460
spec 18276 597 18277
mp 1116 18278 2460
mp 18230 18271 18279
* 380 590
s 18281
= 7 18282
imp 18283 89
all 18284
imp 18285 89
* 1 18282
+ 18287 5
= 597 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18286 18293
imp 18294 89
= 17475 18236
imp 18296 89
all 18297
imp 18298 89
+ 18241 2088
= 597 18300
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 18299 18305
imp 18306 89
imp 18295 18307
imp 6241 18308
* 281 597
s 18310
= 280 18311
imp 18312 89
all 18313
imp 18314 89
* 1 18311
+ 18316 278
= 765 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18315 18322
imp 18323 89
imp 774 18324
imp 1218 18325
all 18326
spec 18327 5 2460
spec 18309 1 18328
mp 1116 18329 2460
all 18269
imp 1917 808
all 18332
all 18333
= 740 1187
imp 18335 89
all 18336
imp 18337 89
imp 699 18295
imp 18338 18339
imp 18334 18340
* 168 798
s 18342
= 7 18343
imp 18344 89
all 18345
imp 18346 89
* 1 18343
+ 18348 5
= 1036 18349
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 18347 18354
imp 18355 89
imp 18356 774
imp 1738 18357
all 18358
all 18359
imp 18029 774
imp 11725 18361
imp 18360 18362
all 18363
* 168 1036
s 18365
= 7 18366
imp 18367 89
all 18368
imp 18369 89
* 1 18366
+ 18371 5
= 1179 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18370 18377
imp 18378 89
imp 18379 807
imp 589 18380
all 18381
all 18382
imp 606 807
imp 815 18384
imp 18383 18385
all 18386
all 18387
* 168 1179
s 18389
= 7 18390
imp 18391 89
all 18392
imp 18393 89
* 1 18390
+ 18395 5
= 1084 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18394 18401
imp 18402 89
= 1036 599
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 596 18408
imp 18409 89
imp 18403 18410
imp 589 18411
all 18412
all 18413
= 765 718
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 716 18419
imp 18420 89
imp 18421 18356
imp 815 18422
imp 18414 18423
all 18424
all 18425
all 18426
* 168 1084
s 18428
= 7 18429
imp 18430 89
all 18431
imp 18432 89
* 1 18429
+ 18434 5
= 1047 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
imp 18442 606
imp 589 18443
all 18444
all 18445
imp 822 18379
imp 815 18447
imp 18446 18448
all 18449
all 18450
all 18451
all 18452
= 1076 800
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 797 18458
imp 18459 89
imp 18460 606
imp 589 18461
all 18462
all 18463
= 1084 599
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 596 18469
imp 18470 89
imp 822 18471
imp 815 18472
imp 18464 18473
all 18474
all 18475
all 18476
all 18477
all 18478
spec 831 446 2460
spec 18479 127 18480
spec 18453 112 18481
spec 18427 17 18482
spec 18388 1022 18483
spec 18364 5 18484
spec 18341 1 18485
mp 18331 18486 2460
mp 17077 18487 2460
mp 277 18488 2460
mp 18029 18330 18489
mp 18226 18280 18490
intro 18491
imp 2248 4813
imp 121 18493
spec 210 5 2460
spec 18494 597 18495
= 740 6
imp 18497 89
all 18498
imp 18499 89
imp 18500 121
spec 349 5 2460
spec 18501 597 18502
mp 17077 18503 2460
mp 3804 18496 18504
mp 18211 18505 2460
mp 1116 18492 18506
mp 296 2460 18507
intro 18508
* 6 17
s 18510
+ 18511 1
s 6
* 18513 127
s 18514
= 18512 18515
imp 18516 89
all 18517
imp 18518 89
* 1 18515
+ 18520 18510
= 446 18521
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 18519 18526
imp 18527 89
subst 2207 5 597 2460 6694
+ 1189 1
* 1921 127
s 18531
= 18530 18532
imp 18533 89
all 18534
imp 18535 89
* 1 18532
+ 18537 1188
= 446 18538
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
imp 18536 18543
imp 18544 89
= 7 12833
imp 18546 89
all 18547
imp 18548 89
* 1 12833
+ 18550 5
= 127 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18549 18556
imp 18557 89
= 1023 12833
imp 18559 89
all 18560
imp 18561 89
+ 18550 597
= 127 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 18562 18568
imp 18569 89
= 2626 12859
imp 18571 89
all 18572
imp 18573 89
* 1 12859
+ 18575 765
= 446 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 18574 18581
imp 18582 89
= 7 12859
imp 18584 89
all 18585
imp 18586 89
+ 18575 5
= 446 18588
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
imp 18587 18593
imp 18594 89
imp 18595 6544
imp 18583 18596
= 169 8389
imp 18598 89
all 18599
imp 18600 89
* 1 8389
+ 18602 17
= 590 18603
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 18601 18608
imp 18609 89
= 7 8389
imp 18611 89
all 18612
imp 18613 89
+ 18602 5
= 590 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18614 18620
imp 18621 89
imp 18622 104
imp 18610 18623
all 18624
= 169 18282
imp 18626 89
all 18627
imp 18628 89
+ 18287 17
= 597 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 18629 18635
imp 18636 89
imp 18295 104
imp 18637 18638
all 18639
all 18640
= 765 540
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 538 18646
imp 18647 89
= 765 692
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
imp 691 18653
imp 18654 89
imp 18655 104
imp 18648 18656
all 18657
all 18658
all 18659
spec 705 112 2460
spec 18660 17 18661
spec 18641 597 18662
spec 18625 590 18663
spec 18597 1 18664
* 1222 446
s 18666
= 1023 18667
imp 18668 89
all 18669
imp 18670 89
* 1 18667
+ 18672 597
= 590 18673
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
imp 18671 18678
imp 18679 89
= 2626 1222
imp 18681 89
all 18682
imp 18683 89
= 2862 1187
imp 18685 89
all 18686
imp 18687 89
* 1187 590
s 18689
= 7 18690
imp 18691 89
all 18692
imp 18693 89
* 1 18690
+ 18695 5
= 597 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18694 18701
imp 18702 89
imp 18703 18595
imp 18688 18704
spec 18269 597 2460
spec 18705 590 18706
spec 92 1022 2460
mp 18684 18707 18708
mp 18680 18709 2460
mp 18570 18665 18710
= 169 503
imp 18712 89
all 18713
imp 18714 89
* 1 503
+ 18716 17
= 446 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 18715 18722
imp 18723 89
subst 18724 5 597 2460 2460
mp 18558 18711 18725
subst 18545 590 1 18726 2460
subst 18528 597 5 18529 18727
mp 296 2460 18728
intro 18729
mp 18211 18509 18730
intro 18731
dne 18732
intro 18733
intro 18734
gen 18735
gen 18736
mp 17080 2460 18737
mp 18004 18738 2460
intro 18739
mp 18007 18209 18740
intro 18741
mp 18010 18171 18742
intro 18743
mp 18169 18170 18744
intro 18745
intro 18746
mp 18033 2460 2460
intro 18748
intro 18749
mp 18035 2460 18750
intro 18751
dne 18752
mp 18033 18747 18753
intro 18754
mp 18004 2460 2460
intro 18756
intro 18757
mp 18035 2460 18758
intro 18759
dne 18760
mp 18004 18755 18761
intro 18762
mp 18036 18763 2460
mp 18135 2460 18764
intro 18765
gen 18766
mp 18038 2460 18767
intro 18768
dne 18769
mp 18108 2460 18770
intro 18771
gen 18772
mp 18041 18081 18773
intro 18774
dne 18775
intro 18776
mp 754 2460 2460
intro 18778
intro 18779
mp 837 2460 18780
intro 18781
dne 18782
mp 754 18777 18783
intro 18784
mp 835 2460 2460
intro 18786
intro 18787
mp 837 2460 18788
intro 18789
dne 18790
mp 835 18785 18791
intro 18792
mp 838 2460 2460
intro 18794
intro 18795
mp 840 2460 18796
intro 18797
dne 18798
mp 838 18793 18799
intro 18800
mp 840 2460 17749
intro 18802
dne 18803
mp 258 18801 18804
intro 18805
mp 841 18806 2460
mp 18016 2460 18807
intro 18808
gen 18809
mp 843 2460 18810
intro 18811
dne 18812
mp 17989 2460 18813
intro 18814
gen 18815
mp 846 2460 18816
intro 18817
dne 18818
intro 18819
gen 18820
gen 18821
mp 889 17962 18822
intro 18823
* 380 597
s 18825
= 7 18826
imp 18827 89
all 18828
imp 18829 89
* 1 18826
+ 18831 5
= 765 18832
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 18830 18837
imp 18838 89
imp 18839 89
all 18840
imp 807 89
all 18842
imp 18843 89
= 1036 270
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
imp 268 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
all 18854
spec 417 590 2460
spec 18855 446 18856
spec 18844 5 18857
= 169 18826
imp 18859 89
all 18860
imp 18861 89
+ 18831 17
= 765 18863
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 18862 18868
imp 18869 89
* 636 765
s 18871
= 7 18872
imp 18873 89
all 18874
imp 18875 89
* 1 18872
+ 18877 5
= 798 18878
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 18876 18883
imp 18884 89
* 636 590
s 18886
= 169 18887
imp 18888 89
all 18889
imp 18890 89
* 1 18887
+ 18892 17
= 597 18893
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
imp 18891 18898
imp 18899 89
= 7 18887
imp 18901 89
all 18902
imp 18903 89
+ 18892 5
= 597 18905
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
imp 18904 18910
imp 18911 89
imp 18912 104
imp 18900 18913
* 638 597
s 18915
= 169 18916
imp 18917 89
all 18918
imp 18919 89
* 1 18916
+ 18921 17
= 765 18922
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18920 18927
imp 18928 89
= 7 18916
imp 18930 89
all 18931
imp 18932 89
+ 18921 5
= 765 18934
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 18933 18939
imp 18940 89
imp 18941 104
imp 18929 18942
all 18943
* 380 765
s 18945
= 169 18946
imp 18947 89
all 18948
imp 18949 89
* 1 18946
+ 18951 17
= 798 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18950 18957
imp 18958 89
= 7 18946
imp 18960 89
all 18961
imp 18962 89
+ 18951 5
= 798 18964
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 18963 18969
imp 18970 89
imp 18971 104
imp 18959 18972
all 18973
all 18974
= 1036 540
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
imp 538 18980
imp 18981 89
= 1036 692
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 691 18987
imp 18988 89
imp 18989 104
imp 18982 18990
all 18991
all 18992
all 18993
spec 705 446 2460
spec 18994 127 18995
spec 18975 17 18996
spec 18944 1 18997
spec 18914 5 18998
imp 18885 18912
imp 1732 19000
imp 758 18357
all 19002
spec 19003 17 2460
spec 19001 1 19004
mp 1911 19005 2460
mp 18839 19006 2460
mp 17474 18999 19007
mp 17642 19008 2460
subst 18885 1 5 19009 2460
mp 18870 2460 19010
intro 19011
gen 19012
mp 18841 18858 19013
intro 19014
dne 19015
intro 19016
intro 19017
intro 19018
gen 19019
gen 19020
gen 19021
gen 19022
gen 19023
gen 19024
gen 19025
mp 832 18824 19026
intro 19027
imp 445 365
imp 326 19029
all 19030
= 2347 5
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 19031 19036
imp 19037 89
imp 19038 89
imp 326 19039
imp 19040 89
imp 19041 89
all 19042
= 3725 5
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
imp 368 19048
imp 19049 89
imp 19050 89
imp 326 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
spec 378 113 2460
spec 19056 5 19057
imp 807 277
imp 948 19059
all 19060
all 19061
imp 19062 89
imp 1004 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 774 725
imp 758 19072
all 19073
all 19074
imp 19075 89
all 19076
imp 7754 365
imp 326 19078
all 19079
imp 807 725
imp 948 19081
all 19082
all 19083
imp 19084 89
all 19085
imp 19086 89
imp 3850 19087
imp 19080 19088
imp 326 19089
imp 18356 725
imp 589 19091
all 19092
all 19093
imp 19094 89
all 19095
imp 19096 89
imp 5568 19097
imp 368 19098
imp 326 19099
all 19100
= 1179 599
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
imp 596 19106
imp 19107 89
imp 19108 725
imp 589 19109
all 19110
all 19111
imp 19112 89
all 19113
imp 19114 89
imp 17520 19115
imp 368 19116
imp 326 19117
all 19118
all 19119
spec 738 127 2460
spec 19120 112 19121
spec 19101 17 19122
spec 19090 1 19123
mp 326 19124 2460
mp 19031 19125 2460
= 2155 2346
imp 19127 89
all 19128
imp 19129 89
= 1030 1312
imp 19131 89
all 19132
imp 19133 89
imp 19047 3850
imp 19134 19135
spec 5571 3830 5573
spec 19136 1 19137
= 3830 3830
spec 19128 5 2460
refl 3830
law 19141
mp 19139 19140 19142
intro 19143
mp 19130 19138 19144
mp 19035 19145 2460
mp 2739 19126 19146
imp 18356 277
imp 1116 19148
all 19149
all 19150
imp 19151 89
imp 12484 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
= 637 17920
imp 19161 89
all 19162
imp 19163 89
* 1 17920
+ 19165 127
= 5 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19164 19171
imp 19172 89
= 127 18022
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
imp 18020 19178
imp 19179 89
= 112 18022
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 18020 19185
imp 19186 89
imp 19180 19187
imp 948 19188
all 19189
all 19190
imp 19191 89
imp 19173 19192
imp 19193 89
imp 19194 89
all 19195
imp 7754 494
imp 326 19197
all 19198
imp 3684 575
imp 326 19200
all 19201
s 7788
= 169 19203
imp 19204 89
all 19205
imp 19206 89
* 1 19203
+ 19208 17
= 5 19209
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
imp 19207 19214
imp 19215 89
= 446 599
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 596 19221
imp 19222 89
imp 19223 613
imp 1116 19224
all 19225
all 19226
imp 19227 89
imp 19216 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 361 19233
imp 19202 19234
imp 571 19235
imp 361 450
imp 326 19237
all 19238
= 5 17635
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 17634 19244
imp 19245 89
= 590 767
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 764 19251
imp 19252 89
= 112 767
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
imp 764 19258
imp 19259 89
imp 19253 19260
imp 589 19261
all 19262
all 19263
imp 19264 89
imp 19246 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 445 19270
imp 19239 19271
imp 441 19272
all 19273
spec 629 1 2460
spec 628 5 19275
spec 19274 112 19276
spec 19236 17 19277
mp 322 19278 2460
mp 19199 19279 2460
= 3725 17
imp 19281 89
all 19282
imp 19283 89
= 113 1312
imp 19285 89
all 19286
imp 19287 89
= 128 3861
imp 19289 89
all 19290
imp 19291 89
imp 3965 710
imp 19292 19293
all 3842
spec 125 17 2460
spec 19295 2346 19296
spec 19294 5 19297
= 3988 2346
spec 19286 446 2460
spec 4083 446 4084
mp 19299 19300 19301
intro 19302
mp 19288 19298 19303
mp 19284 19304 2460
mp 117 19280 19305
= 2352 1470
imp 19307 89
all 19308
imp 19309 89
+ 1475 590
= 17 19311
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19310 19316
imp 19317 89
imp 18379 277
imp 1465 19319
all 19320
all 19321
imp 19322 89
imp 19318 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
spec 19329 1 2460
imp 807 19187
imp 948 19333
all 19334
all 19335
imp 19336 89
imp 19173 19337
imp 19338 89
spec 19155 17 2460
mp 19173 2460 2460
= 446 18288
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 18286 19346
imp 19347 89
= 127 18288
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 18286 19353
imp 19354 89
imp 19348 19355
imp 6214 19356
= 446 767
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 764 19362
imp 19363 89
imp 19253 19364
imp 1465 19365
all 19366
spec 19367 5 2460
spec 19357 1 19368
mp 948 19369 2460
* 380 798
s 19371
= 7 19372
imp 19373 89
all 19374
imp 19375 89
* 1 19372
+ 19377 5
= 1036 19378
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
imp 19376 19383
imp 19384 89
imp 19385 19348
imp 6214 19386
imp 18379 19253
imp 1465 19388
all 19389
spec 19390 5 2460
spec 19387 1 19391
mp 948 19392 2460
mp 807 19393 2460
mp 19180 19370 19394
intro 19395
intro 19396
gen 19397
gen 19398
mp 19336 19341 19399
intro 19400
mp 19339 19340 19401
intro 19402
mp 19157 19332 19403
intro 19404
intro 19405
mp 19191 2460 2460
intro 19407
intro 19408
mp 19193 2460 19409
intro 19410
dne 19411
mp 19191 19406 19412
intro 19413
intro 19341
intro 19415
mp 19193 2460 19416
intro 19417
dne 19418
mp 19173 19414 19419
intro 19420
mp 19194 19421 2460
mp 19331 2460 19422
intro 19423
gen 19424
mp 19196 19306 19425
intro 19426
dne 19427
mp 19160 2460 19428
intro 19429
gen 19430
mp 19077 19147 19431
intro 19432
dne 19433
intro 19434
mp 19035 2460 2460
intro 19436
intro 19437
mp 19037 2460 19438
intro 19439
dne 19440
mp 19035 19435 19441
intro 19442
mp 19031 2460 2460
intro 19444
intro 19445
mp 19037 2460 19446
intro 19447
dne 19448
mp 19031 19443 19449
intro 19450
mp 19038 2460 2460
intro 19452
intro 19453
mp 19040 2460 19454
intro 19455
dne 19456
mp 19038 19451 19457
intro 19458
mp 326 2460 2460
intro 19460
intro 19461
mp 19040 2460 19462
intro 19463
dne 19464
mp 326 19459 19465
intro 19466
mp 19041 19467 2460
mp 19071 2460 19468
intro 19469
gen 19470
mp 19043 19058 19471
intro 19472
dne 19473
gen 19474
gen 19475
gen 19476
gen 19477
mp 791 19028 19478
intro 19479
imp 774 19187
imp 6135 19481
all 19482
all 19483
imp 19484 89
all 19485
imp 19486 89
imp 361 19487
all 19488
spec 19488 5 2460
spec 92 5 2460
mp 12436 19490 19491
intro 19492
= 169 636
imp 19494 89
all 19495
imp 19496 89
imp 19497 19481
all 19498
all 19499
imp 19500 89
all 19501
imp 19502 89
imp 501 19503
imp 19488 19504
all 19505
imp 262 726
all 19507
all 19508
imp 19509 89
all 19510
imp 19511 89
imp 15957 19512
ind 19488
= 0 270
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 268 19519
imp 19520 89
imp 18029 19521
imp 262 19522
all 19523
all 19524
spec 19510 0 2460
imp 97 4813
imp 15990 19527
spec 16387 0 16388
spec 19528 5 19529
mp 262 19530 2460
spec 97 5 2460
mp 15957 19531 19532
mp 12431 16382 19533
intro 19534
dne 19535
intro 19536
intro 19537
gen 19538
gen 19539
mp 19525 19526 19540
intro 19541
intro 19542
mp 19513 19514 19543
mp 361 2460 2460
= 169 638
imp 19546 89
all 19547
imp 19548 89
imp 807 613
imp 19549 19550
all 19551
all 19552
imp 19553 89
all 19554
imp 19555 89
imp 18295 89
all 19557
imp 774 89
all 19559
imp 19560 89
= 798 270
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 268 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
all 19571
spec 417 446 2460
spec 19572 127 19573
spec 19561 5 19574
imp 18356 19260
imp 852 19576
all 19577
all 19578
imp 19579 89
all 19580
imp 19581 89
* 636 446
s 19583
= 169 19584
imp 19585 89
all 19586
imp 19587 89
* 1 19584
+ 19589 17
= 5 19590
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 19588 19595
imp 19596 89
imp 19364 19260
imp 758 19598
all 19599
all 19600
imp 19601 89
imp 19597 19602
imp 19603 89
imp 19604 89
all 19605
= 59 590
imp 19607 89
all 19608
imp 19609 89
imp 7754 19610
imp 326 19611
all 19612
* 638 590
s 19614
= 169 19615
imp 19616 89
all 19617
imp 19618 89
* 1 19615
+ 19620 17
= 5 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 19619 19626
imp 19627 89
= 590 800
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 797 19633
imp 19634 89
= 112 800
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
imp 797 19640
imp 19641 89
imp 19635 19642
imp 948 19643
all 19644
all 19645
imp 19646 89
imp 19628 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 7754 19652
imp 19613 19653
imp 5954 19654
= 313 590
imp 19656 89
all 19657
imp 19658 89
= 59 597
imp 19660 89
all 19661
imp 19662 89
imp 361 19663
imp 326 19664
all 19665
= 5 18863
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 18862 19671
imp 19672 89
= 597 18349
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 18347 19678
imp 19679 89
= 112 18349
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 18347 19685
imp 19686 89
imp 19680 19687
imp 589 19688
all 19689
all 19690
imp 19691 89
imp 19673 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 3684 19697
imp 19666 19698
imp 19659 19699
all 19700
= 765 599
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 596 19706
imp 19707 89
imp 19708 613
imp 589 19709
all 19710
all 19711
imp 19712 89
imp 585 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 361 19718
imp 578 19719
imp 571 19720
all 19721
all 19722
spec 629 5 2460
spec 19723 112 19724
spec 19701 17 19725
spec 19655 1 19726
mp 441 19727 2460
imp 3316 19610
imp 326 19729
spec 19730 1 2460
mp 326 19731 2460
imp 2739 108
imp 11262 19733
spec 125 1 2460
spec 124 112 19735
spec 19734 446 19736
mp 445 19737 2460
mp 11484 19738 2460
mp 3684 19732 19739
intro 19740
intro 19741
gen 19742
mp 453 19728 19743
= 2994 127
imp 19745 89
all 19746
imp 19747 89
imp 17520 108
imp 3804 19749
spec 124 590 19735
spec 19750 112 19751
* 636 597
s 19753
= 7 19754
imp 19755 89
all 19756
imp 19757 89
* 1 19754
+ 19759 5
= 765 19760
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
imp 19758 19765
imp 19766 89
imp 19767 4734
= 8 798
imp 19769 89
all 19770
imp 19771 89
imp 807 19772
all 19773
= 8 1036
imp 19775 89
all 19776
imp 19777 89
imp 18851 19778
all 19779
all 19780
spec 634 590 2460
spec 19781 446 19782
spec 19774 17 19783
spec 19768 1 19784
mp 18295 19785 2460
mp 3316 19752 19786
mp 19748 19787 2460
mp 445 19744 19788
imp 18379 19642
imp 16991 19790
all 19791
all 19792
imp 19793 89
all 19794
imp 19795 89
spec 19794 1 2460
= 5 446
imp 19798 89
= 740 597
imp 19800 89
all 19801
imp 19802 89
= 590 18964
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 18963 19808
imp 19809 89
= 127 18964
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 18963 19815
imp 19816 89
imp 19810 19817
imp 19803 19818
= 446 18349
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 18347 19824
imp 19825 89
imp 19680 19826
imp 1116 19827
all 19828
spec 19829 5 2460
spec 19819 1 19830
mp 758 19831 2460
* 380 1036
s 19833
= 7 19834
imp 19835 89
all 19836
imp 19837 89
* 1 19834
+ 19839 5
= 1179 19840
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
imp 19838 19845
imp 19846 89
imp 19847 19810
imp 19803 19848
imp 18403 19680
imp 1116 19850
all 19851
spec 19852 5 2460
spec 19849 1 19853
mp 758 19854 2460
mp 18356 19855 2460
mp 19364 19832 19856
intro 19857
spec 18494 446 18495
spec 18501 446 18502
mp 852 19860 2460
mp 10482 19859 19861
mp 19799 19862 2460
mp 758 19858 19863
mp 19260 2460 19864
intro 19865
* 6 765
s 19867
= 169 19868
imp 19869 89
all 19870
imp 19871 89
* 1 19868
+ 19873 17
= 127 19874
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
imp 19872 19879
imp 19880 89
subst 2207 5 446 2460 6694
* 848 798
s 19883
= 7 19884
imp 19885 89
all 19886
imp 19887 89
* 1 19884
+ 19889 5
= 1036 19890
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 19888 19895
imp 19896 89
* 1022 765
s 19898
= 7 19899
imp 19900 89
all 19901
imp 19902 89
* 1 19899
+ 19904 5
= 127 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19903 19910
imp 19911 89
= 637 19884
imp 19913 89
all 19914
imp 19915 89
+ 19889 127
= 1036 19917
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 19916 19922
imp 19923 89
* 1022 1036
s 19925
= 1046 19926
imp 19927 89
all 19928
imp 19929 89
* 1 19926
+ 19931 446
= 1179 19932
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 19930 19937
imp 19938 89
= 7 19926
imp 19940 89
all 19941
imp 19942 89
+ 19931 5
= 1179 19944
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
imp 19943 19949
imp 19950 89
imp 19951 16426
imp 19939 19952
* 1222 1179
s 19954
= 169 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 17
= 1084 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
= 7 19955
imp 19969 89
all 19970
imp 19971 89
+ 19960 5
= 1084 19973
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
imp 19972 19978
imp 19979 89
imp 19980 104
imp 19968 19981
all 19982
* 380 1084
s 19984
= 169 19985
imp 19986 89
all 19987
imp 19988 89
* 1 19985
+ 19990 17
= 1047 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19989 19996
imp 19997 89
= 7 19985
imp 19999 89
all 20000
imp 20001 89
+ 19990 5
= 1047 20003
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 20002 20008
imp 20009 89
imp 20010 104
imp 19998 20011
all 20012
all 20013
= 1076 540
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 538 20019
imp 20020 89
= 1076 692
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 691 20026
imp 20027 89
imp 20028 104
imp 20021 20029
all 20030
all 20031
all 20032
spec 705 798 2460
spec 20033 765 20034
spec 20014 446 20035
spec 19983 112 20036
spec 19953 1 20037
mp 19924 20038 2460
mp 19897 20039 2460
subst 19912 112 1 20040 2460
intro 20041
* 6 1036
s 20043
= 169 20044
imp 20045 89
all 20046
imp 20047 89
* 1 20044
+ 20049 17
= 1179 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20048 20055
imp 20056 89
subst 5999 446 5 19882 16773
subst 20057 5 446 20058 2460
mp 19897 20042 20059
subst 19881 446 5 19882 20060
mp 19260 2460 20061
intro 20062
mp 19799 19866 20063
intro 20064
dne 20065
intro 20066
intro 20067
gen 20068
gen 20069
mp 19579 19797 20070
intro 20071
intro 20072
mp 19601 2460 2460
intro 20074
intro 20075
mp 19603 2460 20076
intro 20077
dne 20078
mp 19601 20073 20079
intro 20080
mp 19597 2460 2460
intro 20082
intro 20083
mp 19603 2460 20084
intro 20085
dne 20086
mp 19597 20081 20087
intro 20088
mp 19604 20089 2460
mp 19796 2460 20090
intro 20091
gen 20092
mp 19606 19789 20093
intro 20094
dne 20095
mp 19582 2460 20096
intro 20097
gen 20098
mp 19558 19575 20099
intro 20100
dne 20101
mp 19556 2460 20102
intro 20103
gen 20104
mp 19486 19545 20105
intro 20106
dne 20107
intro 20108
= 25 168
imp 20110 89
all 20111
imp 20112 89
imp 186 108
imp 20113 20114
spec 124 193 19735
spec 20115 17 20116
spec 102 1 2460
mp 102 20117 20118
mp 501 20119 2460
mp 361 20109 20120
intro 20121
intro 20122
gen 20123
mp 19506 19544 20124
mp 19489 19493 20125
intro 20126
intro 20127
intro 20128
gen 20129
gen 20130
gen 20131
gen 20132
mp 739 19480 20133
intro 20134
+ 548 5
= 20136 446
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 691 20141
imp 20142 89
+ 548 17
= 20144 446
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 538 20149
imp 20150 89
= 740 19584
imp 20152 89
all 20153
imp 20154 89
* 19584 1
+ 20156 112
= 20157 590
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 20155 20162
imp 20163 89
= 7 19584
imp 20165 89
all 20166
imp 20167 89
+ 20156 5
= 20169 590
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 20168 20174
imp 20175 89
imp 20176 2247
imp 20164 20177
* 19615 1
+ 20179 17
= 20180 597
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 19619 20185
imp 20186 89
= 7 19615
imp 20188 89
all 20189
imp 20190 89
+ 20179 5
= 20192 597
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20191 20197
imp 20198 89
imp 20199 104
imp 20187 20200
all 20201
= 662 765
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 661 20207
imp 20208 89
= 386 765
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 384 20214
imp 20215 89
imp 20216 104
imp 20209 20217
all 20218
all 20219
spec 681 127 2460
spec 20220 263 20221
spec 20202 5 20222
spec 20178 1 20223
+ 19589 5
= 590 20225
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
imp 20168 20230
imp 20231 89
imp 20232 20176
* 592 1
+ 20234 5
= 20235 597
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
imp 596 20240
imp 20241 89
imp 606 20242
all 20243
= 765 270
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 268 20249
imp 20250 89
= 400 765
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 268 20256
imp 20257 89
imp 20251 20258
all 20259
all 20260
spec 686 127 2460
spec 20261 112 20262
spec 20244 17 20263
spec 20233 5 20264
mp 547 20265 2460
mp 20151 20224 20266
spec 20233 1 20264
mp 699 20268 2460
mp 20143 20267 20269
intro 20270
intro 20271
gen 20272
gen 20273
gen 20274
gen 20275
gen 20276
mp 706 20135 20277
intro 20278
mp 268 2460 2460
intro 20280
intro 20281
mp 276 2460 20282
intro 20283
dne 20284
mp 268 2460 20285
mp 274 2460 2460
intro 20287
intro 20288
mp 276 2460 20289
intro 20290
dne 20291
spec 20146 1 2460
* 506 5
+ 20294 17
= 20295 1
subst 5970 127 270 2460 6547
= 20295 42
= 548 539
spec 66 264 2460
spec 20299 1 20300
refl 400
law 20302
subst 20298 399 269 20301 20303
subst 20296 270 127 20297 20304
mp 401 20293 20305
intro 20306
mp 20148 2460 20307
intro 20308
gen 20309
mp 273 20292 20310
intro 20311
dne 20312
mp 404 20286 20313
intro 20314
intro 20315
gen 20316
gen 20317
gen 20318
gen 20319
mp 687 20279 20320
intro 20321
imp 648 89
all 20323
+ 643 17
= 644 20325
= 5539 4082
imp 20327 16404
spec 6539 17 6540
spec 20328 643 20329
+ 13468 127
= 20331 1
+ 12829 112
+ 13468 112
= 20333 20334
imp 361 2247
imp 121 20336
spec 214 5 2460
spec 20337 1 20338
= 740 638
imp 20340 89
all 20341
imp 20342 89
+ 952 112
= 20344 590
+ 12829 127
= 20346 590
imp 20347 204
imp 20345 20348
imp 11546 20349
+ 1120 127
= 20351 597
+ 13927 446
= 20353 597
imp 20354 204
imp 20352 20355
imp 11654 20356
all 20357
= 2352 1222
imp 20359 89
all 20360
imp 20361 89
+ 1469 446
= 20363 765
+ 13689 17
= 20365 765
imp 20366 204
imp 20364 20367
imp 20362 20368
all 20369
all 20370
+ 1223 112
= 20372 798
* 1222 1
+ 20374 17
= 20375 798
imp 20376 204
imp 20373 20377
imp 12006 20378
all 20379
all 20380
all 20381
all 6470
spec 656 446 2460
spec 20383 127 20384
spec 20382 17 20385
spec 20371 112 20386
spec 20358 1 20387
spec 20350 5 20388
mp 20343 20389 2460
mp 648 20390 2460
mp 645 20391 2460
mp 108 20339 20392
= 20331 590
= 20333 590
imp 20395 361
imp 20394 20396
imp 7193 20397
+ 1120 446
= 20399 597
+ 13927 127
= 20401 597
imp 20402 204
imp 20400 20403
imp 7257 20404
all 20405
+ 1469 590
= 20407 765
imp 20408 20367
imp 11904 20409
all 20410
all 20411
spec 20382 112 20385
spec 20412 17 20413
spec 20406 5 20414
spec 20398 1 20415
mp 642 20416 2460
mp 645 20417 2460
mp 648 20418 2460
mp 204 20393 20419
subst 2207 5 1 20420 6694
subst 6701 1 5 20421 6703
refl 20325
law 20423
subst 20335 5 1 20422 20424
= 1 20344
refl 647
law 20427
subst 20426 647 446 2460 20428
subst 5540 647 20325 20425 20429
subst 20332 446 20325 20430 2460
mp 20326 20330 20431
mp 11824 2460 20432
intro 20433
gen 20434
mp 20324 2460 20435
intro 20436
dne 20437
mp 37 2460 20438
intro 20439
gen 20440
mp 665 2460 20441
intro 20442
dne 20443
intro 20444
mp 673 2460 2460
intro 20446
intro 20447
mp 675 2460 20448
intro 20449
dne 20450
mp 673 20445 20451
intro 20452
mp 384 2460 2460
intro 20454
intro 20455
mp 675 2460 20456
intro 20457
dne 20458
mp 384 20453 20459
intro 20460
mp 676 20461 2460
intro 20462
mp 666 2460 2460
intro 20464
intro 20465
mp 668 2460 20466
intro 20467
dne 20468
mp 666 20463 20469
intro 20470
intro 6843
intro 20472
mp 668 2460 20473
intro 20474
dne 20475
mp 661 20471 20476
intro 20477
mp 669 20478 2460
intro 20479
intro 20480
gen 20481
gen 20482
gen 20483
gen 20484
mp 682 20322 20485
intro 20486
s 20331
+ 20488 1
= 20489 20331
imp 20490 89
all 20491
imp 20492 89
spec 181 644 2460
+ 20344 1
= 20495 20331
imp 20496 89
all 20497
imp 20498 89
= 20489 20344
imp 20500 89
all 20501
imp 20502 89
+ 13471 446
s 20504
+ 20505 1
+ 10895 127
= 20506 20507
imp 20508 89
all 20509
imp 20510 89
+ 20507 1
= 20512 5
imp 20513 89
all 20514
imp 20515 89
= 20506 5
imp 20517 89
all 20518
imp 20519 89
imp 20516 20520
imp 20511 20521
* 1022 127
+ 20523 590
s 20524
+ 20525 1
= 20526 17
imp 20527 89
all 20528
imp 20529 89
= 20526 5
imp 20531 89
all 20532
imp 20533 89
imp 108 20534
imp 20530 20535
all 20536
s 644
spec 125 20538 2460
spec 20537 647 20539
spec 20522 644 20540
+ 13468 638
+ 20542 1
= 20543 20344
imp 20544 89
all 20545
imp 20546 89
= 20489 20542
imp 20548 89
all 20549
imp 20550 89
+ 13471 848
= 20506 20552
imp 20553 89
all 20554
imp 20555 89
+ 20552 1
= 20557 5
imp 20558 89
all 20559
imp 20560 89
imp 20561 20520
imp 20556 20562
+ 643 636
spec 20537 20564 20539
spec 20563 647 20565
+ 13468 636
+ 20567 1
= 20568 20542
imp 20569 89
all 20570
imp 20571 89
= 20489 20567
imp 20573 89
all 20574
imp 20575 89
+ 13471 638
= 20506 20577
imp 20578 89
all 20579
imp 20580 89
+ 20577 1
= 20582 5
imp 20583 89
all 20584
imp 20585 89
imp 20586 20520
imp 20581 20587
+ 643 380
spec 20537 20589 20539
spec 20588 20564 20590
= 20538 20589
= 20488 1
imp 20593 20520
spec 110 20538 2460
spec 20594 20589 20595
= 1 20567
addS 643 112
law 20598
refl 20589
law 20600
subst 20597 20589 20538 20599 20601
mp 20592 20596 20602
mp 20576 20591 20603
+ 13468 1
= 20605 13468
imp 20606 89
all 20607
imp 20608 89
+ 13471 1
= 20610 13471
imp 20611 89
all 20612
imp 20613 89
+ 13471 5
= 20582 20615
imp 20616 89
all 20617
imp 20618 89
imp 5453 20619
imp 20614 20620
+ 20523 1
= 20622 20523
imp 20623 89
all 20624
imp 20625 89
+ 20523 17
+ 20627 1
+ 20523 5
= 20628 20629
imp 20630 89
all 20631
imp 20632 89
imp 108 20633
imp 20626 20634
all 20635
+ 18666 1
= 20637 112
imp 20638 89
all 20639
imp 20640 89
+ 18666 17
+ 20642 1
= 20643 135
imp 20644 89
all 20645
imp 20646 89
imp 108 20647
imp 20641 20648
all 20649
all 20650
spec 144 643 2460
spec 20651 643 20652
spec 20636 380 20653
spec 20621 636 20654
spec 92 643 2460
mp 20609 20655 20656
mp 642 20657 2460
mp 20572 20604 20658
mp 20551 20566 20659
+ 952 1
= 20661 20344
imp 20662 89
all 20663
imp 20664 89
= 20543 952
imp 20666 89
all 20667
imp 20668 89
= 20557 10895
imp 20670 89
all 20671
imp 20672 89
= 10896 5
imp 20674 89
all 20675
imp 20676 89
imp 20677 20561
imp 20673 20678
+ 20523 1022
+ 20680 1
= 20681 17
imp 20682 89
all 20683
imp 20684 89
= 20681 5
imp 20686 89
all 20687
imp 20688 89
imp 108 20689
imp 20685 20690
all 20691
spec 125 20564 2460
spec 20692 646 20693
spec 20679 647 20694
* 638 168
+ 20696 1
= 20697 952
imp 20698 89
all 20699
imp 20700 89
= 20543 20696
imp 20702 89
all 20703
imp 20704 89
* 848 380
= 20557 20706
imp 20707 89
all 20708
imp 20709 89
+ 20706 1
= 20711 5
imp 20712 89
all 20713
imp 20714 89
imp 20715 20561
imp 20710 20716
* 636 6
spec 20692 20718 20693
spec 20717 646 20719
= 20564 20718
= 20542 1
imp 20722 20561
spec 110 20564 2460
spec 20723 20718 20724
= 1 20696
mulS 636 5
law 20727
refl 20718
law 20729
subst 20726 20718 20564 20728 20730
mp 20721 20725 20731
mp 20705 20720 20732
= 20711 1120
imp 20734 89
all 20735
imp 20736 89
imp 4813 20737
imp 17675 20738
= 1023 1022
imp 20740 89
all 20741
imp 20742 89
= 10908 1469
imp 20744 89
all 20745
imp 20746 89
imp 108 20747
imp 20743 20748
all 20749
* 1222 17
+ 20751 1
= 20752 148
imp 20753 89
all 20754
imp 20755 89
imp 108 20756
imp 3617 20757
all 20758
all 20759
spec 157 636 2460
spec 20760 636 20761
spec 20750 6 20762
spec 20739 1 20763
mp 4878 20764 4926
mp 186 20765 2460
mp 20701 20733 20766
mp 20669 20695 20767
= 647 647
spec 20663 17 2460
mp 20769 20770 20428
intro 20771
mp 20665 20768 20772
mp 20547 20660 20773
mp 20503 20541 20774
= 647 644
= 20344 1
imp 20777 20516
spec 110 647 2460
spec 20778 644 20779
= 1 20331
refl 644
law 20782
subst 20781 644 446 2460 20783
subst 20777 446 644 20784 2460
mp 20776 20780 20785
mp 20499 20775 20786
mp 20493 20494 20787
intro 20788
imp 204 89
spec 236 1 2460
spec 235 5 20791
mp 20790 20792 2460
mp 186 20789 20793
intro 20794
dne 20795
intro 20796
intro 20797
intro 20798
gen 20799
gen 20800
gen 20801
gen 20802
gen 20803
gen 20804
mp 657 20487 20805
intro 20806
+ 5 269
= 20808 127
spec 11260 269 2460
* 5 506
+ 17 20811
= 20812 1
= 25 42
spec 15 5 2460
spec 20814 269 20815
subst 20813 270 127 20297 20816
mp 20809 20810 20817
intro 20818
mp 11262 2460 20819
intro 20820
gen 20821
mp 273 20292 20822
intro 20823
dne 20824
intro 20825
gen 20826
gen 20827
gen 20828
gen 20829
mp 635 20807 20830
intro 20831
s 6494
* 20833 1
* 19584 17
s 20835
= 20834 20836
imp 20837 89
all 20838
imp 20839 89
imp 2263 20840
all 20841
imp 20842 89
all 20843
imp 204 450
imp 326 20845
all 20846
* 6 590
s 20848
* 20849 1
* 18282 17
s 20851
= 20850 20852
imp 20853 89
all 20854
imp 20855 89
imp 501 20856
all 20857
imp 20858 89
all 20859
imp 20860 89
imp 20847 20861
imp 441 20862
spec 520 17 2460
spec 20863 5 20864
mp 571 20865 2460
mp 578 20866 2460
+ 19589 112
= 5 20868
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20155 20873
imp 20874 89
imp 774 19260
imp 758 20876
all 20877
all 20878
imp 20879 89
imp 20875 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
s 20294
* 505 446
+ 20887 17
* 20886 20888
+ 446 20889
= 20890 540
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
imp 538 20895
imp 20896 89
* 19615 112
s 20898
* 19614 597
+ 20900 127
* 20899 20901
+ 597 20902
= 20903 599
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 596 20908
imp 20909 89
imp 606 20910
imp 589 20911
all 20912
all 20913
imp 20914 89
imp 20897 20915
imp 20916 89
s 399
* 263 127
+ 20919 5
* 20918 20920
+ 127 20921
spec 20883 20922 2460
= 25 505
imp 20924 89
all 20925
imp 20926 89
imp 121 18500
spec 175 5 2460
spec 20928 263 20929
= 128 505
imp 20931 89
all 20932
imp 20933 89
imp 2739 121
imp 6425 20935
imp 108 710
imp 3836 20937
all 20938
spec 125 5 2460
spec 20939 112 20940
spec 20936 263 20941
mp 11229 20942 2460
+ 5779 1
= 20944 505
imp 20945 89
all 20946
imp 20947 89
= 128 5779
imp 20949 89
all 20950
imp 20951 89
* 51 446
= 2155 20953
imp 20954 89
all 20955
imp 20956 89
+ 20953 1
= 20958 5
imp 20959 89
all 20960
imp 20961 89
imp 20962 2739
imp 20957 20963
spec 3853 5777 3854
spec 20964 263 20965
= 112 5777
imp 16426 2739
spec 110 112 2460
spec 20968 5777 20969
= 1 5779
refl 5777
law 20972
subst 20971 5777 112 5785 20973
mp 20967 20970 20974
mp 20952 20966 20975
= 20958 643
imp 20977 89
all 20978
imp 20979 89
imp 2739 20980
imp 6377 20981
+ 7023 1
= 20983 952
imp 20984 89
all 20985
imp 20986 89
imp 108 20987
imp 4882 20988
all 20989
= 20983 148
imp 20991 89
all 20992
imp 20993 89
imp 108 20994
imp 571 20995
all 20996
all 20997
spec 157 51 2460
spec 20998 168 20999
spec 20990 112 21000
spec 20982 112 21001
mp 6373 21002 17291
spec 92 112 2460
mp 5461 21003 21004
mp 20948 20976 21005
mp 20934 20943 21006
mp 20927 20930 21007
mp 538 2460 21008
* 1 20920
+ 21010 127
* 21011 264
+ 21012 5
= 20922 21013
spec 20892 21011 2460
s 548
* 21016 20888
+ 446 21017
* 1 20888
+ 21019 446
* 21020 506
+ 21021 17
= 21018 21022
s 20156
* 19583 590
+ 21025 5
* 21024 21026
+ 590 21027
* 1 21026
+ 21029 590
* 21030 19584
+ 21031 5
= 21028 21032
all 21033
s 20179
* 19614 17
+ 21036 5
* 21035 21037
+ 17 21038
* 1 21037
+ 21040 17
* 21041 19615
+ 21042 5
= 21039 21043
all 21044
all 21045
spec 533 263 2460
spec 21046 127 21047
spec 21034 5 21048
spec 21023 1 21049
mp 21014 21015 21050
intro 21051
mp 20894 21009 21052
intro 21053
mp 20897 2460 21054
= 20234 20902
imp 21056 89
all 21057
imp 21058 89
* 18826 1
= 21060 5
imp 21061 89
all 21062
imp 21063 89
= 10388 18863
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 18862 21069
imp 21070 89
imp 21064 21071
imp 18870 21072
+ 21025 112
* 20836 21074
= 169 18872
imp 21076 89
all 21077
imp 21078 89
+ 18877 17
= 798 21080
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
imp 21079 21085
imp 21086 89
* 18872 1
= 21088 5
imp 21089 89
all 21090
imp 21091 89
+ 798 5
= 21093 21080
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 21079 21098
imp 21099 89
imp 21092 21100
imp 21087 21101
all 21102
= 169 19372
imp 21104 89
all 21105
imp 21106 89
+ 19377 17
= 1036 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21107 21113
imp 21114 89
* 19372 1
= 21116 5
imp 21117 89
all 21118
imp 21119 89
+ 1036 5
= 21121 21108
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
imp 21107 21126
imp 21127 89
imp 21120 21128
imp 21115 21129
all 21130
all 21131
= 1179 540
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 538 21137
imp 21138 89
+ 1179 5
= 21140 540
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 538 21145
imp 21146 89
imp 552 21147
imp 21139 21148
all 21149
all 21150
all 21151
spec 566 590 2460
spec 21152 446 21153
spec 21132 5 21154
spec 21103 1 21155
spec 21073 21075 21156
mp 606 21157 2460
= 20234 20899
imp 21159 89
all 21160
imp 21161 89
* 848 597
s 21163
* 21164 127
s 21165
= 21060 21166
imp 21167 89
all 21168
imp 21169 89
* 21166 5
= 21060 21171
imp 21172 89
all 21173
imp 21174 89
imp 21170 21175
= 21088 17
imp 21177 89
all 21178
imp 21179 89
= 21088 69
imp 21181 89
all 21182
imp 21183 89
imp 21180 21184
all 21185
spec 346 20833 2460
spec 21186 20836 21187
spec 21176 21074 21188
* 6 597
s 21190
* 21191 1
= 21192 21166
imp 21193 89
all 21194
imp 21195 89
imp 5958 21196
spec 21197 5 2460
mp 589 21198 2460
mp 21162 21189 21199
mp 21059 21158 21200
intro 21201
intro 21202
gen 21203
gen 21204
mp 20914 21055 21205
intro 21206
mp 20917 20923 21207
intro 21208
mp 20885 2460 21209
intro 21210
gen 21211
mp 20844 20867 21212
intro 21213
dne 21214
intro 21215
intro 21216
intro 21217
gen 21218
gen 21219
gen 21220
gen 21221
mp 630 20832 21222
intro 21223
mp 538 2460 2460
intro 21225
intro 21226
mp 546 2460 21227
intro 21228
dne 21229
mp 538 2460 21230
mp 544 2460 2460
intro 21232
intro 21233
mp 546 2460 21234
intro 21235
dne 21236
= 2539 20868
imp 21238 89
all 21239
imp 21240 89
= 20156 17
imp 21242 89
all 21243
+ 19620 127
= 1639 21245
imp 21246 89
all 21247
imp 21248 89
* 8 19584
+ 21250 112
= 2539 21251
spec 21247 8 2460
* 18 19615
+ 21254 127
= 4082 21255
* 5 19584
+ 21257 112
subst 16602 590 21258 2460 16710
* 17 19615
+ 21260 127
+ 21261 1
= 21262 21255
* 19615 5
= 1 21264
refl 20156
law 21266
subst 21265 20156 17 2460 21267
subst 2188 17 20156 21268 6743
+ 21261 21264
= 21270 1
* 1 14186
+ 8003 112
+ 14187 21273
+ 5 21274
+ 6601 21275
+ 21272 21276
+ 1 21277
= 1 21255
= 21255 1
+ 14187 8003
+ 5 21281
+ 6601 21282
+ 21272 21283
+ 1 21284
+ 21285 112
+ 14207 8005
+ 17 21287
+ 10294 21288
+ 15373 21289
+ 5 21290
+ 21291 127
= 21292 1
+ 21284 112
+ 1 21294
+ 21290 127
+ 5 21296
= 21297 8
= 21296 1
+ 21283 112
+ 21272 21300
+ 21289 127
+ 15373 21302
+ 15373 1
= 21303 21304
= 21302 1
+ 21282 112
+ 6601 21307
+ 21288 127
+ 10294 21309
+ 10294 1
= 21310 21311
= 21309 1
+ 21281 112
+ 5 21314
+ 21287 127
+ 17 21316
= 21317 25
+ 21287 1
+ 8005 1
+ 14207 21320
= 21319 21321
+ 14338 5
+ 21323 1
+ 14338 8
= 21324 21325
all 21326
spec 23 14187 2460
spec 21327 8003 21328
spec 21322 112 21329
refl 21315
law 21331
subst 21318 21314 21274 21330 21332
+ 21288 1
+ 17 21319
= 21334 21335
spec 7567 21281 7568
spec 21336 112 21337
subst 21313 21315 21275 21333 21338
refl 21308
law 21340
subst 21312 21307 21275 21339 21341
+ 21289 1
+ 10294 21334
= 21343 21344
+ 7949 5
+ 21346 1
+ 7949 8
= 21347 21348
all 21349
spec 23 6601 2460
spec 21350 21282 21351
spec 21345 112 21352
subst 21306 21308 21276 21342 21353
refl 21301
law 21355
subst 21305 21300 21276 21354 21356
+ 21290 1
+ 15373 21343
= 21358 21359
+ 15380 5
+ 21361 1
+ 15380 8
= 21362 21363
all 21364
spec 23 21272 2460
spec 21365 21283 21366
spec 21360 112 21367
subst 21299 21301 21277 21357 21368
refl 21295
law 21370
subst 21298 21294 21277 21369 21371
+ 21291 1
+ 5 21358
= 21373 21374
spec 22 21284 7086
spec 21375 112 21376
subst 21293 21295 21278 21372 21377
= 21255 5539
= 21254 1
+ 14186 446
+ 51 21381
* 13 21382
+ 14178 590
+ 51 21384
* 7552 21385
= 21386 1
+ 21272 6601
+ 1 21388
+ 21389 21282
+ 15373 10294
+ 5 21391
+ 21392 21288
= 21393 1
+ 21388 21282
+ 1 21395
+ 21391 21288
+ 5 21397
= 21398 8
+ 21391 1
+ 15373 21311
= 21400 21401
spec 21365 6601 21366
spec 21402 21282 21403
refl 21396
law 21405
subst 21399 21395 21284 21404 21406
+ 21392 1
+ 5 21400
= 21408 21409
spec 22 21388 7086
spec 21410 21282 21411
subst 21394 21396 21285 21407 21412
* 1 21382
* 5 21382
+ 21414 21415
* 5 21385
* 17 21385
+ 21417 21418
= 21419 1
+ 21389 21415
+ 21392 21418
= 21422 21408
= 21418 1
* 5 21381
+ 7585 21425
* 17 21384
+ 6953 21427
= 21428 1
+ 5 21425
+ 17 21427
= 21431 25
+ 14178 1
* 17 21433
+ 14207 70
= 21434 21435
spec 7600 14186 7601
spec 21436 446 21437
refl 21430
law 21439
subst 21432 21425 21281 21438 21440
+ 1 21427
= 21428 21442
refl 21426
law 21444
subst 21443 7585 5 7590 21445
subst 21429 21430 21282 21441 21446
spec 7596 21381 7602
subst 21424 21426 21282 21447 21448
refl 21421
law 21450
subst 21423 21415 21282 21449 21451
+ 1 21418
= 21419 21453
= 21417 1
* 1 21381
+ 52 21456
* 5 21384
+ 7585 21458
= 21459 1
+ 1 21456
+ 5 21458
= 21462 8
* 5 21433
+ 15373 59
= 21464 21465
spec 74 1 2460
spec 73 14186 21467
spec 21466 446 21468
refl 21461
law 21470
subst 21463 21456 21388 21469 21471
+ 1 21458
= 21459 21473
refl 21457
law 21475
subst 21474 52 1 12723 21476
subst 21460 21461 21389 21472 21477
* 5 313
+ 7585 59
= 21479 21480
spec 73 51 21467
spec 21481 21381 21482
subst 21455 21457 21389 21478 21483
refl 21416
law 21485
subst 21454 21414 21389 21484 21486
subst 21420 21421 21390 21452 21487
* 7552 1
+ 59 70
= 21489 21490
spec 79 5 7045
spec 21491 21382 21492
subst 21387 21416 21390 21488 21493
subst 21387 21390 21285 21413 21494
* 13 19584
* 7552 19615
= 21497 21489
= 19615 1
+ 21381 51
+ 21384 51
= 21501 1
+ 14186 3996
+ 14178 313
+ 51 21433
= 21504 21505
+ 14209 8
+ 14209 1
+ 5 21508
= 21507 21509
all 21510
spec 34 14186 2460
spec 21511 51 21512
spec 21506 446 21513
+ 14186 4008
+ 14178 4010
= 21516 21433
refl 21515
law 21518
subst 21517 4008 3996 4016 21519
+ 21384 1
+ 14178 1030
= 21521 21522
+ 14209 5
+ 21524 1
= 21525 21507
all 21526
spec 23 14186 2460
spec 21527 446 21528
spec 21523 51 21529
subst 21502 21515 21503 21520 21530
subst 21502 21503 21382 21514 21531
s 21381
= 1 21501
+ 21381 0
s 21535
+ 21384 0
s 21537
= 21538 193
add0 21381
law 21540
refl 21536
law 21542
subst 21539 21535 21381 21541 21543
addS 21381 0
law 21545
subst 21502 21536 21533 21544 21546
refl 21500
law 21548
subst 21534 21500 21533 21547 21549
= 19615 193
= 19614 1
* 5585 446
* 3996 590
= 21554 1
+ 446 14186
spec 4014 14186 4015
+ 20953 14186
+ 10408 14178
+ 1 14178
= 21559 21560
spec 56 446 2460
refl 21558
law 21563
subst 21561 20953 446 21562 21564
= 15328 15330
spec 5801 127 5802
spec 21566 446 21567
subst 21555 21558 21556 21565 21568
subst 21555 21556 21381 21557 21569
= 19614 7979
refl 19583
law 21572
subst 21571 636 5585 5619 21573
subst 21552 21553 21381 21570 21574
refl 19584
law 21576
subst 21551 19583 21381 21575 21577
subst 21499 21533 21500 21550 21578
subst 21499 21500 21382 21532 21579
refl 21496
law 21581
subst 21498 19584 21382 21580 21582
= 21254 19620
spec 20814 1 20815
refl 21250
law 21586
subst 21584 8 13 21585 21587
subst 21380 21496 21383 21583 21588
subst 21380 21383 21285 21495 21589
refl 21251
law 21591
subst 21379 21250 21285 21590 21592
subst 21280 21286 21278 21378 21593
subst 21279 21251 21278 21594 21592
+ 21275 21389
+ 8005 127
+ 14207 21597
+ 17 21598
+ 21599 21392
= 21600 1
+ 6601 21274
+ 21272 21602
+ 1 21603
+ 5 21604
+ 10294 21598
+ 15373 21606
+ 5 21607
+ 17 21608
= 21609 1
+ 5 21603
+ 1 21611
+ 17 21607
+ 5 21613
= 21614 8
= 21613 1
+ 5 21602
+ 21272 21617
+ 17 21606
+ 15373 21619
= 21620 21304
+ 17 21311
+ 10294 25
= 21622 21623
+ 5 113
= 7565 21625
all 21626
spec 34 5 2460
spec 21627 6601 21628
spec 21624 21274 21629
refl 21618
law 21631
subst 21621 21617 21276 21630 21632
+ 17 21304
+ 15373 25
= 21634 21635
spec 21627 21272 21628
spec 21636 21602 21637
subst 21616 21618 21277 21633 21638
refl 21612
law 21640
subst 21615 21611 21277 21639 21641
spec 21627 1 21628
spec 32 21603 21643
subst 21610 21612 21278 21642 21644
+ 21274 21389
+ 5 21646
+ 21598 21392
+ 17 21648
= 21649 25
= 21648 1
+ 6601 21273
+ 21272 21652
+ 1 21653
+ 14187 21654
+ 10294 21597
+ 15373 21656
+ 5 21657
+ 14207 21658
= 21659 1
+ 14187 21653
+ 1 21661
+ 14207 21657
+ 5 21663
= 21664 8
= 21663 1
+ 14187 21652
+ 21272 21667
+ 14207 21656
+ 15373 21669
= 21670 21304
+ 14207 21311
+ 14207 1
+ 10294 21673
= 21672 21674
+ 14338 1
+ 5 21676
= 21325 21677
all 21678
spec 34 14187 2460
spec 21679 6601 21680
spec 21675 21273 21681
refl 21668
law 21683
subst 21671 21667 21602 21682 21684
+ 14207 21304
+ 15373 21673
= 21686 21687
spec 21679 21272 21680
spec 21688 21652 21689
subst 21666 21668 21603 21685 21690
refl 21662
law 21692
subst 21665 21661 21603 21691 21693
+ 14207 8
+ 5 21673
= 21695 21696
spec 21679 1 21680
spec 21697 21653 21698
subst 21660 21662 21604 21694 21699
+ 21273 21389
+ 14187 21701
+ 21597 21392
+ 14207 21703
= 21704 21673
= 21703 1
+ 6601 112
+ 21272 21707
+ 1 21708
+ 8003 21709
+ 10294 127
+ 15373 21711
+ 5 21712
+ 8005 21713
= 21714 1
+ 8003 21708
+ 1 21716
+ 8005 21712
+ 5 21718
= 21719 8
= 21718 1
+ 8003 21707
+ 21272 21722
+ 8005 21711
+ 15373 21724
= 21725 21304
+ 8005 21311
+ 10294 21320
= 21727 21728
+ 10079 8
+ 5 13586
= 21730 21731
all 21732
spec 34 8003 2460
spec 21733 6601 21734
spec 21729 112 21735
refl 21723
law 21737
subst 21726 21722 21652 21736 21738
+ 8005 21304
+ 15373 21320
= 21740 21741
spec 21733 21272 21734
spec 21742 21707 21743
subst 21721 21723 21653 21739 21744
refl 21717
law 21746
subst 21720 21716 21653 21745 21747
+ 8005 8
+ 5 21320
= 21749 21750
spec 21733 1 21734
spec 21751 21708 21752
subst 21715 21717 21654 21748 21753
+ 112 21389
+ 8003 21755
+ 127 21392
+ 8005 21757
= 21758 21320
= 21757 1
+ 112 21388
+ 1 21761
+ 127 21391
+ 5 21763
= 21764 8
= 21763 1
+ 112 6601
+ 21272 21767
+ 127 10294
+ 15373 21769
= 21770 21304
spec 6977 6601 6978
refl 21768
law 21773
subst 21771 21767 21707 21772 21774
+ 127 21304
+ 15373 128
= 21776 21777
+ 446 8
+ 5 2155
= 21779 21780
all 21781
spec 34 112 2460
spec 21782 21272 21783
spec 21778 6601 21784
subst 21766 21768 21708 21775 21785
refl 21762
law 21787
subst 21765 21761 21708 21786 21788
spec 21782 1 21783
spec 4003 21388 21790
subst 21760 21762 21709 21789 21791
refl 21756
law 21793
subst 21759 21755 21709 21792 21794
+ 21597 1
+ 8005 128
= 21796 21797
+ 10079 5
+ 21799 1
= 21800 21730
all 21801
spec 23 8003 2460
spec 21802 112 21803
spec 21798 21389 21804
subst 21706 21756 21710 21795 21805
subst 21706 21710 21654 21754 21806
refl 21702
law 21808
subst 21705 21701 21654 21807 21809
+ 21598 1
+ 14207 21796
= 21811 21812
spec 21327 21273 21328
spec 21813 21389 21814
subst 21651 21702 21655 21810 21815
subst 21651 21655 21604 21700 21816
refl 21647
law 21818
subst 21650 21646 21604 21817 21819
+ 21599 1
+ 17 21811
= 21821 21822
spec 7567 21274 7568
spec 21823 21389 21824
subst 21601 21647 21605 21820 21825
subst 21601 21605 21278 21645 21826
+ 21275 20156
+ 21599 21264
= 21829 21821
= 21264 1
* 21382 1
* 21385 5
= 21833 1
* 21381 1
+ 55 21835
* 21384 5
+ 244 21837
= 21838 1
+ 1 21835
+ 5 21837
= 21841 8
= 21837 1
* 14186 1
+ 21844 5972
* 14178 5
+ 21846 6198
= 21847 1
+ 21272 5972
+ 15373 6198
= 21850 21304
refl 21849
law 21852
subst 21851 5972 6601 14716 21853
= 21847 15337
= 21846 1
* 127 6601
* 446 10294
= 21858 1
* 5806 446
* 8003 1
* 5 5972
= 21861 21862
spec 85 127 14709
spec 21863 446 21864
* 5209 446
* 4894 590
= 21867 7979
= 5972 6601
spec 66 127 2460
spec 21869 1 21870
refl 21866
law 21872
subst 21868 5209 5806 21871 21873
= 1 21867
spec 15061 1 15062
spec 14663 446 21876
subst 21875 21866 21857 21877 21873
subst 21859 21866 21860 21874 21878
subst 21859 21860 21272 21865 21879
* 127 5972
* 446 6198
= 21882 5972
refl 21881
law 21884
subst 21883 5972 6601 14716 21885
spec 15541 1 15542
subst 21856 21881 21857 21886 21887
subst 21856 21857 21272 21880 21888
refl 21845
law 21890
subst 21855 21844 21272 21889 21891
subst 21848 21849 21388 21854 21892
* 21384 1
+ 15539 7964
= 21894 21895
* 21524 1
+ 15565 59
= 21897 21898
all 21899
spec 80 14186 2460
spec 21900 446 21901
spec 21896 1 21902
subst 21843 21845 21388 21893 21903
refl 21840
law 21905
subst 21842 21835 21388 21904 21906
+ 1 21837
= 21838 21908
refl 21836
law 21910
subst 21909 55 1 15339 21911
subst 21839 21840 21389 21907 21912
* 21385 1
+ 55 21894
= 21914 21915
spec 5801 21381 5802
spec 21916 1 21917
subst 21834 21836 21389 21913 21918
= 21264 64
subst 21920 19584 21382 21580 21267
subst 21831 21832 21389 21919 21921
refl 21828
law 21923
subst 21830 20156 21389 21922 21924
+ 1 21264
= 21270 21926
= 21261 1
= 21261 5539
= 21260 1
= 21260 70
refl 21257
law 21932
subst 21931 19584 21382 21580 21933
subst 21930 21415 21282 21449 21934
refl 21258
law 21936
subst 21929 21257 21282 21935 21937
subst 21928 21307 21275 21339 21938
+ 21258 20156
refl 21940
law 21941
subst 21927 21258 21275 21939 21942
subst 21271 21828 21596 21925 21943
subst 21271 21596 21278 21827 21944
subst 21271 21278 21251 21595 21945
subst 21263 20156 17 21269 21946
subst 21256 21258 590 21259 21947
mp 21252 21253 21948
intro 21949
mp 21249 2460 21950
intro 21951
gen 21952
mp 21244 2460 21953
intro 21954
dne 21955
mp 21241 2460 21956
intro 21957
gen 21958
mp 543 21237 21959
intro 21960
dne 21961
mp 557 21231 21962
intro 21963
intro 21964
intro 21965
gen 21966
gen 21967
gen 21968
gen 21969
gen 21970
mp 567 21224 21971
intro 21972
* 741 2231
+ 112 21974
= 21975 1
* 1 6939
* 112 112
* 17 21978
* 1 21979
+ 5 6940
+ 21980 21981
+ 21977 21982
+ 14174 21983
+ 64 21984
* 5 2231
+ 21986 112
* 21987 636
+ 21988 17
= 1 21989
= 21989 1
+ 21980 6940
+ 21977 21992
+ 14174 21993
+ 64 21994
+ 21995 5
* 5 6956
* 127 127
* 112 21998
* 5 21999
+ 112 6956
+ 22000 22001
+ 21997 22002
+ 14216 22003
+ 7929 22004
+ 22005 17
= 22006 1
+ 21994 5
+ 64 22008
+ 22004 17
+ 7929 22010
= 22011 14914
= 22010 1
+ 21993 5
+ 14174 22014
+ 22003 17
+ 14216 22016
= 22017 14245
= 22016 1
+ 21992 5
+ 21977 22020
+ 22002 17
+ 21997 22022
+ 21997 1
= 22023 22024
= 22022 1
+ 6940 5
+ 21980 22027
+ 22001 17
+ 22000 22029
+ 22000 1
= 22030 22031
= 22029 1
+ 5 6939
+ 17 22034
+ 112 25
+ 17 113
= 22036 22037
spec 4004 5 4005
spec 22038 6939 22039
+ 17 14897
+ 6956 17
+ 112 22042
= 22043 113
+ 6956 1
= 22045 6958
spec 15 6939 2460
spec 22046 5 22047
refl 22041
law 22049
subst 22044 14897 22034 22048 22050
+ 22001 1
+ 112 22045
= 22052 22053
spec 4025 6939 4026
spec 22054 5 22055
subst 22033 22041 22035 22051 22056
subst 22033 22035 21981 22040 22057
refl 22028
law 22059
subst 22032 22027 21981 22058 22060
+ 22002 1
+ 22000 22052
= 22062 22063
* 446 446
* 127 22065
* 17 22066
+ 22067 5
+ 22068 1
+ 22067 8
= 22069 22070
all 22071
spec 23 21980 2460
spec 22072 6940 22073
spec 22064 5 22074
subst 22026 22028 21982 22061 22075
refl 22021
law 22077
subst 22025 22020 21982 22076 22078
+ 22003 1
+ 21997 22062
= 22080 22081
* 17 14186
+ 22083 5
+ 22084 1
+ 22083 8
= 22085 22086
all 22087
spec 23 21977 2460
spec 22088 21992 22089
spec 22082 5 22090
subst 22019 22021 21983 22079 22091
refl 22015
law 22093
subst 22018 22014 21983 22092 22094
+ 22004 1
+ 14216 22080
= 22096 22097
spec 14618 21993 14619
spec 22098 5 22099
subst 22013 22015 21984 22095 22100
refl 22009
law 22102
subst 22012 22008 21984 22101 22103
+ 22005 1
+ 7929 22096
= 22105 22106
spec 15792 21994 15793
spec 22107 5 22108
subst 22007 22009 21985 22104 22109
= 21989 42
= 21988 1
+ 21977 17
+ 64 22113
* 22114 4059
+ 21997 112
+ 7929 22116
* 22117 5585
= 22118 1
+ 64 14174
+ 22120 21993
+ 7929 14216
+ 22122 1
+ 7929 14245
= 22123 22124
spec 15792 14174 15793
spec 22125 21993 22126
* 64 4059
* 22113 4059
+ 22128 22129
* 7929 5585
* 22116 5585
+ 22131 22132
= 22133 1
+ 22120 22129
+ 22122 22132
= 22136 22123
= 22132 1
+ 21977 21980
+ 22139 6940
+ 21997 22000
+ 22141 1
+ 21997 22031
= 22142 22143
spec 22088 21980 22089
spec 22144 6940 22145
* 21977 4059
+ 22147 6950
* 21997 5585
+ 22149 6951
= 22150 1
+ 22139 6950
+ 22141 6951
= 22153 22142
refl 22152
law 22155
subst 22154 6950 6940 6974 22156
= 22150 7582
= 22149 1
* 21977 51
* 21977 112
+ 22160 22161
* 21997 51
* 21997 127
+ 22163 22164
= 22165 1
+ 21977 22161
+ 21997 22164
= 22168 22024
= 22164 1
* 6939 112
* 1 22171
* 6956 127
* 5 22173
= 22174 59
* 112 5209
= 8273 22176
spec 7970 112 7971
spec 22177 112 22178
refl 22172
law 22180
subst 22175 22171 21979 22179 22181
* 21997 1
* 5 8273
= 22183 22184
spec 85 6939 14709
spec 22185 112 22186
subst 22170 22172 21980 22182 22187
refl 22167
law 22189
subst 22169 22161 21980 22188 22190
+ 1 22164
= 22165 22192
spec 53 21977 2460
refl 22162
law 22195
subst 22193 22160 21977 22194 22196
subst 22166 22167 22139 22191 22197
* 21997 313
+ 22163 22183
= 22199 22200
* 22083 8
* 22083 5
* 22083 1
+ 22203 22204
= 22202 22205
all 22206
spec 74 21977 2460
spec 22207 51 22208
spec 22201 112 22209
subst 22159 22162 22139 22198 22210
refl 22148
law 22212
subst 22158 22147 22139 22211 22213
subst 22151 22152 22140 22157 22214
* 22116 1
+ 22183 335
= 22216 22217
* 22084 1
+ 22204 59
= 22219 22220
all 22221
spec 80 21977 2460
spec 22222 17 22223
spec 22218 4059 22224
subst 22138 22148 22140 22215 22225
subst 22138 22140 21993 22146 22226
refl 22135
law 22228
subst 22137 22129 21993 22227 22229
+ 1 22132
= 22133 22231
= 22131 1
* 64 51
+ 22234 14844
* 7929 51
+ 22236 14847
= 22237 1
+ 64 14844
+ 7929 14847
= 22240 14914
refl 22239
law 22242
subst 22241 14844 14174 14889 22243
+ 1 14847
= 22237 22245
spec 53 64 2460
refl 22235
law 22248
subst 22246 22234 64 22247 22249
subst 22238 22239 22120 22244 22250
* 7929 313
+ 22236 14885
= 22252 22253
spec 15755 51 15756
spec 22254 112 22255
subst 22233 22235 22120 22251 22256
refl 22130
law 22258
subst 22232 22128 22120 22257 22259
subst 22134 22135 22121 22230 22260
* 22117 1
+ 14885 22216
= 22262 22263
spec 14901 22113 14902
spec 22264 4059 22265
subst 22119 22130 22121 22261 22266
subst 22119 22121 21995 22127 22267
* 22114 380
* 22117 636
= 22270 22262
refl 22269
law 22272
subst 22271 380 4059 6992 22273
= 21988 7243
= 21987 1
+ 64 21977
+ 22277 17
+ 7929 21997
+ 22279 1
+ 7929 22024
= 22280 22281
spec 15792 21977 15793
spec 22282 17 22283
= 21987 4082
= 21986 1
* 1 22034
* 5 25
+ 7929 59
= 22288 22289
spec 73 5 21467
spec 22290 6939 22291
= 21986 59
= 2231 1
= 2231 42
refl 523
law 22296
subst 22295 430 6939 7038 22297
subst 22294 14897 22034 22048 22298
refl 526
law 22300
subst 22293 523 22034 22299 22301
subst 22286 22287 22277 22292 22302
refl 527
law 22304
subst 22285 526 22277 22303 22305
subst 22276 22278 22114 22284 22306
refl 528
law 22308
subst 22275 527 22114 22307 22309
subst 22112 22269 22115 22274 22310
subst 22112 22115 21995 22268 22311
refl 529
law 22313
subst 22111 528 21995 22312 22314
subst 21991 21996 21985 22110 22315
subst 21990 529 21985 22316 22314
+ 21980 22034
+ 21977 22318
+ 14174 22319
+ 64 22320
+ 17 22321
+ 17 6956
+ 22000 22323
+ 21997 22324
+ 14216 22325
+ 7929 22326
+ 112 22327
= 22328 1
+ 17 22320
+ 64 22330
+ 112 22326
+ 7929 22332
= 22333 14914
= 22332 1
+ 17 22319
+ 14174 22336
+ 112 22325
+ 14216 22338
= 22339 14245
= 22338 1
+ 17 22318
+ 21977 22342
+ 112 22324
+ 21997 22344
= 22345 22024
= 22344 1
+ 21980 22035
+ 112 22323
+ 22000 22349
= 22350 22031
refl 22348
law 22352
subst 22351 22035 21981 22040 22353
+ 112 22031
+ 22000 113
= 22355 22356
spec 4004 21980 4005
spec 22357 22034 22358
subst 22347 22348 21982 22354 22359
refl 22343
law 22361
subst 22346 22342 21982 22360 22362
+ 112 22024
+ 21997 113
= 22364 22365
spec 4004 21977 4005
spec 22366 22318 22367
subst 22341 22343 21983 22363 22368
refl 22337
law 22370
subst 22340 22336 21983 22369 22371
+ 112 14245
+ 14216 113
= 22373 22374
spec 4004 14174 4005
spec 22375 22319 22376
subst 22335 22337 21984 22372 22377
refl 22331
law 22379
subst 22334 22330 21984 22378 22380
+ 112 14914
+ 7929 113
= 22382 22383
spec 4004 64 4005
spec 22384 22320 22385
subst 22329 22331 21985 22381 22386
= 21975 113
= 21974 1
+ 1 6576
+ 51 22390
* 22391 22034
+ 5 14184
+ 51 22393
* 22394 22323
= 22395 1
+ 14174 22139
+ 64 22397
+ 22034 22398
+ 14216 22141
+ 7929 22400
+ 22323 22401
= 22402 1
+ 21980 6939
+ 21977 22404
+ 14174 22405
+ 64 22406
+ 5 22407
+ 22000 6956
+ 21997 22409
+ 14216 22410
+ 7929 22411
+ 17 22412
= 22413 1
+ 5 22406
+ 64 22415
+ 17 22411
+ 7929 22417
= 22418 14914
= 22417 1
+ 5 22405
+ 14174 22421
+ 17 22410
+ 14216 22423
= 22424 14245
= 22423 1
+ 5 22404
+ 21977 22427
+ 17 22409
+ 21997 22429
= 22430 22024
+ 17 22031
+ 22000 25
= 22432 22433
spec 21627 21980 21628
spec 22434 6939 22435
refl 22428
law 22437
subst 22431 22427 22318 22436 22438
+ 17 22024
+ 21997 25
= 22440 22441
spec 21627 21977 21628
spec 22442 22404 22443
subst 22426 22428 22319 22439 22444
refl 22422
law 22446
subst 22425 22421 22319 22445 22447
+ 17 14245
+ 14216 25
= 22449 22450
spec 21627 14174 21628
spec 22451 22405 22452
subst 22420 22422 22320 22448 22453
refl 22416
law 22455
subst 22419 22415 22320 22454 22456
+ 17 14914
+ 7929 25
= 22458 22459
spec 21627 64 21628
spec 22460 22406 22461
subst 22414 22416 22321 22457 22462
+ 6939 22398
+ 5 22464
+ 6956 22401
+ 17 22466
= 22467 25
= 22466 1
+ 6939 22397
+ 64 22470
+ 6956 22400
+ 7929 22472
= 22473 14914
= 22472 1
+ 6939 22139
+ 14174 22476
+ 6956 22141
+ 14216 22478
= 22479 14245
= 22478 1
+ 6939 21980
+ 21977 22482
+ 6956 22000
+ 21997 22484
= 22485 22024
spec 22046 21980 22047
refl 22483
law 22488
subst 22486 22482 22404 22487 22489
+ 6956 22024
+ 21997 22045
= 22491 22492
+ 14186 8
+ 14186 1
+ 5 22495
= 22494 22496
all 22497
spec 34 6939 2460
spec 22498 21977 22499
spec 22493 21980 22500
subst 22481 22483 22405 22490 22501
refl 22477
law 22503
subst 22480 22476 22405 22502 22504
+ 6956 14245
+ 14216 22045
= 22506 22507
spec 22498 14174 22499
spec 22508 22139 22509
subst 22475 22477 22406 22505 22510
refl 22471
law 22512
subst 22474 22470 22406 22511 22513
+ 6956 14914
+ 7929 22045
= 22515 22516
spec 22498 64 22499
spec 22517 22397 22518
subst 22469 22471 22407 22514 22519
refl 22465
law 22521
subst 22468 22464 22407 22520 22522
+ 22323 1
+ 17 22045
= 22524 22525
spec 7567 6939 7568
spec 22526 22398 22527
subst 22403 22465 22408 22523 22528
subst 22403 22408 22321 22463 22529
* 51 22034
* 22390 22034
+ 22531 22532
* 51 22323
* 22393 22323
+ 22534 22535
= 22536 1
+ 22034 22532
+ 22323 22535
= 22539 22524
= 22535 1
+ 14174 21980
+ 22277 22542
+ 14216 22000
+ 22279 22544
= 22545 1
+ 21977 22542
+ 64 22547
+ 21997 22544
+ 7929 22549
= 22550 14914
+ 21997 14245
+ 14216 22024
= 22552 22553
+ 22083 1
+ 5 22555
= 22086 22556
all 22557
spec 34 21977 2460
spec 22558 14174 22559
spec 22554 21980 22560
refl 22548
law 22562
subst 22551 22547 22397 22561 22563
spec 22282 22542 22283
subst 22546 22548 22398 22564 22565
* 6576 22034
+ 22287 22567
* 5 22323
* 14184 22323
+ 22569 22570
= 22571 1
+ 22277 22567
+ 22279 22570
= 22574 22280
= 22570 1
* 6576 5
* 6576 6939
+ 22577 22578
* 14184 17
* 14184 6956
+ 22580 22581
= 22582 1
+ 14174 22578
+ 14216 22581
= 22585 14245
= 22581 1
* 112 6939
* 1 22588
* 127 6956
* 5 22590
= 22591 59
= 22590 1
* 430 112
* 2230 127
= 22595 5806
refl 22594
law 22597
subst 22596 430 6939 7038 22598
= 1 22595
* 2230 1
* 127 335
= 22601 22602
spec 14664 17 14665
spec 22603 112 22604
subst 22600 22594 22588 22605 22598
subst 22593 22594 22171 22599 22606
subst 22593 22171 21979 22179 22607
refl 22589
law 22609
subst 22592 22588 21979 22608 22610
* 14184 1
* 5 5209
= 22612 22613
spec 85 112 14709
spec 22614 6939 22615
subst 22587 22589 21980 22611 22616
refl 22584
law 22618
subst 22586 22578 21980 22617 22619
+ 1 22581
= 22582 22621
= 22580 1
* 1 148
* 5 146
= 22625 59
refl 22624
law 22627
subst 22626 148 6945 10711 22628
spec 22614 5 22615
subst 22623 22624 14174 22629 22630
refl 22579
law 22632
subst 22622 22577 14174 22631 22633
subst 22583 22584 22542 22620 22634
* 14184 25
+ 22580 22612
= 22636 22637
* 7919 8
* 7919 5
* 7919 1
+ 22640 22641
= 22639 22642
all 22643
spec 74 6576 2460
spec 22644 5 22645
spec 22638 6939 22646
subst 22576 22579 22542 22635 22647
refl 22573
law 22649
subst 22575 22567 22542 22648 22650
+ 1 22570
= 22571 22652
refl 22568
law 22654
subst 22653 22287 22277 22292 22655
subst 22572 22573 22543 22651 22656
* 22393 1
+ 59 22612
= 22658 22659
spec 79 6576 7045
spec 22660 22034 22661
subst 22541 22568 22543 22657 22662
subst 22541 22543 22398 22566 22663
refl 22538
law 22665
subst 22540 22532 22398 22664 22666
+ 1 22535
= 22536 22668
= 22534 1
* 51 6939
+ 244 22671
* 51 6956
+ 7023 22673
= 22674 1
+ 5 22671
+ 17 22673
= 22677 25
spec 56 6939 2460
refl 22676
law 22680
subst 22678 22671 6939 22679 22681
+ 1 22673
= 22674 22683
refl 22672
law 22685
subst 22684 244 5 10860 22686
subst 22675 22676 22034 22682 22687
* 51 25
+ 7023 55
= 22689 22690
spec 14823 5 14824
spec 22691 6939 22692
subst 22670 22672 22034 22688 22693
refl 22533
law 22695
subst 22669 22531 22034 22694 22696
subst 22537 22538 22399 22667 22697
* 22394 1
+ 55 22658
= 22699 22700
spec 5801 22390 5802
spec 22701 22034 22702
subst 22396 22533 22399 22698 22703
subst 22396 22399 22321 22530 22704
* 22391 523
* 22394 2231
= 22707 22699
refl 22706
law 22709
subst 22708 523 22034 22299 22710
* 1 2231
= 21974 22712
= 741 1
+ 22390 51
+ 22393 51
= 22716 1
+ 51 6576
+ 1 22718
spec 7074 6576 7076
+ 6576 51
+ 1 22721
+ 14184 51
+ 5 22723
= 22724 8
+ 14184 1
+ 1 14184
= 22726 22727
spec 15 6576 2460
spec 22728 51 22729
refl 22722
law 22731
subst 22725 22721 22718 22730 22732
+ 22393 1
+ 5 22726
= 22734 22735
spec 22 6576 7086
spec 22736 51 22737
subst 22717 22722 22719 22733 22738
subst 22717 22719 22391 22720 22739
s 22390
= 1 22716
+ 22390 0
s 22743
+ 22393 0
s 22745
= 22746 193
add0 22390
law 22748
refl 22744
law 22750
subst 22747 22743 22390 22749 22751
addS 22390 0
law 22753
subst 22717 22744 22741 22752 22754
refl 22715
law 22756
subst 22742 22715 22741 22755 22757
= 741 193
= 643 1
* 4059 1
* 5585 5
= 22762 1
+ 55 335
+ 244 2240
= 22765 1
+ 1 335
+ 5 2240
= 22768 8
spec 7036 1 7037
refl 22767
law 22771
subst 22769 335 6576 22770 22772
+ 1 2240
= 22765 22774
refl 22764
law 22776
subst 22775 55 1 15339 22777
subst 22766 22767 22390 22773 22778
spec 10867 1 10868
subst 22763 22764 22390 22779 22780
= 643 64
refl 385
law 22783
subst 22782 380 4059 6992 22784
subst 22760 22761 22390 22781 22785
refl 522
law 22787
subst 22759 385 22390 22786 22788
subst 22714 22741 22715 22758 22789
subst 22714 22715 22391 22740 22790
refl 524
law 22792
subst 22713 522 22391 22791 22793
subst 22389 22706 22392 22711 22794
subst 22389 22392 22321 22705 22795
refl 525
law 22797
subst 22388 524 22321 22796 22798
subst 21976 22322 21985 22387 22799
subst 21976 21985 529 22317 22800
gen 22801
gen 22802
gen 22803
gen 22804
mp 534 21973 22805
intro 22806
imp 501 20840
all 22808
imp 22809 89
all 22810
imp 22811 89
imp 204 22812
all 22813
spec 22813 1 2460
spec 92 1 2460
mp 92 22815 22816
intro 22817
imp 384 20840
all 22819
imp 22820 89
all 22821
imp 22822 89
imp 234 22823
imp 22813 22824
all 22825
imp 1544 512
all 22827
imp 22828 89
all 22829
imp 22830 89
imp 97 22831
ind 22813
s 6439
* 22834 1
* 264 0
s 22836
= 22835 22837
imp 22838 89
all 22839
imp 22840 89
imp 1544 22841
all 22842
spec 22829 0 2460
spec 181 1 2460
imp 97 186
imp 262 22846
all 16384
spec 125 193 2460
spec 22848 0 22849
spec 22847 1 22850
mp 1544 22851 2460
mp 97 22852 6639
mp 180 22845 22853
intro 22854
dne 22855
intro 22856
gen 22857
mp 22843 22844 22858
intro 22859
intro 22860
mp 22832 22833 22861
spec 20115 5 20116
mp 102 22863 20118
mp 234 22864 2460
mp 204 2460 22865
* 19615 17
s 22867
= 20850 22868
imp 22869 89
all 22870
imp 22871 89
imp 6812 22872
all 22873
imp 22874 89
all 22875
imp 22876 89
* 462 5
= 22878 21024
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
all 22883
* 592 5
= 22885 21035
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 2263 22892
imp 5461 22893
imp 19613 22894
imp 5954 22895
imp 3684 19663
imp 326 22897
all 22898
* 760 5
s 21060
= 22900 22901
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 234 22908
imp 11262 22909
imp 22899 22910
imp 19659 22911
all 22912
= 313 597
imp 22914 89
all 22915
imp 22916 89
= 59 765
imp 22918 89
all 22919
imp 22920 89
imp 445 22921
imp 326 22922
all 22923
* 793 5
* 18946 1
s 22926
= 22925 22927
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
imp 234 22934
imp 457 22935
imp 22924 22936
imp 22917 22937
all 22938
all 22939
spec 478 112 2460
spec 22940 17 22941
spec 22913 17 22942
spec 22896 5 22943
mp 441 22944 2460
mp 453 22945 2460
mp 5457 22946 5498
mp 815 22947 2460
* 21164 17
s 22949
= 21192 22950
imp 22951 89
all 22952
imp 22953 89
imp 6827 22954
all 22955
imp 22956 89
all 22957
imp 22958 89
= 7 848
imp 22960 89
all 22961
imp 22962 89
* 19868 1
* 19899 17
s 22965
= 22964 22966
imp 22967 89
all 22968
imp 22969 89
imp 22963 22970
all 22971
imp 22972 89
all 22973
imp 22974 89
* 127 22950
+ 22976 17
* 21164 22977
s 22978
= 21192 22979
imp 22980 89
all 22981
imp 22982 89
imp 6827 22983
all 22984
* 17 21024
+ 22986 1
spec 22973 22987 2460
* 793 1
= 22989 5
imp 22990 89
all 22991
imp 22992 89
s 21264
* 20899 22994
* 112 22994
+ 22996 5
* 19615 22997
s 22998
= 1 22979
* 21164 1
s 23001
* 127 23002
+ 23003 1
* 21164 23004
s 23005
* 21166 23002
= 23006 23007
* 19899 1
s 23009
* 5 23010
+ 23011 1
* 19899 23012
s 23013
* 19899 5
s 23015
* 23016 23010
= 23014 23017
all 23018
spec 489 19615 2460
spec 23019 112 23020
spec 23008 5 23021
refl 22999
law 23023
subst 23000 22999 22995 23022 23024
imp 5901 89
* 21166 22950
= 21192 23027
imp 23028 89
all 23029
imp 23030 89
* 19899 446
s 23032
= 22989 23033
imp 23034 89
all 23035
imp 23036 89
* 23033 5
= 22989 23038
imp 23039 89
all 23040
imp 23041 89
imp 23037 23042
= 21116 17
imp 23044 89
all 23045
imp 23046 89
= 21116 69
imp 23048 89
all 23049
imp 23050 89
imp 23047 23051
all 23052
* 193 590
s 23054
spec 346 23055 2460
spec 23053 20899 23056
spec 23043 22994 23057
= 22964 23033
imp 23059 89
all 23060
imp 23061 89
imp 5958 23062
spec 23063 1 2460
spec 210 1 2460
spec 209 127 23065
spec 349 1 2460
spec 348 127 23067
mp 6827 23068 2460
mp 7754 23066 23069
mp 23026 23070 2460
mp 2239 23064 23071
mp 21196 23058 23072
mp 23031 2460 23073
intro 23074
* 19899 112
s 23076
* 23033 23077
= 22964 23078
imp 23079 89
all 23080
imp 23081 89
subst 6701 1 127 2460 6703
* 848 765
s 23084
* 23085 1
= 23086 5
imp 23087 89
all 23088
imp 23089 89
* 22994 20899
= 1 23027
* 21166 1
* 1 21166
= 23093 23094
spec 66 20899 2460
spec 23095 22994 23096
refl 22995
law 23098
subst 23092 22995 23091 23097 23099
* 18916 1
= 23101 22950
imp 23102 89
all 23103
imp 23104 89
= 23086 23077
imp 23106 89
all 23107
imp 23108 89
* 23077 5
= 23086 23110
imp 23111 89
all 23112
imp 23113 89
imp 23109 23114
* 1022 798
s 23116
* 23117 1
= 23118 17
imp 23119 89
all 23120
imp 23121 89
= 23118 69
imp 23123 89
all 23124
imp 23125 89
imp 23122 23126
all 23127
spec 346 18887 2460
spec 23128 22994 23129
spec 23115 20899 23130
* 18887 17
= 23132 22994
spec 23103 17 2460
mp 23133 23134 2460
intro 23135
mp 23105 23131 23136
subst 23090 23091 22995 23100 23137
subst 23082 127 1 23083 23138
mp 23031 2460 23139
intro 23140
mp 23026 23075 23141
intro 23142
dne 23143
subst 22993 22995 22999 23025 23144
intro 23145
gen 23146
mp 22985 22988 23147
intro 23148
mp 22975 2460 23149
intro 23150
gen 23151
mp 22881 2460 23152
intro 23153
dne 23154
mp 22959 2460 23155
intro 23156
gen 23157
mp 22884 22948 23158
intro 23159
dne 23160
mp 22877 2460 23161
intro 23162
gen 23163
mp 22811 22866 23164
intro 23165
dne 23166
intro 23167
intro 23168
gen 23169
mp 22826 22862 23170
mp 22814 22818 23171
intro 23172
intro 23173
gen 23174
gen 23175
mp 521 22807 23176
intro 23177
* 17 10668
+ 23179 5
* 112 23180
s 23181
= 23182 1
* 17 17
* 5 23184
* 1 23185
+ 6101 7929
+ 23186 23187
+ 51 23188
s 430
* 23190 10668
= 1 23191
= 23191 1
+ 51 7929
+ 51 6101
* 23194 23195
+ 51 6939
* 23197 10702
= 23198 1
+ 23186 7929
+ 23195 23200
* 5 21979
+ 23202 6939
+ 10702 23203
= 23204 1
+ 6101 23200
+ 51 23206
+ 6945 23203
+ 51 23208
= 23209 313
+ 23202 1
+ 6945 23211
+ 23202 6947
= 23212 23213
+ 7559 8
+ 5 7562
= 23215 23216
all 23217
spec 34 6101 2460
spec 23218 23186 23219
spec 23214 7929 23220
refl 23207
law 23222
subst 23210 23206 23188 23221 23223
+ 10702 1
+ 51 6947
= 23225 23226
spec 5594 6101 5595
spec 23227 23200 23228
subst 23205 23207 23189 23224 23229
* 51 23195
* 7929 23195
+ 23231 23232
* 51 10702
* 6939 10702
+ 23234 23235
= 23236 1
+ 23195 23232
+ 10702 23235
= 23239 23225
= 23235 1
+ 7929 23186
+ 1 6939
= 8295 23243
spec 15 7929 2460
spec 23244 23186 23245
* 7929 6101
+ 22236 23247
* 6939 51
* 6939 6945
+ 23249 23250
= 23251 1
+ 7929 23247
+ 6939 23250
= 23254 8295
= 23250 1
* 1 23184
* 5 23257
* 5 21978
* 17 23259
= 23260 1
* 64 23184
spec 14887 23184 14888
* 59 23184
* 69 21978
* 1 21978
= 23265 23266
refl 23264
law 23268
subst 23267 59 64 14924 23269
= 1 23265
spec 84 23184 14929
subst 23271 23264 23258 23272 23269
subst 23261 23264 23262 23270 23273
subst 23261 23262 23186 23263 23274
* 17 6101
* 5 23276
* 112 6945
* 17 23278
= 23279 70
= 23278 1
* 6101 17
* 6945 1
* 5 335
= 23283 23284
spec 85 17 14709
spec 23285 17 23286
* 70 17
* 148 112
= 23289 6576
refl 23288
law 23291
subst 23290 70 6101 7004 23292
= 1 23289
spec 7970 1 7971
spec 8011 17 23295
subst 23294 23288 23276 23296 23292
subst 23281 23288 23282 23293 23297
subst 23281 23282 23257 23287 23298
refl 23277
law 23300
subst 23280 23276 23257 23299 23301
spec 8261 6101 8262
subst 23256 23277 23258 23302 23303
subst 23256 23258 23186 23275 23304
refl 23253
law 23306
subst 23255 23247 23186 23305 23307
+ 1 23250
= 23251 23309
spec 53 7929 2460
refl 23248
law 23312
subst 23310 22236 7929 23311 23313
subst 23252 23253 23242 23308 23314
* 6939 313
+ 23249 8259
= 23316 23317
* 6956 8
* 6956 5
+ 23320 8273
= 23319 23321
all 23322
spec 74 7929 2460
spec 23323 51 23324
spec 23318 6101 23325
subst 23241 23248 23242 23315 23326
subst 23241 23242 23200 23246 23327
refl 23238
law 23329
subst 23240 23232 23200 23328 23330
+ 1 23235
= 23236 23332
= 23234 1
* 51 51
* 51 6101
+ 23335 23336
* 51 6945
+ 23335 23338
= 23339 1
+ 51 23336
+ 51 23338
= 23342 313
spec 56 6101 2460
refl 23341
law 23345
subst 23343 23336 6101 23344 23346
+ 1 23338
= 23339 23348
spec 56 51 2460
refl 23337
law 23351
subst 23349 23335 51 23350 23352
subst 23340 23341 23195 23347 23353
* 51 313
+ 23335 55
= 23355 23356
spec 14823 51 14824
spec 23357 6101 23358
subst 23334 23337 23195 23354 23359
refl 23233
law 23361
subst 23333 23231 23195 23360 23362
subst 23237 23238 23201 23331 23363
* 23197 1
+ 55 8259
= 23365 23366
spec 5801 7929 5802
spec 23367 23195 23368
subst 23199 23233 23201 23364 23369
subst 23199 23201 23189 23230 23370
* 23194 480
* 23197 10668
= 23373 23365
= 10668 1
+ 6101 51
+ 1 6945
= 6947 23377
spec 15 6101 2460
spec 23378 51 23379
s 6101
= 1 10705
= 10705 1
+ 6101 0
s 23384
= 10722 193
add0 6101
law 23387
refl 23385
law 23389
subst 23386 23384 6101 23388 23390
addS 6101 0
law 23392
subst 23383 23385 23381 23391 23393
refl 23376
law 23395
subst 23382 23376 23381 23394 23396
= 10668 193
refl 480
law 23399
subst 23398 70 6101 7004 23400
subst 23375 23381 23376 23397 23401
subst 23375 23376 23195 23380 23402
refl 23372
law 23404
subst 23374 480 23195 23403 23405
* 1 10668
= 23191 23407
= 23190 1
+ 7929 51
spec 23244 51 23245
s 7929
+ 6939 51
= 1 23413
= 23413 1
+ 7929 0
s 23416
+ 6939 0
s 23418
= 23419 193
add0 7929
law 23421
refl 23417
law 23423
subst 23420 23416 7929 23422 23424
addS 7929 0
law 23426
subst 23415 23417 23412 23425 23427
refl 23410
law 23429
subst 23414 23410 23412 23428 23430
= 23190 193
refl 485
law 23433
subst 23432 69 7929 8139 23434
subst 23409 23412 23410 23431 23435
subst 23409 23410 23194 23411 23436
refl 486
law 23438
subst 23408 485 23194 23437 23439
subst 23193 23372 23196 23406 23440
subst 23193 23196 23189 23371 23441
subst 23192 486 23189 23442 23439
+ 23188 51
+ 6945 6939
+ 23202 23445
+ 23446 51
= 23447 1
+ 51 23187
+ 23186 23449
+ 23202 313
+ 51 23211
= 23451 23452
* 17 21999
+ 23454 8
+ 23454 1
+ 5 23456
= 23455 23457
all 23458
spec 34 23186 2460
spec 23459 51 23460
spec 23453 23187 23461
+ 23187 51
+ 23186 23463
+ 23445 51
+ 23202 23465
= 23466 23211
= 23465 1
+ 6101 23194
+ 6945 313
= 23470 23226
spec 23218 51 23219
spec 23471 7929 23472
+ 6101 23410
+ 6945 23413
= 23475 6947
refl 23474
law 23477
subst 23476 23410 23194 23411 23478
+ 23445 1
+ 6945 8295
= 23480 23481
+ 7559 5
+ 23483 1
= 23484 23215
all 23485
spec 23 6101 2460
spec 23486 7929 23487
spec 23482 51 23488
subst 23468 23474 23469 23479 23489
subst 23468 23469 23449 23473 23490
refl 23464
law 23492
subst 23467 23463 23449 23491 23493
+ 23446 1
+ 23202 23480
= 23495 23496
+ 23454 5
+ 23498 1
= 23499 23455
all 23500
spec 23 23186 2460
spec 23501 23187 23502
spec 23497 51 23503
subst 23448 23464 23450 23494 23504
subst 23448 23450 23189 23462 23505
s 23188
= 1 23447
+ 23188 0
s 23509
+ 23446 0
s 23511
= 23512 193
add0 23188
law 23514
refl 23510
law 23516
subst 23513 23509 23188 23515 23517
addS 23188 0
law 23519
subst 23448 23510 23507 23518 23520
refl 23444
law 23522
subst 23508 23444 23507 23521 23523
= 23182 193
= 23181 1
* 1 7929
+ 23527 5
+ 1 23528
* 17 23529
* 5 6939
+ 23531 17
+ 5 23532
* 112 23533
= 23534 1
* 17 23528
+ 70 23536
* 112 23532
+ 148 23538
= 23539 1
+ 6101 23536
+ 6945 23538
= 23542 6947
= 23538 1
* 17 23527
+ 23545 69
* 112 23531
+ 23547 430
= 23548 1
+ 23186 69
+ 23202 430
= 23551 23211
refl 23550
law 23553
subst 23552 69 7929 8139 23554
+ 1 430
= 23548 23556
= 23547 1
* 17 7929
* 1 23559
* 5 22588
= 23561 59
= 22588 1
* 7929 17
spec 8261 17 8262
* 69 17
= 22594 6576
refl 23566
law 23568
subst 23567 69 7929 8139 23569
= 1 22594
spec 8312 17 8313
subst 23571 23566 23559 23572 23569
subst 23563 23566 23564 23570 23573
subst 23563 23564 23185 23565 23574
refl 23560
law 23576
subst 23562 23559 23185 23575 23577
* 6101 7929
spec 23285 7929 23286
* 70 7929
* 148 6939
= 23582 21977
refl 23581
law 23584
subst 23583 70 6101 7004 23585
= 1 23582
spec 8011 7929 23295
subst 23587 23581 23545 23588 23585
subst 23558 23581 23579 23586 23589
subst 23558 23579 23560 23580 23590
subst 23558 23560 23186 23578 23591
refl 23546
law 23593
subst 23557 23545 23186 23592 23594
subst 23549 23550 23200 23555 23595
+ 23531 1
* 112 23597
+ 23547 335
= 23598 23599
spec 6970 23527 6971
spec 23600 5 23601
subst 23544 23546 23200 23596 23602
refl 23541
law 23604
subst 23543 23536 23200 23603 23605
+ 1 23538
= 23539 23607
refl 23537
law 23609
subst 23608 70 6101 7004 23610
subst 23540 23541 23206 23606 23611
spec 6970 1 6971
spec 7599 23528 23613
subst 23535 23537 23206 23612 23614
subst 23535 23206 23188 23221 23615
= 23181 335
= 23180 1
+ 23528 1
+ 23532 5
= 23620 1
+ 23527 13
+ 23531 8
+ 5 23597
= 23623 23624
* 17 6956
+ 23626 8
+ 23626 1
+ 5 23628
= 23627 23629
all 23630
spec 34 23527 2460
spec 23631 1 23632
spec 23625 5 23633
+ 23527 8
+ 23531 18
= 23636 23597
refl 23635
law 23638
subst 23637 8 13 21585 23639
+ 23532 1
+ 23531 25
= 23641 23642
+ 23626 5
+ 23644 1
= 23645 23627
all 23646
spec 23 23527 2460
spec 23647 5 23648
spec 23643 1 23649
subst 23621 23635 23622 23640 23650
subst 23621 23622 23529 23634 23651
= 23180 13
= 23179 1
* 5 23195
* 17 10702
= 23656 1
+ 5 23527
spec 20814 23527 20815
* 5 6101
+ 7585 23660
* 17 6945
+ 6953 23662
= 23663 1
+ 5 23660
+ 17 23662
= 23666 25
= 23662 1
* 64 17
spec 14887 17 14888
* 59 17
* 69 112
= 23672 6576
refl 23671
law 23674
subst 23673 59 64 14924 23675
= 1 23672
spec 84 17 14929
subst 23677 23671 23660 23678 23675
subst 23668 23671 23669 23676 23679
subst 23668 23669 23527 23670 23680
refl 23665
law 23682
subst 23667 23660 23527 23681 23683
+ 1 23662
= 23663 23685
refl 23661
law 23687
subst 23686 7585 5 7590 23688
subst 23664 23665 23658 23684 23689
spec 7596 6101 7602
subst 23657 23661 23658 23690 23691
subst 23657 23658 23528 23659 23692
= 23179 70
refl 481
law 23695
subst 23694 480 23195 23403 23696
subst 23654 23655 23528 23693 23697
refl 482
law 23699
subst 23653 481 23528 23698 23700
subst 23618 23619 23529 23652 23701
refl 483
law 23703
subst 23617 482 23529 23702 23704
subst 23526 23530 23188 23616 23705
refl 484
law 23707
subst 23525 483 23188 23706 23708
subst 23183 23507 23444 23524 23709
subst 23183 23444 23189 23506 23710
subst 23183 23189 486 23443 23711
gen 23712
gen 23713
gen 23714
mp 490 23178 23715
intro 23716
* 18282 5
* 18887 1
s 23719
= 23718 23720
imp 23721 89
all 23722
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
= 58 446
imp 23728 89
all 23729
spec 19612 193 2460
spec 317 1 2460
mp 317 23731 23732
imp 710 186
imp 6135 23734
spec 22848 17 22849
spec 23735 112 23736
+ 193 5
= 23738 17
spec 499 5 2460
+ 6 17
= 23741 1
+ 51 13
+ 168 5
= 1 23744
= 23744 1
+ 4057 5
= 23747 1
+ 51 18
= 23749 313
refl 5592
law 23751
subst 23750 8 13 21585 23752
+ 4057 1
+ 51 25
= 23754 23755
spec 5594 5 5595
spec 23756 1 23757
subst 23748 5592 23743 23753 23758
= 23744 13
= 168 1
+ 5 51
spec 20814 51 20815
= 1 4081
= 4081 1
s 10972
= 4090 193
refl 23766
law 23768
subst 23767 10972 5 12716 23769
addS 5 0
law 23771
subst 23765 23766 6 23770 23772
refl 23762
law 23774
subst 23764 23762 6 23773 23775
subst 23761 23762 5590 23763 23776
refl 7
law 23778
subst 23760 6 5590 23777 23779
subst 23746 5591 23743 23759 23780
subst 23745 7 23743 23781 23779
+ 313 5
spec 5594 1 5595
spec 5593 5 23784
= 23741 42
= 6 1
spec 15 1 2460
spec 14 51 23788
= 1 23762
= 23762 1
s 10964
= 23766 193
refl 23792
law 23794
subst 23793 10964 1 10979 23795
addS 1 0
law 23797
subst 23791 23792 193 23796 23798
refl 10709
law 23800
subst 23790 10709 193 23799 23801
subst 23787 10709 313 23789 23802
refl 23738
law 23804
subst 23786 193 313 23803 23805
subst 23742 23783 23743 23785 23806
subst 23742 23743 7 23782 23807
subst 23742 7 17 2460 23808
mp 23739 23740 23809
intro 23810
mp 501 23737 23811
mp 1311 23812 2460
mp 2263 23733 23813
* 19754 5
s 23101
= 23815 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
* 18282 1
* 18281 18281
* 18281 23825
s 23826
= 23824 23827
imp 23828 89
all 23829
= 313 18281
imp 23831 89
all 23832
imp 23833 89
spec 428 458 2460
spec 17288 446 17289
mp 6373 23836 17291
mp 19659 23837 2460
mp 23834 23835 23838
* 638 765
s 23840
* 23841 5
s 23086
= 23842 23843
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
* 636 19753
* 6915 23851
+ 23852 5
* 19754 23853
= 23854 23816
imp 23855 89
all 23856
imp 23857 89
* 380 18281
* 2088 23859
+ 23860 1
spec 23848 23861 2460
* 18282 23861
* 18887 23860
s 23864
= 23863 23865
spec 23856 23860 2460
= 23854 1
* 18282 23860
+ 23869 23824
* 19754 23852
+ 23871 23815
= 23872 1
+ 23869 23827
* 19753 19753
* 19753 23875
s 23876
+ 23871 23877
= 23878 1
* 591 23860
s 23880
+ 23869 23881
* 18825 23852
s 23883
+ 23871 23884
= 23885 1
+ 18282 591
* 23887 23860
s 23888
+ 19754 18825
* 23890 23852
s 23891
* 1 23852
s 23893
= 23892 23894
= 1 18916
= 18916 1
+ 380 168
* 23898 590
s 23899
+ 636 380
* 23901 597
s 23902
= 23903 1
+ 18281 591
s 23905
= 1 23890
+ 19754 1
+ 19753 1
s 23909
= 23908 23910
spec 11 18281 2460
spec 23911 591 23912
refl 23887
law 23914
subst 23907 23887 23906 23913 23915
= 23903 193
* 23901 1
+ 646 385
= 23918 23919
+ 638 5
* 23921 1
+ 12829 59
= 23922 23923
all 23924
spec 80 380 2460
spec 23925 168 23926
spec 23920 590 23927
refl 23900
law 23929
subst 23917 23899 23905 23928 23930
subst 23904 23906 23887 23916 23931
s 10123
= 18916 23933
s 1628
= 1 23901
addS 380 17
law 23937
refl 23898
law 23939
subst 23936 23898 23935 23938 23940
= 638 193
+ 636 112
= 1 23943
refl 1628
law 23945
subst 23944 1628 127 2460 23946
refl 636
law 23948
subst 23942 127 1628 23947 23949
subst 5599 23935 23898 23941 23950
refl 18887
law 23952
subst 23934 636 23898 23951 23953
subst 23897 23900 23887 23932 23954
subst 23896 18887 23887 23955 23953
refl 23889
law 23957
subst 23895 23887 18887 23956 23958
+ 23869 23880
s 23960
+ 23871 23883
s 23962
= 23963 193
= 1 23891
* 23890 1
* 19754 1
* 18825 1
+ 23967 23968
= 23966 23969
+ 23841 5
* 23971 1
* 23841 1
+ 23973 59
= 23972 23974
all 23975
spec 80 18282 2460
spec 23976 591 23977
spec 23970 23860 23978
refl 23888
law 23980
subst 23965 23888 23960 23979 23981
refl 23961
law 23983
subst 23964 23960 23888 23982 23984
addS 23869 23880
law 23986
subst 23886 23961 23889 23985 23987
subst 23886 23889 23865 23959 23988
+ 23871 193
= 23878 23990
= 1 23883
= 23883 1
* 168 2088
* 590 23859
* 23994 23995
* 597 23851
* 1 23997
= 23998 23876
* 380 6915
= 1 24000
= 24000 1
* 380 278
* 636 18055
= 24004 646
refl 24003
law 24006
subst 24005 278 590 2460 24007
+ 23531 6945
+ 7929 24009
+ 5 24010
= 1 24004
= 24004 1
+ 5 7929
* 4059 24014
* 5585 6940
= 24016 1
+ 24014 24009
+ 6940 1
+ 17 8295
= 24019 24020
spec 7567 7929 7568
spec 24021 24009 24022
* 51 24014
* 112 24014
+ 24024 24025
* 51 6940
* 127 6940
+ 24027 24028
= 24029 1
+ 24014 24025
+ 6940 24028
= 24032 24019
= 24028 1
+ 6945 23531
spec 10706 23531 10707
* 112 7929
+ 148 24037
* 127 6939
+ 146 24039
= 24040 1
+ 6945 24037
+ 7559 24039
= 24043 7562
= 24039 1
* 5 430
* 17 2230
= 24047 70
refl 24046
law 24049
subst 24048 430 6939 7038 24050
* 6945 17
* 7559 1
* 17 5209
= 24053 24054
spec 8012 112 8013
spec 24055 17 24056
* 148 17
* 146 112
= 24059 6576
refl 24058
law 24061
subst 24060 148 6945 10711 24062
= 1 24059
* 146 1
* 127 70
= 24065 24066
spec 14664 5 14665
spec 24067 17 24068
subst 24064 24058 24037 24069 24062
subst 24045 24058 24052 24063 24070
subst 24045 24052 24046 24057 24071
subst 24045 24046 23531 24051 24072
refl 24042
law 24074
subst 24044 24037 23531 24073 24075
+ 1 24039
= 24040 24077
refl 24038
law 24079
subst 24078 148 6945 10711 24080
subst 24041 24042 24035 24076 24081
* 127 25
+ 146 5209
= 24083 24084
* 446 8
+ 4894 5972
= 24086 24087
all 24088
spec 74 112 2460
spec 24089 5 24090
spec 24085 7929 24091
subst 24034 24038 24035 24082 24092
subst 24034 24035 24009 24036 24093
refl 24031
law 24095
subst 24033 24025 24009 24094 24096
+ 1 24028
= 24029 24098
= 24027 1
* 51 7929
+ 244 24101
+ 7023 22671
= 24103 1
+ 5 24101
+ 17 22671
= 24106 25
spec 56 7929 2460
refl 24105
law 24109
subst 24107 24101 7929 24108 24110
+ 1 22671
= 24103 24112
refl 24102
law 24114
subst 24113 244 5 10860 24115
subst 24104 24105 24014 24111 24116
spec 22691 7929 22692
subst 24100 24102 24014 24117 24118
refl 24026
law 24120
subst 24099 24024 24014 24119 24121
subst 24030 24031 24018 24097 24122
spec 10867 24014 10868
subst 24017 24026 24018 24123 24124
subst 24017 24018 24011 24023 24125
* 4059 278
* 5585 18055
= 24128 10865
= 18055 1
* 4057 5
* 4059 17
= 24132 1
+ 244 69
+ 7023 430
= 24135 1
+ 5 69
+ 17 430
= 24138 25
refl 24137
law 24140
subst 24139 69 7929 8139 24141
= 24135 23556
refl 24134
law 24144
subst 24143 244 5 10860 24145
subst 24136 24137 24014 24142 24146
= 22761 22764
spec 5801 17 5802
spec 24148 5 24149
subst 24133 24134 24014 24147 24150
= 18055 6101
refl 278
law 24153
subst 24152 168 4057 4104 24154
subst 24130 24131 24014 24151 24155
refl 24127
law 24157
subst 24129 278 24014 24156 24158
* 1 18055
= 24004 24160
subst 24161 380 4059 6992 24007
subst 24013 24127 24015 24159 24162
subst 24013 24015 24011 24126 24163
subst 24012 24003 24011 24164 24007
* 4057 7557
* 4059 7560
= 24167 1
+ 7929 23531
+ 7557 24169
+ 6939 23626
+ 7560 24171
= 24172 1
+ 6945 24169
+ 5 24174
+ 7559 24171
+ 17 24176
= 24177 25
= 24176 1
+ 7929 24035
+ 7559 23626
+ 6939 24181
= 24182 8295
refl 24180
law 24184
subst 24183 24035 24009 24036 24185
+ 7559 8295
+ 6939 7562
= 24187 24188
+ 14175 8
+ 14175 1
+ 5 24191
= 24190 24192
all 24193
spec 34 6945 2460
spec 24194 7929 24195
spec 24189 23531 24196
subst 24179 24180 24010 24186 24197
refl 24175
law 24199
subst 24178 24174 24010 24198 24200
spec 7564 24169 7569
subst 24173 24175 24011 24201 24202
* 51 7557
* 17 7557
+ 24204 24205
* 51 7560
* 112 7560
+ 24207 24208
= 24209 1
+ 7557 24205
+ 7560 24208
= 24212 7561
= 24208 1
+ 69 23662
* 112 7559
+ 430 24216
= 24217 1
+ 7929 23662
+ 6939 24216
= 24220 8295
= 24216 1
* 7929 112
spec 8261 112 8262
* 430 127
= 24225 5806
refl 23672
law 24227
subst 24226 69 7929 8139 24228
= 1 24225
spec 8312 112 8313
subst 24230 23672 23662 24231 24228
subst 24222 23672 24223 24229 24232
subst 24222 24223 23531 24224 24233
refl 24219
law 24235
subst 24221 23662 23531 24234 24236
+ 1 24216
= 24217 24238
refl 24215
law 24240
subst 24239 69 7929 8139 24241
subst 24218 24219 24169 24237 24242
* 112 25
+ 430 335
= 24244 24245
spec 6970 5 6971
spec 24246 6945 24247
subst 24214 24215 24169 24243 24248
refl 24211
law 24250
subst 24213 24205 24169 24249 24251
+ 1 24208
= 24209 24253
= 24207 1
+ 244 23338
* 51 7559
+ 7023 24257
= 24258 1
+ 5 23338
+ 17 24257
= 24261 25
spec 56 6945 2460
refl 24260
law 24264
subst 24262 23338 6945 24263 24265
+ 1 24257
= 24258 24267
refl 24256
law 24269
subst 24268 244 5 10860 24270
subst 24259 24260 7557 24266 24271
spec 22691 6945 22692
subst 24255 24256 7557 24272 24273
refl 24206
law 24275
subst 24254 24204 7557 24274 24276
subst 24210 24211 24170 24252 24277
spec 24148 7557 24149
subst 24168 24206 24170 24278 24279
subst 24168 24170 24011 24203 24280
* 4057 2088
* 4059 6915
= 24283 22761
refl 24282
law 24285
subst 24284 2088 7557 10875 24286
* 1 6915
= 24000 24288
refl 23994
law 24290
subst 24289 168 4057 4104 24291
subst 24002 24282 24166 24287 24292
subst 24002 24166 24011 24281 24293
subst 24002 24011 24003 24165 24294
subst 24002 24003 18281 24008 24295
subst 24001 23994 18281 24296 24291
* 19753 1
= 24298 23876
= 1 23997
= 23997 1
* 590 380
* 24302 18281
* 597 636
* 24304 19753
* 1 19753
= 24305 24306
spec 10271 380 10272
refl 24303
law 24309
subst 24307 24302 18281 24308 24310
= 1 24305
* 24304 1
* 597 646
= 24313 24314
spec 10284 380 10285
spec 24315 18281 24316
subst 24312 24303 23995 24317 24310
subst 24301 24303 23825 24311 24318
refl 23995
law 24320
subst 24300 23995 23825 24319 24321
refl 23826
law 24323
subst 24299 23825 23995 24322 24324
subst 23999 18281 23994 24297 24325
* 6915 1
* 18825 24327
* 24000 8128
= 24328 24329
* 18871 59
* 643 8044
= 24331 24332
all 24333
* 13468 59
* 952 70
= 24335 24336
all 24337
all 24338
spec 436 168 2460
spec 24339 590 24340
spec 24334 2088 24341
spec 24330 23859 24342
subst 23993 23996 23826 24326 24343
refl 23880
law 24345
subst 23992 23880 23826 24344 24346
refl 23874
law 24348
subst 23991 23826 23880 24347 24349
subst 23879 23882 23865 23989 24350
+ 23871 1
= 23872 24352
refl 23870
law 24354
subst 24353 23824 23827 2460 24355
subst 23873 23874 23865 24351 24356
+ 23852 1
* 19754 24358
+ 23871 23967
= 24359 24360
* 23841 8
+ 23842 23973
= 24362 24363
all 24364
spec 74 18282 2460
spec 24365 23860 24366
spec 24361 1 24367
subst 23868 23870 23865 24357 24368
mp 23866 23867 24369
intro 24370
mp 23858 23862 24371
intro 24372
mp 23850 2460 24373
intro 24374
gen 24375
mp 23830 23839 24376
intro 24377
dne 24378
mp 23823 2460 24379
intro 24380
gen 24381
mp 23730 23814 24382
intro 24383
dne 24384
mp 23727 2460 24385
intro 24386
gen 24387
mp 233 2460 24388
intro 24389
dne 24390
intro 24391
intro 24392
intro 24393
intro 24394
gen 24395
gen 24396
gen 24397
gen 24398
mp 479 23717 24399
intro 24400
* 2230 69
= 24402 1
* 112 83
* 112 69
* 127 24405
= 24406 1
* 112 14886
* 146 148
= 1 24409
spec 24067 70 24068
refl 432
law 24412
subst 24410 432 24408 24411 24413
= 24406 5209
= 24405 1
* 17 148
= 1 24417
= 24417 1
= 24417 70
refl 14886
law 24421
subst 24420 70 6101 7004 24422
subst 24419 23660 23527 23681 24423
subst 24418 14886 23527 24424 24422
* 17 64
= 24037 1
* 1 69
= 24046 59
refl 24428
law 24430
subst 24429 69 7929 8139 24431
* 6101 5
spec 23285 5 23286
* 70 5
= 24058 6101
refl 24435
law 24437
subst 24436 70 6101 7004 24438
= 1 24058
spec 8011 5 23295
subst 24440 24435 24426 24441 24438
subst 24427 24435 24433 24439 24442
subst 24427 24433 24428 24434 24443
subst 24427 24428 23527 24432 24444
= 24405 335
refl 83
law 24447
subst 24446 59 64 14924 24448
subst 24416 24426 23527 24445 24449
subst 24416 23527 14886 24425 24450
refl 24404
law 24452
subst 24415 83 14886 24451 24453
subst 24407 24408 432 24414 24454
spec 22603 59 22604
subst 24403 24404 432 24455 24456
gen 24457
gen 24458
gen 24459
gen 24460
mp 437 24401 24461
intro 24462
* 17 23184
s 24464
= 979 24465
imp 24466 89
all 24467
imp 24468 89
s 59
* 6 24470
= 24471 423
spec 24467 24470 2460
s 64
* 193 24474
* 1 1
* 1 24476
s 24477
= 24475 24478
* 6 5
s 24480
* 18513 24481
= 24482 1
+ 24476 24477
+ 24476 24484
+ 24476 24485
+ 1 24486
+ 1 24487
+ 1 24488
+ 51 24489
+ 51 24490
* 193 193
* 193 24492
s 24493
* 6 6
* 6 24495
s 24496
= 1 24497
= 24497 1
+ 24490 51
+ 421 422
+ 421 24501
+ 421 24502
+ 5 24503
+ 5 24504
+ 5 24505
+ 51 24506
+ 24507 51
= 24508 1
+ 24489 51
+ 51 24510
+ 24506 51
+ 51 24512
= 24513 313
= 24512 1
+ 51 24488
+ 1 24516
spec 7074 24488 7076
+ 24488 51
+ 1 24519
+ 24505 51
+ 5 24521
= 24522 8
= 24521 1
+ 51 24487
+ 1 24525
spec 7074 24487 7076
+ 24487 51
+ 1 24528
+ 24504 51
+ 5 24530
= 24531 8
= 24530 1
+ 51 24486
+ 1 24534
spec 7074 24486 7076
+ 24486 51
+ 1 24537
+ 24503 51
+ 5 24539
= 24540 8
= 24539 1
+ 51 24485
+ 24476 24543
+ 421 313
+ 421 1
+ 51 24546
= 24545 24547
+ 23184 8
+ 23184 1
+ 5 24550
= 24549 24551
all 24552
spec 34 24476 2460
spec 24553 51 24554
spec 24548 24485 24555
+ 24485 51
+ 24476 24557
+ 24502 51
+ 421 24559
= 24560 24546
= 24559 1
+ 51 24484
+ 24476 24563
spec 24548 24484 24555
+ 24484 51
+ 24476 24566
+ 24501 51
+ 421 24568
= 24569 24546
= 24568 1
+ 51 24477
+ 24476 24572
spec 24548 24477 24555
+ 24477 51
+ 24476 24575
+ 422 51
+ 421 24577
= 24578 24546
+ 422 1
+ 1 422
= 24580 24581
spec 15 24477 2460
spec 24582 51 24583
refl 24576
law 24585
subst 24579 24575 24572 24584 24586
+ 24501 1
+ 421 24580
= 24588 24589
+ 23184 5
+ 24591 1
= 24592 24549
all 24593
spec 23 24476 2460
spec 24594 24477 24595
spec 24590 51 24596
subst 24571 24576 24573 24587 24597
subst 24571 24573 24563 24574 24598
refl 24567
law 24600
subst 24570 24566 24563 24599 24601
+ 24502 1
+ 421 24588
= 24603 24604
spec 24594 24484 24595
spec 24605 51 24606
subst 24562 24567 24564 24602 24607
subst 24562 24564 24543 24565 24608
refl 24558
law 24610
subst 24561 24557 24543 24609 24611
+ 24503 1
+ 421 24603
= 24613 24614
spec 24594 24485 24595
spec 24615 51 24616
subst 24542 24558 24544 24612 24617
subst 24542 24544 24534 24556 24618
refl 24538
law 24620
subst 24541 24537 24534 24619 24621
+ 24504 1
+ 5 24613
= 24623 24624
spec 22 24486 7086
spec 24625 51 24626
subst 24533 24538 24535 24622 24627
subst 24533 24535 24525 24536 24628
refl 24529
law 24630
subst 24532 24528 24525 24629 24631
+ 24505 1
+ 5 24623
= 24633 24634
spec 22 24487 7086
spec 24635 51 24636
subst 24524 24529 24526 24632 24637
subst 24524 24526 24516 24527 24638
refl 24520
law 24640
subst 24523 24519 24516 24639 24641
+ 24506 1
+ 5 24633
= 24643 24644
spec 22 24488 7086
spec 24645 51 24646
subst 24515 24520 24517 24642 24647
subst 24515 24517 24490 24518 24648
refl 24511
law 24650
subst 24514 24510 24490 24649 24651
+ 24507 1
+ 51 24643
= 24653 24654
spec 5594 24489 5595
spec 24655 51 24656
subst 24509 24511 24491 24652 24657
s 24490
= 1 24508
+ 24490 0
s 24661
+ 24507 0
s 24663
= 24664 193
add0 24490
law 24666
refl 24662
law 24668
subst 24665 24661 24490 24667 24669
addS 24490 0
law 24671
subst 24509 24662 24659 24670 24672
refl 24500
law 24674
subst 24660 24500 24659 24673 24675
= 24497 193
= 24496 1
+ 1 24476
+ 1 24679
+ 51 24680
* 313 24681
+ 5 421
+ 5 24683
+ 51 24684
* 5590 24685
= 24686 1
+ 1 24485
+ 24681 24688
+ 5 24502
+ 24685 24690
= 24691 1
+ 24680 24688
+ 51 24693
+ 24684 24690
+ 51 24695
= 24696 313
= 24695 1
+ 24679 24688
+ 1 24699
+ 24683 24690
+ 5 24701
= 24702 8
= 24701 1
+ 24476 24688
+ 1 24705
+ 421 24690
+ 5 24707
= 24708 8
+ 421 8
+ 5 24546
= 24710 24711
spec 24553 1 24554
spec 24712 24485 24713
refl 24706
law 24715
subst 24709 24705 24487 24714 24716
+ 24683 1
= 24718 24711
spec 22 24476 7086
spec 24719 24688 24720
subst 24704 24706 24488 24717 24721
refl 24700
law 24723
subst 24703 24699 24488 24722 24724
+ 24684 1
+ 5 24718
= 24726 24727
spec 22 24679 7086
spec 24728 24688 24729
subst 24698 24700 24489 24725 24730
refl 24694
law 24732
subst 24697 24693 24489 24731 24733
+ 24685 1
+ 51 24726
= 24735 24736
spec 5594 24680 5595
spec 24737 24688 24738
subst 24692 24694 24490 24734 24739
* 51 24681
* 1 24681
+ 24741 24742
* 51 24685
* 5 24685
+ 24744 24745
= 24746 1
+ 24681 24742
+ 24685 24745
= 24749 24735
= 24745 1
* 1 24680
+ 52 24752
* 5 24684
+ 7585 24754
= 24755 1
+ 1 24752
+ 5 24754
= 24758 8
= 24754 1
* 1 24679
+ 24476 24761
* 5 24683
+ 421 24763
= 24764 24546
* 5 8
+ 421 59
= 24766 24767
spec 73 1 21467
spec 24768 24476 24769
refl 24762
law 24771
subst 24765 24761 24484 24770 24772
spec 24768 24679 24769
subst 24760 24762 24485 24773 24774
refl 24757
law 24776
subst 24759 24752 24485 24775 24777
+ 1 24754
= 24755 24779
refl 24753
law 24781
subst 24780 52 1 12723 24782
subst 24756 24757 24688 24778 24783
spec 21481 24680 21482
subst 24751 24753 24688 24784 24785
refl 24748
law 24787
subst 24750 24742 24688 24786 24788
+ 1 24745
= 24746 24790
= 24744 1
* 51 24680
+ 23335 24793
* 51 24684
+ 23335 24795
= 24796 1
+ 51 24793
+ 51 24795
= 24799 313
= 24795 1
* 51 24679
+ 55 24802
* 51 24683
+ 244 24804
= 24805 1
+ 1 24802
+ 5 24804
= 24808 8
= 24804 1
* 51 24476
+ 55 24811
* 51 421
+ 244 24813
= 24814 1
+ 1 24811
+ 5 24813
= 24817 8
spec 56 24476 2460
refl 24816
law 24820
subst 24818 24811 24476 24819 24821
+ 1 24813
= 24814 24823
refl 24812
law 24825
subst 24824 55 1 15339 24826
subst 24815 24816 24679 24822 24827
spec 14823 1 14824
spec 14822 24476 24829
subst 24810 24812 24679 24828 24830
refl 24807
law 24832
subst 24809 24802 24679 24831 24833
+ 1 24804
= 24805 24835
refl 24803
law 24837
subst 24836 55 1 15339 24838
subst 24806 24807 24680 24834 24839
spec 14822 24679 24829
subst 24801 24803 24680 24840 24841
refl 24798
law 24843
subst 24800 24793 24680 24842 24844
+ 1 24795
= 24796 24846
refl 24794
law 24848
subst 24847 23335 51 23350 24849
subst 24797 24798 24681 24845 24850
spec 23357 24680 23358
subst 24792 24794 24681 24851 24852
refl 24743
law 24854
subst 24791 24741 24681 24853 24855
subst 24747 24748 24689 24789 24856
spec 5801 1 5802
spec 5800 24681 24858
subst 24687 24743 24689 24857 24859
subst 24687 24689 24490 24740 24860
* 313 24492
* 5590 24495
= 24863 5798
= 24495 1
* 313 313
* 5590 5590
= 24867 1
+ 313 24679
spec 5593 24679 23784
* 1 313
+ 23355 24871
* 51 5590
* 5 5590
+ 24873 24874
= 24875 1
+ 313 24871
+ 5590 24874
= 24878 5591
= 24874 1
+ 52 24476
+ 7585 421
+ 1 421
= 24882 24883
refl 24881
law 24885
subst 24884 52 1 12723 24886
spec 21481 1 21482
subst 24880 24881 24679 24887 24888
refl 24877
law 24890
subst 24879 24871 24679 24889 24891
+ 1 24874
= 24875 24893
= 24873 1
+ 23335 244
= 24896 1
+ 51 55
+ 51 244
= 24899 313
refl 24898
law 24901
subst 24900 55 1 15339 24902
+ 1 244
= 24896 24904
refl 23356
law 24906
subst 24905 23335 51 23350 24907
subst 24897 24898 313 24903 24908
spec 23357 1 23358
subst 24895 23356 313 24909 24910
refl 24872
law 24912
subst 24894 23355 313 24911 24913
subst 24876 24877 24869 24892 24914
spec 5800 313 24858
subst 24868 24872 24869 24915 24916
subst 24868 24869 24681 24870 24917
* 313 193
* 5590 6
= 24920 5798
refl 24919
law 24922
subst 24921 193 313 23803 24923
* 1 6
= 24495 24925
refl 24492
law 24927
subst 24926 193 313 23803 24928
subst 24865 24919 24866 24924 24929
subst 24865 24866 24681 24918 24930
refl 24862
law 24932
subst 24864 24492 24681 24931 24933
* 1 24495
= 24496 24935
refl 24493
law 24937
subst 24936 193 313 23803 24938
subst 24678 24862 24682 24934 24939
subst 24678 24682 24490 24861 24940
refl 24494
law 24942
subst 24677 24493 24490 24941 24943
subst 24499 24659 24500 24676 24944
subst 24499 24500 24491 24658 24945
subst 24498 24494 24491 24946 24943
+ 51 313
+ 51 24679
* 24948 24949
+ 51 5590
+ 51 24683
* 24951 24952
= 24953 1
+ 1 24688
+ 51 24955
+ 24949 24956
+ 5 24690
+ 51 24958
+ 24952 24959
= 24960 1
+ 24679 24956
+ 51 24962
+ 24683 24959
+ 51 24964
= 24965 313
= 24964 1
+ 24476 24956
+ 1 24968
+ 421 24959
+ 5 24970
= 24971 8
= 24970 1
+ 24476 24955
+ 51 24974
+ 421 24958
+ 51 24976
= 24977 313
= 24976 1
spec 24712 24688 24713
subst 24979 24706 24488 24717 24980
refl 24975
law 24982
subst 24978 24974 24488 24981 24983
spec 24548 24955 24555
subst 24973 24975 24516 24984 24985
refl 24969
law 24987
subst 24972 24968 24516 24986 24988
spec 24719 24956 24720
subst 24967 24969 24517 24989 24990
subst 24967 24517 24490 24518 24991
refl 24963
law 24993
subst 24966 24962 24490 24992 24994
+ 24952 1
+ 51 24718
= 24996 24997
spec 5594 24679 5595
spec 24998 24956 24999
subst 24961 24963 24491 24995 25000
* 51 24949
* 313 24949
+ 25002 25003
* 51 24952
* 5590 24952
+ 25005 25006
= 25007 1
+ 24949 25003
+ 24952 25006
= 25010 24996
= 25006 1
+ 1 24484
+ 24949 25013
+ 5 24501
+ 24952 25015
= 25016 1
+ 24679 25013
+ 51 25018
+ 24683 25015
+ 51 25020
= 25021 313
= 25020 1
+ 24476 25013
+ 1 25024
+ 421 25015
+ 5 25026
= 25027 8
spec 24712 24484 24713
refl 25025
law 25030
subst 25028 25024 24688 25029 25031
spec 24719 25013 24720
subst 25023 25025 24955 25032 25033
refl 25019
law 25035
subst 25022 25018 24955 25034 25036
spec 24998 25013 24999
subst 25017 25019 24956 25037 25038
* 1 24949
+ 25002 25040
* 5 24952
+ 25005 25042
= 25043 1
+ 24949 25040
+ 24952 25042
= 25046 24996
= 25042 1
+ 52 24761
+ 7585 24763
= 25050 1
+ 1 24761
+ 5 24763
= 25053 8
refl 25052
law 25055
subst 25054 24761 24484 24770 25056
+ 1 24763
= 25050 25058
refl 25049
law 25060
subst 25059 52 1 12723 25061
subst 25051 25052 25013 25057 25062
spec 21481 24679 21482
subst 25048 25049 25013 25063 25064
refl 25045
law 25066
subst 25047 25040 25013 25065 25067
+ 1 25042
= 25043 25069
= 25005 1
+ 23335 24802
+ 23335 24804
= 25073 1
+ 51 24802
+ 51 24804
= 25076 313
refl 25075
law 25078
subst 25077 24802 24679 24831 25079
= 25073 24835
refl 25072
law 25082
subst 25081 23335 51 23350 25083
subst 25074 25075 24949 25080 25084
spec 23357 24679 23358
subst 25071 25072 24949 25085 25086
refl 25041
law 25088
subst 25070 25002 24949 25087 25089
subst 25044 25045 25014 25068 25090
spec 5800 24949 24858
subst 25012 25041 25014 25091 25092
subst 25012 25014 24956 25039 25093
refl 25009
law 25095
subst 25011 25003 24956 25094 25096
+ 1 25006
= 25007 25098
refl 25004
law 25100
subst 25099 25002 24949 25087 25101
subst 25008 25009 24957 25097 25102
* 24951 1
+ 55 5798
= 25104 25105
spec 5801 313 5802
spec 25106 24949 25107
subst 24954 25004 24957 25103 25108
subst 24954 24957 24491 25001 25109
* 193 1
s 25111
* 24948 25112
* 24951 24481
= 25114 25104
= 24481 1
+ 24679 51
+ 24683 51
= 25118 1
+ 51 24476
+ 1 25120
spec 7074 24476 7076
+ 24476 51
+ 1 25123
+ 421 51
+ 5 25125
= 25126 8
= 24546 24883
spec 15 24476 2460
spec 25128 51 25129
refl 25124
law 25131
subst 25127 25123 25120 25130 25132
spec 24719 51 24720
subst 25119 25124 25121 25133 25134
subst 25119 25121 24949 25122 25135
s 24679
= 1 25118
+ 24679 0
s 25139
+ 24683 0
s 25141
= 25142 193
add0 24679
law 25144
refl 25140
law 25146
subst 25143 25139 24679 25145 25147
addS 24679 0
law 25149
subst 25119 25140 25137 25148 25150
refl 25117
law 25152
subst 25138 25117 25137 25151 25153
= 24481 193
= 24480 1
* 313 1
* 5590 5
= 25158 1
+ 55 24476
+ 244 421
= 25161 24883
refl 25160
law 25163
subst 25162 55 1 15339 25164
spec 5800 1 24858
subst 25159 25160 24679 25165 25166
= 24480 64
refl 25111
law 25169
subst 25168 193 313 23803 25170
subst 25156 25157 24679 25167 25171
refl 25112
law 25173
subst 25155 25111 24679 25172 25174
subst 25116 25137 25117 25154 25175
subst 25116 25117 24949 25136 25176
refl 25113
law 25178
subst 25115 25112 24949 25177 25179
* 1 24481
= 24482 25181
s 193
= 18513 1
+ 313 51
+ 5590 51
= 25186 1
+ 51 10709
+ 51 23762
= 25189 313
refl 25188
law 25191
subst 25190 10709 313 23789 25192
spec 5593 51 23784
subst 25187 25188 24948 25193 25194
s 313
= 1 25186
+ 313 0
s 25198
+ 5590 0
s 25200
= 25201 193
add0 313
law 25203
refl 25199
law 25205
subst 25202 25198 313 25204 25206
addS 313 0
law 25208
subst 25187 25199 25196 25207 25209
refl 25185
law 25211
subst 25197 25185 25196 25210 25212
= 18513 193
refl 25183
law 25215
subst 25214 193 313 23803 25216
subst 25184 25196 25185 25213 25217
subst 25184 25185 24948 25195 25218
* 25183 25112
refl 25220
law 25221
subst 25182 25183 24948 25219 25222
subst 24483 25113 24950 25180 25223
subst 24483 24950 24491 25110 25224
subst 24483 24491 24494 24947 25225
subst 24479 193 5 6792 25226
mp 24472 24473 25227
intro 25228
mp 24469 2460 25229
intro 25230
gen 25231
mp 196 6770 25232
intro 25233
dne 25234
intro 25235
gen 25236
mp 429 24463 25237
intro 25238
mp 192 11185 6706
intro 25240
gen 25241
mp 420 25239 25242
intro 25243
imp 407 89
all 25245
= 20136 17
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 691 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
* 193 5
spec 397 25257 2460
spec 25256 17 25258
imp 699 89
all 25260
imp 25261 89
spec 25260 1 2460
imp 20143 699
* 459 1
+ 25265 5
= 25266 590
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
imp 18020 25271
imp 25272 89
imp 25273 18029
all 25274
= 400 597
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 268 25280
imp 25281 89
= 597 270
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
imp 268 25287
imp 25288 89
imp 25282 25289
all 25290
all 25291
spec 411 112 2460
spec 25292 17 25293
spec 25275 5 25294
spec 25264 1 25295
mp 407 25296 2460
mp 277 25263 25297
intro 25298
mp 25262 2460 25299
intro 25300
gen 25301
mp 25246 25259 25302
intro 25303
dne 25304
gen 25305
gen 25306
gen 25307
mp 418 25244 25308
intro 25309
mp 406 2460 20282
intro 25311
dne 25312
mp 268 2460 25313
mp 404 2460 2460
intro 25315
intro 25316
mp 406 2460 25317
intro 25318
dne 25319
spec 542 1 2460
= 1 20295
subst 25322 400 127 2460 20303
subst 6430 400 270 20304 25323
mp 271 25321 25324
intro 25325
mp 544 2460 25326
intro 25327
gen 25328
mp 403 25320 25329
intro 25330
dne 25331
mp 274 25314 25332
intro 25333
intro 25334
gen 25335
gen 25336
gen 25337
gen 25338
mp 412 25310 25339
intro 25340
= 386 168
imp 25342 89
all 25343
imp 25344 89
imp 25345 89
imp 384 25346
imp 25347 89
imp 25348 89
all 25349
imp 25350 89
imp 396 25351
all 25352
= 6797 0
imp 25354 89
all 25355
imp 25356 89
imp 25357 89
imp 6796 25358
imp 25359 89
imp 25360 89
all 25361
imp 25362 89
ind 396
+ 58 0
= 25365 0
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
imp 317 25370
imp 25371 89
spec 25361 0 2460
mp 317 2460 23732
* 193 0
+ 25375 0
= 25376 0
spec 25367 0 2460
* 6 0
+ 25379 0
= 25380 1
mul0 193
law 25382
add0 25375
law 25384
subst 25381 25375 0 25383 25385
mp 25377 25378 25386
intro 25387
mp 25369 25374 25388
intro 25389
mp 25372 25373 25390
intro 25391
mp 25363 25364 25392
+ 646 5
= 25394 380
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
imp 6812 25399
imp 25400 89
imp 25401 89
all 25402
imp 25403 89
mp 390 2460 2460
intro 25405
intro 25406
mp 392 2460 25407
intro 25408
dne 25409
+ 12829 5
= 25411 636
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
imp 6827 25416
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
= 6 380
imp 25422 89
= 11711 636
imp 25424 89
all 25425
imp 25426 89
+ 646 168
= 25428 380
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
imp 25427 25433
imp 25434 89
spec 25419 6 2460
imp 23761 89
imp 25437 11781
imp 4813 25438
spec 210 6 2460
spec 25439 380 25440
mp 19497 25441 2460
mp 25423 25442 2460
mp 25427 2460 25443
+ 385 6
= 25445 168
spec 25430 1 2460
+ 643 168
= 25448 1
s 386
s 20325
= 25451 193
refl 25450
law 25453
subst 25452 386 17 2460 25454
addS 385 5
law 25456
subst 25449 25450 168 25455 25457
mp 25446 25447 25458
intro 25459
mp 25432 25444 25460
intro 25461
mp 25435 25436 25462
intro 25463
mp 25421 2460 25464
intro 25465
+ 646 0
= 25467 380
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
imp 6377 25472
imp 25473 89
spec 25419 0 2460
spec 317 112 2460
mp 6377 2460 25476
* 380 193
+ 25478 0
= 25479 168
spec 25469 193 2460
+ 20718 0
= 25482 1
+ 385 380
= 20564 1
+ 64 1
+ 64 168
= 25486 25487
= 1 636
= 1 168
refl 6
law 25491
subst 25490 6 380 2460 25492
refl 380
law 25494
subst 25489 380 6 25493 25495
+ 58 6
refl 25497
law 25498
subst 25488 6 380 25496 25499
subst 25485 25445 168 25458 25500
mulS 380 1
law 25502
add0 25478
law 25504
subst 25483 25478 25484 25503 25505
subst 25483 25484 168 25501 25506
mp 25480 25481 25507
intro 25508
mp 25471 25477 25509
intro 25510
mp 25474 25475 25511
intro 25512
mp 25421 2460 25513
intro 25514
mp 25423 25466 25515
intro 25516
dne 25517
mp 25421 2460 25518
intro 25519
gen 25520
mp 389 25410 25521
intro 25522
dne 25523
intro 25524
mp 392 2460 20456
intro 25526
dne 25527
mp 384 25525 25528
mp 25404 2460 25529
intro 25530
gen 25531
mp 395 2460 25532
intro 25533
dne 25534
intro 25535
gen 25536
mp 25353 25393 25537
gen 25538
mp 398 25341 25539
intro 25540
imp 11786 365
imp 326 25542
all 25543
imp 25544 369
imp 25545 89
imp 25546 89
imp 326 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 377 25552
all 25553
imp 11119 365
imp 326 25555
all 25556
imp 25557 200
imp 25558 89
imp 25559 89
imp 326 25560
imp 25561 89
imp 25562 89
all 25563
imp 25564 89
ind 377
= 59 168
imp 25567 89
all 25568
imp 25569 89
imp 11119 25570
imp 326 25571
all 25572
imp 102 89
imp 25573 25574
imp 25575 89
imp 25576 89
imp 317 25577
imp 25578 89
spec 25563 193 2460
= 313 0
imp 25581 89
all 25582
imp 25583 89
spec 181 0 2460
spec 6386 1 6387
spec 6385 0 25586
mp 326 25587 2460
mp 11119 25588 2460
mp 25584 25585 25589
intro 25590
dne 25591
intro 25592
intro 25593
gen 25594
mp 25573 2460 25595
mp 102 25596 20118
intro 25597
mp 25576 25374 25598
intro 25599
mp 25579 25580 25600
intro 25601
mp 25565 25566 25602
= 8 636
imp 25604 89
all 25605
imp 25606 89
imp 25607 365
imp 326 25608
all 25609
imp 710 89
imp 25610 25611
imp 25612 89
imp 25613 89
imp 326 25614
imp 25615 89
imp 25616 89
all 25617
imp 25618 89
* 5 168
= 313 25620
imp 25621 89
all 25622
imp 25623 89
= 59 6893
imp 25625 89
all 25626
imp 25627 89
imp 11786 25628
imp 326 25629
all 25630
= 113 25620
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 25631 25636
imp 25637 89
imp 25638 89
imp 25624 25639
imp 25640 89
spec 25617 24925 2460
spec 333 1 2460
spec 332 6 25643
mp 326 25644 2460
spec 317 5 2460
mp 6726 25645 25646
mp 25624 2460 25647
imp 25490 89
= 70 112
imp 25650 89
all 25651
imp 25652 89
= 70 148
imp 25654 89
all 25655
imp 25656 89
imp 25653 25657
spec 346 1 2460
spec 345 5 25659
spec 25658 168 25660
imp 445 494
imp 326 25662
spec 25663 1 2460
mp 326 25664 2460
spec 348 17 23067
spec 209 168 23065
mp 11786 25667 2460
mp 25649 25668 2460
mp 384 25666 25669
mp 361 25665 25670
mp 365 25661 25671
mp 25628 2460 25672
intro 25673
= 64 25620
spec 25626 5 2460
= 6101 6893
subst 6701 1 168 2460 6703
= 385 10515
spec 66 168 2460
spec 25679 5 25680
subst 25677 168 1 25678 25681
mp 25675 25676 25682
intro 25683
mp 25628 2460 25684
intro 25685
mp 25649 25674 25686
intro 25687
dne 25688
intro 25689
intro 25690
gen 25691
mp 25631 2460 25692
= 8 25620
imp 25694 89
all 25695
imp 25696 89
spec 19295 1 19296
spec 20938 24925 25698
mp 121 25699 2460
spec 356 1 2460
spec 355 6 25701
mp 6726 25702 25646
mp 25697 25700 25703
mp 25635 25693 25704
intro 25705
mp 25638 25648 25706
intro 25707
mp 25641 25642 25708
intro 25709
intro 25710
mp 121 2460 2460
intro 25712
intro 25713
mp 370 2460 25714
intro 25715
dne 25716
mp 121 25711 25717
intro 25718
mp 368 2460 2460
intro 25720
intro 25721
mp 370 2460 25722
intro 25723
dne 25724
mp 368 25719 25725
intro 25726
mp 371 2460 2460
intro 25728
intro 25729
mp 373 2460 25730
intro 25731
dne 25732
mp 371 25727 25733
intro 25734
mp 373 2460 19462
intro 25736
dne 25737
mp 326 25735 25738
intro 25739
mp 374 25740 2460
mp 25619 2460 25741
intro 25742
gen 25743
mp 376 2460 25744
intro 25745
dne 25746
intro 25747
gen 25748
mp 25554 25603 25749
gen 25750
mp 379 25541 25751
intro 25752
+ 6953 1
= 25754 69
imp 25755 89
all 25756
imp 25757 89
= 25 6953
imp 25759 89
all 25760
imp 25761 89
= 113 6955
imp 25763 89
all 25764
imp 25765 89
+ 6955 1
= 25767 5
imp 25768 89
all 25769
imp 25770 89
imp 25771 121
imp 25766 25772
spec 20939 7585 20940
spec 25773 59 25774
= 5 7585
spec 3531 7585 3532
= 1 6953
refl 7585
law 25779
subst 25778 7585 5 7590 25780
mp 25776 25777 25781
mp 25762 25775 25782
= 25767 148
imp 25784 89
all 25785
imp 25786 89
imp 326 25787
imp 5457 25788
= 147 2240
imp 25790 89
all 25791
imp 25792 89
imp 108 25793
imp 5461 25794
all 25795
= 5472 148
imp 25797 89
all 25798
imp 25799 89
imp 108 25800
imp 6429 25801
all 25802
all 25803
spec 157 5 2460
spec 25804 5 25805
spec 25796 51 25806
spec 25789 1 25807
mp 12436 25808 19491
mp 326 25809 2460
mp 25758 25783 25810
intro 25811
gen 25812
gen 25813
mp 357 25753 25814
intro 25815
+ 4081 1
= 25817 23762
imp 25818 89
all 25819
imp 25820 89
= 4023 18
imp 25822 89
all 25823
imp 25824 89
imp 25825 3836
all 25826
spec 166 5 2460
spec 25827 1 25828
spec 164 51 25829
= 169 23762
imp 25831 89
all 25832
imp 25833 89
= 25817 168
imp 25835 89
all 25836
imp 25837 89
+ 4086 1
= 25839 380
imp 25840 89
all 25841
imp 25842 89
= 25839 5
imp 25844 89
all 25845
imp 25846 89
imp 4813 25847
imp 25843 25848
+ 5600 1
= 25850 17
imp 25851 89
all 25852
imp 25853 89
= 25850 5
imp 25855 89
all 25856
imp 25857 89
imp 108 25858
imp 25854 25859
all 25860
spec 125 23762 2460
spec 25861 6 25862
spec 25849 10709 25863
= 23762 6
imp 23765 25847
spec 110 23762 2460
spec 25866 6 25867
subst 25490 6 5590 23777 25492
subst 23765 5590 6 25869 23763
mp 25865 25868 25870
mp 25838 25864 25871
= 7 23762
imp 25873 89
all 25874
imp 25875 89
imp 186 4813
imp 6438 25877
spec 16387 193 16388
spec 25878 10709 25879
mp 173 25880 2460
= 193 10709
imp 23787 186
spec 110 193 2460
spec 25883 10709 25884
subst 23790 10709 313 23789 23801
subst 23787 313 10709 25886 23803
mp 25882 25885 25887
mp 25876 25881 25888
mp 25834 25872 25889
mp 25821 25830 25890
intro 25891
gen 25892
gen 25893
mp 350 25816 25894
intro 25895
= 5209 430
imp 25897 89
all 25898
imp 25899 89
* 112 64
= 25901 69
spec 25898 64 2460
* 127 7929
= 25904 1
* 335 5
* 2240 17
= 25907 6101
refl 25906
law 25909
subst 25908 335 17 2460 25910
= 1 25907
spec 14664 1 14665
spec 7969 5 25913
subst 25912 25906 25901 25914 25910
subst 25905 25906 69 25911 25915
mp 25902 25903 25916
intro 25917
mp 25900 2460 25918
intro 25919
gen 25920
mp 338 2460 25921
intro 25922
dne 25923
intro 25924
gen 25925
gen 25926
gen 25927
mp 347 25896 25928
intro 25929
+ 23335 1
= 25931 69
imp 25932 89
all 25933
imp 25934 89
= 313 23335
imp 25936 89
all 25937
imp 25938 89
= 25931 5
imp 25940 89
all 25941
imp 25942 89
imp 25943 326
imp 25939 25944
spec 6386 23335 6387
spec 25945 59 25946
= 51 23335
= 51 1
imp 25949 326
spec 110 51 2460
spec 25950 23335 25951
= 1 23335
refl 23335
law 25954
subst 25953 23335 51 23350 25955
mp 25948 25952 25956
mp 25939 25947 25957
= 25931 148
imp 25959 89
all 25960
imp 25961 89
imp 326 25962
imp 571 25963
= 20983 2240
imp 25965 89
all 25966
imp 25967 89
imp 108 25968
imp 441 25969
all 25970
spec 20998 5 20999
spec 25971 51 25972
spec 25964 1 25973
mp 322 25974 2460
mp 326 25975 2460
mp 25935 25958 25976
intro 25977
intro 25978
gen 25979
gen 25980
mp 334 25930 25981
intro 25982
gen 6732
mp 318 25983 25984
intro 25985
= 51 251
imp 25987 89
all 25988
imp 25989 89
imp 25990 89
imp 249 25991
imp 25992 89
= 51 270
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 268 25998
imp 25999 89
= 51 289
imp 26001 89
all 26002
imp 26003 89
imp 26004 89
imp 287 26005
imp 26006 89
imp 26000 26007
imp 262 26008
all 26009
all 26010
imp 25993 89
imp 26011 26012
imp 26013 89
imp 26014 89
imp 25993 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
spec 310 51 2460
s 23335
= 243 26022
imp 26023 89
all 26024
imp 26025 89
* 1 26022
+ 26027 51
= 51 26028
imp 26029 89
all 26030
imp 26031 89
imp 26032 89
imp 26026 26033
imp 26034 89
* 168 51
s 26036
= 7 26037
imp 26038 89
all 26039
imp 26040 89
* 1 26037
+ 26042 5
= 51 26043
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
imp 26041 26048
imp 26049 89
* 281 51
s 26051
= 280 26052
imp 26053 89
all 26054
imp 26055 89
* 1 26052
+ 26057 278
= 51 26058
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
imp 26056 26063
imp 26064 89
imp 26050 26065
imp 262 26066
all 26067
all 26068
imp 26035 89
imp 26069 26070
imp 26071 89
imp 26072 89
imp 26035 26073
imp 26074 89
spec 26018 51 2460
+ 242 0
= 26077 26022
spec 26024 0 2460
= 26077 1
= 1 26022
= 26022 1
= 26022 193
refl 26022
law 26084
subst 26083 23335 51 23350 26085
subst 26082 242 5773 5823 26086
subst 26081 26022 5773 26087 26085
+ 5773 0
add0 5773
law 26090
= 26077 10964
refl 26077
law 26093
subst 26092 242 5773 5823 26094
subst 26080 26089 5773 26091 26095
subst 26080 5773 26022 26088 26096
mp 26078 26079 26097
intro 26098
mp 26026 2460 26099
* 0 26022
+ 26101 51
= 51 26102
spec 26030 0 2460
= 1 26102
= 26102 1
+ 0 51
spec 3 51 2460
= 26102 10709
= 26101 1
* 0 5773
spec 49 5773 2460
= 26101 48
refl 26101
law 26114
subst 26113 26022 5773 26087 26115
subst 26110 26111 0 26112 26116
refl 26102
law 26118
subst 26109 26101 0 26117 26119
subst 26106 26107 51 26108 26120
subst 26105 26102 51 26121 26119
mp 26103 26104 26122
intro 26123
mp 26032 26100 26124
intro 26125
mp 26035 2460 26126
mp 26069 2460 19540
mp 26035 26128 26126
intro 26129
mp 26072 26127 26130
intro 26131
mp 26075 26076 26132
intro 26133
mp 26020 26021 26134
intro 26135
mp 312 25986 26136
intro 26137
mp 186 2460 20793
intro 26139
dne 26140
intro 26141
gen 26142
gen 26143
mp 241 26138 26144
intro 26145
imp 6701 89
spec 209 5 23065
mp 204 26148 10936
subst 6701 1 5 2460 6703
mp 104 3533 26150
mp 108 2460 26151
intro 26152
mp 26147 26149 26153
intro 26154
gen 26155
gen 26156
mp 237 26146 26157
intro 26158
imp 117 89
= 221 220
* 112 193
= 220 26162
imp 26163 11826
imp 1311 26164
= 26162 221
imp 26166 2246
imp 3836 26167
all 26168
spec 226 5 2460
spec 26169 17 26170
spec 26165 1 26171
imp 25611 445
spec 206 17 2460
spec 26173 5 26174
mp 26160 26175 2460
mp 457 26172 26176
* 112 6
= 1 26178
refl 220
law 26180
subst 26179 220 221 2460 26181
mp 26161 26177 26182
subst 2207 5 17 26183 6694
mp 37 2460 26184
intro 26185
= 26162 220
imp 26187 11824
imp 132 26188
* 127 193
= 26190 221
imp 26191 6179
imp 3840 26192
all 26193
spec 226 17 2460
spec 26194 5 26195
spec 26189 1 26196
mp 117 26197 2460
mp 222 26198 2460
mp 37 2460 26199
intro 26200
mp 26160 26186 26201
intro 26202
dne 26203
intro 26204
gen 26205
gen 26206
gen 26207
mp 230 26159 26208
intro 26209
= 24925 0
= 127 128
= 1 3448
refl 3710
law 26214
subst 26213 3710 112 3712 26215
subst 26212 0 1 6704 26216
subst 16426 113 17 2460 26217
intro 26218
= 25486 0
= 14914 0
imp 26221 191
spec 218 64 2460
spec 26222 1 26223
+ 7929 5
= 26225 1
= 1 25620
mulS 1 5
law 26228
refl 24925
law 26230
subst 26227 24925 25486 26229 26231
subst 26226 24925 0 2460 26232
mp 26220 26224 26233
mp 191 26219 26234
intro 26235
+ 26178 24925
+ 26178 0
= 26237 26238
+ 1 25620
= 26240 10964
= 25620 0
imp 26241 26242
+ 1 6893
= 26244 13
= 6893 5
imp 26245 26246
all 26247
spec 46 24925 2460
spec 26248 0 26249
spec 26243 26178 26250
* 127 168
+ 26252 25620
= 26253 1
* 113 6
* 3830 168
= 26256 1
* 17 6
* 112 168
= 26259 1
+ 26252 0
= 1 26261
add0 26178
law 26263
refl 26238
law 26265
subst 26262 26238 26178 26264 26266
= 1 26252
refl 26178
law 26269
subst 26268 26178 26258 2460 26270
subst 26260 26178 26238 26267 26271
= 26256 2089
refl 26255
law 26274
subst 26273 113 17 2460 26275
subst 26257 26258 26238 26272 26276
+ 6945 112
+ 64 26278
+ 1 26279
= 1 26256
* 4082 5590
* 7012 4057
= 26283 1
+ 1 64
+ 26285 26278
+ 24014 1
+ 5 14914
= 26287 26288
spec 22 64 7086
spec 26289 26278 26290
* 1 5590
* 112 5590
+ 26292 26293
* 5 4057
* 127 4057
+ 26295 26296
= 26297 1
+ 26285 26293
+ 24014 26296
= 26300 26287
= 26296 1
+ 112 6945
spec 6977 6945 6978
+ 6955 148
* 127 51
+ 26306 146
= 26307 1
+ 112 148
+ 127 146
= 26310 128
refl 26309
law 26312
subst 26311 148 6945 10711 26313
= 26307 10858
spec 53 112 2460
refl 26305
law 26317
subst 26315 6955 112 26316 26318
subst 26308 26309 26303 26314 26319
* 127 313
+ 26306 5209
= 26321 26322
spec 24089 51 24090
spec 26323 5 26324
subst 26302 26305 26303 26320 26325
subst 26302 26303 26278 26304 26326
refl 26299
law 26328
subst 26301 26293 26278 26327 26329
+ 1 26296
= 26297 26331
= 26295 1
+ 52 64
+ 7585 7929
+ 1 7929
= 26335 26336
refl 26334
law 26338
subst 26337 52 1 12723 26339
spec 21481 5 21482
subst 26333 26334 26285 26340 26341
refl 26294
law 26343
subst 26332 26292 26285 26342 26344
subst 26298 26299 26286 26330 26345
spec 7044 5590 7046
subst 26284 26294 26286 26346 26347
subst 26284 26286 26280 26291 26348
* 4082 6
* 7012 168
= 26351 7042
refl 26350
law 26353
subst 26352 6 5590 23777 26354
subst 26273 113 4082 7110 26275
subst 26257 26350 26282 26355 26356
subst 26257 26282 26280 26349 26357
subst 26281 26255 26280 26358 26275
+ 26278 26285
+ 7559 127
+ 26361 24014
= 26362 1
+ 64 112
+ 1 26364
+ 6945 26365
+ 7929 127
+ 5 26367
+ 7559 26368
= 26369 1
+ 6945 26364
+ 1 26371
+ 7559 26367
+ 5 26373
= 26374 8
+ 7559 14914
+ 7929 7562
= 26376 26377
spec 24194 64 24195
spec 26378 112 26379
refl 26372
law 26381
subst 26375 26371 26279 26380 26382
spec 24194 1 24195
spec 23217 26364 26384
subst 26370 26372 26280 26383 26385
+ 112 26285
+ 6945 26387
+ 127 24014
+ 7559 26389
= 26390 7562
= 26389 1
+ 112 64
+ 1 26393
+ 127 7929
+ 5 26395
= 26396 8
spec 6977 64 6978
refl 26394
law 26399
subst 26397 26393 26364 26398 26400
spec 4003 64 21790
subst 26392 26394 26365 26401 26402
refl 26388
law 26404
subst 26391 26387 26365 26403 26405
+ 26361 1
+ 7559 128
= 26407 26408
+ 14175 5
+ 26410 1
= 26411 24190
all 26412
spec 23 6945 2460
spec 26413 112 26414
spec 26409 26285 26415
subst 26363 26388 26366 26406 26416
subst 26363 26366 26280 26386 26417
+ 26278 24925
+ 26361 25620
= 26420 26407
= 25620 1
= 25620 59
subst 26423 6 5590 23777 26231
subst 26422 26292 26285 26342 26424
refl 26419
law 26426
subst 26421 24925 26285 26425 26427
= 26253 26240
= 26252 1
= 26252 5209
subst 26431 6 5590 23777 26270
subst 26430 26293 26278 26327 26432
refl 26237
law 26434
subst 26429 26178 26278 26433 26435
subst 26254 26419 26360 26428 26436
subst 26254 26360 26280 26418 26437
subst 26254 26280 26255 26359 26438
subst 26254 26255 26238 26277 26439
mp 26239 26251 26440
mp 26211 26236 26441
mp 11824 2460 26442
intro 26443
gen 26444
mp 116 2460 26445
intro 26446
dne 26447
intro 26448
intro 26449
gen 26450
gen 26451
gen 26452
mp 227 26210 26453
intro 26454
+ 5 193
= 26456 0
= 193 0
imp 26457 26458
imp 217 26459
all 26460
= 10964 0
imp 26462 1434
ind 217
mp 26463 26464 10983
= 9 0
nz 8
law 26467
s 18
= 26469 1
+ 17 6
= 1 26471
addS 5 1
law 26473
refl 26456
law 26475
subst 26472 26456 9 26474 26476
subst 26470 26456 0 2460 26477
mp 26466 26468 26478
intro 26479
dne 26480
intro 26481
intro 26482
gen 26483
mp 26461 26465 26484
gen 26485
mp 219 26455 26486
intro 26487
spec 18494 1 18495
mp 108 26489 2460
mp 187 26490 2460
mp 186 16390 26491
mp 204 26492 2460
mp 12431 16382 26493
intro 26494
dne 26495
intro 26496
intro 26497
gen 26498
gen 26499
mp 215 26488 26500
intro 26501
spec 1303 1 2460
= 11837 1
= 1 133
refl 135
law 26506
subst 26505 135 17 2460 26507
subst 2188 17 135 26508 6743
= 11837 128
+ 112 193
+ 127 6
= 1 26512
= 26512 1
+ 127 5590
= 26515 1
+ 51 3830
= 26517 313
refl 3999
law 26519
subst 26518 113 4082 7110 26520
+ 127 313
+ 51 128
= 26522 26523
spec 21782 51 21783
spec 26524 1 26525
subst 26516 3999 7010 26521 26526
= 26512 128
refl 26511
law 26529
subst 26528 193 313 23803 26530
subst 26514 3998 7010 26527 26531
subst 26513 26511 7010 26532 26530
+ 4059 1
+ 5585 5
= 26535 1
+ 5585 1
= 26537 26523
spec 5594 112 5595
spec 26538 1 26539
subst 26536 3999 7010 26521 26540
= 11837 13
refl 740
law 26543
subst 26542 380 4059 6992 26544
subst 26504 26534 7010 26541 26545
subst 26504 7010 26511 26533 26546
subst 26510 193 5 6792 26547
subst 26504 135 17 26509 26548
mp 1264 26503 26549
intro 26550
mp 1305 2460 26551
intro 26552
gen 26553
mp 196 11186 26554
intro 26555
dne 26556
mp 1267 2460 26557
intro 26558
= 112 113
= 1 3710
refl 4089
law 26562
subst 26561 4089 17 4094 26563
subst 26560 0 1 6704 26564
subst 6156 25 5 2460 26565
mp 37 2460 26566
intro 26567
dne 26568
mp 1267 2460 26569
intro 26570
mp 192 26559 26571
intro 26572
dne 26573
mp 1267 2460 26574
intro 26575
gen 26576
mp 107 2460 26577
intro 26578
dne 26579
intro 26580
intro 26581
gen 26582
gen 26583
mp 211 26502 26584
intro 26585
imp 238 11720
all 26587
imp 206 26588
all 26589
imp 97 89
imp 26591 11119
all 26592
ind 206
mp 97 2460 6639
intro 26595
dne 26596
intro 26597
gen 26598
mp 26593 26594 26599
spec 175 1 2460
spec 174 17 26601
spec 26173 1 2460
imp 710 6409
spec 175 17 2460
spec 26604 1 26605
mp 121 26606 2460
subst 6381 193 5 6792 26607
mp 1267 2460 26608
intro 26609
mp 369 26603 26610
mp 361 26602 26611
subst 25607 193 5 6792 26612
mp 11007 2460 26613
intro 26614
gen 26615
mp 196 11186 26616
intro 26617
dne 26618
mp 11720 2460 26619
intro 26620
spec 97 6 2460
subst 11786 0 1 6704 26622
mp 11720 2460 26623
intro 26624
mp 192 26621 26625
intro 26626
dne 26627
intro 26628
gen 26629
intro 26630
gen 26631
mp 26590 26600 26632
mp 207 26586 26633
intro 26634
imp 26458 89
= 6 193
imp 26637 89
all 26638
imp 26639 89
imp 26636 26640
imp 198 26641
all 26642
imp 1434 89
= 0 193
imp 26645 89
all 26646
imp 26647 89
imp 26644 26648
ind 198
mp 1434 2460 6072
intro 26651
dne 26652
intro 26653
mp 26649 26650 26654
= 193 193
spec 26638 1 2460
refl 193
law 26658
mp 26656 26657 26659
intro 26660
intro 26661
intro 26662
gen 26663
mp 26643 26655 26664
mp 199 26635 26665
intro 26666
spec 110 1 2460
spec 109 5 26668
subst 2207 5 1 2460 6694
mp 6701 26669 26670
mp 204 16391 26671
mp 12431 16382 26672
intro 26673
intro 26674
gen 26675
gen 26676
mp 190 26667 26677
intro 26678
nz 1
law 26680
= 26456 10972
+ 1 6
= 26683 10964
= 6 0
imp 26684 26685
+ 1 168
= 26687 13
= 168 5
imp 26688 26689
all 26690
spec 46 193 2460
spec 26691 0 26692
spec 26686 5 26693
= 26471 1
= 1 4089
refl 10972
law 26697
subst 26696 10972 5 12716 26698
subst 23746 5 10972 26699 2460
+ 17 5590
= 26701 1
+ 17 313
= 26703 23755
spec 21627 51 21628
spec 26704 1 26705
subst 26702 5592 23743 23753 26706
= 26471 25
subst 26708 193 313 23803 26476
subst 26695 7073 23743 26707 26709
subst 26695 23743 7 23782 26710
subst 26695 7 10972 26700 26711
mp 26682 26694 26712
mp 26458 26681 26713
mp 89 2460 26714
intro 26715
gen 26716
mp 179 2460 26717
intro 26718
dne 26719
intro 26720
gen 26721
mp 182 26679 26722
intro 26723
spec 6436 1 2460
+ 380 5
= 26726 193
= 1 135
refl 25
law 26729
subst 26728 25 5 2460 26730
subst 2207 5 25 26731 6694
= 26726 1
+ 51 42
s 25
s 135
= 1 26736
= 26736 1
+ 42 51
+ 5 112
+ 26740 51
= 26741 1
+ 1 4057
spec 7074 17 7076
+ 1 4081
+ 5 4086
= 26746 8
refl 26745
law 26748
subst 26747 4081 4057 4085 26749
+ 26740 1
= 26751 21625
spec 22 17 7086
spec 26752 51 26753
subst 26742 26745 26743 26750 26754
subst 26742 26743 26734 26744 26755
s 42
= 1 26741
+ 42 0
s 26759
+ 26740 0
s 26761
= 26762 193
add0 42
law 26764
refl 26760
law 26766
subst 26763 26759 42 26765 26767
addS 42 0
law 26769
subst 26742 26760 26757 26768 26770
refl 26739
law 26772
subst 26758 26739 26757 26771 26773
= 26736 193
spec 4083 1 4084
refl 26735
law 26777
subst 26775 25 42 26776 26778
subst 26738 26757 26739 26774 26779
subst 26738 26739 26734 26756 26780
subst 26737 26735 26734 26781 26778
+ 4059 5
= 26783 1
+ 51 135
= 26785 313
refl 23755
law 26787
subst 26786 25 42 26776 26788
= 26534 3999
spec 5594 17 5595
spec 26790 1 26791
subst 26784 23755 26734 26789 26792
= 26726 13
refl 169
law 26795
subst 26794 168 4057 4104 26796
subst 26733 23754 26734 26793 26797
subst 26733 26734 26735 26782 26798
subst 26727 25 5 26732 26799
mp 170 26725 26800
intro 26801
mp 6438 2460 26802
intro 26803
gen 26804
mp 107 2460 26805
intro 26806
dne 26807
intro 26808
gen 26809
gen 26810
mp 176 26724 26811
intro 26812
spec 130 1 2460
+ 113 5
= 26815 18
= 4023 113
= 3830 112
imp 26817 26818
= 2347 8
= 2346 5
imp 26820 26821
all 26822
spec 40 113 2460
spec 26823 17 26824
spec 26819 5 26825
+ 3830 17
= 26827 1
+ 1 26740
+ 133 5
= 1 26830
= 26830 1
+ 17 127
+ 26833 5
= 26834 1
+ 5 4082
spec 32 112 21643
+ 17 3830
= 26838 25
refl 21625
law 26840
subst 26839 113 4082 7110 26841
+ 26833 1
+ 17 128
= 26843 26844
spec 7567 112 7568
spec 26845 1 26846
subst 26835 21625 26836 26842 26847
subst 26835 26836 26829 26837 26848
= 26830 13
spec 6977 5 6978
refl 159
law 26852
subst 26850 135 26740 26851 26853
subst 26832 26751 26829 26849 26854
subst 26831 159 26829 26855 26853
+ 4082 5
+ 7012 17
= 26858 1
+ 1 135
+ 5 133
= 26861 8
refl 26860
law 26863
subst 26862 135 26740 26851 26864
spec 7085 5 7087
subst 26859 26860 26829 26865 26866
= 26827 42
refl 26815
law 26869
subst 26868 113 4082 7110 26870
subst 26828 26857 26829 26867 26871
subst 26828 26829 159 26856 26872
subst 26828 159 18 2460 26873
mp 26816 26826 26874
mp 114 26814 26875
intro 26876
mp 132 2460 26877
intro 26878
gen 26879
mp 162 2460 26880
intro 26881
dne 26882
intro 26883
gen 26884
gen 26885
gen 26886
mp 167 26813 26887
intro 26888
= 10789 146
imp 26890 89
all 26891
imp 26892 89
= 10801 10636
imp 26894 89
all 26895
imp 26896 89
+ 6945 5209
+ 10636 26898
= 26899 146
spec 26895 26898 2460
+ 7559 64
+ 10654 26902
= 26903 6576
= 1 2539
refl 553
law 26906
subst 26905 553 127 2460 26907
subst 5970 127 553 26908 6547
* 2539 5
+ 7559 26910
+ 10654 26911
* 2539 1
= 26912 26913
subst 6919 113 17 2460 6933
subst 2188 17 113 26915 6743
= 26912 1
+ 6945 14175
+ 6601 26918
+ 64 26919
* 553 113
* 2539 3830
= 1 26922
= 26922 1
* 5502 4082
+ 17 590
* 26926 7012
= 26927 1
+ 64 6945
+ 6601 14175
+ 26929 26930
+ 7929 7559
+ 10294 14192
+ 26932 26933
= 26934 1
+ 6945 26930
+ 64 26936
+ 7559 26933
+ 7929 26938
= 26939 14914
+ 7559 21311
+ 10294 7562
= 26941 26942
spec 24194 6601 24195
spec 26943 14175 26944
refl 26937
law 26946
subst 26940 26936 26919 26945 26947
+ 26932 1
= 26949 26377
spec 15792 6945 15793
spec 26950 26930 26951
subst 26935 26937 26920 26948 26952
* 5 4082
* 446 4082
+ 26954 26955
* 17 7012
* 590 7012
+ 26957 26958
= 26959 1
+ 26929 26955
+ 26932 26958
= 26962 26949
= 26958 1
+ 5972 10636
+ 6198 10654
= 26966 1
+ 6601 10636
+ 10294 10654
= 26969 21311
refl 26968
law 26971
subst 26970 10636 14175 14671 26972
+ 1 10654
= 26966 26974
refl 26965
law 26976
subst 26975 5972 6601 14716 26977
subst 26967 26968 26930 26973 26978
* 590 8
+ 6198 7964
= 26980 26981
spec 8167 1 8168
spec 26982 112 26983
subst 26964 26965 26930 26979 26984
refl 26961
law 26986
subst 26963 26955 26930 26985 26987
+ 1 26958
= 26959 26989
= 26957 1
+ 59 6945
+ 69 7559
= 26993 7588
refl 26992
law 26995
subst 26994 59 64 14924 26996
spec 72 112 15323
subst 26991 26992 26929 26997 26998
refl 26956
law 27000
subst 26990 26954 26929 26999 27001
subst 26960 26961 26931 26988 27002
* 26926 1
+ 70 7964
= 27004 27005
spec 7615 446 7616
spec 27006 4082 27007
subst 26928 26956 26931 27003 27008
subst 26928 26931 26920 26953 27009
* 5502 113
* 26926 3830
= 27012 27004
refl 27011
law 27014
subst 27013 113 4082 7110 27015
* 1 3830
= 26922 27017
spec 4014 5 4015
refl 26921
law 27020
subst 27018 553 5502 27019 27021
subst 26924 27011 26925 27016 27022
subst 26924 26925 26920 27010 27023
subst 26923 26921 26920 27024 27021
+ 6601 6945
+ 64 27026
+ 14175 27027
+ 10294 7559
+ 7929 27029
+ 14192 27030
= 27031 1
+ 14175 27026
+ 64 27033
+ 14192 27029
+ 7929 27035
= 27036 14914
= 27035 1
+ 14175 6945
+ 6601 27039
+ 14192 7559
+ 10294 27041
= 27042 21311
+ 14192 1
+ 1 14192
= 27044 27045
spec 15 14175 2460
spec 27046 6945 27047
refl 27040
law 27049
subst 27043 27039 26918 27048 27050
+ 14192 21311
+ 10294 27044
= 27052 27053
+ 7921 8
+ 7921 1
+ 5 27056
= 27055 27057
all 27058
spec 34 14175 2460
spec 27059 6601 27060
spec 27054 6945 27061
subst 27038 27040 26919 27051 27062
refl 27034
law 27064
subst 27037 27033 26919 27063 27065
+ 14192 14914
+ 7929 27044
= 27067 27068
spec 27059 64 27060
spec 27069 27026 27070
subst 27032 27034 26920 27066 27071
* 553 1
+ 6945 27073
+ 14175 27074
+ 14192 26911
= 27076 27044
= 26911 1
+ 64 6601
+ 6945 27079
+ 7929 10294
+ 7559 27081
= 27082 1
+ 6945 6601
+ 64 27084
+ 7559 10294
+ 7929 27086
= 27087 14914
spec 10706 6601 10707
refl 27085
law 27090
subst 27088 27084 27026 27089 27091
spec 26378 6601 26379
subst 27083 27085 27027 27092 27093
= 26911 7562
= 26910 1
* 5502 1
* 26926 5
= 27098 1
+ 59 5972
+ 69 6198
= 27101 1
+ 64 5972
+ 7929 6198
= 27104 14914
refl 27103
law 27106
subst 27105 5972 6601 14716 27107
= 27101 15337
refl 27100
law 27110
subst 27109 59 64 14924 27111
subst 27102 27103 27079 27108 27112
spec 27006 1 27007
subst 27099 27100 27079 27113 27114
= 26910 64
refl 27073
law 27117
subst 27116 553 5502 27019 27118
subst 27096 27097 27079 27115 27119
refl 27074
law 27121
subst 27095 27073 27079 27120 27122
subst 27078 27080 27027 27094 27123
refl 27075
law 27125
subst 27077 27074 27027 27124 27126
+ 1 26911
= 26912 27128
+ 10636 27074
refl 27130
law 27131
subst 27129 10636 14175 14671 27132
subst 26917 27075 27028 27127 27133
subst 26917 27028 26920 27072 27134
subst 26917 26920 26921 27025 27135
subst 26914 113 17 26916 27136
subst 26904 553 127 26909 27137
mp 26900 26901 27138
intro 27139
mp 26897 2460 27140
intro 27141
gen 27142
mp 116 2460 27143
intro 27144
dne 27145
mp 26893 2460 27146
intro 27147
gen 27148
mp 131 2460 27149
intro 27150
dne 27151
intro 27152
intro 27153
gen 27154
gen 27155
gen 27156
gen 27157
mp 158 26889 27158
intro 27159
+ 1177 1
= 27161 133
imp 27162 89
all 27163
imp 27164 89
+ 11548 1
= 27166 1177
imp 27167 89
all 27168
imp 27169 89
+ 1177 8
= 27171 133
spec 27168 8 2460
+ 11548 18
= 27174 4082
= 27174 2540
= 27174 1
+ 112 446
+ 5 27178
+ 1 27179
+ 553 113
+ 2539 3830
= 1 27182
= 27182 1
+ 5502 4082
+ 26926 7012
= 27186 1
+ 1 27178
+ 5 27188
spec 32 27178 21643
+ 446 4082
+ 5 27191
+ 590 7012
+ 17 27193
= 27194 25
= 27193 1
+ 1 1177
+ 5 11548
= 27198 8
spec 4014 112 4015
refl 27197
law 27201
subst 27199 1177 27178 27200 27202
spec 4074 1 4075
spec 5630 112 27204
subst 27196 27197 27188 27203 27205
refl 27192
law 27207
subst 27195 27191 27188 27206 27208
+ 26926 1
+ 17 1030
= 27210 27211
spec 7567 446 7568
spec 27212 4082 27213
subst 27187 27192 27189 27209 27214
subst 27187 27189 27180 27190 27215
+ 5502 113
+ 26926 3830
= 27218 27210
refl 27217
law 27220
subst 27219 113 4082 7110 27221
+ 1 3830
= 27182 27223
refl 27181
law 27225
subst 27224 553 5502 27019 27226
subst 27184 27217 27185 27222 27227
subst 27184 27185 27180 27216 27228
subst 27183 27181 27180 27229 27226
+ 27178 13
+ 127 590
+ 27232 7552
= 27233 1
+ 1 5502
+ 112 27235
+ 5 26926
+ 127 27237
= 27238 1
+ 112 5502
+ 1 27240
+ 127 26926
+ 5 27242
= 27243 8
+ 127 25
= 27245 26844
spec 21782 5 21783
spec 27246 446 27247
refl 27241
law 27249
subst 27244 27240 27179 27248 27250
spec 4003 5502 21790
subst 27239 27241 27180 27251 27252
+ 446 13
+ 112 27254
+ 590 7552
+ 127 27256
= 27257 128
= 27256 1
+ 1 553
+ 5 2539
= 27261 8
refl 27260
law 27263
subst 27262 553 5502 27019 27264
spec 5630 5 27204
subst 27259 27260 27235 27265 27266
refl 27255
law 27268
subst 27258 27254 27235 27267 27269
+ 27232 1
+ 127 1030
= 27271 27272
= 2466 21779
all 27274
spec 23 112 2460
spec 27275 446 27276
spec 27273 13 27277
subst 27234 27255 27236 27270 27278
subst 27234 27236 27180 27253 27279
+ 27178 8
+ 27232 18
= 27282 27271
refl 27281
law 27284
subst 27283 8 13 21585 27285
+ 1 18
= 27174 27287
refl 27171
law 27289
subst 27288 1177 27178 27200 27290
subst 27177 27281 27231 27286 27291
subst 27177 27231 27180 27280 27292
subst 27177 27180 27181 27230 27293
subst 27176 113 17 26916 27294
subst 27175 553 127 26909 27295
mp 27172 27173 27296
intro 27297
mp 27170 2460 27298
intro 27299
gen 27300
mp 116 2460 27301
intro 27302
dne 27303
mp 27165 2460 27304
intro 27305
gen 27306
mp 131 2460 27307
intro 27308
dne 27309
intro 27310
intro 27311
gen 27312
gen 27313
gen 27314
gen 27315
mp 145 27160 27316
intro 27317
= 4001 17
spec 6427 8 2460
+ 446 18
= 27321 1
= 27321 13
= 1 2346
subst 27324 3830 112 2460 19142
subst 5901 112 3830 27325 11451
+ 1 7012
+ 2346 5
= 1 27328
= 27328 1
+ 3988 5
= 27331 1
+ 5 5539
spec 32 127 21643
+ 17 553
= 27335 25
refl 4002
law 27337
subst 27336 128 5539 5544 27338
+ 3988 1
+ 17 2155
= 27340 27341
spec 7567 127 7568
spec 27342 1 27343
subst 27332 4002 27333 27339 27344
subst 27332 27333 27327 27334 27345
= 27328 13
spec 5542 5 5543
refl 4023
law 27349
subst 27347 3830 7012 27348 27350
subst 27330 7084 27327 27346 27351
subst 27329 4023 27327 27352 27350
+ 127 13
+ 446 7552
= 27355 1
+ 5 2346
= 27357 8
refl 27223
law 27359
subst 27358 3830 7012 27348 27360
spec 5631 1 5632
spec 21781 5 27362
subst 27356 27223 27327 27361 27363
= 27321 2155
refl 4001
law 27366
subst 27365 8 13 21585 27367
subst 27322 27354 27327 27364 27368
subst 27322 27327 4023 27353 27369
subst 27323 3830 112 27326 27370
subst 27322 113 17 26916 27371
mp 27319 27320 27372
intro 27373
mp 6429 2460 27374
intro 27375
gen 27376
mp 116 2460 27377
intro 27378
dne 27379
mp 3836 2460 27380
intro 27381
gen 27382
mp 116 2460 27383
intro 27384
dne 27385
intro 27386
intro 27387
gen 27388
gen 27389
gen 27390
mp 126 27318 27391
intro 27392
spec 106 0 2460
= 4089 1
subst 27395 5 1 2460 12716
mp 10973 27394 27396
intro 27397
intro 27398
gen 27399
gen 27400
mp 111 27393 27401
intro 27402
= 10709 193
spec 100 51 2460
= 1 6
subst 27406 193 313 23803 26659
subst 23791 313 193 27407 23789
mp 27404 27405 27408
intro 27409
gen 27410
mp 103 27403 27411
intro 27412
spec 95 1 2460
mp 3 27414 6096
intro 27415
gen 27416
mp 98 27413 27417
intro 27418
= 10964 1
spec 90 0 2460
mp 27420 27421 10979
intro 27422
gen 27423
mp 93 27419 27424
intro 27425
* 69 193
* 17 221
= 27427 27428
imp 84 27429
all 27430
* 5 10604
= 1496 27432
ind 84
* 69 0
= 27435 1
* 5 0
* 17 0
= 27438 70
= 1 27437
mul0 1
law 27441
refl 10604
law 27443
subst 27440 10604 0 27442 27444
refl 27437
law 27446
subst 27439 0 10604 27445 27447
= 1 27438
mul0 5
law 27450
subst 27449 27437 0 27451 27447
subst 6063 27437 27432 27448 27452
mul0 59
law 27454
subst 27436 0 27432 27453 27455
mp 27433 27434 27456
* 430 6
= 27458 1
+ 82 69
* 430 5
+ 27461 430
= 27462 1
+ 83 69
+ 24405 430
= 27465 1
+ 59 5
* 17 27467
+ 69 17
* 112 27469
= 27470 335
= 1 26258
mulS 5 1
law 27473
refl 221
law 27475
subst 27472 221 27467 27474 27476
refl 27468
law 27478
subst 27471 27467 221 27477 27479
= 1 27470
* 112 2174
+ 24405 335
= 27482 27483
spec 6970 59 6971
spec 27484 5 27485
subst 27481 27468 27464 27486 27479
subst 27466 27468 27428 27480 27487
= 27462 23556
refl 27460
law 27490
subst 27489 82 83 2460 27491
subst 27463 27464 27428 27488 27492
mulS 69 1
law 27494
subst 27459 27460 27428 27493 27495
intro 27496
gen 27497
mp 27431 27457 27498
gen 27499
gen 27500
mp 87 27426 27501
intro 27502
* 6912 5
= 27504 1
* 1 18
* 5 6912
= 27507 1
+ 6101 64
+ 6945 7929
= 27510 1
+ 70 64
+ 148 7929
= 27513 6771
spec 66 1 2460
spec 65 5 27515
refl 27512
law 27517
subst 27514 64 59 27516 27518
= 27510 26336
spec 65 17 27515
refl 27509
law 27522
subst 27520 6101 70 27521 27523
subst 27511 27512 77 27519 27524
* 5 113
+ 6945 59
= 27526 27527
spec 73 17 21467
spec 27528 5 27529
subst 27508 27509 77 27525 27530
* 6912 1
* 1 6912
= 27532 27533
spec 66 18 2460
spec 27534 1 27535
subst 27505 27506 77 27531 27536
gen 27537
gen 27538
gen 27539
mp 81 27503 27540
intro 27541
* 17 26456
+ 69 220
= 27543 27544
imp 72 27545
all 27546
* 5 10964
+ 59 27437
= 27548 27549
ind 72
* 17 10972
= 27552 1
= 69 1
+ 59 0
+ 69 0
= 27556 2174
refl 27555
law 27558
subst 27557 0 27437 27452 27559
= 1 27556
add0 59
law 27562
subst 27561 27555 59 27563 27559
subst 27554 27555 27549 27560 27564
= 27552 70
refl 27548
law 27567
subst 27566 10964 1 10979 27568
subst 27553 59 27549 27565 27569
mp 27550 27551 27570
* 112 26471
= 27572 1
* 17 9
* 112 26469
= 27575 1
+ 68 17
* 112 18
+ 27578 112
= 27579 1
+ 71 17
+ 430 148
+ 27582 112
= 27583 1
+ 70 17
+ 69 27585
+ 148 112
+ 430 27587
= 27588 2264
mulS 17 1
law 27590
subst 26179 220 27585 27591 26181
refl 27586
law 27593
subst 27589 27585 220 27592 27594
+ 27582 1
+ 430 6771
= 27596 27597
+ 6160 1
+ 2230 8
= 27599 27600
all 27601
spec 23 69 2460
spec 27602 70 27603
spec 27598 17 27604
subst 27584 27586 27544 27595 27605
= 27579 4082
refl 27577
law 27608
subst 27607 68 71 2460 27609
subst 27580 27581 27544 27606 27610
mulS 17 8
law 27612
subst 27576 27577 27544 27611 27613
= 27572 335
refl 27543
law 27616
subst 27615 26456 9 26474 27617
subst 27573 27574 27544 27614 27618
intro 27619
gen 27620
mp 27547 27571 27621
gen 27622
gen 27623
mp 75 27542 27624
intro 27625
= 221 25257
imp 65 27627
all 27628
= 10604 48
ind 65
= 27437 1
subst 27632 0 48 7722 27442
mp 27630 27631 27633
= 26258 1
= 27469 1
+ 64 5
= 1 18510
spec 62 1 2460
spec 61 5 27639
refl 25257
law 27641
subst 27638 25257 27637 27640 27642
= 27469 42
refl 27467
law 27645
subst 27644 59 64 2460 27646
subst 27636 27637 25257 27643 27647
subst 27635 27467 25257 27648 27474
intro 27649
gen 27650
mp 27629 27634 27651
gen 27652
mp 67 27626 27653
intro 27654
* 6 193
+ 221 193
= 27656 27657
imp 61 27658
all 27659
+ 10604 0
= 25375 27661
ind 61
= 25379 1
+ 27437 0
= 1 27665
add0 10604
law 27667
refl 27661
law 27669
subst 27666 27661 10604 27668 27670
subst 6063 10604 27661 27671 27445
subst 27664 0 27661 27672 25383
mp 27662 27663 27673
* 168 6
= 27675 1
+ 278 168
= 27677 1
+ 60 6
+ 69 5
+ 27680 168
= 27681 1
+ 60 5
s 27683
+ 27680 17
s 27685
= 27686 1
+ 27467 1
s 27688
+ 27469 5
s 27690
= 27691 1
+ 27467 193
+ 27469 6
= 27694 26683
refl 27693
law 27696
subst 27695 27467 221 27477 27697
= 1 27694
addS 27467 1
law 27700
subst 27699 27693 27689 27701 27697
subst 27692 27693 27657 27698 27702
= 27686 193
+ 27680 1
+ 2174 5
= 27705 27706
+ 523 1
+ 2264 5
= 27708 27709
all 27710
spec 29 59 2460
spec 27711 1 27712
spec 27707 5 27713
refl 27684
law 27715
subst 27704 27683 27688 27714 27716
subst 27687 27689 27657 27703 27717
addS 60 5
law 27719
subst 27682 27684 27657 27718 27720
= 27677 26687
subst 27722 58 60 2460 25499
subst 27678 27679 27657 27721 27723
mulS 6 1
law 27725
subst 27676 25497 27657 27724 27726
intro 27727
gen 27728
mp 27660 27674 27729
gen 27730
mp 63 27655 27731
intro 27732
* 51 193
= 27734 193
imp 56 27735
all 27736
* 51 0
= 27738 0
ind 56
mul0 51
law 27741
mp 27739 27740 27742
* 51 6
= 27744 1
+ 55 51
+ 244 51
= 27747 1
+ 55 0
s 27749
+ 244 0
s 27751
= 27752 1
s 55
= 245 193
refl 27754
law 27756
subst 27755 55 1 2460 27757
= 27752 193
add0 55
law 27760
refl 27750
law 27762
subst 27759 27749 55 27761 27763
subst 27753 27754 193 27758 27764
addS 55 0
law 27766
subst 27748 27750 193 27765 27767
mulS 51 1
law 27769
subst 27745 27746 193 27768 27770
intro 27771
gen 27772
mp 27737 27743 27773
mp 57 27733 27774
intro 27775
= 7585 1
+ 10604 1
+ 27437 5
= 27779 1
= 27779 13
refl 27778
law 27782
subst 27781 10604 0 27442 27783
subst 27780 2 1 6096 27784
mulS 1 0
law 27786
subst 27777 27778 1 27785 27787
gen 27788
mp 54 27776 27789
intro 27790
* 0 193
= 27792 0
imp 49 27793
all 27794
* 0 0
= 27796 0
ind 49
mul0 0
law 27799
mp 27797 27798 27800
* 0 6
= 27802 1
+ 48 0
+ 6099 0
= 27805 1
add0 48
law 27807
subst 27806 48 0 2460 27808
mulS 0 1
law 27810
subst 27803 27804 0 27809 27811
intro 27812
gen 27813
mp 27795 27801 27814
mp 50 27791 27815
intro 27816
= 113 25
imp 27818 11824
= 128 8
imp 27820 6179
all 27821
spec 40 17 2460
spec 27822 5 27823
spec 27819 1 27824
= 135 1
= 26740 1
spec 14 5 23788
subst 27827 13 8 27828 2460
subst 27826 42 8 27829 26776
mp 36 27825 27830
intro 27831
gen 27832
gen 27833
gen 27834
mp 47 27817 27835
intro 27836
+ 17 193
= 27838 26456
imp 27839 37
imp 38 27840
all 27841
= 10972 10964
imp 27843 104
ind 38
subst 27395 10964 1 10979 2460
subst 2247 10972 1 27846 26699
intro 27847
mp 27844 27845 27848
= 26735 9
inj 25 8
law 27851
+ 112 6
= 27853 1
subst 27854 26456 9 26474 2460
= 1 27853
addS 17 1
law 27857
refl 27838
law 27859
subst 27856 27838 26735 27858 27860
subst 26738 27838 9 27855 27861
mp 27850 27852 27862
mp 36 2460 27863
intro 27864
intro 27865
gen 27866
mp 27842 27849 27867
gen 27868
gen 27869
mp 41 27837 27870
intro 27871
+ 112 18
= 27873 1
+ 6912 5
= 27875 1
+ 7552 1
+ 7554 1
= 27878 22037
spec 7567 17 7568
spec 27879 1 27880
= 27875 13
refl 19
law 27883
subst 27882 18 7552 7628 27884
subst 27876 27877 31 27881 27885
= 1 27875
+ 6912 1
= 27888 22036
spec 4025 5 4026
spec 27889 1 27890
subst 27887 19 20 27891 27884
subst 27874 19 31 27886 27892
gen 27893
gen 27894
gen 27895
mp 35 27872 27896
intro 27897
+ 17 13
+ 135 17
= 1 27900
spec 4025 1 4026
spec 7566 5 27902
refl 26
law 27904
subst 27901 26 27899 27903 27905
= 27873 113
refl 20
law 27908
subst 27907 8 13 21585 27909
subst 27874 27899 26 27906 27910
subst 27876 20 26 27911 27891
gen 27912
gen 27913
gen 27914
mp 30 27898 27915
intro 27916
+ 18 193
+ 17 26456
= 27918 27919
imp 21 27920
all 27921
+ 8 0
+ 5 10964
= 27923 27924
ind 21
+ 18 0
= 27927 1
= 18 25
= 1 10972
refl 10964
law 27931
subst 27930 10964 1 10979 27932
subst 27929 1 10964 27933 12311
add0 8
law 27935
subst 27928 8 27924 27934 27936
mp 27925 27926 27937
+ 6912 6
= 27939 1
s 19
s 27875
= 27942 1
s 20
s 27873
= 27945 1
+ 17 9
+ 112 26469
= 27948 113
refl 27947
law 27950
subst 27949 9 26456 26477 27951
= 1 27948
addS 17 8
law 27954
subst 27953 27947 27944 27955 27951
subst 27946 27947 27919 27952 27956
= 27942 193
refl 27941
law 27959
subst 27958 19 20 2460 27960
subst 27943 27944 27919 27957 27961
addS 18 1
law 27963
subst 27940 27941 27919 27962 27964
intro 27965
gen 27966
mp 27922 27938 27967
gen 27968
gen 27969
mp 24 27917 27970
intro 27971
= 26456 23738
imp 14 27973
all 27974
= 10964 2
ind 14
= 1 15982
refl 2
law 27979
subst 27978 2 1 6096 27980
subst 10973 1 2 27981 10979
mp 27976 27977 27982
s 13
= 1 23741
spec 11 1 2460
spec 10 5 27986
subst 27985 23738 27984 27987 23805
= 26469 193
refl 9
law 27990
subst 27989 8 13 2460 27991
subst 26470 27984 23738 27988 27992
subst 26695 9 23738 27993 26474
intro 27994
gen 27995
mp 27975 27983 27996
gen 27997
mp 16 27972 27998
intro 27999
+ 6 193
s 26456
= 28001 28002
imp 10 28003
all 28004
+ 193 0
= 28006 23792
ind 10
+ 6 0
= 28009 1
subst 26637 1 10964 27933 26659
add0 193
law 28012
subst 28010 193 23792 28011 28013
mp 28007 28008 28014
+ 168 6
= 28016 1
s 7
s 23744
= 28019 1
s 9
s 26469
= 28022 193
refl 28021
law 28024
subst 28023 9 26456 26477 28025
= 28019 193
refl 28018
law 28028
subst 28027 7 9 2460 28029
subst 28020 28021 28002 28026 28030
addS 6 1
law 28032
subst 28017 28018 28002 28031 28033
intro 28034
gen 28035
mp 28005 28015 28036
gen 28037
mp 12 28000 28038
intro 28039
+ 0 193
= 28041 193
imp 3 28042
all 28043
+ 0 0
= 28045 0
ind 3
mp 28046 28047 12374
+ 0 6
= 28049 1
s 2
s 15982
= 28052 193
refl 28051
law 28054
subst 28053 2 1 2460 28055
addS 0 1
law 28057
subst 28050 28051 193 28056 28058
intro 28059
gen 28060
mp 28044 28048 28061
mp 4 28040 28062"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0))))) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
